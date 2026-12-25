// Independent verification of the finite local template & census claim in
// "Peaceable Queens on Even Squares" (Jason Davies).
// Standard C++20 only (compile with: g++ -O2 -std=c++20 verify.cpp -o verify).

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {

// ---------------------------------------------------------------------------
// Utility exact floor/ceil division (d > 0)
// ---------------------------------------------------------------------------
inline int64_t floor_div(int64_t a, int64_t d) {
    assert(d > 0);
    int64_t q = a / d;
    int64_t r = a % d;
    if (r != 0 && r < 0) --q;
    return q;
}

inline int64_t ceil_div(int64_t a, int64_t d) {
    assert(d > 0);
    return -floor_div(-a, d);
}

inline int64_t target_T(int64_t n) {
    return (7 * n * n) / 48;
}

// ---------------------------------------------------------------------------
// Exact signed BigInt (for overflow-free 4x4 Sylvester minor determinants)
// ---------------------------------------------------------------------------
struct BigInt {
    static constexpr uint32_t BASE = 1000000000U;
    int sign = 0; // -1, 0, +1
    std::vector<uint32_t> d;

    BigInt() = default;
    explicit BigInt(int64_t v) {
        if (v == 0) return;
        sign = (v > 0) ? 1 : -1;
        uint64_t av = (v > 0) ? static_cast<uint64_t>(v)
                              : (static_cast<uint64_t>(-(v + 1)) + 1ULL);
        while (av > 0) {
            d.push_back(static_cast<uint32_t>(av % BASE));
            av /= BASE;
        }
    }

    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
        if (d.empty()) sign = 0;
    }

    bool is_pos() const { return sign > 0; }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return (a.d.size() < b.d.size()) ? -1 : 1;
        for (size_t i = a.d.size(); i-- > 0;) {
            if (a.d[i] != b.d[i]) return (a.d[i] < b.d[i]) ? -1 : 1;
        }
        return 0;
    }

    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        size_t m = std::max(a.d.size(), b.d.size());
        r.d.resize(m);
        uint64_t carry = 0;
        for (size_t i = 0; i < m; ++i) {
            uint64_t s = carry;
            if (i < a.d.size()) s += a.d[i];
            if (i < b.d.size()) s += b.d[i];
            r.d[i] = static_cast<uint32_t>(s % BASE);
            carry = s / BASE;
        }
        if (carry > 0) r.d.push_back(static_cast<uint32_t>(carry));
        r.sign = r.d.empty() ? 0 : 1;
        return r;
    }

    static BigInt sub_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        r.d.resize(a.d.size());
        int64_t borrow = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            int64_t cur = static_cast<int64_t>(a.d[i]) - borrow -
                          (i < b.d.size() ? static_cast<int64_t>(b.d[i]) : 0);
            if (cur < 0) {
                cur += BASE;
                borrow = 1;
            } else {
                borrow = 0;
            }
            r.d[i] = static_cast<uint32_t>(cur);
        }
        r.sign = 1;
        r.trim();
        return r;
    }

    BigInt operator-() const {
        BigInt r = *this;
        r.sign = -r.sign;
        return r;
    }

    BigInt operator+(const BigInt& o) const {
        if (sign == 0) return o;
        if (o.sign == 0) return *this;
        if (sign == o.sign) {
            BigInt r = add_abs(*this, o);
            r.sign = sign;
            return r;
        }
        int c = cmp_abs(*this, o);
        if (c == 0) return BigInt(0);
        if (c > 0) {
            BigInt r = sub_abs(*this, o);
            r.sign = sign;
            return r;
        }
        BigInt r = sub_abs(o, *this);
        r.sign = o.sign;
        return r;
    }

    BigInt operator-(const BigInt& o) const { return *this + (-o); }

    BigInt operator*(const BigInt& o) const {
        if (sign == 0 || o.sign == 0) return BigInt(0);
        BigInt r;
        r.d.assign(d.size() + o.d.size(), 0);
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t carry = 0;
            for (size_t j = 0; j < o.d.size(); ++j) {
                uint64_t cur = r.d[i + j] + static_cast<uint64_t>(d[i]) * o.d[j] + carry;
                r.d[i + j] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
            }
            size_t pos = i + o.d.size();
            while (carry > 0) {
                uint64_t cur = r.d[pos] + carry;
                r.d[pos] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
                ++pos;
            }
        }
        r.sign = sign * o.sign;
        r.trim();
        return r;
    }
};

BigInt det_nxn(const std::array<std::array<BigInt, 4>, 4>& M, int n) {
    std::vector<int> p(n);
    std::iota(p.begin(), p.end(), 0);
    BigInt total(0);
    do {
        int inv = 0;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (p[i] > p[j]) ++inv;
        BigInt prod(1);
        for (int i = 0; i < n; ++i) prod = prod * M[i][p[i]];
        total = (inv % 2 == 0) ? (total + prod) : (total - prod);
    } while (std::next_permutation(p.begin(), p.end()));
    return total;
}

int64_t det_small_int(const std::vector<std::vector<int64_t>>& M) {
    int n = static_cast<int>(M.size());
    std::vector<int> p(n);
    std::iota(p.begin(), p.end(), 0);
    int64_t total = 0;
    do {
        int inv = 0;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (p[i] > p[j]) ++inv;
        int64_t prod = 1;
        for (int i = 0; i < n; ++i) prod *= M[i][p[i]];
        total += (inv % 2 == 0) ? prod : -prod;
    } while (std::next_permutation(p.begin(), p.end()));
    return total;
}

// ---------------------------------------------------------------------------
// Stage 1: Exact verification of Proposition 3.1 quadratic forms & N^{-1}
// ---------------------------------------------------------------------------
static constexpr std::array<std::array<int64_t, 4>, 4> N_MAT = {{
    {9, 4, 1, 4},
    {4, 20, -12, 8},
    {1, -12, 13, -12},
    {4, 8, -12, 20}
}};

struct QuadFormCheckResult {
    bool inverse_ok = false;
    bool j_bound_ok = false;
    bool sylvester_ok = false;
    int minors_checked = 0;
    int minors_positive = 0;
};

QuadFormCheckResult check_quadratic_forms(int64_t N00_override = 9) {
    QuadFormCheckResult res;
    auto N = N_MAT;
    N[0][0] = N00_override;

    std::vector<std::vector<int64_t>> Nv(4, std::vector<int64_t>(4));
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            Nv[i][j] = N[i][j];
    int64_t detN = det_small_int(Nv);

    std::array<std::array<int64_t, 4>, 4> adj{};
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            std::vector<std::vector<int64_t>> sub;
            for (int r = 0; r < 4; ++r) {
                if (r == i) continue;
                std::vector<int64_t> row;
                for (int c = 0; c < 4; ++c) {
                    if (c == j) continue;
                    row.push_back(N[r][c]);
                }
                sub.push_back(row);
            }
            int64_t cof = (((i + j) % 2 == 0) ? 1 : -1) * det_small_int(sub);
            adj[j][i] = cof;
        }
    }

    bool inv_ident = (detN > 0);
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            int64_t s = 0;
            for (int k = 0; k < 4; ++k) s += N[i][k] * adj[k][j];
            if (s != ((i == j) ? detN : 0)) inv_ident = false;
        }
    res.inverse_ok = inv_ident &&
                     (adj[0][0] * 12 == 19 * detN) &&
                     (adj[1][1] * 4 == 5 * detN) &&
                     (adj[2][2] * 12 == 55 * detN) &&
                     (adj[3][3] * 4 == 5 * detN);

    const std::array<int64_t, 4> J_vec = {1, 1, -1, 1};
    int64_t j_quad = 0;
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            j_quad += J_vec[i] * adj[i][j] * J_vec[j];
    res.j_bound_ok = (detN > 0) && (j_quad * 2 == 3 * detN);

    static constexpr int64_t D2 = 40027680000LL;
    auto add_prod = [](std::array<std::array<int64_t, 4>, 4>& M,
                       int64_t num, int64_t den,
                       const std::array<int64_t, 4>& u,
                       const std::array<int64_t, 4>& v) {
        int64_t den2 = 2 * den;
        if (D2 % den2 != 0) throw std::runtime_error("D2 not divisible by 2*den");
        int64_t scale = D2 / den2;
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j)
                M[i][j] += scale * num * (u[i] * v[j] + u[j] * v[i]);
    };

    const std::array<int64_t, 4> u_p = {1, 0, 1, 0};
    const std::array<int64_t, 4> v_p = {0, 1, 0, -1};
    const std::array<int64_t, 4> m0_v = {1, 0, -1, 0};
    const std::array<int64_t, 4> w_diag = {11, 10, 19, 10};

    res.sylvester_ok = true;
    for (int sigma : {-1, 1}) {
        for (int t_idx : {0, 1}) {
            std::array<std::array<int64_t, 4>, 4> base{};
            assert(D2 % 24 == 0);
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j)
                    base[i][j] = (D2 / 24) * N[i][j];

            add_prod(base, -18769, 606480000LL, u_p, u_p);
            add_prod(base, 18769 * 4, 3 * 606480000LL, u_p, v_p);
            add_prod(base, -18769 * 4, 606480000LL, v_p, v_p);
            add_prod(base, -2 * sigma, 133LL, J_vec, v_p);
            if (t_idx == 1) {
                add_prod(base, 1233, 6650LL, J_vec, m0_v);
            }

            for (int mode : {0, 1}) {
                auto M = base;
                if (mode == 0) {
                    assert(D2 % 35 == 0);
                    for (int i = 0; i < 4; ++i)
                        for (int j = 0; j < 4; ++j)
                            M[i][j] -= (D2 / 35) * N[i][j];
                } else {
                    for (int i = 0; i < 4; ++i) {
                        assert(D2 % (15 * w_diag[i]) == 0);
                        M[i][i] -= D2 / (15 * w_diag[i]);
                    }
                }
                std::array<std::array<BigInt, 4>, 4> BM;
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j)
                        BM[i][j] = BigInt(M[i][j]);
                for (int k = 1; k <= 4; ++k) {
                    ++res.minors_checked;
                    BigInt dk = det_nxn(BM, k);
                    if (dk.is_pos()) {
                        ++res.minors_positive;
                    } else {
                        res.sylvester_ok = false;
                    }
                }
            }
        }
    }
    return res;
}

// ---------------------------------------------------------------------------
// Symbolic progression arithmetic on k = K0 + u, u >= 0 (K0 = 57)
// ---------------------------------------------------------------------------
static constexpr int64_t K0 = 57;

struct Lin {
    int64_t s = 0;
    int64_t c = 0;
    int64_t at0() const { return s * K0 + c; }
    int64_t at(int64_t k) const { return s * k + c; }
    bool operator==(const Lin& o) const = default;
    auto operator<=>(const Lin& o) const = default;
};

inline Lin operator+(const Lin& a, const Lin& b) { return {a.s + b.s, a.c + b.c}; }
inline Lin operator-(const Lin& a, const Lin& b) { return {a.s - b.s, a.c - b.c}; }
inline Lin operator+(const Lin& a, int64_t k) { return {a.s, a.c + k}; }
inline Lin operator-(const Lin& a, int64_t k) { return {a.s, a.c - k}; }
inline Lin operator-(const Lin& a) { return {-a.s, -a.c}; }
inline Lin operator*(const Lin& a, int64_t k) { return {a.s * k, a.c * k}; }

inline int cmp_lin(const Lin& a, const Lin& b) {
    int64_t ds = a.s - b.s;
    int64_t d0 = a.at0() - b.at0();
    if (d0 == 0 && ds == 0) return 0;
    if (d0 >= 0 && ds >= 0) return 1;
    if (d0 <= 0 && ds <= 0) return -1;
    throw std::runtime_error("Non-constant sign order between Lin expressions on k >= K0");
}

inline Lin min_lin(const Lin& a, const Lin& b) { return (cmp_lin(a, b) <= 0) ? a : b; }
inline Lin max_lin(const Lin& a, const Lin& b) { return (cmp_lin(a, b) >= 0) ? a : b; }

inline Lin floor_div2_lin(const Lin& a) {
    if ((a.s & 1) != 0) throw std::runtime_error("floor_div2_lin: odd slope");
    return {a.s / 2, floor_div(a.c, 2)};
}

inline Lin ceil_div2_lin(const Lin& a) {
    if ((a.s & 1) != 0) throw std::runtime_error("ceil_div2_lin: odd slope");
    return {a.s / 2, ceil_div(a.c, 2)};
}

struct Quad {
    int64_t a = 0, b = 0, c = 0; // a + b*u + c*u*(u-1)/2 for u = k - K0
};

inline Quad operator+(const Quad& x, const Quad& y) { return {x.a + y.a, x.b + y.b, x.c + y.c}; }
inline Quad operator-(const Quad& x, const Quad& y) { return {x.a - y.a, x.b - y.b, x.c - y.c}; }

inline Quad mul_lin(const Lin& A, const Lin& B) {
    int64_t a0 = A.at0(), a1 = A.s;
    int64_t b0 = B.at0(), b1 = B.s;
    return {a0 * b0, a0 * b1 + a1 * b0 + a1 * b1, 2 * a1 * b1};
}

inline Quad div2_quad(const Quad& q) {
    if ((q.a & 1) || (q.b & 1) || (q.c & 1))
        throw std::runtime_error("div2_quad: non-even coefficients");
    return {q.a / 2, q.b / 2, q.c / 2};
}

// Count {(u, v) >= 0 : u + v <= l, v - u <= b} symbolically for all k >= K0.
Quad quadrant_count(const Lin& l, const Lin& b) {
    if (cmp_lin(l, Lin{0, -1}) <= 0) return {0, 0, 0};
    if (cmp_lin(l, Lin{0, 0}) < 0) throw std::runtime_error("l sign indeterminate");

    Quad sum1{0, 0, 0};
    if (cmp_lin(b, Lin{0, 0}) >= 0) {
        Lin v1 = min_lin(l, b);
        sum1 = div2_quad(mul_lin(v1 + 1, l * 2 + 2 - v1));
    } else if (cmp_lin(b, Lin{0, -1}) > 0) {
        throw std::runtime_error("b sign indeterminate");
    }

    Lin vlo = max_lin(Lin{0, 0}, b + 1);
    Lin vhi = floor_div2_lin(l + b);
    Quad sum2{0, 0, 0};
    if (cmp_lin(vlo, vhi) <= 0) {
        Lin m2 = vhi - vlo + 1;
        Lin avg = l + b + 1 - vlo - vhi;
        sum2 = mul_lin(m2, avg);
    } else if (cmp_lin(vlo, vhi + 1) < 0) {
        throw std::runtime_error("vlo vs vhi indeterminate");
    }
    return sum1 + sum2;
}

Quad rect_count_single(const Lin& X0, const Lin& X1,
                       const Lin& Y0, const Lin& Y1,
                       const Lin& S, const Lin& g) {
    auto corner = [&](const Lin& X, const Lin& Y) -> Quad {
        Lin l = S - 1 - X - Y;
        Lin b = g - 1 + X - Y;
        return quadrant_count(l, b);
    };
    return corner(X0, Y0) - corner(X1, Y0) - corner(X0, Y1) + corner(X1, Y1);
}

Quad union_count(const std::vector<std::pair<Lin, Lin>>& cols,
                 const std::vector<std::pair<Lin, Lin>>& rows,
                 const Lin& S, const Lin& L, const Lin& e, const Lin& F) {
    Quad total{0, 0, 0};
    for (const auto& [X0, X1] : cols) {
        for (const auto& [Y0, Y1] : rows) {
            total = total + rect_count_single(X0, X1, Y0, Y1, S, L)
                          - rect_count_single(X0, X1, Y0, Y1, S, e)
                          + rect_count_single(X0, X1, Y0, Y1, S, F);
        }
    }
    return total;
}

Lin intersect_len(const std::vector<std::pair<Lin, Lin>>& A,
                  const std::vector<std::pair<Lin, Lin>>& B) {
    Lin total{0, 0};
    for (const auto& [a0, a1] : A) {
        for (const auto& [b0, b1] : B) {
            Lin lo = max_lin(a0, b0);
            Lin hi = min_lin(a1, b1);
            if (cmp_lin(lo, hi) < 0) total = total + (hi - lo);
        }
    }
    return total;
}

std::vector<std::pair<Lin, Lin>> intersect_intervals(
    const std::vector<std::pair<Lin, Lin>>& A,
    const std::vector<std::pair<Lin, Lin>>& B) {
    std::vector<std::pair<Lin, Lin>> out;
    for (const auto& [a0, a1] : A) {
        for (const auto& [b0, b1] : B) {
            Lin lo = max_lin(a0, b0);
            Lin hi = min_lin(a1, b1);
            if (cmp_lin(lo, hi) < 0) out.push_back({lo, hi});
        }
    }
    return out;
}

bool in_intervals_lin(const Lin& x, const std::vector<std::pair<Lin, Lin>>& ivs) {
    for (const auto& [lo, hi] : ivs) {
        if (cmp_lin(lo, x) <= 0 && cmp_lin(x, hi) < 0) return true;
    }
    return false;
}

// ---------------------------------------------------------------------------
// Axis geometry helpers
// ---------------------------------------------------------------------------
int64_t compute_Q(int h, int a2, int b, int c2) {
    std::array<int64_t, 4> z2 = {2 * h, a2, 2 * b, c2};
    int64_t q4 = 0;
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            q4 += z2[i] * N_MAT[i][j] * z2[j];
    assert(q4 % 4 == 0);
    return q4 / 4;
}

int compute_E(int h, int a2, int b, int c2, int swap_win) {
    std::array<int, 4> z2 = {2 * h, a2, 2 * b, c2};
    int e2 = 0;
    for (int i = 0; i < 4; ++i) {
        int az = std::abs(z2[i]);
        int mi = (swap_win == i) ? 1 : 0;
        e2 += az + 2 * mi * std::max(0, 2 - az);
    }
    assert(e2 % 2 == 0);
    return e2 / 2;
}

struct SymAxes {
    std::vector<std::pair<Lin, Lin>> w_rows, b_rows, w_cols, b_cols;
};

SymAxes build_sym_axes(int r, int h, int a2, int b, int c2, int swap_win) {
    assert((r & 1) == 0);
    assert(((r / 2 + a2) & 1) == 0);
    assert(((3 * r / 2 + c2) & 1) == 0);
    Lin n_lin{12, r};
    Lin H{6, r / 2 + h};
    Lin A{3, (r / 2 + a2) / 2};
    Lin B{6, r / 2 + b};
    Lin C{9, (3 * r / 2 + c2) / 2};
    Lin Z0{0, 0};

    SymAxes ax;
    if (swap_win != 0) {
        ax.w_rows = {{Z0, H}};
        ax.b_rows = {{H, n_lin}};
    } else {
        ax.w_rows = {{Z0, H - 1}, {H, H + 1}};
        ax.b_rows = {{H - 1, H}, {H + 1, n_lin}};
    }
    if (swap_win == 1) {
        ax.w_cols = {{Z0, A - 1}, {A, A + 1}, {B, C}};
        ax.b_cols = {{A - 1, A}, {A + 1, B}, {C, n_lin}};
    } else if (swap_win == 2) {
        ax.w_cols = {{Z0, A}, {B - 1, B}, {B + 1, C}};
        ax.b_cols = {{A, B - 1}, {B, B + 1}, {C, n_lin}};
    } else if (swap_win == 3) {
        ax.w_cols = {{Z0, A}, {B, C - 1}, {C, C + 1}};
        ax.b_cols = {{A, B}, {C - 1, C}, {C + 1, n_lin}};
    } else {
        ax.w_cols = {{Z0, A}, {B, C}};
        ax.b_cols = {{A, B}, {C, n_lin}};
    }
    return ax;
}

struct IntAxes {
    std::vector<std::pair<int, int>> w_rows, b_rows, w_cols, b_cols;
    std::vector<uint8_t> is_w_row, is_w_col;
};

IntAxes build_int_axes(int n, int h, int a2, int b, int c2, int swap_win) {
    assert((n & 1) == 0);
    int half = n / 2;
    assert(((half + a2) & 1) == 0);
    assert(((3 * half + c2) & 1) == 0);
    int H = half + h;
    int A = (half + a2) / 2;
    int B = half + b;
    int C = (3 * half + c2) / 2;

    IntAxes ax;
    if (swap_win != 0) {
        ax.w_rows = {{0, H}};
        ax.b_rows = {{H, n}};
    } else {
        ax.w_rows = {{0, H - 1}, {H, H + 1}};
        ax.b_rows = {{H - 1, H}, {H + 1, n}};
    }
    if (swap_win == 1) {
        ax.w_cols = {{0, A - 1}, {A, A + 1}, {B, C}};
        ax.b_cols = {{A - 1, A}, {A + 1, B}, {C, n}};
    } else if (swap_win == 2) {
        ax.w_cols = {{0, A}, {B - 1, B}, {B + 1, C}};
        ax.b_cols = {{A, B - 1}, {B, B + 1}, {C, n}};
    } else if (swap_win == 3) {
        ax.w_cols = {{0, A}, {B, C - 1}, {C, C + 1}};
        ax.b_cols = {{A, B}, {C - 1, C}, {C + 1, n}};
    } else {
        ax.w_cols = {{0, A}, {B, C}};
        ax.b_cols = {{A, B}, {C, n}};
    }
    ax.is_w_row.assign(n, 0);
    ax.is_w_col.assign(n, 0);
    for (auto [l, r] : ax.w_rows)
        for (int i = l; i < r; ++i) ax.is_w_row[i] = 1;
    for (auto [l, r] : ax.w_cols)
        for (int j = l; j < r; ++j) ax.is_w_col[j] = 1;
    return ax;
}

// ---------------------------------------------------------------------------
// Stage 2: Symbolic exhaustion across all 6 even residues modulo 12 (k >= 57)
// ---------------------------------------------------------------------------
struct Triple {
    int64_t g = 0, w = 0, b = 0; // (g*k + w, -g*k + b)
};

struct Cross {
    int d_idx = 0;
    int64_t dw = 0, db = 0;
};

struct ClassRec {
    uint32_t smask = 0;
    uint64_t dmask = 0;
    int64_t g = 0, w = 0, b = 0;
};

struct BranchOpt {
    int j = 0;
    int64_t cost = 0;
    int64_t dg = 0, dw = 0, db = 0;
};

struct Rule {
    int r = 0;
    int h = 0, a2 = 0, b = 0, c2 = 0;
    int swap_win = -1;
    int E = 0;
    int w_exc = 0, b_exc = 0;
    Lin S_cut, L_cut, R_cut;
    std::vector<Lin> s_toggles;
    std::vector<Lin> d_toggles;
};

struct SymbolicExhaustionResult {
    int total_axis_candidates = 0;
    int64_t max_slope_bound = -1000000;
    int max_class_records = 0;
    std::vector<Rule> rules;
};

void branch_dfs(int idx, int64_t rem_slack,
                const std::vector<BranchOpt>& opts,
                uint32_t smask, uint64_t dmask,
                int64_t g, int64_t w, int64_t b,
                std::vector<ClassRec>& out) {
    if (idx == static_cast<int>(opts.size())) {
        out.push_back({smask, dmask, g, w, b});
        return;
    }
    // Option 1: keep default
    branch_dfs(idx + 1, rem_slack, opts, smask, dmask, g, w, b, out);
    // Option 2: flip this difference if affordable
    const auto& op = opts[idx];
    if (rem_slack >= op.cost) {
        branch_dfs(idx + 1, rem_slack - op.cost, opts,
                   smask, dmask ^ (1ULL << op.j),
                   g + op.dg, w + op.dw, b + op.db, out);
    }
}

SymbolicExhaustionResult run_symbolic_exhaustion(int target_shift = 0) {
    SymbolicExhaustionResult out;

    for (int r = 0; r < 12; r += 2) {
        int half_par = (r % 4 == 2) ? 1 : 0;
        int64_t delta_48 = (7 * r * r) % 48 + 18;
        int64_t delta_1680 = 35 * delta_48;

        int64_t T_const = (7 * r * r) / 48;
        int64_t T_lin_k = (7 * r) / 2;
        Quad T_quad{
            21 * K0 * K0 + T_lin_k * K0 + T_const,
            21 * (2 * K0 + 1) + T_lin_k,
            42
        };

        Lin n_lin{12, r};
        Lin Z0{0, 0};

        for (int h = -9; h <= 9; ++h) {
            for (int b = -15; b <= 15; ++b) {
                for (int a2 = -16; a2 <= 16; ++a2) {
                    if ((a2 & 1) != half_par) continue;
                    for (int c2 = -16; c2 <= 16; ++c2) {
                        if ((c2 & 1) != half_par) continue;
                        int64_t Q = compute_Q(h, a2, b, c2);
                        if (48 * Q > delta_1680) continue;

                        std::vector<int> swaps = {-1};
                        if (48 * Q + 720 <= delta_1680) {
                            swaps.push_back(0);
                            swaps.push_back(1);
                            swaps.push_back(2);
                            swaps.push_back(3);
                        }

                        for (int swap_win : swaps) {
                            ++out.total_axis_candidates;
                            assert(std::abs(h) <= 7 && std::abs(b) <= 12 &&
                                   std::abs(a2) <= 12 && std::abs(c2) <= 12);

                            int64_t J = h - b + (a2 + c2) / 2;
                            int64_t v6 = -h + a2 + b + c2;
                            int64_t K6 = 6 * r + v6;
                            int64_t L6 = -2 * r - v6;
                            int64_t R6 = 2 * r - v6;

                            Lin S_cut{12, floor_div(K6, 6)};
                            Lin L_cut{-4, ceil_div(L6, 6)};
                            Lin R_cut{4, ceil_div(R6, 6)};

                            SymAxes ax = build_sym_axes(r, h, a2, b, c2, swap_win);

                            // Baseline white agreements
                            Quad Wp_q = union_count(ax.w_cols, ax.w_rows, S_cut, L_cut, Z0, R_cut);

                            // Baseline black agreements via half-turn + colour exchange
                            auto reflect_ivs = [&](const std::vector<std::pair<Lin, Lin>>& ivs) {
                                std::vector<std::pair<Lin, Lin>> res;
                                for (const auto& [lo, hi] : ivs) res.push_back({n_lin - hi, n_lin - lo});
                                return res;
                            };
                            Lin S_b = n_lin * 2 - 1 - S_cut;
                            Lin L_b = Lin{0, 1} - R_cut;
                            Lin e_b = Lin{0, 1};
                            Lin F_b = Lin{0, 1} - L_cut;
                            Quad Wm_q = union_count(reflect_ivs(ax.b_cols), reflect_ivs(ax.b_rows),
                                                    S_b, L_b, e_b, F_b);

                            Quad dp = Wp_q - T_quad;
                            Quad dm = Wm_q - T_quad;
                            if (dp.c != 0 || dm.c != 0)
                                throw std::runtime_error("Quadratic term did not cancel in baseline");
                            int64_t g0 = dp.b;
                            if (g0 + dm.b != 0)
                                throw std::runtime_error("Baseline slopes do not sum to zero");
                            int64_t w0 = dp.a - K0 * g0;
                            int64_t b0 = dm.a + K0 * g0;

                            // Free sums: |s - K| < 7
                            int64_t s_lo = floor_div(K6 - 42, 6) + 1;
                            int64_t s_hi = ceil_div(K6 + 42, 6) - 1;
                            // Free diffs: |rho - L0| < 3, |rho| < 48, |rho - R0| < 3
                            int64_t l_lo = floor_div(L6 - 18, 6) + 1;
                            int64_t l_hi = ceil_div(L6 + 18, 6) - 1;
                            int64_t r_lo = floor_div(R6 - 18, 6) + 1;
                            int64_t r_hi = ceil_div(R6 + 18, 6) - 1;

                            // Class 0: even sums + odd diffs; Class 1: odd sums + even diffs.
                            std::array<std::vector<Lin>, 2> f_sums, f_diffs;
                            std::array<std::vector<int>, 2> f_sbase, f_dbase;
                            std::array<std::vector<Triple>, 2> f_str, f_dtr;

                            for (int64_t sc = s_lo; sc <= s_hi; ++sc) {
                                Lin s{12, sc};
                                int cls = static_cast<int>(sc & 1); // 0 if even sum, 1 if odd sum
                                int sbase = (cmp_lin(s, S_cut) <= 0) ? 1 : 0;

                                std::vector<std::pair<Lin, Lin>> wr_j, br_j;
                                for (const auto& [y0, y1] : ax.w_rows) wr_j.push_back({s - y1, s - y0});
                                for (const auto& [y0, y1] : ax.b_rows) br_j.push_back({s - y1, s - y0});
                                auto wc = intersect_intervals(wr_j, ax.w_cols);
                                auto bc = intersect_intervals(br_j, ax.b_cols);

                                Lin j_L = ceil_div2_lin(s - L_cut);
                                Lin j_0 = ceil_div2_lin(s);
                                Lin j_R = ceil_div2_lin(s - R_cut);

                                std::vector<std::pair<Lin, Lin>> w_diff_j = {{j_R, j_0}, {j_L, n_lin}};
                                std::vector<std::pair<Lin, Lin>> b_diff_j = {{Z0, j_R}, {j_0, j_L}};

                                Lin cp = intersect_len(wc, w_diff_j);
                                Lin cm = intersect_len(bc, b_diff_j);
                                if (cp.s != cm.s)
                                    throw std::runtime_error("Sum eligible slopes disagree");

                                Triple tr;
                                if (sbase == 1) {
                                    tr = {-cp.s, -cp.c, cm.c};
                                } else {
                                    tr = {cp.s, cp.c, -cm.c};
                                }
                                f_sums[cls].push_back(s);
                                f_sbase[cls].push_back(sbase);
                                f_str[cls].push_back(tr);
                            }

                            auto add_free_diff = [&](const Lin& rho) {
                                int cls = (static_cast<int>(rho.c & 1) == 1) ? 0 : 1; // odd diff -> class 0
                                int dbase = (cmp_lin(rho, L_cut) < 0 ||
                                             (cmp_lin(Z0, rho) <= 0 && cmp_lin(rho, R_cut) < 0))
                                                ? 1
                                                : 0;
                                std::vector<std::pair<Lin, Lin>> wr_j, br_j;
                                for (const auto& [y0, y1] : ax.w_rows) wr_j.push_back({y0 - rho, y1 - rho});
                                for (const auto& [y0, y1] : ax.b_rows) br_j.push_back({y0 - rho, y1 - rho});
                                auto wc = intersect_intervals(wr_j, ax.w_cols);
                                auto bc = intersect_intervals(br_j, ax.b_cols);

                                Lin j_S = ceil_div2_lin(S_cut - rho);
                                std::vector<std::pair<Lin, Lin>> w_sum_j = {{Z0, j_S}};
                                std::vector<std::pair<Lin, Lin>> b_sum_j = {{j_S, n_lin}};

                                Lin dp_len = intersect_len(wc, w_sum_j);
                                Lin dm_len = intersect_len(bc, b_sum_j);
                                if (dp_len.s != dm_len.s)
                                    throw std::runtime_error("Diff eligible slopes disagree");

                                Triple tr;
                                if (dbase == 1) {
                                    tr = {-dp_len.s, -dp_len.c, dm_len.c};
                                } else {
                                    tr = {dp_len.s, dp_len.c, -dm_len.c};
                                }
                                f_diffs[cls].push_back(rho);
                                f_dbase[cls].push_back(dbase);
                                f_dtr[cls].push_back(tr);
                            };

                            for (int64_t dc = l_lo; dc <= l_hi; ++dc) add_free_diff(Lin{-4, dc});
                            for (int64_t dc = -47; dc <= 47; ++dc) add_free_diff(Lin{0, dc});
                            for (int64_t dc = r_lo; dc <= r_hi; ++dc) add_free_diff(Lin{4, dc});

                            // Precompute crossings per class
                            std::array<std::vector<std::vector<Cross>>, 2> sum_cross;
                            for (int cls = 0; cls < 2; ++cls) {
                                int ns = static_cast<int>(f_sums[cls].size());
                                int nd = static_cast<int>(f_diffs[cls].size());
                                assert(ns <= 7 && nd <= 63);
                                sum_cross[cls].resize(ns);
                                for (int si = 0; si < ns; ++si) {
                                    const Lin& s = f_sums[cls][si];
                                    for (int di = 0; di < nd; ++di) {
                                        const Lin& rho = f_diffs[cls][di];
                                        Lin num_j = s - 1 - rho;
                                        assert((num_j.s & 1) == 0 && (num_j.c & 1) == 0);
                                        Lin j_lin{num_j.s / 2, num_j.c / 2};
                                        Lin i_lin = j_lin + rho;
                                        if (cmp_lin(j_lin, Z0) < 0 || cmp_lin(j_lin, n_lin) >= 0 ||
                                            cmp_lin(i_lin, Z0) < 0 || cmp_lin(i_lin, n_lin) >= 0) {
                                            continue;
                                        }
                                        bool wr = in_intervals_lin(i_lin, ax.w_rows);
                                        bool wc_in = in_intervals_lin(j_lin, ax.w_cols);
                                        int64_t csgn = (f_sbase[cls][si] == f_dbase[cls][di]) ? 1 : -1;
                                        if (wr && wc_in) {
                                            sum_cross[cls][si].push_back({di, csgn, 0});
                                        } else if (!wr && !wc_in) {
                                            sum_cross[cls][si].push_back({di, 0, csgn});
                                        }
                                    }
                                }
                            }

                            // Pass 1: maximize F, F+w, F+b' over each class in Gray order
                            std::array<int64_t, 2> maxF{-1000000000LL, -1000000000LL};
                            std::array<int64_t, 2> maxFw{-1000000000LL, -1000000000LL};
                            std::array<int64_t, 2> maxFb{-1000000000LL, -1000000000LL};

                            for (int cls = 0; cls < 2; ++cls) {
                                int ns = static_cast<int>(f_sums[cls].size());
                                int nd = static_cast<int>(f_diffs[cls].size());
                                std::vector<Triple> dcur = f_dtr[cls];
                                int64_t sg = 0, sw = 0, sb = 0;
                                uint32_t total_steps = 1U << ns;
                                for (uint32_t step = 0; step < total_steps; ++step) {
                                    if (step > 0) {
                                        uint32_t cur_g = step ^ (step >> 1);
                                        uint32_t prev_g = (step - 1) ^ ((step - 1) >> 1);
                                        int bit = __builtin_ctz(cur_g ^ prev_g);
                                        int64_t sgn = (cur_g & (1U << bit)) ? 1 : -1;
                                        sg += sgn * f_str[cls][bit].g;
                                        sw += sgn * f_str[cls][bit].w;
                                        sb += sgn * f_str[cls][bit].b;
                                        for (const auto& cr : sum_cross[cls][bit]) {
                                            dcur[cr.d_idx].w += sgn * cr.dw;
                                            dcur[cr.d_idx].b += sgn * cr.db;
                                        }
                                    }
                                    int64_t fv = 3 * (sw + sb) - J * sg;
                                    int64_t fwv = 4 * sw + 3 * sb - J * sg;
                                    int64_t fbv = 3 * sw + 4 * sb - J * sg;
                                    for (int j = 0; j < nd; ++j) {
                                        int64_t df = 3 * (dcur[j].w + dcur[j].b) - J * dcur[j].g;
                                        int64_t dfw = df + dcur[j].w;
                                        int64_t dfb = df + dcur[j].b;
                                        if (df > 0) fv += df;
                                        if (dfw > 0) fwv += dfw;
                                        if (dfb > 0) fbv += dfb;
                                    }
                                    maxF[cls] = std::max(maxF[cls], fv);
                                    maxFw[cls] = std::max(maxFw[cls], fwv);
                                    maxFb[cls] = std::max(maxFb[cls], fbv);
                                }
                            }

                            int64_t F0 = 3 * (w0 + b0) - J * g0;
                            int64_t bnd = std::max((F0 + w0) + maxFw[0] + maxFw[1],
                                                   (F0 + b0) + maxFb[0] + maxFb[1]) +
                                          std::abs(J);
                            out.max_slope_bound = std::max(out.max_slope_bound, bnd);

                            // Pass 2: if F >= 6*target_shift is achievable, enumerate all affordable class states
                            int64_t F_req = 6 * target_shift;
                            if (F0 + maxF[0] + maxF[1] < F_req) continue;

                            std::array<std::vector<ClassRec>, 2> recs;
                            for (int cls = 0; cls < 2; ++cls) {
                                int64_t tau = F_req - F0 - maxF[1 - cls];
                                int ns = static_cast<int>(f_sums[cls].size());
                                int nd = static_cast<int>(f_diffs[cls].size());
                                std::vector<Triple> dcur = f_dtr[cls];
                                int64_t sg = 0, sw = 0, sb = 0;
                                uint32_t total_steps = 1U << ns;
                                for (uint32_t step = 0; step < total_steps; ++step) {
                                    uint32_t cur_g = step ^ (step >> 1);
                                    if (step > 0) {
                                        uint32_t prev_g = (step - 1) ^ ((step - 1) >> 1);
                                        int bit = __builtin_ctz(cur_g ^ prev_g);
                                        int64_t sgn = (cur_g & (1U << bit)) ? 1 : -1;
                                        sg += sgn * f_str[cls][bit].g;
                                        sw += sgn * f_str[cls][bit].w;
                                        sb += sgn * f_str[cls][bit].b;
                                        for (const auto& cr : sum_cross[cls][bit]) {
                                            dcur[cr.d_idx].w += sgn * cr.dw;
                                            dcur[cr.d_idx].b += sgn * cr.db;
                                        }
                                    }
                                    int64_t fmax = 3 * (sw + sb) - J * sg;
                                    for (int j = 0; j < nd; ++j) {
                                        int64_t df = 3 * (dcur[j].w + dcur[j].b) - J * dcur[j].g;
                                        if (df > 0) fmax += df;
                                    }
                                    int64_t slack = fmax - tau;
                                    if (slack < 0) continue;

                                    int64_t cg = sg, cw = sw, cb = sb;
                                    uint64_t dmask = 0;
                                    std::vector<BranchOpt> opts;
                                    for (int j = 0; j < nd; ++j) {
                                        int64_t df = 3 * (dcur[j].w + dcur[j].b) - J * dcur[j].g;
                                        if (df > 0) {
                                            cg += dcur[j].g;
                                            cw += dcur[j].w;
                                            cb += dcur[j].b;
                                            dmask |= (1ULL << j);
                                            if (df <= slack) {
                                                opts.push_back({j, df, -dcur[j].g, -dcur[j].w, -dcur[j].b});
                                            }
                                        } else if (df < 0) {
                                            if (-df <= slack) {
                                                opts.push_back({j, -df, dcur[j].g, dcur[j].w, dcur[j].b});
                                            }
                                        } else {
                                            opts.push_back({j, 0, dcur[j].g, dcur[j].w, dcur[j].b});
                                        }
                                    }
                                    branch_dfs(0, slack, opts, cur_g, dmask, cg, cw, cb, recs[cls]);
                                }
                                out.max_class_records = std::max(out.max_class_records,
                                                                 static_cast<int>(recs[cls].size()));
                            }

                            // Join class 0 and class 1 requiring g = 0 and w, b' >= target_shift
                            int E_val = compute_E(h, a2, b, c2, swap_win);
                            for (const auto& r0 : recs[0]) {
                                for (const auto& r1 : recs[1]) {
                                    if (g0 + r0.g + r1.g != 0) continue;
                                    int64_t w_tot = w0 + r0.w + r1.w;
                                    int64_t b_tot = b0 + r0.b + r1.b;
                                    if (w_tot < target_shift || b_tot < target_shift) continue;

                                    Rule rule;
                                    rule.r = r;
                                    rule.h = h;
                                    rule.a2 = a2;
                                    rule.b = b;
                                    rule.c2 = c2;
                                    rule.swap_win = swap_win;
                                    rule.E = E_val;
                                    rule.w_exc = static_cast<int>(w_tot);
                                    rule.b_exc = static_cast<int>(b_tot);
                                    rule.S_cut = S_cut;
                                    rule.L_cut = L_cut;
                                    rule.R_cut = R_cut;

                                    std::array<ClassRec, 2> pair_r = {r0, r1};
                                    for (int cls = 0; cls < 2; ++cls) {
                                        for (int si = 0; si < static_cast<int>(f_sums[cls].size()); ++si) {
                                            if (pair_r[cls].smask & (1U << si))
                                                rule.s_toggles.push_back(f_sums[cls][si]);
                                        }
                                        for (int di = 0; di < static_cast<int>(f_diffs[cls].size()); ++di) {
                                            if (pair_r[cls].dmask & (1ULL << di))
                                                rule.d_toggles.push_back(f_diffs[cls][di]);
                                        }
                                    }
                                    out.rules.push_back(std::move(rule));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    return out;
}

// ---------------------------------------------------------------------------
// Concrete board evaluation & normalization
// ---------------------------------------------------------------------------
inline bool is_in_norm_sum(int n, int s) { return std::abs(s - n) <= 4; }
inline bool is_in_norm_diff(int n, int rho) {
    return std::abs(rho) <= 4 || std::abs(3 * rho - n) <= 12 || std::abs(3 * rho + n) <= 12;
}
inline uint8_t ref_sum_bit(int n, int s) { return (s < n) ? 1 : 0; }
inline uint8_t ref_diff_bit(int n, int rho) {
    return (3 * rho < -n || (rho > 0 && 3 * rho < n)) ? 1 : 0;
}

struct NormTemplate {
    int h = 0, a2 = 0, b = 0, c2 = 0, swap_win = -1;
    std::vector<uint8_t> S_bits; // indexed by s in [0..2n-1], unused s=0 is 0
    std::vector<uint8_t> D_bits; // indexed by rho + (n-1) in [0..2n-2]
    auto operator<=>(const NormTemplate& o) const = default;
};

// Recount agreements cell-by-cell and verify normalization preserves agreement sets.
bool verify_and_normalize_board(int n, const IntAxes& ax,
                                const std::vector<uint8_t>& S_in,
                                const std::vector<uint8_t>& D_in,
                                std::vector<uint8_t>& S_norm,
                                std::vector<uint8_t>& D_norm,
                                int& out_wp, int& out_wm,
                                std::vector<int>* row_cnt = nullptr,
                                std::vector<int>* col_cnt = nullptr,
                                std::vector<int>* sum_cnt = nullptr,
                                std::vector<int>* diff_cnt = nullptr) {
    S_norm = S_in;
    D_norm = D_in;
    for (int s = 1; s <= 2 * n - 1; ++s) {
        if (!is_in_norm_sum(n, s)) S_norm[s] = ref_sum_bit(n, s);
    }
    for (int rho = -(n - 1); rho <= n - 1; ++rho) {
        if (!is_in_norm_diff(n, rho)) D_norm[rho + (n - 1)] = ref_diff_bit(n, rho);
    }

    if (row_cnt) row_cnt->assign(n, 0);
    if (col_cnt) col_cnt->assign(n, 0);
    if (sum_cnt) sum_cnt->assign(2 * n, 0);
    if (diff_cnt) diff_cnt->assign(2 * n - 1, 0);

    int wp = 0, wm = 0;
    for (int i = 0; i < n; ++i) {
        uint8_t rw = ax.is_w_row[i];
        const auto& cols = rw ? ax.w_cols : ax.b_cols;
        for (auto [c0, c1] : cols) {
            for (int j = c0; j < c1; ++j) {
                int s = i + j + 1;
                int d_idx = i - j + (n - 1);
                bool ok_in = (S_in[s] == rw && D_in[d_idx] == rw);
                bool ok_nm = (S_norm[s] == rw && D_norm[d_idx] == rw);
                if (ok_in != ok_nm) return false;
                if (ok_nm) {
                    if (rw) ++wp;
                    else ++wm;
                    if (row_cnt) ++(*row_cnt)[i];
                    if (col_cnt) ++(*col_cnt)[j];
                    if (sum_cnt) ++(*sum_cnt)[s];
                    if (diff_cnt) ++(*diff_cnt)[d_idx];
                }
            }
        }
    }
    out_wp = wp;
    out_wm = wm;
    return true;
}

bool evaluate_rule_on_board(const Rule& rule, int k,
                            NormTemplate& out_nt, int& out_wp, int& out_wm) {
    int n = 12 * k + rule.r;
    IntAxes ax = build_int_axes(n, rule.h, rule.a2, rule.b, rule.c2, rule.swap_win);
    std::vector<uint8_t> S_in(2 * n, 0), D_in(2 * n - 1, 0);

    int64_t sc = rule.S_cut.at(k);
    int64_t lc = rule.L_cut.at(k);
    int64_t rc = rule.R_cut.at(k);
    for (int s = 1; s <= 2 * n - 1; ++s) S_in[s] = (s <= sc) ? 1 : 0;
    for (int rho = -(n - 1); rho <= n - 1; ++rho) {
        D_in[rho + (n - 1)] = (rho < lc || (0 <= rho && rho < rc)) ? 1 : 0;
    }
    for (const auto& st : rule.s_toggles) {
        int s = static_cast<int>(st.at(k));
        if (1 <= s && s <= 2 * n - 1) S_in[s] ^= 1;
    }
    for (const auto& dt : rule.d_toggles) {
        int rho = static_cast<int>(dt.at(k));
        if (-(n - 1) <= rho && rho <= n - 1) D_in[rho + (n - 1)] ^= 1;
    }

    out_nt.h = rule.h;
    out_nt.a2 = rule.a2;
    out_nt.b = rule.b;
    out_nt.c2 = rule.c2;
    out_nt.swap_win = rule.swap_win;
    return verify_and_normalize_board(n, ax, S_in, D_in, out_nt.S_bits, out_nt.D_bits, out_wp, out_wm);
}

// ---------------------------------------------------------------------------
// Stage 3: Independent direct enumeration on all shorter even boards 12 <= n < 694
// ---------------------------------------------------------------------------
struct ShortBoardRec {
    uint32_t smask = 0;
    uint64_t dmask = 0;
    int dw = 0, db = 0;
};

struct ShortBranchOpt {
    int j = 0;
    int64_t cost = 0;
    int dw = 0, db = 0;
};

void short_branch_dfs(int idx, int64_t rem_slack,
                      const std::vector<ShortBranchOpt>& opts,
                      uint32_t smask, uint64_t dmask,
                      int dw, int db,
                      std::vector<ShortBoardRec>& out) {
    if (idx == static_cast<int>(opts.size())) {
        out.push_back({smask, dmask, dw, db});
        return;
    }
    short_branch_dfs(idx + 1, rem_slack, opts, smask, dmask, dw, db, out);
    const auto& op = opts[idx];
    if (rem_slack >= op.cost) {
        short_branch_dfs(idx + 1, rem_slack - op.cost, opts,
                         smask, dmask ^ (1ULL << op.j),
                         dw + op.dw, db + op.db, out);
    }
}

struct ShortBoardsResult {
    bool all_matched = true;
    bool all_norm_preserved = true;
    bool all_injective = true;
    int total_records = 0;
    int max_free_sums = 0;
    int max_free_diffs = 0;
    int mismatch_n = -1;
};

ShortBoardsResult verify_shorter_boards(const std::vector<Rule>& rules) {
    ShortBoardsResult res;
    std::array<std::vector<const Rule*>, 12> rules_by_r;
    for (const auto& rl : rules) rules_by_r[rl.r].push_back(&rl);

    for (int n = 12; n < 694; n += 2) {
        int r = n % 12;
        int k = n / 12;
        int64_t T = target_T(n);
        int e_max = n / 100;
        int half_par = (n % 4 == 2) ? 1 : 0;
        int64_t delta_48 = (7 * n * n) % 48 + 18;
        int64_t delta_1680_base = 35 * delta_48;

        // Build expected set from translated symbolic rules with 100E <= n
        std::set<NormTemplate> expected_set;
        for (const Rule* rl : rules_by_r[r]) {
            if (100 * rl->E > n) continue;
            NormTemplate nt;
            int wp = 0, wm = 0;
            bool ok = evaluate_rule_on_board(*rl, k, nt, wp, wm);
            if (!ok || wp != T + rl->w_exc || wm != T + rl->b_exc) {
                res.all_matched = false;
                res.mismatch_n = n;
            }
            expected_set.insert(std::move(nt));
        }

        // Direct independent search on board n
        struct FoundInfo {
            NormTemplate nt;
            int wp = 0, wm = 0;
            std::vector<int> row_cnt, col_cnt, sum_cnt, diff_cnt;
            IntAxes ax;
        };
        std::map<NormTemplate, FoundInfo> direct_map;

        // Enumerate lattice displacements with ||z||_1 <= e_max
        for (int h = -e_max; h <= e_max; ++h) {
            int rem_h = e_max - std::abs(h);
            for (int b = -rem_h; b <= rem_h; ++b) {
                int rem_hb = rem_h - std::abs(b);
                for (int a2 = -2 * rem_hb; a2 <= 2 * rem_hb; ++a2) {
                    if ((a2 & 1) != half_par) continue;
                    int rem_hba2 = 2 * rem_hb - std::abs(a2);
                    for (int c2 = -rem_hba2; c2 <= rem_hba2; ++c2) {
                        if ((c2 & 1) != half_par) continue;
                        int64_t Q = compute_Q(h, a2, b, c2);
                        if (48 * Q > delta_1680_base) continue;

                        for (int swap_win = -1; swap_win <= 3; ++swap_win) {
                            int M = (swap_win >= 0) ? 1 : 0;
                            int64_t delta_1680 = delta_1680_base - 48 * Q - 720 * M;
                            if (delta_1680 < 0) continue;
                            int E_val = compute_E(h, a2, b, c2, swap_win);
                            if (E_val > e_max) continue;

                            IntAxes ax = build_int_axes(n, h, a2, b, c2, swap_win);
                            int64_t J = h - b + (a2 + c2) / 2;
                            int64_t Z = n + a2 - c2;
                            int64_t pw = Z - 2 * J;
                            int64_t pb = Z + 2 * J;
                            int64_t rhs_force = Z * delta_1680;

                            // Line states: -1 = FREE, 0 = BLACK, 1 = WHITE
                            // Sums s in [1..2n-1], diffs rho in [-(n-1)..n-1] stored at rho + n in [1..2n-1]
                            std::vector<int8_t> s_st(2 * n, -1);
                            std::vector<int8_t> d_st(2 * n, -1);

                            // Prefix sum arrays by parity p in {0, 1}, length n + 1
                            // For parity p, index idx = (val - p) / 2 in [0..n-1].
                            std::array<std::vector<int>, 2> sp_cw, sp_fw, sp_cb, sp_fb;
                            std::array<std::vector<int>, 2> dp_cw, dp_fw, dp_cb, dp_fb;
                            for (int p = 0; p < 2; ++p) {
                                sp_cw[p].assign(n + 1, 0); sp_fw[p].assign(n + 1, 0);
                                sp_cb[p].assign(n + 1, 0); sp_fb[p].assign(n + 1, 0);
                                dp_cw[p].assign(n + 1, 0); dp_fw[p].assign(n + 1, 0);
                                dp_cb[p].assign(n + 1, 0); dp_fb[p].assign(n + 1, 0);
                            }

                            auto rebuild_pref = [&](const std::vector<int8_t>& st,
                                                    std::array<std::vector<int>, 2>& p_cw,
                                                    std::array<std::vector<int>, 2>& p_fw,
                                                    std::array<std::vector<int>, 2>& p_cb,
                                                    std::array<std::vector<int>, 2>& p_fb) {
                                for (int p = 0; p < 2; ++p) {
                                    p_cw[p][0] = p_fw[p][0] = p_cb[p][0] = p_fb[p][0] = 0;
                                    for (int idx = 0; idx < n; ++idx) {
                                        int val = 2 * idx + p;
                                        int cw = 0, fw = 0, cb = 0, fb = 0;
                                        if (val >= 1 && val <= 2 * n - 1) {
                                            int8_t v = st[val];
                                            if (v == 1) { cw = 1; fw = 1; }
                                            else if (v == 0) { cb = 1; fb = 1; }
                                            else { cw = 1; cb = 1; }
                                        }
                                        p_cw[p][idx + 1] = p_cw[p][idx] + cw;
                                        p_fw[p][idx + 1] = p_fw[p][idx] + fw;
                                        p_cb[p][idx + 1] = p_cb[p][idx] + cb;
                                        p_fb[p][idx + 1] = p_fb[p][idx] + fb;
                                    }
                                }
                            };

                            auto query_sum_line = [&](int s, int& ap, int& bp, int& am, int& bm) {
                                ap = bp = am = bm = 0;
                                int p = (s - 1) & 1; // parity of rho = s - 1 - 2j (same as rho + n)
                                for (auto [r0, r1] : ax.w_rows) {
                                    int jl0 = s - r1, jl1 = s - r0;
                                    for (auto [c0, c1] : ax.w_cols) {
                                        int j1 = std::max(jl0, c0);
                                        int j2 = std::min(jl1, c1);
                                        if (j1 >= j2) continue;
                                        int r_lo = s - 1 + n - 2 * (j2 - 1);
                                        int r_hi = s - 1 + n - 2 * j1;
                                        int ilo = (r_lo - p) / 2;
                                        int ihi = (r_hi - p) / 2;
                                        ap += dp_cw[p][ihi + 1] - dp_cw[p][ilo];
                                        bp += dp_fw[p][ihi + 1] - dp_fw[p][ilo];
                                    }
                                }
                                for (auto [r0, r1] : ax.b_rows) {
                                    int jl0 = s - r1, jl1 = s - r0;
                                    for (auto [c0, c1] : ax.b_cols) {
                                        int j1 = std::max(jl0, c0);
                                        int j2 = std::min(jl1, c1);
                                        if (j1 >= j2) continue;
                                        int r_lo = s - 1 + n - 2 * (j2 - 1);
                                        int r_hi = s - 1 + n - 2 * j1;
                                        int ilo = (r_lo - p) / 2;
                                        int ihi = (r_hi - p) / 2;
                                        am += dp_cb[p][ihi + 1] - dp_cb[p][ilo];
                                        bm += dp_fb[p][ihi + 1] - dp_fb[p][ilo];
                                    }
                                }
                            };

                            auto query_diff_line = [&](int rho, int& ap, int& bp, int& am, int& bm) {
                                ap = bp = am = bm = 0;
                                int p = (rho + n + 1) & 1; // parity of s = 2j + rho + 1
                                for (auto [r0, r1] : ax.w_rows) {
                                    int jl0 = r0 - rho, jl1 = r1 - rho;
                                    for (auto [c0, c1] : ax.w_cols) {
                                        int j1 = std::max(jl0, c0);
                                        int j2 = std::min(jl1, c1);
                                        if (j1 >= j2) continue;
                                        int s_lo = 2 * j1 + rho + 1;
                                        int s_hi = 2 * (j2 - 1) + rho + 1;
                                        int ilo = (s_lo - p) / 2;
                                        int ihi = (s_hi - p) / 2;
                                        ap += sp_cw[p][ihi + 1] - sp_cw[p][ilo];
                                        bp += sp_fw[p][ihi + 1] - sp_fw[p][ilo];
                                    }
                                }
                                for (auto [r0, r1] : ax.b_rows) {
                                    int jl0 = r0 - rho, jl1 = r1 - rho;
                                    for (auto [c0, c1] : ax.b_cols) {
                                        int j1 = std::max(jl0, c0);
                                        int j2 = std::min(jl1, c1);
                                        if (j1 >= j2) continue;
                                        int s_lo = 2 * j1 + rho + 1;
                                        int s_hi = 2 * (j2 - 1) + rho + 1;
                                        int ilo = (s_lo - p) / 2;
                                        int ihi = (s_hi - p) / 2;
                                        am += sp_cb[p][ihi + 1] - sp_cb[p][ilo];
                                        bm += sp_fb[p][ihi + 1] - sp_fb[p][ilo];
                                    }
                                }
                            };

                            // Iterative synchronous forcing until convergence
                            rebuild_pref(d_st, dp_cw, dp_fw, dp_cb, dp_fb);
                            rebuild_pref(s_st, sp_cw, sp_fw, sp_cb, sp_fb);
                            bool impossible = false;
                            while (!impossible) {
                                bool changed = false;
                                // Pass on free sums
                                bool s_changed = false;
                                for (int s = 1; s <= 2 * n - 1; ++s) {
                                    if (s_st[s] != -1) continue;
                                    int ap, bp, am, bm;
                                    query_sum_line(s, ap, bp, am, bm);
                                    bool force_w = (840 * (pw * bp - pb * am) > rhs_force);
                                    bool force_b = (840 * (pb * bm - pw * ap) > rhs_force);
                                    if (force_w && force_b) { impossible = true; break; }
                                    if (force_w) { s_st[s] = 1; s_changed = true; }
                                    else if (force_b) { s_st[s] = 0; s_changed = true; }
                                    else if (am == 0) { s_st[s] = 1; s_changed = true; }
                                    else if (ap == 0) { s_st[s] = 0; s_changed = true; }
                                }
                                if (impossible) break;
                                if (s_changed) {
                                    rebuild_pref(s_st, sp_cw, sp_fw, sp_cb, sp_fb);
                                    changed = true;
                                }
                                // Pass on free diffs
                                bool d_changed = false;
                                for (int rho = -(n - 1); rho <= n - 1; ++rho) {
                                    if (d_st[rho + n] != -1) continue;
                                    int ap, bp, am, bm;
                                    query_diff_line(rho, ap, bp, am, bm);
                                    bool force_w = (840 * (pw * bp - pb * am) > rhs_force);
                                    bool force_b = (840 * (pb * bm - pw * ap) > rhs_force);
                                    if (force_w && force_b) { impossible = true; break; }
                                    if (force_w) { d_st[rho + n] = 1; d_changed = true; }
                                    else if (force_b) { d_st[rho + n] = 0; d_changed = true; }
                                    else if (am == 0) { d_st[rho + n] = 1; d_changed = true; }
                                    else if (ap == 0) { d_st[rho + n] = 0; d_changed = true; }
                                }
                                if (impossible) break;
                                if (d_changed) {
                                    rebuild_pref(d_st, dp_cw, dp_fw, dp_cb, dp_fb);
                                    changed = true;
                                }
                                if (!changed) break;
                            }
                            if (impossible) continue;

                            // Compute fixed-fixed agreements in O(n)
                            int Wp_fix = 0, Wm_fix = 0;
                            for (int s = 1; s <= 2 * n - 1; ++s) {
                                if (s_st[s] == -1) continue;
                                int ap, bp, am, bm;
                                query_sum_line(s, ap, bp, am, bm);
                                if (s_st[s] == 1) Wp_fix += bp;
                                else Wm_fix += bm;
                            }

                            // Collect remaining free lines by parity class:
                            // Class 0 = even sums + odd diffs; Class 1 = odd sums + even diffs.
                            std::array<std::vector<int>, 2> fs, fd;
                            std::array<std::vector<int>, 2> sw_fix, sb_fix, dw_fix, db_fix;
                            for (int s = 1; s <= 2 * n - 1; ++s) {
                                if (s_st[s] != -1) continue;
                                int cls = s & 1;
                                int ap, bp, am, bm;
                                query_sum_line(s, ap, bp, am, bm);
                                fs[cls].push_back(s);
                                sw_fix[cls].push_back(bp);
                                sb_fix[cls].push_back(bm);
                            }
                            for (int rho = -(n - 1); rho <= n - 1; ++rho) {
                                if (d_st[rho + n] != -1) continue;
                                int cls = (((rho + n) & 1) == 1) ? 0 : 1;
                                int ap, bp, am, bm;
                                query_diff_line(rho, ap, bp, am, bm);
                                fd[cls].push_back(rho);
                                dw_fix[cls].push_back(bp);
                                db_fix[cls].push_back(bm);
                            }

                            for (int cls = 0; cls < 2; ++cls) {
                                res.max_free_sums = std::max(res.max_free_sums, static_cast<int>(fs[cls].size()));
                                res.max_free_diffs = std::max(res.max_free_diffs, static_cast<int>(fd[cls].size()));
                                assert(fs[cls].size() <= 14 && fd[cls].size() <= 63);
                            }

                            // Precompute crossings in each class: cross[cls][si][di] in {-1(black), 0, +1(white)}
                            std::array<std::vector<std::vector<int8_t>>, 2> crs;
                            for (int cls = 0; cls < 2; ++cls) {
                                int ns = static_cast<int>(fs[cls].size());
                                int nd = static_cast<int>(fd[cls].size());
                                crs[cls].assign(ns, std::vector<int8_t>(nd, 0));
                                for (int si = 0; si < ns; ++si) {
                                    int s = fs[cls][si];
                                    for (int di = 0; di < nd; ++di) {
                                        int rho = fd[cls][di];
                                        int num_j = s - 1 - rho;
                                        assert((num_j & 1) == 0);
                                        int j = num_j / 2;
                                        int i = j + rho;
                                        if (i >= 0 && i < n && j >= 0 && j < n) {
                                            if (ax.is_w_row[i] && ax.is_w_col[j]) crs[cls][si][di] = 1;
                                            else if (!ax.is_w_row[i] && !ax.is_w_col[j]) crs[cls][si][di] = -1;
                                        }
                                    }
                                }
                            }

                            int64_t S_fix = pw * Wp_fix + pb * Wm_fix;
                            int64_t S_req = 2 * Z * T;
                            std::array<int64_t, 2> M_S{-1, -1};

                            // Pass 1: max weighted score per parity class
                            for (int cls = 0; cls < 2; ++cls) {
                                int ns = static_cast<int>(fs[cls].size());
                                int nd = static_cast<int>(fd[cls].size());
                                uint32_t total_m = 1U << ns;
                                int64_t best = -1;
                                for (uint32_t sm = 0; sm < total_m; ++sm) {
                                    int bw = 0, bb = 0;
                                    for (int si = 0; si < ns; ++si) {
                                        if (sm & (1U << si)) bw += sw_fix[cls][si];
                                        else bb += sb_fix[cls][si];
                                    }
                                    int64_t sc = pw * bw + pb * bb;
                                    for (int di = 0; di < nd; ++di) {
                                        int w1 = dw_fix[cls][di];
                                        int b0 = db_fix[cls][di];
                                        for (int si = 0; si < ns; ++si) {
                                            int8_t c = crs[cls][si][di];
                                            if (c == 1 && (sm & (1U << si))) ++w1;
                                            else if (c == -1 && !(sm & (1U << si))) ++b0;
                                        }
                                        sc += std::max(pw * w1, pb * b0);
                                    }
                                    if (sc > best) best = sc;
                                }
                                M_S[cls] = best;
                            }

                            if (S_fix + M_S[0] + M_S[1] < S_req) continue;

                            // Pass 2: branch within slack for each class
                            std::array<std::vector<ShortBoardRec>, 2> crecs;
                            for (int cls = 0; cls < 2; ++cls) {
                                int64_t tau = S_req - S_fix - M_S[1 - cls];
                                int ns = static_cast<int>(fs[cls].size());
                                int nd = static_cast<int>(fd[cls].size());
                                uint32_t total_m = 1U << ns;
                                for (uint32_t sm = 0; sm < total_m; ++sm) {
                                    int bw = 0, bb = 0;
                                    for (int si = 0; si < ns; ++si) {
                                        if (sm & (1U << si)) bw += sw_fix[cls][si];
                                        else bb += sb_fix[cls][si];
                                    }
                                    int64_t smax = pw * bw + pb * bb;
                                    std::vector<int> w1v(nd), b0v(nd);
                                    for (int di = 0; di < nd; ++di) {
                                        int w1 = dw_fix[cls][di];
                                        int b0 = db_fix[cls][di];
                                        for (int si = 0; si < ns; ++si) {
                                            int8_t c = crs[cls][si][di];
                                            if (c == 1 && (sm & (1U << si))) ++w1;
                                            else if (c == -1 && !(sm & (1U << si))) ++b0;
                                        }
                                        w1v[di] = w1;
                                        b0v[di] = b0;
                                        smax += std::max(pw * w1, pb * b0);
                                    }
                                    int64_t slack = smax - tau;
                                    if (slack < 0) continue;

                                    int cw = bw, cb = bb;
                                    uint64_t dm = 0;
                                    std::vector<ShortBranchOpt> opts;
                                    for (int di = 0; di < nd; ++di) {
                                        int64_t s1 = pw * w1v[di];
                                        int64_t s0 = pb * b0v[di];
                                        if (s1 > s0) {
                                            cw += w1v[di];
                                            dm |= (1ULL << di);
                                            int64_t cost = s1 - s0;
                                            if (cost <= slack)
                                                opts.push_back({di, cost, -w1v[di], b0v[di]});
                                        } else if (s0 > s1) {
                                            cb += b0v[di];
                                            int64_t cost = s0 - s1;
                                            if (cost <= slack)
                                                opts.push_back({di, cost, w1v[di], -b0v[di]});
                                        } else {
                                            cb += b0v[di];
                                            opts.push_back({di, 0, w1v[di], -b0v[di]});
                                        }
                                    }
                                    short_branch_dfs(0, slack, opts, sm, dm, cw, cb, crecs[cls]);
                                }
                            }

                            // Join class 0 and class 1 and verify cell-by-cell
                            for (const auto& r0 : crecs[0]) {
                                for (const auto& r1 : crecs[1]) {
                                    int wp_est = Wp_fix + r0.dw + r1.dw;
                                    int wm_est = Wm_fix + r0.db + r1.db;
                                    if (wp_est < T || wm_est < T) continue;

                                    std::vector<uint8_t> S_in(2 * n, 0), D_in(2 * n - 1, 0);
                                    for (int s = 1; s <= 2 * n - 1; ++s) {
                                        if (s_st[s] != -1) S_in[s] = static_cast<uint8_t>(s_st[s]);
                                    }
                                    for (int rho = -(n - 1); rho <= n - 1; ++rho) {
                                        if (d_st[rho + n] != -1)
                                            D_in[rho + (n - 1)] = static_cast<uint8_t>(d_st[rho + n]);
                                    }
                                    std::array<ShortBoardRec, 2> pr = {r0, r1};
                                    for (int cls = 0; cls < 2; ++cls) {
                                        for (int si = 0; si < static_cast<int>(fs[cls].size()); ++si) {
                                            S_in[fs[cls][si]] = (pr[cls].smask & (1U << si)) ? 1 : 0;
                                        }
                                        for (int di = 0; di < static_cast<int>(fd[cls].size()); ++di) {
                                            D_in[fd[cls][di] + (n - 1)] =
                                                (pr[cls].dmask & (1ULL << di)) ? 1 : 0;
                                        }
                                    }

                                    FoundInfo info;
                                    info.nt.h = h;
                                    info.nt.a2 = a2;
                                    info.nt.b = b;
                                    info.nt.c2 = c2;
                                    info.nt.swap_win = swap_win;
                                    info.ax = ax;
                                    bool norm_ok = verify_and_normalize_board(
                                        n, ax, S_in, D_in, info.nt.S_bits, info.nt.D_bits,
                                        info.wp, info.wm,
                                        &info.row_cnt, &info.col_cnt, &info.sum_cnt, &info.diff_cnt);
                                    if (!norm_ok || info.wp != wp_est || info.wm != wm_est) {
                                        res.all_norm_preserved = false;
                                    }
                                    direct_map.try_emplace(info.nt, std::move(info));
                                }
                            }
                        }
                    }
                }
            }
        }

        res.total_records += static_cast<int>(direct_map.size());

        // Compare exact set of normalized templates against translated symbolic rules
        std::set<NormTemplate> direct_set;
        for (const auto& [nt, _] : direct_map) direct_set.insert(nt);
        if (direct_set != expected_set) {
            res.all_matched = false;
            if (res.mismatch_n == -1) res.mismatch_n = n;
        }

        // Check injectivity occupant counts after optional surplus deletion (Section 4.4)
        if (!direct_map.empty()) {
            std::vector<uint8_t> s_seen(2 * n, 0), d_seen(2 * n - 1, 0);
            for (const auto& [nt, _] : direct_map) {
                for (int s = 1; s <= 2 * n - 1; ++s) s_seen[s] |= (1U << nt.S_bits[s]);
                for (int d = 0; d < 2 * n - 1; ++d) d_seen[d] |= (1U << nt.D_bits[d]);
            }
            for (const auto& [nt, info] : direct_map) {
                int req_w = (info.wp > T) ? 2 : 1;
                int req_b = (info.wm > T) ? 2 : 1;
                for (int i = 0; i < n; ++i) {
                    int req = info.ax.is_w_row[i] ? req_w : req_b;
                    if (info.row_cnt[i] < req) res.all_injective = false;
                }
                for (int j = 0; j < n; ++j) {
                    int req = info.ax.is_w_col[j] ? req_w : req_b;
                    if (info.col_cnt[j] < req) res.all_injective = false;
                }
                for (int s = 1; s <= 2 * n - 1; ++s) {
                    if (s == n || s_seen[s] == 3) {
                        int req = nt.S_bits[s] ? req_w : req_b;
                        if (info.sum_cnt[s] < req) res.all_injective = false;
                    }
                }
                for (int rho = -(n - 1); rho <= n - 1; ++rho) {
                    int d = rho + (n - 1);
                    if (rho == 0 || d_seen[d] == 3) {
                        int req = nt.D_bits[d] ? req_w : req_b;
                        if (info.diff_cnt[d] < req) res.all_injective = false;
                    }
                }
            }
        }
    }
    return res;
}

// ---------------------------------------------------------------------------
// Direct enumeration for n = 4 and n = 8 (Section 4.4)
// ---------------------------------------------------------------------------
std::pair<int, int> count_small_local(int n) {
    assert(n == 4 || n == 8);
    int T = static_cast<int>(target_T(n));
    IntAxes ax = build_int_axes(n, 0, 0, 0, 0, -1);
    std::vector<std::pair<int, int>> wc, bc;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            if (ax.is_w_row[i] && ax.is_w_col[j]) wc.push_back({i, j});
            else if (!ax.is_w_row[i] && !ax.is_w_col[j]) bc.push_back({i, j});
        }
    int nw = static_cast<int>(wc.size());
    int nb = static_cast<int>(bc.size());
    std::vector<uint32_t> atk(nw, 0);
    for (int wi = 0; wi < nw; ++wi) {
        for (int bi = 0; bi < nb; ++bi) {
            if (wc[wi].first + wc[wi].second == bc[bi].first + bc[bi].second ||
                wc[wi].first - wc[wi].second == bc[bi].first - bc[bi].second) {
                atk[wi] |= (1U << bi);
            }
        }
    }

    auto transform_board = [n](uint64_t mask, int sym) -> uint64_t {
        uint64_t out = 0;
        for (int idx = 0; idx < n * n; ++idx) {
            if (!(mask & (1ULL << idx))) continue;
            int r = idx / n, c = idx % n;
            if (sym & 1) r = n - 1 - r;
            if (sym & 2) c = n - 1 - c;
            if (sym & 4) std::swap(r, c);
            out |= (1ULL << (r * n + c));
        }
        return out;
    };

    int orient_cnt = 0;
    std::set<std::pair<uint64_t, uint64_t>> sym_set;
    uint32_t all_b = (1U << nb) - 1U;

    auto rec_b = [&](auto& self, int pos, int need, uint32_t avail,
                     uint64_t w_board, uint64_t b_board) -> void {
        if (need == 0) {
            ++orient_cnt;
            for (int sym = 0; sym < 8; ++sym) {
                sym_set.insert({transform_board(w_board, sym), transform_board(b_board, sym)});
            }
            return;
        }
        if (pos == nb || __builtin_popcount(avail >> pos) < need) return;
        if (avail & (1U << pos)) {
            int r = bc[pos].first, c = bc[pos].second;
            self(self, pos + 1, need - 1, avail, w_board, b_board | (1ULL << (r * n + c)));
        }
        self(self, pos + 1, need, avail, w_board, b_board);
    };

    auto rec_w = [&](auto& self, int pos, int need, uint32_t killed, uint64_t w_board) -> void {
        if (need == 0) {
            uint32_t avail = all_b & ~killed;
            if (__builtin_popcount(avail) >= T) {
                rec_b(rec_b, 0, T, avail, w_board, 0ULL);
            }
            return;
        }
        if (pos == nw || (nw - pos) < need) return;
        int r = wc[pos].first, c = wc[pos].second;
        self(self, pos + 1, need - 1, killed | atk[pos], w_board | (1ULL << (r * n + c)));
        self(self, pos + 1, need, killed, w_board);
    };

    rec_w(rec_w, 0, T, 0U, 0ULL);
    return {orient_cnt, static_cast<int>(sym_set.size())};
}

// ---------------------------------------------------------------------------
// Census / sharp threshold checker (parameterized for negative control!)
// ---------------------------------------------------------------------------
struct CensusCheckResult {
    bool table1_ok = true;
    bool polys_ok = true;
    bool threshold_ok = true;
    int64_t count_at_694 = 0;
    int64_t eventual_at_694 = 0;
    int max_E = 0;
    int interchange_count = 0;
    std::array<int, 6> first_full_side{};
};

CensusCheckResult check_census_and_threshold(const std::vector<Rule>& rules,
                                             int claimed_threshold_side) {
    CensusCheckResult res;

    // Expected Table 1 values (r = 0, 2, 4, 6, 8, 10)
    const std::array<int, 6> exp_axes = {1, 28, 17, 8, 15, 30};
    const std::array<int, 6> exp_TT = {4, 80, 32, 20, 34, 94};
    const std::array<int, 6> exp_T1T = {0, 8, 0, 0, 1, 4};

    // Expected polynomials A_r(X) and B_r(X) from Section 4.4
    const std::array<std::map<int, int>, 6> exp_A = {{
        {{0, 4}},
        {{1, 40}, {2, 28}, {3, 10}, {4, 2}},
        {{0, 16}, {1, 4}, {2, 4}, {3, 4}, {4, 2}, {5, 2}},
        {{1, 10}, {2, 6}, {3, 4}},
        {{0, 16}, {1, 6}, {2, 8}, {3, 4}},
        {{1, 40}, {2, 32}, {3, 10}, {4, 4}, {5, 6}, {7, 2}}
    }};
    const std::array<std::map<int, int>, 6> exp_B = {{
        {},
        {{2, 4}, {3, 2}, {5, 2}},
        {},
        {},
        {{5, 1}},
        {{2, 2}, {3, 2}}
    }};
    const std::array<int, 6> exp_first = {12, 506, 508, 306, 500, 706};

    std::array<std::set<std::tuple<int, int, int, int, int>>, 6> axes_by_r;
    std::array<int, 6> got_TT{}, got_T1T{}, got_TT1{};
    std::array<std::map<int, int>, 6> got_A, got_B;

    int e7_count = 0;
    bool e7_displacements_ok = true;
    int ic_H = 0, ic_B = 0;
    bool ic_only_r2_bal = true;

    for (const auto& rl : rules) {
        int ri = rl.r / 2;
        axes_by_r[ri].insert({rl.h, rl.a2, rl.b, rl.c2, rl.swap_win});
        res.max_E = std::max(res.max_E, rl.E);
        if (rl.swap_win >= 0) {
            ++res.interchange_count;
            if (rl.r != 2 || rl.w_exc != 0 || rl.b_exc != 0) ic_only_r2_bal = false;
            if (rl.swap_win == 0) ++ic_H;
            else if (rl.swap_win == 2) ++ic_B;
            else ic_only_r2_bal = false;
        }
        if (rl.E == 7) {
            ++e7_count;
            bool match_p = (rl.r == 10 && rl.swap_win == -1 && rl.w_exc == 0 && rl.b_exc == 0 &&
                            ((rl.h == -1 && rl.a2 == 3 && rl.b == 3 && rl.c2 == 3) ||
                             (rl.h == 1 && rl.a2 == -3 && rl.b == -3 && rl.c2 == -3)));
            if (!match_p) e7_displacements_ok = false;
        }
        if (rl.w_exc == 0 && rl.b_exc == 0) {
            ++got_TT[ri];
            ++got_A[ri][rl.E];
        } else if (rl.w_exc == 1 && rl.b_exc == 0) {
            ++got_T1T[ri];
            ++got_B[ri][rl.E];
        } else if (rl.w_exc == 0 && rl.b_exc == 1) {
            ++got_TT1[ri];
        } else {
            res.table1_ok = false;
        }
    }

    for (int ri = 0; ri < 6; ++ri) {
        if (static_cast<int>(axes_by_r[ri].size()) != exp_axes[ri] ||
            got_TT[ri] != exp_TT[ri] ||
            got_T1T[ri] != exp_T1T[ri] ||
            got_TT1[ri] != exp_T1T[ri]) {
            res.table1_ok = false;
        }
        if (got_A[ri] != exp_A[ri] || got_B[ri] != exp_B[ri]) {
            res.polys_ok = false;
        }
        int max_er = 0;
        for (const auto& [e, _] : got_A[ri]) max_er = std::max(max_er, e);
        for (const auto& [e, _] : got_B[ri]) max_er = std::max(max_er, e);
        int n_first = std::max(12, 100 * max_er);
        while (n_first % 12 != 2 * ri) ++n_first;
        res.first_full_side[ri] = n_first;
        if (n_first != exp_first[ri]) res.polys_ok = false;
    }
    if (res.max_E != 7 || e7_count != 2 || !e7_displacements_ok ||
        res.interchange_count != 4 || ic_H != 2 || ic_B != 2 || !ic_only_r2_bal) {
        res.polys_ok = false;
    }

    // Evaluate local labelled count vs eventual formula at any even n >= 12
    auto local_count = [&](int n) -> int64_t {
        int ri = (n % 12) / 2;
        int64_t T = target_T(n);
        int64_t a0 = 0, b0 = 0;
        for (const auto& [e, cnt] : got_A[ri]) if (100 * e <= n) a0 += cnt;
        for (const auto& [e, cnt] : got_B[ri]) if (100 * e <= n) b0 += cnt;
        return 8 * (a0 + 2 * b0 * (T + 1));
    };
    auto eventual_count = [&](int n) -> int64_t {
        int ri = (n % 12) / 2;
        int64_t T = target_T(n);
        return 8 * (static_cast<int64_t>(got_TT[ri]) + 2 * static_cast<int64_t>(got_T1T[ri]) * (T + 1));
    };

    res.count_at_694 = local_count(694);
    res.eventual_at_694 = eventual_count(694);

    // Check sharp threshold: agrees for all even n >= claimed_threshold_side (up to 1000,
    // and monotonically forever since 100*max_E = 700), and disagrees at claimed_threshold_side - 2.
    bool agrees_from_thr = true;
    for (int n = claimed_threshold_side; n <= 1000; n += 2) {
        if (local_count(n) != eventual_count(n)) agrees_from_thr = false;
    }
    bool disagrees_below = (local_count(claimed_threshold_side - 2) !=
                            eventual_count(claimed_threshold_side - 2));
    res.threshold_ok = agrees_from_thr && disagrees_below;
    return res;
}

} // namespace

int main() {
    try {
        // -------------------------------------------------------------------
        // 1. Proposition 3.1 exact quadratic forms & inverse N
        // -------------------------------------------------------------------
        auto qf = check_quadratic_forms(9);
        bool stage1_ok = qf.inverse_ok && qf.j_bound_ok && qf.sylvester_ok;
        std::cout << "[Stage 1] Quadratic forms & N^{-1}: "
                  << (stage1_ok ? "OK" : "FAIL")
                  << " (minors positive: " << qf.minors_positive << "/" << qf.minors_checked << ")\n";

        // -------------------------------------------------------------------
        // 2. Symbolic exhaustion across all 6 even residues (k >= 57, n >= 694)
        // -------------------------------------------------------------------
        auto sym = run_symbolic_exhaustion(0);
        int num_rules = static_cast<int>(sym.rules.size());
        int num_templates = 2 * num_rules;
        bool sym_counts_ok = (sym.total_axis_candidates == 1751) &&
                             (sym.max_slope_bound <= 53) &&
                             (num_rules == 290) &&
                             (num_templates == 580);

        // Verify Section 1's explicit example (r=2, z=(0,1/2,1,1/2), swap H, balanced)
        bool sec1_example_found = false;
        for (const auto& rl : sym.rules) {
            if (rl.r == 2 && rl.h == 0 && rl.a2 == 1 && rl.b == 1 && rl.c2 == 1 &&
                rl.swap_win == 0 && rl.w_exc == 0 && rl.b_exc == 0) {
                sec1_example_found = true;
            }
        }

        // Census, Table 1, A_r(X), B_r(X), and sharp threshold at side 696
        auto cen = check_census_and_threshold(sym.rules, 696);
        bool stage2_ok = sym_counts_ok && sec1_example_found &&
                         cen.table1_ok && cen.polys_ok && cen.threshold_ok &&
                         (cen.count_at_694 == 4496032) &&
                         (cen.eventual_at_694 - cen.count_at_694 == 16);

        std::cout << "[Stage 2] Symbolic exhaustion: "
                  << (stage2_ok ? "OK" : "FAIL")
                  << " (axis_candidates=" << sym.total_axis_candidates
                  << ", max_slope_bound=" << sym.max_slope_bound
                  << ", max_class_records=" << sym.max_class_records
                  << ", rules=" << num_rules
                  << ", templates=" << num_templates
                  << ", count_694=" << cen.count_at_694
                  << ", shortfall_694=" << (cen.eventual_at_694 - cen.count_at_694) << ")\n";

        // -------------------------------------------------------------------
        // 3. Direct cell-by-cell recount of all 580 templates (k = 58, 59) + n = 694
        // -------------------------------------------------------------------
        bool direct_580_ok = true;
        int direct_580_checked = 0;
        for (int k : {58, 59}) {
            for (const auto& rl : sym.rules) {
                NormTemplate nt;
                int wp = 0, wm = 0;
                int n = 12 * k + rl.r;
                int64_t T = target_T(n);
                bool ok = evaluate_rule_on_board(rl, k, nt, wp, wm);
                if (!ok || wp != T + rl.w_exc || wm != T + rl.b_exc) direct_580_ok = false;
                ++direct_580_checked;
            }
        }
        // Also directly recount qualifying rules at n = 694 (k = 57, r = 10)
        int direct_694_rules = 0;
        for (const auto& rl : sym.rules) {
            if (rl.r == 10 && 100 * rl.E <= 694) {
                NormTemplate nt;
                int wp = 0, wm = 0;
                int64_t T = target_T(694);
                bool ok = evaluate_rule_on_board(rl, 57, nt, wp, wm);
                if (!ok || wp != T + rl.w_exc || wm != T + rl.b_exc) direct_580_ok = false;
                ++direct_694_rules;
            }
        }
        if (direct_694_rules != 100) direct_580_ok = false; // 102 minus the 2 rules with E = 7
        std::cout << "[Stage 3] Direct recount of 580 templates (k=58,59) + n=694: "
                  << (direct_580_ok ? "OK" : "FAIL")
                  << " (checked=" << direct_580_checked << ", n694_rules=" << direct_694_rules << ")\n";

        // -------------------------------------------------------------------
        // 4. Independent direct search on all 341 shorter even boards 12 <= n < 694
        //    plus n = 4, 8
        // -------------------------------------------------------------------
        auto c4 = count_small_local(4);
        auto c8 = count_small_local(8);
        bool small_ok = (c4.first == 9 && c4.second == 72 && c8.first == 52 && c8.second == 416);

        auto sh = verify_shorter_boards(sym.rules);
        bool stage4_ok = small_ok && sh.all_matched && sh.all_norm_preserved &&
                         sh.all_injective && (sh.total_records == 12396);
        std::cout << "[Stage 4] Shorter boards 12<=n<694 & n=4,8: "
                  << (stage4_ok ? "OK" : "FAIL")
                  << " (n4=" << c4.first << "/" << c4.second
                  << ", n8=" << c8.first << "/" << c8.second
                  << ", records=" << sh.total_records
                  << ", max_free_s=" << sh.max_free_sums
                  << ", max_free_d=" << sh.max_free_diffs << ")\n";

        // -------------------------------------------------------------------
        // 5. NEGATIVE CONTROLS (same procedures on shifted / corrupted inputs)
        // -------------------------------------------------------------------
        // Control A: shifted threshold 694 (instead of 696) must be REJECTED
        auto ctrl_thr = check_census_and_threshold(sym.rules, 694);
        bool ctrlA_rejected = !ctrl_thr.threshold_ok;

        // Control B: shifted target T + 1 (target_shift = 1) must be REJECTED (0 rules)
        auto ctrl_sym = run_symbolic_exhaustion(1);
        bool ctrlB_rejected = (ctrl_sym.rules.size() == 0);

        // Control C: corrupted matrix N_{0,0} = 8 (instead of 9) must be REJECTED
        auto ctrl_qf = check_quadratic_forms(8);
        bool ctrlC_rejected = !(ctrl_qf.inverse_ok && ctrl_qf.j_bound_ok && ctrl_qf.sylvester_ok);

        bool all_controls_rejected = ctrlA_rejected && ctrlB_rejected && ctrlC_rejected;
        std::cout << "[Controls] ctrlA(thr=694)=" << (ctrlA_rejected ? "REJECTED" : "ACCEPTED")
                  << ", ctrlB(T+1 rules=" << ctrl_sym.rules.size() << ")="
                  << (ctrlB_rejected ? "REJECTED" : "ACCEPTED")
                  << ", ctrlC(N00=8 minors=" << ctrl_qf.minors_positive << "/" << ctrl_qf.minors_checked << ")="
                  << (ctrlC_rejected ? "REJECTED" : "ACCEPTED") << "\n";

        bool overall_holds = stage1_ok && stage2_ok && direct_580_ok && stage4_ok;
        std::string result_str = overall_holds ? "HOLDS" : "FAILS";
        std::string control_str = all_controls_rejected ? "REJECTED" : "ACCEPTED";

        std::ostringstream nums;
        nums << "axis_candidates=" << sym.total_axis_candidates
             << ", max_slope_bound=" << sym.max_slope_bound
             << ", rules_mod12=" << num_rules
             << ", templates=" << num_templates
             << ", max_E=" << cen.max_E
             << ", interchanges=" << cen.interchange_count
             << ", count_694=" << cen.count_at_694
             << ", shortfall_694=" << (cen.eventual_at_694 - cen.count_at_694)
             << ", short_board_records=" << sh.total_records
             << ", n4=" << c4.first << "/" << c4.second
             << ", n8=" << c8.first << "/" << c8.second
             << ", minors_pos=" << qf.minors_positive << "/" << qf.minors_checked
             << ", ctrl_Tplus1_rules=" << ctrl_sym.rules.size()
             << ", ctrl_N00_8_minors_pos=" << ctrl_qf.minors_positive << "/" << ctrl_qf.minors_checked;

        std::cout << "{\"result\": \"" << result_str
                  << "\", \"checked\": \"Prop 3.1 exact Sylvester minors and N^{-1}; complete symbolic exhaustion on k>=57 across all 6 even residues and 1751 candidate axis pairs yielding 290 rules (580 templates), Table 1, A_r(X)/B_r(X), sharp threshold 696 (shortfall 16 at 694); direct recount of all 580 templates at k=58,59 and 100 rules at n=694; independent direct forcing+branching enumeration of all 341 shorter even boards 12<=n<694 (12396 records, normalization, injectivity) and n=4,8\", "
                  << "\"not_checked\": \"Upstream far-line clipping min-cuts (Lemma 3.2 for 100<=n<3400), routing endpoint orderings, Paper I global stability (n>=19.8e9), half-row and balanced-axes theorems\", "
                  << "\"control\": \"" << control_str
                  << "\", \"numbers\": \"" << nums.str() << "\"}\n";
        return overall_holds && all_controls_rejected ? 0 : 1;
    } catch (const std::exception& ex) {
        std::cerr << "Error: " << ex.what() << "\n";
        std::cout << "{\"result\": \"FAILS\", \"checked\": \"aborted on exception\", "
                  << "\"not_checked\": \"incomplete\", \"control\": \"ACCEPTED\", \"numbers\": \"exception\"}\n";
        return 1;
    }
}
