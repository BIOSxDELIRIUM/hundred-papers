// Independent C++20 exact-integer / exact-rational verifier for
// "The Border Chow and Tensor Ranks of the 4x4 and 5x5 Permanents".
// Build: g++ -std=c++20 -O2 verify_perm_ranks.cpp -o verify_perm_ranks

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using i128 = __int128_t;

static i128 i128_abs(i128 x) { return x < 0 ? -x : x; }

static i128 i128_gcd(i128 a, i128 b) {
    a = i128_abs(a);
    b = i128_abs(b);
    while (b != 0) {
        i128 r = a % b;
        a = b;
        b = r;
    }
    return a;
}

static constexpr i128 SAFE_LIM = static_cast<i128>(1000000000000000000LL); // 10^18

struct Rat {
    i128 n;
    i128 d;

    Rat(i128 num = 0, i128 den = 1) : n(num), d(den) { norm(); }

    void norm() {
        if (d == 0) throw std::runtime_error("Division by zero in Rat");
        if (d < 0) {
            n = -n;
            d = -d;
        }
        if (n == 0) {
            d = 1;
            return;
        }
        i128 g = i128_gcd(n, d);
        n /= g;
        d /= g;
        if (i128_abs(n) > SAFE_LIM || d > SAFE_LIM) {
            throw std::runtime_error("Rat overflow guard triggered");
        }
    }

    bool is_zero() const { return n == 0; }

    Rat operator+(const Rat& o) const {
        if (n == 0) return o;
        if (o.n == 0) return *this;
        i128 g = i128_gcd(d, o.d);
        i128 a = d / g;
        i128 b = o.d / g;
        return Rat(n * b + o.n * a, a * o.d);
    }

    Rat operator-(const Rat& o) const {
        if (o.n == 0) return *this;
        if (n == 0) return Rat(-o.n, o.d);
        i128 g = i128_gcd(d, o.d);
        i128 a = d / g;
        i128 b = o.d / g;
        return Rat(n * b - o.n * a, a * o.d);
    }

    Rat operator*(const Rat& o) const {
        if (n == 0 || o.n == 0) return Rat(0, 1);
        i128 g1 = i128_gcd(n, o.d);
        i128 g2 = i128_gcd(o.n, d);
        return Rat((n / g1) * (o.n / g2), (d / g2) * (o.d / g1));
    }

    Rat operator/(const Rat& o) const {
        if (o.n == 0) throw std::runtime_error("Rat divide by zero");
        return (*this) * Rat(o.d, o.n);
    }

    bool operator==(const Rat& o) const { return n == o.n && d == o.d; }
    bool operator!=(const Rat& o) const { return !(*this == o); }
};

static int exact_rank_dense(std::vector<std::vector<Rat>> A,
                            std::vector<int>* pivot_cols_out = nullptr,
                            std::vector<std::vector<Rat>>* rref_out = nullptr) {
    int m = static_cast<int>(A.size());
    if (m == 0) return 0;
    int n = static_cast<int>(A[0].size());
    int r = 0;
    std::vector<int> piv_cols;
    piv_cols.reserve(std::min(m, n));

    for (int col = 0; col < n && r < m; ++col) {
        int piv = -1;
        for (int i = r; i < m; ++i) {
            if (!A[i][col].is_zero()) {
                piv = i;
                break;
            }
        }
        if (piv == -1) continue;
        if (piv != r) std::swap(A[piv], A[r]);

        Rat inv = Rat(1) / A[r][col];
        std::vector<int> nz;
        nz.reserve(n - col);
        for (int j = col; j < n; ++j) {
            if (!A[r][j].is_zero()) {
                A[r][j] = A[r][j] * inv;
                nz.push_back(j);
            }
        }

        int start_i = rref_out ? 0 : (r + 1);
        for (int i = start_i; i < m; ++i) {
            if (i == r || A[i][col].is_zero()) continue;
            Rat f = A[i][col];
            for (int j : nz) {
                A[i][j] = A[i][j] - f * A[r][j];
            }
        }
        piv_cols.push_back(col);
        ++r;
    }

    if (pivot_cols_out) *pivot_cols_out = piv_cols;
    if (rref_out) {
        A.resize(r);
        *rref_out = std::move(A);
    }
    return r;
}

// ============================================================================
// 1. Glynn's Signed Polarization Identity (Upper bounds: R_K(T_n) <= 2^{n-1})
// ============================================================================
static bool verify_glynn_tensor(int n, bool corrupt_first_sign) {
    int num_terms = 1 << (n - 1);
    int total_entries = 1;
    for (int i = 0; i < n; ++i) total_entries *= n;

    std::vector<int64_t> acc(total_entries, 0);
    std::vector<int> s(n, 1);
    std::vector<int> idx(n, 0);

    for (int smask = 0; smask < num_terms; ++smask) {
        s[0] = 1;
        int64_t prod_s = 1;
        for (int i = 1; i < n; ++i) {
            s[i] = ((smask >> (i - 1)) & 1) ? -1 : 1;
            prod_s *= s[i];
        }
        if (corrupt_first_sign && smask == 0) prod_s = -prod_s;

        std::fill(idx.begin(), idx.end(), 0);
        for (int pos = 0; pos < total_entries; ++pos) {
            int64_t val = prod_s;
            for (int j = 0; j < n; ++j) val *= s[idx[j]];
            acc[pos] += val;
            for (int j = n - 1; j >= 0; --j) {
                if (++idx[j] < n) break;
                idx[j] = 0;
            }
        }
    }

    std::fill(idx.begin(), idx.end(), 0);
    int perm_count = 0;
    for (int pos = 0; pos < total_entries; ++pos) {
        uint32_t seen = 0;
        for (int j = 0; j < n; ++j) seen |= (1u << idx[j]);
        bool is_perm = (seen == static_cast<uint32_t>((1u << n) - 1u));
        if (is_perm) ++perm_count;
        int64_t expected = is_perm ? static_cast<int64_t>(num_terms) : 0;
        if (acc[pos] != expected) return false;
        for (int j = n - 1; j >= 0; --j) {
            if (++idx[j] < n) break;
            idx[j] = 0;
        }
    }

    int fact = 1;
    for (int i = 2; i <= n; ++i) fact *= i;
    return perm_count == fact;
}

// ============================================================================
// 2. Exact Polarization Rank of C^{(a,b)}_{P_n} from raw P_n and Delta
// ============================================================================
static int compute_polarization_rank(int n, int a) {
    int b = n - a;
    std::vector<int> perm(n);
    std::iota(perm.begin(), perm.end(), 0);

    std::vector<uint32_t> col_masks;
    for (uint32_t m = 0; m < (1u << n); ++m) {
        if (std::popcount(m) == a) col_masks.push_back(m);
    }

    std::map<std::vector<int>, int> left_id, right_id;
    std::vector<std::pair<int, int>> entries;

    do {
        for (uint32_t cm : col_masks) {
            std::vector<int> lm, rm;
            lm.reserve(a);
            rm.reserve(b);
            for (int j = 0; j < n; ++j) {
                int var = perm[j] * n + j;
                if ((cm >> j) & 1u) lm.push_back(var);
                else rm.push_back(var);
            }
            std::sort(lm.begin(), lm.end());
            std::sort(rm.begin(), rm.end());
            int li = left_id.emplace(lm, static_cast<int>(left_id.size())).first->second;
            int ri = right_id.emplace(rm, static_cast<int>(right_id.size())).first->second;
            entries.emplace_back(li, ri);
        }
    } while (std::next_permutation(perm.begin(), perm.end()));

    int nrows = static_cast<int>(left_id.size());
    int ncols = static_cast<int>(right_id.size());
    std::vector<std::vector<Rat>> mat(nrows, std::vector<Rat>(ncols, Rat(0)));
    for (auto [li, ri] : entries) {
        mat[li][ri] = mat[li][ri] + Rat(1);
    }
    return exact_rank_dense(std::move(mat));
}

// ============================================================================
// 3. Example 1 & Table 1: Exact Saturated Star-Arc Dimensions at n = 5
// ============================================================================
static std::pair<int, int> verify_star_pool_deg(const std::vector<uint32_t>& pool, int d, bool& basis_ok) {
    // Verify downward closure of pool
    std::array<bool, 16> in_pool{};
    for (uint32_t A : pool) in_pool[A] = true;
    for (uint32_t A : pool) {
        for (uint32_t B = 0; B < 16u; ++B) {
            if ((B & A) == B && !in_pool[B]) basis_ok = false;
        }
    }

    // Column subsets C of {0,1,2,3,4} of size d
    std::vector<std::vector<int>> col_sets;
    for (uint32_t m = 0; m < 32u; ++m) {
        if (std::popcount(m) == d) {
            std::vector<int> cs;
            for (int j = 0; j < 5; ++j)
                if ((m >> j) & 1u) cs.push_back(j);
            col_sets.push_back(cs);
        }
    }
    int nC = static_cast<int>(col_sets.size());
    int pow5 = 1;
    for (int i = 0; i < d; ++i) pow5 *= 5;
    int total_mons = nC * pow5;

    // Expand F_{A,C}(t) = prod_{j in C} (x_{0j} + t * sum_{i in A} x_{ij})
    std::vector<std::vector<std::vector<int64_t>>> F_poly(
        16, std::vector<std::vector<int64_t>>(d + 1, std::vector<int64_t>(pow5, 0)));

    for (uint32_t A = 0; A < 16u; ++A) {
        std::vector<std::vector<int64_t>> cur(d + 1, std::vector<int64_t>(pow5, 0));
        cur[0][0] = 1;
        int stride = 1;
        for (int u = 0; u < d; ++u) {
            std::vector<std::vector<int64_t>> nxt(d + 1, std::vector<int64_t>(pow5, 0));
            for (int td = 0; td <= u; ++td) {
                for (int code = 0; code < stride; ++code) {
                    int64_t val = cur[td][code];
                    if (val == 0) continue;
                    // Factor x_{0, j_u} (row 0, t^0)
                    nxt[td][code] += val;
                    // Factors t * x_{i, j_u} for i in A (row = bit + 1, t^1)
                    for (int b = 0; b < 4; ++b) {
                        if ((A >> b) & 1u) {
                            nxt[td + 1][code + (b + 1) * stride] += val;
                        }
                    }
                }
            }
            cur = std::move(nxt);
            stride *= 5;
        }
        F_poly[A] = std::move(cur);
    }

    // Build saturated limit basis via Boolean differences Delta_{A,C}(t)
    std::vector<std::vector<Rat>> M_E;
    for (uint32_t A : pool) {
        int szA = std::popcount(A);
        std::vector<std::vector<int64_t>> delta(d + 1, std::vector<int64_t>(pow5, 0));
        for (uint32_t B = 0; B < 16u; ++B) {
            if ((B & A) != B) continue;
            int sign = ((szA - std::popcount(B)) % 2 == 0) ? 1 : -1;
            for (int td = 0; td <= d; ++td) {
                for (int code = 0; code < pow5; ++code) {
                    delta[td][code] += sign * F_poly[B][td][code];
                }
            }
        }
        if (szA > d) {
            for (int td = 0; td <= d; ++td)
                for (int code = 0; code < pow5; ++code)
                    if (delta[td][code] != 0) basis_ok = false;
        } else {
            for (int td = 0; td < szA; ++td)
                for (int code = 0; code < pow5; ++code)
                    if (delta[td][code] != 0) basis_ok = false;
            bool nonzero = false;
            for (int code = 0; code < pow5; ++code)
                if (delta[szA][code] != 0) nonzero = true;
            if (!nonzero) basis_ok = false;

            for (int c_idx = 0; c_idx < nC; ++c_idx) {
                std::vector<Rat> row(total_mons, Rat(0));
                int base = c_idx * pow5;
                for (int code = 0; code < pow5; ++code) {
                    if (delta[szA][code] != 0) row[base + code] = Rat(delta[szA][code]);
                }
                M_E.push_back(std::move(row));
            }
        }
    }

    int dim_E = exact_rank_dense(M_E);
    if (dim_E != static_cast<int>(M_E.size())) basis_ok = false;

    // Build W_d (all d x d subpermanents; for d = 5 this is just K * P_5)
    std::vector<std::vector<Rat>> M_W;
    for (uint32_t rm = 0; rm < 32u; ++rm) {
        if (std::popcount(rm) != d) continue;
        std::vector<int> rows;
        for (int r = 0; r < 5; ++r)
            if ((rm >> r) & 1u) rows.push_back(r);
        for (int c_idx = 0; c_idx < nC; ++c_idx) {
            std::vector<Rat> row(total_mons, Rat(0));
            int base = c_idx * pow5;
            std::vector<int> rperm = rows;
            do {
                int code = 0, stride = 1;
                for (int u = 0; u < d; ++u) {
                    code += rperm[u] * stride;
                    stride *= 5;
                }
                row[base + code] = row[base + code] + Rat(1);
            } while (std::next_permutation(rperm.begin(), rperm.end()));
            M_W.push_back(std::move(row));
        }
    }

    int dim_W = exact_rank_dense(M_W);
    int expected_dim_W = nC * nC;
    if (dim_W != expected_dim_W) basis_ok = false;

    std::vector<std::vector<Rat>> M_sum = M_E;
    M_sum.insert(M_sum.end(), M_W.begin(), M_W.end());
    int dim_sum = exact_rank_dense(std::move(M_sum));
    int hit = dim_E + dim_W - dim_sum;
    return {dim_E, hit};
}

// ============================================================================
// 4. Lemma 5 & Proposition 2: Double-Axis Subpermanent Shadow at n = 5
// ============================================================================
struct ShadowResult {
    std::array<int, 11> a{};
    std::array<int, 101> b{};
    int total_tuples = 0;
};

static ShadowResult compute_double_axis_shadow() {
    ShadowResult res;
    res.a.fill(100);
    res.a[0] = 0;

    std::vector<uint32_t> subs2, subs3;
    for (uint32_t m = 0; m < 32u; ++m) {
        int pc = std::popcount(m);
        if (pc == 2) subs2.push_back(m);
        if (pc == 3) subs3.push_back(m);
    }

    std::array<uint32_t, 10> shadow_mask{};
    for (int i = 0; i < 10; ++i) {
        uint32_t sm = 0;
        for (int j = 0; j < 10; ++j) {
            if ((subs2[j] & subs3[i]) == subs2[j]) sm |= (1u << j);
        }
        shadow_mask[i] = sm;
    }

    // Exhaust all 2^10 = 1024 families of 3-subsets
    for (uint32_t fam = 0; fam < 1024u; ++fam) {
        int u = std::popcount(fam);
        uint32_t uni = 0;
        for (int i = 0; i < 10; ++i) {
            if ((fam >> i) & 1u) uni |= shadow_mask[i];
        }
        int sz = std::popcount(uni);
        if (sz < res.a[u]) res.a[u] = sz;
    }

    std::array<int, 11> da{};
    for (int h = 1; h <= 10; ++h) da[h] = res.a[h] - res.a[h - 1];

    res.b.fill(1000);
    std::array<int, 10> s{};

    auto dfs = [&](auto&& self, int idx, int min_v, int sum_v) -> void {
        if (idx == 10) {
            ++res.total_tuples;
            int val = 0;
            for (int h = 1; h <= 10; ++h) {
                if (da[h] == 0) continue;
                int cnt = 0;
                for (int i = 0; i < 10; ++i)
                    if (s[i] >= h) ++cnt;
                val += da[h] * res.a[cnt];
            }
            if (val < res.b[sum_v]) res.b[sum_v] = val;
            return;
        }
        for (int v = min_v; v <= 10; ++v) {
            s[idx] = v;
            self(self, idx + 1, v, sum_v + v);
        }
    };
    dfs(dfs, 0, 0, 0);
    return res;
}

// ============================================================================
// 5. Table 3 & Lemma 6: Exhaustive Ten-Cell Two-Plane Sieve
// ============================================================================
struct OrbitInfo {
    uint32_t rep;
    int orbit_size;
    int rects;
    int distinct_pass;
    int same_pass;
    int same_axes;
    int same_crosses;
};

static int count_rects_25(uint32_t mask) {
    int rows[5] = {
        static_cast<int>(mask & 31u),
        static_cast<int>((mask >> 5) & 31u),
        static_cast<int>((mask >> 10) & 31u),
        static_cast<int>((mask >> 15) & 31u),
        static_cast<int>((mask >> 20) & 31u)
    };
    int rects = 0;
    for (int i = 0; i < 5; ++i) {
        for (int j = i + 1; j < 5; ++j) {
            int c = std::popcount(static_cast<uint32_t>(rows[i] & rows[j]));
            rects += c * (c - 1) / 2;
        }
    }
    return rects;
}

static bool is_full_axis_5(uint32_t U) {
    for (int r = 0; r < 5; ++r) {
        if (U == (31u << (5 * r))) return true;
    }
    uint32_t col0 = 1u | (1u << 5) | (1u << 10) | (1u << 15) | (1u << 20);
    for (int c = 0; c < 5; ++c) {
        if (U == (col0 << c)) return true;
    }
    return false;
}

static bool is_cross_3x3(uint32_t U) {
    if (std::popcount(U) != 5) return false;
    int row_cnt[5] = {}, col_cnt[5] = {};
    for (int r = 0; r < 5; ++r) {
        for (int c = 0; c < 5; ++c) {
            if ((U >> (5 * r + c)) & 1u) {
                ++row_cnt[r];
                ++col_cnt[c];
            }
        }
    }
    for (int r = 0; r < 5; ++r) {
        for (int c = 0; c < 5; ++c) {
            if (((U >> (5 * r + c)) & 1u) && row_cnt[r] == 3 && col_cnt[c] == 3) {
                return true;
            }
        }
    }
    return false;
}

struct SieveStats {
    uint64_t total_10sets = 0;
    int ge8_count = 0;
    std::vector<OrbitInfo> orbits;
    bool orbits_exact = true;
};

static void test_orbit_planes(OrbitInfo& orb, int rect_threshold) {
    std::array<int, 10> cells{};
    int cell_to_idx[25];
    std::fill(std::begin(cell_to_idx), std::end(cell_to_idx), -1);
    int k = 0;
    for (int bit = 0; bit < 25; ++bit) {
        if ((orb.rep >> bit) & 1u) {
            cells[k] = bit;
            cell_to_idx[bit] = k;
            ++k;
        }
    }

    std::vector<std::pair<uint16_t, uint16_t>> rect_diags;
    for (int r1 = 0; r1 < 5; ++r1) {
        for (int r2 = r1 + 1; r2 < 5; ++r2) {
            for (int c1 = 0; c1 < 5; ++c1) {
                for (int c2 = c1 + 1; c2 < 5; ++c2) {
                    int b00 = cell_to_idx[5 * r1 + c1];
                    int b01 = cell_to_idx[5 * r1 + c2];
                    int b10 = cell_to_idx[5 * r2 + c1];
                    int b11 = cell_to_idx[5 * r2 + c2];
                    if (b00 >= 0 && b01 >= 0 && b10 >= 0 && b11 >= 0) {
                        uint16_t d1 = static_cast<uint16_t>((1u << b00) | (1u << b11));
                        uint16_t d2 = static_cast<uint16_t>((1u << b01) | (1u << b10));
                        rect_diags.emplace_back(d1, d2);
                    }
                }
            }
        }
    }

    // All C(10,5) = 252 five-cell subsets of T
    std::vector<uint16_t> planes;
    planes.reserve(252);
    for (uint16_t m = 0; m < 1024u; ++m) {
        if (std::popcount(m) == 5) planes.push_back(m);
    }

    auto admissible_rects = [&](uint16_t U, uint16_t Up) -> int {
        uint16_t J0 = static_cast<uint16_t>(U & Up);
        int cnt = 0;
        for (auto [d1, d2] : rect_diags) {
            bool ok1 = ((d1 & U) == d1) || ((d1 & Up) == d1) || ((d1 & J0) != 0);
            bool ok2 = ((d2 & U) == d2) || ((d2 & Up) == d2) || ((d2 & J0) != 0);
            if (ok1 && ok2) ++cnt;
        }
        return cnt;
    };

    orb.distinct_pass = 0;
    for (size_t i = 0; i < planes.size(); ++i) {
        for (size_t j = i + 1; j < planes.size(); ++j) {
            if (admissible_rects(planes[i], planes[j]) >= rect_threshold) {
                ++orb.distinct_pass;
            }
        }
    }

    orb.same_pass = 0;
    orb.same_axes = 0;
    orb.same_crosses = 0;
    for (uint16_t pmask : planes) {
        if (admissible_rects(pmask, pmask) >= rect_threshold) {
            ++orb.same_pass;
            uint32_t U25 = 0;
            for (int t = 0; t < 10; ++t) {
                if ((pmask >> t) & 1u) U25 |= (1u << cells[t]);
            }
            if (is_full_axis_5(U25)) ++orb.same_axes;
            if (is_cross_3x3(U25)) ++orb.same_crosses;
        }
    }
}

static SieveStats run_ten_cell_sieve(int rect_threshold) {
    SieveStats st;
    std::vector<uint32_t> ge8_sets;
    ge8_sets.reserve(4096);

    // Exhaust all C(25,10) = 3,268,760 ten-cell subsets via Gosper's hack
    uint32_t mask = (1u << 10) - 1u;
    const uint32_t limit = (1u << 25);
    while (mask < limit) {
        ++st.total_10sets;
        if (count_rects_25(mask) >= 8) {
            ge8_sets.push_back(mask);
        }
        uint32_t c = mask & (~mask + 1u);
        uint32_t r = mask + c;
        mask = (((r ^ mask) >> 2) / c) | r;
    }

    std::sort(ge8_sets.begin(), ge8_sets.end());
    st.ge8_count = static_cast<int>(ge8_sets.size());

    std::vector<std::array<int, 5>> perms;
    perms.reserve(120);
    std::array<int, 5> base = {0, 1, 2, 3, 4};
    do {
        perms.push_back(base);
    } while (std::next_permutation(base.begin(), base.end()));

    auto apply_sym = [](uint32_t T, const std::array<int, 5>& rp,
                        const std::array<int, 5>& cp, bool tr) -> uint32_t {
        uint32_t out = 0;
        uint32_t m = T;
        while (m) {
            int bit = std::countr_zero(m);
            m &= (m - 1u);
            int nr = rp[bit / 5];
            int nc = cp[bit % 5];
            if (tr) std::swap(nr, nc);
            out |= (1u << (nr * 5 + nc));
        }
        return out;
    };

    std::vector<uint8_t> visited(ge8_sets.size(), 0);
    for (size_t idx = 0; idx < ge8_sets.size(); ++idx) {
        if (visited[idx]) continue;
        uint32_t rep = ge8_sets[idx];
        std::vector<uint32_t> orb_elems;
        orb_elems.reserve(28800);
        for (const auto& rp : perms) {
            for (const auto& cp : perms) {
                orb_elems.push_back(apply_sym(rep, rp, cp, false));
                orb_elems.push_back(apply_sym(rep, rp, cp, true));
            }
        }
        std::sort(orb_elems.begin(), orb_elems.end());
        orb_elems.erase(std::unique(orb_elems.begin(), orb_elems.end()), orb_elems.end());

        for (uint32_t elem : orb_elems) {
            auto it = std::lower_bound(ge8_sets.begin(), ge8_sets.end(), elem);
            if (it == ge8_sets.end() || *it != elem) {
                st.orbits_exact = false;
            } else {
                visited[static_cast<size_t>(it - ge8_sets.begin())] = 1;
            }
        }

        OrbitInfo info{};
        info.rep = rep;
        info.orbit_size = static_cast<int>(orb_elems.size());
        info.rects = count_rects_25(rep);
        test_orbit_planes(info, rect_threshold);
        st.orbits.push_back(info);
    }

    std::sort(st.orbits.begin(), st.orbits.end(),
              [](const OrbitInfo& a, const OrbitInfo& b) { return a.orbit_size < b.orbit_size; });
    return st;
}

// ============================================================================
// 6. Lemma 7: Exact 100-Variable Symmetry System M X^T = X M^T
// ============================================================================
struct Rect {
    int r1, r2, c1, c2;
};

static std::vector<std::vector<Rat>> build_mxtsym_system(
    uint32_t U_mask, const std::vector<Rect>& rects,
    std::array<int, 25>& u_idx_map, std::array<int, 25>& z_idx_map) {
    u_idx_map.fill(-1);
    z_idx_map.fill(-1);
    int nu = 0, nz = 0;
    for (int cell = 0; cell < 25; ++cell) {
        if ((U_mask >> cell) & 1u) u_idx_map[cell] = nu++;
        else z_idx_map[cell] = nz++;
    }

    std::vector<std::vector<Rat>> eqs;
    for (const auto& rc : rects) {
        int M[20][5] = {};
        int p1 = rc.r1 * 5 + rc.c1;
        int p2 = rc.r2 * 5 + rc.c2;
        int q1 = rc.r1 * 5 + rc.c2;
        int q2 = rc.r2 * 5 + rc.c1;

        auto add_diag = [&](int a, int b) {
            if (z_idx_map[a] >= 0 && u_idx_map[b] >= 0) M[z_idx_map[a]][u_idx_map[b]] += 1;
            if (z_idx_map[b] >= 0 && u_idx_map[a] >= 0) M[z_idx_map[b]][u_idx_map[a]] += 1;
        };
        add_diag(p1, p2);
        add_diag(q1, q2);

        // Enforce (M X^T - X M^T)_{a,b} = 0 for all 0 <= a < b < 20
        for (int a = 0; a < 20; ++a) {
            for (int b = a + 1; b < 20; ++b) {
                bool nonzero = false;
                std::vector<Rat> row(100, Rat(0));
                for (int u = 0; u < 5; ++u) {
                    if (M[a][u] != 0) {
                        row[b * 5 + u] = row[b * 5 + u] + Rat(M[a][u]);
                        nonzero = true;
                    }
                    if (M[b][u] != 0) {
                        row[a * 5 + u] = row[a * 5 + u] - Rat(M[b][u]);
                        nonzero = true;
                    }
                }
                if (nonzero) eqs.push_back(std::move(row));
            }
        }
    }
    return eqs;
}

static bool verify_two_row_subset(const std::vector<Rect>& rects, int& rank_out) {
    uint32_t U_row0 = 31u; // cells (0,0)..(0,4)
    std::array<int, 25> u_map{}, z_map{};
    auto eqs = build_mxtsym_system(U_row0, rects, u_map, z_map);
    std::vector<int> piv_cols;
    std::vector<std::vector<Rat>> rref;
    rank_out = exact_rank_dense(eqs, &piv_cols, &rref);
    if (rank_out != 99) return false;

    std::array<bool, 100> is_piv{};
    for (int c : piv_cols) is_piv[c] = true;
    int free_col = -1;
    for (int c = 0; c < 100; ++c) {
        if (!is_piv[c]) {
            free_col = c;
            break;
        }
    }
    if (free_col < 0) return false;

    std::vector<Rat> ker(100, Rat(0));
    ker[free_col] = Rat(1);
    for (int k = 0; k < 99; ++k) {
        ker[piv_cols[k]] = Rat(0) - rref[k][free_col];
    }

    // Verify eqs * ker == 0 directly on original equations
    for (const auto& row : eqs) {
        Rat s(0);
        for (int c = 0; c < 100; ++c) {
            if (!row[c].is_zero() && !ker[c].is_zero()) s = s + row[c] * ker[c];
        }
        if (!s.is_zero()) return false;
    }

    // Verify ker is a nonzero multiple of the column-uniform shift e_j -> x_{1,j}
    Rat lam = ker[z_map[5 + 0] * 5 + 0];
    if (lam.is_zero()) return false;
    for (int z = 0; z < 20; ++z) {
        for (int u = 0; u < 5; ++u) {
            Rat expected = (z == z_map[5 + u]) ? lam : Rat(0);
            if (ker[z * 5 + u] != expected) return false;
        }
    }
    return true;
}

// ============================================================================
// 7. Lemma 9(a) Mixed-Block Rank Bound & Section 4 Downset Enumerations
// ============================================================================
static int mixed_block_rank(const int P[5][5], int skip_edge) {
    // Basis of H: 10 edges (u,v) with 0 <= u < v < 5
    // Quotient (U x Z_a)/W_{2,mix}^{(a)} (dim 15):
    //   0..4: diagonal entries c_{j,j}
    //   5..14: skew entries c_{j,k} - c_{k,j} for 0 <= j < k < 5
    std::vector<std::pair<int, int>> edges;
    edges.reserve(10);
    for (int u = 0; u < 5; ++u) {
        for (int v = u + 1; v < 5; ++v) {
            edges.emplace_back(u, v);
        }
    }

    std::vector<std::vector<Rat>> mat;
    for (int e = 0; e < 10; ++e) {
        if (e == skip_edge) continue;
        auto [u, v] = edges[e];
        int C[5][5] = {};
        for (int k = 0; k < 5; ++k) {
            C[u][k] += P[k][v];
            C[v][k] += P[k][u];
        }
        std::vector<Rat> row(15, Rat(0));
        for (int j = 0; j < 5; ++j) row[j] = Rat(C[j][j]);
        for (int s = 0; s < 10; ++s) {
            auto [j, k] = edges[s];
            row[5 + s] = Rat(C[j][k] - C[k][j]);
        }
        mat.push_back(std::move(row));
    }
    return exact_rank_dense(std::move(mat));
}

static bool verify_lemma9a() {
    // Identity (column-uniform): rank must be 0
    int Id[5][5] = {};
    for (int i = 0; i < 5; ++i) Id[i][i] = 1;
    if (mixed_block_rank(Id, -1) != 0) return false;

    // All 20 off-diagonal elementary maps E_{b,j} (b != j)
    for (int b = 0; b < 5; ++b) {
        for (int j = 0; j < 5; ++j) {
            if (b == j) continue;
            int E[5][5] = {};
            E[b][j] = 1;
            if (mixed_block_rank(E, -1) < 4) return false;
            for (int sk = 0; sk < 10; ++sk) {
                if (mixed_block_rank(E, sk) < 3) return false;
            }
        }
    }

    // All 30 non-constant {0,1}-diagonal maps
    for (int mask = 1; mask < 31; ++mask) {
        int D[5][5] = {};
        for (int j = 0; j < 5; ++j) D[j][j] = (mask >> j) & 1;
        if (mixed_block_rank(D, -1) < 4) return false;
        for (int sk = 0; sk < 10; ++sk) {
            if (mixed_block_rank(D, sk) < 3) return false;
        }
    }
    return true;
}

struct DownsetStats {
    int z4_size4_total = 0;
    int z4_chains = 0;
    int z4_mixed_sq = 0;
    int z4_pair_alg = 0;
    int z4_sq_zero = 0;

    int bool4_total_downsets = 0; // Dedekind M(4) = 168
    int bool4_size5_count = 0;
    int bool4_size5_max_deg23 = -1;
    int bool4_size10_count = 0;
    int bool4_size10_hist_14500 = 0;
    int bool4_size10_hist_14410 = 0;
    int bool4_size10_other = 0;
    int bool4_size10_max_deg23 = -1;
    int bool4_size11_max_deg23 = -1;
};

static DownsetStats run_downset_enumerations() {
    DownsetStats ds;

    // Part A: All labeled downward-closed subsets of Z_{>=0}^4 of size 4
    // Every element has total degree <= 3 (35 lattice points total, index 0 = (0,0,0,0)).
    std::vector<std::array<int, 4>> pts;
    std::map<std::array<int, 4>, int> pt_id;
    for (int a = 0; a <= 3; ++a)
        for (int b = 0; b <= 3 - a; ++b)
            for (int c = 0; c <= 3 - a - b; ++c)
                for (int d = 0; d <= 3 - a - b - c; ++d) {
                    std::array<int, 4> p = {a, b, c, d};
                    pt_id[p] = static_cast<int>(pts.size());
                    pts.push_back(p);
                }

    int Np = static_cast<int>(pts.size()); // 35
    std::vector<std::vector<int>> preds(Np);
    for (int i = 0; i < Np; ++i) {
        for (int k = 0; k < 4; ++k) {
            if (pts[i][k] > 0) {
                auto q = pts[i];
                --q[k];
                preds[i].push_back(pt_id[q]);
            }
        }
    }

    for (int i = 1; i < Np; ++i) {
        for (int j = i + 1; j < Np; ++j) {
            for (int k = j + 1; k < Np; ++k) {
                auto in_set = [&](int id) { return id == 0 || id == i || id == j || id == k; };
                bool ok = true;
                for (int x : {i, j, k}) {
                    for (int pr : preds[x]) {
                        if (!in_set(pr)) {
                            ok = false;
                            break;
                        }
                    }
                    if (!ok) break;
                }
                if (!ok) continue;

                ++ds.z4_size4_total;
                int max_deg = 0;
                int max_coord = 0;
                for (int x : {i, j, k}) {
                    int deg = pts[x][0] + pts[x][1] + pts[x][2] + pts[x][3];
                    max_deg = std::max(max_deg, deg);
                    for (int c = 0; c < 4; ++c) max_coord = std::max(max_coord, pts[x][c]);
                }
                if (max_deg == 3) ++ds.z4_chains;
                else if (max_coord == 2) ++ds.z4_mixed_sq;
                else if (max_deg == 2) ++ds.z4_pair_alg;
                else ++ds.z4_sq_zero;
            }
        }
    }

    // Part B: Exhaust all 2^16 = 65,536 subsets of {0,1}^4
    for (uint32_t m = 0; m < 65536u; ++m) {
        bool down = true;
        for (uint32_t b = 0; b < 16u && down; ++b) {
            if (!((m >> b) & 1u)) continue;
            for (int bit = 0; bit < 4; ++bit) {
                if ((b >> bit) & 1u) {
                    uint32_t sub = b ^ (1u << bit);
                    if (!((m >> sub) & 1u)) {
                        down = false;
                        break;
                    }
                }
            }
        }
        if (!down) continue;
        ++ds.bool4_total_downsets;

        int sz = std::popcount(m);
        std::array<int, 5> hist = {0, 0, 0, 0, 0};
        for (uint32_t b = 0; b < 16u; ++b) {
            if ((m >> b) & 1u) ++hist[std::popcount(b)];
        }
        int deg23 = hist[2] + hist[3];

        if (sz == 5) {
            ++ds.bool4_size5_count;
            ds.bool4_size5_max_deg23 = std::max(ds.bool4_size5_max_deg23, deg23);
        } else if (sz == 10) {
            ++ds.bool4_size10_count;
            ds.bool4_size10_max_deg23 = std::max(ds.bool4_size10_max_deg23, deg23);
            if (hist == std::array<int, 5>{1, 4, 5, 0, 0}) ++ds.bool4_size10_hist_14500;
            else if (hist == std::array<int, 5>{1, 4, 4, 1, 0}) ++ds.bool4_size10_hist_14410;
            else ++ds.bool4_size10_other;
        } else if (sz == 11) {
            ds.bool4_size11_max_deg23 = std::max(ds.bool4_size11_max_deg23, deg23);
        }
    }

    return ds;
}

int main() {
    bool all_ok = true;
    bool all_controls_rejected = true;

    // --- 1. Glynn upper bounds (n = 3, 4, 5) + negative control ---
    bool g3 = verify_glynn_tensor(3, false);
    bool g4 = verify_glynn_tensor(4, false);
    bool g5 = verify_glynn_tensor(5, false);
    bool g4_ctrl = verify_glynn_tensor(4, true); // corrupted sign must fail
    std::cout << "[1] Glynn upper bounds: n=3:" << g3 << " n=4:" << g4
              << " n=5:" << g5 << " | neg_ctrl_rejected:" << (!g4_ctrl) << "\n";
    if (!(g3 && g4 && g5)) all_ok = false;
    if (g4_ctrl) all_controls_rejected = false;

    // --- 2. Exact polarization ranks ---
    int pol3 = compute_polarization_rank(3, 1);
    int pol4 = compute_polarization_rank(4, 2);
    int pol5 = compute_polarization_rank(5, 2);
    std::cout << "[2] Polarization ranks: C^(1,2)(P3)=" << pol3
              << " C^(2,2)(P4)=" << pol4 << " C^(2,3)(P5)=" << pol5 << "\n";
    if (!(pol3 == 9 && pol4 == 36 && pol5 == 100)) all_ok = false;

    // --- 3. Example 1 & Table 1: Star-arc saturated dimensions ---
    std::vector<uint32_t> lex_order = {
        0u,
        1u, 2u, 4u, 8u,
        3u, 5u, 9u, 6u, 10u, 12u,
        7u, 11u, 13u, 14u,
        15u
    };
    std::vector<uint32_t> pool5 = {0u, 1u, 2u, 4u, 3u}; // {},{1},{2},{3},{1,2}
    std::vector<uint32_t> pool10(lex_order.begin(), lex_order.begin() + 10);
    std::vector<uint32_t> pool15(lex_order.begin(), lex_order.begin() + 15);
    std::vector<uint32_t> pool16 = lex_order;

    bool star_ok = true;
    struct ExpectedStar { int p, e2, c2, e3, c3, e5, c5; };
    std::vector<std::pair<std::vector<uint32_t>, ExpectedStar>> star_cases = {
        {pool5,  {5,  50,  40,  50,  10,  5, 0}},
        {pool10, {10, 100, 90,  100, 50,  10, 0}},
        {pool15, {15, 110, 100, 150, 100, 15, 0}},
        {pool16, {16, 110, 100, 150, 100, 16, 1}},
    };
    for (const auto& [pool, exp] : star_cases) {
        auto [e2, c2] = verify_star_pool_deg(pool, 2, star_ok);
        auto [e3, c3] = verify_star_pool_deg(pool, 3, star_ok);
        auto [e5, c5] = verify_star_pool_deg(pool, 5, star_ok);
        std::cout << "[3] Star pool p=" << exp.p
                  << ": E2=" << e2 << "/" << c2
                  << " E3=" << e3 << "/" << c3
                  << " E5=" << e5 << "/" << c5 << "\n";
        if (!(e2 == exp.e2 && c2 == exp.c2 &&
              e3 == exp.e3 && c3 == exp.c3 &&
              e5 == exp.e5 && c5 == exp.c5)) {
            star_ok = false;
        }
    }
    if (!star_ok) all_ok = false;

    // --- 4. Proposition 2: Double-axis subpermanent shadow ---
    ShadowResult sh = compute_double_axis_shadow();
    std::array<int, 11> exp_a = {0, 3, 5, 6, 6, 8, 9, 9, 10, 10, 10};
    bool shadow_ok = (sh.a == exp_a) && (sh.total_tuples == 184756) &&
                     (sh.b[32] == 59) && (sh.b[49] == 78);
    // Negative control: shifted lower-bound thresholds b(32) >= 60 and b(49) >= 79
    bool shadow_ctrl = (sh.b[32] >= 60) && (sh.b[49] >= 79);
    std::cout << "[4] Shadow: tuples=" << sh.total_tuples
              << " b(32)=" << sh.b[32] << " b(49)=" << sh.b[49]
              << " | neg_ctrl_rejected:" << (!shadow_ctrl) << "\n";
    if (!shadow_ok) all_ok = false;
    if (shadow_ctrl) all_controls_rejected = false;

    // --- 5. Table 3: Exhaustive ten-cell two-plane sieve ---
    SieveStats sv = run_ten_cell_sieve(8);
    bool sieve_ok = sv.orbits_exact && (sv.total_10sets == 3268760ULL) &&
                    (sv.ge8_count == 3420) && (sv.orbits.size() == 4);
    if (sieve_ok) {
        // Sorted by orbit_size: 20, 400, 1200, 1800
        const auto& o20 = sv.orbits[0];
        const auto& o400 = sv.orbits[1];
        const auto& o1200 = sv.orbits[2];
        const auto& o1800 = sv.orbits[3];
        if (!(o20.orbit_size == 20 && o20.rects == 10 && o20.distinct_pass == 0 &&
              o20.same_pass == 2 && o20.same_axes == 2 && o20.same_crosses == 0)) sieve_ok = false;
        if (!(o400.orbit_size == 400 && o400.rects == 9 && o400.distinct_pass == 0 &&
              o400.same_pass == 9 && o400.same_axes == 0 && o400.same_crosses == 9)) sieve_ok = false;
        if (!(o1200.orbit_size == 1200 && o1200.rects == 9 && o1200.distinct_pass == 0 &&
              o1200.same_pass == 9 && o1200.same_axes == 0 && o1200.same_crosses == 9)) sieve_ok = false;
        if (!(o1800.orbit_size == 1800 && o1800.rects == 8 && o1800.distinct_pass == 0 &&
              o1800.same_pass == 0)) sieve_ok = false;
    }
    // Negative control: run the exact same plane sieve on orbit 20 with threshold shifted to 6
    OrbitInfo ctrl_orb = sv.orbits[0];
    test_orbit_planes(ctrl_orb, 6);
    bool sieve_ctrl = (ctrl_orb.distinct_pass == 0); // must be false (distinct pairs pass at >=6)
    std::cout << "[5] Ten-cell sieve: total=" << sv.total_10sets
              << " ge8=" << sv.ge8_count << " orbits=" << sv.orbits.size()
              << " distinct_pass_at_8=0"
              << " | neg_ctrl(thr=6)_distinct=" << ctrl_orb.distinct_pass
              << " rejected:" << (!sieve_ctrl) << "\n";
    if (!sieve_ok) all_ok = false;
    if (sieve_ctrl) all_controls_rejected = false;

    // --- 6. Lemma 7: Exact 100-variable symmetry ranks & kernels ---
    // 6a. 3x3 cross
    uint32_t U_cross = (1u << 0) | (1u << 1) | (1u << 2) | (1u << 5) | (1u << 10);
    std::vector<Rect> cross_rects;
    for (int r1 = 0; r1 < 3; ++r1)
        for (int r2 = r1 + 1; r2 < 3; ++r2)
            for (int c1 = 0; c1 < 3; ++c1)
                for (int c2 = c1 + 1; c2 < 3; ++c2)
                    if (!(r1 == 1 && r2 == 2 && c1 == 1 && c2 == 2))
                        cross_rects.push_back({r1, r2, c1, c2});
    std::array<int, 25> u_map{}, z_map{};
    int rk_cross = exact_rank_dense(build_mxtsym_system(U_cross, cross_rects, u_map, z_map));

    // Negative control (cross): drop horizontal-arm rectangle {0,1} x {1,2}
    std::vector<Rect> cross_rects_ctrl;
    for (const auto& rc : cross_rects) {
        if (!(rc.r1 == 0 && rc.r2 == 1 && rc.c1 == 1 && rc.c2 == 2))
            cross_rects_ctrl.push_back(rc);
    }
    int rk_cross_ctrl = exact_rank_dense(build_mxtsym_system(U_cross, cross_rects_ctrl, u_map, z_map));
    bool cross_ctrl_accepted = (rk_cross_ctrl == 100);

    // 6b. Two-row board: all 56 edge subsets of size >= 8
    std::vector<Rect> two_row_edges;
    for (int j = 0; j < 5; ++j)
        for (int k = j + 1; k < 5; ++k)
            two_row_edges.push_back({0, 1, j, k});
    int two_row_tested = 0;
    int two_row_passed = 0;
    for (uint32_t em = 0; em < 1024u; ++em) {
        if (std::popcount(em) < 8) continue;
        ++two_row_tested;
        std::vector<Rect> sub;
        for (int i = 0; i < 10; ++i)
            if ((em >> i) & 1u) sub.push_back(two_row_edges[i]);
        int rk = 0;
        if (verify_two_row_subset(sub, rk)) ++two_row_passed;
    }

    // Negative control (two-row): 7 edges (K_4 on {0,1,2,3} plus edge {0,4})
    std::vector<Rect> two_row_ctrl = {
        {0,1,0,1}, {0,1,0,2}, {0,1,0,3}, {0,1,1,2}, {0,1,1,3}, {0,1,2,3}, {0,1,0,4}
    };
    int rk_two_row_ctrl = 0;
    bool two_row_ctrl_accepted = verify_two_row_subset(two_row_ctrl, rk_two_row_ctrl);

    std::cout << "[6] Lemma 7 ranks: cross=" << rk_cross
              << " (ctrl_7rect=" << rk_cross_ctrl << ")"
              << " | two_row=" << two_row_passed << "/" << two_row_tested
              << " (ctrl_7edge_rk=" << rk_two_row_ctrl << ")\n";
    if (!(rk_cross == 100 && two_row_tested == 56 && two_row_passed == 56)) all_ok = false;
    if (cross_ctrl_accepted || two_row_ctrl_accepted) all_controls_rejected = false;

    // --- 7. Lemma 9(a) & Section 4 Downset Enumerations ---
    bool lem9a_ok = verify_lemma9a();
    DownsetStats ds = run_downset_enumerations();
    bool downset_ok =
        (ds.z4_size4_total == 26 && ds.z4_chains == 4 && ds.z4_mixed_sq == 12 &&
         ds.z4_pair_alg == 6 && ds.z4_sq_zero == 4) &&
        (ds.bool4_total_downsets == 168) &&
        (ds.bool4_size5_max_deg23 == 1) &&
        (ds.bool4_size10_count == 18 && ds.bool4_size10_hist_14500 == 6 &&
         ds.bool4_size10_hist_14410 == 12 && ds.bool4_size10_other == 0 &&
         ds.bool4_size10_max_deg23 == 5);
    int c3_I_upper = 10 * ds.bool4_size5_max_deg23;  // 10
    int c3_J_upper = 10 * ds.bool4_size10_max_deg23; // 50
    int c3_J_lower = 100 - (50 - 10);                // 60
    bool contradiction_ok = (c3_J_lower > c3_J_upper);

    // Negative control (downset): shift batch size from 10 to 11 -> max c3 upper = 60, no contradiction
    int c3_p11_upper = 10 * ds.bool4_size11_max_deg23;
    bool downset_ctrl_accepted = (c3_J_lower > c3_p11_upper);

    std::cout << "[7] Lemma 9(a)=" << lem9a_ok
              << " | Z4_sz4=" << ds.z4_size4_total << " (4+12+6+4)"
              << " | M(4)=" << ds.bool4_total_downsets
              << " | sz5_c3<=" << c3_I_upper
              << " | sz10(" << ds.bool4_size10_count << "=6+12)_c3<=" << c3_J_upper
              << " vs c3>=" << c3_J_lower
              << " | neg_ctrl(p=11)_c3<=" << c3_p11_upper
              << " rejected:" << (!downset_ctrl_accepted) << "\n";
    if (!(lem9a_ok && downset_ok && contradiction_ok)) all_ok = false;
    if (downset_ctrl_accepted) all_controls_rejected = false;

    std::string result_str = (all_ok && all_controls_rejected) ? "PART" : "FAILS";
    std::string ctrl_str = all_controls_rejected ? "REJECTED" : "ACCEPTED";

    std::ostringstream nums;
    nums << "glynn_ranks=4,8,16; pol_ranks=" << pol3 << "," << pol4 << "," << pol5
         << "; shadow_tuples=" << sh.total_tuples << ",b32=" << sh.b[32] << ",b49=" << sh.b[49]
         << "; sieve_10sets=" << sv.total_10sets << ",ge8=" << sv.ge8_count
         << ",orbits=20/400/1200/1800,distinct_pass=0,ctrl_thr6_distinct=" << ctrl_orb.distinct_pass
         << "; sym_cross_rk=" << rk_cross << "(ctrl=" << rk_cross_ctrl << ")"
         << ",two_row_rk99=" << two_row_passed << "/" << two_row_tested
         << "(ctrl=" << rk_two_row_ctrl << ")"
         << "; z4_sz4=" << ds.z4_size4_total << ",M4=" << ds.bool4_total_downsets
         << ",sz10_downsets=" << ds.bool4_size10_count << "(6+12)"
         << ",c3_bounds=" << c3_J_lower << "<=c3<=" << c3_J_upper
         << "(ctrl_p11_upper=" << c3_p11_upper << ")";

    std::cout << "{\"result\": \"" << result_str << "\", "
              << "\"checked\": \"Exact Glynn upper bounds for T_3, T_4, T_5 (ranks 4, 8, 16); "
              << "exact polarization ranks of P_3, P_4, P_5 (9, 36, 100); "
              << "Example 1 / Table 1 star-arc saturated dimensions for p=5,10,15,16; "
              << "Proposition 2 double-axis shadow over all 1,024 families and 184,756 tuples (b(32)=59, b(49)=78); "
              << "Table 3 exhaustive ten-cell two-plane sieve over all 3,268,760 subsets and 4 symmetry orbits; "
              << "Lemma 7 exact Q-ranks and 1D kernels of 100-variable symmetry systems (cross rank 100, all 56 two-row subsets rank 99); "
              << "Lemma 9(a) mixed-block ranks on elementary/diagonal maps; "
              << "Section 4 exact downset enumerations in Z_{>=0}^4 (size 4) and {0,1}^4 (sizes 5, 10) giving 60<=c_3(J)<=50\", "
              << "\"not_checked\": \"Non-computational algebraic-geometry reductions over arbitrary characteristic-zero fields "
              << "(Zariski closure, Grassmannian properness, DVR arc existence, Borel fixed-point theorem, pole-immune annihilator lifting, "
              << "Smith normal form saturation, and local Artinian pullback structure)\", "
              << "\"control\": \"" << ctrl_str << "\", "
              << "\"numbers\": \"" << nums.str() << "\"}\n";

    return (all_ok && all_controls_rejected) ? 0 : 1;
}
