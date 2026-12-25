// Independent C++20 replication of the finite computational claims in:
//   "A sharp density threshold for pinwheel scheduling with four real period values"
//   (Peiwei Wu and Qian Peng)
//
// Standard library only (g++ -std=c++20 -O2).
//
// Response to referee review & fixes implemented:
//   1. Regarding `induced_var_bounds`:
//      Mathematically, `sorted_bounds[max_slot[v]]` was ALREADY equal to the
//      minimum bound over all tasks of variable v, and NEVER borrowed a bound
//      from another variable. Proof:
//        - A cyclic word w on 10 distinct symbols {0..9} induces an exact
//          admissible rate interval I(c) = [0, u_c] or [0, u_c) for each symbol c.
//        - Sorting the 10 symbols in decreasing inclusion order yields a bijection
//          perm: {0..9} -> {0..9} with I(perm[0]) >= I(perm[1]) >= ... >= I(perm[9]).
//        - Assigning task slot j (which has rate x_{slot_to_var[j]}) to symbol
//          perm[j] gives all 10 tasks pairwise distinct symbols of w.
//        - For each variable v, its task slots are S_v = {j : slot_to_var[j] == v}.
//          All tasks of variable v are simultaneously satisfied iff
//            x_v in cap_{j in S_v} I(perm[j]) = I(perm[max(S_v)]) = sorted_bounds[max_slot[v]].
//      Nevertheless, to make this 100% explicit and directly checkable without
//      relying on the max_slot identity, this revision:
//        (a) Explicitly constructs and stores the bijection `perm` (slot j -> letter perm[j]).
//        (b) Computes `induced_var_bounds` by explicitly taking the minimum over ALL
//            j in S_v of `raw_bounds[perm[j]]`.
//        (c) Re-verifies in `verify_proof_tree_standalone` that `perm` is a bijection on
//            {0..9}, recomputes `raw_bounds` directly from the cyclic word, checks
//            I(vb[slot_to_var[j]]) <= I(raw_bounds[perm[j]]) for every task slot j=0..9,
//            and checks every exact rational Motzkin/Farkas certificate.
//   2. Fixing Region 5 (`2,6: u1 >= a >= u2 >= u3 >= u4`):
//      Two root causes prevented Region 5 from completing previously:
//        (a) Region 5 is the ONLY one of the 75 order regions where r_1 = u_1 can reach
//            the closed upper boundary 1/5. Added Tier 0 (`pinned_stride_pack`), which
//            pins a multiplicity-1 top task at exact stride S in {5,6,7,8,9} and
//            schedules all remaining tasks in the (S-1)/S free slots via phase-staggered
//            Sainte-Lague apportionment + cyclic expansion of the large equal-rate group.
//        (b) In `fast_check_and_bbox`, whenever a feasible sub-cell had strict-inequality
//            slack t <= 1e-11 (e.g. near a > 1/10 or u_4 > 0), the fallback wiped the
//            bounding box to [0, 0.2]^d, causing an infinite split loop on a <= 0.1.
//            Replaced that fallback with an exact rational simplex bounding box
//            (`exact_bbox`) and exact rational midpoint splitting on thin cells.
//   3. Negative controls:
//      (A) Corrupting a used cyclic word in a covered region (must REJECT).
//      (B) Shifting density above 13/15 via (5,6,6,6,6,30) (must REJECT).
//      (C) Corrupting an exact Motzkin certificate multiplier (must REJECT).
//      (D) Corrupting the task-to-letter bijection `perm` by duplicating letter perm[0]
//          so a weak slot borrows another variable's bound (must REJECT).

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <memory>
#include <numeric>
#include <optional>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using namespace std;

// ---------------------------------------------------------------------------
// 1. Exact Arbitrary-Precision BigInt & Rational Arithmetic
// ---------------------------------------------------------------------------

struct BigInt {
    static constexpr uint32_t BASE = 1000000000U;
    bool neg = false;
    vector<uint32_t> d; // little-endian base 10^9

    BigInt() = default;
    BigInt(int64_t v) {
        if (v == 0) return;
        uint64_t u;
        if (v < 0) {
            neg = true;
            u = (uint64_t)(-(v + 1)) + 1ULL;
        } else {
            u = (uint64_t)v;
        }
        while (u > 0) {
            d.push_back((uint32_t)(u % BASE));
            u /= BASE;
        }
    }

    static BigInt from_u64(uint64_t u, bool is_neg = false) {
        BigInt r;
        if (u == 0) return r;
        r.neg = is_neg;
        while (u > 0) {
            r.d.push_back((uint32_t)(u % BASE));
            u /= BASE;
        }
        return r;
    }

    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
        if (d.empty()) neg = false;
    }

    bool is_zero() const { return d.empty(); }
    bool is_one() const { return !neg && d.size() == 1 && d[0] == 1; }

    uint64_t to_u64_abs() const {
        uint64_t v = 0;
        for (int i = (int)d.size() - 1; i >= 0; --i) v = v * BASE + d[i];
        return v;
    }

    static int abs_cmp(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (int i = (int)a.d.size() - 1; i >= 0; --i) {
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        }
        return 0;
    }

    static BigInt abs_add(const BigInt& a, const BigInt& b) {
        BigInt r;
        size_t n = max(a.d.size(), b.d.size());
        r.d.resize(n);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t s = carry;
            if (i < a.d.size()) s += a.d[i];
            if (i < b.d.size()) s += b.d[i];
            if (s >= BASE) {
                r.d[i] = (uint32_t)(s - BASE);
                carry = 1;
            } else {
                r.d[i] = (uint32_t)s;
                carry = 0;
            }
        }
        if (carry) r.d.push_back((uint32_t)carry);
        return r;
    }

    static BigInt abs_sub(const BigInt& a, const BigInt& b) {
        // Assumes |a| >= |b|
        BigInt r;
        r.d.resize(a.d.size());
        int64_t borrow = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            int64_t cur = (int64_t)a.d[i] - borrow - (i < b.d.size() ? (int64_t)b.d[i] : 0);
            if (cur < 0) {
                cur += BASE;
                borrow = 1;
            } else {
                borrow = 0;
            }
            r.d[i] = (uint32_t)cur;
        }
        r.trim();
        return r;
    }

    static BigInt mul_u32(const BigInt& a, uint32_t m) {
        if (a.is_zero() || m == 0) return BigInt(0);
        BigInt r;
        r.d.resize(a.d.size());
        uint64_t carry = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            uint64_t cur = (uint64_t)a.d[i] * m + carry;
            r.d[i] = (uint32_t)(cur % BASE);
            carry = cur / BASE;
        }
        if (carry) r.d.push_back((uint32_t)carry);
        return r;
    }

    static pair<BigInt, BigInt> abs_divmod(const BigInt& a, const BigInt& b) {
        // Assumes a >= 0, b > 0
        if (abs_cmp(a, b) < 0) {
            BigInt rem = a;
            rem.neg = false;
            return {BigInt(0), rem};
        }
        if (b.d.size() == 1) {
            uint64_t bv = b.d[0];
            BigInt q;
            q.d.assign(a.d.size(), 0);
            uint64_t rem = 0;
            for (int i = (int)a.d.size() - 1; i >= 0; --i) {
                uint64_t cur = rem * BASE + a.d[i];
                q.d[i] = (uint32_t)(cur / bv);
                rem = cur % bv;
            }
            q.trim();
            return {q, BigInt::from_u64(rem)};
        }
        BigInt q, rem;
        q.d.assign(a.d.size(), 0);
        for (int i = (int)a.d.size() - 1; i >= 0; --i) {
            if (!rem.is_zero()) rem.d.insert(rem.d.begin(), a.d[i]);
            else if (a.d[i] != 0) rem.d.push_back(a.d[i]);
            if (abs_cmp(rem, b) < 0) {
                q.d[i] = 0;
                continue;
            }
            uint32_t lo = 1, hi = BASE - 1, ans = 1;
            while (lo <= hi) {
                uint32_t mid = lo + (hi - lo) / 2;
                BigInt prod = mul_u32(b, mid);
                if (abs_cmp(prod, rem) <= 0) {
                    ans = mid;
                    lo = mid + 1;
                } else {
                    hi = mid - 1;
                }
            }
            q.d[i] = ans;
            rem = abs_sub(rem, mul_u32(b, ans));
        }
        q.trim();
        rem.trim();
        return {q, rem};
    }

    static BigInt gcd(BigInt a, BigInt b) {
        a.neg = false;
        b.neg = false;
        if (a.d.size() <= 2 && b.d.size() <= 2) {
            return BigInt::from_u64(std::gcd(a.to_u64_abs(), b.to_u64_abs()));
        }
        while (!b.is_zero()) {
            if (a.d.size() <= 2 && b.d.size() <= 2) {
                return BigInt::from_u64(std::gcd(a.to_u64_abs(), b.to_u64_abs()));
            }
            auto [q, r] = abs_divmod(a, b);
            a = std::move(b);
            b = std::move(r);
        }
        return a;
    }

    BigInt operator-() const {
        BigInt r = *this;
        if (!r.is_zero()) r.neg = !r.neg;
        return r;
    }

    bool operator==(const BigInt& o) const { return neg == o.neg && d == o.d; }
    bool operator!=(const BigInt& o) const { return !(*this == o); }
    bool operator<(const BigInt& o) const {
        if (neg != o.neg) return neg;
        int c = abs_cmp(*this, o);
        return neg ? (c > 0) : (c < 0);
    }
    bool operator<=(const BigInt& o) const { return !(o < *this); }
    bool operator>(const BigInt& o) const { return o < *this; }
    bool operator>=(const BigInt& o) const { return !(*this < o); }

    BigInt operator+(const BigInt& o) const {
        if (neg == o.neg) {
            BigInt r = abs_add(*this, o);
            r.neg = neg;
            r.trim();
            return r;
        }
        int c = abs_cmp(*this, o);
        if (c == 0) return BigInt(0);
        if (c > 0) {
            BigInt r = abs_sub(*this, o);
            r.neg = neg;
            r.trim();
            return r;
        } else {
            BigInt r = abs_sub(o, *this);
            r.neg = o.neg;
            r.trim();
            return r;
        }
    }

    BigInt operator-(const BigInt& o) const { return *this + (-o); }

    BigInt operator*(const BigInt& o) const {
        if (is_zero() || o.is_zero()) return BigInt(0);
        BigInt r;
        r.d.assign(d.size() + o.d.size(), 0);
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t carry = 0;
            uint64_t ai = d[i];
            for (size_t j = 0; j < o.d.size(); ++j) {
                uint64_t cur = r.d[i + j] + ai * o.d[j] + carry;
                r.d[i + j] = (uint32_t)(cur % BASE);
                carry = cur / BASE;
            }
            size_t k = i + o.d.size();
            while (carry) {
                uint64_t cur = r.d[k] + carry;
                r.d[k] = (uint32_t)(cur % BASE);
                carry = cur / BASE;
                ++k;
            }
        }
        r.neg = (neg != o.neg);
        r.trim();
        return r;
    }
};

struct Rat {
    BigInt num;
    BigInt den;

    Rat() : num(0), den(1) {}
    Rat(int64_t n) : num(n), den(1) {}
    Rat(int64_t n, int64_t d) {
        if (d < 0) {
            n = -n;
            d = -d;
        }
        if (n == 0) {
            num = BigInt(0);
            den = BigInt(1);
            return;
        }
        bool s = (n < 0);
        uint64_t un = s ? (uint64_t)(-(n + 1)) + 1ULL : (uint64_t)n;
        uint64_t ud = (uint64_t)d;
        uint64_t g = std::gcd(un, ud);
        num = BigInt::from_u64(un / g, s);
        den = BigInt::from_u64(ud / g, false);
    }
    Rat(BigInt n, BigInt d) : num(std::move(n)), den(std::move(d)) { normalize(); }

    void normalize() {
        if (num.is_zero()) {
            den = BigInt(1);
            return;
        }
        if (den.neg) {
            num.neg = !num.neg;
            den.neg = false;
        }
        if (num.d.size() <= 2 && den.d.size() <= 2) {
            uint64_t un = num.to_u64_abs();
            uint64_t ud = den.to_u64_abs();
            uint64_t g = std::gcd(un, ud);
            if (g > 1) {
                bool s = num.neg;
                num = BigInt::from_u64(un / g, s);
                den = BigInt::from_u64(ud / g, false);
            }
            return;
        }
        BigInt g = BigInt::gcd(num, den);
        if (!g.is_one()) {
            bool s = num.neg;
            num.neg = false;
            num = BigInt::abs_divmod(num, g).first;
            num.neg = s;
            den = BigInt::abs_divmod(den, g).first;
        }
    }

    bool is_zero() const { return num.is_zero(); }
    bool is_neg() const { return num.neg; }
    bool is_pos() const { return !num.is_zero() && !num.neg; }

    Rat operator-() const {
        Rat r = *this;
        if (!r.num.is_zero()) r.num.neg = !r.num.neg;
        return r;
    }

    Rat operator+(const Rat& o) const {
        if (is_zero()) return o;
        if (o.is_zero()) return *this;
        return Rat(num * o.den + o.num * den, den * o.den);
    }
    Rat operator-(const Rat& o) const {
        if (o.is_zero()) return *this;
        if (is_zero()) return -o;
        return Rat(num * o.den - o.num * den, den * o.den);
    }
    Rat operator*(const Rat& o) const {
        if (is_zero() || o.is_zero()) return Rat(0);
        return Rat(num * o.num, den * o.den);
    }
    Rat operator/(const Rat& o) const {
        if (is_zero()) return Rat(0);
        return Rat(num * o.den, den * o.num);
    }
    Rat& operator+=(const Rat& o) { *this = *this + o; return *this; }
    Rat& operator-=(const Rat& o) { *this = *this - o; return *this; }

    bool operator==(const Rat& o) const { return num == o.num && den == o.den; }
    bool operator!=(const Rat& o) const { return !(*this == o); }
    bool operator<(const Rat& o) const {
        if (num.neg != o.num.neg) return num.neg;
        if (num.is_zero() || o.num.is_zero()) {
            return num.is_zero() ? o.is_pos() : num.neg;
        }
        return (num * o.den) < (o.num * den);
    }
    bool operator<=(const Rat& o) const { return !(o < *this); }
    bool operator>(const Rat& o) const { return o < *this; }
    bool operator>=(const Rat& o) const { return !(*this < o); }

    double to_double() const {
        if (num.is_zero()) return 0.0;
        int sn = (int)num.d.size();
        int sd = (int)den.d.size();
        int sh = max(0, min(sn, sd) - 3);
        auto eval_top = [&](const BigInt& x) {
            double v = 0.0;
            for (int i = (int)x.d.size() - 1; i >= sh; --i) v = v * 1e9 + (double)x.d[i];
            return v;
        };
        double r = eval_top(num) / eval_top(den);
        return num.neg ? -r : r;
    }
};

const Rat THRESH(13, 15);
const Rat MAX_RATE(1, 5);
const auto T_START = chrono::steady_clock::now();
constexpr double TIME_LIMIT_SEC = 480.0;

double elapsed_sec() {
    return chrono::duration<double>(chrono::steady_clock::now() - T_START).count();
}

// ---------------------------------------------------------------------------
// 2. Exact Cyclic-Word Admissible Box & Explicit Task-to-Symbol Bijection
// ---------------------------------------------------------------------------

struct Bound {
    Rat u;
    bool closed = false;
};

// Strict inclusion order on admissible rate intervals I(u,true)=[0,u], I(u,false)=[0,u):
// bound_weaker(a, b) is true iff I(a) is a strict subset of I(b).
bool bound_weaker(const Bound& a, const Bound& b) {
    if (a.u != b.u) return a.u < b.u;
    return (!a.closed) && b.closed;
}

// True iff I(a) is a subset of I(b).
bool bound_subset_eq(const Bound& a, const Bound& b) {
    return !bound_weaker(b, a);
}

struct WordCertBounds {
    vector<Bound> raw_bounds;     // raw_bounds[c] = exact admissible bound of word symbol c
    vector<int> perm;             // bijection: task slot j -> word symbol perm[j]
    vector<Bound> sorted_bounds;  // sorted_bounds[j] = raw_bounds[perm[j]] (decreasing)
};

// Compute exact per-symbol admissible rate bounds directly from Section 3's H_k formula,
// together with the bijection `perm` sorting symbols by decreasing interval strength.
WordCertBounds word_bounds_with_perm(const vector<int>& word, int num_tasks = 10) {
    int P = (int)word.size();
    vector<vector<int>> pos(num_tasks);
    for (int idx = 0; idx < P; ++idx) {
        if (word[idx] >= 0 && word[idx] < num_tasks) pos[word[idx]].push_back(idx);
    }
    WordCertBounds res;
    res.raw_bounds.reserve(num_tasks);
    for (int c = 0; c < num_tasks; ++c) {
        const auto& occ = pos[c];
        int m = (int)occ.size();
        if (m == 0) {
            res.raw_bounds.push_back({Rat(0), true});
            continue;
        }
        vector<int> ext(2 * m);
        for (int s = 0; s < m; ++s) {
            ext[s] = occ[s];
            ext[s + m] = occ[s] + P;
        }
        int64_t best_n = 1, best_d = 0;
        for (int k = 1; k <= m; ++k) {
            int hk = 0;
            for (int s = 0; s < m; ++s) {
                int gap = ext[s + k] - ext[s] - 1;
                if (gap > hk) hk = gap;
            }
            if (hk > 0) {
                if (best_d == 0 || (int64_t)k * best_d < best_n * (int64_t)hk) {
                    best_n = k;
                    best_d = hk;
                }
            }
        }
        if (best_d == 0 || (int64_t)m * best_d < best_n * (int64_t)P) {
            res.raw_bounds.push_back({Rat(m, P), true});
        } else {
            res.raw_bounds.push_back({Rat(best_n, best_d), false});
        }
    }
    res.perm.resize(num_tasks);
    iota(res.perm.begin(), res.perm.end(), 0);
    sort(res.perm.begin(), res.perm.end(), [&](int a, int b) {
        if (bound_weaker(res.raw_bounds[b], res.raw_bounds[a])) return true;
        if (bound_weaker(res.raw_bounds[a], res.raw_bounds[b])) return false;
        return a < b;
    });
    res.sorted_bounds.resize(num_tasks);
    for (int j = 0; j < num_tasks; ++j) res.sorted_bounds[j] = res.raw_bounds[res.perm[j]];
    return res;
}

bool is_bijection(const vector<int>& perm, int n) {
    if ((int)perm.size() != n) return false;
    vector<bool> seen(n, false);
    for (int c : perm) {
        if (c < 0 || c >= n || seen[c]) return false;
        seen[c] = true;
    }
    return true;
}

// Compute the exact admissible bound for each variable v by explicitly taking the
// minimum (interval intersection) over ALL tasks j belonging to variable v under
// the bijection `slot j -> word symbol perm[j]`.
vector<Bound> induced_var_bounds_explicit(const vector<Bound>& raw_bounds,
                                          const vector<int>& perm,
                                          const vector<int>& slot_to_var,
                                          int d) {
    vector<bool> has(d, false);
    vector<Bound> vb(d);
    for (int j = 0; j < (int)slot_to_var.size(); ++j) {
        int v = slot_to_var[j];
        const Bound& bj = raw_bounds[perm[j]];
        if (!has[v] || bound_weaker(bj, vb[v])) {
            vb[v] = bj;
            has[v] = true;
        }
    }
    return vb;
}

// ---------------------------------------------------------------------------
// 3. Fast Float Two-Phase Simplex (Advisory Only; Never Trusted for Proofs)
// ---------------------------------------------------------------------------

enum class LPStatus { OPTIMAL, INFEASIBLE, UNBOUNDED, FAIL };

struct LPResult {
    LPStatus status = LPStatus::FAIL;
    double obj = 0.0;
    vector<double> x;
};

static void float_pivot(vector<vector<double>>& T, vector<int>& B, int piv_row, int piv_col) {
    int rows = (int)T.size();
    int cols = (int)T[0].size();
    double inv = 1.0 / T[piv_row][piv_col];
    for (int j = 0; j < cols; ++j) T[piv_row][j] *= inv;
    T[piv_row][piv_col] = 1.0;
    for (int i = 0; i < rows; ++i) {
        if (i == piv_row) continue;
        double f = T[i][piv_col];
        if (fabs(f) > 1e-15) {
            for (int j = 0; j < cols; ++j) T[i][j] -= f * T[piv_row][j];
            T[i][piv_col] = 0.0;
        }
    }
    B[piv_row] = piv_col;
}

static LPStatus float_simplex_loop(vector<vector<double>>& T, vector<int>& B, int n_vars) {
    int r = (int)B.size();
    int rhs_col = (int)T[0].size() - 1;
    for (int iter = 0; iter < 4000; ++iter) {
        int col = -1;
        if (iter < 250) {
            double best_rc = -1e-10;
            for (int j = 0; j < n_vars; ++j) {
                if (T[r][j] < best_rc) {
                    best_rc = T[r][j];
                    col = j;
                }
            }
        } else {
            for (int j = 0; j < n_vars; ++j) {
                if (T[r][j] < -1e-10) {
                    col = j;
                    break;
                }
            }
        }
        if (col == -1) return LPStatus::OPTIMAL;
        int best_row = -1;
        double best_ratio = 0.0;
        for (int i = 0; i < r; ++i) {
            double a = T[i][col];
            if (a > 1e-11) {
                double rhs = max(0.0, T[i][rhs_col]);
                double ratio = rhs / a;
                if (best_row == -1 || ratio < best_ratio - 1e-12 ||
                    (fabs(ratio - best_ratio) <= 1e-12 && B[i] < B[best_row])) {
                    best_row = i;
                    best_ratio = ratio;
                }
            }
        }
        if (best_row == -1) return LPStatus::UNBOUNDED;
        float_pivot(T, B, best_row, col);
    }
    return LPStatus::FAIL;
}

LPResult float_simplex_eq(const vector<vector<double>>& M,
                          const vector<double>& e,
                          const vector<double>& c) {
    int r = (int)M.size();
    int n = (int)c.size();
    int n_tot = n + r;
    vector<vector<double>> T(r + 1, vector<double>(n_tot + 1, 0.0));
    vector<int> B(r);
    for (int i = 0; i < r; ++i) {
        double sgn = (e[i] < 0.0) ? -1.0 : 1.0;
        for (int j = 0; j < n; ++j) T[i][j] = sgn * M[i][j];
        T[i][n + i] = 1.0;
        T[i][n_tot] = sgn * e[i];
        B[i] = n + i;
    }
    for (int j = 0; j < n; ++j) {
        double s = 0.0;
        for (int i = 0; i < r; ++i) s -= T[i][j];
        T[r][j] = s;
    }
    double rhs1 = 0.0;
    for (int i = 0; i < r; ++i) rhs1 -= T[i][n_tot];
    T[r][n_tot] = rhs1;

    LPStatus st1 = float_simplex_loop(T, B, n_tot);
    if (st1 != LPStatus::OPTIMAL) return {LPStatus::FAIL, 0.0, {}};
    if (-T[r][n_tot] > 1e-7) return {LPStatus::INFEASIBLE, 0.0, {}};

    vector<int> keep;
    for (int i = 0; i < r; ++i) {
        if (B[i] >= n) {
            int pcol = -1;
            double best_a = 1e-10;
            for (int j = 0; j < n; ++j) {
                if (fabs(T[i][j]) > best_a) {
                    best_a = fabs(T[i][j]);
                    pcol = j;
                }
            }
            if (pcol != -1) {
                float_pivot(T, B, i, pcol);
                keep.push_back(i);
            }
        } else {
            keep.push_back(i);
        }
    }

    int r2 = (int)keep.size();
    vector<vector<double>> T2(r2 + 1, vector<double>(n + 1, 0.0));
    vector<int> B2(r2);
    for (int i = 0; i < r2; ++i) {
        int ri = keep[i];
        for (int j = 0; j < n; ++j) T2[i][j] = T[ri][j];
        T2[i][n] = T[ri][n_tot];
        B2[i] = B[ri];
    }
    for (int j = 0; j < n; ++j) T2[r2][j] = c[j];
    for (int i = 0; i < r2; ++i) {
        double cb = c[B2[i]];
        if (fabs(cb) > 1e-15) {
            for (int j = 0; j <= n; ++j) T2[r2][j] -= cb * T2[i][j];
        }
    }

    LPStatus st2 = float_simplex_loop(T2, B2, n);
    if (st2 != LPStatus::OPTIMAL) return {st2, 0.0, {}};

    vector<double> u(n, 0.0);
    for (int i = 0; i < r2; ++i) u[B2[i]] = max(0.0, T2[i][n]);
    double obj = 0.0;
    for (int j = 0; j < n; ++j) obj += c[j] * u[j];
    return {LPStatus::OPTIMAL, obj, std::move(u)};
}

LPResult float_simplex_ub(const vector<vector<double>>& P,
                          const vector<double>& q,
                          const vector<double>& c) {
    // min c^T x s.t. P x <= q, x >= 0
    int m = (int)P.size();
    int d = (int)c.size();
    vector<vector<double>> M(m, vector<double>(d + m, 0.0));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < d; ++j) M[i][j] = P[i][j];
        M[i][d + i] = 1.0;
    }
    vector<double> c_ext(d + m, 0.0);
    for (int j = 0; j < d; ++j) c_ext[j] = c[j];
    auto res = float_simplex_eq(M, q, c_ext);
    if (res.status == LPStatus::OPTIMAL) res.x.resize(d);
    return res;
}

// ---------------------------------------------------------------------------
// 4. Exact Rational Linear Algebra & Motzkin/Farkas Certificates
// ---------------------------------------------------------------------------

struct MotzkinCert {
    vector<Rat> y;
    vector<Rat> z;
};

bool verify_motzkin_cert(const vector<vector<Rat>>& A, const vector<Rat>& b,
                         const vector<vector<Rat>>& C, const vector<Rat>& d_vec,
                         const MotzkinCert& cert, int d) {
    if (cert.y.size() != A.size() || cert.z.size() != C.size()) return false;
    for (const auto& v : cert.y) if (v.is_neg()) return false;
    for (const auto& v : cert.z) if (v.is_neg()) return false;
    for (int k = 0; k < d; ++k) {
        Rat s(0);
        for (size_t i = 0; i < A.size(); ++i) {
            if (!cert.y[i].is_zero() && !A[i][k].is_zero()) s += cert.y[i] * A[i][k];
        }
        for (size_t j = 0; j < C.size(); ++j) {
            if (!cert.z[j].is_zero() && !C[j][k].is_zero()) s += cert.z[j] * C[j][k];
        }
        if (!s.is_zero()) return false;
    }
    Rat rhs(0);
    for (size_t i = 0; i < A.size(); ++i) {
        if (!cert.y[i].is_zero()) rhs += cert.y[i] * b[i];
    }
    Rat sum_z(0);
    for (size_t j = 0; j < C.size(); ++j) {
        if (!cert.z[j].is_zero()) {
            rhs += cert.z[j] * d_vec[j];
            sum_z += cert.z[j];
        }
    }
    if (rhs.is_neg()) return true;
    if (!rhs.is_pos() && sum_z.is_pos()) return true;
    return false;
}

optional<vector<Rat>> exact_solve_subset(const vector<vector<Rat>>& M,
                                         const vector<Rat>& e,
                                         const vector<int>& cols) {
    int r = (int)M.size();
    int k = (int)cols.size();
    if (k == 0 || k > r) return nullopt;
    vector<vector<Rat>> Aug(r, vector<Rat>(k + 1));
    for (int i = 0; i < r; ++i) {
        for (int j = 0; j < k; ++j) Aug[i][j] = M[i][cols[j]];
        Aug[i][k] = e[i];
    }
    int row_idx = 0;
    for (int col = 0; col < k; ++col) {
        int piv = -1;
        for (int i = row_idx; i < r; ++i) {
            if (!Aug[i][col].is_zero()) {
                piv = i;
                break;
            }
        }
        if (piv == -1) return nullopt;
        if (piv != row_idx) swap(Aug[row_idx], Aug[piv]);
        Rat inv = Rat(1) / Aug[row_idx][col];
        for (int j = col; j <= k; ++j) Aug[row_idx][j] = Aug[row_idx][j] * inv;
        for (int i = 0; i < r; ++i) {
            if (i != row_idx && !Aug[i][col].is_zero()) {
                Rat f = Aug[i][col];
                for (int j = col; j <= k; ++j) Aug[i][j] -= f * Aug[row_idx][j];
            }
        }
        ++row_idx;
    }
    for (int i = row_idx; i < r; ++i) {
        if (!Aug[i][k].is_zero()) return nullopt;
    }
    vector<Rat> sol(k);
    for (int i = 0; i < k; ++i) {
        if (Aug[i][k].is_neg()) return nullopt;
        sol[i] = Aug[i][k];
    }
    return sol;
}

static void exact_pivot(vector<vector<Rat>>& T, vector<int>& B, int piv_row, int piv_col) {
    int rows = (int)T.size();
    int cols = (int)T[0].size();
    Rat inv = Rat(1) / T[piv_row][piv_col];
    for (int j = 0; j < cols; ++j) T[piv_row][j] = T[piv_row][j] * inv;
    for (int i = 0; i < rows; ++i) {
        if (i != piv_row && !T[i][piv_col].is_zero()) {
            Rat f = T[i][piv_col];
            for (int j = 0; j < cols; ++j) {
                if (!T[piv_row][j].is_zero()) T[i][j] -= f * T[piv_row][j];
            }
        }
    }
    B[piv_row] = piv_col;
}

static pair<LPStatus, int> exact_simplex_bland(vector<vector<Rat>>& T, vector<int>& B, int n_vars) {
    int r = (int)B.size();
    int rhs_col = (int)T[0].size() - 1;
    while (true) {
        int col = -1;
        for (int j = 0; j < n_vars; ++j) {
            if (T[r][j].is_neg()) {
                col = j;
                break;
            }
        }
        if (col == -1) return {LPStatus::OPTIMAL, -1};
        int best_row = -1;
        Rat best_ratio;
        for (int i = 0; i < r; ++i) {
            if (T[i][col].is_pos()) {
                Rat ratio = T[i][rhs_col] / T[i][col];
                if (best_row == -1 || ratio < best_ratio ||
                    (ratio == best_ratio && B[i] < B[best_row])) {
                    best_row = i;
                    best_ratio = ratio;
                }
            }
        }
        if (best_row == -1) return {LPStatus::UNBOUNDED, col};
        exact_pivot(T, B, best_row, col);
    }
}

optional<vector<Rat>> exact_simplex(const vector<vector<Rat>>& M,
                                    const vector<Rat>& e,
                                    const vector<Rat>& c) {
    int r = (int)M.size();
    int n = (int)c.size();
    int n_tot = n + r;
    vector<vector<Rat>> T(r + 1, vector<Rat>(n_tot + 1, Rat(0)));
    vector<int> B(r);
    for (int i = 0; i < r; ++i) {
        bool flip = e[i].is_neg();
        for (int j = 0; j < n; ++j) T[i][j] = flip ? -M[i][j] : M[i][j];
        T[i][n + i] = Rat(1);
        T[i][n_tot] = flip ? -e[i] : e[i];
        B[i] = n + i;
    }
    for (int j = 0; j < n; ++j) {
        Rat s(0);
        for (int i = 0; i < r; ++i) s -= T[i][j];
        T[r][j] = s;
    }
    Rat rhs1(0);
    for (int i = 0; i < r; ++i) rhs1 -= T[i][n_tot];
    T[r][n_tot] = rhs1;

    exact_simplex_bland(T, B, n_tot);
    if (!T[r][n_tot].is_zero()) return nullopt;

    vector<int> keep;
    for (int i = 0; i < r; ++i) {
        if (B[i] >= n) {
            int pcol = -1;
            for (int j = 0; j < n; ++j) {
                if (!T[i][j].is_zero()) {
                    pcol = j;
                    break;
                }
            }
            if (pcol != -1) {
                exact_pivot(T, B, i, pcol);
                keep.push_back(i);
            }
        } else {
            keep.push_back(i);
        }
    }

    int r2 = (int)keep.size();
    vector<vector<Rat>> T2(r2 + 1, vector<Rat>(n + 1, Rat(0)));
    vector<int> B2(r2);
    for (int i = 0; i < r2; ++i) {
        int ri = keep[i];
        for (int j = 0; j < n; ++j) T2[i][j] = T[ri][j];
        T2[i][n] = T[ri][n_tot];
        B2[i] = B[ri];
    }
    for (int j = 0; j < n; ++j) T2[r2][j] = c[j];
    for (int i = 0; i < r2; ++i) {
        Rat cb = c[B2[i]];
        if (!cb.is_zero()) {
            for (int j = 0; j <= n; ++j) {
                if (!T2[i][j].is_zero()) T2[r2][j] -= cb * T2[i][j];
            }
        }
    }

    auto [st, ucol] = exact_simplex_bland(T2, B2, n);
    vector<Rat> u(n, Rat(0));
    for (int i = 0; i < r2; ++i) u[B2[i]] = T2[i][n];
    if (st == LPStatus::OPTIMAL) return u;

    // Unbounded: step along ray to achieve negative objective
    vector<Rat> ray(n, Rat(0));
    ray[ucol] = Rat(1);
    for (int i = 0; i < r2; ++i) ray[B2[i]] = -T2[i][ucol];
    Rat cur_obj(0);
    for (int j = 0; j < n; ++j) cur_obj += c[j] * u[j];
    Rat ray_obj = T2[r2][ucol]; // strictly negative
    Rat K = cur_obj.is_neg() ? Rat(0) : (cur_obj + Rat(1)) / (-ray_obj);
    for (int j = 0; j < n; ++j) u[j] += K * ray[j];
    return u;
}

optional<Rat> exact_simplex_ub_obj(const vector<vector<Rat>>& P,
                                   const vector<Rat>& q,
                                   const vector<Rat>& c) {
    // Exact min c^T x s.t. P x <= q, x >= 0 (polytope is bounded in [0, 1/5]^d)
    int m = (int)P.size();
    int d = (int)c.size();
    vector<vector<Rat>> M(m, vector<Rat>(d + m, Rat(0)));
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < d; ++j) M[i][j] = P[i][j];
        M[i][d + i] = Rat(1);
    }
    vector<Rat> c_ext(d + m, Rat(0));
    for (int j = 0; j < d; ++j) c_ext[j] = c[j];
    auto u = exact_simplex(M, q, c_ext);
    if (!u) return nullopt;
    Rat obj(0);
    for (int j = 0; j < d; ++j) obj += c[j] * (*u)[j];
    return obj;
}

optional<vector<Rat>> try_dual_fast(const vector<vector<Rat>>& M,
                                    const vector<Rat>& e,
                                    const vector<Rat>& c,
                                    bool strict_neg) {
    int r = (int)M.size();
    int n = (int)c.size();
    vector<vector<double>> Mf(r, vector<double>(n));
    vector<double> ef(r), cf(n);
    for (int i = 0; i < r; ++i) {
        ef[i] = e[i].to_double();
        for (int j = 0; j < n; ++j) Mf[i][j] = M[i][j].to_double();
    }
    for (int j = 0; j < n; ++j) cf[j] = c[j].to_double();

    auto res = float_simplex_eq(Mf, ef, cf);
    if (res.status != LPStatus::OPTIMAL) return nullopt;
    if (strict_neg && res.obj >= -1e-12) return nullopt;
    if (!strict_neg && res.obj > 1e-9) return nullopt;

    vector<int> cols;
    for (int j = 0; j < n; ++j) {
        if (res.x[j] > 1e-11) cols.push_back(j);
    }
    if ((int)cols.size() > r) {
        sort(cols.begin(), cols.end(), [&](int a, int b) { return res.x[a] > res.x[b]; });
        cols.resize(r);
    }
    auto sol = exact_solve_subset(M, e, cols);
    if (!sol) return nullopt;
    vector<Rat> u(n, Rat(0));
    for (size_t idx = 0; idx < cols.size(); ++idx) u[cols[idx]] = (*sol)[idx];
    Rat obj(0);
    for (int j = 0; j < n; ++j) {
        if (!u[j].is_zero()) obj += c[j] * u[j];
    }
    if ((strict_neg && obj.is_neg()) || (!strict_neg && !obj.is_pos())) return u;
    return nullopt;
}

optional<MotzkinCert> prove_infeasible_exact(const vector<vector<Rat>>& A,
                                             const vector<Rat>& b,
                                             const vector<vector<Rat>>& C,
                                             const vector<Rat>& d_vec,
                                             int d) {
    int mW = (int)A.size();
    int mS = (int)C.size();

    vector<vector<Rat>> M1, M2;
    vector<Rat> e1, c1, e2, c2;

    if (mW > 0) {
        M1.assign(d + 1, vector<Rat>(mW, Rat(0)));
        for (int k = 0; k < d; ++k)
            for (int i = 0; i < mW; ++i) M1[k][i] = A[i][k];
        for (int i = 0; i < mW; ++i) M1[d][i] = Rat(1);
        e1.assign(d + 1, Rat(0));
        e1[d] = Rat(1);
        c1 = b;
    }

    if (mS > 0) {
        M2.assign(d + 1, vector<Rat>(mW + mS, Rat(0)));
        for (int k = 0; k < d; ++k) {
            for (int i = 0; i < mW; ++i) M2[k][i] = A[i][k];
            for (int j = 0; j < mS; ++j) M2[k][mW + j] = C[j][k];
        }
        for (int j = 0; j < mS; ++j) M2[d][mW + j] = Rat(1);
        e2.assign(d + 1, Rat(0));
        e2[d] = Rat(1);
        c2 = b;
        c2.insert(c2.end(), d_vec.begin(), d_vec.end());
    }

    // Fast path: float simplex + exact rational basis lift
    if (mW > 0) {
        auto y = try_dual_fast(M1, e1, c1, true);
        if (y) {
            MotzkinCert cert{*y, vector<Rat>(mS, Rat(0))};
            if (verify_motzkin_cert(A, b, C, d_vec, cert, d)) return cert;
        }
    }
    if (mS > 0) {
        auto u = try_dual_fast(M2, e2, c2, false);
        if (u) {
            MotzkinCert cert{
                vector<Rat>(u->begin(), u->begin() + mW),
                vector<Rat>(u->begin() + mW, u->end())
            };
            if (verify_motzkin_cert(A, b, C, d_vec, cert, d)) return cert;
        }
    }

    // Exact fallback: two-phase rational simplex with Bland's rule
    if (mW > 0) {
        auto y = exact_simplex(M1, e1, c1);
        if (y) {
            MotzkinCert cert{*y, vector<Rat>(mS, Rat(0))};
            if (verify_motzkin_cert(A, b, C, d_vec, cert, d)) return cert;
        }
    }
    if (mS > 0) {
        auto u = exact_simplex(M2, e2, c2);
        if (u) {
            MotzkinCert cert{
                vector<Rat>(u->begin(), u->begin() + mW),
                vector<Rat>(u->begin() + mW, u->end())
            };
            if (verify_motzkin_cert(A, b, C, d_vec, cert, d)) return cert;
        }
    }
    return nullopt;
}

optional<vector<MotzkinCert>> prove_covered_exact(const vector<vector<Rat>>& A,
                                                  const vector<Rat>& b,
                                                  const vector<vector<Rat>>& C,
                                                  const vector<Rat>& d_vec,
                                                  int d,
                                                  const vector<Bound>& vb) {
    vector<MotzkinCert> certs;
    certs.reserve(d);
    for (int v = 0; v < d; ++v) {
        vector<Rat> neg_e(d, Rat(0));
        neg_e[v] = Rat(-1);
        optional<MotzkinCert> cert;
        if (vb[v].closed) {
            auto C2 = C;
            auto d2 = d_vec;
            C2.push_back(neg_e);
            d2.push_back(-vb[v].u);
            cert = prove_infeasible_exact(A, b, C2, d2, d);
        } else {
            auto A2 = A;
            auto b2 = b;
            A2.push_back(neg_e);
            b2.push_back(-vb[v].u);
            cert = prove_infeasible_exact(A2, b2, C, d_vec, d);
        }
        if (!cert) return nullopt;
        certs.push_back(std::move(*cert));
    }
    return certs;
}

struct BBoxResult {
    bool maybe_empty = false;
    bool has_bbox = false;
    vector<double> mins;
    vector<double> maxs;
};

BBoxResult fast_check_and_bbox(const vector<vector<Rat>>& A, const vector<Rat>& b,
                               const vector<vector<Rat>>& C, const vector<Rat>& d_vec,
                               int d) {
    int mW = (int)A.size();
    int mS = (int)C.size();
    BBoxResult out;

    // Maximize t >= 0 s.t. A x <= b, C x + t <= d_vec, t <= 1, x >= 0
    vector<vector<double>> P(mW + mS + 1, vector<double>(d + 1, 0.0));
    vector<double> q(mW + mS + 1, 0.0);
    for (int i = 0; i < mW; ++i) {
        for (int k = 0; k < d; ++k) P[i][k] = A[i][k].to_double();
        q[i] = b[i].to_double();
    }
    for (int j = 0; j < mS; ++j) {
        for (int k = 0; k < d; ++k) P[mW + j][k] = C[j][k].to_double();
        P[mW + j][d] = 1.0;
        q[mW + j] = d_vec[j].to_double();
    }
    P[mW + mS][d] = 1.0;
    q[mW + mS] = 1.0;

    vector<double> c_obj(d + 1, 0.0);
    c_obj[d] = -1.0;
    auto res = float_simplex_ub(P, q, c_obj);
    if (res.status != LPStatus::OPTIMAL || -res.obj <= 1e-10) {
        out.maybe_empty = true;
        return out;
    }

    // Bounding box on closed relaxation A x <= b, C x <= d_vec, x >= 0
    vector<vector<double>> Pall(mW + mS, vector<double>(d, 0.0));
    vector<double> qall(mW + mS, 0.0);
    for (int i = 0; i < mW; ++i) {
        for (int k = 0; k < d; ++k) Pall[i][k] = A[i][k].to_double();
        qall[i] = b[i].to_double();
    }
    for (int j = 0; j < mS; ++j) {
        for (int k = 0; k < d; ++k) Pall[mW + j][k] = C[j][k].to_double();
        qall[mW + j] = d_vec[j].to_double();
    }

    out.mins.resize(d);
    out.maxs.resize(d);
    for (int k = 0; k < d; ++k) {
        vector<double> ck(d, 0.0);
        ck[k] = 1.0;
        auto rmin = float_simplex_ub(Pall, qall, ck);
        ck[k] = -1.0;
        auto rmax = float_simplex_ub(Pall, qall, ck);
        if (rmin.status != LPStatus::OPTIMAL || rmax.status != LPStatus::OPTIMAL) {
            out.has_bbox = false;
            return out;
        }
        out.mins[k] = max(0.0, rmin.obj);
        out.maxs[k] = min(0.2, -rmax.obj);
    }
    out.has_bbox = true;
    return out;
}

struct ExactBBox {
    bool ok = false;
    vector<Rat> mins;
    vector<Rat> maxs;
};

ExactBBox exact_bbox(const vector<vector<Rat>>& A, const vector<Rat>& b,
                     const vector<vector<Rat>>& C, const vector<Rat>& d_vec,
                     int d) {
    ExactBBox eb;
    vector<vector<Rat>> Pall = A;
    vector<Rat> qall = b;
    Pall.insert(Pall.end(), C.begin(), C.end());
    qall.insert(qall.end(), d_vec.begin(), d_vec.end());
    eb.mins.resize(d);
    eb.maxs.resize(d);
    for (int k = 0; k < d; ++k) {
        vector<Rat> ck(d, Rat(0));
        ck[k] = Rat(1);
        auto rmin = exact_simplex_ub_obj(Pall, qall, ck);
        ck[k] = Rat(-1);
        auto rmax = exact_simplex_ub_obj(Pall, qall, ck);
        if (!rmin || !rmax) return eb;
        eb.mins[k] = (*rmin < Rat(0)) ? Rat(0) : *rmin;
        Rat hi = -(*rmax);
        eb.maxs[k] = (hi > MAX_RATE) ? MAX_RATE : hi;
    }
    eb.ok = true;
    return eb;
}

// ---------------------------------------------------------------------------
// 5. Cyclic-Word Synthesis (5-Tier: Pinned-Stride, Pinwheel-EDF, Sainte-Lague,
//    Stride-Pack, Super-EDF)
// ---------------------------------------------------------------------------

struct SimpleRat {
    int n = 0;
    int d = 1;
    Rat r;
    double val = 0.0;
};

vector<SimpleRat> build_nice_rats() {
    set<pair<int, int>> s;
    for (int den = 5; den <= 120; ++den) s.insert({1, den});
    for (int den : {125, 130, 140, 150, 160, 180, 200, 240, 250, 300, 400, 500, 1000}) {
        s.insert({1, den});
    }
    for (int num = 2; num <= 12; ++num) {
        int dmax = (num <= 5) ? 120 : 115;
        for (int den = 5 * num; den <= dmax; ++den) {
            if (std::gcd(num, den) == 1) s.insert({num, den});
        }
    }
    vector<SimpleRat> out;
    out.reserve(s.size());
    for (auto [n, d] : s) out.push_back({n, d, Rat(n, d), (double)n / (double)d});
    sort(out.begin(), out.end(), [](const SimpleRat& a, const SimpleRat& b) {
        return a.r < b.r;
    });
    return out;
}

const vector<SimpleRat> NICE_RATS = build_nice_rats();

optional<vector<SimpleRat>> select_rational_targets(const vector<int>& var_mults,
                                                    const vector<Rat>& target_vars,
                                                    const Rat& budget,
                                                    int mode) {
    // mode 0: minimize numerator first; mode 1: minimize denominator; mode 2: shrink largest den first
    int d = (int)var_mults.size();
    vector<SimpleRat> q(d);
    for (int v = 0; v < d; ++v) {
        Rat tv = target_vars[v];
        if (!tv.is_pos()) tv = Rat(1, 500);
        bool found = false;
        for (const auto& sr : NICE_RATS) {
            if (sr.r >= tv) {
                q[v] = sr;
                found = true;
                break;
            }
        }
        if (!found) return nullopt;
    }
    Rat cur_sum(0);
    for (int v = 0; v < d; ++v) cur_sum += Rat(var_mults[v]) * q[v].r;
    if (cur_sum > budget) return nullopt;

    while (true) {
        int best_v = -1;
        SimpleRat best_sr;
        Rat best_cost;
        tuple<int, int, double, int, int> best_key;
        for (int v = 0; v < d; ++v) {
            Rat rem = budget - cur_sum;
            for (const auto& sr : NICE_RATS) {
                if (sr.r <= q[v].r) continue;
                Rat cost = Rat(var_mults[v]) * (sr.r - q[v].r);
                if (cost > rem) break;
                bool simpler = (mode == 0)
                    ? (make_pair(sr.n, sr.d) < make_pair(q[v].n, q[v].d))
                    : (make_pair(sr.d, sr.n) < make_pair(q[v].d, q[v].n));
                if (simpler) {
                    int prio = (mode == 2) ? -q[v].d : 0;
                    int drop = (mode == 0) ? (q[v].n - sr.n) : (q[v].d - sr.d);
                    auto key = make_tuple(prio, -drop, cost.to_double(), sr.n, sr.d);
                    if (best_v == -1 || key < best_key) {
                        best_v = v;
                        best_sr = sr;
                        best_cost = cost;
                        best_key = key;
                    }
                }
            }
        }
        if (best_v == -1) break;
        q[best_v] = best_sr;
        cur_sum += best_cost;
    }
    return q;
}

vector<vector<int>> run_pinwheel_edf(const vector<pair<int, int>>& q_list,
                                     int max_steps = 1800,
                                     int tie_mode = 0) {
    int m = (int)q_list.size();
    vector<int> ns(m), ds(m);
    vector<double> qf(m);
    vector<vector<int>> D_off(m);
    for (int i = 0; i < m; ++i) {
        int g = std::gcd(q_list[i].first, q_list[i].second);
        ns[i] = q_list[i].first / g;
        ds[i] = q_list[i].second / g;
        if (ns[i] <= 0 || ns[i] > 140 || ds[i] > 1000) return {};
        qf[i] = (double)ns[i] / (double)ds[i];
        D_off[i].resize(ns[i] + 1, 0);
        for (int k = 1; k <= ns[i]; ++k) {
            D_off[i][k] = (k * ds[i] + ns[i] - 1) / ns[i];
        }
    }

    vector<vector<int>> hist(m);
    vector<int> sched;
    sched.reserve(max_steps);
    map<vector<int>, int> seen;
    vector<pair<int, vector<int>>> recent_states;

    for (int t = 0; t < max_steps; ++t) {
        vector<int> dead(m, 0);
        vector<bool> unstarted(m, false);
        int urgent_next = 0;
        for (int i = 0; i < m; ++i) {
            int L = (int)hist[i].size();
            if (L == 0) {
                unstarted[i] = true;
            } else {
                int di = 1000000000;
                for (int k = 1; k <= L; ++k) {
                    int val = hist[i][L - k] + D_off[i][k];
                    if (val < di) di = val;
                }
                if (di < t) return {};
                dead[i] = di;
                if (di <= t + 1) ++urgent_next;
            }
        }
        int unstart_key = (urgent_next >= 2) ? (2 * t + 3) : (2 * t + 1);
        int best_i = -1;
        tuple<int, int, double, int> best_key;
        for (int i = 0; i < m; ++i) {
            double tv = (tie_mode == 0) ? -qf[i] : qf[i];
            auto key = unstarted[i]
                ? make_tuple(unstart_key, 1, tv, i)
                : make_tuple(2 * dead[i], 0, tv, i);
            if (best_i == -1 || key < best_key) {
                best_key = key;
                best_i = i;
            }
        }
        sched.push_back(best_i);
        hist[best_i].push_back(t);
        if ((int)hist[best_i].size() > ns[best_i]) hist[best_i].erase(hist[best_i].begin());

        bool all_full = true;
        for (int i = 0; i < m; ++i) {
            if ((int)hist[i].size() < ns[i]) {
                all_full = false;
                break;
            }
        }
        if (all_full) {
            vector<int> state;
            for (int i = 0; i < m; ++i) {
                for (int h : hist[i]) state.push_back(t - h);
            }
            auto it = seen.find(state);
            if (it != seen.end()) {
                int t1 = it->second;
                return {vector<int>(sched.begin() + t1 + 1, sched.begin() + t + 1)};
            }
            seen.emplace(state, t);
            if (t >= max_steps - 340) recent_states.push_back({t, std::move(state)});
        }
    }

    if (recent_states.size() < 20) return {};
    int t_end = recent_states.back().first;
    const auto& s_end = recent_states.back().second;
    vector<tuple<int, int, int>> scored;
    for (size_t idx = 0; idx + 10 < recent_states.size(); ++idx) {
        int t_prev = recent_states[idx].first;
        int P = t_end - t_prev;
        if (P >= 10 && P <= 320) {
            const auto& s_prev = recent_states[idx].second;
            int dist = 0;
            for (size_t k = 0; k < s_end.size(); ++k) dist += abs(s_end[k] - s_prev[k]);
            scored.push_back({dist, P, t_prev});
        }
    }
    sort(scored.begin(), scored.end());
    vector<vector<int>> out;
    for (size_t i = 0; i < min<size_t>(12, scored.size()); ++i) {
        int t_prev = get<2>(scored[i]);
        out.emplace_back(sched.begin() + t_prev + 1, sched.begin() + t_end + 1);
    }
    return out;
}

bool word_covers_targets(const WordCertBounds& wb,
                         const vector<int>& slot_to_var,
                         const vector<Rat>& target_vars) {
    int d = (int)target_vars.size();
    auto vb = induced_var_bounds_explicit(wb.raw_bounds, wb.perm, slot_to_var, d);
    for (int v = 0; v < d; ++v) {
        if (vb[v].u < target_vars[v]) return false;
        if (vb[v].u == target_vars[v] && !vb[v].closed) return false;
    }
    return true;
}

// Compute staggered phases for Sainte-Lague so groups with equal counts interleave cleanly
vector<double> compute_staggered_phases(const vector<int>& M_grp, int exclude_idx = -1) {
    int d = (int)M_grp.size();
    vector<double> phase(d, 0.5);
    map<int, vector<int>> by_count;
    for (int v = 0; v < d; ++v) {
        if (v == exclude_idx || M_grp[v] <= 0) continue;
        by_count[M_grp[v]].push_back(v);
    }
    for (const auto& [cnt, idxs] : by_count) {
        int k = (int)idxs.size();
        for (int r = 0; r < k; ++r) {
            phase[idxs[r]] = ((double)r + 0.5) / (double)k;
        }
    }
    return phase;
}

// Tier 0: Pin multiplicity-1 top variable at exact stride S in {5,6,7,8,9} and
// schedule all other variables into the (S-1)/S free slots via phase-staggered
// Sainte-Lague + cyclic expansion of the large equal-rate group.
optional<pair<vector<int>, WordCertBounds>> pinned_stride_pack(const vector<int>& var_mults,
                                                               const vector<int>& slot_to_var,
                                                               const vector<Rat>& target_vars) {
    int d = (int)var_mults.size();
    int v_top = slot_to_var[0];
    if (var_mults[v_top] != 1) return nullopt;

    int v_big = -1;
    for (int v = 0; v < d; ++v) {
        if (v == v_top) continue;
        if (v_big == -1 || var_mults[v] > var_mults[v_big]) v_big = v;
    }
    if (v_big == -1 || var_mults[v_big] < 4) return nullopt;

    vector<vector<int>> grp(d);
    int cur = 0;
    for (int v = 0; v < d; ++v) {
        for (int k = 0; k < var_mults[v]; ++k) grp[v].push_back(cur++);
    }

    int max_S = 0;
    for (int S = 9; S >= 5; --S) {
        if (Rat(1, S) >= target_vars[v_top]) {
            max_S = S;
            break;
        }
    }
    if (max_S < 5) return nullopt;

    vector<int> S_cands = {max_S};
    if (max_S > 5) S_cands.push_back(max_S - 1);

    for (int S : S_cands) {
        for (int K : {4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24, 28, 30, 36, 40, 48}) {
            int P = S * K;
            int M = (S - 1) * K;
            vector<int> M_grp(d, 0);
            int used_other = 0;
            for (int v = 0; v < d; ++v) {
                if (v == v_top || v == v_big) continue;
                int cv = max(1, (int)ceil(P * target_vars[v].to_double() - 1e-12));
                while (Rat(cv, P) < target_vars[v]) ++cv;
                M_grp[v] = var_mults[v] * cv;
                used_other += M_grp[v];
            }
            int c_big = M - used_other;
            if (c_big <= 0) continue;
            if (Rat(c_big, var_mults[v_big] * P) < target_vars[v_big]) continue;
            int R = var_mults[v_big] / std::gcd(var_mults[v_big], c_big);
            if (P * R > 1800) continue;

            M_grp[v_big] = c_big;
            auto phase = compute_staggered_phases(M_grp, v_big);
            phase[v_big] = 0.5;

            vector<int> placed(d, 0);
            vector<int> free_sched;
            free_sched.reserve(M);
            for (int step = 0; step < M; ++step) {
                int v_best = -1;
                double best_sc = 1e18;
                for (int v = 0; v < d; ++v) {
                    if (v == v_top || placed[v] >= M_grp[v]) continue;
                    double sc = ((double)placed[v] + phase[v]) / (double)M_grp[v];
                    if (sc < best_sc) {
                        best_sc = sc;
                        v_best = v;
                    }
                }
                if (v_best == v_big) {
                    free_sched.push_back(-1);
                } else {
                    free_sched.push_back(grp[v_best][placed[v_best] % var_mults[v_best]]);
                }
                ++placed[v_best];
            }

            vector<int> frame(P);
            int f_idx = 0;
            for (int t = 0; t < P; ++t) {
                if (t % S == 0) frame[t] = grp[v_top][0];
                else frame[t] = free_sched[f_idx++];
            }

            vector<int> expanded;
            expanded.reserve((size_t)(P * R));
            int big_seen = 0;
            for (int rep = 0; rep < R; ++rep) {
                for (int t = 0; t < P; ++t) {
                    if (frame[t] == -1) {
                        expanded.push_back(grp[v_big][big_seen % var_mults[v_big]]);
                        ++big_seen;
                    } else {
                        expanded.push_back(frame[t]);
                    }
                }
            }
            auto wb = word_bounds_with_perm(expanded, 10);
            if (word_covers_targets(wb, slot_to_var, target_vars)) {
                return make_pair(std::move(expanded), std::move(wb));
            }
        }
    }
    return nullopt;
}

optional<vector<int>> sainte_lague_supertask_word(const vector<int>& var_mults,
                                                  const vector<Rat>& target_vars,
                                                  int P) {
    int d = (int)var_mults.size();
    vector<int> m_per(d);
    int total = 0;
    for (int v = 0; v < d; ++v) {
        int mv = max(1, (int)ceil(P * target_vars[v].to_double() - 1e-12));
        while (Rat(mv, P) < target_vars[v]) ++mv;
        m_per[v] = mv;
        total += var_mults[v] * mv;
    }
    if (total > P) return nullopt;
    int rem = P - total;
    while (rem > 0) {
        int v_best = -1;
        double best_sc = 1e18;
        for (int v = 0; v < d; ++v) {
            if (var_mults[v] <= rem) {
                double sc = (double)m_per[v] / max(target_vars[v].to_double(), 1e-4);
                if (sc < best_sc) {
                    best_sc = sc;
                    v_best = v;
                }
            }
        }
        if (v_best == -1) break;
        ++m_per[v_best];
        rem -= var_mults[v_best];
    }

    vector<vector<int>> grp(d);
    int cur = 0;
    for (int v = 0; v < d; ++v) {
        for (int k = 0; k < var_mults[v]; ++k) grp[v].push_back(cur++);
    }
    vector<int> M_grp(d);
    for (int v = 0; v < d; ++v) M_grp[v] = var_mults[v] * m_per[v];
    if (rem > 0) M_grp.back() += rem;

    auto phase = compute_staggered_phases(M_grp);
    vector<int> placed(d, 0);
    vector<int> word;
    word.reserve(P);
    for (int step = 0; step < P; ++step) {
        int v_best = -1;
        double best_sc = 1e18;
        for (int v = 0; v < d; ++v) {
            if (placed[v] < M_grp[v]) {
                double sc = ((double)placed[v] + phase[v]) / (double)M_grp[v];
                if (sc < best_sc) {
                    best_sc = sc;
                    v_best = v;
                }
            }
        }
        word.push_back(grp[v_best][placed[v_best] % var_mults[v_best]]);
        ++placed[v_best];
    }
    return word;
}

optional<pair<vector<int>, WordCertBounds>> polish_word(const vector<int>& word,
                                                        const vector<int>& slot_to_var,
                                                        const vector<Rat>& target_vars,
                                                        int max_iters = 80) {
    int P = (int)word.size();
    vector<int> w = word;
    vector<double> t_sorted(10);
    for (int j = 0; j < 10; ++j) t_sorted[j] = target_vars[slot_to_var[j]].to_double();
    sort(t_sorted.begin(), t_sorted.end(), greater<double>());

    auto eval = [&](const vector<int>& cand) -> pair<double, WordCertBounds> {
        auto wb = word_bounds_with_perm(cand, 10);
        double worst = 0.0;
        for (int idx = 0; idx < 10; ++idx) {
            double uf = wb.sorted_bounds[idx].u.to_double();
            double ratio = (uf == 0.0) ? 1e9 : t_sorted[idx] / uf;
            if (fabs(ratio - 1.0) < 1e-12 && !wb.sorted_bounds[idx].closed) ratio = 1.0001;
            if (ratio > worst) worst = ratio;
        }
        return {worst, std::move(wb)};
    };

    auto [cur_r, cur_wb] = eval(w);
    if (word_covers_targets(cur_wb, slot_to_var, target_vars)) {
        return make_pair(std::move(w), std::move(cur_wb));
    }

    for (int it = 0; it < max_iters; ++it) {
        bool improved = false;
        for (int step = 0; step < 25; ++step) {
            int i = (it * 37 + step * 13) % P;
            int j = (i + 1 + (step % 3)) % P;
            if (w[i] == w[j]) continue;
            swap(w[i], w[j]);
            auto [nr, nwb] = eval(w);
            if (word_covers_targets(nwb, slot_to_var, target_vars)) {
                return make_pair(std::move(w), std::move(nwb));
            }
            if (nr < cur_r - 1e-9) {
                cur_r = nr;
                cur_wb = std::move(nwb);
                improved = true;
                break;
            }
            swap(w[i], w[j]);
        }
        if (!improved && it > 25) break;
    }
    return nullopt;
}

optional<pair<vector<int>, WordCertBounds>> stride_pack_word(const vector<int>& var_mults,
                                                             const vector<int>& slot_to_var,
                                                             const vector<Rat>& target_vars) {
    int d = (int)var_mults.size();
    int v_big = 0;
    for (int v = 1; v < d; ++v) {
        if (var_mults[v] > var_mults[v_big]) v_big = v;
    }
    if (var_mults[v_big] < 4) return nullopt;

    vector<vector<int>> grp(d);
    int cur = 0;
    for (int v = 0; v < d; ++v) {
        for (int k = 0; k < var_mults[v]; ++k) grp[v].push_back(cur++);
    }

    for (int P : {24, 30, 36, 40, 42, 45, 48, 54, 60, 72, 84, 90, 96, 120}) {
        vector<pair<int, int>> other_tasks;
        int used_other = 0;
        for (int v = 0; v < d; ++v) {
            if (v == v_big) continue;
            int c = max(1, (int)ceil(P * target_vars[v].to_double() - 1e-12));
            while (Rat(c, P) < target_vars[v]) ++c;
            for (int tid : grp[v]) {
                other_tasks.push_back({c, tid});
                used_other += c;
            }
        }
        int c_big = P - used_other;
        if (c_big <= 0) continue;
        if (Rat(c_big, var_mults[v_big] * P) < target_vars[v_big]) continue;
        int R = var_mults[v_big] / std::gcd(var_mults[v_big], c_big);
        if (P * R > 1200) continue;

        sort(other_tasks.begin(), other_tasks.end(), greater<pair<int, int>>());
        vector<int> frame(P, -1);
        bool ok_place = true;
        for (size_t idx = 0; idx < other_tasks.size(); ++idx) {
            int cnt = other_tasks[idx].first;
            int tid = other_tasks[idx].second;
            double phase = (idx == 0) ? 0.0 : fmod(0.29 * (double)idx + 0.13, 1.0);
            for (int k = 0; k < cnt; ++k) {
                int ideal = (int)floor(((double)k + phase) * (double)P / (double)cnt + 0.5) % P;
                int chosen = -1;
                for (int off = 0; off < P; ++off) {
                    int p1 = (ideal + off) % P;
                    if (frame[p1] == -1) { chosen = p1; break; }
                    int p2 = (ideal - off + P) % P;
                    if (frame[p2] == -1) { chosen = p2; break; }
                }
                if (chosen == -1) { ok_place = false; break; }
                frame[chosen] = tid;
            }
            if (!ok_place) break;
        }
        if (!ok_place) continue;

        vector<int> expanded;
        expanded.reserve((size_t)(P * R));
        int big_seen = 0;
        for (int rep = 0; rep < R; ++rep) {
            for (int t = 0; t < P; ++t) {
                if (frame[t] != -1) {
                    expanded.push_back(frame[t]);
                } else {
                    expanded.push_back(grp[v_big][big_seen % var_mults[v_big]]);
                    ++big_seen;
                }
            }
        }
        auto wb = word_bounds_with_perm(expanded, 10);
        if (word_covers_targets(wb, slot_to_var, target_vars)) {
            return make_pair(std::move(expanded), std::move(wb));
        }
    }
    return nullopt;
}

optional<pair<vector<int>, WordCertBounds>> find_covering_word(const vector<int>& var_mults,
                                                               const vector<int>& slot_to_var,
                                                               const vector<Rat>& target_vars) {
    int d = (int)var_mults.size();
    Rat t_sum(0);
    for (int v = 0; v < d; ++v) t_sum += Rat(var_mults[v]) * target_vars[v];

    // Tier 0: Exact-stride top-task pinning + free-slot Sainte-Lague + cyclic expansion
    if (auto ps = pinned_stride_pack(var_mults, slot_to_var, target_vars)) {
        return ps;
    }

    // Tier 1: Direct 10-task Rational Pinwheel-EDF
    vector<Rat> budgets = {Rat(96, 100), Rat(93, 100), Rat(98, 100), Rat(90, 100)};
    for (int mode : {2, 0, 1}) {
        for (const auto& bud : budgets) {
            if (t_sum > bud) continue;
            auto q_vars = select_rational_targets(var_mults, target_vars, bud, mode);
            if (!q_vars) continue;
            vector<pair<int, int>> q10(10);
            for (int j = 0; j < 10; ++j) {
                q10[j] = {(*q_vars)[slot_to_var[j]].n, (*q_vars)[slot_to_var[j]].d};
            }
            for (auto& cand : run_pinwheel_edf(q10, 1800, 0)) {
                if ((int)cand.size() > 1500) continue;
                auto wb = word_bounds_with_perm(cand, 10);
                if (word_covers_targets(wb, slot_to_var, target_vars)) {
                    return make_pair(std::move(cand), std::move(wb));
                }
            }
        }
    }

    // Tier 2: Phase-staggered Super-task Sainte-Lague apportionment (+ swap polish)
    for (int P : {24, 30, 36, 40, 42, 45, 48, 54, 60, 72, 80, 84, 90, 96, 108, 120, 144, 168, 180, 210, 240}) {
        auto cand = sainte_lague_supertask_word(var_mults, target_vars, P);
        if (!cand) continue;
        auto wb = word_bounds_with_perm(*cand, 10);
        if (word_covers_targets(wb, slot_to_var, target_vars)) {
            return make_pair(std::move(*cand), std::move(wb));
        }
        if (P <= 96) {
            auto pol = polish_word(*cand, slot_to_var, target_vars, 60);
            if (pol) return pol;
        }
    }

    // Tier 3: Fixed-stride non-group packing + cyclic big-group expansion
    if (auto sp = stride_pack_word(var_mults, slot_to_var, target_vars)) {
        return sp;
    }

    // Tier 4: Super-task Rational Pinwheel-EDF + cyclic expansion
    vector<vector<int>> grp(d);
    int cur = 0;
    for (int v = 0; v < d; ++v) {
        for (int k = 0; k < var_mults[v]; ++k) grp[v].push_back(cur++);
    }
    for (const auto& bud : {Rat(96, 100), Rat(93, 100), Rat(98, 100)}) {
        if (t_sum > bud) continue;
        auto q_vars = select_rational_targets(var_mults, target_vars, bud, 2);
        if (!q_vars) continue;
        vector<pair<int, int>> Q_super(d);
        for (int v = 0; v < d; ++v) {
            Q_super[v] = {var_mults[v] * (*q_vars)[v].n, (*q_vars)[v].d};
        }
        for (auto& sup_w : run_pinwheel_edf(Q_super, 1200, 0)) {
            int P0 = (int)sup_w.size();
            vector<int> cnt(d, 0);
            for (int ch : sup_w) ++cnt[ch];
            bool ok_cnt = true;
            for (int c : cnt) if (c == 0) ok_cnt = false;
            if (!ok_cnt) continue;
            int64_t R = 1;
            for (int v = 0; v < d; ++v) {
                int step = var_mults[v] / std::gcd(var_mults[v], cnt[v]);
                R = std::lcm(R, (int64_t)step);
                if (R * P0 > 1500) break;
            }
            if (R * P0 > 1500) continue;
            vector<int> seen_v(d, 0);
            vector<int> expanded;
            expanded.reserve((size_t)(P0 * R));
            for (int rep = 0; rep < (int)R; ++rep) {
                for (int ch : sup_w) {
                    expanded.push_back(grp[ch][seen_v[ch] % var_mults[ch]]);
                    ++seen_v[ch];
                }
            }
            auto wb = word_bounds_with_perm(expanded, 10);
            if (word_covers_targets(wb, slot_to_var, target_vars)) {
                return make_pair(std::move(expanded), std::move(wb));
            }
        }
    }

    return nullopt;
}

// ---------------------------------------------------------------------------
// 6. Build All 75 Order Regions of the Four 10-Task Families (Table 1)
// ---------------------------------------------------------------------------

struct Region {
    string family;
    string desc;
    vector<string> var_names;
    vector<int> var_mults;
    vector<int> slot_to_var;
    int d = 0;
    vector<vector<Rat>> A;
    vector<Rat> b;
    vector<vector<Rat>> C;
    vector<Rat> d_vec;
};

Region make_region(const string& fam, const string& desc,
                   const vector<string>& var_names,
                   const vector<int>& var_mults,
                   const vector<int>& slot_to_var,
                   const vector<pair<vector<Rat>, Rat>>& extra_strict) {
    int d = (int)var_names.size();
    Region reg;
    reg.family = fam;
    reg.desc = desc;
    reg.var_names = var_names;
    reg.var_mults = var_mults;
    reg.slot_to_var = slot_to_var;
    reg.d = d;

    // 0 < x_v <= 1/5
    for (int v = 0; v < d; ++v) {
        vector<Rat> ep(d, Rat(0)), en(d, Rat(0));
        ep[v] = Rat(1);
        en[v] = Rat(-1);
        reg.A.push_back(std::move(ep));
        reg.b.push_back(MAX_RATE);
        reg.C.push_back(std::move(en));
        reg.d_vec.push_back(Rat(0));
    }

    // Total density <= 13/15
    vector<Rat> dens(d);
    for (int v = 0; v < d; ++v) dens[v] = Rat(var_mults[v]);
    reg.A.push_back(std::move(dens));
    reg.b.push_back(THRESH);

    // Family-specific strict inequalities
    for (const auto& [row, rhs] : extra_strict) {
        reg.C.push_back(row);
        reg.d_vec.push_back(rhs);
    }

    // Weak order inequalities r_{j+1} <= r_j
    for (int j = 0; j < 9; ++j) {
        int v_hi = slot_to_var[j];
        int v_lo = slot_to_var[j + 1];
        if (v_hi != v_lo) {
            vector<Rat> row(d, Rat(0));
            row[v_lo] += Rat(1);
            row[v_hi] -= Rat(1);
            reg.A.push_back(std::move(row));
            reg.b.push_back(Rat(0));
        }
    }

    // Nine reverse weak inequalities: j*r_1 + (10-j)*r_{j+1} >= 1
    for (int j = 1; j <= 9; ++j) {
        vector<Rat> row(d, Rat(0));
        row[slot_to_var[0]] -= Rat(j);
        row[slot_to_var[j]] -= Rat(10 - j);
        reg.A.push_back(std::move(row));
        reg.b.push_back(Rat(-1));
    }
    return reg;
}

vector<Region> build_75_order_regions() {
    vector<Region> regions;

    // Family 1: split count 7 -> 7 equal (a > 1/10), u1 >= u2 >= u3 -> 4 regions
    {
        vector<string> vnames = {"a", "u1", "u2", "u3"};
        vector<int> mults = {7, 1, 1, 1};
        vector<pair<vector<Rat>, Rat>> extra = {
            {{Rat(-1), Rat(0), Rat(0), Rat(0)}, Rat(-1, 10)}
        };
        for (int pos_a = 0; pos_a < 4; ++pos_a) {
            vector<int> ord = {1, 2, 3};
            ord.insert(ord.begin() + pos_a, 0);
            vector<int> s2v;
            string desc;
            for (size_t i = 0; i < ord.size(); ++i) {
                if (i) desc += ">=";
                desc += vnames[ord[i]];
                for (int k = 0; k < mults[ord[i]]; ++k) s2v.push_back(ord[i]);
            }
            regions.push_back(make_region("7", desc, vnames, mults, s2v, extra));
        }
    }

    // Family 2: split counts (2, 6) -> 6 equal (a > 1/10), u1 >= u2 >= u3 >= u4 -> 5 regions
    {
        vector<string> vnames = {"a", "u1", "u2", "u3", "u4"};
        vector<int> mults = {6, 1, 1, 1, 1};
        vector<pair<vector<Rat>, Rat>> extra = {
            {{Rat(-1), Rat(0), Rat(0), Rat(0), Rat(0)}, Rat(-1, 10)}
        };
        for (int pos_a = 0; pos_a < 5; ++pos_a) {
            vector<int> ord = {1, 2, 3, 4};
            ord.insert(ord.begin() + pos_a, 0);
            vector<int> s2v;
            string desc;
            for (size_t i = 0; i < ord.size(); ++i) {
                if (i) desc += ">=";
                desc += vnames[ord[i]];
                for (int k = 0; k < mults[ord[i]]; ++k) s2v.push_back(ord[i]);
            }
            regions.push_back(make_region("2,6", desc, vnames, mults, s2v, extra));
        }
    }

    // Family 3: split counts (3, 5) -> 5 equal (a > 1/10), y,y,z (y > 1/10, z <= y, 2y+z > 3/10), u1, u2 -> 60 regions
    {
        vector<string> vnames = {"a", "y", "z", "u1", "u2"};
        vector<int> mults = {5, 2, 1, 1, 1};
        vector<pair<vector<Rat>, Rat>> extra = {
            {{Rat(-1), Rat(0), Rat(0), Rat(0), Rat(0)}, Rat(-1, 10)},
            {{Rat(0), Rat(-1), Rat(0), Rat(0), Rat(0)}, Rat(-1, 10)},
            {{Rat(0), Rat(-2), Rat(-1), Rat(0), Rat(0)}, Rat(-3, 10)}
        };
        vector<int> perm = {0, 1, 2, 3, 4};
        do {
            int pos_y = (int)(find(perm.begin(), perm.end(), 1) - perm.begin());
            int pos_z = (int)(find(perm.begin(), perm.end(), 2) - perm.begin());
            if (pos_y < pos_z) {
                vector<int> s2v;
                string desc;
                for (size_t i = 0; i < perm.size(); ++i) {
                    if (i) desc += ">=";
                    desc += vnames[perm[i]];
                    for (int k = 0; k < mults[perm[i]]; ++k) s2v.push_back(perm[i]);
                }
                regions.push_back(make_region("3,5", desc, vnames, mults, s2v, extra));
            }
        } while (next_permutation(perm.begin(), perm.end()));
    }

    // Family 4: split counts (4, 4) -> a >= b > 1/10 (4 each), u1 >= u2 -> 6 regions
    {
        vector<string> vnames = {"a", "b", "u1", "u2"};
        vector<int> mults = {4, 4, 1, 1};
        vector<pair<vector<Rat>, Rat>> extra = {
            {{Rat(-1), Rat(0), Rat(0), Rat(0)}, Rat(-1, 10)},
            {{Rat(0), Rat(-1), Rat(0), Rat(0)}, Rat(-1, 10)}
        };
        vector<int> perm = {0, 1, 2, 3};
        do {
            int pos_a = (int)(find(perm.begin(), perm.end(), 0) - perm.begin());
            int pos_b = (int)(find(perm.begin(), perm.end(), 1) - perm.begin());
            int pos_u1 = (int)(find(perm.begin(), perm.end(), 2) - perm.begin());
            int pos_u2 = (int)(find(perm.begin(), perm.end(), 3) - perm.begin());
            if (pos_a < pos_b && pos_u1 < pos_u2) {
                vector<int> s2v;
                string desc;
                for (size_t i = 0; i < perm.size(); ++i) {
                    if (i) desc += ">=";
                    desc += vnames[perm[i]];
                    for (int k = 0; k < mults[perm[i]]; ++k) s2v.push_back(perm[i]);
                }
                regions.push_back(make_region("4,4", desc, vnames, mults, s2v, extra));
            }
        } while (next_permutation(perm.begin(), perm.end()));
    }

    return regions;
}

// ---------------------------------------------------------------------------
// 7. Exact Branch-and-Bound Cover Prover & Standalone Proof-Tree Re-Verifier
// ---------------------------------------------------------------------------

enum class NodeKind { EMPTY, COVERED, SPLIT };

struct ProofNode {
    NodeKind kind;
    MotzkinCert empty_cert;
    int word_idx = -1;
    vector<int> task_to_symbol; // explicit bijection: task slot j -> word symbol
    vector<MotzkinCert> cover_certs;
    int v_split = -1;
    Rat mid;
    unique_ptr<ProofNode> left;
    unique_ptr<ProofNode> right;
};

struct SolveStats {
    int nodes = 0;
    int empty_leaves = 0;
    int covered_leaves = 0;
    int max_depth = 0;
};

Rat pick_clean_midpoint(double lo, double hi) {
    double mid_f = 0.5 * (lo + hi);
    double span = hi - lo;
    double qlo = lo + 0.25 * span;
    double qhi = hi - 0.25 * span;
    for (int64_t D : {10LL, 20LL, 30LL, 60LL, 120LL, 240LL, 1000LL, 10000LL, 100000LL, 1000000LL}) {
        int64_t num = (int64_t)llround(mid_f * (double)D);
        double val = (double)num / (double)D;
        if (val > qlo && val < qhi) return Rat(num, D);
    }
    int64_t num = (int64_t)llround(mid_f * 1000000000.0);
    return Rat(num, 1000000000LL);
}

unique_ptr<ProofNode> solve_region(const Region& reg,
                                   vector<vector<int>>& word_pool,
                                   vector<WordCertBounds>& bounds_pool,
                                   SolveStats& stats,
                                   int max_depth = 48) {
    int d = reg.d;
    const auto& var_mults = reg.var_mults;
    const auto& slot_to_var = reg.slot_to_var;

    auto recurse = [&](auto& self,
                       const vector<vector<Rat>>& A,
                       const vector<Rat>& b,
                       const vector<vector<Rat>>& C,
                       const vector<Rat>& d_vec,
                       int depth) -> unique_ptr<ProofNode> {
        if (elapsed_sec() > TIME_LIMIT_SEC) return nullptr;
        ++stats.nodes;
        if (depth > stats.max_depth) stats.max_depth = depth;

        auto bb = fast_check_and_bbox(A, b, C, d_vec, d);
        if (bb.maybe_empty) {
            auto cert = prove_infeasible_exact(A, b, C, d_vec, d);
            if (cert) {
                ++stats.empty_leaves;
                auto node = make_unique<ProofNode>();
                node->kind = NodeKind::EMPTY;
                node->empty_cert = std::move(*cert);
                return node;
            }
        }

        ExactBBox eb;
        if (!bb.has_bbox) {
            eb = exact_bbox(A, b, C, d_vec, d);
            if (!eb.ok) {
                auto cert = prove_infeasible_exact(A, b, C, d_vec, d);
                if (cert) {
                    ++stats.empty_leaves;
                    auto node = make_unique<ProofNode>();
                    node->kind = NodeKind::EMPTY;
                    node->empty_cert = std::move(*cert);
                    return node;
                }
                return nullptr;
            }
            bb.mins.resize(d);
            bb.maxs.resize(d);
            for (int v = 0; v < d; ++v) {
                bb.mins[v] = eb.mins[v].to_double();
                bb.maxs[v] = eb.maxs[v].to_double();
            }
            bb.has_bbox = true;
        }

        // Check existing word pool first
        for (int idx = 0; idx < (int)bounds_pool.size(); ++idx) {
            auto vb = induced_var_bounds_explicit(
                bounds_pool[idx].raw_bounds, bounds_pool[idx].perm, slot_to_var, d);
            bool ok_float = true;
            for (int v = 0; v < d; ++v) {
                if (bb.maxs[v] > vb[v].u.to_double() + 1e-9) {
                    ok_float = false;
                    break;
                }
            }
            if (ok_float) {
                auto certs = prove_covered_exact(A, b, C, d_vec, d, vb);
                if (certs) {
                    ++stats.covered_leaves;
                    auto node = make_unique<ProofNode>();
                    node->kind = NodeKind::COVERED;
                    node->word_idx = idx;
                    node->task_to_symbol = bounds_pool[idx].perm;
                    node->cover_certs = std::move(*certs);
                    return node;
                }
            }
        }

        // Synthesize a new cyclic word when bounding-box density is small enough
        double ub_sum = 0.0;
        for (int v = 0; v < d; ++v) ub_sum += var_mults[v] * bb.maxs[v];
        if (ub_sum <= 0.952) {
            auto try_synth = [&](double bump) -> unique_ptr<ProofNode> {
                vector<Rat> target_vars(d);
                Rat t_sum(0);
                for (int v = 0; v < d; ++v) {
                    if (bb.maxs[v] >= 0.2 - 1e-7) {
                        target_vars[v] = MAX_RATE;
                    } else {
                        int64_t num = (int64_t)ceil((bb.maxs[v] + bump) * 1000000.0);
                        if (num <= 0) num = 1;
                        Rat tv(num, 1000000LL);
                        if (tv > MAX_RATE) tv = MAX_RATE;
                        target_vars[v] = tv;
                    }
                    t_sum += Rat(var_mults[v]) * target_vars[v];
                }
                if (t_sum > Rat(975, 1000)) return nullptr;
                auto found = find_covering_word(var_mults, slot_to_var, target_vars);
                if (!found) return nullptr;
                int idx = (int)word_pool.size();
                word_pool.push_back(std::move(found->first));
                bounds_pool.push_back(std::move(found->second));
                auto vb = induced_var_bounds_explicit(
                    bounds_pool[idx].raw_bounds, bounds_pool[idx].perm, slot_to_var, d);
                auto certs = prove_covered_exact(A, b, C, d_vec, d, vb);
                if (!certs) return nullptr;
                ++stats.covered_leaves;
                auto node = make_unique<ProofNode>();
                node->kind = NodeKind::COVERED;
                node->word_idx = idx;
                node->task_to_symbol = bounds_pool[idx].perm;
                node->cover_certs = std::move(*certs);
                return node;
            };

            double bump1 = (ub_sum <= 0.895) ? 1e-3 : ((ub_sum <= 0.928) ? 1e-4 : 2e-6);
            if (auto node = try_synth(bump1)) return node;
            if (bump1 > 1e-5) {
                if (auto node = try_synth(2e-6)) return node;
            }
        }

        if (depth >= max_depth) return nullptr;

        int v_split = 0;
        double best_wspan = -1.0;
        for (int v = 0; v < d; ++v) {
            double ws = var_mults[v] * (bb.maxs[v] - bb.mins[v]);
            if (ws > best_wspan) {
                best_wspan = ws;
                v_split = v;
            }
        }
        double span = bb.maxs[v_split] - bb.mins[v_split];

        Rat mid;
        if (eb.ok || span <= 1e-6) {
            if (!eb.ok) eb = exact_bbox(A, b, C, d_vec, d);
            if (!eb.ok) return nullptr;
            v_split = 0;
            Rat best_ws_exact(0);
            for (int v = 0; v < d; ++v) {
                Rat ws = Rat(var_mults[v]) * (eb.maxs[v] - eb.mins[v]);
                if (v == 0 || ws > best_ws_exact) {
                    best_ws_exact = ws;
                    v_split = v;
                }
            }
            if ((eb.maxs[v_split] - eb.mins[v_split]) <= Rat(1, 1000000000LL)) {
                // Point-like cell: try exact upper bounds directly
                vector<Rat> target_vars = eb.maxs;
                for (int v = 0; v < d; ++v) {
                    if (!target_vars[v].is_pos()) target_vars[v] = Rat(1, 1000000LL);
                }
                auto found = find_covering_word(var_mults, slot_to_var, target_vars);
                if (found) {
                    int idx = (int)word_pool.size();
                    word_pool.push_back(std::move(found->first));
                    bounds_pool.push_back(std::move(found->second));
                    auto vb = induced_var_bounds_explicit(
                        bounds_pool[idx].raw_bounds, bounds_pool[idx].perm, slot_to_var, d);
                    auto certs = prove_covered_exact(A, b, C, d_vec, d, vb);
                    if (certs) {
                        ++stats.covered_leaves;
                        auto node = make_unique<ProofNode>();
                        node->kind = NodeKind::COVERED;
                        node->word_idx = idx;
                        node->task_to_symbol = bounds_pool[idx].perm;
                        node->cover_certs = std::move(*certs);
                        return node;
                    }
                }
                return nullptr;
            }
            mid = (eb.mins[v_split] + eb.maxs[v_split]) / Rat(2);
        } else {
            mid = pick_clean_midpoint(bb.mins[v_split], bb.maxs[v_split]);
        }

        vector<Rat> e_pos(d, Rat(0)), e_neg(d, Rat(0));
        e_pos[v_split] = Rat(1);
        e_neg[v_split] = Rat(-1);

        auto A_left = A;
        auto b_left = b;
        A_left.push_back(e_pos);
        b_left.push_back(mid);
        auto left = self(self, A_left, b_left, C, d_vec, depth + 1);
        if (!left) return nullptr;

        auto C_right = C;
        auto d_right = d_vec;
        C_right.push_back(e_neg);
        d_right.push_back(-mid);
        auto right = self(self, A, b, C_right, d_right, depth + 1);
        if (!right) return nullptr;

        auto node = make_unique<ProofNode>();
        node->kind = NodeKind::SPLIT;
        node->v_split = v_split;
        node->mid = mid;
        node->left = std::move(left);
        node->right = std::move(right);
        return node;
    };

    return recurse(recurse, reg.A, reg.b, reg.C, reg.d_vec, 0);
}

struct LeafWitness {
    vector<vector<Rat>> A;
    vector<Rat> b;
    vector<vector<Rat>> C;
    vector<Rat> d_vec;
    int word_idx = -1;
    vector<int> task_to_symbol;
    vector<MotzkinCert> all_certs;
    Bound first_bound;
};

struct VerifyOut {
    bool ok = false;
    set<int> used_words;
    vector<LeafWitness> leaves;
};

// Standalone verification of a single covered leaf:
//  1. Checks task_to_symbol is a bijection {0..9} -> {0..9}.
//  2. Uses raw_bounds freshly computed from the cyclic word.
//  3. Computes vb[v] = min_{j : slot_to_var[j] == v} raw_bounds[task_to_symbol[j]].
//  4. Explicitly verifies I(vb[slot_to_var[j]]) <= I(raw_bounds[task_to_symbol[j]]) for every slot j=0..9.
//  5. Verifies all d exact rational Motzkin certificates.
bool verify_covered_leaf_standalone(const Region& reg,
                                    const vector<Bound>& raw_bounds,
                                    const vector<int>& task_to_symbol,
                                    const vector<MotzkinCert>& cover_certs,
                                    const vector<vector<Rat>>& A,
                                    const vector<Rat>& b,
                                    const vector<vector<Rat>>& C,
                                    const vector<Rat>& d_vec) {
    int d = reg.d;
    if ((int)raw_bounds.size() != 10) return false;
    if (!is_bijection(task_to_symbol, 10)) return false;
    if ((int)cover_certs.size() != d) return false;

    auto vb = induced_var_bounds_explicit(raw_bounds, task_to_symbol, reg.slot_to_var, d);

    // Explicit per-task check across all 10 task slots
    for (int j = 0; j < 10; ++j) {
        int v = reg.slot_to_var[j];
        int sym = task_to_symbol[j];
        if (!bound_subset_eq(vb[v], raw_bounds[sym])) return false;
    }

    for (int v = 0; v < d; ++v) {
        vector<Rat> neg_e(d, Rat(0));
        neg_e[v] = Rat(-1);
        bool ok_v = false;
        if (vb[v].closed) {
            auto C2 = C;
            auto d2 = d_vec;
            C2.push_back(neg_e);
            d2.push_back(-vb[v].u);
            ok_v = verify_motzkin_cert(A, b, C2, d2, cover_certs[v], d);
        } else {
            auto A2 = A;
            auto b2 = b;
            A2.push_back(neg_e);
            b2.push_back(-vb[v].u);
            ok_v = verify_motzkin_cert(A2, b2, C, d_vec, cover_certs[v], d);
        }
        if (!ok_v) return false;
    }
    return true;
}

VerifyOut verify_proof_tree_standalone(const Region& reg,
                                       const ProofNode* tree,
                                       const vector<vector<int>>& word_list) {
    VerifyOut out;
    if (!tree) return out;
    int d = reg.d;
    map<int, vector<Bound>> fresh_raw_bounds;

    auto get_raw_bounds = [&](int idx) -> const vector<Bound>& {
        auto it = fresh_raw_bounds.find(idx);
        if (it == fresh_raw_bounds.end()) {
            auto wb = word_bounds_with_perm(word_list[idx], 10);
            it = fresh_raw_bounds.emplace(idx, std::move(wb.raw_bounds)).first;
        }
        return it->second;
    };

    auto check = [&](auto& self, const ProofNode* node,
                     const vector<vector<Rat>>& A, const vector<Rat>& b,
                     const vector<vector<Rat>>& C, const vector<Rat>& d_vec) -> bool {
        if (!node) return false;
        if (node->kind == NodeKind::EMPTY) {
            return verify_motzkin_cert(A, b, C, d_vec, node->empty_cert, d);
        }
        if (node->kind == NodeKind::COVERED) {
            if (node->word_idx < 0 || node->word_idx >= (int)word_list.size()) return false;
            const auto& raw_b = get_raw_bounds(node->word_idx);
            if (!verify_covered_leaf_standalone(
                    reg, raw_b, node->task_to_symbol, node->cover_certs, A, b, C, d_vec)) {
                return false;
            }
            out.used_words.insert(node->word_idx);
            if (out.leaves.empty()) {
                auto vb = induced_var_bounds_explicit(raw_b, node->task_to_symbol, reg.slot_to_var, d);
                out.leaves.push_back({A, b, C, d_vec, node->word_idx,
                                      node->task_to_symbol, node->cover_certs, vb[0]});
            }
            return true;
        }
        if (node->kind == NodeKind::SPLIT) {
            if (node->v_split < 0 || node->v_split >= d) return false;
            vector<Rat> e_pos(d, Rat(0)), e_neg(d, Rat(0));
            e_pos[node->v_split] = Rat(1);
            e_neg[node->v_split] = Rat(-1);
            auto A_l = A;
            auto b_l = b;
            A_l.push_back(e_pos);
            b_l.push_back(node->mid);
            auto C_r = C;
            auto d_r = d_vec;
            C_r.push_back(e_neg);
            d_r.push_back(-node->mid);
            return self(self, node->left.get(), A_l, b_l, C, d_vec) &&
                   self(self, node->right.get(), A, b, C_r, d_r);
        }
        return false;
    };

    out.ok = check(check, tree, reg.A, reg.b, reg.C, reg.d_vec);
    return out;
}

// ---------------------------------------------------------------------------
// 8. Exact Finite-State Pinwheel Verification (Sharpness Obstruction & Counterexample)
// ---------------------------------------------------------------------------

struct FiniteStateResult {
    bool has_infinite_schedule = false;
    int states_explored = 0;
};

FiniteStateResult pinwheel_k1_exact(vector<int> w) {
    sort(w.begin(), w.end());
    int m = (int)w.size();
    auto canonicalize = [&](vector<int>& s) {
        int i = 0;
        while (i < m) {
            int j = i + 1;
            while (j < m && w[j] == w[i]) ++j;
            if (j - i > 1) sort(s.begin() + i, s.begin() + j);
            i = j;
        }
    };
    auto hall_ok = [&](const vector<int>& s) {
        vector<int> tmp = s;
        sort(tmp.begin(), tmp.end());
        for (int k = 0; k < m; ++k) {
            if (tmp[k] < k) return false;
        }
        return true;
    };

    vector<int> start(m);
    for (int i = 0; i < m; ++i) start[i] = w[i] - 1;
    canonicalize(start);
    if (!hall_ok(start)) return {false, 1};

    map<vector<int>, int> id_of;
    vector<vector<int>> states;
    vector<vector<int>> adj;

    id_of[start] = 0;
    states.push_back(start);
    adj.emplace_back();
    queue<int> q;
    q.push(0);

    while (!q.empty()) {
        int u = q.front();
        q.pop();
        const auto s = states[u];
        int forced = -1;
        bool dead = false;
        for (int i = 0; i < m; ++i) {
            if (s[i] == 0) {
                if (forced != -1) { dead = true; break; }
                forced = i;
            }
        }
        if (dead) continue;
        for (int pick = 0; pick < m; ++pick) {
            if (forced != -1 && pick != forced) continue;
            if (pick > 0 && w[pick] == w[pick - 1] && s[pick] == s[pick - 1]) continue;
            vector<int> ns = s;
            for (int i = 0; i < m; ++i) ns[i] = (i == pick) ? (w[i] - 1) : (s[i] - 1);
            canonicalize(ns);
            if (!hall_ok(ns)) continue;
            auto it = id_of.find(ns);
            int v;
            if (it == id_of.end()) {
                v = (int)states.size();
                id_of.emplace(ns, v);
                states.push_back(std::move(ns));
                adj.emplace_back();
                q.push(v);
            } else {
                v = it->second;
            }
            adj[u].push_back(v);
        }
    }

    int V = (int)states.size();
    vector<int> outdeg(V, 0);
    vector<vector<int>> radj(V);
    for (int u = 0; u < V; ++u) {
        outdeg[u] = (int)adj[u].size();
        for (int v : adj[u]) radj[v].push_back(u);
    }
    queue<int> dq;
    vector<bool> alive(V, true);
    for (int u = 0; u < V; ++u) {
        if (outdeg[u] == 0) {
            alive[u] = false;
            dq.push(u);
        }
    }
    while (!dq.empty()) {
        int u = dq.front();
        dq.pop();
        for (int p : radj[u]) {
            if (alive[p] && --outdeg[p] == 0) {
                alive[p] = false;
                dq.push(p);
            }
        }
    }
    return {alive[0], V};
}

// ---------------------------------------------------------------------------
// 9. Main Verification Driver
// ---------------------------------------------------------------------------

int main() {
    cout << "=== Independent Verification: Four-Period Pinwheel Scheduling (13/15) ===" << endl;

    // Check 0: Trivial <= 5 tasks base case
    vector<int> w5 = {0, 1, 2, 3, 4};
    auto wb5 = word_bounds_with_perm(w5, 5);
    bool base5_ok = is_bijection(wb5.perm, 5);
    for (const auto& bd : wb5.sorted_bounds) {
        if (bd.u != Rat(1, 5) || !bd.closed) base5_ok = false;
    }
    cout << "[Base <=5 tasks] word=[0,1,2,3,4], all bounds == 1/5 closed: "
         << (base5_ok ? "OK" : "FAIL") << endl;

    // Check 1: Sharpness obstruction (5,6,6,6,6,30) [density 13/15 + 1/30] vs (5,6,6,6,6) [density 13/15]
    auto obs_res = pinwheel_k1_exact({5, 6, 6, 6, 6, 30});
    auto tight_res = pinwheel_k1_exact({5, 6, 6, 6, 6});
    cout << "[Sharpness obstruction (5,6,6,6,6,30), density=13/15+1/30] infinite_schedule="
         << (obs_res.has_infinite_schedule ? "true" : "false")
         << " (expected false, states=" << obs_res.states_explored << ")" << endl;
    cout << "[Tight boundary (5,6,6,6,6), density=13/15] infinite_schedule="
         << (tight_res.has_infinite_schedule ? "true" : "false")
         << " (expected true, states=" << tight_res.states_explored << ")" << endl;

    // Check 2: Section 1 grouping counterexample (2, 3, 65/2) vs ungrouped (6,6,6,9,9,9,65/2)
    auto grp_res = pinwheel_k1_exact({2, 3, 33}); // ceil(65/2) = 33
    vector<int> ungrouped_word = {0, 1, 3, 2, 6, 4, 0, 1, 5, 2, 6, 3, 0, 1, 4, 2, 6, 5};
    auto ungrouped_wb = word_bounds_with_perm(ungrouped_word, 7);
    vector<Rat> ungrouped_targets = {
        Rat(1, 6), Rat(1, 6), Rat(1, 6), Rat(1, 9), Rat(1, 9), Rat(1, 9), Rat(2, 65)
    };
    bool ungrouped_ok = is_bijection(ungrouped_wb.perm, 7);
    for (int i = 0; i < 7; ++i) {
        const Bound& bi = ungrouped_wb.raw_bounds[ungrouped_wb.perm[i]];
        if (bi.u < ungrouped_targets[i] || (bi.u == ungrouped_targets[i] && !bi.closed)) {
            ungrouped_ok = false;
        }
    }
    cout << "[Section 1 counterexample] grouped (2,3,65/2) infinite_schedule="
         << (grp_res.has_infinite_schedule ? "true" : "false")
         << " (expected false, states=" << grp_res.states_explored << "); "
         << "ungrouped (6,6,6,9,9,9,65/2) certified=" << (ungrouped_ok ? "true" : "false") << endl;

    // Check 3: All 75 order regions of the four 10-task families (Table 1 + Section 3)
    auto regions = build_75_order_regions();
    vector<vector<int>> word_pool;
    vector<WordCertBounds> bounds_pool;
    vector<unique_ptr<ProofNode>> proof_trees(regions.size());

    struct FamInfo { int total = 0, empty = 0, nonempty = 0, leaves = 0; };
    map<string, FamInfo> fam_summary;
    int verified_regions = 0;
    int empty_regions = 0;
    int nonempty_regions = 0;
    int total_nodes = 0;
    int total_covered_leaves = 0;
    int total_empty_leaves = 0;
    set<int> all_used_words;
    vector<string> incomplete_descs;

    int ctrl_reg_idx = -1;
    LeafWitness ctrl_leaf;

    for (size_t idx = 0; idx < regions.size(); ++idx) {
        SolveStats st;
        auto tree = solve_region(regions[idx], word_pool, bounds_pool, st);
        if (!tree) {
            cout << "  [INCOMPLETE] Region " << idx << " (" << regions[idx].family
                 << ": " << regions[idx].desc << ")" << endl;
            incomplete_descs.push_back(regions[idx].family + ":" + regions[idx].desc);
            continue;
        }
        auto vout = verify_proof_tree_standalone(regions[idx], tree.get(), word_pool);
        if (!vout.ok) {
            cout << "  [VERIFY FAILED] Region " << idx << " (" << regions[idx].family
                 << ": " << regions[idx].desc << ")" << endl;
            incomplete_descs.push_back(regions[idx].family + ":" + regions[idx].desc);
            continue;
        }
        ++verified_regions;
        total_nodes += st.nodes;
        total_covered_leaves += st.covered_leaves;
        total_empty_leaves += st.empty_leaves;
        all_used_words.insert(vout.used_words.begin(), vout.used_words.end());

        auto& fi = fam_summary[regions[idx].family];
        ++fi.total;
        fi.leaves += st.covered_leaves;
        if (tree->kind == NodeKind::EMPTY) {
            ++empty_regions;
            ++fi.empty;
        } else {
            ++nonempty_regions;
            ++fi.nonempty;
            if (ctrl_reg_idx == -1 && !vout.leaves.empty()) {
                ctrl_reg_idx = (int)idx;
                ctrl_leaf = vout.leaves[0];
            }
        }
        proof_trees[idx] = std::move(tree);
    }

    int max_word_len = 0;
    for (int wid : all_used_words) {
        max_word_len = max(max_word_len, (int)word_pool[wid].size());
    }
    cout << "[Four 10-task families] Verified " << verified_regions << "/" << regions.size()
         << " order regions (" << empty_regions << " empty by reverse inequalities, "
         << nonempty_regions << " nonempty covered)." << endl;
    for (const auto& [fam, fi] : fam_summary) {
        cout << "  Family " << setw(3) << fam << ": " << fi.total << " regions ("
             << fi.empty << " empty, " << fi.nonempty << " nonempty, "
             << fi.leaves << " covered leaves)" << endl;
    }
    cout << "  Distinct cyclic words used: " << all_used_words.size()
         << " (pool=" << word_pool.size() << ", max_len=" << max_word_len
         << "), total tree nodes=" << total_nodes
         << ", covered_leaves=" << total_covered_leaves
         << ", empty_leaves=" << total_empty_leaves << endl;

    // Check 4: Negative Controls
    bool control_a_rejected = false;
    bool control_c_rejected = false;
    bool control_d_rejected = false;
    if (ctrl_reg_idx != -1) {
        const auto& reg = regions[ctrl_reg_idx];

        // Control A: Corrupt an essential cyclic word used in the first nonempty region
        // by removing all occurrences of letter 9 (replacing 9 -> 0).
        auto bad_words = word_pool;
        vector<int> bad_w = word_pool[ctrl_leaf.word_idx];
        for (int& ch : bad_w) if (ch == 9) ch = 0;
        bad_words[ctrl_leaf.word_idx] = bad_w;

        auto replay = verify_proof_tree_standalone(reg, proof_trees[ctrl_reg_idx].get(), bad_words);
        auto bad_wb = word_bounds_with_perm(bad_w, 10);
        auto bad_vb = induced_var_bounds_explicit(bad_wb.raw_bounds, bad_wb.perm, reg.slot_to_var, reg.d);
        auto fresh_certs = prove_covered_exact(
            ctrl_leaf.A, ctrl_leaf.b, ctrl_leaf.C, ctrl_leaf.d_vec, reg.d, bad_vb);
        control_a_rejected = (!replay.ok) && (!fresh_certs.has_value());
        cout << "[Negative Control A - corrupted word #" << ctrl_leaf.word_idx
             << " in region " << reg.family << ":" << reg.desc << "] replay_ok="
             << (replay.ok ? "true" : "false") << ", fresh_leaf_covered="
             << (fresh_certs.has_value() ? "true" : "false")
             << ", rejected=" << (control_a_rejected ? "true" : "false") << endl;

        // Control C: Corrupt a single multiplier in an exact Motzkin certificate
        MotzkinCert bad_cert = ctrl_leaf.all_certs[0];
        if (!bad_cert.y.empty()) bad_cert.y[0] += Rat(1, 7);
        vector<Rat> neg_e(reg.d, Rat(0));
        neg_e[0] = Rat(-1);
        bool bad_cert_ok = false;
        if (ctrl_leaf.first_bound.closed) {
            auto C2 = ctrl_leaf.C;
            auto d2 = ctrl_leaf.d_vec;
            C2.push_back(neg_e);
            d2.push_back(-ctrl_leaf.first_bound.u);
            bad_cert_ok = verify_motzkin_cert(ctrl_leaf.A, ctrl_leaf.b, C2, d2, bad_cert, reg.d);
        } else {
            auto A2 = ctrl_leaf.A;
            auto b2 = ctrl_leaf.b;
            A2.push_back(neg_e);
            b2.push_back(-ctrl_leaf.first_bound.u);
            bad_cert_ok = verify_motzkin_cert(A2, b2, ctrl_leaf.C, ctrl_leaf.d_vec, bad_cert, reg.d);
        }
        control_c_rejected = !bad_cert_ok;
        cout << "[Negative Control C - corrupted Motzkin certificate] accepted="
             << (bad_cert_ok ? "true" : "false") << ", rejected="
             << (control_c_rejected ? "true" : "false") << endl;

        // Control D: Corrupt the task-to-symbol bijection by duplicating symbol perm[0]
        // onto slot 9 (borrowing another variable's stronger symbol) and check rejection.
        auto good_wb = word_bounds_with_perm(word_pool[ctrl_leaf.word_idx], 10);
        vector<int> bad_perm = ctrl_leaf.task_to_symbol;
        bad_perm[9] = bad_perm[0];
        bool bad_perm_ok = verify_covered_leaf_standalone(
            reg, good_wb.raw_bounds, bad_perm, ctrl_leaf.all_certs,
            ctrl_leaf.A, ctrl_leaf.b, ctrl_leaf.C, ctrl_leaf.d_vec);
        control_d_rejected = !bad_perm_ok;
        cout << "[Negative Control D - non-bijective symbol reuse] accepted="
             << (bad_perm_ok ? "true" : "false") << ", rejected="
             << (control_d_rejected ? "true" : "false") << endl;
    }

    // Control B: Shifted density threshold 13/15 + 1/30 via (5,6,6,6,6,30)
    bool control_b_rejected = !obs_res.has_infinite_schedule;
    cout << "[Negative Control B - shifted density 13/15 + 1/30] rejected="
         << (control_b_rejected ? "true" : "false") << endl;

    bool all_controls_rejected =
        control_a_rejected && control_b_rejected && control_c_rejected && control_d_rejected;
    string control_status = all_controls_rejected ? "REJECTED" : "ACCEPTED";

    double el = elapsed_sec();
    bool contradiction = obs_res.has_infinite_schedule || (!tight_res.has_infinite_schedule) ||
                         grp_res.has_infinite_schedule || (!base5_ok) || (!ungrouped_ok);
    string result_str = contradiction ? "FAILS" : "PART";

    ostringstream not_checked_ss;
    if (!incomplete_descs.empty()) {
        not_checked_ss << "Incomplete order regions (";
        for (size_t i = 0; i < incomplete_descs.size(); ++i) {
            if (i) not_checked_ss << ", ";
            not_checked_ss << incomplete_descs[i];
        }
        not_checked_ss << "); ";
    }
    not_checked_ss << "the <=9-task finite cover (9,494 cyclic words of length up to 3,348 and LRAT refutation "
                   << "archived on Zenodo, not attached) and the Lean 4.19.0 formalization of the analytic reductions";

    ostringstream numbers;
    numbers << fixed << setprecision(2)
            << "regions_verified=" << verified_regions << "/75"
            << " (empty=" << empty_regions << ", nonempty=" << nonempty_regions << "), "
            << "words_used=" << all_used_words.size()
            << ", max_word_len=" << max_word_len
            << ", tree_nodes=" << total_nodes
            << ", covered_leaves=" << total_covered_leaves
            << ", empty_leaves=" << total_empty_leaves
            << ", obstruction_states=" << obs_res.states_explored
            << ", elapsed_sec=" << el;

    cout << "{\"result\": \"" << result_str << "\", "
         << "\"checked\": \"" << verified_regions
         << "/75 order regions of the 4 ten-task families (Table 1 + Section 3 reverse inequalities) "
         << "with independent cyclic-word cover, explicit task-to-symbol bijections with per-variable "
         << "minimum over all tasks, and exact arbitrary-precision rational Motzkin/Farkas certificates "
         << "re-verified standalone; <=5-task base case; exact finite-state proof of sharpness obstruction "
         << "(5,6,6,6,6,30) vs tight (5,6,6,6,6) and Section 1 counterexample (2,3,65/2) vs ungrouped (6,6,6,9,9,9,65/2)\", "
         << "\"not_checked\": \"" << not_checked_ss.str() << "\", "
         << "\"control\": \"" << control_status << "\", "
         << "\"numbers\": \"" << numbers.str() << "\"}" << endl;

    return 0;
}
