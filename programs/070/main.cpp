// Independent verifier for the <= 3-row natural descent spectrum claim (Theorem 10(a)):
//   "There exists a skew shape (connected or disconnected) with at most 3 nonempty rows
//    and n cells whose natural descent polynomial N_D is not real-rooted iff n = 89
//    (unique up to translation and 180-degree rotation: (51,44)/(6)) or n >= 91."
//
// Compile: g++ -O2 -std=c++20 verify_nat_3row.cpp -o verify_nat_3row
// Standard library only; zero external dependencies.

#include <algorithm>
#include <array>
#include <cassert>
#include <cfloat>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

// ============================================================================
// 1. Arbitrary-precision signed integer (base 10^9)
// ============================================================================
struct BigInt {
    static constexpr uint32_t BASE = 1000000000U;
    bool neg = false;
    std::vector<uint32_t> a;

    BigInt() = default;
    BigInt(int64_t v) {
        if (v < 0) {
            neg = true;
            uint64_t u = (uint64_t)(-(v + 1)) + 1ULL;
            while (u > 0) { a.push_back((uint32_t)(u % BASE)); u /= BASE; }
        } else {
            uint64_t u = (uint64_t)v;
            while (u > 0) { a.push_back((uint32_t)(u % BASE)); u /= BASE; }
        }
    }
    static BigInt from_u64(uint64_t u) {
        BigInt r;
        while (u > 0) { r.a.push_back((uint32_t)(u % BASE)); u /= BASE; }
        return r;
    }
    static BigInt from_u128(__uint128_t u) {
        BigInt r;
        while (u > 0) { r.a.push_back((uint32_t)(u % BASE)); u /= BASE; }
        return r;
    }

    bool is_zero() const { return a.empty(); }
    void trim() {
        while (!a.empty() && a.back() == 0) a.pop_back();
        if (a.empty()) neg = false;
    }
    BigInt abs_val() const {
        BigInt r = *this;
        r.neg = false;
        return r;
    }
    BigInt operator-() const {
        BigInt r = *this;
        if (!r.is_zero()) r.neg = !r.neg;
        return r;
    }

    static int cmp_abs(const BigInt& x, const BigInt& y) {
        if (x.a.size() != y.a.size()) return x.a.size() < y.a.size() ? -1 : 1;
        for (int i = (int)x.a.size() - 1; i >= 0; --i) {
            if (x.a[i] != y.a[i]) return x.a[i] < y.a[i] ? -1 : 1;
        }
        return 0;
    }
    static int cmp(const BigInt& x, const BigInt& y) {
        if (x.neg != y.neg) return x.neg ? -1 : 1;
        int c = cmp_abs(x, y);
        return x.neg ? -c : c;
    }
    bool operator==(const BigInt& o) const { return neg == o.neg && a == o.a; }
    bool operator!=(const BigInt& o) const { return !(*this == o); }
    bool operator<(const BigInt& o) const { return cmp(*this, o) < 0; }
    bool operator<=(const BigInt& o) const { return cmp(*this, o) <= 0; }
    bool operator>(const BigInt& o) const { return cmp(*this, o) > 0; }
    bool operator>=(const BigInt& o) const { return cmp(*this, o) >= 0; }

    static BigInt add_abs(const BigInt& x, const BigInt& y) {
        BigInt r;
        size_t n = std::max(x.a.size(), y.a.size());
        r.a.resize(n);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t s = carry + (i < x.a.size() ? x.a[i] : 0ULL) + (i < y.a.size() ? y.a[i] : 0ULL);
            if (s >= BASE) { r.a[i] = (uint32_t)(s - BASE); carry = 1; }
            else { r.a[i] = (uint32_t)s; carry = 0; }
        }
        if (carry) r.a.push_back((uint32_t)carry);
        return r;
    }
    // Assumes |x| >= |y|
    static BigInt sub_abs(const BigInt& x, const BigInt& y) {
        BigInt r;
        r.a.resize(x.a.size());
        int64_t borrow = 0;
        for (size_t i = 0; i < x.a.size(); ++i) {
            int64_t d = (int64_t)x.a[i] - (i < y.a.size() ? (int64_t)y.a[i] : 0LL) - borrow;
            if (d < 0) { d += BASE; borrow = 1; }
            else borrow = 0;
            r.a[i] = (uint32_t)d;
        }
        r.trim();
        return r;
    }

    BigInt operator+(const BigInt& o) const {
        if (neg == o.neg) {
            BigInt r = add_abs(*this, o);
            r.neg = neg;
            r.trim();
            return r;
        }
        int c = cmp_abs(*this, o);
        if (c == 0) return BigInt(0);
        if (c > 0) {
            BigInt r = sub_abs(*this, o);
            r.neg = neg;
            r.trim();
            return r;
        } else {
            BigInt r = sub_abs(o, *this);
            r.neg = o.neg;
            r.trim();
            return r;
        }
    }
    BigInt operator-(const BigInt& o) const { return *this + (-o); }
    BigInt& operator+=(const BigInt& o) { *this = *this + o; return *this; }
    BigInt& operator-=(const BigInt& o) { *this = *this - o; return *this; }

    BigInt mul_u32(uint32_t m) const {
        if (is_zero() || m == 0) return BigInt(0);
        BigInt r;
        r.neg = neg;
        r.a.resize(a.size());
        uint64_t carry = 0;
        for (size_t i = 0; i < a.size(); ++i) {
            uint64_t cur = (uint64_t)a[i] * m + carry;
            r.a[i] = (uint32_t)(cur % BASE);
            carry = cur / BASE;
        }
        while (carry > 0) { r.a.push_back((uint32_t)(carry % BASE)); carry /= BASE; }
        return r;
    }

    BigInt operator*(const BigInt& o) const {
        if (is_zero() || o.is_zero()) return BigInt(0);
        BigInt r;
        r.neg = (neg != o.neg);
        r.a.assign(a.size() + o.a.size(), 0);
        for (size_t i = 0; i < a.size(); ++i) {
            uint64_t carry = 0;
            uint64_t ai = a[i];
            for (size_t j = 0; j < o.a.size(); ++j) {
                uint64_t cur = r.a[i + j] + ai * o.a[j] + carry;
                r.a[i + j] = (uint32_t)(cur % BASE);
                carry = cur / BASE;
            }
            size_t k = i + o.a.size();
            while (carry > 0) {
                uint64_t cur = r.a[k] + carry;
                r.a[k] = (uint32_t)(cur % BASE);
                carry = cur / BASE;
                ++k;
            }
        }
        r.trim();
        return r;
    }

    static std::pair<BigInt, uint32_t> divmod_u32(const BigInt& x, uint32_t d) {
        assert(d > 0);
        BigInt q;
        q.a.resize(x.a.size());
        uint64_t rem = 0;
        for (int i = (int)x.a.size() - 1; i >= 0; --i) {
            rem = rem * BASE + x.a[i];
            q.a[i] = (uint32_t)(rem / d);
            rem %= d;
        }
        q.neg = x.neg;
        q.trim();
        return {q, (uint32_t)rem};
    }

    // Unsigned divmod: returns (q, r) with |x| = q * |y| + r, 0 <= r < |y|
    static std::pair<BigInt, BigInt> divmod_abs(const BigInt& u, const BigInt& v) {
        assert(!v.is_zero());
        int c = cmp_abs(u, v);
        if (c < 0) return {BigInt(0), u.abs_val()};
        if (c == 0) return {BigInt(1), BigInt(0)};
        int n = (int)v.a.size();
        int m = (int)u.a.size();
        if (n == 1) {
            auto [q, rem] = divmod_u32(u.abs_val(), v.a[0]);
            return {q, BigInt::from_u64(rem)};
        }
        uint32_t norm = BASE / (v.a.back() + 1);
        BigInt a_norm = u.abs_val().mul_u32(norm);
        BigInt b_norm = v.abs_val().mul_u32(norm);
        a_norm.a.resize((size_t)m + 1, 0);
        assert((int)b_norm.a.size() == n);

        BigInt q;
        q.a.assign((size_t)(m - n + 1), 0);
        for (int i = m - n; i >= 0; --i) {
            uint64_t hi = (uint64_t)a_norm.a[i + n] * BASE + a_norm.a[i + n - 1];
            uint64_t qhat = hi / b_norm.a[n - 1];
            uint64_t rhat = hi % b_norm.a[n - 1];
            while (qhat >= BASE || qhat * b_norm.a[n - 2] > rhat * BASE + a_norm.a[i + n - 2]) {
                --qhat;
                rhat += b_norm.a[n - 1];
                if (rhat >= BASE) break;
            }
            uint64_t carry = 0;
            for (int j = 0; j < n; ++j) {
                uint64_t prod = qhat * b_norm.a[j] + carry;
                uint64_t lo = prod % BASE;
                carry = prod / BASE;
                if (a_norm.a[i + j] >= lo) {
                    a_norm.a[i + j] -= (uint32_t)lo;
                } else {
                    a_norm.a[i + j] = (uint32_t)((uint64_t)a_norm.a[i + j] + BASE - lo);
                    carry += 1;
                }
            }
            if (a_norm.a[i + n] < carry) {
                --qhat;
                uint64_t c2 = 0;
                for (int j = 0; j < n; ++j) {
                    uint64_t cur = (uint64_t)a_norm.a[i + j] + b_norm.a[j] + c2;
                    if (cur >= BASE) { cur -= BASE; c2 = 1; } else c2 = 0;
                    a_norm.a[i + j] = (uint32_t)cur;
                }
                a_norm.a[i + n] = (uint32_t)((uint64_t)a_norm.a[i + n] + c2 - carry);
            } else {
                a_norm.a[i + n] -= (uint32_t)carry;
            }
            q.a[i] = (uint32_t)qhat;
        }
        q.trim();
        a_norm.trim();
        auto [r, rem_chk] = divmod_u32(a_norm, norm);
        assert(rem_chk == 0);
        r.trim();
        return {q, r};
    }

    BigInt operator/(const BigInt& o) const {
        auto [q, r] = divmod_abs(*this, o);
        (void)r;
        q.neg = (neg != o.neg);
        q.trim();
        return q;
    }
    BigInt operator%(const BigInt& o) const {
        auto [q, r] = divmod_abs(*this, o);
        (void)q;
        r.neg = neg;
        r.trim();
        return r;
    }

    static BigInt gcd(BigInt x, BigInt y) {
        x.neg = false;
        y.neg = false;
        while (!y.is_zero()) {
            BigInt r = divmod_abs(x, y).second;
            x = std::move(y);
            y = std::move(r);
        }
        return x;
    }

    long double to_ld() const {
        long double res = 0.0L;
        for (int i = (int)a.size() - 1; i >= 0; --i) {
            res = res * (long double)BASE + (long double)a[i];
        }
        return neg ? -res : res;
    }

    std::string to_string() const {
        if (is_zero()) return "0";
        std::ostringstream oss;
        if (neg) oss << '-';
        oss << a.back();
        for (int i = (int)a.size() - 2; i >= 0; --i) {
            oss << std::setw(9) << std::setfill('0') << a[i];
        }
        return oss.str();
    }
};

// ============================================================================
// 2. Deterministic 64-bit primality + Montgomery arithmetic + 3-prime CRT
// ============================================================================
static inline uint64_t mulmod64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)((__uint128_t)a * b % m);
}
static uint64_t powmod64(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1 % m;
    a %= m;
    while (e > 0) {
        if (e & 1) r = mulmod64(r, a, m);
        a = mulmod64(a, a, m);
        e >>= 1;
    }
    return r;
}
static bool is_prime64(uint64_t n) {
    if (n < 2) return false;
    for (uint64_t p : {2ULL, 3ULL, 5ULL, 7ULL, 11ULL, 13ULL, 17ULL, 19ULL, 23ULL, 29ULL, 31ULL, 37ULL}) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; ++s; }
    // Deterministic bases for all n < 2^64
    for (uint64_t a : {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL}) {
        if (a % n == 0) continue;
        uint64_t x = powmod64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (int r = 1; r < s; ++r) {
            x = mulmod64(x, x, n);
            if (x == n - 1) { composite = false; break; }
        }
        if (composite) return false;
    }
    return true;
}

struct MontCtx {
    uint64_t p = 0;
    uint64_t pinv = 0; // p * pinv == -1 (mod 2^64)
    uint64_t r2 = 0;   // 2^128 mod p
    uint64_t one = 0;  // 2^64 mod p

    void init(uint64_t mod) {
        p = mod;
        uint64_t inv = 1;
        for (int i = 0; i < 6; ++i) inv *= 2ULL - p * inv;
        pinv = 0ULL - inv;
        assert((uint64_t)(p * pinv) == UINT64_MAX);
        one = (uint64_t)((((__uint128_t)1 << 64)) % p);
        r2 = mulmod64(one, one, p);
    }
    inline uint64_t red(__uint128_t t) const {
        uint64_t m = (uint64_t)t * pinv;
        uint64_t r = (uint64_t)((t + (__uint128_t)m * p) >> 64);
        return r >= p ? r - p : r;
    }
    inline uint64_t mul(uint64_t a, uint64_t b) const {
        return red((__uint128_t)a * b);
    }
    inline uint64_t to_mont(uint64_t a) const {
        return mul(a % p, r2);
    }
    inline uint64_t from_mont(uint64_t a) const {
        return red(a);
    }
    inline uint64_t add(uint64_t a, uint64_t b) const {
        uint64_t s = a + b;
        return s >= p ? s - p : s;
    }
    inline uint64_t sub(uint64_t a, uint64_t b) const {
        return a >= b ? a - b : a + p - b;
    }
};

// ============================================================================
// 3. Exact BigInt Polynomial, Graeffe-Kurtz, and Sturm Sequence
// ============================================================================
using Poly = std::vector<BigInt>;

static void poly_trim(Poly& p) {
    while (!p.empty() && p.back().is_zero()) p.pop_back();
}
static BigInt poly_content(const Poly& p) {
    BigInt g(0);
    for (const auto& c : p) {
        if (!c.is_zero()) {
            g = g.is_zero() ? c.abs_val() : BigInt::gcd(g, c);
            if (g == BigInt(1)) break;
        }
    }
    return g;
}
static Poly poly_prim(Poly p) {
    poly_trim(p);
    if (p.empty()) return p;
    BigInt g = poly_content(p);
    if (g > BigInt(1)) {
        for (auto& c : p) {
            if (!c.is_zero()) c = c / g;
        }
    }
    return p;
}
static Poly poly_deriv(const Poly& p) {
    if (p.size() <= 1) return {};
    Poly r(p.size() - 1);
    for (size_t i = 1; i < p.size(); ++i) {
        r[i - 1] = p[i].mul_u32((uint32_t)i);
    }
    poly_trim(r);
    return r;
}

// Positive-multiplier pseudo-remainder: P_pos * A = Q * B + R with P_pos > 0.
static Poly poly_pseudo_rem_pos(Poly A, const Poly& B) {
    poly_trim(A);
    assert(!B.empty());
    int db = (int)B.size() - 1;
    BigInt bn = B[db];
    BigInt abn = bn.abs_val();
    bool bn_neg = bn.neg;
    while (!A.empty() && (int)A.size() - 1 >= db) {
        int da = (int)A.size() - 1;
        BigInt ak = A[da];
        if (ak.is_zero()) { A.pop_back(); continue; }
        BigInt multB = bn_neg ? -ak : ak;
        int shift = da - db;
        for (int j = 0; j < da; ++j) {
            BigInt cur = A[j] * abn;
            if (j >= shift) {
                cur -= multB * B[j - shift];
            }
            A[j] = std::move(cur);
        }
        A.pop_back();
        poly_trim(A);
        if (!A.empty()) A = poly_prim(std::move(A));
    }
    return A;
}

struct ExactRootResult {
    bool is_real_rooted = false;
    bool squarefree = false;
    int degree = 0;
    int distinct_real_roots = 0;
    bool certified_by_graeffe = false;
};

static ExactRootResult sturm_exact(const Poly& P_in) {
    Poly P = poly_prim(P_in);
    ExactRootResult res;
    if (P.empty()) return res;
    res.degree = (int)P.size() - 1;
    if (res.degree == 0) {
        res.is_real_rooted = true;
        res.squarefree = true;
        res.distinct_real_roots = 0;
        return res;
    }
    std::vector<Poly> seq;
    seq.push_back(P);
    seq.push_back(poly_prim(poly_deriv(P)));
    while (seq.back().size() > 1) {
        Poly rem = poly_pseudo_rem_pos(seq[seq.size() - 2], seq.back());
        if (rem.empty()) break;
        for (auto& c : rem) c = -c;
        seq.push_back(poly_prim(std::move(rem)));
    }
    int deg_gcd = (int)seq.back().size() - 1;
    int v_neg = 0, v_pos = 0;
    int prev_neg = 0, prev_pos = 0;
    for (const auto& s : seq) {
        int d = (int)s.size() - 1;
        int lc_sgn = s.back().neg ? -1 : 1;
        int s_pos = lc_sgn;
        int s_neg = (d & 1) ? -lc_sgn : lc_sgn;
        if (prev_pos != 0 && s_pos != prev_pos) ++v_pos;
        if (prev_neg != 0 && s_neg != prev_neg) ++v_neg;
        prev_pos = s_pos;
        prev_neg = s_neg;
    }
    res.distinct_real_roots = v_neg - v_pos;
    res.squarefree = (deg_gcd == 0);
    res.is_real_rooted = (res.distinct_real_roots == res.degree - deg_gcd);
    return res;
}

static bool check_kurtz_bigint(const Poly& p) {
    int d = (int)p.size() - 1;
    for (int k = 0; k <= d; ++k) {
        if (p[k].is_zero() || p[k].neg) return false;
    }
    for (int k = 1; k < d; ++k) {
        BigInt lhs = p[k] * p[k];
        BigInt rhs = (p[k - 1] * p[k + 1]).mul_u32(4U);
        if (lhs <= rhs) return false;
    }
    return true;
}

static ExactRootResult certify_exact_bigint(const Poly& P_in) {
    Poly cur = P_in;
    poly_trim(cur);
    int d = (int)cur.size() - 1;
    if (d <= 1) {
        ExactRootResult r;
        r.degree = std::max(0, d);
        r.is_real_rooted = true;
        r.squarefree = true;
        r.distinct_real_roots = std::max(0, d);
        r.certified_by_graeffe = true;
        return r;
    }
    bool all_pos = true;
    for (int k = 0; k <= d; ++k) {
        if (cur[k].is_zero() || cur[k].neg) { all_pos = false; break; }
    }
    if (all_pos) {
        if (check_kurtz_bigint(cur)) {
            return {true, true, d, d, true};
        }
        // Up to 5 exact BigInt Graeffe steps before Sturm
        Poly g = cur;
        for (int step = 0; step < 5; ++step) {
            Poly nxt(d + 1);
            bool ok_pos = true;
            for (int k = 0; k <= d; ++k) {
                BigInt val = g[k] * g[k];
                int m = std::min(k, d - k);
                BigInt s_odd(0), s_even(0);
                for (int r = 1; r <= m; ++r) {
                    BigInt pr = g[k - r] * g[k + r];
                    if (r & 1) s_odd += pr;
                    else s_even += pr;
                }
                val += (s_even - s_odd).mul_u32(2U);
                if (val.is_zero() || val.neg) { ok_pos = false; break; }
                nxt[k] = std::move(val);
            }
            if (!ok_pos) break;
            g = std::move(nxt);
            if (check_kurtz_bigint(g)) {
                return {true, true, d, d, true};
            }
        }
    }
    return sturm_exact(P_in);
}

// Exact Turan-Laguerre evaluation: returns P'(x)^2 - P(x)P''(x) at integer x.
static BigInt turan_at_int(const Poly& P, int64_t x_val) {
    BigInt x(x_val);
    int d = (int)P.size() - 1;
    BigInt v(0), vp(0), vpp(0);
    for (int k = d; k >= 0; --k) {
        vpp = vpp * x + vp.mul_u32(2U);
        vp = vp * x + v;
        v = v * x + P[k];
    }
    return vp * vp - v * vpp;
}

// ============================================================================
// 4. Rigorous Interval (Midpoint-Radius) Graeffe-Kurtz in long double
// ============================================================================
static inline bool check_kurtz_interval_ld(const long double* c, const long double* e, int d) {
    static constexpr long double eps_rel = 16.0L * (long double)LDBL_EPSILON;
    for (int k = 1; k < d; ++k) {
        long double lo = c[k] - e[k];
        long double hi1 = c[k - 1] + e[k - 1];
        long double hi2 = c[k + 1] + e[k + 1];
        if (!(lo > 0.0L && hi1 > 0.0L && hi2 > 0.0L)) return false;
        int e0, e1, e2;
        long double m0 = std::frexp(lo, &e0);
        long double m1 = std::frexp(hi1, &e1);
        long double m2 = std::frexp(hi2, &e2);
        int de = (e1 + e2) - 2 * e0;
        if (de >= 2) return false;
        if (de <= -6) continue;
        long double lhs = (m0 * m0) * (1.0L - eps_rel);
        long double rhs = std::ldexp(4.0L * m1 * m2, de) * (1.0L + eps_rel);
        if (!(lhs > rhs)) return false;
    }
    return true;
}

// Returns true ONLY when mathematically guaranteed that P has d simple strictly negative real roots.
static bool certify_interval_ld(long double* c, long double* e, int d) {
    if (d <= 1) return true;
    static constexpr long double u = (long double)LDBL_EPSILON;
    static constexpr long double eps_dot = 256.0L * u;
    static constexpr long double eps_rel = 16.0L * u;
    static constexpr int safe_exp = (LDBL_MAX_EXP / 4) - 64;
    static const long double safe_lo = std::ldexp(1.0L, -safe_exp);
    static const long double safe_hi = std::ldexp(1.0L, safe_exp);
    static const long double underflow_pad = std::ldexp(1.0L, -(LDBL_MAX_EXP - 120));
    static const long double min_pos = std::ldexp(1.0L, -(LDBL_MAX_EXP - 200));

    for (int k = 0; k <= d; ++k) {
        if (!std::isfinite(c[k]) || !std::isfinite(e[k]) || !(c[k] - e[k] > min_pos)) return false;
    }
    if (check_kurtz_interval_ld(c, e, d)) return true;

    long double nc[64], ne[64];
    for (int step = 0; step < 7; ++step) {
        // Power-of-2 balanced rescaling (exact in binary floating point)
        int min_e = 1000000, max_e = -1000000;
        for (int k = 0; k <= d; ++k) {
            int el, eh;
            (void)std::frexp(c[k] - e[k], &el);
            (void)std::frexp(c[k] + e[k], &eh);
            if (el < min_e) min_e = el;
            if (eh > max_e) max_e = eh;
        }
        int shift = (min_e + max_e) / 2;
        if (shift != 0) {
            for (int k = 0; k <= d; ++k) {
                c[k] = std::ldexp(c[k], -shift);
                e[k] = std::ldexp(e[k], -shift);
            }
        }
        for (int k = 0; k <= d; ++k) {
            if (!(c[k] - e[k] >= safe_lo && c[k] + e[k] <= safe_hi)) return false;
        }

        // One Graeffe step with midpoint-radius error propagation
        for (int k = 0; k <= d; ++k) {
            long double ck = c[k], ek = e[k];
            long double val = ck * ck;
            long double abssum = val;
            long double perr = ek * (2.0L * ck + ek);
            int m = (k < d - k) ? k : (d - k);
            long double s_odd = 0.0L, s_even = 0.0L;
            long double a_sum = 0.0L, p_sum = 0.0L;
            int r = 1;
            for (; r + 1 <= m; r += 2) {
                long double c1 = c[k - r], c2 = c[k + r];
                long double e1 = e[k - r], e2 = e[k + r];
                long double p1 = c1 * c2;
                s_odd += p1;
                a_sum += p1;
                p_sum += (c1 + e1) * e2 + c2 * e1;

                long double c3 = c[k - r - 1], c4 = c[k + r + 1];
                long double e3 = e[k - r - 1], e4 = e[k + r + 1];
                long double p2 = c3 * c4;
                s_even += p2;
                a_sum += p2;
                p_sum += (c3 + e3) * e4 + c4 * e3;
            }
            if (r <= m) {
                long double c1 = c[k - r], c2 = c[k + r];
                long double e1 = e[k - r], e2 = e[k + r];
                long double p1 = c1 * c2;
                s_odd += p1;
                a_sum += p1;
                p_sum += (c1 + e1) * e2 + c2 * e1;
            }
            val += 2.0L * (s_even - s_odd);
            abssum += 2.0L * a_sum;
            perr += 2.0L * p_sum;

            long double err_new = (perr * (1.0L + eps_rel) + abssum * eps_dot + underflow_pad) * (1.0L + eps_rel);
            if (!std::isfinite(val) || !std::isfinite(err_new) || !(val - err_new > min_pos)) {
                return false;
            }
            nc[k] = val;
            ne[k] = err_new;
        }
        for (int k = 0; k <= d; ++k) {
            c[k] = nc[k];
            e[k] = ne[k];
        }
        if (check_kurtz_interval_ld(c, e, d)) return true;
    }
    return false;
}

// ============================================================================
// 5. Direct SYT Enumeration Oracle (from paper definitions, for small n)
// ============================================================================
static std::vector<uint64_t> syt_ndes_poly(const std::vector<int>& lam, const std::vector<int>& mu) {
    int rows = (int)lam.size();
    int n = 0;
    for (int r = 0; r < rows; ++r) n += lam[r] - mu[r];
    std::vector<uint64_t> cnt(n + 1, 0);
    std::vector<int> filled(rows, 0);

    auto dfs = [&](auto& self, int step, int last_row, int ndes) -> void {
        if (step == n) {
            cnt[ndes]++;
            return;
        }
        for (int r = 0; r < rows; ++r) {
            int col = mu[r] + filled[r];
            if (col >= lam[r]) continue;
            if (r > 0 && col >= mu[r - 1]) {
                if (mu[r - 1] + filled[r - 1] <= col) continue;
            }
            filled[r]++;
            int nd = ndes + (step > 0 && r < last_row ? 1 : 0);
            self(self, step + 1, r, nd);
            filled[r]--;
        }
    };
    dfs(dfs, 0, -1, 0);
    while (cnt.size() > 1 && cnt.back() == 0) cnt.pop_back();
    return cnt;
}

// ============================================================================
// 6. Exact Binomial Table (BigInt) & 2-Row Closed Form (Eq. 6)
// ============================================================================
static std::vector<std::vector<BigInt>> BINOM_BIG;

static void init_binom_big(int max_n) {
    BINOM_BIG.assign(max_n + 1, {});
    for (int n = 0; n <= max_n; ++n) {
        BINOM_BIG[n].resize(n + 1);
        BINOM_BIG[n][0] = BigInt(1);
        BINOM_BIG[n][n] = BigInt(1);
        for (int k = 1; k < n; ++k) {
            BINOM_BIG[n][k] = BINOM_BIG[n - 1][k - 1] + BINOM_BIG[n - 1][k];
        }
    }
}
static inline BigInt binom_big(int n, int k) {
    if (k < 0 || k > n || n < 0) return BigInt(0);
    return BINOM_BIG[n][k];
}

// Connected 2-row natural descent polynomial for row lengths r1, r2 and overlap b (1 <= b <= min(r1,r2))
static Poly poly_2row_nat(int r1, int r2, int b) {
    int p = std::min(r1, r2);
    int n = r1 + r2;
    Poly res(p + 1);
    for (int k = 0; k <= p; ++k) {
        BigInt t1 = binom_big(r1, k) * binom_big(r2, k);
        BigInt t2 = binom_big(b + 1, k + 1) * binom_big(n - b - 1, k - 1);
        res[k] = t1 - t2;
    }
    poly_trim(res);
    return res;
}

// Disjoint union with a single box: g(t) = (1 + n*t)*f(t) + t*(1 - t)*f'(t)
static Poly add_isolated_box(const Poly& f, int n) {
    int d = (int)f.size() - 1;
    Poly g(d + 2, BigInt(0));
    for (int k = 0; k <= d + 1; ++k) {
        BigInt v(0);
        if (k <= d) v += f[k].mul_u32((uint32_t)(k + 1));
        if (k >= 1 && k - 1 <= d) v += f[k - 1].mul_u32((uint32_t)(n + 1 - k));
        g[k] = std::move(v);
    }
    poly_trim(g);
    return g;
}

// ============================================================================
// 7. 3-Prime Montgomery Kreweras Engine for Connected 3-Row Shapes (n <= 90)
// ============================================================================
struct ThreePrimeEngine {
    MontCtx ctx[3];
    uint64_t inv_p0_R_p1 = 0;
    uint64_t p0_R_p2 = 0;
    uint64_t inv_p01_R_p2 = 0;
    __uint128_t P01 = 0;
    long double P01_ld = 0.0L;
    BigInt P01_big;

    // C[pi][d][top] = binom(top, d) * R mod P[pi] (Montgomery form)
    uint64_t C[3][96][160];
    // S[pi][n][j] = (-1)^j * binom(n+1, j) mod P[pi] (normal form)
    uint64_t S[3][92][64];

    void init() {
        std::vector<uint64_t> primes;
        for (uint64_t cand = (1ULL << 57) - 1; primes.size() < 3; cand -= 2) {
            if (is_prime64(cand)) primes.push_back(cand);
        }
        std::sort(primes.begin(), primes.end());
        assert(primes[0] < primes[1] && primes[1] < primes[2]);
        assert(primes[0] > (1ULL << 56));
        for (int pi = 0; pi < 3; ++pi) ctx[pi].init(primes[pi]);

        uint64_t inv_p0_p1 = powmod64(primes[0], primes[1] - 2, primes[1]);
        assert(mulmod64(primes[0], inv_p0_p1, primes[1]) == 1);
        inv_p0_R_p1 = ctx[1].to_mont(inv_p0_p1);

        P01 = (__uint128_t)primes[0] * primes[1];
        P01_ld = (long double)P01;
        P01_big = BigInt::from_u128(P01);

        p0_R_p2 = ctx[2].to_mont(primes[0]);
        uint64_t p01_mod_p2 = (uint64_t)(P01 % primes[2]);
        uint64_t inv_p01_p2 = powmod64(p01_mod_p2, primes[2] - 2, primes[2]);
        assert(mulmod64(p01_mod_p2, inv_p01_p2, primes[2]) == 1);
        inv_p01_R_p2 = ctx[2].to_mont(inv_p01_p2);

        // Precompute binomial tables C and alternating tables S
        for (int pi = 0; pi < 3; ++pi) {
            uint64_t p = ctx[pi].p;
            static uint64_t tri[160][96];
            for (int top = 0; top < 160; ++top) {
                for (int d = 0; d < 96; ++d) tri[top][d] = 0;
                tri[top][0] = 1;
                int lim = std::min(top, 95);
                for (int d = 1; d <= lim; ++d) {
                    uint64_t s = tri[top - 1][d - 1] + tri[top - 1][d];
                    tri[top][d] = s >= p ? s - p : s;
                }
            }
            for (int d = 0; d < 96; ++d) {
                for (int top = 0; top < 160; ++top) {
                    C[pi][d][top] = ctx[pi].to_mont(tri[top][d]);
                }
            }
            for (int n = 1; n <= 91; ++n) {
                for (int j = 0; j < 64; ++j) {
                    uint64_t b = tri[n + 1][j];
                    if ((j & 1) && b != 0) S[pi][n][j] = p - b;
                    else S[pi][n][j] = b;
                }
            }
        }
    }

    // Reconstruct exact BigInt from (r0, r1, r2) with nprimes in {1,2,3}
    BigInt crt_to_bigint(uint64_t r0, uint64_t r1, uint64_t r2, int nprimes) const {
        if (nprimes == 1) return BigInt::from_u64(r0);
        uint64_t diff1 = ctx[1].sub(r1, r0);
        uint64_t v1 = ctx[1].mul(diff1, inv_p0_R_p1);
        __uint128_t x12 = (__uint128_t)r0 + (__uint128_t)v1 * ctx[0].p;
        if (nprimes == 2) return BigInt::from_u128(x12);
        uint64_t x12_mod_p2 = ctx[2].add(r0, ctx[2].mul(v1, p0_R_p2));
        uint64_t diff2 = ctx[2].sub(r2, x12_mod_p2);
        uint64_t v2 = ctx[2].mul(diff2, inv_p01_R_p2);
        return BigInt::from_u128(x12) + P01_big * BigInt::from_u64(v2);
    }

    // Reconstruct rigorous midpoint-radius long double from (r0, r1, r2)
    inline void crt_to_ld(uint64_t r0, uint64_t r1, uint64_t r2, int nprimes,
                          long double& mid, long double& err) const {
        static constexpr long double eps1 = 4.0L * (long double)LDBL_EPSILON;
        static constexpr long double eps2 = 8.0L * (long double)LDBL_EPSILON;
        static constexpr long double eps3 = 16.0L * (long double)LDBL_EPSILON;
        if (nprimes == 1) {
            mid = (long double)r0;
            err = eps1 * mid;
            return;
        }
        uint64_t diff1 = ctx[1].sub(r1, r0);
        uint64_t v1 = ctx[1].mul(diff1, inv_p0_R_p1);
        __uint128_t x12 = (__uint128_t)r0 + (__uint128_t)v1 * ctx[0].p;
        if (nprimes == 2) {
            mid = (long double)x12;
            err = eps2 * mid;
            return;
        }
        uint64_t x12_mod_p2 = ctx[2].add(r0, ctx[2].mul(v1, p0_R_p2));
        uint64_t diff2 = ctx[2].sub(r2, x12_mod_p2);
        uint64_t v2 = ctx[2].mul(diff2, inv_p01_R_p2);
        mid = (long double)x12 + (long double)v2 * P01_ld;
        err = eps3 * mid;
    }

    // Compute N_D(t) mod P[0..nprimes-1] for connected 3-row shape (r1, r2, r3, b1, b2)
    // using precomputed top-left 2x2 minor M12[pi][0..dmax].
    inline void compute_3row_mod(int n, int r1, int r2, int r3, int b1, int b2,
                                 int dmax, int nprimes,
                                 const uint64_t M12[3][64],
                                 uint64_t w_mod[3][64]) const {
        int c11 = r1, d11 = r1;
        int c12 = r1 + r2 - b1, d12 = c12 + 1;
        int c13 = n - b1 - b2, d13 = c13 + 2;
        int c21 = b1, d21 = b1 - 1;
        int c22 = r2, d22 = r2;
        int c23 = r2 + r3 - b2, d23 = c23 + 1;
        int c31 = b1 + b2 - r2, d31 = c31 - 2;
        int c32 = b2, d32 = b2 - 1;
        int c33 = r3, d33 = r3;

        uint64_t E[64];
        for (int pi = 0; pi < nprimes; ++pi) {
            const MontCtx& mc = ctx[pi];
            const uint64_t* a11 = C[pi][d11] + c11;
            const uint64_t* a13 = C[pi][d13] + c13;
            const uint64_t* a21 = C[pi][d21] + c21;
            const uint64_t* a23 = C[pi][d23] + c23;
            const uint64_t* a32 = C[pi][d32] + c32;
            const uint64_t* a33 = C[pi][d33] + c33;
            const uint64_t* m12 = M12[pi];

            if (d31 < 0) {
                for (int m = 0; m <= dmax; ++m) {
                    uint64_t t1 = mc.mul(a33[m], m12[m]);
                    uint64_t u = mc.sub(mc.mul(a13[m], a21[m]), mc.mul(a23[m], a11[m]));
                    E[m] = mc.add(t1, mc.mul(a32[m], u));
                }
            } else {
                const uint64_t* a12 = C[pi][d12] + c12;
                const uint64_t* a22 = C[pi][d22] + c22;
                const uint64_t* a31 = C[pi][d31] + c31;
                for (int m = 0; m <= dmax; ++m) {
                    uint64_t t1 = mc.mul(a33[m], m12[m]);
                    uint64_t m13 = mc.sub(mc.mul(a11[m], a32[m]), mc.mul(a12[m], a31[m]));
                    uint64_t m23 = mc.sub(mc.mul(a21[m], a32[m]), mc.mul(a22[m], a31[m]));
                    uint64_t t2 = mc.mul(a23[m], m13);
                    uint64_t t3 = mc.mul(a13[m], m23);
                    E[m] = mc.add(mc.sub(t1, t2), t3);
                }
            }

            // Convert E_mont[0..dmax] to normal-form w_mod[pi][0..dmax] via (1-t)^(n+1)
            const uint64_t* Sn = S[pi][n];
            for (int k = 0; k <= dmax; ++k) {
                __uint128_t acc = 0;
                for (int m = 0; m <= k; ++m) {
                    acc += (__uint128_t)E[m] * Sn[k - m];
                }
                w_mod[pi][k] = mc.red(acc);
            }
        }
    }

    Poly compute_3row_bigint(int n, int r1, int r2, int r3, int b1, int b2) const {
        int dmax = n - std::max({r1, r2, r3});
        int nprimes = (n <= 35) ? 1 : (n <= 70 ? 2 : 3);
        uint64_t M12[3][64];
        int c11 = r1, d11 = r1;
        int c12 = r1 + r2 - b1, d12 = c12 + 1;
        int c21 = b1, d21 = b1 - 1;
        int c22 = r2, d22 = r2;
        for (int pi = 0; pi < nprimes; ++pi) {
            const MontCtx& mc = ctx[pi];
            const uint64_t* a11 = C[pi][d11] + c11;
            const uint64_t* a12 = C[pi][d12] + c12;
            const uint64_t* a21 = C[pi][d21] + c21;
            const uint64_t* a22 = C[pi][d22] + c22;
            for (int m = 0; m <= dmax; ++m) {
                M12[pi][m] = mc.sub(mc.mul(a11[m], a22[m]), mc.mul(a12[m], a21[m]));
            }
        }
        uint64_t w_mod[3][64];
        compute_3row_mod(n, r1, r2, r3, b1, b2, dmax, nprimes, M12, w_mod);
        Poly res(dmax + 1);
        for (int k = 0; k <= dmax; ++k) {
            res[k] = crt_to_bigint(w_mod[0][k], nprimes >= 2 ? w_mod[1][k] : 0,
                                   nprimes >= 3 ? w_mod[2][k] : 0, nprimes);
        }
        poly_trim(res);
        return res;
    }
};

// ============================================================================
// 8. Exact BigInt Infinite-Ray Turan-Laguerre Certificate (d = 1, 2)
// ============================================================================
static BigInt factorial_big(int n) {
    BigInt r(1);
    for (int i = 2; i <= n; ++i) r = r.mul_u32((uint32_t)i);
    return r;
}
static BigInt pow_big(int base, int exp) {
    BigInt r(1), b(base);
    for (int i = 0; i < exp; ++i) r = r * b;
    return r;
}

struct RayCertResult {
    bool certified = false;
    int shift_used = -1;
    bool formula_matched = false;
    bool eta_matched = false;
};

// Certifies that N_{(m+d+6, m)/(6)}(t) is NOT real-rooted for ALL m >= M
// using the truncated reversed rescaled polynomial R_m(z) at j <= 26, z = X,
// with exact tail bounds e_r = 2 d! X^(27-r) / ((27-r)!(27+d)!) and exact
// Newton forward differences of the degree-104 Turan upper bound H(y).
static RayCertResult certify_infinite_ray(int d, int M, int X, int64_t eta_num_1e12, bool allow_shift) {
    RayCertResult res;
    constexpr int JMAX = 26;
    constexpr int DEG_F = 2 * JMAX; // 52
    constexpr int DEG_H = 2 * DEG_F; // 104

    BigInt fact_d = factorial_big(d);
    BigInt D_com = factorial_big(JMAX) * factorial_big(JMAX + d + 6);
    std::vector<BigInt> A_coeff(JMAX + 1), B_coeff(JMAX + 1);
    for (int j = 0; j <= JMAX; ++j) {
        BigInt denA = factorial_big(j) * factorial_big(j + d);
        auto [qA, rA] = BigInt::divmod_abs(fact_d * D_com, denA);
        assert(rA.is_zero());
        A_coeff[j] = std::move(qA);
        if (j >= 6) {
            BigInt denB = factorial_big(j - 6) * factorial_big(j + d + 6);
            auto [qB, rB] = BigInt::divmod_abs(fact_d * D_com, denB);
            assert(rB.is_zero());
            B_coeff[j] = std::move(qB);
        }
    }

    std::vector<BigInt> X_pow(JMAX + 2);
    X_pow[0] = BigInt(1);
    for (int j = 1; j <= JMAX + 1; ++j) X_pow[j] = X_pow[j - 1].mul_u32((uint32_t)X);

    auto eval_f = [&](int m, BigInt& f0, BigInt& f1, BigInt& f2) {
        std::vector<BigInt> m_pow(DEG_F + 1);
        m_pow[0] = BigInt(1);
        for (int e = 1; e <= DEG_F; ++e) m_pow[e] = m_pow[e - 1].mul_u32((uint32_t)m);

        BigInt rise5(1);
        for (int s = 1; s <= 5; ++s) rise5 = rise5.mul_u32((uint32_t)(m + d + s));

        f0 = BigInt(0); f1 = BigInt(0); f2 = BigInt(0);
        BigInt fall_j(1);     // prod_{s=0}^{j-1} (m - s)
        BigInt mid_prod(1);   // prod_{s=5}^{j-2} (m - s) for j >= 6

        for (int j = 0; j <= JMAX; ++j) {
            if (j >= 1) fall_j = fall_j.mul_u32((uint32_t)(m - (j - 1)));
            if (j >= 7) mid_prod = mid_prod.mul_u32((uint32_t)(m - (j - 2)));

            BigInt term = A_coeff[j] * fall_j * fall_j * m_pow[DEG_F - 2 * j];
            if (j >= 6) {
                BigInt fall_jp1 = fall_j.mul_u32((uint32_t)(m - j));
                BigInt termB = B_coeff[j] * rise5 * mid_prod * fall_jp1 * m_pow[DEG_F - 2 * j];
                term -= termB;
            }
            if (j & 1) term = -term;
            f0 += term * X_pow[j];
            if (j >= 1) f1 += term.mul_u32((uint32_t)j) * X_pow[j - 1];
            if (j >= 2) f2 += term.mul_u32((uint32_t)(j * (j - 1))) * X_pow[j - 2];
        }
    };

    // Independent cross-check: verify f0(M) matches exact reversed N_{(M+d+6,M)/(6)} truncated to j<=26
    {
        Poly N_exact = poly_2row_nat(M + d, M, M - 6);
        assert((int)N_exact.size() - 1 == M);
        BigInt lhs = binom_big(M + d, d);
        BigInt f0_M, f1_M, f2_M;
        eval_f(M, f0_M, f1_M, f2_M);
        lhs = lhs * f0_M;

        std::vector<BigInt> M_pow(DEG_F + 1);
        M_pow[0] = BigInt(1);
        for (int e = 1; e <= DEG_F; ++e) M_pow[e] = M_pow[e - 1].mul_u32((uint32_t)M);
        BigInt rhs(0);
        for (int j = 0; j <= JMAX; ++j) {
            BigInt cj = N_exact[M - j] * X_pow[j] * M_pow[DEG_F - 2 * j];
            if (j & 1) rhs -= cj;
            else rhs += cj;
        }
        rhs = rhs * D_com;
        res.formula_matched = (lhs == rhs);
        assert(res.formula_matched);
    }

    // Exact uniform tail bounds for j >= 27 (valid since ratio X/((28-r)(28+d)) <= 65/754 < 1/2):
    // e_r = E_r / E_den
    BigInt E_den = factorial_big(JMAX + 1) * factorial_big(JMAX + 1 + d);
    BigInt E0 = fact_d.mul_u32(2U) * pow_big(X, JMAX + 1);
    BigInt E1 = fact_d.mul_u32((uint32_t)(2 * (JMAX + 1))) * pow_big(X, JMAX);
    BigInt E2 = fact_d.mul_u32((uint32_t)(2 * (JMAX + 1) * JMAX)) * pow_big(X, JMAX - 1);

    BigInt E_den_sq = E_den * E_den;
    BigInt D_E = D_com * E_den;
    BigInt D_sq_err = (D_com * D_com) * (E1 * E1 + E0 * E2);

    auto test_start = [&](int M0, bool check_eta) -> bool {
        std::vector<BigInt> f0(DEG_H + 1), f1(DEG_H + 1), f2(DEG_H + 1);
        for (int y = 0; y <= DEG_H; ++y) {
            eval_f(M0 + y, f0[y], f1[y], f2[y]);
        }

        // Compute Newton forward differences of f_r at y = 0..DEG_F
        auto fwd_diffs_abs = [&](const std::vector<BigInt>& fv) {
            std::vector<BigInt> cur(fv.begin(), fv.begin() + DEG_F + 1);
            std::vector<BigInt> diffs(DEG_F + 1);
            for (int k = 0; k <= DEG_F; ++k) {
                diffs[k] = cur[0].abs_val();
                for (int i = 0; i < DEG_F - k; ++i) {
                    cur[i] = cur[i + 1] - cur[i];
                }
            }
            return diffs;
        };
        auto df0 = fwd_diffs_abs(f0);
        auto df1 = fwd_diffs_abs(f1);
        auto df2 = fwd_diffs_abs(f2);

        // Evaluate H(y) for y = 0..DEG_H
        std::vector<BigInt> H(DEG_H + 1);
        for (int y = 0; y <= DEG_H; ++y) {
            BigInt g0(0), g1(0), g2(0);
            int klim = std::min(y, DEG_F);
            for (int k = 0; k <= klim; ++k) {
                const BigInt& bk = BINOM_BIG[y][k];
                g0 += df0[k] * bk;
                g1 += df1[k] * bk;
                g2 += df2[k] * bk;
            }
            BigInt my52 = pow_big(M0 + y, DEG_F);
            BigInt my104 = my52 * my52;
            BigInt turan_main = E_den_sq * (f1[y] * f1[y] - f0[y] * f2[y]);
            BigInt lin_err = (D_E * my52) * (E1.mul_u32(2U) * g1 + E0 * g2 + E2 * g0);
            BigInt quad_err = D_sq_err * my104;
            H[y] = turan_main + lin_err + quad_err;
        }

        if (check_eta && eta_num_1e12 > 0) {
            BigInt M52 = pow_big(M0, DEG_F);
            BigInt scale = D_com * D_com * E_den_sq * (M52 * M52);
            // Check H[0] * 10^12 <= -eta_num_1e12 * scale
            BigInt lhs = H[0] * BigInt(1000000000000LL);
            BigInt rhs = -(scale * BigInt(eta_num_1e12));
            res.eta_matched = (lhs <= rhs);
        }

        // Newton forward difference triangle of H[0..DEG_H]
        std::vector<BigInt> cur = H;
        for (int k = 0; k <= DEG_H; ++k) {
            if (k == 0) {
                if (!(cur[0].neg && !cur[0].is_zero())) return false;
            } else {
                if (!cur[0].is_zero() && !cur[0].neg) return false;
            }
            for (int i = 0; i < DEG_H - k; ++i) {
                cur[i] = cur[i + 1] - cur[i];
            }
        }
        return true;
    };

    if (test_start(M, true)) {
        res.certified = true;
        res.shift_used = 0;
        return res;
    }
    if (!allow_shift) return res;

    // Optional fallback: directly certify m = M..M+s-1 by exact Sturm, then shift M0 = M+s
    for (int s = 1; s <= 15; ++s) {
        Poly N_prev = poly_2row_nat(M + s - 1 + d, M + s - 1, M + s - 1 - 6);
        ExactRootResult er = sturm_exact(N_prev);
        if (er.is_real_rooted) return res; // Genuine real-rooted shape at M+s-1: cannot certify!
        if (test_start(M + s, false)) {
            res.certified = true;
            res.shift_used = s;
            return res;
        }
    }
    return res;
}

// ============================================================================
// 9. Self-tests & Main Verification Driver
// ============================================================================
static void run_self_tests(const ThreePrimeEngine& eng) {
    // 1. BigInt divmod and gcd self-test
    uint64_t rng = 0x9e3779b97f4a7c15ULL;
    auto next_u64 = [&]() {
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        return rng;
    };
    for (int t = 0; t < 200; ++t) {
        BigInt a = BigInt::from_u64(next_u64()) * BigInt::from_u64(next_u64()) * BigInt::from_u64(next_u64());
        BigInt b = BigInt::from_u64(next_u64()) * BigInt::from_u64((next_u64() % 1000000000ULL) + 1ULL);
        if (b.is_zero()) b = BigInt(1);
        auto [q, r] = BigInt::divmod_abs(a, b);
        assert(q * b + r == a);
        assert(r >= BigInt(0) && r < b);
        BigInt g = BigInt::gcd(a, b);
        assert((a % g).is_zero() && (b % g).is_zero());
    }

    // 2. Zero-division Garner CRT self-test
    for (int t = 0; t < 500; ++t) {
        BigInt x = BigInt::from_u64(next_u64() >> 8) * BigInt::from_u64(next_u64() >> 8)
                 + BigInt::from_u64(next_u64() >> 8) * eng.P01_big;
        // Keep x < P0*P1*P2
        BigInt P012 = eng.P01_big * BigInt::from_u64(eng.ctx[2].p);
        x = x % P012;
        uint64_t r0 = std::stoull((x % BigInt::from_u64(eng.ctx[0].p)).to_string());
        uint64_t r1 = std::stoull((x % BigInt::from_u64(eng.ctx[1].p)).to_string());
        uint64_t r2 = std::stoull((x % BigInt::from_u64(eng.ctx[2].p)).to_string());
        assert(eng.crt_to_bigint(r0, r1, r2, 3) == x);
    }

    // 3. Example 1 from paper: (3,2)/(1) -> N(t) = 1 + 3t + t^2
    {
        auto syt = syt_ndes_poly({3, 2}, {1, 0});
        assert(syt.size() == 3 && syt[0] == 1 && syt[1] == 3 && syt[2] == 1);
        Poly p2 = poly_2row_nat(2, 2, 1);
        assert(p2.size() == 3 && p2[0] == BigInt(1) && p2[1] == BigInt(3) && p2[2] == BigInt(1));
    }

    // 4. Disjoint union with box cross-check against direct SYT enumeration:
    //    (3,2)/(1) + box = (4,3,2)/(3,1,0)
    {
        auto syt = syt_ndes_poly({4, 3, 2}, {3, 1, 0});
        Poly f = poly_2row_nat(2, 2, 1);
        Poly g = add_isolated_box(f, 4);
        assert(syt.size() == g.size());
        for (size_t k = 0; k < syt.size(); ++k) assert(g[k] == BigInt::from_u64(syt[k]));
    }

    // 5. Cross-check ALL connected 2-row (n <= 10) and 3-row (n <= 10) shapes vs direct SYT enumeration
    int checked_2 = 0, checked_3 = 0;
    for (int n = 2; n <= 10; ++n) {
        for (int r1 = 1; r1 <= n / 2; ++r1) {
            int r2 = n - r1;
            for (int b = 1; b <= r1; ++b) {
                std::vector<int> lam = {r2 - b + r1, r2};
                std::vector<int> mu = {r2 - b, 0};
                auto syt = syt_ndes_poly(lam, mu);
                Poly p2 = poly_2row_nat(r1, r2, b);
                assert(syt.size() == p2.size());
                for (size_t k = 0; k < syt.size(); ++k) assert(p2[k] == BigInt::from_u64(syt[k]));
                ++checked_2;
            }
        }
    }
    for (int n = 3; n <= 10; ++n) {
        for (int r1 = 1; r1 <= n - 2; ++r1) {
            for (int r2 = 1; r2 <= n - r1 - 1; ++r2) {
                int r3 = n - r1 - r2;
                if (r1 > r3) continue;
                int mb1 = std::min(r1, r2), mb2 = std::min(r2, r3);
                for (int b1 = 1; b1 <= mb1; ++b1) {
                    int b2s = (r1 == r3) ? b1 : 1;
                    for (int b2 = b2s; b2 <= mb2; ++b2) {
                        int mu2 = r3 - b2;
                        int mu1 = mu2 + r2 - b1;
                        std::vector<int> lam = {mu1 + r1, mu2 + r2, r3};
                        std::vector<int> mu = {mu1, mu2, 0};
                        auto syt = syt_ndes_poly(lam, mu);
                        Poly p3 = eng.compute_3row_bigint(n, r1, r2, r3, b1, b2);
                        assert(syt.size() == p3.size());
                        for (size_t k = 0; k < syt.size(); ++k) assert(p3[k] == BigInt::from_u64(syt[k]));
                        ++checked_3;
                    }
                }
            }
        }
    }
    std::cerr << "[self-test] OK: BigInt/CRT/SYT oracle matched all "
              << checked_2 << " 2-row and " << checked_3 << " 3-row shapes (n<=10)\n";
}

int main() {
    auto t_start = std::chrono::steady_clock::now();

    init_binom_big(120);
    ThreePrimeEngine eng;
    eng.init();
    run_self_tests(eng);

    // ------------------------------------------------------------------------
    // PART A: All connected 2-row shapes, 2 <= n <= 90 (mod translation & half-turn)
    // ------------------------------------------------------------------------
    int count_2row = 0, count_2row_89 = 0, count_2row_90 = 0;
    int fail_2row = 0;
    int fail_2row_r1 = -1, fail_2row_r2 = -1, fail_2row_b = -1;
    ExactRootResult res_89;
    bool turan_89_neg = false;
    bool ray1_below_rr = false, ray2_below_rr = false;
    int fallback_2row = 0;

    for (int n = 2; n <= 90; ++n) {
        for (int r1 = 1; r1 <= n / 2; ++r1) {
            int r2 = n - r1;
            for (int b = 1; b <= r1; ++b) {
                ++count_2row;
                if (n == 89) ++count_2row_89;
                if (n == 90) ++count_2row_90;

                Poly P = poly_2row_nat(r1, r2, b);
                int d = (int)P.size() - 1;
                long double c[64], e[64];
                for (int k = 0; k <= d; ++k) {
                    c[k] = P[k].to_ld();
                    e[k] = 16.0L * (long double)LDBL_EPSILON * c[k];
                }
                bool rr = certify_interval_ld(c, e, d);
                if (!rr) {
                    ++fallback_2row;
                    ExactRootResult er = certify_exact_bigint(P);
                    rr = er.is_real_rooted;
                    if (!rr) {
                        ++fail_2row;
                        fail_2row_r1 = r1;
                        fail_2row_r2 = r2;
                        fail_2row_b = b;
                        res_89 = er;
                        turan_89_neg = turan_at_int(P, -36).neg;
                    }
                }
                // Check sharp thresholds just below the two infinite rays:
                // (50,43)/(6) has r1=43, r2=44, b=37 (n=87)
                // (52,44)/(6) has r1=44, r2=46, b=38 (n=90)
                if (r1 == 43 && r2 == 44 && b == 37) ray1_below_rr = rr;
                if (r1 == 44 && r2 == 46 && b == 38) ray2_below_rr = rr;
            }
        }
    }
    bool two_row_ok = (count_2row == 31395 && count_2row_89 == 990 && count_2row_90 == 1035 &&
                       fail_2row == 1 && fail_2row_r1 == 44 && fail_2row_r2 == 45 && fail_2row_b == 38 &&
                       res_89.degree == 44 && res_89.distinct_real_roots == 42 && res_89.squarefree &&
                       turan_89_neg && ray1_below_rr && ray2_below_rr);
    std::cerr << "[2-row n<=90] reps=" << count_2row << " (n89=" << count_2row_89
              << ", n90=" << count_2row_90 << "), fails=" << fail_2row
              << ", 89_roots=" << res_89.distinct_real_roots << "/" << res_89.degree
              << ", turan(-36)<0=" << turan_89_neg << ", fallbacks=" << fallback_2row << "\n";

    // ------------------------------------------------------------------------
    // PART B: Disconnected n = 90 shape (51,44)/(6) + isolated box
    // ------------------------------------------------------------------------
    Poly P89 = poly_2row_nat(44, 45, 38);
    Poly P90_disc = add_isolated_box(P89, 89);
    ExactRootResult res_disc90 = sturm_exact(P90_disc);
    bool disc90_ok = (res_disc90.is_real_rooted && res_disc90.squarefree &&
                      res_disc90.degree == 45 && res_disc90.distinct_real_roots == 45);
    std::cerr << "[disc n=90] (51,44)/(6)+box: deg=" << res_disc90.degree
              << ", distinct_real=" << res_disc90.distinct_real_roots
              << ", sqf=" << res_disc90.squarefree << "\n";

    // ------------------------------------------------------------------------
    // PART C: Two infinite 2-row rays (all odd n >= 89, all even n >= 92)
    // ------------------------------------------------------------------------
    RayCertResult ray1 = certify_infinite_ray(1, 44, 54, 382002LL, true);
    RayCertResult ray2 = certify_infinite_ray(2, 45, 65, 1804LL, true);
    std::cerr << "[ray d=1 m>=44] certified=" << ray1.certified << " shift=" << ray1.shift_used
              << " eta_ok=" << ray1.eta_matched << "\n";
    std::cerr << "[ray d=2 m>=45] certified=" << ray2.certified << " shift=" << ray2.shift_used
              << " eta_ok=" << ray2.eta_matched << "\n";

    // ------------------------------------------------------------------------
    // PART D: Negative Controls (corrupted 3-row poly + shifted ray thresholds)
    // ------------------------------------------------------------------------
    // Control 1: Corrupted 3-row polynomial
    Poly P_ctrl_orig = eng.compute_3row_bigint(22, 6, 8, 8, 4, 4);
    int d_ctrl = (int)P_ctrl_orig.size() - 1;
    long double c_ctrl[64], e_ctrl[64];
    for (int k = 0; k <= d_ctrl; ++k) {
        c_ctrl[k] = P_ctrl_orig[k].to_ld();
        e_ctrl[k] = 16.0L * (long double)LDBL_EPSILON * c_ctrl[k];
    }
    bool ctrl_orig_rr = certify_interval_ld(c_ctrl, e_ctrl, d_ctrl) || certify_exact_bigint(P_ctrl_orig).is_real_rooted;
    assert(ctrl_orig_rr);

    Poly P_ctrl_bad = P_ctrl_orig;
    P_ctrl_bad[d_ctrl / 2] = P_ctrl_bad[d_ctrl / 2] / BigInt(2); // deliberate corruption breaking real-rootedness
    for (int k = 0; k <= d_ctrl; ++k) {
        c_ctrl[k] = P_ctrl_bad[k].to_ld();
        e_ctrl[k] = 16.0L * (long double)LDBL_EPSILON * c_ctrl[k];
    }
    bool ctrl_bad_rr = certify_interval_ld(c_ctrl, e_ctrl, d_ctrl);
    if (!ctrl_bad_rr) ctrl_bad_rr = certify_exact_bigint(P_ctrl_bad).is_real_rooted;

    // Control 2: Shifted thresholds M=43 (d=1, n=87) and M=44 (d=2, n=90), both real-rooted
    RayCertResult ctrl_ray1 = certify_infinite_ray(1, 43, 54, 0, true);
    RayCertResult ctrl_ray2 = certify_infinite_ray(2, 44, 65, 0, true);
    bool controls_rejected = (!ctrl_bad_rr && !ctrl_ray1.certified && !ctrl_ray2.certified);
    std::cerr << "[controls] corrupted_poly_rejected=" << (!ctrl_bad_rr)
              << " shifted_d1_M43_rejected=" << (!ctrl_ray1.certified)
              << " shifted_d2_M44_rejected=" << (!ctrl_ray2.certified) << "\n";

    // ------------------------------------------------------------------------
    // PART E: Exhaustive connected 3-row sweep, 3 <= n <= 90 (8,437,608 reps)
    // ------------------------------------------------------------------------
    uint64_t count_3row = 0;
    uint64_t fallback_3row = 0;
    uint64_t sturm_3row = 0;
    uint64_t fail_3row = 0;
    std::string first_3row_fail;

    uint64_t M12[3][64];
    uint64_t w_mod[3][64];
    long double c_ld[64], e_ld[64];

    for (int n = 3; n <= 90; ++n) {
        int nprimes = (n <= 35) ? 1 : (n <= 70 ? 2 : 3);
        for (int r1 = 1; r1 <= n - 2; ++r1) {
            for (int r2 = 1; r2 <= n - r1 - 1; ++r2) {
                int r3 = n - r1 - r2;
                if (r1 > r3) continue; // canonical half-turn: r1 <= r3
                int max_b1 = std::min(r1, r2);
                int max_b2 = std::min(r2, r3);
                int dmax = n - std::max({r1, r2, r3});

                for (int b1 = 1; b1 <= max_b1; ++b1) {
                    // Precompute top-left 2x2 minor M12(m) once per (r1, r2, b1)
                    int c11 = r1, d11 = r1;
                    int c12 = r1 + r2 - b1, d12 = c12 + 1;
                    int c21 = b1, d21 = b1 - 1;
                    int c22 = r2, d22 = r2;
                    for (int pi = 0; pi < nprimes; ++pi) {
                        const MontCtx& mc = eng.ctx[pi];
                        const uint64_t* a11 = eng.C[pi][d11] + c11;
                        const uint64_t* a12 = eng.C[pi][d12] + c12;
                        const uint64_t* a21 = eng.C[pi][d21] + c21;
                        const uint64_t* a22 = eng.C[pi][d22] + c22;
                        for (int m = 0; m <= dmax; ++m) {
                            M12[pi][m] = mc.sub(mc.mul(a11[m], a22[m]), mc.mul(a12[m], a21[m]));
                        }
                    }

                    int b2_start = (r1 == r3) ? b1 : 1;
                    for (int b2 = b2_start; b2 <= max_b2; ++b2) {
                        ++count_3row;
                        eng.compute_3row_mod(n, r1, r2, r3, b1, b2, dmax, nprimes, M12, w_mod);

                        // Exact degree detection (w_k == 0 iff all residues are 0)
                        int deg = dmax;
                        while (deg > 0) {
                            bool z = (w_mod[0][deg] == 0);
                            if (z && nprimes >= 2) z = (w_mod[1][deg] == 0);
                            if (z && nprimes >= 3) z = (w_mod[2][deg] == 0);
                            if (!z) break;
                            --deg;
                        }
                        // Sanity: constant term of N_D(t) is always 1
                        assert(w_mod[0][0] == 1);

                        bool all_nz = true;
                        for (int k = 0; k <= deg; ++k) {
                            uint64_t r0 = w_mod[0][k];
                            uint64_t r1m = (nprimes >= 2) ? w_mod[1][k] : 0;
                            uint64_t r2m = (nprimes >= 3) ? w_mod[2][k] : 0;
                            if (r0 == 0 && r1m == 0 && r2m == 0) {
                                all_nz = false;
                                break;
                            }
                            eng.crt_to_ld(r0, r1m, r2m, nprimes, c_ld[k], e_ld[k]);
                        }

                        bool rr = all_nz && certify_interval_ld(c_ld, e_ld, deg);
                        if (!rr) {
                            ++fallback_3row;
                            Poly P(deg + 1);
                            for (int k = 0; k <= deg; ++k) {
                                P[k] = eng.crt_to_bigint(w_mod[0][k],
                                                         nprimes >= 2 ? w_mod[1][k] : 0,
                                                         nprimes >= 3 ? w_mod[2][k] : 0,
                                                         nprimes);
                            }
                            ExactRootResult er = certify_exact_bigint(P);
                            if (!er.certified_by_graeffe) ++sturm_3row;
                            if (!er.is_real_rooted) {
                                ++fail_3row;
                                if (first_3row_fail.empty()) {
                                    std::ostringstream oss;
                                    oss << "n=" << n << " (r1=" << r1 << ",r2=" << r2 << ",r3=" << r3
                                        << ",b1=" << b1 << ",b2=" << b2 << ")";
                                    first_3row_fail = oss.str();
                                }
                            }
                        }
                    }
                }
            }
        }
        if (n % 15 == 0) {
            auto now = std::chrono::steady_clock::now();
            double sec = std::chrono::duration<double>(now - t_start).count();
            std::cerr << "[3-row progress] n=" << n << " reps=" << count_3row
                      << " fallbacks=" << fallback_3row << " sturm=" << sturm_3row
                      << " fails=" << fail_3row << " elapsed=" << std::fixed
                      << std::setprecision(1) << sec << "s\n";
        }
    }

    auto t_end = std::chrono::steady_clock::now();
    double elapsed = std::chrono::duration<double>(t_end - t_start).count();
    bool three_row_ok = (count_3row == 8437608ULL && fail_3row == 0);
    bool all_holds = two_row_ok && three_row_ok && disc90_ok && ray1.certified && ray2.certified && controls_rejected;

    std::ostringstream num;
    num << "2row_reps=" << count_2row << " (fails=" << fail_2row << ", 89_roots="
        << res_89.distinct_real_roots << "/" << res_89.degree << "), "
        << "3row_reps=" << count_3row << " (fails=" << fail_3row
        << ", fallbacks=" << fallback_3row << ", sturm=" << sturm_3row << "), "
        << "disc90_roots=" << res_disc90.distinct_real_roots << "/" << res_disc90.degree << ", "
        << "ray_d1_shift=" << ray1.shift_used << " (eta_ok=" << ray1.eta_matched << "), "
        << "ray_d2_shift=" << ray2.shift_used << " (eta_ok=" << ray2.eta_matched << "), "
        << "elapsed_s=" << std::fixed << std::setprecision(1) << elapsed;
    if (!first_3row_fail.empty()) num << ", first_3row_fail=" << first_3row_fail;

    std::cout << "{\"result\": \"" << (all_holds ? "HOLDS" : "FAILS") << "\", "
              << "\"checked\": \"All connected 2-row (31395) and 3-row (8437608) skew shapes for n<=90 mod translation and half-turn; unique failure (51,44)/(6) at n=89 (42/44 real roots); disconnected (51,44)/(6)+box at n=90 (45/45 real roots); exact Newton-difference Turan certificates for infinite rays (m+7,m)/(6) m>=44 and (m+8,m)/(6) m>=45\", "
              << "\"not_checked\": \"Wagner 1992 theorem (disjoint union of real-rooted P-partition polynomials is real-rooted) is used for real-rooted disconnected <=3-row shapes\", "
              << "\"control\": \"" << (controls_rejected ? "REJECTED" : "ACCEPTED") << "\", "
              << "\"numbers\": \"" << num.str() << "\"}\n";
    return 0;
}
