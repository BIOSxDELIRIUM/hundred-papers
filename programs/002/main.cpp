// Independent zero-float C++20 verifier for the Chow-Robbins Coin Game main finite claim:
// 1. Independently certifies Proposition 30 (Hermite-Shepp degree-56/55 terminal envelope for m >= 95,001)
//    using 2^80-scaled exact integer interval arithmetic and Mean Value Form.
// 2. Independently computes rigorous zero-float enclosures of pi, Shepp's constant alpha, zeta(-1/2), and c1.
// 3. Runs a zero-float 2^96-scaled banded backward DP from N = 95,001 down to n = 0, settling all
//    131,840 states (1 <= n <= 512), checking V(0,0) and C(5,3) brackets, h*(1..32), and the exact
//    sets of Elton (5) and two-term Lai-Yao-AitSahlia (12) mismatches on 1 <= n <= 512.
// 4. Runs three negative controls (corrupted terminal envelope, shifted claim targets, corrupted DP).
//
// Compile: g++ -O2 -std=c++20 verify_chow_robbins.cpp -o verify_chow_robbins

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using u128 = unsigned __int128;
using i128 = __int128;

// ============================================================================
// Part 1: Exact 256-bit helper & 2^80 fixed-point interval arithmetic (zero-float)
// ============================================================================

struct u256 {
    u128 hi, lo;
    bool operator<=(const u256& o) const {
        return hi < o.hi || (hi == o.hi && lo <= o.lo);
    }
    bool operator<(const u256& o) const {
        return hi < o.hi || (hi == o.hi && lo < o.lo);
    }
    bool operator==(const u256& o) const {
        return hi == o.hi && lo == o.lo;
    }
};

static inline u256 mul128(u128 a, u128 b) {
    uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64);
    uint64_t b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
    u128 p00 = (u128)a0 * b0;
    u128 p01 = (u128)a0 * b1;
    u128 p10 = (u128)a1 * b0;
    u128 p11 = (u128)a1 * b1;

    uint64_t w0 = (uint64_t)p00;
    u128 mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    uint64_t w1 = (uint64_t)mid;
    u128 top = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    u128 lo = ((u128)w1 << 64) | w0;
    return {top, lo};
}

static inline int bitlen128(u128 x) {
    if (x == 0) return 0;
    uint64_t h = (uint64_t)(x >> 64);
    if (h) return 64 + (64 - __builtin_clzll(h));
    return 64 - __builtin_clzll((uint64_t)x);
}

static inline u128 uabs128(i128 x) {
    return x < 0 ? (u128)(-(x + 1)) + 1 : (u128)x;
}

static inline uint64_t isqrt64(uint64_t x) {
    if (x == 0) return 0;
    uint64_t r = 0;
    uint64_t bit = (uint64_t)1 << 62;
    while (bit > x) bit >>= 2;
    while (bit != 0) {
        if (x >= r + bit) {
            x -= r + bit;
            r = (r >> 1) + bit;
        } else {
            r >>= 1;
        }
        bit >>= 2;
    }
    return r;
}

static constexpr int FSHIFT = 80;
static constexpr u128 FONE = (u128)1 << FSHIFT;
static constexpr u128 FMASK = FONE - 1;

static inline i128 mul_shift80(i128 a, i128 b, bool round_up) {
    if (a == 0 || b == 0) return 0;
    bool neg = (a < 0) ^ (b < 0);
    u256 p = mul128(uabs128(a), uabs128(b));
    if (p.hi >= ((u128)1 << 78)) {
        std::cerr << "Fatal: overflow in mul_shift80\n";
        std::exit(2);
    }
    u128 q = (p.hi << (128 - FSHIFT)) | (p.lo >> FSHIFT);
    bool rem = (p.lo & FMASK) != 0;
    if (!neg) {
        return (i128)(q + (round_up && rem ? 1 : 0));
    } else {
        return -(i128)(q + (!round_up && rem ? 1 : 0));
    }
}

static inline i128 div_shift80(i128 a, i128 b, bool round_up) {
    if (b == 0) {
        std::cerr << "Fatal: div by zero in div_shift80\n";
        std::exit(2);
    }
    if (a == 0) return 0;
    bool neg = (a < 0) ^ (b < 0);
    u128 ua = uabs128(a);
    u128 ub = uabs128(b);
    u256 num = {ua >> (128 - FSHIFT), ua << FSHIFT};
    int nb = num.hi ? (128 + bitlen128(num.hi)) : bitlen128(num.lo);
    int db = bitlen128(ub);
    int qbits = nb - db + 1;
    if (qbits < 1) qbits = 1;
    u128 lo = 0;
    u128 hi = (qbits < 126) ? ((u128)1 << qbits) : ((u128)1 << 126);
    while (mul128(hi, ub) <= num) {
        if (hi >= ((u128)1 << 125)) {
            std::cerr << "Fatal: overflow in div_shift80\n";
            std::exit(2);
        }
        hi <<= 1;
    }
    while (lo + 1 < hi) {
        u128 mid = lo + ((hi - lo) >> 1);
        if (mul128(mid, ub) <= num) lo = mid;
        else hi = mid;
    }
    bool rem = !(mul128(lo, ub) == num);
    if (!neg) {
        return (i128)(lo + (round_up && rem ? 1 : 0));
    } else {
        return -(i128)(lo + (!round_up && rem ? 1 : 0));
    }
}

static inline i128 div_int_round(i128 a, uint64_t d, bool round_up) {
    if (d == 0) {
        std::cerr << "Fatal: div by zero in div_int_round\n";
        std::exit(2);
    }
    if (a == 0) return 0;
    bool neg = (a < 0);
    u128 ua = uabs128(a);
    u128 q = ua / d;
    bool rem = (ua % d) != 0;
    if (!neg) {
        return (i128)(q + (round_up && rem ? 1 : 0));
    } else {
        return -(i128)(q + (!round_up && rem ? 1 : 0));
    }
}

static inline i128 isqrt_shift80(i128 a, bool round_up) {
    if (a < 0) {
        std::cerr << "Fatal: sqrt of negative in isqrt_shift80\n";
        std::exit(2);
    }
    if (a == 0) return 0;
    u128 ua = (u128)a;
    u256 num = {ua >> (128 - FSHIFT), ua << FSHIFT};
    int nb = num.hi ? (128 + bitlen128(num.hi)) : bitlen128(num.lo);
    int rbits = (nb + 1) / 2 + 1;
    u128 lo = 0, hi = (u128)1 << rbits;
    while (mul128(hi, hi) <= num) hi <<= 1;
    while (lo + 1 < hi) {
        u128 mid = lo + ((hi - lo) >> 1);
        if (mul128(mid, mid) <= num) lo = mid;
        else hi = mid;
    }
    bool rem = !(mul128(lo, lo) == num);
    return (i128)(lo + (round_up && rem ? 1 : 0));
}

static inline int64_t ceil_ifix(i128 v) {
    if (v >= 0) {
        return (int64_t)((((u128)v) + FMASK) >> FSHIFT);
    } else {
        return -(int64_t)(uabs128(v) >> FSHIFT);
    }
}

static std::string u128_to_str(u128 x) {
    if (x == 0) return "0";
    std::string s;
    while (x > 0) {
        s.push_back(char('0' + (int)(x % 10)));
        x /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

static std::string format_fixed_u128(u128 val, int shift_bits, int dec_digits) {
    u128 mask = ((u128)1 << shift_bits) - 1;
    u128 ip = val >> shift_bits;
    u128 frac = val & mask;
    std::string s = u128_to_str(ip) + ".";
    for (int i = 0; i < dec_digits; ++i) {
        frac *= 10;
        uint64_t digit = (uint64_t)(frac >> shift_bits);
        frac &= mask;
        s.push_back(char('0' + digit));
    }
    return s;
}

static std::string format_ifix(i128 v, int dec_digits) {
    if (v < 0) return "-" + format_fixed_u128(uabs128(v), FSHIFT, dec_digits);
    return format_fixed_u128((u128)v, FSHIFT, dec_digits);
}

struct IV {
    i128 lo, hi;
    static IV point(i128 v) { return {v, v}; }
    static IV from_int(int64_t v) { return {(i128)v << FSHIFT, (i128)v << FSHIFT}; }
    static IV from_rat(int64_t p, int64_t q) {
        return {div_shift80((i128)p, (i128)q, false), div_shift80((i128)p, (i128)q, true)};
    }
};

static inline IV operator+(IV a, IV b) { return {a.lo + b.lo, a.hi + b.hi}; }
static inline IV operator-(IV a, IV b) { return {a.lo - b.hi, a.hi - b.lo}; }
static inline IV operator-(IV a) { return {-a.hi, -a.lo}; }

static inline IV operator*(IV a, IV b) {
    i128 c0 = mul_shift80(a.lo, b.lo, false), d0 = mul_shift80(a.lo, b.lo, true);
    i128 c1 = mul_shift80(a.lo, b.hi, false), d1 = mul_shift80(a.lo, b.hi, true);
    i128 c2 = mul_shift80(a.hi, b.lo, false), d2 = mul_shift80(a.hi, b.lo, true);
    i128 c3 = mul_shift80(a.hi, b.hi, false), d3 = mul_shift80(a.hi, b.hi, true);
    i128 lo = std::min(std::min(c0, c1), std::min(c2, c3));
    i128 hi = std::max(std::max(d0, d1), std::max(d2, d3));
    return {lo, hi};
}

static inline IV operator/(IV a, IV b) {
    if (b.lo <= 0) {
        std::cerr << "Fatal: IV division by interval containing <= 0\n";
        std::exit(2);
    }
    i128 c0 = div_shift80(a.lo, b.lo, false), d0 = div_shift80(a.lo, b.lo, true);
    i128 c1 = div_shift80(a.lo, b.hi, false), d1 = div_shift80(a.lo, b.hi, true);
    i128 c2 = div_shift80(a.hi, b.lo, false), d2 = div_shift80(a.hi, b.lo, true);
    i128 c3 = div_shift80(a.hi, b.hi, false), d3 = div_shift80(a.hi, b.hi, true);
    i128 lo = std::min(std::min(c0, c1), std::min(c2, c3));
    i128 hi = std::max(std::max(d0, d1), std::max(d2, d3));
    return {lo, hi};
}

static inline IV iv_mul_int(IV a, int64_t k) {
    if (k >= 0) return {a.lo * k, a.hi * k};
    return {a.hi * k, a.lo * k};
}

static inline IV iv_div_int(IV a, uint64_t d) {
    return {div_int_round(a.lo, d, false), div_int_round(a.hi, d, true)};
}

static inline IV iv_sq(IV a) {
    if (a.lo >= 0) return {mul_shift80(a.lo, a.lo, false), mul_shift80(a.hi, a.hi, true)};
    if (a.hi <= 0) return {mul_shift80(a.hi, a.hi, false), mul_shift80(a.lo, a.lo, true)};
    i128 m = std::max(-a.lo, a.hi);
    return {0, mul_shift80(m, m, true)};
}

static inline IV iv_sqrt(IV a) {
    return {isqrt_shift80(a.lo, false), isqrt_shift80(a.hi, true)};
}

static inline i128 iv_abs_hi(IV a) {
    return std::max(a.hi, -a.lo);
}

// ============================================================================
// Part 2: Hermite-Shepp polynomials E_K, O_K, derivatives & envelope audit
// ============================================================================

struct HSParams {
    int KE, KO;
    int64_t cE, c6, c0, cO; // divided by 10000
};

struct Jet5 {
    IV d0, d1, d2, d3, d4, d5;
};

static void eval_EO_table(IV z, int maxK, std::array<IV, 29>& E, std::array<IV, 29>& O) {
    IV z2 = iv_sq(z);
    IV termE = IV::from_int(1);
    E[0] = termE;
    IV termO = z;
    O[0] = termO;
    for (int j = 1; j <= maxK; ++j) {
        termE = iv_div_int(termE * z2, (uint64_t)(2 * j));
        E[j] = E[j - 1] + termE;
        termO = iv_div_int(termO * z2, (uint64_t)(2 * j + 1));
        O[j] = O[j - 1] + termO;
    }
}

static Jet5 eval_E_jet(int k, IV z, IV z2, IV z3, IV z4, IV z5, const std::array<IV, 29>& E) {
    Jet5 r;
    r.d0 = E[k];
    r.d1 = z * E[k - 1];
    r.d2 = E[k - 1] + z2 * E[k - 2];
    r.d3 = iv_mul_int(z * E[k - 2], 3) + z3 * E[k - 3];
    r.d4 = iv_mul_int(E[k - 2], 3) + iv_mul_int(z2 * E[k - 3], 6) + z4 * E[k - 4];
    r.d5 = iv_mul_int(z * E[k - 3], 15) + iv_mul_int(z3 * E[k - 4], 10) + z5 * E[k - 5];
    return r;
}

static Jet5 eval_O_jet(int k, IV z, IV z2, IV z3, IV z4, IV z5, const std::array<IV, 29>& O) {
    Jet5 r;
    r.d0 = O[k];
    r.d1 = IV::from_int(1) + z * O[k - 1];
    r.d2 = z + O[k - 1] + z2 * O[k - 2];
    r.d3 = IV::from_int(2) + z2 + iv_mul_int(z * O[k - 2], 3) + z3 * O[k - 3];
    r.d4 = iv_mul_int(z, 5) + z3 + iv_mul_int(O[k - 2], 3) + iv_mul_int(z2 * O[k - 3], 6) + z4 * O[k - 4];
    r.d5 = IV::from_int(8) + iv_mul_int(z2, 9) + z4 + iv_mul_int(z * O[k - 3], 15) + iv_mul_int(z3 * O[k - 4], 10) + z5 * O[k - 5];
    return r;
}

static Jet5 eval_hs_jet(const HSParams& p, IV z) {
    int maxK = std::max(p.KE, p.KO);
    std::array<IV, 29> E, O;
    eval_EO_table(z, maxK, E, O);
    IV z2 = iv_sq(z);
    IV z3 = z * z2;
    IV z4 = iv_sq(z2);
    IV z5 = z * z4;
    Jet5 eK = eval_E_jet(p.KE, z, z2, z3, z4, z5, E);
    Jet5 e6 = eval_E_jet(6, z, z2, z3, z4, z5, E);
    Jet5 oK = eval_O_jet(p.KO, z, z2, z3, z4, z5, O);
    Jet5 r;
    r.d0 = iv_div_int(iv_mul_int(eK.d0, p.cE) + iv_mul_int(e6.d0, p.c6) + IV::from_int(p.c0) + iv_mul_int(oK.d0, p.cO), 10000);
    r.d1 = iv_div_int(iv_mul_int(eK.d1, p.cE) + iv_mul_int(e6.d1, p.c6) + iv_mul_int(oK.d1, p.cO), 10000);
    r.d2 = iv_div_int(iv_mul_int(eK.d2, p.cE) + iv_mul_int(e6.d2, p.c6) + iv_mul_int(oK.d2, p.cO), 10000);
    r.d3 = iv_div_int(iv_mul_int(eK.d3, p.cE) + iv_mul_int(e6.d3, p.c6) + iv_mul_int(oK.d3, p.cO), 10000);
    r.d4 = iv_div_int(iv_mul_int(eK.d4, p.cE) + iv_mul_int(e6.d4, p.c6) + iv_mul_int(oK.d4, p.cO), 10000);
    r.d5 = iv_div_int(iv_mul_int(eK.d5, p.cE) + iv_mul_int(e6.d5, p.c6) + iv_mul_int(oK.d5, p.cO), 10000);
    return r;
}

static IV eval_hs_val(const HSParams& p, IV z) {
    int maxK = std::max(p.KE, p.KO);
    std::array<IV, 29> E, O;
    eval_EO_table(z, maxK, E, O);
    return iv_div_int(iv_mul_int(E[p.KE], p.cE) + iv_mul_int(E[6], p.c6) + IV::from_int(p.c0) + iv_mul_int(O[p.KO], p.cO), 10000);
}

static void eval_utail1(IV z, IV& val, IV& deriv) {
    IV rad = iv_sqrt(iv_sq(z) + IV::from_int(5));
    val = iv_div_int(iv_mul_int(rad + iv_div_int(iv_mul_int(z, 19), 20), 9), 25);
    deriv = iv_div_int(iv_mul_int(z / rad + IV::from_rat(19, 20), 9), 25);
}

static IV bound_Rpow_over_dfact(IV R, int pow_r, int dfact_n) {
    std::vector<uint64_t> dens;
    for (int d = (dfact_n % 2 == 0 ? 2 : 1); d <= dfact_n; d += 2) {
        dens.push_back((uint64_t)d);
    }
    IV v = IV::from_int(1);
    int extra = pow_r - (int)dens.size();
    int r_used = 0;
    for (int i = 0; i < extra && r_used < pow_r; ++i, ++r_used) {
        v = v * R;
    }
    for (size_t i = 0; i < dens.size(); ++i) {
        if (r_used < pow_r) {
            v = v * R;
            ++r_used;
        }
        v = iv_div_int(v, dens[i]);
    }
    while (r_used < pow_r) {
        v = v * R;
        ++r_used;
    }
    return v;
}

// Subinterval helper: [a_num/10000, b_num/10000] split into M subintervals
static inline IV make_subinterval(int64_t a_num, int64_t b_num, int64_t denom, int M, int i) {
    int64_t n0 = a_num * (M - i) + b_num * i;
    int64_t n1 = a_num * (M - i - 1) + b_num * (i + 1);
    int64_t d = denom * M;
    return {div_shift80((i128)n0, (i128)d, false), div_shift80((i128)n1, (i128)d, true)};
}

struct EnvelopeReport {
    bool all_ok = false;
    bool c1_gsub_neg = false;
    bool c2_gsub_drift = false;
    bool c3_gsup_drift = false;
    bool c4_gsub_lt_z = false;
    bool c5_z_lt_gsup = false;
    bool c6_utail_lt_gsup = false;
    bool c7_gsup_lt_utail = false;
    i128 sub_err_hi = 0;
    i128 sup_err_hi = 0;
};

static bool verify_hermite_envelope(const HSParams& gsub, const HSParams& gsup, int64_t N0, EnvelopeReport& rep) {
    rep = EnvelopeReport{};
    // Lemma (Fixed-pad): N0 >= 10000 and 10000^2 < 33^2 * (N0 + 1)
    if (N0 < 10000) return false;
    if ((u128)10000 * 10000 >= (u128)33 * 33 * (u128)(N0 + 1)) return false;

    auto mvf_split = [](IV I, IV& m, IV& dr) {
        i128 mv = (I.lo + I.hi) >> 1;
        i128 rv = std::max(mv - I.lo, I.hi - mv);
        m = IV::point(mv);
        dr = {-rv, rv};
    };

    // (i) g_sub(z) < 0 on [-3.2, -3.0]
    {
        bool ok = true;
        int M = 1000;
        for (int i = 0; i < M; ++i) {
            IV I = make_subinterval(-32000, -30000, 10000, M, i);
            IV m, dr;
            mvf_split(I, m, dr);
            Jet5 jm = eval_hs_jet(gsub, m);
            Jet5 jI = eval_hs_jet(gsub, I);
            IV enc = jm.d0 + jI.d1 * dr;
            if (enc.hi >= 0) { ok = false; break; }
        }
        rep.c1_gsub_neg = ok;
    }

    // (ii) g_sub Taylor-Lagrange drift on [-3.1, 0.85] (4th deriv on 33/10000-padded domain)
    {
        i128 Mtime = 0, Mshift = 0, M4 = 0;
        int M = 12000;
        for (int i = 0; i < M; ++i) {
            IV I = make_subinterval(-31000, 8500, 10000, M, i);
            IV m, dr;
            mvf_split(I, m, dr);
            Jet5 jm = eval_hs_jet(gsub, m);
            Jet5 jI = eval_hs_jet(gsub, I);
            IV m2 = iv_sq(m), I2 = iv_sq(I);
            IV f_time_m = iv_mul_int(jm.d0, 3) + iv_mul_int(m * jm.d1, 5) + m2 * jm.d2;
            IV f_time_dI = iv_mul_int(jI.d1, 8) + iv_mul_int(I * jI.d2, 7) + I2 * jI.d3;
            IV enc_time = f_time_m + f_time_dI * dr;
            Mtime = std::max(Mtime, iv_abs_hi(enc_time));

            IV f_shift_m = iv_mul_int(jm.d2, 3) + m * jm.d3;
            IV f_shift_dI = iv_mul_int(jI.d3, 4) + I * jI.d4;
            IV enc_shift = f_shift_m + f_shift_dI * dr;
            Mshift = std::max(Mshift, iv_abs_hi(enc_shift));
        }
        for (int i = 0; i < M; ++i) {
            IV I = make_subinterval(-31033, 8533, 10000, M, i);
            IV m, dr;
            mvf_split(I, m, dr);
            Jet5 jm = eval_hs_jet(gsub, m);
            Jet5 jI = eval_hs_jet(gsub, I);
            IV enc4 = jm.d4 + jI.d5 * dr;
            M4 = std::max(M4, iv_abs_hi(enc4));
        }
        i128 num_hi = M4 + 3 * Mtime + 6 * Mshift;
        rep.sub_err_hi = div_int_round(num_hi, (uint64_t)(12 * N0), true);

        // Certify L(g_sub)(z) >= -c0/10000 on [-3.1, 0.85] via z^12 factoring
        IV R = IV::from_rat(31, 10);
        IV c12 = IV::from_rat(-gsub.c6 * 13, 10000LL * 46080LL);
        int64_t abs_cE = gsub.cE < 0 ? -gsub.cE : gsub.cE;
        int64_t abs_cO = gsub.cO < 0 ? -gsub.cO : gsub.cO;
        IV rem12 = IV::from_rat(abs_cE * (2 * gsub.KE + 1), 10000) * bound_Rpow_over_dfact(R, 2 * gsub.KE - 12, 2 * gsub.KE)
                 + IV::from_rat(abs_cO * (2 * gsub.KO + 2), 10000) * bound_Rpow_over_dfact(R, 2 * gsub.KO - 11, 2 * gsub.KO + 1);
        IV minL = IV::from_rat(-gsub.c0, 10000);
        rep.c2_gsub_drift = (c12.lo >= rem12.hi) && (minL.lo >= rep.sub_err_hi);
    }

    // (iii) g_sup Taylor-Lagrange drift on [-3.3, 1.5] (4th deriv on 33/10000-padded domain)
    {
        i128 Mtime = 0, Mshift = 0, M4 = 0;
        int M = 16000;
        for (int i = 0; i < M; ++i) {
            IV I = make_subinterval(-33000, 15000, 10000, M, i);
            IV m, dr;
            mvf_split(I, m, dr);
            Jet5 jm = eval_hs_jet(gsup, m);
            Jet5 jI = eval_hs_jet(gsup, I);
            IV m2 = iv_sq(m), I2 = iv_sq(I);
            IV f_time_m = iv_mul_int(jm.d0, 3) + iv_mul_int(m * jm.d1, 5) + m2 * jm.d2;
            IV f_time_dI = iv_mul_int(jI.d1, 8) + iv_mul_int(I * jI.d2, 7) + I2 * jI.d3;
            IV enc_time = f_time_m + f_time_dI * dr;
            Mtime = std::max(Mtime, iv_abs_hi(enc_time));

            IV f_shift_m = iv_mul_int(jm.d2, 3) + m * jm.d3;
            IV f_shift_dI = iv_mul_int(jI.d3, 4) + I * jI.d4;
            IV enc_shift = f_shift_m + f_shift_dI * dr;
            Mshift = std::max(Mshift, iv_abs_hi(enc_shift));
        }
        for (int i = 0; i < M; ++i) {
            IV I = make_subinterval(-33033, 15033, 10000, M, i);
            IV m, dr;
            mvf_split(I, m, dr);
            Jet5 jm = eval_hs_jet(gsup, m);
            Jet5 jI = eval_hs_jet(gsup, I);
            IV enc4 = jm.d4 + jI.d5 * dr;
            M4 = std::max(M4, iv_abs_hi(enc4));
        }
        i128 num_hi = M4 + 3 * Mtime + 6 * Mshift;
        rep.sup_err_hi = div_int_round(num_hi, (uint64_t)(12 * N0), true);

        // Certify -L(g_sup)(z) >= c0/10000 on [-3.3, 1.5] via z^12 factoring
        IV R = IV::from_rat(33, 10);
        IV c12 = IV::from_rat(gsup.c6 * 13, 10000LL * 46080LL);
        int64_t abs_cE = gsup.cE < 0 ? -gsup.cE : gsup.cE;
        int64_t abs_cO = gsup.cO < 0 ? -gsup.cO : gsup.cO;
        IV rem12 = IV::from_rat(abs_cE * (2 * gsup.KE + 1), 10000) * bound_Rpow_over_dfact(R, 2 * gsup.KE - 12, 2 * gsup.KE)
                 + IV::from_rat(abs_cO * (2 * gsup.KO + 2), 10000) * bound_Rpow_over_dfact(R, 2 * gsup.KO - 11, 2 * gsup.KO + 1);
        IV minNegL = IV::from_rat(gsup.c0, 10000);
        rep.c3_gsup_drift = (c12.lo >= rem12.hi) && (minNegL.lo >= rep.sup_err_hi);
    }

    // (iv) g_sub(z) < z on [0.84, 0.85]
    {
        bool ok = true;
        int M = 500;
        for (int i = 0; i < M; ++i) {
            IV I = make_subinterval(8400, 8500, 10000, M, i);
            IV m, dr;
            mvf_split(I, m, dr);
            Jet5 jm = eval_hs_jet(gsub, m);
            Jet5 jI = eval_hs_jet(gsub, I);
            IV enc = (jm.d0 - m) + (jI.d1 - IV::from_int(1)) * dr;
            if (enc.hi >= 0) { ok = false; break; }
        }
        rep.c4_gsub_lt_z = ok;
    }

    // (v) z < g_sup(z) on [-3.3, 1.5]
    {
        bool ok = true;
        int M = 4000;
        for (int i = 0; i < M; ++i) {
            IV I = make_subinterval(-33000, 15000, 10000, M, i);
            IV m, dr;
            mvf_split(I, m, dr);
            Jet5 jm = eval_hs_jet(gsup, m);
            Jet5 jI = eval_hs_jet(gsup, I);
            IV enc = (jm.d0 - m) + (jI.d1 - IV::from_int(1)) * dr;
            if (enc.lo <= 0) { ok = false; break; }
        }
        rep.c5_z_lt_gsup = ok;
    }

    // (vi) u_tail,1(z) < g_sup(z) on [-3.3, -3.1]
    {
        bool ok = true;
        int M = 2000;
        for (int i = 0; i < M; ++i) {
            IV I = make_subinterval(-33000, -31000, 10000, M, i);
            IV m, dr;
            mvf_split(I, m, dr);
            Jet5 jm = eval_hs_jet(gsup, m);
            Jet5 jI = eval_hs_jet(gsup, I);
            IV um, udm, uI, udI;
            eval_utail1(m, um, udm);
            eval_utail1(I, uI, udI);
            IV enc = (jm.d0 - um) + (jI.d1 - udI) * dr;
            if (enc.lo <= 0) { ok = false; break; }
        }
        rep.c6_utail_lt_gsup = ok;
    }

    // (vii) g_sup(z) < u_tail,1(z) on [-2.1, 0.1] (covers [-2, 0] for Theorem 27)
    {
        bool ok = true;
        int M = 2000;
        for (int i = 0; i < M; ++i) {
            IV I = make_subinterval(-21000, 1000, 10000, M, i);
            IV m, dr;
            mvf_split(I, m, dr);
            Jet5 jm = eval_hs_jet(gsup, m);
            Jet5 jI = eval_hs_jet(gsup, I);
            IV um, udm, uI, udI;
            eval_utail1(m, um, udm);
            eval_utail1(I, uI, udI);
            IV enc = (um - jm.d0) + (udI - jI.d1) * dr;
            if (enc.lo <= 0) { ok = false; break; }
        }
        rep.c7_gsup_lt_utail = ok;
    }

    rep.all_ok = rep.c1_gsub_neg && rep.c2_gsub_drift && rep.c3_gsup_drift
              && rep.c4_gsub_lt_z && rep.c5_z_lt_gsup && rep.c6_utail_lt_gsup && rep.c7_gsup_lt_utail;
    return rep.all_ok;
}

// ============================================================================
// Part 3: Rigorous zero-float enclosures of pi, alpha, zeta(-1/2), and c1
// ============================================================================

static IV atan_inv(uint64_t q, int terms) {
    IV sum = IV::from_int(0);
    IV p = IV::from_rat(1, (int64_t)q);
    IV inv_q2 = IV::from_rat(1, (int64_t)(q * q));
    for (int k = 0; k < terms; ++k) {
        IV term = iv_div_int(p, (uint64_t)(2 * k + 1));
        if (k % 2 == 0) sum = sum + term;
        else sum = sum - term;
        p = p * inv_q2;
    }
    IV rem = iv_div_int(p, (uint64_t)(2 * terms + 1));
    if (terms % 2 == 0) return {sum.lo, sum.hi + rem.hi};
    else return {sum.lo - rem.hi, sum.hi};
}

static IV compute_pi() {
    // Machin's formula: pi/4 = 4*atan(1/5) - atan(1/239)
    return iv_mul_int(iv_mul_int(atan_inv(5, 22), 4) - atan_inv(239, 10), 4);
}

static IV eval_shepp_S(IV x, IV sqrt_pi_over_2) {
    // S(x) = (1 - x^2)*(sqrt(pi/2)*E(x) + O(x)) - x for x in [0, 1]
    // Truncating at K=28 leaves tail <= 2/58!! < 2^-80 on [0,1].
    std::array<IV, 29> E, O;
    eval_EO_table(x, 28, E, O);
    IV Ex = {E[28].lo, E[28].hi + 1};
    IV Ox = {O[28].lo, O[28].hi + 1};
    IV one_minus_x2 = IV::from_int(1) - iv_sq(x);
    return one_minus_x2 * (sqrt_pi_over_2 * Ex + Ox) - x;
}

static IV compute_alpha(IV pi_iv) {
    IV sqrt_pi_over_2 = iv_sqrt(iv_div_int(pi_iv, 2));
    i128 lo = IV::from_rat(8, 10).lo;
    i128 hi = IV::from_rat(9, 10).hi;
    // S is strictly decreasing on [0, inf); verify opposite signs at endpoints
    IV slo = eval_shepp_S(IV::point(lo), sqrt_pi_over_2);
    IV shi = eval_shepp_S(IV::point(hi), sqrt_pi_over_2);
    assert(slo.lo > 0 && shi.hi < 0);
    for (int it = 0; it < 75; ++it) {
        i128 mid = (lo + hi) >> 1;
        if (mid == lo || mid == hi) break;
        IV sm = eval_shepp_S(IV::point(mid), sqrt_pi_over_2);
        if (sm.lo > 0) lo = mid;
        else if (sm.hi < 0) hi = mid;
        else break;
    }
    return {lo, hi};
}

static IV compute_zeta_mhalf(IV pi_iv) {
    // Functional equation: zeta(-1/2) = -1/(4*pi) * sum_{k=1}^inf k^(-3/2)
    // Convexity tail bounds for sum_{k=M+1}^inf k^(-3/2):
    //   2/sqrt(M+1) + 1/(2*(M+1)*sqrt(M+1)) <= tail <= 2/sqrt(M + 1/2)
    const uint64_t M = 200000;
    IV s = IV::from_int(0);
    IV one = IV::from_int(1);
    for (uint64_t k = 1; k <= M; ++k) {
        IV sk = iv_sqrt(IV::from_int((int64_t)k));
        s = s + iv_div_int(one / sk, k);
    }
    IV sM1 = iv_sqrt(IV::from_int((int64_t)(M + 1)));
    IV tail_lo = IV::from_int(2) / sM1 + iv_div_int(one / sM1, 2 * (M + 1));
    IV tail_hi = IV::from_int(2) / iv_sqrt(IV::from_rat((int64_t)(2 * M + 1), 2));
    IV zeta32 = {s.lo + tail_lo.lo, s.hi + tail_hi.hi};
    return -(zeta32 / iv_mul_int(pi_iv, 4));
}

// ============================================================================
// Part 4: Zero-float 2^96-scaled banded backward DP (N -> 0) & atlas extraction
// ============================================================================

static constexpr int DPSHIFT = 96;
static constexpr u128 DPONE = (u128)1 << DPSHIFT;
static constexpr u128 DPHALF = (u128)1 << (DPSHIFT - 1);

static inline bool dp_ge_rat(u128 val, uint64_t p, uint64_t q) {
    return mul128((u128)p, DPONE) <= mul128(val, (u128)q);
}
static inline bool dp_le_rat(u128 val, uint64_t p, uint64_t q) {
    return mul128(val, (u128)q) <= mul128((u128)p, DPONE);
}

struct AtlasResult {
    int horizon = 0;
    bool consistent = true;
    int total_states = 0;
    int settled_states = 0;
    int undecided_states = 0;
    bool threshold_monotone = true;
    u128 v00_lo = 0, v00_hi = 0;
    u128 c53_lo = 0, c53_hi = 0;
    std::array<int, 513> hstar{};
};

static inline void band_bounds(int n, int& h_lo, int& h_lim) {
    if (n <= 512) {
        h_lo = 0;
        h_lim = n;
        return;
    }
    int s_max = (int)isqrt64(2ULL * (uint64_t)n);
    h_lim = std::min(n, (n + s_max) / 2);
    // Generous left tail: z <= -8 (S <= -8*sqrt(n) - 2)
    int s_left = (int)isqrt64(64ULL * (uint64_t)n) + 2;
    h_lo = std::max(0, (n - s_left) / 2);
}

static AtlasResult run_backward_dp(int N, const HSParams& gsub, const HSParams& gsup) {
    AtlasResult res;
    res.horizon = N;

    int prev_lo = 0, prev_lim = 0;
    band_bounds(N, prev_lo, prev_lim);
    size_t prev_len = (size_t)(prev_lim - prev_lo + 1);
    std::vector<u128> prev_lo_arr(prev_len), prev_hi_arr(prev_len);

    // Initialize terminal row n = N using Z_N(g_sub, h) and W_N(g_sup, h)
    IV sqrtN = iv_sqrt(IV::from_int(N));
    IV z_m32 = IV::from_rat(-32, 10);
    IV z_m31 = IV::from_rat(-31, 10);
    IV z_084 = IV::from_rat(84, 100);
    i128 half80 = (i128)(FONE >> 1);

    for (int h = prev_lo; h <= prev_lim; ++h) {
        int64_t S = 2LL * h - N;
        u128 num = ((u128)h) << DPSHIFT;
        u128 pay_lo = num / (uint64_t)N;
        u128 pay_hi = pay_lo + ((num % (uint64_t)N) != 0 ? 1 : 0);

        IV z = IV::from_int(S) / sqrtN;
        IV ut1_val, ut1_der;
        eval_utail1(z, ut1_val, ut1_der);
        IV ut_N = ut1_val / sqrtN;

        // Upper terminal bound W_N(g_sup, h)
        u128 hi_dp = DPONE;
        if (S > 0 && S * S >= 2LL * N + 1) {
            hi_dp = pay_hi;
        } else {
            i128 w80_hi = 0;
            if (z.hi <= z_m32.lo) {
                w80_hi = half80 + div_int_round(ut_N.hi, 2, true);
            } else if (z.lo > z_m32.hi) {
                IV gs_N = eval_hs_val(gsup, z) / sqrtN;
                i128 m_hi = std::min(gs_N.hi, ut_N.hi);
                w80_hi = half80 + div_int_round(m_hi, 2, true);
            } else {
                w80_hi = half80 + div_int_round(ut_N.hi, 2, true);
            }
            if (w80_hi <= 0) hi_dp = 0;
            else if (w80_hi >= (i128)FONE) hi_dp = DPONE;
            else hi_dp = ((u128)w80_hi) << 16;
        }

        // Lower terminal bound Z_N(g_sub, h)
        u128 lo_dp = std::max(DPHALF, pay_lo);
        if (z.lo > z_m31.hi && z.hi < z_084.lo) {
            IV gb_N = eval_hs_val(gsub, z) / sqrtN;
            i128 z80_lo = half80 + div_int_round(gb_N.lo, 2, false);
            if (z80_lo > 0) {
                u128 cand = (z80_lo >= (i128)FONE) ? DPONE : (((u128)z80_lo) << 16);
                if (cand > lo_dp) lo_dp = cand;
            }
        }

        prev_lo_arr[(size_t)(h - prev_lo)] = lo_dp;
        prev_hi_arr[(size_t)(h - prev_lo)] = hi_dp;
    }

    // Monotone clamping on row N (Lemma 7: V*(h,N) non-decreasing in h)
    {
        u128 run_max = DPHALF;
        for (size_t i = 0; i < prev_len; ++i) {
            if (prev_lo_arr[i] > run_max) run_max = prev_lo_arr[i];
            prev_lo_arr[i] = run_max;
        }
        u128 run_min = DPONE;
        if (prev_lim < N) {
            u128 rnum = ((u128)(prev_lim + 1)) << DPSHIFT;
            run_min = rnum / (uint64_t)N + ((rnum % (uint64_t)N) != 0 ? 1 : 0);
        }
        for (size_t i = prev_len; i-- > 0;) {
            if (prev_hi_arr[i] < run_min) run_min = prev_hi_arr[i];
            prev_hi_arr[i] = run_min;
        }
        for (size_t i = 0; i < prev_len; ++i) {
            if (prev_lo_arr[i] > prev_hi_arr[i]) res.consistent = false;
        }
    }

    std::vector<u128> cur_lo_arr, cur_hi_arr;
    cur_lo_arr.reserve(prev_len + 4);
    cur_hi_arr.reserve(prev_len + 4);

    // Backward induction from n = N - 1 down to n = 1
    for (int n = N - 1; n >= 1; --n) {
        int cur_lo = 0, cur_lim = 0;
        band_bounds(n, cur_lo, cur_lim);
        size_t cur_len = (size_t)(cur_lim - cur_lo + 1);
        cur_lo_arr.resize(cur_len);
        cur_hi_arr.resize(cur_len);

        uint64_t np1 = (uint64_t)(n + 1);
        auto get_prev = [&](int j, u128& lo_v, u128& hi_v) {
            if (j < prev_lo) {
                lo_v = DPHALF;
                hi_v = prev_hi_arr[0];
            } else if (j <= prev_lim) {
                size_t idx = (size_t)(j - prev_lo);
                lo_v = prev_lo_arr[idx];
                hi_v = prev_hi_arr[idx];
            } else {
                // Guaranteed in quadratic stopping region of row n+1 (Theorem 15)
                int64_t s_chk = 2LL * j - (int64_t)np1;
                assert(s_chk > 0 && s_chk * s_chk >= 2LL * (int64_t)np1 + 1);
                u128 num = ((u128)j) << DPSHIFT;
                lo_v = num / np1;
                hi_v = lo_v + ((num % np1) != 0 ? 1 : 0);
            }
        };

        u128 step_q = DPONE / (uint64_t)n;
        uint64_t step_r = (uint64_t)(DPONE % (uint64_t)n);
        u128 start_num = ((u128)cur_lo) << DPSHIFT;
        u128 pay_lo = start_num / (uint64_t)n;
        uint64_t rem = (uint64_t)(start_num % (uint64_t)n);

        int first_stop = -1;
        bool seen_stop = false;

        for (int h = cur_lo; h <= cur_lim; ++h) {
            u128 pay_hi = pay_lo + (rem != 0 ? 1 : 0);
            u128 l0, h0, l1, h1;
            if (h >= prev_lo && h + 1 <= prev_lim) {
                size_t idx = (size_t)(h - prev_lo);
                l0 = prev_lo_arr[idx];
                l1 = prev_lo_arr[idx + 1];
                h0 = prev_hi_arr[idx];
                h1 = prev_hi_arr[idx + 1];
            } else {
                get_prev(h, l0, h0);
                get_prev(h + 1, l1, h1);
            }
            u128 c_lo = (l0 + l1) >> 1;
            u128 c_hi = (h0 + h1 + 1) >> 1;
            u128 v_lo = (pay_lo > c_lo) ? pay_lo : c_lo;
            u128 v_hi = (pay_hi > c_hi) ? pay_hi : c_hi;
            if (v_lo > v_hi) res.consistent = false;

            size_t ci = (size_t)(h - cur_lo);
            cur_lo_arr[ci] = v_lo;
            cur_hi_arr[ci] = v_hi;

            if (n <= 512) {
                res.total_states++;
                u128 h_scaled = ((u128)h) << DPSHIFT;
                bool is_stop = (c_hi * (uint64_t)n < h_scaled);
                bool is_toss = (c_lo * (uint64_t)n > h_scaled);
                if (is_stop && !is_toss) {
                    res.settled_states++;
                    if (!seen_stop) {
                        seen_stop = true;
                        first_stop = h;
                    }
                } else if (is_toss && !is_stop) {
                    res.settled_states++;
                    if (seen_stop) res.threshold_monotone = false;
                } else {
                    res.undecided_states++;
                }
                if (n == 8 && h == 5) {
                    res.c53_lo = c_lo;
                    res.c53_hi = c_hi;
                }
            }

            pay_lo += step_q;
            rem += step_r;
            if (rem >= (uint64_t)n) {
                rem -= (uint64_t)n;
                pay_lo += 1;
            }
        }

        if (n <= 512) {
            if (!seen_stop) res.threshold_monotone = false;
            res.hstar[n] = first_stop;
        }

        prev_lo = cur_lo;
        prev_lim = cur_lim;
        prev_lo_arr.swap(cur_lo_arr);
        prev_hi_arr.swap(cur_hi_arr);
    }

    // Lemma 4: V(0,0) = (1 + V(0,1)) / 2
    res.v00_lo = (DPONE + prev_lo_arr[0]) >> 1;
    res.v00_hi = (DPONE + prev_hi_arr[0] + 1) >> 1;
    if (res.v00_lo > res.v00_hi) res.consistent = false;
    return res;
}

// ============================================================================
// Part 5: Claim specification & verification against Elton / LYA / brackets
// ============================================================================

struct ClaimSpec {
    int expected_total_states;
    uint64_t v00_lo_num, v00_hi_num, v00_den;
    uint64_t c53_lo_num, c53_hi_num, c53_den;
    std::vector<int> elton_mismatches;
    std::vector<int> lya_mismatches;
    std::array<int, 32> hstar_32;
};

struct ClaimCheckReport {
    bool all_ok = false;
    bool states_ok = false;
    bool v00_inside = false;
    bool v00_disjoint = false;
    bool c53_inside = false;
    bool c53_disjoint = false;
    bool elton_unambig = true;
    bool elton_ok = false;
    bool lya_unambig = true;
    bool lya_ok = false;
    bool h32_ok = false;
    std::vector<int> found_elton;
    std::vector<int> found_lya;
};

static bool verify_atlas_claim(const AtlasResult& res, IV alpha_iv, IV c1_iv,
                               const ClaimSpec& spec, ClaimCheckReport& rep) {
    rep = ClaimCheckReport{};
    rep.states_ok = res.consistent
                 && (res.total_states == spec.expected_total_states)
                 && (res.settled_states == spec.expected_total_states)
                 && (res.undecided_states == 0)
                 && res.threshold_monotone;

    rep.v00_inside = dp_ge_rat(res.v00_lo, spec.v00_lo_num, spec.v00_den)
                  && dp_le_rat(res.v00_hi, spec.v00_hi_num, spec.v00_den);
    rep.v00_disjoint = !dp_ge_rat(res.v00_hi, spec.v00_lo_num, spec.v00_den)
                    || !dp_le_rat(res.v00_lo, spec.v00_hi_num, spec.v00_den);

    rep.c53_inside = dp_ge_rat(res.c53_lo, spec.c53_lo_num, spec.c53_den)
                  && dp_le_rat(res.c53_hi, spec.c53_hi_num, spec.c53_den);
    rep.c53_disjoint = !dp_ge_rat(res.c53_hi, spec.c53_lo_num, spec.c53_den)
                    || !dp_le_rat(res.c53_lo, spec.c53_hi_num, spec.c53_den);

    IV half = IV::from_rat(1, 2);
    for (int n = 1; n <= 512; ++n) {
        IV sqn = iv_sqrt(IV::from_int(n));
        IV qn = iv_sqrt(sqn);
        IV base = IV::from_int(n) + alpha_iv * sqn - half;
        IV h_lya = iv_div_int(base, 2);
        IV h_elton = iv_div_int(base + c1_iv / qn, 2);

        int64_t el_lo = ceil_ifix(h_elton.lo);
        int64_t el_hi = ceil_ifix(h_elton.hi);
        if (el_lo != el_hi) {
            rep.elton_unambig = false;
        } else if ((int)el_lo != res.hstar[n]) {
            rep.found_elton.push_back(n);
        }

        int64_t ly_lo = ceil_ifix(h_lya.lo);
        int64_t ly_hi = ceil_ifix(h_lya.hi);
        if (ly_lo != ly_hi) {
            rep.lya_unambig = false;
        } else if ((int)ly_lo != res.hstar[n]) {
            rep.found_lya.push_back(n);
        }
    }

    rep.elton_ok = rep.elton_unambig && (rep.found_elton == spec.elton_mismatches);
    rep.lya_ok = rep.lya_unambig && (rep.found_lya == spec.lya_mismatches);

    rep.h32_ok = true;
    for (int n = 1; n <= 32; ++n) {
        if (res.hstar[n] != spec.hstar_32[(size_t)(n - 1)]) rep.h32_ok = false;
    }

    rep.all_ok = rep.states_ok && rep.v00_inside && rep.c53_inside
              && rep.elton_ok && rep.lya_ok && rep.h32_ok;
    return rep.all_ok;
}

static std::string vec_to_str(const std::vector<int>& v) {
    std::ostringstream oss;
    oss << "[";
    for (size_t i = 0; i < v.size(); ++i) {
        if (i) oss << ",";
        oss << v[i];
    }
    oss << "]";
    return oss.str();
}

int main() {
    // Paper's degree-56/55 Hermite-Shepp polynomials (Proposition 30, K=28)
    const HSParams gsub_paper{27, 27, 3691, -15, -6, 2945};
    const HSParams gsup_paper{28, 27, 3692,  25,  8, 2946};
    const int N_PAPER = 95001;

    const ClaimSpec paper_spec{
        131840,
        7929531751ULL, 7929539718ULL, 10000000000ULL,
        623619365085ULL, 623619876147ULL, 1000000000000ULL,
        {8, 28, 220, 296, 384},
        {3, 17, 79, 102, 127, 156, 187, 257, 298, 339, 433, 484},
        {1, 2, 3, 3, 4, 4, 5, 5, 6, 7, 7, 8, 8, 9, 9, 10,
         11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 18, 18, 19}
    };

    // Step 1: Verify Hermite-Shepp terminal envelope (Proposition 30) for m >= 95,001
    EnvelopeReport env_rep;
    bool env_ok = verify_hermite_envelope(gsub_paper, gsup_paper, N_PAPER, env_rep);
    std::cout << "[Envelope N=95001] ok=" << (env_ok ? "true" : "false")
              << " c1..c7=" << env_rep.c1_gsub_neg << env_rep.c2_gsub_drift
              << env_rep.c3_gsup_drift << env_rep.c4_gsub_lt_z << env_rep.c5_z_lt_gsup
              << env_rep.c6_utail_lt_gsup << env_rep.c7_gsup_lt_utail
              << " sub_err<=" << format_ifix(env_rep.sub_err_hi, 9)
              << " sup_err<=" << format_ifix(env_rep.sup_err_hi, 9) << "\n";

    // Step 2: Independently certify pi, alpha, zeta(-1/2), c1
    IV pi_iv = compute_pi();
    IV alpha_iv = compute_alpha(pi_iv);
    IV zeta_iv = compute_zeta_mhalf(pi_iv);
    IV c1_iv = iv_mul_int(-zeta_iv, 2) * iv_sqrt(alpha_iv / pi_iv);

    std::cout << "[Constants] pi in [" << format_ifix(pi_iv.lo, 15) << ", " << format_ifix(pi_iv.hi, 15) << "]\n";
    std::cout << "[Constants] alpha in [" << format_ifix(alpha_iv.lo, 15) << ", " << format_ifix(alpha_iv.hi, 15) << "]\n";
    std::cout << "[Constants] zeta(-1/2) in [" << format_ifix(zeta_iv.lo, 15) << ", " << format_ifix(zeta_iv.hi, 15) << "]\n";
    std::cout << "[Constants] c1 in [" << format_ifix(c1_iv.lo, 15) << ", " << format_ifix(c1_iv.hi, 15) << "]\n";

    // Step 3: Run zero-float 2^96-scaled backward DP from N = 95,001 to n = 0
    AtlasResult atlas = run_backward_dp(N_PAPER, gsub_paper, gsup_paper);
    ClaimCheckReport check_rep;
    bool claim_ok = env_ok && verify_atlas_claim(atlas, alpha_iv, c1_iv, paper_spec, check_rep);

    std::cout << "[Atlas N=" << atlas.horizon << "] settled=" << atlas.settled_states
              << "/" << atlas.total_states << " undecided=" << atlas.undecided_states
              << " mono=" << atlas.threshold_monotone
              << " V(0,0) in [" << format_fixed_u128(atlas.v00_lo, DPSHIFT, 12)
              << ", " << format_fixed_u128(atlas.v00_hi, DPSHIFT, 12) << "]"
              << " C(5,3) in [" << format_fixed_u128(atlas.c53_lo, DPSHIFT, 13)
              << ", " << format_fixed_u128(atlas.c53_hi, DPSHIFT, 13) << "]\n";
    std::cout << "[Mismatches] elton(" << check_rep.found_elton.size() << ")=" << vec_to_str(check_rep.found_elton)
              << " lya(" << check_rep.found_lya.size() << ")=" << vec_to_str(check_rep.found_lya) << "\n";

    // Optional refinement at N = 150,000 if N = 95,001 straddled a claimed endpoint
    bool refined = false;
    if (env_ok && atlas.consistent && !claim_ok && !check_rep.v00_disjoint && !check_rep.c53_disjoint) {
        refined = true;
        AtlasResult atlas2 = run_backward_dp(150000, gsub_paper, gsup_paper);
        ClaimCheckReport check_rep2;
        bool claim_ok2 = verify_atlas_claim(atlas2, alpha_iv, c1_iv, paper_spec, check_rep2);
        std::cout << "[Refined N=150000] ok=" << (claim_ok2 ? "true" : "false")
                  << " V(0,0) in [" << format_fixed_u128(atlas2.v00_lo, DPSHIFT, 12)
                  << ", " << format_fixed_u128(atlas2.v00_hi, DPSHIFT, 12) << "]"
                  << " C(5,3) in [" << format_fixed_u128(atlas2.c53_lo, DPSHIFT, 13)
                  << ", " << format_fixed_u128(atlas2.c53_hi, DPSHIFT, 13) << "]\n";
        atlas = atlas2;
        check_rep = check_rep2;
        claim_ok = claim_ok2;
    }

    // Step 4: Negative controls (all must be REJECTED by the same checking procedures)
    // NC1: Corrupted terminal envelope (gsup constant term +8/10000 -> +2/10000, fails drift margin)
    HSParams gsup_bad_drift = gsup_paper;
    gsup_bad_drift.c0 = 2;
    EnvelopeReport nc1_rep;
    bool nc1_accepted = verify_hermite_envelope(gsub_paper, gsup_bad_drift, N_PAPER, nc1_rep);

    // NC2: Shifted V(0,0) bracket (+1e-5) and corrupted Elton mismatch list (dropping n=220)
    ClaimSpec shifted_spec = paper_spec;
    shifted_spec.v00_lo_num += 100000ULL;
    shifted_spec.v00_hi_num += 100000ULL;
    shifted_spec.elton_mismatches = {8, 28, 296, 384};
    ClaimCheckReport nc2_rep;
    bool nc2_accepted = verify_atlas_claim(atlas, alpha_iv, c1_iv, shifted_spec, nc2_rep);

    // NC3: Corrupted terminal upper polynomial passed to DP (gsup shifted down by -0.02 -> lo > hi)
    HSParams gsup_bad_dp = gsup_paper;
    gsup_bad_dp.c0 = -200;
    AtlasResult nc3_atlas = run_backward_dp(N_PAPER, gsub_paper, gsup_bad_dp);
    ClaimCheckReport nc3_rep;
    bool nc3_accepted = verify_atlas_claim(nc3_atlas, alpha_iv, c1_iv, paper_spec, nc3_rep);

    bool all_controls_rejected = (!nc1_accepted) && (!nc2_accepted) && (!nc3_accepted);
    std::cout << "[Negative Controls] nc1_corrupt_env=" << (nc1_accepted ? "ACCEPTED" : "REJECTED")
              << " nc2_shifted_claim=" << (nc2_accepted ? "ACCEPTED" : "REJECTED")
              << " nc3_corrupt_dp=" << (nc3_accepted ? "ACCEPTED" : "REJECTED") << "\n";

    std::string result_str = claim_ok ? "HOLDS" : "FAILS";
    std::string control_str = all_controls_rejected ? "REJECTED" : "ACCEPTED";

    std::ostringstream nums;
    nums << "N=" << atlas.horizon
         << (refined ? "(refined)" : "")
         << "; env_ok=" << (env_ok ? 1 : 0)
         << "; sub_err<=" << format_ifix(env_rep.sub_err_hi, 9)
         << "; sup_err<=" << format_ifix(env_rep.sup_err_hi, 9)
         << "; alpha=[" << format_ifix(alpha_iv.lo, 12) << "," << format_ifix(alpha_iv.hi, 12) << "]"
         << "; c1=[" << format_ifix(c1_iv.lo, 12) << "," << format_ifix(c1_iv.hi, 12) << "]"
         << "; settled=" << atlas.settled_states << "/" << atlas.total_states
         << "; V(0,0)=[" << format_fixed_u128(atlas.v00_lo, DPSHIFT, 10)
         << "," << format_fixed_u128(atlas.v00_hi, DPSHIFT, 10) << "]"
         << "; C(5,3)=[" << format_fixed_u128(atlas.c53_lo, DPSHIFT, 12)
         << "," << format_fixed_u128(atlas.c53_hi, DPSHIFT, 12) << "]"
         << "; elton_mismatches=" << vec_to_str(check_rep.found_elton)
         << "; lya_mismatches=" << vec_to_str(check_rep.found_lya)
         << "; h*(8)=" << atlas.hstar[8];

    std::cout << "{\"result\": \"" << result_str
              << "\", \"checked\": \"Prop 30 Hermite-Shepp terminal envelope (m>=95001), rigorous pi/alpha/zeta(-1/2)/c1 enclosures, zero-float 2^96 banded backward DP settling all 131840 states (1<=n<=512), V(0,0) and C(5,3) brackets, h*(1..32), 5 Elton and 12 LYA mismatches\""
              << ", \"not_checked\": \"Lean 4 kernel replay of formal proofs, asymptotic crossing-pigeonhole theorems, and 96-bit SWAR bit-packing implementation\""
              << ", \"control\": \"" << control_str
              << "\", \"numbers\": \"" << nums.str() << "\"}\n";
    return 0;
}
