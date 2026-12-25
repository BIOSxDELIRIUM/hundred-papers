// Independent C++20 verifier for Regime 2A (Proposition 8) and auxiliary exact claims of:
// "Thirty illuminating directions for centrally symmetric convex bodies in dimension four"
//
// Soundness under plain `g++ -O2 -std=c++20` (without -frounding-math):
//   We keep the FPU in standard FE_TONEAREST mode and apply 1-ULP bit-level outward
//   guards (up_guard / dn_guard via std::bit_cast<uint64_t>) to every single binary64
//   operation, which strictly encloses the exact real result of every IEEE 754 operation
//   without relying on fesetround or compiler rounding-math flags.
//   Polygon intersections use exact 64-bit / 128-bit integer arithmetic.
//   Linear programs (L0/L1) use simplex solely to propose nonnegative multipliers lambda;
//   the dual bound b^T lambda + h_{K_C}(c0 - A^T lambda) is verified independently by
//   outward-rounded interval arithmetic.

#include <algorithm>
#include <array>
#include <bit>
#include <cfenv>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

using i64 = int64_t;
using i128 = __int128;

static constexpr double INF = std::numeric_limits<double>::infinity();
static constexpr double DMAX = std::numeric_limits<double>::max();
static constexpr double DMIN = std::numeric_limits<double>::denorm_min();

// Exact binary64(0.12) = 1080863910568919 / 2^53 as specified in Section 3.
static constexpr double TAU = 1080863910568919.0 / 9007199254740992.0;

static constexpr double BIN_L[8] = {
    0.0, TAU, 3.0 / 16.0, 4.0 / 16.0, 5.0 / 16.0, 6.0 / 16.0, 7.0 / 16.0, 8.0 / 16.0
};
static constexpr double BIN_H[8] = {
    TAU, 3.0 / 16.0, 4.0 / 16.0, 5.0 / 16.0, 6.0 / 16.0, 7.0 / 16.0, 8.0 / 16.0, 1.0
};
static constexpr double BIN_W[8] = {
    0.0, 2.0 / 8.0, 3.0 / 8.0, 4.0 / 8.0, 5.0 / 8.0, 6.0 / 8.0, 7.0 / 8.0, 8.0 / 8.0
};

// -------------------- 1-ULP Outward-Rounded Primitives --------------------

inline double up_guard(double r) {
    if (std::isnan(r) || r == INF) return INF;
    if (r == -INF) return -DMAX;
    if (r == 0.0) return DMIN;
    uint64_t u = std::bit_cast<uint64_t>(r);
    if (r > 0.0) ++u; else --u;
    return std::bit_cast<double>(u);
}

inline double dn_guard(double r) {
    if (std::isnan(r) || r == -INF) return -INF;
    if (r == INF) return DMAX;
    if (r == 0.0) return -DMIN;
    uint64_t u = std::bit_cast<uint64_t>(r);
    if (r > 0.0) --u; else ++u;
    return std::bit_cast<double>(u);
}

inline double add_up(double a, double b) { return up_guard(a + b); }
inline double add_dn(double a, double b) { return dn_guard(a + b); }
inline double sub_up(double a, double b) { return up_guard(a - b); }
inline double sub_dn(double a, double b) { return dn_guard(a - b); }
inline double mul_up(double a, double b) { return up_guard(a * b); }
inline double mul_dn(double a, double b) { return dn_guard(a * b); }
inline double div_up(double a, double b) { return up_guard(a / b); }
inline double div_dn(double a, double b) { return dn_guard(a / b); }

struct Iv {
    double lo, hi;
};

inline Iv iv_add(Iv a, Iv b) { return {add_dn(a.lo, b.lo), add_up(a.hi, b.hi)}; }
inline Iv iv_sub(Iv a, Iv b) { return {sub_dn(a.lo, b.hi), sub_up(a.hi, b.lo)}; }
inline Iv iv_neg(Iv a) { return {-a.hi, -a.lo}; }

inline Iv iv_mul(Iv a, Iv b) {
    double d0 = mul_dn(a.lo, b.lo), d1 = mul_dn(a.lo, b.hi);
    double d2 = mul_dn(a.hi, b.lo), d3 = mul_dn(a.hi, b.hi);
    double u0 = mul_up(a.lo, b.lo), u1 = mul_up(a.lo, b.hi);
    double u2 = mul_up(a.hi, b.lo), u3 = mul_up(a.hi, b.hi);
    return {std::min({d0, d1, d2, d3}), std::max({u0, u1, u2, u3})};
}

inline Iv iv_div(Iv a, Iv b) {
    // Caller must ensure 0 not in [b.lo, b.hi].
    double d0 = div_dn(a.lo, b.lo), d1 = div_dn(a.lo, b.hi);
    double d2 = div_dn(a.hi, b.lo), d3 = div_dn(a.hi, b.hi);
    double u0 = div_up(a.lo, b.lo), u1 = div_up(a.lo, b.hi);
    double u2 = div_up(a.hi, b.lo), u3 = div_up(a.hi, b.hi);
    return {std::min({d0, d1, d2, d3}), std::max({u0, u1, u2, u3})};
}

inline Iv iv_abs(Iv a) {
    if (a.lo >= 0.0) return a;
    if (a.hi <= 0.0) return {-a.hi, -a.lo};
    return {0.0, std::max(-a.lo, a.hi)};
}

inline double w_stair(double t) {
    if (t >= 0.5) return 1.0;
    if (t >= 7.0 / 16.0) return 7.0 / 8.0;
    if (t >= 6.0 / 16.0) return 6.0 / 8.0;
    if (t >= 5.0 / 16.0) return 5.0 / 8.0;
    if (t >= 4.0 / 16.0) return 4.0 / 8.0;
    if (t >= 3.0 / 16.0) return 3.0 / 8.0;
    return 2.0 / 8.0;
}

// -------------------- Exact Checks of Remarks 4 and 5.2 --------------------

struct Rat {
    i64 num, den; // den > 0
    Rat(i64 n = 0, i64 d = 1) {
        if (d < 0) { n = -n; d = -d; }
        i64 g = std::gcd(n < 0 ? -n : n, d);
        num = n / g;
        den = d / g;
    }
    Rat operator+(Rat o) const { return Rat(num * o.den + o.num * den, den * o.den); }
    Rat operator-(Rat o) const { return Rat(num * o.den - o.num * den, den * o.den); }
    Rat operator*(Rat o) const { return Rat(num * o.num, den * o.den); }
    Rat operator/(Rat o) const { return Rat(num * o.den, den * o.num); }
    bool operator<(Rat o) const { return (i128)num * o.den < (i128)o.num * den; }
    bool operator<=(Rat o) const { return (i128)num * o.den <= (i128)o.num * den; }
    bool operator==(Rat o) const { return num == o.num && den == o.den; }
};

bool check_remark_5_2() {
    // Explicit radius remark in Section 5.2: M = 1/64, f = 1/61, P0 = 61/64, h0 = 23/64, qH = 2.
    Rat f(1, 61), P0(61, 64), h0(23, 64), H0 = Rat(1, 1) / P0 - h0;
    struct Row { Rat delta_hi, e, qX, expected; };
    Row rows[3] = {
        {Rat(1, 16), Rat(3, 16), Rat(4, 1), Rat(17602, 39589)},
        {Rat(1, 8),  Rat(5, 16), Rat(3, 1), Rat(26725, 64294)},
        {Rat(21, 100), Rat(3, 8), Rat(2, 1), Rat(9367, 28426)}
    };
    for (const auto& r : rows) {
        Rat l = (Rat(1, 1) - r.e) / Rat(2, 1);
        Rat Hf = Rat(1, 1) / P0 - (Rat(1, 1) - r.e) / Rat(3, 1);
        Rat t1 = (Rat(2, 1) * (Rat(1, 1) - h0)) / (Rat(1, 1) - Hf);
        Rat t2 = (H0 - h0) / l;
        Rat mx = (t1 < t2) ? t2 : t1;
        Rat ub = f * (Rat(4, 1) + r.qX * mx);
        Rat rhs = Rat(1, 1) / (Rat(2, 1) + r.delta_hi);
        if (!(ub == r.expected) || !(ub < rhs)) return false;
    }
    return true;
}

bool check_remark_4() {
    // Generators scaled by 4: e_i (4*e_i), (2,2,4,0), (-1,-1,4,0), (2,2,0,4), (2,2,0,-4)
    const int G[8][4] = {
        {4,0,0,0}, {0,4,0,0}, {0,0,4,0}, {0,0,0,4},
        {2,2,4,0}, {-1,-1,4,0}, {2,2,0,4}, {2,2,0,-4}
    };
    // Check all 2x2, 3x3, 4x4 minors have modulus <= 1 (scaled by 4^k).
    for (int r0 = 0; r0 < 8; ++r0)
        for (int r1 = r0 + 1; r1 < 8; ++r1)
            for (int c0 = 0; c0 < 4; ++c0)
                for (int c1 = c0 + 1; c1 < 4; ++c1) {
                    int det = G[r0][c0] * G[r1][c1] - G[r0][c1] * G[r1][c0];
                    if (std::abs(det) > 16) return false;
                }
    for (int r0 = 0; r0 < 8; ++r0)
        for (int r1 = r0 + 1; r1 < 8; ++r1)
            for (int r2 = r1 + 1; r2 < 8; ++r2)
                for (int omit = 0; omit < 4; ++omit) {
                    int c[3], p = 0;
                    for (int j = 0; j < 4; ++j) if (j != omit) c[p++] = j;
                    int det = G[r0][c[0]] * (G[r1][c[1]] * G[r2][c[2]] - G[r1][c[2]] * G[r2][c[1]])
                            - G[r0][c[1]] * (G[r1][c[0]] * G[r2][c[2]] - G[r1][c[2]] * G[r2][c[0]])
                            + G[r0][c[2]] * (G[r1][c[0]] * G[r2][c[1]] - G[r1][c[1]] * G[r2][c[0]]);
                    if (std::abs(det) > 64) return false;
                }
    for (int r0 = 0; r0 < 8; ++r0)
        for (int r1 = r0 + 1; r1 < 8; ++r1)
            for (int r2 = r1 + 1; r2 < 8; ++r2)
                for (int r3 = r2 + 1; r3 < 8; ++r3) {
                    int M[4][4];
                    int rr[4] = {r0, r1, r2, r3};
                    for (int a = 0; a < 4; ++a)
                        for (int b = 0; b < 4; ++b) M[a][b] = G[rr[a]][b];
                    int det = 0;
                    for (int col = 0; col < 4; ++col) {
                        int c[3], p = 0;
                        for (int j = 0; j < 4; ++j) if (j != col) c[p++] = j;
                        int m3 = M[1][c[0]] * (M[2][c[1]] * M[3][c[2]] - M[2][c[2]] * M[3][c[1]])
                               - M[1][c[1]] * (M[2][c[0]] * M[3][c[2]] - M[2][c[2]] * M[3][c[0]])
                               + M[1][c[2]] * (M[2][c[0]] * M[3][c[1]] - M[2][c[1]] * M[3][c[0]]);
                        det += ((col & 1) ? -1 : 1) * M[0][col] * m3;
                    }
                    if (std::abs(det) > 256) return false;
                }
    // Check that at f = (1, 1, 0, 0), ONLY d = (1, 1, 1, 0) has v . d > 0 for all active +-G.
    int covering_count = 0;
    bool unique_is_1110 = false;
    for (int z = 0; z < 4; ++z) {
        for (int mask = 0; mask < 8; ++mask) {
            int d[4] = {0, 0, 0, 0}, bit = 0;
            for (int j = 0; j < 4; ++j)
                if (j != z) d[j] = ((mask >> (bit++)) & 1) ? 1 : -1;
            bool ok = true;
            for (int g = 0; g < 8 && ok; ++g) {
                for (int sgn : {1, -1}) {
                    int fdot = sgn * (G[g][0] + G[g][1]);
                    if (fdot == 4) { // active at f=(1,1,0,0)
                        int ddot = sgn * (G[g][0] * d[0] + G[g][1] * d[1] + G[g][2] * d[2] + G[g][3] * d[3]);
                        if (ddot <= 0) ok = false;
                    }
                }
            }
            if (ok) {
                ++covering_count;
                if (d[0] == 1 && d[1] == 1 && d[2] == 1 && d[3] == 0) unique_is_1110 = true;
            }
        }
    }
    return covering_count == 1 && unique_is_1110;
}

// -------------------- 8D Box State & Contraction --------------------

struct Box {
    Iv u[4];
    Iv x[4];
};

struct BoxMeta {
    Iv a, b, c, r;        // sorted order statistics of x[0..2] and |x[3]|
    int k_cert;           // index in {0,1,2} certainly largest, or -1
    int i_cert, j_cert;   // certainly middle/smallest if strictly sorted, else -1
    double delta_hi;      // upper bound on Delta = L - 2
    double e_max[8];      // bin excess upper bounds
    double C_unif;        // uniform cap on ell(v)
    double C_unif_raw;    // cap from unsharpened interval sum of u (for independent LP check)
};

inline double median3(double p, double q, double s) {
    if (p > q) std::swap(p, q);
    if (q > s) std::swap(q, s);
    if (p > q) std::swap(p, q);
    return q;
}

// Returns false if the box is proved empty (no valid Regime 2A point).
bool tighten_box(Box& B, BoxMeta& M) {
    for (int pass = 0; pass < 3; ++pass) {
        // Basic domain clamps
        for (int m = 0; m < 4; ++m) {
            B.u[m].lo = std::max(B.u[m].lo, 0.0);
            B.u[m].hi = std::min(B.u[m].hi, 1.0);
            if (m < 3) {
                B.x[m].lo = std::max(B.x[m].lo, 0.0);
                B.x[m].hi = std::min(B.x[m].hi, 1.0);
            } else {
                B.x[3].lo = std::max(B.x[3].lo, -1.0);
                B.x[3].hi = std::min(B.x[3].hi, 1.0);
            }
        }
        B.u[2].lo = std::max(B.u[2].lo, TAU);

        // Order 1 >= u0 >= u1 >= u2 >= u3 >= 0
        for (int m = 2; m >= 0; --m) B.u[m].lo = std::max(B.u[m].lo, B.u[m + 1].lo);
        for (int m = 1; m <= 3; ++m) B.u[m].hi = std::min(B.u[m].hi, B.u[m - 1].hi);

        // Sum L = u0 + u1 + u2 in (2, 3]
        if (add_up(add_up(B.u[0].hi, B.u[1].hi), B.u[2].hi) <= 2.0) return false;
        B.u[0].lo = std::max(B.u[0].lo, sub_dn(2.0, add_up(B.u[1].hi, B.u[2].hi)));
        B.u[1].lo = std::max(B.u[1].lo, sub_dn(2.0, add_up(B.u[0].hi, B.u[2].hi)));
        B.u[2].lo = std::max(B.u[2].lo, sub_dn(2.0, add_up(B.u[0].hi, B.u[1].hi)));
        for (int m = 2; m >= 0; --m) B.u[m].lo = std::max(B.u[m].lo, B.u[m + 1].lo);
        for (int m = 0; m < 4; ++m) if (B.u[m].lo > B.u[m].hi) return false;

        // r = |x3| <= a <= b <= c, c + a - r >= 1
        Iv r = iv_abs(B.x[3]);
        for (int m = 0; m < 3; ++m) {
            B.x[m].lo = std::max(B.x[m].lo, r.lo);
            if (B.x[m].lo > B.x[m].hi) return false;
        }
        Iv a = {std::min({B.x[0].lo, B.x[1].lo, B.x[2].lo}),
                std::min({B.x[0].hi, B.x[1].hi, B.x[2].hi})};
        Iv b = {median3(B.x[0].lo, B.x[1].lo, B.x[2].lo),
                median3(B.x[0].hi, B.x[1].hi, B.x[2].hi)};
        Iv c = {std::max({B.x[0].lo, B.x[1].lo, B.x[2].lo}),
                std::max({B.x[0].hi, B.x[1].hi, B.x[2].hi})};

        if (sub_up(add_up(c.hi, a.hi), r.lo) < 1.0) return false;
        double r_cap = std::min(a.hi, sub_up(add_up(c.hi, a.hi), 1.0));
        if (r_cap < 0.0) return false;
        B.x[3].lo = std::max(B.x[3].lo, -r_cap);
        B.x[3].hi = std::min(B.x[3].hi, r_cap);
        if (B.x[3].lo > B.x[3].hi) return false;

        // If one coordinate is strictly largest, enforce c >= 1 - a + r
        r = iv_abs(B.x[3]);
        for (int k = 0; k < 3; ++k) {
            int i = (k + 1) % 3, j = (k + 2) % 3;
            if (B.x[k].lo >= B.x[i].hi && B.x[k].lo >= B.x[j].hi) {
                double a_hi_k = std::min(B.x[i].hi, B.x[j].hi);
                B.x[k].lo = std::max(B.x[k].lo, add_dn(sub_dn(1.0, a_hi_k), r.lo));
                if (B.x[k].lo > B.x[k].hi) return false;
            }
        }

        // Polarity u . x <= 1 with slack charging at a.lo (Section 6.1)
        Iv prod[4];
        for (int m = 0; m < 4; ++m) prod[m] = iv_mul(B.u[m], B.x[m]);
        double sum_u_lo = add_up(add_up(B.u[0].lo, B.u[1].lo), B.u[2].lo);
        double slack = sub_dn(2.0, sum_u_lo);
        double dot_lo = add_dn(add_dn(prod[0].lo, prod[1].lo), add_dn(prod[2].lo, prod[3].lo));
        if (slack > 0.0) dot_lo = add_dn(dot_lo, mul_dn(slack, a.lo));
        if (dot_lo > 1.0) return false;

        // Tighten x[0..2] and u[0..2] from u . x <= 1
        for (int m = 0; m < 3; ++m) {
            double other_lo = 0.0;
            for (int j = 0; j < 4; ++j) if (j != m) other_lo = add_dn(other_lo, prod[j].lo);
            double rem = sub_up(1.0, other_lo);
            if (rem < 0.0) return false;
            if (B.u[m].lo > 0.0) B.x[m].hi = std::min(B.x[m].hi, div_up(rem, B.u[m].lo));
            if (B.x[m].lo > 0.0) B.u[m].hi = std::min(B.u[m].hi, div_up(rem, B.x[m].lo));
            if (B.x[m].lo > B.x[m].hi || B.u[m].lo > B.u[m].hi) return false;
            prod[m] = iv_mul(B.u[m], B.x[m]);
        }
        // Tighten x[3] and u[3]
        {
            double other_lo = add_dn(add_dn(prod[0].lo, prod[1].lo), prod[2].lo);
            double rem = sub_up(1.0, other_lo);
            if (rem < 0.0) {
                if (B.u[3].hi <= 0.0 || B.x[3].lo >= 0.0) return false;
                B.x[3].hi = std::min(B.x[3].hi, div_up(rem, B.u[3].hi));
                double neg_x3_hi = -B.x[3].lo;
                if (neg_x3_hi <= 0.0) return false;
                B.u[3].lo = std::max(B.u[3].lo, div_dn(-rem, neg_x3_hi));
            } else {
                if (B.u[3].lo > 0.0) B.x[3].hi = std::min(B.x[3].hi, div_up(rem, B.u[3].lo));
                if (B.x[3].lo > 0.0) B.u[3].hi = std::min(B.u[3].hi, div_up(rem, B.x[3].lo));
            }
            if (B.x[3].lo > B.x[3].hi || B.u[3].lo > B.u[3].hi) return false;
        }
    }

    // Populate metadata
    M.r = iv_abs(B.x[3]);
    M.a = {std::min({B.x[0].lo, B.x[1].lo, B.x[2].lo}),
           std::min({B.x[0].hi, B.x[1].hi, B.x[2].hi})};
    M.b = {median3(B.x[0].lo, B.x[1].lo, B.x[2].lo),
           median3(B.x[0].hi, B.x[1].hi, B.x[2].hi)};
    M.c = {std::max({B.x[0].lo, B.x[1].lo, B.x[2].lo}),
           std::max({B.x[0].hi, B.x[1].hi, B.x[2].hi})};

    // In Regime 2A (Delta > 0), b > 0 implies h = 1 - a - b > 0 (eq. (9)).
    double h_hi = sub_up(1.0, add_dn(M.a.lo, M.b.lo));
    if (M.b.lo > 0.0 && h_hi <= 0.0) return false;

    M.k_cert = -1; M.i_cert = -1; M.j_cert = -1;
    for (int k = 0; k < 3; ++k) {
        int i = (k + 1) % 3, j = (k + 2) % 3;
        if (B.x[k].lo >= B.x[i].hi && B.x[k].lo >= B.x[j].hi) {
            M.k_cert = k;
            if (B.x[i].lo >= B.x[j].hi) { M.i_cert = i; M.j_cert = j; }
            else if (B.x[j].lo >= B.x[i].hi) { M.i_cert = j; M.j_cert = i; }
            break;
        }
    }

    // Raw Delta upper bound from u0 + u1 + u2 - 2
    double raw_delta = std::min(1.0, sub_up(add_up(add_up(B.u[0].hi, B.u[1].hi), B.u[2].hi), 2.0));
    if (raw_delta <= 0.0) return false;
    M.delta_hi = raw_delta;

    // Sharpen Delta upper bound via b*Delta <= min((1-U)h, 1 - a - (1-U)b - U*c - u3*x3)
    if (M.b.lo > 0.0) {
        double U_lo = (M.k_cert >= 0) ? B.u[M.k_cert].lo : B.u[2].lo;
        double b1 = mul_up(sub_up(1.0, U_lo), std::max(0.0, h_hi));
        Iv u3x3 = iv_mul(B.u[3], B.x[3]);
        double one_m_U = sub_dn(1.0, U_lo);
        double sub_part = add_dn(M.a.lo, add_dn(mul_dn(one_m_U, M.b.lo), mul_dn(U_lo, M.c.lo)));
        double b2 = sub_up(sub_up(1.0, sub_part), u3x3.lo);
        double b_min = std::min(b1, b2);
        if (b_min <= 0.0) return false;
        M.delta_hi = std::min(M.delta_hi, div_up(b_min, M.b.lo));
    }
    if (M.delta_hi <= 0.0) return false;

    // Compute the 8 bin excess bounds (eq. (3) and Lemma 8: e_v <= u_2)
    double w_u2_hi = w_stair(B.u[2].hi);
    M.e_max[0] = TAU;
    double max_e = TAU;
    double max_e_raw = TAU;
    for (int m = 1; m < 8; ++m) {
        double ratio = div_up(mul_up(M.delta_hi, w_u2_hi), BIN_W[m]);
        M.e_max[m] = std::min({B.u[2].hi, BIN_H[m], ratio});
        max_e = std::max(max_e, M.e_max[m]);
        double ratio_raw = div_up(mul_up(raw_delta, w_u2_hi), BIN_W[m]);
        max_e_raw = std::max(max_e_raw, std::min({B.u[2].hi, BIN_H[m], ratio_raw}));
    }
    M.C_unif = add_up(2.0, max_e);
    M.C_unif_raw = add_up(2.0, max_e_raw);
    return true;
}

// -------------------- Neighborhood Tests (Section 5.2 & 5.3) --------------------

bool test_square_lemma(const BoxMeta& M, double det_bound) {
    if (det_bound > 1.0) return false;
    return (M.a.hi <= 1.0 / 32.0 && M.b.lo >= 31.0 / 32.0);
}

bool test_weighted_axis(const Box& B, const BoxMeta& M, double det_bound) {
    if (det_bound > 1.0) return false;
    double max_b = M.b.hi;
    if (max_b > 0.125) return false;
    double T0 = sub_dn(1.0, mul_up(3.0, max_b));
    if (T0 <= 0.0) return false;
    double f = div_up(max_b, T0);
    double g_init = mul_up(3.0, max_b);
    double U_lo = (M.k_cert >= 0) ? B.u[M.k_cert].lo : B.u[2].lo;
    if (U_lo <= 0.0) return false;
    double L_hi = add_up(2.0, M.delta_hi);
    double w_u2_hi = w_stair(B.u[2].hi);
    double one_m_tau = sub_dn(1.0, TAU);

    // Axis X: 4 improving passes
    double e = sub_up(M.C_unif, 2.0);
    double qX = INF;
    double l = 0.0, Hf = 1.0;
    for (int pass = 0; pass < 4; ++pass) {
        l = div_dn(sub_dn(1.0, e), 2.0);
        if (l <= 0.0) break;
        double R = std::min(1.0, div_up(e, l));
        double j0 = div_dn(sub_dn(1.0, e), add_up(2.0, R));
        double P0 = sub_dn(1.0, std::min(g_init, mul_up(f, add_up(e, R))));
        if (P0 <= 0.0) break;
        Hf = std::min(1.0, sub_up(div_up(1.0, P0), j0));
        if (Hf < l) return true;
        if (j0 > TAU && P0 > TAU && Hf < one_m_tau) {
            double t_lb = std::max(TAU, std::min(j0, sub_dn(P0, Hf)));
            double q_new = div_up(w_u2_hi, w_stair(t_lb));
            qX = std::min(qX, q_new);
            e = std::min(e, mul_up(qX, M.delta_hi));
        }
    }

    // Axis H: 6 improving passes
    double gH = g_init;
    double eH = sub_up(M.C_unif, 2.0);
    double qH = INF;
    for (int pass = 0; pass < 6; ++pass) {
        double h0 = std::max(-1.0, sub_dn(0.5, mul_up(gH, add_up(1.0, div_up(1.0, U_lo)))));
        double pH_lo = sub_dn(1.0, gH);
        double H0 = 1.0;
        if (h0 > TAU && pH_lo > 0.0) {
            H0 = std::min(1.0, sub_up(div_up(1.0, pH_lo), h0));
            if (H0 < h0) return true;
            if (H0 < one_m_tau && pH_lo > TAU) {
                double tH = std::max(TAU, std::min(h0, sub_dn(pH_lo, H0)));
                double qH_new = div_up(w_u2_hi, w_stair(tH));
                qH = std::min(qH, qH_new);
                eH = std::min(eH, mul_up(qH, M.delta_hi));
            }
        }
        double one_m_Hf = sub_dn(1.0, Hf);
        if (l > 0.0 && one_m_Hf > 0.0) {
            double r1 = div_up(sub_up(1.0, h0), one_m_Hf);
            double r2 = div_up(1.0, l);
            double g_new = mul_up(f, add_up(eH, mul_up(e, std::max(r1, r2))));
            if (g_new < gH) gH = g_new;
        }
        if (qX < INF && qH < INF && l > 0.0 && one_m_Hf > 0.0 && h0 > TAU) {
            double t1 = div_up(mul_up(2.0, sub_up(1.0, h0)), one_m_Hf);
            double t2 = div_up(std::max(0.0, sub_up(H0, h0)), l);
            double E_ratio = mul_up(f, add_up(mul_up(2.0, qH), mul_up(qX, std::max(t1, t2))));
            if (mul_up(E_ratio, L_hi) < 1.0) return true;
        }
    }
    return false;
}

// -------------------- Fast Direct Tests (5G, 4/4A, 5E) --------------------

bool test_fast_direct(const Box& B, const BoxMeta& M, double det_bound) {
    double C = M.C_unif;
    double D_unif = sub_up(C, 2.0);

    // 1) Pure affine 5-vertex test (5G, Section 6.3) & Support/4A opposite minor (Section 6.1)
    for (int k = 0; k < 3; ++k) {
        int idxs[2] = {(k + 1) % 3, (k + 2) % 3};
        Iv c = B.x[k];
        Iv U = B.u[k];
        for (int sw = 0; sw < 2; ++sw) {
            int i = idxs[sw], j = idxs[1 - sw];
            Iv b = B.x[i], a = B.x[j];
            Iv ui = B.u[i];
            if (c.lo < b.hi) continue;

            // Check both signs sigma = +1 (z = x3) and sigma = -1 (z = -x3)
            double p_lb[2] = {-1.0, -1.0};
            double y_lb[2] = {-1.0, -1.0};

            for (int s = 0; s < 2; ++s) {
                Iv z = (s == 0) ? B.x[3] : iv_neg(B.x[3]);
                // Prove p > 0 via 1 <= a + b + z (when c >= b)
                if (add_up(add_up(a.hi, b.hi), z.hi) < 1.0) {
                    // 5 vertices of min(I1, I2) on [0,1]^2: (0,0),(0,1),(1,0),(1,1/2),(1,1)
                    static constexpr double VP[5] = {0.0, 0.0, 1.0, 1.0, 1.0};
                    static constexpr double VY[5] = {0.0, 1.0, 0.0, 0.5, 1.0};
                    double Ca_hi = mul_up(C, a.hi);
                    double c1p = sub_up(sub_up(c.hi, b.lo), a.hi);
                    double c1y = add_up(sub_up(b.hi, a.hi), z.hi);
                    double c2p = sub_up(sub_up(c.hi, b.lo), mul_dn(2.0, a.hi));
                    double c2y = add_up(add_up(b.hi, a.hi), z.hi);
                    bool any_ok = false;
                    for (int v = 0; v < 5; ++v) {
                        double I1 = add_up(Ca_hi, add_up(mul_up(c1p, VP[v]), mul_up(c1y, VY[v])));
                        double I2 = add_up(Ca_hi, add_up(mul_up(c2p, VP[v]), mul_up(c2y, VY[v])));
                        if (std::min(I1, I2) >= 1.0) { any_ok = true; break; }
                    }
                    if (!any_ok) return true;
                }

                // Support lower bound on p
                double p0 = sub_dn(1.0, add_up(add_up(a.hi, b.hi), M.r.hi));
                if (p0 > 0.0 && b.hi < 1.0) {
                    // Eq. (17): p >= 1 - (a+r)/(1-b) when v_i <= 1-p? Only valid for extra rows or if q<=1-p.
                    // Here use safe support p >= 1 - a - b - r, plus fixed-p estimates (18)-(19):
                    double R = M.r.hi;
                    double p_f1 = -1.0, p_f2 = -1.0;
                    // (18): (c - b - a)p >= 1 - b - (C-1)a - R (valid when b >= a)
                    {
                        double num = sub_dn(sub_dn(sub_dn(1.0, b.hi), mul_up(sub_up(C, 1.0), a.hi)), R);
                        double den_lo = sub_dn(c.lo, add_up(b.hi, a.hi));
                        double den_hi = sub_up(c.hi, add_dn(b.lo, a.lo));
                        if (num > 0.0 && den_lo > 0.0) p_f1 = div_dn(num, den_hi);
                    }
                    // (19): (c - b/2 - 3a/2)p >= 1 - Ca - R (valid when b <= a)
                    {
                        double num = sub_dn(sub_dn(1.0, mul_up(C, a.hi)), R);
                        double den_lo = sub_dn(c.lo, add_up(mul_up(0.5, b.hi), mul_up(1.5, a.hi)));
                        double den_hi = sub_up(c.hi, add_dn(mul_dn(0.5, b.lo), mul_dn(1.5, a.lo)));
                        if (num > 0.0 && den_lo > 0.0) p_f2 = div_dn(num, den_hi);
                    }
                    if (b.lo >= a.hi) p0 = std::max(p0, p_f1);
                    else if (b.hi <= a.lo) p0 = std::max(p0, p_f2);
                    else p0 = std::max(p0, std::min(p_f1, p_f2));
                }
                p_lb[s] = p0;

                // Lower bound on signed y
                double y0 = -1.0;
                if (b.lo > 0.0) {
                    // p + q >= 1 + (1 - a - r - c) / b
                    double rem = sub_dn(1.0, add_up(add_up(a.hi, M.r.hi), c.hi));
                    double q_term = (rem < 0.0) ? div_dn(rem, b.lo) : std::min(0.0, div_dn(rem, b.hi));
                    y0 = std::max(y0, add_dn(1.0, q_term));
                }
                if (p0 > 0.0 && U.lo > 0.0) {
                    // Eq. (12) generalized: y >= p + (u_i * p - det_bound) / U
                    double num = sub_dn(mul_dn(ui.lo, p0), det_bound);
                    double frac = (num <= 0.0) ? div_dn(num, U.lo) : div_dn(num, U.hi);
                    y0 = std::max(y0, add_dn(p0, frac));
                }
                y_lb[s] = y0;
            }
            if (p_lb[0] > 0.0 && p_lb[1] > 0.0 && y_lb[0] > 0.0 && y_lb[1] > 0.0) {
                if (add_dn(mul_dn(p_lb[0], y_lb[1]), mul_dn(p_lb[1], y_lb[0])) > det_bound)
                    return true;
            }
        }
    }

    // 2) Paired test 5E (Lemma 8, Section 5.1) when x[0..2] are strictly sorted
    if (M.k_cert >= 0 && M.i_cert >= 0 && M.j_cert >= 0) {
        int k = M.k_cert, i = M.i_cert, j = M.j_cert;
        Iv c = B.x[k], b = B.x[i], a = B.x[j];
        Iv U = B.u[k], ui = B.u[i];
        double D = mul_up(a.hi, D_unif);
        double d_lo = sub_dn(b.lo, a.hi);
        double gamma_lo = sub_dn(1.0, c.hi);
        double T_lo = sub_dn(c.lo, add_up(a.hi, b.hi));

        if (d_lo > 0.0 && (d_lo > M.r.hi || mul_dn(2.0, d_lo) > add_up(D, M.r.hi))) {
            // Lemma 8 applies: d > r, gamma + r <= D, pf > 0, po > 0.
            if (add_dn(gamma_lo, M.r.lo) > D) return true;
            double rA = std::min(M.r.hi, D);
            if (d_lo > rA) {
                double E_hi = sub_up(D, gamma_lo);
                double Yf_lo = 0.0, Yo_lo = 0.0;
                if (E_hi < d_lo) {
                    double nf = std::max(0.0, sub_up(E_hi, M.r.lo));
                    double df = sub_dn(d_lo, M.r.lo);
                    if (df > 0.0) Yf_lo = std::max(Yf_lo, sub_dn(1.0, div_up(nf, df)));
                    double no = std::max(0.0, add_up(E_hi, rA));
                    double do_ = add_dn(d_lo, rA);
                    if (do_ > 0.0) Yo_lo = std::max(Yo_lo, sub_dn(1.0, div_up(no, do_)));
                }
                double df_w = sub_dn(d_lo, rA);
                if (df_w > 0.0) Yf_lo = std::max(Yf_lo, sub_dn(1.0, div_up(D, df_w)));

                double pf_lo = 0.0, po_lo = 0.0;
                if (T_lo > 0.0) {
                    pf_lo = std::max(pf_lo, sub_dn(1.0, div_up(std::max(0.0, sub_up(E_hi, M.r.lo)), T_lo)));
                    po_lo = std::max(po_lo, sub_dn(1.0, div_up(std::max(0.0, add_up(E_hi, rA)), T_lo)));
                }
                // Alternate bound (11) (calc_v2_alt)
                double den_alt = add_up(sub_up(c.hi, b.hi), a.hi);
                if (den_alt > 0.0) {
                    if (b.lo >= add_up(mul_up(2.0, a.hi), rA)) {
                        double nf = sub_dn(add_dn(sub_dn(1.0, b.hi), M.r.lo), D);
                        if (nf > 0.0) pf_lo = std::max(pf_lo, div_dn(nf, den_alt));
                    }
                    if (b.lo >= mul_up(2.0, a.hi)) {
                        double no = sub_dn(sub_dn(sub_dn(1.0, b.hi), rA), D);
                        if (no > 0.0) po_lo = std::max(po_lo, div_dn(no, den_alt));
                    }
                }
                // Refine Y via I2: (b+a+z)Y >= 1 - Ca - (c-b-2a)p
                {
                    Iv c2p = iv_sub(c, iv_add(b, {mul_dn(2.0, a.lo), mul_up(2.0, a.hi)}));
                    double Ca_hi = mul_up(C, a.hi);
                    if (pf_lo >= 0.0) {
                        Iv tp = iv_mul(c2p, {pf_lo, 1.0});
                        double num = sub_dn(sub_dn(1.0, Ca_hi), tp.hi);
                        double den = sub_up(add_up(b.hi, a.hi), M.r.lo);
                        if (num > 0.0 && den > 0.0) Yf_lo = std::max(Yf_lo, div_dn(num, den));
                    }
                    if (po_lo >= 0.0) {
                        Iv tp = iv_mul(c2p, {po_lo, 1.0});
                        double num = sub_dn(sub_dn(1.0, Ca_hi), tp.hi);
                        double den = add_up(add_up(b.hi, a.hi), rA);
                        if (num > 0.0 && den > 0.0) Yo_lo = std::max(Yo_lo, div_dn(num, den));
                    }
                }
                // Signed y lower bounds via Y > 0 and witness minor (12)
                double yf_s = (Yf_lo > 0.0) ? Yf_lo : -1.0;
                double yo_s = (Yo_lo > 0.0) ? Yo_lo : -1.0;
                if (U.lo > 0.0) {
                    if (pf_lo > 0.0) {
                        double nm = sub_dn(mul_dn(ui.lo, pf_lo), det_bound);
                        yf_s = std::max(yf_s, add_dn(pf_lo, (nm <= 0.0) ? div_dn(nm, U.lo) : div_dn(nm, U.hi)));
                    }
                    if (po_lo > 0.0) {
                        double nm = sub_dn(mul_dn(ui.lo, po_lo), det_bound);
                        yo_s = std::max(yo_s, add_dn(po_lo, (nm <= 0.0) ? div_dn(nm, U.lo) : div_dn(nm, U.hi)));
                    }
                }
                if (pf_lo > 0.0 && po_lo > 0.0 && yf_s > 0.0 && yo_s > 0.0) {
                    if (add_dn(mul_dn(pf_lo, yo_s), mul_dn(po_lo, yf_s)) > det_bound)
                        return true;
                }
            }
        }
    }
    return false;
}

// -------------------- Exact Integer Polygon Projection (Section 6.5) --------------------

struct IntLine {
    i64 a1, a2, rhs; // a1*p + a2*Y >= rhs
};

struct PolyVert {
    i64 s, t, d;     // exact rational (s/d, t/d) with d > 0
    Iv p, Y;         // outward enclosures in [0, 1]
    double m_lb;     // affine lower bound p - Y (in [-1, 1])
    double n_lb;     // concave lower bound from eq. (22) (clamped only above at 1.0!)
};

struct DirPoly {
    bool valid = false;
    bool overflow = false;
    bool all_Y_pos = false;
    std::vector<PolyVert> verts;
};

static inline void add_int_line(std::vector<IntLine>& lines, double A1, double A2, double R) {
    if (!std::isfinite(A1) || !std::isfinite(A2) || !std::isfinite(R)) return;
    if (std::fabs(A1) >= 16.0 || std::fabs(A2) >= 16.0 || std::fabs(R) >= 16.0) return;
    static constexpr double SCALE = 2097152.0; // 2^21 (exact binary exponent shift)
    i64 i1 = (i64)std::ceil(A1 * SCALE);
    i64 i2 = (i64)std::ceil(A2 * SCALE);
    i64 ir = (i64)std::floor(R * SCALE);
    lines.push_back({i1, i2, ir});
}

// Compute exact integer vertices of a 2D polygon and append deduplicated vertices to `out`.
static void solve_int_polygon(const std::vector<IntLine>& lines, DirPoly& out,
                              Iv c, Iv b, Iv a, Iv z) {
    const int K = (int)lines.size();
    for (int r1 = 0; r1 < K; ++r1) {
        for (int r2 = r1 + 1; r2 < K; ++r2) {
            i64 det = lines[r1].a1 * lines[r2].a2 - lines[r1].a2 * lines[r2].a1;
            if (det == 0) continue;
            i64 s = lines[r1].rhs * lines[r2].a2 - lines[r1].a2 * lines[r2].rhs;
            i64 t = lines[r1].a1 * lines[r2].rhs - lines[r1].rhs * lines[r2].a1;
            if (det < 0) { det = -det; s = -s; t = -t; }
            if (s < 0 || s > det || t < 0 || t > det) continue;

            bool feas = true;
            for (int r = 0; r < K; ++r) {
                if (r == r1 || r == r2) continue;
                i128 lhs = (i128)lines[r].a1 * s + (i128)lines[r].a2 * t - (i128)lines[r].rhs * det;
                if (lhs < 0) { feas = false; break; }
            }
            if (!feas) continue;

            // Exact rational deduplication
            bool dup = false;
            for (const auto& v : out.verts) {
                if ((i128)v.s * det == (i128)s * v.d && (i128)v.t * det == (i128)t * v.d) {
                    dup = true; break;
                }
            }
            if (dup) continue;
            if (out.verts.size() >= 640) { out.overflow = true; return; }

            PolyVert pv;
            pv.s = s; pv.t = t; pv.d = det;
            double sd = (double)s, td = (double)t, dd = (double)det; // exact: |s|,|t|,d <= 2^51 < 2^53
            pv.p = {std::max(0.0, div_dn(sd, dd)), std::min(1.0, div_up(sd, dd))};
            pv.Y = {std::max(0.0, div_dn(td, dd)), std::min(1.0, div_up(td, dd))};
            pv.m_lb = std::max(-1.0, sub_dn(pv.p.lo, pv.Y.hi));

            // Concave lower bound on n from eq. (22): a*n >= 1 - (c-B)p - (B+z)Y
            // Do NOT clamp below at -1 so concavity is strictly preserved!
            if (a.lo > 0.0) {
                double Bs[2] = {b.lo, b.hi};
                double num_min = INF;
                for (double Bv : Bs) {
                    double cb = sub_up(c.hi, Bv);
                    double tp = (cb >= 0.0) ? mul_up(cb, pv.p.hi) : mul_up(cb, pv.p.lo);
                    double bz = add_up(Bv, z.hi);
                    double ty = (bz >= 0.0) ? mul_up(bz, pv.Y.hi) : mul_up(bz, pv.Y.lo);
                    double num = sub_dn(sub_dn(1.0, tp), ty);
                    num_min = std::min(num_min, num);
                }
                double n_raw = (num_min >= 0.0) ? div_dn(num_min, a.hi) : div_dn(num_min, a.lo);
                pv.n_lb = std::min(1.0, n_raw);
            } else {
                pv.n_lb = -1.0;
            }
            out.verts.push_back(pv);
        }
    }
}

static void build_dir_poly(const Box& B, const BoxMeta& M, int k, int i, int j,
                           int sigma, double det_bound, DirPoly& dp) {
    dp.valid = false;
    dp.overflow = false;
    dp.verts.clear();

    Iv c = B.x[k], b = B.x[i], a = B.x[j];
    Iv z = (sigma > 0) ? B.x[3] : iv_neg(B.x[3]);
    Iv U = B.u[k], ui = B.u[i], uj = B.u[j], u3 = B.u[3];
    double C = M.C_unif;

    // Prove p > 0 (Section 6.5)
    bool p_pos = false;
    if (add_up(add_up(a.hi, b.hi), mul_up(M.r.hi, sub_up(C, 2.0))) < 1.0) p_pos = true;
    if (!p_pos && c.lo >= b.hi && add_up(add_up(a.hi, b.hi), z.hi) < 1.0) p_pos = true;
    if (!p_pos && c.lo >= b.hi) {
        double A = a.hi, t0 = std::min(A, b.lo);
        double base = add_up(A, mul_up(t0, sub_up(C, 1.0)));
        double cy = sub_up(add_up(b.hi, z.hi), mul_dn(2.0, t0));
        if (add_up(base, std::max(0.0, cy)) < 1.0) p_pos = true;
    }
    if (!p_pos) return;
    dp.valid = true;

    double A = a.hi;
    double t0 = std::min(A, b.lo);

    // Precompute cap-independent half-planes
    std::vector<IntLine> base_fixed;
    base_fixed.reserve(14);
    // Unit square
    add_int_line(base_fixed, 1.0, 0.0, 0.0);
    add_int_line(base_fixed, -1.0, 0.0, -1.0);
    add_int_line(base_fixed, 0.0, 1.0, 0.0);
    add_int_line(base_fixed, 0.0, -1.0, -1.0);
    // Support with n <= 1: (c-b)p + (b+z)Y >= 1 - A
    add_int_line(base_fixed, sub_up(c.hi, b.lo), add_up(b.hi, z.hi), sub_dn(1.0, A));
    // Witness minor: -(U + ui)p + U*Y >= -det_bound (lowering U is safe for p < Y too)
    add_int_line(base_fixed, -add_dn(U.lo, ui.lo), U.lo, -det_bound);
    // Witness minor u_i n + u_j m <= det_bound
    if (ui.lo > 0.0) {
        double f0 = div_up(A, ui.lo);
        double a1 = sub_up(sub_up(c.hi, b.lo), mul_dn(f0, uj.lo));
        double a2 = add_up(add_up(b.hi, z.hi), mul_up(f0, uj.hi));
        double rr = sub_dn(1.0, mul_up(f0, det_bound));
        add_int_line(base_fixed, a1, a2, rr);
    }
    // u_3 minors
    if (sigma > 0) {
        // -u3*p + (u3 - ui)*Y >= -det_bound (safe for all p, Y in [0,1]^2 since ui >= u3)
        add_int_line(base_fixed, -u3.lo, sub_up(u3.lo, ui.lo), -det_bound);
    } else {
        // -u3*p - U*Y >= -det_bound
        add_int_line(base_fixed, -u3.lo, -U.lo, -det_bound);
        // u3_lo*(c-b)p + (u3_lo*(b+z) - A*uj)*Y >= u3_lo - A*det_bound
        if (u3.lo > 0.0) {
            double a1 = mul_up(u3.lo, sub_up(c.hi, b.lo));
            double a2 = sub_up(mul_up(u3.lo, add_up(b.hi, z.hi)), mul_dn(A, uj.lo));
            double rr = sub_dn(u3.lo, mul_up(A, det_bound));
            add_int_line(base_fixed, a1, a2, rr);
        }
    }

    // Iterate bins from m = 7 down to 0, skipping dominated bins (Section 6.5)
    double max_processed_C = -1.0;
    std::vector<IntLine> lines;
    lines.reserve(24);
    for (int m = 7; m >= 0; --m) {
        double Cb = add_up(2.0, M.e_max[m]);
        if (Cb <= max_processed_C) continue;
        max_processed_C = Cb;

        lines = base_fixed;
        // I1 with Cb
        add_int_line(lines, sub_up(sub_up(c.hi, b.lo), A), add_up(sub_up(b.hi, A), z.hi),
                     sub_dn(1.0, mul_up(Cb, A)));
        // I2 with Cb
        add_int_line(lines, sub_up(sub_up(c.hi, b.lo), mul_dn(2.0, A)),
                     add_up(add_up(b.hi, A), z.hi), sub_dn(1.0, mul_up(Cb, A)));
        // Blend (23) with Cb
        add_int_line(lines, add_up(sub_up(c.hi, b.lo), t0),
                     sub_up(add_up(b.hi, z.hi), mul_dn(2.0, t0)),
                     sub_dn(sub_dn(1.0, A), mul_up(t0, sub_up(Cb, 1.0))));

        if (m == 7) {
            solve_int_polygon(lines, dp, c, b, a, z);
        } else {
            double h0 = BIN_H[m];
            // Branch 1: n <= h0 => (c-b)p + (b+z)Y >= 1 - A*h0
            {
                auto l1 = lines;
                add_int_line(l1, sub_up(c.hi, b.lo), add_up(b.hi, z.hi),
                             sub_dn(1.0, mul_up(A, h0)));
                solve_int_polygon(l1, dp, c, b, a, z);
            }
            if (dp.overflow) return;
            // Branch 2: p <= h0, m >= -h0 => -p >= -h0 and c*p + z*Y >= 1 - A - b_hi*h0
            {
                auto l2 = lines;
                add_int_line(l2, -1.0, 0.0, -h0);
                add_int_line(l2, c.hi, z.hi, sub_dn(sub_dn(1.0, A), mul_up(b.hi, h0)));
                solve_int_polygon(l2, dp, c, b, a, z);
            }
            if (dp.overflow) return;
            // Branch 3: Y <= h0, p - Y <= h0
            {
                auto l3 = lines;
                add_int_line(l3, 0.0, -1.0, -h0);
                add_int_line(l3, -1.0, 1.0, -h0);
                solve_int_polygon(l3, dp, c, b, a, z);
            }
        }
        if (dp.overflow) return;
    }

    dp.all_Y_pos = !dp.verts.empty();
    for (const auto& v : dp.verts) {
        if (v.Y.lo <= 0.0) { dp.all_Y_pos = false; break; }
    }
}

// Compute enclosure [lo, hi] of D3(u, v, w) over all 16 lifted corners at vertex pair (va, wb).
static Iv eval_D3_pair(Iv ui, Iv uj, Iv U, const PolyVert& va, const PolyVert& wb) {
    double ms[2] = {va.m_lb, 1.0};
    double ns[2] = {va.n_lb, 1.0};
    double Ms[2] = {wb.m_lb, 1.0};
    double Ns[2] = {wb.n_lb, 1.0};
    double lo = INF, hi = -INF;
    for (double mv : ms) {
        Iv mI = {mv, mv};
        for (double nv : ns) {
            Iv nI = {nv, nv};
            for (double Mv : Ms) {
                Iv MI = {Mv, Mv};
                for (double Nv : Ns) {
                    Iv NI = {Nv, Nv};
                    // D3 = ui*(n*P' + p*M) + uj*(m*P' + p*N) + U*(m*M - n*N)
                    Iv t1 = iv_mul(ui, iv_add(iv_mul(nI, wb.p), iv_mul(va.p, MI)));
                    Iv t2 = iv_mul(uj, iv_add(iv_mul(mI, wb.p), iv_mul(va.p, NI)));
                    Iv t3 = iv_mul(U, iv_sub(iv_mul(mI, MI), iv_mul(nI, NI)));
                    Iv d3 = iv_add(iv_add(t1, t2), t3);
                    if (d3.lo < lo) lo = d3.lo;
                    if (d3.hi > hi) hi = d3.hi;
                }
            }
        }
    }
    return {lo, hi};
}

// Update open interval (lam_lo, lam_hi) for eta1 + lam * eta2 > 0; returns false if empty.
static inline bool update_lambda_interval(double eta1, double eta2, double& lam_lo, double& lam_hi) {
    if (eta1 > 0.0 && eta2 >= 0.0) return true;
    if (eta1 <= 0.0 && eta2 <= 0.0) return false;
    if (eta1 <= 0.0 && eta2 > 0.0) {
        double lb = (eta1 == 0.0) ? 0.0 : div_up(-eta1, eta2);
        if (lb > lam_lo) lam_lo = lb;
    } else { // eta1 > 0 && eta2 < 0
        double ub = div_dn(eta1, -eta2);
        if (ub < lam_hi) lam_hi = ub;
    }
    return (lam_lo < lam_hi);
}

bool test_polygon_prune(const Box& B, const BoxMeta& M, double det_bound) {
    // Try primary axis k: certainly largest if known, else any k that can be largest.
    int k_list[3], nk = 0;
    if (M.k_cert >= 0) {
        k_list[nk++] = M.k_cert;
    } else {
        double max_lo = std::max({B.x[0].lo, B.x[1].lo, B.x[2].lo});
        for (int k = 0; k < 3; ++k) if (B.x[k].hi >= max_lo) k_list[nk++] = k;
    }

    for (int ki = 0; ki < nk; ++ki) {
        int k = k_list[ki];
        int i = (k + 1) % 3, j = (k + 2) % 3;
        Iv ui = B.u[i], uj = B.u[j], U = B.u[k];

        // 4 directions: 0=(i,+1), 1=(i,-1), 2=(j,+1), 3=(j,-1)
        DirPoly dp[4];
        build_dir_poly(B, M, k, i, j, +1, det_bound, dp[0]);
        if (dp[0].valid && !dp[0].overflow && dp[0].verts.empty()) return true;
        build_dir_poly(B, M, k, i, j, -1, det_bound, dp[1]);
        if (dp[1].valid && !dp[1].overflow && dp[1].verts.empty()) return true;
        build_dir_poly(B, M, k, j, i, +1, det_bound, dp[2]);
        if (dp[2].valid && !dp[2].overflow && dp[2].verts.empty()) return true;
        build_dir_poly(B, M, k, j, i, -1, det_bound, dp[3]);
        if (dp[3].valid && !dp[3].overflow && dp[3].verts.empty()) return true;

        auto usable = [&](int idx) {
            return dp[idx].valid && !dp[idx].overflow && !dp[idx].verts.empty();
        };

        // 1) Opposite-sign D2 > det_bound (all 4 opposite pairs) + same-axis combined minor
        const int opp_pairs[4][2] = {{0, 1}, {2, 3}, {0, 3}, {2, 1}};
        for (int p = 0; p < 4; ++p) {
            int a_idx = opp_pairs[p][0], b_idx = opp_pairs[p][1];
            if (!usable(a_idx) || !usable(b_idx)) continue;
            if (!dp[a_idx].all_Y_pos || !dp[b_idx].all_Y_pos) continue;

            // Quick O(N) D2 check: min(p)*min(Y') + min(Y)*min(p')
            double min_pa = 1.0, min_Ya = 1.0, min_pb = 1.0, min_Yb = 1.0;
            for (const auto& v : dp[a_idx].verts) {
                min_pa = std::min(min_pa, v.p.lo);
                min_Ya = std::min(min_Ya, v.Y.lo);
            }
            for (const auto& w : dp[b_idx].verts) {
                min_pb = std::min(min_pb, w.p.lo);
                min_Yb = std::min(min_Yb, w.Y.lo);
            }
            if (add_dn(mul_dn(min_pa, min_Yb), mul_dn(min_Ya, min_pb)) > det_bound) return true;

            // Exact pair-by-pair D2 check
            bool all_d2 = true;
            for (const auto& v : dp[a_idx].verts) {
                for (const auto& w : dp[b_idx].verts) {
                    double d2 = add_dn(mul_dn(v.p.lo, w.Y.lo), mul_dn(v.Y.lo, w.p.lo));
                    if (d2 <= det_bound) { all_d2 = false; break; }
                }
                if (!all_d2) break;
            }
            if (all_d2) return true;

            // Same-axis combined minor: (D2 - M) + lam * (n*Y' + Y*n' - M) > 0
            if (p < 2) {
                double lam_lo = 0.0, lam_hi = INF;
                bool ok = true;
                for (const auto& v : dp[a_idx].verts) {
                    for (const auto& w : dp[b_idx].verts) {
                        double d2 = add_dn(mul_dn(v.p.lo, w.Y.lo), mul_dn(v.Y.lo, w.p.lo));
                        double eta1 = sub_dn(d2, det_bound);
                        double ny1 = iv_mul({v.n_lb, v.n_lb}, w.Y).lo;
                        double ny2 = iv_mul({w.n_lb, w.n_lb}, v.Y).lo;
                        double eta2 = sub_dn(add_dn(ny1, ny2), det_bound);
                        if (!update_lambda_interval(eta1, eta2, lam_lo, lam_hi)) { ok = false; break; }
                    }
                    if (!ok) break;
                }
                if (ok && lam_lo < lam_hi) return true;
            }
        }

        // 2) Same-sign D3 exclusion & 3-row combined minor (pairs (0,2) and (1,3))
        const int same_pairs[2][2] = {{0, 2}, {1, 3}};
        for (int s = 0; s < 2; ++s) {
            int iv_idx = same_pairs[s][0], jv_idx = same_pairs[s][1];
            if (!usable(iv_idx) || !usable(jv_idx)) continue;
            bool all_gt = true, all_lt = true;
            std::vector<Iv> d3_cache;
            const size_t nv = dp[iv_idx].verts.size(), nw = dp[jv_idx].verts.size();
            bool do_3row = (dp[iv_idx].all_Y_pos && dp[jv_idx].all_Y_pos && nv * nw <= 4096);
            if (do_3row) d3_cache.reserve(nv * nw);

            for (const auto& v : dp[iv_idx].verts) {
                for (const auto& w : dp[jv_idx].verts) {
                    Iv d3 = eval_D3_pair(ui, uj, U, v, w);
                    if (d3.lo <= det_bound) all_gt = false;
                    if (d3.hi >= -det_bound) all_lt = false;
                    if (do_3row) d3_cache.push_back(d3);
                    if (!all_gt && !all_lt && !do_3row) break;
                }
                if (!all_gt && !all_lt && !do_3row) break;
            }
            if (all_gt || all_lt) return true;

            // 3-row version: combine D3(v, w) - M with min_t D2(v, t) + min_t D2(w, t) - 2M
            if (do_3row) {
                int opp_cands[2] = {same_pairs[1 - s][0], same_pairs[1 - s][1]};
                for (int t_idx : opp_cands) {
                    if (!usable(t_idx) || !dp[t_idx].all_Y_pos) continue;
                    std::vector<double> min_vt(nv, INF), min_wt(nw, INF);
                    for (size_t a_i = 0; a_i < nv; ++a_i) {
                        for (const auto& t : dp[t_idx].verts) {
                            double d2 = add_dn(mul_dn(dp[iv_idx].verts[a_i].p.lo, t.Y.lo),
                                               mul_dn(dp[iv_idx].verts[a_i].Y.lo, t.p.lo));
                            if (d2 < min_vt[a_i]) min_vt[a_i] = d2;
                        }
                    }
                    for (size_t b_i = 0; b_i < nw; ++b_i) {
                        for (const auto& t : dp[t_idx].verts) {
                            double d2 = add_dn(mul_dn(dp[jv_idx].verts[b_i].p.lo, t.Y.lo),
                                               mul_dn(dp[jv_idx].verts[b_i].Y.lo, t.p.lo));
                            if (d2 < min_wt[b_i]) min_wt[b_i] = d2;
                        }
                    }
                    double two_M = mul_up(2.0, det_bound);
                    for (int sign_d3 : {1, -1}) {
                        double lam_lo = 0.0, lam_hi = INF;
                        bool ok = true;
                        for (size_t a_i = 0; a_i < nv && ok; ++a_i) {
                            for (size_t b_i = 0; b_i < nw; ++b_i) {
                                Iv d3 = d3_cache[a_i * nw + b_i];
                                double eta1 = (sign_d3 > 0) ? sub_dn(d3.lo, det_bound)
                                                            : sub_dn(-d3.hi, det_bound);
                                double eta2 = sub_dn(add_dn(min_vt[a_i], min_wt[b_i]), two_M);
                                if (!update_lambda_interval(eta1, eta2, lam_lo, lam_hi)) {
                                    ok = false; break;
                                }
                            }
                        }
                        if (ok && lam_lo < lam_hi) return true;
                    }
                }
            }
        }

        // 3) Opposite-sign cross-axis combined minor: D3(v, w) with D2(v, w) on (0,3) and (1,2)
        const int cross_pairs[2][2] = {{0, 3}, {1, 2}};
        for (int cp = 0; cp < 2; ++cp) {
            int iv_idx = cross_pairs[cp][0], jv_idx = cross_pairs[cp][1];
            if (!usable(iv_idx) || !usable(jv_idx)) continue;
            bool has_d2 = dp[iv_idx].all_Y_pos && dp[jv_idx].all_Y_pos;
            bool all_gt = true, all_lt = true;
            double lam_lo_p = 0.0, lam_hi_p = INF;
            double lam_lo_m = 0.0, lam_hi_m = INF;
            bool ok_p = has_d2, ok_m = has_d2;

            for (const auto& v : dp[iv_idx].verts) {
                for (const auto& w : dp[jv_idx].verts) {
                    Iv d3 = eval_D3_pair(ui, uj, U, v, w);
                    if (d3.lo <= det_bound) all_gt = false;
                    if (d3.hi >= -det_bound) all_lt = false;
                    if (ok_p || ok_m) {
                        double d2 = add_dn(mul_dn(v.p.lo, w.Y.lo), mul_dn(v.Y.lo, w.p.lo));
                        double eta2 = sub_dn(d2, det_bound);
                        if (ok_p) ok_p = update_lambda_interval(sub_dn(d3.lo, det_bound), eta2, lam_lo_p, lam_hi_p);
                        if (ok_m) ok_m = update_lambda_interval(sub_dn(-d3.hi, det_bound), eta2, lam_lo_m, lam_hi_m);
                    }
                    if (!all_gt && !all_lt && !ok_p && !ok_m) break;
                }
                if (!all_gt && !all_lt && !ok_p && !ok_m) break;
            }
            if (all_gt || all_lt || (ok_p && lam_lo_p < lam_hi_p) || (ok_m && lam_lo_m < lam_hi_m))
                return true;
        }
    }
    return false;
}

// -------------------- Verified Dual Linear Programs: L0 & L1 (Section 7) --------------------

static constexpr int LP_ROWS = 55;

// Exact support function h_{K_C}(r) (Section 7.1), rounded UP.
static double max_dot_KC_up(const double r_in[4], double C) {
    double r[4] = {r_in[0], r_in[1], r_in[2], r_in[3]};
    std::sort(r, r + 4, std::greater<double>());
    double cube = add_up(add_up(r[0], r[1]), add_up(r[2], r[3]));
    if (C >= 3.0) return cube;
    double r34 = add_up(r[2], r[3]);
    double best = 0.0;
    auto eval = [&](double a1, double a2, double a3) {
        double v = add_up(add_up(mul_up(r[0], a1), mul_up(r[1], a2)), mul_up(r34, a3));
        if (v > best) best = v;
    };
    double c3 = div_up(C, 3.0);
    eval(c3, c3, c3);
    if (C >= 1.0) {
        double cm1_2 = div_up(sub_up(C, 1.0), 2.0);
        eval(1.0, cm1_2, cm1_2);
    }
    if (C >= 2.0) {
        eval(1.0, 1.0, sub_up(C, 2.0));
    } else {
        if (C >= 1.0) eval(1.0, sub_up(C, 1.0), 0.0);
        double c2 = div_up(C, 2.0);
        eval(c2, c2, 0.0);
    }
    return std::min(cube, best);
}

struct LPSystem {
    Iv A[LP_ROWS][4];
    double Amid[LP_ROWS][4];
    double b[LP_ROWS];
    double C_cap;
};

static void build_LP_system(const Box& B, const BoxMeta& M, const int d[4],
                            double det_bound, LPSystem& sys) {
    sys.C_cap = M.C_unif;
    auto set_row = [&](int r, Iv a0, Iv a1, Iv a2, Iv a3, double rhs) {
        sys.A[r][0] = a0; sys.A[r][1] = a1; sys.A[r][2] = a2; sys.A[r][3] = a3;
        for (int j = 0; j < 4; ++j) sys.Amid[r][j] = 0.5 * (sys.A[r][j].lo + sys.A[r][j].hi);
        sys.b[r] = rhs;
    };
    // Rows 0..1: +- x . v <= +- 1
    set_row(0, B.x[0], B.x[1], B.x[2], B.x[3], 1.0);
    set_row(1, iv_neg(B.x[0]), iv_neg(B.x[1]), iv_neg(B.x[2]), iv_neg(B.x[3]), -1.0);
    // Row 2: d . v <= 0
    set_row(2, {(double)d[0], (double)d[0]}, {(double)d[1], (double)d[1]},
               {(double)d[2], (double)d[2]}, {(double)d[3], (double)d[3]}, 0.0);
    // Rows 3..10: +- v_j <= 1
    for (int j = 0; j < 4; ++j) {
        Iv zp = {0.0, 0.0}, p1 = {1.0, 1.0}, m1 = {-1.0, -1.0};
        Iv rp[4] = {zp, zp, zp, zp}, rm[4] = {zp, zp, zp, zp};
        rp[j] = p1; rm[j] = m1;
        set_row(3 + 2 * j, rp[0], rp[1], rp[2], rp[3], 1.0);
        set_row(4 + 2 * j, rm[0], rm[1], rm[2], rm[3], 1.0);
    }
    // Rows 11..42: 32 edge labels e . v <= C
    int row = 11;
    for (int z = 0; z < 4; ++z) {
        for (int mask = 0; mask < 8; ++mask) {
            Iv e[4];
            int bit = 0;
            for (int j = 0; j < 4; ++j) {
                double val = (j == z) ? 0.0 : (((mask >> (bit++)) & 1) ? 1.0 : -1.0);
                e[j] = {val, val};
            }
            set_row(row++, e[0], e[1], e[2], e[3], sys.C_cap);
        }
    }
    // Rows 43..54: +- (u_p v_q - u_q v_p) <= det_bound
    for (int p = 0; p < 4; ++p) {
        for (int q = p + 1; q < 4; ++q) {
            Iv r1[4] = {{0,0},{0,0},{0,0},{0,0}};
            Iv r2[4] = {{0,0},{0,0},{0,0},{0,0}};
            r1[q] = B.u[p]; r1[p] = iv_neg(B.u[q]);
            r2[q] = iv_neg(B.u[p]); r2[p] = B.u[q];
            set_row(row++, r1[0], r1[1], r1[2], r1[3], det_bound);
            set_row(row++, r2[0], r2[1], r2[2], r2[3], det_bound);
        }
    }
}

// Standard tableau simplex (m <= 5, N = 55) starting from an explicit feasible basis.
// Used ONLY to propose lambda >= 0; soundness is enforced by verify_dual_bound().
static bool simplex_propose(int m, const double Mmat[5][LP_ROWS], const double rhs[5],
                            const double cost[LP_ROWS], const int init_basis[5],
                            double lam_out[LP_ROWS]) {
    double Binv[5][5] = {};
    double Bcur[5][5] = {};
    for (int i = 0; i < m; ++i) {
        Binv[i][i] = 1.0;
        for (int j = 0; j < m; ++j) Bcur[i][j] = Mmat[i][init_basis[j]];
    }
    // Gauss-Jordan invert Bcur -> Binv
    for (int col = 0; col < m; ++col) {
        int piv = col;
        for (int r = col + 1; r < m; ++r)
            if (std::fabs(Bcur[r][col]) > std::fabs(Bcur[piv][col])) piv = r;
        if (std::fabs(Bcur[piv][col]) < 1e-12) return false;
        if (piv != col) {
            for (int j = 0; j < m; ++j) {
                std::swap(Bcur[col][j], Bcur[piv][j]);
                std::swap(Binv[col][j], Binv[piv][j]);
            }
        }
        double inv = 1.0 / Bcur[col][col];
        for (int j = 0; j < m; ++j) { Bcur[col][j] *= inv; Binv[col][j] *= inv; }
        for (int r = 0; r < m; ++r) {
            if (r == col) continue;
            double f = Bcur[r][col];
            if (f == 0.0) continue;
            for (int j = 0; j < m; ++j) { Bcur[r][j] -= f * Bcur[col][j]; Binv[r][j] -= f * Binv[col][j]; }
        }
    }

    // Build tableau T[m+1][LP_ROWS+1]
    double T[6][LP_ROWS + 1];
    int basis[5];
    for (int i = 0; i < m; ++i) {
        basis[i] = init_basis[i];
        for (int j = 0; j < LP_ROWS; ++j) {
            double s = 0.0;
            for (int k = 0; k < m; ++k) s += Binv[i][k] * Mmat[k][j];
            T[i][j] = s;
        }
        double sr = 0.0;
        for (int k = 0; k < m; ++k) sr += Binv[i][k] * rhs[k];
        T[i][LP_ROWS] = sr;
    }
    for (int j = 0; j < LP_ROWS; ++j) {
        double cb = 0.0;
        for (int i = 0; i < m; ++i) cb += cost[basis[i]] * T[i][j];
        T[m][j] = cost[j] - cb;
    }
    {
        double cb = 0.0;
        for (int i = 0; i < m; ++i) cb += cost[basis[i]] * T[i][LP_ROWS];
        T[m][LP_ROWS] = -cb;
    }

    for (int iter = 0; iter < 100; ++iter) {
        int enter = -1;
        if (iter < 50) {
            double best = -1e-10;
            for (int j = 0; j < LP_ROWS; ++j)
                if (T[m][j] < best) { best = T[m][j]; enter = j; }
        } else {
            // Bland's rule to guarantee termination
            for (int j = 0; j < LP_ROWS; ++j)
                if (T[m][j] < -1e-10) { enter = j; break; }
        }
        if (enter < 0) break;

        int leave = -1;
        double min_rat = INF;
        for (int i = 0; i < m; ++i) {
            if (T[i][enter] > 1e-10) {
                double rat = std::max(0.0, T[i][LP_ROWS]) / T[i][enter];
                if (rat < min_rat - 1e-12 || (std::fabs(rat - min_rat) <= 1e-12 &&
                    (leave < 0 || basis[i] < basis[leave]))) {
                    min_rat = rat;
                    leave = i;
                }
            }
        }
        if (leave < 0) break;

        double inv_p = 1.0 / T[leave][enter];
        for (int j = 0; j <= LP_ROWS; ++j) T[leave][j] *= inv_p;
        for (int r = 0; r <= m; ++r) {
            if (r == leave) continue;
            double f = T[r][enter];
            if (f == 0.0) continue;
            for (int j = 0; j <= LP_ROWS; ++j) T[r][j] -= f * T[leave][j];
        }
        basis[leave] = enter;
    }

    for (int j = 0; j < LP_ROWS; ++j) lam_out[j] = 0.0;
    for (int i = 0; i < m; ++i)
        if (T[i][LP_ROWS] > 0.0) lam_out[basis[i]] = T[i][LP_ROWS];
    return true;
}

// Rigorous verified upper bound on c0 . v using outward-rounded interval arithmetic (eq. (24)).
static double verify_dual_bound(const LPSystem& sys, const double c0[4], const double lam[LP_ROWS]) {
    double b_lam = 0.0;
    Iv res[4] = {{c0[0], c0[0]}, {c0[1], c0[1]}, {c0[2], c0[2]}, {c0[3], c0[3]}};
    for (int r = 0; r < LP_ROWS; ++r) {
        double l = lam[r];
        if (!(l > 0.0) || !std::isfinite(l)) continue;
        b_lam = add_up(b_lam, mul_up(sys.b[r], l));
        for (int j = 0; j < 4; ++j) {
            if (sys.A[r][j].lo == 0.0 && sys.A[r][j].hi == 0.0) continue;
            res[j] = iv_sub(res[j], iv_mul(sys.A[r][j], {l, l}));
        }
    }
    double rabs[4];
    for (int j = 0; j < 4; ++j) rabs[j] = std::max(std::fabs(res[j].lo), std::fabs(res[j].hi));
    double hkc = max_dot_KC_up(rabs, sys.C_cap);
    return add_up(b_lam, hkc);
}

// L0 test for a single label d: returns true if proved infeasible.
static bool test_L0_single(const LPSystem& sys) {
    double Mmat[5][LP_ROWS];
    for (int j = 0; j < 4; ++j)
        for (int r = 0; r < LP_ROWS; ++r) Mmat[j][r] = sys.Amid[r][j];
    for (int r = 0; r < LP_ROWS; ++r) Mmat[4][r] = 1.0;
    double rhs[5] = {0.0, 0.0, 0.0, 0.0, 1.0};
    int init_basis[5] = {3, 4, 5, 7, 9};
    double lam[LP_ROWS];
    if (!simplex_propose(5, Mmat, rhs, sys.b, init_basis, lam)) return false;
    double c0[4] = {0.0, 0.0, 0.0, 0.0};
    return verify_dual_bound(sys, c0, lam) < 0.0;
}

// Verified coordinate enclosure for label d; returns false if proved infeasible.
static bool bound_blocker_LP(const Box& B, const LPSystem& sys, const int d[4], Iv v_out[4]) {
    double Mmat[5][LP_ROWS] = {};
    for (int j = 0; j < 4; ++j)
        for (int r = 0; r < LP_ROWS; ++r) Mmat[j][r] = sys.Amid[r][j];
    double lam[LP_ROWS];

    for (int dim = 0; dim < 4; ++dim) {
        // Upper bound: c0 = +e_dim
        {
            double rhs[5] = {0.0, 0.0, 0.0, 0.0, 0.0};
            rhs[dim] = 1.0;
            int basis[5] = {3, 5, 7, 9, 0};
            double ub = 1.0;
            if (simplex_propose(4, Mmat, rhs, sys.b, basis, lam)) {
                double c0[4] = {0.0, 0.0, 0.0, 0.0}; c0[dim] = 1.0;
                ub = std::min(ub, verify_dual_bound(sys, c0, lam));
            }
            v_out[dim].hi = ub;
        }
        // Lower bound: c0 = -e_dim => -v_dim <= ub => v_dim >= -ub
        {
            double rhs[5] = {0.0, 0.0, 0.0, 0.0, 0.0};
            rhs[dim] = -1.0;
            int basis[5] = {3, 5, 7, 9, 0};
            basis[dim] = 4 + 2 * dim;
            double lb = -1.0;
            if (simplex_propose(4, Mmat, rhs, sys.b, basis, lam)) {
                double c0[4] = {0.0, 0.0, 0.0, 0.0}; c0[dim] = -1.0;
                lb = std::max(lb, -verify_dual_bound(sys, c0, lam));
            }
            v_out[dim].lo = lb;
        }
        if (v_out[dim].lo > v_out[dim].hi) return false;
    }

    // Two passes of interval propagation using x . v = 1 and d . v <= 0 (Section 7.1)
    for (int pass = 0; pass < 2; ++pass) {
        // Check x . v = 1
        Iv p[4];
        for (int j = 0; j < 4; ++j) p[j] = iv_mul(B.x[j], v_out[j]);
        Iv tot = iv_add(iv_add(p[0], p[1]), iv_add(p[2], p[3]));
        if (1.0 < tot.lo || 1.0 > tot.hi) return false;

        for (int j = 0; j < 4; ++j) {
            if (B.x[j].lo <= 0.0 && B.x[j].hi >= 0.0) continue;
            Iv other = {0.0, 0.0};
            for (int m = 0; m < 4; ++m) if (m != j) other = iv_add(other, p[m]);
            Iv rhs = iv_sub({1.0, 1.0}, other);
            Iv q = iv_div(rhs, B.x[j]);
            v_out[j].lo = std::max(v_out[j].lo, q.lo);
            v_out[j].hi = std::min(v_out[j].hi, q.hi);
            if (v_out[j].lo > v_out[j].hi) return false;
            p[j] = iv_mul(B.x[j], v_out[j]);
        }

        // Check & propagate d . v <= 0
        double d_lo = 0.0;
        for (int j = 0; j < 4; ++j) {
            if (d[j] > 0) d_lo = add_dn(d_lo, v_out[j].lo);
            else if (d[j] < 0) d_lo = add_dn(d_lo, -v_out[j].hi);
        }
        if (d_lo > 0.0) return false;
        for (int j = 0; j < 4; ++j) {
            if (d[j] == 0) continue;
            double other_lo = 0.0;
            for (int m = 0; m < 4; ++m) {
                if (m == j) continue;
                if (d[m] > 0) other_lo = add_dn(other_lo, v_out[m].lo);
                else if (d[m] < 0) other_lo = add_dn(other_lo, -v_out[m].hi);
            }
            if (d[j] > 0) v_out[j].hi = std::min(v_out[j].hi, -other_lo);
            else v_out[j].lo = std::max(v_out[j].lo, other_lo);
            if (v_out[j].lo > v_out[j].hi) return false;
        }
    }
    return true;
}

// Build the 6 primary candidate labels in D = E \ {+-(1,1,1,0)} for primary axis k.
static void make_6_labels(int k, int labels[6][4]) {
    int i = (k + 1) % 3, j = (k + 2) % 3;
    for (int l = 0; l < 6; ++l)
        for (int c = 0; c < 4; ++c) labels[l][c] = 0;
    labels[0][k] = 1; labels[0][i] = 1; labels[0][3] = -1;
    labels[1][k] = 1; labels[1][i] = 1; labels[1][3] =  1;
    labels[2][k] = 1; labels[2][j] = 1; labels[2][3] = -1;
    labels[3][k] = 1; labels[3][j] = 1; labels[3][3] =  1;
    labels[4][k] = 1; labels[4][i] = 1; labels[4][j] = -1;
    labels[5][k] = 1; labels[5][i] = -1; labels[5][j] = 1;
}

// L0 & optional L1 test. Returns: 0 = not pruned, 1 = pruned by L0, 2 = pruned by L1.
int test_LP_L0_L1(const Box& B, const BoxMeta& M, double det_bound, bool allow_L1) {
    // Pick primary axis with largest midpoint
    int k = 0;
    double best_mid = -1.0;
    for (int m = 0; m < 3; ++m) {
        double mid = 0.5 * (B.x[m].lo + B.x[m].hi);
        if (mid > best_mid) { best_mid = mid; k = m; }
    }
    int labels[6][4];
    make_6_labels(k, labels);

    LPSystem sys[6];
    for (int l = 0; l < 6; ++l) {
        build_LP_system(B, M, labels[l], det_bound, sys[l]);
        if (test_L0_single(sys[l])) return 1;
    }
    if (!allow_L1) return 0;

    // L1: bound each of the 6 blockers and test 2x2 minors and 64-corner 3x3 minors with u
    Iv vbox[6][4];
    for (int l = 0; l < 6; ++l) {
        if (!bound_blocker_LP(B, sys[l], labels[l], vbox[l])) return 1;
    }
    for (int a = 0; a < 6; ++a) {
        for (int b = a + 1; b < 6; ++b) {
            // 2x2 minors
            for (int c0 = 0; c0 < 4; ++c0) {
                for (int c1 = c0 + 1; c1 < 4; ++c1) {
                    Iv m2 = iv_sub(iv_mul(vbox[a][c0], vbox[b][c1]),
                                   iv_mul(vbox[a][c1], vbox[b][c0]));
                    if (m2.lo > det_bound || m2.hi < -det_bound) return 2;
                }
            }
            // 3x3 minors with u over all 4 coordinate triples (64 corners of v, w)
            for (int omit = 0; omit < 4; ++omit) {
                int c[3], idx = 0;
                for (int j = 0; j < 4; ++j) if (j != omit) c[idx++] = j;
                bool all_gt = true, all_lt = true;
                for (int mask = 0; mask < 64 && (all_gt || all_lt); ++mask) {
                    double v0 = (mask & 1) ? vbox[a][c[0]].hi : vbox[a][c[0]].lo;
                    double v1 = (mask & 2) ? vbox[a][c[1]].hi : vbox[a][c[1]].lo;
                    double v2 = (mask & 4) ? vbox[a][c[2]].hi : vbox[a][c[2]].lo;
                    double w0 = (mask & 8) ? vbox[b][c[0]].hi : vbox[b][c[0]].lo;
                    double w1 = (mask & 16) ? vbox[b][c[1]].hi : vbox[b][c[1]].lo;
                    double w2 = (mask & 32) ? vbox[b][c[2]].hi : vbox[b][c[2]].lo;
                    Iv cf0 = iv_sub(iv_mul({v1, v1}, {w2, w2}), iv_mul({v2, v2}, {w1, w1}));
                    Iv cf1 = iv_sub(iv_mul({v0, v0}, {w2, w2}), iv_mul({v2, v2}, {w0, w0}));
                    Iv cf2 = iv_sub(iv_mul({v0, v0}, {w1, w1}), iv_mul({v1, v1}, {w0, w0}));
                    Iv d3 = iv_add(iv_sub(iv_mul(B.u[c[0]], cf0), iv_mul(B.u[c[1]], cf1)),
                                   iv_mul(B.u[c[2]], cf2));
                    if (d3.lo <= det_bound) all_gt = false;
                    if (d3.hi >= -det_bound) all_lt = false;
                }
                if (all_gt || all_lt) return 2;
            }
        }
    }
    return 0;
}

// -------------------- Branch-and-Bound Engine --------------------

struct RunStats {
    uint64_t nodes = 0;
    uint64_t p_tighten = 0;
    uint64_t p_square = 0;
    uint64_t p_axis = 0;
    uint64_t p_fast = 0;
    uint64_t p_poly = 0;
    uint64_t p_L0 = 0;
    uint64_t p_L1 = 0;
    uint64_t open_leaves = 0;
    bool budget_hit = false;
};

static int choose_split_dim(const Box& B, double& split_val) {
    // 1) If u[2] strictly straddles a staircase jump, split right at the jump!
    for (int m = 2; m <= 7; ++m) {
        double thr = BIN_L[m];
        if (B.u[2].lo < thr && thr < B.u[2].hi) {
            split_val = thr;
            return 2;
        }
    }
    // 2) Weighted width across all 8 coordinates (0..3 = u, 4..7 = x)
    static constexpr double W[8] = {1.0, 1.0, 1.15, 0.65, 1.5, 1.5, 1.5, 1.25};
    int best_dim = -1;
    double best_score = -1.0;
    // Extra priority if two of x[0..2] overlap
    bool ov[3] = {false, false, false};
    for (int i = 0; i < 3; ++i)
        for (int j = i + 1; j < 3; ++j)
            if (B.x[i].lo < B.x[j].hi && B.x[j].lo < B.x[i].hi) { ov[i] = ov[j] = true; }

    for (int d = 0; d < 8; ++d) {
        Iv iv = (d < 4) ? B.u[d] : B.x[d - 4];
        double w = iv.hi - iv.lo;
        if (w <= 0.0) continue;
        double mid = 0.5 * (iv.lo + iv.hi);
        if (!(iv.lo < mid && mid < iv.hi)) continue;
        double mult = W[d];
        if (d >= 4 && d <= 6 && ov[d - 4]) mult *= 1.35;
        double sc = w * mult;
        if (sc > best_score) {
            best_score = sc;
            best_dim = d;
            split_val = mid;
        }
    }
    return best_dim;
}

static void verify_box(const Box& root, double det_bound, uint64_t node_limit,
                       std::chrono::steady_clock::time_point deadline,
                       int max_depth, RunStats& st) {
    struct Item { Box box; int depth; };
    std::vector<Item> stack;
    stack.reserve(256);
    stack.push_back({root, 0});

    while (!stack.empty()) {
        if (st.nodes >= node_limit || ((st.nodes & 255ULL) == 0 &&
            std::chrono::steady_clock::now() >= deadline)) {
            st.budget_hit = true;
            st.open_leaves += stack.size();
            return;
        }
        Item cur = stack.back();
        stack.pop_back();
        ++st.nodes;

        BoxMeta M;
        if (!tighten_box(cur.box, M)) { ++st.p_tighten; continue; }
        if (test_square_lemma(M, det_bound)) { ++st.p_square; continue; }
        if (test_weighted_axis(cur.box, M, det_bound)) { ++st.p_axis; continue; }
        if (test_fast_direct(cur.box, M, det_bound)) { ++st.p_fast; continue; }
        if (test_polygon_prune(cur.box, M, det_bound)) { ++st.p_poly; continue; }

        double max_w = 0.0;
        for (int m = 0; m < 4; ++m) {
            max_w = std::max(max_w, cur.box.u[m].hi - cur.box.u[m].lo);
            max_w = std::max(max_w, cur.box.x[m].hi - cur.box.x[m].lo);
        }
        bool try_L0 = (cur.depth >= 6 || max_w <= 0.25);
        bool try_L1 = (cur.depth >= 18 || max_w <= 0.08 || cur.depth >= max_depth);
        if (try_L0 || try_L1) {
            int lp_res = test_LP_L0_L1(cur.box, M, det_bound, try_L1);
            if (lp_res == 1) { ++st.p_L0; continue; }
            if (lp_res == 2) { ++st.p_L1; continue; }
        }

        if (cur.depth >= max_depth) {
            ++st.open_leaves;
            continue;
        }

        double mid = 0.0;
        int dim = choose_split_dim(cur.box, mid);
        if (dim < 0) {
            ++st.open_leaves;
            continue;
        }
        Box left = cur.box, right = cur.box;
        if (dim < 4) { left.u[dim].hi = mid; right.u[dim].lo = mid; }
        else { left.x[dim - 4].hi = mid; right.x[dim - 4].lo = mid; }
        stack.push_back({right, cur.depth + 1});
        stack.push_back({left, cur.depth + 1});
    }
}

// -------------------- Negative Control Witness Verification --------------------

static bool check_negative_control_witness(double det_bound) {
    // Explicit point in triple (3,3,3) of Regime 2A:
    // u = (0.8, 0.8, 0.78, 0.0) => L = 2.38, Delta = 0.38, w(u2) = 1.
    // x = (0.95, 0.16, 0.14, 0.0) => r=0 <= a=0.14 <= b=0.16 <= c=0.95, c+a-r=1.09 >= 1, u.x=0.9972 < 1.
    const double u[4] = {0.8, 0.8, 0.78, 0.0};
    const double x[4] = {0.95, 0.16, 0.14, 0.0};
    // Explicit blockers for the 6 primary labels around k=0:
    // (1,1,0,-1), (1,1,0,+1), (1,0,1,-1), (1,0,1,+1), (1,1,-1,0), (1,-1,1,0)
    const int labels[6][4] = {
        {1, 1, 0, -1}, {1, 1, 0, 1}, {1, 0, 1, -1}, {1, 0, 1, 1}, {1, 1, -1, 0}, {1, -1, 1, 0}
    };
    const double W[6][4] = {
        {1.0, 0.0, 5.0 / 14.0,  1.0}, // blocks (1,1,0,-1): dot = 0, x.v = 1, t = 5/14, e = 5/14 <= 3/8
        {1.0, 0.0, 5.0 / 14.0, -1.0}, // blocks (1,1,0,+1)
        {1.0, 5.0 / 16.0, 0.0,  1.0}, // blocks (1,0,1,-1): dot = 0, x.v = 1, t = 5/16, e = 5/16 <= 3/8
        {1.0, 5.0 / 16.0, 0.0, -1.0}, // blocks (1,0,1,+1)
        {1.0, -0.3, 0.7, 0.0},        // blocks (1,1,-1,0): dot = 0, x.v = 1, ell = 2.0
        {1.0, 19.0 / 30.0, -11.0 / 30.0, 0.0} // blocks (1,-1,1,0): dot = 0, x.v = 1, ell = 2.0
    };
    double ux = u[0]*x[0] + u[1]*x[1] + u[2]*x[2] + u[3]*x[3];
    if (!(ux < 1.0 && x[0] + x[2] - std::fabs(x[3]) >= 1.0)) return false;

    double Delta = u[0] + u[1] + u[2] - 2.0;
    double wu2 = w_stair(u[2]);
    for (int l = 0; l < 6; ++l) {
        double vx = 0.0, vd = 0.0;
        double av[4];
        for (int j = 0; j < 4; ++j) {
            if (std::fabs(W[l][j]) > 1.0 + 1e-12) return false;
            vx += W[l][j] * x[j];
            vd += W[l][j] * labels[l][j];
            av[j] = std::fabs(W[l][j]);
        }
        if (std::fabs(vx - 1.0) > 1e-12 || vd > 1e-12) return false;
        std::sort(av, av + 4, std::greater<double>());
        double ell = av[0] + av[1] + av[2];
        double tv = av[2];
        double ev = std::max(0.0, ell - 2.0);
        if (tv >= TAU) {
            if (ev * w_stair(tv) > Delta * wu2 + 1e-12) return false;
        } else {
            if (ev > TAU + 1e-12) return false;
        }
        // Check 2x2 minors with u
        for (int p = 0; p < 4; ++p)
            for (int q = p + 1; q < 4; ++q)
                if (std::fabs(u[p]*W[l][q] - u[q]*W[l][p]) > det_bound) return false;
    }
    // Check all 2x2 and 3x3 minors among the 6 blockers and u
    for (int a = 0; a < 6; ++a) {
        for (int b = a + 1; b < 6; ++b) {
            for (int p = 0; p < 4; ++p)
                for (int q = p + 1; q < 4; ++q)
                    if (std::fabs(W[a][p]*W[b][q] - W[a][q]*W[b][p]) > det_bound) return false;
            for (int omit = 0; omit < 4; ++omit) {
                int c[3], k = 0;
                for (int j = 0; j < 4; ++j) if (j != omit) c[k++] = j;
                double d3 = u[c[0]]*(W[a][c[1]]*W[b][c[2]] - W[a][c[2]]*W[b][c[1]])
                          - u[c[1]]*(W[a][c[0]]*W[b][c[2]] - W[a][c[2]]*W[b][c[0]])
                          + u[c[2]]*(W[a][c[0]]*W[b][c[1]] - W[a][c[1]]*W[b][c[0]]);
                if (std::fabs(d3) > det_bound) return false;
            }
        }
    }
    return true;
}

// -------------------- Main Driver --------------------

int main() {
    auto t_start = std::chrono::steady_clock::now();

    // 0) Startup rounding-mode & exact-arithmetic self-checks
    if (std::fegetround() != FE_TONEAREST) {
        std::cerr << "Unexpected initial FPU rounding mode.\n";
        return 1;
    }
    bool guard_ok = (div_dn(1.0, 3.0) < 1.0 / 3.0 || div_up(1.0, 3.0) > 1.0 / 3.0) &&
                    (mul_dn(div_dn(1.0, 3.0), 3.0) < 1.0) &&
                    (mul_up(div_up(1.0, 3.0), 3.0) > 1.0) &&
                    (up_guard(0.0) > 0.0) && (dn_guard(0.0) < 0.0) &&
                    (up_guard(-0.0) > 0.0) && (dn_guard(-0.0) < 0.0);
    bool rem4_ok = check_remark_4();
    bool rem52_ok = check_remark_5_2();

    // 1) Negative Control on box B_ctrl enclosing explicit counterexample at det_bound = 2.05
    Box B_ctrl;
    B_ctrl.u[0] = {0.79, 0.81};
    B_ctrl.u[1] = {0.79, 0.81};
    B_ctrl.u[2] = {0.77, 0.79};
    B_ctrl.u[3] = {0.00, 0.02};
    B_ctrl.x[0] = {0.94, 0.96};
    B_ctrl.x[1] = {0.15, 0.17};
    B_ctrl.x[2] = {0.13, 0.15};
    B_ctrl.x[3] = {-0.01, 0.01};

    bool witness_ok = check_negative_control_witness(2.05);
    auto ctrl_deadline = t_start + std::chrono::seconds(30);
    RunStats st_ctrl_true, st_ctrl_corrupt;
    verify_box(B_ctrl, 1.0, 100000, ctrl_deadline, 48, st_ctrl_true);
    verify_box(B_ctrl, 2.05, 4000, ctrl_deadline, 48, st_ctrl_corrupt);

    bool ctrl_rejected = witness_ok &&
                         (st_ctrl_true.open_leaves == 0 && !st_ctrl_true.budget_hit) &&
                         (st_ctrl_corrupt.open_leaves > 0);

    // 2) Generate all 7 ordered triples (i0 >= i1 >= i2, i0+i1+i2 >= 6) x 16 masks = 112 base boxes
    // covering 100% of Regime 2A (Section 7.3).
    struct TaskBox {
        int i0, i1, i2, mask;
        Box box;
        bool verified = false;
        uint64_t last_nodes = 0;
    };
    std::vector<TaskBox> tasks;
    const int triples[7][3] = {
        {3, 3, 3}, {3, 3, 2}, {3, 3, 1}, {3, 3, 0}, {3, 2, 2}, {3, 2, 1}, {2, 2, 2}
    };
    for (int t = 0; t < 7; ++t) {
        int i0 = triples[t][0], i1 = triples[t][1], i2 = triples[t][2];
        for (int mask = 0; mask < 16; ++mask) {
            Box b;
            b.u[0] = {i0 * 0.25, (i0 + 1) * 0.25};
            b.u[1] = {i1 * 0.25, (i1 + 1) * 0.25};
            b.u[2] = {std::max(TAU, i2 * 0.25), (i2 + 1) * 0.25};
            b.u[3] = {0.0, (i2 + 1) * 0.25};
            for (int c = 0; c < 3; ++c) {
                b.x[c] = ((mask >> c) & 1) ? Iv{0.5, 1.0} : Iv{0.0, 0.5};
            }
            b.x[3] = ((mask >> 3) & 1) ? Iv{0.0, 1.0} : Iv{-1.0, 0.0};
            tasks.push_back({i0, i1, i2, mask, b, false, 0});
        }
    }

    // Progressive multi-round sweep with 360-second wall-clock cap (safe inside 9-minute limit)
    auto main_deadline = t_start + std::chrono::seconds(360);
    const uint64_t round_budgets[4] = {10000ULL, 100000ULL, 1000000ULL, 20000000ULL};
    RunStats total_verified;
    uint64_t total_nodes_all = 0;

    for (int rnd = 0; rnd < 4; ++rnd) {
        if (std::chrono::steady_clock::now() >= main_deadline) break;
        bool any_left = false;
        for (auto& tb : tasks) {
            if (tb.verified) continue;
            if (std::chrono::steady_clock::now() >= main_deadline) break;
            any_left = true;
            RunStats st;
            verify_box(tb.box, 1.0, round_budgets[rnd], main_deadline, 64, st);
            total_nodes_all += st.nodes;
            tb.last_nodes = st.nodes;
            if (st.open_leaves == 0 && !st.budget_hit) {
                tb.verified = true;
                total_verified.nodes += st.nodes;
                total_verified.p_tighten += st.p_tighten;
                total_verified.p_square += st.p_square;
                total_verified.p_axis += st.p_axis;
                total_verified.p_fast += st.p_fast;
                total_verified.p_poly += st.p_poly;
                total_verified.p_L0 += st.p_L0;
                total_verified.p_L1 += st.p_L1;
            }
        }
        if (!any_left) break;
    }

    int verified_cnt = 0;
    int per_triple_ok[7] = {0, 0, 0, 0, 0, 0, 0};
    for (size_t idx = 0; idx < tasks.size(); ++idx) {
        if (tasks[idx].verified) {
            ++verified_cnt;
            ++per_triple_ok[idx / 16];
        }
    }
    double elapsed_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();

    std::cout << "Self-checks: guard=" << guard_ok
              << " remark4=" << rem4_ok
              << " remark5_2=" << rem52_ok << "\n";
    std::cout << "Negative control (B_ctrl in (3,3,3)): witness_valid=" << witness_ok
              << " det=1.0(nodes=" << st_ctrl_true.nodes << ",open=" << st_ctrl_true.open_leaves << ")"
              << " det=2.05(nodes=" << st_ctrl_corrupt.nodes << ",open=" << st_ctrl_corrupt.open_leaves << ")\n";
    std::cout << "Regime 2A base boxes verified: " << verified_cnt << " / 112 in "
              << std::fixed << std::setprecision(2) << elapsed_s << " s\n";
    for (int t = 0; t < 7; ++t) {
        std::cout << "  Triple (" << triples[t][0] << "," << triples[t][1] << "," << triples[t][2]
                  << "): " << per_triple_ok[t] << "/16 masks verified\n";
    }
    std::cout << "Verified-box stats: nodes=" << total_verified.nodes
              << " tighten=" << total_verified.p_tighten
              << " square=" << total_verified.p_square
              << " axis=" << total_verified.p_axis
              << " fast=" << total_verified.p_fast
              << " poly=" << total_verified.p_poly
              << " L0=" << total_verified.p_L0
              << " L1=" << total_verified.p_L1 << "\n";

    std::string result_str;
    if (!guard_ok || !rem4_ok || !rem52_ok || !ctrl_rejected) {
        result_str = "FAILS";
    } else if (verified_cnt == 112) {
        result_str = "HOLDS";
    } else if (verified_cnt > 0) {
        result_str = "PART";
    } else {
        result_str = "FAILS";
    }

    std::ostringstream triple_summary;
    for (int t = 0; t < 7; ++t) {
        if (t > 0) triple_summary << ",";
        triple_summary << "(" << triples[t][0] << triples[t][1] << triples[t][2] << "):"
                       << per_triple_ok[t] << "/16";
    }

    std::cout << "{\"result\": \"" << result_str << "\", "
              << "\"checked\": \"Exact rational checks of Remark 4 and Remark 5.2; "
              << verified_cnt << "/112 Regime 2A base boxes independently proved empty (0 open leaves) using outward-rounded interval contraction, neighborhood lemmas, 5G/4A/5E, exact int64/int128 polygon projections, and verified 55-row dual LPs (L0/L1)\", "
              << "\"not_checked\": \"" << (112 - verified_cnt)
              << "/112 remaining Regime 2A base boxes exceeding the 360s 1-core budget; analytic proofs of Regimes 1 and 2B and Section 10 examples whose generators are omitted from the paper\", "
              << "\"control\": \"" << (ctrl_rejected ? "REJECTED" : "ACCEPTED") << "\", "
              << "\"numbers\": \"verified_boxes=" << verified_cnt << "/112; triples=[" << triple_summary.str()
              << "]; verified_nodes=" << total_verified.nodes
              << "; total_nodes=" << total_nodes_all
              << "; ctrl_true_open=" << st_ctrl_true.open_leaves
              << "; ctrl_corrupt_open=" << st_ctrl_corrupt.open_leaves
              << "; elapsed_s=" << std::fixed << std::setprecision(2) << elapsed_s << "\"}\n";
    return 0;
}
