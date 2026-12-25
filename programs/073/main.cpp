// Independent partial replication of:
// "Kusner's (1983) Conjecture Holds in Seven-Dimensional Manhattan Space: Exact Maximum 14"
//
// Independently checks:
// 1. Lower bound: e(l_1^7) >= 14 via pairwise l_1-distances of {+/- e_1, ..., +/- e_7}.
// 2. Upper bound for m <= 10 coordinate-clipping owners (Theorem 5.1, Exhibits 16 & 17):
//    Rigorously certifies sum_{a=0}^6 E_a < 14 over the entire continuous 10D ordered
//    reciprocal-mass domain R_10 = {12 >= m_1 >= ... >= m_10 >= 2} for both:
//      - Case 1 (b_6 >= m_10, covering all m < 10 and m = 10 reaching >= 6 axes),
//      - Case 2 (b_6 < m_10, covering m = 10 restricted to 5 axes),
//    using Lemma A.1 (hybrid envelope + total-mass monotonicity), Appendix B.1-B.2
//    (width/span/intersecting-quartet inequalities), convex LP-dual optimization, and
//    provably conservative outward-rounded interval arithmetic (2-ULP nextafter padding
//    and explicit truncated-series bounds for atanh/log, immune to -O2 / libm rounding).
// 3. Negative controls:
//    (a) Corrupted 15-point set ({+/- e_1..+/- e_7, 0}) rejected by equilateral checker.
//    (b) Perturbed 14-point set rejected by equilateral checker.
//    (c) Shifted contradiction threshold (13.50 instead of 14.0) rejected by the exact
//        same Case-1 branch-and-bound certifier.

#include <algorithm>
#include <array>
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

namespace {

constexpr double INF = std::numeric_limits<double>::infinity();

// ---------- 1. Rigorous outward-rounded arithmetic (immune to -O2 / libm rounding) ----------

inline double up1(double x) { return std::nextafter(x, INF); }
inline double dn1(double x) { return std::nextafter(x, -INF); }
inline double up(double x) { return up1(up1(x)); }
inline double dn(double x) { return dn1(dn1(x)); }

inline double add_up(double a, double b) { return up(a + b); }
inline double add_dn(double a, double b) { return dn(a + b); }
inline double sub_up(double a, double b) { return up(a - b); }
inline double sub_dn(double a, double b) { return dn(a - b); }
inline double mul_up(double a, double b) { return up(a * b); }
inline double mul_dn(double a, double b) { return std::max(0.0, dn(a * b)); }
inline double div_up(double a, double b) { return up(a / b); }
inline double div_dn(double a, double b) { return std::max(0.0, dn(a / b)); }
inline double sqrt_up(double a) { return up(std::sqrt(a)); }
inline double sqrt_dn(double a) { return std::max(0.0, dn(std::sqrt(a))); }

// Provably valid upper bound on atanh(z) = 0.5 * ln((1+z)/(1-z)) for 0 <= z < 1.
double atanh_up(double z) {
    if (z <= 0.0) return 0.0;
    double den = sub_dn(1.0, z);
    if (den <= 0.0) return INF;
    double x = div_up(add_up(1.0, z), den); // x >= (1+z)/(1-z) >= 1

    int k = 0;
    double m = std::frexp(x, &k); // exact: x == m * 2^k, m in [0.5, 1)
    if (m < 0.7071067811865476) {
        m *= 2.0; // exact exponent increment
        k -= 1;
    }
    // Now m in [0.7071, 1.4143] and x == m * 2^k exactly.
    double lnm_hi = 0.0;
    if (m >= 1.0) {
        double w_hi = div_up(sub_up(m, 1.0), add_dn(m, 1.0)); // 0 <= (m-1)/(m+1) <= w_hi < 0.175
        double w2_hi = mul_up(w_hi, w_hi);
        double term = w_hi;
        double sum = 0.0;
        for (int n = 0; n < 12; ++n) {
            sum = add_up(sum, div_up(term, static_cast<double>(2 * n + 1)));
            term = mul_up(term, w2_hi);
        }
        // term >= w_hi^25; tail <= term / (25 * (1 - w_hi^2))
        double tail_den = mul_dn(25.0, sub_dn(1.0, w2_hi));
        if (tail_den <= 0.0) return INF;
        double tail = div_up(term, tail_den);
        lnm_hi = 2.0 * add_up(sum, tail); // exact multiply by 2
    } else {
        // ln(m) = -2 * sum_{n>=0} p^(2n+1)/(2n+1), p = (1-m)/(1+m) > 0.
        // Lower-bounding the positive sum upper-bounds ln(m).
        double p_lo = div_dn(sub_dn(1.0, m), add_up(1.0, m));
        double p2_lo = mul_dn(p_lo, p_lo);
        double term = p_lo;
        double sum_lo = 0.0;
        for (int n = 0; n < 12; ++n) {
            sum_lo = add_dn(sum_lo, div_dn(term, static_cast<double>(2 * n + 1)));
            term = mul_dn(term, p2_lo);
        }
        lnm_hi = -(2.0 * sum_lo);
    }

    // ln(2) = 0.693147180559945309417...
    constexpr double LN2_HI = 0.6931471805599455;
    constexpr double LN2_LO = 0.6931471805599451;
    double kln2_hi = (k >= 0)
        ? mul_up(static_cast<double>(k), LN2_HI)
        : -mul_dn(static_cast<double>(-k), LN2_LO);
    double lnx_hi = add_up(kln2_hi, lnm_hi);
    return 0.5 * lnx_hi; // exact multiply by 0.5
}

// Provably valid upper bound on the non-span part C(T_hi, A_lo, B_lo, lam) of Lemma A.1.
double C_axis_up(double T_hi, double A_lo, double B_lo, double lam) {
    if (lam < 0.0 || !std::isfinite(lam)) return INF;
    double a_lo = div_dn(lam, T_hi);
    double a_hi = div_up(lam, T_hi);
    if (a_hi >= 0.25) return INF;

    double u0_lo = div_dn(A_lo, T_hi);
    double u0_hi = div_up(A_lo, T_hi);
    double v0_lo = div_dn(B_lo, T_hi);
    double v0_hi = div_up(B_lo, T_hi);

    double u_lo = std::max(u0_lo, 2.0 * a_lo);
    double u_hi = std::max(u0_hi, 2.0 * a_hi);
    double v_lo = std::max(v0_lo, 2.0 * a_lo);
    double v_hi = std::max(v0_hi, 2.0 * a_hi);

    if (u_hi >= 0.5 || v_hi >= 0.5 || add_up(u_hi, v_hi) >= 1.0) return INF;

    double t2_lo = sub_dn(1.0, 4.0 * a_hi);
    double t2_hi = sub_up(1.0, 4.0 * a_lo);
    if (t2_lo <= 0.0) return INF;
    double t_lo = sqrt_dn(t2_lo);
    double t_hi = sqrt_up(t2_hi);
    if (t_lo <= 0.0) return INF;

    double zu_hi = div_up(sub_up(1.0, 2.0 * u_lo), t_lo);
    double zv_hi = div_up(sub_up(1.0, 2.0 * v_lo), t_lo);
    if (zu_hi >= 1.0 || zv_hi >= 1.0) return INF;

    double term_u = div_dn(a_lo, u_hi);
    double term_v = div_dn(a_lo, v_hi);
    double base = sub_up(sub_up(1.0, term_u), term_v);
    double art_sum = add_up(atanh_up(zu_hi), atanh_up(zv_hi));
    double art_term = mul_up(0.5 * t_hi, art_sum);
    return add_up(base, art_term);
}

// ---------- 2. Equilateral set checker (for lower bound & negative controls) ----------

struct EquilResult {
    bool ok = false;
    double min_d = 0.0;
    double max_d = 0.0;
    int pairs = 0;
};

EquilResult check_equilateral_l1_7(const std::vector<std::array<double, 7>>& pts) {
    EquilResult r;
    if (pts.size() < 2) return r;
    r.min_d = INF;
    r.max_d = 0.0;
    for (size_t i = 0; i < pts.size(); ++i) {
        for (size_t j = i + 1; j < pts.size(); ++j) {
            double d = 0.0;
            for (int a = 0; a < 7; ++a) d += std::abs(pts[i][a] - pts[j][a]);
            r.min_d = std::min(r.min_d, d);
            r.max_d = std::max(r.max_d, d);
            ++r.pairs;
        }
    }
    r.ok = (r.min_d > 0.0) && ((r.max_d - r.min_d) <= 1e-12 * r.max_d);
    return r;
}

// ---------- 3. Constraint structure for Case 1 (Exhibit 16) and Case 2 (Exhibit 17) ----------

constexpr int MAX_R = 56;

struct ConstraintMatrix {
    int R = 0;
    std::array<std::array<int, 7>, MAX_R> M{};
    std::array<double, MAX_R> row_sum{};
    std::array<std::array<double, 7>, MAX_R> M_hat{};
    std::array<std::array<int, 3>, 35> triples{};
};

ConstraintMatrix build_matrix(int mode) {
    ConstraintMatrix cm;
    int r = 0;
    // Rows 0..6: per-axis box bounds L_j <= L_bar[j]
    for (int j = 0; j < 7; ++j, ++r) {
        cm.M[r].fill(0);
        cm.M[r][j] = 1;
    }
    // Rows 7..13: 4*W_0 + 11*L_j <= 2*sum(r_i) + sum_{Q_j}(r_i)
    for (int j = 0; j < 7; ++j, ++r) {
        cm.M[r].fill(4);
        cm.M[r][j] = 15;
    }
    // Rows 14..20: 3*W_0 + 12*L_j <= 2*sum(r_i) + 4*a_1
    for (int j = 0; j < 7; ++j, ++r) {
        cm.M[r].fill(3);
        cm.M[r][j] = 15;
    }
    if (mode == 0) {
        // Rows 21..55: all 35 triples L_i + L_j + L_k <= T_3
        int t = 0;
        for (int i = 0; i < 7; ++i) {
            for (int j = i + 1; j < 7; ++j) {
                for (int k = j + 1; k < 7; ++k) {
                    cm.M[r].fill(0);
                    cm.M[r][i] = cm.M[r][j] = cm.M[r][k] = 1;
                    cm.triples[t++] = {i, j, k};
                    ++r;
                }
            }
        }
    } else {
        // Rows 21..52: L_5 + L_6 + sum_{j in S} L_j <= H + |S|*max(a_8, H/2)
        for (int mask = 0; mask < 32; ++mask, ++r) {
            cm.M[r].fill(0);
            cm.M[r][5] = 1;
            cm.M[r][6] = 1;
            for (int j = 0; j < 5; ++j) {
                if ((mask >> j) & 1) cm.M[r][j] = 1;
            }
        }
    }
    cm.R = r;
    for (int i = 0; i < cm.R; ++i) {
        int s = 0;
        for (int j = 0; j < 7; ++j) s += cm.M[i][j];
        cm.row_sum[i] = static_cast<double>(s);
        for (int j = 0; j < 7; ++j) cm.M_hat[i][j] = static_cast<double>(cm.M[i][j]) / cm.row_sum[i];
    }
    return cm;
}

struct Box10 {
    std::array<double, 10> lo{};
    std::array<double, 10> hi{};
};

bool propagate(Box10& b) {
    for (int i = 1; i < 10; ++i)
        if (b.hi[i] > b.hi[i - 1]) b.hi[i] = b.hi[i - 1];
    for (int i = 8; i >= 0; --i)
        if (b.lo[i] < b.lo[i + 1]) b.lo[i] = b.lo[i + 1];
    for (int i = 0; i < 10; ++i)
        if (b.lo[i] > b.hi[i]) return false;
    return true;
}

double box_max_width(const Box10& b) {
    double w = 0.0;
    for (int i = 0; i < 10; ++i) w = std::max(w, b.hi[i] - b.lo[i]);
    return w;
}

struct BoxData {
    double T_hi = 0.0;
    std::array<double, 7> A_lo{};
    std::array<double, 7> B_lo{};
    std::array<double, MAX_R> b_hi{};
    std::array<double, MAX_R> b_hat{};
};

BoxData build_box_data(const Box10& b, int mode, const ConstraintMatrix& cm) {
    BoxData d;
    // T_max = 10 + sum_{i=0}^9 u_i (outward upper bound)
    double T_hi = 10.0;
    for (int i = 0; i < 10; ++i) T_hi = add_up(T_hi, b.hi[i]);
    d.T_hi = T_hi;

    std::array<double, 15> abar_hi{};
    for (int i = 0; i < 10; ++i) abar_hi[i] = div_up(1.0, b.lo[i]);
    for (int i = 10; i < 15; ++i) abar_hi[i] = 0.5;

    double U_hi = 2.0 * abar_hi[0]; // exact multiply by 2
    double Sr_hi = 5.0;
    for (int i = 0; i < 10; ++i) Sr_hi = add_up(Sr_hi, 2.0 * abar_hi[i]);

    // Intersecting-quartet bound H_hi (Appendix B.2)
    double H_hi = INF;
    for (int mp = 2; mp <= 15; ++mp) {
        double s = static_cast<double>((mp * mp) / 4) * 0.5;
        for (int i = 0; i < mp; ++i) {
            s = add_up(s, mul_up(static_cast<double>(4 * i + mp - 1), abar_hi[i]));
        }
        double den = static_cast<double>(mp * (mp - 1));
        H_hi = std::min(H_hi, div_up(s, den));
    }
    if (b.lo[5] >= 4.0) {
        // Exact a_6 <= 0.25 everywhere on the box; f(a_5, a_6) = 3*a_6 + a_5*(1 - 2*a_6)
        // is strictly increasing in both arguments on [0, 0.25]^2.
        double a6_c = std::min(0.25, abar_hi[5]);
        double a5_c = std::min(a6_c, abar_hi[4]);
        double H6 = add_up(mul_up(3.0, a6_c), mul_up(a5_c, sub_up(1.0, 2.0 * a6_c)));
        H_hi = std::min(H_hi, H6);
    }
    // u = v case gives x + y <= 3*r_min <= 3*abar_hi[0]
    H_hi = std::max(H_hi, mul_up(3.0, abar_hi[0]));

    std::array<double, 7> Q_hi{};
    if (mode == 0) {
        std::array<double, 7> p_lo = {b.lo[0], b.lo[2], b.lo[4], b.lo[6], b.lo[8], b.lo[9], 2.0};
        std::array<double, 7> pinv = {abar_hi[0], abar_hi[2], abar_hi[4], abar_hi[6], abar_hi[8], abar_hi[9], 0.5};
        for (int j = 0; j < 7; ++j) {
            d.A_lo[j] = add_dn(p_lo[j], 2.0);
            d.B_lo[j] = 4.0;
            d.b_hi[j] = std::min(pinv[j], U_hi);
            Q_hi[j] = add_up(pinv[j], 1.5);
        }
    } else {
        for (int j = 0; j < 5; ++j) {
            d.A_lo[j] = add_dn(b.lo[2 * j], 2.0);
            d.B_lo[j] = add_dn(b.lo[9], 2.0);
            d.b_hi[j] = std::min(abar_hi[2 * j], U_hi);
            Q_hi[j] = add_up(add_up(abar_hi[2 * j], abar_hi[9]), 1.0);
        }
        for (int j = 5; j < 7; ++j) {
            d.A_lo[j] = 4.0;
            d.B_lo[j] = 4.0;
            d.b_hi[j] = std::min(0.5, U_hi);
            Q_hi[j] = 2.0;
        }
    }

    double four_a0 = 4.0 * abar_hi[0];
    for (int j = 0; j < 7; ++j) {
        d.b_hi[7 + j] = add_up(Sr_hi, Q_hi[j]);
        d.b_hi[14 + j] = add_up(Sr_hi, four_a0);
    }

    if (mode == 0) {
        double c2 = add_up(H_hi, abar_hi[7]);
        double c3 = mul_up(1.5, H_hi);
        double base23 = std::max(c2, c3);
        double two_a7 = 2.0 * abar_hi[7];
        for (int t = 0; t < 35; ++t) {
            auto [i, j, k] = cm.triples[t];
            double lmax = std::max({d.b_hi[i], d.b_hi[j], d.b_hi[k]});
            d.b_hi[21 + t] = std::max(add_up(lmax, two_a7), base23);
        }
    } else {
        double step = std::max(abar_hi[7], 0.5 * H_hi);
        for (int mask = 0; mask < 32; ++mask) {
            int k = __builtin_popcount(mask);
            d.b_hi[21 + mask] = add_up(H_hi, mul_up(static_cast<double>(k), step));
        }
    }

    for (int r = 0; r < cm.R; ++r) {
        d.b_hat[r] = d.b_hi[r] / cm.row_sum[r];
    }
    return d;
}

// Rigorous outward-rounded upper bound for any nonnegative scaled dual vector z.
double rigorous_eval(const BoxData& d, const ConstraintMatrix& cm,
                     const std::array<double, MAX_R>& z) {
    std::array<double, MAX_R> y_raw{};
    for (int r = 0; r < cm.R; ++r) {
        double zr = (std::isfinite(z[r]) && z[r] > 0.0) ? z[r] : 0.0;
        y_raw[r] = zr / cm.row_sum[r];
    }
    std::array<double, 7> lam_lo{};
    lam_lo.fill(0.0);
    double by_hi = 0.0;
    for (int r = 0; r < cm.R; ++r) {
        if (y_raw[r] <= 0.0) continue;
        by_hi = add_up(by_hi, mul_up(d.b_hi[r], y_raw[r]));
        for (int j = 0; j < 7; ++j) {
            if (cm.M[r][j] > 0) {
                lam_lo[j] = add_dn(lam_lo[j], mul_dn(static_cast<double>(cm.M[r][j]), y_raw[r]));
            }
        }
    }
    double total_hi = by_hi;
    for (int j = 0; j < 7; ++j) {
        double cj = C_axis_up(d.T_hi, d.A_lo[j], d.B_lo[j], lam_lo[j]);
        if (!std::isfinite(cj)) return INF;
        total_hi = add_up(total_hi, cj);
    }
    return total_hi;
}

// ---------- 4. Fast smooth convex dual optimizer (Spectral Projected Gradient / BB) ----------

inline bool eval_C_and_grad(double T, double A, double B, double lam,
                            double& val, double& dlam) {
    if (lam < 0.0) lam = 0.0;
    double alpha = lam / T;
    if (alpha >= 0.2495) return false;
    double u0 = A / T, v0 = B / T;
    double two_a = 2.0 * alpha;
    bool u_clamped = (two_a >= u0);
    bool v_clamped = (two_a >= v0);
    double u = u_clamped ? two_a : u0;
    double v = v_clamped ? two_a : v0;
    if (u >= 0.4995 || v >= 0.4995 || u + v >= 0.999) return false;
    double t = std::sqrt(1.0 - 4.0 * alpha);
    double zu = (1.0 - 2.0 * u) / t;
    double zv = (1.0 - 2.0 * v) / t;
    if (zu >= 0.999999999999 || zv >= 0.999999999999) return false;
    double au = std::atanh(zu);
    double av = std::atanh(zv);
    val = 1.0 - alpha / u - alpha / v + 0.5 * t * (au + av);
    double du_part = u_clamped
        ? (-0.25 / alpha)
        : (-1.0 / u + (1.0 - 2.0 * u) / (4.0 * (u * (1.0 - u) - alpha)));
    double dv_part = v_clamped
        ? (-0.25 / alpha)
        : (-1.0 / v + (1.0 - 2.0 * v) / (4.0 * (v * (1.0 - v) - alpha)));
    dlam = (du_part + dv_part - (au + av) / t) / T;
    return std::isfinite(val) && std::isfinite(dlam);
}

double eval_phi_only(const BoxData& d, const ConstraintMatrix& cm,
                     const std::array<double, MAX_R>& z) {
    std::array<double, 7> lam{};
    lam.fill(0.0);
    double total = 0.0;
    for (int r = 0; r < cm.R; ++r) {
        double zr = z[r];
        if (zr <= 0.0) continue;
        total += d.b_hat[r] * zr;
        for (int j = 0; j < 7; ++j) lam[j] += cm.M_hat[r][j] * zr;
    }
    for (int j = 0; j < 7; ++j) {
        double cj = 0.0, dlam = 0.0;
        if (!eval_C_and_grad(d.T_hi, d.A_lo[j], d.B_lo[j], lam[j], cj, dlam)) return INF;
        total += cj;
    }
    return total;
}

double eval_phi_grad(const BoxData& d, const ConstraintMatrix& cm,
                     const std::array<double, MAX_R>& z,
                     std::array<double, MAX_R>& g) {
    std::array<double, 7> lam{};
    lam.fill(0.0);
    double total = 0.0;
    for (int r = 0; r < cm.R; ++r) {
        double zr = z[r];
        if (zr <= 0.0) continue;
        total += d.b_hat[r] * zr;
        for (int j = 0; j < 7; ++j) lam[j] += cm.M_hat[r][j] * zr;
    }
    std::array<double, 7> dlam{};
    for (int j = 0; j < 7; ++j) {
        double cj = 0.0;
        if (!eval_C_and_grad(d.T_hi, d.A_lo[j], d.B_lo[j], lam[j], cj, dlam[j])) return INF;
        total += cj;
    }
    for (int r = 0; r < cm.R; ++r) {
        double gr = d.b_hat[r];
        for (int j = 0; j < 7; ++j) gr += cm.M_hat[r][j] * dlam[j];
        g[r] = gr;
    }
    return total;
}

void clamp_dual_feasible(const BoxData& d, const ConstraintMatrix& cm,
                         std::array<double, MAX_R>& z) {
    std::array<double, 7> lam{};
    lam.fill(0.0);
    for (int r = 0; r < cm.R; ++r) {
        if (z[r] < 0.0 || !std::isfinite(z[r])) z[r] = 0.0;
        if (z[r] > 0.0) {
            for (int j = 0; j < 7; ++j) lam[j] += cm.M_hat[r][j] * z[r];
        }
    }
    double max_lam = 0.0;
    for (int j = 0; j < 7; ++j) max_lam = std::max(max_lam, lam[j]);
    double cap = 0.24 * d.T_hi;
    if (max_lam >= cap) {
        double scale = (0.22 * d.T_hi) / max_lam;
        for (int r = 0; r < cm.R; ++r) z[r] *= scale;
    }
}

double quick_eval_warm(const BoxData& d, const ConstraintMatrix& cm,
                       const std::array<double, MAX_R>& z_in) {
    std::array<double, MAX_R> z = z_in;
    clamp_dual_feasible(d, cm, z);
    return eval_phi_only(d, cm, z);
}

double optimize_spg(const BoxData& d, const ConstraintMatrix& cm,
                    std::array<double, MAX_R>& z,
                    double early_stop, int max_iter, double pg_tol = 1e-8) {
    clamp_dual_feasible(d, cm, z);
    std::array<double, MAX_R> g{}, z_new{}, g_new{};
    double f_cur = eval_phi_grad(d, cm, z, g);
    if (!std::isfinite(f_cur)) {
        z.fill(0.0);
        f_cur = eval_phi_grad(d, cm, z, g);
    }
    if (f_cur < early_stop) return f_cur;

    double max_neg = 0.0;
    for (int r = 0; r < cm.R; ++r) max_neg = std::max(max_neg, -g[r]);
    double step = (max_neg > 1e-9) ? std::clamp(0.5 / max_neg, 1e-3, 10.0) : 0.5;

    for (int iter = 0; iter < max_iter; ++iter) {
        double pg = 0.0;
        for (int r = 0; r < cm.R; ++r) {
            double p = z[r] - std::max(0.0, z[r] - g[r]);
            pg = std::max(pg, std::abs(p));
        }
        if (pg < pg_tol) break;

        double tau = 1.0;
        double f_new = INF;
        bool accepted = false;
        for (int ls = 0; ls < 30; ++ls) {
            double gd = 0.0;
            for (int r = 0; r < cm.R; ++r) {
                double nr = std::max(0.0, z[r] - tau * step * g[r]);
                z_new[r] = nr;
                gd += g[r] * (nr - z[r]);
            }
            f_new = eval_phi_only(d, cm, z_new);
            if (std::isfinite(f_new) && f_new <= f_cur + 1e-4 * gd) {
                accepted = true;
                break;
            }
            tau *= 0.5;
        }
        if (!accepted) {
            if (step > 1e-4) {
                step = 1e-4;
                continue;
            }
            break;
        }

        double f_check = eval_phi_grad(d, cm, z_new, g_new);
        if (!std::isfinite(f_check)) break;

        double ss = 0.0, sw = 0.0, ww = 0.0;
        for (int r = 0; r < cm.R; ++r) {
            double sr = z_new[r] - z[r];
            double wr = g_new[r] - g[r];
            ss += sr * sr;
            sw += sr * wr;
            ww += wr * wr;
        }
        if (sw > 1e-18) {
            double bb = (iter % 2 == 0) ? (ss / sw) : (sw / std::max(ww, 1e-18));
            step = std::clamp(bb, 1e-5, 1e3);
        } else {
            step = 1.0;
        }

        double prev_f = f_cur;
        z = z_new;
        g = g_new;
        f_cur = f_check;
        if (f_cur < early_stop) break;
        if (iter > 10 && (prev_f - f_cur) < 1e-12 && pg < 1e-5) break;
    }
    return f_cur;
}

// ---------- 5. Branch-and-bound certifier over continuous R_10 ----------

enum class CertStatus { CERTIFIED, UNCERTIFIABLE, LIMIT };

struct CertResult {
    CertStatus status = CertStatus::LIMIT;
    uint64_t leaves = 0;
    uint64_t nodes = 0;
    int max_depth = 0;
    double max_leaf_bound = 0.0;
    double witness_bound = 0.0;
    double seconds = 0.0;
};

struct StackItem {
    Box10 box;
    std::array<double, MAX_R> z;
    int depth;
};

CertResult certify_R10(int mode, double threshold, uint64_t max_leaves, double time_limit_sec) {
    auto t0 = std::chrono::steady_clock::now();
    ConstraintMatrix cm = build_matrix(mode);
    CertResult res;

    // Exact partition of R_10 into {m_6 <= 4} and {m_6 >= 4} (1-indexed m_6 = index 5),
    // aligning with the activation threshold a_6 <= 1/4 of the 6-label bound.
    Box10 b_low, b_high;
    b_low.lo.fill(2.0);
    b_low.hi.fill(12.0);
    b_low.hi[5] = 4.0;
    propagate(b_low);

    b_high.lo.fill(2.0);
    b_high.hi.fill(12.0);
    b_high.lo[5] = 4.0;
    propagate(b_high);

    std::array<double, MAX_R> z0{};
    z0.fill(0.0);

    std::vector<StackItem> st;
    st.reserve(256);
    st.push_back({b_high, z0, 1});
    st.push_back({b_low, z0, 1});

    while (!st.empty()) {
        StackItem cur = st.back();
        st.pop_back();
        ++res.nodes;
        if (cur.depth > res.max_depth) res.max_depth = cur.depth;

        if ((res.nodes & 255) == 0) {
            double elapsed = std::chrono::duration<double>(
                std::chrono::steady_clock::now() - t0).count();
            if (elapsed >= time_limit_sec) {
                res.status = CertStatus::LIMIT;
                res.seconds = elapsed;
                return res;
            }
        }

        BoxData bd = build_box_data(cur.box, mode, cm);

        // 1. Fast warm-start check
        double f_warm = quick_eval_warm(bd, cm, cur.z);
        if (f_warm < threshold - 1e-6) {
            double rig = rigorous_eval(bd, cm, cur.z);
            if (rig < threshold) {
                ++res.leaves;
                res.max_leaf_bound = std::max(res.max_leaf_bound, rig);
                continue;
            }
        }

        // 2. Optimize dual vector z >= 0
        double f_opt = optimize_spg(bd, cm, cur.z, threshold - 2e-5, 80, 1e-8);
        if (f_opt < threshold) {
            double rig = rigorous_eval(bd, cm, cur.z);
            if (rig < threshold) {
                ++res.leaves;
                res.max_leaf_bound = std::max(res.max_leaf_bound, rig);
                continue;
            }
        }

        // 3. Tiny-box uncertifiable check (rejects shifted threshold cleanly and fast)
        double max_w = box_max_width(cur.box);
        if (max_w < 1e-6) {
            f_opt = optimize_spg(bd, cm, cur.z, threshold - 1e-9, 250, 1e-11);
            double rig = rigorous_eval(bd, cm, cur.z);
            if (rig < threshold) {
                ++res.leaves;
                res.max_leaf_bound = std::max(res.max_leaf_bound, rig);
                continue;
            }
            res.status = CertStatus::UNCERTIFIABLE;
            res.witness_bound = rig;
            res.seconds = std::chrono::duration<double>(
                std::chrono::steady_clock::now() - t0).count();
            return res;
        }

        if (res.leaves >= max_leaves) {
            res.status = CertStatus::LIMIT;
            res.seconds = std::chrono::duration<double>(
                std::chrono::steady_clock::now() - t0).count();
            return res;
        }

        // 4. Strong branching using warm-start dual vector cur.z
        int best_i = -1;
        double best_max = INF;
        double best_sum = INF;
        Box10 best_L, best_R;
        double best_fL = INF, best_fR = INF;

        int widest_i = -1;
        double widest_w = -1.0;

        for (int i = 0; i < 10; ++i) {
            double w = cur.box.hi[i] - cur.box.lo[i];
            if (w > widest_w) {
                widest_w = w;
                widest_i = i;
            }
            if (w <= 1e-11) continue;
            double mid = 0.5 * (cur.box.lo[i] + cur.box.hi[i]);
            if (!(cur.box.lo[i] < mid && mid < cur.box.hi[i])) continue;

            Box10 L = cur.box, R = cur.box;
            L.hi[i] = mid;
            R.lo[i] = mid;
            if (!propagate(L) || !propagate(R)) continue;

            BoxData bdL = build_box_data(L, mode, cm);
            BoxData bdR = build_box_data(R, mode, cm);
            double fL = quick_eval_warm(bdL, cm, cur.z);
            double fR = quick_eval_warm(bdR, cm, cur.z);
            double mx = std::max(fL, fR);
            double sm = fL + fR;
            if (mx < best_max - 1e-12 || (std::abs(mx - best_max) <= 1e-12 && sm < best_sum)) {
                best_max = mx;
                best_sum = sm;
                best_i = i;
                best_L = L;
                best_R = R;
                best_fL = fL;
                best_fR = fR;
            }
        }

        // Fallback to widest coordinate if warm-start strong branching sees no progress
        if (best_i < 0 || best_max >= f_opt - 1e-7) {
            int i = widest_i;
            double mid = 0.5 * (cur.box.lo[i] + cur.box.hi[i]);
            best_L = cur.box;
            best_R = cur.box;
            best_L.hi[i] = mid;
            best_R.lo[i] = mid;
            propagate(best_L);
            propagate(best_R);
            best_fL = quick_eval_warm(build_box_data(best_L, mode, cm), cm, cur.z);
            best_fR = quick_eval_warm(build_box_data(best_R, mode, cm), cm, cur.z);
        }

        // Push easier child first so DFS explores the harder child first
        if (best_fL >= best_fR) {
            st.push_back({best_R, cur.z, cur.depth + 1});
            st.push_back({best_L, cur.z, cur.depth + 1});
        } else {
            st.push_back({best_L, cur.z, cur.depth + 1});
            st.push_back({best_R, cur.z, cur.depth + 1});
        }
    }

    res.status = CertStatus::CERTIFIED;
    res.seconds = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - t0).count();
    return res;
}

} // namespace

int main() {
    // 1. Lower bound check: 14 signed standard basis vectors in l_1^7
    std::vector<std::array<double, 7>> basis14;
    for (int a = 0; a < 7; ++a) {
        std::array<double, 7> p{}, m{};
        p[a] = 1.0;
        m[a] = -1.0;
        basis14.push_back(p);
        basis14.push_back(m);
    }
    EquilResult lb = check_equilateral_l1_7(basis14);

    // 2. Negative controls on equilateral checker
    auto corrupted15 = basis14;
    corrupted15.push_back({0, 0, 0, 0, 0, 0, 0});
    EquilResult neg15 = check_equilateral_l1_7(corrupted15);

    auto corrupted14 = basis14;
    corrupted14[0][0] = 1.01;
    EquilResult neg14 = check_equilateral_l1_7(corrupted14);

    // 3. Negative control on branch-and-bound certifier: shifted threshold 13.50 (< 14.0)
    CertResult neg_thresh = certify_R10(/*mode=*/0, /*threshold=*/13.50,
                                        /*max_leaves=*/200000, /*time_limit_sec=*/30.0);

    // 4. Independent upper-bound certification for all m <= 10 owners (Theorem 5.1)
    CertResult c2 = certify_R10(/*mode=*/1, /*threshold=*/14.0,
                                /*max_leaves=*/1500000, /*time_limit_sec=*/120.0);
    CertResult c1 = certify_R10(/*mode=*/0, /*threshold=*/14.0,
                                /*max_leaves=*/3000000, /*time_limit_sec=*/330.0);

    std::cout << std::fixed << std::setprecision(9);
    std::cout << "Lower bound (14 signed basis vectors): ok=" << lb.ok
              << " pairs=" << lb.pairs << " d=[" << lb.min_d << "," << lb.max_d << "]\n";
    std::cout << "Neg control 1 (15 pts with origin): ok=" << neg15.ok
              << " d=[" << neg15.min_d << "," << neg15.max_d << "]\n";
    std::cout << "Neg control 2 (perturbed 14 pts): ok=" << neg14.ok
              << " d=[" << neg14.min_d << "," << neg14.max_d << "]\n";
    std::cout << "Neg control 3 (Case 1 shifted threshold 13.50): status="
              << (neg_thresh.status == CertStatus::UNCERTIFIABLE ? "REJECTED"
                  : (neg_thresh.status == CertStatus::CERTIFIED ? "ACCEPTED" : "LIMIT"))
              << " nodes=" << neg_thresh.nodes
              << " witness_bound=" << neg_thresh.witness_bound
              << " sec=" << neg_thresh.seconds << "\n";
    std::cout << "Case 2 (Exhibit 17, m=10 on 5 axes, threshold 14.0): status="
              << (c2.status == CertStatus::CERTIFIED ? "CERTIFIED"
                  : (c2.status == CertStatus::UNCERTIFIABLE ? "UNCERTIFIABLE" : "LIMIT"))
              << " leaves=" << c2.leaves << " max_leaf=" << c2.max_leaf_bound
              << " depth=" << c2.max_depth << " sec=" << c2.seconds << "\n";
    std::cout << "Case 1 (Exhibit 16, m<=10 general, threshold 14.0): status="
              << (c1.status == CertStatus::CERTIFIED ? "CERTIFIED"
                  : (c1.status == CertStatus::UNCERTIFIABLE ? "UNCERTIFIABLE" : "LIMIT"))
              << " leaves=" << c1.leaves << " max_leaf=" << c1.max_leaf_bound
              << " depth=" << c1.max_depth << " sec=" << c1.seconds << "\n";

    bool controls_rejected = (!neg15.ok) && (!neg14.ok) &&
                             (neg_thresh.status == CertStatus::UNCERTIFIABLE);
    bool m_le_10_certified = (c1.status == CertStatus::CERTIFIED) &&
                             (c2.status == CertStatus::CERTIFIED);
    bool any_failed = (!lb.ok) ||
                      (c1.status == CertStatus::UNCERTIFIABLE) ||
                      (c2.status == CertStatus::UNCERTIFIABLE);

    std::string result_str = any_failed ? "FAILS" : "PART";
    std::string control_str = controls_rejected ? "REJECTED" : "ACCEPTED";

    std::ostringstream checked, not_checked, numbers;
    checked << "Lower bound e(l_1^7) >= 14 (14 signed basis vectors, 91 pairs at l_1-distance 2)";
    if (m_le_10_certified) {
        checked << " and upper bound e(l_1^7) <= 14 for all 15-point configurations with m <= 10 owners "
                << "(Theorem 5.1: Case 1 / Exhibit 16 and Case 2 / Exhibit 17 certified over all of R_10 "
                << "via outward-rounded interval arithmetic)";
        not_checked << "Upper bound for 15-point configurations with m in {11, 12, 13, 14} owners "
                    << "(Tier 1 and Tier 2 certificate archives not attached in ./paper)";
    } else {
        checked << "; attempted m <= 10 upper bound (Case 1 status=" << int(c1.status)
                << ", Case 2 status=" << int(c2.status) << ")";
        not_checked << "Unclosed portion of m <= 10 (if any) and all m in {11, 12, 13, 14} owners";
    }

    numbers << std::fixed << std::setprecision(9)
            << "lb_pts=14, lb_dist=" << lb.min_d
            << ", case1_leaves=" << c1.leaves << ", case1_max=" << c1.max_leaf_bound
            << ", case1_sec=" << std::setprecision(2) << c1.seconds
            << ", case2_leaves=" << c2.leaves << ", case2_max=" << std::setprecision(9) << c2.max_leaf_bound
            << ", case2_sec=" << std::setprecision(2) << c2.seconds
            << ", neg_thresh_witness=" << std::setprecision(6) << neg_thresh.witness_bound;

    std::cout << "{\"result\": \"" << result_str
              << "\", \"checked\": \"" << checked.str()
              << "\", \"not_checked\": \"" << not_checked.str()
              << "\", \"control\": \"" << control_str
              << "\", \"numbers\": \"" << numbers.str() << "\"}\n";
    return 0;
}
