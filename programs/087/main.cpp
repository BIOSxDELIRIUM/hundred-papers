// Independent C++20 verification of Theorem 1.2 (universal 3/4 T-gate contraction
// on Sigma_{t,t} \ S_t, tightness for t >= 4, 7/8 projector bound, and 7/10 at t=4),
// plus Lemma 2.1, Lemma 1.5 Gram shell counts N_d, and Theorem 1.4 CCZ/CS bounds.
// Compile: g++ -std=c++20 -O2 -Wall -Wextra verify.cpp -o verify

#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

namespace {

inline int msb(uint32_t x) {
    return 31 - std::countl_zero(x);
}

struct CheckConfig {
    int64_t bound_num = 3;
    int64_t bound_den = 4;
    int gate_level_m = 3;   // 3 => T_gate = diag(1, e^{i*pi/4}); 4 => R_4 = diag(1, e^{i*pi/8})
    bool check_tightness = true;
    bool check_ccz_cs = false;
    bool brute_ccz_crosscheck = false;
};

struct CheckResult {
    int t = 0;
    uint64_t total_subspaces = 0;
    uint64_t perm_subspaces = 0;
    uint64_t nonperm_subspaces = 0;
    std::array<uint64_t, 10> shell_counts{};

    uint64_t violations_quad = 0;
    uint64_t violations_perm_fixed = 0;
    uint64_t violations_bound = 0;
    uint64_t violations_proj = 0;
    uint64_t violations_subalg = 0;
    uint64_t violations_ccz = 0;
    uint64_t violations_cs = 0;
    uint64_t violations_cs_even = 0;
    uint64_t violations_brute_ccz = 0;

    int64_t max_abs_num = -1;
    int64_t min_signed_num = (1LL << 60);
    int64_t max_signed_num = -(1LL << 60);
    int64_t max_r4_norm2 = -1;
    uint64_t tight_t_count = 0;

    int64_t min_ccz_num = (1LL << 60);
    int64_t max_ccz_num = -(1LL << 60);
    uint64_t tight_ccz_count = 0;

    int64_t min_cs_num = (1LL << 60);
    int64_t max_cs_num = -(1LL << 60);
    uint64_t tight_cs_count = 0;

    bool count_matches_formula = false;
    bool shells_match_formula = false;
    bool tightness_ok = true;
    bool passed = false;
};

uint64_t factorial_u64(int t) {
    uint64_t f = 1;
    for (int i = 2; i <= t; ++i) f *= static_cast<uint64_t>(i);
    return f;
}

uint64_t expected_sigma_size(int t) {
    uint64_t prod = 1;
    for (int j = 0; j <= t - 2; ++j) {
        prod *= ((1ULL << j) + 1ULL);
    }
    return prod;
}

std::array<uint64_t, 10> expected_shell_counts(int t) {
    uint64_t qbinom[10][10] = {};
    for (int s = 0; s <= 9; ++s) {
        qbinom[s][0] = 1;
        qbinom[s][s] = 1;
        for (int d = 1; d < s; ++d) {
            qbinom[s][d] = (1ULL << d) * qbinom[s - 1][d] + qbinom[s - 1][d - 1];
        }
    }
    std::array<uint64_t, 10> nd{};
    for (int d = 0; d <= t - 1; ++d) {
        nd[d] = qbinom[t - 1][d] << (d * (d - 1) / 2);
    }
    return nd;
}

class Verifier {
public:
    Verifier(int t_in, const CheckConfig& cfg_in)
        : t(t_in),
          r(t_in - 1),
          mask_t((1u << t_in) - 1u),
          v_all((1u << (2 * t_in)) - 1u),
          cfg(cfg_in) {
        uint32_t vmax = 1u << (2 * t);
        quad_ok.assign(vmax, 0);
        q_val.assign(vmax, 0);
        re4.assign(vmax, 0);
        im4.assign(vmax, 0);
        is_wt11.assign(vmax, 0);
        is_diag.assign(vmax, 0);
        if (cfg.check_ccz_cs) {
            in_T.assign(vmax, 0);
            cs_even_ok.assign(vmax, 0);
            cs_half_bit.assign(vmax, 0);
        }

        for (uint32_t u = 0; u < vmax; ++u) {
            int wx = std::popcount(u & mask_t);
            int wy = std::popcount((u >> t) & mask_t);
            int diff = wx - wy;
            if (diff % 4 == 0) {
                quad_ok[u] = 1;
                int w = diff / 4;
                q_val[u] = static_cast<uint8_t>(w & 1);
                int r4 = w & 3;
                re4[u] = (r4 == 0) ? 1 : ((r4 == 2) ? -1 : 0);
                im4[u] = (r4 == 1) ? 1 : ((r4 == 3) ? -1 : 0);
            }
            is_wt11[u] = (wx == 1 && wy == 1) ? 1 : 0;
            is_diag[u] = ((u & mask_t) == ((u >> t) & mask_t)) ? 1 : 0;
            if (cfg.check_ccz_cs) {
                if ((diff & 1) == 0) {
                    cs_even_ok[u] = 1;
                    cs_half_bit[u] = static_cast<uint8_t>((diff / 2) & 1);
                }
            }
        }
        res.t = t;
    }

    CheckResult run() {
        elem[0] = 0;
        int init_q1 = q_val[0] + q_val[v_all];
        int init_wt11 = is_wt11[0] + is_wt11[v_all];
        int init_diag = is_diag[0] + is_diag[v_all];
        int init_bad = (!quad_ok[0]) + (!quad_ok[v_all]);

        if (r == 0) {
            visit_leaf(init_q1, init_wt11, init_diag, init_bad);
        } else {
            uint32_t half_space = 1u << (2 * t - 1);
            cand_buf[0].clear();
            for (uint32_t u = 1; u < half_space; ++u) {
                if (quad_ok[u]) cand_buf[0].push_back(u);
            }
            dfs(0, init_q1, init_wt11, init_diag, init_bad);
        }

        uint64_t exp_total = expected_sigma_size(t);
        uint64_t exp_perm = factorial_u64(t);
        auto exp_shells = expected_shell_counts(t);
        res.count_matches_formula =
            (res.total_subspaces == exp_total) && (res.perm_subspaces == exp_perm);
        res.shells_match_formula = true;
        for (int d = 0; d < t; ++d) {
            if (res.shell_counts[d] != exp_shells[d]) {
                res.shells_match_formula = false;
            }
        }

        if (cfg.check_tightness && t >= 4) {
            res.tightness_ok = (res.tight_t_count > 0);
            if (cfg.check_ccz_cs) {
                res.tightness_ok =
                    res.tightness_ok && (res.tight_ccz_count > 0) && (res.tight_cs_count > 0);
            }
        }

        res.passed = res.count_matches_formula &&
                     res.shells_match_formula &&
                     res.tightness_ok &&
                     res.violations_quad == 0 &&
                     res.violations_perm_fixed == 0 &&
                     res.violations_bound == 0 &&
                     res.violations_proj == 0 &&
                     res.violations_subalg == 0 &&
                     res.violations_ccz == 0 &&
                     res.violations_cs == 0 &&
                     res.violations_cs_even == 0 &&
                     res.violations_brute_ccz == 0;
        return res;
    }

private:
    int t;
    int r;
    uint32_t mask_t;
    uint32_t v_all;
    CheckConfig cfg;
    CheckResult res;

    std::vector<uint8_t> quad_ok;
    std::vector<uint8_t> q_val;
    std::vector<int8_t> re4;
    std::vector<int8_t> im4;
    std::vector<uint8_t> is_wt11;
    std::vector<uint8_t> is_diag;
    std::vector<uint8_t> in_T;
    std::vector<uint8_t> cs_even_ok;
    std::vector<uint8_t> cs_half_bit;

    std::array<std::vector<uint32_t>, 10> cand_buf;
    std::array<uint32_t, 256> elem{};
    std::array<uint32_t, 256> full_T{};

    void visit_leaf(int cnt_q1, int cnt_wt11, int cnt_diag, int bad_quad) {
        res.total_subspaces++;
        if (bad_quad != 0) res.violations_quad++;

        if (cnt_diag > 0 && (cnt_diag & (cnt_diag - 1)) == 0) {
            int dim_inter = std::countr_zero(static_cast<uint32_t>(cnt_diag));
            int d = t - dim_inter;
            if (d >= 0 && d < t) res.shell_counts[d]++;
        }

        bool is_perm = (cnt_wt11 == t);
        if (is_perm) {
            res.perm_subspaces++;
            if (cnt_q1 != 0) res.violations_perm_fixed++;
            return;
        }

        res.nonperm_subspaces++;
        int64_t den = 1LL << t;

        if (cfg.gate_level_m == 3) {
            int64_t num = den - 2LL * cnt_q1;
            int64_t abs_num = std::abs(num);
            if (abs_num > res.max_abs_num) res.max_abs_num = abs_num;
            if (num < res.min_signed_num) res.min_signed_num = num;
            if (num > res.max_signed_num) res.max_signed_num = num;

            if (abs_num * cfg.bound_den > cfg.bound_num * den) {
                res.violations_bound++;
            }
            if (abs_num * 4 == 3 * den) {
                res.tight_t_count++;
            }
            // Theorem 1.2 eq. (2): ||Pi_{<T_gate>} r(T)||_2^2 = (den + num)/(2*den) <= 7/8
            if (4 * (den + num) > 7 * den) {
                res.violations_proj++;
            }
        } else if (cfg.gate_level_m == 4) {
            int half = 1 << r;
            int64_t re = 0, im = 0;
            for (int m = 0; m < half; ++m) {
                uint32_t e = elem[m];
                uint32_t ec = e ^ v_all;
                re += re4[e] + re4[ec];
                im += im4[e] + im4[ec];
            }
            int64_t norm2 = re * re + im * im;
            if (norm2 > res.max_r4_norm2) res.max_r4_norm2 = norm2;
            if (norm2 * cfg.bound_den * cfg.bound_den >
                cfg.bound_num * cfg.bound_num * den * den) {
                res.violations_bound++;
            }
        }

        if (cfg.check_ccz_cs) {
            int M = 1 << t;
            int half = M >> 1;
            for (int m = 0; m < half; ++m) {
                uint32_t e = elem[m];
                uint32_t ec = e ^ v_all;
                full_T[m] = e;
                full_T[m + half] = ec;
                in_T[e] = 1;
                in_T[ec] = 1;
            }

            int64_t ccz_off = 0;
            int64_t cs_p1_off = 0;
            for (int a = 0; a < M; ++a) {
                uint32_t ua = full_T[a];
                for (int b = a + 1; b < M; ++b) {
                    uint32_t w = ua & full_T[b];
                    ccz_off += in_T[w];
                    if (!cs_even_ok[w]) res.violations_cs_even++;
                    cs_p1_off += cs_half_bit[w];
                }
            }

            int64_t M2 = static_cast<int64_t>(M) * M;
            int64_t ccz_num = M + 2 * ccz_off;          // out of M^2
            int64_t cs_num = M2 - 4 * cs_p1_off;        // out of M^2

            if (cfg.brute_ccz_crosscheck) {
                int64_t brute_sum = 0;
                for (int a = 0; a < M; ++a) {
                    uint32_t ua = full_T[a];
                    for (int b = 0; b < M; ++b) {
                        uint32_t uab = ua & full_T[b];
                        for (int c = 0; c < M; ++c) {
                            uint32_t w = uab & full_T[c];
                            brute_sum += (std::popcount(w) & 1) ? -1 : 1;
                        }
                    }
                }
                if (brute_sum != ccz_num * M) {
                    res.violations_brute_ccz++;
                }
            }

            for (int m = 0; m < M; ++m) {
                in_T[full_T[m]] = 0;
            }

            // Lemma 2.1: T not in S_t => omega_T not identically 0 => ccz_num < M^2
            if (ccz_num == M2) res.violations_subalg++;

            // Theorem 1.4(1): 0 < <r(T)^{otimes 3}, T_CCZ(r(T)^{otimes 3})> <= 11/32
            if (ccz_num < res.min_ccz_num) res.min_ccz_num = ccz_num;
            if (ccz_num > res.max_ccz_num) res.max_ccz_num = ccz_num;
            if (ccz_num <= 0 || 32 * ccz_num > 11 * M2) res.violations_ccz++;
            if (32 * ccz_num == 11 * M2) res.tight_ccz_count++;

            // Theorem 1.4(2): -1/4 < <r(T)^{otimes 2}, T_CS(r(T)^{otimes 2})> <= 7/16
            if (cs_num < res.min_cs_num) res.min_cs_num = cs_num;
            if (cs_num > res.max_cs_num) res.max_cs_num = cs_num;
            if (4 * cs_num <= -M2 || 16 * cs_num > 7 * M2) res.violations_cs++;
            if (16 * cs_num == 7 * M2) res.tight_cs_count++;
        }
    }

    void dfs(int depth, int cnt_q1, int cnt_wt11, int cnt_diag, int bad_quad) {
        const auto& cand = cand_buf[depth];
        int rem = r - depth;
        int max_msb = (2 * t - 2) - (rem - 1);
        int half = 1 << depth;

        for (size_t i = 0; i < cand.size(); ++i) {
            uint32_t u = cand[i];
            int p = msb(u);
            if (p > max_msb) break;

            if (depth + 1 < r) {
                auto& next_cand = cand_buf[depth + 1];
                next_cand.clear();
                uint32_t pbit = 1u << p;
                uint32_t next_msb_bits = 0;
                for (size_t j = i + 1; j < cand.size(); ++j) {
                    uint32_t v = cand[j];
                    int pv = msb(v);
                    if (pv <= p) continue;
                    if (v & pbit) continue;
                    if (std::popcount(v & u) & 1) continue;
                    next_cand.push_back(v);
                    next_msb_bits |= (1u << pv);
                }
                if (std::popcount(next_msb_bits) < rem - 1) continue;
            }

            int dq1 = 0, dwt11 = 0, ddiag = 0, dbad = 0;
            for (int m = 0; m < half; ++m) {
                uint32_t e = elem[m] ^ u;
                elem[m + half] = e;
                uint32_t ec = e ^ v_all;
                dq1 += q_val[e] + q_val[ec];
                dwt11 += is_wt11[e] + is_wt11[ec];
                ddiag += is_diag[e] + is_diag[ec];
                dbad += (!quad_ok[e]) + (!quad_ok[ec]);
            }

            if (depth + 1 == r) {
                visit_leaf(cnt_q1 + dq1, cnt_wt11 + dwt11, cnt_diag + ddiag, bad_quad + dbad);
            } else {
                dfs(depth + 1, cnt_q1 + dq1, cnt_wt11 + dwt11, cnt_diag + ddiag, bad_quad + dbad);
            }
        }
    }
};

// Direct Hilbert-Schmidt computation of ||Pi_{U(2)} r(T_4)||_2^2 = 7/10 in End((C^2)^{otimes 4})
bool verify_u2_projection_t4(double& out_val, int& out_comm_dim) {
    constexpr int DIM = 256;
    auto dot = [](const std::array<double, DIM>& a, const std::array<double, DIM>& b) {
        double s = 0.0;
        for (int i = 0; i < DIM; ++i) s += a[i] * b[i];
        return s;
    };

    std::array<double, DIM> rT4{};
    for (int x = 0; x < 16; ++x) {
        if ((std::popcount(static_cast<uint32_t>(x)) & 1) == 0) {
            rT4[x * 16 + x] = 0.25;
            rT4[(x ^ 15) * 16 + x] = 0.25;
        }
    }
    if (std::abs(dot(rT4, rT4) - 1.0) > 1e-12) return false;

    std::vector<std::array<double, DIM>> ortho;
    std::array<int, 4> p = {0, 1, 2, 3};
    do {
        std::array<double, DIM> v{};
        for (int y = 0; y < 16; ++y) {
            int x = 0;
            for (int b = 0; b < 4; ++b) {
                if ((y >> b) & 1) x |= (1 << p[b]);
            }
            v[x * 16 + y] = 0.25;
        }
        for (int pass = 0; pass < 2; ++pass) {
            for (const auto& q : ortho) {
                double d = dot(v, q);
                for (int i = 0; i < DIM; ++i) v[i] -= d * q[i];
            }
        }
        double nrm = std::sqrt(dot(v, v));
        if (nrm > 1e-10) {
            for (int i = 0; i < DIM; ++i) v[i] /= nrm;
            ortho.push_back(v);
        }
    } while (std::next_permutation(p.begin(), p.end()));

    out_comm_dim = static_cast<int>(ortho.size());
    double proj_sq = 0.0;
    for (const auto& q : ortho) {
        double d = dot(rT4, q);
        proj_sq += d * d;
    }
    out_val = proj_sq;
    return (out_comm_dim == 14) && (std::abs(proj_sq - 0.7) < 1e-12);
}

std::string reduce_frac(int64_t num, int64_t den) {
    int64_t g = std::gcd(std::abs(num), std::abs(den));
    return std::to_string(num / g) + "/" + std::to_string(den / g);
}

}  // namespace

int main() {
    bool all_passed = true;
    uint64_t grand_total_subspaces = 0;
    uint64_t grand_nonperm_subspaces = 0;

    std::ostringstream numbers;
    numbers << std::fixed << std::setprecision(6);

    std::cout << "=== Independent Verification of Theorem 1.2 (and Lemma 1.5, Lemma 2.1, Theorem 1.4) ===\n";

    // Main verification: exhaustive over Sigma_{t,t} for t = 1..8 (CCZ/CS for t = 1..7)
    for (int t = 1; t <= 8; ++t) {
        CheckConfig cfg;
        cfg.bound_num = 3;
        cfg.bound_den = 4;
        cfg.gate_level_m = 3;
        cfg.check_tightness = true;
        cfg.check_ccz_cs = (t <= 7);
        cfg.brute_ccz_crosscheck = (t == 4 || t == 5);

        Verifier ver(t, cfg);
        CheckResult r = ver.run();
        grand_total_subspaces += r.total_subspaces;
        grand_nonperm_subspaces += r.nonperm_subspaces;
        if (!r.passed) all_passed = false;

        int64_t den = 1LL << t;
        std::cout << "t=" << t
                  << " |Sigma|=" << r.total_subspaces
                  << " |S_t|=" << r.perm_subspaces
                  << " |barS|=" << r.nonperm_subspaces
                  << " shells_ok=" << (r.shells_match_formula ? "yes" : "NO");
        if (r.nonperm_subspaces > 0) {
            std::cout << " max|T|=" << reduce_frac(r.max_abs_num, den)
                      << " (tight_cnt=" << r.tight_t_count << ")";
            if (cfg.check_ccz_cs) {
                int64_t M2 = den * den;
                std::cout << " max_CCZ=" << reduce_frac(r.max_ccz_num, M2)
                          << " (tight=" << r.tight_ccz_count << ")"
                          << " CS=[" << reduce_frac(r.min_cs_num, M2)
                          << "," << reduce_frac(r.max_cs_num, M2) << "]"
                          << " (tight=" << r.tight_cs_count << ")";
            }
        }
        std::cout << " status=" << (r.passed ? "PASS" : "FAIL") << "\n";

        if (t == 4 || t == 7 || t == 8) {
            if (t > 4) numbers << "; ";
            numbers << "t=" << t << ": |Sigma|=" << r.total_subspaces
                    << ", max|T|=" << reduce_frac(r.max_abs_num, den)
                    << " (tight=" << r.tight_t_count << ")";
            if (cfg.check_ccz_cs) {
                int64_t M2 = den * den;
                numbers << ", max_CCZ=" << reduce_frac(r.max_ccz_num, M2)
                        << ", max_CS=" << reduce_frac(r.max_cs_num, M2);
            }
        }
    }

    // Direct Hilbert-Schmidt verification of ||Pi_{U(2)} r(T_4)||_2^2 = 7/10
    double u2_proj_sq = 0.0;
    int comm_dim = 0;
    bool u2_ok = verify_u2_projection_t4(u2_proj_sq, comm_dim);
    if (!u2_ok) all_passed = false;
    std::cout << "t=4 ||Pi_{U(2)} r(T_4)||_2^2 = " << std::setprecision(12) << u2_proj_sq
              << " (dim Comm_4(U(2))=" << comm_dim << ") status=" << (u2_ok ? "PASS" : "FAIL") << "\n";
    numbers << "; ||Pi_{U(2)} r(T_4)||_2^2=" << u2_proj_sq;

    // NEGATIVE CONTROLS using the exact same Verifier procedure:
    // Control 1: Shifted tighter bound 23/32 (< 3/4) at t = 4 (must be REJECTED)
    CheckConfig ctrl1_cfg;
    ctrl1_cfg.bound_num = 23;
    ctrl1_cfg.bound_den = 32;
    ctrl1_cfg.gate_level_m = 3;
    ctrl1_cfg.check_tightness = false;
    ctrl1_cfg.check_ccz_cs = false;
    Verifier ctrl1_ver(4, ctrl1_cfg);
    CheckResult ctrl1_res = ctrl1_ver.run();
    bool ctrl1_rejected = (!ctrl1_res.passed && ctrl1_res.violations_bound > 0);

    // Control 2: Corrupted/shifted gate R_4 = diag(1, e^{i*pi/8}) against 3/4 bound at t = 4 (must be REJECTED)
    CheckConfig ctrl2_cfg;
    ctrl2_cfg.bound_num = 3;
    ctrl2_cfg.bound_den = 4;
    ctrl2_cfg.gate_level_m = 4;
    ctrl2_cfg.check_tightness = false;
    ctrl2_cfg.check_ccz_cs = false;
    Verifier ctrl2_ver(4, ctrl2_cfg);
    CheckResult ctrl2_res = ctrl2_ver.run();
    bool ctrl2_rejected = (!ctrl2_res.passed && ctrl2_res.violations_bound > 0);

    std::cout << "Negative Control 1 (shifted bound 23/32 at t=4): violations="
              << ctrl1_res.violations_bound << " -> "
              << (ctrl1_rejected ? "REJECTED" : "ACCEPTED") << "\n";
    std::cout << "Negative Control 2 (shifted gate R_4 vs 3/4 at t=4): violations="
              << ctrl2_res.violations_bound << ", max|R_4|^2="
              << reduce_frac(ctrl2_res.max_r4_norm2, 256) << " -> "
              << (ctrl2_rejected ? "REJECTED" : "ACCEPTED") << "\n";

    bool controls_ok = ctrl1_rejected && ctrl2_rejected;
    numbers << "; total_Sigma_1..8=" << grand_total_subspaces
            << ", total_nonperm_1..8=" << grand_nonperm_subspaces
            << ", ctrl1_viol=" << ctrl1_res.violations_bound
            << ", ctrl2_viol=" << ctrl2_res.violations_bound;

    std::string final_result = all_passed ? "PART" : "FAILS";
    std::string final_control = controls_ok ? "REJECTED" : "ACCEPTED";

    std::cout << "{\"result\": \"" << final_result
              << "\", \"checked\": \"Exhaustive enumeration from Definition 1.1 of all Sigma_{t,t} for 1 <= t <= 8: T_gate 3/4 contraction bound, 7/8 projector bound, exact 3/4 tightness (4 <= t <= 8), and Lemma 1.5 Gram shell counts N_d; Lemma 2.1, CCZ (11/32), and CS (7/16) bounds for 1 <= t <= 7 (with brute-force triple-sum cross-check at t=4,5); and direct Hilbert-Schmidt ||Pi_{U(2)} r(T_4)||_2^2 = 7/10\", "
              << "\"not_checked\": \"t >= 9 for Theorem 1.2/Lemma 1.5, t >= 8 for Lemma 2.1/CCZ/CS, general V in U(2)\\\\Cl_1, C^{m-1}Z for m >= 4, constant-depth phase transitions, and odd-prime qudits\", "
              << "\"control\": \"" << final_control
              << "\", \"numbers\": \"" << numbers.str() << "\"}\n";
    return 0;
}
