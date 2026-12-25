#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

static int64_t isqrt64(int64_t n) {
    if (n <= 0) return 0;
    int64_t r = static_cast<int64_t>(std::sqrt(static_cast<long double>(n)));
    if (r < 1) r = 1;
    while ((r + 1) <= n / (r + 1)) ++r;
    while (r > 0 && r > n / r) --r;
    return r;
}

static int64_t need_edges(int N) {
    int64_t total = static_cast<int64_t>(N) * (N - 1) / 2;
    return (total + 2) / 3; // ceil(binom(N, 2) / 3)
}

// Appendix A.4 (LEVELS): C_6-free starting bound from 5a^2 - 11a - 12(M-1) <= 0
static int64_t P6_bound(int M) {
    if (M <= 0) return 0;
    int64_t m = M;
    int64_t disc = m * m * (240 * m - 119);
    int64_t cap = (11 * m + isqrt64(disc)) / 20;
    int64_t complete = m * (m - 1) / 2;
    return std::min(cap, complete);
}

// Appendix A.3 (EVEN14): C_8-free starting bound from 6a^2 - 22a - 24(M-1) <= 0
static int64_t bound8(int M) {
    if (M <= 0) return 0;
    int64_t m = M;
    int64_t disc = m * m * (144 * m - 23);
    int64_t cap = (11 * m + isqrt64(disc)) / 12;
    int64_t complete = m * (m - 1) / 2;
    return std::min(cap, complete);
}

// Appendix A.4 (LEVELS): exact unpruned order induction for n = 8, 10, 12
static std::vector<int64_t> compute_levels_step(int n, int maxM, const std::vector<int64_t>& P_prev) {
    std::vector<int64_t> P(maxM + 1, 0);
    int l = n - 2;
    int half = l / 2;
    int64_t cl2 = static_cast<int64_t>(l) * (l - 1) / 2;
    int64_t const_term = cl2 - (l - 4);

    for (int M = 0; M <= maxM; ++M) {
        int64_t complete = static_cast<int64_t>(M) * (M - 1) / 2;
        if (M < n) {
            P[M] = complete;
            continue;
        }
        int m = M - l;

        // Branch 1: C_l-free
        int64_t best = P_prev[M];

        // Branch 2: near-complete case q <= l - 5, eq. (3)
        int64_t nc = P[m - 1] + l + m - 1;
        for (int u = 0; u <= m; ++u) {
            int64_t v = P[u] + 2 * m - u;
            if (v > nc) nc = v;
        }
        if (cl2 + nc > best) best = cl2 + nc;

        // Branch 3: general case q >= l - 4, eq. (2)
        int H[16];
        int64_t lm = static_cast<int64_t>(l) * m;

        auto eval_profile = [&](int K, int64_t A) {
            int z = m - H[0];
            int h = H[1];
            int s = m - z - h; // = H_1 - H_2
            int64_t B = P[z] + static_cast<int64_t>(z) * s;
            int64_t zh = static_cast<int64_t>(z) * h;
            int64_t E_max = P[m];
            int64_t S = 0;
            for (int r = 0; r <= K - 1; ++r) {
                if (r >= 1) {
                    S += P[m - H[r]];
                    int64_t b0 = (lm - A + S) / r;
                    if (b0 < E_max) E_max = b0;
                }
                int64_t b1 = (lm - A + B + S) / (r + 1);
                if (b1 < E_max) E_max = b1;
                int64_t b2 = (lm - A + 2 * B + zh + S) / (r + 2);
                if (b2 < E_max) E_max = b2;
            }
            if (E_max >= 0) {
                int64_t val = const_term + E_max + A;
                if (val > best) best = val;
            }
        };

        auto rec = [&](auto&& self, int idx, int c, int hi, int lo, int K, int64_t sum_so_far, int tail_sum) -> void {
            if (idx == c) {
                eval_profile(K, sum_so_far + tail_sum);
                return;
            }
            for (int v = lo; v <= hi; ++v) {
                H[idx] = v;
                self(self, idx + 1, c, v, lo, K, sum_so_far + v, tail_sum);
            }
        };

        // Ordinary profiles: b = 1 sentinel, c = l/2, H_i in [0, m]
        rec(rec, 0, half, m, 0, half, 0, 0);

        // Exceptional profiles: l/2 < b <= l, c = l + 1 - b, H_i in [1, m], tail b - c ones
        for (int b = half + 1; b <= l; ++b) {
            int c = l + 1 - b;
            for (int t = c; t < b; ++t) H[t] = 1;
            rec(rec, 0, c, m, 1, b, 0, b - c);
        }

        P[M] = std::min(best, complete);
    }
    return P;
}

// Appendix A.3 (EVEN14): exact rational contact recurrence with common denominator z(T+z)
static std::vector<int64_t> compute_even14(int n, int maxM, bool sharper) {
    std::vector<int64_t> P(maxM + 1, 0);
    P[0] = 0;
    for (int M = 1; M <= maxM; ++M) {
        int64_t best = bound8(M);
        int l_max = std::min(M, n - 2);
        for (int l = 8; l <= l_max; l += 2) {
            int m = M - l;
            int h = l / 2;
            int64_t z = std::max(m, 1);
            int64_t T = std::max(static_cast<int64_t>(h - 1) * z, P[m]);
            int64_t D = z * (T + z);

            int64_t R_z = 0;
            for (int u = 0; u <= m; ++u) {
                int64_t val = z * P[u] + T * (m - u);
                if (val > R_z) R_z = val;
            }
            int64_t R_D = R_z * (T + z);

            auto cost_D = [&](int b, int c) -> int64_t {
                int i = (b > 1) ? 1 : 0;
                int64_t best_c = -1;
                int64_t exc_term = T * std::max<int64_t>(0, static_cast<int64_t>(b - 1) * z - T);
                int64_t base_wt = (static_cast<int64_t>(l) * z + T) * m;
                for (int j = 0; j <= m - i; ++j) {
                    int64_t raw_D = (static_cast<int64_t>(m) + static_cast<int64_t>(c - 1) * j + (b - 1)) * D;
                    int64_t wt_D = z * (base_wt - T * (j + i)) + exc_term;
                    int64_t cur = std::min(raw_D, wt_D);
                    if (cur > best_c) best_c = cur;
                }
                return best_c;
            };

            int64_t A_D = 0;
            int64_t F_D = 0;
            if (!sharper) {
                // Eq. (3) and (4)
                A_D = z * (static_cast<int64_t>(l) * z + T) * m
                    + T * std::max<int64_t>(0, static_cast<int64_t>(l - 2) * z - T);
                F_D = std::min(A_D, std::max(A_D - static_cast<int64_t>(l - 4) * D,
                                             static_cast<int64_t>(m + l - 1) * D));
            } else {
                // Sharper variant (used for n = 14, 16)
                A_D = cost_D(1, h);
                if (m > 0) {
                    for (int b = h + 1; b <= l; ++b) {
                        A_D = std::max(A_D, cost_D(b, l + 1 - b));
                    }
                }
                if (l < 12) {
                    F_D = std::min(A_D, std::max(A_D - static_cast<int64_t>(l - 4) * D,
                                                 static_cast<int64_t>(m + l - 1) * D));
                } else {
                    int64_t S_D = cost_D(1, 4);
                    if (m > 0) {
                        for (int b = 5; b <= l; ++b) {
                            S_D = std::max(S_D, cost_D(b, std::min(3, l + 1 - b)));
                        }
                    }
                    int64_t inner = std::max(A_D - static_cast<int64_t>(l + 1) * D,
                                             std::max(S_D - static_cast<int64_t>(l - 4) * D,
                                                      static_cast<int64_t>(m + l - 1) * D));
                    F_D = std::min(A_D, inner);
                }
            }

            int64_t cand = static_cast<int64_t>(l) * (l - 1) / 2 + (R_D + F_D) / D;
            if (cand > best) best = cand;
        }
        int64_t complete = static_cast<int64_t>(M) * (M - 1) / 2;
        P[M] = std::min(best, complete);
    }
    return P;
}

// Section 3.1: Exhaustive check of signed-price weighted-path bound and pivot-deletion
// invariant over all 64 labelled 4-vertex graphs x 256 weightings in {0,1,2,3}^4.
static bool check_signed_price_4v(int rhs_factor, int& cases_checked) {
    static const int edges_u[6] = {0, 0, 0, 1, 1, 2};
    static const int edges_v[6] = {1, 2, 3, 2, 3, 3};
    cases_checked = 0;

    auto max_path_price = [](const int cur_adj[4][4], const int64_t b[4], const int64_t e[4][4]) -> int64_t {
        int64_t best = 2 * b[0];
        for (int s = 0; s < 4; ++s) {
            if (2 * b[s] > best) best = 2 * b[s];
            auto dfs = [&](auto&& self, int start, int cur, int mask, int64_t edge_sum) -> void {
                for (int nxt = 0; nxt < 4; ++nxt) {
                    if (cur_adj[cur][nxt] && !(mask & (1 << nxt))) {
                        int64_t ns = edge_sum + e[cur][nxt];
                        int64_t p = b[start] + b[nxt] + ns;
                        if (p > best) best = p;
                        self(self, start, nxt, mask | (1 << nxt), ns);
                    }
                }
            };
            dfs(dfs, s, s, 1 << s, 0);
        }
        return best;
    };

    auto total_signed = [](const int cur_adj[4][4], const int64_t b[4], const int64_t e[4][4]) -> int64_t {
        int64_t sum = 0;
        for (int x = 0; x < 4; ++x) sum += 2 * b[x];
        for (int x = 0; x < 4; ++x)
            for (int y = x + 1; y < 4; ++y)
                if (cur_adj[x][y]) sum += 2 * e[x][y];
        return sum;
    };

    auto pivot = [](int v, const int cur_adj[4][4], int64_t b[4], int64_t e[4][4], int64_t& D) {
        int64_t g[4] = {0, 0, 0, 0};
        for (int x = 0; x < 4; ++x) {
            if (cur_adj[v][x]) {
                int64_t val = b[v] + e[v][x] - b[x];
                g[x] = val > 0 ? val : 0;
            }
        }
        for (int x = 0; x < 4; ++x) b[x] = 2 * b[x] + g[x];
        for (int x = 0; x < 4; ++x) {
            for (int y = x + 1; y < 4; ++y) {
                if (cur_adj[x][y]) {
                    int64_t ne = 2 * e[x][y];
                    if (x == v) ne -= g[y];
                    else if (y == v) ne -= g[x];
                    e[x][y] = e[y][x] = ne;
                }
            }
        }
        D *= 2;
    };

    for (int gmask = 0; gmask < 64; ++gmask) {
        int adj[4][4] = {};
        int deg[4] = {};
        for (int i = 0; i < 6; ++i) {
            if (gmask & (1 << i)) {
                int u = edges_u[i], v = edges_v[i];
                adj[u][v] = adj[v][u] = 1;
                ++deg[u];
                ++deg[v];
            }
        }
        for (int wcode = 0; wcode < 256; ++wcode) {
            int64_t w[4] = {
                (wcode) & 3,
                (wcode >> 2) & 3,
                (wcode >> 4) & 3,
                (wcode >> 6) & 3
            };
            // Max weight of a simple path (including singletons)
            int64_t L = 0;
            for (int s = 0; s < 4; ++s) {
                auto dfs_w = [&](auto&& self, int cur, int mask, int64_t cur_w) -> void {
                    if (cur_w > L) L = cur_w;
                    for (int nxt = 0; nxt < 4; ++nxt) {
                        if (adj[cur][nxt] && !(mask & (1 << nxt))) {
                            self(self, nxt, mask | (1 << nxt), cur_w + w[nxt]);
                        }
                    }
                };
                dfs_w(dfs_w, s, 1 << s, w[s]);
            }
            int64_t lhs = 0;
            for (int x = 0; x < 4; ++x) lhs += w[x] * (1 + deg[x]);
            if (lhs > static_cast<int64_t>(rhs_factor) * L) {
                return false;
            }

            // Verify the signed-price double-pivot edge-deletion reduction
            if (rhs_factor == 4) {
                int cur_adj[4][4];
                int64_t b[4];
                int64_t e[4][4] = {};
                for (int x = 0; x < 4; ++x) {
                    b[x] = w[x];
                    for (int y = 0; y < 4; ++y) {
                        cur_adj[x][y] = adj[x][y];
                        if (adj[x][y]) e[x][y] = w[x] + w[y];
                    }
                }
                int64_t D = 2 * L;
                if (max_path_price(cur_adj, b, e) > D) return false;

                for (int i = 0; i < 6; ++i) {
                    int u = edges_u[i], v = edges_v[i];
                    if (!cur_adj[u][v]) continue;
                    int64_t old_tot = total_signed(cur_adj, b, e);
                    pivot(u, cur_adj, b, e, D);
                    if (total_signed(cur_adj, b, e) != 2 * old_tot) return false;
                    if (max_path_price(cur_adj, b, e) > D) return false;
                    pivot(v, cur_adj, b, e, D);
                    if (total_signed(cur_adj, b, e) != 4 * old_tot) return false;
                    if (max_path_price(cur_adj, b, e) > D) return false;
                    if (e[u][v] > 0) return false;
                    cur_adj[u][v] = cur_adj[v][u] = 0;
                    if (total_signed(cur_adj, b, e) < 4 * old_tot) return false;
                    if (max_path_price(cur_adj, b, e) > D) return false;
                }
                if (total_signed(cur_adj, b, e) > 4 * D) return false;
            }
            ++cases_checked;
        }
    }
    return true;
}

int main() {
    // 1. LEVELS (Appendix A.4): n = 8, 10, 12 on M = 0..45
    const int maxM_levels = 45;
    std::vector<int64_t> P6(maxM_levels + 1, 0);
    for (int M = 0; M <= maxM_levels; ++M) P6[M] = P6_bound(M);
    std::vector<int64_t> P8  = compute_levels_step(8,  maxM_levels, P6);
    std::vector<int64_t> P10 = compute_levels_step(10, maxM_levels, P8);
    std::vector<int64_t> P12 = compute_levels_step(12, maxM_levels, P10);

    std::cout << "[LEVELS] P8(37)=" << P8[37]
              << " P10(37)=" << P10[37] << " (need " << need_edges(37) << ")"
              << " P10(45)=" << P10[45]
              << " P12(45)=" << P12[45] << " (need " << need_edges(45) << ")\n";

    bool all_even_ok = true;
    int64_t min_margin = (1LL << 60);
    int min_margin_n = -1;

    auto record_even = [&](int n, int64_t cap, int64_t need) {
        int64_t margin = need - cap;
        if (margin < min_margin) {
            min_margin = margin;
            min_margin_n = n;
        }
        if (cap >= need) all_even_ok = false;
    };

    record_even(10, P10[37], need_edges(37));
    record_even(12, P12[45], need_edges(45));

    // 2. EVEN14 (Appendix A.3): all even 14 <= n <= 48 on M = 0..4n-3
    int64_t p14_53 = -1, p16_61 = -1, p18_69 = -1, p48_189 = -1;
    for (int n = 14; n <= 48; n += 2) {
        int N = 4 * n - 3;
        bool sharper = (n == 14 || n == 16);
        std::vector<int64_t> P = compute_even14(n, N, sharper);
        int64_t cap = P[N];
        int64_t need = need_edges(N);
        record_even(n, cap, need);
        if (n == 14) p14_53 = cap;
        if (n == 16) p16_61 = cap;
        if (n == 18) p18_69 = cap;
        if (n == 48) p48_189 = cap;
        std::cout << "[EVEN14] n=" << n << " N=" << N
                  << " P(N)=" << cap << " need=" << need
                  << " margin=" << (need - cap)
                  << (cap < need ? " PASS\n" : " FAIL\n");
    }

    // Check exact agreement with all 7 benchmark numbers printed in LEVELS and EVEN14
    bool paper_vals_ok =
        (P8[37] == 211) &&
        (P10[37] == 220) &&
        (P10[45] == 299) &&
        (P12[45] == 316) &&
        (p14_53 == 459) &&
        (p16_61 == 592) &&
        (p18_69 == 779);

    if (!paper_vals_ok) {
        std::cout << "[MISMATCH] Computed benchmark values differ from paper text!\n";
    }

    // 3. Signed-price weighted-path inequality & pivot reduction on all 4-vertex graphs
    int sp_cases = 0;
    bool sp_ok = check_signed_price_4v(4, sp_cases);
    std::cout << "[SIGNED-PRICE] 4-vertex cases=" << sp_cases
              << " ok=" << (sp_ok ? "true" : "false") << "\n";

    // 4. NEGATIVE CONTROLS using the exact same checking procedures
    // Control A: EVEN14 recurrence shifted down to n = 12 (N = 45, need = 330)
    std::vector<int64_t> ctrl_even14_n12 = compute_even14(12, 45, true);
    int64_t ctrlA_cap = ctrl_even14_n12[45];
    int64_t ctrlA_need = need_edges(45);
    bool ctrlA_rejected = (ctrlA_cap >= ctrlA_need);

    // Control B: LEVELS bound for n = 10 shifted down to N = 27 (need = 117)
    int64_t ctrlB_cap = P10[27];
    int64_t ctrlB_need = need_edges(27);
    bool ctrlB_rejected = (ctrlB_cap >= ctrlB_need);

    // Control C: Signed-price weighted-path checker with corrupted factor |V|-1 = 3
    int ctrlC_cases = 0;
    bool ctrlC_rejected = !check_signed_price_4v(3, ctrlC_cases);

    std::cout << "[CONTROL A] EVEN14 at n=12, N=45: P=" << ctrlA_cap
              << " vs need=" << ctrlA_need << " -> " << (ctrlA_rejected ? "REJECTED" : "ACCEPTED") << "\n";
    std::cout << "[CONTROL B] LEVELS at n=10, N=27: P=" << ctrlB_cap
              << " vs need=" << ctrlB_need << " -> " << (ctrlB_rejected ? "REJECTED" : "ACCEPTED") << "\n";
    std::cout << "[CONTROL C] Signed-price factor=3: -> " << (ctrlC_rejected ? "REJECTED" : "ACCEPTED") << "\n";

    bool all_controls_rejected = ctrlA_rejected && ctrlB_rejected && ctrlC_rejected;
    bool holds = all_even_ok && paper_vals_ok && sp_ok;

    std::ostringstream nums;
    nums << "P8(37)=" << P8[37]
         << ", P10(37)=" << P10[37] << "<" << need_edges(37)
         << ", P10(45)=" << P10[45]
         << ", P12(45)=" << P12[45] << "<" << need_edges(45)
         << ", P14(53)=" << p14_53 << "<" << need_edges(53)
         << ", P16(61)=" << p16_61 << "<" << need_edges(61)
         << ", P18(69)=" << p18_69 << "<" << need_edges(69)
         << ", P48(189)=" << p48_189 << "<" << need_edges(189)
         << ", min_margin=" << min_margin << " at n=" << min_margin_n
         << ", signed_price_4v=" << sp_cases << "/16384"
         << ", ctrl_even14_n12=" << ctrlA_cap << ">=" << ctrlA_need
         << ", ctrl_levels_n10_N27=" << ctrlB_cap << ">=" << ctrlB_need;

    std::cout << "{\"result\": \"" << (holds ? "HOLDS" : "FAILS") << "\", "
              << "\"checked\": \"Exact integer contact recurrences LEVELS (n=8,10,12, M<=45) and EVEN14 (all even 14<=n<=48, M<=4n-3) against ceil(binom(4n-3,2)/3), all 7 printed benchmark values, and signed-price weighted-path + pivot-deletion invariant on all 16384 4-vertex weighted graphs\", "
              << "\"not_checked\": \"Analytic graph lemmas justifying the recurrences (shifted contacts, local Hamiltonian closure, C6/C8-free bounds, general-order signed-price induction), even n>=50, odd n>=9, and classical small orders n in {4,5,6,7,8}\", "
              << "\"control\": \"" << (all_controls_rejected ? "REJECTED" : "ACCEPTED") << "\", "
              << "\"numbers\": \"" << nums.str() << "\"}" << std::endl;

    return 0;
}
