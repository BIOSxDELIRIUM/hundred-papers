// Independent verification of the finite extremal claims (m=9 and m=18) in:
// "A Brualdi-Hoffman problem for connected graphs without a perfect matching"
// Compile: g++ -O2 -std=c++20 verify.cpp -o verify

#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <functional>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

struct Graph {
    int n = 0;
    uint32_t adj[18] = {};

    Graph() = default;
    explicit Graph(int n_) : n(n_) {
        for (int i = 0; i < 18; ++i) adj[i] = 0;
    }

    void add_edge(int u, int v) {
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }

    int num_edges() const {
        int s = 0;
        for (int i = 0; i < n; ++i) s += std::popcount(adj[i]);
        return s / 2;
    }
};

static bool is_connected(const uint32_t adj[], int n) {
    if (n <= 1) return true;
    uint32_t vis = 1u, q = 1u;
    while (q) {
        int u = std::countr_zero(q);
        q ^= (1u << u);
        uint32_t nxt = adj[u] & ~vis;
        vis |= nxt;
        q |= nxt;
    }
    return vis == ((1u << n) - 1u);
}

// Exact perfect matching test via bitmask DP (used for even n <= 10).
static bool has_perfect_matching(const uint32_t adj[], int n) {
    if (n % 2 != 0) return false;
    int8_t memo[1024];
    int full = (1 << n) - 1;
    std::fill(memo, memo + full + 1, int8_t(-1));
    memo[0] = 1;

    std::function<bool(int)> solve = [&](int mask) -> bool {
        if (memo[mask] != -1) return memo[mask] == 1;
        int i = std::countr_zero((uint32_t)mask);
        int rest = mask ^ (1 << i);
        uint32_t nbrs = adj[i] & (uint32_t)rest;
        while (nbrs) {
            int j = std::countr_zero(nbrs);
            nbrs ^= (1u << j);
            if (solve(rest ^ (1 << j))) {
                memo[mask] = 1;
                return true;
            }
        }
        memo[mask] = 0;
        return false;
    };
    return solve(full);
}

// Exact adjacency spectral radius via Jacobi symmetric eigenvalue algorithm.
static double jacobi_rho(const uint32_t adj[], int n) {
    if (n <= 1) return 0.0;
    double A[12][12];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            A[i][j] = ((adj[i] >> j) & 1u) ? 1.0 : 0.0;

    for (int sweep = 0; sweep < 200; ++sweep) {
        int p = 0, q = 1;
        double max_off = 0.0;
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                double v = std::abs(A[i][j]);
                if (v > max_off) {
                    max_off = v;
                    p = i;
                    q = j;
                }
            }
        }
        if (max_off < 1e-14) break;
        double apq = A[p][q];
        double tau = (A[q][q] - A[p][p]) / (2.0 * apq);
        double t = (tau >= 0.0) ? (1.0 / (tau + std::hypot(1.0, tau)))
                                : (-1.0 / (-tau + std::hypot(1.0, tau)));
        double c = 1.0 / std::sqrt(1.0 + t * t);
        double s = t * c;

        A[p][p] -= t * apq;
        A[q][q] += t * apq;
        A[p][q] = A[q][p] = 0.0;
        for (int k = 0; k < n; ++k) {
            if (k == p || k == q) continue;
            double akp = A[k][p], akq = A[k][q];
            A[k][p] = A[p][k] = c * akp - s * akq;
            A[k][q] = A[q][k] = s * akp + c * akq;
        }
    }
    double best = 0.0;
    for (int i = 0; i < n; ++i) {
        if (A[i][i] > best) best = A[i][i];
    }
    return best;
}

// Fast conservative test for rho(A) >= tau via Cholesky on (tau*I - A).
// Returns false ONLY when (tau*I - A) is strictly positive definite, i.e., rho(A) < tau.
static bool rho_ge_fast(const uint32_t adj[], int n, double tau) {
    if (tau <= 0.0) return true;
    double L[10][10];
    for (int i = 0; i < n; ++i) {
        double sum = 0.0;
        for (int k = 0; k < i; ++k) sum += L[i][k] * L[i][k];
        double diag = tau - sum;
        if (diag <= 1e-12) return true;
        double d = std::sqrt(diag);
        L[i][i] = d;
        double inv_d = 1.0 / d;
        for (int j = i + 1; j < n; ++j) {
            double s = ((adj[i] >> j) & 1u) ? -1.0 : 0.0;
            for (int k = 0; k < i; ++k) s -= L[i][k] * L[j][k];
            L[j][i] = s * inv_d;
        }
    }
    return false;
}

// Exact graph isomorphism test for small n <= 12 via degree-partitioned backtracking.
static bool are_isomorphic(const uint32_t adj1[], const uint32_t adj2[], int n) {
    int deg1[12], deg2[12], s1[12], s2[12];
    for (int i = 0; i < n; ++i) {
        deg1[i] = std::popcount(adj1[i]);
        deg2[i] = std::popcount(adj2[i]);
        s1[i] = deg1[i];
        s2[i] = deg2[i];
    }
    std::sort(s1, s1 + n);
    std::sort(s2, s2 + n);
    for (int i = 0; i < n; ++i)
        if (s1[i] != s2[i]) return false;

    int ord[12];
    for (int i = 0; i < n; ++i) ord[i] = i;
    std::sort(ord, ord + n, [&](int a, int b) { return deg1[a] > deg1[b]; });

    int map12[12];
    uint32_t used2 = 0;
    std::function<bool(int)> dfs = [&](int idx) -> bool {
        if (idx == n) return true;
        int u = ord[idx];
        for (int v = 0; v < n; ++v) {
            if ((used2 >> v) & 1u) continue;
            if (deg2[v] != deg1[u]) continue;
            bool ok = true;
            for (int prev = 0; prev < idx; ++prev) {
                int pu = ord[prev];
                int pv = map12[prev];
                bool e1 = (adj1[u] >> pu) & 1u;
                bool e2 = (adj2[v] >> pv) & 1u;
                if (e1 != e2) {
                    ok = false;
                    break;
                }
            }
            if (!ok) continue;
            map12[idx] = v;
            used2 |= (1u << v);
            if (dfs(idx + 1)) return true;
            used2 ^= (1u << v);
        }
        return false;
    };
    return dfs(0);
}

// Exact canonical bitmask for graphs on n <= 8 vertices (uses 2-round WL coloring + exact branch-and-bound).
static uint32_t canonical8(const uint32_t adj[], int n) {
    if (n <= 1) return 0u;
    uint32_t col[8];
    for (int i = 0; i < n; ++i) col[i] = (uint32_t)std::popcount(adj[i]);

    for (int round = 0; round < 2; ++round) {
        std::array<std::array<uint32_t, 9>, 8> sig;
        std::array<std::array<uint32_t, 9>, 8> uniq;
        for (int i = 0; i < n; ++i) {
            sig[i].fill(0);
            sig[i][0] = col[i] + 1;
            int cnt = 0;
            uint32_t m = adj[i];
            while (m) {
                int j = std::countr_zero(m);
                m ^= (1u << j);
                sig[i][1 + cnt++] = col[j] + 1;
            }
            std::sort(sig[i].begin() + 1, sig[i].begin() + 1 + cnt, std::greater<uint32_t>());
            uniq[i] = sig[i];
        }
        std::sort(uniq.begin(), uniq.begin() + n);
        int ucnt = (int)(std::unique(uniq.begin(), uniq.begin() + n) - uniq.begin());
        for (int i = 0; i < n; ++i) {
            col[i] = (uint32_t)(std::lower_bound(uniq.begin(), uniq.begin() + ucnt, sig[i]) - uniq.begin());
        }
    }

    int ord[8];
    for (int i = 0; i < n; ++i) ord[i] = i;
    std::sort(ord, ord + n, [&](int a, int b) { return col[a] > col[b]; });

    uint32_t class_mask[8] = {};
    int pos_class[8] = {};
    int c_idx = 0;
    for (int p = 0; p < n; ++p) {
        if (p > 0 && col[ord[p]] != col[ord[p - 1]]) ++c_idx;
        class_mask[c_idx] |= (1u << ord[p]);
        pos_class[p] = c_idx;
    }

    int shift[8];
    uint32_t lower_ones[8];
    shift[0] = n * (n - 1) / 2;
    lower_ones[0] = (1u << shift[0]) - 1u;
    for (int p = 1; p < n; ++p) {
        shift[p] = shift[p - 1] - p;
        lower_ones[p] = (1u << shift[p]) - 1u;
    }

    int perm[8];
    uint32_t best_mask = 0;
    bool found_any = false;

    std::function<void(int, uint32_t, uint32_t)> dfs = [&](int pos, uint32_t used, uint32_t cur) {
        if (pos == n) {
            if (!found_any || cur > best_mask) {
                best_mask = cur;
                found_any = true;
            }
            return;
        }
        uint32_t avail = class_mask[pos_class[pos]] & ~used;
        while (avail) {
            int v = std::countr_zero(avail);
            avail ^= (1u << v);
            perm[pos] = v;
            uint32_t nxt = cur;
            if (pos > 0) {
                uint32_t row = 0;
                uint32_t av = adj[v];
                for (int k = 0; k < pos; ++k) {
                    if ((av >> perm[k]) & 1u) row |= (1u << k);
                }
                nxt |= (row << shift[pos]);
            }
            if (found_any && (nxt | lower_ones[pos]) <= best_mask) continue;
            dfs(pos + 1, used | (1u << v), nxt);
        }
    };
    dfs(0, 0u, 0u);
    return best_mask;
}

static void decode_graph8(uint32_t code, int n, uint32_t adj[]) {
    for (int i = 0; i < n; ++i) adj[i] = 0;
    int s = n * (n - 1) / 2;
    for (int pos = 1; pos < n; ++pos) {
        s -= pos;
        uint32_t row = (code >> s) & ((1u << pos) - 1u);
        for (int k = 0; k < pos; ++k) {
            if ((row >> k) & 1u) {
                adj[k] |= (1u << pos);
                adj[pos] |= (1u << k);
            }
        }
    }
}

// AHU canonical string for trees on n <= 12 vertices.
static std::string tree_canonical(const uint32_t adj[], int n) {
    int deg[12];
    bool alive[12];
    for (int i = 0; i < n; ++i) {
        deg[i] = std::popcount(adj[i]);
        alive[i] = true;
    }
    int rem = n;
    while (rem > 2) {
        int leaves[12], lcnt = 0;
        for (int i = 0; i < n; ++i)
            if (alive[i] && deg[i] <= 1) leaves[lcnt++] = i;
        for (int idx = 0; idx < lcnt; ++idx) {
            int u = leaves[idx];
            alive[u] = false;
            --rem;
            uint32_t m = adj[u];
            while (m) {
                int v = std::countr_zero(m);
                m ^= (1u << v);
                if (alive[v]) --deg[v];
            }
        }
    }
    std::function<std::string(int, int)> encode = [&](int u, int p) -> std::string {
        std::vector<std::string> ch;
        uint32_t m = adj[u];
        while (m) {
            int v = std::countr_zero(m);
            m ^= (1u << v);
            if (v != p) ch.push_back(encode(v, u));
        }
        std::sort(ch.begin(), ch.end());
        std::string res = "(";
        for (const auto& s : ch) res += s;
        res += ")";
        return res;
    };
    std::string best;
    bool has_best = false;
    for (int i = 0; i < n; ++i) {
        if (!alive[i]) continue;
        std::string s = encode(i, -1);
        if (!has_best || s < best) {
            best = s;
            has_best = true;
        }
    }
    return best;
}

template <typename Fn>
static void for_subsets_extending(uint32_t must, int n, int k, Fn&& fn) {
    int have = std::popcount(must);
    int need = k - have;
    if (need < 0) return;
    if (need == 0) {
        fn(must);
        return;
    }
    uint32_t free_mask = (((1u << n) - 1u) ^ must);
    int pool[16], P = 0;
    while (free_mask) {
        int b = std::countr_zero(free_mask);
        pool[P++] = b;
        free_mask ^= (1u << b);
    }
    if (need > P) return;
    if (need == 1) {
        for (int a = 0; a < P; ++a) fn(must | (1u << pool[a]));
    } else if (need == 2) {
        for (int a = 0; a < P; ++a)
            for (int b = a + 1; b < P; ++b)
                fn(must | (1u << pool[a]) | (1u << pool[b]));
    } else if (need == 3) {
        for (int a = 0; a < P; ++a)
            for (int b = a + 1; b < P; ++b)
                for (int c = b + 1; c < P; ++c)
                    fn(must | (1u << pool[a]) | (1u << pool[b]) | (1u << pool[c]));
    }
}

// Paper constructions from definitions:
// K_k join rK_1
static Graph build_join_clique_indep(int k, int r) {
    Graph g(k + r);
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j)
            g.add_edge(i, j);
    for (int i = 0; i < k; ++i)
        for (int j = k; j < k + r; ++j)
            g.add_edge(i, j);
    return g;
}

// D_m = K_1 join Q_{N-1, e_0}, where N is the least even integer >= 4 with m <= C(N-2,2)+2 and e_0 = m - N + 1.
static Graph build_Dm(int m) {
    int N = 4;
    while (m > (N - 2) * (N - 3) / 2 + 2) N += 2;
    int e0 = m - N + 1;
    int j = 1;
    while ((j + 1) * j / 2 <= e0) ++j;
    int t = e0 - j * (j - 1) / 2;
    Graph g(N);
    for (int i = 1; i < N; ++i) g.add_edge(0, i);
    for (int a = 1; a <= j; ++a)
        for (int b = a + 1; b <= j; ++b)
            g.add_edge(a, b);
    if (t > 0) {
        for (int a = 1; a <= t; ++a) g.add_edge(j + 1, a);
    }
    return g;
}

struct VerifyStats {
    bool holds = false;
    double claim_rho = 0.0;
    double best_other_rho = -1.0;
    int best_other_n = 0;
    long long f_count_n6 = 0;
    long long f_count_n8 = 0;
    long long f_count_n10 = 0;
    long long n10_K_passed = 0;
    long long n10_H_passed = 0;
    long long n10_G_tested = 0;
    std::string reason;
};

int main() {
    // 1. Generate all non-isomorphic simple graphs on n = 1..8 vertices from scratch.
    std::vector<uint32_t> graphs[9];
    graphs[1].push_back(0u);
    const size_t expected_counts[9] = {0, 1, 2, 4, 11, 34, 156, 1044, 12346};

    bool enum_ok = true;
    for (int n = 2; n <= 8; ++n) {
        std::vector<uint32_t> next_g;
        next_g.reserve(graphs[n - 1].size() * (size_t(1) << (n - 1)));
        uint32_t base_adj[8];
        uint32_t adj2[8];
        for (uint32_t code : graphs[n - 1]) {
            decode_graph8(code, n - 1, base_adj);
            base_adj[n - 1] = 0;
            uint32_t lim = 1u << (n - 1);
            for (uint32_t nbr = 0; nbr < lim; ++nbr) {
                for (int i = 0; i < n - 1; ++i) adj2[i] = base_adj[i];
                adj2[n - 1] = nbr;
                uint32_t m = nbr;
                while (m) {
                    int j = std::countr_zero(m);
                    m ^= (1u << j);
                    adj2[j] |= (1u << (n - 1));
                }
                next_g.push_back(canonical8(adj2, n));
            }
        }
        std::sort(next_g.begin(), next_g.end());
        next_g.erase(std::unique(next_g.begin(), next_g.end()), next_g.end());
        graphs[n] = std::move(next_g);
        if (graphs[n].size() != expected_counts[n]) enum_ok = false;
    }

    // 2. Generate all non-isomorphic trees on n = 8, 9, 10 vertices (for m = 9, n = 10).
    std::vector<Graph> trees8, trees9, trees10;
    {
        uint32_t adj[8];
        for (uint32_t code : graphs[8]) {
            if (std::popcount(code) != 7) continue;
            decode_graph8(code, 8, adj);
            if (!is_connected(adj, 8)) continue;
            Graph g(8);
            for (int i = 0; i < 8; ++i) g.adj[i] = adj[i];
            trees8.push_back(g);
        }
        auto extend_trees = [](const std::vector<Graph>& prev, int new_n) {
            std::vector<std::pair<std::string, Graph>> tagged;
            for (const auto& t : prev) {
                for (int u = 0; u < new_n - 1; ++u) {
                    Graph g = t;
                    g.n = new_n;
                    g.adj[new_n - 1] = 0;
                    g.add_edge(u, new_n - 1);
                    tagged.emplace_back(tree_canonical(g.adj, new_n), g);
                }
            }
            std::sort(tagged.begin(), tagged.end(),
                      [](const auto& a, const auto& b) { return a.first < b.first; });
            std::vector<Graph> out;
            for (size_t i = 0; i < tagged.size(); ++i) {
                if (i == 0 || tagged[i].first != tagged[i - 1].first) out.push_back(tagged[i].second);
            }
            return out;
        };
        trees9 = extend_trees(trees8, 9);
        trees10 = extend_trees(trees9, 10);
        if (trees8.size() != 23 || trees9.size() != 47 || trees10.size() != 106) enum_ok = false;
    }

    // Index graphs[8] by edge count for fast spectral reduction.
    std::vector<uint32_t> graphs8_by_m[29];
    for (uint32_t code : graphs[8]) {
        graphs8_by_m[std::popcount(code)].push_back(code);
    }

    // Independent empirical sanity check of Hong's A^2 row-sum bound on all connected 6- and 8-vertex graphs:
    // Proof used for n >= 12, m = 18: for any connected G and Perron vertex v with x_v = max x,
    // rho^2 * x_v = (A^2 x)_v <= (sum_{u~v} d_u) * x_v = (2m - d_v - sum_{w not in N[v]} d_w) * x_v
    // <= (2m - d_v - (n - 1 - d_v)) * x_v = (2m - n + 1) * x_v, with equality iff G = K_n or K_{1,n-1}.
    bool hong_empirical_ok = true;
    for (int n : {6, 8}) {
        uint32_t adj[8];
        for (uint32_t code : graphs[n]) {
            decode_graph8(code, n, adj);
            if (!is_connected(adj, n)) continue;
            int m = std::popcount(code);
            double r = jacobi_rho(adj, n);
            double bound = std::sqrt((double)(2 * m - n + 1));
            if (r > bound + 1e-9) hong_empirical_ok = false;
            if (std::abs(r - bound) < 1e-7 && m != n - 1 && m != n * (n - 1) / 2)
                hong_empirical_ok = false;
        }
    }

    // Reusable 2-step exact spectral search for all connected graphs on n = 10, m = 18 with rho(G) >= tau.
    // Proof of completeness:
    // Any connected graph G on n=10, m=18 has min degree dv in {1,2,3}. Let H = G - v (9 vertices, mH = 18 - dv).
    // For any vertex v of degree d in G, Rayleigh + Cauchy-Schwarz gives rho(H) >= rho(G) - d / rho(G).
    // Also every w in V(H) has d_H(w) >= dv - 1, and every w with d_H(w) == dv - 1 must be adjacent to v.
    // Next, H has min degree du in {max(0, dv-1)..3}. Let K = H - u (8 vertices, mK = mH - du).
    // Again rho(K) >= rho(H) - du / rho(H), d_K(w) >= du - 1, and every w with d_K(w) == du - 1 is adjacent to u.
    // Since graphs[8] contains all 12,346 8-vertex isomorphism classes, every such G is reached up to isomorphism.
    auto search_n10_m18 = [&](double tau, const std::function<void(const uint32_t[10], double)>& on_hit,
                              long long& K_passed, long long& H_passed, long long& G_tested) {
        K_passed = H_passed = G_tested = 0;
        const double eps = 1e-5;
        uint32_t adjK[8], adjH[9], adjG[10];
        for (int dv = 1; dv <= 3; ++dv) {
            int mH = 18 - dv;
            double tauH = tau - (double)dv / tau;
            for (int du = std::max(0, dv - 1); du <= 3; ++du) {
                int mK = mH - du;
                if (mK < 0 || mK > 28) continue;
                double tauK = tauH - (double)du / tauH;
                for (uint32_t codeK : graphs8_by_m[mK]) {
                    decode_graph8(codeK, 8, adjK);
                    uint32_t must_u = 0;
                    bool deg_ok = true;
                    for (int w = 0; w < 8; ++w) {
                        int dw = std::popcount(adjK[w]);
                        if (dw < du - 1) {
                            deg_ok = false;
                            break;
                        }
                        if (dw == du - 1) must_u |= (1u << w);
                    }
                    if (!deg_ok || std::popcount(must_u) > du) continue;
                    if (!rho_ge_fast(adjK, 8, tauK - eps)) continue;
                    ++K_passed;

                    for_subsets_extending(must_u, 8, du, [&](uint32_t nbr_u) {
                        for (int w = 0; w < 8; ++w)
                            adjH[w] = adjK[w] | (((nbr_u >> w) & 1u) ? (1u << 8) : 0u);
                        adjH[8] = nbr_u;

                        uint32_t must_v = 0;
                        for (int w = 0; w < 9; ++w) {
                            int dw = std::popcount(adjH[w]);
                            if (dw < dv - 1) return;
                            if (dw == dv - 1) must_v |= (1u << w);
                        }
                        if (std::popcount(must_v) > dv) return;
                        if (!rho_ge_fast(adjH, 9, tauH - eps)) return;
                        ++H_passed;

                        for_subsets_extending(must_v, 9, dv, [&](uint32_t nbr_v) {
                            for (int w = 0; w < 9; ++w)
                                adjG[w] = adjH[w] | (((nbr_v >> w) & 1u) ? (1u << 9) : 0u);
                            adjG[9] = nbr_v;
                            ++G_tested;
                            if (!is_connected(adjG, 10)) return;
                            if (!rho_ge_fast(adjG, 10, tau - eps)) return;
                            double r = jacobi_rho(adjG, 10);
                            if (r >= tau - 1e-9) on_hit(adjG, r);
                        });
                    });
                }
            }
        }
    };

    // Core independent verification procedure used for BOTH real claims and negative controls.
    auto verify_extremal_claim = [&](int m, const Graph& claim) -> VerifyStats {
        VerifyStats st;
        if (claim.n < 2 || claim.n % 2 != 0) {
            st.reason = "claimed graph does not have positive even order";
            return st;
        }
        if (claim.num_edges() != m) {
            st.reason = "claimed graph does not have m edges";
            return st;
        }
        if (!is_connected(claim.adj, claim.n)) {
            st.reason = "claimed graph is disconnected";
            return st;
        }
        if (has_perfect_matching(claim.adj, claim.n)) {
            st.reason = "claimed graph has a perfect matching (not in F_m)";
            return st;
        }

        st.claim_rho = jacobi_rho(claim.adj, claim.n);
        bool seen_claim = false;
        bool counterexample = false;
        const double tol = 1e-8;

        auto inspect_graph = [&](const uint32_t adj[], int n, double r) {
            bool iso = (n == claim.n) && are_isomorphic(adj, claim.adj, n);
            if (iso) {
                seen_claim = true;
                return;
            }
            if (r > st.best_other_rho) {
                st.best_other_rho = r;
                st.best_other_n = n;
            }
            if (r >= st.claim_rho - tol) {
                counterexample = true;
                std::ostringstream oss;
                oss << "non-isomorphic graph in F_" << m << " of order " << n
                    << " has rho=" << std::fixed << std::setprecision(9) << r
                    << " >= claim_rho=" << st.claim_rho;
                st.reason = oss.str();
            }
        };

        if (m == 9) {
            // Admissible even orders for connected m=9: n in {6, 8, 10}.
            uint32_t adj[10];
            for (int n : {6, 8}) {
                for (uint32_t code : graphs[n]) {
                    if (std::popcount(code) != 9) continue;
                    decode_graph8(code, n, adj);
                    if (!is_connected(adj, n)) continue;
                    if (has_perfect_matching(adj, n)) continue;
                    if (n == 6) ++st.f_count_n6;
                    else ++st.f_count_n8;
                    double r = jacobi_rho(adj, n);
                    inspect_graph(adj, n, r);
                }
            }
            // n = 10, m = 9: all connected graphs are trees on 10 vertices.
            for (const auto& t : trees10) {
                if (has_perfect_matching(t.adj, 10)) continue;
                ++st.f_count_n10;
                double r = jacobi_rho(t.adj, 10);
                inspect_graph(t.adj, 10, r);
            }
        } else if (m == 18) {
            // Admissible even orders for connected m=18: n in {8, 10, 12, 14, 16, 18}.
            // Order n = 8: exhaustive over all 12,346 8-vertex isomorphism classes.
            uint32_t adj[8];
            for (uint32_t code : graphs8_by_m[18]) {
                decode_graph8(code, 8, adj);
                if (!is_connected(adj, 8)) continue;
                if (has_perfect_matching(adj, 8)) continue;
                ++st.f_count_n8;
                double r = jacobi_rho(adj, 8);
                inspect_graph(adj, 8, r);
            }
            if (counterexample) {
                st.holds = false;
                return st;
            }
            // Order n = 10: exact 2-step spectral reduction for all connected graphs with rho >= claim_rho - tol.
            search_n10_m18(
                st.claim_rho,
                [&](const uint32_t g10[10], double r) {
                    if (has_perfect_matching(g10, 10)) return;
                    ++st.f_count_n10;
                    inspect_graph(g10, 10, r);
                },
                st.n10_K_passed, st.n10_H_passed, st.n10_G_tested);
            if (counterexample) {
                st.holds = false;
                return st;
            }
            // Orders n in {12, 14, 16, 18}: elementary A^2 row-sum bound rho(G) <= sqrt(2m - n + 1),
            // strict unless G = K_n (m = n(n-1)/2) or G = K_{1,n-1} (m = n - 1).
            for (int n : {12, 14, 16, 18}) {
                double hong_sq = (double)(2 * m - n + 1);
                double claim_sq = st.claim_rho * st.claim_rho;
                bool strict_lt = (m != n - 1) && (m != n * (n - 1) / 2);
                bool ruled_out = (claim_sq > hong_sq + 1e-8) ||
                                 (std::abs(claim_sq - hong_sq) <= 1e-8 && strict_lt);
                if (!ruled_out) {
                    counterexample = true;
                    st.reason = "A^2 row-sum bound does not rule out order n=" + std::to_string(n);
                    break;
                }
            }
        } else {
            st.reason = "unsupported m";
            return st;
        }

        if (!seen_claim && !counterexample) {
            st.reason = "claimed graph was not encountered during search";
            return st;
        }
        st.holds = (!counterexample && seen_claim);
        if (st.holds) st.reason = "verified unique maximum";
        return st;
    };

    // --- Positive checks: the paper's named finite claims ---
    Graph G9 = build_join_clique_indep(2, 4);   // K_2 join 4K_1
    Graph G18 = build_join_clique_indep(3, 5);  // K_3 join 5K_1
    Graph D9 = build_Dm(9);                     // K_1 join (P_3 U 4K_1), order 8
    Graph D18 = build_Dm(18);                   // K_1 join (R_9 U 4K_1), order 10

    VerifyStats res9 = verify_extremal_claim(9, G9);
    VerifyStats res18 = verify_extremal_claim(18, G18);

    // Non-vacuous check of the n=10, m=18 spectral reduction at threshold 4.85 (below rho(D_18) ~ 4.871):
    // verifies that the reduction actually discovers D_18 as the unique maximizer at order 10.
    double max_n10_m18 = -1.0;
    bool found_D18_at_n10 = false;
    bool unique_D18_at_n10 = true;
    long long san_K = 0, san_H = 0, san_G = 0;
    double rho_D18 = jacobi_rho(D18.adj, 10);
    search_n10_m18(
        4.85,
        [&](const uint32_t g10[10], double r) {
            if (r > max_n10_m18) max_n10_m18 = r;
            if (std::abs(r - rho_D18) < 1e-7) {
                if (are_isomorphic(g10, D18.adj, 10)) found_D18_at_n10 = true;
                else unique_D18_at_n10 = false;
            } else if (r > rho_D18 + 1e-7) {
                unique_D18_at_n10 = false;
            }
        },
        san_K, san_H, san_G);

    // Extra corroboration: check F_m empty for m in {1,2,4} and D_m unique extremal for m in {3,5,6,7,8}.
    bool small_m_ok = true;
    for (int m : {1, 2, 4}) {
        for (int n : {2, 4, 6}) {
            if (n > m + 1) continue;
            uint32_t adj[8];
            for (uint32_t code : graphs[n]) {
                if (std::popcount(code) != m) continue;
                decode_graph8(code, n, adj);
                if (is_connected(adj, n) && !has_perfect_matching(adj, n)) small_m_ok = false;
            }
        }
    }
    for (int m : {3, 5, 6, 7, 8}) {
        Graph Dm = build_Dm(m);
        double rDm = jacobi_rho(Dm.adj, Dm.n);
        bool seen = false;
        for (int n : {4, 6, 8}) {
            if (n > m + 1 || n * (n - 1) / 2 < m) continue;
            uint32_t adj[8];
            for (uint32_t code : graphs[n]) {
                if (std::popcount(code) != m) continue;
                decode_graph8(code, n, adj);
                if (!is_connected(adj, n) || has_perfect_matching(adj, n)) continue;
                double r = jacobi_rho(adj, n);
                bool iso = (n == Dm.n) && are_isomorphic(adj, Dm.adj, n);
                if (iso) seen = true;
                else if (r >= rDm - 1e-8) small_m_ok = false;
            }
        }
        if (!seen) small_m_ok = false;
    }

    // --- Negative controls: run the EXACT SAME verify_extremal_claim on corrupted candidates ---
    // Control 1: Claim D_9 (non-exceptional construction) is extremal for m=9 -> MUST BE REJECTED.
    VerifyStats ctrl1 = verify_extremal_claim(9, D9);
    // Control 2: Claim D_18 (non-exceptional construction) is extremal for m=18 -> MUST BE REJECTED.
    VerifyStats ctrl2 = verify_extremal_claim(18, D18);
    // Control 3: Corrupted K_2 join 4K_1 (move edge 0-2 to 2-3, creating a perfect matching) -> MUST BE REJECTED.
    Graph G9_bad = G9;
    G9_bad.adj[0] ^= (1u << 2);
    G9_bad.adj[2] ^= (1u << 0);
    G9_bad.add_edge(2, 3);
    VerifyStats ctrl3 = verify_extremal_claim(9, G9_bad);
    // Control 4: Corrupted K_3 join 5K_1 (move edge 0-3 to 3-4, creating a perfect matching) -> MUST BE REJECTED.
    Graph G18_bad = G18;
    G18_bad.adj[0] ^= (1u << 3);
    G18_bad.adj[3] ^= (1u << 0);
    G18_bad.add_edge(3, 4);
    VerifyStats ctrl4 = verify_extremal_claim(18, G18_bad);

    bool all_controls_rejected = (!ctrl1.holds && !ctrl2.holds && !ctrl3.holds && !ctrl4.holds);

    // Check exact expected spectral radii of G9 and G18
    double expected_rho9 = (1.0 + std::sqrt(33.0)) / 2.0;
    double expected_rho18 = 5.0;
    bool rho_formula_ok = (std::abs(res9.claim_rho - expected_rho9) < 1e-11) &&
                          (std::abs(res18.claim_rho - expected_rho18) < 1e-11);

    bool overall_holds = enum_ok && hong_empirical_ok && res9.holds && res18.holds &&
                         found_D18_at_n10 && unique_D18_at_n10 && small_m_ok && rho_formula_ok;

    std::cout << std::fixed << std::setprecision(9);
    std::cout << "Graph enum n=1..8 ok: " << (enum_ok ? "YES" : "NO")
              << " (|G_8|=" << graphs[8].size() << ", |T_10|=" << trees10.size() << ")\n";
    std::cout << "Hong A^2 bound empirical check (n=6,8): " << (hong_empirical_ok ? "YES" : "NO") << "\n";
    std::cout << "Small cases m=1..8 check: " << (small_m_ok ? "YES" : "NO") << "\n";
    std::cout << "m=9  claim K_2 join 4K_1: " << (res9.holds ? "HOLDS" : "FAILS")
              << " | rho=" << res9.claim_rho << " (exact (1+sqrt(33))/2=" << expected_rho9 << ")"
              << " | runner-up rho=" << res9.best_other_rho << " (n=" << res9.best_other_n << ")"
              << " | |F_9| counts (n=6,8,10)=(" << res9.f_count_n6 << "," << res9.f_count_n8 << "," << res9.f_count_n10 << ")\n";
    std::cout << "m=18 claim K_3 join 5K_1: " << (res18.holds ? "HOLDS" : "FAILS")
              << " | rho=" << res18.claim_rho << " | |F_18(n=8)|=" << res18.f_count_n8
              << " | n=10 spectral search (K_pass=" << res18.n10_K_passed
              << ", H_pass=" << res18.n10_H_passed << ", G_tested=" << res18.n10_G_tested
              << ", hits>=5=" << res18.f_count_n10 << ")\n";
    std::cout << "m=18 n=10 sanity search (tau=4.85): max_rho=" << max_n10_m18
              << " | rho(D_18)=" << rho_D18
              << " | found_D18=" << (found_D18_at_n10 ? "YES" : "NO")
              << " | unique_D18=" << (unique_D18_at_n10 ? "YES" : "NO")
              << " (K_pass=" << san_K << ", H_pass=" << san_H << ", G_tested=" << san_G << ")\n";
    std::cout << "Controls: D_9=" << (ctrl1.holds ? "ACCEPTED" : "REJECTED") << " (" << ctrl1.reason << "); "
              << "D_18=" << (ctrl2.holds ? "ACCEPTED" : "REJECTED") << " (" << ctrl2.reason << "); "
              << "G9_corrupt=" << (ctrl3.holds ? "ACCEPTED" : "REJECTED") << " (" << ctrl3.reason << "); "
              << "G18_corrupt=" << (ctrl4.holds ? "ACCEPTED" : "REJECTED") << " (" << ctrl4.reason << ")\n";

    std::ostringstream nums;
    nums << std::fixed << std::setprecision(6)
         << "rho(K_2v4K_1)=" << res9.claim_rho
         << ", runner_up_m9=rho(D_9)=" << res9.best_other_rho
         << ", |F_9(n=6,8,10)|=(" << res9.f_count_n6 << "," << res9.f_count_n8 << "," << res9.f_count_n10 << ")"
         << ", rho(K_3v5K_1)=" << res18.claim_rho
         << ", |F_18(n=8)|=" << res18.f_count_n8
         << ", max_rho(n=10,m=18)=rho(D_18)=" << max_n10_m18
         << ", n10_m18_hits_ge_5=" << res18.f_count_n10
         << ", hong_bound(n=12..18)<=5_strict";

    std::cout << "{\"result\": \"" << (overall_holds ? "HOLDS" : "FAILS") << "\", "
              << "\"checked\": \"Unique spectral-radius extremality of K_2 join 4K_1 in F_9 (all 156 n=6, 12346 n=8 graphs, and 106 n=10 trees) and K_3 join 5K_1 in F_18 (all 12346 n=8 graphs, exact 2-step min-degree spectral reduction for n=10, and elementary A^2 row-sum bound for n=12,14,16,18), plus small cases m=1..8 and D_18 discovery at n=10\", "
              << "\"not_checked\": \"Infinite family of general admissible m not in {3,5,6,7,8,9,18}\", "
              << "\"control\": \"" << (all_controls_rejected ? "REJECTED" : "ACCEPTED") << "\", "
              << "\"numbers\": \"" << nums.str() << "\"}" << std::endl;

    return 0;
}
