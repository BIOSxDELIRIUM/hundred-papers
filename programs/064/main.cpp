// Independent C++20 replication of:
// "Simple Cubic Graphs with Divisorial Gonality 4 and Multiplicity-Free Gonality 5:
//  Complete Order Characterization"
//
// Compile: g++ -O2 -std=c++20 -Wall -Wextra -o verify verify.cpp
// Run:     ./verify

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

struct Graph {
    int n = 0;
    std::vector<std::vector<int>> adj;
    std::vector<uint64_t> mask;
};

static inline int64_t mod_pos(int64_t a, int64_t m) {
    int64_t r = a % m;
    return r < 0 ? r + m : r;
}

static inline int64_t floor_div(int64_t num, int64_t den) {
    // den > 0
    return num >= 0 ? (num / den) : -((-num + den - 1) / den);
}

static inline int64_t ceil_div(int64_t num, int64_t den) {
    // den > 0
    return num >= 0 ? ((num + den - 1) / den) : -((-num) / den);
}

// Check whether there exists an integer k >= 4 satisfying both
// a1 * k + b1 >= 0 and a2 * k + b2 >= 0.
static bool exists_k_ge_4(int64_t a1, int64_t b1, int64_t a2, int64_t b2) {
    constexpr int64_t INF = std::numeric_limits<int64_t>::max() / 4;
    auto bound = [&](int64_t a, int64_t b) -> std::pair<int64_t, int64_t> {
        if (a == 0) {
            return b >= 0 ? std::pair<int64_t, int64_t>{4, INF}
                          : std::pair<int64_t, int64_t>{1, 0};
        }
        if (a > 0) {
            return {std::max<int64_t>(4, ceil_div(-b, a)), INF};
        }
        return {4, floor_div(b, -a)};
    };
    auto [l1, r1] = bound(a1, b1);
    auto [l2, r2] = bound(a2, b2);
    return std::max(l1, l2) <= std::min(r1, r2);
}

static Graph make_graph(int n, const std::vector<std::pair<int, int>>& edges) {
    Graph G;
    G.n = n;
    G.adj.assign(n, {});
    G.mask.assign(n, 0ULL);
    for (auto [u, v] : edges) {
        if (u < 0 || u >= n || v < 0 || v >= n || u == v) continue;
        if (!((G.mask[u] >> v) & 1ULL)) {
            G.mask[u] |= (1ULL << v);
            G.mask[v] |= (1ULL << u);
            G.adj[u].push_back(v);
            G.adj[v].push_back(u);
        }
    }
    for (int u = 0; u < n; ++u) {
        std::sort(G.adj[u].begin(), G.adj[u].end());
    }
    return G;
}

static bool verify_simple_connected_cubic(const Graph& G) {
    if (G.n <= 0 || G.n > 64) return false;
    for (int u = 0; u < G.n; ++u) {
        if ((G.mask[u] >> u) & 1ULL) return false;
        if (G.adj[u].size() != 3u) return false;
        if (std::popcount(G.mask[u]) != 3) return false;
        for (int v : G.adj[u]) {
            if (v < 0 || v >= G.n || v == u) return false;
            if (!((G.mask[v] >> u) & 1ULL)) return false;
        }
    }
    std::vector<int> q{0};
    uint64_t vis = 1ULL;
    for (size_t i = 0; i < q.size(); ++i) {
        int u = q[i];
        for (int v : G.adj[u]) {
            if (!((vis >> v) & 1ULL)) {
                vis |= (1ULL << v);
                q.push_back(v);
            }
        }
    }
    return static_cast<int>(q.size()) == G.n;
}

// Self-verifying Dhar's burning test from Definition 8 and Lemma 10.
// Returns true iff there exists an effective D' ~ D0 with D'(q) >= 1.
// In both branches, explicitly verifies the Laplacian equivalence D = D0 - L*f,
// effectivity D >= 0, and either D(q) >= 1 (positive witness) or a full burning
// order proving every nonempty S subset V \ {q} has some v in S with D(v) < out_S(v).
static bool can_reach_q(const Graph& G, const std::vector<int>& D0, int q) {
    const int n = G.n;
    if (n <= 0 || n > 64) std::abort();
    const uint64_t full_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    std::array<int, 64> D{};
    std::array<int, 64> f{};
    std::array<int, 64> qbuf{};
    std::array<int, 64> burnt_deg{};
    std::array<int, 64> burn_order{};
    for (int i = 0; i < n; ++i) {
        D[i] = D0[i];
        f[i] = 0;
    }

    while (D[q] == 0) {
        uint64_t burnt = 1ULL << q;
        int head = 0, tail = 0;
        qbuf[tail++] = q;
        burn_order[0] = q;
        int ord_len = 1;
        for (int i = 0; i < n; ++i) burnt_deg[i] = 0;

        while (head < tail) {
            int u = qbuf[head++];
            for (int w : G.adj[u]) {
                if (!((burnt >> w) & 1ULL)) {
                    if (++burnt_deg[w] > D[w]) {
                        burnt |= (1ULL << w);
                        qbuf[tail++] = w;
                        burn_order[ord_len++] = w;
                    }
                }
            }
        }

        if (ord_len == n) {
            // Independently verify q-reduced rank-0 certificate (Lemma 10)
            if (D[q] != 0) std::abort();
            for (int v = 0; v < n; ++v) {
                int Lfv = 0;
                for (int u : G.adj[v]) Lfv += (f[v] - f[u]);
                if (D[v] != D0[v] - Lfv || D[v] < 0) std::abort();
            }
            if (burn_order[0] != q) std::abort();
            uint64_t seen = 1ULL << q;
            for (int k = 1; k < n; ++k) {
                int v = burn_order[k];
                if ((seen >> v) & 1ULL) std::abort();
                int out_cnt = std::popcount(G.mask[v] & seen);
                if (out_cnt <= D[v]) std::abort();
                seen |= (1ULL << v);
            }
            return false;
        }

        // Fire the unburnt set S = V \ B
        uint64_t unburnt = full_mask ^ burnt;
        for (int v = 0; v < n; ++v) {
            if ((unburnt >> v) & 1ULL) {
                f[v] += 1;
                D[v] -= std::popcount(G.mask[v] & burnt);
            } else {
                D[v] += std::popcount(G.mask[v] & unburnt);
            }
        }
    }

    // Independently verify positive-rank witness at q: D = D0 - L*f >= 0, D[q] >= 1
    if (D[q] < 1) std::abort();
    for (int v = 0; v < n; ++v) {
        int Lfv = 0;
        for (int u : G.adj[v]) Lfv += (f[v] - f[u]);
        if (D[v] != D0[v] - Lfv || D[v] < 0) std::abort();
    }
    return true;
}

static bool has_pos_rank(const Graph& G, const std::vector<int>& D0) {
    for (int v = 0; v < G.n; ++v) {
        if (D0[v] < 0) return false;
    }
    for (int q = 0; q < G.n; ++q) {
        if (D0[q] == 0) {
            if (!can_reach_q(G, D0, q)) return false;
        }
    }
    return true;
}

// Exact BFS-canonical enumeration of all connected simple 3-regular graphs on n vertices.
// Every connected simple cubic graph on n >= 4 vertices can be relabeled so that
// N(0) = {1, 2, 3} with one of the 4 canonical induced subgraphs on {1, 2, 3},
// and vertices 4..n-1 numbered in BFS discovery order.
static std::vector<Graph> enum_cubic_bfs(int n) {
    std::vector<Graph> leaves;
    if (n < 4 || (n % 2) != 0) return leaves;

    std::vector<uint64_t> mask(n, 0ULL);
    std::vector<int> deg(n, 0);

    auto add_edge = [&](int u, int v) {
        mask[u] |= (1ULL << v);
        mask[v] |= (1ULL << u);
        deg[u]++;
        deg[v]++;
    };
    auto rem_edge = [&](int u, int v) {
        mask[u] ^= (1ULL << v);
        mask[v] ^= (1ULL << u);
        deg[u]--;
        deg[v]--;
    };

    auto dfs = [&](auto& self, int u, int next_new) -> void {
        if (u == n) {
            if (next_new != n) return;
            for (int i = 0; i < n; ++i) {
                if (deg[i] != 3) return;
            }
            Graph G;
            G.n = n;
            G.mask = mask;
            G.adj.assign(n, {});
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j) {
                    if ((mask[i] >> j) & 1ULL) G.adj[i].push_back(j);
                }
            }
            leaves.push_back(std::move(G));
            return;
        }
        if (u >= next_new) return; // vertex u unreachable from 0 -> disconnected

        int need = 3 - deg[u];
        if (need == 0) {
            self(self, u + 1, next_new);
            return;
        }

        int start = (u <= 3) ? 4 : (u + 1);
        std::vector<int> cands;
        for (int v = start; v < next_new; ++v) {
            if (deg[v] < 3) cands.push_back(v);
        }

        auto choose = [&](auto& cself, int idx, int chosen) -> void {
            if (idx == static_cast<int>(cands.size()) || chosen == need) {
                int b = need - chosen;
                if (next_new + b <= n) {
                    for (int t = 0; t < b; ++t) add_edge(u, next_new + t);
                    self(self, u + 1, next_new + b);
                    for (int t = 0; t < b; ++t) rem_edge(u, next_new + t);
                }
                return;
            }
            // Skip cands[idx]
            cself(cself, idx + 1, chosen);
            // Take cands[idx]
            add_edge(u, cands[idx]);
            cself(cself, idx + 1, chosen + 1);
            rem_edge(u, cands[idx]);
        };
        choose(choose, 0, 0);
    };

    const std::vector<std::vector<std::pair<int, int>>> patterns = {
        {},
        {{1, 2}},
        {{1, 2}, {2, 3}},
        {{1, 2}, {1, 3}, {2, 3}},
    };

    add_edge(0, 1);
    add_edge(0, 2);
    add_edge(0, 3);
    for (const auto& pat : patterns) {
        for (auto [u, v] : pat) add_edge(u, v);
        dfs(dfs, 1, 4);
        for (auto [u, v] : pat) rem_edge(u, v);
    }
    return leaves;
}

// Exact graph isomorphism test (with explicit bijection verification)
static bool are_isomorphic(const Graph& A, const Graph& B) {
    if (A.n != B.n) return false;
    int n = A.n;
    std::vector<int> parent(n, -1);
    for (int u = 1; u < n; ++u) {
        for (int w : A.adj[u]) {
            if (w < u) { parent[u] = w; break; }
        }
    }
    std::vector<int> perm(n, -1);
    std::vector<int> used(n, 0);

    auto check_v = [&](int u, int v) -> bool {
        if (used[v]) return false;
        for (int w = 0; w < u; ++w) {
            bool ea = (A.mask[u] >> w) & 1ULL;
            bool eb = (B.mask[v] >> perm[w]) & 1ULL;
            if (ea != eb) return false;
        }
        return true;
    };

    auto dfs = [&](auto& self, int u) -> bool {
        if (u == n) {
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    bool ea = (A.mask[i] >> j) & 1ULL;
                    bool eb = (B.mask[perm[i]] >> perm[j]) & 1ULL;
                    if (ea != eb) return false;
                }
            }
            return true;
        }
        if (parent[u] != -1) {
            for (int v : B.adj[perm[parent[u]]]) {
                if (!check_v(u, v)) continue;
                perm[u] = v; used[v] = 1;
                if (self(self, u + 1)) return true;
                perm[u] = -1; used[v] = 0;
            }
        } else {
            for (int v = 0; v < n; ++v) {
                if (!check_v(u, v)) continue;
                perm[u] = v; used[v] = 1;
                if (self(self, u + 1)) return true;
                perm[u] = -1; used[v] = 0;
            }
        }
        return false;
    };
    return dfs(dfs, 0);
}

// Exhaustive exact gon(G) and mfgon(G) for small graphs directly from Definition 8.
static int exact_gon(const Graph& G) {
    std::vector<int> D(G.n, 0);
    for (int deg = 1; deg <= G.n; ++deg) {
        bool found = false;
        auto rec = [&](auto& self, int start, int rem) -> void {
            if (found) return;
            if (rem == 0) {
                if (has_pos_rank(G, D)) found = true;
                return;
            }
            for (int v = start; v < G.n; ++v) {
                D[v]++;
                self(self, v, rem - 1);
                D[v]--;
                if (found) return;
            }
        };
        rec(rec, 0, deg);
        if (found) return deg;
    }
    return G.n;
}

static int exact_mfgon(const Graph& G) {
    std::vector<int> D(G.n, 0);
    for (int deg = 1; deg <= G.n; ++deg) {
        bool found = false;
        auto rec = [&](auto& self, int start, int rem) -> void {
            if (found) return;
            if (rem == 0) {
                if (has_pos_rank(G, D)) found = true;
                return;
            }
            for (int v = start; v <= G.n - rem; ++v) {
                D[v] = 1;
                self(self, v + 1, rem - 1);
                D[v] = 0;
                if (found) return;
            }
        };
        rec(rec, 0, deg);
        if (found) return deg;
    }
    return G.n;
}

// Check that every connected simple cubic graph on n < max_n_excl satisfies
// gon(G) == mfgon(G) <= max_gon_bound.
struct SmallCubicResult {
    bool holds = true;
    int total_leaves = 0;
    int total_classes = 0;
    int count_33 = 0;
    int count_44 = 0;
    int count_gaps = 0;
    int count_over_bound = 0;
    std::vector<int> leaves_per_n;
    std::vector<int> classes_per_n;
};

static SmallCubicResult check_all_small_cubic(int max_n_excl, int max_gon_bound) {
    SmallCubicResult res;
    for (int n = 4; n < max_n_excl; n += 2) {
        auto leaves = enum_cubic_bfs(n);
        res.leaves_per_n.push_back(static_cast<int>(leaves.size()));
        res.total_leaves += static_cast<int>(leaves.size());

        std::vector<Graph> reps;
        for (const auto& G : leaves) {
            if (!verify_simple_connected_cubic(G)) {
                res.holds = false;
                return res;
            }
            bool seen = false;
            for (const auto& R : reps) {
                if (are_isomorphic(G, R)) {
                    seen = true;
                    break;
                }
            }
            if (!seen) reps.push_back(G);
        }
        // Double-check pairwise non-isomorphism among representatives
        for (size_t i = 0; i < reps.size(); ++i) {
            for (size_t j = i + 1; j < reps.size(); ++j) {
                if (are_isomorphic(reps[i], reps[j])) {
                    res.holds = false;
                    return res;
                }
            }
        }
        res.classes_per_n.push_back(static_cast<int>(reps.size()));
        res.total_classes += static_cast<int>(reps.size());

        for (const auto& R : reps) {
            int g = exact_gon(R);
            int m = exact_mfgon(R);
            if (g == 3 && m == 3) res.count_33++;
            else if (g == 4 && m == 4) res.count_44++;
            if (g != m) {
                res.count_gaps++;
                res.holds = false;
            }
            if (g > max_gon_bound || m > max_gon_bound) {
                res.count_over_bound++;
                res.holds = false;
            }
        }
    }
    return res;
}

// Build k-diamond chain from core graph H on {0..b-1} with ports (p, q) (Definition 9)
static Graph build_diamond_chain(int b, const std::vector<std::pair<int, int>>& core_edges,
                                 int p, int q, int k) {
    std::vector<std::pair<int, int>> edges = core_edges;
    if (k == 0) {
        edges.push_back({p, q});
        return make_graph(b, edges);
    }
    int n = b + 4 * k;
    for (int i = 0; i < k; ++i) {
        int a = b + 4 * i;
        int x = a + 1;
        int y = a + 2;
        int bi = a + 3;
        edges.push_back({a, x});
        edges.push_back({a, y});
        edges.push_back({x, y});
        edges.push_back({x, bi});
        edges.push_back({y, bi});
        if (i + 1 < k) edges.push_back({bi, b + 4 * (i + 1)});
    }
    edges.push_back({p, b});
    edges.push_back({b + 4 * (k - 1) + 3, q});
    return make_graph(n, edges);
}

// Exhaustively verify gon(G) == 4 and mfgon(G) == 5 using positive-rank witnesses
// plus complete enumeration of all effective degree-3 and 0/1 degree-4 divisors.
struct Gap45Check {
    bool holds = false;
    int64_t eff3_tested = 0;
    int64_t mf4_tested = 0;
    bool witness4_ok = false;
    bool witness5_ok = false;
    bool no_eff3_pos = false;
    bool no_mf4_pos = false;
};

static Gap45Check check_gap_4_5(const Graph& G,
                                const std::vector<int>& wit4,
                                const std::vector<int>& wit5) {
    Gap45Check out;
    if (!verify_simple_connected_cubic(G)) return out;

    int deg4 = 0, deg5 = 0;
    for (int v = 0; v < G.n; ++v) {
        if (wit4[v] < 0) return out;
        if (wit5[v] < 0 || wit5[v] > 1) return out;
        deg4 += wit4[v];
        deg5 += wit5[v];
    }
    if (deg4 != 4 || deg5 != 5) return out;

    out.witness4_ok = has_pos_rank(G, wit4);
    out.witness5_ok = has_pos_rank(G, wit5);

    // Exhaustively test all effective degree-3 divisors
    std::vector<int> D(G.n, 0);
    bool found_eff3 = false;
    for (int i = 0; i < G.n; ++i) {
        D[i]++;
        for (int j = i; j < G.n; ++j) {
            D[j]++;
            for (int k = j; k < G.n; ++k) {
                D[k]++;
                out.eff3_tested++;
                if (has_pos_rank(G, D)) found_eff3 = true;
                D[k]--;
            }
            D[j]--;
        }
        D[i]--;
    }
    out.no_eff3_pos = !found_eff3;

    // Exhaustively test all 0/1 degree-4 divisors
    bool found_mf4 = false;
    for (int a = 0; a < G.n; ++a) {
        D[a] = 1;
        for (int b = a + 1; b < G.n; ++b) {
            D[b] = 1;
            for (int c = b + 1; c < G.n; ++c) {
                D[c] = 1;
                for (int d = c + 1; d < G.n; ++d) {
                    D[d] = 1;
                    out.mf4_tested++;
                    if (has_pos_rank(G, D)) found_mf4 = true;
                    D[d] = 0;
                }
                D[c] = 0;
            }
            D[b] = 0;
        }
        D[a] = 0;
    }
    out.no_mf4_pos = !found_mf4;

    out.holds = out.witness4_ok && out.witness5_ok && out.no_eff3_pos && out.no_mf4_pos;
    return out;
}

// Verify ChainCharSpec (Definition 13), harmonicity of g and G1, and the finite
// Steps 4(b) and 5 residue certificates that close k >= 4.
struct CoreSpec {
    std::string name;
    int b;
    int p;
    int q;
    int v_star;
    int64_t s;
    int64_t c0;
    std::vector<std::pair<int, int>> edges;
    std::vector<int64_t> Hv;
    bool has_twin_ha;
    int twin_u, twin_v; // ha(twin_u) = 1, ha(twin_v) = 2
};

struct SpecCheckResult {
    bool holds = false;
    int s4b_paired_hits = 0;
    int s4b_triple_hits = 0;
    int s4b_triple_valid = 0;
    int s5_nb1_valid = 0;
    int s5_nb0_valid = 0;
};

static SpecCheckResult check_chain_char_spec(const CoreSpec& sp) {
    SpecCheckResult res;
    Graph H = make_graph(sp.b, sp.edges);

    // Condition 1: s > 0, 2s < c0 < 6s, 4s does not divide c0
    if (!(sp.s > 0 && 2 * sp.s < sp.c0 && sp.c0 < 6 * sp.s && (sp.c0 % (4 * sp.s)) != 0)) {
        return res;
    }
    // Condition 2: Hv(p) = 0, Hv(q) = 2s - c0, -c0 < Hv(u) <= 0
    if (static_cast<int>(sp.Hv.size()) != sp.b) return res;
    if (sp.Hv[sp.p] != 0 || sp.Hv[sp.q] != 2 * sp.s - sp.c0) return res;
    for (int u = 0; u < sp.b; ++u) {
        if (!(-sp.c0 < sp.Hv[u] && sp.Hv[u] <= 0)) return res;
    }
    // Condition 3: residues c0 * m mod s for -3 <= m <= 3 pairwise distinct
    std::vector<int64_t> residues;
    for (int m = -3; m <= 3; ++m) residues.push_back(mod_pos(sp.c0 * m, sp.s));
    std::sort(residues.begin(), residues.end());
    if (std::unique(residues.begin(), residues.end()) != residues.end()) return res;

    // Condition 4: p and q non-adjacent in H, deg_H(p) == 2, deg_H(q) == 2
    if ((H.mask[sp.p] >> sp.q) & 1ULL) return res;
    if (H.adj[sp.p].size() != 2u || H.adj[sp.q].size() != 2u) return res;

    // Core Laplacian identity: L_H(Hv) = 2s * ((p) - (q))
    for (int v = 0; v < sp.b; ++v) {
        int64_t lv = 0;
        for (int u : H.adj[v]) lv += (sp.Hv[v] - sp.Hv[u]);
        int64_t expected = (v == sp.p) ? (2 * sp.s) : ((v == sp.q) ? (-2 * sp.s) : 0);
        if (lv != expected) return res;
    }

    // Condition 5 & G1 parity-lift harmonicity explicitly checked on G_k for k = 1..5
    for (int k = 1; k <= 5; ++k) {
        Graph Gk = build_diamond_chain(sp.b, sp.edges, sp.p, sp.q, k);
        if (!verify_simple_connected_cubic(Gk)) return res;
        int64_t N = 4 * sp.s * k + sp.c0;
        std::vector<int64_t> g(Gk.n, 0);
        for (int v = 0; v < sp.b; ++v) {
            g[v] = (v == sp.p) ? 0 : (N + sp.Hv[v]);
        }
        for (int i = 0; i < k; ++i) {
            int a = sp.b + 4 * i;
            g[a] = sp.s * (4 * i + 2);
            g[a + 1] = sp.s * (4 * i + 3);
            g[a + 2] = sp.s * (4 * i + 3);
            g[a + 3] = sp.s * (4 * i + 4);
        }
        for (int v = 0; v < Gk.n; ++v) {
            int64_t lg = 0;
            for (int u : Gk.adj[v]) lg += (g[v] - g[u]);
            int64_t expected = 0;
            if (v == sp.p) expected = -2 * N;
            else if (v < sp.b && ((H.mask[sp.p] >> v) & 1ULL)) expected = N;
            if (lg != expected) return res;
        }
        if (k >= 2) {
            std::vector<int64_t> G1(Gk.n, 0);
            int a0 = sp.b, x0 = sp.b + 1, y0 = sp.b + 2;
            for (int v = 0; v < Gk.n; ++v) {
                int64_t j0 = (v == x0) ? 1 : ((v == y0) ? 3 : 0);
                int64_t ind = (v == sp.p || v == a0 || v == x0) ? 1 : 0;
                G1[v] = 4 * g[v] + N * j0 + 4 * N * ind;
            }
            for (int v = 0; v < Gk.n; ++v) {
                int64_t lG1 = 0;
                for (int u : Gk.adj[v]) lG1 += (G1[v] - G1[u]);
                if (mod_pos(lG1, 8 * N) != 0) return res;
            }
            // Also check Step 5 parity-lift exclusion on k = 4, 5
            if (k >= 4) {
                int x1 = sp.b + 5, y1 = sp.b + 6, b_km2 = sp.b + 4 * (k - 2) + 3;
                int64_t G1_M1 = G1[x1] + G1[y1] + 2 * G1[b_km2];
                int b_km1 = sp.b + 4 * (k - 1) + 3;

                // Family 1: (q) + (a0) + B, C(B) = 4k + 2
                int b1_u, b1_v;
                if (k % 2 == 0) {
                    int r = k / 2;
                    b1_u = sp.b + 4 * (r - 1) + 3;
                    b1_v = sp.b + 4 * r;
                } else {
                    int r = k / 2;
                    b1_u = sp.b + 4 * r + 1;
                    b1_v = sp.b + 4 * r + 2;
                }
                int64_t G1_F1 = G1[sp.q] + G1[a0] + G1[b1_u] + G1[b1_v];
                if (mod_pos(G1_F1 - G1_M1, 8 * N) != 4 * N) return res;

                // Family 2: (p) + (b_{k-1}) + B, C(B) = 4k + 6
                int b2_u, b2_v;
                if (k % 2 == 0) {
                    int r = k / 2;
                    b2_u = sp.b + 4 * r + 1;
                    b2_v = sp.b + 4 * r + 2;
                } else {
                    int r = k / 2;
                    b2_u = sp.b + 4 * r + 3;
                    b2_v = sp.b + 4 * (r + 1);
                }
                int64_t G1_F2 = G1[sp.p] + G1[b_km1] + G1[b2_u] + G1[b2_v];
                if (mod_pos(G1_F2 - G1_M1, 8 * N) != 4 * N) return res;
            }
        }
    }

    // Twin character ha harmonic mod 3 if present
    if (sp.has_twin_ha) {
        if (sp.twin_u == sp.p || sp.twin_u == sp.q || sp.twin_v == sp.p || sp.twin_v == sp.q) {
            return res;
        }
        std::vector<int64_t> ha(sp.b, 0);
        ha[sp.twin_u] = 1;
        ha[sp.twin_v] = 2;
        for (int v = 0; v < sp.b; ++v) {
            int64_t lh = 0;
            for (int u : H.adj[v]) lh += (ha[v] - ha[u]);
            if (mod_pos(lh, 3) != 0) return res;
        }
    }

    // T_0 tags: 0..b-1 (core), b (a0: C=2), b+1 (b_{k-1}: C=4k)
    const int T0 = sp.b + 2;
    auto tag_Hv = [&](int t) -> int64_t { return t < sp.b ? sp.Hv[t] : 0; };
    auto tag_Ck = [&](int t) -> int64_t { return t == sp.b + 1 ? 4 : 0; };
    auto tag_C0 = [&](int t) -> int64_t { return t == sp.b ? 2 : 0; };

    // Step 4(b) Paired case: (v*) + (w) + B
    for (int w = 0; w < T0; ++w) {
        int64_t hv_sum = tag_Hv(sp.v_star) + tag_Hv(w);
        for (int m = -3; m <= 3; ++m) {
            if (mod_pos(hv_sum - sp.c0 * m, sp.s) == 0) res.s4b_paired_hits++;
        }
    }
    if (res.s4b_paired_hits != 0) return res;

    // Step 4(b) Triple case: (v*) + (t1) + (t2) + (t3)
    bool all_s4b_are_8k_plus_6 = true;
    for (int t1 = 0; t1 < T0; ++t1) {
        for (int t2 = t1; t2 < T0; ++t2) {
            for (int t3 = t2; t3 < T0; ++t3) {
                int64_t hv_sum = tag_Hv(sp.v_star) + tag_Hv(t1) + tag_Hv(t2) + tag_Hv(t3);
                int64_t ak = tag_Ck(t1) + tag_Ck(t2) + tag_Ck(t3);
                int64_t a0 = tag_C0(t1) + tag_C0(t2) + tag_C0(t3);
                for (int m = -3; m <= 3; ++m) {
                    int64_t diff = hv_sum - sp.c0 * m;
                    if (diff % sp.s != 0) continue;
                    res.s4b_triple_hits++;
                    int64_t qint = diff / sp.s;
                    int64_t alpha = ak - 4 * m;
                    int64_t beta = a0 + qint;
                    // Need exists k >= 4: 10 <= alpha*k + beta <= 16k - 2
                    if (exists_k_ge_4(alpha, beta - 10, 16 - alpha, -2 - beta)) {
                        res.s4b_triple_valid++;
                        if (!(alpha == 8 && beta == 6 && m == -2)) {
                            all_s4b_are_8k_plus_6 = false;
                        }
                    }
                }
            }
        }
    }
    if (!all_s4b_are_8k_plus_6 || res.s4b_triple_valid == 0) return res;

    // Step 5 (nb = 1): distinct pairs {t1, t2} in T0 plus one block B
    bool nb1_exact_two = true;
    bool saw_q_a0 = false, saw_p_bkm1 = false;
    for (int t1 = 0; t1 < T0; ++t1) {
        for (int t2 = t1 + 1; t2 < T0; ++t2) {
            int64_t hv_sum = tag_Hv(t1) + tag_Hv(t2);
            int64_t ak = tag_Ck(t1) + tag_Ck(t2);
            int64_t a0 = tag_C0(t1) + tag_C0(t2);
            for (int m = -3; m <= 3; ++m) {
                int64_t diff = hv_sum - sp.c0 * m;
                if (diff % sp.s != 0) continue;
                int64_t qint = diff / sp.s;
                int64_t alpha = 8 + 4 * m - ak;
                int64_t beta = 6 - qint - a0;
                if (mod_pos(beta, 4) != 2) continue;
                if (exists_k_ge_4(alpha, beta - 6, 8 - alpha, -2 - beta)) {
                    res.s5_nb1_valid++;
                    if (t1 == sp.q && t2 == sp.b && m == -1 && alpha == 4 && beta == 2) {
                        saw_q_a0 = true;
                    } else if (t1 == sp.p && t2 == sp.b + 1 && m == 0 && alpha == 4 && beta == 6) {
                        saw_p_bkm1 = true;
                    } else {
                        nb1_exact_two = false;
                    }
                }
            }
        }
    }
    if (!nb1_exact_two || !saw_q_a0 || !saw_p_bkm1 || res.s5_nb1_valid != 2) return res;

    // Step 5 (nb = 0): 4-subsets of T0
    bool nb0_all_excluded = true;
    for (int t1 = 0; t1 < T0; ++t1) {
        for (int t2 = t1 + 1; t2 < T0; ++t2) {
            for (int t3 = t2 + 1; t3 < T0; ++t3) {
                for (int t4 = t3 + 1; t4 < T0; ++t4) {
                    int64_t hv_sum = tag_Hv(t1) + tag_Hv(t2) + tag_Hv(t3) + tag_Hv(t4);
                    int64_t ak = tag_Ck(t1) + tag_Ck(t2) + tag_Ck(t3) + tag_Ck(t4);
                    int64_t a0 = tag_C0(t1) + tag_C0(t2) + tag_C0(t3) + tag_C0(t4);
                    for (int m = -3; m <= 3; ++m) {
                        int64_t diff = hv_sum - sp.c0 * m;
                        if (diff % sp.s != 0) continue;
                        int64_t qint = diff / sp.s;
                        int64_t lhs_k = ak - (8 + 4 * m);
                        int64_t rhs = 6 - qint - a0;
                        bool solves = false;
                        if (lhs_k == 0) {
                            solves = (rhs == 0);
                        } else if (rhs % lhs_k == 0 && (rhs / lhs_k) >= 4) {
                            solves = true;
                        }
                        if (!solves) continue;
                        res.s5_nb0_valid++;
                        if (!sp.has_twin_ha) {
                            nb0_all_excluded = false;
                        } else {
                            int64_t ha_sum = 0;
                            for (int t : {t1, t2, t3, t4}) {
                                if (t >= sp.b) nb0_all_excluded = false;
                                if (t == sp.twin_u) ha_sum += 1;
                                if (t == sp.twin_v) ha_sum += 2;
                            }
                            if (mod_pos(ha_sum, 3) == 0) nb0_all_excluded = false;
                        }
                    }
                }
            }
        }
    }
    if (!nb0_all_excluded) return res;

    res.holds = true;
    return res;
}

int main() {
    // 1. MAIN FINITE CLAIM (Theorem 4): Every connected simple cubic graph on n < 12
    //    vertices satisfies gon(G) = mfgon(G) <= 4.
    //    (Note: n = 0 is not connected; odd n impossible since 3n = 2|E|; n = 2 has max deg 1.)
    auto small_res = check_all_small_cubic(12, 4);
    std::cout << "[Small n<12] holds=" << small_res.holds
              << " leaves=" << small_res.total_leaves
              << " classes=" << small_res.total_classes
              << " (3,3)=" << small_res.count_33
              << " (4,4)=" << small_res.count_44
              << " gaps=" << small_res.count_gaps << "\n";

    // Core data transcribed from Section 2 of the paper
    const CoreSpec specW{
        "W", 8, 2, 0, 4, 127, 672,
        {{0,3},{0,5},{3,5},{1,4},{1,7},{4,7},{1,5},{2,6},{2,7},{3,6},{4,6}},
        {-418, -184, 0, -286, -146, -296, -144, -110},
        false, -1, -1
    };
    const CoreSpec specX{
        "X", 14, 2, 13, 1, 470, 2487,
        {{0,6},{1,7},{2,7},{3,8},{4,8},{5,8},{3,9},{4,9},{5,9},{1,10},
         {3,10},{4,10},{0,11},{1,11},{7,11},{2,12},{5,12},{6,12},{0,13},{6,13}},
        {-1096, -544, 0, -538, -538, -535, -1058, -409, -537, -537, -540, -683, -531, -1547},
        true, 3, 4
    };

    // 2. Minimal 12-vertex witness W_0 (Theorem 1) and remaining short chains
    //    W_1, W_2 (k = 2, 3) and X_0, X_1, X_2, X_3 (k = 0, 1, 2, 3).
    bool short_chains_ok = true;
    int64_t total_eff3 = 0, total_mf4 = 0;

    for (int t = 0; t <= 2; ++t) {
        Graph Wt = build_diamond_chain(specW.b, specW.edges, specW.p, specW.q, t + 1);
        std::vector<int> wit4(Wt.n, 0), wit5(Wt.n, 0);
        wit4[0] = 2; wit4[2] = 1; wit4[8] = 1;
        wit5[2] = 1; wit5[3] = 1; wit5[5] = 1; wit5[8] = 1; wit5[8 + 4 * t + 3] = 1;
        auto chk = check_gap_4_5(Wt, wit4, wit5);
        total_eff3 += chk.eff3_tested;
        total_mf4 += chk.mf4_tested;
        std::cout << "[W_" << t << " n=" << Wt.n << "] holds=" << chk.holds
                  << " eff3=" << chk.eff3_tested << " mf4=" << chk.mf4_tested << "\n";
        if (!chk.holds) short_chains_ok = false;
    }

    for (int t = 0; t <= 3; ++t) {
        Graph Xt = build_diamond_chain(specX.b, specX.edges, specX.p, specX.q, t);
        std::vector<int> wit4(Xt.n, 0), wit5(Xt.n, 0);
        if (t == 0) {
            wit4[0] = 1; wit4[2] = 2; wit4[6] = 1;
            wit5[0] = 1; wit5[6] = 1; wit5[7] = 1; wit5[12] = 1; wit5[13] = 1;
        } else {
            wit4[2] = 1; wit4[14] = 1; wit4[13] = 2;
            wit5[0] = 1; wit5[6] = 1; wit5[7] = 1; wit5[12] = 1; wit5[14] = 1;
        }
        auto chk = check_gap_4_5(Xt, wit4, wit5);
        total_eff3 += chk.eff3_tested;
        total_mf4 += chk.mf4_tested;
        std::cout << "[X_" << t << " n=" << Xt.n << "] holds=" << chk.holds
                  << " eff3=" << chk.eff3_tested << " mf4=" << chk.mf4_tested << "\n";
        if (!chk.holds) short_chains_ok = false;
    }

    // 3. Finite harmonic-character certificates (ChainCharSpec + Steps 4(b) & 5) for k >= 4
    auto specW_res = check_chain_char_spec(specW);
    auto specX_res = check_chain_char_spec(specX);
    std::cout << "[SpecW] holds=" << specW_res.holds
              << " s4b=" << specW_res.s4b_triple_hits << "/" << specW_res.s4b_triple_valid
              << " s5_nb1=" << specW_res.s5_nb1_valid
              << " s5_nb0=" << specW_res.s5_nb0_valid << "\n";
    std::cout << "[SpecX] holds=" << specX_res.holds
              << " s4b=" << specX_res.s4b_triple_hits << "/" << specX_res.s4b_triple_valid
              << " s5_nb1=" << specX_res.s5_nb1_valid
              << " s5_nb0=" << specX_res.s5_nb0_valid << "\n";

    // 4. NEGATIVE CONTROLS (all must be REJECTED by the same checking procedures)
    // Control A: shifted gonality upper bound (<= 3 instead of <= 4) on n < 12
    auto ctrl_shifted_small = check_all_small_cubic(12, 3);
    bool ctrlA_rejected = !ctrl_shifted_small.holds;

    // Control B: run the exact same (4,5)-gap checker on a non-gap 12-vertex simple cubic graph
    // (Mobius ladder Ci_12({1, 6}), which has gon = mfgon = 4)
    std::vector<std::pair<int, int>> m12_edges;
    for (int i = 0; i < 12; ++i) {
        m12_edges.push_back({i, (i + 1) % 12});
        if (i < 6) m12_edges.push_back({i, i + 6});
    }
    Graph M12 = make_graph(12, m12_edges);
    std::vector<int> m12_wit4(12, 0), m12_wit5(12, 0);
    m12_wit4[0] = 1; m12_wit4[1] = 1; m12_wit4[6] = 1; m12_wit4[7] = 1;
    m12_wit5[0] = 1; m12_wit5[1] = 1; m12_wit5[2] = 1; m12_wit5[6] = 1; m12_wit5[7] = 1;
    auto ctrl_m12 = check_gap_4_5(M12, m12_wit4, m12_wit5);
    bool ctrlB_rejected = !ctrl_m12.holds;

    // Control C: run the exact same no-gap check on W_0 (must detect gon < mfgon)
    Graph W0 = build_diamond_chain(specW.b, specW.edges, specW.p, specW.q, 1);
    bool ctrlC_rejected = !(exact_gon(W0) == exact_mfgon(W0));

    // Control D: corrupt Hv^{(W)}[0] by +1 and run check_chain_char_spec
    CoreSpec badSpecW = specW;
    badSpecW.Hv[0] += 1;
    auto ctrl_bad_spec = check_chain_char_spec(badSpecW);
    bool ctrlD_rejected = !ctrl_bad_spec.holds;

    bool all_controls_rejected = ctrlA_rejected && ctrlB_rejected && ctrlC_rejected && ctrlD_rejected;
    std::cout << "[Controls] shifted_small_rej=" << ctrlA_rejected
              << " m12_gap45_rej=" << ctrlB_rejected
              << " w0_nogap_rej=" << ctrlC_rejected
              << " bad_specW_rej=" << ctrlD_rejected << "\n";

    bool all_claims_hold = small_res.holds && short_chains_ok && specW_res.holds && specX_res.holds;
    std::string result_str = (all_claims_hold && all_controls_rejected) ? "HOLDS" : "FAILS";
    std::string control_str = all_controls_rejected ? "REJECTED" : "ACCEPTED";

    std::ostringstream nums;
    nums << "n<12 leaves=" << small_res.total_leaves << " [";
    for (size_t i = 0; i < small_res.leaves_per_n.size(); ++i) {
        if (i) nums << ",";
        nums << small_res.leaves_per_n[i];
    }
    nums << "], classes=" << small_res.total_classes << " [";
    for (size_t i = 0; i < small_res.classes_per_n.size(); ++i) {
        if (i) nums << ",";
        nums << small_res.classes_per_n[i];
    }
    nums << "], (3,3)=" << small_res.count_33
         << ", (4,4)=" << small_res.count_44
         << ", gaps=" << small_res.count_gaps
         << "; short_chains(W0..W2,X0..X3) eff3_tested=" << total_eff3
         << ", mf4_tested=" << total_mf4
         << "; SpecW s4b=" << specW_res.s4b_triple_hits << "/" << specW_res.s4b_triple_valid
         << " s5=" << specW_res.s5_nb1_valid << "/" << specW_res.s5_nb0_valid
         << "; SpecX s4b=" << specX_res.s4b_triple_hits << "/" << specX_res.s4b_triple_valid
         << " s5=" << specX_res.s5_nb1_valid << "/" << specX_res.s5_nb0_valid
         << "; ctrl_n<12_over3=" << ctrl_shifted_small.count_over_bound;

    std::cout
        << "{\"result\": \"" << result_str << "\", "
        << "\"checked\": \"All connected simple cubic graphs on n<12 (n=4,6,8,10 via BFS enumeration, exact isomorphism deduplication, and self-verifying Dhar burning for gon and mfgon); exhaustive gon=4 and mfgon=5 verification on W_0,W_1,W_2 and X_0,X_1,X_2,X_3; exact ChainCharSpec, G1 parity-lift, Step 4(b), and Step 5 residue certificates for H_W and H_X\", "
        << "\"not_checked\": \"Symbolic induction for all infinitely many k>=4 in W_t and X_t beyond the finite core certificates, non-simple loopless multigraph census, and Lean 4 kernel replay\", "
        << "\"control\": \"" << control_str << "\", "
        << "\"numbers\": \"" << nums.str() << "\"}"
        << std::endl;

    return 0;
}
