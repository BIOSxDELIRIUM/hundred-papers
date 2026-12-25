#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <functional>
#include <iostream>
#include <limits>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace {

constexpr int INF = 1e9;

// 3-bit truth patterns in column order (P, Q, R): bit 2 = P, bit 1 = Q, bit 0 = R.
// Paper Section 1: a=000, b=010, c=100, d=001, e=111.
constexpr std::array<int, 5> PAPER_PATTERNS = {
    0b000, // a
    0b010, // b
    0b100, // c
    0b001, // d
    0b111  // e
};

// Corrupted pattern set for negative control: flip 1 bit in e (111 -> 110).
// Here (000,001) differs only in R, (010,110) only in P, (100,110) only in Q,
// so 6 worlds suffice (2 copies of 110, 1 copy of each other pattern).
constexpr std::array<int, 5> CORRUPTED_PATTERNS = {
    0b000, // a
    0b010, // b
    0b100, // c
    0b001, // d
    0b110  // corrupted e
};

struct ConcreteResult {
    bool valid_tree = false;
    bool injective = false;
    bool exact_patterns = false;
    bool eq1_holds = false;
    bool thm31_fixed_matches = false;
    bool thm31_adaptive_matches = false;
    std::array<int, 8> L_fixed_bfs{};
    std::array<int, 8> L_adaptive_dp{};
    bool is_minimal_nonface = false;
};

// Independently checks a concrete unweighted tree directly from Section 2-4 definitions:
// - computes raw station direction readings D_s(x),
// - verifies Eq. (1): D_s(x) != D_s(y) <=> s in [x,y],
// - computes exact optimal fixed-route cost L_fixed(I) via BFS over all walks from root,
// - computes exact optimal adaptive-walk cost L_adaptive(I) via exact minimax DP,
// - cross-checks both against Theorem 3.1 (2*b_I - h_I and h_I).
ConcreteResult analyze_concrete_tree(
    int V,
    const std::vector<std::vector<int>>& adj,
    int root,
    const std::vector<int>& world_pos,
    const std::vector<int>& pat,
    const std::array<int, 5>& expected_patterns
) {
    ConcreteResult res;
    const int N = static_cast<int>(world_pos.size());
    if (V <= 0 || V > 16 || N <= 0 || N > 8 || static_cast<int>(pat.size()) != N) {
        return res;
    }

    // 1. Verify adj is a tree rooted at root.
    int edge_deg_sum = 0;
    for (int v = 0; v < V; ++v) edge_deg_sum += static_cast<int>(adj[v].size());
    if (edge_deg_sum != 2 * (V - 1)) return res;

    std::vector<int> par(V, -1), dep(V, -1), order;
    order.reserve(V);
    {
        std::queue<int> q;
        dep[root] = 0;
        q.push(root);
        while (!q.empty()) {
            int u = q.front();
            q.pop();
            order.push_back(u);
            for (int nb : adj[u]) {
                if (dep[nb] == -1) {
                    dep[nb] = dep[u] + 1;
                    par[nb] = u;
                    q.push(nb);
                }
            }
        }
    }
    if (static_cast<int>(order.size()) != V) return res;
    res.valid_tree = true;

    // 2. Check injective placement and exact set of 5 truth patterns.
    {
        std::vector<bool> used(V, false);
        res.injective = true;
        for (int w = 0; w < N; ++w) {
            int p = world_pos[w];
            if (p < 0 || p >= V || used[p]) {
                res.injective = false;
                break;
            }
            used[p] = true;
        }
        std::set<int> got(pat.begin(), pat.end());
        std::set<int> want(expected_patterns.begin(), expected_patterns.end());
        res.exact_patterns = (got == want);
    }
    if (!res.injective) return res;

    // 3. Compute exact readings D[s][w] and all-pairs tree distances dist_v[s][u].
    std::vector<std::vector<int>> D(V, std::vector<int>(N, -1));
    std::vector<std::vector<int>> dist_v(V, std::vector<int>(V, -1));
    for (int s = 0; s < V; ++s) {
        std::vector<int> first_step(V, -1);
        std::queue<int> q;
        dist_v[s][s] = 0;
        q.push(s);
        while (!q.empty()) {
            int u = q.front();
            q.pop();
            for (int nb : adj[u]) {
                if (dist_v[s][nb] == -1) {
                    dist_v[s][nb] = dist_v[s][u] + 1;
                    first_step[nb] = (u == s) ? nb : first_step[u];
                    q.push(nb);
                }
            }
        }
        for (int w = 0; w < N; ++w) {
            D[s][w] = first_step[world_pos[w]]; // -1 means "here"
        }
    }

    // 4. Verify Eq. (1) and build pair-separation bitmasks for every station s.
    res.eq1_holds = true;
    std::vector<std::pair<int, int>> pairs;
    for (int x = 0; x < N; ++x) {
        for (int y = x + 1; y < N; ++y) {
            pairs.emplace_back(x, y);
        }
    }
    const int P_cnt = static_cast<int>(pairs.size());
    std::vector<uint32_t> sep_mask(V, 0);
    for (int s = 0; s < V; ++s) {
        uint32_t sm = 0;
        for (int pid = 0; pid < P_cnt; ++pid) {
            int x = pairs[pid].first;
            int y = pairs[pid].second;
            bool diff_reading = (D[s][x] != D[s][y]);
            bool on_path = (dist_v[world_pos[x]][s] + dist_v[s][world_pos[y]] ==
                            dist_v[world_pos[x]][world_pos[y]]);
            if (diff_reading != on_path) res.eq1_holds = false;
            if (diff_reading) sm |= (1u << pid);
        }
        sep_mask[s] = sm;
    }

    // 5. Direct fixed-route optimal cost via exact BFS over (current_vertex, visited_set).
    const uint32_t num_masks = 1u << V;
    std::vector<uint32_t> union_sep(num_masks, 0);
    for (uint32_t m = 1; m < num_masks; ++m) {
        int b = std::countr_zero(m);
        union_sep[m] = union_sep[m ^ (1u << b)] | sep_mask[b];
    }

    const int total_states = V * static_cast<int>(num_masks);
    std::vector<int> walk_dist(total_states, INF);
    {
        std::queue<int> q;
        int start_state = (root << V) | static_cast<int>(1u << root);
        walk_dist[start_state] = 0;
        q.push(start_state);
        while (!q.empty()) {
            int cur = q.front();
            q.pop();
            int v = cur >> V;
            uint32_t m = static_cast<uint32_t>(cur) & (num_masks - 1u);
            int nd = walk_dist[cur] + 1;
            for (int nb : adj[v]) {
                uint32_t nm = m | (1u << nb);
                int ns = (nb << V) | static_cast<int>(nm);
                if (walk_dist[ns] == INF) {
                    walk_dist[ns] = nd;
                    q.push(ns);
                }
            }
        }
    }

    res.L_fixed_bfs[0] = 0;
    for (int maskI = 1; maskI <= 7; ++maskI) {
        uint32_t req = 0;
        for (int pid = 0; pid < P_cnt; ++pid) {
            int x = pairs[pid].first;
            int y = pairs[pid].second;
            if ((pat[x] & maskI) != (pat[y] & maskI)) req |= (1u << pid);
        }
        int best = INF;
        for (uint32_t m = 1; m < num_masks; ++m) {
            if ((union_sep[m] & req) != req) continue;
            for (int v = 0; v < V; ++v) {
                int d = walk_dist[(v << V) | static_cast<int>(m)];
                if (d < best) best = d;
            }
        }
        res.L_fixed_bfs[maskI] = best;
    }

    // 6. Direct adaptive-walk optimal cost via exact minimax DP over (vertex, active_worlds).
    res.L_adaptive_dp[0] = 0;
    const uint32_t all_worlds = (1u << N) - 1u;
    std::vector<std::vector<int>> dp(V, std::vector<int>(1u << N, INF));
    std::vector<int> split_cost(V, INF);
    for (int maskI = 1; maskI <= 7; ++maskI) {
        for (uint32_t A = 1; A <= all_worlds; ++A) {
            int first_w = std::countr_zero(A);
            int val0 = pat[first_w] & maskI;
            bool constant = true;
            for (uint32_t mm = A; mm; mm &= mm - 1u) {
                int w = std::countr_zero(mm);
                if ((pat[w] & maskI) != val0) {
                    constant = false;
                    break;
                }
            }
            if (constant) {
                for (int v = 0; v < V; ++v) dp[v][A] = 0;
                continue;
            }

            for (int u = 0; u < V; ++u) {
                int keys[8];
                uint32_t groups[8];
                int ng = 0;
                for (uint32_t mm = A; mm; mm &= mm - 1u) {
                    int w = std::countr_zero(mm);
                    int r = D[u][w];
                    int idx = -1;
                    for (int k = 0; k < ng; ++k) {
                        if (keys[k] == r) {
                            idx = k;
                            break;
                        }
                    }
                    if (idx == -1) {
                        keys[ng] = r;
                        groups[ng] = (1u << w);
                        ++ng;
                    } else {
                        groups[idx] |= (1u << w);
                    }
                }
                if (ng >= 2) {
                    int worst = 0;
                    for (int k = 0; k < ng; ++k) {
                        worst = std::max(worst, dp[u][groups[k]]);
                    }
                    split_cost[u] = worst;
                } else {
                    split_cost[u] = INF;
                }
            }

            for (int v = 0; v < V; ++v) {
                int best = INF;
                for (int nb : adj[v]) {
                    if (split_cost[nb] < INF) {
                        best = std::min(best, 1 + split_cost[nb]);
                    }
                }
                dp[v][A] = best;
            }

            for (int iter = 0; iter < V; ++iter) {
                bool changed = false;
                for (int v = 0; v < V; ++v) {
                    for (int nb : adj[v]) {
                        if (split_cost[nb] == INF && dp[nb][A] < INF && dp[nb][A] + 1 < dp[v][A]) {
                            dp[v][A] = dp[nb][A] + 1;
                            changed = true;
                        }
                    }
                }
                if (!changed) break;
            }
        }

        // Initial free reading at root partitions all_worlds.
        int keys[8];
        uint32_t groups[8];
        int ng = 0;
        for (int w = 0; w < N; ++w) {
            int r = D[root][w];
            int idx = -1;
            for (int k = 0; k < ng; ++k) {
                if (keys[k] == r) {
                    idx = k;
                    break;
                }
            }
            if (idx == -1) {
                keys[ng] = r;
                groups[ng] = (1u << w);
                ++ng;
            } else {
                groups[idx] |= (1u << w);
            }
        }
        int ans = 0;
        for (int k = 0; k < ng; ++k) {
            ans = std::max(ans, dp[root][groups[k]]);
        }
        res.L_adaptive_dp[maskI] = ans;
    }

    // 7. Cross-check against Theorem 3.1 (H_I, 2*b_I - h_I, h_I).
    std::vector<uint32_t> anc(V, 0);
    anc[root] = (1u << root);
    for (int v : order) {
        if (v != root) anc[v] = anc[par[v]] | (1u << v);
    }
    res.thm31_fixed_matches = true;
    res.thm31_adaptive_matches = true;
    for (int maskI = 1; maskI <= 7; ++maskI) {
        uint32_t H = (1u << root);
        for (int pid = 0; pid < P_cnt; ++pid) {
            int x = pairs[pid].first;
            int y = pairs[pid].second;
            if ((pat[x] & maskI) != (pat[y] & maskI)) {
                H |= (anc[world_pos[x]] & anc[world_pos[y]]);
            }
        }
        int b = static_cast<int>(std::popcount(H)) - 1;
        int h = 0;
        for (uint32_t mm = H; mm; mm &= mm - 1u) {
            int v = std::countr_zero(mm);
            h = std::max(h, dep[v]);
        }
        if (2 * b - h != res.L_fixed_bfs[maskI]) res.thm31_fixed_matches = false;
        if (h != res.L_adaptive_dp[maskI]) res.thm31_adaptive_matches = false;
    }

    // 8. Check if {P,Q,R} (maskI = 7) is a minimal nonface for some travel budget L.
    int max_proper = 0;
    for (int maskI = 0; maskI <= 6; ++maskI) {
        max_proper = std::max(max_proper, res.L_fixed_bfs[maskI]);
    }
    res.is_minimal_nonface = (max_proper < res.L_fixed_bfs[7]);
    return res;
}

// Exhaustive contracted-tree generator for N labeled worlds.
// Every leaf holds a world; every internal non-world vertex (and empty root) has >= 2 children.
// An empty degree-1 root shifts all nonempty L_fixed(I) by the same additive constant (since
// each of P, Q, R is non-constant on the 5 patterns), so it never affects minimal-nonface status.
struct TreeGenState {
    int N = 0;
    int num_nodes = 0;
    int parent[16]{};
    int world_pos[8]{};
};

void gen_forest(TreeGenState& st, uint32_t rem, int parent_node, int min_blocks,
                const std::function<void()>& cb);

void gen_tree(TreeGenState& st, uint32_t mask, int parent_node,
              const std::function<void()>& cb) {
    // Case 1: root vertex holds one of the worlds in mask.
    for (uint32_t mm = mask; mm; mm &= mm - 1u) {
        int w = std::countr_zero(mm);
        int u = st.num_nodes++;
        st.parent[u] = parent_node;
        st.world_pos[w] = u;
        uint32_t rem = mask ^ (1u << w);
        if (rem == 0u) {
            cb();
        } else {
            gen_forest(st, rem, u, 1, cb);
        }
        st.world_pos[w] = -1;
        st.num_nodes--;
    }

    // Case 2: root vertex is empty and has >= 2 child subtrees.
    if (std::popcount(mask) >= 2) {
        int u = st.num_nodes++;
        st.parent[u] = parent_node;
        gen_forest(st, mask, u, 2, cb);
        st.num_nodes--;
    }
}

void gen_forest(TreeGenState& st, uint32_t rem, int parent_node, int min_blocks,
                const std::function<void()>& cb) {
    uint32_t lsb = rem & (~rem + 1u);
    uint32_t rest = rem ^ lsb;
    uint32_t sub = rest;
    while (true) {
        uint32_t B = lsb | sub;
        uint32_t next_rem = rem ^ B;
        if (next_rem == 0u) {
            if (min_blocks <= 1) {
                gen_tree(st, B, parent_node, cb);
            }
        } else {
            gen_tree(st, B, parent_node, [&]() {
                gen_forest(st, next_rem, parent_node, 1, cb);
            });
        }
        if (sub == 0u) break;
        sub = (sub - 1u) & rest;
    }
}

struct SearchSummary {
    int N = 0;
    uint64_t trees_checked = 0;
    uint64_t placements_checked = 0;
    uint64_t hull_candidates = 0;
    uint64_t verified_weighted_witnesses = 0;
    int sample_crosschecked = 0;
    bool sample_all_ok = true;
    bool has_bfs_verified_witness = false;
    int best_witness_V = INF;
    ConcreteResult best_witness_bfs;
};

SearchSummary search_exact_N(int N, const std::array<int, 5>& patterns, bool crosscheck_sample) {
    SearchSummary sum;
    sum.N = N;

    TreeGenState st;
    st.N = N;
    for (int i = 0; i < 8; ++i) st.world_pos[i] = -1;

    std::vector<std::vector<int>> best_adj;
    std::vector<int> best_world_pos;
    std::vector<int> best_pat;

    const int dup_limit = (N == 5) ? 1 : 5;

    auto on_tree = [&]() {
        sum.trees_checked++;
        const int V = st.num_nodes;
        uint32_t anc_mask[16];
        int depth[16];
        anc_mask[0] = 1u;
        depth[0] = 0;
        for (int v = 1; v < V; ++v) {
            anc_mask[v] = anc_mask[st.parent[v]] | (1u << v);
            depth[v] = depth[st.parent[v]] + 1;
        }

        // Precompute path [o, g(x,y)] masks for all pairs of worlds.
        uint32_t pair_og[6][6];
        for (int x = 0; x < N; ++x) {
            for (int y = x + 1; y < N; ++y) {
                pair_og[x][y] = anc_mask[st.world_pos[x]] & anc_mask[st.world_pos[y]];
            }
        }

        int pat[6];
        for (int k = 0; k < 5; ++k) pat[k] = patterns[k];

        for (int dup = 0; dup < dup_limit; ++dup) {
            if (N == 6) pat[5] = patterns[dup];
            sum.placements_checked++;

            uint32_t H_P = 1u, H_Q = 1u, H_R = 1u;
            for (int x = 0; x < N; ++x) {
                for (int y = x + 1; y < N; ++y) {
                    int diff = pat[x] ^ pat[y];
                    if (diff == 0) continue;
                    uint32_t og = pair_og[x][y];
                    if (diff & 4) H_P |= og;
                    if (diff & 2) H_Q |= og;
                    if (diff & 1) H_R |= og;
                }
            }
            uint32_t H_PQ = H_P | H_Q;
            uint32_t H_PR = H_P | H_R;
            uint32_t H_QR = H_Q | H_R;
            uint32_t H_PQR = H_PQ | H_R;

            // Necessary condition over ALL positive edge-length assignments:
            // if H_J == H_PQR for any proper subset J, then L_fixed(J) == L_fixed(PQR)
            // identically for every positive edge-length assignment.
            if (H_PQ != H_PQR && H_PR != H_PQR && H_QR != H_PQR) {
                sum.hull_candidates++;

                // Construct explicit positive integer edge lengths making {P,Q,R} a minimal nonface.
                bool has_child_in_H[16]{};
                for (int v = 1; v < V; ++v) {
                    if (H_PQR & (1u << v)) has_child_in_H[st.parent[v]] = true;
                }
                int vP = -1, vQ = -1, vR = -1, maxD = 0;
                for (int v = 1; v < V; ++v) {
                    if (!(H_PQR & (1u << v))) continue;
                    maxD = std::max(maxD, depth[v]);
                    if (!has_child_in_H[v]) {
                        if (!(H_QR & (1u << v)) && vP == -1) vP = v;
                        if (!(H_PR & (1u << v)) && vQ == -1) vQ = v;
                        if (!(H_PQ & (1u << v)) && vR == -1) vR = v;
                    }
                }
                if (vP != -1 && vQ != -1 && vR != -1) {
                    int len[16];
                    int wdep[16];
                    len[0] = 0;
                    wdep[0] = 0;
                    int V_sub = 1;
                    for (int v = 1; v < V; ++v) {
                        if (v == vP || v == vQ || v == vR) {
                            len[v] = maxD - depth[st.parent[v]];
                        } else {
                            len[v] = 1;
                        }
                        wdep[v] = wdep[st.parent[v]] + len[v];
                        V_sub += len[v];
                    }
                    auto weighted_cost = [&](uint32_t H) {
                        int b = 0, h = 0;
                        for (int v = 1; v < V; ++v) {
                            if (H & (1u << v)) {
                                b += len[v];
                                h = std::max(h, wdep[v]);
                            }
                        }
                        return 2 * b - h;
                    };
                    int cPQ = weighted_cost(H_PQ);
                    int cPR = weighted_cost(H_PR);
                    int cQR = weighted_cost(H_QR);
                    int cPQR = weighted_cost(H_PQR);
                    if (std::max({cPQ, cPR, cQR}) < cPQR) {
                        sum.verified_weighted_witnesses++;
                        if (V_sub < sum.best_witness_V) {
                            sum.best_witness_V = V_sub;
                            best_adj.assign(V_sub, {});
                            int next_id = V;
                            for (int v = 1; v < V; ++v) {
                                int prev = st.parent[v];
                                for (int step = 1; step < len[v]; ++step) {
                                    int mid = next_id++;
                                    best_adj[prev].push_back(mid);
                                    best_adj[mid].push_back(prev);
                                    prev = mid;
                                }
                                best_adj[prev].push_back(v);
                                best_adj[v].push_back(prev);
                            }
                            best_world_pos.assign(st.world_pos, st.world_pos + N);
                            best_pat.assign(pat, pat + N);
                        }
                    }
                }
            }
        }

        // Cross-check Theorem 3.1 directly against walk-BFS & adaptive DP on a sample of trees.
        if (crosscheck_sample && sum.sample_crosschecked < 100 && V <= 10) {
            std::vector<std::vector<int>> adj(V);
            for (int v = 1; v < V; ++v) {
                adj[st.parent[v]].push_back(v);
                adj[v].push_back(st.parent[v]);
            }
            std::vector<int> wp(st.world_pos, st.world_pos + N);
            std::vector<int> vp(N);
            for (int k = 0; k < 5; ++k) vp[k] = patterns[k];
            if (N == 6) vp[5] = patterns[0];
            ConcreteResult cr = analyze_concrete_tree(V, adj, 0, wp, vp, patterns);
            if (!(cr.valid_tree && cr.injective && cr.exact_patterns &&
                  cr.eq1_holds && cr.thm31_fixed_matches && cr.thm31_adaptive_matches)) {
                sum.sample_all_ok = false;
            }
            sum.sample_crosschecked++;
        }
    };

    gen_tree(st, (1u << N) - 1u, -1, on_tree);

    if (sum.best_witness_V <= 15) {
        sum.best_witness_bfs = analyze_concrete_tree(
            sum.best_witness_V, best_adj, 0, best_world_pos, best_pat, patterns
        );
        sum.has_bfs_verified_witness =
            sum.best_witness_bfs.valid_tree &&
            sum.best_witness_bfs.injective &&
            sum.best_witness_bfs.exact_patterns &&
            sum.best_witness_bfs.eq1_holds &&
            sum.best_witness_bfs.thm31_fixed_matches &&
            sum.best_witness_bfs.thm31_adaptive_matches &&
            sum.best_witness_bfs.is_minimal_nonface;
    }
    return sum;
}

// Builds the paper's 7-world witness from Section 5 / Figure 3 with arm length r >= 1.
ConcreteResult check_paper_seven_world_witness(int r, bool corrupt_uR_to_111) {
    // Vertices: 0 is root o (world 0: 111).
    // For arm i in {0(P), 1(Q), 2(R)}: r edges from o to u_i (world 1+2*i: 000),
    // then 1 edge from u_i to v_i (world 2+2*i: 100 / 010 / 001).
    const int V = 1 + 3 * (r + 1);
    std::vector<std::vector<int>> adj(V);
    std::vector<int> world_pos(7, -1);
    std::vector<int> pat = {
        0b111,             // o
        0b000, 0b100,      // u_P, v_P
        0b000, 0b010,      // u_Q, v_Q
        0b000, 0b001       // u_R, v_R
    };
    if (corrupt_uR_to_111) {
        pat[5] = 0b111;    // destroys the R-only disjoint pair (u_R, v_R)
    }

    world_pos[0] = 0;
    int next_v = 1;
    for (int arm = 0; arm < 3; ++arm) {
        int prev = 0;
        for (int step = 0; step < r; ++step) {
            int cur = next_v++;
            adj[prev].push_back(cur);
            adj[cur].push_back(prev);
            prev = cur;
        }
        int u_arm = prev;
        int v_arm = next_v++;
        adj[u_arm].push_back(v_arm);
        adj[v_arm].push_back(u_arm);
        world_pos[1 + 2 * arm] = u_arm;
        world_pos[2 + 2 * arm] = v_arm;
    }

    return analyze_concrete_tree(V, adj, 0, world_pos, pat, PAPER_PATTERNS);
}

// Unified verification procedure for the claim:
// "minimum number of worlds realizing `patterns` with minimal nonface {P,Q,R} is `claimed_min`".
// Supports claimed_min in {6, 7}.
bool check_min_worlds_claim(
    const std::array<int, 5>& patterns,
    int claimed_min,
    const SearchSummary& s5,
    const SearchSummary& s6,
    const ConcreteResult* witness7_r1,
    const ConcreteResult* witness7_r2
) {
    if (s5.trees_checked != 4336 || s6.trees_checked != 91984) return false;
    if (!s5.sample_all_ok || !s6.sample_all_ok) return false;

    if (claimed_min == 6) {
        // Requires N=5 impossible and N=6 achievable.
        return (s5.hull_candidates == 0) && (s6.verified_weighted_witnesses > 0) &&
               s6.has_bfs_verified_witness;
    }
    if (claimed_min == 7) {
        // Requires N=5 impossible, N=6 impossible, and N=7 achievable.
        if (s5.hull_candidates != 0 || s6.hull_candidates != 0) return false;
        if (!witness7_r1 || !witness7_r2) return false;
        auto ok7 = [](const ConcreteResult& w, int r) {
            if (!(w.valid_tree && w.injective && w.exact_patterns && w.eq1_holds &&
                  w.thm31_fixed_matches && w.thm31_adaptive_matches && w.is_minimal_nonface)) {
                return false;
            }
            for (int maskI = 1; maskI <= 7; ++maskI) {
                int q = std::popcount(static_cast<unsigned>(maskI));
                if (w.L_fixed_bfs[maskI] != (2 * q - 1) * r) return false;
                if (w.L_adaptive_dp[maskI] != r) return false;
            }
            return true;
        };
        return ok7(*witness7_r1, 1) && ok7(*witness7_r2, 2);
    }
    return false;
}

} // namespace

int main() {
    // 1. Exhaustive lower-bound verification for the paper's 5 truth patterns (N=5 and N=6),
    //    plus direct walk-BFS / adaptive-DP cross-check on 200 diverse contracted trees.
    SearchSummary paper_n5 = search_exact_N(5, PAPER_PATTERNS, true);
    SearchSummary paper_n6 = search_exact_N(6, PAPER_PATTERNS, true);

    // 2. Direct walk-BFS & adaptive-DP verification of the paper's 7-world witness (r=1, r=2).
    ConcreteResult paper_w7_r1 = check_paper_seven_world_witness(1, false);
    ConcreteResult paper_w7_r2 = check_paper_seven_world_witness(2, false);

    bool main_holds = check_min_worlds_claim(
        PAPER_PATTERNS, 7, paper_n5, paper_n6, &paper_w7_r1, &paper_w7_r2
    );

    // 3. Negative controls using the exact same checking procedures:
    //    Control A: corrupted pattern set (111 -> 110) tested against claimed_min = 7 (must reject; true min is 6).
    SearchSummary ctrl_n5 = search_exact_N(5, CORRUPTED_PATTERNS, false);
    SearchSummary ctrl_n6 = search_exact_N(6, CORRUPTED_PATTERNS, false);
    bool ctrl_corrupted_patterns_accepted = check_min_worlds_claim(
        CORRUPTED_PATTERNS, 7, ctrl_n5, ctrl_n6, nullptr, nullptr
    );

    //    Control B: shifted value claimed_min = 6 on the paper's true patterns (must reject).
    bool ctrl_shifted_min6_accepted = check_min_worlds_claim(
        PAPER_PATTERNS, 6, paper_n5, paper_n6, nullptr, nullptr
    );

    //    Control C: corrupted 7-world witness (replacing u_R's 000 with 111) (must reject).
    ConcreteResult ctrl_bad_w7 = check_paper_seven_world_witness(1, true);
    bool ctrl_bad_w7_accepted = ctrl_bad_w7.is_minimal_nonface;

    bool all_controls_rejected =
        (!ctrl_corrupted_patterns_accepted) &&
        ctrl_n6.has_bfs_verified_witness &&
        (!ctrl_shifted_min6_accepted) &&
        (!ctrl_bad_w7_accepted);

    std::cout << "[Paper patterns {000,010,100,001,111}]\n";
    std::cout << "  N=5: trees=" << paper_n5.trees_checked
              << " placements=" << paper_n5.placements_checked
              << " hull_candidates=" << paper_n5.hull_candidates
              << " bfs_crosschecked=" << paper_n5.sample_crosschecked
              << " ok=" << (paper_n5.sample_all_ok ? "yes" : "no") << "\n";
    std::cout << "  N=6: trees=" << paper_n6.trees_checked
              << " placements=" << paper_n6.placements_checked
              << " hull_candidates=" << paper_n6.hull_candidates
              << " bfs_crosschecked=" << paper_n6.sample_crosschecked
              << " ok=" << (paper_n6.sample_all_ok ? "yes" : "no") << "\n";
    std::cout << "  N=7 (r=1, V=7): fixed(P,PQ,PQR)="
              << paper_w7_r1.L_fixed_bfs[4] << "," << paper_w7_r1.L_fixed_bfs[6] << ","
              << paper_w7_r1.L_fixed_bfs[7]
              << " adaptive=" << paper_w7_r1.L_adaptive_dp[7]
              << " minimal_nonface=" << (paper_w7_r1.is_minimal_nonface ? "yes" : "no") << "\n";
    std::cout << "  N=7 (r=2, V=10): fixed(P,PQ,PQR)="
              << paper_w7_r2.L_fixed_bfs[4] << "," << paper_w7_r2.L_fixed_bfs[6] << ","
              << paper_w7_r2.L_fixed_bfs[7]
              << " adaptive=" << paper_w7_r2.L_adaptive_dp[7]
              << " minimal_nonface=" << (paper_w7_r2.is_minimal_nonface ? "yes" : "no") << "\n";

    std::cout << "[Negative controls]\n";
    std::cout << "  Control A (corrupted 111->110, claim min=7): N5_cand="
              << ctrl_n5.hull_candidates << " N6_cand=" << ctrl_n6.hull_candidates
              << " N6_verified=" << ctrl_n6.verified_weighted_witnesses
              << " best_V=" << ctrl_n6.best_witness_V
              << " bfs_fixed(P,PQ,PQR)=" << ctrl_n6.best_witness_bfs.L_fixed_bfs[4] << ","
              << ctrl_n6.best_witness_bfs.L_fixed_bfs[6] << ","
              << ctrl_n6.best_witness_bfs.L_fixed_bfs[7]
              << " -> " << (ctrl_corrupted_patterns_accepted ? "ACCEPTED" : "REJECTED") << "\n";
    std::cout << "  Control B (shifted claim min=6 on true patterns) -> "
              << (ctrl_shifted_min6_accepted ? "ACCEPTED" : "REJECTED") << "\n";
    std::cout << "  Control C (corrupted 7-world witness u_R=111): fixed(PQ,PQR)="
              << ctrl_bad_w7.L_fixed_bfs[6] << "," << ctrl_bad_w7.L_fixed_bfs[7]
              << " -> " << (ctrl_bad_w7_accepted ? "ACCEPTED" : "REJECTED") << "\n";

    std::ostringstream nums;
    nums << "trees_N5=" << paper_n5.trees_checked
         << ", placements_N6=" << paper_n6.placements_checked
         << ", witnesses_N5=" << paper_n5.hull_candidates
         << ", witnesses_N6=" << paper_n6.hull_candidates
         << ", crosschecked_trees=" << (paper_n5.sample_crosschecked + paper_n6.sample_crosschecked)
         << ", N7_r1_fixed=" << paper_w7_r1.L_fixed_bfs[4] << "/" << paper_w7_r1.L_fixed_bfs[6]
         << "/" << paper_w7_r1.L_fixed_bfs[7]
         << ", N7_r2_fixed=" << paper_w7_r2.L_fixed_bfs[4] << "/" << paper_w7_r2.L_fixed_bfs[6]
         << "/" << paper_w7_r2.L_fixed_bfs[7]
         << ", ctrl_corrupted_N6_witnesses=" << ctrl_n6.verified_weighted_witnesses
         << ", ctrl_corrupted_N6_bfs_V=" << ctrl_n6.best_witness_V
         << ", ctrl_corrupted_N6_fixed=" << ctrl_n6.best_witness_bfs.L_fixed_bfs[4] << "/"
         << ctrl_n6.best_witness_bfs.L_fixed_bfs[6] << "/"
         << ctrl_n6.best_witness_bfs.L_fixed_bfs[7];

    std::cout << "{\"result\": \"" << (main_holds ? "HOLDS" : "FAILS")
              << "\", \"checked\": \"Exhaustive search over all 4,336 contracted rooted trees for N=5 and all 459,920 pattern-labeled contracted rooted trees for N=6 (covering all trees, edge lengths, starts, and budgets); direct walk-BFS and adaptive minimax DP on the 7-world witness (r=1,2) and 200 small trees\""
              << ", \"not_checked\": \"none\""
              << ", \"control\": \"" << (all_controls_rejected ? "REJECTED" : "ACCEPTED")
              << "\", \"numbers\": \"" << nums.str() << "\"}\n";
    return 0;
}
