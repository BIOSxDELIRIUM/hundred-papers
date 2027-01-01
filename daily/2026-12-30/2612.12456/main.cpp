// Independent C++20 verification of the finite claims in "Counting open triples".
// Compile with: g++ -O2 -std=c++20 verify_open_triples.cpp -o verify_open_triples

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

struct SmallGraph {
    int num_vertices = 0;
    std::array<uint32_t, 16> adj{};
};

bool is_connected(const SmallGraph& g) {
    if (g.num_vertices <= 1) return true;
    uint32_t visited = 1u;
    uint32_t frontier = 1u;
    while (frontier != 0u) {
        uint32_t next_frontier = 0u;
        uint32_t active = frontier;
        while (active != 0u) {
            int u = std::countr_zero(active);
            active &= active - 1u;
            next_frontier |= (g.adj[u] & ~visited);
        }
        visited |= next_frontier;
        frontier = next_frontier;
    }
    uint32_t all_mask = (1u << g.num_vertices) - 1u;
    return visited == all_mask;
}

std::pair<int, int> count_edges_and_triangles(const SmallGraph& g) {
    int n = g.num_vertices;
    int edges = 0;
    int triangles = 0;
    for (int a = 0; a < n; ++a) {
        for (int b = a + 1; b < n; ++b) {
            if ((g.adj[a] >> b) & 1u) {
                ++edges;
                uint32_t common = g.adj[a] & g.adj[b];
                uint32_t higher = common >> (b + 1);
                triangles += std::popcount(higher);
            }
        }
    }
    return {edges, triangles};
}

// Exact canonical adjacency bitmask for graphs with n <= 7 vertices.
// Searches all permutations preserving descending vertex-degree order.
uint32_t canonical_graph_code(const SmallGraph& g) {
    int n = g.num_vertices;
    std::array<int, 16> deg{};
    std::array<int, 16> order{};
    for (int i = 0; i < n; ++i) {
        deg[i] = std::popcount(g.adj[i]);
        order[i] = i;
    }
    std::sort(order.begin(), order.begin() + n, [&](int a, int b) {
        if (deg[a] != deg[b]) return deg[a] > deg[b];
        return a < b;
    });

    std::vector<std::pair<int, int>> blocks;
    for (int i = 0; i < n; ) {
        int j = i + 1;
        while (j < n && deg[order[j]] == deg[order[i]]) ++j;
        blocks.push_back({i, j});
        i = j;
    }

    uint32_t best = 0xFFFFFFFFu;
    auto search = [&](auto&& self, size_t block_idx) -> void {
        if (block_idx == blocks.size()) {
            uint32_t code = 0u;
            int bit_pos = 0;
            for (int i = 0; i < n; ++i) {
                uint32_t row = g.adj[order[i]];
                for (int j = i + 1; j < n; ++j) {
                    if ((row >> order[j]) & 1u) {
                        code |= (1u << bit_pos);
                    }
                    ++bit_pos;
                }
            }
            if (code < best) best = code;
            return;
        }
        auto [start_idx, end_idx] = blocks[block_idx];
        do {
            self(self, block_idx + 1);
        } while (std::next_permutation(order.begin() + start_idx, order.begin() + end_idx));
    };
    search(search, 0);
    return best;
}

std::vector<std::vector<SmallGraph>> generate_all_graphs(int max_n) {
    std::vector<std::vector<SmallGraph>> by_order(max_n + 1);
    SmallGraph single;
    single.num_vertices = 1;
    by_order[1].push_back(single);

    for (int n = 2; n <= max_n; ++n) {
        std::unordered_set<uint32_t> seen;
        for (const auto& base : by_order[n - 1]) {
            uint32_t limit = 1u << (n - 1);
            for (uint32_t mask = 0u; mask < limit; ++mask) {
                SmallGraph ext = base;
                ext.num_vertices = n;
                ext.adj[n - 1] = mask;
                for (int i = 0; i < n - 1; ++i) {
                    if ((mask >> i) & 1u) {
                        ext.adj[i] |= (1u << (n - 1));
                    }
                }
                uint32_t code = canonical_graph_code(ext);
                if (seen.insert(code).second) {
                    by_order[n].push_back(ext);
                }
            }
        }
    }
    return by_order;
}

SmallGraph join_with_clique(const SmallGraph& g, int clique_size) {
    SmallGraph ext = g;
    int old_n = g.num_vertices;
    int new_n = old_n + clique_size;
    ext.num_vertices = new_n;
    uint32_t all_new_mask = (1u << new_n) - 1u;
    for (int i = 0; i < old_n; ++i) {
        for (int q = old_n; q < new_n; ++q) {
            ext.adj[i] |= (1u << q);
        }
    }
    for (int q = old_n; q < new_n; ++q) {
        ext.adj[q] = all_new_mask ^ (1u << q);
    }
    return ext;
}

using RowHist = std::vector<uint32_t>;
using Profile = std::vector<RowHist>;

// Computes H_G(k, z) for k = 2..n directly from the definition of f(H):
// number of unordered triples in S spanning exactly 2 edges.
// When corrupt_include_triangles is true (negative control), counts triples with >= 2 edges.
Profile compute_profile_general(const SmallGraph& g, bool corrupt_include_triangles, bool& formula_ok) {
    int n = g.num_vertices;
    int max_triples = (n * (n - 1) * (n - 2)) / 6;
    std::vector<uint32_t> target_triples;
    target_triples.reserve(max_triples);
    for (int a = 0; a < n; ++a) {
        for (int b = a + 1; b < n; ++b) {
            uint32_t ab = (g.adj[a] >> b) & 1u;
            for (int c = b + 1; c < n; ++c) {
                uint32_t edges = ab + ((g.adj[a] >> c) & 1u) + ((g.adj[b] >> c) & 1u);
                bool match = corrupt_include_triangles ? (edges >= 2u) : (edges == 2u);
                if (match) {
                    target_triples.push_back((1u << a) | (1u << b) | (1u << c));
                }
            }
        }
    }

    if (!corrupt_include_triangles) {
        auto [edge_cnt, tri_cnt] = count_edges_and_triangles(g);
        (void)edge_cnt;
        int deg_pairs = 0;
        for (int v = 0; v < n; ++v) {
            int d = std::popcount(g.adj[v]);
            deg_pairs += (d * (d - 1)) / 2;
        }
        if (deg_pairs - 3 * tri_cnt != static_cast<int>(target_triples.size())) {
            formula_ok = false;
        }
    }

    Profile prof(n - 1, RowHist(max_triples + 1, 0u));
    uint32_t total_masks = 1u << n;
    for (uint32_t mask = 1u; mask < total_masks; ++mask) {
        int k = std::popcount(mask);
        if (k < 2) continue;
        int val = 0;
        for (uint32_t tri : target_triples) {
            if ((mask & tri) == tri) ++val;
        }
        ++prof[k - 2][val];
    }
    return prof;
}

struct CensusStats {
    int total_items = 0;
    int distinct_classes = 0;
    int unique_singletons = 0;
    int largest_cell = 0;
    int64_t unresolved_pairs = 0;
};

template <typename Key>
CensusStats compute_partition_stats(const std::vector<Key>& keys) {
    std::map<Key, int> freq;
    for (const auto& item : keys) {
        ++freq[item];
    }
    CensusStats st;
    st.total_items = static_cast<int>(keys.size());
    st.distinct_classes = static_cast<int>(freq.size());
    for (const auto& [k, cnt] : freq) {
        if (cnt == 1) ++st.unique_singletons;
        if (cnt > st.largest_cell) st.largest_cell = cnt;
        st.unresolved_pairs += static_cast<int64_t>(cnt) * (cnt - 1) / 2;
    }
    return st;
}

std::vector<std::array<int, 6>> compress_six_rows(const std::vector<Profile>& profiles) {
    int num_graphs = static_cast<int>(profiles.size());
    std::vector<std::array<int, 6>> ids(num_graphs);
    for (int r = 0; r < 6; ++r) {
        std::map<RowHist, int> row_to_id;
        for (int g = 0; g < num_graphs; ++g) {
            auto [it, inserted] = row_to_id.emplace(profiles[g][r], static_cast<int>(row_to_id.size()));
            ids[g][r] = it->second;
        }
    }
    return ids;
}

int64_t plan_unresolved_pairs(const std::vector<std::array<int, 6>>& ids, uint32_t plan_mask) {
    std::map<std::array<int, 6>, int> freq;
    for (const auto& row_ids : ids) {
        std::array<int, 6> key{};
        for (int r = 0; r < 6; ++r) {
            key[r] = ((plan_mask >> r) & 1u) ? row_ids[r] : -1;
        }
        ++freq[key];
    }
    int64_t pairs = 0;
    for (const auto& [k, cnt] : freq) {
        pairs += static_cast<int64_t>(cnt) * (cnt - 1) / 2;
    }
    return pairs;
}

struct AdaptiveResult {
    int64_t best_pairs = 0;
    int best_first_order = -1;
};

AdaptiveResult compute_adaptive_two_step(const std::vector<std::array<int, 6>>& ids) {
    int num_graphs = static_cast<int>(ids.size());
    AdaptiveResult res;
    res.best_pairs = static_cast<int64_t>(num_graphs) * (num_graphs - 1) / 2 + 1;

    for (int first_r = 0; first_r < 6; ++first_r) {
        std::map<int, std::vector<int>> branches;
        for (int g = 0; g < num_graphs; ++g) {
            branches[ids[g][first_r]].push_back(g);
        }
        int64_t total_loss = 0;
        for (const auto& [branch_key, members] : branches) {
            if (members.size() <= 1) continue;
            int64_t best_branch_loss = static_cast<int64_t>(members.size()) * (members.size() - 1) / 2;
            for (int second_r = 0; second_r < 6; ++second_r) {
                std::map<int, int> sub_freq;
                for (int g : members) {
                    ++sub_freq[ids[g][second_r]];
                }
                int64_t sub_loss = 0;
                for (const auto& [sk, cnt] : sub_freq) {
                    sub_loss += static_cast<int64_t>(cnt) * (cnt - 1) / 2;
                }
                if (sub_loss < best_branch_loss) {
                    best_branch_loss = sub_loss;
                }
            }
            total_loss += best_branch_loss;
        }
        if (total_loss < res.best_pairs) {
            res.best_pairs = total_loss;
            res.best_first_order = first_r + 2;
        }
    }
    return res;
}

struct ConnectedClaimTargets {
    int expected_population = 853;
    int expected_distinct = 787;
    int64_t expected_unresolved = 135;
    int expected_joint_ext_distinct = 853;
    int64_t expected_fixed_two = 138;
    int64_t expected_adaptive_two = 135;
};

struct ConnectedOutcome {
    int population = 0;
    CensusStats base_stats;
    CensusStats ext_one_stats;
    CensusStats joint_ext_one_stats;
    int64_t fixed_two_min = -1;
    uint32_t fixed_two_best_mask = 0u;
    AdaptiveResult adaptive_two;
    bool formula_consistent = true;
    bool plan_formula_consistent = true;
};

ConnectedOutcome evaluate_connected_seven(const std::vector<SmallGraph>& graphs,
                                          bool corrupt_include_triangles) {
    ConnectedOutcome out;
    out.population = static_cast<int>(graphs.size());
    std::vector<Profile> base_profs;
    std::vector<Profile> ext_one_profs;
    std::vector<std::pair<Profile, Profile>> joint_ext_one_profs;
    base_profs.reserve(graphs.size());
    ext_one_profs.reserve(graphs.size());
    joint_ext_one_profs.reserve(graphs.size());

    for (const auto& g : graphs) {
        Profile base = compute_profile_general(g, corrupt_include_triangles, out.formula_consistent);
        SmallGraph ext_graph = join_with_clique(g, 1);
        Profile ext_prof = compute_profile_general(ext_graph, corrupt_include_triangles, out.formula_consistent);
        joint_ext_one_profs.push_back({base, ext_prof});
        base_profs.push_back(std::move(base));
        ext_one_profs.push_back(std::move(ext_prof));
    }

    out.base_stats = compute_partition_stats(base_profs);
    out.ext_one_stats = compute_partition_stats(ext_one_profs);
    out.joint_ext_one_stats = compute_partition_stats(joint_ext_one_profs);

    auto ids = compress_six_rows(base_profs);

    // Cross-check direct plan grouping against pairwise discrepancy mask counts.
    std::array<int64_t, 64> diff_freq{};
    int num_graphs = static_cast<int>(ids.size());
    for (int i = 0; i < num_graphs; ++i) {
        for (int j = i + 1; j < num_graphs; ++j) {
            uint32_t diff_mask = 0u;
            for (int r = 0; r < 6; ++r) {
                if (ids[i][r] != ids[j][r]) diff_mask |= (1u << r);
            }
            ++diff_freq[diff_mask];
        }
    }

    out.fixed_two_min = static_cast<int64_t>(num_graphs) * (num_graphs - 1) / 2 + 1;
    for (uint32_t mask = 0u; mask < 64u; ++mask) {
        int64_t direct_val = plan_unresolved_pairs(ids, mask);
        int64_t sum_val = 0;
        for (uint32_t b = 0u; b < 64u; ++b) {
            if ((b & mask) == 0u) sum_val += diff_freq[b];
        }
        if (direct_val != sum_val) {
            out.plan_formula_consistent = false;
        }
        if (std::popcount(mask) == 2 && direct_val < out.fixed_two_min) {
            out.fixed_two_min = direct_val;
            out.fixed_two_best_mask = mask;
        }
    }

    out.adaptive_two = compute_adaptive_two_step(ids);
    return out;
}

bool check_connected_outcome(const ConnectedOutcome& out, const ConnectedClaimTargets& targets) {
    return out.formula_consistent &&
           out.plan_formula_consistent &&
           out.population == targets.expected_population &&
           out.base_stats.distinct_classes == targets.expected_distinct &&
           out.base_stats.unresolved_pairs == targets.expected_unresolved &&
           out.joint_ext_one_stats.distinct_classes == targets.expected_joint_ext_distinct &&
           out.joint_ext_one_stats.unresolved_pairs == 0 &&
           out.fixed_two_min == targets.expected_fixed_two &&
           out.adaptive_two.best_pairs == targets.expected_adaptive_two;
}

// Unrooted tree canonicalization via leaf-peeling centers + rooted AHU code.
std::string ahu_rooted(const SmallGraph& t, int u, int parent) {
    std::vector<std::string> child_codes;
    uint32_t nbrs = t.adj[u];
    while (nbrs != 0u) {
        int w = std::countr_zero(nbrs);
        nbrs &= nbrs - 1u;
        if (w == parent) continue;
        child_codes.push_back(ahu_rooted(t, w, u));
    }
    std::sort(child_codes.begin(), child_codes.end());
    std::string code = "(";
    for (const auto& s : child_codes) {
        code += s;
    }
    code += ")";
    return code;
}

std::string canonical_tree_code(const SmallGraph& t) {
    int n = t.num_vertices;
    if (n == 1) return "()";
    if (n == 2) return "(())";

    std::array<int, 16> deg{};
    std::vector<int> leaves;
    for (int i = 0; i < n; ++i) {
        deg[i] = std::popcount(t.adj[i]);
        if (deg[i] == 1) leaves.push_back(i);
    }

    int remaining = n;
    std::array<bool, 16> removed{};
    while (remaining > 2) {
        std::vector<int> next_leaves;
        for (int leaf : leaves) {
            removed[leaf] = true;
            --remaining;
            uint32_t nbrs = t.adj[leaf];
            while (nbrs != 0u) {
                int w = std::countr_zero(nbrs);
                nbrs &= nbrs - 1u;
                if (!removed[w]) {
                    --deg[w];
                    if (deg[w] == 1) {
                        next_leaves.push_back(w);
                    }
                }
            }
        }
        leaves = std::move(next_leaves);
    }

    std::vector<int> centers;
    for (int i = 0; i < n; ++i) {
        if (!removed[i]) centers.push_back(i);
    }
    std::string best = ahu_rooted(t, centers[0], -1);
    for (size_t idx = 1; idx < centers.size(); ++idx) {
        std::string cand = ahu_rooted(t, centers[idx], -1);
        if (cand < best) best = std::move(cand);
    }
    return best;
}

std::vector<std::vector<SmallGraph>> generate_all_trees(int max_n) {
    std::vector<std::vector<SmallGraph>> by_order(max_n + 1);
    SmallGraph single;
    single.num_vertices = 1;
    by_order[1].push_back(single);

    for (int n = 2; n <= max_n; ++n) {
        std::unordered_set<std::string> seen;
        for (const auto& base : by_order[n - 1]) {
            for (int attach = 0; attach < n - 1; ++attach) {
                SmallGraph ext = base;
                ext.num_vertices = n;
                ext.adj[attach] |= (1u << (n - 1));
                ext.adj[n - 1] = (1u << attach);
                std::string code = canonical_tree_code(ext);
                if (seen.insert(code).second) {
                    by_order[n].push_back(ext);
                }
            }
        }
    }
    return by_order;
}

// For a triangle-free graph (in particular any tree), every induced subgraph T[S]
// has f(T[S]) = sum_{v in S} C(deg_{T[S]}(v), 2).
std::vector<uint32_t> compute_tree_profile(const SmallGraph& t, int max_order_to_keep) {
    int n = t.num_vertices;
    int top_k = std::min(n, max_order_to_keep);
    int max_val = ((n - 1) * (n - 2)) / 2;
    int stride = max_val + 1;
    std::vector<uint32_t> flat((top_k - 1) * stride, 0u);

    uint32_t total_masks = 1u << n;
    for (uint32_t mask = 1u; mask < total_masks; ++mask) {
        int k = std::popcount(mask);
        if (k < 2 || k > top_k) continue;
        int val = 0;
        uint32_t sub = mask;
        while (sub != 0u) {
            int v = std::countr_zero(sub);
            sub &= sub - 1u;
            int d = std::popcount(t.adj[v] & mask);
            val += (d * (d - 1)) >> 1;
        }
        ++flat[(k - 2) * stride + val];
    }
    return flat;
}

struct TreeCheckOutcome {
    bool structure_valid = true;
    bool direct_cross_check_ok = true;
    bool expected_counts_match = true;
    bool all_separated = true;
    int total_trees = 0;
    int last_order_count = 0;
    int last_order_distinct = 0;
    int64_t max_unresolved = 0;
    int first_collision_order = 0;
};

TreeCheckOutcome evaluate_trees_separation(const std::vector<std::vector<SmallGraph>>& trees_by_order,
                                           int max_order,
                                           int max_row_order_cap,
                                           bool run_direct_crosscheck) {
    constexpr std::array<int, 14> expected_tree_counts = {
        0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301
    };
    TreeCheckOutcome out;

    for (int n = 2; n <= max_order; ++n) {
        const auto& trees = trees_by_order[n];
        int count_n = static_cast<int>(trees.size());
        out.total_trees += count_n;
        if (count_n != expected_tree_counts[n]) {
            out.expected_counts_match = false;
        }

        std::vector<std::vector<uint32_t>> profs;
        profs.reserve(trees.size());
        for (const auto& t : trees) {
            auto [edges, tris] = count_edges_and_triangles(t);
            if (!is_connected(t) || edges != n - 1 || tris != 0) {
                out.structure_valid = false;
            }
            auto fast_prof = compute_tree_profile(t, max_row_order_cap);
            if (run_direct_crosscheck && n <= 7 && max_row_order_cap >= n) {
                bool dummy_ok = true;
                Profile direct = compute_profile_general(t, false, dummy_ok);
                int max_val = ((n - 1) * (n - 2)) / 2;
                int stride = max_val + 1;
                for (int r = 0; r < n - 1; ++r) {
                    for (size_t z = 0; z < direct[r].size(); ++z) {
                        uint32_t fast_entry = (static_cast<int>(z) <= max_val)
                                                  ? fast_prof[r * stride + static_cast<int>(z)]
                                                  : 0u;
                        if (direct[r][z] != fast_entry) {
                            out.direct_cross_check_ok = false;
                        }
                    }
                }
            }
            profs.push_back(std::move(fast_prof));
        }

        CensusStats st = compute_partition_stats(profs);
        if (st.unresolved_pairs > out.max_unresolved) {
            out.max_unresolved = st.unresolved_pairs;
        }
        if (st.distinct_classes != count_n || st.unresolved_pairs != 0) {
            out.all_separated = false;
            if (out.first_collision_order == 0) {
                out.first_collision_order = n;
            }
        }
        if (n == max_order) {
            out.last_order_count = count_n;
            out.last_order_distinct = st.distinct_classes;
        }
    }
    return out;
}

std::string format_plan_mask(uint32_t mask) {
    std::string s;
    for (int r = 0; r < 6; ++r) {
        if ((mask >> r) & 1u) {
            s += std::to_string(r + 2);
        }
    }
    return s;
}

int main() {
    // 1. Generate all unlabeled graphs up to order 7 and filter connected graphs of order 7.
    auto all_graphs = generate_all_graphs(7);
    std::vector<SmallGraph> connected_seven;
    for (const auto& g : all_graphs[7]) {
        if (is_connected(g)) {
            connected_seven.push_back(g);
        }
    }

    // 2. Evaluate all connected-7 claims from first principles.
    ConnectedClaimTargets targets;
    ConnectedOutcome main_connected = evaluate_connected_seven(connected_seven, false);
    bool connected_ok = check_connected_outcome(main_connected, targets);

    // 3. Generate all unlabeled trees of orders 2..13 and check full profile separation.
    auto trees_all = generate_all_trees(13);
    TreeCheckOutcome main_trees = evaluate_trees_separation(trees_all, 13, 13, true);
    bool trees_ok = main_trees.structure_valid &&
                    main_trees.direct_cross_check_ok &&
                    main_trees.expected_counts_match &&
                    main_trees.all_separated;

    bool all_holds = connected_ok && trees_ok;

    // 4. Negative controls using the exact same checking procedures on corrupted inputs:
    //    Control A: corrupted statistic counting triples with >= 2 edges (includes triangles).
    ConnectedOutcome ctrl_corrupt_stat = evaluate_connected_seven(connected_seven, true);
    bool ctrl_stat_ok = check_connected_outcome(ctrl_corrupt_stat, targets);

    //    Control B: corrupted tree observation truncated to sample orders k <= 3 (orders 2..7).
    TreeCheckOutcome ctrl_trees_trunc = evaluate_trees_separation(trees_all, 7, 3, false);
    bool ctrl_trees_ok = ctrl_trees_trunc.all_separated;

    //    Control C: corrupted 7-vertex population with graph 0 replaced by a copy of graph 1.
    std::vector<SmallGraph> corrupted_population = connected_seven;
    if (corrupted_population.size() >= 2) {
        corrupted_population[0] = corrupted_population[1];
    }
    ConnectedOutcome ctrl_dup_out = evaluate_connected_seven(corrupted_population, false);
    bool ctrl_dup_ok = check_connected_outcome(ctrl_dup_out, targets);

    bool all_controls_rejected = (!ctrl_stat_ok) && (!ctrl_trees_ok) && (!ctrl_dup_ok);

    // Diagnostic summary lines before final JSON.
    std::cout << "Connected graphs on 7 vertices: " << main_connected.population
              << " (all unlabeled on 7: " << all_graphs[7].size() << ")\n";
    std::cout << "Base profile: C=" << main_connected.base_stats.distinct_classes
              << " U=" << main_connected.base_stats.unique_singletons
              << " W=" << main_connected.base_stats.largest_cell
              << " P=" << main_connected.base_stats.unresolved_pairs << "\n";
    std::cout << "Extension one alone: C=" << main_connected.ext_one_stats.distinct_classes
              << " P=" << main_connected.ext_one_stats.unresolved_pairs
              << "; Base + Extension one: C=" << main_connected.joint_ext_one_stats.distinct_classes
              << " P=" << main_connected.joint_ext_one_stats.unresolved_pairs << "\n";
    std::cout << "Fixed 2-size min loss: " << main_connected.fixed_two_min
              << " (plan " << format_plan_mask(main_connected.fixed_two_best_mask) << "); "
              << "Adaptive 2-step min loss: " << main_connected.adaptive_two.best_pairs
              << " (first order " << main_connected.adaptive_two.best_first_order << ")\n";
    std::cout << "Trees orders 2..13: total=" << main_trees.total_trees
              << " order_13_N=" << main_trees.last_order_count
              << " order_13_C=" << main_trees.last_order_distinct
              << " max_unresolved=" << main_trees.max_unresolved << "\n";
    std::cout << "Negative controls: corrupt_stat_accepted=" << (ctrl_stat_ok ? "true" : "false")
              << " (C=" << ctrl_corrupt_stat.base_stats.distinct_classes
              << ", P=" << ctrl_corrupt_stat.base_stats.unresolved_pairs << ")"
              << ", corrupt_trees_accepted=" << (ctrl_trees_ok ? "true" : "false")
              << " (order_7_C=" << ctrl_trees_trunc.last_order_distinct
              << "/" << ctrl_trees_trunc.last_order_count << ")"
              << ", dup_graph_accepted=" << (ctrl_dup_ok ? "true" : "false")
              << " (joint_C=" << ctrl_dup_out.joint_ext_one_stats.distinct_classes << ")\n";

    std::ostringstream nums;
    nums << "connected_seven=" << main_connected.population
         << ", base_C=" << main_connected.base_stats.distinct_classes
         << ", base_U=" << main_connected.base_stats.unique_singletons
         << ", base_W=" << main_connected.base_stats.largest_cell
         << ", base_P=" << main_connected.base_stats.unresolved_pairs
         << ", ext_one_C=" << main_connected.ext_one_stats.distinct_classes
         << ", ext_one_P=" << main_connected.ext_one_stats.unresolved_pairs
         << ", joint_ext_one_C=" << main_connected.joint_ext_one_stats.distinct_classes
         << ", joint_ext_one_P=" << main_connected.joint_ext_one_stats.unresolved_pairs
         << ", fixed_two_min=" << main_connected.fixed_two_min
         << " (plan=" << format_plan_mask(main_connected.fixed_two_best_mask) << ")"
         << ", adapt_two_min=" << main_connected.adaptive_two.best_pairs
         << " (first_order=" << main_connected.adaptive_two.best_first_order << ")"
         << ", trees_orders_2_to_13_total=" << main_trees.total_trees
         << ", trees_order_13_N=" << main_trees.last_order_count
         << ", trees_order_13_C=" << main_trees.last_order_distinct
         << ", trees_max_unresolved=" << main_trees.max_unresolved
         << ", ctrl_corrupt_stat_C=" << ctrl_corrupt_stat.base_stats.distinct_classes
         << ", ctrl_corrupt_trees_order_7_C=" << ctrl_trees_trunc.last_order_distinct
         << ", ctrl_dup_joint_C=" << ctrl_dup_out.joint_ext_one_stats.distinct_classes;

    std::cout << "{\"result\": \"" << (all_holds ? "HOLDS" : "FAILS")
              << "\", \"checked\": \"Generated all 853 connected unlabeled graphs on 7 vertices from scratch; computed exact induced three-vertex path histograms, base plus K_1-join profiles, all 64 fixed plans and 2-size optimum, 2-step adaptive optimum; generated all 2287 unlabeled trees for orders 2..13 and checked full induced three-vertex path profile separation\""
              << ", \"not_checked\": \"Analytic arbitrary-order complete bipartite graph recovery proposition; auxiliary 19-statistic comparison menu and moment-depth table\""
              << ", \"control\": \"" << (all_controls_rejected ? "REJECTED" : "ACCEPTED")
              << "\", \"numbers\": \"" << nums.str() << "\"}\n";

    return 0;
}
