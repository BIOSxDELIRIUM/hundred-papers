#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

struct RowCounts {
    int blocks = 0;
    bool cut_bits = false;
    int64_t partitions = 0;
    int64_t principal = 0;
    int64_t nonprincipal = 0;
    int64_t exceptions = 0;
};

struct RankEnumReport {
    std::array<RowCounts, 6> rows;
    int64_t bad_exceptions = 0;
    int max_non_exception_gap = -1000000;
    int max_overall_gap = -1000000;
    std::set<std::pair<int, int>> oct_contracted_edges;
};

int insertion_cost(int num_blocks, const int rk[6][6], int target, int parent_mask) {
    int reps[6];
    int num_reps = 0;
    for (int u = 0; u < num_blocks; ++u) {
        if (!(parent_mask & (1 << u))) continue;
        bool duplicate = false;
        for (int idx = 0; idx < num_reps; ++idx) {
            if (rk[u][reps[idx]] == 0) {
                duplicate = true;
                break;
            }
        }
        if (!duplicate) {
            reps[num_reps++] = u;
        }
    }

    for (int idx = 0; idx < num_reps; ++idx) {
        if (rk[target][reps[idx]] == 0) return 0;
    }

    int rank_one[6];
    int cnt_one = 0;
    int rank_two[6];
    int cnt_two = 0;
    for (int idx = 0; idx < num_reps; ++idx) {
        int u = reps[idx];
        int dist = rk[target][u];
        if (dist == 1) {
            rank_one[cnt_one++] = u;
        } else if (dist == 2) {
            rank_two[cnt_two++] = u;
        }
    }

    if (cnt_one >= 2) return 1;

    if (cnt_one == 1) {
        int y_blk = rank_one[0];
        int qual[6];
        int cnt_qual = 0;
        for (int idx = 0; idx < cnt_two; ++idx) {
            int z_blk = rank_two[idx];
            if (rk[y_blk][z_blk] >= 2) {
                qual[cnt_qual++] = z_blk;
            }
        }
        if (cnt_qual == 0) return 3;
        for (int idx_a = 0; idx_a < cnt_qual; ++idx_a) {
            for (int idx_b = idx_a + 1; idx_b < cnt_qual; ++idx_b) {
                int za = qual[idx_a];
                int zb = qual[idx_b];
                if (rk[y_blk][za] == 3 || rk[y_blk][zb] == 3 || rk[za][zb] == 3) {
                    return 1;
                }
            }
        }
        return 2;
    }

    if (cnt_two == 0) return 6;
    if (cnt_two == 1) return 5;
    if (cnt_two == 2) return 4;

    for (int idx_a = 0; idx_a < cnt_two; ++idx_a) {
        for (int idx_b = idx_a + 1; idx_b < cnt_two; ++idx_b) {
            if (rk[rank_two[idx_a]][rank_two[idx_b]] >= 2) {
                return 3;
            }
        }
    }
    return 4;
}

int compute_min_insertion_cost(int num_blocks, const int rk[6][6]) {
    int full_mask = (1 << num_blocks) - 1;
    std::array<int, 64> best_cost;
    best_cost.fill(1000000);
    for (int i = 0; i < num_blocks; ++i) {
        best_cost[1 << i] = 0;
    }
    for (int mask = 1; mask <= full_mask; ++mask) {
        if ((mask & (mask - 1)) == 0) continue;
        int cur_best = 1000000;
        for (int blk = 0; blk < num_blocks; ++blk) {
            if (!(mask & (1 << blk))) continue;
            int prev_mask = mask ^ (1 << blk);
            int cand = best_cost[prev_mask] + insertion_cost(num_blocks, rk, blk, prev_mask);
            if (cand < cur_best) cur_best = cand;
        }
        best_cost[mask] = cur_best;
    }
    return best_cost[full_mask];
}

void generate_set_partitions(int face, int num_blocks, std::array<int, 7>& block_of,
                             std::vector<std::pair<int, std::array<int, 7>>>& out) {
    if (face == 7) {
        if (num_blocks >= 2 && num_blocks <= 6) {
            out.push_back({num_blocks, block_of});
        }
        return;
    }
    for (int b = 0; b < num_blocks; ++b) {
        block_of[face] = b;
        generate_set_partitions(face + 1, num_blocks, block_of, out);
    }
    if (num_blocks < 6) {
        block_of[face] = num_blocks;
        generate_set_partitions(face + 1, num_blocks + 1, block_of, out);
    }
}

bool is_mask_connected(int mask, const std::array<int, 7>& t_adj_mask) {
    if (mask == 0) return false;
    int start = 0;
    while (!(mask & (1 << start))) ++start;
    int visited = (1 << start);
    int frontier = visited;
    while (frontier) {
        int next_frontier = 0;
        for (int u = 0; u < 7; ++u) {
            if (frontier & (1 << u)) {
                next_frontier |= (t_adj_mask[u] & mask);
            }
        }
        next_frontier &= ~visited;
        visited |= next_frontier;
        frontier = next_frontier;
    }
    return visited == mask;
}

struct EnumContext {
    int num_blocks = 0;
    int row_idx = 0;
    bool is_small = false;
    std::array<int, 7> block_of{};
    int block_size[6] = {0, 0, 0, 0, 0, 0};
    bool quot_adj[6][6] = {};
    int quot_mult[6][6] = {};
    int bits[6] = {0, 0, 0, 0, 0, 0};
    int rk[6][6] = {};
    std::vector<std::pair<int, int>> pairs;
    RankEnumReport* report = nullptr;

    void dfs_ranks(int pair_pos) {
        if (pair_pos == static_cast<int>(pairs.size())) {
            bool is_principal = true;
            for (int i = 0; i < num_blocks; ++i) {
                if (block_size[i] > 1 && bits[i] != 0) {
                    is_principal = false;
                    break;
                }
            }
            if (is_principal) {
                for (int i = 0; i < num_blocks && is_principal; ++i) {
                    for (int j = i + 1; j < num_blocks; ++j) {
                        if (rk[i][j] != bits[i] + bits[j]) {
                            is_principal = false;
                            break;
                        }
                    }
                }
            }

            if (is_principal) {
                ++report->rows[row_idx].principal;
                return;
            }

            ++report->rows[row_idx].nonprincipal;

            int weight = 0;
            for (int i = 0; i < num_blocks; ++i) {
                for (int j = i + 1; j < num_blocks; ++j) {
                    weight += quot_mult[i][j] * rk[i][j];
                }
            }
            int min_cost = compute_min_insertion_cost(num_blocks, rk);
            int gap = 2 * min_cost - weight;
            if (gap > report->max_overall_gap) {
                report->max_overall_gap = gap;
            }

            if (gap <= -1) {
                if (gap > report->max_non_exception_gap) {
                    report->max_non_exception_gap = gap;
                }
                return;
            }

            ++report->rows[row_idx].exceptions;

            bool valid_oct = (num_blocks == 6 && !is_small);
            int edge_u = -1;
            int edge_v = -1;
            if (valid_oct) {
                int size_two_cnt = 0;
                for (int b = 0; b < 6; ++b) {
                    if (block_size[b] == 2) {
                        ++size_two_cnt;
                        for (int f = 0; f < 7; ++f) {
                            if (block_of[f] == b) {
                                if (edge_u == -1) edge_u = f;
                                else edge_v = f;
                            }
                        }
                    } else if (block_size[b] != 1) {
                        valid_oct = false;
                    }
                }
                if (size_two_cnt != 1) valid_oct = false;
            }
            if (valid_oct) {
                for (int i = 0; i < 6; ++i) {
                    int deg = 0;
                    for (int j = 0; j < 6; ++j) {
                        if (i != j && quot_adj[i][j]) ++deg;
                    }
                    if (deg != 4) valid_oct = false;
                }
                int total_steps = 0;
                for (int i = 0; i < 6; ++i) {
                    for (int j = i + 1; j < 6; ++j) {
                        total_steps += quot_mult[i][j];
                        if (quot_adj[i][j]) {
                            if (rk[i][j] != 2) valid_oct = false;
                        } else {
                            if (rk[i][j] != 3) valid_oct = false;
                        }
                    }
                }
                if (total_steps != 19 || weight != 38 || min_cost != 19) {
                    valid_oct = false;
                }
                std::pair<int, int> ce = {edge_u, edge_v};
                if (ce != std::make_pair(0, 4) && ce != std::make_pair(2, 3) &&
                    ce != std::make_pair(2, 4) && ce != std::make_pair(3, 5)) {
                    valid_oct = false;
                }
                if (valid_oct) {
                    report->oct_contracted_edges.insert(ce);
                }
            }
            if (!valid_oct) {
                ++report->bad_exceptions;
            }
            return;
        }

        int blk_a = pairs[pair_pos].first;
        int blk_b = pairs[pair_pos].second;

        int allowed[4];
        int num_allowed = 0;
        if (!quot_adj[blk_a][blk_b]) {
            allowed[0] = 0;
            allowed[1] = 1;
            allowed[2] = 2;
            allowed[3] = 3;
            num_allowed = 4;
        } else if (bits[blk_a] != bits[blk_b]) {
            allowed[0] = 1;
            allowed[1] = 3;
            num_allowed = 2;
        } else {
            allowed[0] = 2;
            num_allowed = 1;
        }

        for (int idx = 0; idx < num_allowed; ++idx) {
            int val = allowed[idx];
            bool ok = true;
            for (int earlier = 0; earlier < blk_a; ++earlier) {
                int side_ea = rk[earlier][blk_a];
                int side_eb = rk[earlier][blk_b];
                if (side_ea + side_eb < val || side_ea + val < side_eb || side_eb + val < side_ea) {
                    ok = false;
                    break;
                }
            }
            if (!ok) continue;
            rk[blk_a][blk_b] = val;
            rk[blk_b][blk_a] = val;
            dfs_ranks(pair_pos + 1);
        }
    }
};

RankEnumReport run_rank_enumeration(const std::array<int, 7>& t_adj_mask,
                                    const std::array<std::array<int, 7>, 7>& mult_matrix) {
    RankEnumReport rep;
    rep.rows[0] = {2, true, 0, 0, 0, 0};
    rep.rows[1] = {3, true, 0, 0, 0, 0};
    rep.rows[2] = {4, true, 0, 0, 0, 0};
    rep.rows[3] = {5, true, 0, 0, 0, 0};
    rep.rows[4] = {5, false, 0, 0, 0, 0};
    rep.rows[5] = {6, false, 0, 0, 0, 0};

    std::vector<std::pair<int, std::array<int, 7>>> raw_partitions;
    std::array<int, 7> cur_blocks{};
    generate_set_partitions(0, 0, cur_blocks, raw_partitions);

    for (const auto& entry : raw_partitions) {
        int m = entry.first;
        const auto& bof = entry.second;

        int masks[6] = {0, 0, 0, 0, 0, 0};
        int sizes[6] = {0, 0, 0, 0, 0, 0};
        for (int f = 0; f < 7; ++f) {
            masks[bof[f]] |= (1 << f);
            ++sizes[bof[f]];
        }

        bool all_conn = true;
        for (int b = 0; b < m; ++b) {
            if (!is_mask_connected(masks[b], t_adj_mask)) {
                all_conn = false;
                break;
            }
        }
        if (!all_conn) continue;

        int size_two_blocks = 0;
        for (int b = 0; b < m; ++b) {
            if (sizes[b] == 2) ++size_two_blocks;
        }
        bool is_small = (m <= 4) || (m == 5 && size_two_blocks == 2);

        int row_idx = -1;
        if (m == 2) row_idx = 0;
        else if (m == 3) row_idx = 1;
        else if (m == 4) row_idx = 2;
        else if (m == 5 && is_small) row_idx = 3;
        else if (m == 5 && !is_small) row_idx = 4;
        else if (m == 6) row_idx = 5;

        ++rep.rows[row_idx].partitions;

        EnumContext ctx;
        ctx.num_blocks = m;
        ctx.row_idx = row_idx;
        ctx.is_small = is_small;
        ctx.block_of = bof;
        ctx.report = &rep;
        for (int b = 0; b < m; ++b) {
            ctx.block_size[b] = sizes[b];
            for (int c = 0; c < m; ++c) {
                ctx.quot_adj[b][c] = false;
                ctx.quot_mult[b][c] = 0;
                ctx.rk[b][c] = 0;
            }
        }
        for (int u = 0; u < 7; ++u) {
            for (int v = u + 1; v < 7; ++v) {
                if (mult_matrix[u][v] > 0) {
                    int bu = bof[u];
                    int bv = bof[v];
                    if (bu != bv) {
                        ctx.quot_adj[bu][bv] = true;
                        ctx.quot_adj[bv][bu] = true;
                        ctx.quot_mult[bu][bv] += mult_matrix[u][v];
                        ctx.quot_mult[bv][bu] += mult_matrix[u][v];
                    }
                }
            }
        }
        for (int j = 1; j < m; ++j) {
            for (int i = 0; i < j; ++i) {
                ctx.pairs.push_back({i, j});
            }
        }

        int anchor = 0;
        for (int b = 1; b < m; ++b) {
            if (sizes[b] > sizes[anchor]) anchor = b;
        }

        if (!is_small) {
            for (int b = 0; b < m; ++b) ctx.bits[b] = 0;
            ctx.dfs_ranks(0);
        } else {
            int other_blocks[6];
            int num_other = 0;
            for (int b = 0; b < m; ++b) {
                if (b != anchor) other_blocks[num_other++] = b;
            }
            int total_bit_assigns = (1 << num_other);
            for (int bmask = 0; bmask < total_bit_assigns; ++bmask) {
                ctx.bits[anchor] = 0;
                for (int idx = 0; idx < num_other; ++idx) {
                    ctx.bits[other_blocks[idx]] = (bmask >> idx) & 1;
                }
                ctx.dfs_ranks(0);
            }
        }
    }

    return rep;
}

bool verify_rank_enumeration(const RankEnumReport& rep) {
    const std::array<RowCounts, 6> expected = {{
        {2, true, 52, 7, 149, 0},
        {3, true, 191, 21, 2616, 0},
        {4, true, 205, 35, 24065, 0},
        {5, true, 55, 0, 78875, 0},
        {5, false, 30, 0, 345, 0},
        {6, false, 15, 0, 670, 4}
    }};

    for (int i = 0; i < 6; ++i) {
        if (rep.rows[i].partitions != expected[i].partitions) return false;
        if (rep.rows[i].principal != expected[i].principal) return false;
        if (rep.rows[i].nonprincipal != expected[i].nonprincipal) return false;
        if (rep.rows[i].exceptions != expected[i].exceptions) return false;
    }
    if (rep.bad_exceptions != 0) return false;
    const std::set<std::pair<int, int>> expected_oct = {
        {0, 4}, {2, 3}, {2, 4}, {3, 5}
    };
    if (rep.oct_contracted_edges != expected_oct) return false;
    return true;
}

int compute_girth(int num_verts, const std::vector<std::vector<int>>& adj) {
    int best = 1000000;
    for (int start = 0; start < num_verts; ++start) {
        std::vector<int> dist(num_verts, -1);
        std::vector<int> parent(num_verts, -1);
        std::queue<int> que;
        dist[start] = 0;
        que.push(start);
        while (!que.empty()) {
            int u = que.front();
            que.pop();
            for (int v : adj[u]) {
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    parent[v] = u;
                    que.push(v);
                } else if (parent[u] != v) {
                    int cyc = dist[u] + dist[v] + 1;
                    if (cyc < best) best = cyc;
                }
            }
        }
    }
    return best;
}

struct EndoSearch {
    std::array<int, 16> order{};
    std::array<std::vector<int>, 16> back_nbrs;
    std::array<uint16_t, 16> adj_mask{};
    std::vector<std::pair<int, int>> h_edges;
    std::array<int64_t, 16> score_s{};
    std::array<std::array<int64_t, 16>, 16> score_d{};
    std::array<int64_t, 16> score_s_no2{};
    std::array<std::array<int64_t, 16>, 16> score_d_no2{};

    std::array<int, 16> cur_img{};
    int64_t endo_count = 0;
    int64_t best_score = INT64_MIN;
    std::vector<std::array<int, 16>> maximizers;
    int64_t best_score_no2 = INT64_MIN;
    int64_t maximizers_no2_count = 0;

    int64_t eval_score(const std::array<int, 16>& img,
                       const std::array<int64_t, 16>& s_vec,
                       const std::array<std::array<int64_t, 16>, 16>& d_mat) const {
        int64_t total = 0;
        for (int v = 0; v < 16; ++v) {
            total += s_vec[img[v]];
        }
        for (const auto& ed : h_edges) {
            total += d_mat[img[ed.first]][img[ed.second]];
        }
        return total;
    }

    void dfs(int depth) {
        if (depth == 16) {
            ++endo_count;
            int64_t sc = eval_score(cur_img, score_s, score_d);
            if (sc > best_score) {
                best_score = sc;
                maximizers.clear();
                maximizers.push_back(cur_img);
            } else if (sc == best_score) {
                maximizers.push_back(cur_img);
            }

            int64_t sc_no2 = eval_score(cur_img, score_s_no2, score_d_no2);
            if (sc_no2 > best_score_no2) {
                best_score_no2 = sc_no2;
                maximizers_no2_count = 1;
            } else if (sc_no2 == best_score_no2) {
                ++maximizers_no2_count;
            }
            return;
        }

        int vert = order[depth];
        uint16_t allowed = 0xFFFFu;
        for (int nb : back_nbrs[depth]) {
            allowed &= adj_mask[cur_img[nb]];
            if (allowed == 0) return;
        }
        for (int target = 0; target < 16; ++target) {
            if (allowed & (1u << target)) {
                cur_img[vert] = target;
                dfs(depth + 1);
            }
        }
    }
};

int main() {
    // Section 1: Construct pentagonal bipyramid T, dual multigraph T', and seed H
    const std::array<std::array<int, 3>, 10> triangles = {{
        {2, 3, 6}, {1, 2, 3}, {0, 1, 4}, {1, 2, 4}, {2, 4, 6},
        {0, 1, 5}, {1, 3, 5}, {3, 5, 6}, {0, 5, 6}, {0, 4, 6}
    }};
    const std::array<std::pair<int, int>, 6> subdivided_edges = {{
        {0, 1}, {0, 4}, {2, 3}, {2, 4}, {3, 5}, {5, 6}
    }};

    std::map<std::pair<int, int>, std::vector<int>> edge_to_tris;
    for (int tid = 0; tid < 10; ++tid) {
        const auto& tri = triangles[tid];
        std::array<std::pair<int, int>, 3> t_edges = {{
            {tri[0], tri[1]}, {tri[0], tri[2]}, {tri[1], tri[2]}
        }};
        for (auto ed : t_edges) {
            if (ed.first > ed.second) std::swap(ed.first, ed.second);
            edge_to_tris[ed].push_back(tid);
        }
    }

    bool struct_ok = (edge_to_tris.size() == 15);
    std::array<int, 7> t_adj_mask{};
    std::array<std::array<int, 7>, 7> t_prime_mult{};
    std::vector<std::vector<int>> h_adj(16);
    std::vector<std::pair<int, int>> h_edges;
    std::map<std::pair<int, int>, std::pair<int, int>> h_edge_face_type;

    for (const auto& kv : edge_to_tris) {
        auto face_pair = kv.first;
        const auto& tris = kv.second;
        if (tris.size() != 2) struct_ok = false;
        int fa = face_pair.first;
        int fb = face_pair.second;
        t_adj_mask[fa] |= (1 << fb);
        t_adj_mask[fb] |= (1 << fa);

        int sub_idx = -1;
        for (int k = 0; k < 6; ++k) {
            if (subdivided_edges[k] == face_pair) {
                sub_idx = k;
                break;
            }
        }
        int u = tris[0];
        int v = tris[1];
        if (sub_idx != -1) {
            int mid = 10 + sub_idx;
            t_prime_mult[fa][fb] = t_prime_mult[fb][fa] = 2;
            h_adj[u].push_back(mid);
            h_adj[mid].push_back(u);
            h_adj[mid].push_back(v);
            h_adj[v].push_back(mid);
            auto e_first = std::make_pair(std::min(u, mid), std::max(u, mid));
            auto e_second = std::make_pair(std::min(v, mid), std::max(v, mid));
            h_edges.push_back(e_first);
            h_edges.push_back(e_second);
            h_edge_face_type[e_first] = face_pair;
            h_edge_face_type[e_second] = face_pair;
        } else {
            t_prime_mult[fa][fb] = t_prime_mult[fb][fa] = 1;
            h_adj[u].push_back(v);
            h_adj[v].push_back(u);
            auto e_single = std::make_pair(std::min(u, v), std::max(u, v));
            h_edges.push_back(e_single);
            h_edge_face_type[e_single] = face_pair;
        }
    }

    // Check structural claims of Section 1
    if (h_edges.size() != 21) struct_ok = false;
    int deg_three_cnt = 0;
    int deg_two_cnt = 0;
    for (int v = 0; v < 16; ++v) {
        if (h_adj[v].size() == 3) ++deg_three_cnt;
        else if (h_adj[v].size() == 2) ++deg_two_cnt;
        else struct_ok = false;
    }
    if (deg_three_cnt != 10 || deg_two_cnt != 6) struct_ok = false;

    const std::set<int> side_left = {0, 1, 2, 5, 9, 13, 14, 15};
    const std::set<int> side_right = {3, 4, 6, 7, 8, 10, 11, 12};
    for (const auto& ed : h_edges) {
        bool u_left = side_left.count(ed.first) > 0;
        bool v_left = side_left.count(ed.second) > 0;
        if (u_left == v_left) struct_ok = false;
        if (!u_left && side_right.count(ed.first) == 0) struct_ok = false;
        if (!v_left && side_right.count(ed.second) == 0) struct_ok = false;
    }

    int girth_h = compute_girth(16, h_adj);
    if (girth_h != 6) struct_ok = false;

    // Face perimeters and cuts in T'
    for (int f = 0; f < 7; ++f) {
        int perim = 0;
        for (int g = 0; g < 7; ++g) perim += t_prime_mult[f][g];
        if (perim != 6) struct_ok = false;
    }
    int min_cut = 1000000;
    int min_nontrivial_cut = 1000000;
    for (int mask = 1; mask < 127; ++mask) {
        int sz = 0;
        for (int f = 0; f < 7; ++f) {
            if (mask & (1 << f)) ++sz;
        }
        int cut_sz = 0;
        for (int u = 0; u < 7; ++u) {
            if (!(mask & (1 << u))) continue;
            for (int v = 0; v < 7; ++v) {
                if (mask & (1 << v)) continue;
                cut_sz += t_prime_mult[u][v];
            }
        }
        if (cut_sz < min_cut) min_cut = cut_sz;
        if (sz >= 2 && sz <= 5 && cut_sz < min_nontrivial_cut) {
            min_nontrivial_cut = cut_sz;
        }
    }
    if (min_cut != 6 || min_nontrivial_cut != 8) struct_ok = false;

    // Independence number of T and connectivity after deleting <= 3 vertices
    int alpha_t = 0;
    for (int mask = 1; mask < 128; ++mask) {
        bool indep = true;
        int sz = 0;
        for (int u = 0; u < 7; ++u) {
            if (!(mask & (1 << u))) continue;
            ++sz;
            if (t_adj_mask[u] & mask) {
                indep = false;
                break;
            }
        }
        if (indep && sz > alpha_t) alpha_t = sz;
        int deleted = 7 - sz;
        if (deleted <= 3 && !is_mask_connected(mask, t_adj_mask)) {
            struct_ok = false;
        }
    }
    if (alpha_t != 2) struct_ok = false;

    // Section 3: Full finite rank enumeration
    RankEnumReport main_report = run_rank_enumeration(t_adj_mask, t_prime_mult);
    bool rank_enum_ok = verify_rank_enumeration(main_report);

    std::cout << "Section 3 Rank Enumeration Table:\n";
    for (int i = 0; i < 6; ++i) {
        const auto& r = main_report.rows[i];
        std::cout << "  blocks=" << r.blocks
                  << " bits=" << (r.cut_bits ? "cut " : "zero")
                  << " partitions=" << r.partitions
                  << " principal=" << r.principal
                  << " nonprincipal=" << r.nonprincipal
                  << " exceptions=" << r.exceptions << "\n";
    }
    std::cout << "  bad_exceptions=" << main_report.bad_exceptions
              << " max_non_exception_gap=" << main_report.max_non_exception_gap
              << " oct_edges=" << main_report.oct_contracted_edges.size() << "\n";

    // Negative control: corrupt T' by reducing doubled edge 04 to multiplicity 1 (20 steps)
    auto corrupted_mult = t_prime_mult;
    corrupted_mult[0][4] = 1;
    corrupted_mult[4][0] = 1;
    RankEnumReport ctrl_report = run_rank_enumeration(t_adj_mask, corrupted_mult);
    bool ctrl_accepted = verify_rank_enumeration(ctrl_report);
    std::string control_status = ctrl_accepted ? "ACCEPTED" : "REJECTED";
    std::cout << "Negative Control (edge 04 undoubled): " << control_status
              << " (bad_exceptions=" << ctrl_report.bad_exceptions
              << ", max_overall_gap=" << ctrl_report.max_overall_gap << ")\n";

    // Section 5 & 8: Color refinement, score Q, and all endomorphisms of H
    std::array<int, 16> cur_color{};
    cur_color.fill(0);
    int num_colors = 1;

    struct RefineRound {
        int old_num_colors = 0;
        std::array<int, 16> old_color{};
        std::array<std::vector<int>, 16> nbr_counts;
    };
    std::vector<RefineRound> rounds;

    while (true) {
        std::array<std::vector<int>, 16> nbr_counts;
        for (int v = 0; v < 16; ++v) {
            nbr_counts[v].assign(num_colors, 0);
            for (int u : h_adj[v]) {
                ++nbr_counts[v][cur_color[u]];
            }
        }
        std::map<std::pair<int, std::vector<int>>, int> sig_to_id;
        std::array<int, 16> next_color{};
        int next_num = 0;
        for (int v = 0; v < 16; ++v) {
            auto sig = std::make_pair(cur_color[v], nbr_counts[v]);
            auto it = sig_to_id.find(sig);
            if (it == sig_to_id.end()) {
                sig_to_id[sig] = next_num;
                next_color[v] = next_num;
                ++next_num;
            } else {
                next_color[v] = it->second;
            }
        }
        if (next_num == num_colors) break;
        rounds.push_back({num_colors, cur_color, nbr_counts});
        cur_color = next_color;
        num_colors = next_num;
    }

    // Check stable classes against Section 5
    std::map<int, std::vector<int>> class_groups;
    for (int v = 0; v < 16; ++v) {
        class_groups[cur_color[v]].push_back(v);
    }
    std::set<std::vector<int>> actual_classes;
    for (const auto& kv : class_groups) {
        actual_classes.insert(kv.second);
    }
    const std::set<std::vector<int>> expected_classes = {
        {0, 3}, {1, 4}, {2, 7}, {5, 8}, {6, 9}, {10, 15}, {11, 14}, {12, 13}
    };
    bool refinement_ok = (actual_classes == expected_classes);

    // Build exact integer scores (s, D) and no-factor-2 variant (s_no2, D_no2)
    int num_rounds = static_cast<int>(rounds.size());
    std::vector<std::array<int64_t, 16>> round_ds(num_rounds);
    std::vector<std::array<std::array<int64_t, 16>, 16>> round_dd(num_rounds);
    std::vector<std::array<std::array<int64_t, 16>, 16>> round_dd_no2(num_rounds);
    std::vector<int64_t> round_max_diff(num_rounds, 0);

    for (int r = 0; r < num_rounds; ++r) {
        int64_t min_s = INT64_MAX;
        int64_t max_s = INT64_MIN;
        for (int z = 0; z < 16; ++z) {
            int64_t norm_sq = 0;
            for (int c = 0; c < rounds[r].old_num_colors; ++c) {
                int64_t val = rounds[r].nbr_counts[z][c];
                norm_sq += val * val;
            }
            round_ds[r][z] = -norm_sq;
            min_s = std::min(min_s, round_ds[r][z]);
            max_s = std::max(max_s, round_ds[r][z]);
        }
        int64_t min_d = INT64_MAX;
        int64_t max_d = INT64_MIN;
        for (int z = 0; z < 16; ++z) {
            for (int zp = 0; zp < 16; ++zp) {
                int64_t dot_a = rounds[r].nbr_counts[zp][rounds[r].old_color[z]];
                int64_t dot_b = rounds[r].nbr_counts[z][rounds[r].old_color[zp]];
                round_dd_no2[r][z][zp] = dot_a + dot_b;
                round_dd[r][z][zp] = 2 * (dot_a + dot_b);
                min_d = std::min(min_d, round_dd[r][z][zp]);
                max_d = std::max(max_d, round_dd[r][z][zp]);
            }
        }
        round_max_diff[r] = 16 * (max_s - min_s) + 21 * (max_d - min_d);
    }

    std::vector<int64_t> round_weight(num_rounds, 1);
    int64_t tail_diff = 0;
    for (int r = num_rounds - 1; r >= 0; --r) {
        round_weight[r] = tail_diff + 1;
        tail_diff += round_weight[r] * round_max_diff[r];
    }

    EndoSearch search;
    search.h_edges = h_edges;
    for (int v = 0; v < 16; ++v) {
        uint16_t mask = 0;
        for (int u : h_adj[v]) mask |= static_cast<uint16_t>(1u << u);
        search.adj_mask[v] = mask;
        search.score_s[v] = 0;
        search.score_s_no2[v] = 0;
        for (int u = 0; u < 16; ++u) {
            search.score_d[v][u] = 0;
            search.score_d_no2[v][u] = 0;
        }
    }
    for (int r = 0; r < num_rounds; ++r) {
        for (int z = 0; z < 16; ++z) {
            search.score_s[z] += round_weight[r] * round_ds[r][z];
            search.score_s_no2[z] += round_weight[r] * round_ds[r][z];
            for (int zp = 0; zp < 16; ++zp) {
                search.score_d[z][zp] += round_weight[r] * round_dd[r][z][zp];
                search.score_d_no2[z][zp] += round_weight[r] * round_dd_no2[r][z][zp];
            }
        }
    }

    search.order = {0, 4, 9, 8, 5, 6, 1, 12, 3, 13, 2, 10, 11, 7, 14, 15};
    int pos_of[16];
    for (int idx = 0; idx < 16; ++idx) pos_of[search.order[idx]] = idx;
    int covered_edges = 0;
    for (int depth = 0; depth < 16; ++depth) {
        int vert = search.order[depth];
        for (int nb : h_adj[vert]) {
            if (pos_of[nb] < depth) {
                search.back_nbrs[depth].push_back(nb);
                ++covered_edges;
            }
        }
    }
    if (covered_edges != 21) struct_ok = false;

    search.dfs(0);

    const std::array<int, 16> id_map = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};
    const std::array<int, 16> swap_map = {3, 4, 7, 0, 1, 8, 9, 2, 5, 6, 15, 14, 13, 12, 11, 10};
    bool endo_ok = (search.endo_count == 986876) && (search.maximizers.size() == 2);
    if (endo_ok) {
        bool has_id = (search.maximizers[0] == id_map || search.maximizers[1] == id_map);
        bool has_swap = (search.maximizers[0] == swap_map || search.maximizers[1] == swap_map);
        if (!has_id || !has_swap) endo_ok = false;
    }

    // Verify swap_map induces (0 5)(1 6)(3 4) on faces and fixes the signed edge {5,8}
    const std::array<int, 7> face_perm = {5, 6, 2, 4, 3, 0, 1};
    bool auto_face_ok = true;
    for (const auto& ed : h_edges) {
        int mu = swap_map[ed.first];
        int mv = swap_map[ed.second];
        auto mapped_ed = std::make_pair(std::min(mu, mv), std::max(mu, mv));
        auto it = h_edge_face_type.find(mapped_ed);
        if (it == h_edge_face_type.end()) {
            auto_face_ok = false;
            break;
        }
        auto orig_faces = h_edge_face_type[ed];
        int fa = face_perm[orig_faces.first];
        int fb = face_perm[orig_faces.second];
        auto expected_faces = std::make_pair(std::min(fa, fb), std::max(fa, fb));
        if (it->second != expected_faces) {
            auto_face_ok = false;
            break;
        }
    }
    if (std::make_pair(std::min(swap_map[5], swap_map[8]), std::max(swap_map[5], swap_map[8])) !=
        std::make_pair(5, 8)) {
        auto_face_ok = false;
    }

    int64_t id_score_no2 = search.eval_score(id_map, search.score_s_no2, search.score_d_no2);
    bool no2_beats_id = (search.best_score_no2 > id_score_no2);

    std::cout << "Section 5/8 Endomorphisms: total=" << search.endo_count
              << " maximizers=" << search.maximizers.size()
              << " refinement_ok=" << (refinement_ok ? "true" : "false")
              << " auto_face_ok=" << (auto_face_ok ? "true" : "false")
              << " no2_maximizers=" << search.maximizers_no2_count
              << " no2_beats_id=" << (no2_beats_id ? "true" : "false") << "\n";

    bool all_ok = struct_ok && rank_enum_ok && refinement_ok && endo_ok && auto_face_ok && (!ctrl_accepted);
    std::string final_result = all_ok ? "HOLDS" : "FAILS";

    std::ostringstream nums;
    nums << "girth=" << girth_h
         << ", min_cut=" << min_cut
         << ", min_nontrivial_cut=" << min_nontrivial_cut
         << ", alpha_T=" << alpha_t
         << ", rows_parts=["
         << main_report.rows[0].partitions << "," << main_report.rows[1].partitions << ","
         << main_report.rows[2].partitions << "," << main_report.rows[3].partitions << ","
         << main_report.rows[4].partitions << "," << main_report.rows[5].partitions << "]"
         << ", rows_princ=["
         << main_report.rows[0].principal << "," << main_report.rows[1].principal << ","
         << main_report.rows[2].principal << "," << main_report.rows[3].principal << ","
         << main_report.rows[4].principal << "," << main_report.rows[5].principal << "]"
         << ", rows_nonprinc=["
         << main_report.rows[0].nonprincipal << "," << main_report.rows[1].nonprincipal << ","
         << main_report.rows[2].nonprincipal << "," << main_report.rows[3].nonprincipal << ","
         << main_report.rows[4].nonprincipal << "," << main_report.rows[5].nonprincipal << "]"
         << ", rows_exc=["
         << main_report.rows[0].exceptions << "," << main_report.rows[1].exceptions << ","
         << main_report.rows[2].exceptions << "," << main_report.rows[3].exceptions << ","
         << main_report.rows[4].exceptions << "," << main_report.rows[5].exceptions << "]"
         << ", max_non_exc_gap=" << main_report.max_non_exception_gap
         << ", oct_edges=" << main_report.oct_contracted_edges.size()
         << ", endos=" << search.endo_count
         << ", score_maximizers=" << search.maximizers.size()
         << ", no2_maximizers=" << search.maximizers_no2_count
         << ", ctrl_bad_exc=" << ctrl_report.bad_exceptions
         << ", ctrl_max_gap=" << ctrl_report.max_overall_gap;

    std::cout << "{\"result\": \"" << final_result
              << "\", \"checked\": \"Section 1 structure of T, T', and H; full Section 3 finite rank enumeration (all 6 rows, principal/nonprincipal counts, 2d-w <= -1 outside 4 octahedral exceptions); Section 5/8 color refinement classes, score maximizers across all 986,876 endomorphisms, and negative control\""
              << ", \"not_checked\": \"finite-field Gauss sums and insertion-cost lemmas, algebraic octahedron improvement 19->18, 7-block t(H;U)=O(1) bound, parity cancellation lemma, L^(3/2)->L^3 contraction, random regular completion, and finite host sampling\""
              << ", \"control\": \"" << control_status
              << "\", \"numbers\": \"" << nums.str() << "\"}\n";
    return 0;
}
