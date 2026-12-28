// Independent verification of partial computational claims for:
// "Cycle-decreasing arc reversals in tournaments through order thirteen"
// Standard C++20, standard library only, single-threaded.

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace {

using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;
using u128 = __uint128_t;

inline int popcnt(u32 mask) {
    return __builtin_popcount(mask);
}

inline int ctz(u32 mask) {
    return __builtin_ctz(mask);
}

std::string u128_to_string(u128 val) {
    if (val == 0) return "0";
    std::string out;
    while (val > 0) {
        int digit = static_cast<int>(val % 10);
        out.push_back(static_cast<char>('0' + digit));
        val /= 10;
    }
    std::reverse(out.begin(), out.end());
    return out;
}

bool is_valid_tournament(const u16* adj, int n) {
    u32 full_mask = (1u << n) - 1u;
    for (int i = 0; i < n; ++i) {
        if ((adj[i] & ~full_mask) != 0) return false;
        if ((adj[i] >> i) & 1u) return false;
    }
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            int ij = (adj[i] >> j) & 1u;
            int ji = (adj[j] >> i) & 1u;
            if (ij + ji != 1) return false;
        }
    }
    return true;
}

bool is_transitive(const u16* adj, int n) {
    u32 seen = 0;
    for (int i = 0; i < n; ++i) {
        seen |= (1u << popcnt(adj[i]));
    }
    return seen == ((1u << n) - 1u);
}

bool is_strongly_connected_subset(const u16* adj, int n, u32 allowed_mask) {
    if (allowed_mask == 0) return true;
    int start = ctz(allowed_mask);
    // Forward reachability
    u32 vis = (1u << start);
    u32 frontier = vis;
    while (frontier) {
        int v = ctz(frontier);
        frontier &= frontier - 1;
        u32 nxt = (static_cast<u32>(adj[v]) & allowed_mask) & (~vis);
        vis |= nxt;
        frontier |= nxt;
    }
    if (vis != allowed_mask) return false;
    // Reverse reachability
    u32 rev_vis = (1u << start);
    u32 rev_front = rev_vis;
    while (rev_front) {
        int v = ctz(rev_front);
        rev_front &= rev_front - 1;
        u32 cand = allowed_mask & (~rev_vis);
        while (cand) {
            int u = ctz(cand);
            cand &= cand - 1;
            if ((adj[u] >> v) & 1u) {
                rev_vis |= (1u << u);
                rev_front |= (1u << u);
            }
        }
    }
    return rev_vis == allowed_mask;
}

// Direct Held-Karp count of simple directed cycles (lengths 3..n, up to rotation).
u64 count_cycles(const u16* adj, int n) {
    if (n < 3) return 0;
    u64 total = 0;
    int max_sub = n - 1;
    std::vector<u64> dp_mem((1u << max_sub) * static_cast<size_t>(max_sub), 0);
    for (int s = 0; s <= n - 3; ++s) {
        int m = n - 1 - s;
        u32 limit = 1u << m;
        size_t stride = static_cast<size_t>(m);
        std::fill(dp_mem.begin(), dp_mem.begin() + static_cast<size_t>(limit) * stride, 0ULL);

        u16 sub_adj[16] = {};
        u32 back_to_s = 0;
        for (int a = 0; a < m; ++a) {
            int va = s + 1 + a;
            if ((adj[s] >> va) & 1u) {
                dp_mem[(1u << a) * stride + static_cast<size_t>(a)] = 1ULL;
            }
            if ((adj[va] >> s) & 1u) {
                back_to_s |= (1u << a);
            }
            u16 row = 0;
            for (int b = 0; b < m; ++b) {
                if ((adj[va] >> (s + 1 + b)) & 1u) {
                    row |= static_cast<u16>(1u << b);
                }
            }
            sub_adj[a] = row;
        }

        for (u32 mask = 1; mask < limit; ++mask) {
            bool can_close = (popcnt(mask) >= 2);
            u32 active = mask;
            const size_t base_off = static_cast<size_t>(mask) * stride;
            while (active) {
                int a = ctz(active);
                active &= active - 1;
                u64 val = dp_mem[base_off + static_cast<size_t>(a)];
                if (val == 0) continue;
                if (can_close && ((back_to_s >> a) & 1u)) {
                    total += val;
                }
                u32 rem = static_cast<u32>(sub_adj[a]) & (~mask);
                while (rem) {
                    int b = ctz(rem);
                    rem &= rem - 1;
                    dp_mem[static_cast<size_t>(mask | (1u << b)) * stride + static_cast<size_t>(b)] += val;
                }
            }
        }
    }
    return total;
}

// Compute Q[s][t] = number of simple directed paths from s to t (with Q[s][s] = 1).
void count_all_paths(const u16* adj, int n, u64 Q[16][16]) {
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) Q[i][j] = 0;
    }
    int sub_n = n - 1;
    u32 limit = 1u << sub_n;
    size_t stride = static_cast<size_t>(sub_n);
    std::vector<u64> dp_mem(static_cast<size_t>(limit) * stride, 0);

    for (int s = 0; s < n; ++s) {
        int map_v[16];
        int idx = 0;
        for (int v = 0; v < n; ++v) {
            if (v != s) map_v[idx++] = v;
        }
        u16 sub_adj[16] = {};
        for (int a = 0; a < sub_n; ++a) {
            u16 row = 0;
            for (int b = 0; b < sub_n; ++b) {
                if ((adj[map_v[a]] >> map_v[b]) & 1u) {
                    row |= static_cast<u16>(1u << b);
                }
            }
            sub_adj[a] = row;
        }
        std::fill(dp_mem.begin(), dp_mem.end(), 0ULL);
        for (int a = 0; a < sub_n; ++a) {
            if ((adj[s] >> map_v[a]) & 1u) {
                dp_mem[(1u << a) * stride + static_cast<size_t>(a)] = 1ULL;
            }
        }
        u64 totals[16] = {};
        for (u32 mask = 1; mask < limit; ++mask) {
            u32 active = mask;
            const size_t base_off = static_cast<size_t>(mask) * stride;
            while (active) {
                int a = ctz(active);
                active &= active - 1;
                u64 val = dp_mem[base_off + static_cast<size_t>(a)];
                if (val == 0) continue;
                totals[a] += val;
                u32 rem = static_cast<u32>(sub_adj[a]) & (~mask);
                while (rem) {
                    int b = ctz(rem);
                    rem &= rem - 1;
                    dp_mem[static_cast<size_t>(mask | (1u << b)) * stride + static_cast<size_t>(b)] += val;
                }
            }
        }
        Q[s][s] = 1ULL;
        for (int a = 0; a < sub_n; ++a) {
            Q[s][map_v[a]] = totals[a];
        }
    }
}

void flip_arc(u16* adj, int u, int v) {
    adj[u] ^= static_cast<u16>(1u << v);
    adj[v] ^= static_cast<u16>(1u << u);
}

// Fast exact canonicalizer for tournaments of order n <= 9.
struct CanonContext {
    const u16* adj = nullptr;
    int n = 0;
    int total_bits = 0;
    int verts[9] = {};
    int class_start[10] = {};
    int cls_of_pos[9] = {};
    int ord[9] = {};
    u64 best_word = 0;
    bool has_best = false;

    void dfs(int k, u64 prefix, u32 used_mask) {
        if (k == n) {
            if (!has_best || prefix < best_word) {
                best_word = prefix;
                has_best = true;
            }
            return;
        }
        int c = cls_of_pos[k];
        int left = class_start[c];
        int right = class_start[c + 1];
        int bits_used = (k * (k + 1)) / 2;
        int rem = total_bits - bits_used;

        if (right - left == 1) {
            int v = verts[left];
            u64 chunk = 0;
            for (int i = 0; i < k; ++i) {
                chunk = (chunk << 1) | ((adj[ord[i]] >> v) & 1u);
            }
            u64 next_prefix = (prefix << k) | chunk;
            if (has_best && next_prefix > (best_word >> rem)) return;
            ord[k] = v;
            dfs(k + 1, next_prefix, used_mask | (1u << v));
            return;
        }

        // Collect candidates in current color class, ordered by ascending chunk for fast pruning.
        std::pair<u64, int> cands[9];
        int cnt = 0;
        for (int idx = left; idx < right; ++idx) {
            int v = verts[idx];
            if (used_mask & (1u << v)) continue;
            u64 chunk = 0;
            for (int i = 0; i < k; ++i) {
                chunk = (chunk << 1) | ((adj[ord[i]] >> v) & 1u);
            }
            cands[cnt++] = {chunk, v};
        }
        for (int i = 1; i < cnt; ++i) {
            auto key = cands[i];
            int j = i - 1;
            while (j >= 0 && cands[j].first > key.first) {
                cands[j + 1] = cands[j];
                --j;
            }
            cands[j + 1] = key;
        }
        for (int i = 0; i < cnt; ++i) {
            u64 next_prefix = (prefix << k) | cands[i].first;
            if (has_best && next_prefix > (best_word >> rem)) break;
            ord[k] = cands[i].second;
            dfs(k + 1, next_prefix, used_mask | (1u << cands[i].second));
        }
    }
};

u64 canonicalize_tournament(const u16* adj, int n) {
    int deg[9];
    for (int v = 0; v < n; ++v) deg[v] = popcnt(adj[v]);

    u64 sig_a[9];
    u64 sorted_a[9];
    for (int v = 0; v < n; ++v) {
        u64 s = (static_cast<u64>(deg[v]) << 36);
        u32 out = adj[v];
        while (out) {
            int u = ctz(out);
            out &= out - 1;
            s += (1ULL << (4 * deg[u]));
        }
        sig_a[v] = s;
        sorted_a[v] = s;
    }
    std::sort(sorted_a, sorted_a + n);
    int uniq_a = static_cast<int>(std::unique(sorted_a, sorted_a + n) - sorted_a);
    int rank_a[9];
    for (int v = 0; v < n; ++v) {
        rank_a[v] = static_cast<int>(std::lower_bound(sorted_a, sorted_a + uniq_a, sig_a[v]) - sorted_a);
    }

    u64 sig_b[9];
    for (int v = 0; v < n; ++v) {
        u64 s = (static_cast<u64>(rank_a[v]) << 36);
        u32 out = adj[v];
        while (out) {
            int u = ctz(out);
            out &= out - 1;
            s += (1ULL << (4 * rank_a[u]));
        }
        sig_b[v] = s;
    }

    CanonContext ctx;
    ctx.adj = adj;
    ctx.n = n;
    ctx.total_bits = (n * (n - 1)) / 2;
    for (int v = 0; v < n; ++v) ctx.verts[v] = v;
    std::sort(ctx.verts, ctx.verts + n, [&](int a, int b) {
        return sig_b[a] < sig_b[b];
    });

    int num_classes = 0;
    ctx.class_start[0] = 0;
    for (int i = 0; i < n; ++i) {
        if (i > 0 && sig_b[ctx.verts[i]] != sig_b[ctx.verts[i - 1]]) {
            ++num_classes;
            ctx.class_start[num_classes] = i;
        }
        ctx.cls_of_pos[i] = num_classes;
    }
    ctx.class_start[num_classes + 1] = n;

    ctx.dfs(0, 0ULL, 0u);
    return ctx.best_word;
}

void decode_tournament(u64 word, int n, u16* adj) {
    for (int i = 0; i < n; ++i) adj[i] = 0;
    int bit_idx = (n * (n - 1)) / 2 - 1;
    for (int k = 1; k < n; ++k) {
        for (int i = 0; i < k; ++i) {
            if ((word >> bit_idx) & 1ULL) {
                adj[i] |= static_cast<u16>(1u << k);
            } else {
                adj[k] |= static_cast<u16>(1u << i);
            }
            --bit_idx;
        }
    }
}

std::vector<u64> extend_tournaments(const std::vector<u64>& prev, int next_n) {
    std::vector<u64> out;
    if (next_n == 9) out.reserve(350000);
    int prev_n = next_n - 1;
    u32 mask_limit = 1u << prev_n;
    u16 base_adj[9];
    u16 adj[9];
    int deg[9];

    for (u64 word : prev) {
        decode_tournament(word, prev_n, base_adj);
        for (u32 m = 0; m < mask_limit; ++m) {
            adj[prev_n] = static_cast<u16>(m);
            for (int i = 0; i < prev_n; ++i) {
                adj[i] = static_cast<u16>(base_adj[i] | (((m >> i) & 1u) ? 0u : (1u << prev_n)));
            }
            if (next_n >= 6) {
                int new_deg = popcnt(m);
                bool ok = true;
                for (int i = 0; i < prev_n; ++i) {
                    deg[i] = popcnt(adj[i]);
                    if (deg[i] < new_deg) {
                        ok = false;
                        break;
                    }
                }
                if (!ok) continue;
                deg[prev_n] = new_deg;
                // Secondary isomorphism-invariant tie filter using out-neighbor degree multiset.
                u64 new_sig = 0;
                u32 tmp = m;
                while (tmp) {
                    int u = ctz(tmp);
                    tmp &= tmp - 1;
                    new_sig += (1ULL << (4 * deg[u]));
                }
                for (int i = 0; i < prev_n; ++i) {
                    if (deg[i] == new_deg) {
                        u64 s = 0;
                        u32 nb = adj[i];
                        while (nb) {
                            int u = ctz(nb);
                            nb &= nb - 1;
                            s += (1ULL << (4 * deg[u]));
                        }
                        if (s < new_sig) {
                            ok = false;
                            break;
                        }
                    }
                }
                if (!ok) continue;
            }
            out.push_back(canonicalize_tournament(adj, next_n));
        }
    }
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
    return out;
}

// Compute Delta(x -> y) via Lemma 2.1 on H = T - {x, y} for n <= 10 (|H| <= 8).
i64 delta_via_lemma(const u16* adj, int n, int x_v, int y_v) {
    int h_n = n - 2;
    int map_v[9];
    int idx = 0;
    for (int v = 0; v < n; ++v) {
        if (v != x_v && v != y_v) map_v[idx++] = v;
    }
    u32 x_mask = 0;
    u32 y_mask = 0;
    u16 h_adj[9] = {};
    for (int a = 0; a < h_n; ++a) {
        if ((adj[x_v] >> map_v[a]) & 1u) x_mask |= (1u << a);
        if ((adj[y_v] >> map_v[a]) & 1u) y_mask |= (1u << a);
        u16 row = 0;
        for (int b = 0; b < h_n; ++b) {
            if ((adj[map_v[a]] >> map_v[b]) & 1u) row |= static_cast<u16>(1u << b);
        }
        h_adj[a] = row;
    }

    // Two-direction weighted subset DP on h_n <= 8 vertices.
    static int dp_fwd[256][9] = {};
    static int dp_bwd[256][9] = {};
    int out_list[8][7];
    int in_list[8][7];
    int wf[8];
    int wb[8];
    u32 full_mask = (1u << h_n) - 1u;

    for (int v = 0; v < h_n; ++v) {
        wf[v] = ((x_mask >> v) & 1u) ? 0 : 1;
        wb[v] = ((x_mask >> v) & 1u) ? 1 : 0;
        int oc = 0;
        int ic = 0;
        for (int u = 0; u < h_n; ++u) {
            if (u == v) continue;
            if ((h_adj[v] >> u) & 1u) out_list[v][oc++] = u;
            else in_list[v][ic++] = u;
        }
        while (oc < 7) out_list[v][oc++] = 8;
        while (ic < 7) in_list[v][ic++] = 8;
    }

    for (u32 sub = 0; sub < full_mask; ++sub) {
        const int* rf = dp_fwd[sub];
        const int* rb = dp_bwd[sub];
        u32 comp = (~sub) & full_mask;
        while (comp) {
            int v = ctz(comp);
            comp &= comp - 1;
            u32 nxt = sub | (1u << v);
            const int* ol = out_list[v];
            dp_fwd[nxt][v] = wf[v] + rf[ol[0]] + rf[ol[1]] + rf[ol[2]]
                                   + rf[ol[3]] + rf[ol[4]] + rf[ol[5]] + rf[ol[6]];
            const int* il = in_list[v];
            dp_bwd[nxt][v] = wb[v] + rb[il[0]] + rb[il[1]] + rb[il[2]]
                                   + rb[il[3]] + rb[il[4]] + rb[il[5]] + rb[il[6]];
        }
    }

    i64 delta = 0;
    u32 sc_mask = x_mask & (~y_mask);
    u32 ret_mask = y_mask & (~x_mask);
    while (sc_mask) {
        int v = ctz(sc_mask);
        sc_mask &= sc_mask - 1;
        delta += static_cast<i64>(dp_fwd[full_mask][v]) + static_cast<i64>(dp_bwd[full_mask][v]);
    }
    while (ret_mask) {
        int v = ctz(ret_mask);
        ret_mask &= ret_mask - 1;
        delta -= static_cast<i64>(dp_fwd[full_mask][v]) + static_cast<i64>(dp_bwd[full_mask][v]);
    }
    return delta;
}

// Check whether a tournament on n <= 9 vertices has a decreasing arc.
// If exact_direct is true, verifies C(T^e) < C(T) directly via count_cycles.
bool has_decreasing_arc(const u16* adj, int n, bool exact_direct, int& out_u, int& out_v, i64& out_delta) {
    u64 base_c = exact_direct ? count_cycles(adj, n) : 0ULL;
    // Try candidate arcs starting from minimum semidegree vertices first.
    int best_min_d = n;
    int cand_x = -1;
    bool use_rev = false;
    for (int v = 0; v < n; ++v) {
        int od = popcnt(adj[v]);
        int id = (n - 1) - od;
        if (od > 0 && od < best_min_d) {
            best_min_d = od;
            cand_x = v;
            use_rev = false;
        }
        if (id > 0 && id < best_min_d) {
            best_min_d = id;
            cand_x = v;
            use_rev = true;
        }
    }
    auto test_arc = [&](int u, int v) -> bool {
        if (!((adj[u] >> v) & 1u)) return false;
        if (exact_direct) {
            u16 tmp[16];
            for (int i = 0; i < n; ++i) tmp[i] = adj[i];
            flip_arc(tmp, u, v);
            u64 after_c = count_cycles(tmp, n);
            if (after_c < base_c) {
                out_u = u;
                out_v = v;
                out_delta = static_cast<i64>(after_c) - static_cast<i64>(base_c);
                return true;
            }
            return false;
        } else {
            i64 dlt = delta_via_lemma(adj, n, u, v);
            if (dlt < 0) {
                out_u = u;
                out_v = v;
                out_delta = dlt;
                return true;
            }
            return false;
        }
    };

    if (cand_x != -1) {
        if (!use_rev) {
            // Try out-neighbors of cand_x sorted by (common out-neighbors, outdegree) descending.
            std::vector<std::pair<int, int>> heads;
            u32 nb = adj[cand_x];
            while (nb) {
                int y = ctz(nb);
                nb &= nb - 1;
                int common = popcnt(adj[cand_x] & adj[y]);
                int ydeg = popcnt(adj[y]);
                heads.push_back({common * 32 + ydeg, y});
            }
            std::sort(heads.begin(), heads.end(), std::greater<>());
            for (auto [score, y] : heads) {
                if (test_arc(cand_x, y)) return true;
            }
        } else {
            std::vector<std::pair<int, int>> tails;
            for (int u = 0; u < n; ++u) {
                if ((adj[u] >> cand_x) & 1u) {
                    int common = 0;
                    for (int w = 0; w < n; ++w) {
                        if (w != u && w != cand_x && ((adj[w] >> cand_x) & 1u) && ((adj[w] >> u) & 1u)) ++common;
                    }
                    int uin = (n - 1) - popcnt(adj[u]);
                    tails.push_back({common * 32 + uin, u});
                }
            }
            std::sort(tails.begin(), tails.end(), std::greater<>());
            for (auto [score, u] : tails) {
                if (test_arc(u, cand_x)) return true;
            }
        }
    }

    // Fallback: test all arcs of T.
    for (int u = 0; u < n; ++u) {
        u32 nb = adj[u];
        while (nb) {
            int v = ctz(nb);
            nb &= nb - 1;
            if (test_arc(u, v)) return true;
        }
    }
    return false;
}

// Fast 9-vertex or 8-vertex path matrix P[s][t] (with P[s][s] = 1).
void compute_path_matrix_small(const u16* adj, int n, int mat[9][9]) {
    int sub_n = n - 1;
    u32 limit = 1u << sub_n;
    static int dp_tbl[256][8];
    for (int s = 0; s < n; ++s) {
        int map_v[8];
        int idx = 0;
        for (int v = 0; v < n; ++v) {
            if (v != s) map_v[idx++] = v;
        }
        u16 sub_adj[8];
        for (int a = 0; a < sub_n; ++a) {
            u16 row = 0;
            for (int b = 0; b < sub_n; ++b) {
                if ((adj[map_v[a]] >> map_v[b]) & 1u) row |= static_cast<u16>(1u << b);
            }
            sub_adj[a] = row;
        }
        for (u32 mask = 1; mask < limit; ++mask) {
            for (int a = 0; a < sub_n; ++a) dp_tbl[mask][a] = 0;
        }
        for (int a = 0; a < sub_n; ++a) {
            if ((adj[s] >> map_v[a]) & 1u) dp_tbl[1u << a][a] = 1;
        }
        int totals[8] = {};
        for (u32 mask = 1; mask < limit; ++mask) {
            u32 active = mask;
            while (active) {
                int a = ctz(active);
                active &= active - 1;
                int val = dp_tbl[mask][a];
                if (val == 0) continue;
                totals[a] += val;
                u32 rem = static_cast<u32>(sub_adj[a]) & (~mask);
                while (rem) {
                    int b = ctz(rem);
                    rem &= rem - 1;
                    dp_tbl[mask | (1u << b)][b] += val;
                }
            }
        }
        for (int t = 0; t < n; ++t) mat[s][t] = 0;
        mat[s][s] = 1;
        for (int a = 0; a < sub_n; ++a) mat[s][map_v[a]] = totals[a];
    }
}

// Check d=4 eligible arcs on bases of order h_n = n - 2 (for n=10 or n=11).
// Returns {ok, tested_bases, tested_groups, max_delta_found}.
struct MarkedCheckResult {
    bool ok = true;
    u64 bases_checked = 0;
    u64 groups_checked = 0;
    i64 max_delta = std::numeric_limits<i64>::min();
};

MarkedCheckResult check_d4_marked(const std::vector<u64>& base_list, int full_n, bool brute_cross_check) {
    MarkedCheckResult res;
    int h_n = full_n - 2;
    const int d_val = 4;
    const int upper_deg = (full_n - 1) - d_val; // 5 for n=10, 6 for n=11
    u16 adj[9];
    int deg[9];
    int mat[9][9];
    int row_sum[9];
    int weights[9];

    for (size_t b_idx = 0; b_idx < base_list.size(); ++b_idx) {
        decode_tournament(base_list[b_idx], h_n, adj);
        u32 forbid_x = 0;
        u32 must_x = 0;
        bool valid_base = true;
        for (int i = 0; i < h_n; ++i) {
            deg[i] = popcnt(adj[i]);
            if (deg[i] < d_val - 2 || deg[i] > upper_deg) {
                valid_base = false;
                break;
            }
            if (deg[i] == d_val - 2) forbid_x |= (1u << i);
            if (deg[i] == upper_deg) must_x |= (1u << i);
        }
        if (!valid_base) continue;
        // If >= 3 vertices are forced into both X and Y, j=1 is impossible (all of X is in Y, so Delta < 0).
        if (popcnt(must_x) >= 3) continue;

        ++res.bases_checked;
        compute_path_matrix_small(adj, h_n, mat);
        for (int i = 0; i < h_n; ++i) {
            int s = 0;
            for (int j = 0; j < h_n; ++j) s += mat[i][j];
            row_sum[i] = s;
        }

        // Enumerate all 3-element subsets X respecting forbid_x and must_x.
        for (int a = 0; a < h_n; ++a) {
            if ((forbid_x >> a) & 1u) continue;
            for (int b = a + 1; b < h_n; ++b) {
                if ((forbid_x >> b) & 1u) continue;
                for (int c = b + 1; c < h_n; ++c) {
                    if ((forbid_x >> c) & 1u) continue;
                    u32 x_mask = (1u << a) | (1u << b) | (1u << c);
                    if ((x_mask & must_x) != must_x) continue;

                    for (int i = 0; i < h_n; ++i) {
                        weights[i] = row_sum[i]
                            - (mat[i][a] + mat[i][b] + mat[i][c])
                            + (mat[a][i] + mat[b][i] + mat[c][i]);
                    }

                    // Lemma 2.2 for d=4, j=1:
                    int forced_sc = 0;
                    int sc_w = -1;
                    int x_arr[3] = {a, b, c};
                    for (int t = 0; t < 3; ++t) {
                        int v = x_arr[t];
                        if (deg[v] == d_val - 1) {
                            ++forced_sc;
                            sc_w = weights[v];
                        }
                    }
                    if (forced_sc > 1) continue;
                    if (forced_sc == 0) {
                        for (int t = 0; t < 3; ++t) {
                            int v = x_arr[t];
                            if (deg[v] < upper_deg && weights[v] > sc_w) sc_w = weights[v];
                        }
                    }
                    if (sc_w < 0) continue;

                    int forced_ret_cnt = 0;
                    int forced_ret_sum = 0;
                    int opt_ret[9];
                    int opt_cnt = 0;
                    for (int v = 0; v < h_n; ++v) {
                        if ((x_mask >> v) & 1u) continue;
                        if (deg[v] == upper_deg - 1) {
                            ++forced_ret_cnt;
                            forced_ret_sum += weights[v];
                        } else if (deg[v] > d_val - 2) {
                            opt_ret[opt_cnt++] = weights[v];
                        }
                    }
                    int ret_need = std::max(2, forced_ret_cnt);
                    if (ret_need > forced_ret_cnt + opt_cnt) continue;
                    if (2 + ret_need > upper_deg) continue; // |Y| = |X|-1 + ret_need <= U

                    std::sort(opt_ret, opt_ret + opt_cnt);
                    int ret_w = forced_ret_sum;
                    for (int t = 0; t < ret_need - forced_ret_cnt; ++t) {
                        ret_w += opt_ret[t];
                    }
                    i64 greedy_max = static_cast<i64>(sc_w) - static_cast<i64>(ret_w);
                    ++res.groups_checked;
                    if (greedy_max > res.max_delta) res.max_delta = greedy_max;
                    if (greedy_max >= 0) res.ok = false;

                    // Independent brute-force verification over all 2^(h_n) masks Y on a subset.
                    if (brute_cross_check && res.bases_checked <= 300) {
                        i64 brute_max = std::numeric_limits<i64>::min();
                        u32 y_limit = 1u << h_n;
                        for (u32 ym = 0; ym < y_limit; ++ym) {
                            int ysz = popcnt(ym);
                            if (ysz < d_val || ysz > upper_deg) continue;
                            if (popcnt(x_mask & ym) != 2) continue;
                            bool y_ok = true;
                            for (int v = 0; v < h_n; ++v) {
                                int nd = deg[v] + 2 - static_cast<int>((x_mask >> v) & 1u) - static_cast<int>((ym >> v) & 1u);
                                if (nd < d_val || nd > upper_deg) {
                                    y_ok = false;
                                    break;
                                }
                            }
                            if (!y_ok) continue;
                            i64 val = 0;
                            u32 scm = x_mask & (~ym);
                            u32 rtm = ym & (~x_mask);
                            while (scm) { int v = ctz(scm); scm &= scm - 1; val += weights[v]; }
                            while (rtm) { int v = ctz(rtm); rtm &= rtm - 1; val -= weights[v]; }
                            if (val > brute_max) brute_max = val;
                        }
                        if (brute_max != greedy_max) res.ok = false;
                    }
                }
            }
        }
    }
    return res;
}

// Exhaustive check for order 10, d = 3 (3-cycle out-neighborhood N^+(x) inside 9-vertex H' = T - {x}).
struct Order10D3Result {
    bool ok = true;
    u64 bases_checked = 0;
    u64 triples_checked = 0;
    i64 worst_best_delta = std::numeric_limits<i64>::min();
};

Order10D3Result check_order10_d3(const std::vector<u64>& list9) {
    Order10D3Result res;
    u16 adj9[9];
    u16 adj10[10];
    int deg9[9];

    for (u64 word : list9) {
        decode_tournament(word, 9, adj9);
        u32 must_in = 0;
        u32 forbid_in = 0;
        bool valid_h = true;
        for (int i = 0; i < 9; ++i) {
            deg9[i] = popcnt(adj9[i]);
            if (deg9[i] < 2 || deg9[i] > 6) {
                valid_h = false;
                break;
            }
            if (deg9[i] == 6) must_in |= (1u << i);
            if (deg9[i] == 2) forbid_in |= (1u << i);
        }
        if (!valid_h || popcnt(must_in) > 3) continue;
        ++res.bases_checked;

        for (int a = 0; a < 9; ++a) {
            if ((forbid_in >> a) & 1u) continue;
            for (int b = a + 1; b < 9; ++b) {
                if ((forbid_in >> b) & 1u) continue;
                for (int c = b + 1; c < 9; ++c) {
                    if ((forbid_in >> c) & 1u) continue;
                    u32 n_mask = (1u << a) | (1u << b) | (1u << c);
                    if ((n_mask & must_in) != must_in) continue;
                    // Check if {a, b, c} induces a 3-cycle in adj9.
                    bool ab = (adj9[a] >> b) & 1u;
                    bool bc = (adj9[b] >> c) & 1u;
                    bool ca = (adj9[c] >> a) & 1u;
                    bool is_cyc = (ab == bc) && (bc == ca);
                    if (!is_cyc) continue;

                    ++res.triples_checked;
                    // Build 10-vertex tournament with vertex 9 = x having N^+(x) = {a, b, c}.
                    adj10[9] = static_cast<u16>(n_mask);
                    for (int i = 0; i < 9; ++i) {
                        adj10[i] = static_cast<u16>(adj9[i] | (((n_mask >> i) & 1u) ? 0u : (1u << 9)));
                    }
                    // Check if at least one of 9->a, 9->b, 9->c decreases C(T).
                    i64 da = delta_via_lemma(adj10, 10, 9, a);
                    i64 best_d = da;
                    if (best_d >= 0) {
                        i64 db = delta_via_lemma(adj10, 10, 9, b);
                        if (db < best_d) best_d = db;
                    }
                    if (best_d >= 0) {
                        i64 dc = delta_via_lemma(adj10, 10, 9, c);
                        if (dc < best_d) best_d = dc;
                    }
                    if (best_d > res.worst_best_delta) res.worst_best_delta = best_d;
                    if (best_d >= 0) res.ok = false;
                }
            }
        }
    }
    return res;
}

// Exhaustive check of all regular 11-vertex tournaments (d=5) via 9-vertex bases H = T - {x, y}.
struct Reg11Result {
    bool ok = true;
    u64 bases_checked = 0;
    i64 max_delta = std::numeric_limits<i64>::min();
};

Reg11Result check_regular_order11(const std::vector<u64>& list9) {
    Reg11Result res;
    u16 adj[9];
    int deg[9];
    int mat[9][9];

    for (u64 word : list9) {
        decode_tournament(word, 9, adj);
        bool valid = true;
        int c3 = 0;
        int c5 = 0;
        for (int i = 0; i < 9; ++i) {
            deg[i] = popcnt(adj[i]);
            if (deg[i] < 3 || deg[i] > 5) {
                valid = false;
                break;
            }
            if (deg[i] == 3) ++c3;
            if (deg[i] == 5) ++c5;
        }
        if (!valid || c3 != c5) continue;
        ++res.bases_checked;

        compute_path_matrix_small(adj, 9, mat);
        // m_i = deg[i] - 3 in {0, 1, 2}.
        // 2*Delta = (X - Y)^T (P(2*1 - m) + P^T m).
        int mid_vals[9];
        int mid_cnt = 0;
        for (int i = 0; i < 9; ++i) {
            if (deg[i] != 4) continue;
            i64 s = 0;
            for (int j = 0; j < 9; ++j) {
                int mj = deg[j] - 3;
                s += static_cast<i64>(mat[i][j]) * (2 - mj) + static_cast<i64>(mat[j][i]) * mj;
            }
            mid_vals[mid_cnt++] = static_cast<int>(s);
        }
        std::sort(mid_vals, mid_vals + mid_cnt, std::greater<int>());
        int sc_cnt = 4 - c5; // 4 - a shortcuts, 5 - a returns
        i64 two_delta = 0;
        for (int t = 0; t < mid_cnt; ++t) {
            two_delta += (t < sc_cnt) ? mid_vals[t] : -mid_vals[t];
        }
        if ((two_delta & 1LL) != 0) res.ok = false;
        i64 delta = two_delta / 2;
        if (delta > res.max_delta) res.max_delta = delta;
        if (delta >= 0) res.ok = false;
    }
    return res;
}

// Branchless 2-direction weighted subset DP for regular order-13 bases H (11 vertices).
i64 eval_regular13_base(const u16 adjH[11], const int degH[11], int a_val, int out_vec[11]) {
    static int dp_fwd[2048][12] = {};
    static int dp_bwd[2048][12] = {};

    int out_list[11][6];
    int in_list[11][6];
    int wf[11];
    int wb[11];
    for (int v = 0; v < 11; ++v) {
        wf[v] = 6 - degH[v];
        wb[v] = degH[v] - 4;
        int oc = 0;
        int ic = 0;
        for (int u = 0; u < 11; ++u) {
            if (u == v) continue;
            if ((adjH[v] >> u) & 1u) out_list[v][oc++] = u;
            else in_list[v][ic++] = u;
        }
        while (oc < 6) out_list[v][oc++] = 11;
        while (ic < 6) in_list[v][ic++] = 11;
    }

    for (u32 sub = 0; sub < 2047u; ++sub) {
        const int* rf = dp_fwd[sub];
        const int* rb = dp_bwd[sub];
        u32 comp = (~sub) & 0x7FFu;
        while (comp) {
            int v = ctz(comp);
            comp &= comp - 1;
            u32 nxt = sub | (1u << v);
            const int* ol = out_list[v];
            dp_fwd[nxt][v] = wf[v] + rf[ol[0]] + rf[ol[1]] + rf[ol[2]]
                                   + rf[ol[3]] + rf[ol[4]] + rf[ol[5]];
            const int* il = in_list[v];
            dp_bwd[nxt][v] = wb[v] + rb[il[0]] + rb[il[1]] + rb[il[2]]
                                   + rb[il[3]] + rb[il[4]] + rb[il[5]];
        }
    }

    int mid_vals[11];
    int mid_cnt = 0;
    for (int v = 0; v < 11; ++v) {
        out_vec[v] = dp_fwd[2047][v] + dp_bwd[2047][v];
        if (degH[v] == 5) mid_vals[mid_cnt++] = out_vec[v];
    }
    std::sort(mid_vals, mid_vals + mid_cnt, std::greater<int>());
    int sc_cnt = 5 - a_val;
    i64 two_delta = 0;
    for (int t = 0; t < mid_cnt; ++t) {
        two_delta += (t < sc_cnt) ? mid_vals[t] : -mid_vals[t];
    }
    return two_delta;
}

struct Reg13BinResult {
    bool ok = true;
    u64 encodings = 0;
    i64 max_delta = std::numeric_limits<i64>::min();
    u64 best_before = 0;
    u64 best_after = 0;
    bool matched_table_pair = false;
};

void reconstruct_and_recount_reg13(
    const u16 adjH[11], const int degH[11], const int vec[11], int a_val,
    u64& out_before, u64& out_after, bool& out_regular_ok
) {
    std::vector<std::pair<int, int>> mids;
    u32 x_mask = 0;
    u32 y_mask = 0;
    for (int v = 0; v < 11; ++v) {
        if (degH[v] == 6) {
            x_mask |= (1u << v);
            y_mask |= (1u << v);
        } else if (degH[v] == 5) {
            mids.push_back({vec[v], v});
        }
    }
    std::sort(mids.begin(), mids.end(), std::greater<>());
    int sc_cnt = 5 - a_val;
    for (size_t i = 0; i < mids.size(); ++i) {
        if (static_cast<int>(i) < sc_cnt) x_mask |= (1u << mids[i].second);
        else y_mask |= (1u << mids[i].second);
    }

    u16 adj13[13] = {};
    for (int i = 0; i < 11; ++i) {
        u16 row = adjH[i];
        if (!((y_mask >> i) & 1u)) row |= static_cast<u16>(1u << 11);
        if (!((x_mask >> i) & 1u)) row |= static_cast<u16>(1u << 12);
        adj13[i] = row;
    }
    adj13[11] = static_cast<u16>(y_mask);
    adj13[12] = static_cast<u16>(x_mask | (1u << 11));

    out_regular_ok = is_valid_tournament(adj13, 13);
    for (int i = 0; i < 13 && out_regular_ok; ++i) {
        if (popcnt(adj13[i]) != 6) out_regular_ok = false;
    }
    out_before = count_cycles(adj13, 13);
    flip_arc(adj13, 12, 11);
    out_after = count_cycles(adj13, 13);
}

void check_regular_order13_a0_a1(
    const std::vector<u64>& list9,
    Reg13BinResult& res_a0,
    Reg13BinResult& res_a1,
    u64 expected_before_a0, u64 expected_after_a0,
    u64 expected_before_a1, u64 expected_after_a1
) {
    struct SavedExt {
        u16 adjH[11];
        int degH[11];
        int vec[11];
    };
    std::vector<SavedExt> exts_a0;
    std::vector<SavedExt> exts_a1;

    u16 adjG[9];
    int degG[9];

    auto run_encoding = [&](const u16 base[9], u32 m9, u32 m10, int a_val,
                            Reg13BinResult& bin_res, std::vector<SavedExt>& saved) {
        u16 adjH[11];
        int degH[11];
        for (int i = 0; i < 9; ++i) {
            u16 row = base[i];
            if (!((m9 >> i) & 1u)) row |= static_cast<u16>(1u << 9);
            if (!((m10 >> i) & 1u)) row |= static_cast<u16>(1u << 10);
            adjH[i] = row;
        }
        adjH[9] = static_cast<u16>(m9 | (1u << 10));
        adjH[10] = static_cast<u16>(m10);
        int c4 = 0, c6 = 0;
        for (int i = 0; i < 11; ++i) {
            degH[i] = popcnt(adjH[i]);
            if (degH[i] == 4) ++c4;
            else if (degH[i] == 6) ++c6;
            else if (degH[i] != 5) bin_res.ok = false;
        }
        if (c4 != a_val || c6 != a_val) bin_res.ok = false;

        ++bin_res.encodings;
        int vec[11];
        i64 two_delta = eval_regular13_base(adjH, degH, a_val, vec);
        if ((two_delta & 1LL) != 0) bin_res.ok = false;
        i64 delta = two_delta / 2;
        if (delta > bin_res.max_delta) {
            bin_res.max_delta = delta;
            saved.clear();
            SavedExt ex;
            std::memcpy(ex.adjH, adjH, sizeof(adjH));
            std::memcpy(ex.degH, degH, sizeof(degH));
            std::memcpy(ex.vec, vec, sizeof(vec));
            saved.push_back(ex);
        } else if (delta == bin_res.max_delta && saved.size() < 64) {
            SavedExt ex;
            std::memcpy(ex.adjH, adjH, sizeof(adjH));
            std::memcpy(ex.degH, degH, sizeof(degH));
            std::memcpy(ex.vec, vec, sizeof(vec));
            saved.push_back(ex);
        }
    };

    for (u64 word : list9) {
        decode_tournament(word, 9, adjG);
        bool valid = true;
        u32 mask4 = 0;
        u32 mask5 = 0;
        int v4[9];
        int c4 = 0;
        int c5 = 0;
        for (int i = 0; i < 9; ++i) {
            degG[i] = popcnt(adjG[i]);
            if (degG[i] < 3 || degG[i] > 5) {
                valid = false;
                break;
            }
            if (degG[i] == 4) {
                mask4 |= (1u << i);
                v4[c4++] = i;
            } else if (degG[i] == 5) {
                mask5 |= (1u << i);
                ++c5;
            }
        }
        if (!valid) continue;

        auto enum_subsets = [&](int need, int a_val, Reg13BinResult& bin_res, std::vector<SavedExt>& saved) {
            if (need < 0 || need > c4) return;
            u32 sub_limit = 1u << c4;
            for (u32 bits = 0; bits < sub_limit; ++bits) {
                if (popcnt(bits) != need) continue;
                u32 chosen = 0;
                for (int t = 0; t < c4; ++t) {
                    if ((bits >> t) & 1u) chosen |= (1u << v4[t]);
                }
                u32 m9 = mask5 | chosen;
                u32 m10 = mask5 | (mask4 ^ chosen);
                run_encoding(adjG, m9, m10, a_val, bin_res, saved);
            }
        };

        // a = 0: |m9| = 4, |m10| = 5.
        enum_subsets(4 - c5, 0, res_a0, exts_a0);
        // a = 1: subcase (9 low, 10 high) => |m9| = 3, |m10| = 6.
        enum_subsets(3 - c5, 1, res_a1, exts_a1);
        // a = 1: subcase (9 high, 10 low) => |m9| = 5, |m10| = 4.
        enum_subsets(5 - c5, 1, res_a1, exts_a1);
    }

    auto verify_ext = [](Reg13BinResult& bin_res, const std::vector<SavedExt>& saved,
                         int a_val, u64 exp_before, u64 exp_after) {
        if (saved.empty()) {
            bin_res.ok = false;
            return;
        }
        for (size_t i = 0; i < saved.size(); ++i) {
            u64 bf = 0, af = 0;
            bool reg_ok = false;
            reconstruct_and_recount_reg13(saved[i].adjH, saved[i].degH, saved[i].vec, a_val, bf, af, reg_ok);
            if (!reg_ok || static_cast<i64>(af) - static_cast<i64>(bf) != bin_res.max_delta) {
                bin_res.ok = false;
            }
            if (i == 0) {
                bin_res.best_before = bf;
                bin_res.best_after = af;
            }
            if (bf == exp_before && af == exp_after) {
                bin_res.matched_table_pair = true;
                bin_res.best_before = bf;
                bin_res.best_after = af;
                break;
            }
        }
    };

    verify_ext(res_a0, exts_a0, 0, expected_before_a0, expected_after_a0);
    verify_ext(res_a1, exts_a1, 1, expected_before_a1, expected_after_a1);
}

// Section 3 & Section 5 independent labelled counts via score-multiset DP.
struct LabelledCounts {
    u64 total_11 = 0;
    u64 bases_11_in_2_8 = 0;
    u128 marked_13_eligible = 0;
};

LabelledCounts compute_labelled_counts() {
    u64 binom[12][12] = {};
    for (int i = 0; i <= 11; ++i) {
        binom[i][0] = binom[i][i] = 1;
        for (int j = 1; j < i; ++j) binom[i][j] = binom[i - 1][j - 1] + binom[i - 1][j];
    }

    using Key = std::array<uint8_t, 11>;
    std::map<Key, u64> cur;
    Key empty_key = {};
    cur[empty_key] = 1ULL;

    for (int s = 0; s < 11; ++s) {
        std::map<Key, u64> nxt;
        for (const auto& kv : cur) {
            const Key& cnt = kv.first;
            u64 ways = kv.second;
            int active_scores[11];
            int ac = 0;
            for (int sc = 0; sc < s; ++sc) {
                if (cnt[sc] > 0) active_scores[ac++] = sc;
            }
            Key next_cnt = {};
            auto rec = [&](auto& self, int idx, u64 mult, int new_sc) -> void {
                if (idx == ac) {
                    next_cnt[new_sc] += 1;
                    nxt[next_cnt] += ways * mult;
                    next_cnt[new_sc] -= 1;
                    return;
                }
                int sc = active_scores[idx];
                int avail = cnt[sc];
                for (int b = 0; b <= avail; ++b) {
                    next_cnt[sc] += static_cast<uint8_t>(b);
                    next_cnt[sc + 1] += static_cast<uint8_t>(avail - b);
                    self(self, idx + 1, mult * binom[avail][b], new_sc + b);
                    next_cnt[sc] -= static_cast<uint8_t>(b);
                    next_cnt[sc + 1] -= static_cast<uint8_t>(avail - b);
                }
            };
            rec(rec, 0, 1ULL, 0);
        }
        cur.swap(nxt);
    }

    LabelledCounts out;
    for (const auto& kv : cur) {
        const Key& cnt = kv.first;
        u64 ways = kv.second;
        out.total_11 += ways;
        if (cnt[0] == 0 && cnt[1] == 0 && cnt[9] == 0 && cnt[10] == 0) {
            out.bases_11_in_2_8 += ways;
        }
        // Section 5: count valid (X, Y) for d in {4, 5}, U = 12 - d, |X| = d-1, d <= |Y| <= U, |X cap Y| >= 2.
        for (int d_val = 4; d_val <= 5; ++d_val) {
            int upper_deg = 12 - d_val;
            bool ok_scores = true;
            int score_list[11];
            int pos = 0;
            for (int sc = 0; sc <= 10; ++sc) {
                if (cnt[sc] > 0) {
                    if (sc < d_val - 2 || sc > upper_deg) {
                        ok_scores = false;
                        break;
                    }
                    for (int t = 0; t < cnt[sc]; ++t) score_list[pos++] = sc;
                }
            }
            if (!ok_scores) continue;

            // dp_xy[sx][sy][sxy] for sx in 0..d-1, sy in 0..U, sxy in 0..d-1.
            u64 dp_xy[5][9][5] = {};
            u64 nxt_xy[5][9][5] = {};
            dp_xy[0][0][0] = 1ULL;
            int max_x = d_val - 1;
            for (int idx = 0; idx < 11; ++idx) {
                int k = score_list[idx];
                bool allow00 = (k + 2 >= d_val && k + 2 <= upper_deg);
                bool allow10 = (k + 1 >= d_val && k + 1 <= upper_deg);
                bool allow11 = (k >= d_val && k <= upper_deg);
                std::memset(nxt_xy, 0, sizeof(nxt_xy));
                for (int sx = 0; sx <= max_x; ++sx) {
                    for (int sy = 0; sy <= upper_deg; ++sy) {
                        for (int sxy = 0; sxy <= sx; ++sxy) {
                            u64 v = dp_xy[sx][sy][sxy];
                            if (v == 0) continue;
                            if (allow00) nxt_xy[sx][sy][sxy] += v;
                            if (allow10) {
                                if (sx + 1 <= max_x) nxt_xy[sx + 1][sy][sxy] += v;
                                if (sy + 1 <= upper_deg) nxt_xy[sx][sy + 1][sxy] += v;
                            }
                            if (allow11 && sx + 1 <= max_x && sy + 1 <= upper_deg) {
                                nxt_xy[sx + 1][sy + 1][sxy + 1] += v;
                            }
                        }
                    }
                }
                std::memcpy(dp_xy, nxt_xy, sizeof(dp_xy));
            }
            u64 valid_pairs = 0;
            for (int sy = d_val; sy <= upper_deg; ++sy) {
                for (int sxy = 2; sxy <= max_x; ++sxy) {
                    valid_pairs += dp_xy[max_x][sy][sxy];
                }
            }
            out.marked_13_eligible += static_cast<u128>(ways) * static_cast<u128>(valid_pairs);
        }
    }
    return out;
}

// Verify Order-13 Type 2 exception against Table 2 Row 2 and Theorem 1.2 properties.
struct Type2Check {
    bool ok = false;
    u64 c_before = 0;
    u64 c_after_bad = 0;
    u64 c_after_best = 0;
    int tri_module_count = 0;
    bool all_78_identity_ok = true;
};

Type2Check verify_order13_type2(const u16 adj13[13]) {
    Type2Check out;
    if (!is_valid_tournament(adj13, 13)) return out;
    int deg[13];
    for (int i = 0; i < 13; ++i) {
        deg[i] = popcnt(adj13[i]);
        if (deg[i] < 4 || deg[i] > 8) return out;
    }
    if (deg[12] != 4 || deg[11] != 4) return out;
    if (!((adj13[12] >> 11) & 1u)) return out;
    if (popcnt(adj13[12] & adj13[11]) != 2) return out;

    // Check eligible heads at 12 and maximizing eligible head.
    int max_elig_deg = -1;
    std::vector<int> max_elig_heads;
    u32 out12 = adj13[12];
    while (out12) {
        int y = ctz(out12);
        out12 &= out12 - 1;
        if (popcnt(adj13[12] & adj13[y]) >= 2) {
            if (deg[y] > max_elig_deg) {
                max_elig_deg = deg[y];
                max_elig_heads.clear();
                max_elig_heads.push_back(y);
            } else if (deg[y] == max_elig_deg) {
                max_elig_heads.push_back(y);
            }
        }
    }
    if (max_elig_deg != 8 || max_elig_heads.size() != 1 || max_elig_heads[0] != 0) return out;

    out.c_before = count_cycles(adj13, 13);
    u16 tmp[13];
    std::memcpy(tmp, adj13, sizeof(tmp));
    flip_arc(tmp, 12, 11);
    out.c_after_bad = count_cycles(tmp, 13);

    std::memcpy(tmp, adj13, sizeof(tmp));
    flip_arc(tmp, 12, 0);
    out.c_after_best = count_cycles(tmp, 13);

    // Check all 78 arc reversals against Q(u, v) identity.
    u64 Q[16][16];
    count_all_paths(adj13, 13, Q);
    for (int u = 0; u < 13; ++u) {
        u32 nb = adj13[u];
        while (nb) {
            int v = ctz(nb);
            nb &= nb - 1;
            std::memcpy(tmp, adj13, sizeof(tmp));
            flip_arc(tmp, u, v);
            u64 rev_c = count_cycles(tmp, 13);
            if (rev_c + 1ULL + Q[v][u] != out.c_before + Q[u][v]) {
                out.all_78_identity_ok = false;
            }
        }
    }

    // Check proper modules (specifically triangle modules of size 3).
    u32 full = (1u << 13) - 1u;
    for (u32 sub = 1; sub < full; ++sub) {
        int sz = popcnt(sub);
        if (sz < 2) continue;
        bool is_mod = true;
        for (int u = 0; u < 13; ++u) {
            if ((sub >> u) & 1u) continue;
            u32 hits = static_cast<u32>(adj13[u]) & sub;
            if (hits != 0u && hits != sub) {
                is_mod = false;
                break;
            }
        }
        if (is_mod && sz == 3) {
            int v0 = ctz(sub);
            u32 r = sub & (sub - 1);
            int v1 = ctz(r);
            int v2 = ctz(r & (r - 1));
            bool e01 = (adj13[v0] >> v1) & 1u;
            bool e12 = (adj13[v1] >> v2) & 1u;
            bool e20 = (adj13[v2] >> v0) & 1u;
            if ((e01 == e12) && (e12 == e20)) ++out.tri_module_count;
        }
    }

    out.ok = (out.c_before == 405098ULL)
          && (out.c_after_bad == 405335ULL)
          && (out.c_after_bad - out.c_before == 237ULL)
          && (out.c_after_best == 318233ULL)
          && (out.tri_module_count >= 1)
          && out.all_78_identity_ok;
    return out;
}

// Verify Proposition 7.1 (Order-14 prime 4-strong tournament with failing eligible candidate).
struct Order14Check {
    bool ok = false;
    bool is_prime = false;
    bool strong_after_all_3_del = false;
    int min_cut = 0;
    u64 c_before = 0;
    u64 c_after_bad = 0;
    u64 c_after_good = 0;
    int decreasing_count = 0;
    bool all_91_identity_ok = true;
};

Order14Check verify_order14_example(const u16 adj14[14]) {
    Order14Check out;
    if (!is_valid_tournament(adj14, 14)) return out;
    int deg[14];
    for (int i = 0; i < 14; ++i) {
        deg[i] = popcnt(adj14[i]);
        if (deg[i] < 4 || deg[i] > 9) return out;
    }

    // Check primeness over all 2^14 - 16 proper subsets of size >= 2.
    u32 full = (1u << 14) - 1u;
    out.is_prime = true;
    for (u32 sub = 1; sub < full; ++sub) {
        if (popcnt(sub) < 2) continue;
        bool is_mod = true;
        for (int u = 0; u < 14; ++u) {
            if ((sub >> u) & 1u) continue;
            u32 hits = static_cast<u32>(adj14[u]) & sub;
            if (hits != 0u && hits != sub) {
                is_mod = false;
                break;
            }
        }
        if (is_mod) {
            out.is_prime = false;
            break;
        }
    }

    // Check vertex connectivity via external out-neighbor cut formula.
    int best_cut = 14;
    for (u32 sub = 1; sub < full; ++sub) {
        u32 reach = 0;
        u32 cur = sub;
        while (cur) {
            int u = ctz(cur);
            cur &= cur - 1;
            reach |= adj14[u];
        }
        u32 ext = reach & (~sub) & full;
        if ((sub | ext) != full) {
            int sz = popcnt(ext);
            if (sz < best_cut) best_cut = sz;
        }
    }
    out.min_cut = best_cut;

    // Directly check strong connectivity after every deletion of 3 vertices (364 triples).
    out.strong_after_all_3_del = true;
    for (int a = 0; a < 14 && out.strong_after_all_3_del; ++a) {
        for (int b = a + 1; b < 14 && out.strong_after_all_3_del; ++b) {
            for (int c = b + 1; c < 14; ++c) {
                u32 rem = full ^ (1u << a) ^ (1u << b) ^ (1u << c);
                if (!is_strongly_connected_subset(adj14, 14, rem)) {
                    out.strong_after_all_3_del = false;
                    break;
                }
            }
        }
    }

    // Check vertex 12 out-neighbors {0, 1, 2, 11} and eligible heads {0, 11}.
    if (adj14[12] != ((1u << 0) | (1u << 1) | (1u << 2) | (1u << 11))) return out;
    u32 elig_mask = 0;
    u32 nb12 = adj14[12];
    while (nb12) {
        int y = ctz(nb12);
        nb12 &= nb12 - 1;
        if (popcnt(adj14[12] & adj14[y]) >= 2) elig_mask |= (1u << y);
    }
    if (elig_mask != ((1u << 0) | (1u << 11))) return out;
    if (deg[0] != 8 || deg[11] != 4) return out;

    // Direct cycle count + all 91 reversals + Q(u, v) identity check.
    out.c_before = count_cycles(adj14, 14);
    u64 Q[16][16];
    count_all_paths(adj14, 14, Q);

    u16 tmp[14];
    for (int u = 0; u < 14; ++u) {
        u32 nb = adj14[u];
        while (nb) {
            int v = ctz(nb);
            nb &= nb - 1;
            std::memcpy(tmp, adj14, sizeof(tmp));
            flip_arc(tmp, u, v);
            u64 rev_c = count_cycles(tmp, 14);
            if (rev_c + 1ULL + Q[v][u] != out.c_before + Q[u][v]) {
                out.all_91_identity_ok = false;
            }
            if (rev_c < out.c_before) ++out.decreasing_count;
            if (u == 12 && v == 11) out.c_after_bad = rev_c;
            if (u == 12 && v == 0) out.c_after_good = rev_c;
        }
    }

    out.ok = out.is_prime
          && out.strong_after_all_3_del
          && (out.min_cut == 4)
          && (out.c_before == 2086869ULL)
          && (out.c_after_bad == 2094180ULL)
          && (out.c_after_good == 1724347ULL)
          && (out.decreasing_count == 38)
          && out.all_91_identity_ok;
    return out;
}

} // namespace

int main() {
    bool all_checks_passed = true;

    // 1. Generate all nonisomorphic tournaments for orders 1 through 9.
    const u64 expected_counts[10] = {0, 1, 1, 2, 4, 12, 56, 456, 6880, 191536};
    std::vector<std::vector<u64>> tours(10);
    tours[1] = {0ULL};
    for (int n = 2; n <= 9; ++n) {
        tours[n] = extend_tournaments(tours[n - 1], n);
        if (tours[n].size() != expected_counts[n]) {
            all_checks_passed = false;
        }
    }
    std::cout << "Generated nonisomorphic tournaments n=3..9: ";
    for (int n = 3; n <= 9; ++n) {
        std::cout << "n=" << n << ":" << tours[n].size() << (n < 9 ? ", " : "\n");
    }

    // 2. Exhaustively verify Theorem 1.1 for ALL nontransitive tournaments n = 3..9.
    u64 verified_nontrans_3_8 = 0;
    u64 verified_nontrans_9 = 0;
    u64 identity_arcs_checked = 0;
    u64 cross_checked_n9 = 0;
    bool orders_3_9_ok = true;

    for (int n = 3; n <= 8; ++n) {
        u16 adj[9];
        for (u64 word : tours[n]) {
            decode_tournament(word, n, adj);
            if (is_transitive(adj, n)) continue;
            int out_u = -1, out_v = -1;
            i64 out_d = 0;
            if (!has_decreasing_arc(adj, n, true, out_u, out_v, out_d)) {
                orders_3_9_ok = false;
            }
            // Cross-check Lemma 2.1 against direct cycle count on every n <= 7 and first 200 of n=8.
            if (n <= 7 || verified_nontrans_3_8 < 800) {
                i64 lem_d = delta_via_lemma(adj, n, out_u, out_v);
                if (lem_d != out_d) orders_3_9_ok = false;
                ++identity_arcs_checked;
            }
            ++verified_nontrans_3_8;
        }
    }

    {
        u16 adj[9];
        for (u64 word : tours[9]) {
            decode_tournament(word, 9, adj);
            if (is_transitive(adj, 9)) continue;
            int out_u = -1, out_v = -1;
            i64 out_d = 0;
            if (!has_decreasing_arc(adj, 9, false, out_u, out_v, out_d)) {
                orders_3_9_ok = false;
            }
            if (cross_checked_n9 < 500 && is_strongly_connected_subset(adj, 9, (1u << 9) - 1u)) {
                u64 bf = count_cycles(adj, 9);
                flip_arc(adj, out_u, out_v);
                u64 af = count_cycles(adj, 9);
                if (static_cast<i64>(af) - static_cast<i64>(bf) != out_d) {
                    orders_3_9_ok = false;
                }
                ++cross_checked_n9;
            }
            ++verified_nontrans_9;
        }
    }
    if (!orders_3_9_ok) all_checks_passed = false;
    std::cout << "Orders 3..9 check: " << (orders_3_9_ok ? "OK" : "MISMATCH")
              << " (nontrans 3..8=" << verified_nontrans_3_8
              << ", nontrans 9=" << verified_nontrans_9 << ")\n";

    // 3. Exhaustively verify ALL strongly connected (hence all nontransitive) tournaments of order 10.
    // d=1,2 hold algebraically by Lemma 2.1 (X \ Y = empty, |Y \ X| >= 1, W_i >= 1).
    Order10D3Result n10_d3 = check_order10_d3(tours[9]);
    MarkedCheckResult n10_d4 = check_d4_marked(tours[8], 10, true);
    if (!n10_d3.ok || !n10_d4.ok) all_checks_passed = false;
    std::cout << "Order 10 check: d=3 " << (n10_d3.ok ? "OK" : "MISMATCH")
              << " (triples=" << n10_d3.triples_checked << ", max_best_delta=" << n10_d3.worst_best_delta << "), "
              << "d=4 " << (n10_d4.ok ? "OK" : "MISMATCH")
              << " (groups=" << n10_d4.groups_checked << ", max_delta=" << n10_d4.max_delta << ")\n";

    // 4. Exhaustively verify order 11 for d = 4 (all eligible arcs) and d = 5 (all regular tournaments).
    MarkedCheckResult n11_d4 = check_d4_marked(tours[9], 11, false);
    Reg11Result n11_d5 = check_regular_order11(tours[9]);
    if (!n11_d4.ok || !n11_d5.ok) all_checks_passed = false;
    std::cout << "Order 11 check: d=4 " << (n11_d4.ok ? "OK" : "MISMATCH")
              << " (groups=" << n11_d4.groups_checked << ", max_delta=" << n11_d4.max_delta << "), "
              << "d=5 regular " << (n11_d5.ok ? "OK" : "MISMATCH")
              << " (bases=" << n11_d5.bases_checked << ", max_delta=" << n11_d5.max_delta << ")\n";

    // 5. Order 13 regular case (Section 6, Table 3) for a = 0 and a = 1.
    Reg13BinResult reg13_a0, reg13_a1;
    check_regular_order13_a0_a1(
        tours[9], reg13_a0, reg13_a1,
        1232341ULL, 1185232ULL,
        1231518ULL, 1192173ULL
    );
    bool reg13_a0_match = reg13_a0.ok
        && (reg13_a0.encodings == 67709ULL)
        && (reg13_a0.max_delta == -47109LL)
        && reg13_a0.matched_table_pair;
    bool reg13_a1_match = reg13_a1.ok
        && (reg13_a1.encodings == 100243ULL)
        && (reg13_a1.max_delta == -39345LL)
        && reg13_a1.matched_table_pair;
    if (!reg13_a0_match || !reg13_a1_match) all_checks_passed = false;
    std::cout << "Order 13 regular a=0: " << (reg13_a0_match ? "OK" : "MISMATCH")
              << " (enc=" << reg13_a0.encodings << ", max_delta=" << reg13_a0.max_delta
              << ", before=" << reg13_a0.best_before << ", after=" << reg13_a0.best_after << ")\n";
    std::cout << "Order 13 regular a=1: " << (reg13_a1_match ? "OK" : "MISMATCH")
              << " (enc=" << reg13_a1.encodings << ", max_delta=" << reg13_a1.max_delta
              << ", before=" << reg13_a1.best_before << ", after=" << reg13_a1.best_after << ")\n";

    // 6. Independent labelled counts (Section 3 and Section 5).
    LabelledCounts lcounts = compute_labelled_counts();
    std::string marked13_str = u128_to_string(lcounts.marked_13_eligible);
    bool labelled_ok = (lcounts.total_11 == (1ULL << 55))
        && (lcounts.bases_11_in_2_8 == 28386234618445824ULL)
        && (marked13_str == "993381079962800559360");
    if (!labelled_ok) all_checks_passed = false;
    std::cout << "Labelled counts: " << (labelled_ok ? "OK" : "MISMATCH")
              << " (bases11=" << lcounts.bases_11_in_2_8
              << ", marked13=" << marked13_str << ")\n";

    // 7. Printed Order-14 tournament (Section 7, Proposition 7.1) and extracted Order-13 Type 2 (Table 2).
    const u16 masks14[14] = {
        1662, 10108, 12152, 16240, 5856, 7872, 6784,
        12559, 15985, 7296, 14528, 147, 2055, 6769
    };
    Order14Check o14 = verify_order14_example(masks14);
    if (!o14.ok) all_checks_passed = false;
    std::cout << "Order 14 Proposition 7.1: " << (o14.ok ? "OK" : "MISMATCH")
              << " (prime=" << o14.is_prime << ", min_cut=" << o14.min_cut
              << ", strong3=" << o14.strong_after_all_3_del
              << ", C=" << o14.c_before << ", bad=" << o14.c_after_bad
              << ", good=" << o14.c_after_good << ", dec=" << o14.decreasing_count << ")\n";

    u16 masks13_type2[13];
    for (int i = 0; i < 13; ++i) {
        masks13_type2[i] = static_cast<u16>(masks14[i] & ((1u << 13) - 1u));
    }
    Type2Check t2 = verify_order13_type2(masks13_type2);
    if (!t2.ok) all_checks_passed = false;
    std::cout << "Order 13 Type 2 (Table 2 row 2): " << (t2.ok ? "OK" : "MISMATCH")
              << " (C=" << t2.c_before << ", bad=" << t2.c_after_bad
              << ", best=" << t2.c_after_best << ", tri_mods=" << t2.tri_module_count << ")\n";

    // 8. NEGATIVE CONTROLS: corrupted objects & shifted bound must all be REJECTED.
    // Control A: Transitive 6-vertex tournament must be rejected by has_decreasing_arc.
    u16 trans6[6] = {};
    for (int i = 0; i < 6; ++i) {
        for (int j = i + 1; j < 6; ++j) trans6[i] |= static_cast<u16>(1u << j);
    }
    int cu = -1, cv = -1;
    i64 cd = 0;
    bool ctrl_trans_rejected = !has_decreasing_arc(trans6, 6, true, cu, cv, cd);

    // Control B: Corrupted 14-vertex tournament (flip arc 0 -> 1) must be rejected by verify_order14_example.
    u16 corrupt14[14];
    std::memcpy(corrupt14, masks14, sizeof(corrupt14));
    flip_arc(corrupt14, 0, 1);
    bool ctrl_o14_rejected = !verify_order14_example(corrupt14).ok;

    // Control C: Corrupted Order-13 Type 2 (flip arc 12 -> 11) must be rejected by verify_order13_type2.
    u16 corrupt13[13];
    std::memcpy(corrupt13, masks13_type2, sizeof(corrupt13));
    flip_arc(corrupt13, 12, 11);
    bool ctrl_t2_rejected = !verify_order13_type2(corrupt13).ok;

    // Control D: Shifted bound on regular order-13 a=0 (claiming max_delta <= -47110 instead of -47109).
    bool ctrl_shift_rejected = !(reg13_a0.max_delta <= -47110LL);

    bool all_controls_rejected = ctrl_trans_rejected && ctrl_o14_rejected
                              && ctrl_t2_rejected && ctrl_shift_rejected;
    std::cout << "Negative controls: trans=" << (ctrl_trans_rejected ? "REJECTED" : "ACCEPTED")
              << ", corrupt14=" << (ctrl_o14_rejected ? "REJECTED" : "ACCEPTED")
              << ", corrupt13=" << (ctrl_t2_rejected ? "REJECTED" : "ACCEPTED")
              << ", shifted_reg13=" << (ctrl_shift_rejected ? "REJECTED" : "ACCEPTED") << "\n";

    std::string final_result = (all_checks_passed && all_controls_rejected) ? "PART" : "FAILS";
    std::string final_control = all_controls_rejected ? "REJECTED" : "ACCEPTED";

    std::ostringstream nums;
    nums << "tours_n9=" << tours[9].size()
         << "; nontrans_3_9=" << (verified_nontrans_3_8 + verified_nontrans_9)
         << "; n10_d3_triples=" << n10_d3.triples_checked
         << "; n10_d4_max=" << n10_d4.max_delta
         << "; n11_d4_max=" << n11_d4.max_delta
         << "; n11_reg_max=" << n11_d5.max_delta
         << "; reg13_a0_enc=" << reg13_a0.encodings
         << "; reg13_a0_max=" << reg13_a0.max_delta
         << "; reg13_a0_pair=" << reg13_a0.best_before << "->" << reg13_a0.best_after
         << "; reg13_a1_enc=" << reg13_a1.encodings
         << "; reg13_a1_max=" << reg13_a1.max_delta
         << "; reg13_a1_pair=" << reg13_a1.best_before << "->" << reg13_a1.best_after
         << "; bases11=" << lcounts.bases_11_in_2_8
         << "; marked13=" << marked13_str
         << "; type2=" << t2.c_before << "->" << t2.c_after_bad << "/" << t2.c_after_best
         << "; ord14=" << o14.c_before << "->" << o14.c_after_bad << "/" << o14.c_after_good
         << "; ord14_dec=" << o14.decreasing_count;

    std::cout << "{\"result\": \"" << final_result << "\", "
              << "\"checked\": \"All nontransitive tournaments n<=10; n=11 d in {4,5}; "
              << "n=13 regular a in {0,1} (Table 3); n=13 Type 2 exception (Table 2 row 2); "
              << "exact labelled counts for 11-vertex bases and 13-vertex marked eligible tournaments; "
              << "n=14 Proposition 7.1 prime 4-strong example\", "
              << "\"not_checked\": \"n=11 d=3; full n=12; full n=13 nonregular d in {4,5} (578M bases) "
              << "and remaining 8 of 9 Table 2 exceptions; n=13 regular a in {2,3,4,5} (11.82M bases)\", "
              << "\"control\": \"" << final_control << "\", "
              << "\"numbers\": \"" << nums.str() << "\"}\n";
    return 0;
}
