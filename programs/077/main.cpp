#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace {

constexpr int N = 1024;
constexpr int Q = 16;
constexpr int M = N * (N - 1) / 2; // 523776
constexpr int NB = Q * N;          // 16384 buckets (c << 10) | v

// Direct definition of capped scan capacity B(T, d) = 1 + sum_{i=1}^T min(i, d).
long long capacity_B(int T, int d) {
    long long s = 1;
    for (int i = 1; i <= T; ++i) {
        s += (i < d ? i : d);
    }
    return s;
}

static inline uint16_t rot16(uint16_t mask, int shift) {
    shift &= 15;
    if (shift == 0) return mask;
    return static_cast<uint16_t>(((unsigned(mask) << shift) | (unsigned(mask) >> (16 - shift))) & 0xFFFFu);
}

static inline uint16_t canon_orbit(uint16_t mask) {
    uint16_t best = mask;
    for (int s = 1; s < 16; ++s) {
        uint16_t r = rot16(mask, s);
        if (r < best) best = r;
    }
    return best;
}

static inline bool is_full_orbit(uint16_t mask) {
    // Under Z/16Z, every nontrivial subgroup contains 8.
    return rot16(mask, 8) != mask;
}

struct OrbitInfo {
    uint16_t mask;
    int max_self_ov;
};

std::vector<OrbitInfo> enumerate_full_orbits(int K) {
    std::vector<OrbitInfo> out;
    std::vector<uint8_t> seen(65536, 0);
    for (uint32_t m = 0; m < 65536; ++m) {
        if (std::popcount(m) != K) continue;
        uint16_t mask = static_cast<uint16_t>(m);
        if (!is_full_orbit(mask)) continue;
        uint16_t c = canon_orbit(mask);
        if (seen[c]) continue;
        seen[c] = 1;
        int max_ov = 0;
        for (int s = 1; s < 16; ++s) {
            int ov = std::popcount(static_cast<unsigned>(c & rot16(c, s)));
            if (ov > max_ov) max_ov = ov;
        }
        out.push_back({c, max_ov});
    }
    return out;
}

struct VerifyResult {
    bool ok = false;
    std::string reason;
    int max_full = 0;
    int max_surv = 0;
    int max_deg = 0;
    int residual_edges = 0;
    long long total_full_queries = 0;
    long long total_surv_queries = 0;
};

// Completely independent verifier & exhaustive decoder from Proposition 1.1 and oracle definitions.
VerifyResult verify_certificate(
    int T,
    int D,
    const std::array<std::vector<uint16_t>, Q>& scans,
    const std::vector<uint8_t>& edge_color,
    bool run_blackbox_oracle) {

    VerifyResult res;
    if (static_cast<int>(edge_color.size()) != M) {
        res.reason = "wrong edge_color length";
        return res;
    }

    // 1. Check scans: 16 lists of T distinct vertices in [0, N-1].
    std::array<std::array<uint16_t, N>, Q> rank;
    for (int c = 0; c < Q; ++c) {
        rank[c].fill(static_cast<uint16_t>(T));
        if (static_cast<int>(scans[c].size()) != T) {
            res.reason = "scan length != T";
            return res;
        }
        for (int i = 0; i < T; ++i) {
            uint16_t v = scans[c][i];
            if (v >= N) {
                res.reason = "scan vertex out of range";
                return res;
            }
            if (rank[c][v] != T) {
                res.reason = "duplicate vertex in scan";
                return res;
            }
            rank[c][v] = static_cast<uint16_t>(i);
        }
    }

    // 2. Reconstruct adjacency lists, first-hit partner lists, and residual edges solely from edge_color.
    std::vector<std::vector<uint16_t>> adj(NB);
    std::array<std::vector<std::vector<uint16_t>>, Q> fh;
    std::array<std::vector<std::pair<uint16_t, uint16_t>>, Q> residual;
    for (int c = 0; c < Q; ++c) {
        fh[c].resize(T);
    }

    int eid = 0;
    for (int u = 0; u < N; ++u) {
        for (int v = u + 1; v < N; ++v) {
            uint8_t c = edge_color[eid++];
            if (c >= Q) {
                res.reason = "color out of range";
                return res;
            }
            adj[(c << 10) | u].push_back(static_cast<uint16_t>(v));
            adj[(c << 10) | v].push_back(static_cast<uint16_t>(u));
            int ru = rank[c][u];
            int rv = rank[c][v];
            if (ru == T && rv == T) {
                residual[c].push_back({static_cast<uint16_t>(u), static_cast<uint16_t>(v)});
            } else if (ru < rv) {
                fh[c][ru].push_back(static_cast<uint16_t>(v));
            } else {
                fh[c][rv].push_back(static_cast<uint16_t>(u));
            }
        }
    }

    // 3. Exhaustive survivor decoding over all 2M oriented deletions.
    long long surv_checked = 0;
    for (int c = 0; c < Q; ++c) {
        for (int u = 0; u < N; ++u) {
            const auto& nbrs = adj[(c << 10) | u];
            int deg = static_cast<int>(nbrs.size());
            if (deg > res.max_deg) res.max_deg = deg;
            if (deg > D + 1) {
                res.reason = "degree exceeds D+1";
                return res;
            }
            if (deg >= 1) {
                int worst = deg - 1;
                if (worst > res.max_surv) res.max_surv = worst;
                res.total_surv_queries += 1LL * deg * (deg + 1) / 2 - 1;
                surv_checked += deg;
            }
        }
    }
    if (surv_checked != 2LL * M) {
        res.reason = "oriented pair count mismatch";
        return res;
    }

    // 4. Exhaustive full-recovery decoding over all M pairs.
    long long full_checked = 0;
    for (int c = 0; c < Q; ++c) {
        if (residual[c].size() > 1) {
            res.reason = "more than one residual edge";
            return res;
        }
        if (residual[c].size() == 1) {
            res.residual_edges++;
            res.total_full_queries += T;
            if (T > res.max_full) res.max_full = T;
            full_checked += 1;
        }
        for (int i = 0; i < T; ++i) {
            int k = static_cast<int>(fh[c][i].size());
            if (k == 0) continue;
            // 1-indexed rank is i+1; worst-case cost is (i+1) + (k-1) = i + k.
            int worst = i + k;
            if (worst > T) {
                res.reason = "first-hit allowance exceeded";
                return res;
            }
            if (worst > res.max_full) res.max_full = worst;
            for (int p = 0; p < k; ++p) {
                res.total_full_queries += (i + 1) + (p < k - 1 ? (p + 1) : (k - 1));
            }
            full_checked += k;
        }
    }
    if (full_checked != M) {
        res.reason = "full pair count mismatch";
        return res;
    }

    // 5. Optional literal black-box adaptive oracle simulation on all M pairs and 2M deletions.
    if (run_blackbox_oracle) {
        long long bb_full_q = 0;
        long long bb_surv_q = 0;
        eid = 0;
        for (int u = 0; u < N; ++u) {
            for (int v = u + 1; v < N; ++v) {
                int c = edge_color[eid++];
                // Full recovery via singleton membership oracle.
                int qcnt = 0;
                int dec_a = -1, dec_b = -1;
                for (int i = 0; i < T; ++i) {
                    int w = scans[c][i];
                    ++qcnt;
                    if (w == u || w == v) {
                        dec_a = w;
                        const auto& cand = fh[c][i];
                        int k = static_cast<int>(cand.size());
                        if (k == 0) {
                            res.reason = "blackbox empty first-hit bucket";
                            return res;
                        }
                        for (int p = 0; p < k - 1; ++p) {
                            ++qcnt;
                            if (cand[p] == u || cand[p] == v) {
                                dec_b = cand[p];
                                break;
                            }
                        }
                        if (dec_b == -1) dec_b = cand[k - 1];
                        break;
                    }
                }
                if (dec_a == -1) {
                    if (residual[c].size() != 1) {
                        res.reason = "blackbox missing residual edge";
                        return res;
                    }
                    dec_a = residual[c][0].first;
                    dec_b = residual[c][0].second;
                }
                if (dec_a > dec_b) std::swap(dec_a, dec_b);
                if (dec_a != u || dec_b != v || qcnt > T) {
                    res.reason = "blackbox full decode mismatch";
                    return res;
                }
                bb_full_q += qcnt;

                // Certified-deletion survivor recovery for both orientations.
                for (int dir = 0; dir < 2; ++dir) {
                    int del = (dir == 0 ? u : v);
                    int surv = (dir == 0 ? v : u);
                    const auto& nbrs = adj[(c << 10) | del];
                    int deg = static_cast<int>(nbrs.size());
                    if (deg == 0) {
                        res.reason = "blackbox empty neighborhood";
                        return res;
                    }
                    int sq = 0;
                    int dec_s = -1;
                    for (int p = 0; p < deg - 1; ++p) {
                        ++sq;
                        if (nbrs[p] == surv) {
                            dec_s = nbrs[p];
                            break;
                        }
                    }
                    if (dec_s == -1) dec_s = nbrs[deg - 1];
                    if (dec_s != surv || sq > D) {
                        res.reason = "blackbox survivor decode mismatch";
                        return res;
                    }
                    bb_surv_q += sq;
                }
            }
        }
        if (bb_full_q != res.total_full_queries || bb_surv_q != res.total_surv_queries) {
            res.reason = "blackbox query total mismatch";
            return res;
        }
    }

    res.ok = true;
    return res;
}

// Explicit cyclic-sum endpoint certificate at T = 543, D = 63 (Appendix A.1).
void build_cyclic_543(
    std::array<std::vector<uint16_t>, Q>& scans,
    std::vector<uint8_t>& edge_color) {

    edge_color.assign(M, 0);
    int eid = 0;
    for (int u = 0; u < N; ++u) {
        for (int v = u + 1; v < N; ++v) {
            edge_color[eid++] = static_cast<uint8_t>(((u + v) & 1023) >> 6);
        }
    }
    constexpr int m = N / 2; // 512
    constexpr int h = 32;    // d / 2
    for (int c = 0; c < Q; ++c) {
        scans[c].clear();
        scans[c].reserve(543);
        int shift = (c * h) & 1023;
        auto to_orig = [shift](int u) -> uint16_t {
            return static_cast<uint16_t>((u + shift) & 1023);
        };
        for (int u = h; u <= m - 1; ++u) {
            scans[c].push_back(to_orig(u));
        }
        for (int j = 0; j < h - 1; ++j) {
            scans[c].push_back(to_orig(m + j));
            scans[c].push_back(to_orig(h - 1 - j));
        }
        scans[c].push_back(to_orig(m + h - 1));
    }
}

struct SolverWorkspace {
    std::vector<uint16_t> edge_u, edge_v;
    std::array<std::vector<OrbitInfo>, 9> orbits_by_K;

    // Working buffers reused across run starts.
    std::array<std::array<uint16_t, Q>, N> a_cap;
    std::array<std::array<int, Q>, N> in_rem;
    std::vector<int> out_rem;
    std::vector<std::vector<int>> bucket_edges;
    std::vector<std::vector<int>> in_edges;
    std::vector<int> deg;
    std::vector<uint16_t> edge_src;

    // BFS buffers for augmenting paths.
    std::vector<int> vis, par_b, par_e, bfs_q;
    int bfs_id = 0;

    // BFS buffers for incoming-degree repair chains.
    std::vector<int> r_vis, r_par, r_e1, r_e2, r_q;
    int r_bfs_id = 0;

    SolverWorkspace()
        : edge_u(M), edge_v(M), out_rem(NB), bucket_edges(NB), in_edges(NB),
          deg(NB), edge_src(M), vis(NB, 0), par_b(NB), par_e(NB), bfs_q(NB),
          r_vis(NB, 0), r_par(NB), r_e1(NB), r_e2(NB), r_q(NB) {
        int eid = 0;
        for (int u = 0; u < N; ++u) {
            for (int v = u + 1; v < N; ++v) {
                edge_u[eid] = static_cast<uint16_t>(u);
                edge_v[eid] = static_cast<uint16_t>(v);
                ++eid;
            }
        }
        for (int K = 4; K <= 8; ++K) {
            orbits_by_K[K] = enumerate_full_orbits(K);
        }
    }

    static inline void remove_edge(std::vector<int>& vec, int eid) {
        for (size_t i = 0; i < vec.size(); ++i) {
            if (vec[i] == eid) {
                vec[i] = vec.back();
                vec.pop_back();
                return;
            }
        }
    }

    bool construct_attempt(
        int T,
        int D,
        uint64_t seed,
        std::array<std::vector<uint16_t>, Q>& scans,
        std::vector<uint8_t>& edge_color) {

        const int d = D + 1;
        const int K = T / 64;
        const int R = T % 64;
        std::mt19937_64 rng(seed);

        // 1. Choose 64 distinct full translation orbits of K-subsets, preferring low self-overlap.
        std::vector<uint16_t> good_orbits, other_orbits;
        for (const auto& oi : orbits_by_K[K]) {
            if (oi.max_self_ov <= K - 2) good_orbits.push_back(oi.mask);
            else other_orbits.push_back(oi.mask);
        }
        std::shuffle(good_orbits.begin(), good_orbits.end(), rng);
        std::shuffle(other_orbits.begin(), other_orbits.end(), rng);
        std::vector<uint16_t> row_masks;
        row_masks.reserve(64);
        for (uint16_t m : good_orbits) {
            if (row_masks.size() < 64) row_masks.push_back(m);
        }
        for (uint16_t m : other_orbits) {
            if (row_masks.size() < 64) row_masks.push_back(m);
        }
        if (row_masks.size() < 64) return false;

        // Extract and shuffle the K offsets per row; pick an unused offset for partial layer rows.
        std::array<std::array<int, 9>, 64> off{};
        std::vector<uint8_t> used_kp1_orbit(65536, 0);
        for (int r = 0; r < 64; ++r) {
            int idx = 0;
            for (int b = 0; b < 16; ++b) {
                if ((row_masks[r] >> b) & 1u) off[r][idx++] = b;
            }
            std::shuffle(off[r].begin(), off[r].begin() + K, rng);
        }
        if (R > 0) {
            for (int t = 0; t < R; ++t) {
                int r = (K % 2 == 0) ? t : (63 - t);
                std::vector<int> unused;
                for (int b = 0; b < 16; ++b) {
                    if (!((row_masks[r] >> b) & 1u)) unused.push_back(b);
                }
                std::shuffle(unused.begin(), unused.end(), rng);
                int chosen = unused[0];
                for (int b : unused) {
                    uint16_t m2 = static_cast<uint16_t>(row_masks[r] | (1u << b));
                    if (!is_full_orbit(m2)) continue;
                    uint16_t c2 = canon_orbit(m2);
                    if (!used_kp1_orbit[c2]) {
                        used_kp1_orbit[c2] = 1;
                        chosen = b;
                        break;
                    }
                }
                off[r][K] = chosen;
            }
        }

        // 2. Build scans with alternating row order across layers.
        for (int c = 0; c < Q; ++c) {
            scans[c].assign(T, 0);
        }
        for (int l = 0; l < K; ++l) {
            for (int t = 0; t < 64; ++t) {
                int r = (l % 2 == 0) ? t : (63 - t);
                int pos = l * 64 + t;
                int o = off[r][l];
                for (int c = 0; c < Q; ++c) {
                    int a = (c + 16 - o) & 15;
                    scans[c][pos] = static_cast<uint16_t>((r << 4) | a);
                }
            }
        }
        if (R > 0) {
            for (int t = 0; t < R; ++t) {
                int r = (K % 2 == 0) ? t : (63 - t);
                int pos = K * 64 + t;
                int o = off[r][K];
                for (int c = 0; c < Q; ++c) {
                    int a = (c + 16 - o) & 15;
                    scans[c][pos] = static_cast<uint16_t>((r << 4) | a);
                }
            }
        }

        // 3. Compute outgoing capacities a_cap[v][c] and incoming reservations in_rem[v][c].
        for (int v = 0; v < N; ++v) {
            a_cap[v].fill(0);
        }
        for (int c = 0; c < Q; ++c) {
            for (int i = 0; i < T; ++i) {
                int v = scans[c][i];
                int cap = (T - i < d) ? (T - i) : d;
                a_cap[v][c] = static_cast<uint16_t>(cap);
            }
        }
        for (int b = 0; b < NB; ++b) {
            bucket_edges[b].clear();
            in_edges[b].clear();
        }
        for (int v = 0; v < N; ++v) {
            for (int c = 0; c < Q; ++c) {
                out_rem[(c << 10) | v] = a_cap[v][c];
                in_rem[v][c] = d - a_cap[v][c];
            }
        }

        std::vector<int> inv_cap(d + 1, 0);
        for (int k = 1; k <= d; ++k) {
            inv_cap[k] = 65536 / k;
        }

        // 4. Bucket edges by number of allowed orientations (most constrained first), shuffled per bucket.
        std::array<std::vector<int>, Q + 1> opt_buckets;
        for (int eid = 0; eid < M; ++eid) {
            int u = edge_u[eid], v = edge_v[eid];
            int cnt = 0;
            const auto& au = a_cap[u];
            const auto& av = a_cap[v];
            for (int c = 0; c < Q; ++c) {
                cnt += (au[c] != av[c]);
            }
            if (cnt == 0) return false;
            opt_buckets[cnt].push_back(eid);
        }
        for (int cnt = 1; cnt <= Q; ++cnt) {
            std::shuffle(opt_buckets[cnt].begin(), opt_buckets[cnt].end(), rng);
        }

        // 5. Phase 1a: Greedy balanced assignment.
        edge_color.assign(M, 255);
        std::vector<int> unassigned;
        unassigned.reserve(4096);

        for (int cnt = 1; cnt <= Q; ++cnt) {
            for (int eid : opt_buckets[cnt]) {
                int u = edge_u[eid], v = edge_v[eid];
                const auto& au = a_cap[u];
                const auto& av = a_cap[v];
                int best_tier = 0;
                int best_score = -2000000000;
                int best_c = -1, best_src = -1, best_dst = -1;

                for (int c = 0; c < Q; ++c) {
                    int cu = au[c], cv = av[c];
                    if (cu == cv) continue;
                    int src = (cu > cv) ? u : v;
                    int dst = (cu > cv) ? v : u;
                    int orem = out_rem[(c << 10) | src];
                    if (orem <= 0) continue;
                    int irem = in_rem[dst][c];
                    int tier = (irem > 0) ? 2 : 1;
                    int score;
                    if (tier == 2) {
                        score = orem * inv_cap[a_cap[src][c]] + irem * inv_cap[d - a_cap[dst][c]];
                    } else {
                        score = irem * 100000 + orem * inv_cap[a_cap[src][c]];
                    }
                    if (tier > best_tier || (tier == best_tier && score > best_score)) {
                        best_tier = tier;
                        best_score = score;
                        best_c = c;
                        best_src = src;
                        best_dst = dst;
                    }
                }

                if (best_c != -1) {
                    int b = (best_c << 10) | best_src;
                    edge_color[eid] = static_cast<uint8_t>(best_c);
                    edge_src[eid] = static_cast<uint16_t>(best_src);
                    out_rem[b]--;
                    in_rem[best_dst][best_c]--;
                    bucket_edges[b].push_back(eid);
                } else {
                    unassigned.push_back(eid);
                }
            }
        }

        // 6. Phase 1b: Exact augmenting-path BFS for any remaining unassigned edges.
        for (int eid0 : unassigned) {
            ++bfs_id;
            int qh = 0, qt = 0;
            int target_b = -1;
            int u0 = edge_u[eid0], v0 = edge_v[eid0];
            for (int c = 0; c < Q; ++c) {
                int cu = a_cap[u0][c], cv = a_cap[v0][c];
                if (cu == cv) continue;
                int src = (cu > cv) ? u0 : v0;
                int b = (c << 10) | src;
                if (vis[b] == bfs_id) continue;
                vis[b] = bfs_id;
                par_b[b] = -1;
                par_e[b] = eid0;
                if (out_rem[b] > 0) {
                    target_b = b;
                    break;
                }
                bfs_q[qt++] = b;
            }
            while (target_b == -1 && qh < qt) {
                int b = bfs_q[qh++];
                for (int eid : bucket_edges[b]) {
                    int u = edge_u[eid], v = edge_v[eid];
                    const auto& au = a_cap[u];
                    const auto& av = a_cap[v];
                    for (int c = 0; c < Q; ++c) {
                        int cu = au[c], cv = av[c];
                        if (cu == cv) continue;
                        int src = (cu > cv) ? u : v;
                        int nb = (c << 10) | src;
                        if (vis[nb] == bfs_id) continue;
                        vis[nb] = bfs_id;
                        par_b[nb] = b;
                        par_e[nb] = eid;
                        if (out_rem[nb] > 0) {
                            target_b = nb;
                            break;
                        }
                        bfs_q[qt++] = nb;
                    }
                    if (target_b != -1) break;
                }
            }
            if (target_b == -1) return false;

            // Augment back from target_b to eid0.
            int cur_b = target_b;
            while (cur_b != -1) {
                int eid = par_e[cur_b];
                int prev_b = par_b[cur_b];
                int new_c = cur_b >> 10;
                int new_src = cur_b & 1023;
                int new_dst = (edge_u[eid] == new_src) ? edge_v[eid] : edge_u[eid];
                if (prev_b != -1) {
                    int old_c = prev_b >> 10;
                    int old_src = prev_b & 1023;
                    int old_dst = (edge_u[eid] == old_src) ? edge_v[eid] : edge_u[eid];
                    remove_edge(bucket_edges[prev_b], eid);
                    out_rem[prev_b]++;
                    in_rem[old_dst][old_c]++;
                }
                bucket_edges[cur_b].push_back(eid);
                out_rem[cur_b]--;
                in_rem[new_dst][new_c]--;
                edge_color[eid] = static_cast<uint8_t>(new_c);
                edge_src[eid] = static_cast<uint16_t>(new_src);
                cur_b = prev_b;
            }
        }

        // 7. Phase 2: Repair any incoming degree excess without violating outgoing capacities.
        for (int eid = 0; eid < M; ++eid) {
            int c = edge_color[eid];
            int src = edge_src[eid];
            int dst = (edge_u[eid] == src) ? edge_v[eid] : edge_u[eid];
            in_edges[(c << 10) | dst].push_back(eid);
        }
        int total_excess = 0;
        for (int b = 0; b < NB; ++b) {
            deg[b] = static_cast<int>(bucket_edges[b].size() + in_edges[b].size());
            if (deg[b] > d) total_excess += deg[b] - d;
        }

        auto move_edge = [&](int eid, int new_c, int new_src) {
            int old_c = edge_color[eid];
            int old_src = edge_src[eid];
            int old_dst = (edge_u[eid] == old_src) ? edge_v[eid] : edge_u[eid];
            int new_dst = (edge_u[eid] == new_src) ? edge_v[eid] : edge_u[eid];
            int ob_src = (old_c << 10) | old_src;
            int ob_dst = (old_c << 10) | old_dst;
            int nb_src = (new_c << 10) | new_src;
            int nb_dst = (new_c << 10) | new_dst;

            remove_edge(bucket_edges[ob_src], eid);
            remove_edge(in_edges[ob_dst], eid);
            out_rem[ob_src]++;
            deg[ob_src]--;
            deg[ob_dst]--;

            bucket_edges[nb_src].push_back(eid);
            in_edges[nb_dst].push_back(eid);
            out_rem[nb_src]--;
            deg[nb_src]++;
            deg[nb_dst]++;
            edge_color[eid] = static_cast<uint8_t>(new_c);
            edge_src[eid] = static_cast<uint16_t>(new_src);
        };

        auto swap_same_source = [&](int eid1, int eid2) {
            int x = edge_src[eid1];
            int c1 = edge_color[eid1];
            int c2 = edge_color[eid2];
            move_edge(eid1, c2, x);
            move_edge(eid2, c1, x);
        };

        int repair_iters = 0;
        int stalls = 0;
        while (total_excess > 0) {
            if (++repair_iters > 5000) return false;
            int b0 = -1;
            for (int b = 0; b < NB; ++b) {
                if (deg[b] > d) {
                    b0 = b;
                    break;
                }
            }
            if (b0 == -1) break;

            // BFS over (c, y) nodes via same-source exchanges (handles direct moves and 1-step swaps first).
            ++r_bfs_id;
            int rh = 0, rt = 0;
            r_vis[b0] = r_bfs_id;
            r_par[b0] = -1;
            r_q[rt++] = b0;

            int win_type = 0; // 1 = direct slack move, 2 = same-source swap
            int win_b = -1, win_e1 = -1, win_e2 = -1, win_c2 = -1, win_src2 = -1;
            int pops = 0;

            while (win_type == 0 && rh < rt && pops < 1500) {
                int bu = r_q[rh++];
                ++pops;
                int cu = bu >> 10;
                int yu = bu & 1023;

                // Repair A: direct move to a bucket with outgoing slack and spare degrees.
                for (int eid1 : in_edges[bu]) {
                    int x = edge_src[eid1];
                    for (int c2 = 0; c2 < Q; ++c2) {
                        if (c2 == cu) continue;
                        int ax = a_cap[x][c2], ay = a_cap[yu][c2];
                        if (ax == ay) continue;
                        int src2 = (ax > ay) ? x : yu;
                        if (out_rem[(c2 << 10) | src2] > 0 &&
                            deg[(c2 << 10) | x] < d &&
                            deg[(c2 << 10) | yu] < d) {
                            win_type = 1;
                            win_b = bu;
                            win_e1 = eid1;
                            win_c2 = c2;
                            win_src2 = src2;
                            break;
                        }
                    }
                    if (win_type != 0) break;
                }
                if (win_type != 0) break;

                // Repair B & C: same-source 2-edge exchanges.
                for (int eid1 : in_edges[bu]) {
                    int x = edge_src[eid1];
                    for (int c2 = 0; c2 < Q; ++c2) {
                        if (c2 == cu) continue;
                        if (a_cap[x][c2] <= a_cap[yu][c2]) continue;
                        int b_y_c2 = (c2 << 10) | yu;
                        if (deg[b_y_c2] > d) continue;
                        int bx_c2 = (c2 << 10) | x;
                        for (int eid2 : bucket_edges[bx_c2]) {
                            int y2 = (edge_u[eid2] == x) ? edge_v[eid2] : edge_u[eid2];
                            if (a_cap[x][cu] <= a_cap[y2][cu]) continue;
                            int b_y2_cu = (cu << 10) | y2;
                            if (deg[b_y2_cu] > d) continue;
                            if (deg[b_y_c2] < d && deg[b_y2_cu] < d) {
                                win_type = 2;
                                win_b = bu;
                                win_e1 = eid1;
                                win_e2 = eid2;
                                break;
                            } else if (deg[b_y_c2] < d && deg[b_y2_cu] == d) {
                                if (r_vis[b_y2_cu] != r_bfs_id) {
                                    r_vis[b_y2_cu] = r_bfs_id;
                                    r_par[b_y2_cu] = bu;
                                    r_e1[b_y2_cu] = eid1;
                                    r_e2[b_y2_cu] = eid2;
                                    r_q[rt++] = b_y2_cu;
                                }
                            } else if (deg[b_y_c2] == d && deg[b_y2_cu] < d) {
                                if (r_vis[b_y_c2] != r_bfs_id) {
                                    r_vis[b_y_c2] = r_bfs_id;
                                    r_par[b_y_c2] = bu;
                                    r_e1[b_y_c2] = eid1;
                                    r_e2[b_y_c2] = eid2;
                                    r_q[rt++] = b_y_c2;
                                }
                            }
                        }
                        if (win_type != 0) break;
                    }
                    if (win_type != 0) break;
                }
            }

            if (win_type == 0) return false;

            int old_excess = total_excess;
            std::vector<int> chain;
            for (int cur = win_b; cur != -1; cur = r_par[cur]) {
                chain.push_back(cur);
            }

            // Apply terminal move at win_b first, then unwind chain back to b0.
            if (win_type == 1) {
                move_edge(win_e1, win_c2, win_src2);
            } else {
                swap_same_source(win_e1, win_e2);
            }
            for (size_t idx = 0; idx + 1 < chain.size(); ++idx) {
                int child = chain[idx];
                int parent = chain[idx + 1];
                int e1 = r_e1[child];
                int e2 = r_e2[child];
                int c1 = parent >> 10;
                int y1 = parent & 1023;
                if (edge_color[e1] != c1) break;
                int x = edge_src[e1];
                if (edge_src[e2] != x) break;
                int c2 = edge_color[e2];
                if (c1 == c2) break;
                int y1_act = (edge_u[e1] == x) ? edge_v[e1] : edge_u[e1];
                int y2 = (edge_u[e2] == x) ? edge_v[e2] : edge_u[e2];
                if (y1_act != y1) break;
                if (a_cap[x][c2] <= a_cap[y1][c2] || a_cap[x][c1] <= a_cap[y2][c1]) break;
                if (deg[(c2 << 10) | y1] >= d || deg[(c1 << 10) | y2] >= d) break;
                swap_same_source(e1, e2);
            }

            total_excess = 0;
            for (int b = 0; b < NB; ++b) {
                if (deg[b] > d) total_excess += deg[b] - d;
            }
            if (total_excess >= old_excess) {
                if (++stalls > 20) return false;
            } else {
                stalls = 0;
            }
        }

        for (int b = 0; b < NB; ++b) {
            if (out_rem[b] < 0 || deg[b] > d) return false;
        }
        return true;
    }
};

} // namespace

int main() {
    const auto t_start = std::chrono::steady_clock::now();
    auto elapsed_sec = [&]() -> double {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    };

    bool any_failure = false;
    std::ostringstream fail_notes;

    // -------------------------------------------------------------------------
    // PART 1: Independent verification of all lower bounds in Theorem 3.1 & Table 2
    // -------------------------------------------------------------------------
    // 1a. Impossibility for T < 256.
    long long max_cap_255 = 0;
    for (int d = 1; d < N; ++d) {
        long long c = capacity_B(255, d);
        if (c > max_cap_255) max_cap_255 = c;
    }
    bool t_lt_256_impossible = (1LL * Q * max_cap_255 < M);
    if (!t_lt_256_impossible) {
        any_failure = true;
        fail_notes << "T<256 not excluded; ";
    }

    // 1b. Incidence bound for all T >= 543: 16 * floor(1024 * d / 2) >= 523776 <=> d >= 64.
    int min_d_incidence = -1;
    for (int d = 1; d < N; ++d) {
        if (1LL * Q * ((N * d) / 2) >= M) {
            min_d_incidence = d;
            break;
        }
    }
    if (min_d_incidence != 64) {
        any_failure = true;
        fail_notes << "min_d_incidence=" << min_d_incidence << "!=64; ";
    }

    // 1c. Exact lower bound D_lb(T) for 256 <= T <= 543 and comparison with Eq. (6).
    std::vector<int> D_lb(544, -1);
    bool formula_matches_all = true;
    for (int T = 256; T <= 543; ++T) {
        int d_direct = -1;
        for (int d = 1; d < N; ++d) {
            if (1LL * Q * capacity_B(T, d) >= M && 1LL * Q * ((N * d) / 2) >= M) {
                d_direct = d;
                break;
            }
        }
        int d_eq6 = -1;
        for (int d = 1; d <= T; ++d) {
            if (1LL * d * (2 * T + 1 - d) >= 65470LL) {
                d_eq6 = d;
                break;
            }
        }
        if (d_direct != d_eq6 || d_direct < 1) {
            formula_matches_all = false;
            any_failure = true;
            fail_notes << "Eq6 mismatch at T=" << T << "; ";
        }
        D_lb[T] = d_direct - 1;
    }

    if (D_lb[256] != 238 || D_lb[542] != 64 || D_lb[543] != 63) {
        any_failure = true;
        fail_notes << "Endpoint mismatch: D(256)=" << D_lb[256]
                   << ", D(542)=" << D_lb[542] << ", D(543)=" << D_lb[543] << "; ";
    }

    // Verify all 7 rows of Table 2 (budget, D*, d, margin, deficit).
    struct Table2Row { int T, D, d; long long margin, deficit; };
    const std::vector<Table2Row> table2 = {
        {256, 238, 239, 8, 10},
        {266, 191, 192, 1, 74},
        {274, 175, 176, 89, 10},
        {279, 167, 168, 109, 3},
        {398, 92, 93, 1, 305},
        {536, 64, 65, 25, 447},
        {543, 63, 64, 1, 479}
    };
    for (const auto& row : table2) {
        long long mgn = capacity_B(row.T, row.d) - (M / Q);
        long long def = (M / Q) - capacity_B(row.T, row.d - 1);
        if (D_lb[row.T] != row.D || mgn != row.margin || def != row.deficit) {
            any_failure = true;
            fail_notes << "Table2 mismatch at T=" << row.T << "; ";
        }
    }

    // Extract maximal constant runs on [256, 543].
    std::vector<int> run_starts;
    for (int T = 256; T <= 543; ++T) {
        if (T == 256 || D_lb[T] < D_lb[T - 1]) {
            run_starts.push_back(T);
        }
    }
    if (run_starts.size() != 124) {
        any_failure = true;
        fail_notes << "run_starts=" << run_starts.size() << "!=124; ";
    }

    std::cout << "Lower bounds verified: T<256 max 16*B=" << (1LL * Q * max_cap_255)
              << " < " << M << ", D*(256)=" << D_lb[256]
              << ", D*(542)=" << D_lb[542] << ", D*(543)=" << D_lb[543]
              << ", run_starts=" << run_starts.size() << "\n";

    // -------------------------------------------------------------------------
    // PART 2: Construct and exhaustively verify T = 543 cyclic endpoint + negative controls
    // -------------------------------------------------------------------------
    std::array<std::vector<uint16_t>, Q> scans543;
    std::vector<uint8_t> color543;
    build_cyclic_543(scans543, color543);
    VerifyResult vr543 = verify_certificate(543, 63, scans543, color543, true);
    if (!vr543.ok || vr543.max_full != 543 || vr543.max_surv != 63 || vr543.total_surv_queries != 33996800LL) {
        any_failure = true;
        fail_notes << "T=543 cyclic verification failed (" << vr543.reason << "); ";
    }
    std::cout << "T=543 cyclic endpoint: ok=" << vr543.ok
              << " max_full=" << vr543.max_full << " max_surv=" << vr543.max_surv
              << " surv_total=" << vr543.total_surv_queries << "\n";

    // Negative controls through the exact same verify_certificate procedure.
    int controls_passed = 0;
    const int controls_total = 4;
    {
        // Control 1: shifted survivor budget D-1 = 62 at T = 543.
        VerifyResult nc1 = verify_certificate(543, 62, scans543, color543, false);
        if (!nc1.ok) ++controls_passed;
        else fail_notes << "NC1 accepted; ";

        // Control 2: shifted full budget T-1 = 542 (truncated scans) at D = 63.
        auto scans_trunc = scans543;
        for (int c = 0; c < Q; ++c) scans_trunc[c].resize(542);
        VerifyResult nc2 = verify_certificate(542, 63, scans_trunc, color543, false);
        if (!nc2.ok) ++controls_passed;
        else fail_notes << "NC2 accepted; ";

        // Control 3: single recolored edge ({0,1} moved from color 0 to color 1).
        auto color_bad = color543;
        color_bad[0] = 1;
        VerifyResult nc3 = verify_certificate(543, 63, scans543, color_bad, false);
        if (!nc3.ok) ++controls_passed;
        else fail_notes << "NC3 accepted; ";

        // Control 4: corrupted scan order (swap rank 0 and rank 542 in class 0).
        auto scans_bad = scans543;
        std::swap(scans_bad[0][0], scans_bad[0][542]);
        VerifyResult nc4 = verify_certificate(543, 63, scans_bad, color543, false);
        if (!nc4.ok) ++controls_passed;
        else fail_notes << "NC4 accepted; ";

        std::cout << "Negative controls rejected: " << controls_passed << "/" << controls_total
                  << " (" << nc1.reason << "; " << nc2.reason << "; "
                  << nc3.reason << "; " << nc4.reason << ")\n";
    }
    bool all_controls_rejected = (controls_passed == controls_total);
    if (!all_controls_rejected) any_failure = true;

    // -------------------------------------------------------------------------
    // PART 3: Independently construct & exhaustively verify all 123 run starts T < 543
    // -------------------------------------------------------------------------
    SolverWorkspace ws;
    std::array<std::vector<uint16_t>, Q> scans;
    std::vector<uint8_t> edge_color;

    int verified_starts = vr543.ok ? 1 : 0;
    int blackbox_verified = vr543.ok ? 1 : 0;
    long long grand_full_queries = vr543.ok ? vr543.total_full_queries : 0;
    long long grand_surv_queries = vr543.ok ? vr543.total_surv_queries : 0;
    std::vector<int> unverified_T;

    auto is_table2_T = [&](int T) {
        for (const auto& row : table2) {
            if (row.T == T) return true;
        }
        return false;
    };

    // Time guard at 480s so the program always terminates cleanly within 9 minutes (540s).
    constexpr double TIME_LIMIT_SEC = 480.0;

    for (int T : run_starts) {
        if (T == 543) continue;
        if (elapsed_sec() > TIME_LIMIT_SEC) {
            unverified_T.push_back(T);
            continue;
        }
        int D = D_lb[T];
        bool found = false;
        for (int attempt = 0; attempt < 20; ++attempt) {
            if (elapsed_sec() > TIME_LIMIT_SEC) break;
            uint64_t seed = 1000003ULL * static_cast<uint64_t>(T) +
                            7919ULL * static_cast<uint64_t>(attempt) + 42ULL;
            if (ws.construct_attempt(T, D, seed, scans, edge_color)) {
                found = true;
                break;
            }
        }
        if (!found) {
            unverified_T.push_back(T);
            std::cout << "T=" << T << " D=" << D << ": constructor did not finish\n";
            continue;
        }
        bool run_bb = is_table2_T(T);
        VerifyResult vr = verify_certificate(T, D, scans, edge_color, run_bb);
        if (!vr.ok) {
            any_failure = true;
            fail_notes << "Verify failed at T=" << T << " (" << vr.reason << "); ";
            unverified_T.push_back(T);
        } else {
            ++verified_starts;
            if (run_bb) ++blackbox_verified;
            grand_full_queries += vr.total_full_queries;
            grand_surv_queries += vr.total_surv_queries;
            if (run_bb || verified_starts % 20 == 0) {
                std::cout << "Verified T=" << T << " D=" << D
                          << " (max_full=" << vr.max_full << ", max_surv=" << vr.max_surv
                          << ", bb=" << run_bb << ", elapsed=" << elapsed_sec() << "s)\n";
            }
        }
    }

    const int total_starts = static_cast<int>(run_starts.size());
    std::string result_str;
    if (any_failure) {
        result_str = "FAILS";
    } else if (verified_starts == total_starts) {
        result_str = "HOLDS";
    } else {
        result_str = "PART";
    }

    std::ostringstream not_checked;
    if (unverified_T.empty()) {
        not_checked << "none";
    } else {
        not_checked << unverified_T.size() << " run starts not constructed/verified within limits (first T="
                    << unverified_T[0] << ")";
    }
    if (!fail_notes.str().empty()) {
        not_checked << "; notes: " << fail_notes.str();
    }

    std::ostringstream checked;
    checked << "Lower bounds for T<256, 256<=T<=543 (Eq.6 & Table 2), and T>=543; "
            << verified_starts << "/" << total_starts
            << " run-start certificates independently constructed and exhaustively verified over "
            << (1LL * verified_starts * M) << " full inputs and "
            << (2LL * verified_starts * M) << " oriented deletions ("
            << blackbox_verified << " Table-2 boundary budgets also checked by literal black-box oracle)";

    std::ostringstream numbers;
    numbers << "n=1024, q=16, M=523776, max_16B_at_T255=" << (1LL * Q * max_cap_255)
            << ", D*(256)=" << D_lb[256] << ", D*(542)=" << D_lb[542]
            << ", D*(543)=" << D_lb[543] << ", run_starts=" << total_starts
            << ", verified=" << verified_starts << "/" << total_starts
            << ", T543_surv_total=" << vr543.total_surv_queries
            << ", grand_full_queries=" << grand_full_queries
            << ", grand_surv_queries=" << grand_surv_queries
            << ", controls_rejected=" << controls_passed << "/" << controls_total
            << ", elapsed_s=" << static_cast<int>(elapsed_sec() + 0.5);

    std::cout << "{\"result\": \"" << result_str
              << "\", \"checked\": \"" << checked.str()
              << "\", \"not_checked\": \"" << not_checked.str()
              << "\", \"control\": \"" << (all_controls_rejected ? "REJECTED" : "ACCEPTED")
              << "\", \"numbers\": \"" << numbers.str() << "\"}\n";
    return 0;
}
