#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

namespace {

constexpr int MAX_N = 9;
constexpr int MAX_E = 14;

uint64_t factorial(int n) {
    uint64_t r = 1;
    for (int i = 2; i <= n; ++i) r *= static_cast<uint64_t>(i);
    return r;
}

uint64_t binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    uint64_t r = 1;
    for (int i = 1; i <= k; ++i) {
        uint64_t num = static_cast<uint64_t>(n - k + i);
        uint64_t den = static_cast<uint64_t>(i);
        uint64_t g1 = std::gcd(num, den);
        num /= g1;
        den /= g1;
        uint64_t g2 = std::gcd(r, den);
        r /= g2;
        den /= g2;
        if (den != 1) std::abort();
        r *= num;
    }
    return r;
}

struct GraphRec {
    std::array<uint16_t, MAX_N> adj{};
    int e = 0;
    uint64_t aut = 1;
};

struct CanonResult {
    uint64_t code = 0;
    uint64_t aut = 1;
};

// Exact canonical form and automorphism group order for an undirected graph on n <= 9 vertices.
// Uses 1-WL color refinement, canonical cell ordering, max-row-bits pruning, and twin collapsing.
CanonResult canonicalize(int n, const std::array<uint16_t, MAX_N>& adj) {
    std::array<int, MAX_N> col{};
    int num_colors = 0;
    {
        std::array<uint64_t, MAX_N> sig{};
        for (int v = 0; v < n; ++v) {
            sig[v] = static_cast<uint64_t>(std::popcount(adj[v]));
        }
        auto assign_colors = [&]() -> int {
            std::array<uint64_t, MAX_N> sorted = sig;
            std::sort(sorted.begin(), sorted.begin() + n);
            int uniq = 0;
            for (int i = 0; i < n; ++i) {
                if (i == 0 || sorted[i] != sorted[i - 1]) sorted[uniq++] = sorted[i];
            }
            for (int v = 0; v < n; ++v) {
                col[v] = static_cast<int>(
                    std::lower_bound(sorted.begin(), sorted.begin() + uniq, sig[v]) - sorted.begin()
                );
            }
            return uniq;
        };
        num_colors = assign_colors();
        for (int iter = 0; iter < n; ++iter) {
            for (int v = 0; v < n; ++v) {
                int nbs[MAX_N];
                int deg = 0;
                uint16_t m = adj[v];
                while (m) {
                    int u = std::countr_zero(m);
                    m &= static_cast<uint16_t>(m - 1);
                    nbs[deg++] = col[u];
                }
                std::sort(nbs, nbs + deg);
                uint64_t s = (static_cast<uint64_t>(col[v]) << 40) | (static_cast<uint64_t>(deg) << 36);
                for (int i = 0; i < deg; ++i) {
                    s |= (static_cast<uint64_t>(nbs[i]) << (4 * i));
                }
                sig[v] = s;
            }
            int next_colors = assign_colors();
            if (next_colors == num_colors) break;
            num_colors = next_colors;
        }
    }

    std::array<uint16_t, MAX_N> cell_mask{};
    std::array<int, MAX_N> cell_size{};
    for (int v = 0; v < n; ++v) {
        cell_mask[col[v]] |= static_cast<uint16_t>(1u << v);
        cell_size[col[v]]++;
    }
    std::array<int, MAX_N> cell_order{};
    for (int c = 0; c < num_colors; ++c) cell_order[c] = c;
    std::sort(cell_order.begin(), cell_order.begin() + num_colors, [&](int a, int b) {
        if (cell_size[a] != cell_size[b]) return cell_size[a] < cell_size[b];
        return a < b;
    });

    std::array<uint16_t, MAX_N> pos_cell{};
    int pos = 0;
    for (int i = 0; i < num_colors; ++i) {
        int c = cell_order[i];
        for (int j = 0; j < cell_size[c]; ++j) {
            pos_cell[pos++] = cell_mask[c];
        }
    }

    std::array<int, MAX_N + 1> bits_after{};
    for (int k = n - 1; k >= 0; --k) {
        bits_after[k] = (k == n - 1) ? 0 : bits_after[k + 1] + (k + 1);
    }

    bool has_best = false;
    uint64_t best_code = 0;
    uint64_t aut_count = 0;
    std::array<int, MAX_N> ord{};

    auto dfs = [&](auto&& self, int k, uint16_t placed, uint64_t prefix, uint64_t mult) -> void {
        if (k == n) {
            if (!has_best || prefix > best_code) {
                has_best = true;
                best_code = prefix;
                aut_count = mult;
            } else if (prefix == best_code) {
                aut_count += mult;
            }
            return;
        }
        uint16_t rem = static_cast<uint16_t>(pos_cell[k] & ~placed);
        int verts[MAX_N];
        uint16_t rbs[MAX_N];
        int cnt = 0;
        uint16_t max_rb = 0;
        uint16_t m = rem;
        while (m) {
            int u = std::countr_zero(m);
            m &= static_cast<uint16_t>(m - 1);
            uint16_t rb = 0;
            uint16_t au = adj[u];
            for (int i = 0; i < k; ++i) {
                rb = static_cast<uint16_t>((rb << 1) | ((au >> ord[i]) & 1u));
            }
            verts[cnt] = u;
            rbs[cnt] = rb;
            if (cnt == 0 || rb > max_rb) max_rb = rb;
            cnt++;
        }

        uint64_t next_prefix = (prefix << k) | static_cast<uint64_t>(max_rb);
        if (has_best && next_prefix < (best_code >> bits_after[k])) {
            return;
        }

        bool visited[MAX_N] = {};
        for (int i = 0; i < cnt; ++i) {
            if (rbs[i] != max_rb || visited[i]) continue;
            int u = verts[i];
            uint16_t au = adj[u];
            uint16_t au_closed = static_cast<uint16_t>(au | (1u << u));
            uint64_t cls_size = 1;
            visited[i] = true;
            for (int j = i + 1; j < cnt; ++j) {
                if (rbs[j] != max_rb || visited[j]) continue;
                int v = verts[j];
                if (adj[v] == au || static_cast<uint16_t>(adj[v] | (1u << v)) == au_closed) {
                    visited[j] = true;
                    cls_size++;
                }
            }
            ord[k] = u;
            self(self, k + 1, static_cast<uint16_t>(placed | (1u << u)), next_prefix, mult * cls_size);
        }
    };

    dfs(dfs, 0, 0, 0, 1);
    return {best_code, aut_count};
}

// Generate all non-isomorphic undirected graphs on k = 1..max_n vertices with <= max_e edges,
// certifying exactness at every (k, e) via the orbit-stabilizer sum.
std::vector<std::vector<GraphRec>> generate_graphs_up_to(int max_n, int max_e) {
    std::vector<std::vector<GraphRec>> graphs(max_n + 1);
    graphs[1].push_back(GraphRec{{}, 0, 1});

    for (int k = 2; k <= max_n; ++k) {
        std::unordered_set<uint64_t> seen;
        const int max_possible_e = std::min(max_e, k * (k - 1) / 2);

        for (const auto& h : graphs[k - 1]) {
            int deg[MAX_N];
            int min_deg = k;
            for (int u = 0; u < k - 1; ++u) {
                deg[u] = std::popcount(h.adj[u]);
                if (deg[u] < min_deg) min_deg = deg[u];
            }

            const int d_limit = std::min(min_deg + 1, k - 1);
            for (int d = 0; d <= d_limit; ++d) {
                const int new_e = h.e + d;
                if (new_e > max_possible_e) break;
                if (k * d > 2 * new_e) continue;

                uint16_t must_mask = 0;
                int opt_verts[MAX_N];
                int opt_cnt = 0;
                for (int u = 0; u < k - 1; ++u) {
                    if (d > 0 && deg[u] == d - 1) {
                        must_mask |= static_cast<uint16_t>(1u << u);
                    } else {
                        opt_verts[opt_cnt++] = u;
                    }
                }
                const int must_cnt = std::popcount(must_mask);
                if (must_cnt > d) continue;
                const int need = d - must_cnt;
                if (need > opt_cnt) continue;

                auto emit = [&](uint16_t nbr_mask) {
                    std::array<uint16_t, MAX_N> adj2 = h.adj;
                    adj2[k - 1] = nbr_mask;
                    uint16_t m = nbr_mask;
                    while (m) {
                        int u = std::countr_zero(m);
                        m &= static_cast<uint16_t>(m - 1);
                        adj2[u] |= static_cast<uint16_t>(1u << (k - 1));
                    }
                    CanonResult cr = canonicalize(k, adj2);
                    if (seen.insert(cr.code).second) {
                        graphs[k].push_back(GraphRec{adj2, new_e, cr.aut});
                    }
                };

                if (need == 0) {
                    emit(must_mask);
                } else {
                    uint32_t sub = (1u << need) - 1u;
                    const uint32_t lim = 1u << opt_cnt;
                    while (sub < lim) {
                        uint16_t chosen = must_mask;
                        uint32_t tmp = sub;
                        while (tmp) {
                            int idx = std::countr_zero(tmp);
                            tmp &= tmp - 1u;
                            chosen |= static_cast<uint16_t>(1u << opt_verts[idx]);
                        }
                        emit(chosen);
                        uint32_t c = sub & (~sub + 1u);
                        uint32_t r = sub + c;
                        sub = (((r ^ sub) >> 2) / c) | r;
                    }
                }
            }
        }

        // Exact orbit-stabilizer certification for every edge count e <= max_possible_e
        const uint64_t fk = factorial(k);
        std::vector<uint64_t> sum_labelled(max_possible_e + 1, 0);
        for (const auto& g : graphs[k]) {
            if (g.aut == 0 || (fk % g.aut) != 0) {
                std::cerr << "INTERNAL ERROR: invalid aut order at k=" << k << "\n";
                std::abort();
            }
            sum_labelled[g.e] += fk / g.aut;
        }
        const int pairs = k * (k - 1) / 2;
        for (int e = 0; e <= max_possible_e; ++e) {
            const uint64_t expected = binom(pairs, e);
            if (sum_labelled[e] != expected) {
                std::cerr << "INTERNAL ERROR: graph enumeration mismatch at k=" << k
                          << " e=" << e << " got=" << sum_labelled[e]
                          << " expected=" << expected << "\n";
                std::abort();
            }
        }
    }
    return graphs;
}

// Independent verifier: returns true iff permutation p packs EVERY digraph obtained by
// orienting each undirected edge of s_free in either direction and taking union with out_fix.
bool verify_cube_packing(
    int n,
    const std::array<uint16_t, MAX_N>& out_fix,
    const std::array<uint16_t, MAX_N>& s_free,
    const std::array<int, MAX_N>& p
) {
    uint16_t seen = 0;
    for (int u = 0; u < n; ++u) {
        if (p[u] < 0 || p[u] >= n) return false;
        if ((seen >> p[u]) & 1u) return false;
        seen |= static_cast<uint16_t>(1u << p[u]);
    }
    for (int u = 0; u < n; ++u) {
        for (int v = 0; v < n; ++v) {
            if (u == v) continue;
            const bool fixed_uv = ((out_fix[u] >> v) & 1u) != 0;
            const bool free_uv = ((s_free[u] >> v) & 1u) != 0;
            if (fixed_uv && free_uv) return false;
            if (fixed_uv) {
                const int pu = p[u], pv = p[v];
                if (((out_fix[pu] | s_free[pu]) >> pv) & 1u) return false;
            }
            if (free_uv && u < v) {
                const int pu = p[u], pv = p[v];
                if (pu == v && pv == u) continue; // reversed single edge never collides
                if (((out_fix[pu] | s_free[pu]) >> pv) & 1u) return false;
                if (((out_fix[pv] | s_free[pv]) >> pu) & 1u) return false;
            }
        }
    }
    return true;
}

bool digraph_packs_by_perm(
    int n,
    const std::array<uint16_t, MAX_N>& out_arcs,
    const std::array<int, MAX_N>& p
) {
    for (int u = 0; u < n; ++u) {
        uint16_t m = out_arcs[u];
        while (m) {
            int v = std::countr_zero(m);
            m &= static_cast<uint16_t>(m - 1);
            if ((out_arcs[p[u]] >> p[v]) & 1u) return false;
        }
    }
    return true;
}

// Completely independent brute-force check over all n! permutations.
// Returns true iff NO permutation packs out_arcs.
bool verify_no_packing_bruteforce(int n, const std::array<uint16_t, MAX_N>& out_arcs) {
    std::array<int, MAX_N> p{};
    for (int i = 0; i < n; ++i) p[i] = i;
    do {
        if (digraph_packs_by_perm(n, out_arcs, p)) return false;
    } while (std::next_permutation(p.begin(), p.begin() + n));
    return true;
}

// Forward-checking MRV backtracking search for a permutation packing the entire cube (out_fix, s_free).
bool find_cube_packing(
    int n,
    const std::array<uint16_t, MAX_N>& out_fix,
    const std::array<uint16_t, MAX_N>& in_fix,
    const std::array<uint16_t, MAX_N>& s_free,
    std::array<int, MAX_N>& out_p
) {
    const uint16_t all_mask = static_cast<uint16_t>((1u << n) - 1u);
    std::array<uint16_t, MAX_N> bad_out{}, bad_in{}, any_edge{};
    std::array<int, MAX_N> deg{};
    for (int c = 0; c < n; ++c) {
        bad_out[c] = static_cast<uint16_t>(out_fix[c] | s_free[c]);
        bad_in[c] = static_cast<uint16_t>(in_fix[c] | s_free[c]);
        any_edge[c] = static_cast<uint16_t>(out_fix[c] | in_fix[c] | s_free[c]);
        deg[c] = std::popcount(out_fix[c]) + std::popcount(in_fix[c]) + 2 * std::popcount(s_free[c]);
    }

    std::array<int, MAX_N> p{};
    std::array<uint16_t, MAX_N> init_forbid{};

    auto dfs = [&](auto&& self, int depth, uint16_t placed, uint16_t used,
                   const std::array<uint16_t, MAX_N>& forbid) -> bool {
        if (depth == n) {
            out_p = p;
            return true;
        }
        int best_u = -1;
        int best_cnt = 100;
        uint16_t best_allowed = 0;
        uint16_t rem = static_cast<uint16_t>(all_mask & ~placed);
        uint16_t m = rem;
        while (m) {
            int u = std::countr_zero(m);
            m &= static_cast<uint16_t>(m - 1);
            uint16_t allowed = static_cast<uint16_t>(all_mask & ~used & ~forbid[u]);
            int cnt = std::popcount(allowed);
            if (cnt == 0) return false;
            if (cnt < best_cnt || (cnt == best_cnt && deg[u] > deg[best_u])) {
                best_cnt = cnt;
                best_u = u;
                best_allowed = allowed;
            }
        }

        const int u = best_u;
        const uint16_t new_placed = static_cast<uint16_t>(placed | (1u << u));
        const uint16_t next_rem = static_cast<uint16_t>(all_mask & ~new_placed);
        const uint16_t m_out = static_cast<uint16_t>(out_fix[u] & next_rem);
        const uint16_t m_in = static_cast<uint16_t>(in_fix[u] & next_rem);
        const uint16_t m_free = static_cast<uint16_t>(s_free[u] & next_rem);

        uint16_t cand = best_allowed;
        while (cand) {
            int c = std::countr_zero(cand);
            cand &= static_cast<uint16_t>(cand - 1);
            p[u] = c;
            const uint16_t new_used = static_cast<uint16_t>(used | (1u << c));
            std::array<uint16_t, MAX_N> nf = forbid;
            bool ok = true;

            uint16_t t = m_out;
            while (t) {
                int v = std::countr_zero(t);
                t &= static_cast<uint16_t>(t - 1);
                nf[v] |= bad_out[c];
                if (static_cast<uint16_t>(all_mask & ~new_used & ~nf[v]) == 0) { ok = false; break; }
            }
            if (!ok) continue;

            t = m_in;
            while (t) {
                int v = std::countr_zero(t);
                t &= static_cast<uint16_t>(t - 1);
                nf[v] |= bad_in[c];
                if (static_cast<uint16_t>(all_mask & ~new_used & ~nf[v]) == 0) { ok = false; break; }
            }
            if (!ok) continue;

            t = m_free;
            while (t) {
                int v = std::countr_zero(t);
                t &= static_cast<uint16_t>(t - 1);
                uint16_t f = any_edge[c];
                if (c == v) f &= static_cast<uint16_t>(~(1u << u));
                nf[v] |= f;
                if (static_cast<uint16_t>(all_mask & ~new_used & ~nf[v]) == 0) { ok = false; break; }
            }
            if (!ok) continue;

            if (self(self, depth + 1, new_placed, new_used, nf)) return true;
        }
        return false;
    };

    return dfs(dfs, 0, 0, 0, init_forbid);
}

struct SoftResult {
    bool found = false;
    bool exhaustive = true;
    int soft_count = 1000000;
    std::array<int, MAX_N> p{};
};

// Search for a hard-conflict-free permutation minimizing soft conflicts to guide conflict-driven branching.
SoftResult find_min_soft_packing(
    int n,
    const std::array<uint16_t, MAX_N>& out_fix,
    const std::array<uint16_t, MAX_N>& in_fix,
    const std::array<uint16_t, MAX_N>& s_free
) {
    const uint16_t all_mask = static_cast<uint16_t>((1u << n) - 1u);
    std::array<uint16_t, MAX_N> dbl_adj{}, any_edge{};
    std::array<int, MAX_N> deg{};
    for (int c = 0; c < n; ++c) {
        dbl_adj[c] = static_cast<uint16_t>(out_fix[c] & in_fix[c]);
        any_edge[c] = static_cast<uint16_t>(out_fix[c] | in_fix[c] | s_free[c]);
        deg[c] = std::popcount(out_fix[c]) + std::popcount(in_fix[c]) + 2 * std::popcount(s_free[c]);
    }

    SoftResult res;
    std::array<int, MAX_N> p{};
    std::array<uint16_t, MAX_N> init_forbid{};
    int nodes = 0;
    int nodes_since_found = 0;
    constexpr int MAX_NODES_NO_SOL = 200000;
    constexpr int MAX_NODES_AFTER_SOL = 300;

    auto dfs = [&](auto&& self, int depth, uint16_t placed, uint16_t used,
                   int cur_soft, const std::array<uint16_t, MAX_N>& forbid) -> void {
        if (res.found) {
            if (res.soft_count <= 1 || nodes_since_found >= MAX_NODES_AFTER_SOL) {
                res.exhaustive = false;
                return;
            }
            nodes_since_found++;
        } else {
            if (nodes >= MAX_NODES_NO_SOL) {
                res.exhaustive = false;
                return;
            }
        }
        nodes++;

        if (depth == n) {
            if (cur_soft < res.soft_count) {
                res.found = true;
                res.soft_count = cur_soft;
                res.p = p;
                nodes_since_found = 0;
            }
            return;
        }

        int best_u = -1;
        int best_cnt = 100;
        uint16_t best_allowed = 0;
        uint16_t rem = static_cast<uint16_t>(all_mask & ~placed);
        uint16_t m = rem;
        while (m) {
            int u = std::countr_zero(m);
            m &= static_cast<uint16_t>(m - 1);
            uint16_t allowed = static_cast<uint16_t>(all_mask & ~used & ~forbid[u]);
            int cnt = std::popcount(allowed);
            if (cnt == 0) return;
            if (cnt < best_cnt || (cnt == best_cnt && deg[u] > deg[best_u])) {
                best_cnt = cnt;
                best_u = u;
                best_allowed = allowed;
            }
        }

        const int u = best_u;
        const uint16_t new_placed = static_cast<uint16_t>(placed | (1u << u));
        const uint16_t next_rem = static_cast<uint16_t>(all_mask & ~new_placed);
        const uint16_t m_out_rem = static_cast<uint16_t>(out_fix[u] & next_rem);
        const uint16_t m_in_rem = static_cast<uint16_t>(in_fix[u] & next_rem);
        const uint16_t m_dbl_rem = static_cast<uint16_t>(dbl_adj[u] & next_rem);
        const uint16_t m_free_rem = static_cast<uint16_t>(s_free[u] & next_rem);

        const uint16_t m_out_pl = static_cast<uint16_t>(out_fix[u] & placed);
        const uint16_t m_in_pl = static_cast<uint16_t>(in_fix[u] & placed);
        const uint16_t m_free_pl = static_cast<uint16_t>(s_free[u] & placed);

        uint16_t cand = best_allowed;
        while (cand) {
            int c = std::countr_zero(cand);
            cand &= static_cast<uint16_t>(cand - 1);

            int add_soft = 0;
            uint16_t t = m_out_pl;
            while (t) {
                int w = std::countr_zero(t);
                t &= static_cast<uint16_t>(t - 1);
                if ((s_free[c] >> p[w]) & 1u) add_soft++;
            }
            t = m_in_pl;
            while (t) {
                int w = std::countr_zero(t);
                t &= static_cast<uint16_t>(t - 1);
                if ((s_free[p[w]] >> c) & 1u) add_soft++;
            }
            t = m_free_pl;
            while (t) {
                int w = std::countr_zero(t);
                t &= static_cast<uint16_t>(t - 1);
                const int pw = p[w];
                if (!(c == w && pw == u)) {
                    if ((any_edge[c] >> pw) & 1u) add_soft++;
                }
            }
            const int next_soft = cur_soft + add_soft;
            if (next_soft >= res.soft_count) continue;

            p[u] = c;
            const uint16_t new_used = static_cast<uint16_t>(used | (1u << c));
            std::array<uint16_t, MAX_N> nf = forbid;
            bool ok = true;

            t = m_out_rem;
            while (t) {
                int v = std::countr_zero(t);
                t &= static_cast<uint16_t>(t - 1);
                nf[v] |= out_fix[c];
                if (static_cast<uint16_t>(all_mask & ~new_used & ~nf[v]) == 0) { ok = false; break; }
            }
            if (!ok) continue;

            t = m_in_rem;
            while (t) {
                int v = std::countr_zero(t);
                t &= static_cast<uint16_t>(t - 1);
                nf[v] |= in_fix[c];
                if (static_cast<uint16_t>(all_mask & ~new_used & ~nf[v]) == 0) { ok = false; break; }
            }
            if (!ok) continue;

            t = m_dbl_rem;
            while (t) {
                int v = std::countr_zero(t);
                t &= static_cast<uint16_t>(t - 1);
                nf[v] |= s_free[c];
                if (static_cast<uint16_t>(all_mask & ~new_used & ~nf[v]) == 0) { ok = false; break; }
            }
            if (!ok) continue;

            t = m_free_rem;
            while (t) {
                int v = std::countr_zero(t);
                t &= static_cast<uint16_t>(t - 1);
                nf[v] |= dbl_adj[c];
                if (c == u) nf[v] |= static_cast<uint16_t>(1u << v);
                if (static_cast<uint16_t>(all_mask & ~new_used & ~nf[v]) == 0) { ok = false; break; }
            }
            if (!ok) continue;

            self(self, depth + 1, new_placed, new_used, next_soft, nf);
            if (res.found && (res.soft_count <= 1 || nodes_since_found >= MAX_NODES_AFTER_SOL)) {
                return;
            }
        }
    };

    dfs(dfs, 0, 0, 0, 0, init_forbid);
    return res;
}

struct CubeStats {
    uint64_t graphs_total = 0;
    uint64_t graphs_undir_pass = 0;
    uint64_t cube_calls = 0;
    uint64_t splits = 0;
    uint64_t cache_hits = 0;
};

// Exact recursive cube-splitting solver for all orientations of s_free unioned with out_fix.
bool solve_cube(
    int n,
    std::array<uint16_t, MAX_N> out_fix,
    std::array<uint16_t, MAX_N> in_fix,
    std::array<uint16_t, MAX_N> s_free,
    const std::array<int, MAX_N>* hint_p,
    std::array<int, MAX_N>& witness_p,
    bool& got_whole_witness,
    std::array<uint16_t, MAX_N>& counterexample_out,
    CubeStats& stats
) {
    stats.cube_calls++;
    if (hint_p && verify_cube_packing(n, out_fix, s_free, *hint_p)) {
        witness_p = *hint_p;
        got_whole_witness = true;
        return true;
    }
    std::array<int, MAX_N> p{};
    if (find_cube_packing(n, out_fix, in_fix, s_free, p)) {
        if (!verify_cube_packing(n, out_fix, s_free, p)) {
            std::cerr << "INTERNAL ERROR: find_cube_packing produced invalid witness\n";
            std::abort();
        }
        witness_p = p;
        got_whole_witness = true;
        return true;
    }

    bool has_free = false;
    for (int u = 0; u < n; ++u) {
        if (s_free[u]) { has_free = true; break; }
    }
    if (!has_free) {
        counterexample_out = out_fix;
        return false;
    }

    SoftResult sr = find_min_soft_packing(n, out_fix, in_fix, s_free);
    if (!sr.found && sr.exhaustive) {
        std::array<uint16_t, MAX_N> concrete = out_fix;
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if ((s_free[u] >> v) & 1u) {
                    concrete[u] |= static_cast<uint16_t>(1u << v);
                }
            }
        }
        counterexample_out = concrete;
        return false;
    }

    std::array<std::array<int, MAX_N>, MAX_N> score{};
    if (sr.found) {
        const auto& sp = sr.p;
        for (int u = 0; u < n; ++u) {
            for (int v = 0; v < n; ++v) {
                if (u == v) continue;
                if ((out_fix[u] >> v) & 1u) {
                    const int a = sp[u], b = sp[v];
                    if ((s_free[a] >> b) & 1u) {
                        score[std::min(a, b)][std::max(a, b)] += 100;
                    }
                }
                if (u < v && ((s_free[u] >> v) & 1u)) {
                    const int a = sp[u], b = sp[v];
                    if (a == v && b == u) continue;
                    if (((out_fix[a] | in_fix[a]) >> b) & 1u) {
                        score[u][v] += 100;
                    } else if ((s_free[a] >> b) & 1u) {
                        score[u][v] += 10;
                        score[std::min(a, b)][std::max(a, b)] += 10;
                    }
                }
            }
        }
    }

    int bu = -1, bv = -1;
    int best_score = -1;
    for (int u = 0; u < n; ++u) {
        const int du = std::popcount(out_fix[u]) + std::popcount(in_fix[u]) + 2 * std::popcount(s_free[u]);
        for (int v = u + 1; v < n; ++v) {
            if (!((s_free[u] >> v) & 1u)) continue;
            const int dv = std::popcount(out_fix[v]) + std::popcount(in_fix[v]) + 2 * std::popcount(s_free[v]);
            const int sc = score[u][v] * 100 + du + dv;
            if (sc > best_score) {
                best_score = sc;
                bu = u;
                bv = v;
            }
        }
    }

    stats.splits++;
    got_whole_witness = false;
    const std::array<int, MAX_N>* child_hint = sr.found ? &sr.p : nullptr;
    s_free[bu] &= static_cast<uint16_t>(~(1u << bv));
    s_free[bv] &= static_cast<uint16_t>(~(1u << bu));

    {
        auto out1 = out_fix, in1 = in_fix;
        out1[bu] |= static_cast<uint16_t>(1u << bv);
        in1[bv] |= static_cast<uint16_t>(1u << bu);
        std::array<int, MAX_N> w1{};
        bool gw1 = false;
        if (!solve_cube(n, out1, in1, s_free, child_hint, w1, gw1, counterexample_out, stats)) {
            return false;
        }
    }
    {
        auto out2 = out_fix, in2 = in_fix;
        out2[bv] |= static_cast<uint16_t>(1u << bu);
        in2[bu] |= static_cast<uint16_t>(1u << bv);
        std::array<int, MAX_N> w2{};
        bool gw2 = false;
        if (!solve_cube(n, out2, in2, s_free, child_hint, w2, gw2, counterexample_out, stats)) {
            return false;
        }
    }
    return true;
}

struct CheckResult {
    bool all_pack = true;
    uint64_t weighted_digraphs = 0;
    uint64_t expected_digraphs = 0;
    CubeStats stats{};
    std::array<uint16_t, MAX_N> counterexample{};
    bool counterexample_bruteforce_verified = false;
};

// Exhaustively check whether every loopless digraph of order n with m arcs packs with itself.
CheckResult check_all_digraphs_pack(int n, int m, const std::vector<GraphRec>& graphs_n) {
    CheckResult res;
    res.expected_digraphs = binom(n * (n - 1), m);
    const uint64_t fn = factorial(n);
    const int e_min = (m + 1) / 2;
    const int e_max = std::min(m, n * (n - 1) / 2);
    const std::array<uint16_t, MAX_N> zero_arr{};

    for (const auto& g : graphs_n) {
        if (g.e < e_min || g.e > e_max) continue;
        res.stats.graphs_total++;
        const int e = g.e;
        const int d = m - e;
        const int s = 2 * e - m;
        const uint64_t orbit = fn / g.aut;
        const uint64_t weight = orbit * binom(e, d) * (1ULL << s);

        if (d == 0) {
            std::array<int, MAX_N> w{};
            bool gw = false;
            if (!solve_cube(n, zero_arr, zero_arr, g.adj, nullptr, w, gw, res.counterexample, res.stats)) {
                res.all_pack = false;
                res.counterexample_bruteforce_verified = verify_no_packing_bruteforce(n, res.counterexample);
                if (!res.counterexample_bruteforce_verified) {
                    std::cerr << "INTERNAL ERROR: claimed counterexample actually packs!\n";
                    std::abort();
                }
                return res;
            }
            res.weighted_digraphs += weight;
            continue;
        }

        // Fast filter: if the underlying undirected graph packs with itself, every digraph on it packs.
        std::array<int, MAX_N> undir_p{};
        if (find_cube_packing(n, g.adj, g.adj, zero_arr, undir_p)) {
            if (!verify_cube_packing(n, g.adj, zero_arr, undir_p)) {
                std::cerr << "INTERNAL ERROR: invalid undirected packing witness\n";
                std::abort();
            }
            res.stats.graphs_undir_pass++;
            res.weighted_digraphs += weight;
            continue;
        }

        // Otherwise enumerate all d-subsets of edges to be doubles and solve all 2^s orientations.
        int eu[MAX_E], ev[MAX_E];
        int ecnt = 0;
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                if ((g.adj[u] >> v) & 1u) {
                    eu[ecnt] = u;
                    ev[ecnt] = v;
                    ecnt++;
                }
            }
        }
        if (ecnt != e) std::abort();

        constexpr int CACHE_CAP = 32;
        std::array<std::array<int, MAX_N>, CACHE_CAP> cache_p{};
        int cache_len = 0;
        int cache_pos = 0;

        uint32_t mask = (1u << d) - 1u;
        const uint32_t limit = 1u << e;
        uint64_t subsets_checked = 0;
        while (mask < limit) {
            subsets_checked++;
            std::array<uint16_t, MAX_N> out_fix{}, s_free{};
            for (int i = 0; i < e; ++i) {
                const int u = eu[i], v = ev[i];
                if ((mask >> i) & 1u) {
                    out_fix[u] |= static_cast<uint16_t>(1u << v);
                    out_fix[v] |= static_cast<uint16_t>(1u << u);
                } else {
                    s_free[u] |= static_cast<uint16_t>(1u << v);
                    s_free[v] |= static_cast<uint16_t>(1u << u);
                }
            }

            bool hit = false;
            for (int ci = 0; ci < cache_len; ++ci) {
                if (verify_cube_packing(n, out_fix, s_free, cache_p[ci])) {
                    res.stats.cache_hits++;
                    hit = true;
                    break;
                }
            }
            if (!hit) {
                std::array<int, MAX_N> w{};
                bool gw = false;
                if (!solve_cube(n, out_fix, out_fix, s_free, nullptr, w, gw, res.counterexample, res.stats)) {
                    res.all_pack = false;
                    res.counterexample_bruteforce_verified = verify_no_packing_bruteforce(n, res.counterexample);
                    if (!res.counterexample_bruteforce_verified) {
                        std::cerr << "INTERNAL ERROR: claimed counterexample actually packs!\n";
                        std::abort();
                    }
                    return res;
                }
                if (gw) {
                    cache_p[cache_pos] = w;
                    cache_pos = (cache_pos + 1) % CACHE_CAP;
                    if (cache_len < CACHE_CAP) cache_len++;
                }
            }

            uint32_t c = mask & (~mask + 1u);
            uint32_t r = mask + c;
            mask = (((r ^ mask) >> 2) / c) | r;
        }
        if (subsets_checked != binom(e, d)) {
            std::cerr << "INTERNAL ERROR: subset count mismatch\n";
            std::abort();
        }
        res.weighted_digraphs += weight;
    }

    if (res.weighted_digraphs != res.expected_digraphs) {
        std::cerr << "INTERNAL ERROR: weighted digraph total mismatch at n=" << n
                  << " m=" << m << " got=" << res.weighted_digraphs
                  << " expected=" << res.expected_digraphs << "\n";
        std::abort();
    }
    return res;
}

// Construct Lemma 3 digraph on n >= 4 vertices with 2n-3 arcs:
// a=0 -> h=1, h=1 -> b=2, a=0 -> b=2, and doubles h=1 <-> v for v in {3..n-1}.
std::array<uint16_t, MAX_N> build_lemma3_digraph(int n, int& arc_count) {
    std::array<uint16_t, MAX_N> out{};
    out[0] |= static_cast<uint16_t>((1u << 1) | (1u << 2));
    out[1] |= static_cast<uint16_t>(1u << 2);
    for (int v = 3; v < n; ++v) {
        out[1] |= static_cast<uint16_t>(1u << v);
        out[v] |= static_cast<uint16_t>(1u << 1);
    }
    arc_count = 0;
    for (int u = 0; u < n; ++u) arc_count += std::popcount(out[u]);
    return out;
}

int count_arcs(int n, const std::array<uint16_t, MAX_N>& out) {
    int c = 0;
    for (int u = 0; u < n; ++u) c += std::popcount(out[u]);
    return c;
}

} // namespace

int main() {
    const auto t0 = std::chrono::steady_clock::now();

    auto graphs = generate_graphs_up_to(MAX_N, MAX_E);
    const auto t_gen = std::chrono::steady_clock::now();
    const double gen_sec = std::chrono::duration<double>(t_gen - t0).count();
    std::cout << "Generated certified undirected graphs for n=1..9 (e<=14) in "
              << std::fixed << std::setprecision(3) << gen_sec << "s\n";

    bool all_lower_ok = true;
    bool all_upper_ok = true;
    std::ostringstream nums;

    for (int n = 4; n <= 9; ++n) {
        const int m = 2 * n - 4;
        const auto tn0 = std::chrono::steady_clock::now();
        CheckResult cr = check_all_digraphs_pack(n, m, graphs[n]);
        const auto tn1 = std::chrono::steady_clock::now();
        const double sec = std::chrono::duration<double>(tn1 - tn0).count();

        // Check upper bound f_D(n) <= 2n-4 via Lemma 3 digraph (2n-3 arcs)
        int lem_arcs = 0;
        auto lem_out = build_lemma3_digraph(n, lem_arcs);
        std::array<uint16_t, MAX_N> lem_in{}, zero_arr{};
        for (int u = 0; u < n; ++u) {
            for (int v = 0; v < n; ++v) {
                if ((lem_out[u] >> v) & 1u) lem_in[v] |= static_cast<uint16_t>(1u << u);
            }
        }
        std::array<int, MAX_N> w{};
        bool gw = false;
        std::array<uint16_t, MAX_N> ce{};
        CubeStats dummy_stats{};
        const bool lem_solver_packs = solve_cube(n, lem_out, lem_in, zero_arr, nullptr, w, gw, ce, dummy_stats);
        const bool lem_bf_nonpack = verify_no_packing_bruteforce(n, lem_out);
        const bool upper_ok = (lem_arcs == 2 * n - 3) && (!lem_solver_packs) && lem_bf_nonpack;

        if (!cr.all_pack) all_lower_ok = false;
        if (!upper_ok) all_upper_ok = false;

        std::cout << "n=" << n << " m=" << m
                  << ": all_pack=" << (cr.all_pack ? "true" : "false")
                  << " labelled=" << cr.weighted_digraphs << "/" << cr.expected_digraphs
                  << " undir_graphs=" << cr.stats.graphs_total
                  << " undir_pass=" << cr.stats.graphs_undir_pass
                  << " cube_calls=" << cr.stats.cube_calls
                  << " splits=" << cr.stats.splits
                  << " upper_2n-3_nonpack=" << (upper_ok ? "true" : "false")
                  << " time=" << std::fixed << std::setprecision(3) << sec << "s\n";

        if (n > 4) nums << "; ";
        nums << "n=" << n << ":labelled=" << cr.weighted_digraphs
             << ",graphs=" << cr.stats.graphs_total
             << ",undir_pass=" << cr.stats.graphs_undir_pass
             << ",splits=" << cr.stats.splits;
    }

    // NEGATIVE CONTROL: run the exact same exhaustive checker on shifted arc count m = 2n-3
    // for n = 4 (m = 5) and n = 5 (m = 7). Both MUST be rejected with brute-force-verified counterexamples.
    const CheckResult ctrl4 = check_all_digraphs_pack(4, 5, graphs[4]);
    const CheckResult ctrl5 = check_all_digraphs_pack(5, 7, graphs[5]);
    const bool ctrl_rejected =
        (!ctrl4.all_pack && ctrl4.counterexample_bruteforce_verified && count_arcs(4, ctrl4.counterexample) == 5) &&
        (!ctrl5.all_pack && ctrl5.counterexample_bruteforce_verified && count_arcs(5, ctrl5.counterexample) == 7);

    std::cout << "Negative control (shifted m=2n-3): "
              << "n=4,m=5 rejected=" << (!ctrl4.all_pack ? "true" : "false")
              << " bf_verified=" << (ctrl4.counterexample_bruteforce_verified ? "true" : "false")
              << "; n=5,m=7 rejected=" << (!ctrl5.all_pack ? "true" : "false")
              << " bf_verified=" << (ctrl5.counterexample_bruteforce_verified ? "true" : "false") << "\n";

    const auto t_end = std::chrono::steady_clock::now();
    const double total_sec = std::chrono::duration<double>(t_end - t0).count();
    nums << "; total_time_s=" << std::fixed << std::setprecision(3) << total_sec;

    const std::string result = (all_lower_ok && all_upper_ok) ? "HOLDS" : "FAILS";
    const std::string control = ctrl_rejected ? "REJECTED" : "ACCEPTED";

    std::cout << "{\"result\": \"" << result << "\""
              << ", \"checked\": \"f_D(n) = 2n-4 for all 4 <= n <= 9: exhaustive certified enumeration and packing verification of all C(n(n-1), 2n-4) labelled digraphs with 2n-4 arcs, plus non-packability of the Lemma 3 (2n-3)-arc digraph verified by solver and n! brute force\""
              << ", \"not_checked\": \"Asymptotic Theorem 1 for n >= 2^(20*10^2100) and its auxiliary finite lemmas; Table 1 digraph isomorphism-class counts and fixed-point-free packing counts (beyond f_D(n)=2n-4)\""
              << ", \"control\": \"" << control << "\""
              << ", \"numbers\": \"" << nums.str() << "\"}"
              << "\n";

    return 0;
}
