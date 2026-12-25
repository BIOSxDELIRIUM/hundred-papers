// Independent C++20 verification of finite parts of:
// "The Turan density of K4- is 2/7" (Balogh, Lidicky, Pfender, Volec)
//
// Compile: g++ -std=c++20 -O2 -Wall -Wextra verify_k4minus.cpp -o verify_k4minus
// Run:     ./verify_k4minus

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <compare>
#include <cstdint>
#include <functional>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

namespace {

constexpr int MAXN = 14;
constexpr int MAXP = MAXN * (MAXN - 1) / 2; // 91 <= 128

// The 10 edges of H_6 on {0..5} (0-indexed from paper's {1..6}):
// 123, 125, 136, 145, 146, 234, 246, 256, 345, 356
constexpr int H6_EDGES[10][3] = {
    {0, 1, 2}, {0, 1, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5},
    {1, 2, 3}, {1, 3, 5}, {1, 4, 5}, {2, 3, 4}, {2, 4, 5}
};

// Footnote Lean labeling of H_6 on {0..5} (0-indexed from paper's {1..6}):
// 123, 124, 135, 146, 156, 236, 245, 256, 345, 346
constexpr int H6_LEAN_EDGES[10][3] = {
    {0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {0, 3, 5}, {0, 4, 5},
    {1, 2, 5}, {1, 3, 4}, {1, 4, 5}, {2, 3, 4}, {2, 3, 5}
};

// Tight 5-cycle tau = C_5 on {0..4}: 012, 123, 234, 340, 401
constexpr int TAU_EDGES[5][3] = {
    {0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {3, 4, 0}, {4, 0, 1}
};

struct Mask128 {
    uint64_t lo = 0;
    uint64_t hi = 0;

    inline bool empty() const { return (lo | hi) == 0; }
    inline void set(int i) {
        if (i < 64) lo |= (1ULL << i);
        else hi |= (1ULL << (i - 64));
    }
    inline void reset(int i) {
        if (i < 64) lo &= ~(1ULL << i);
        else hi &= ~(1ULL << (i - 64));
    }
    inline bool test(int i) const {
        return (i < 64) ? (((lo >> i) & 1ULL) != 0) : (((hi >> (i - 64)) & 1ULL) != 0);
    }
    inline int popcount() const {
        return std::popcount(lo) + std::popcount(hi);
    }
    inline int ctz() const {
        return lo ? std::countr_zero(lo) : (64 + std::countr_zero(hi));
    }
    inline Mask128 operator&(const Mask128& o) const { return {lo & o.lo, hi & o.hi}; }
    inline Mask128 operator|(const Mask128& o) const { return {lo | o.lo, hi | o.hi}; }
    inline Mask128 operator~() const { return {~lo, ~hi}; }
    inline Mask128& operator&=(const Mask128& o) { lo &= o.lo; hi &= o.hi; return *this; }
    inline Mask128& operator|=(const Mask128& o) { lo |= o.lo; hi |= o.hi; return *this; }
};

struct HGraph {
    int n = 0;
    int m_edges = 0;
    uint16_t adj[MAXN][MAXN] = {};
    uint8_t deg[MAXN] = {};
    uint8_t codeg[MAXN][MAXN] = {};

    explicit HGraph(int n_ = 0) : n(n_) {}

    inline bool has_edge(int a, int b, int c) const {
        return ((adj[a][b] >> c) & 1u) != 0;
    }

    inline void add_edge(int a, int b, int c) {
        if (has_edge(a, b, c)) return;
        adj[a][b] |= static_cast<uint16_t>(1u << c);
        adj[b][a] |= static_cast<uint16_t>(1u << c);
        adj[a][c] |= static_cast<uint16_t>(1u << b);
        adj[c][a] |= static_cast<uint16_t>(1u << b);
        adj[b][c] |= static_cast<uint16_t>(1u << a);
        adj[c][b] |= static_cast<uint16_t>(1u << a);
        ++deg[a]; ++deg[b]; ++deg[c];
        ++codeg[a][b]; ++codeg[b][a];
        ++codeg[a][c]; ++codeg[c][a];
        ++codeg[b][c]; ++codeg[c][b];
        ++m_edges;
    }
};

bool is_K4minus_free(const HGraph& G) {
    for (int a = 0; a < G.n; ++a)
        for (int b = a + 1; b < G.n; ++b)
            for (int c = b + 1; c < G.n; ++c)
                for (int d = c + 1; d < G.n; ++d) {
                    int cnt = G.has_edge(a, b, c) + G.has_edge(a, b, d) +
                              G.has_edge(a, c, d) + G.has_edge(b, c, d);
                    if (cnt >= 3) return false;
                }
    return true;
}

bool is_power_of_6(int n) {
    if (n < 1) return false;
    while (n % 6 == 0) n /= 6;
    return n == 1;
}

long long binom3(long long n) {
    return (n >= 3) ? (n * (n - 1) * (n - 2) / 6) : 0;
}

// General 3-graph builder for B_n on arbitrary n (used up to n = 36 for direct K4- check)
struct BigHGraph {
    int n = 0;
    long long m_edges = 0;
    std::vector<uint8_t> e; // n*n*n symmetric table

    explicit BigHGraph(int n_) : n(n_), e(static_cast<size_t>(n_) * n_ * n_, 0) {}

    inline bool has(int a, int b, int c) const {
        return e[(static_cast<size_t>(a) * n + b) * n + c] != 0;
    }

    inline void add(int a, int b, int c) {
        if (has(a, b, c)) return;
        const int p[6][3] = {
            {a,b,c}, {a,c,b}, {b,a,c}, {b,c,a}, {c,a,b}, {c,b,a}
        };
        for (auto& t : p) {
            e[(static_cast<size_t>(t[0]) * n + t[1]) * n + t[2]] = 1;
        }
        ++m_edges;
    }
};

void build_Bn_big_rec(const std::vector<int>& verts, BigHGraph& G) {
    int sz = static_cast<int>(verts.size());
    if (sz <= 2) return;
    int q = sz / 6, r = sz % 6;
    std::vector<int> parts[6];
    int pos = 0;
    for (int i = 0; i < 6; ++i) {
        int psz = q + (i < r ? 1 : 0);
        parts[i].assign(verts.begin() + pos, verts.begin() + pos + psz);
        pos += psz;
    }
    // Note: when r == 3, larger parts are 0, 1, 2 and {0,1,2} is an edge of H_6.
    for (int ei = 0; ei < 10; ++ei) {
        int p0 = H6_EDGES[ei][0], p1 = H6_EDGES[ei][1], p2 = H6_EDGES[ei][2];
        for (int u : parts[p0])
            for (int v : parts[p1])
                for (int w : parts[p2])
                    G.add(u, v, w);
    }
    for (int i = 0; i < 6; ++i) {
        build_Bn_big_rec(parts[i], G);
    }
}

BigHGraph build_Bn_big(int n) {
    BigHGraph G(n);
    std::vector<int> verts(n);
    std::iota(verts.begin(), verts.end(), 0);
    build_Bn_big_rec(verts, G);
    return G;
}

bool is_K4minus_free_big(const BigHGraph& G) {
    for (int a = 0; a < G.n; ++a)
        for (int b = a + 1; b < G.n; ++b)
            for (int c = b + 1; c < G.n; ++c)
                for (int d = c + 1; d < G.n; ++d) {
                    int cnt = G.has(a, b, c) + G.has(a, b, d) +
                              G.has(a, c, d) + G.has(b, c, d);
                    if (cnt >= 3) return false;
                }
    return true;
}

HGraph build_Bn_small(int n) {
    assert(n <= MAXN);
    BigHGraph bg = build_Bn_big(n);
    HGraph G(n);
    for (int a = 0; a < n; ++a)
        for (int b = a + 1; b < n; ++b)
            for (int c = b + 1; c < n; ++c)
                if (bg.has(a, b, c)) G.add_edge(a, b, c);
    return G;
}

long long count_Bn_edges_exact(int n) {
    if (n <= 2) return 0;
    int q = n / 6, r = n % 6;
    long long sz[6];
    for (int i = 0; i < 6; ++i) sz[i] = q + (i < r ? 1 : 0);
    long long ans = 0;
    for (int ei = 0; ei < 10; ++ei) {
        ans += sz[H6_EDGES[ei][0]] * sz[H6_EDGES[ei][1]] * sz[H6_EDGES[ei][2]];
    }
    for (int i = 0; i < 6; ++i) {
        ans += count_Bn_edges_exact(static_cast<int>(sz[i]));
    }
    return ans;
}

// Vertex isomorphism invariant signature
struct VtxSig {
    uint8_t deg = 0;
    std::array<uint8_t, MAXN> codegs = {};
    std::array<uint16_t, MAXN> deg2 = {};
    std::array<uint16_t, 78> edegs = {};

    bool operator==(const VtxSig&) const = default;
    auto operator<=>(const VtxSig&) const = default;
};

static inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

void compute_all_sigs(const HGraph& G, std::array<VtxSig, MAXN>& out) {
    for (int u = 0; u < G.n; ++u) {
        VtxSig s{};
        s.deg = G.deg[u];
        int ci = 0;
        for (int w = 0; w < G.n; ++w) {
            if (w == u) continue;
            s.codegs[ci] = G.codeg[u][w];
            s.deg2[ci] = static_cast<uint16_t>((static_cast<uint16_t>(G.codeg[u][w]) << 8) | G.deg[w]);
            ++ci;
        }
        std::sort(s.codegs.begin(), s.codegs.begin() + ci);
        std::sort(s.deg2.begin(), s.deg2.begin() + ci);

        int ei = 0;
        for (int a = 0; a < G.n; ++a) {
            if (a == u) continue;
            uint16_t mask = static_cast<uint16_t>(G.adj[u][a] & ~((1u << (a + 1)) - 1u));
            while (mask) {
                int b = std::countr_zero(mask);
                mask = static_cast<uint16_t>(mask & (mask - 1));
                uint8_t d1 = G.deg[a], d2 = G.deg[b];
                if (d1 > d2) std::swap(d1, d2);
                s.edegs[ei++] = static_cast<uint16_t>((static_cast<uint16_t>(d1) << 8) | d2);
            }
        }
        std::sort(s.edegs.begin(), s.edegs.begin() + ei);
        out[u] = s;
    }
}

uint64_t hash_sorted_sigs(const std::array<VtxSig, MAXN>& sorted_vs, int n, int m_edges) {
    uint64_t h = splitmix64(static_cast<uint64_t>(n) * 1000003ULL + static_cast<uint64_t>(m_edges));
    for (int i = 0; i < n; ++i) {
        h = splitmix64(h ^ sorted_vs[i].deg);
        for (int j = 0; j < n - 1; ++j) {
            h = splitmix64(h ^ sorted_vs[i].deg2[j]);
        }
        for (int j = 0; j < sorted_vs[i].deg; ++j) {
            h = splitmix64(h ^ sorted_vs[i].edegs[j]);
        }
    }
    return h;
}

bool are_isomorphic(const HGraph& A, const std::array<VtxSig, MAXN>& sigA,
                    const HGraph& B, const std::array<VtxSig, MAXN>& sigB) {
    if (A.n != B.n || A.m_edges != B.m_edges) return false;
    int n = A.n;
    if (n <= 2) return true;

    std::array<std::vector<int>, MAXN> cand;
    for (int u = 0; u < n; ++u) {
        for (int v = 0; v < n; ++v) {
            if (sigA[u] == sigB[v]) cand[u].push_back(v);
        }
        if (cand[u].empty()) return false;
    }

    std::array<int, MAXN> ord{};
    std::iota(ord.begin(), ord.begin() + n, 0);
    std::sort(ord.begin(), ord.begin() + n, [&](int a, int b) {
        if (cand[a].size() != cand[b].size()) return cand[a].size() < cand[b].size();
        return A.deg[a] > A.deg[b];
    });

    std::array<int, MAXN> perm{};
    auto dfs = [&](auto&& self, int idx, uint32_t usedB) -> bool {
        if (idx == n) return true;
        int u = ord[idx];
        for (int v : cand[u]) {
            if (usedB & (1u << v)) continue;
            bool ok = true;
            for (int j = 0; j < idx; ++j) {
                int u1 = ord[j], v1 = perm[u1];
                if (A.codeg[u][u1] != B.codeg[v][v1]) {
                    ok = false;
                    break;
                }
            }
            if (!ok) continue;
            for (int j = 0; j < idx && ok; ++j) {
                int u1 = ord[j], v1 = perm[u1];
                uint16_t a_mask = A.adj[u][u1];
                uint16_t b_mask = B.adj[v][v1];
                for (int k = j + 1; k < idx; ++k) {
                    int u2 = ord[k], v2 = perm[u2];
                    if (((a_mask >> u2) & 1u) != ((b_mask >> v2) & 1u)) {
                        ok = false;
                        break;
                    }
                }
            }
            if (!ok) continue;
            perm[u] = v;
            if (self(self, idx + 1, usedB | (1u << v))) return true;
        }
        return false;
    };
    return dfs(dfs, 0, 0);
}

bool are_isomorphic_simple(const HGraph& A, const HGraph& B) {
    std::array<VtxSig, MAXN> sa{}, sb{};
    compute_all_sigs(A, sa);
    compute_all_sigs(B, sb);
    return are_isomorphic(A, sa, B, sb);
}

struct GraphSet {
    std::vector<HGraph> graphs;
    std::vector<std::array<VtxSig, MAXN>> sigs;
    std::unordered_map<uint64_t, std::vector<int>> buckets;

    bool insert(const HGraph& G) {
        std::array<VtxSig, MAXN> vs{};
        compute_all_sigs(G, vs);
        std::array<VtxSig, MAXN> sorted_vs = vs;
        std::sort(sorted_vs.begin(), sorted_vs.begin() + G.n);
        uint64_t h = hash_sorted_sigs(sorted_vs, G.n, G.m_edges);
        auto& b = buckets[h];
        for (int id : b) {
            if (are_isomorphic(G, vs, graphs[id], sigs[id])) {
                return false;
            }
        }
        int new_id = static_cast<int>(graphs.size());
        graphs.push_back(G);
        sigs.push_back(vs);
        b.push_back(new_id);
        return true;
    }

    size_t size() const { return graphs.size(); }
};

// Exact branch-and-bound 1-vertex K4--free link extender
struct LinkExtender {
    const HGraph& H;
    int m = 0;
    int P = 0;
    int pair_u[MAXP] = {};
    int pair_v[MAXP] = {};
    int pair_id[MAXN][MAXN] = {};
    Mask128 conf[MAXP] = {};
    Mask128 incident[MAXN] = {};
    int tri_a[MAXP][MAXN] = {};
    int tri_b[MAXP][MAXN] = {};
    int tri_cnt[MAXP] = {};

    int d_min = 0;
    int d_max = 0;
    bool enforce_min_deg = false;
    int deg_L[MAXN] = {};
    int chosen[MAXP] = {};
    int sz_L = 0;
    std::function<void(const int*, int)> on_link;
    uint64_t nodes = 0;

    explicit LinkExtender(const HGraph& H_) : H(H_), m(H_.n) {
        assert(m <= 12);
        P = 0;
        for (int u = 0; u < m; ++u) {
            for (int v = u + 1; v < m; ++v) {
                pair_u[P] = u;
                pair_v[P] = v;
                pair_id[u][v] = pair_id[v][u] = P;
                incident[u].set(P);
                incident[v].set(P);
                ++P;
            }
        }
        // Base conflicts: for every edge {a,b,c} of H, pairs ab, ac, bc pairwise conflict.
        for (int a = 0; a < m; ++a)
            for (int b = a + 1; b < m; ++b)
                for (int c = b + 1; c < m; ++c)
                    if (H.has_edge(a, b, c)) {
                        int p1 = pair_id[a][b];
                        int p2 = pair_id[a][c];
                        int p3 = pair_id[b][c];
                        conf[p1].set(p2); conf[p1].set(p3);
                        conf[p2].set(p1); conf[p2].set(p3);
                        conf[p3].set(p1); conf[p3].set(p2);
                    }
        // Precompute triangle partner pairs for dynamic triangle-free enforcement.
        for (int p = 0; p < P; ++p) {
            int a = pair_u[p], b = pair_v[p];
            int cnt = 0;
            for (int w = 0; w < m; ++w) {
                if (w == a || w == b) continue;
                tri_a[p][cnt] = pair_id[a][w];
                tri_b[p][cnt] = pair_id[b][w];
                ++cnt;
            }
            tri_cnt[p] = cnt;
        }
    }

    void run(int d_min_, int d_max_, bool enforce_min_deg_, std::function<void(const int*, int)> cb) {
        d_min = d_min_;
        d_max = d_max_;
        enforce_min_deg = enforce_min_deg_;
        on_link = std::move(cb);
        sz_L = 0;
        std::fill(deg_L, deg_L + m, 0);
        Mask128 all_pairs{};
        for (int p = 0; p < P; ++p) all_pairs.set(p);
        if (!enforce_min_deg && d_min == 0) {
            dfs_all(all_pairs);
        } else {
            dfs_bnb(all_pairs);
        }
    }

    void dfs_all(Mask128 C) {
        ++nodes;
        on_link(chosen, sz_L);
        if (sz_L == d_max || C.empty()) return;
        while (!C.empty()) {
            int p = C.ctz();
            C.reset(p);
            Mask128 next_C = C & ~conf[p];
            int undo_a[MAXN], undo_b[MAXN], n_undo = 0;
            for (int t = 0; t < tri_cnt[p]; ++t) {
                int qa = tri_a[p][t], qb = tri_b[p][t];
                if (!conf[qa].test(qb)) {
                    conf[qa].set(qb);
                    conf[qb].set(qa);
                    undo_a[n_undo] = qa;
                    undo_b[n_undo] = qb;
                    ++n_undo;
                }
            }
            chosen[sz_L++] = p;
            dfs_all(next_C);
            --sz_L;
            for (int u = 0; u < n_undo; ++u) {
                conf[undo_a[u]].reset(undo_b[u]);
                conf[undo_b[u]].reset(undo_a[u]);
            }
        }
    }

    void dfs_bnb(Mask128 C) {
        ++nodes;
        if (sz_L >= d_min) {
            bool ok = true;
            if (enforce_min_deg) {
                for (int u = 0; u < m; ++u) {
                    if (H.deg[u] + deg_L[u] < sz_L) {
                        ok = false;
                        break;
                    }
                }
            }
            if (ok) on_link(chosen, sz_L);
        }
        if (sz_L >= d_max || C.empty()) return;

        int need_total = std::max(d_min, sz_L + 1);
        int need_more = need_total - sz_L;
        if (C.popcount() < need_more) return;

        if (enforce_min_deg) {
            for (int u = 0; u < m; ++u) {
                if (H.deg[u] + deg_L[u] + (C & incident[u]).popcount() < need_total) return;
            }
        }

        // Greedy clique partitioning of C in conflict graph (each clique contributes <= 1 pair).
        uint8_t cliques[66][66];
        uint8_t csz[66];
        int nc = 0;
        Mask128 rem = C;
        while (!rem.empty()) {
            int best_v = -1, best_d = -1;
            Mask128 tmp = rem;
            while (!tmp.empty()) {
                int v = tmp.ctz();
                tmp.reset(v);
                int d = (rem & conf[v]).popcount();
                if (d > best_d) {
                    best_d = d;
                    best_v = v;
                }
            }
            int v = best_v;
            rem.reset(v);
            uint8_t k = 0;
            cliques[nc][k++] = static_cast<uint8_t>(v);
            Mask128 pool = rem & conf[v];
            while (!pool.empty()) {
                int best_w = -1, best_wd = -1;
                Mask128 pt = pool;
                while (!pt.empty()) {
                    int w = pt.ctz();
                    pt.reset(w);
                    int wd = (pool & conf[w]).popcount();
                    if (wd > best_wd) {
                        best_wd = wd;
                        best_w = w;
                        if (wd > 0) break;
                    }
                }
                int w = best_w;
                pool.reset(w);
                rem.reset(w);
                cliques[nc][k++] = static_cast<uint8_t>(w);
                pool &= conf[w];
            }
            csz[nc++] = k;
        }
        if (nc < need_more) return;

        // Place smaller / lower-degree cliques at lower colors (1..),
        // larger / higher-degree cliques at highest colors (..nc) so we branch on them first.
        uint8_t order[66], color[66];
        int n_ord = 0;
        int col_id = 0;
        for (int c = nc - 1; c >= 0; --c) {
            ++col_id;
            for (int j = 0; j < csz[c]; ++j) {
                order[n_ord] = cliques[c][j];
                color[n_ord] = static_cast<uint8_t>(col_id);
                ++n_ord;
            }
        }

        Mask128 cur_C = C;
        for (int i = n_ord - 1; i >= 0; --i) {
            if (color[i] < need_more) break;
            int p = order[i];
            cur_C.reset(p);

            Mask128 next_C = cur_C & ~conf[p];
            if (next_C.popcount() >= need_more - 1) {
                int undo_a[MAXN], undo_b[MAXN], n_undo = 0;
                for (int t = 0; t < tri_cnt[p]; ++t) {
                    int qa = tri_a[p][t], qb = tri_b[p][t];
                    if (!conf[qa].test(qb)) {
                        conf[qa].set(qb);
                        conf[qb].set(qa);
                        undo_a[n_undo] = qa;
                        undo_b[n_undo] = qb;
                        ++n_undo;
                    }
                }
                chosen[sz_L++] = p;
                ++deg_L[pair_u[p]];
                ++deg_L[pair_v[p]];
                dfs_bnb(next_C);
                --sz_L;
                --deg_L[pair_u[p]];
                --deg_L[pair_v[p]];
                for (int u = 0; u < n_undo; ++u) {
                    conf[undo_a[u]].reset(undo_b[u]);
                    conf[undo_b[u]].reset(undo_a[u]);
                }
            }

            if (enforce_min_deg) {
                int a = pair_u[p], b = pair_v[p];
                if (H.deg[a] + deg_L[a] + (cur_C & incident[a]).popcount() < need_total) break;
                if (H.deg[b] + deg_L[b] + (cur_C & incident[b]).popcount() < need_total) break;
            }
        }
    }
};

// Precomputed C_5 detector on 5 vertices
struct C5Detector {
    int t5[5][5][5] = {};
    bool is_c5[1024] = {};
    int aut_tau = 0;
    int num_c5_masks = 0;

    C5Detector() {
        int idx = 0;
        for (int a = 0; a < 5; ++a)
            for (int b = a + 1; b < 5; ++b)
                for (int c = b + 1; c < 5; ++c) {
                    t5[a][b][c] = t5[a][c][b] = t5[b][a][c] =
                    t5[b][c][a] = t5[c][a][b] = t5[c][b][a] = idx++;
                }
        uint16_t base_mask = 0;
        for (auto& e : TAU_EDGES) base_mask |= static_cast<uint16_t>(1u << t5[e[0]][e[1]][e[2]]);

        std::array<int, 5> perm = {0, 1, 2, 3, 4};
        do {
            uint16_t m = 0;
            for (auto& e : TAU_EDGES) {
                m |= static_cast<uint16_t>(1u << t5[perm[e[0]]][perm[e[1]]][perm[e[2]]]);
            }
            if (!is_c5[m]) {
                is_c5[m] = true;
                ++num_c5_masks;
            }
            if (m == base_mask) ++aut_tau;
        } while (std::next_permutation(perm.begin(), perm.end()));
    }

    int count_c5(const HGraph& G) const {
        int cnt = 0;
        for (int a = 0; a < G.n; ++a)
            for (int b = a + 1; b < G.n; ++b)
                for (int c = b + 1; c < G.n; ++c)
                    for (int d = c + 1; d < G.n; ++d)
                        for (int e = d + 1; e < G.n; ++e) {
                            uint16_t m = 0;
                            if (G.has_edge(a, b, c)) m |= (1u << 0);
                            if (G.has_edge(a, b, d)) m |= (1u << 1);
                            if (G.has_edge(a, b, e)) m |= (1u << 2);
                            if (G.has_edge(a, c, d)) m |= (1u << 3);
                            if (G.has_edge(a, c, e)) m |= (1u << 4);
                            if (G.has_edge(a, d, e)) m |= (1u << 5);
                            if (G.has_edge(b, c, d)) m |= (1u << 6);
                            if (G.has_edge(b, c, e)) m |= (1u << 7);
                            if (G.has_edge(b, d, e)) m |= (1u << 8);
                            if (G.has_edge(c, d, e)) m |= (1u << 9);
                            if (is_c5[m]) ++cnt;
                        }
        return cnt;
    }

    // Count induced C_5's containing the last vertex v = G.n - 1
    int count_c5_with_last(const HGraph& G) const {
        int v = G.n - 1;
        int cnt = 0;
        for (int a = 0; a < v; ++a)
            for (int b = a + 1; b < v; ++b)
                for (int c = b + 1; c < v; ++c)
                    for (int d = c + 1; d < v; ++d) {
                        uint16_t m = 0;
                        if (G.has_edge(a, b, c)) m |= (1u << 0);
                        if (G.has_edge(a, b, d)) m |= (1u << 1);
                        if (G.has_edge(a, b, v)) m |= (1u << 2);
                        if (G.has_edge(a, c, d)) m |= (1u << 3);
                        if (G.has_edge(a, c, v)) m |= (1u << 4);
                        if (G.has_edge(a, d, v)) m |= (1u << 5);
                        if (G.has_edge(b, c, d)) m |= (1u << 6);
                        if (G.has_edge(b, c, v)) m |= (1u << 7);
                        if (G.has_edge(b, d, v)) m |= (1u << 8);
                        if (G.has_edge(c, d, v)) m |= (1u << 9);
                        if (is_c5[m]) ++cnt;
                    }
        return cnt;
    }
};

// Reusable claim-checking predicates (used for both positive checks and negative controls)
bool check_turan_exact_n(int n, int ex_n, long long bound_num, long long bound_den,
                         bool check_eq_char, int ext_count, bool unique_is_Bn) {
    if (bound_den * static_cast<long long>(ex_n) > bound_num) return false;
    if (check_eq_char) {
        if (is_power_of_6(n)) {
            if (bound_den * static_cast<long long>(ex_n) != bound_num) return false;
            if (ext_count != 1 || !unique_is_Bn) return false;
        } else {
            if (bound_den * static_cast<long long>(ex_n) >= bound_num) return false;
        }
    }
    return true;
}

bool check_W_bound(int max_c5, long long bound_num, long long bound_den) {
    // W(F) = 10 * c5(F) / 6720 = c5(F) / 672 <= bound_num / bound_den
    return bound_den * static_cast<long long>(max_c5) <= 672LL * bound_num;
}

std::string json_escape(const std::string& s) {
    std::string out;
    out.reserve(s.size() + 16);
    for (char ch : s) {
        if (ch == '\\') out += "\\\\";
        else if (ch == '"') out += "\\\"";
        else if (ch == '\n') out += "\\n";
        else out += ch;
    }
    return out;
}

} // namespace

int main() {
    auto t_start = std::chrono::steady_clock::now();
    bool all_ok = true;
    std::vector<std::string> failures;

    auto record_fail = [&](const std::string& msg) {
        all_ok = false;
        failures.push_back(msg);
        std::cout << "[FAIL] " << msg << "\n";
    };

    C5Detector c5det;
    std::cout << "C5Detector: |Aut(tau)| = " << c5det.aut_tau
              << ", distinct C5 masks on 5 verts = " << c5det.num_c5_masks << "\n";
    if (c5det.aut_tau != 10 || c5det.num_c5_masks != 12) {
        record_fail("Unexpected |Aut(tau)| or C5 mask count");
    }

    // -------------------------------------------------------------------------
    // 1. Verify H_6 properties (Sections 1.1, 2.1) & Lean footnote relabeling
    // -------------------------------------------------------------------------
    HGraph H6(6);
    for (auto& e : H6_EDGES) H6.add_edge(e[0], e[1], e[2]);
    bool h6_free = is_K4minus_free(H6);
    int h6_c5 = c5det.count_c5(H6);
    bool h6_all_pairs_2 = true;
    for (int i = 0; i < 6; ++i)
        for (int j = i + 1; j < 6; ++j)
            if (H6.codeg[i][j] != 2) h6_all_pairs_2 = false;
    bool h6_all_quads_2 = true;
    for (int a = 0; a < 6; ++a)
        for (int b = a + 1; b < 6; ++b)
            for (int c = b + 1; c < 6; ++c)
                for (int d = c + 1; d < 6; ++d) {
                    int cnt = H6.has_edge(a, b, c) + H6.has_edge(a, b, d) +
                              H6.has_edge(a, c, d) + H6.has_edge(b, c, d);
                    if (cnt != 2) h6_all_quads_2 = false;
                }
    int aut_H6 = 0;
    {
        std::array<int, 6> p = {0, 1, 2, 3, 4, 5};
        do {
            bool ok = true;
            for (auto& e : H6_EDGES) {
                if (!H6.has_edge(p[e[0]], p[e[1]], p[e[2]])) { ok = false; break; }
            }
            if (ok) ++aut_H6;
        } while (std::next_permutation(p.begin(), p.end()));
    }
    // Verify Lean relabeling footnote (1-indexed 3->4, 4->5, 5->3 => 0-indexed 2->3, 3->4, 4->2)
    bool lean_relabel_ok = true;
    {
        const int ren[6] = {0, 1, 3, 4, 2, 5};
        HGraph H6_ren(6), H6_lean(6);
        for (auto& e : H6_EDGES) H6_ren.add_edge(ren[e[0]], ren[e[1]], ren[e[2]]);
        for (auto& e : H6_LEAN_EDGES) H6_lean.add_edge(e[0], e[1], e[2]);
        for (int a = 0; a < 6; ++a)
            for (int b = a + 1; b < 6; ++b)
                for (int c = b + 1; c < 6; ++c)
                    if (H6_ren.has_edge(a, b, c) != H6_lean.has_edge(a, b, c)) lean_relabel_ok = false;
    }
    std::cout << "H6 check: free=" << h6_free << ", edges=" << H6.m_edges
              << ", c5=" << h6_c5 << ", codeg2=" << h6_all_pairs_2
              << ", quads2=" << h6_all_quads_2 << ", |Aut(H6)|=" << aut_H6
              << ", lean_relabel=" << lean_relabel_ok << "\n";
    if (!h6_free || H6.m_edges != 10 || h6_c5 != 6 || !h6_all_pairs_2 ||
        !h6_all_quads_2 || aut_H6 != 60 || !lean_relabel_ok) {
        record_fail("H6 structural property mismatch");
    }

    // -------------------------------------------------------------------------
    // 2. Verify Section 6.1 C_5 pattern counts (72 valid, 51 unique nearest color)
    // -------------------------------------------------------------------------
    int valid_patterns = 0;
    int unique_color_patterns = 0;
    {
        int pid[5][5] = {};
        int pu[10], pv[10];
        int pcnt = 0;
        for (int i = 0; i < 5; ++i)
            for (int j = i + 1; j < 5; ++j) {
                pu[pcnt] = i; pv[pcnt] = j;
                pid[i][j] = pid[j][i] = pcnt++;
            }
        uint16_t nat[6] = {};
        for (int c = 0; c < 5; ++c) {
            int cm2 = (c + 3) % 5, cm1 = (c + 4) % 5, cp1 = (c + 1) % 5, cp2 = (c + 2) % 5;
            nat[c] |= static_cast<uint16_t>(1u << pid[cm2][cm1]);
            nat[c] |= static_cast<uint16_t>(1u << pid[cm1][cp1]);
            nat[c] |= static_cast<uint16_t>(1u << pid[cp1][cp2]);
        }
        for (int i = 0; i < 5; ++i) {
            nat[5] |= static_cast<uint16_t>(1u << pid[i][(i + 2) % 5]);
        }

        for (uint16_t P = 0; P < 1024; ++P) {
            // Valid iff triangle-free AND at most 1 pair from each edge of tau
            bool ok = true;
            for (int a = 0; a < 5 && ok; ++a)
                for (int b = a + 1; b < 5 && ok; ++b)
                    for (int c = b + 1; c < 5 && ok; ++c) {
                        int k = ((P >> pid[a][b]) & 1) + ((P >> pid[a][c]) & 1) + ((P >> pid[b][c]) & 1);
                        if (k == 3) ok = false;
                    }
            for (auto& e : TAU_EDGES) {
                int k = ((P >> pid[e[0]][e[1]]) & 1) + ((P >> pid[e[0]][e[2]]) & 1) + ((P >> pid[e[1]][e[2]]) & 1);
                if (k >= 2) ok = false;
            }
            if (!ok) continue;
            ++valid_patterns;
            int min_d = 100, min_cnt = 0;
            for (int c = 0; c < 6; ++c) {
                int d = std::popcount(static_cast<unsigned>(P ^ nat[c]));
                if (d < min_d) { min_d = d; min_cnt = 1; }
                else if (d == min_d) { ++min_cnt; }
            }
            if (P != 0 && min_cnt == 1) ++unique_color_patterns;
        }
    }
    std::cout << "C5 patterns: valid=" << valid_patterns
              << " (paper: 72), unique_color=" << unique_color_patterns << " (paper: 51)\n";
    if (valid_patterns != 72 || unique_color_patterns != 51) {
        record_fail("C5 pattern count mismatch vs Section 6.1");
    }

    // -------------------------------------------------------------------------
    // 3. Exhaustive check for n = 0..6 (exact ex(n), uniqueness, and type counts)
    // -------------------------------------------------------------------------
    int ex_val[15] = {};
    int ext_cnt[15] = {};
    bool uniq_is_Bn[15] = {};
    int type_cnt[7] = {};
    GraphSet all_F6;

    type_cnt[0] = 1;
    for (int n = 1; n <= 6; ++n) {
        int T = n * (n - 1) * (n - 2) / 6;
        std::vector<std::array<int, 3>> triples;
        for (int a = 0; a < n; ++a)
            for (int b = a + 1; b < n; ++b)
                for (int c = b + 1; c < n; ++c)
                    triples.push_back({a, b, c});
        std::vector<uint32_t> qmasks;
        for (int a = 0; a < n; ++a)
            for (int b = a + 1; b < n; ++b)
                for (int c = b + 1; c < n; ++c)
                    for (int d = c + 1; d < n; ++d) {
                        uint32_t qm = 0;
                        for (int ti = 0; ti < T; ++ti) {
                            auto [x, y, z] = triples[ti];
                            if ((x == a || x == b || x == c || x == d) &&
                                (y == a || y == b || y == c || y == d) &&
                                (z == a || z == b || z == c || z == d)) {
                                qm |= (1u << ti);
                            }
                        }
                        qmasks.push_back(qm);
                    }

        int max_e = -1;
        GraphSet iso_all;
        GraphSet iso_ext;
        int labeled_ext = 0;
        uint32_t limit = (1u << T);
        for (uint32_t mask = 0; mask < limit; ++mask) {
            bool ok = true;
            for (uint32_t qm : qmasks) {
                if (std::popcount(mask & qm) >= 3) { ok = false; break; }
            }
            if (!ok) continue;
            int e = std::popcount(mask);
            HGraph G(n);
            for (int ti = 0; ti < T; ++ti) {
                if ((mask >> ti) & 1u) {
                    auto [x, y, z] = triples[ti];
                    G.add_edge(x, y, z);
                }
            }
            iso_all.insert(G);
            if (e > max_e) {
                max_e = e;
                iso_ext = GraphSet{};
                iso_ext.insert(G);
                labeled_ext = 1;
            } else if (e == max_e) {
                iso_ext.insert(G);
                ++labeled_ext;
            }
        }
        type_cnt[n] = static_cast<int>(iso_all.size());
        ex_val[n] = max_e;
        ext_cnt[n] = static_cast<int>(iso_ext.size());
        HGraph Bn = build_Bn_small(n);
        uniq_is_Bn[n] = (ext_cnt[n] == 1 && are_isomorphic_simple(iso_ext.graphs[0], Bn));
        if (n == 6) all_F6 = std::move(iso_all);

        long long Un_num = 1LL * n * n * n - n;
        bool pass_n = check_turan_exact_n(n, ex_val[n], Un_num, 21, true, ext_cnt[n], uniq_is_Bn[n]);
        std::cout << "n=" << n << " (exhaustive): ex=" << ex_val[n]
                  << ", U(n)=" << Un_num << "/21, iso_total=" << type_cnt[n]
                  << ", iso_ext=" << ext_cnt[n] << ", labeled_ext=" << labeled_ext
                  << ", uniq_Bn=" << uniq_is_Bn[n] << ", ok=" << pass_n << "\n";
        if (!pass_n) record_fail("Exact bound/uniqueness failed at n=" + std::to_string(n));
    }

    std::cout << "Type counts k=0,2,4,6: " << type_cnt[0] << "," << type_cnt[2]
              << "," << type_cnt[4] << "," << type_cnt[6] << " (paper: 1,1,3,106)\n";
    if (type_cnt[0] != 1 || type_cnt[2] != 1 || type_cnt[4] != 3 || type_cnt[6] != 106) {
        record_fail("Type count mismatch for k in {0,2,4,6}");
    }

    // -------------------------------------------------------------------------
    // 4. Full proof of Claim 6.2 subclaim: W(F) <= 5/168 for ALL F in F_8
    // -------------------------------------------------------------------------
    // Proof: W(F) = 10*c5(F)/6720 = c5(F)/672. W(F) >= 5/168 <=> c5(F) >= 20.
    // By double counting:
    //   c5(F_8) >= 20 => max_v c5(F_8 - v) >= ceil(3*20/8) = 8,
    //   c5(F_7) >= 8  => max_u c5(F_7 - u) >= ceil(2*8/7)  = 3.
    int max_c5_8 = 0;
    int f6_c5_ge3 = 0;
    int f7_c5_ge8 = 0;
    uint64_t f8_checked_ext = 0;
    {
        GraphSet F7_high;
        for (const auto& G6 : all_F6.graphs) {
            int c6 = c5det.count_c5(G6);
            if (c6 < 3) continue;
            ++f6_c5_ge3;
            LinkExtender ext(G6);
            ext.run(0, 15, false, [&](const int* link, int lsz) {
                HGraph G7 = G6;
                G7.n = 7;
                for (int i = 0; i < lsz; ++i) {
                    G7.add_edge(ext.pair_u[link[i]], ext.pair_v[link[i]], 6);
                }
                int c7 = c6 + c5det.count_c5_with_last(G7);
                if (c7 >= 8) {
                    assert(is_K4minus_free(G7));
                    F7_high.insert(G7);
                }
            });
        }
        f7_c5_ge8 = static_cast<int>(F7_high.size());
        for (const auto& G7 : F7_high.graphs) {
            int c7 = c5det.count_c5(G7);
            LinkExtender ext(G7);
            ext.run(0, 21, false, [&](const int* link, int lsz) {
                HGraph G8 = G7;
                G8.n = 8;
                for (int i = 0; i < lsz; ++i) {
                    G8.add_edge(ext.pair_u[link[i]], ext.pair_v[link[i]], 7);
                }
                ++f8_checked_ext;
                int c8 = c7 + c5det.count_c5_with_last(G8);
                if (c8 > max_c5_8) {
                    assert(is_K4minus_free(G8));
                    max_c5_8 = c8;
                }
            });
        }
    }
    bool w_bound_ok = check_W_bound(max_c5_8, 5, 168);
    std::cout << "Claim 6.2 W(F)<=5/168 over ALL F_8: F6(c5>=3)=" << f6_c5_ge3
              << ", F7(c5>=8)=" << f7_c5_ge8 << ", F8_extensions=" << f8_checked_ext
              << ", max_c5=" << max_c5_8 << " (W_max=" << max_c5_8 << "/672), ok=" << w_bound_ok << "\n";
    if (!w_bound_ok || max_c5_8 != 20) {
        record_fail("Claim 6.2 W(F) <= 5/168 check failed");
    }

    // -------------------------------------------------------------------------
    // 5. Exact inductive ladder n = 7..13:
    //    S(6,8) -> S(7,14) -> S(8,21) -> S(9,31) -> S(10,44) -> S(11,60)
    //           -> S(12,80) -> S(13,103) (empty => ex(13) <= 102 < 104 = U(13))
    //    and averaging => ex(14) <= floor(14*102/11) = 129 < 130 = U(14).
    // -------------------------------------------------------------------------
    // Exact thresholds (verified by E_prev = E - floor(3*E/n)):
    //   n=7:  E=14 -> E_prev=8
    //   n=8:  E=21 -> E_prev=14
    //   n=9:  E=31 -> E_prev=21
    //   n=10: E=44 -> E_prev=31
    //   n=11: E=60 -> E_prev=44
    //   n=12: E=80 -> E_prev=60
    //   n=13: E=103 -> E_prev=80
    const int ladder_E[14] = {0, 0, 0, 0, 0, 0, 8, 14, 21, 31, 44, 60, 80, 103};

    GraphSet cur_set;
    for (const auto& G6 : all_F6.graphs) {
        if (G6.m_edges >= ladder_E[6]) cur_set.insert(G6);
    }
    std::cout << "Ladder seed S(6, " << ladder_E[6] << "): " << cur_set.size() << " graphs\n";

    int S13_103_count = 0;
    for (int n = 7; n <= 13; ++n) {
        int E = ladder_E[n];
        int req_prev = E - (3 * E) / n;
        assert(req_prev == ladder_E[n - 1]);

        GraphSet next_set;
        uint64_t total_nodes = 0;
        for (const auto& H : cur_set.graphs) {
            int d_min = std::max(0, E - H.m_edges);
            int d_max = (3 * H.m_edges) / (n - 3);
            if (d_min > d_max) continue;
            LinkExtender ext(H);
            ext.run(d_min, d_max, true, [&](const int* link, int lsz) {
                HGraph G = H;
                G.n = n;
                for (int i = 0; i < lsz; ++i) {
                    G.add_edge(ext.pair_u[link[i]], ext.pair_v[link[i]], n - 1);
                }
                assert(G.m_edges >= E);
                if (!is_K4minus_free(G)) {
                    record_fail("Internal error: generated non-K4--free graph");
                    return;
                }
                next_set.insert(G);
            });
            total_nodes += ext.nodes;
        }

        if (n <= 12) {
            int max_e = -1;
            int cnt_max = 0;
            int idx_max = -1;
            for (int i = 0; i < static_cast<int>(next_set.size()); ++i) {
                int e = next_set.graphs[i].m_edges;
                if (e > max_e) { max_e = e; cnt_max = 1; idx_max = i; }
                else if (e == max_e) { ++cnt_max; }
            }
            ex_val[n] = max_e;
            ext_cnt[n] = cnt_max;
            HGraph Bn = build_Bn_small(n);
            bool Bn_free = is_K4minus_free(Bn);
            uniq_is_Bn[n] = (cnt_max == 1 && are_isomorphic_simple(next_set.graphs[idx_max], Bn));

            long long Un_num = 1LL * n * n * n - n;
            bool pass_n = Bn_free && (Bn.m_edges <= max_e) &&
                          check_turan_exact_n(n, ex_val[n], Un_num, 21, true, ext_cnt[n], uniq_is_Bn[n]);
            std::cout << "n=" << n << " (S(" << n << "," << E << ")=" << next_set.size()
                      << ", nodes=" << total_nodes << "): ex=" << ex_val[n]
                      << ", |Bn|=" << Bn.m_edges << ", U(n)=" << Un_num << "/21"
                      << ", iso_ext=" << ext_cnt[n] << ", uniq_Bn=" << uniq_is_Bn[n]
                      << ", ok=" << pass_n << "\n";
            if (!pass_n) record_fail("Exact bound/uniqueness failed at n=" + std::to_string(n));
        } else {
            S13_103_count = static_cast<int>(next_set.size());
            int ex13_ub = (S13_103_count == 0) ? 102 : next_set.graphs[0].m_edges;
            for (const auto& G : next_set.graphs) ex13_ub = std::max(ex13_ub, G.m_edges);
            long long U13_num = 13LL * 13 * 13 - 13; // 2184 = 21 * 104
            bool pass_13 = check_turan_exact_n(13, ex13_ub, U13_num, 21, true, 0, false);

            // Deduce n=14 by vertex-deletion averaging: 11 * ex(14) <= 14 * ex(13)
            int ex14_ub = (14 * ex13_ub) / 11;
            long long U14_num = 14LL * 14 * 14 - 14; // 2730 = 21 * 130
            bool pass_14 = check_turan_exact_n(14, ex14_ub, U14_num, 21, true, 0, false);

            std::cout << "n=13 (S(13,103)=" << S13_103_count << ", nodes=" << total_nodes
                      << "): ex(13)<=" << ex13_ub << " < U(13)=" << (U13_num / 21)
                      << ", ok=" << pass_13 << "\n";
            std::cout << "n=14 (averaging from n=13): ex(14)<=" << ex14_ub
                      << " < U(14)=" << (U14_num / 21) << ", ok=" << pass_14 << "\n";
            if (!pass_13) record_fail("Upper bound failed at n=13");
            if (!pass_14) record_fail("Upper bound failed at n=14");
        }
        cur_set = std::move(next_set);
    }

    // Check against paper's Section 9.1 small-case table for n=3..12
    const int paper_ex[13]  = {0, 0, 0, 1, 2, 5, 10, 15, 22, 32, 44, 60, 80};
    const int paper_cnt[13] = {0, 1, 1, 1, 1, 1,  1,  1,  5,  6, 43,  1,  1};
    bool table_match = true;
    for (int n = 3; n <= 12; ++n) {
        if (ex_val[n] != paper_ex[n] || ext_cnt[n] != paper_cnt[n]) {
            table_match = false;
            record_fail("Table mismatch at n=" + std::to_string(n));
        }
    }
    std::cout << "Section 9.1 table match (n=3..12): " << table_match << "\n";

    // -------------------------------------------------------------------------
    // 6. Direct verification of Frankl-Furedi construction B_n (n=1, 6, 36; edge counts n<=216)
    // -------------------------------------------------------------------------
    BigHGraph B36 = build_Bn_big(36);
    bool B36_free = is_K4minus_free_big(B36);
    long long U36 = (36LL * 36 * 36 - 36) / 21; // 2220
    bool B36_tight = (B36.m_edges == U36);
    std::cout << "B_36 direct check: free=" << B36_free << ", edges=" << B36.m_edges
              << ", U(36)=" << U36 << ", tight=" << B36_tight << "\n";
    if (!B36_free || !B36_tight) record_fail("B_36 K4--freeness or tightness failed");

    bool Bn_bounds_216_ok = true;
    long long B216_edges = count_Bn_edges_exact(216);
    for (int n = 1; n <= 216; ++n) {
        long long bn = count_Bn_edges_exact(n);
        long long lo_lhs = 2LL * binom3(n);
        long long hi_rhs = 2LL * binom3(n + 1);
        if (lo_lhs > 7LL * bn || 7LL * bn > hi_rhs) Bn_bounds_216_ok = false;
        bool eq_upper = (7LL * bn == hi_rhs);
        if (eq_upper != is_power_of_6(n)) Bn_bounds_216_ok = false;
    }
    std::cout << "B_n exact bounds for n=1..216: ok=" << Bn_bounds_216_ok
              << ", |B_216|=" << B216_edges << ", U(216)=" << ((216LL*216*216 - 216)/21) << "\n";
    if (!Bn_bounds_216_ok) record_fail("B_n bounds/tightness failed for n=1..216");

    // -------------------------------------------------------------------------
    // 7. NEGATIVE CONTROLS (all must be REJECTED by the same checking functions)
    // -------------------------------------------------------------------------
    // Control 1: Shifted upper bound at n=6: U(6) - 1 = 9 (must be rejected since ex(6) = 10)
    bool ctrl1_accepted = check_turan_exact_n(6, ex_val[6], (6LL*6*6 - 6) - 21, 21, true, ext_cnt[6], uniq_is_Bn[6]);
    // Control 2: Shifted W(F) bound on F_8: 19/672 (must be rejected since max_c5 = 20)
    bool ctrl2_accepted = check_W_bound(max_c5_8, 19, 672);
    // Control 3: Corrupted H_6 (add edge {0,1,3}, 11 edges on 6 vertices): must fail K4--free check
    HGraph H6_corrupt = H6;
    H6_corrupt.add_edge(0, 1, 3);
    bool ctrl3_accepted = is_K4minus_free(H6_corrupt);

    bool all_controls_rejected = (!ctrl1_accepted && !ctrl2_accepted && !ctrl3_accepted);
    std::cout << "Negative controls: ctrl1(U(6)-1=9)=" << (ctrl1_accepted ? "ACCEPTED" : "REJECTED")
              << ", ctrl2(W<=19/672)=" << (ctrl2_accepted ? "ACCEPTED" : "REJECTED")
              << ", ctrl3(H6+{0,1,3})=" << (ctrl3_accepted ? "ACCEPTED" : "REJECTED") << "\n";

    auto t_end = std::chrono::steady_clock::now();
    double elapsed_s = std::chrono::duration<double>(t_end - t_start).count();
    std::cout << "Elapsed: " << elapsed_s << " s\n";

    // Final JSON summary line
    std::string result = all_ok ? "PART" : "FAILS";
    std::string control = all_controls_rejected ? "REJECTED" : "ACCEPTED";

    std::ostringstream nums;
    nums << "ex(1..12)=[";
    for (int n = 1; n <= 12; ++n) nums << (n > 1 ? "," : "") << ex_val[n];
    nums << "]; ext_iso(1..12)=[";
    for (int n = 1; n <= 12; ++n) nums << (n > 1 ? "," : "") << ext_cnt[n];
    nums << "]; ex(13)<=102<U(13)=104; ex(14)<=129<U(14)=130; |B_36|=U(36)="
         << B36.m_edges << "; |B_216|=U(216)=" << B216_edges
         << "; max_F8_c5=" << max_c5_8 << "(W_max=5/168); types(0,2,4,6)=("
         << type_cnt[0] << "," << type_cnt[2] << "," << type_cnt[4] << "," << type_cnt[6]
         << "); patterns=" << valid_patterns << "/" << unique_color_patterns
         << "; elapsed_s=" << elapsed_s;

    std::string checked =
        "Exact ex(n,K4-) <= (n^3-n)/21, strict inequality for non-powers of 6, and equality with unique extremal graph isomorphic to B_n at powers of 6 for n=1..12; "
        "strict upper bounds ex(13)<=102<104 and ex(14)<=129<130; "
        "K4--freeness and tightness of B_1, B_6, B_36 and edge-count bounds of B_n for n=1..216; "
        "full Claim 6.2 subclaim W(F)<=5/168 over all F_8; H6 properties, type counts (1,1,3,106), and C5 pattern counts (72,51).";

    std::string not_checked =
        "Upper bound and uniqueness for n>=15; asymptotic Turan density pi(K4-)=2/7 and stability; "
        "full rational flag-algebra SDP certificates of Computational Claims 5.1, 6.2 (SDP inequality), 7.2, and 8.4.";

    std::cout << "{\"result\": \"" << result
              << "\", \"checked\": \"" << json_escape(checked)
              << "\", \"not_checked\": \"" << json_escape(not_checked)
              << "\", \"control\": \"" << control
              << "\", \"numbers\": \"" << json_escape(nums.str()) << "\"}\n";
    return 0;
}
