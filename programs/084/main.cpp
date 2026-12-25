// Independent verification of finite computational pillars of:
// "A Three-Port Obstruction for the Erdos-Gyarfas Problem" (v0.6)
//
// Compile: g++ -O2 -std=c++20 -Wall -Wextra -o verify verify.cpp
// Run:     ./verify

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {

constexpr uint32_t make_mask_xy() {
    uint32_t m = 0;
    m |= (1u << 1);
    for (int i = 5; i <= 9; ++i) m |= (1u << i);
    for (int i = 13; i <= 25; ++i) m |= (1u << i);
    return m;
}

constexpr uint32_t make_mask_xr() {
    uint32_t m = 0;
    for (int i = 5; i <= 8; ++i) m |= (1u << i);
    for (int i = 13; i <= 24; ++i) m |= (1u << i);
    return m;
}

constexpr uint32_t MASK_XY = make_mask_xy();
constexpr uint32_t MASK_XR = make_mask_xr();

// ============================================================================
// PART 1: Proposition 1 - Seam-witness enumeration and exact mask derivation
// ============================================================================

struct Prop1Result {
    bool ok = false;
    int witnesses_xy = 0;
    int witnesses_xr = 0;
    int witnesses_yr = 0;
    uint32_t derived_xy = 0;
    uint32_t derived_xr = 0;
    uint32_t derived_yr = 0;
    bool neg_control_rejected = false;
};

void collect_simple_paths_dfs(int cur, int dst, int len, uint32_t vis,
                              const uint32_t* adj, std::vector<int>& lengths) {
    if (cur == dst) {
        lengths.push_back(len);
        return;
    }
    uint32_t nxt = adj[cur] & ~vis;
    while (nxt) {
        int v = std::countr_zero(nxt);
        nxt &= nxt - 1;
        collect_simple_paths_dfs(v, dst, len + 1, vis | (1u << v), adj, lengths);
    }
}

uint32_t mask_from_exterior_lengths(const std::vector<int>& ext_lens) {
    uint32_t allowed = 0;
    for (int L = 1; L <= 28; ++L) {
        bool ok = true;
        for (int w : ext_lens) {
            int cyc = L + w;
            if (cyc >= 4 && (cyc & (cyc - 1)) == 0) {
                ok = false;
                break;
            }
        }
        if (ok) allowed |= (1u << L);
    }
    return allowed;
}

Prop1Result verify_proposition_1() {
    // Vertices: 0=x, 1=y, 2=r, 3=a, 4=b, 5=z, 6=x', 7=y', 8=r'
    auto build_gadget = [](bool delete_xr_prime) {
        std::array<uint32_t, 9> adj{};
        auto add = [&](int u, int v) {
            adj[u] |= (1u << v);
            adj[v] |= (1u << u);
        };
        add(0, 3); // x-a
        add(1, 4); // y-b
        add(2, 8); // r-r'
        add(3, 5); // a-z
        add(4, 5); // b-z
        add(3, 6); // a-x'
        add(4, 7); // b-y'
        add(6, 7); // x'-y'
        add(7, 8); // y'-r'
        if (!delete_xr_prime) add(8, 6); // r'-x'
        return adj;
    };

    auto eval = [&](const std::array<uint32_t, 9>& adj,
                    std::vector<int>& lxy, std::vector<int>& lxr, std::vector<int>& lyr) {
        lxy.clear(); lxr.clear(); lyr.clear();
        collect_simple_paths_dfs(0, 1, 0, (1u << 0) | (1u << 2), adj.data(), lxy);
        collect_simple_paths_dfs(0, 2, 0, (1u << 0) | (1u << 1), adj.data(), lxr);
        collect_simple_paths_dfs(1, 2, 0, (1u << 1) | (1u << 0), adj.data(), lyr);
    };

    Prop1Result res;
    auto adj = build_gadget(false);
    std::vector<int> lxy, lxr, lyr;
    eval(adj, lxy, lxr, lyr);
    res.witnesses_xy = (int)lxy.size();
    res.witnesses_xr = (int)lxr.size();
    res.witnesses_yr = (int)lyr.size();
    res.derived_xy = mask_from_exterior_lengths(lxy);
    res.derived_xr = mask_from_exterior_lengths(lxr);
    res.derived_yr = mask_from_exterior_lengths(lyr);
    res.ok = (res.witnesses_xy == 3 && res.witnesses_xr == 4 && res.witnesses_yr == 4 &&
              res.derived_xy == MASK_XY && res.derived_xr == MASK_XR && res.derived_yr == MASK_XR);

    // Negative control: corrupt the triangle by deleting edge x'r'
    auto bad_adj = build_gadget(true);
    std::vector<int> bxy, bxr, byr;
    eval(bad_adj, bxy, bxr, byr);
    uint32_t bad_mask_xy = mask_from_exterior_lengths(bxy);
    res.neg_control_rejected = (bad_mask_xy != MASK_XY);
    return res;
}

// ============================================================================
// Common 32-vertex graph utilities (used in Parts 2 and 3)
// ============================================================================

struct Graph32 {
    int n = 0;
    uint32_t adj[32]{};

    void add_edge(int u, int v) {
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    void del_edge(int u, int v) {
        adj[u] &= ~(1u << v);
        adj[v] &= ~(1u << u);
    }
    bool has_edge(int u, int v) const {
        return (adj[u] >> v) & 1u;
    }
    int deg(int u) const {
        return std::popcount(adj[u]);
    }
};

Graph32 make_bare_anchor(int M, int total_n) {
    Graph32 g;
    g.n = total_n;
    for (int i = 0; i < M; ++i) g.add_edge(i, i + 1);
    return g;
}

bool paths_ok_32_dfs(int cur, int dst, int len, uint32_t vis,
                     uint32_t allowed, const uint32_t* adj) {
    if ((adj[cur] >> dst) & 1u) {
        int L = len + 1;
        if (L >= 32 || !((allowed >> L) & 1u)) return false;
    }
    uint32_t nxt = adj[cur] & ~vis;
    while (nxt) {
        int v = std::countr_zero(nxt);
        nxt &= nxt - 1;
        if (!paths_ok_32_dfs(v, dst, len + 1, vis | (1u << v), allowed, adj))
            return false;
    }
    return true;
}

bool paths_ok_32(int src, int dst, uint32_t allowed, const uint32_t* adj) {
    uint32_t vis = (1u << src) | (1u << dst);
    return paths_ok_32_dfs(src, dst, 0, vis, allowed, adj);
}

bool makes_c4_32(int u, int v, const uint32_t* adj) {
    uint32_t av = adj[v];
    uint32_t m = adj[u];
    while (m) {
        int a = std::countr_zero(m);
        m &= m - 1;
        if (adj[a] & av) return true;
    }
    return false;
}

bool path_exact_32_dfs(int cur, int dst, int depth, int target_len,
                       uint32_t vis, const uint32_t* adj) {
    if (depth == target_len - 2) {
        return (adj[cur] & adj[dst] & ~vis) != 0;
    }
    uint32_t nxt = adj[cur] & ~vis;
    while (nxt) {
        int v = std::countr_zero(nxt);
        nxt &= nxt - 1;
        if (path_exact_32_dfs(v, dst, depth + 1, target_len, vis | (1u << v), adj))
            return true;
    }
    return false;
}

bool creates_exact_cycle_on_add(int u, int v, int cyc_len, const uint32_t* adj) {
    uint32_t vis = (1u << u) | (1u << v);
    if ((adj[u] & ~vis) == 0 || (adj[v] & ~vis) == 0) return false;
    return path_exact_32_dfs(u, v, 0, cyc_len - 1, vis, adj);
}

bool bad_cycle_from_s_dfs(int s, int cur, int depth, uint32_t vis,
                          uint32_t higher, const uint32_t* adj) {
    if (depth == 3) {
        if ((adj[cur] >> s) & 1u) return true; // C4
    } else if (depth == 7) {
        if ((adj[cur] >> s) & 1u) return true; // C8
    } else if (depth == 14) {
        if (adj[cur] & adj[s] & higher & ~vis) return true; // C16
        return false;
    }
    uint32_t nxt = adj[cur] & higher & ~vis;
    while (nxt) {
        int v = std::countr_zero(nxt);
        nxt &= nxt - 1;
        if (bad_cycle_from_s_dfs(s, v, depth + 1, vis | (1u << v), higher, adj))
            return true;
    }
    return false;
}

bool has_bad_cycle_32(const Graph32& g) {
    for (int s = 0; s < g.n; ++s) {
        uint32_t higher = ~((1u << (s + 1)) - 1u);
        if (std::popcount(g.adj[s] & higher) < 2) continue;
        if (bad_cycle_from_s_dfs(s, s, 0, 1u << s, higher, g.adj))
            return true;
    }
    return false;
}

bool creates_bad_cycle_on_add(int u, int v, const uint32_t* adj) {
    if (makes_c4_32(u, v, adj)) return true;
    if (creates_exact_cycle_on_add(u, v, 8, adj)) return true;
    if (creates_exact_cycle_on_add(u, v, 16, adj)) return true;
    return false;
}

bool is_legal_anchor_partial(const Graph32& g) {
    if (g.deg(0) > 2 || g.deg(8) > 2 || g.deg(16) > 2) return false;
    if (!paths_ok_32(0, 16, MASK_XY, g.adj)) return false;
    if (!paths_ok_32(0, 8, MASK_XR, g.adj)) return false;
    if (!paths_ok_32(8, 16, MASK_XR, g.adj)) return false;
    if (has_bad_cycle_32(g)) return false;
    return true;
}

// ============================================================================
// PART 2: Theorem 1 - Complete On-Anchor Length-16 Exclusion (Section 3)
// ============================================================================

uint32_t canon_small_graph(int n, const uint8_t adj[6]) {
    std::array<int, 6> p{};
    for (int i = 0; i < n; ++i) p[i] = i;
    uint32_t best = UINT32_MAX;
    do {
        uint32_t code = 0;
        int bit = 0;
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if ((adj[p[i]] >> p[j]) & 1u) code |= (1u << bit);
                ++bit;
            }
        }
        if (code < best) best = code;
    } while (std::next_permutation(p.begin(), p.begin() + n));
    return best;
}

bool small_has_c4(int n, const uint8_t adj[6]) {
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (std::popcount(static_cast<unsigned>(adj[u] & adj[v])) >= 2)
                return true;
        }
    }
    return false;
}

std::vector<std::array<uint8_t, 6>> gen_connected_c4_free(int target_n) {
    std::vector<std::array<uint8_t, 6>> cur(1);
    cur[0].fill(0);
    for (int n = 2; n <= target_n; ++n) {
        std::set<uint32_t> seen;
        std::vector<std::array<uint8_t, 6>> nxt;
        int lim = (1 << (n - 1));
        for (const auto& g : cur) {
            for (int mask = 1; mask < lim; ++mask) {
                auto h = g;
                h[n - 1] = static_cast<uint8_t>(mask);
                for (int i = 0; i < n - 1; ++i) {
                    if ((mask >> i) & 1) h[i] |= static_cast<uint8_t>(1u << (n - 1));
                }
                if (small_has_c4(n, h.data())) continue;
                uint32_t c = canon_small_graph(n, h.data());
                if (seen.insert(c).second) nxt.push_back(h);
            }
        }
        cur.swap(nxt);
    }
    return cur;
}

// Free tree generation via leaf insertion + simultaneous bitmask leaf-peeling
// to Jordan center/bicenter + canonical rooted AHU parenthesis code
struct Tree {
    int n = 0;
    std::array<uint16_t, 12> adj{};
};

std::string ahu_code(int u, int parent, const Tree& t) {
    std::vector<std::string> sub;
    uint16_t m = t.adj[u];
    while (m) {
        int v = std::countr_zero(m);
        m &= static_cast<uint16_t>(m - 1);
        if (v == parent) continue;
        sub.push_back(ahu_code(v, u, t));
    }
    std::sort(sub.begin(), sub.end());
    std::string out = "(";
    for (const auto& s : sub) out += s;
    out += ")";
    return out;
}

std::string canon_tree(const Tree& t) {
    if (t.n == 1) return "()";
    if (t.n == 2) return "(())";
    uint16_t alive = static_cast<uint16_t>((1u << t.n) - 1u);
    while (std::popcount(alive) > 2) {
        uint16_t remove = 0;
        for (int i = 0; i < t.n; ++i) {
            if (((alive >> i) & 1u) &&
                std::popcount(static_cast<uint16_t>(t.adj[i] & alive)) <= 1) {
                remove |= static_cast<uint16_t>(1u << i);
            }
        }
        alive &= static_cast<uint16_t>(~remove);
    }
    std::string best;
    uint16_t m = alive;
    while (m) {
        int c = std::countr_zero(m);
        m &= static_cast<uint16_t>(m - 1);
        std::string code = ahu_code(c, -1, t);
        if (best.empty() || code < best) best = std::move(code);
    }
    return best;
}

std::vector<Tree> gen_free_trees(int target_n, std::vector<int>& counts_out) {
    counts_out.clear();
    Tree t1;
    t1.n = 1;
    std::vector<Tree> cur = {t1};
    counts_out.push_back(1);
    for (int n = 2; n <= target_n; ++n) {
        std::set<std::string> seen;
        std::vector<Tree> nxt;
        for (const auto& t : cur) {
            for (int p = 0; p < n - 1; ++p) {
                Tree nt = t;
                nt.n = n;
                nt.adj[p] |= static_cast<uint16_t>(1u << (n - 1));
                nt.adj[n - 1] = static_cast<uint16_t>(1u << p);
                std::string code = canon_tree(nt);
                if (seen.insert(code).second) nxt.push_back(nt);
            }
        }
        cur.swap(nxt);
        counts_out.push_back((int)cur.size());
    }
    return cur;
}

// Exact coloring-bounded max-clique (Tomita MCQ) on 168-vertex graph (14 * 12)
struct Bit168 {
    uint64_t w[3]{};
    bool empty() const { return (w[0] | w[1] | w[2]) == 0; }
    void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    void reset(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    int popcount() const {
        return std::popcount(w[0]) + std::popcount(w[1]) + std::popcount(w[2]);
    }
    int first() const {
        if (w[0]) return std::countr_zero(w[0]);
        if (w[1]) return 64 + std::countr_zero(w[1]);
        if (w[2]) return 128 + std::countr_zero(w[2]);
        return -1;
    }
    Bit168 operator&(const Bit168& o) const {
        return {{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2]}};
    }
    Bit168 andnot(const Bit168& o) const {
        return {{w[0] & ~o.w[0], w[1] & ~o.w[1], w[2] & ~o.w[2]}};
    }
};

void mcq_dfs(Bit168 P, int cur_sz, const Bit168 adj[168], int& best) {
    if (P.empty()) {
        if (cur_sz > best) best = cur_sz;
        return;
    }
    int order[168];
    int col[168];
    int cnt = 0;
    int c = 0;
    Bit168 uncolored = P;
    while (!uncolored.empty()) {
        ++c;
        Bit168 avail = uncolored;
        while (!avail.empty()) {
            int v = avail.first();
            order[cnt] = v;
            col[cnt] = c;
            ++cnt;
            uncolored.reset(v);
            avail.reset(v);
            avail = avail.andnot(adj[v]);
        }
    }
    for (int i = cnt - 1; i >= 0; --i) {
        if (cur_sz + col[i] <= best) return;
        int v = order[i];
        P.reset(v);
        mcq_dfs(P & adj[v], cur_sz + 1, adj, best);
    }
}

struct Thm1Result {
    bool ok = false;
    std::array<int, 4> chord_counts{};
    int single_pairs = 0;
    int two_vtx_survivors = 0;
    int two_vtx_ext_survivors = 0;
    int two_plus_ten_survivors = 0;
    int singleton_survivors = 0;
    int two_order2_survivors = 0;
    std::array<int, 4> detached_domains{};
    std::array<int, 4> detached_survivors{};
    std::vector<int> tree_counts;
    std::array<int, 15> clique_hist{};
    bool neg_control_rejected = false;
};

Thm1Result verify_theorem_1() {
    Thm1Result res;

    // 2A. Anchor chord sets of sizes 1..4
    std::vector<std::pair<int, int>> single_chords;
    for (int i = 0; i <= 16; ++i) {
        for (int j = i + 2; j <= 16; ++j) {
            Graph32 g = make_bare_anchor(16, 17);
            g.add_edge(i, j);
            if (is_legal_anchor_partial(g)) single_chords.push_back({i, j});
        }
    }
    {
        Graph32 g = make_bare_anchor(16, 17);
        auto dfs_chords = [&](auto&& self, int start, int depth) -> void {
            if (depth >= 1) res.chord_counts[depth - 1]++;
            if (depth == 4) return;
            for (int idx = start; idx < (int)single_chords.size(); ++idx) {
                auto [u, v] = single_chords[idx];
                g.add_edge(u, v);
                if (is_legal_anchor_partial(g)) {
                    self(self, idx + 1, depth + 1);
                }
                g.del_edge(u, v);
            }
        };
        dfs_chords(dfs_chords, 0, 0);
    }

    // 2B. Lemma 1: Two-vertex detached component
    std::vector<std::pair<int, int>> spoke_pairs;
    for (int i = 0; i <= 16; ++i) {
        for (int j = i + 1; j <= 16; ++j) {
            Graph32 g = make_bare_anchor(16, 18);
            g.add_edge(17, i);
            g.add_edge(17, j);
            if (is_legal_anchor_partial(g)) spoke_pairs.push_back({i, j});
        }
    }
    res.single_pairs = (int)spoke_pairs.size();

    using Pattern = std::pair<std::pair<int, int>, std::pair<int, int>>;
    std::vector<Pattern> survivors_2;
    for (int a = 0; a < (int)spoke_pairs.size(); ++a) {
        for (int b = a; b < (int)spoke_pairs.size(); ++b) {
            Graph32 g = make_bare_anchor(16, 19);
            g.add_edge(17, 18);
            g.add_edge(17, spoke_pairs[a].first);
            g.add_edge(17, spoke_pairs[a].second);
            g.add_edge(18, spoke_pairs[b].first);
            g.add_edge(18, spoke_pairs[b].second);
            if (is_legal_anchor_partial(g)) {
                survivors_2.push_back({spoke_pairs[a], spoke_pairs[b]});
            }
        }
    }
    res.two_vtx_survivors = (int)survivors_2.size();

    for (const auto& pat : survivors_2) {
        Graph32 base = make_bare_anchor(16, 19);
        base.add_edge(17, 18);
        base.add_edge(17, pat.first.first);
        base.add_edge(17, pat.first.second);
        base.add_edge(18, pat.second.first);
        base.add_edge(18, pat.second.second);
        for (int i = 0; i <= 16; ++i) {
            for (int j = i + 2; j <= 16; ++j) {
                Graph32 g = base;
                g.add_edge(i, j);
                if (is_legal_anchor_partial(g)) ++res.two_vtx_ext_survivors;
            }
        }
        for (int ext : {17, 18}) {
            for (int a = 0; a <= 16; ++a) {
                if (base.has_edge(ext, a)) continue;
                Graph32 g = base;
                g.add_edge(ext, a);
                if (is_legal_anchor_partial(g)) ++res.two_vtx_ext_survivors;
            }
        }
    }

    // 2C. Partition 2+10: both canonical Lemma-1 patterns + ear(2,9) of length 2..11
    // (and reflected patterns + ear(7,14) of length 2..11)
    const std::array<std::tuple<Pattern, int, int>, 4> two_ten_cases = {{
        {{{0, 3}, {3, 6}}, 2, 9},
        {{{1, 4}, {4, 7}}, 2, 9},
        {{{9, 12}, {12, 15}}, 7, 14},
        {{{10, 13}, {13, 16}}, 7, 14}
    }};
    for (const auto& [pat, e_u, e_v] : two_ten_cases) {
        for (int ell = 0; ell <= 9; ++ell) {
            int interior = ell + 1;
            Graph32 g = make_bare_anchor(16, 19 + interior);
            g.add_edge(17, 18);
            g.add_edge(17, pat.first.first);
            g.add_edge(17, pat.first.second);
            g.add_edge(18, pat.second.first);
            g.add_edge(18, pat.second.second);
            int prev = e_u;
            for (int k = 0; k < interior; ++k) {
                int nv = 19 + k;
                g.add_edge(prev, nv);
                prev = nv;
            }
            g.add_edge(prev, e_v);
            if (is_legal_anchor_partial(g)) ++res.two_plus_ten_survivors;
        }
    }

    // 2D. Detached singleton (1+11) and two order-2 components
    for (int a = 0; a <= 16; ++a) {
        for (int b = a + 1; b <= 16; ++b) {
            for (int c = b + 1; c <= 16; ++c) {
                Graph32 g = make_bare_anchor(16, 18);
                g.add_edge(17, a);
                g.add_edge(17, b);
                g.add_edge(17, c);
                if (is_legal_anchor_partial(g)) ++res.singleton_survivors;
            }
        }
    }
    for (int i = 0; i < (int)survivors_2.size(); ++i) {
        for (int j = i; j < (int)survivors_2.size(); ++j) {
            Graph32 g = make_bare_anchor(16, 21);
            g.add_edge(17, 18);
            g.add_edge(17, survivors_2[i].first.first);
            g.add_edge(17, survivors_2[i].first.second);
            g.add_edge(18, survivors_2[i].second.first);
            g.add_edge(18, survivors_2[i].second.second);
            g.add_edge(19, 20);
            g.add_edge(19, survivors_2[j].first.first);
            g.add_edge(19, survivors_2[j].first.second);
            g.add_edge(20, survivors_2[j].second.first);
            g.add_edge(20, survivors_2[j].second.second);
            if (is_legal_anchor_partial(g)) ++res.two_order2_survivors;
        }
    }

    // 2E. Detached components of orders 3..6
    for (int ord = 3; ord <= 6; ++ord) {
        auto graphs = gen_connected_c4_free(ord);
        res.detached_domains[ord - 3] = (int)graphs.size();
        int surv = 0;
        for (const auto& H : graphs) {
            std::array<int, 6> def{};
            std::vector<int> active;
            for (int u = 0; u < ord; ++u) {
                int dh = std::popcount(static_cast<unsigned>(H[u]));
                def[u] = std::max(0, 3 - dh);
                if (def[u] > 0) active.push_back(u);
            }
            std::vector<int> order;
            std::vector<bool> used(ord, false);
            while (order.size() < active.size()) {
                int pick = -1;
                int best_score = 1000000;
                for (int u : active) {
                    if (used[u]) continue;
                    int dist = 0;
                    if (!order.empty()) {
                        std::array<int, 6> d;
                        d.fill(-1);
                        std::vector<int> q = {u};
                        d[u] = 0;
                        dist = 99;
                        for (size_t qi = 0; qi < q.size(); ++qi) {
                            int x = q[qi];
                            if (used[x]) { dist = d[x]; break; }
                            for (int y = 0; y < ord; ++y) {
                                if (((H[x] >> y) & 1) && d[y] == -1) {
                                    d[y] = d[x] + 1;
                                    q.push_back(y);
                                }
                            }
                        }
                    }
                    int score = dist * 10 - def[u];
                    if (score < best_score) {
                        best_score = score;
                        pick = u;
                    }
                }
                used[pick] = true;
                order.push_back(pick);
            }

            Graph32 g = make_bare_anchor(16, 17 + ord);
            for (int u = 0; u < ord; ++u) {
                for (int v = u + 1; v < ord; ++v) {
                    if ((H[u] >> v) & 1) g.add_edge(17 + u, 17 + v);
                }
            }

            auto assign_dfs = [&](auto&& self, size_t idx) -> void {
                if (idx == order.size()) {
                    ++surv;
                    return;
                }
                int u = order[idx];
                int gu = 17 + u;
                if (def[u] == 1) {
                    for (int a = 0; a <= 16; ++a) {
                        if (a == 8) continue;
                        if ((a == 0 || a == 16) && g.deg(a) >= 2) continue;
                        if (creates_bad_cycle_on_add(gu, a, g.adj)) continue;
                        g.add_edge(gu, a);
                        if (paths_ok_32(0, 16, MASK_XY, g.adj) &&
                            paths_ok_32(0, 8, MASK_XR, g.adj) &&
                            paths_ok_32(8, 16, MASK_XR, g.adj)) {
                            self(self, idx + 1);
                        }
                        g.del_edge(gu, a);
                    }
                } else {
                    for (const auto& pr : spoke_pairs) {
                        int a = pr.first, b = pr.second;
                        if ((a == 0 || a == 16) && g.deg(a) >= 2) continue;
                        if ((b == 0 || b == 16) && g.deg(b) >= 2) continue;
                        if (creates_bad_cycle_on_add(gu, a, g.adj)) continue;
                        g.add_edge(gu, a);
                        if (!creates_bad_cycle_on_add(gu, b, g.adj)) {
                            g.add_edge(gu, b);
                            if (paths_ok_32(0, 16, MASK_XY, g.adj) &&
                                paths_ok_32(0, 8, MASK_XR, g.adj) &&
                                paths_ok_32(8, 16, MASK_XR, g.adj)) {
                                self(self, idx + 1);
                            }
                            g.del_edge(gu, b);
                        }
                        g.del_edge(gu, a);
                    }
                }
            };
            assign_dfs(assign_dfs, 0);
        }
        res.detached_survivors[ord - 3] = surv;
    }

    // 2F. Connected exterior: all 551 free trees on 12 vertices
    auto trees = gen_free_trees(12, res.tree_counts);

    constexpr std::array<int, 14> ORD = {1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15};
    bool ear_ok[14][14][14]{};
    bool ear_ok_no_path_masks[14][14][14]{};
    for (int i = 0; i < 14; ++i) {
        for (int j = i + 1; j < 14; ++j) {
            for (int e = 2; e <= 13; ++e) {
                int interior = e - 1;
                Graph32 g = make_bare_anchor(16, 17 + interior);
                int prev = ORD[i];
                for (int k = 0; k < interior; ++k) {
                    int nv = 17 + k;
                    g.add_edge(prev, nv);
                    prev = nv;
                }
                g.add_edge(prev, ORD[j]);
                bool ok_full = is_legal_anchor_partial(g);
                bool ok_cyc = !has_bad_cycle_32(g);
                ear_ok[i][j][e] = ear_ok[j][i][e] = ok_full;
                ear_ok_no_path_masks[i][j][e] = ear_ok_no_path_masks[j][i][e] = ok_cyc;
            }
        }
    }

    auto tree_max_clique = [&](const Tree& t, const bool table[14][14][14]) {
        int dist[12][12];
        for (int s = 0; s < 12; ++s) {
            for (int v = 0; v < 12; ++v) dist[s][v] = -1;
            int q[12], qh = 0, qt = 0;
            q[qt++] = s;
            dist[s][s] = 0;
            while (qh < qt) {
                int u = q[qh++];
                uint16_t m = t.adj[u];
                while (m) {
                    int v = std::countr_zero(m);
                    m &= static_cast<uint16_t>(m - 1);
                    if (dist[s][v] == -1) {
                        dist[s][v] = dist[s][u] + 1;
                        q[qt++] = v;
                    }
                }
            }
        }
        Bit168 raw_adj[168]{};
        for (int p1 = 0; p1 < 14; ++p1) {
            for (int u1 = 0; u1 < 12; ++u1) {
                int id1 = p1 * 12 + u1;
                for (int p2 = p1 + 1; p2 < 14; ++p2) {
                    for (int u2 = 0; u2 < 12; ++u2) {
                        int e = dist[u1][u2] + 2;
                        if (table[p1][p2][e]) {
                            int id2 = p2 * 12 + u2;
                            raw_adj[id1].set(id2);
                            raw_adj[id2].set(id1);
                        }
                    }
                }
            }
        }
        std::array<int, 168> perm{};
        std::iota(perm.begin(), perm.end(), 0);
        std::sort(perm.begin(), perm.end(), [&](int a, int b) {
            return raw_adj[a].popcount() > raw_adj[b].popcount();
        });
        Bit168 adj[168]{};
        for (int i = 0; i < 168; ++i) {
            for (int j = i + 1; j < 168; ++j) {
                if (raw_adj[perm[i]].test(perm[j])) {
                    adj[i].set(j);
                    adj[j].set(i);
                }
            }
        }
        Bit168 all_v;
        all_v.w[0] = ~0ULL;
        all_v.w[1] = ~0ULL;
        all_v.w[2] = (1ULL << 40) - 1ULL;
        int best = 0;
        mcq_dfs(all_v, 0, adj, best);
        return best;
    };

    for (const auto& t : trees) {
        int om = tree_max_clique(t, ear_ok);
        res.clique_hist[om]++;
    }

    bool pat_match = (res.two_vtx_survivors == 4);
    if (pat_match) {
        std::set<Pattern> got(survivors_2.begin(), survivors_2.end());
        std::set<Pattern> expected = {
            {{0, 3}, {3, 6}}, {{1, 4}, {4, 7}},
            {{9, 12}, {12, 15}}, {{10, 13}, {13, 16}}
        };
        pat_match = (got == expected);
    }

    const std::vector<int> expected_tree_counts = {1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551};
    int cliques_ge_8 = 0;
    for (int k = 8; k <= 14; ++k) cliques_ge_8 += res.clique_hist[k];

    res.ok = (res.chord_counts == std::array<int, 4>{26, 82, 134, 0}) &&
             (res.single_pairs == 40) &&
             pat_match &&
             (res.two_vtx_ext_survivors == 0) &&
             (res.two_plus_ten_survivors == 0) &&
             (res.singleton_survivors == 0) &&
             (res.two_order2_survivors == 0) &&
             (res.detached_domains == std::array<int, 4>{2, 3, 8, 19}) &&
             (res.detached_survivors == std::array<int, 4>{0, 0, 0, 0}) &&
             (res.tree_counts == expected_tree_counts) &&
             (res.clique_hist[3] == 1 && res.clique_hist[4] == 135 &&
              res.clique_hist[5] == 327 && res.clique_hist[6] == 86 &&
              res.clique_hist[7] == 2 && cliques_ge_8 == 0);

    // Negative controls for Theorem 1:
    Graph32 legal_g = make_bare_anchor(16, 17);
    legal_g.add_edge(0, 2);
    Graph32 bad_deg = legal_g;
    bad_deg.add_edge(0, 4); // deg(0) == 3
    Graph32 bad_path = make_bare_anchor(16, 17);
    bad_path.add_edge(0, 16); // xr path length 9
    Graph32 bad_cyc = make_bare_anchor(16, 17);
    bad_cyc.add_edge(1, 4); // C4: 1-2-3-4-1
    bool planted_ok = is_legal_anchor_partial(legal_g) &&
                      !is_legal_anchor_partial(bad_deg) &&
                      !is_legal_anchor_partial(bad_path) &&
                      !is_legal_anchor_partial(bad_cyc);
    int corrupted_omega = tree_max_clique(trees[0], ear_ok_no_path_masks);
    res.neg_control_rejected = planted_ok && (corrupted_omega >= 8);
    return res;
}

// ============================================================================
// PART 3: Section 4 - Geodesic Exclusions for M=14 (no xy), M=15 (no xy),
//         and Longer Alternate Anchor M=17 (with xy)
// ============================================================================

struct GeodesicCompleter {
    int M = 0;
    int r_vtx = 0;
    uint32_t mask_xy = 0;
    bool relaxed_c4_only = false;
    bool stop_on_first = false;

    uint64_t nodes = 0;
    uint64_t survivors = 0;
    Graph32 witness{};

    bool is_edge_ok(Graph32& g, int u, int v, const uint32_t forbid[32]) const {
        if (u == v || g.has_edge(u, v) || ((forbid[u] >> v) & 1u)) return false;
        if (u == r_vtx && g.deg(u) >= 2) return false;
        if (v == r_vtx && g.deg(v) >= 2) return false;
        if (makes_c4_32(u, v, g.adj)) return false;
        if (relaxed_c4_only) return true;
        if (creates_exact_cycle_on_add(u, v, 8, g.adj)) return false;
        g.add_edge(u, v);
        bool paths_good = paths_ok_32(0, M, mask_xy, g.adj) &&
                          paths_ok_32(0, r_vtx, MASK_XR, g.adj) &&
                          paths_ok_32(M, r_vtx, MASK_XR, g.adj);
        g.del_edge(u, v);
        if (!paths_good) return false;
        if (creates_exact_cycle_on_add(u, v, 16, g.adj)) return false;
        return true;
    }

    void dfs(Graph32& g, uint32_t forbid[32]) {
        if (stop_on_first && survivors > 0) return;
        ++nodes;

        int ext_start = M + 1;
        int best_u = -1;
        int best_need = 0;
        int best_slack = 1000;
        int best_cnt = 1000;

        // Collect deficient vertices and compute admissible edges symmetrically
        int def_vtx[20], def_need[20], n_def = 0;
        for (int u = ext_start; u < 29; ++u) {
            int targ = (u == r_vtx) ? 2 : 3;
            int d = g.deg(u);
            if (d < targ) {
                def_vtx[n_def] = u;
                def_need[n_def] = targ - d;
                ++n_def;
            }
        }
        if (n_def == 0) {
            if (r_vtx <= M || g.deg(r_vtx) == 2) {
                ++survivors;
                witness = g;
            }
            return;
        }

        // Cache admissibility for pairs with at least one deficient endpoint
        int8_t adm_cache[32][32];
        for (int i = ext_start; i < 29; ++i)
            for (int j = ext_start; j < 29; ++j)
                adm_cache[i][j] = -1;

        uint32_t best_cands_mask = 0;
        for (int i = 0; i < n_def; ++i) {
            int u = def_vtx[i];
            int need = def_need[i];
            uint32_t cmask = 0;
            int cnt = 0;
            for (int v = ext_start; v < 29; ++v) {
                if (v == u) continue;
                int8_t cached = adm_cache[u][v];
                if (cached == -1) {
                    bool ok = is_edge_ok(g, u, v, forbid);
                    cached = ok ? 1 : 0;
                    adm_cache[u][v] = adm_cache[v][u] = cached;
                }
                if (cached == 1) {
                    cmask |= (1u << v);
                    ++cnt;
                }
            }
            if (cnt < need) return; // Immediate dead end
            int slack = cnt - need;
            if (slack < best_slack || (slack == best_slack && cnt < best_cnt)) {
                best_slack = slack;
                best_cnt = cnt;
                best_u = u;
                best_need = need;
                best_cands_mask = cmask;
            }
        }

        struct CandInfo {
            int v;
            uint32_t adj_key;
            uint32_t forb_key;
            bool is_r;
        };
        std::vector<CandInfo> cands;
        cands.reserve(best_cnt);
        for (uint32_t m = best_cands_mask; m; m &= m - 1) {
            int v = std::countr_zero(m);
            cands.push_back({v, g.adj[v], forbid[v], v == r_vtx});
        }
        std::sort(cands.begin(), cands.end(), [](const CandInfo& a, const CandInfo& b) {
            return std::tie(a.is_r, a.adj_key, a.forb_key, a.v) <
                   std::tie(b.is_r, b.adj_key, b.forb_key, b.v);
        });

        int m = (int)cands.size();
        std::vector<int> newly_forbidden;
        newly_forbidden.reserve(m);
        for (int k = 0; k < m; ++k) {
            int v = cands[k].v;
            bool is_dup = (k > 0 && !cands[k].is_r && !cands[k - 1].is_r &&
                           cands[k].adj_key == cands[k - 1].adj_key &&
                           cands[k].forb_key == cands[k - 1].forb_key);
            if (!is_dup) {
                if (m - k < best_need) break;
                g.add_edge(best_u, v);
                dfs(g, forbid);
                g.del_edge(best_u, v);
                if (stop_on_first && survivors > 0) break;
            }
            forbid[best_u] |= (1u << v);
            forbid[v] |= (1u << best_u);
            newly_forbidden.push_back(v);
        }
        for (int v : newly_forbidden) {
            forbid[best_u] &= ~(1u << v);
            forbid[v] &= ~(1u << best_u);
        }
    }

    void run(Graph32 g, int order_M, int port_r, uint32_t allowed_xy,
             bool c4_only = false, bool stop_first = false) {
        M = order_M;
        r_vtx = port_r;
        mask_xy = allowed_xy;
        relaxed_c4_only = c4_only;
        stop_on_first = stop_first;
        if (!c4_only) {
            if (g.deg(0) > 2 || g.deg(M) > 2 || g.deg(r_vtx) > 2) return;
            if (has_bad_cycle_32(g)) return;
            if (!paths_ok_32(0, M, mask_xy, g.adj)) return;
            if (!paths_ok_32(0, r_vtx, MASK_XR, g.adj)) return;
            if (!paths_ok_32(M, r_vtx, MASK_XR, g.adj)) return;
        }
        uint32_t forbid[32]{};
        dfs(g, forbid);
    }
};

struct Sec4Result {
    bool ok = false;
    int m14_cells = 0;
    uint64_t m14_configs = 0;
    uint64_t m14_nodes = 0;
    uint64_t m14_survivors = 0;
    bool m15_counting_ok = false;
    int m17_on_anchor_r_legal = 0;
    uint64_t m17_configs = 0;
    uint64_t m17_nodes = 0;
    uint64_t m17_survivors = 0;
    bool neg_control_rejected = false;
};

bool is_true_contract_graph(const Graph32& g, int x, int y, int r) {
    if (g.n != 29) return false;
    if (g.deg(x) != 2 || g.deg(y) != 2 || g.deg(r) != 2) return false;
    for (int v = 0; v < 29; ++v) {
        if (v == x || v == y || v == r) continue;
        if (g.deg(v) < 3) return false;
    }
    if (has_bad_cycle_32(g)) return false;
    if (!paths_ok_32(x, y, MASK_XY, g.adj)) return false;
    if (!paths_ok_32(x, r, MASK_XR, g.adj)) return false;
    if (!paths_ok_32(y, r, MASK_XR, g.adj)) return false;
    return true;
}

Sec4Result verify_section_4_geodesics() {
    Sec4Result res;
    constexpr uint32_t MASK_XY_M14 = MASK_XY & ~((1u << 14) - 1u) & ~(1u << 16);
    constexpr uint32_t MASK_XY_M17 = (1u << 1) | (MASK_XY & ~((1u << 17) - 1u));

    // 3A. Proposition 2: M = 14 without xy, all 6 cells: r in {ext, 6, 7}, p in {0, 1}
    GeodesicCompleter comp14;
    // Cell (ext, p=0): impossible since 15 anchor positions need contact and only 14 exterior vertices exist
    ++res.m14_cells;

    // Cell (ext, p=1): 1 double at (s, s+1) for s in 0..13, 13 singles covering rest, 0 unattached
    ++res.m14_cells;
    for (int s = 0; s <= 13; ++s) {
        Graph32 base = make_bare_anchor(14, 29);
        int ev = 15;
        base.add_edge(ev, s);
        base.add_edge(ev, s + 1);
        ++ev;
        for (int a = 0; a <= 14; ++a) {
            if (a == s || a == s + 1) continue;
            base.add_edge(ev++, a);
        }
        for (int r_vtx = 15; r_vtx < 29; ++r_vtx) {
            ++res.m14_configs;
            comp14.run(base, 14, r_vtx, MASK_XY_M14);
        }
    }

    // Cells (r in {6, 7}, p in {0, 1})
    for (int r_pos : {6, 7}) {
        // p = 0: 14 singles covering 0..14 \ {r_pos}
        ++res.m14_cells;
        {
            Graph32 g = make_bare_anchor(14, 29);
            int ev = 15;
            for (int a = 0; a <= 14; ++a) {
                if (a == r_pos) continue;
                g.add_edge(ev++, a);
            }
            ++res.m14_configs;
            comp14.run(g, 14, r_pos, MASK_XY_M14);
        }

        // p = 1: 1 double at (s, s+1) avoiding r_pos, 12 singles covering remaining 12 positions,
        // and 14th exterior vertex either unattached (z0=1) or duplicating an ordinary position in {1..13}\{r_pos}
        ++res.m14_cells;
        for (int s = 0; s <= 13; ++s) {
            if (s == r_pos || s + 1 == r_pos) continue;
            Graph32 base = make_bare_anchor(14, 29);
            int ev = 15;
            base.add_edge(ev, s);
            base.add_edge(ev, s + 1);
            ++ev;
            for (int a = 0; a <= 14; ++a) {
                if (a == r_pos || a == s || a == s + 1) continue;
                base.add_edge(ev++, a);
            }
            // ev == 28: unattached
            ++res.m14_configs;
            comp14.run(base, 14, r_pos, MASK_XY_M14);
            // ev == 28: duplicate single at ordinary position dup in {1..13} \ {r_pos}
            for (int dup = 1; dup <= 13; ++dup) {
                if (dup == r_pos) continue;
                Graph32 g = base;
                g.add_edge(28, dup);
                ++res.m14_configs;
                comp14.run(g, 14, r_pos, MASK_XY_M14);
            }
        }
    }
    res.m14_nodes = comp14.nodes;
    res.m14_survivors = comp14.survivors;

    // 3B. Proposition 2: M = 15 without xy counting check
    {
        // Any single double contact on M=15 creates a simple x-y path of length 16
        Graph32 g15 = make_bare_anchor(15, 17);
        g15.add_edge(16, 0);
        g15.add_edge(16, 1);
        constexpr uint32_t MASK_NO_16 = MASK_XY & ~(1u << 16);
        bool double_makes_16 = !paths_ok_32(0, 15, MASK_NO_16, g15.adj);
        // Without doubles, exterior has 29 - 16 = 13 vertices, while anchor needs >= 15 contacts
        bool shortfall_ok = (15 > 29 - 16);
        res.m15_counting_ok = double_makes_16 && shortfall_ok;
    }

    // 3C. Longer alternate anchor: M = 17 with xy (unconditional on Theorem 2)
    // First confirm no on-anchor position i in 1..16 is legal for r
    for (int i = 1; i <= 16; ++i) {
        Graph32 g = make_bare_anchor(17, 18);
        g.add_edge(0, 17);
        if (paths_ok_32(0, i, MASK_XR, g.adj) && paths_ok_32(17, i, MASK_XR, g.adj)) {
            ++res.m17_on_anchor_r_legal;
        }
    }

    // Enumerate all canonical contact placements for M = 17 with xy across all valid (p, q1, z0):
    // (5,6,0), (6,4,1), (6,5,0) [both overlap types], and (7,2,2).
    // Represent a placement by sorted double starts (in 1..15) and sorted single positions (in 1..16).
    struct M17Spec {
        std::vector<int> doubles;
        std::vector<int> singles;
        int z0 = 0;
        bool operator<(const M17Spec& o) const {
            return std::tie(z0, doubles, singles) < std::tie(o.z0, o.doubles, o.singles);
        }
    };
    auto canon_m17 = [](M17Spec s) {
        std::sort(s.doubles.begin(), s.doubles.end());
        std::sort(s.singles.begin(), s.singles.end());
        M17Spec rev;
        rev.z0 = s.z0;
        for (int d : s.doubles) rev.doubles.push_back(16 - d); // (d,d+1) <-> (16-d, 17-d)
        for (int p : s.singles) rev.singles.push_back(17 - p);
        std::sort(rev.doubles.begin(), rev.doubles.end());
        std::sort(rev.singles.begin(), rev.singles.end());
        return (rev < s) ? rev : s;
    };

    std::set<M17Spec> m17_specs;
    // Helper: generate all ways to pack `num_doubles` disjoint doubles into 1..16
    auto gen_disjoint = [&](int num_doubles, auto&& emit) {
        std::vector<int> ds;
        auto rec = [&](auto&& self, int pos, int rem) -> void {
            if (rem == 0) {
                emit(ds);
                return;
            }
            if (pos + 2 * rem - 1 > 16) return;
            // Place a double at (pos, pos+1)
            ds.push_back(pos);
            self(self, pos + 2, rem - 1);
            ds.pop_back();
            // Skip pos (covered by a single)
            self(self, pos + 1, rem);
        };
        rec(rec, 1, num_doubles);
    };

    auto uncovered_singles = [](const std::vector<int>& ds) {
        bool cov[17]{};
        for (int d : ds) { cov[d] = true; cov[d + 1] = true; }
        std::vector<int> sg;
        for (int a = 1; a <= 16; ++a) if (!cov[a]) sg.push_back(a);
        return sg;
    };

    // (p=5, q1=6, z0=0)
    gen_disjoint(5, [&](const std::vector<int>& ds) {
        m17_specs.insert(canon_m17({ds, uncovered_singles(ds), 0}));
    });
    // (p=6, q1=4, z0=1) and (p=6, q1=5, z0=0) Type 2 (duplicate single)
    gen_disjoint(6, [&](const std::vector<int>& ds) {
        auto sg = uncovered_singles(ds);
        m17_specs.insert(canon_m17({ds, sg, 1}));
        for (int dup = 1; dup <= 16; ++dup) {
            auto sg2 = sg;
            sg2.push_back(dup);
            m17_specs.insert(canon_m17({ds, sg2, 0}));
        }
    });
    // (p=6, q1=5, z0=0) Type 1: one overlapping triple (t,t+1)+(t+1,t+2) + 4 disjoint doubles + 5 singles
    {
        std::vector<int> ds;
        auto rec = [&](auto&& self, int pos, int rem_d, bool used_triple) -> void {
            if (rem_d == 0 && used_triple) {
                m17_specs.insert(canon_m17({ds, uncovered_singles(ds), 0}));
                return;
            }
            int min_len = 2 * rem_d + (used_triple ? 0 : 3);
            if (pos + min_len - 1 > 16) return;
            if (!used_triple && pos + 2 <= 16) {
                ds.push_back(pos);
                ds.push_back(pos + 1);
                self(self, pos + 3, rem_d, true);
                ds.pop_back();
                ds.pop_back();
            }
            if (rem_d > 0 && pos + 1 <= 16) {
                ds.push_back(pos);
                self(self, pos + 2, rem_d - 1, used_triple);
                ds.pop_back();
            }
            self(self, pos + 1, rem_d, used_triple);
        };
        rec(rec, 1, 4, false);
    }
    // (p=7, q1=2, z0=2)
    gen_disjoint(7, [&](const std::vector<int>& ds) {
        m17_specs.insert(canon_m17({ds, uncovered_singles(ds), 2}));
    });

    GeodesicCompleter comp17;
    for (const auto& sp : m17_specs) {
        Graph32 base = make_bare_anchor(17, 29);
        base.add_edge(0, 17);
        int ev = 18;
        for (int d : sp.doubles) {
            base.add_edge(ev, d);
            base.add_edge(ev, d + 1);
            ++ev;
        }
        for (int s : sp.singles) {
            base.add_edge(ev++, s);
        }
        // Choose r_vtx among distinct adjacency classes of exterior vertices (18..28)
        std::set<uint32_t> tried_r_adj;
        for (int r_vtx = 18; r_vtx < 29; ++r_vtx) {
            if (!tried_r_adj.insert(base.adj[r_vtx]).second) continue;
            ++res.m17_configs;
            comp17.run(base, 17, r_vtx, MASK_XY_M17);
        }
    }
    res.m17_nodes = comp17.nodes;
    res.m17_survivors = comp17.survivors;

    res.ok = (res.m14_cells == 6 && res.m14_survivors == 0 &&
              res.m15_counting_ok &&
              res.m17_on_anchor_r_legal == 0 && res.m17_survivors == 0);

    // Negative control for Section 4 completer:
    // Relax path masks and C8/C16 (keep C4-free + degree targets) on (M=14, r=7, p=0);
    // must find a valid C4-free 29-vertex completion that fails the true contract.
    {
        Graph32 g = make_bare_anchor(14, 29);
        int ev = 15;
        for (int a = 0; a <= 14; ++a) {
            if (a == 7) continue;
            g.add_edge(ev++, a);
        }
        GeodesicCompleter nc;
        nc.run(g, 14, 7, MASK_XY_M14, true, true);
        bool found = (nc.survivors >= 1);
        bool deg_ok = found && nc.witness.deg(0) == 2 && nc.witness.deg(7) == 2 && nc.witness.deg(14) == 2;
        if (deg_ok) {
            for (int v = 0; v < 29; ++v) {
                if (v == 0 || v == 7 || v == 14) continue;
                if (nc.witness.deg(v) < 3) { deg_ok = false; break; }
            }
        }
        bool c4_free = deg_ok;
        if (c4_free) {
            for (int u = 0; u < 29 && c4_free; ++u)
                for (int v = u + 1; v < 29 && c4_free; ++v)
                    if (std::popcount(nc.witness.adj[u] & nc.witness.adj[v]) >= 2)
                        c4_free = false;
        }
        bool fails_true_contract = c4_free && !is_true_contract_graph(nc.witness, 0, 14, 7);
        res.neg_control_rejected = fails_true_contract;
    }

    return res;
}

// ============================================================================
// PART 4: Section 5 - End-Block Local Bound (all 50 pairs (s,p), s <= 16-p)
// ============================================================================

struct EndBlockSolver {
    int s = 0;
    int p = 0;
    int d0 = 0;
    bool ban_c8 = true;
    bool ban_c16 = true;
    bool stop_on_first = false;

    uint16_t adj[16]{};
    int deg[16]{};

    uint64_t nodes = 0;
    uint64_t leaves = 0;
    uint64_t survivors = 0;
    std::array<uint16_t, 16> witness_adj{};

    inline bool makes_c4(int u, int v) const {
        uint16_t av = adj[v];
        uint16_t m = adj[u];
        while (m) {
            int a = std::countr_zero(m);
            m &= static_cast<uint16_t>(m - 1);
            if (adj[a] & av) return true;
        }
        return false;
    }

    inline bool has_path7(int u, int v, int edges) const {
        if (edges < 7) return false;
        if (deg[u] > deg[v]) std::swap(u, v);
        uint16_t av = adj[v];
        if (!av) return false;
        uint16_t forbid = static_cast<uint16_t>((1u << u) | (1u << v));
        uint16_t m1 = adj[u] & static_cast<uint16_t>(~forbid);
        while (m1) {
            int a = std::countr_zero(m1);
            m1 &= static_cast<uint16_t>(m1 - 1);
            uint16_t vis1 = forbid | static_cast<uint16_t>(1u << a);
            uint16_t m2 = adj[a] & static_cast<uint16_t>(~vis1);
            while (m2) {
                int b = std::countr_zero(m2);
                m2 &= static_cast<uint16_t>(m2 - 1);
                uint16_t vis2 = vis1 | static_cast<uint16_t>(1u << b);
                uint16_t m3 = adj[b] & static_cast<uint16_t>(~vis2);
                while (m3) {
                    int c = std::countr_zero(m3);
                    m3 &= static_cast<uint16_t>(m3 - 1);
                    uint16_t vis3 = vis2 | static_cast<uint16_t>(1u << c);
                    uint16_t m4 = adj[c] & static_cast<uint16_t>(~vis3);
                    while (m4) {
                        int d = std::countr_zero(m4);
                        m4 &= static_cast<uint16_t>(m4 - 1);
                        uint16_t vis4 = vis3 | static_cast<uint16_t>(1u << d);
                        uint16_t m5 = adj[d] & static_cast<uint16_t>(~vis4);
                        while (m5) {
                            int e = std::countr_zero(m5);
                            m5 &= static_cast<uint16_t>(m5 - 1);
                            uint16_t vis5 = vis4 | static_cast<uint16_t>(1u << e);
                            if (adj[e] & av & static_cast<uint16_t>(~vis5)) return true;
                        }
                    }
                }
            }
        }
        return false;
    }

    static bool has_c16(const uint16_t g[16]) {
        static uint16_t dp[1 << 15];
        std::memset(dp, 0, sizeof(dp));
        uint16_t m0 = g[0];
        while (m0) {
            int v = std::countr_zero(m0);
            m0 &= static_cast<uint16_t>(m0 - 1);
            dp[1 << (v - 1)] |= static_cast<uint16_t>(1u << (v - 1));
        }
        constexpr int FULL = (1 << 15) - 1;
        for (int mask = 1; mask < FULL; ++mask) {
            uint16_t ends = dp[mask];
            if (!ends) continue;
            uint16_t unvis = static_cast<uint16_t>(FULL ^ mask);
            while (ends) {
                int u = std::countr_zero(ends) + 1;
                ends &= static_cast<uint16_t>(ends - 1);
                uint16_t nxt = static_cast<uint16_t>(g[u] >> 1) & unvis;
                while (nxt) {
                    int b = std::countr_zero(nxt);
                    nxt &= static_cast<uint16_t>(nxt - 1);
                    dp[mask | (1 << b)] |= static_cast<uint16_t>(1u << b);
                }
            }
        }
        return (dp[FULL] & static_cast<uint16_t>(g[0] >> 1)) != 0;
    }

    static bool pair_ok_dfs(int cur, int dst, int len, uint16_t vis,
                            uint32_t allowed, const uint16_t g[16]) {
        if ((g[cur] >> dst) & 1u) {
            if (!((allowed >> (len + 1)) & 1u)) return false;
        }
        uint16_t nxt = g[cur] & static_cast<uint16_t>(~vis);
        while (nxt) {
            int v = std::countr_zero(nxt);
            nxt &= static_cast<uint16_t>(nxt - 1);
            if (!pair_ok_dfs(v, dst, len + 1, vis | static_cast<uint16_t>(1u << v), allowed, g))
                return false;
        }
        return true;
    }

    static bool pair_ok(int src, int dst, uint32_t allowed, const uint16_t g[16]) {
        uint16_t vis = static_cast<uint16_t>((1u << src) | (1u << dst));
        return pair_ok_dfs(src, dst, 0, vis, allowed, g);
    }

    bool has_valid_ports(const int d2[5], int nd2) const {
        if (nd2 < p) return false;
        if (p <= 1) return true;
        if (p == 2) {
            for (int i = 0; i < nd2; ++i) {
                for (int j = i + 1; j < nd2; ++j) {
                    if (pair_ok(d2[i], d2[j], MASK_XY, adj)) return true;
                }
            }
            return false;
        }
        for (int r_idx = 0; r_idx < nd2; ++r_idx) {
            int r = d2[r_idx];
            for (int i = 0; i < nd2; ++i) {
                if (i == r_idx) continue;
                if (!pair_ok(d2[i], r, MASK_XR, adj)) continue;
                for (int j = i + 1; j < nd2; ++j) {
                    if (j == r_idx) continue;
                    if (pair_ok(d2[j], r, MASK_XR, adj) &&
                        pair_ok(d2[i], d2[j], MASK_XY, adj)) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    bool partial_ports_possible(uint16_t d2_mask) const {
        if (p < 2) return true;
        int nd2 = std::popcount(d2_mask);
        if (nd2 < 3) return true;
        int d2[5], cnt = 0;
        for (uint16_t m = d2_mask; m; m &= static_cast<uint16_t>(m - 1))
            d2[cnt++] = std::countr_zero(m);
        if (p == 2) {
            for (int i = 0; i < cnt; ++i)
                for (int j = i + 1; j < cnt; ++j)
                    if (pair_ok(d2[i], d2[j], MASK_XY, adj)) return true;
            return false;
        }
        if (nd2 == 3) {
            for (int i = 0; i < 3; ++i)
                for (int j = i + 1; j < 3; ++j)
                    if (pair_ok(d2[i], d2[j], MASK_XY, adj)) return true;
            return false;
        }
        return has_valid_ports(d2, cnt);
    }

    void choose_edges(int idx, int u, int disc, uint16_t d2_mask, int edges,
                      int added, const int* cands, int n_cands) {
        if (stop_on_first && survivors > 0) return;
        if (idx == n_cands) {
            int cur_deg = deg[u];
            int k_min = std::max(0, 2 - cur_deg);
            if (u + 1 == disc && disc < s && k_min < 1) k_min = 1;
            int k_max = std::min(d0 - cur_deg, s - disc);
            int nd2 = std::popcount(d2_mask);
            for (int k = k_min; k <= k_max; ++k) {
                int final_deg = cur_deg + k;
                if (final_deg == 2 && nd2 + 1 > p + 1) continue;
                for (int c = 0; c < k; ++c) {
                    int fv = disc + c;
                    adj[u] |= static_cast<uint16_t>(1u << fv);
                    adj[fv] = static_cast<uint16_t>(1u << u);
                    deg[fv] = 1;
                }
                deg[u] += k;
                uint16_t next_d2 = d2_mask;
                if (final_deg == 2) next_d2 |= static_cast<uint16_t>(1u << u);
                expand(u + 1, disc + k, next_d2, edges + k);
                deg[u] -= k;
                for (int c = 0; c < k; ++c) {
                    int fv = disc + c;
                    adj[u] &= static_cast<uint16_t>(~(1u << fv));
                    adj[fv] = 0;
                    deg[fv] = 0;
                }
                if (stop_on_first && survivors > 0) return;
            }
            return;
        }

        choose_edges(idx + 1, u, disc, d2_mask, edges, added, cands, n_cands);
        if (stop_on_first && survivors > 0) return;

        if (deg[u] < d0) {
            int v = cands[idx];
            if (added == 0 || (!makes_c4(u, v) && (!ban_c8 || !has_path7(u, v, edges)))) {
                adj[u] |= static_cast<uint16_t>(1u << v);
                adj[v] |= static_cast<uint16_t>(1u << u);
                ++deg[u];
                ++deg[v];
                choose_edges(idx + 1, u, disc, d2_mask, edges + 1, added + 1, cands, n_cands);
                --deg[u];
                --deg[v];
                adj[u] &= static_cast<uint16_t>(~(1u << v));
                adj[v] &= static_cast<uint16_t>(~(1u << u));
            }
        }
    }

    void expand(int u, int disc, uint16_t d2_mask, int edges) {
        if (stop_on_first && survivors > 0) return;
        ++nodes;

        if (u == s) {
            ++leaves;
            int nd2 = std::popcount(d2_mask);
            if (nd2 < p) return;
            if (s == 16 && ban_c16 && has_c16(adj)) return;
            int d2[5], cnt = 0;
            for (uint16_t m = d2_mask; m; m &= static_cast<uint16_t>(m - 1))
                d2[cnt++] = std::countr_zero(m);
            if (has_valid_ports(d2, cnt)) {
                ++survivors;
                for (int i = 0; i < 16; ++i) witness_adj[i] = adj[i];
            }
            return;
        }
        if (u == disc) return;

        if (!partial_ports_possible(d2_mask)) return;

        int rem = s - disc;
        int forced_deg2 = 0;
        int need_deg_sum = 0;
        int max_deg_sum = 0;
        int avail_pairs = 0;
        for (int v = u; v < disc; ++v) {
            int cand_w = 0;
            if (deg[v] < d0) {
                for (int w = u; w < disc; ++w) {
                    if (w != v && deg[w] < d0 && !makes_c4(v, w)) {
                        ++cand_w;
                        if (v < w) ++avail_pairs;
                    }
                }
            }
            int max_add = std::min(d0 - deg[v], cand_w + rem);
            int max_d = deg[v] + max_add;
            if (max_d < 2) return;
            if (max_d == 2) ++forced_deg2;
            if (deg[v] < 3) need_deg_sum += (3 - deg[v]);
            max_deg_sum += max_add;
        }
        int nd2 = std::popcount(d2_mask);
        if (nd2 + forced_deg2 > p + 1) return;
        int deg2_rem = (p + 1) - nd2;
        int min_needed = need_deg_sum + 3 * rem - deg2_rem;
        if (min_needed > max_deg_sum + rem * d0) return;
        if (rem == 0 && min_needed > 2 * avail_pairs) return;

        int cands[16], n_cands = 0;
        uint16_t seen_adj[16];
        int n_seen = 0;
        if (deg[u] < d0) {
            for (int v = u + 1; v < disc; ++v) {
                uint16_t av = adj[v];
                bool dup = false;
                for (int j = 0; j < n_seen; ++j) {
                    if (seen_adj[j] == av) { dup = true; break; }
                }
                if (dup) continue;
                seen_adj[n_seen++] = av;
                if (deg[v] >= d0) continue;
                if (makes_c4(u, v)) continue;
                if (ban_c8 && has_path7(u, v, edges)) continue;
                cands[n_cands++] = v;
            }
        }
        choose_edges(0, u, disc, d2_mask, edges, 0, cands, n_cands);
    }

    void run_layer012(int t, const int k[16]) {
        std::memset(adj, 0, sizeof(adj));
        std::memset(deg, 0, sizeof(deg));
        int edges = 0;
        auto add = [&](int a, int b) {
            adj[a] |= static_cast<uint16_t>(1u << b);
            adj[b] |= static_cast<uint16_t>(1u << a);
            ++deg[a];
            ++deg[b];
            ++edges;
        };
        for (int i = 1; i <= d0; ++i) add(0, i);
        for (int j = 0; j < t; ++j) add(2 * j + 1, 2 * j + 2);
        int next_v = 1 + d0;
        for (int i = 1; i <= d0; ++i) {
            for (int c = 0; c < k[i]; ++c) add(i, next_v++);
        }
        uint16_t d2_mask = 0;
        for (int i = 1; i <= d0; ++i) {
            if (deg[i] == 2) d2_mask |= static_cast<uint16_t>(1u << i);
        }
        expand(d0 + 1, next_v, d2_mask, edges);
    }

    void gen_layer1_degrees(int t, int idx, int sum_k, int deg2_cnt,
                            int max_deg2_L1, int k[16]) {
        if (stop_on_first && survivors > 0) return;
        if (idx < t) {
            int a = 2 * idx + 1;
            int b = 2 * idx + 2;
            int max_a = (idx == 0) ? (d0 - 2) : k[a - 2];
            for (int ka = 0; ka <= max_a; ++ka) {
                int max_b = ka;
                if (idx > 0 && ka == k[a - 2]) max_b = std::min(max_b, k[b - 2]);
                for (int kb = 0; kb <= max_b; ++kb) {
                    int nd2 = deg2_cnt + (ka == 0) + (kb == 0);
                    if (nd2 > max_deg2_L1) continue;
                    if (1 + d0 + sum_k + ka + kb > s) continue;
                    k[a] = ka;
                    k[b] = kb;
                    gen_layer1_degrees(t, idx + 1, sum_k + ka + kb, nd2, max_deg2_L1, k);
                }
            }
            return;
        }
        int single_pos = t + idx;
        if (single_pos < d0) {
            int v = single_pos + 1;
            int max_kv = (v == 2 * t + 1) ? (d0 - 1) : k[v - 1];
            for (int kv = 1; kv <= max_kv; ++kv) {
                int nd2 = deg2_cnt + (kv == 1);
                if (nd2 > max_deg2_L1) continue;
                if (1 + d0 + sum_k + kv > s) continue;
                k[v] = kv;
                gen_layer1_degrees(t, idx + 1, sum_k + kv, nd2, max_deg2_L1, k);
            }
            return;
        }
        run_layer012(t, k);
    }

    void solve(int order_s, int ports_p, bool c8_banned = true,
               bool c16_banned = true, bool stop_first = false) {
        s = order_s;
        p = ports_p;
        ban_c8 = c8_banned;
        ban_c16 = c16_banned;
        stop_on_first = stop_first;
        nodes = leaves = survivors = 0;
        witness_adj.fill(0);

        if (s <= p + 1) {
            std::memset(adj, 0, sizeof(adj));
            std::memset(deg, 0, sizeof(deg));
            for (int i = 0; i < s; ++i) {
                int j = (i + 1) % s;
                adj[i] |= static_cast<uint16_t>(1u << j);
                adj[j] |= static_cast<uint16_t>(1u << i);
                ++deg[i];
                ++deg[j];
            }
            bool bad_cyc = (s == 4) || (ban_c8 && s == 8) || (ban_c16 && s == 16);
            if (!bad_cyc) {
                int d2[5];
                for (int i = 0; i < s; ++i) d2[i] = i;
                ++leaves;
                if (has_valid_ports(d2, s)) {
                    ++survivors;
                    for (int i = 0; i < 16; ++i) witness_adj[i] = adj[i];
                }
            }
        }

        // At most 1 port can lie in N(0) (else path length 2 between two ports), plus at most 1 non-port deg-2 vertex
        int max_deg2_L1 = (p >= 2) ? 2 : (p + 1);
        int max_d0 = std::min(s - 1, (s - 1 + max_deg2_L1) / 2);
        for (d0 = 3; d0 <= max_d0; ++d0) {
            for (int t = 0; 2 * t <= d0; ++t) {
                int min_L2 = std::max(0, 2 * d0 - 2 * t - max_deg2_L1);
                if (1 + d0 + min_L2 > s) continue;
                int k[16]{};
                gen_layer1_degrees(t, 0, 0, 0, max_deg2_L1, k);
                if (stop_on_first && survivors > 0) return;
            }
        }
    }
};

bool validate_witness_is_c4_free_with_c8(int s, const std::array<uint16_t, 16>& g,
                                         int max_deg2, int min_deg2) {
    uint16_t vis = 1u;
    int q[16], qh = 0, qt = 0;
    q[qt++] = 0;
    while (qh < qt) {
        int u = q[qh++];
        uint16_t m = g[u] & static_cast<uint16_t>(~vis);
        while (m) {
            int v = std::countr_zero(m);
            m &= static_cast<uint16_t>(m - 1);
            vis |= static_cast<uint16_t>(1u << v);
            q[qt++] = v;
        }
    }
    if (std::popcount(vis) != s) return false;
    int deg2 = 0;
    for (int i = 0; i < s; ++i) {
        int d = std::popcount(g[i]);
        if (d < 2) return false;
        if (d == 2) ++deg2;
    }
    if (deg2 < min_deg2 || deg2 > max_deg2) return false;
    for (int u = 0; u < s; ++u)
        for (int v = u + 1; v < s; ++v)
            if (std::popcount(static_cast<uint16_t>(g[u] & g[v])) >= 2) return false;
    Graph32 g32;
    g32.n = s;
    for (int i = 0; i < s; ++i) g32.adj[i] = g[i];
    return has_bad_cycle_32(g32);
}

struct Sec5Result {
    bool ok = false;
    int pairs_checked = 0;
    uint64_t total_nodes = 0;
    uint64_t total_leaves = 0;
    uint64_t total_survivors = 0;
    bool neg_control_rejected = false;
};

Sec5Result verify_section_5() {
    Sec5Result res;
    EndBlockSolver solver;
    for (int p = 0; p <= 3; ++p) {
        for (int s = 3; s <= 16 - p; ++s) {
            solver.solve(s, p, true, true, false);
            ++res.pairs_checked;
            res.total_nodes += solver.nodes;
            res.total_leaves += solver.leaves;
            res.total_survivors += solver.survivors;
        }
    }
    res.ok = (res.pairs_checked == 50 && res.total_survivors == 0);

    // Negative controls: relax C8 ban on (s=10,p=0) [Petersen] and (s=11,p=1) [subdivided Petersen]
    EndBlockSolver nc1;
    nc1.solve(10, 0, false, true, true);
    bool nc1_ok = (nc1.survivors >= 1) &&
                  validate_witness_is_c4_free_with_c8(10, nc1.witness_adj, 1, 0);

    EndBlockSolver nc2;
    nc2.solve(11, 1, false, true, true);
    bool nc2_ok = (nc2.survivors >= 1) &&
                  validate_witness_is_c4_free_with_c8(11, nc2.witness_adj, 2, 1);

    res.neg_control_rejected = nc1_ok && nc2_ok;
    return res;
}

} // namespace

int main() {
    auto t0 = std::chrono::steady_clock::now();

    std::cout << "[1/4] Checking Proposition 1 (seam witnesses & masks)...\n";
    Prop1Result p1 = verify_proposition_1();
    std::cout << "  witnesses(xy,xr,yr)=(" << p1.witnesses_xy << "," << p1.witnesses_xr
              << "," << p1.witnesses_yr << ") masks_match=" << (p1.ok ? "yes" : "NO")
              << " neg_control=" << (p1.neg_control_rejected ? "REJECTED" : "ACCEPTED") << "\n";

    std::cout << "[2/4] Checking Theorem 1 (complete on-anchor length-16 exclusion)...\n";
    Thm1Result t1 = verify_theorem_1();
    int trees12 = t1.tree_counts.empty() ? 0 : t1.tree_counts.back();
    std::cout << "  chords(1..4)=(" << t1.chord_counts[0] << "," << t1.chord_counts[1]
              << "," << t1.chord_counts[2] << "," << t1.chord_counts[3] << ")\n";
    std::cout << "  lemma1: single_pairs=" << t1.single_pairs
              << " two_vtx_survivors=" << t1.two_vtx_survivors
              << " ext_survivors=" << t1.two_vtx_ext_survivors
              << " 2+10_survivors=" << t1.two_plus_ten_survivors << "\n";
    std::cout << "  detached: singletons=" << t1.singleton_survivors
              << " two_ord2=" << t1.two_order2_survivors
              << " domains(3..6)=(" << t1.detached_domains[0] << "," << t1.detached_domains[1]
              << "," << t1.detached_domains[2] << "," << t1.detached_domains[3] << ")"
              << " survivors(3..6)=(" << t1.detached_survivors[0] << "," << t1.detached_survivors[1]
              << "," << t1.detached_survivors[2] << "," << t1.detached_survivors[3] << ")\n";
    std::cout << "  trees12=" << trees12 << " clique_hist(3..7)=("
              << t1.clique_hist[3] << "," << t1.clique_hist[4] << "," << t1.clique_hist[5]
              << "," << t1.clique_hist[6] << "," << t1.clique_hist[7] << ")"
              << " ok=" << (t1.ok ? "yes" : "NO")
              << " neg_control=" << (t1.neg_control_rejected ? "REJECTED" : "ACCEPTED") << "\n";

    std::cout << "[3/4] Checking Section 4 geodesics (M=14 no-xy, M=15 no-xy, M=17 with-xy)...\n";
    Sec4Result s4 = verify_section_4_geodesics();
    std::cout << "  M=14(no xy): cells=" << s4.m14_cells << " configs=" << s4.m14_configs
              << " nodes=" << s4.m14_nodes << " survivors=" << s4.m14_survivors
              << "; M=15_ok=" << (s4.m15_counting_ok ? "yes" : "NO") << "\n";
    std::cout << "  M=17(with xy): on_anchor_r_legal=" << s4.m17_on_anchor_r_legal
              << " configs=" << s4.m17_configs << " nodes=" << s4.m17_nodes
              << " survivors=" << s4.m17_survivors
              << " ok=" << (s4.ok ? "yes" : "NO")
              << " neg_control=" << (s4.neg_control_rejected ? "REJECTED" : "ACCEPTED") << "\n";

    std::cout << "[4/4] Checking Section 5 (end-block local bound, all 50 (s,p) pairs)...\n";
    Sec5Result s5 = verify_section_5();
    auto t1_end = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1_end - t0).count();
    std::cout << "  pairs=" << s5.pairs_checked << " nodes=" << s5.total_nodes
              << " leaves=" << s5.total_leaves << " survivors=" << s5.total_survivors
              << " ok=" << (s5.ok ? "yes" : "NO")
              << " neg_control=" << (s5.neg_control_rejected ? "REJECTED" : "ACCEPTED")
              << " elapsed=" << std::fixed << std::setprecision(2) << secs << "s\n";

    bool all_ok = p1.ok && t1.ok && s4.ok && s5.ok;
    bool all_ctrl_rejected = p1.neg_control_rejected &&
                             t1.neg_control_rejected &&
                             s4.neg_control_rejected &&
                             s5.neg_control_rejected;

    std::string result_str = all_ok ? "PART" : "FAILS";
    std::string ctrl_str = all_ctrl_rejected ? "REJECTED" : "ACCEPTED";

    std::ostringstream nums;
    nums << "prop1_witnesses=" << (p1.witnesses_xy + p1.witnesses_xr + p1.witnesses_yr)
         << "; chords=" << t1.chord_counts[0] << "/" << t1.chord_counts[1]
         << "/" << t1.chord_counts[2] << "/" << t1.chord_counts[3]
         << "; lemma1=" << t1.single_pairs << "->" << t1.two_vtx_survivors
         << " ext=" << t1.two_vtx_ext_survivors
         << " two_plus_ten=" << t1.two_plus_ten_survivors
         << "; detached_domains=" << t1.detached_domains[0] << "/" << t1.detached_domains[1]
         << "/" << t1.detached_domains[2] << "/" << t1.detached_domains[3]
         << " detached_surv=" << (t1.singleton_survivors + t1.two_order2_survivors +
            t1.detached_survivors[0] + t1.detached_survivors[1] +
            t1.detached_survivors[2] + t1.detached_survivors[3])
         << "; trees12=" << trees12
         << " hist3..7=" << t1.clique_hist[3] << "/" << t1.clique_hist[4] << "/"
         << t1.clique_hist[5] << "/" << t1.clique_hist[6] << "/" << t1.clique_hist[7]
         << "; sec4_m14=" << s4.m14_cells << "cells/" << s4.m14_configs << "cfg/"
         << s4.m14_nodes << "nodes/surv=" << s4.m14_survivors
         << " m17=" << s4.m17_configs << "cfg/" << s4.m17_nodes << "nodes/surv=" << s4.m17_survivors
         << "; endblock_pairs=" << s5.pairs_checked
         << " nodes=" << s5.total_nodes
         << " leaves=" << s5.total_leaves
         << " survivors=" << s5.total_survivors
         << "; elapsed_s=" << std::fixed << std::setprecision(2) << secs;

    std::cout << "{\"result\": \"" << result_str
              << "\", \"checked\": \"Proposition 1 seam witnesses and exact masks; Theorem 1 complete on-anchor length-16 exclusion (chords 26/82/134/0, Lemma 1, 2+10, singletons, pairs of order-2, detached orders 3..6, all 551 12-vertex trees and exact max-clique histogram); Section 4 geodesic exclusions for M=14 without xy (all 6 cells, conditional on length-16 exclusion), M=15 without xy, and longer alternate anchor M=17 with xy (unconditional); Section 5 complete end-block local bound across all 50 (s,p) pairs for p in {0,1,2,3} and 3<=s<=16-p\""
              << ", \"not_checked\": \"Theorem 2 exterior-r length-16 anchors, Proposition 2 M=13 and alternate M=13/14 cells, Proposition 3 length-8 exclusion, short geodesics M=5,6,7 (original replay inputs unavailable in release), and Devine's external D(33)\""
              << ", \"control\": \"" << ctrl_str
              << "\", \"numbers\": \"" << nums.str() << "\"}\n";
    return 0;
}
