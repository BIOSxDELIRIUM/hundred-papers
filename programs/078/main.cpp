#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <queue>
#include <sstream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

constexpr int MAX_N = 10;
constexpr int EXPECTED_SHAPES[MAX_N + 1] = {0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106};

struct Mask128 {
    uint64_t lo = 0;
    uint64_t hi = 0;

    void set(int idx) {
        if (idx < 64) {
            lo |= (1ULL << idx);
        } else {
            hi |= (1ULL << (idx - 64));
        }
    }

    bool test(int idx) const {
        if (idx < 64) {
            return ((lo >> idx) & 1ULL) != 0ULL;
        }
        return ((hi >> (idx - 64)) & 1ULL) != 0ULL;
    }

    void or_with(const Mask128& o) {
        lo |= o.lo;
        hi |= o.hi;
    }

    void and_with(const Mask128& o) {
        lo &= o.lo;
        hi &= o.hi;
    }

    static Mask128 full(int k) {
        Mask128 m;
        for (int i = 0; i < k; ++i) {
            m.set(i);
        }
        return m;
    }
};

struct LabeledAdj {
    int deg[MAX_N] = {};
    uint8_t to[MAX_N][MAX_N] = {};
    uint8_t len[MAX_N][MAX_N] = {};

    void clear(int n) {
        for (int i = 0; i < n; ++i) {
            deg[i] = 0;
        }
    }

    void add_edge(int u, int v, int w) {
        to[u][deg[u]] = static_cast<uint8_t>(v);
        len[u][deg[u]] = static_cast<uint8_t>(w);
        ++deg[u];
        to[v][deg[v]] = static_cast<uint8_t>(u);
        len[v][deg[v]] = static_cast<uint8_t>(w);
        ++deg[v];
    }
};

struct ChildTuple {
    uint16_t a[MAX_N] = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0};

    bool operator==(const ChildTuple& o) const {
        for (int i = 0; i < MAX_N; ++i) {
            if (a[i] != o.a[i]) return false;
        }
        return true;
    }
};

struct ChildTupleHash {
    size_t operator()(const ChildTuple& t) const {
        uint64_t h = 14695981039346656037ULL;
        for (int i = 0; i <= t.a[0]; ++i) {
            h ^= t.a[i];
            h *= 1099511628211ULL;
        }
        return static_cast<size_t>(h);
    }
};

struct SplitMix64Hash {
    size_t operator()(uint64_t x) const {
        x += 0x9e3779b97f4a7c15ULL;
        x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
        x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
        return static_cast<size_t>(x ^ (x >> 31));
    }
};

struct RootedInterner {
    std::unordered_map<ChildTuple, uint16_t, ChildTupleHash> mp;
    uint16_t next_id = 0;

    uint16_t intern(const ChildTuple& t) {
        auto [it, inserted] = mp.emplace(t, next_id);
        if (inserted) {
            ++next_id;
        }
        return it->second;
    }
};

using UnrootedKey = std::pair<uint16_t, uint16_t>;

uint16_t rooted_id_adj(const LabeledAdj& adj, int cur, int parent,
                       int ban_a, int ban_b, RootedInterner& interner) {
    ChildTuple t;
    int cnt = 0;
    for (int i = 0; i < adj.deg[cur]; ++i) {
        int nxt = adj.to[cur][i];
        if (nxt == parent) continue;
        if ((cur == ban_a && nxt == ban_b) || (cur == ban_b && nxt == ban_a)) continue;
        t.a[1 + cnt] = rooted_id_adj(adj, nxt, cur, ban_a, ban_b, interner);
        ++cnt;
    }
    t.a[0] = static_cast<uint16_t>(cnt);
    if (cnt > 1) {
        std::sort(t.a + 1, t.a + 1 + cnt);
    }
    return interner.intern(t);
}

UnrootedKey unrooted_key_adj(const LabeledAdj& adj, int n, RootedInterner& interner) {
    if (n == 1) {
        return {rooted_id_adj(adj, 0, -1, -1, -1, interner), 65535};
    }
    int deg[MAX_N];
    bool alive[MAX_N];
    int rem = n;
    for (int i = 0; i < n; ++i) {
        deg[i] = adj.deg[i];
        alive[i] = true;
    }
    while (rem > 2) {
        int leaves[MAX_N];
        int lcnt = 0;
        for (int i = 0; i < n; ++i) {
            if (alive[i] && deg[i] <= 1) {
                leaves[lcnt++] = i;
            }
        }
        for (int k = 0; k < lcnt; ++k) {
            int u = leaves[k];
            alive[u] = false;
            --rem;
            for (int i = 0; i < adj.deg[u]; ++i) {
                int v = adj.to[u][i];
                if (alive[v]) {
                    --deg[v];
                }
            }
        }
    }
    int centers[2];
    int ccnt = 0;
    for (int i = 0; i < n; ++i) {
        if (alive[i]) {
            centers[ccnt++] = i;
        }
    }
    if (ccnt == 1) {
        return {rooted_id_adj(adj, centers[0], -1, -1, -1, interner), 65535};
    }
    uint16_t id1 = rooted_id_adj(adj, centers[0], -1, -1, -1, interner);
    uint16_t id2 = rooted_id_adj(adj, centers[1], -1, -1, -1, interner);
    if (id1 > id2) std::swap(id1, id2);
    return {id1, id2};
}

struct ShapeInfo {
    std::vector<std::pair<int, int>> edges;
    UnrootedKey key;
};

void generate_all_shapes(int max_n, RootedInterner& interner,
                         std::vector<std::vector<ShapeInfo>>& shapes,
                         std::vector<std::map<UnrootedKey, int>>& shape_maps) {
    shapes.assign(max_n + 1, {});
    shape_maps.assign(max_n + 1, {});

    {
        LabeledAdj adj;
        adj.clear(1);
        UnrootedKey k = unrooted_key_adj(adj, 1, interner);
        shape_maps[1][k] = 0;
        shapes[1].push_back({{}, k});
    }

    for (int n = 2; n <= max_n; ++n) {
        auto& seen = shape_maps[n];
        for (const auto& prev : shapes[n - 1]) {
            for (int attach = 0; attach < n - 1; ++attach) {
                auto edges = prev.edges;
                edges.push_back({attach, n - 1});
                LabeledAdj adj;
                adj.clear(n);
                for (const auto& [a, b] : edges) {
                    adj.add_edge(a, b, 1);
                }
                UnrootedKey k = unrooted_key_adj(adj, n, interner);
                if (seen.find(k) == seen.end()) {
                    int id = static_cast<int>(shapes[n].size());
                    seen[k] = id;
                    shapes[n].push_back({std::move(edges), k});
                }
            }
        }
    }
}

struct DSU {
    int p[MAX_N];
    int sz[MAX_N];

    void init(int n) {
        for (int i = 0; i < n; ++i) {
            p[i] = i;
            sz[i] = 1;
        }
    }

    int find(int x) const {
        while (p[x] != x) x = p[x];
        return x;
    }

    std::pair<int, int> unite(int u, int v) {
        int ru = find(u);
        int rv = find(v);
        if (ru == rv) return {-1, -1};
        if (sz[ru] < sz[rv]) std::swap(ru, rv);
        p[rv] = ru;
        sz[ru] += sz[rv];
        return {ru, rv};
    }

    void undo(int ru, int rv) {
        p[rv] = rv;
        sz[ru] -= sz[rv];
    }
};

struct State {
    uint8_t u[MAX_N];
    uint8_t v[MAX_N];
    uint16_t shape_id;
};

void enumerate_graceful_states(int n, const std::map<UnrootedKey, int>& shape_map,
                               RootedInterner& interner,
                               std::vector<State>& out_states,
                               std::vector<uint64_t>& shape_counts) {
    out_states.clear();
    shape_counts.assign(shape_map.size(), 0);
    if (n == 1) {
        State st{};
        st.shape_id = 0;
        out_states.push_back(st);
        shape_counts[0] = 1;
        return;
    }

    int m = n - 1;
    DSU dsu;
    dsu.init(n);
    State cur{};
    LabeledAdj adj;

    auto dfs = [&](auto& self, int s) -> void {
        if (s == 0) {
            adj.clear(n);
            for (int k = 1; k <= m; ++k) {
                adj.add_edge(cur.u[k], cur.v[k], k);
            }
            UnrootedKey key = unrooted_key_adj(adj, n, interner);
            auto it = shape_map.find(key);
            if (it == shape_map.end()) {
                std::cerr << "FATAL: graceful tree shape missing from enumeration at n=" << n << "\n";
                std::exit(2);
            }
            cur.shape_id = static_cast<uint16_t>(it->second);
            ++shape_counts[cur.shape_id];
            out_states.push_back(cur);
            return;
        }
        for (int i = 0; i <= m - s; ++i) {
            int a = i;
            int b = i + s;
            auto [ru, rv] = dsu.unite(a, b);
            if (ru == -1) continue;
            cur.u[s] = static_cast<uint8_t>(a);
            cur.v[s] = static_cast<uint8_t>(b);
            self(self, s - 1);
            dsu.undo(ru, rv);
        }
    };

    dfs(dfs, m);
}

void collect_comp(const LabeledAdj& adj, int cur, int parent,
                  int ban_a, int ban_b,
                  int* verts, int& vcnt, uint16_t& mask) {
    verts[vcnt++] = cur;
    for (int i = 0; i < adj.deg[cur]; ++i) {
        int nxt = adj.to[cur][i];
        if (nxt == parent) continue;
        if ((cur == ban_a && nxt == ban_b) || (cur == ban_b && nxt == ban_a)) continue;
        mask |= static_cast<uint16_t>(1U << (adj.len[cur][i] - 1));
        collect_comp(adj, nxt, cur, ban_a, ban_b, verts, vcnt, mask);
    }
}

inline uint64_t pack_key(uint16_t r1, uint16_t r2, int bridge_len, uint16_t l1_mask) {
    return (static_cast<uint64_t>(r1) << 32) |
           (static_cast<uint64_t>(r2) << 16) |
           (static_cast<uint64_t>(bridge_len) << 10) |
           static_cast<uint64_t>(l1_mask);
}

struct OrderResult {
    int n = 0;
    int max_bridge_len = 0;
    int num_shapes = 0;
    int reached = 0;
    uint64_t num_states = 0;
    bool shape_count_ok = false;
    bool all_shapes_graceful = false;
    bool passed = false;
};

OrderResult check_order(int n, int max_bridge_len, int expected_shapes,
                        const std::map<UnrootedKey, int>& shape_map,
                        RootedInterner& interner) {
    OrderResult res;
    res.n = n;
    res.max_bridge_len = max_bridge_len;
    res.num_shapes = static_cast<int>(shape_map.size());
    res.shape_count_ok = (res.num_shapes == expected_shapes);

    if (res.num_shapes > 128) {
        std::cerr << "FATAL: num_shapes exceeds Mask128 capacity\n";
        std::exit(2);
    }

    std::vector<State> states;
    std::vector<uint64_t> shape_counts;
    enumerate_graceful_states(n, shape_map, interner, states, shape_counts);
    res.num_states = states.size();

    res.all_shapes_graceful = true;
    for (uint64_t c : shape_counts) {
        if (c == 0) {
            res.all_shapes_graceful = false;
            break;
        }
    }

    if (n == 1) {
        res.reached = res.all_shapes_graceful ? 1 : 0;
        res.passed = res.shape_count_ok && res.all_shapes_graceful && (res.reached == res.num_shapes);
        return res;
    }

    int m = n - 1;
    uint16_t full_edge_mask = static_cast<uint16_t>((1U << m) - 1U);

    // Identify the path shape P_n.
    LabeledAdj path_adj;
    path_adj.clear(n);
    for (int i = 0; i < m; ++i) {
        path_adj.add_edge(i, i + 1, 1);
    }
    UnrootedKey path_key = unrooted_key_adj(path_adj, n, interner);
    auto pit = shape_map.find(path_key);
    if (pit == shape_map.end()) {
        std::cerr << "FATAL: path shape not found at n=" << n << "\n";
        std::exit(2);
    }
    int path_id = pit->second;

    // Pass 1: Index every oriented cut (with bridge length <= max_bridge_len) of every target state.
    std::unordered_map<uint64_t, Mask128, SplitMix64Hash> target_index;
    target_index.reserve(states.size() * 4 + 64);

    LabeledAdj adj;
    for (const auto& st : states) {
        adj.clear(n);
        for (int k = 1; k <= m; ++k) {
            adj.add_edge(st.u[k], st.v[k], k);
        }
        int target_shape = st.shape_id;
        for (int s = 1; s <= max_bridge_len; ++s) {
            int u = st.u[s];
            int v = st.v[s];
            int comp1[MAX_N], comp2[MAX_N];
            int c1_cnt = 0, c2_cnt = 0;
            uint16_t mask1 = 0, mask2 = 0;
            collect_comp(adj, u, -1, u, v, comp1, c1_cnt, mask1);
            collect_comp(adj, v, -1, u, v, comp2, c2_cnt, mask2);
            uint16_t bbit = static_cast<uint16_t>(1U << (s - 1));
            if (c1_cnt + c2_cnt != n || (mask1 & mask2) != 0 ||
                ((mask1 | mask2) & bbit) != 0 ||
                static_cast<uint16_t>(mask1 | mask2 | bbit) != full_edge_mask) {
                std::cerr << "FATAL: cut partition invariant failed\n";
                std::exit(3);
            }
            uint16_t ru = rooted_id_adj(adj, u, -1, u, v, interner);
            uint16_t rv = rooted_id_adj(adj, v, -1, u, v, interner);
            target_index[pack_key(ru, rv, s, mask1)].set(target_shape);
            target_index[pack_key(rv, ru, s, mask2)].set(target_shape);
        }
    }

    // Pass 2: For every donor state, query all cuts (bridge length <= max_bridge_len) and all new root pairs,
    // and intersect supported targets across all graceful labelings of each donor shape.
    std::vector<Mask128> arrows(res.num_shapes, Mask128::full(res.num_shapes));
    for (int d = 0; d < res.num_shapes; ++d) {
        if (shape_counts[d] == 0) {
            arrows[d] = Mask128{};
        }
    }

    for (const auto& st : states) {
        adj.clear(n);
        for (int k = 1; k <= m; ++k) {
            adj.add_edge(st.u[k], st.v[k], k);
        }
        Mask128 supported;
        for (int s = 1; s <= max_bridge_len; ++s) {
            int u = st.u[s];
            int v = st.v[s];
            int comp1[MAX_N], comp2[MAX_N];
            int c1_cnt = 0, c2_cnt = 0;
            uint16_t mask1 = 0, mask2 = 0;
            collect_comp(adj, u, -1, u, v, comp1, c1_cnt, mask1);
            collect_comp(adj, v, -1, u, v, comp2, c2_cnt, mask2);

            uint16_t ids1[MAX_N], ids2[MAX_N];
            int nids1 = 0, nids2 = 0;
            for (int i = 0; i < c1_cnt; ++i) {
                uint16_t rid = rooted_id_adj(adj, comp1[i], -1, u, v, interner);
                bool dup = false;
                for (int j = 0; j < nids1; ++j) {
                    if (ids1[j] == rid) {
                        dup = true;
                        break;
                    }
                }
                if (!dup) ids1[nids1++] = rid;
            }
            for (int i = 0; i < c2_cnt; ++i) {
                uint16_t rid = rooted_id_adj(adj, comp2[i], -1, u, v, interner);
                bool dup = false;
                for (int j = 0; j < nids2; ++j) {
                    if (ids2[j] == rid) {
                        dup = true;
                        break;
                    }
                }
                if (!dup) ids2[nids2++] = rid;
            }
            for (int i = 0; i < nids1; ++i) {
                for (int j = 0; j < nids2; ++j) {
                    auto it = target_index.find(pack_key(ids1[i], ids2[j], s, mask1));
                    if (it != target_index.end()) {
                        supported.or_with(it->second);
                    }
                }
            }
        }
        arrows[st.shape_id].and_with(supported);
    }

    // Pass 3: Directed reachability from P_n.
    std::vector<bool> vis(res.num_shapes, false);
    std::queue<int> q;
    vis[path_id] = true;
    q.push(path_id);
    int reached = 0;
    while (!q.empty()) {
        int cur = q.front();
        q.pop();
        ++reached;
        for (int nxt = 0; nxt < res.num_shapes; ++nxt) {
            if (!vis[nxt] && arrows[cur].test(nxt)) {
                vis[nxt] = true;
                q.push(nxt);
            }
        }
    }

    res.reached = reached;
    res.passed = res.shape_count_ok && res.all_shapes_graceful && (res.reached == res.num_shapes);
    return res;
}

}  // namespace

int main() {
    RootedInterner interner;
    std::vector<std::vector<ShapeInfo>> shapes;
    std::vector<std::map<UnrootedKey, int>> shape_maps;
    generate_all_shapes(MAX_N, interner, shapes, shape_maps);

    bool all_ok = true;
    std::ostringstream shapes_ss, reached_ss, states_ss;
    for (int n = 1; n <= MAX_N; ++n) {
        OrderResult r = check_order(n, n - 1, EXPECTED_SHAPES[n], shape_maps[n], interner);
        all_ok = all_ok && r.passed;
        std::cout << "n=" << n
                  << " shapes=" << r.num_shapes << "/" << EXPECTED_SHAPES[n]
                  << " states=" << r.num_states
                  << " all_graceful=" << (r.all_shapes_graceful ? "true" : "false")
                  << " reached=" << r.reached << "/" << r.num_shapes
                  << " ok=" << (r.passed ? "true" : "false") << "\n";
        if (n > 1) {
            shapes_ss << ",";
            reached_ss << ",";
            states_ss << ",";
        }
        shapes_ss << r.num_shapes;
        reached_ss << r.reached;
        states_ss << r.num_states;
    }

    // Negative control: run the exact same check_order procedure at n=5 with a shifted
    // maximum allowed bridge length (max_bridge_len = 3 instead of 4, forbidding cuts of
    // the maximum-length edge). All 3 shapes and 12 graceful states remain present and
    // P_5 -> Y still holds, but the Y labeling {04,03,13,23} only transfers to K_{1,4}
    // by cutting its length-4 edge, so K_{1,4} must become unreachable (2/3 reached).
    OrderResult ctrl = check_order(5, 3, EXPECTED_SHAPES[5], shape_maps[5], interner);
    std::cout << "negative_control(n=5,max_bridge_len=3):"
              << " shapes=" << ctrl.num_shapes
              << " states=" << ctrl.num_states
              << " reached=" << ctrl.reached << "/" << ctrl.num_shapes
              << " passed=" << (ctrl.passed ? "true" : "false") << "\n";

    std::string result_str = all_ok ? "HOLDS" : "FAILS";
    std::string control_str = (!ctrl.passed) ? "REJECTED" : "ACCEPTED";

    std::ostringstream numbers_ss;
    numbers_ss << "shapes=[" << shapes_ss.str() << "]; "
               << "reached=[" << reached_ss.str() << "]; "
               << "graceful_states=[" << states_ss.str() << "]; "
               << "control_n5_max_bridge_3_reached=" << ctrl.reached << "/" << ctrl.num_shapes;

    std::cout << "{\"result\": \"" << result_str
              << "\", \"checked\": \"Exhaustive component length-set reachability from P_n over all unrooted tree shapes and all graceful labelings for orders n=1..10, plus shape-count and nonvacuous-gracefulness checks"
              << "\", \"not_checked\": \"Section 3 V_6 simultaneous-exchange example, Section 3 V_8 26286-move constructive route count, Section 4 seven-vertex spider individual-length obstruction, and general Theorem 1 / ordered color criterion proofs"
              << "\", \"control\": \"" << control_str
              << "\", \"numbers\": \"" << numbers_ss.str() << "\"}\n";

    return 0;
}
