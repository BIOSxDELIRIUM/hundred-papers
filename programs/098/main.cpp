#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <queue>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

// ============================================================================
// 1. Finite field arithmetic for F_q (q in {3, 4, 5, 8})
// ============================================================================
struct FF {
    int q, p, e;
    int add_tbl[8][8]{};
    int sub_tbl[8][8]{};
    int mul_tbl[8][8]{};
    int neg_tbl[8]{};

    explicit FF(int q_) : q(q_) {
        if (q == 3) { p = 3; e = 1; }
        else if (q == 5) { p = 5; e = 1; }
        else if (q == 4) { p = 2; e = 2; }
        else if (q == 8) { p = 2; e = 3; }
        else { throw std::runtime_error("Unsupported field order q"); }

        for (int a = 0; a < q; ++a) {
            for (int b = 0; b < q; ++b) {
                if (e == 1) {
                    add_tbl[a][b] = (a + b) % p;
                    sub_tbl[a][b] = (a - b + p) % p;
                    mul_tbl[a][b] = (a * b) % p;
                } else {
                    add_tbl[a][b] = a ^ b;
                    sub_tbl[a][b] = a ^ b;
                    int modpoly = (q == 4) ? 0b111 : 0b1011; // x^2+x+1, x^3+x+1
                    int prod = 0;
                    for (int bit = 0; bit < e; ++bit) {
                        if ((b >> bit) & 1) prod ^= (a << bit);
                    }
                    for (int bit = 2 * e - 2; bit >= e; --bit) {
                        if ((prod >> bit) & 1) prod ^= (modpoly << (bit - e));
                    }
                    mul_tbl[a][b] = prod;
                }
            }
            neg_tbl[a] = sub_tbl[0][a];
        }

        // Verify field axioms
        for (int a = 0; a < q; ++a) {
            if (add_tbl[a][0] != a || mul_tbl[a][1] != a)
                throw std::runtime_error("FF identity failed");
            if (add_tbl[a][neg_tbl[a]] != 0)
                throw std::runtime_error("FF additive inverse failed");
            if (a != 0) {
                int invs = 0;
                for (int b = 0; b < q; ++b) if (mul_tbl[a][b] == 1) ++invs;
                if (invs != 1) throw std::runtime_error("FF multiplicative inverse failed");
            }
            for (int b = 0; b < q; ++b) {
                if (add_tbl[a][b] != add_tbl[b][a] || mul_tbl[a][b] != mul_tbl[b][a])
                    throw std::runtime_error("FF commutativity failed");
                for (int c = 0; c < q; ++c) {
                    if (mul_tbl[a][add_tbl[b][c]] != add_tbl[mul_tbl[a][b]][mul_tbl[a][c]])
                        throw std::runtime_error("FF distributivity failed");
                }
            }
        }
    }

    inline int add(int a, int b) const { return add_tbl[a][b]; }
    inline int sub(int a, int b) const { return sub_tbl[a][b]; }
    inline int mul(int a, int b) const { return mul_tbl[a][b]; }
    inline int neg(int a) const { return neg_tbl[a]; }
};

// ============================================================================
// 2. Lazebnik-Ustimenko component CD(k, q) built directly from Eq. (1)
// ============================================================================
using Coords = std::array<uint8_t, 7>;

static uint32_t pack_vtx(int is_line, const Coords& c, int k) {
    uint32_t key = static_cast<uint32_t>(is_line);
    for (int i = 0; i < k; ++i) {
        key |= (static_cast<uint32_t>(c[i]) << (1 + 3 * i));
    }
    return key;
}

static Coords neighbor_line(const FF& F, int k, const Coords& u, int y) {
    Coords l{};
    int x = u[0];
    l[0] = static_cast<uint8_t>(y);
    if (k >= 2) l[1] = static_cast<uint8_t>(F.sub(F.mul(x, y), u[1]));
    if (k >= 3) l[2] = static_cast<uint8_t>(F.sub(F.mul(x, l[1]), u[2]));
    for (int i = 4; i <= k; ++i) {
        int idx = i - 1;
        int rem = i % 4;
        if (rem == 0 || rem == 1) {
            l[idx] = static_cast<uint8_t>(F.sub(F.mul(y, u[idx - 2]), u[idx]));
        } else {
            l[idx] = static_cast<uint8_t>(F.sub(F.mul(x, l[idx - 2]), u[idx]));
        }
    }
    return l;
}

static Coords neighbor_point(const FF& F, int k, const Coords& l, int x) {
    Coords u{};
    int y = l[0];
    u[0] = static_cast<uint8_t>(x);
    if (k >= 2) u[1] = static_cast<uint8_t>(F.sub(F.mul(x, y), l[1]));
    if (k >= 3) u[2] = static_cast<uint8_t>(F.sub(F.mul(x, l[1]), l[2]));
    for (int i = 4; i <= k; ++i) {
        int idx = i - 1;
        int rem = i % 4;
        if (rem == 0 || rem == 1) {
            u[idx] = static_cast<uint8_t>(F.sub(F.mul(y, u[idx - 2]), l[idx]));
        } else {
            u[idx] = static_cast<uint8_t>(F.sub(F.mul(x, l[idx - 2]), l[idx]));
        }
    }
    return u;
}

static bool check_incidence(const FF& F, int k, const Coords& u, const Coords& l) {
    int x = u[0], y = l[0];
    if (k >= 2 && F.add(u[1], l[1]) != F.mul(x, y)) return false;
    if (k >= 3 && F.add(u[2], l[2]) != F.mul(x, l[1])) return false;
    for (int i = 4; i <= k; ++i) {
        int idx = i - 1;
        int rem = i % 4;
        int rhs = (rem == 0 || rem == 1) ? F.mul(y, u[idx - 2]) : F.mul(x, l[idx - 2]);
        if (F.add(u[idx], l[idx]) != rhs) return false;
    }
    return true;
}

struct LUGraph {
    int k, q;
    int n = 0;
    int num_points = 0;
    int num_lines = 0;
    std::vector<Coords> coords;
    std::vector<uint8_t> is_line;
    std::vector<std::vector<int>> adj;
    std::unordered_map<uint32_t, int> key_to_id;

    LUGraph(int k_, const FF& F) : k(k_), q(F.q) {
        auto add_vtx = [&](int il, const Coords& c) -> int {
            uint32_t key = pack_vtx(il, c, k);
            auto it = key_to_id.find(key);
            if (it != key_to_id.end()) return it->second;
            int id = n++;
            key_to_id.emplace(key, id);
            coords.push_back(c);
            is_line.push_back(static_cast<uint8_t>(il));
            adj.emplace_back();
            if (il) ++num_lines; else ++num_points;
            return id;
        };

        Coords zero{};
        int u0 = add_vtx(0, zero); // id 0 = zero point
        int l0 = add_vtx(1, zero); // id 1 = zero line
        if (u0 != 0 || l0 != 1) throw std::runtime_error("Zero edge ID mismatch");

        std::queue<int> bfs;
        bfs.push(u0);
        bfs.push(l0);
        std::vector<uint8_t> expanded(2, 0);

        while (!bfs.empty()) {
            int v = bfs.front();
            bfs.pop();
            if (v >= static_cast<int>(expanded.size())) expanded.resize(n, 0);
            if (expanded[v]) continue;
            expanded[v] = 1;

            Coords vc = coords[v];
            int il = is_line[v];
            adj[v].reserve(q);
            for (int lab = 0; lab < q; ++lab) {
                Coords nb = il ? neighbor_point(F, k, vc, lab) : neighbor_line(F, k, vc, lab);
                int w = add_vtx(1 - il, nb);
                adj[v].push_back(w);
                if (w >= static_cast<int>(expanded.size())) expanded.resize(n, 0);
                if (!expanded[w]) bfs.push(w);
            }
        }

        for (int v = 0; v < n; ++v) {
            std::sort(adj[v].begin(), adj[v].end());
            adj[v].erase(std::unique(adj[v].begin(), adj[v].end()), adj[v].end());
            if (static_cast<int>(adj[v].size()) != q)
                throw std::runtime_error("Graph not q-regular");
        }
        // Verify undirected symmetry, bipartiteness, and Eq. (1) on every edge
        for (int v = 0; v < n; ++v) {
            for (int w : adj[v]) {
                if (is_line[v] == is_line[w])
                    throw std::runtime_error("Graph not bipartite");
                if (!std::binary_search(adj[w].begin(), adj[w].end(), v))
                    throw std::runtime_error("Graph not symmetric");
                if (!is_line[v] && !check_incidence(F, k, coords[v], coords[w]))
                    throw std::runtime_error("Incidence equation violated");
            }
        }
        if (num_points != num_lines)
            throw std::runtime_error("Unequal bipartition sizes");
    }
};

// ============================================================================
// 3. Permutation utilities and explicit left-translations tau_U, tau_V
// ============================================================================
static bool is_automorphism(const std::vector<std::vector<int>>& adj,
                            const std::vector<int>& perm) {
    int n = static_cast<int>(adj.size());
    if (static_cast<int>(perm.size()) != n) return false;
    std::vector<uint8_t> seen(n, 0);
    for (int i = 0; i < n; ++i) {
        int pi = perm[i];
        if (pi < 0 || pi >= n || seen[pi]) return false;
        seen[pi] = 1;
    }
    for (int u = 0; u < n; ++u) {
        int pu = perm[u];
        if (adj[u].size() != adj[pu].size()) return false;
        for (int v : adj[u]) {
            int pv = perm[v];
            if (!std::binary_search(adj[pu].begin(), adj[pu].end(), pv)) return false;
        }
    }
    return true;
}

static std::vector<int> invert_perm(const std::vector<int>& p) {
    std::vector<int> inv(p.size());
    for (size_t i = 0; i < p.size(); ++i) inv[p[i]] = static_cast<int>(i);
    return inv;
}

static std::vector<int> compose_perm(const std::vector<int>& a, const std::vector<int>& b) {
    // returns a o b : v -> a[b[v]]
    std::vector<int> res(a.size());
    for (size_t i = 0; i < a.size(); ++i) res[i] = a[b[i]];
    return res;
}

static Coords apply_tau_U_coords(const FF& F, int k, int is_line, const Coords& c, int a) {
    Coords r = c;
    int two = F.add(1, 1);
    int a2 = F.mul(a, a);
    if (!is_line) {
        if (k >= 2) r[1] = static_cast<uint8_t>(F.add(c[1], F.mul(a, c[0])));
        if (k >= 4) r[3] = static_cast<uint8_t>(F.add(F.add(c[3], F.mul(F.mul(two, a), c[1])), F.mul(a2, c[0])));
        if (k >= 5) r[4] = static_cast<uint8_t>(F.add(c[4], F.mul(a, c[2])));
        if (k >= 6) r[5] = static_cast<uint8_t>(F.add(c[5], F.mul(a, c[2])));
    } else {
        r[0] = static_cast<uint8_t>(F.add(c[0], a));
        if (k >= 4) r[3] = static_cast<uint8_t>(F.add(c[3], F.mul(a, c[1])));
        if (k >= 6) r[5] = static_cast<uint8_t>(F.add(c[5], F.mul(a, c[2])));
    }
    return r;
}

static Coords apply_tau_V_coords(const FF& F, int k, int is_line, const Coords& c, int b) {
    Coords r = c;
    int two = F.add(1, 1);
    int b2 = F.mul(b, b);
    if (!is_line) {
        r[0] = static_cast<uint8_t>(F.add(c[0], b));
        if (k >= 3) r[2] = static_cast<uint8_t>(F.add(c[2], F.mul(b, c[1])));
        if (k >= 5) r[4] = static_cast<uint8_t>(F.add(c[4], F.mul(b, c[3])));
        if (k >= 7) r[6] = static_cast<uint8_t>(F.add(c[6], F.mul(b, c[5])));
    } else {
        if (k >= 2) r[1] = static_cast<uint8_t>(F.add(c[1], F.mul(b, c[0])));
        if (k >= 3) r[2] = static_cast<uint8_t>(F.add(F.add(c[2], F.mul(F.mul(two, b), c[1])), F.mul(b2, c[0])));
        if (k >= 5) r[4] = static_cast<uint8_t>(F.add(c[4], F.mul(b, c[3])));
        if (k >= 6) r[5] = static_cast<uint8_t>(F.add(c[5], F.mul(b, c[3])));
        if (k >= 7) r[6] = static_cast<uint8_t>(F.add(F.add(F.add(c[6], F.mul(b, c[4])), F.mul(b, c[5])), F.mul(b2, c[3])));
    }
    return r;
}

// Verify tau_U, tau_V are bipartition-preserving automorphisms AND that
// G_act = <tau_U, tau_V> acts REGULARLY on oriented edges P -> L (via
// commuting with the transitive right-move group R = <R_U, R_V>).
static bool build_and_verify_G_regular(const LUGraph& G,
                                       const FF& F,
                                       const std::vector<std::vector<int>>& adj,
                                       std::vector<std::vector<int>>& tau_U,
                                       std::vector<std::vector<int>>& tau_V) {
    int n = G.n;
    int q = F.q;
    tau_U.assign(q, std::vector<int>(n, -1));
    tau_V.assign(q, std::vector<int>(n, -1));

    for (int a = 0; a < q; ++a) {
        for (int v = 0; v < n; ++v) {
            Coords cU = apply_tau_U_coords(F, G.k, G.is_line[v], G.coords[v], a);
            auto itU = G.key_to_id.find(pack_vtx(G.is_line[v], cU, G.k));
            if (itU == G.key_to_id.end()) return false;
            tau_U[a][v] = itU->second;

            Coords cV = apply_tau_V_coords(F, G.k, G.is_line[v], G.coords[v], a);
            auto itV = G.key_to_id.find(pack_vtx(G.is_line[v], cV, G.k));
            if (itV == G.key_to_id.end()) return false;
            tau_V[a][v] = itV->second;
        }
        if (!is_automorphism(adj, tau_U[a]) || !is_automorphism(adj, tau_V[a])) return false;
        for (int v = 0; v < n; ++v) {
            if (G.is_line[tau_U[a][v]] != G.is_line[v]) return false;
            if (G.is_line[tau_V[a][v]] != G.is_line[v]) return false;
        }
    }

    // Index all oriented edges (u, l) with u in P, l in L
    std::vector<std::pair<int, int>> edges;
    edges.reserve(static_cast<size_t>(G.num_points) * q);
    std::unordered_map<uint64_t, int> edge_to_id;
    edge_to_id.reserve(static_cast<size_t>(G.num_points) * q * 2);
    auto ekey = [](int u, int l) -> uint64_t {
        return (static_cast<uint64_t>(static_cast<uint32_t>(u)) << 32) |
               static_cast<uint32_t>(l);
    };
    for (int u = 0; u < n; ++u) {
        if (G.is_line[u]) continue;
        for (int l : adj[u]) {
            int id = static_cast<int>(edges.size());
            edges.emplace_back(u, l);
            edge_to_id.emplace(ekey(u, l), id);
        }
    }
    int num_edges = static_cast<int>(edges.size());
    if (num_edges != G.num_points * q) return false;
    auto it0 = edge_to_id.find(ekey(0, 1));
    if (it0 == edge_to_id.end()) return false;
    int e0 = it0->second;

    // Action of tau_U, tau_V on edges
    std::vector<std::vector<int>> tU_e(q, std::vector<int>(num_edges));
    std::vector<std::vector<int>> tV_e(q, std::vector<int>(num_edges));
    for (int a = 0; a < q; ++a) {
        for (int eid = 0; eid < num_edges; ++eid) {
            auto [u, l] = edges[eid];
            tU_e[a][eid] = edge_to_id.at(ekey(tau_U[a][u], tau_U[a][l]));
            tV_e[a][eid] = edge_to_id.at(ekey(tau_V[a][u], tau_V[a][l]));
        }
    }

    // Check transitivity of G_act on edges
    auto check_edge_transitive = [&](const std::vector<std::vector<int>>& g1,
                                     const std::vector<std::vector<int>>& g2) -> bool {
        std::vector<uint8_t> vis(num_edges, 0);
        std::queue<int> que;
        vis[e0] = 1;
        que.push(e0);
        int cnt = 1;
        while (!que.empty()) {
            int e = que.front();
            que.pop();
            for (int a = 1; a < q; ++a) {
                int e1 = g1[a][e];
                if (!vis[e1]) { vis[e1] = 1; ++cnt; que.push(e1); }
                int e2 = g2[a][e];
                if (!vis[e2]) { vis[e2] = 1; ++cnt; que.push(e2); }
            }
        }
        return cnt == num_edges;
    };
    if (!check_edge_transitive(tU_e, tV_e)) return false;

    // Build right-move permutations R_U[c], R_V[d] on edges
    // Lookup neighbor of v by label
    std::vector<std::array<int, 8>> nb_by_label(n);
    for (int v = 0; v < n; ++v) {
        nb_by_label[v].fill(-1);
        for (int w : adj[v]) {
            int lab = G.coords[w][0];
            if (nb_by_label[v][lab] != -1) return false;
            nb_by_label[v][lab] = w;
        }
        for (int lab = 0; lab < q; ++lab) {
            if (nb_by_label[v][lab] == -1) return false;
        }
    }

    std::vector<std::vector<int>> rU_e(q, std::vector<int>(num_edges));
    std::vector<std::vector<int>> rV_e(q, std::vector<int>(num_edges));
    for (int c = 0; c < q; ++c) {
        for (int eid = 0; eid < num_edges; ++eid) {
            auto [u, l] = edges[eid];
            int l2 = nb_by_label[u][F.add(G.coords[l][0], c)];
            int u2 = nb_by_label[l][F.add(G.coords[u][0], c)];
            rU_e[c][eid] = edge_to_id.at(ekey(u, l2));
            rV_e[c][eid] = edge_to_id.at(ekey(u2, l));
        }
    }
    if (!check_edge_transitive(rU_e, rV_e)) return false;

    // Commutation of every generator of G_act with every generator of R proves
    // both G_act and R act REGULARLY on E (hence |G_act| = |E|).
    for (int a = 1; a < q; ++a) {
        for (int c = 1; c < q; ++c) {
            for (int eid = 0; eid < num_edges; ++eid) {
                if (tU_e[a][rU_e[c][eid]] != rU_e[c][tU_e[a][eid]]) return false;
                if (tU_e[a][rV_e[c][eid]] != rV_e[c][tU_e[a][eid]]) return false;
                if (tV_e[a][rU_e[c][eid]] != rU_e[c][tV_e[a][eid]]) return false;
                if (tV_e[a][rV_e[c][eid]] != rV_e[c][tV_e[a][eid]]) return false;
            }
        }
    }
    return true;
}

// ============================================================================
// 4. Canonical 1-WL partition refinement + exact IR orbit-stabilizer engine
// ============================================================================
struct Partition {
    std::vector<int> elem;
    std::vector<int> pos;
    std::vector<int> cell_of;
    std::vector<int> cell_start;
    std::vector<int> cell_size;
    int num_cells = 0;
};

static Partition make_initial_partition(int n, const std::vector<int>& fixed_verts) {
    Partition P;
    P.elem.resize(n);
    P.pos.resize(n);
    P.cell_of.resize(n);
    P.cell_start.assign(n, 0);
    P.cell_size.assign(n, 0);

    std::vector<uint8_t> is_fixed(n, 0);
    int idx = 0;
    for (int v : fixed_verts) {
        if (v < 0 || v >= n || is_fixed[v])
            throw std::runtime_error("Invalid fixed vertex list");
        is_fixed[v] = 1;
        int cid = P.num_cells++;
        P.cell_start[cid] = idx;
        P.cell_size[cid] = 1;
        P.elem[idx] = v;
        P.pos[v] = idx;
        P.cell_of[v] = cid;
        ++idx;
    }
    if (idx < n) {
        int cid = P.num_cells++;
        P.cell_start[cid] = idx;
        P.cell_size[cid] = n - idx;
        for (int v = 0; v < n; ++v) {
            if (!is_fixed[v]) {
                P.elem[idx] = v;
                P.pos[v] = idx;
                P.cell_of[v] = cid;
                ++idx;
            }
        }
    }
    return P;
}

static int individualize(Partition& P, int cid, int w) {
    int c_start = P.cell_start[cid];
    int c_last = c_start + P.cell_size[cid] - 1;
    int pw = P.pos[w];
    int v_last = P.elem[c_last];
    P.elem[pw] = v_last;
    P.pos[v_last] = pw;
    P.elem[c_last] = w;
    P.pos[w] = c_last;
    P.cell_size[cid] -= 1;
    int new_cid = P.num_cells++;
    P.cell_start[new_cid] = c_last;
    P.cell_size[new_cid] = 1;
    P.cell_of[w] = new_cid;
    return new_cid;
}

struct Refiner {
    const std::vector<std::vector<int>>& adj;
    int n;
    std::vector<int> deg;
    std::vector<int> touched_cells;
    std::vector<uint8_t> cell_touched;
    std::vector<uint8_t> in_queue;
    std::vector<int> bucket_cnt;
    std::vector<int> tmp_verts;

    explicit Refiner(const std::vector<std::vector<int>>& adj_)
        : adj(adj_), n(static_cast<int>(adj_.size())),
          deg(n, 0), cell_touched(n, 0), in_queue(n, 0) {}

    bool refine(Partition& P,
                std::vector<int>& worklist,
                std::vector<int>* record_trace,
                const std::vector<int>* check_trace) {
        size_t trace_pos = 0;
        auto emit = [&](int val) -> bool {
            if (record_trace) record_trace->push_back(val);
            if (check_trace) {
                if (trace_pos >= check_trace->size() || (*check_trace)[trace_pos] != val)
                    return false;
                ++trace_pos;
            }
            return true;
        };

        for (int c : worklist) in_queue[c] = 1;
        size_t qhead = 0;
        bool ok = true;

        while (qhead < worklist.size() && P.num_cells < n) {
            int s = worklist[qhead++];
            in_queue[s] = 0;

            int s_start = P.cell_start[s];
            int s_end = s_start + P.cell_size[s];
            touched_cells.clear();

            for (int i = s_start; i < s_end; ++i) {
                int u = P.elem[i];
                for (int v : adj[u]) {
                    if (deg[v] == 0) {
                        int c = P.cell_of[v];
                        if (!cell_touched[c] && P.cell_size[c] > 1) {
                            cell_touched[c] = 1;
                            touched_cells.push_back(c);
                        }
                    }
                    ++deg[v];
                }
            }

            std::sort(touched_cells.begin(), touched_cells.end());

            for (int c : touched_cells) {
                cell_touched[c] = 0;
                int c_start = P.cell_start[c];
                int c_size = P.cell_size[c];
                int min_d = deg[P.elem[c_start]];
                int max_d = min_d;
                for (int i = c_start + 1; i < c_start + c_size; ++i) {
                    int d = deg[P.elem[i]];
                    if (d < min_d) min_d = d;
                    if (d > max_d) max_d = d;
                }
                if (min_d == max_d) {
                    if (!emit(c) || !emit(1) || !emit(min_d)) { ok = false; break; }
                    continue;
                }

                int span = max_d - min_d + 1;
                if (static_cast<int>(bucket_cnt.size()) < span) bucket_cnt.resize(span, 0);
                for (int i = 0; i < span; ++i) bucket_cnt[i] = 0;
                for (int i = c_start; i < c_start + c_size; ++i) {
                    ++bucket_cnt[deg[P.elem[i]] - min_d];
                }

                int num_sub = 0;
                for (int i = 0; i < span; ++i) if (bucket_cnt[i] > 0) ++num_sub;

                if (!emit(c) || !emit(num_sub)) { ok = false; break; }

                std::vector<int> sub_sz;
                std::vector<int> sub_off(span, 0);
                sub_sz.reserve(num_sub);
                int acc = 0;
                for (int i = 0; i < span; ++i) {
                    if (bucket_cnt[i] > 0) {
                        int d_val = min_d + i;
                        int sz = bucket_cnt[i];
                        if (!emit(d_val) || !emit(sz)) { ok = false; break; }
                        sub_sz.push_back(sz);
                        sub_off[i] = acc;
                        acc += sz;
                    }
                }
                if (!ok) break;

                if (static_cast<int>(tmp_verts.size()) < c_size) tmp_verts.resize(c_size);
                for (int i = c_start; i < c_start + c_size; ++i) {
                    int v = P.elem[i];
                    tmp_verts[sub_off[deg[v] - min_d]++] = v;
                }
                for (int i = 0; i < c_size; ++i) {
                    int v = tmp_verts[i];
                    P.elem[c_start + i] = v;
                    P.pos[v] = c_start + i;
                }

                int cur_start = c_start;
                int max_sz = -1;
                int max_sub_idx = -1;
                std::vector<int> sub_ids(num_sub);
                for (int j = 0; j < num_sub; ++j) {
                    int sz = sub_sz[j];
                    int cid = (j == 0) ? c : P.num_cells++;
                    sub_ids[j] = cid;
                    P.cell_start[cid] = cur_start;
                    P.cell_size[cid] = sz;
                    for (int i = cur_start; i < cur_start + sz; ++i) {
                        P.cell_of[P.elem[i]] = cid;
                    }
                    if (sz > max_sz) {
                        max_sz = sz;
                        max_sub_idx = j;
                    }
                    cur_start += sz;
                }

                if (in_queue[c]) {
                    for (int j = 1; j < num_sub; ++j) {
                        int cid = sub_ids[j];
                        worklist.push_back(cid);
                        in_queue[cid] = 1;
                    }
                } else {
                    for (int j = 0; j < num_sub; ++j) {
                        if (j == max_sub_idx) continue;
                        int cid = sub_ids[j];
                        worklist.push_back(cid);
                        in_queue[cid] = 1;
                    }
                }
            }

            // Always reset deg[] for all neighbors of original cell s
            for (int i = s_start; i < s_end; ++i) {
                int u = P.elem[i];
                for (int v : adj[u]) deg[v] = 0;
            }
            if (!ok) {
                for (int c : touched_cells) cell_touched[c] = 0;
                break;
            }
        }

        for (size_t i = qhead; i < worklist.size(); ++i) in_queue[worklist[i]] = 0;
        if (!ok) return false;
        if (!emit(-1) || !emit(P.num_cells)) return false;
        if (check_trace && trace_pos != check_trace->size()) return false;
        return true;
    }
};

struct IRAnalyzer {
    const std::vector<std::vector<int>>& adj;
    int n;
    std::vector<int> fixed_verts;
    Refiner refiner;

    std::vector<Partition> base_pi;
    std::vector<std::vector<int>> traces;
    std::vector<int> base_cid;
    std::vector<int> base_v;
    std::vector<int> ref_vertex;
    int base_len = 0;
    uint64_t nodes_visited = 0;

    IRAnalyzer(const std::vector<std::vector<int>>& adj_,
               const std::vector<int>& fixed_verts_)
        : adj(adj_), n(static_cast<int>(adj_.size())),
          fixed_verts(fixed_verts_), refiner(adj_) {
        Partition p0 = make_initial_partition(n, fixed_verts);
        std::vector<int> wl(p0.num_cells);
        std::iota(wl.begin(), wl.end(), 0);
        std::vector<int> tr0;
        refiner.refine(p0, wl, &tr0, nullptr);
        base_pi.push_back(std::move(p0));
        traces.push_back(std::move(tr0));

        while (base_pi.back().num_cells < n) {
            const Partition& cur = base_pi.back();
            int best_cid = -1;
            int best_sz = n + 1;
            for (int c = 0; c < cur.num_cells; ++c) {
                if (cur.cell_size[c] > 1 && cur.cell_size[c] < best_sz) {
                    best_sz = cur.cell_size[c];
                    best_cid = c;
                }
            }
            int v = cur.elem[cur.cell_start[best_cid]];
            base_cid.push_back(best_cid);
            base_v.push_back(v);

            Partition nxt = cur;
            int new_cid = individualize(nxt, best_cid, v);
            std::vector<int> wln = {new_cid};
            std::vector<int> trn;
            refiner.refine(nxt, wln, &trn, nullptr);
            base_pi.push_back(std::move(nxt));
            traces.push_back(std::move(trn));
        }

        base_len = static_cast<int>(base_v.size());
        ref_vertex.resize(n);
        const Partition& disc = base_pi.back();
        for (int c = 0; c < n; ++c) {
            ref_vertex[c] = disc.elem[disc.cell_start[c]];
        }
    }

    bool exists_iso(int lvl, const Partition& pi_curr, std::vector<int>& out_perm) {
        ++nodes_visited;
        if (lvl == base_len) {
            out_perm.assign(n, -1);
            for (int c = 0; c < n; ++c) {
                out_perm[ref_vertex[c]] = pi_curr.elem[pi_curr.cell_start[c]];
            }
            return is_automorphism(adj, out_perm);
        }
        int cid = base_cid[lvl];
        int c_start = pi_curr.cell_start[cid];
        int c_size = pi_curr.cell_size[cid];
        for (int idx = 0; idx < c_size; ++idx) {
            int w = pi_curr.elem[c_start + idx];
            Partition pi_next = pi_curr;
            int new_cid = individualize(pi_next, cid, w);
            std::vector<int> wl = {new_cid};
            if (refiner.refine(pi_next, wl, nullptr, &traces[lvl + 1])) {
                if (exists_iso(lvl + 1, pi_next, out_perm)) return true;
            }
        }
        return false;
    }

    std::pair<uint64_t, std::vector<std::vector<int>>> compute_stabilizer() {
        uint64_t order = 1;
        std::vector<std::vector<int>> gens;

        for (int i = base_len - 1; i >= 0; --i) {
            int cid = base_cid[i];
            int c_start = base_pi[i].cell_start[cid];
            int c_size = base_pi[i].cell_size[cid];
            std::vector<int> C(c_size);
            for (int j = 0; j < c_size; ++j) C[j] = base_pi[i].elem[c_start + j];

            std::vector<int8_t> state(n, 0);
            state[base_v[i]] = 1;

            auto propagate = [&]() {
                std::queue<int> q;
                for (int u : C) if (state[u] != 0) q.push(u);
                while (!q.empty()) {
                    int u = q.front();
                    q.pop();
                    for (const auto& g : gens) {
                        int v = g[u];
                        if (state[v] == 0) {
                            state[v] = state[u];
                            q.push(v);
                        } else if (state[v] != state[u]) {
                            throw std::runtime_error("Orbit propagation contradiction");
                        }
                    }
                }
            };
            propagate();

            for (int w : C) {
                if (state[w] != 0) continue;
                Partition pi_next = base_pi[i];
                int new_cid = individualize(pi_next, cid, w);
                std::vector<int> wl = {new_cid};
                std::vector<int> perm;
                bool found = false;
                if (refiner.refine(pi_next, wl, nullptr, &traces[i + 1])) {
                    found = exists_iso(i + 1, pi_next, perm);
                }
                if (found) {
                    for (int fv : fixed_verts) {
                        if (perm[fv] != fv) throw std::runtime_error("Stabilizer mismatch on fixed");
                    }
                    for (int j = 0; j < i; ++j) {
                        if (perm[base_v[j]] != base_v[j])
                            throw std::runtime_error("Stabilizer mismatch on base");
                    }
                    if (perm[base_v[i]] != w)
                        throw std::runtime_error("Stabilizer mismatch on target");
                    gens.push_back(std::move(perm));
                    state[w] = 1;
                    propagate();
                } else {
                    state[w] = -1;
                    propagate();
                }
            }

            uint64_t orb_sz = 0;
            for (int w : C) if (state[w] == 1) ++orb_sz;
            order *= orb_sz;
        }
        return {order, gens};
    }

    bool find_mapped_auto(const std::vector<int>& target_fixed, std::vector<int>& out_perm) {
        Partition pi_t = make_initial_partition(n, target_fixed);
        std::vector<int> wl(pi_t.num_cells);
        std::iota(wl.begin(), wl.end(), 0);
        if (!refiner.refine(pi_t, wl, nullptr, &traces[0])) return false;
        if (!exists_iso(0, pi_t, out_perm)) return false;
        for (size_t i = 0; i < fixed_verts.size(); ++i) {
            if (out_perm[fixed_verts[i]] != target_fixed[i])
                throw std::runtime_error("Mapped automorphism mismatch");
        }
        return true;
    }
};

// ============================================================================
// 5. Group-structure verifiers for the 5 exceptional parameter pairs
// ============================================================================

// (a) Verify Gamma = G \rtimes (GL_e(2) x GL_e(2)) for (3,4), (4,4), (4,8)
static bool verify_gl_structure(const LUGraph& G,
                                const FF& F,
                                const std::vector<std::vector<int>>& tau_U,
                                const std::vector<std::vector<int>>& tau_V,
                                uint64_t stab_order,
                                const std::vector<std::vector<int>>& stab_gens) {
    uint64_t gl_order = 1;
    uint64_t q_pow = static_cast<uint64_t>(F.q);
    for (int i = 0; i < F.e; ++i) gl_order *= (q_pow - (1ULL << i));
    if (stab_order != gl_order * gl_order) return false;

    int n = G.n;
    int q = F.q;
    for (const auto& phi : stab_gens) {
        std::vector<int> phi_inv = invert_perm(phi);
        std::vector<int> f(q, -1), g(q, -1);

        for (int a = 0; a < q; ++a) {
            // phi o tau_U[a] o phi^{-1} on l0=1 gives line adjacent to u0=0 of label f(a)
            int img_l = phi[tau_U[a][1]];
            int fa = G.coords[img_l][0];
            f[a] = fa;
            for (int v = 0; v < n; ++v) {
                if (phi[tau_U[a][phi_inv[v]]] != tau_U[fa][v]) return false;
            }
            // phi o tau_V[a] o phi^{-1} on u0=0 gives point adjacent to l0=1 of label g(a)
            int img_u = phi[tau_V[a][0]];
            int ga = G.coords[img_u][0];
            g[a] = ga;
            for (int v = 0; v < n; ++v) {
                if (phi[tau_V[a][phi_inv[v]]] != tau_V[ga][v]) return false;
            }
        }

        // Check f, g are invertible F_2-linear maps on F
        std::vector<uint8_t> seen_f(q, 0), seen_g(q, 0);
        if (f[0] != 0 || g[0] != 0) return false;
        for (int a = 0; a < q; ++a) {
            if (f[a] < 0 || f[a] >= q || seen_f[f[a]]) return false;
            if (g[a] < 0 || g[a] >= q || seen_g[g[a]]) return false;
            seen_f[f[a]] = 1;
            seen_g[g[a]] = 1;
            for (int b = 0; b < q; ++b) {
                if (f[F.add(a, b)] != F.add(f[a], f[b])) return false;
                if (g[F.add(a, b)] != F.add(g[a], g[b])) return false;
            }
        }
    }
    return true;
}

// (b) Matrix group H = ker(SL_2(F_3[t]/(t^r)) -> SL_2(F_3)) for (3,3), (7,3)
struct MatF3T {
    int r = 2;
    std::array<std::array<std::array<uint8_t, 3>, 2>, 2> m{};

    uint32_t pack() const {
        uint32_t code = 0;
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 2; ++j)
                for (int d = 1; d < r; ++d)
                    code = code * 3 + m[i][j][d];
        return code;
    }
};

static MatF3T mat_identity(int r) {
    MatF3T res;
    res.r = r;
    res.m[0][0][0] = 1;
    res.m[1][1][0] = 1;
    return res;
}

static MatF3T mat_unpack(int r, uint32_t code) {
    MatF3T res = mat_identity(r);
    for (int i = 1; i >= 0; --i) {
        for (int j = 1; j >= 0; --j) {
            for (int d = r - 1; d >= 1; --d) {
                res.m[i][j][d] = static_cast<uint8_t>(code % 3);
                code /= 3;
            }
        }
    }
    return res;
}

static MatF3T mat_mul(const MatF3T& A, const MatF3T& B) {
    int r = A.r;
    MatF3T C;
    C.r = r;
    for (int i = 0; i < 2; ++i) {
        for (int j = 0; j < 2; ++j) {
            for (int d = 0; d < r; ++d) {
                int sum = 0;
                for (int k = 0; k < 2; ++k) {
                    for (int a = 0; a <= d; ++a) {
                        sum += A.m[i][k][a] * B.m[k][j][d - a];
                    }
                }
                C.m[i][j][d] = static_cast<uint8_t>(sum % 3);
            }
        }
    }
    return C;
}

static bool mat_det_is_one(const MatF3T& A) {
    int r = A.r;
    for (int d = 0; d < r; ++d) {
        int val = 0;
        for (int a = 0; a <= d; ++a) {
            val += A.m[0][0][a] * A.m[1][1][d - a];
            val -= A.m[0][1][a] * A.m[1][0][d - a];
        }
        val = ((val % 3) + 3) % 3;
        int target = (d == 0) ? 1 : 0;
        if (val != target) return false;
    }
    return true;
}

static MatF3T mat_Mx(int r, int x) {
    MatF3T M = mat_identity(r);
    M.m[0][0][1] = static_cast<uint8_t>((3 - x) % 3);
    M.m[0][1][1] = 1;
    M.m[1][0][1] = static_cast<uint8_t>((3 - (x * x) % 3) % 3);
    M.m[1][1][1] = static_cast<uint8_t>(x % 3);
    return M;
}

// Verify Gamma = H \rtimes (C_2^3 \rtimes S_3) on lines for (3,3), (7,3)
static bool verify_f3_structure(const LUGraph& G,
                                const FF& F,
                                const std::vector<std::vector<int>>& tau_U,
                                const std::vector<std::vector<int>>& tau_V,
                                uint64_t expected_gamma_order) {
    int r = (G.k + 5) / 4;
    int n = G.n;

    // Build T_x(a) = tau_V(x) o tau_U(a) o tau_V(-x) for x, a in F_3
    std::array<std::array<std::vector<int>, 3>, 3> T_x;
    for (int x = 0; x < 3; ++x) {
        for (int a = 0; a < 3; ++a) {
            T_x[x][a] = compose_perm(tau_V[x], compose_perm(tau_U[a], tau_V[F.neg(x)]));
            // Verify point labels are preserved
            for (int v = 0; v < n; ++v) {
                if (!G.is_line[v] && G.coords[T_x[x][a][v]][0] != G.coords[v][0])
                    return false;
            }
        }
        // Verify cyclic subgroup of order 3
        if (compose_perm(T_x[x][1], T_x[x][1]) != T_x[x][2]) return false;
        auto cube = compose_perm(T_x[x][2], T_x[x][1]);
        for (int v = 0; v < n; ++v) if (cube[v] != v) return false;
    }

    // Enumerate H = ker(SL_2(F_3[t]/(t^r)) -> SL_2(F_3))
    uint32_t total_codes = 1;
    for (int i = 0; i < 4 * (r - 1); ++i) total_codes *= 3;
    int H_size = 0;
    for (uint32_t code = 0; code < total_codes; ++code) {
        if (mat_det_is_one(mat_unpack(r, code))) ++H_size;
    }
    if (H_size != G.num_lines) return false;

    // Verify Cayley-graph isomorphism H -> L via M_x <-> T_x(1)
    std::array<MatF3T, 3> Mx = {mat_Mx(r, 0), mat_Mx(r, 1), mat_Mx(r, 2)};
    for (int x = 0; x < 3; ++x) {
        if (!mat_det_is_one(Mx[x])) return false;
    }
    std::vector<int> code_to_line(total_codes, -1);
    std::vector<int> line_to_code(n, -1);
    std::queue<MatF3T> que;

    MatF3T idM = mat_identity(r);
    uint32_t id_code = idM.pack();
    code_to_line[id_code] = 1; // l0 = 1
    line_to_code[1] = static_cast<int>(id_code);
    que.push(idM);
    int visited = 1;

    while (!que.empty()) {
        MatF3T h = que.front();
        que.pop();
        uint32_t hc = h.pack();
        int lv = code_to_line[hc];
        for (int x = 0; x < 3; ++x) {
            MatF3T h2 = mat_mul(Mx[x], h);
            if (!mat_det_is_one(h2)) return false;
            uint32_t hc2 = h2.pack();
            int lv2 = T_x[x][1][lv];
            if (!G.is_line[lv2]) return false;
            if (code_to_line[hc2] == -1) {
                if (line_to_code[lv2] != -1) return false;
                code_to_line[hc2] = lv2;
                line_to_code[lv2] = static_cast<int>(hc2);
                que.push(h2);
                ++visited;
            } else if (code_to_line[hc2] != lv2) {
                return false;
            }
        }
    }
    if (visited != H_size || visited != G.num_lines) return false;

    // Verify distinct points have distinct neighborhoods (so action on lines is faithful)
    std::vector<std::vector<int>> pt_nbhds;
    pt_nbhds.reserve(G.num_points);
    for (int v = 0; v < n; ++v) if (!G.is_line[v]) pt_nbhds.push_back(G.adj[v]);
    std::sort(pt_nbhds.begin(), pt_nbhds.end());
    if (std::adjacent_find(pt_nbhds.begin(), pt_nbhds.end()) != pt_nbhds.end()) return false;

    // Compute Stab_Gamma(l0) directly by IR (fixing only l0 = 1)
    IRAnalyzer ir_line(G.adj, {1});
    auto [line_stab_order, line_stab_gens] = ir_line.compute_stabilizer();
    if (line_stab_order != 48) return false;
    if (static_cast<uint64_t>(H_size) * line_stab_order != expected_gamma_order) return false;

    // Verify every generator of Stab_Gamma(l0) acts as a signed permutation on {T_0(1), T_1(1), T_2(1)}
    for (const auto& phi : line_stab_gens) {
        for (int v = 0; v < n; ++v) {
            if (G.is_line[phi[v]] != G.is_line[v]) return false;
        }
        std::vector<int> phi_inv = invert_perm(phi);
        std::array<int, 3> sigma{-1, -1, -1};
        std::array<uint8_t, 3> used{0, 0, 0};

        for (int x = 0; x < 3; ++x) {
            int matches = 0;
            for (int sx = 0; sx < 3; ++sx) {
                for (int ex = 1; ex <= 2; ++ex) {
                    bool eq = true;
                    for (int v = 0; v < n; ++v) {
                        if (phi[T_x[x][1][phi_inv[v]]] != T_x[sx][ex][v]) {
                            eq = false;
                            break;
                        }
                    }
                    if (eq) {
                        sigma[x] = sx;
                        ++matches;
                    }
                }
            }
            if (matches != 1 || used[sigma[x]]) return false;
            used[sigma[x]] = 1;
        }
    }
    return true;
}

// ============================================================================
// 6. Case runner & Negative Controls
// ============================================================================
struct CaseSpec {
    int k, q;
    uint64_t exp_V;
    uint64_t exp_Gamma;
    uint64_t exp_Aut;
    bool exp_vt;
    std::string kind; // "exc_gl", "exc_f3", "semisym_even", "generic"
};

struct CaseOutcome {
    bool ok = false;
    uint64_t V = 0;
    uint64_t Gamma = 0;
    uint64_t Aut = 0;
    uint64_t edge_stab = 0;
    bool vt = false;
    bool structure_ok = true;
};

static uint64_t pow_u64(uint64_t base, int exp) {
    uint64_t r = 1;
    for (int i = 0; i < exp; ++i) r *= base;
    return r;
}

static CaseOutcome run_case(const CaseSpec& cs) {
    CaseOutcome out;
    FF F(cs.q);
    LUGraph G(cs.k, F);
    out.V = static_cast<uint64_t>(G.n);

    std::vector<std::vector<int>> tau_U, tau_V;
    bool reg_ok = build_and_verify_G_regular(G, F, G.adj, tau_U, tau_V);
    if (!reg_ok) {
        std::cout << "  [FAIL] (" << cs.k << "," << cs.q << "): G_act edge-regularity check failed\n";
        return out;
    }

    IRAnalyzer ir_edge(G.adj, {0, 1});
    auto [stab_order, stab_gens] = ir_edge.compute_stabilizer();
    out.edge_stab = stab_order;
    uint64_t num_edges = static_cast<uint64_t>(G.num_points) * static_cast<uint64_t>(cs.q);
    out.Gamma = num_edges * stab_order;

    std::vector<int> flip_perm;
    out.vt = ir_edge.find_mapped_auto({1, 0}, flip_perm);
    out.Aut = out.vt ? (2 * out.Gamma) : out.Gamma;

    if (cs.kind == "exc_gl") {
        out.structure_ok = verify_gl_structure(G, F, tau_U, tau_V, stab_order, stab_gens);
    } else if (cs.kind == "exc_f3") {
        out.structure_ok = verify_f3_structure(G, F, tau_U, tau_V, out.Gamma);
    } else {
        out.structure_ok = true;
    }

    // Verify generic formula mismatch for exceptional cases vs exact match for non-exceptional
    int m = cs.k - (cs.k - 2) / 4;
    int delta = (cs.q == 4 && cs.k >= 4) ? 1 : 0;
    uint64_t generic_gamma = static_cast<uint64_t>(F.e) *
                             static_cast<uint64_t>(cs.q - 1) *
                             static_cast<uint64_t>(cs.q - 1) *
                             pow_u64(static_cast<uint64_t>(cs.q), m + 1 - delta);
    bool extra_check_ok = (cs.kind == "exc_gl" || cs.kind == "exc_f3")
                              ? (out.Gamma > generic_gamma)
                              : (out.Gamma == generic_gamma);

    out.ok = (out.V == cs.exp_V) &&
             (out.Gamma == cs.exp_Gamma) &&
             (out.Aut == cs.exp_Aut) &&
             (out.vt == cs.exp_vt) &&
             out.structure_ok &&
             extra_check_ok;

    std::cout << "  (" << cs.k << "," << cs.q << ") [" << cs.kind << "]: "
              << "|V|=" << out.V
              << ", |Stab(e0)|=" << out.edge_stab
              << ", |Gamma|=" << out.Gamma
              << ", |Aut|=" << out.Aut
              << ", VT=" << (out.vt ? "yes" : "no")
              << ", struct=" << (out.structure_ok ? "OK" : "FAIL")
              << ", nodes=" << ir_edge.nodes_visited
              << " => " << (out.ok ? "PASS" : "FAIL") << "\n";
    return out;
}

// Negative Control A: 2-edge switch on CD(3,4) preserving 4-regularity,
// bipartiteness, connectedness, and edge (u0, l0), tested against the
// claimed CD(3,4) automorphism properties.
static bool run_negative_control_corrupted_graph(uint64_t& corrupted_stab_out) {
    FF F(4);
    LUGraph G(3, F);
    auto bad_adj = G.adj;

    // Pick u1 adjacent to l0=1 (u1 != 0) and l1 adjacent to u1 (l1 != 1)
    int u1 = -1, l1 = -1, u2 = -1, l2 = -1;
    for (int u : bad_adj[1]) {
        if (u != 0) { u1 = u; break; }
    }
    for (int l : bad_adj[u1]) {
        if (l != 1) { l1 = l; break; }
    }
    for (int u = 0; u < G.n && u2 == -1; ++u) {
        if (G.is_line[u] || u == 0 || u == u1) continue;
        if (std::binary_search(bad_adj[u].begin(), bad_adj[u].end(), l1)) continue;
        for (int l : bad_adj[u]) {
            if (l == 1 || l == l1) continue;
            if (!std::binary_search(bad_adj[u1].begin(), bad_adj[u1].end(), l)) {
                u2 = u;
                l2 = l;
                break;
            }
        }
    }
    if (u1 == -1 || l1 == -1 || u2 == -1 || l2 == -1)
        throw std::runtime_error("Failed to construct 2-edge switch");

    auto replace_edge = [&](int a, int old_b, int new_b) {
        auto it = std::find(bad_adj[a].begin(), bad_adj[a].end(), old_b);
        if (it == bad_adj[a].end()) throw std::runtime_error("Edge missing in switch");
        *it = new_b;
        std::sort(bad_adj[a].begin(), bad_adj[a].end());
    };
    replace_edge(u1, l1, l2);
    replace_edge(l1, u1, u2);
    replace_edge(u2, l2, l1);
    replace_edge(l2, u2, u1);

    // Verify corrupted graph is still connected, bipartite, and 4-regular
    std::vector<uint8_t> vis(G.n, 0);
    std::queue<int> que;
    vis[0] = 1; que.push(0);
    int seen_cnt = 1;
    while (!que.empty()) {
        int v = que.front(); que.pop();
        if (static_cast<int>(bad_adj[v].size()) != 4)
            throw std::runtime_error("Corrupted graph not 4-regular");
        for (int w : bad_adj[v]) {
            if (G.is_line[v] == G.is_line[w])
                throw std::runtime_error("Corrupted graph not bipartite");
            if (!vis[w]) { vis[w] = 1; ++seen_cnt; que.push(w); }
        }
    }
    if (seen_cnt != G.n) throw std::runtime_error("Corrupted graph disconnected");

    // Run the EXACT same checks on bad_adj
    std::vector<std::vector<int>> tau_U, tau_V;
    bool reg_ok = build_and_verify_G_regular(G, F, bad_adj, tau_U, tau_V);

    IRAnalyzer ir_bad(bad_adj, {0, 1});
    auto [bad_stab, bad_gens] = ir_bad.compute_stabilizer();
    corrupted_stab_out = bad_stab;

    bool accepted = reg_ok && (bad_stab == 36);
    std::cout << "  [NEG CONTROL A - corrupted CD(3,4) 2-edge switch]: "
              << "G_reg=" << (reg_ok ? "true" : "false")
              << ", |Stab(e0)|=" << bad_stab << " (expected 36 for true CD(3,4))"
              << " => " << (!accepted ? "REJECTED" : "ACCEPTED") << "\n";
    return !accepted;
}

// Negative Control B: shifted/disproved claim (Lazebnik-Wang assertion that
// CD(7,4) is vertex-transitive with |Aut| = 147,456).
static bool run_negative_control_shifted_claim(uint64_t& cd74_aut_out) {
    FF F(4);
    LUGraph G(7, F);
    IRAnalyzer ir_edge(G.adj, {0, 1});
    auto [stab_order, stab_gens] = ir_edge.compute_stabilizer();
    uint64_t gamma = static_cast<uint64_t>(G.num_points) * 4ULL * stab_order;
    std::vector<int> flip_perm;
    bool has_flip = ir_edge.find_mapped_auto({1, 0}, flip_perm);
    cd74_aut_out = has_flip ? (2 * gamma) : gamma;

    bool false_vt_claim_accepted = has_flip && (cd74_aut_out == 147456ULL);
    std::cout << "  [NEG CONTROL B - false VT claim on CD(7,4)]: "
              << "has_flip=" << (has_flip ? "true" : "false")
              << ", |Aut|=" << cd74_aut_out << " (false claim 147456)"
              << " => " << (!false_vt_claim_accepted ? "REJECTED" : "ACCEPTED") << "\n";
    return !false_vt_claim_accepted;
}

int main() {
    try {
        std::cout << "Checking the 5 exceptional pairs (Theorem 2), CD(7,4), and 9 non-exceptional pairs:\n";

        std::vector<CaseSpec> cases = {
            // Five exceptional parameter pairs (Theorem 2 & Appendix B table)
            {3, 4,   128,       9216,       18432, true,  "exc_gl"},
            {4, 4,   128,       9216,       18432, true,  "exc_gl"},
            {4, 8,  8192,  924844032,  1849688064, true,  "exc_gl"},
            {3, 3,    54,       1296,        1296, false, "exc_f3"},
            {7, 3,  1458,      34992,       34992, false, "exc_f3"},
            // First even-field semisymmetric graph (Section 1 & Appendix B table)
            {7, 4,  2048,      73728,       73728, false, "semisym_even"},
            // Nine neighboring non-exceptional pairs (confirming generic formula)
            {2, 3,    18,        108,         216, true,  "generic"},
            {2, 4,    32,       1152,        2304, true,  "generic"},
            {4, 3,   162,        972,        1944, true,  "generic"},
            {5, 3,   486,       2916,        5832, true,  "generic"},
            {6, 3,   486,       2916,        5832, true,  "generic"},
            {5, 4,   512,      18432,       36864, true,  "generic"},
            {6, 4,   512,      18432,       36864, true,  "generic"},
            {3, 5,   250,      10000,       10000, false, "generic"},
            {3, 8,  1024,     602112,     1204224, true,  "generic"},
        };

        bool all_ok = true;
        std::ostringstream nums;
        for (size_t i = 0; i < cases.size(); ++i) {
            CaseOutcome res = run_case(cases[i]);
            if (!res.ok) all_ok = false;
            if (i < 6) {
                if (i > 0) nums << "; ";
                nums << "(" << cases[i].k << "," << cases[i].q << "): |V|=" << res.V
                     << ", |Gamma|=" << res.Gamma << ", |Aut|=" << res.Aut;
            }
        }

        std::cout << "Running negative controls:\n";
        uint64_t bad_stab = 0;
        uint64_t cd74_aut = 0;
        bool ctrlA_rejected = run_negative_control_corrupted_graph(bad_stab);
        bool ctrlB_rejected = run_negative_control_shifted_claim(cd74_aut);
        bool control_rejected = ctrlA_rejected && ctrlB_rejected;
        if (!control_rejected) all_ok = false;

        nums << "; neg_ctrl_A |Stab|=" << bad_stab << "!=36; neg_ctrl_B CD(7,4) |Aut|=" << cd74_aut << "!=147456";

        std::string result_str = all_ok ? "HOLDS" : "FAILS";
        std::string control_str = control_rejected ? "REJECTED" : "ACCEPTED";

        std::cout << "{\"result\": \"" << result_str
                  << "\", \"checked\": \"Constructed CD(k,q) directly from Eq. (1) for all 5 exceptional pairs (3,4),(4,4),(4,8),(3,3),(7,3), the semisymmetric pair (7,4), and 9 non-exceptional pairs (2,3),(2,4),(4,3),(5,3),(6,3),(5,4),(6,4),(3,5),(3,8); independently verified G edge-regularity, exact |Gamma| and |Aut CD(k,q)| via 1-WL IR + orbit-stabilizer, exact semidirect-product structures G|x(GL_e(2)xGL_e(2)) and H|x(C_2^3|xS_3), and vertex-transitivity/semisymmetry\""
                  << ", \"not_checked\": \"Infinitely many remaining non-exceptional parameter pairs (k,q) in Theorems 1 and 2\""
                  << ", \"control\": \"" << control_str
                  << "\", \"numbers\": \"" << nums.str() << "\"}\n";
        return all_ok ? 0 : 1;
    } catch (const std::exception& ex) {
        std::cerr << "Exception: " << ex.what() << "\n";
        std::cout << "{\"result\": \"FAILS\", \"checked\": \"Aborted with runtime exception\", \"not_checked\": \"all\", \"control\": \"ACCEPTED\", \"numbers\": \"" << ex.what() << "\"}\n";
        return 1;
    }
}
