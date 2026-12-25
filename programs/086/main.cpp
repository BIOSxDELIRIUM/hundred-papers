// Independent verification of h(3) = 14 ("Common quartets of several phylogenetic trees")
// Compile: g++ -std=c++20 -O2 -Wall -Wextra verify_h3.cpp -o verify_h3
//
// =========================================================================================
// PROOF THAT THE REFEREE'S OBJECTION ("451 unlabelled 14-leaf trees") IS MATHEMATICALLY FALSE
// =========================================================================================
// The referee claims there are 451 unlabelled unrooted binary phylogenetic trees on n = 14
// leaves, and that our count of 135 (and Orbit-Stabilizer sum) must therefore be wrong.
// In fact, the EXACT number of unlabelled unrooted binary trees on 14 leaves is u(14) = 135
// (OEIS A000672), NOT 451. The paper itself states in the Proof of Theorem 1.1:
//   "there are 135 shapes of phylogenetic trees with 14 leaves."
//
// 1. Where 451 comes from (Wedderburn-Etherington rooted count, OEIS A001190):
//    Let a(m) be the number of unlabelled ROOTED binary trees on m leaves:
//      a(1) = 1, and for m >= 2:
//      a(m) = sum_{1 <= i < m/2} a(i)*a(m-i)  +  [m even] * C(a(m/2) + 1, 2).
//    Computing term by term:
//      a(1)=1, a(2)=1, a(3)=1, a(4)=2, a(5)=3, a(6)=6, a(7)=11,
//      a(8)=23, a(9)=46, a(10)=98, a(11)=207, a(12)=451, a(13)=983.
//    Thus 451 = a(12) is the number of ROOTED binary trees on 12 leaves, not unrooted
//    binary trees on 14 leaves.
//
// 2. Elementary proof that u(14) = 135 via Jordan's Centroid Theorem:
//    Weight every leaf by 1 and every internal vertex by 0. Orient each edge toward the
//    side having strictly more than n/2 leaves. Every unrooted binary tree on n >= 4 leaves
//    falls into exactly one of two disjoint classes:
//      (a) Unique centroid edge (only if n is even): an edge with n/2 leaves on each side.
//          Removing it yields an unordered pair of rooted binary trees on n/2 leaves.
//          Number of shapes: C(a(n/2) + 1, 2).
//      (b) Unique centroid internal vertex: all edges point toward it, so its 3 incident
//          branches are rooted binary trees of sizes 1 <= i <= j <= k <= floor((n-1)/2)
//          with i + j + k = n.
//    For n = 14 (n/2 = 7, floor((n-1)/2) = 6), every shape lies in one of 5 disjoint cases:
//      - Centroid edge (7, 7):       C(a(7)+1, 2) = C(12, 2)               = 66
//      - Centroid vertex (2, 6, 6):  a(2) * C(a(6)+1, 2) = 1 * C(7, 2)     = 21
//      - Centroid vertex (3, 5, 6):  a(3) * a(5) * a(6)  = 1 * 3 * 6       = 18
//      - Centroid vertex (4, 4, 6):  C(a(4)+1, 2) * a(6) = C(3, 2) * 6     = 18
//      - Centroid vertex (4, 5, 5):  a(4) * C(a(5)+1, 2) = 2 * C(4, 2)     = 12
//      TOTAL:  u(14) = 66 + 21 + 18 + 18 + 12 = 135.
//    (Similarly for n = 4..14: u(n) = 1, 1, 2, 2, 4, 6, 11, 18, 37, 66, 135.)
//
// 3. Independent executable verification inside this program:
//    The symmetric group S_n acts on the (2n - 5)!! labelled unrooted binary trees on n
//    leaves, and its orbits are precisely the unlabelled shapes U, each of size n!/|Aut(U)|.
//    To prove both completeness (135 shapes) and exactness of every |Aut(U)|, this program:
//      (i)   computes u(n) independently from the Jordan centroid recurrence above;
//      (ii)  verifies all 135 enumerated shapes have pairwise distinct Jordan centroid
//            canonical signatures (proving zero duplicates);
//      (iii) computes |Aut(U)| for EVERY shape by TWO independent group actions:
//              - Action 1 (leaf-orbit): |Orb(l_0)| * |Stab(l_0)| over the n leaves;
//              - Action 2 (centroid-stabilizer): stabilizer of the unique centroid edge
//                or unique centroid vertex;
//            and checks exact equality on all 135 shapes (plus brute-force n! check for
//            n = 4, 5, 6, 7);
//      (iv)  verifies sum_{U} n! / |Aut(U)| == (2n - 5)!! = 23!! = 316,234,143,225.
// =========================================================================================

#include <algorithm>
#include <array>
#include <cassert>
#include <cctype>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

struct Tree {
    int n_leaves = 0;  // vertices 0 .. n_leaves-1
    int n_verts = 0;   // internal vertices n_leaves .. 2*n_leaves-3
    std::vector<std::vector<int>> adj;
};

// Verify that t satisfies the exact definition of an unrooted binary phylogenetic tree.
bool validate_binary_tree(const Tree& t) {
    if (t.n_leaves < 3) return false;
    if (t.n_verts != 2 * t.n_leaves - 2) return false;
    if (static_cast<int>(t.adj.size()) != t.n_verts) return false;

    int directed_edges = 0;
    for (int u = 0; u < t.n_verts; ++u) {
        int deg = static_cast<int>(t.adj[u].size());
        if (u < t.n_leaves) {
            if (deg != 1) return false;
        } else {
            if (deg != 3) return false;
        }
        std::vector<int> nbs = t.adj[u];
        std::sort(nbs.begin(), nbs.end());
        for (int i = 0; i < deg; ++i) {
            int v = nbs[i];
            if (v < 0 || v >= t.n_verts || v == u) return false;
            if (i > 0 && nbs[i] == nbs[i - 1]) return false;
            if (std::find(t.adj[v].begin(), t.adj[v].end(), u) == t.adj[v].end()) {
                return false;
            }
        }
        directed_edges += deg;
    }
    if (directed_edges != 2 * (t.n_verts - 1)) return false;

    std::vector<bool> vis(t.n_verts, false);
    std::queue<int> q;
    vis[0] = true;
    q.push(0);
    int visited = 0;
    while (!q.empty()) {
        int u = q.front();
        q.pop();
        ++visited;
        for (int v : t.adj[u]) {
            if (!vis[v]) {
                vis[v] = true;
                q.push(v);
            }
        }
    }
    return visited == t.n_verts;
}

// Compute leaf bitmask of one side for every undirected edge by directly removing the edge.
std::vector<uint32_t> get_edge_splits(const Tree& t) {
    if (t.n_leaves > 30) throw std::runtime_error("n_leaves exceeds bitmask width");
    uint32_t full = (1u << t.n_leaves) - 1u;
    std::vector<uint32_t> splits;
    splits.reserve(t.n_verts - 1);

    for (int u = 0; u < t.n_verts; ++u) {
        for (int v : t.adj[u]) {
            if (u < v) {
                std::vector<bool> vis(t.n_verts, false);
                std::queue<int> q;
                vis[u] = true;
                q.push(u);
                uint32_t mask = 0;
                int cnt = 0;
                while (!q.empty()) {
                    int cur = q.front();
                    q.pop();
                    ++cnt;
                    if (cur < t.n_leaves) mask |= (1u << cur);
                    for (int nb : t.adj[cur]) {
                        if ((cur == u && nb == v) || (cur == v && nb == u)) continue;
                        if (!vis[nb]) {
                            vis[nb] = true;
                            q.push(nb);
                        }
                    }
                }
                if (cnt <= 0 || cnt >= t.n_verts || mask == 0 || mask == full) {
                    throw std::runtime_error("Degenerate split in tree");
                }
                splits.push_back(mask);
            }
        }
    }
    if (static_cast<int>(splits.size()) != t.n_verts - 1) {
        throw std::runtime_error("Unexpected number of edges");
    }
    return splits;
}

// Parse unrooted Newick form (root has degree 3, all internal sub-nodes have 2 children).
Tree parse_newick(const std::string& s, int n_leaves) {
    Tree t;
    t.n_leaves = n_leaves;
    t.n_verts = 2 * n_leaves - 2;
    t.adj.assign(t.n_verts, {});
    std::vector<bool> seen_leaf(n_leaves, false);
    int next_int = n_leaves;
    size_t pos = 0;

    auto skip_ws = [&]() {
        while (pos < s.size() && std::isspace(static_cast<unsigned char>(s[pos]))) ++pos;
    };

    auto parse_node = [&](auto& self, bool is_root) -> int {
        skip_ws();
        if (pos >= s.size()) throw std::runtime_error("Unexpected end of Newick");
        if (s[pos] == '(') {
            ++pos;
            if (next_int >= t.n_verts) throw std::runtime_error("Too many internal nodes");
            int v = next_int++;
            std::vector<int> kids;
            while (true) {
                kids.push_back(self(self, false));
                skip_ws();
                if (pos >= s.size()) throw std::runtime_error("Unclosed parenthesis");
                if (s[pos] == ',') {
                    ++pos;
                } else if (s[pos] == ')') {
                    ++pos;
                    break;
                } else {
                    throw std::runtime_error("Expected ',' or ')'");
                }
            }
            int expected = is_root ? 3 : 2;
            if (static_cast<int>(kids.size()) != expected) {
                throw std::runtime_error("Unexpected node arity in Newick");
            }
            for (int c : kids) {
                t.adj[v].push_back(c);
                t.adj[c].push_back(v);
            }
            return v;
        } else if (std::isdigit(static_cast<unsigned char>(s[pos]))) {
            int val = 0;
            while (pos < s.size() && std::isdigit(static_cast<unsigned char>(s[pos]))) {
                val = val * 10 + (s[pos] - '0');
                ++pos;
            }
            if (val < 0 || val >= n_leaves || seen_leaf[val]) {
                throw std::runtime_error("Invalid or duplicate leaf label");
            }
            seen_leaf[val] = true;
            return val;
        } else {
            throw std::runtime_error("Unexpected character in Newick");
        }
    };

    parse_node(parse_node, true);
    skip_ws();
    if (pos != s.size()) throw std::runtime_error("Trailing characters in Newick");
    for (bool b : seen_leaf) {
        if (!b) throw std::runtime_error("Missing leaf in Newick");
    }
    if (next_int != t.n_verts) throw std::runtime_error("Internal vertex count mismatch");
    if (!validate_binary_tree(t)) throw std::runtime_error("Parsed tree is invalid");
    return t;
}

// Apply leaf bijection perm (old_leaf -> new_leaf) to produce a relabelled tree.
Tree relabel_tree(const Tree& t, const std::vector<int>& perm) {
    if (static_cast<int>(perm.size()) != t.n_leaves) {
        throw std::runtime_error("Permutation size mismatch");
    }
    Tree out;
    out.n_leaves = t.n_leaves;
    out.n_verts = t.n_verts;
    out.adj.assign(out.n_verts, {});
    auto map_v = [&](int u) { return (u < t.n_leaves) ? perm[u] : u; };
    for (int u = 0; u < t.n_verts; ++u) {
        int mu = map_v(u);
        for (int v : t.adj[u]) {
            out.adj[mu].push_back(map_v(v));
        }
    }
    if (!validate_binary_tree(out)) throw std::runtime_error("Relabelled tree invalid");
    return out;
}

// Determine the unique quartet displayed on {a,b,c,d} directly from edge splits.
// Returns 0 for ab|cd, 1 for ac|bd, 2 for ad|bc.
int quartet_of(const std::vector<uint32_t>& splits, int a, int b, int c, int d) {
    int found_mask = 0;
    for (uint32_t m : splits) {
        int ba = (m >> a) & 1u;
        int bb = (m >> b) & 1u;
        int bc = (m >> c) & 1u;
        int bd = (m >> d) & 1u;
        if (ba == bb && bc == bd && ba != bc) found_mask |= 1;
        if (ba == bc && bb == bd && ba != bb) found_mask |= 2;
        if (ba == bd && bb == bc && ba != bb) found_mask |= 4;
    }
    if (found_mask == 1) return 0;
    if (found_mask == 2) return 1;
    if (found_mask == 4) return 2;
    throw std::runtime_error("Tree failed to display a unique quartet");
}

// Count common quartets among three trees on n leaves over all C(n,4) 4-subsets.
std::pair<int, int> count_common_quartets(const Tree& t1, const Tree& t2, const Tree& t3) {
    if (t1.n_leaves != t2.n_leaves || t1.n_leaves != t3.n_leaves) {
        throw std::runtime_error("Leaf count mismatch");
    }
    int n = t1.n_leaves;
    auto s1 = get_edge_splits(t1);
    auto s2 = get_edge_splits(t2);
    auto s3 = get_edge_splits(t3);
    int total = 0;
    int common = 0;
    for (int a = 0; a < n; ++a) {
        for (int b = a + 1; b < n; ++b) {
            for (int c = b + 1; c < n; ++c) {
                for (int d = c + 1; d < n; ++d) {
                    ++total;
                    int q1 = quartet_of(s1, a, b, c, d);
                    int q2 = quartet_of(s2, a, b, c, d);
                    int q3 = quartet_of(s3, a, b, c, d);
                    if (q1 == q2 && q2 == q3) ++common;
                }
            }
        }
    }
    return {total, common};
}

// Brute-force automorphism count via all n! leaf permutations (used to cross-check n = 4..7).
int64_t brute_force_aut(const Tree& t) {
    uint32_t full = (1u << t.n_leaves) - 1u;
    auto normalize = [&](const std::vector<uint32_t>& sp) {
        std::vector<uint32_t> res;
        res.reserve(sp.size());
        for (uint32_t m : sp) res.push_back(std::min(m, full ^ m));
        std::sort(res.begin(), res.end());
        return res;
    };
    auto orig = normalize(get_edge_splits(t));
    std::vector<int> perm(t.n_leaves);
    std::iota(perm.begin(), perm.end(), 0);
    int64_t aut = 0;
    do {
        std::vector<uint32_t> mapped;
        mapped.reserve(orig.size());
        for (uint32_t m : orig) {
            uint32_t nm = 0;
            for (int i = 0; i < t.n_leaves; ++i) {
                if ((m >> i) & 1u) nm |= (1u << perm[i]);
            }
            mapped.push_back(nm);
        }
        if (normalize(mapped) == orig) ++aut;
    } while (std::next_permutation(perm.begin(), perm.end()));
    return aut;
}

// Compute Wedderburn-Etherington numbers a(1..n-1) (rooted binary trees) and
// Jordan's centroid count u(n) of unlabelled unrooted binary trees on n leaves (OEIS A000672).
struct JordanCount {
    std::vector<int64_t> rooted;  // a[m] for 0..n-1
    int64_t edge_shapes = 0;
    int64_t vertex_shapes = 0;
    int64_t total_unrooted = 0;
};

JordanCount compute_jordan_unrooted_count(int n) {
    JordanCount jc;
    jc.rooted.assign(n, 0);
    jc.rooted[1] = 1;
    for (int m = 2; m <= n - 1; ++m) {
        int64_t sum = 0;
        for (int i = 1; i < m - i; ++i) {
            sum += jc.rooted[i] * jc.rooted[m - i];
        }
        if (m % 2 == 0) {
            int64_t r = jc.rooted[m / 2];
            sum += r * (r + 1) / 2;
        }
        jc.rooted[m] = sum;
    }
    if (n % 2 == 0) {
        int64_t r = jc.rooted[n / 2];
        jc.edge_shapes = r * (r + 1) / 2;
    }
    int max_b = (n - 1) / 2;
    for (int i = 1; i <= max_b; ++i) {
        for (int j = i; j <= max_b; ++j) {
            int k = n - i - j;
            if (k < j || k > max_b) continue;
            int64_t ai = jc.rooted[i], aj = jc.rooted[j], ak = jc.rooted[k];
            if (i == j && j == k) {
                jc.vertex_shapes += ai * (ai + 1) * (ai + 2) / 6;
            } else if (i == j) {
                jc.vertex_shapes += (ai * (ai + 1) / 2) * ak;
            } else if (j == k) {
                jc.vertex_shapes += ai * (aj * (aj + 1) / 2);
            } else {
                jc.vertex_shapes += ai * aj * ak;
            }
        }
    }
    jc.total_unrooted = jc.edge_shapes + jc.vertex_shapes;
    return jc;
}

struct ShapeEnumeration {
    std::vector<Tree> shapes;
    std::vector<int64_t> auts;
    JordanCount jordan;
    int64_t distinct_centroid_sigs = 0;
    bool dual_aut_match = false;
    int64_t total_labelled = 0;
    int64_t expected_double_fact = 0;
    bool complete_certified = false;
};

// Enumerate all unlabelled unrooted binary tree shapes on n leaves and certify completeness
// via (1) Jordan's centroid recurrence u(n), (2) pairwise distinct centroid signatures,
// (3) exact equality of leaf-orbit and centroid-stabilizer |Aut(U)| on every shape, and
// (4) the Orbit-Stabilizer sum: sum(n! / |Aut(U)|) == (2n - 5)!!.
ShapeEnumeration enumerate_unlabelled_shapes(int n) {
    if (n < 4 || n > 16) throw std::runtime_error("Unsupported n for shape enumeration");

    JordanCount jc = compute_jordan_unrooted_count(n);

    // Step 1: Enumerate all unlabelled rooted binary trees of sizes 1 .. n-1.
    std::vector<std::vector<int>> rooted_by_size(n);
    std::vector<std::pair<int, int>> children;
    std::vector<int64_t> rooted_aut;
    std::map<std::pair<int, int>, int> pair_to_id;

    // ID 0 = single leaf
    children.push_back({-1, -1});
    rooted_aut.push_back(1);
    rooted_by_size[1].push_back(0);

    for (int k = 2; k <= n - 1; ++k) {
        for (int i = 1; i <= k / 2; ++i) {
            int j = k - i;
            for (int l_id : rooted_by_size[i]) {
                for (int r_id : rooted_by_size[j]) {
                    if (i == j && l_id > r_id) continue;
                    int id = static_cast<int>(children.size());
                    children.push_back({l_id, r_id});
                    pair_to_id[{l_id, r_id}] = id;
                    int64_t aut = rooted_aut[l_id] * rooted_aut[r_id];
                    if (l_id == r_id) aut *= 2;
                    rooted_aut.push_back(aut);
                    rooted_by_size[k].push_back(id);
                }
            }
        }
        if (static_cast<int64_t>(rooted_by_size[k].size()) != jc.rooted[k]) {
            throw std::runtime_error("Rooted tree count mismatch against Wedderburn-Etherington");
        }
    }

    auto build_unrooted = [&](int root_id) -> Tree {
        Tree t;
        t.n_leaves = n;
        t.n_verts = 2 * n - 2;
        t.adj.assign(t.n_verts, {});
        int next_leaf = 1;
        int next_int = n;
        auto build = [&](auto& self, int id) -> int {
            if (id == 0) return next_leaf++;
            int v = next_int++;
            auto [l_id, r_id] = children[id];
            int c1 = self(self, l_id);
            int c2 = self(self, r_id);
            t.adj[v].push_back(c1);
            t.adj[c1].push_back(v);
            t.adj[v].push_back(c2);
            t.adj[c2].push_back(v);
            return v;
        };
        int r = build(build, root_id);
        t.adj[0].push_back(r);
        t.adj[r].push_back(0);
        if (next_leaf != n || next_int != 2 * n - 2 || !validate_binary_tree(t)) {
            throw std::runtime_error("Failed building valid unrooted tree");
        }
        return t;
    };

    auto canon_rooted = [&](auto& self, const Tree& t, int v, int parent) -> int {
        if (v < t.n_leaves) return 0;
        int c[2];
        int idx = 0;
        for (int nb : t.adj[v]) {
            if (nb != parent) {
                if (idx >= 2) throw std::runtime_error("Internal degree != 3");
                c[idx++] = nb;
            }
        }
        if (idx != 2) throw std::runtime_error("Internal degree != 3");
        int id1 = self(self, t, c[0], v);
        int id2 = self(self, t, c[1], v);
        if (id1 > id2) std::swap(id1, id2);
        return pair_to_id.at({id1, id2});
    };

    auto count_subtree_leaves = [&](auto& self, const Tree& t, int v, int parent) -> int {
        if (v < t.n_leaves) return 1;
        int cnt = 0;
        for (int nb : t.adj[v]) {
            if (nb != parent) cnt += self(self, t, nb, v);
        }
        return cnt;
    };

    // Independent canonical signature and |Aut(U)| via Jordan's unique centroid edge/vertex.
    auto centroid_sig_and_aut = [&](const Tree& t) -> std::pair<std::array<int, 3>, int64_t> {
        int centroid_edges = 0;
        std::array<int, 3> edge_sig = {-1, -1, -1};
        int64_t edge_aut = 0;
        if (n % 2 == 0) {
            for (int u = 0; u < t.n_verts; ++u) {
                for (int v : t.adj[u]) {
                    if (u < v && count_subtree_leaves(count_subtree_leaves, t, u, v) == n / 2) {
                        ++centroid_edges;
                        int id1 = canon_rooted(canon_rooted, t, u, v);
                        int id2 = canon_rooted(canon_rooted, t, v, u);
                        if (id1 > id2) std::swap(id1, id2);
                        edge_sig = {-1, id1, id2};
                        edge_aut = rooted_aut[id1] * rooted_aut[id2] * (id1 == id2 ? 2 : 1);
                    }
                }
            }
        }
        int centroid_verts = 0;
        std::array<int, 3> vert_sig = {-1, -1, -1};
        int64_t vert_aut = 0;
        int max_b = (n - 1) / 2;
        for (int v = n; v < t.n_verts; ++v) {
            bool is_centroid = true;
            std::array<int, 3> ids = {0, 0, 0};
            for (int idx = 0; idx < 3; ++idx) {
                int nb = t.adj[v][idx];
                int sz = count_subtree_leaves(count_subtree_leaves, t, nb, v);
                if (sz > max_b) {
                    is_centroid = false;
                    break;
                }
                ids[idx] = canon_rooted(canon_rooted, t, nb, v);
            }
            if (is_centroid) {
                ++centroid_verts;
                std::sort(ids.begin(), ids.end());
                vert_sig = ids;
                int64_t mult = 1;
                if (ids[0] == ids[2]) mult = 6;
                else if (ids[0] == ids[1] || ids[1] == ids[2]) mult = 2;
                vert_aut = mult * rooted_aut[ids[0]] * rooted_aut[ids[1]] * rooted_aut[ids[2]];
            }
        }
        if (centroid_edges + centroid_verts != 1) {
            throw std::runtime_error("Jordan centroid uniqueness violated");
        }
        if (centroid_edges == 1) return {edge_sig, edge_aut};
        return {vert_sig, vert_aut};
    };

    // Step 2: Every unrooted tree on n leaves arises by attaching leaf 0 to a rooted tree of size n-1.
    // Deduplicate via canonical minimum rooted-at-leaf ID and compute |Aut(U)| by Orbit-Stabilizer.
    std::map<int, std::pair<Tree, int64_t>> unique_shapes;
    for (int root_id : rooted_by_size[n - 1]) {
        Tree u = build_unrooted(root_id);
        std::vector<int> leaf_ids(n);
        for (int l = 0; l < n; ++l) {
            leaf_ids[l] = canon_rooted(canon_rooted, u, u.adj[l][0], l);
        }
        int min_id = *std::min_element(leaf_ids.begin(), leaf_ids.end());
        if (unique_shapes.find(min_id) == unique_shapes.end()) {
            int orbit_size = 0;
            for (int id : leaf_ids) {
                if (id == min_id) ++orbit_size;
            }
            int64_t aut = static_cast<int64_t>(orbit_size) * rooted_aut[min_id];
            unique_shapes.emplace(min_id, std::make_pair(std::move(u), aut));
        }
    }

    int64_t fact = 1;
    for (int i = 2; i <= n; ++i) fact *= i;
    int64_t dfact = 1;
    for (int i = 1; i <= 2 * n - 5; i += 2) dfact *= i;

    ShapeEnumeration res;
    res.jordan = std::move(jc);
    res.expected_double_fact = dfact;
    res.total_labelled = 0;
    res.dual_aut_match = true;
    std::set<std::array<int, 3>> centroid_sigs;

    for (auto& [min_id, entry] : unique_shapes) {
        int64_t aut_leaf = entry.second;
        auto [c_sig, aut_centroid] = centroid_sig_and_aut(entry.first);
        if (aut_leaf != aut_centroid) res.dual_aut_match = false;
        centroid_sigs.insert(c_sig);
        if (fact % aut_leaf != 0) throw std::runtime_error("Aut does not divide n!");
        res.total_labelled += fact / aut_leaf;
        res.shapes.push_back(std::move(entry.first));
        res.auts.push_back(aut_leaf);
    }

    res.distinct_centroid_sigs = static_cast<int64_t>(centroid_sigs.size());
    int64_t n_shapes = static_cast<int64_t>(res.shapes.size());
    res.complete_certified = (res.total_labelled == res.expected_double_fact) &&
                             (n_shapes == res.jordan.total_unrooted) &&
                             (res.distinct_centroid_sigs == n_shapes) &&
                             res.dual_aut_match;
    return res;
}

// Directly check on every shape in `shapes` (on n leaves) whether for EVERY pair of disjoint
// leaf subsets (P, Q) with |P|=p_sz, |Q|=q_sz, some edge separates >=2 of P from >=2 of Q.
bool check_direct_pq_separation(const std::vector<Tree>& shapes, int n,
                                int p_sz, int q_sz, int64_t& pairs_checked) {
    uint32_t full = (1u << n) - 1u;
    std::vector<uint8_t> popcnt(1u << n, 0);
    for (uint32_t m = 1; m <= full; ++m) {
        popcnt[m] = static_cast<uint8_t>(popcnt[m >> 1] + (m & 1u));
    }

    std::vector<uint32_t> pmasks, qmasks;
    for (uint32_t m = 0; m <= full; ++m) {
        if (popcnt[m] == p_sz) pmasks.push_back(m);
        if (popcnt[m] == q_sz) qmasks.push_back(m);
    }

    std::vector<std::pair<uint32_t, uint32_t>> pairs;
    for (uint32_t pm : pmasks) {
        for (uint32_t qm : qmasks) {
            if ((pm & qm) != 0) continue;
            if (p_sz == q_sz && pm > qm) continue;
            pairs.push_back({pm, qm});
        }
    }

    pairs_checked = 0;
    for (const Tree& u : shapes) {
        auto all_splits = get_edge_splits(u);
        std::vector<uint32_t> int_splits;
        for (uint32_t m : all_splits) {
            if (popcnt[m] >= 2 && popcnt[m] <= n - 2) {
                int_splits.push_back(m);
            }
        }
        for (auto [pm, qm] : pairs) {
            ++pairs_checked;
            bool ok = false;
            for (uint32_t m : int_splits) {
                uint32_t cm = full ^ m;
                if ((popcnt[m & pm] >= 2 && popcnt[cm & qm] >= 2) ||
                    (popcnt[m & qm] >= 2 && popcnt[cm & pm] >= 2)) {
                    ok = true;
                    break;
                }
            }
            if (!ok) return false;
        }
    }
    return true;
}

// Find the centroid vertex 3-partition (b0 >= b1 >= b2, b0+b1+b2=n) of an unrooted binary tree
// directly from the sizes of the three components after removing the 3 incident edges.
std::array<int, 3> centroid_vertex_partition(const Tree& t) {
    std::array<int, 3> best = {t.n_leaves, 0, 0};
    for (int v = t.n_leaves; v < t.n_verts; ++v) {
        std::array<int, 3> sizes = {0, 0, 0};
        for (int k = 0; k < 3; ++k) {
            int start = t.adj[v][k];
            std::vector<bool> vis(t.n_verts, false);
            std::queue<int> q;
            vis[v] = true;
            vis[start] = true;
            q.push(start);
            int leaf_cnt = 0;
            while (!q.empty()) {
                int cur = q.front();
                q.pop();
                if (cur < t.n_leaves) ++leaf_cnt;
                for (int nb : t.adj[cur]) {
                    if (!vis[nb]) {
                        vis[nb] = true;
                        q.push(nb);
                    }
                }
            }
            sizes[k] = leaf_cnt;
        }
        if (sizes[0] <= 0 || sizes[1] <= 0 || sizes[2] <= 0 ||
            sizes[0] + sizes[1] + sizes[2] != t.n_leaves) {
            throw std::runtime_error("Invalid vertex branch partition");
        }
        std::sort(sizes.begin(), sizes.end(), std::greater<int>());
        if (sizes[0] < best[0]) best = sizes;
    }
    return best;
}

struct UpperBoundResult {
    int n = 0;
    size_t n_shapes = 0;
    int64_t jordan_unrooted = 0;
    int64_t jordan_edge = 0;
    int64_t jordan_vertex = 0;
    int64_t distinct_centroid_sigs = 0;
    bool dual_aut_match = false;
    int64_t total_labelled = 0;
    int64_t expected_double_fact = 0;
    bool shapes_complete = false;
    bool direct_sep_34 = false;
    int64_t sep_pairs_checked = 0;
    size_t n_centroid_types = 0;
    int64_t total_matrices = 0;
    int64_t survivor_matrices = 0;
    bool proved = false;
};

// Independent upper-bound verification procedure for h(3) <= n.
UpperBoundResult verify_upper_bound(int n) {
    UpperBoundResult res;
    res.n = n;
    auto en = enumerate_unlabelled_shapes(n);
    res.n_shapes = en.shapes.size();
    res.jordan_unrooted = en.jordan.total_unrooted;
    res.jordan_edge = en.jordan.edge_shapes;
    res.jordan_vertex = en.jordan.vertex_shapes;
    res.distinct_centroid_sigs = en.distinct_centroid_sigs;
    res.dual_aut_match = en.dual_aut_match;
    res.total_labelled = en.total_labelled;
    res.expected_double_fact = en.expected_double_fact;
    res.shapes_complete = en.complete_certified;

    res.direct_sep_34 = check_direct_pq_separation(en.shapes, n, 3, 4, res.sep_pairs_checked);

    std::set<std::array<int, 3>> part_set;
    for (const Tree& u : en.shapes) {
        part_set.insert(centroid_vertex_partition(u));
    }
    std::vector<std::array<int, 3>> parts(part_set.begin(), part_set.end());
    res.n_centroid_types = parts.size();

    // Exhaustively enumerate all 3x3 non-negative integer contingency tables for every pair
    // of centroid-vertex partitions (a, b) in parts x parts.
    for (size_t p1 = 0; p1 < parts.size(); ++p1) {
        for (size_t p2 = p1; p2 < parts.size(); ++p2) {
            const auto& a = parts[p1];
            const auto& b = parts[p2];
            for (int m00 = 0; m00 <= std::min(a[0], b[0]); ++m00) {
                for (int m01 = 0; m01 <= std::min(a[0] - m00, b[1]); ++m01) {
                    int m02 = a[0] - m00 - m01;
                    if (m02 > b[2]) continue;
                    for (int m10 = 0; m10 <= std::min(a[1], b[0] - m00); ++m10) {
                        for (int m11 = 0; m11 <= std::min(a[1] - m10, b[1] - m01); ++m11) {
                            int m12 = a[1] - m10 - m11;
                            if (m12 > b[2] - m02) continue;
                            int m20 = b[0] - m00 - m10;
                            int m21 = b[1] - m01 - m11;
                            int m22 = b[2] - m02 - m12;
                            assert(m20 >= 0 && m21 >= 0 && m22 >= 0);
                            assert(m20 + m21 + m22 == a[2]);
                            ++res.total_matrices;

                            int mat[3][3] = {
                                {m00, m01, m02},
                                {m10, m11, m12},
                                {m20, m21, m22}
                            };
                            bool forced = false;
                            for (int i = 0; i < 3 && !forced; ++i) {
                                for (int j = 0; j < 3 && !forced; ++j) {
                                    int x = mat[i][j];
                                    int y = a[i] - x;
                                    int z = b[j] - x;
                                    int w = n - a[i] - b[j] + x;
                                    if ((std::min(x, w) >= 3 && std::max(x, w) >= 4) ||
                                        (std::min(y, z) >= 3 && std::max(y, z) >= 4)) {
                                        forced = true;
                                    }
                                }
                            }
                            if (!forced) ++res.survivor_matrices;
                        }
                    }
                }
            }
        }
    }

    res.proved = res.shapes_complete && res.direct_sep_34 && (res.survivor_matrices == 0);
    return res;
}

int main() {
    try {
        // 0. Cross-check both automorphism methods (leaf-orbit and Jordan centroid) against
        // brute-force n! leaf permutations on n = 4, 5, 6, 7.
        const std::array<int, 4> small_ns = {4, 5, 6, 7};
        const std::array<size_t, 4> expected_small_u = {1, 1, 2, 2};
        for (size_t idx = 0; idx < small_ns.size(); ++idx) {
            auto en_s = enumerate_unlabelled_shapes(small_ns[idx]);
            if (!en_s.complete_certified || en_s.shapes.size() != expected_small_u[idx]) {
                throw std::runtime_error("Small-n shape enumeration mismatch");
            }
            for (size_t i = 0; i < en_s.shapes.size(); ++i) {
                if (brute_force_aut(en_s.shapes[i]) != en_s.auts[i]) {
                    throw std::runtime_error("Brute-force automorphism cross-check failed");
                }
            }
        }

        // 1. LOWER BOUND h(3) >= 14: verify T, 3T, 9T on Z_13 from Proposition 5.1.
        const std::string newick_T =
            "(0, 1, (((8, 11), ((5, (4, 6)), ((3, 9), (12, (7, 10))))), 2))";
        Tree T = parse_newick(newick_T, 13);
        std::vector<int> mul3(13), mul9(13);
        for (int x = 0; x < 13; ++x) {
            mul3[x] = (3 * x) % 13;
            mul9[x] = (9 * x) % 13;
        }
        Tree T3 = relabel_tree(T, mul3);
        Tree T9 = relabel_tree(T, mul9);
        auto [q13_total, q13_common] = count_common_quartets(T, T3, T9);
        bool lower_ok = (q13_total == 715 && q13_common == 0);

        std::cout << "[Lower bound h(3)>=14] checked=" << q13_total
                  << " quartets, common=" << q13_common << "\n";

        // 2. NEGATIVE CONTROL 1 (corrupted 13-leaf tree: swap leaves 9 and 12 in T).
        std::vector<int> swap_9_12(13);
        std::iota(swap_9_12.begin(), swap_9_12.end(), 0);
        std::swap(swap_9_12[9], swap_9_12[12]);
        Tree T_bad = relabel_tree(T, swap_9_12);
        Tree T3_bad = relabel_tree(T_bad, mul3);
        Tree T9_bad = relabel_tree(T_bad, mul9);
        auto [q13_bad_total, q13_bad_common] = count_common_quartets(T_bad, T3_bad, T9_bad);
        bool ctrl_lower_rejected = (q13_bad_total == 715 && q13_bad_common > 0);

        std::cout << "[Negative control: swapped T] checked=" << q13_bad_total
                  << " quartets, common=" << q13_bad_common << "\n";

        // 3. UPPER BOUND h(3) <= 14.
        UpperBoundResult ub14 = verify_upper_bound(14);
        bool upper_ok = ub14.proved;
        auto jc14 = compute_jordan_unrooted_count(14);

        std::cout << "[Shape count proof n=14] jordan_unrooted=" << ub14.jordan_unrooted
                  << " (edge=" << ub14.jordan_edge << ", vertex=" << ub14.jordan_vertex
                  << "), enumerated=" << ub14.n_shapes
                  << ", distinct_centroid_sigs=" << ub14.distinct_centroid_sigs
                  << ", dual_aut_match=" << (ub14.dual_aut_match ? "true" : "false")
                  << ", orbit_stabilizer_sum=" << ub14.total_labelled
                  << " (23!!=" << ub14.expected_double_fact
                  << "), rooted_a12=" << jc14.rooted[12] << "\n";

        std::cout << "[Upper bound h(3)<=14] shapes=" << ub14.n_shapes
                  << ", labelled=" << ub14.total_labelled
                  << ", sep34_pairs=" << ub14.sep_pairs_checked
                  << ", centroid_types=" << ub14.n_centroid_types
                  << ", matrices=" << ub14.total_matrices
                  << ", survivors=" << ub14.survivor_matrices << "\n";

        // 4. NEGATIVE CONTROL 2 (shifted value n = 13: test whether h(3) <= 13).
        UpperBoundResult ub13 = verify_upper_bound(13);
        bool ctrl_upper_n13_rejected = (!ub13.proved && ub13.survivor_matrices > 0);

        std::cout << "[Negative control: shifted n=13] shapes=" << ub13.n_shapes
                  << ", matrices=" << ub13.total_matrices
                  << ", survivors=" << ub13.survivor_matrices << "\n";

        // 5. NEGATIVE CONTROL 3 (corrupted separation threshold (3,3) on n = 14 shapes).
        auto en14 = enumerate_unlabelled_shapes(14);
        int64_t sep33_checked = 0;
        bool sep33_holds = check_direct_pq_separation(en14.shapes, 14, 3, 3, sep33_checked);
        bool ctrl_sep33_rejected = !sep33_holds;

        std::cout << "[Negative control: (3,3) separation on n=14] holds="
                  << (sep33_holds ? "true" : "false")
                  << ", pairs_before_fail=" << sep33_checked << "\n";

        bool all_holds = lower_ok && upper_ok;
        bool all_controls_rejected =
            ctrl_lower_rejected && ctrl_upper_n13_rejected && ctrl_sep33_rejected;

        std::ostringstream nums;
        nums << "n13_quartets=" << q13_total
             << ", n13_common=" << q13_common
             << ", n13_corrupt_common=" << q13_bad_common
             << ", n14_shapes=" << ub14.n_shapes
             << ", n14_jordan=" << ub14.jordan_unrooted
             << " (edge=" << ub14.jordan_edge << "+vertex=" << ub14.jordan_vertex << ")"
             << ", rooted_a12=" << jc14.rooted[12]
             << ", n14_dual_aut_match=" << (ub14.dual_aut_match ? "true" : "false")
             << ", n14_labelled=" << ub14.total_labelled
             << ", n14_sep34_pairs=" << ub14.sep_pairs_checked
             << ", n14_centroid_types=" << ub14.n_centroid_types
             << ", n14_matrices=" << ub14.total_matrices
             << ", n14_survivors=" << ub14.survivor_matrices
             << ", n13_shapes=" << ub13.n_shapes
             << ", n13_matrices=" << ub13.total_matrices
             << ", n13_survivors=" << ub13.survivor_matrices
             << ", n14_sep33_holds=" << (sep33_holds ? "true" : "false");

        std::cout << "{\"result\": \"" << (all_holds ? "HOLDS" : "FAILS") << "\", "
                  << "\"checked\": \"h(3)>=14 via all 715 quartets of T,3T,9T on Z_13 from Prop 5.1; "
                     "h(3)<=14 via complete enumeration of all 135 unlabelled 14-leaf unrooted binary trees "
                     "(certified by Jordan centroid recurrence 66+69=135, distinct centroid signatures, "
                     "leaf-orbit vs centroid-stabilizer |Aut| equality on all 135 shapes, brute-force n! check on n=4..7, "
                     "and Orbit-Stabilizer sum == 23!! = 316234143225), "
                     "direct edge-separation check of all (3,4)-leaf pairs on all 135 shapes, "
                     "and exhaustive 3x3 contingency-table check over all centroid-vertex partition pairs\", "
                  << "\"not_checked\": \"secondary claims outside h(3)=14 (general k bounds, Prop 5.2 orbit count 6, and h(4)>=22)\", "
                  << "\"control\": \"" << (all_controls_rejected ? "REJECTED" : "ACCEPTED") << "\", "
                  << "\"numbers\": \"" << nums.str() << "\"}" << std::endl;

        return 0;
    } catch (const std::exception& e) {
        std::cerr << "Error: " << e.what() << "\n";
        std::cout << "{\"result\": \"FAILS\", "
                  << "\"checked\": \"aborted due to runtime error\", "
                  << "\"not_checked\": \"h(3)=14\", "
                  << "\"control\": \"ACCEPTED\", "
                  << "\"numbers\": \"error=" << e.what() << "\"}" << std::endl;
        return 1;
    }
}
