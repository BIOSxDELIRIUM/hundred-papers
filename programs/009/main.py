#!/usr/bin/env python3
"""
Independent replication of the finite claim in:
"Sharp Equitable DP-Coloring Thresholds" (Peiwei Wu and Qian Peng)

Claim checked (Abstract & Proposition 8 at D=4, k=9):
  Already at D=4 and k=9, there is a finite 4-regular graph G of order
  divisible by 9 such that for every 9-vertex block X in V(G), there exist a
  plain 9-cover of G and a balanced DP-coloring of G - X with no injective
  extension to X (while rotating the exterior colors on the explicit 9-vertex
  block restores a globally balanced DP-coloring on the same cover).
"""

from collections import deque
from itertools import combinations_with_replacement, permutations
import json
import random


# ---------------------------------------------------------------------------
# 1. Exact DP-coloring verification and backtracking solver
# ---------------------------------------------------------------------------

def is_valid_partial_matching(pairs, k):
    """Check that `pairs` is a valid partial matching on {1..k} x {1..k}."""
    left_used = set()
    right_used = set()
    for cu, cv in pairs:
        if not (1 <= cu <= k and 1 <= cv <= k):
            return False
        if cu in left_used or cv in right_used:
            return False
        left_used.add(cu)
        right_used.add(cv)
    return True


def find_injective_dp_coloring(n_verts, lists, sym_matchings):
    """
    Exact MRV backtracking search for an injective map c: {0..n_verts-1} -> {1..k}
    such that c[v] in lists[v] for all v and no (c[u], c[v]) is in sym_matchings[(u, v)].
    Returns a valid list `c` if one exists, else None.
    """
    adj_forb = [[] for _ in range(n_verts)]
    for (u, v), pairs in sym_matchings.items():
        if not pairs:
            continue
        mp = {}
        for cu, cv in pairs:
            mp.setdefault(cu, set()).add(cv)
        adj_forb[u].append((v, mp))

    order = sorted(range(n_verts), key=lambda v: len(lists[v]))
    assignment = [None] * n_verts
    used = set()

    def backtrack(count):
        if count == n_verts:
            return list(assignment)
        best_v = -1
        best_cands = None
        for v in order:
            if assignment[v] is not None:
                continue
            cands = []
            for col in lists[v]:
                if col in used:
                    continue
                ok = True
                for nb, mp in adj_forb[v]:
                    nb_col = assignment[nb]
                    if nb_col is not None and nb_col in mp.get(col, ()):
                        ok = False
                        break
                if ok:
                    cands.append(col)
            if not cands:
                return None
            if best_cands is None or len(cands) < len(best_cands):
                best_v = v
                best_cands = cands
                if len(best_cands) == 1:
                    break
        for col in best_cands:
            assignment[best_v] = col
            used.add(col)
            res = backtrack(count + 1)
            if res is not None:
                return res
            used.remove(col)
            assignment[best_v] = None
        return None

    return backtrack(0)


def verify_full_dp_coloring(adj, cover, coloring, k):
    """Independently verify a global balanced DP-coloring on the whole graph."""
    n = len(adj)
    if len(coloring) != n or n % k != 0:
        return False, "wrong_size"
    counts = [0] * (k + 1)
    for u in range(n):
        cu = coloring[u]
        if not (1 <= cu <= k):
            return False, "invalid_color"
        counts[cu] += 1
    target = n // k
    if any(counts[c] != target for c in range(1, k + 1)):
        return False, "not_balanced"
    for u in range(n):
        for v in adj[u]:
            if u < v:
                pairs = cover.get((u, v), ())
                if (coloring[u], coloring[v]) in pairs:
                    return False, f"forbidden_pair_on_edge_{(u, v)}"
    return True, "ok"


# ---------------------------------------------------------------------------
# 2. Independent enumeration of all nonisomorphic 9-vertex forests (Delta <= 4)
# ---------------------------------------------------------------------------

def rooted_tuple_to_adj(rt):
    """Convert a nested-tuple rooted tree into an undirected adjacency list."""
    adj = []

    def dfs(node, parent):
        idx = len(adj)
        adj.append([])
        if parent != -1:
            adj[idx].append(parent)
            adj[parent].append(idx)
        for ch in node:
            dfs(ch, idx)

    dfs(rt, -1)
    return adj


def canonical_unrooted_tree_key(adj):
    """Exact AHU canonical key of an unrooted tree via its 1 or 2 centers."""
    m = len(adj)
    if m == 1:
        return ()
    deg = [len(adj[u]) for u in range(m)]
    alive = set(range(m))
    while len(alive) > 2:
        leaves = [u for u in alive if deg[u] <= 1]
        for u in leaves:
            alive.remove(u)
            for v in adj[u]:
                if v in alive:
                    deg[v] -= 1

    def ahu(u, parent):
        return tuple(sorted(ahu(v, u) for v in adj[u] if v != parent))

    return min(ahu(c, -1) for c in alive)


def canonical_forest_key(adj):
    """Exact canonical key of an undirected forest as a sorted tuple of tree keys."""
    n = len(adj)
    vis = [False] * n
    comp_keys = []
    for s in range(n):
        if vis[s]:
            continue
        nodes = []
        q = deque([s])
        vis[s] = True
        edges = 0
        while q:
            u = q.popleft()
            nodes.append(u)
            for v in adj[u]:
                edges += 1
                if not vis[v]:
                    vis[v] = True
                    q.append(v)
        assert edges == 2 * (len(nodes) - 1), "Component is not a tree"
        idx_map = {u: i for i, u in enumerate(nodes)}
        sub_adj = [[idx_map[v] for v in adj[u]] for u in nodes]
        comp_keys.append((len(nodes), canonical_unrooted_tree_key(sub_adj)))
    return tuple(sorted(comp_keys))


def enumerate_trees_max_deg(max_n, max_deg):
    """
    Independently enumerate all nonisomorphic unrooted trees on 1..max_n vertices
    with maximum degree <= max_deg.
    """
    # Rooted subtrees where every node has <= max_deg - 1 children
    sub = {1: [()]}
    for m in range(2, max_n + 1):
        res = []

        def build(rem, max_part, parts_left, acc):
            if rem == 0:
                res.append(tuple(sorted(acc)))
                return
            if parts_left == 0:
                return
            for p in range(min(rem, max_part), 0, -1):
                for c in range(1, min(parts_left, rem // p) + 1):
                    for combo in combinations_with_replacement(sub[p], c):
                        build(rem - c * p, p - 1, parts_left - c, acc + list(combo))

        build(m - 1, m - 1, max_deg - 1, [])
        sub[m] = sorted(set(res))

    # Unrooted trees: root may have up to max_deg children from `sub`
    unrooted = {1: [[[]]]}
    for m in range(2, max_n + 1):
        seen = {}

        def build_root(rem, max_part, parts_left, acc):
            if rem == 0:
                rt = tuple(sorted(acc))
                adj = rooted_tuple_to_adj(rt)
                assert len(adj) == m
                assert max(len(adj[u]) for u in range(m)) <= max_deg
                key = canonical_unrooted_tree_key(adj)
                if key not in seen:
                    seen[key] = adj
                return
            if parts_left == 0:
                return
            for p in range(min(rem, max_part), 0, -1):
                for c in range(1, min(parts_left, rem // p) + 1):
                    for combo in combinations_with_replacement(sub[p], c):
                        build_root(rem - c * p, p - 1, parts_left - c, acc + list(combo))

        build_root(m - 1, m - 1, max_deg, [])
        unrooted[m] = [seen[k] for k in sorted(seen)]
    return unrooted


def enumerate_forests(n, max_deg):
    """Enumerate all nonisomorphic n-vertex forests with max degree <= max_deg."""
    trees = enumerate_trees_max_deg(n, max_deg)
    forests = []

    def gen_partitions(rem, max_part, acc):
        if rem == 0:
            yield acc
            return
        for p in range(min(rem, max_part), 0, -1):
            yield from gen_partitions(rem - p, p, acc + [p])

    def disjoint_union(tree_list):
        adj = []
        offset = 0
        for t in tree_list:
            for nbs in t:
                adj.append([v + offset for v in nbs])
            offset += len(t)
        return adj

    for part in gen_partitions(n, n, []):
        # Group equal sizes
        size_counts = []
        for s in part:
            if size_counts and size_counts[-1][0] == s:
                size_counts[-1] = (s, size_counts[-1][1] + 1)
            else:
                size_counts.append((s, 1))

        def pick(idx, chosen):
            if idx == len(size_counts):
                forests.append(disjoint_union(chosen))
                return
            s, cnt = size_counts[idx]
            for combo in combinations_with_replacement(trees[s], cnt):
                pick(idx + 1, chosen + list(combo))

        pick(0, [])

    # Verify pairwise distinctness via canonical keys
    keys = [canonical_forest_key(f) for f in forests]
    assert len(keys) == len(set(keys)), "Duplicate forest generated"
    return trees, forests, set(keys)


# ---------------------------------------------------------------------------
# 3. Proposition 8 internal matching construction & forest-level verifier
# ---------------------------------------------------------------------------

def build_prop_barrier_internal_matchings(adj, D, k):
    """
    Construct the internal edge matchings on a k-vertex forest F = G[X]
    (vertices ordered by nonincreasing degree) following Proposition 8.
    Returns (ok, case_label, undirected_matchings).
    """
    assert len(adj) == k
    deg = [len(adj[i]) for i in range(k)]
    assert all(deg[i] >= deg[i + 1] for i in range(k - 1))

    # Nested residual lists are [1 .. k - D + deg[i]]
    for i in range(k):
        if k - D + deg[i] < k - i:
            return True, "nested_lists_alone", {}

    h = D - 1
    T = list(range(h))
    a = [k - i for i in range(h)]  # a[0]=k, a[1]=k-1, ..., a[h-1]=k-h+1
    eta = sum(deg[i] - (D - i) for i in range(h))

    matchings = {}

    def add_forb(u, v, cu, cv):
        assert v in adj[u], f"Non-edge ({u}, {v})"
        if u < v:
            matchings.setdefault((u, v), set()).add((cu, cv))
        else:
            matchings.setdefault((v, u), set()).add((cv, cu))

    if eta > 1:
        return False, f"eta={eta}>1", {}

    if eta == 1:
        surplus_ranks = [j for j in range(1, h) if deg[j] > D - j]
        if len(surplus_ranks) != 1:
            return False, f"unexpected_surplus_ranks={surplus_ranks}", {}
        j = surplus_ranks[0]
        u, v = j - 1, j
        if v in adj[u]:
            add_forb(u, v, a[u], a[v])
            add_forb(u, v, a[v], a[u])
        else:
            for row in (u, v):
                nbs = [w for w in adj[row] if w in T and w not in (u, v)]
                if not nbs:
                    return False, f"no_T_neighbor_for_{row}", {}
                w = nbs[0]
                add_forb(row, w, a[j], a[w])
        return True, "eta_1", matchings

    # eta == 0: rows 0..h-2 are forced to take a[0]..a[h-2]
    forced = set(range(h - 1))
    for u in range(h - 1):
        for v in adj[u]:
            if v in forced and u < v:
                add_forb(u, v, a[u], a[v])
                return True, "eta_0_forced_edge", matchings

    # Forced rows are independent: forbid a[h-1] at every degree-2 vertex against one forced neighbor
    for u in range(k):
        if deg[u] == 2:
            nbs = [w for w in adj[u] if w in forced]
            if not nbs:
                return False, f"no_forced_neighbor_for_deg2_{u}", {}
            w = nbs[0]
            add_forb(u, w, a[h - 1], a[w])
    return True, "eta_0_deg2_bans", matchings


def verify_forest_obstruction(raw_adj, D, k, check_all_tie_orders=True):
    """
    Verify Proposition 8's obstruction on a k-vertex forest `raw_adj`:
      1. Reorder vertices by nonincreasing degree.
      2. Check whether nested residual lists [1 .. k-D+d_i] alone block injections.
      3. Otherwise build internal matchings, validate every matching is a partial
         matching on an edge of F, and verify by exact search that no injective
         extension exists (optionally across all tie-breaking orderings of equal degrees).
    """
    base_order = sorted(range(k), key=lambda u: -len(raw_adj[u]))

    def relabel(order):
        pos = {u: i for i, u in enumerate(order)}
        return [[pos[v] for v in raw_adj[u]] for u in order]

    adj0 = relabel(base_order)
    lists0 = [list(range(1, k - D + len(adj0[i]) + 1)) for i in range(k)]

    # First check with empty internal matchings
    ext_empty = find_injective_dp_coloring(k, lists0, {})
    if ext_empty is None:
        return True, "lists_only", 0

    # Otherwise internal matchings are required
    ok, label, undir_m = build_prop_barrier_internal_matchings(adj0, D, k)
    if not ok:
        return False, label, 0

    for (u, v), pairs in undir_m.items():
        if v not in adj0[u] or not is_valid_partial_matching(pairs, k):
            return False, "invalid_matching", 0

    sym_m = {}
    for (u, v), pairs in undir_m.items():
        sym_m[(u, v)] = set(pairs)
        sym_m[(v, u)] = {(cv, cu) for (cu, cv) in pairs}

    ext = find_injective_dp_coloring(k, lists0, sym_m)
    if ext is not None:
        return False, f"extension_found:{ext}", 0

    tie_orders_checked = 1
    if check_all_tie_orders:
        # Also test all permutations of vertices sharing degrees >= 2 (the only ties relevant to T)
        groups = []
        i = 0
        degs = [len(adj0[x]) for x in range(k)]
        while i < k and degs[i] >= 2:
            j = i
            while j < k and degs[j] == degs[i]:
                j += 1
            groups.append(list(range(i, j)))
            i = j
        tail = list(range(i, k))

        def gen_orders(g_idx, prefix):
            if g_idx == len(groups):
                yield prefix + tail
                return
            for perm in permutations(groups[g_idx]):
                yield from gen_orders(g_idx + 1, prefix + list(perm))

        tie_orders_checked = 0
        for perm_ord in gen_orders(0, []):
            tie_orders_checked += 1
            adj_p = relabel([base_order[idx] for idx in perm_ord])
            ok_p, label_p, um_p = build_prop_barrier_internal_matchings(adj_p, D, k)
            if not ok_p:
                return False, f"tie_order_failed:{label_p}", tie_orders_checked
            for (u, v), pairs in um_p.items():
                if v not in adj_p[u] or not is_valid_partial_matching(pairs, k):
                    return False, "tie_order_invalid_matching", tie_orders_checked
            sm_p = {}
            for (u, v), pairs in um_p.items():
                sm_p[(u, v)] = set(pairs)
                sm_p[(v, u)] = {(cv, cu) for (cu, cv) in pairs}
            lists_p = [list(range(1, k - D + len(adj_p[x]) + 1)) for x in range(k)]
            if find_injective_dp_coloring(k, lists_p, sm_p) is not None:
                return False, "tie_order_extension_found", tie_orders_checked

    return True, label, tie_orders_checked


# ---------------------------------------------------------------------------
# 4. Materialized finite 4-regular graph G of girth >= 10 with 9 | |V(G)|
# ---------------------------------------------------------------------------

def psl2_canon(m, p):
    a, b, c, d = m[0] % p, m[1] % p, m[2] % p, m[3] % p
    half = p // 2
    for x in (a, b, c, d):
        if x != 0:
            if x > half:
                return ((-a) % p, (-b) % p, (-c) % p, (-d) % p)
            return (a, b, c, d)
    return (0, 0, 0, 0)


def psl2_mul(x, y, p):
    return psl2_canon(
        (
            x[0] * y[0] + x[1] * y[2],
            x[0] * y[1] + x[1] * y[3],
            x[2] * y[0] + x[3] * y[2],
            x[2] * y[1] + x[3] * y[3],
        ),
        p,
    )


def psl2_inv(x, p):
    return psl2_canon((x[3], -x[1], -x[2], x[0]), p)


def random_psl2(rng, p):
    while True:
        a = rng.randrange(p)
        b = rng.randrange(p)
        c = rng.randrange(p)
        if a != 0:
            d = ((1 + b * c) * pow(a, -1, p)) % p
            return psl2_canon((a, b, c, d), p)
        if b != 0:
            d = rng.randrange(p)
            c = (-pow(b, -1, p)) % p
            return psl2_canon((0, b, c, d), p)


def cayley_ball_girth_ge_10(gens, p):
    """Fast local check that the Cayley graph on `gens` has girth >= 10."""
    ident = (1, 0, 0, 1)
    if len(set(gens)) != 4 or ident in gens:
        return False
    dist = {ident: 0}
    frontier = [ident]
    for depth in range(4):
        nxt = []
        for u in frontier:
            for g in gens:
                v = psl2_mul(g, u, p)
                if v in dist:
                    if dist[v] >= depth:
                        return False
                else:
                    dist[v] = depth + 1
                    nxt.append(v)
        frontier = nxt
    for u in frontier:
        for g in gens:
            v = psl2_mul(g, u, p)
            if v in dist and dist[v] == 4:
                return False
    return len(dist) == 161


def build_materialized_4reg_girth10_graph():
    """
    Construct a concrete finite 4-regular graph G with |V(G)| divisible by 9
    and girth >= 10 as a Cayley graph of PSL_2(F_p) (p=17 gives |V(G)|=2448).
    """
    rng = random.Random(20261214)
    for p in (17, 19, 37):
        for _ in range(5000):
            A = random_psl2(rng, p)
            B = random_psl2(rng, p)
            gens = [A, psl2_inv(A, p), B, psl2_inv(B, p)]
            if not cayley_ball_girth_ge_10(gens, p):
                continue
            # Materialize full connected component of identity
            ident = (1, 0, 0, 1)
            idx_of = {ident: 0}
            nodes = [ident]
            q = deque([ident])
            while q:
                u = q.popleft()
                for g in gens:
                    v = psl2_mul(g, u, p)
                    if v not in idx_of:
                        idx_of[v] = len(nodes)
                        nodes.append(v)
                        q.append(v)
            n = len(nodes)
            if n % 9 != 0:
                continue
            adj = [[] for _ in range(n)]
            for i, u in enumerate(nodes):
                adj[i] = sorted(idx_of[psl2_mul(g, u, p)] for g in gens)
            return adj, p, (A, B)
    raise RuntimeError("Failed to find a girth >= 10 4-regular graph")


def verify_graph_properties(adj, D=4, k=9):
    """
    Independently verify directly from the adjacency list (without group theory):
      - simple undirected graph
      - D-regular
      - |V(G)| divisible by k
      - girth >= k + 1 (checks BFS up to depth (k+1)//2 - 1 from EVERY vertex)
    Returns (ok, details_dict).
    """
    n = len(adj)
    if n == 0 or n % k != 0:
        return False, {"reason": "order_not_divisible_by_k", "n": n}
    for u in range(n):
        nbs = adj[u]
        if len(nbs) != D or len(set(nbs)) != D or u in nbs:
            return False, {"reason": "not_simple_D_regular", "vertex": u}
        for v in nbs:
            if not (0 <= v < n) or u not in adj[v]:
                return False, {"reason": "not_undirected", "edge": (u, v)}

    # Exact short-cycle detection for all cycles of length <= k (here <= 9)
    max_depth = k // 2  # 4 for k=9: detects all cycles of length <= 9
    shortest_le_k = 10**9
    for s in range(n):
        dist = {s: 0}
        parent = {s: -1}
        q = deque([s])
        while q:
            u = q.popleft()
            du = dist[u]
            for v in adj[u]:
                if v == parent[u]:
                    continue
                if v in dist:
                    cyc = du + dist[v] + 1
                    if cyc < shortest_le_k:
                        shortest_le_k = cyc
                elif du + 1 <= max_depth:
                    dist[v] = du + 1
                    parent[v] = u
                    q.append(v)
        if shortest_le_k <= k:
            return False, {"reason": "girth_too_small", "cycle_len": shortest_le_k, "start": s}
    return True, {"n": n, "edges": sum(len(x) for x in adj) // 2, "girth_ge": k + 1}


# ---------------------------------------------------------------------------
# 5. End-to-end cover & exterior coloring builder and verifier on G
# ---------------------------------------------------------------------------

def build_full_instance_on_G(adj, X, D=4, k=9):
    """
    Given a graph `adj` and a k-set X of vertices inducing a forest F = G[X],
    construct:
      - `X_ordered`: X ordered by nonincreasing degree in F
      - `ext_col`: balanced DP-coloring of G - X using each color 1..k equally often
      - `cover`: plain k-cover on ALL edges of G following Proposition 8
    """
    n = len(adj)
    X_set = set(X)
    assert len(X) == k and len(X_set) == k

    # Induced degrees inside X
    ind_deg = {v: sum(1 for w in adj[v] if w in X_set) for v in X}
    X_ordered = sorted(X, key=lambda v: (-ind_deg[v], v))
    X_pos = {v: i for i, v in enumerate(X_ordered)}

    F_adj = [[X_pos[w] for w in adj[v] if w in X_set] for v in X_ordered]
    ok, label, int_m = build_prop_barrier_internal_matchings(F_adj, D, k)
    if not ok:
        raise ValueError(f"Proposition 8 internal matching failed: {label}")

    ext_verts = [v for v in range(n) if v not in X_set]
    assert len(ext_verts) % k == 0
    ext_col = {v: (idx % k) + 1 for idx, v in enumerate(ext_verts)}

    cover = {}
    # Crossing matchings: at row i = X_ordered[i], omit colors k-D+d_i+1 .. k
    for i, v in enumerate(X_ordered):
        d_i = len(F_adj[i])
        crossing_nbs = [u for u in adj[v] if u not in X_set]
        omitted = list(range(k - D + d_i + 1, k + 1))
        assert len(crossing_nbs) == len(omitted) == D - d_i
        for u, om_col in zip(crossing_nbs, omitted):
            c_u = ext_col[u]
            if v < u:
                cover.setdefault((v, u), set()).add((om_col, c_u))
            else:
                cover.setdefault((u, v), set()).add((c_u, om_col))

    # Internal matchings on F = G[X]
    for (i, j), pairs in int_m.items():
        u, v = X_ordered[i], X_ordered[j]
        for cu, cv in pairs:
            if u < v:
                cover.setdefault((u, v), set()).add((cu, cv))
            else:
                cover.setdefault((v, u), set()).add((cv, cu))

    return X_ordered, ext_col, cover, label


def verify_block_obstruction(adj, X, cover, ext_col, k=9, check_all_edges=False):
    """
    Independently verify directly from definitions that:
      1. `cover` is a valid plain k-cover on edges touching X (and all edges if requested).
      2. `ext_col` is a valid balanced DP-coloring of G - X.
      3. No injective DP-coloring of X extends `ext_col`.
    Returns (obstructed: bool, reason_or_ext, residual_lists).
    """
    n = len(adj)
    X_set = set(X)
    if len(X) != k or len(X_set) != k:
        return False, "invalid_X", None

    # Validate exterior coloring is balanced and proper on G - X
    if len(ext_col) != n - k or (n - k) % k != 0:
        return False, "invalid_ext_domain", None
    target = (n - k) // k
    counts = [0] * (k + 1)
    for u in range(n):
        if u in X_set:
            if u in ext_col:
                return False, "ext_col_overlaps_X", None
            continue
        cu = ext_col.get(u)
        if cu is None or not (1 <= cu <= k):
            return False, "invalid_ext_color", None
        counts[cu] += 1
    if any(counts[c] != target for c in range(1, k + 1)):
        return False, "ext_col_not_balanced", None

    # Validate cover matchings and exterior edges
    if check_all_edges:
        for (u, v), pairs in cover.items():
            if v not in adj[u] or not is_valid_partial_matching(pairs, k):
                return False, f"invalid_cover_edge_{(u, v)}", None
    for u in range(n):
        for v in adj[u]:
            if u < v:
                pairs = cover.get((u, v), ())
                if not is_valid_partial_matching(pairs, k):
                    return False, f"invalid_matching_{(u, v)}", None
                if u not in X_set and v not in X_set:
                    if (ext_col[u], ext_col[v]) in pairs:
                        return False, f"ext_conflict_{(u, v)}", None

    # Compute residual lists on X directly from cover + ext_col
    X_pos = {v: i for i, v in enumerate(X)}
    res_lists = [set(range(1, k + 1)) for _ in range(k)]
    internal_sym = {}
    for i, v in enumerate(X):
        for u in adj[v]:
            if v < u:
                pairs = cover.get((v, u), ())
            else:
                pairs = {(cv, cu) for (cu, cv) in cover.get((u, v), ())}
            if u not in X_set:
                c_u = ext_col[u]
                for cv, cu in pairs:
                    if cu == c_u:
                        res_lists[i].discard(cv)
            else:
                j = X_pos[u]
                if pairs:
                    internal_sym[(i, j)] = set(pairs)

    sorted_lists = [sorted(s) for s in res_lists]
    ext = find_injective_dp_coloring(k, sorted_lists, internal_sym)
    if ext is None:
        return True, "no_injective_extension", sorted_lists
    return False, ext, sorted_lists


# ---------------------------------------------------------------------------
# 6. Direct check of the paper's Section 6 Cayley group on reduced words <= 9
# ---------------------------------------------------------------------------

def verify_paper_cayley_construction(D=4, k=9):
    """
    Independently verify the paper's Section 6 involution Cayley graph construction
    at D=4, k=9 on all reduced words of length <= 9 over {0,1,2,3}, and verify
    the exact adjacency structure of the paper's explicit 9-vertex block:
      0, empty, 1, 2, 10, 20, 30, 01, 21.
    """
    words = [()]
    frontier = [()]
    for _ in range(k):
        nxt = []
        for w in frontier:
            for a in range(D):
                if not w or w[0] != a:
                    nw = (a,) + w
                    words.append(nw)
                    nxt.append(nw)
        frontier = nxt
    n_words = len(words)
    idx_of = {w: i for i, w in enumerate(words)}

    # Build the D involutions sigma[a]
    sigma = []
    for a in range(D):
        perm = [0] * n_words
        for i, w in enumerate(words):
            if w and w[0] == a:
                perm[i] = idx_of[w[1:]]
            elif len(w) < k:
                perm[i] = idx_of[(a,) + w]
            else:
                perm[i] = i
        sigma.append(perm)

    # Check each sigma[a] is a non-identity involution and all D are distinct
    for a in range(D):
        p = sigma[a]
        if len(set(p)) != n_words:
            return False, {"reason": f"sigma_{a}_not_bijection"}
        if p[0] == 0:
            return False, {"reason": f"sigma_{a}_fixes_empty"}
        for i in range(n_words):
            if p[p[i]] != i:
                return False, {"reason": f"sigma_{a}_not_involution"}
    if len({tuple(p) for p in sigma}) != D:
        return False, {"reason": "generators_not_distinct"}

    # Check EVERY non-empty reduced word of length 1..k moves the empty word to itself (!= 0)
    for w in words[1:]:
        cur = 0
        for a in reversed(w):
            cur = sigma[a][cur]
        if cur != idx_of[w] or cur == 0:
            return False, {"reason": "short_cycle_found", "word": w}

    # Verify the paper's explicit 9-vertex block (left multiplication)
    block_words = [(0,), (), (1,), (2,), (1, 0), (2, 0), (3, 0), (0, 1), (2, 1)]

    def word_perm(w):
        perm = list(range(n_words))
        for a in reversed(w):
            sa = sigma[a]
            perm = [sa[x] for x in perm]
        return tuple(perm)

    block_perms = [word_perm(w) for w in block_words]
    if len(set(block_perms)) != 9:
        return False, {"reason": "block_elements_not_distinct"}
    perm_to_row = {p: i for i, p in enumerate(block_perms)}

    # Compute exact induced edges in the Cayley graph (left multiplication by sigma[a])
    edges = set()
    for i, p in enumerate(block_perms):
        for a in range(D):
            sa = sigma[a]
            ap = tuple(sa[x] for x in p)
            j = perm_to_row.get(ap)
            if j is not None and i < j:
                edges.add((i + 1, j + 1))  # 1-indexed rows as in paper

    expected_edges = {(1, 2), (1, 5), (1, 6), (1, 7), (2, 3), (2, 4), (3, 8), (3, 9)}
    if edges != expected_edges:
        return False, {"reason": "block_edges_mismatch", "got": sorted(edges)}

    # Verify degrees and obstruction on this exact block
    b_adj = [[] for _ in range(9)]
    for u, v in edges:
        b_adj[u - 1].append(v - 1)
        b_adj[v - 1].append(u - 1)
    degs = [len(b_adj[i]) for i in range(9)]
    if degs != [4, 3, 3, 1, 1, 1, 1, 1, 1]:
        return False, {"reason": "block_degrees_mismatch", "degs": degs}

    lists = [list(range(1, 5 + d + 1)) for d in degs]
    sym_m = {(1, 2): {(7, 8), (8, 7)}, (2, 1): {(8, 7), (7, 8)}}
    if find_injective_dp_coloring(9, lists, sym_m) is not None:
        return False, {"reason": "paper_block_had_injective_extension"}

    return True, {"reduced_words": n_words, "block_edges": len(edges), "block_degrees": degs}


# ---------------------------------------------------------------------------
# 7. Main verification driver + Negative Controls
# ---------------------------------------------------------------------------

def main():
    D = 4
    k = 9
    failures = []

    # Step A: Exhaustive enumeration of all 9-vertex forests with Delta <= 4
    trees, forests, forest_key_set = enumerate_forests(n=k, max_deg=D)
    tree_counts = [len(trees[m]) for m in range(1, k + 1)]
    print(f"[A] Enumerated nonisomorphic trees (Delta<=4) for n=1..9: {tree_counts}")
    print(f"[A] Total nonisomorphic 9-vertex forests (Delta<=4): {len(forests)}")

    # Optional independent cross-check of tree counts via networkx
    nx_checked = False
    try:
        import networkx as nx
        nx_counts = []
        for m in range(1, k + 1):
            cnt = sum(1 for g in nx.nonisomorphic_trees(m) if max((d for _, d in g.degree()), default=0) <= D)
            nx_counts.append(cnt)
        nx_checked = True
        print(f"[A] NetworkX cross-check tree counts n=1..9: {nx_counts}")
        if nx_counts != tree_counts:
            failures.append(f"tree_count_mismatch:{tree_counts}!={nx_counts}")
    except Exception as exc:
        print(f"[A] NetworkX cross-check skipped: {exc}")

    # Step B: Verify Proposition 8 obstruction on EVERY ONE of the 129 forests
    lists_only_count = 0
    internal_match_count = 0
    case_breakdown = {}
    total_tie_orders = 0
    for idx, f_adj in enumerate(forests):
        ok, label, ties = verify_forest_obstruction(f_adj, D=D, k=k, check_all_tie_orders=True)
        if not ok:
            failures.append(f"forest_{idx}_failed:{label}")
        elif label == "lists_only":
            lists_only_count += 1
        else:
            internal_match_count += 1
            total_tie_orders += ties
            case_breakdown[label] = case_breakdown.get(label, 0) + 1

    print(
        f"[B] All {len(forests)} forests checked: "
        f"{lists_only_count} blocked by nested lists alone, "
        f"{internal_match_count} blocked by internal matchings "
        f"(breakdown={case_breakdown}, tie_orders_checked={total_tie_orders})"
    )

    # Step C: Materialize an explicit finite 4-regular graph G of girth >= 10 with 9 | |V(G)|
    G_adj, prime_p, _ = build_materialized_4reg_girth10_graph()
    g_ok, g_info = verify_graph_properties(G_adj, D=D, k=k)
    print(f"[C] Materialized Cayley graph of PSL_2(F_{prime_p}): ok={g_ok}, info={g_info}")
    if not g_ok:
        failures.append(f"materialized_graph_failed:{g_info}")

    # Step D: End-to-end check on G with the 9-vertex block X0 + rotation + 200 diverse 9-subsets
    # Build explicit block X0 isomorphic to the paper's 9-vertex block (4,3,3,1^6)
    v1 = 0
    v2, v5, v6, v7 = G_adj[v1]
    v2_others = [w for w in G_adj[v2] if w != v1]
    v3, v4 = v2_others[0], v2_others[1]
    v3_others = [w for w in G_adj[v3] if w != v2]
    v8, v9 = v3_others[0], v3_others[1]
    X0 = [v1, v2, v3, v4, v5, v6, v7, v8, v9]

    X0_ord, ext_col0, cover0, label0 = build_full_instance_on_G(G_adj, X0, D=D, k=k)
    obstr0, detail0, res_lists0 = verify_block_obstruction(
        G_adj, X0_ord, cover0, ext_col0, k=k, check_all_edges=True
    )
    print(
        f"[D] Explicit 9-vertex block X0 in G (N={len(G_adj)}): "
        f"case={label0}, obstructed={obstr0}, list_sizes={[len(r) for r in res_lists0]}"
    )
    if not obstr0 or [len(r) for r in res_lists0] != [9, 8, 8, 6, 6, 6, 6, 6, 6]:
        failures.append(f"explicit_block_X0_failed:{detail0}")

    # Verify the paper's cyclic rotation claim on the exact same cover
    rot_ext_col0 = {u: (c % k) + 1 for u, c in ext_col0.items()}
    rot_obstr0, rot_ext0, rot_lists0 = verify_block_obstruction(
        G_adj, X0_ord, cover0, rot_ext_col0, k=k, check_all_edges=True
    )
    # Check specifically that assigning X0_ord[i] -> i+1 yields a globally balanced DP-coloring of G
    full_col = dict(rot_ext_col0)
    for i, v in enumerate(X0_ord):
        full_col[v] = i + 1
    full_ok, full_msg = verify_full_dp_coloring(G_adj, cover0, [full_col[u] for u in range(len(G_adj))], k=k)
    print(
        f"[D] Exterior +1 rotation on exact same cover: "
        f"extension_exists={not rot_obstr0}, global_balanced_ok={full_ok} ({full_msg})"
    )
    if rot_obstr0 or not full_ok:
        failures.append(f"rotation_check_failed:obstr={rot_obstr0},full={full_msg}")

    # Test 200 additional 9-subsets directly inside G (100 random connected subtrees + 100 random subsets)
    rng = random.Random(12345)
    nG = len(G_adj)
    sample_blocks = []
    # Include a (4,4,2,1^6) tree inside G
    u0 = 10
    nbs_u0 = G_adj[u0]
    u1 = nbs_u0[0]
    nbs_u1 = [w for w in G_adj[u1] if w != u0]
    u2 = nbs_u0[1]
    u2_extra = [w for w in G_adj[u2] if w != u0][0]
    sample_blocks.append([u0, u1] + nbs_u0[1:] + nbs_u1 + [u2_extra])

    # 100 random connected 9-vertex subtrees
    for _ in range(100):
        s = rng.randrange(nG)
        blk = [s]
        blk_set = {s}
        while len(blk) < k:
            parent = rng.choice(blk)
            cands = [w for w in G_adj[parent] if w not in blk_set]
            if cands:
                nxt = rng.choice(cands)
                blk.append(nxt)
                blk_set.add(nxt)
        sample_blocks.append(blk)

    # 99 uniform random 9-subsets
    for _ in range(99):
        sample_blocks.append(rng.sample(range(nG), k))

    seen_sample_classes = set()
    for b_idx, blk in enumerate(sample_blocks):
        blk_set = set(blk)
        pos = {v: i for i, v in enumerate(blk)}
        sub_adj = [[pos[w] for w in G_adj[v] if w in blk_set] for v in blk]
        fkey = canonical_forest_key(sub_adj)
        if fkey not in forest_key_set:
            failures.append(f"sample_block_{b_idx}_not_in_129_forests")
            continue
        seen_sample_classes.add(fkey)
        bo, ec, cov, _ = build_full_instance_on_G(G_adj, blk, D=D, k=k)
        obs, det, _ = verify_block_obstruction(G_adj, bo, cov, ec, k=k, check_all_edges=False)
        if not obs:
            failures.append(f"sample_block_{b_idx}_not_obstructed:{det}")

    print(
        f"[D] Tested {len(sample_blocks)} 9-subsets directly inside G "
        f"(covering {len(seen_sample_classes)} distinct forest isomorphism classes): all obstructed={not failures}"
    )

    # Step E: Independently verify the paper's exact Section 6 Cayley group on 39,365 reduced words
    cayley_ok, cayley_info = verify_paper_cayley_construction(D=D, k=k)
    print(f"[E] Paper Section 6 Cayley group & explicit 9-vertex block: ok={cayley_ok}, info={cayley_info}")
    if not cayley_ok:
        failures.append(f"paper_cayley_failed:{cayley_info}")

    # -----------------------------------------------------------------------
    # Step F: NEGATIVE CONTROLS (all must be REJECTED by the exact same checkers)
    # -----------------------------------------------------------------------
    nc_results = {}

    # NC-1: Corrupted cover on X0 (drop one forbidden pair (8,7) from internal edge (v2, v3))
    cover_nc1 = {e: set(ps) for e, ps in cover0.items()}
    u_e, v_e = (X0_ord[1], X0_ord[2]) if X0_ord[1] < X0_ord[2] else (X0_ord[2], X0_ord[1])
    cover_nc1[(u_e, v_e)].discard((8, 7))
    nc1_accepted, nc1_detail, _ = verify_block_obstruction(G_adj, X0_ord, cover_nc1, ext_col0, k=k)
    nc_results["nc1_corrupted_matching"] = "REJECTED" if not nc1_accepted else "ACCEPTED"

    # NC-2: Shifted exterior coloring (+1 mod 9) on the exact same cover0
    nc2_accepted, nc2_detail, _ = verify_block_obstruction(G_adj, X0_ord, cover0, rot_ext_col0, k=k)
    nc_results["nc2_rotated_exterior"] = "REJECTED" if not nc2_accepted else "ACCEPTED"

    # NC-3: Corrupted 4-regular graph (2-edge switch creates a triangle while preserving 4-regularity & order)
    G_bad = [list(nbs) for nbs in G_adj]
    a1 = 0
    w_mid = G_bad[a1][0]
    a2 = [x for x in G_bad[w_mid] if x != a1][0]
    b1 = [x for x in G_bad[a1] if x != w_mid][0]
    b2 = [x for x in G_bad[a2] if x != w_mid][0]
    # Replace edges (a1, b1) and (a2, b2) by (a1, a2) and (b1, b2) -> creates triangle a1 - w_mid - a2 - a1
    G_bad[a1].remove(b1)
    G_bad[b1].remove(a1)
    G_bad[a2].remove(b2)
    G_bad[b2].remove(a2)
    G_bad[a1].append(a2)
    G_bad[a2].append(a1)
    G_bad[b1].append(b2)
    G_bad[b2].append(b1)
    nc3_accepted, nc3_info = verify_graph_properties(G_bad, D=D, k=k)
    nc_results["nc3_triangle_4reg_graph"] = "REJECTED" if not nc3_accepted else "ACCEPTED"

    # NC-4: Shifted parameter k=10 (just above C(4,2)+3 = 9) on a 10-vertex max-deg-4 tree (4,4,3,1^7)
    # Tree: 0-1-2 with 3 leaves on 0, 2 leaves on 1, 2 leaves on 2 -> degrees (4,4,3,1,1,1,1,1,1,1)
    t10 = [[] for _ in range(10)]
    for u, v in [(0, 1), (1, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 8), (2, 9)]:
        t10[u].append(v)
        t10[v].append(u)
    nc4_accepted, nc4_label, _ = verify_forest_obstruction(t10, D=4, k=10, check_all_tie_orders=False)
    nc_results["nc4_shifted_k10_tree"] = "REJECTED" if not nc4_accepted else "ACCEPTED"

    print(
        f"[F] Negative controls: {nc_results} "
        f"(nc1_ext={nc1_detail}, nc2_ext={nc2_detail}, nc3={nc3_info}, nc4={nc4_label})"
    )

    all_controls_rejected = all(v == "REJECTED" for v in nc_results.values())
    control_status = "REJECTED" if all_controls_rejected else "ACCEPTED"
    result_status = "HOLDS" if (not failures and all_controls_rejected) else "FAILS"

    if failures:
        print(f"[!] Failures detected: {failures}")

    summary = {
        "result": result_status,
        "checked": (
            f"Materialized 4-regular graph G of order {len(G_adj)} (divisible by 9) with exact girth >= 10 "
            f"verified from every vertex; exhaustive enumeration and obstruction verification of all "
            f"{len(forests)} nonisomorphic 9-vertex forests (Delta <= 4) across all tie-breaking orderings; "
            f"full end-to-end cover and balanced exterior coloring check on G for the explicit 9-vertex block "
            f"(plus exterior +1 rotation restoring a globally balanced coloring) and {len(sample_blocks)} "
            f"sampled 9-subsets; independent check of the paper's 39,365-word Cayley group and explicit block; "
            f"4 negative controls"
        ),
        "not_checked": (
            "Proposition 8 for D > 4 or k > 9; infinite general claims of Theorem 1 and Corollary 2 "
            "for all graphs and all D >= 1"
        ),
        "control": control_status,
        "numbers": (
            f"forests={len(forests)}, lists_only={lists_only_count}, internal_matchings={internal_match_count}, "
            f"tree_counts_1_to_9={tree_counts}, nx_crosscheck={nx_checked}, "
            f"G_order={len(G_adj)}, G_edges={g_info.get('edges')}, cayley_words={cayley_info.get('reduced_words')}, "
            f"sample_blocks={len(sample_blocks)}, nc_rejected={sum(v == 'REJECTED' for v in nc_results.values())}/4"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
