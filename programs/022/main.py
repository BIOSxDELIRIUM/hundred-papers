#!/usr/bin/env python3
"""
Independent exact verification of the main finite claim of:
"Graph Puzzles V.1-preview: Circular flow numbers of cyclically 5-edge-connected snarks"

Checks performed from first principles (zero assumptions outside definitions):
1. Petersen graph foundations (Lemmas 3.1 & 3.2):
   - Exhaustive check that all C(10,5)=252 bisections contain a monochromatic P_3.
   - Verification of Figure 1's modular 5-flow and explicit lift (Lemma 2.2) to an exact
     real circular nowhere-zero 5-flow.
   - Verification that restoring the Triad and Negator yields the Petersen graph.
2. Construction & structural checks of Triad (9v), Negator (7v), 5-pole L (61v),
   G_184 = H_3 (184v), and H_5 (306v), including simplicity, degree sequences, connectivity,
   and girth.
3. Exact, assumption-free proof of Lemma 4.1 on L via CDCL SAT + exact integer Dinic
   Gale-Hoffman max-flow cut generation:
   - NO manual monochromatic P_3 clauses are injected; every clause added to the SAT solver
     is an exact Gale-Hoffman cut inequality derived solely from the flow network N(L)
     defining a strict modular (p,q)-flow on L with |h| < p/2 - q and |l| >= q.
   - Proves L admits NO strict modular (14,3)-flow with |h| < 4 and |l| >= 3.
4. Exact proof of Lemma 4.2 on H_5 (m=5) and G_184 = H_3 (m=3) via exact Bellman-Ford
   lexicographic difference-constraint exhaustion over all 2^m * 3^m branches:
   - Proves neither H_5 nor G_184 = H_3 admits a strict modular (14,3)-flow.
   - Because any circular nowhere-zero r-flow with r < 14/3 scales by 14/r > 3 to a strict
     modular (14,3)-flow, this directly proves the sharp lower bound Phi_c(G_184) >= 14/3.
5. Verification of Appendix A's explicit modular (14,3)-flow on G_184 (184v, 276e) AND
   explicit lift (via exact unit-capacity Dinic max-flow, Lemma 2.2) to an exact rational
   real circular nowhere-zero 14/3-flow on G_184 (zero divergence over Q at every vertex,
   all edge values in [1, 11/3]), proving the upper bound Phi_c(G_184) <= 14/3 and hence
   Phi_c(G_184) = 14/3.
6. Exact verification that G_184 is a strong snark: 25-vertex 7-pole (A,W,G) has no
   3-edge-colouring, G_184 has no 3-edge-colouring, and G_184 * e has no 3-edge-colouring
   for all 276 edges e.
7. Deterministic exact verification of cycle-cut bounds (size >= 5) for L (Lemma B.1),
   G_184 (Lemma 4.3: girth = 5, lambda_c = 5), and H_5 - z (Lemma 4.3).
8. Negative controls (all must be REJECTED):
   - NC1: Shifted parameter (p=140, q=29) on the exact same L transfer solver -> finds and
     certifies an explicit exact rational strict modular (140,29)-flow with |h|<41, |l|>=29.
   - NC2: Even cycle m=4 on the exact same Lemma 4.2 solver -> finds and certifies an
     explicit exact rational solution (l_0, l_1, l_2, l_3) satisfying all constraints.
   - NC3: Perturbed Appendix A flow (+1 mod 9 in [3,11] on one edge) -> rejected.
   - NC4: Corrupted simple cubic 65-vertex 5-pole L (4-cycle ladder of boundary 4) ->
     rejected by check_L_cuts with a verified boundary-4 cyclic cut witness.
   - NC5: Colourable single negator -> detected as 3-edge-colourable.
"""

from collections import deque
from fractions import Fraction
from itertools import combinations, product
import json
import time

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver


def make_solver():
    for name in ("cadical195", "cadical153", "g4", "m22"):
        try:
            return Solver(name=name)
        except Exception:
            continue
    raise RuntimeError("No supported PySAT solver found")


# ============================================================================
# 1. Exact Graph Definitions from the Paper (Sections 3 & 4, Appendix A)
# ============================================================================

# Triad: 9 vertices 0..8, 11 internal edges (oriented as in Fig. 6 / fig:triad-flow)
TRIAD_INT_EDGES = [
    (6, 2),  # 0
    (2, 3),  # 1
    (3, 1),  # 2
    (1, 0),  # 3
    (0, 6),  # 4
    (1, 5),  # 5
    (5, 4),  # 6
    (4, 2),  # 7
    (3, 8),  # 8
    (8, 7),  # 9
    (7, 0),  # 10
]
TRIAD_PORTS = {
    "gamma": 6,
    "alpha": 4,
    "beta": 5,
    "beta'": 8,
    "alpha'": 7,
}

# Negator: 7 vertices 0..6, 8 internal edges (oriented as in Fig. 7 / fig:negator-flow)
NEGATOR_INT_EDGES = [
    (0, 2),  # 0
    (2, 3),  # 1
    (3, 1),  # 2
    (0, 4),  # 3
    (4, 5),  # 4
    (5, 1),  # 5
    (0, 6),  # 6
    (6, 1),  # 7
]
NEGATOR_PORTS = {
    "i": 2,
    "o": 3,
    "o'": 4,
    "i'": 5,
    "r": 6,
}

# Fragment types in L (Figure 3 / fig:five-pole)
L_FRAGMENTS = [
    ("F", "negator"),
    ("B", "triad"),
    ("A", "triad"),
    ("W", "negator"),
    ("G", "triad"),
    ("D", "negator"),
    ("H", "negator"),
]
L_EXT_VERTICES = ["a", "b", "c", "x", "y", "w"]

# 24 internal connecting edges of L outside fragments (from fig:five-pole)
L_CONNECTING_EDGES = [
    (("B", "alpha"), ("F", "i")),
    (("B", "alpha'"), ("F", "i'")),
    (("B", "beta"), ("A", "beta'")),
    (("B", "beta'"), ("A", "gamma")),
    (("A", "alpha"), ("W", "i")),
    (("A", "alpha'"), ("W", "i'")),
    (("W", "o"), ("G", "alpha")),
    (("W", "o'"), ("G", "alpha'")),
    (("F", "r"), ("ext", "c")),
    (("G", "beta'"), ("ext", "b")),
    (("ext", "a"), ("H", "i")),
    (("ext", "b"), ("ext", "a")),
    (("ext", "b"), ("ext", "c")),
    (("D", "o'"), ("B", "gamma")),
    (("D", "o"), ("A", "beta")),
    (("ext", "x"), ("D", "i")),
    (("H", "o"), ("D", "i'")),
    (("H", "o'"), ("ext", "x")),
    (("D", "r"), ("ext", "y")),
    (("ext", "x"), ("ext", "y")),
    (("ext", "y"), ("ext", "w")),
    (("ext", "w"), ("W", "r")),
    (("ext", "w"), ("G", "beta")),
    (("G", "gamma"), ("H", "r")),
]

# 5 dangling edges of L
L_DANGLING_PORTS = {
    "out": ("F", "o"),
    "out'": ("F", "o'"),
    "in": ("ext", "a"),
    "in'": ("H", "i'"),
    "spoke": ("ext", "c"),
}

# Appendix A flow data on G_184 = H_3 (residues mod 14 across copies 0, 1, 2)
TRIAD_FLOWS = {
    "A": {
        "int": [
            (11, 3, 6), (7, 10, 3), (3, 3, 9), (9, 7, 6), (3, 11, 11),
            (8, 10, 3), (3, 4, 6), (10, 7, 11), (4, 7, 8), (11, 11, 11), (8, 4, 5),
        ],
        "ports": {
            "gamma": (6, 8, 5),
            "alpha": (7, 11, 9),
            "beta": (5, 6, 11),
            "beta'": (7, 10, 11),
            "alpha'": (3, 7, 6),
        },
    },
    "B": {
        "int": [
            (8, 7, 6), (3, 10, 3), (6, 7, 11), (10, 10, 5), (5, 3, 10),
            (10, 11, 6), (3, 7, 3), (9, 3, 11), (11, 3, 6), (3, 11, 11), (9, 7, 5),
        ],
        "ports": {
            "gamma": (11, 10, 4),
            "alpha": (8, 4, 6),
            "beta": (7, 4, 3),
            "beta'": (8, 6, 9),
            "alpha'": (8, 4, 6),
        },
    },
    "G": {
        "int": [
            (10, 7, 10), (5, 4, 7), (10, 9, 4), (3, 3, 8), (6, 11, 5),
            (7, 6, 10), (4, 3, 3), (9, 11, 11), (9, 9, 3), (6, 3, 8), (3, 8, 11),
        ],
        "ports": {
            "gamma": (10, 4, 9),
            "alpha": (9, 6, 6),
            "beta": (3, 3, 7),
            "beta'": (3, 6, 9),
            "alpha'": (3, 9, 11),
        },
    },
}

NEGATOR_FLOWS = {
    "D": {
        "int": [
            (3, 6, 11), (6, 11, 8), (11, 3, 5), (7, 11, 6),
            (4, 7, 10), (8, 3, 4), (4, 11, 11), (9, 8, 5),
        ],
        "ports": {
            "i": (11, 9, 3),
            "o": (9, 8, 3),
            "o'": (3, 4, 10),
            "i'": (10, 4, 6),
            "r": (9, 3, 6),
        },
    },
    "F": {
        "int": [
            (11, 3, 11), (5, 7, 3), (11, 10, 6), (6, 8, 8),
            (3, 4, 11), (11, 8, 3), (11, 3, 9), (6, 10, 5),
        ],
        "ports": {
            "i": (6, 10, 8),
            "o": (8, 11, 11),
            "o'": (3, 4, 11),
            "i'": (6, 10, 8),
            "r": (5, 7, 4),
        },
    },
    "H": {
        "int": [
            (3, 10, 8), (11, 7, 11), (7, 11, 3), (3, 11, 11),
            (6, 3, 3), (3, 6, 7), (8, 7, 9), (4, 11, 4),
        ],
        "ports": {
            "i": (6, 3, 11),
            "o": (4, 10, 8),
            "o'": (11, 8, 8),
            "i'": (3, 11, 10),
            "r": (4, 10, 5),
        },
    },
    "W": {
        "int": [
            (4, 8, 10), (11, 5, 5), (6, 11, 11), (5, 9, 7),
            (8, 4, 4), (11, 11, 10), (5, 11, 11), (11, 6, 7),
        ],
        "ports": {
            "i": (7, 3, 5),
            "o": (5, 8, 8),
            "o'": (11, 5, 3),
            "i'": (11, 7, 8),
            "r": (8, 5, 4),
        },
    },
}

# Directed outer paths from Appendix A
OUTER_PATH_FLOWS = {
    ("a", "in"): (3, 6, 3),
    ("a", "b"): (3, 11, 8),
    ("b", "c"): (6, 3, 3),
    ("c", "z"): (11, 10, 7),
    ("x", "y"): (8, 3, 11),
    ("y", "w"): (3, 6, 3),
}


# ============================================================================
# 2. Basic Graph Utilities & Builders
# ============================================================================

def is_simple(edges):
    seen = set()
    for u, v in edges:
        if u == v:
            return False
        key = (u, v) if u < v else (v, u)
        if key in seen:
            return False
        seen.add(key)
    return True


def is_connected(n, edges):
    if n == 0:
        return True
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    vis = [False] * n
    vis[0] = True
    q = deque([0])
    cnt = 1
    while q:
        u = q.popleft()
        for w in adj[u]:
            if not vis[w]:
                vis[w] = True
                cnt += 1
                q.append(w)
    return cnt == n


def compute_girth(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    best = 10**9
    for s in range(n):
        dist = [-1] * n
        parent = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if dist[u] * 2 + 1 >= best:
                continue
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = dist[u] + 1
                    parent[w] = u
                    q.append(w)
                elif parent[u] != w:
                    best = min(best, dist[u] + dist[w] + 1)
    return best


def build_L():
    """Build the 61-vertex cubic 5-pole L with fragment and port metadata."""
    frag_verts = {}
    ext_verts = {}
    vid = 0
    int_edges = []

    for fname, ftype in L_FRAGMENTS:
        if ftype == "triad":
            vs = list(range(vid, vid + 9))
            vid += 9
            frag_verts[fname] = vs
            for u, v in TRIAD_INT_EDGES:
                int_edges.append((vs[u], vs[v]))
        else:
            vs = list(range(vid, vid + 7))
            vid += 7
            frag_verts[fname] = vs
            for u, v in NEGATOR_INT_EDGES:
                int_edges.append((vs[u], vs[v]))

    for ev in L_EXT_VERTICES:
        ext_verts[ev] = vid
        vid += 1

    assert vid == 61

    def resolve(spec):
        kind, label = spec
        if kind == "ext":
            return ext_verts[label]
        ftype = dict(L_FRAGMENTS)[kind]
        idx = TRIAD_PORTS[label] if ftype == "triad" else NEGATOR_PORTS[label]
        return frag_verts[kind][idx]

    for s1, s2 in L_CONNECTING_EDGES:
        int_edges.append((resolve(s1), resolve(s2)))

    dangling = {name: resolve(spec) for name, spec in L_DANGLING_PORTS.items()}

    assert len(int_edges) == 89
    assert is_simple(int_edges)
    assert is_connected(61, int_edges)
    deg = [0] * 61
    for u, v in int_edges:
        deg[u] += 1
        deg[v] += 1
    for v in dangling.values():
        deg[v] += 1
    assert all(d == 3 for d in deg), f"Non-cubic L: {deg}"
    dset = set(dangling.values())
    assert len(dset) == 5
    for u, v in int_edges:
        assert not (u in dset and v in dset), "Adjacent dangling vertices in L"

    return {
        "n": 61,
        "edges": int_edges,
        "frag_verts": frag_verts,
        "ext_verts": ext_verts,
        "dangling": dangling,
    }


def build_Hm(L_data, m):
    """Build H_m by joining m copies of L in cyclic order and attaching spokes to hub z."""
    nL = L_data["n"]
    n = m * nL + 1
    z = m * nL
    edges = []
    for j in range(m):
        off = j * nL
        for u, v in L_data["edges"]:
            edges.append((off + u, off + v))
    d = L_data["dangling"]
    for j in range(m):
        off_cur = j * nL
        off_nxt = ((j + 1) % m) * nL
        edges.append((off_cur + d["out"], off_nxt + d["in"]))
        edges.append((off_cur + d["out'"], off_nxt + d["in'"]))
        edges.append((off_cur + d["spoke"], z))
    assert is_simple(edges)
    assert is_connected(n, edges)
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    assert deg[z] == m
    assert all(deg[v] == 3 for v in range(z))
    return n, edges, z


# ============================================================================
# 3. Exact Integer Dinic Max-Flow & Modular-to-Real Flow Lifting (Lemma 2.2)
# ============================================================================

class Dinic:
    __slots__ = ("n", "adj")

    def __init__(self, n):
        self.n = n
        self.adj = [[] for _ in range(n)]

    def add_edge(self, u, v, cap_uv, cap_vu=0):
        idx_u = len(self.adj[u])
        idx_v = len(self.adj[v])
        self.adj[u].append([v, cap_uv, idx_v])
        self.adj[v].append([u, cap_vu, idx_u])
        return (u, idx_u)

    def max_flow(self, s, t):
        flow = 0
        n = self.n
        adj = self.adj
        INF = 10**18
        while True:
            level = [-1] * n
            level[s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                lu = level[u] + 1
                for v, cap, _ in adj[u]:
                    if cap > 0 and level[v] == -1:
                        level[v] = lu
                        if v == t:
                            break
                        q.append(v)
            if level[t] == -1:
                break
            it = [0] * n
            while True:
                pushed = self._dfs(s, t, INF, level, it)
                if pushed == 0:
                    break
                flow += pushed
        return flow

    def _dfs(self, u, t, pushed, level, it):
        if u == t:
            return pushed
        adj_u = self.adj[u]
        lu = level[u] + 1
        while it[u] < len(adj_u):
            e = adj_u[it[u]]
            v, cap, rev = e
            if cap > 0 and level[v] == lu:
                tr = self._dfs(v, t, pushed if pushed < cap else cap, level, it)
                if tr > 0:
                    e[1] -= tr
                    self.adj[v][rev][1] += tr
                    return tr
            it[u] += 1
        return 0

    def reachable_from(self, s):
        vis = [False] * self.n
        vis[s] = True
        q = deque([s])
        while q:
            u = q.popleft()
            for v, cap, _ in self.adj[u]:
                if cap > 0 and not vis[v]:
                    vis[v] = True
                    q.append(v)
        return vis


def lift_modular_flow_to_real(n, directed_edges, p, q):
    """
    Constructive proof of Lemma 2.2 on a concrete graph:
    Given a modular (p,q)-flow with integer representatives z(e) in [q, p-q],
    solve d(y) = d(z)/p with y in {0,1}^E via exact unit-capacity Dinic max-flow,
    set g(e) = z(e) - p*y(e), reorient negative edges, divide by q, and verify
    directly that the result is an exact rational real circular nowhere-zero (p/q)-flow
    (zero divergence over Q at every vertex, all values in [1, p/q - 1]).
    """
    div_z = [0] * n
    for u, v, z in directed_edges:
        if not (q <= z <= p - q):
            return False, f"Representative {z} not in [{q},{p-q}]"
        div_z[u] += z
        div_z[v] -= z

    k = []
    for v in range(n):
        if div_z[v] % p != 0:
            return False, f"Vertex {v} not conserved mod {p}: {div_z[v]}"
        k.append(div_z[v] // p)
    if sum(k) != 0:
        return False, "Total divergence nonzero"

    SRC, SNK = n, n + 1
    dinic = Dinic(n + 2)
    tot = 0
    for v in range(n):
        if k[v] > 0:
            dinic.add_edge(SRC, v, k[v], 0)
            tot += k[v]
        elif k[v] < 0:
            dinic.add_edge(v, SNK, -k[v], 0)

    handles = []
    for u, v, z in directed_edges:
        handles.append((u, v, z, dinic.add_edge(u, v, 1, 0)))

    mf = dinic.max_flow(SRC, SNK)
    if mf != tot:
        return False, f"Lift max-flow failed: {mf} != {tot}"

    r_param = Fraction(p, q)
    div_real = [Fraction(0)] * n
    min_val = None
    max_val = None
    for u, v, z, (node_u, eidx) in handles:
        rem = dinic.adj[node_u][eidx][1]
        y = 1 - rem
        g = z - p * y
        if g < 0:
            u, v, g = v, u, -g
        val = Fraction(g, q)
        if not (Fraction(1) <= val <= r_param - 1):
            return False, f"Lifted edge value {val} outside [1, {r_param - 1}]"
        div_real[u] += val
        div_real[v] -= val
        min_val = val if min_val is None else min(min_val, val)
        max_val = val if max_val is None else max(max_val, val)

    for v in range(n):
        if div_real[v] != 0:
            return False, f"Real conservation failed at vertex {v}: {div_real[v]}"

    return True, f"Exact real circular {p}/{q}-flow verified: {n}v, {len(directed_edges)}e, range=[{min_val}, {max_val}]"


# ============================================================================
# 4. Petersen Graph Checks (Lemmas 3.1 & 3.2, Triad/Negator Restoration)
# ============================================================================

def check_petersen_lemmas():
    verts = list(combinations(range(5), 2))
    assert len(verts) == 10
    adj = [set() for _ in range(10)]
    edges = []
    for i in range(10):
        for j in range(i + 1, 10):
            if not (set(verts[i]) & set(verts[j])):
                adj[i].add(j)
                adj[j].add(i)
                edges.append((i, j))
    assert len(edges) == 15
    assert compute_girth(10, edges) == 5

    # Lemma 3.1: every 5+5 bisection contains a monochromatic P_3
    ext_bisections = 0
    for A_tuple in combinations(range(10), 5):
        A = set(A_tuple)
        B = set(range(10)) - A
        ok = True
        for part in (A, B):
            for v in part:
                if len(adj[v] & part) >= 2:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            ext_bisections += 1

    # Lemma 3.2: check Figure 1 modular 5-flow and lift it to a real circular 5-flow
    fig1_arcs = [
        (0, 1, 1), (0, 5, 2), (5, 7, 3),
        (1, 2, 2), (1, 6, 4), (6, 8, 2),
        (2, 3, 1), (2, 7, 1), (7, 9, 4),
        (3, 4, 2), (3, 8, 4), (8, 5, 1),
        (4, 0, 3), (4, 9, 4), (9, 6, 3),
    ]
    fig1_ok, fig1_msg = lift_modular_flow_to_real(10, fig1_arcs, p=5, q=1)

    # Verify restoring Triad and Negator yields cubic 10-vertex girth-5 graph (Petersen)
    triad_restored = list(TRIAD_INT_EDGES) + [
        (TRIAD_PORTS["alpha"], TRIAD_PORTS["alpha'"]),
        (9, TRIAD_PORTS["beta"]),
        (9, TRIAD_PORTS["beta'"]),
        (9, TRIAD_PORTS["gamma"]),
    ]
    triad_is_petersen = (
        is_simple(triad_restored)
        and len(triad_restored) == 15
        and compute_girth(10, triad_restored) == 5
    )

    neg_restored = list(NEGATOR_INT_EDGES) + [
        (7, NEGATOR_PORTS["i"]),
        (7, NEGATOR_PORTS["i'"]),
        (7, 8),
        (8, NEGATOR_PORTS["r"]),
        (8, 9),
        (9, NEGATOR_PORTS["o"]),
        (9, NEGATOR_PORTS["o'"]),
    ]
    neg_is_petersen = (
        is_simple(neg_restored)
        and len(neg_restored) == 15
        and compute_girth(10, neg_restored) == 5
    )

    return {
        "ext_bisections": ext_bisections,
        "fig1_real_5flow_ok": fig1_ok,
        "fig1_msg": fig1_msg,
        "triad_is_petersen": triad_is_petersen,
        "negator_is_petersen": neg_is_petersen,
    }


# ============================================================================
# 5. Exact, Assumption-Free SAT + Gale-Hoffman Solver for Lemma 4.1 on L
# ============================================================================

def build_L_flow_network(L_data):
    """
    Build the exact 64-vertex centred-flow network N(L) for Lemma 4.1:
      nodes 0..60 = V(L) (cubic; centred divergence at v is P*s(v), s(v) in {-1,+1})
      node 61 = I (input pair collector: I -> in, I -> in', Z -> I [e_h])
      node 62 = O (output pair collector: out -> O, out' -> O, O -> Z [e_l])
      node 63 = Z (balance node: spoke -> Z, O -> Z, Z -> I; div(Z) = -P*sum(s))

    Mathematical equivalence to the definition of a strict modular (p,q)-flow on L
    (p even, p > 4q > 0, P = p/2, M = P - q):
      1. Writing g(e) = f(e) - P on every edge e of L (89 internal + 5 dangling),
         f(e) in (q, p-q) iff g(e) in (-M, M).
      2. At every degree-3 vertex v in V(L), the three outward representatives lie in
         (q, p-q), so their sum lies in (3q, 3p-3q). Since 0 < 3q < p < 2p < 3p-3q < 3p,
         their sum is 0 mod p iff it equals p or 2p, i.e., div_g(v) in {-P, +P}.
      3. By negation symmetry (g -> -g, s -> -s), a strict flow with |h| < M and |l| >= q
         exists iff one exists with h in (-M, M) and l in [q, 2M).
         Conservation at I sets h = g(e_h) in (-M, M); conservation at O sets
         l = g(e_l) in [q, 2M] (and l < 2M is automatic since g(out), g(out') < M).
      4. Scaling by integer B = 200 > |open_edges| = 95: since every cut U of N(L) crosses
         1 <= c_open(U) <= 95 open edges and all supplies/bounds (P, M, q, 2M) are integers,
         the Gale-Hoffman strict cut condition sum_{v in U} b(v) < cap(U) is equivalent to
         sum_{v in U} b(v) <= cap(U) - 1, which is equivalent to
         sum_{v in U} b(v) <= cap(U) - c_open(U)/B.
         Thus exact integer max-flow with open-edge capacity M*B - 1 is 100% equivalent to
         existence of a real strict flow in N(L).
    """
    I_NODE, O_NODE, Z_NODE = 61, 62, 63
    d = L_data["dangling"]
    open_edges = list(L_data["edges"]) + [
        (I_NODE, d["in"]),
        (I_NODE, d["in'"]),
        (d["out"], O_NODE),
        (d["out'"], O_NODE),
        (d["spoke"], Z_NODE),
        (Z_NODE, I_NODE),
    ]
    e_l = (O_NODE, Z_NODE)
    assert len(open_edges) == 95
    return open_edges, e_l, I_NODE, O_NODE, Z_NODE


def check_contracted_flow(
    S_nodes, s_map, open_edges, e_l, O_NODE, Z_NODE, p, q, sigma_Z, B=200, recover=False
):
    """
    Exact integer max-flow check on N_B(L) with all vertices outside S_nodes contracted
    into a single external vertex W_EXT.
    Infeasibility on any contracted network is an exact necessary condition for feasibility
    on N_B(L); when S_nodes = V(N(L)) (all 64 nodes), it is necessary and sufficient.
    """
    P = p // 2
    M = P - q
    ALL_N = 64
    is_full = (len(S_nodes) == ALL_N)
    node_list = sorted(S_nodes)
    idx_of = {v: i for i, v in enumerate(node_list)}
    W_EXT = None
    if not is_full:
        W_EXT = len(node_list)
        n_net = len(node_list) + 1
    else:
        n_net = ALL_N
    SRC = n_net
    SNK = n_net + 1
    dinic = Dinic(n_net + 2)

    bprime = [0] * n_net
    for v in node_list:
        iv = idx_of[v]
        if v < 61:
            bprime[iv] += B * P * s_map[v]
        elif v == O_NODE:
            bprime[iv] -= q * B
        elif v == Z_NODE:
            bprime[iv] += -B * P * sigma_Z + q * B
    if not is_full:
        bprime[W_EXT] = -sum(bprime[:W_EXT])
    else:
        assert sum(bprime) == 0

    total_supply = 0
    for i in range(n_net):
        if bprime[i] > 0:
            dinic.add_edge(SRC, i, bprime[i], 0)
            total_supply += bprime[i]
        elif bprime[i] < 0:
            dinic.add_edge(i, SNK, -bprime[i], 0)

    cap_open = M * B - 1
    edge_handles = []
    for u, v in open_edges:
        iu = idx_of[u] if u in idx_of else W_EXT
        iv = idx_of[v] if v in idx_of else W_EXT
        if iu != iv:
            h = dinic.add_edge(iu, iv, cap_open, cap_open)
            if recover:
                edge_handles.append((u, v, h))

    u_l, v_l = e_l
    iu_l = idx_of[u_l] if u_l in idx_of else W_EXT
    iv_l = idx_of[v_l] if v_l in idx_of else W_EXT
    h_l = None
    if iu_l != iv_l:
        h_l = dinic.add_edge(iu_l, iv_l, (2 * M - q) * B, 0)

    mf = dinic.max_flow(SRC, SNK)
    if mf == total_supply:
        if not recover:
            return True, None, None
        flow_vals = {}
        for u, v, (node_u, eidx) in edge_handles:
            rem = dinic.adj[node_u][eidx][1]
            flow_vals[(u, v)] = Fraction(cap_open - rem, B)
        if h_l is not None:
            node_u, eidx = h_l
            rem = dinic.adj[node_u][eidx][1]
            g_l = (2 * M - q) * B - rem
            flow_vals[e_l] = Fraction(g_l + q * B, B)
        return True, None, flow_vals

    vis = dinic.reachable_from(SRC)
    if is_full:
        U = {node_list[i] for i in range(n_net) if vis[i]}
        return False, (U, "upper"), None
    else:
        if not vis[W_EXT]:
            U = {node_list[i] for i in range(W_EXT) if vis[i]}
            return False, (U, "upper"), None
        else:
            U = {node_list[i] for i in range(W_EXT) if not vis[i]}
            return False, (U, "lower"), None


def enumerate_fragment_signs(n_frag, int_edges, port_verts, p, q):
    """
    Enumerate all sign vectors s in {-1, +1}^n_frag that admit a strict modular (p,q)-flow
    on the fragment when all 5 dangling edges are free in (-M, M).
    """
    P = p // 2
    M = P - q
    B = 200
    cap_open = M * B - 1
    valid = []
    for mask in range(1 << n_frag):
        s = [1 if ((mask >> i) & 1) else -1 for i in range(n_frag)]
        ssum = sum(s)
        if abs(P * ssum) >= 5 * M:
            continue
        W_EXT = n_frag
        SRC = n_frag + 1
        SNK = n_frag + 2
        dinic = Dinic(n_frag + 3)
        b = [B * P * s[i] for i in range(n_frag)] + [-B * P * ssum]
        tot = 0
        for i, bv in enumerate(b):
            if bv > 0:
                dinic.add_edge(SRC, i, bv, 0)
                tot += bv
            elif bv < 0:
                dinic.add_edge(i, SNK, -bv, 0)
        for u, v in int_edges:
            dinic.add_edge(u, v, cap_open, cap_open)
        for pv in port_verts:
            dinic.add_edge(pv, W_EXT, cap_open, cap_open)
        if dinic.max_flow(SRC, SNK) == tot:
            valid.append(tuple(s))
    return valid


def verify_rational_L_flow(L_data, flow_vals, open_edges, e_l, p, q):
    """Independently verify a reconstructed rational strict modular (p,q)-flow on L."""
    P = Fraction(p, 2)
    M = Fraction(p, 2) - Fraction(q)
    I_NODE, O_NODE, Z_NODE = 61, 62, 63

    for e in open_edges:
        val = flow_vals[e]
        if not (-M < val < M):
            return False, f"Open edge {e} out of bounds: {val}"

    div_mod = [Fraction(0)] * 61
    for u, v in open_edges:
        val = flow_vals[(u, v)]
        rep_out_u = val + P
        rep_out_v = P - val
        if not (q < rep_out_u < p - q and q < rep_out_v < p - q):
            return False, f"Representative out of (q,p-q) on {u}-{v}"
        if u < 61:
            div_mod[u] += rep_out_u
        if v < 61:
            div_mod[v] += rep_out_v

    for v in range(61):
        if (div_mod[v] / p).denominator != 1:
            return False, f"Conservation failed at vertex {v}: {div_mod[v]}"

    d = L_data["dangling"]
    h = flow_vals[(I_NODE, d["in"])] + flow_vals[(I_NODE, d["in'"])]
    l = flow_vals[(d["out"], O_NODE)] + flow_vals[(d["out'"], O_NODE)]
    if not (abs(h) < M and abs(l) >= q):
        return False, f"Transfer violation condition not met: h={h}, l={l}"

    return True, f"h={h}, l={l}"


def check_L_transfer_property(L_data, p, q):
    """
    Exact, assumption-free decision procedure for whether L admits a strict modular (p,q)-flow
    with |h| < M and |l| >= q (p even, p > 4q > 0, M = p/2 - q).

    Zero hand-derived structural clauses (such as monochromatic P_3 clauses) are injected:
    every SAT clause comes strictly from exact Gale-Hoffman max-flow feasibility checks
    on N_B(L) or contracted subnetworks of N_B(L).
    """
    assert p % 2 == 0 and p > 4 * q > 0
    P = p // 2
    M = P - q
    open_edges, e_l, I_NODE, O_NODE, Z_NODE = build_L_flow_network(L_data)
    ALL_NODES = set(range(64))

    open_adj = [[] for _ in range(64)]
    for u, v in open_edges:
        open_adj[u].append(v)
        open_adj[v].append(u)

    all_adj = [list(nbrs) for nbrs in open_adj]
    all_adj[O_NODE].append(Z_NODE)
    all_adj[Z_NODE].append(O_NODE)

    neg_signs = enumerate_fragment_signs(
        7, NEGATOR_INT_EDGES, list(NEGATOR_PORTS.values()), p, q
    )
    tri_signs = enumerate_fragment_signs(
        9, TRIAD_INT_EDGES, list(TRIAD_PORTS.values()), p, q
    )

    frag_verts = L_data["frag_verts"]
    ext_verts = L_data["ext_verts"]

    possible_sigma_Z = []
    for sz in range(-61, 62, 2):
        val = P * sz
        if (q - 2 * M) < val < (4 * M):
            possible_sigma_Z.append(sz)

    total_iters = 0
    total_cuts = 0

    for sigma_Z in possible_sigma_Z:
        target_pos = (61 + sigma_Z) // 2
        if not (0 <= target_pos <= 61):
            continue

        valid_by_frag = {}
        for fname, ftype in L_FRAGMENTS:
            base = neg_signs if ftype == "negator" else tri_signs
            if fname == "F":
                S_FO = set(frag_verts["F"]) | {O_NODE}
                kept = []
                for sv in base:
                    sm = {frag_verts["F"][i]: sv[i] for i in range(len(sv))}
                    ok, _, _ = check_contracted_flow(
                        S_FO, sm, open_edges, e_l, O_NODE, Z_NODE, p, q, sigma_Z
                    )
                    if ok:
                        kept.append(sv)
                valid_by_frag[fname] = kept
            else:
                valid_by_frag[fname] = list(base)

        if any(len(v) == 0 for v in valid_by_frag.values()):
            continue

        solver = make_solver()
        top_id = 61

        all_v_lits = [v + 1 for v in range(61)]
        if target_pos < 61:
            cnf1 = CardEnc.atmost(
                lits=all_v_lits, bound=target_pos, top_id=top_id, encoding=EncType.seqcounter
            )
            top_id = max(top_id, cnf1.nv)
            for cl in cnf1.clauses:
                solver.add_clause(cl)
        if target_pos > 0:
            cnf2 = CardEnc.atmost(
                lits=[-l for l in all_v_lits],
                bound=61 - target_pos,
                top_id=top_id,
                encoding=EncType.seqcounter,
            )
            top_id = max(top_id, cnf2.nv)
            for cl in cnf2.clauses:
                solver.add_clause(cl)

        sel = {}
        for fname, _ in L_FRAGMENTS:
            vs = frag_verts[fname]
            svs = valid_by_frag[fname]
            sels = []
            for sv in svs:
                top_id += 1
                svar = top_id
                sels.append(svar)
                for v, sgn in zip(vs, sv):
                    solver.add_clause([-svar, (v + 1) if sgn == 1 else -(v + 1)])
            sel[fname] = sels
            solver.add_clause(sels)

        # Pure Gale-Hoffman contracted-network pre-checks on adjacent fragment pairs
        pair_specs = [
            ("F", "B", {O_NODE}),
            ("B", "A", set()),
            ("A", "W", set()),
            ("W", "G", set()),
            ("D", "B", set()),
            ("D", "A", set()),
            ("D", "H", set()),
            ("H", "G", set()),
        ]
        surviving_pairs = {}
        for f1, f2, extra_nodes in pair_specs:
            S_pair = set(frag_verts[f1]) | set(frag_verts[f2]) | extra_nodes
            surv = []
            for i1, sv1 in enumerate(valid_by_frag[f1]):
                sm1 = {frag_verts[f1][k]: sv1[k] for k in range(len(sv1))}
                for i2, sv2 in enumerate(valid_by_frag[f2]):
                    sm = dict(sm1)
                    for k, sgn in enumerate(sv2):
                        sm[frag_verts[f2][k]] = sgn
                    ok, _, _ = check_contracted_flow(
                        S_pair, sm, open_edges, e_l, O_NODE, Z_NODE, p, q, sigma_Z
                    )
                    if ok:
                        surv.append((i1, i2))
                    else:
                        solver.add_clause([-sel[f1][i1], -sel[f2][i2]])
            surviving_pairs[(f1, f2)] = surv

        # Pure Gale-Hoffman contracted-network pre-checks on small external neighborhoods
        def precheck_ext_group(ev_names, extra_nodes=()):
            evs = [ext_verts[nm] for nm in ev_names]
            S_sub = set(evs) | set(extra_nodes)
            for sgns in product((-1, 1), repeat=len(evs)):
                sm = dict(zip(evs, sgns))
                ok, _, _ = check_contracted_flow(
                    S_sub, sm, open_edges, e_l, O_NODE, Z_NODE, p, q, sigma_Z
                )
                if not ok:
                    solver.add_clause([
                        -(v + 1) if sgn == 1 else (v + 1)
                        for v, sgn in zip(evs, sgns)
                    ])

        def precheck_frag_ext(fname, ev_names, extra_nodes=()):
            evs = [ext_verts[nm] for nm in ev_names]
            S_sub = set(frag_verts[fname]) | set(evs) | set(extra_nodes)
            for i1, sv1 in enumerate(valid_by_frag[fname]):
                sm1 = {frag_verts[fname][k]: sv1[k] for k in range(len(sv1))}
                for sgns in product((-1, 1), repeat=len(evs)):
                    sm = dict(sm1)
                    for v, sgn in zip(evs, sgns):
                        sm[v] = sgn
                    ok, _, _ = check_contracted_flow(
                        S_sub, sm, open_edges, e_l, O_NODE, Z_NODE, p, q, sigma_Z
                    )
                    if not ok:
                        solver.add_clause(
                            [-sel[fname][i1]]
                            + [-(v + 1) if sgn == 1 else (v + 1) for v, sgn in zip(evs, sgns)]
                        )

        def precheck_pair_ext(f1, f2, ev_names, extra_nodes=()):
            evs = [ext_verts[nm] for nm in ev_names]
            S_sub = set(frag_verts[f1]) | set(frag_verts[f2]) | set(evs) | set(extra_nodes)
            for i1, i2 in surviving_pairs[(f1, f2)]:
                sv1 = valid_by_frag[f1][i1]
                sv2 = valid_by_frag[f2][i2]
                sm_base = {frag_verts[f1][k]: sv1[k] for k in range(len(sv1))}
                for k, sgn in enumerate(sv2):
                    sm_base[frag_verts[f2][k]] = sgn
                for sgns in product((-1, 1), repeat=len(evs)):
                    sm = dict(sm_base)
                    for v, sgn in zip(evs, sgns):
                        sm[v] = sgn
                    ok, _, _ = check_contracted_flow(
                        S_sub, sm, open_edges, e_l, O_NODE, Z_NODE, p, q, sigma_Z
                    )
                    if not ok:
                        solver.add_clause(
                            [-sel[f1][i1], -sel[f2][i2]]
                            + [-(v + 1) if sgn == 1 else (v + 1) for v, sgn in zip(evs, sgns)]
                        )

        precheck_ext_group(["a", "b", "c"])
        precheck_ext_group(["x", "y", "w"])
        precheck_frag_ext("F", ["c"], {O_NODE, Z_NODE})
        precheck_frag_ext("F", ["b", "c"], {O_NODE, Z_NODE})
        precheck_frag_ext("H", ["a"], {I_NODE})
        precheck_frag_ext("H", ["a", "b"], {I_NODE})
        precheck_frag_ext("G", ["b"])
        precheck_frag_ext("G", ["a", "b"], {I_NODE})
        precheck_frag_ext("G", ["b", "c"])
        precheck_frag_ext("G", ["y", "w"])
        precheck_frag_ext("W", ["w"])
        precheck_frag_ext("W", ["y", "w"])
        precheck_frag_ext("D", ["y"])
        precheck_frag_ext("D", ["x", "y", "w"])
        precheck_pair_ext("F", "B", ["b", "c"], {O_NODE, Z_NODE})
        precheck_pair_ext("H", "G", ["a", "b"], {I_NODE})
        precheck_pair_ext("W", "G", ["w"])
        precheck_pair_ext("D", "H", ["x", "y"])

        def frags_set(names):
            res = set()
            for nm in names:
                res.update(frag_verts[nm])
            return res

        subnetworks = [
            frags_set(["F", "B"]) | {ext_verts["c"], ext_verts["b"], O_NODE, Z_NODE},
            frags_set(["F", "B", "H", "G"]) | {ext_verts["c"], ext_verts["b"], ext_verts["a"], O_NODE, Z_NODE, I_NODE},
            frags_set(["D", "H", "A", "B"]) | {ext_verts["x"], ext_verts["y"]},
            frags_set(["A", "W", "G", "D", "H"]) | {ext_verts["x"], ext_verts["y"], ext_verts["w"]},
            ALL_NODES,
        ]

        def cut_metrics(U_set, s_arr):
            c_open = 0
            for u in U_set:
                for w in open_adj[u]:
                    if w not in U_set:
                        c_open += 1
            phi = P * sum(s_arr[v] for v in U_set if v < 61) - (P * sigma_Z if Z_NODE in U_set else 0)
            o_in = O_NODE in U_set
            z_in = Z_NODE in U_set
            umax = M * c_open + (2 * M if (o_in and not z_in) else 0) - (q if (z_in and not o_in) else 0)
            umin = -M * c_open + (q if (o_in and not z_in) else 0) - (2 * M if (z_in and not o_in) else 0)
            return c_open, phi, umax, umin

        def shrink_cut(U_set, mode, s_arr):
            # Step 1: Split into connected components in all_adj (open_edges + e_l).
            # Because cut boundaries and supplies are additive across components with no
            # edges between them, at least one component must violate the cut inequality.
            rem = set(U_set)
            best_comp = None
            while rem:
                start = next(iter(rem))
                rem.remove(start)
                comp = {start}
                q_bfs = [start]
                while q_bfs:
                    u = q_bfs.pop()
                    for w in all_adj[u]:
                        if w in rem:
                            rem.remove(w)
                            comp.add(w)
                            q_bfs.append(w)
                c_open_c, phi_c, umax_c, umin_c = cut_metrics(comp, s_arr)
                if c_open_c > 0 and (
                    (mode == "upper" and phi_c >= umax_c)
                    or (mode == "lower" and phi_c <= umin_c)
                ):
                    if best_comp is None or len(comp) < len(best_comp):
                        best_comp = comp

            U = set(best_comp if best_comp is not None else U_set)
            c_open, phi, _, _ = cut_metrics(U, s_arr)
            o_in = O_NODE in U
            z_in = Z_NODE in U

            # Step 2: Incremental O(deg)-per-candidate greedy shrinking
            improved = True
            while improved and len(U) > 1:
                improved = False
                cands = sorted(
                    U,
                    key=lambda v: (
                        0 if (v < 61 and ((mode == "upper" and s_arr[v] == -1) or (mode == "lower" and s_arr[v] == 1)))
                        else (1 if v >= 61 else 2)
                    ),
                )
                for v in cands:
                    nbrs = open_adj[v]
                    in_u = 0
                    for w in nbrs:
                        if w in U:
                            in_u += 1
                    new_c_open = c_open + 2 * in_u - len(nbrs)
                    if new_c_open <= 0:
                        continue
                    if v < 61:
                        new_phi = phi - P * s_arr[v]
                    elif v == Z_NODE:
                        new_phi = phi + P * sigma_Z
                    else:
                        new_phi = phi
                    new_o_in = o_in and (v != O_NODE)
                    new_z_in = z_in and (v != Z_NODE)
                    if mode == "upper":
                        new_bound = (
                            M * new_c_open
                            + (2 * M if (new_o_in and not new_z_in) else 0)
                            - (q if (new_z_in and not new_o_in) else 0)
                        )
                        viol = (new_phi >= new_bound)
                    else:
                        new_bound = (
                            -M * new_c_open
                            + (q if (new_o_in and not new_z_in) else 0)
                            - (2 * M if (new_z_in and not new_o_in) else 0)
                        )
                        viol = (new_phi <= new_bound)
                    if viol:
                        U.remove(v)
                        c_open = new_c_open
                        phi = new_phi
                        o_in = new_o_in
                        z_in = new_z_in
                        improved = True
                        break
            return U

        card_count = 0

        def add_cut_constraint(U_set, mode, s_arr):
            nonlocal top_id, card_count, total_cuts
            c_open, phi, umax, umin = cut_metrics(U_set, s_arr)
            assert c_open > 0
            U_L = sorted(v for v in U_set if v < 61)
            if mode == "upper":
                assert phi >= umax
                rhs = umax + (P * sigma_Z if Z_NODE in U_set else 0) - 1
                K = rhs // P
                r = (K + len(U_L)) // 2
                lits = [v + 1 for v in U_L]
                active = [v + 1 for v in U_L if s_arr[v] == 1]
            else:
                assert phi <= umin
                rhs = -umin - (P * sigma_Z if Z_NODE in U_set else 0) - 1
                K = rhs // P
                r = (K + len(U_L)) // 2
                lits = [-(v + 1) for v in U_L]
                active = [-(v + 1) for v in U_L if s_arr[v] == -1]

            assert len(active) > r, f"Cut constraint not violated: |active|={len(active)}, r={r}"
            total_cuts += 1

            if r < 0 or len(lits) == 0:
                solver.add_clause([])
            elif r == 0:
                for lit in lits:
                    solver.add_clause([-lit])
            elif r == len(lits) - 1:
                solver.add_clause([-lit for lit in lits])
            elif len(lits) <= 32 and card_count < 2500:
                cnf = CardEnc.atmost(lits=lits, bound=r, top_id=top_id, encoding=EncType.seqcounter)
                top_id = max(top_id, cnf.nv)
                for cl in cnf.clauses:
                    solver.add_clause(cl)
                card_count += 1
            else:
                solver.add_clause([-lit for lit in active[: r + 1]])

        while solver.solve():
            total_iters += 1
            model = solver.get_model()
            s_arr = [1 if model[v] > 0 else -1 for v in range(61)]
            s_map = {v: s_arr[v] for v in range(61)}

            found_cut = False
            for S_sub in subnetworks:
                is_full = (len(S_sub) == 64)
                ok, cut_info, flow_vals = check_contracted_flow(
                    S_sub, s_map, open_edges, e_l, O_NODE, Z_NODE, p, q, sigma_Z, recover=is_full
                )
                if not ok:
                    U_raw, mode = cut_info
                    U_min = shrink_cut(U_raw, mode, s_arr)
                    if is_full:
                        U_comp_raw = ALL_NODES - U_raw
                        comp_mode = "lower" if mode == "upper" else "upper"
                        U_comp_min = shrink_cut(U_comp_raw, comp_mode, s_arr)
                        if len(U_comp_min) < len(U_min):
                            U_min, mode = U_comp_min, comp_mode
                    add_cut_constraint(U_min, mode, s_arr)
                    found_cut = True
                    break
                elif is_full:
                    cert_ok, cert_msg = verify_rational_L_flow(
                        L_data, flow_vals, open_edges, e_l, p, q
                    )
                    assert cert_ok, f"Internal verification failed on recovered flow: {cert_msg}"
                    solver.delete()
                    return {
                        "no_violation": False,
                        "negator_valid_signs": len(neg_signs),
                        "triad_valid_signs": len(tri_signs),
                        "iterations": total_iters,
                        "cuts_added": total_cuts,
                        "witness_info": cert_msg,
                    }
            assert found_cut

        solver.delete()

    return {
        "no_violation": True,
        "negator_valid_signs": len(neg_signs),
        "triad_valid_signs": len(tri_signs),
        "iterations": total_iters,
        "cuts_added": total_cuts,
        "witness_info": "",
    }


# ============================================================================
# 6. Exact Verification of Lemma 4.2 on H_m (Bellman-Ford Difference System)
# ============================================================================

def bellman_ford_exact(n_vars, edges):
    """
    Exact decision procedure over R for a system of strict and non-strict difference
    constraints on x_0, ..., x_{n_vars-1}. Each edge (u, v, w, e) encodes:
      x_v - x_u <= w  (if e == 0)
      x_v - x_u <  w  (if e == -1)
    Uses lexicographic weights (w, e) representing w + e*eps for infinitesimal eps > 0.
    Returns (True, rational_solution) if feasible, or (False, None) if infeasible.
    """
    dist = [(0, 0)] * n_vars
    for step in range(n_vars):
        updated = False
        for u, v, w, e in edges:
            du0, du1 = dist[u]
            nw = du0 + w
            ne = du1 + e
            dv0, dv1 = dist[v]
            if nw < dv0 or (nw == dv0 and ne < dv1):
                if step == n_vars - 1:
                    return False, None
                dist[v] = (nw, ne)
                updated = True
        if not updated:
            break
    max_e = max(abs(d[1]) for d in dist) + 1
    eps = Fraction(1, 4 * max_e)
    sol = [Fraction(d[0]) + eps * Fraction(d[1]) for d in dist]
    for u, v, w, e in edges:
        diff = sol[v] - sol[u]
        if e == 0:
            assert diff <= w
        else:
            assert diff < w
    return True, sol


def verify_lemma_4_2_Hm(m, p, q, enforce_transfer=True):
    """
    Exact computational verification of Lemma 4.2 on H_m:
    In any strict modular (p,q)-flow on H_m (p even, p > 4q > 0, P = p/2, M = P - q),
    let l_j in (-2M, 2M) be the centred output-pair sum leaving copy L_j (and entering L_{j+1}).
    Because |V(L_j)| = 61 is odd and the spoke to z has centred value in (-M, M),
    conservation over L_j forces:
        l_j - l_{j-1} in (P*sigma_j - M, P*sigma_j + M)
    for some odd sigma_j with |P*sigma_j| < 5*M.
    When Lemma 4.1 holds on L (enforce_transfer=True), every copy also satisfies:
        NOT(-M < l_{j-1} < M  AND  |l_j| >= q),
    which is logically equivalent to the 3-way disjunction:
        (l_{j-1} <= -M)  OR  (l_{j-1} >= M)  OR  (-q < l_j < q).

    Exhaustively checks EVERY combination of (sigma_0..sigma_{m-1}, case_0..case_{m-1})
    with exact lexicographic Bellman-Ford. Returns no_solution=True iff NO real tuple
    (l_0, ..., l_{m-1}) exists, proving H_m admits NO strict modular (p,q)-flow.
    """
    assert p % 2 == 0 and p > 4 * q > 0
    P = p // 2
    M = P - q
    allowed_sigma = [s for s in range(-61, 62, 2) if abs(P * s) < 5 * M]

    # Variables: 0..m-1 for l_0..l_{m-1}, and m for reference 0 (so l_j = x_j - x_m).
    base_edges = []
    for j in range(m):
        base_edges.append((m, j, 2 * M, -1))  # l_j < 2M
        base_edges.append((j, m, 2 * M, -1))  # -l_j < 2M

    case_choices = (0, 1, 2) if enforce_transfer else (-1,)
    branches_checked = 0

    for sigs in product(allowed_sigma, repeat=m):
        sig_edges = list(base_edges)
        for j in range(m):
            prev = (j - 1) % m
            sig = sigs[j]
            sig_edges.append((prev, j, P * sig + M, -1))  # l_j - l_prev < P*sig + M
            sig_edges.append((j, prev, M - P * sig, -1))  # l_prev - l_j < M - P*sig

        for cases in product(case_choices, repeat=m):
            branches_checked += 1
            edges = list(sig_edges)
            for j in range(m):
                prev = (j - 1) % m
                c = cases[j]
                if c == 0:
                    edges.append((m, prev, -M, 0))   # l_prev <= -M
                elif c == 1:
                    edges.append((prev, m, -M, 0))   # l_prev >= M
                elif c == 2:
                    edges.append((m, j, q, -1))      # l_j < q
                    edges.append((j, m, q, -1))      # -l_j < q

            ok, sol = bellman_ford_exact(m + 1, edges)
            if ok:
                l_vals = [sol[j] - sol[m] for j in range(m)]
                # Independently verify all constraints on l_vals
                for j in range(m):
                    prev = (j - 1) % m
                    assert -2 * M < l_vals[j] < 2 * M
                    diff = l_vals[j] - l_vals[prev]
                    assert any(P * s - M < diff < P * s + M for s in allowed_sigma)
                    if enforce_transfer:
                        assert not (abs(l_vals[prev]) < M and abs(l_vals[j]) >= q)
                return {
                    "no_solution": False,
                    "branches_checked": branches_checked,
                    "witness_l": [str(v) for v in l_vals],
                }

    return {
        "no_solution": True,
        "branches_checked": branches_checked,
        "witness_l": None,
    }


# ============================================================================
# 7. Appendix A Modular (14,3)-Flow Verification & Real Flow Lift on G_184
# ============================================================================

def verify_appendix_A_flow(L_data, perturb_edge=None):
    """
    Assemble the explicit modular (14,3)-flow on G_184 = H_3 from Appendix A
    (Figures 6 & 7 and the two outer paths) and check:
      - every residue lies in [3, 11]
      - every joined pair of fragment dangling edges sums to 0 mod 14
      - conservation mod 14 holds at all 184 vertices (including hub z).
    """
    n_G, edges_G, z = build_Hm(L_data, 3)
    nL = L_data["n"]
    frag_verts = L_data["frag_verts"]
    ext_verts = L_data["ext_verts"]

    directed_edges = {}

    def add_dir(u, v, val):
        if not (3 <= val <= 11):
            return False, f"Value {val} outside [3,11] on edge ({u},{v})"
        key = (u, v) if u < v else (v, u)
        if key in directed_edges:
            u0, v0, val0 = directed_edges[key]
            if (u0, v0) == (u, v):
                if (val0 - val) % 14 != 0:
                    return False, f"Inconsistent edge ({u},{v}): {val0} vs {val}"
            else:
                if (val0 + val) % 14 != 0:
                    return False, f"Mismatched join ({u},{v}): {val0} + {val} != 0 mod 14"
        else:
            directed_edges[key] = (u, v, val)
        return True, ""

    def get_port_flow(fname, pname, c):
        ftype = dict(L_FRAGMENTS)[fname]
        if ftype == "triad":
            return TRIAD_FLOWS[fname]["ports"][pname][c]
        return NEGATOR_FLOWS[fname]["ports"][pname][c]

    def resolve_v(c, spec):
        off = c * nL
        kind, label = spec
        if kind == "ext":
            return off + ext_verts[label]
        ftype = dict(L_FRAGMENTS)[kind]
        idx = TRIAD_PORTS[label] if ftype == "triad" else NEGATOR_PORTS[label]
        return off + frag_verts[kind][idx]

    for c in range(3):
        off = c * nL
        for fname, ftype in L_FRAGMENTS:
            vs = frag_verts[fname]
            if ftype == "triad":
                elist = TRIAD_INT_EDGES
                flist = TRIAD_FLOWS[fname]["int"]
            else:
                elist = NEGATOR_INT_EDGES
                flist = NEGATOR_FLOWS[fname]["int"]
            for idx, ((u, v), triple) in enumerate(zip(elist, flist)):
                val = triple[c]
                if perturb_edge == (c, fname, idx):
                    val = ((val - 3 + 1) % 9) + 3
                ok, msg = add_dir(off + vs[u], off + vs[v], val)
                if not ok:
                    return False, msg, None

        for s1, s2 in L_CONNECTING_EDGES:
            u = resolve_v(c, s1)
            v = resolve_v(c, s2)
            k1, l1 = s1
            k2, l2 = s2
            if k1 != "ext" and k2 != "ext":
                v1 = get_port_flow(k1, l1, c)
                v2 = get_port_flow(k2, l2, c)
                ok, msg = add_dir(u, v, v1)
                if not ok:
                    return False, msg, None
                ok, msg = add_dir(v, u, v2)
                if not ok:
                    return False, msg, None
            elif k1 != "ext" and k2 == "ext":
                v1 = get_port_flow(k1, l1, c)
                ok, msg = add_dir(u, v, v1)
                if not ok:
                    return False, msg, None
            elif k1 == "ext" and k2 != "ext":
                v2 = get_port_flow(k2, l2, c)
                ok, msg = add_dir(v, u, v2)
                if not ok:
                    return False, msg, None
            else:
                if (l1, l2) in OUTER_PATH_FLOWS:
                    val = OUTER_PATH_FLOWS[(l1, l2)][c]
                    ok, msg = add_dir(u, v, val)
                elif (l2, l1) in OUTER_PATH_FLOWS:
                    val = OUTER_PATH_FLOWS[(l2, l1)][c]
                    ok, msg = add_dir(v, u, val)
                else:
                    return False, f"Missing outer path flow for {s1}-{s2}", None
                if not ok:
                    return False, msg, None

        cn = (c + 1) % 3
        u_out = resolve_v(c, ("F", "o"))
        v_in = resolve_v(cn, ("ext", "a"))
        ok, msg = add_dir(u_out, v_in, get_port_flow("F", "o", c))
        if not ok:
            return False, msg, None
        ok, msg = add_dir(v_in, u_out, OUTER_PATH_FLOWS[("a", "in")][cn])
        if not ok:
            return False, msg, None

        u_outp = resolve_v(c, ("F", "o'"))
        v_inp = resolve_v(cn, ("H", "i'"))
        ok, msg = add_dir(u_outp, v_inp, get_port_flow("F", "o'", c))
        if not ok:
            return False, msg, None
        ok, msg = add_dir(v_inp, u_outp, get_port_flow("H", "i'", cn))
        if not ok:
            return False, msg, None

        u_c = resolve_v(c, ("ext", "c"))
        ok, msg = add_dir(u_c, z, OUTER_PATH_FLOWS[("c", "z")][c])
        if not ok:
            return False, msg, None

    edge_keys_G = {(u, v) if u < v else (v, u) for u, v in edges_G}
    if set(directed_edges.keys()) != edge_keys_G:
        return False, f"Edge set mismatch: {len(directed_edges)} vs {len(edge_keys_G)}", None

    div = [0] * n_G
    for u, v, val in directed_edges.values():
        div[u] += val
        div[v] -= val
    bad = [(v, div[v] % 14) for v in range(n_G) if div[v] % 14 != 0]
    if bad:
        return False, f"Conservation failed at {len(bad)} vertices, first={bad[0]}", None

    return (
        True,
        f"All {n_G} vertices and {len(edges_G)} edges verified mod 14 in [3,11]",
        list(directed_edges.values()),
    )


# ============================================================================
# 8. Exact 3-Edge-Colourability Checker (Strong Snark & 25-vertex 7-pole)
# ============================================================================

def is_3_edge_colourable(n_verts, edges, dangling_verts=()):
    """Exact SAT test for 3-edge-colourability of a cubic graph or cubic multipole."""
    all_inc = [[] for _ in range(n_verts)]
    eid = 0
    for u, v in edges:
        all_inc[u].append(eid)
        all_inc[v].append(eid)
        eid += 1
    for u in dangling_verts:
        all_inc[u].append(eid)
        eid += 1
    num_e = eid

    solver = make_solver()
    for e in range(num_e):
        v0, v1, v2 = 3 * e + 1, 3 * e + 2, 3 * e + 3
        solver.add_clause([v0, v1, v2])
        solver.add_clause([-v0, -v1])
        solver.add_clause([-v0, -v2])
        solver.add_clause([-v1, -v2])
    for v in range(n_verts):
        inc = all_inc[v]
        for i in range(len(inc)):
            for j in range(i + 1, len(inc)):
                e1, e2 = inc[i], inc[j]
                for c in range(3):
                    solver.add_clause([-(3 * e1 + c + 1), -(3 * e2 + c + 1)])
    sat = solver.solve()
    solver.delete()
    return sat


def check_strong_snark_G184(L_data):
    """
    1. Check that the 25-vertex 7-pole M_25 = A U W U G in L has NO 3-edge-colouring.
    2. Check that G_184 itself has NO 3-edge-colouring.
    3. Directly check that G_184 * e has NO 3-edge-colouring for ALL 276 edges e.
    """
    M25_verts = sorted(
        L_data["frag_verts"]["A"] + L_data["frag_verts"]["W"] + L_data["frag_verts"]["G"]
    )
    assert len(M25_verts) == 25
    vmap = {v: i for i, v in enumerate(M25_verts)}
    mset = set(M25_verts)
    m_edges = []
    m_dang = []
    for u, v in L_data["edges"]:
        if u in mset and v in mset:
            m_edges.append((vmap[u], vmap[v]))
        elif u in mset:
            m_dang.append(vmap[u])
        elif v in mset:
            m_dang.append(vmap[v])
    for dv in L_data["dangling"].values():
        if dv in mset:
            m_dang.append(vmap[dv])
    assert len(m_dang) == 7
    m25_colourable = is_3_edge_colourable(25, m_edges, m_dang)

    n_G, edges_G, _ = build_Hm(L_data, 3)
    g184_colourable = is_3_edge_colourable(n_G, edges_G)

    adj_G = [[] for _ in range(n_G)]
    for u, v in edges_G:
        adj_G[u].append(v)
        adj_G[v].append(u)

    colourable_after_delete = 0
    for u, v in edges_G:
        nu = [w for w in adj_G[u] if w != v]
        nv = [w for w in adj_G[v] if w != u]
        assert len(nu) == 2 and len(nv) == 2
        rem = [w for w in range(n_G) if w != u and w != v]
        rmap = {w: i for i, w in enumerate(rem)}
        e_star = []
        for a, b in edges_G:
            if a not in (u, v) and b not in (u, v):
                e_star.append((rmap[a], rmap[b]))
        e_star.append((rmap[nu[0]], rmap[nu[1]]))
        e_star.append((rmap[nv[0]], rmap[nv[1]]))
        if is_3_edge_colourable(len(rem), e_star):
            colourable_after_delete += 1

    return {
        "m25_colourable": m25_colourable,
        "g184_colourable": g184_colourable,
        "g184_edges_checked": len(edges_G),
        "g184_star_colourable_count": colourable_after_delete,
    }


# ============================================================================
# 9. Deterministic Exact Cut Enumeration (All Cuts of Size <= 4)
# ============================================================================

def mask_has_cycle(orig_adj, mask):
    """Exact check whether the induced subgraph on bitmask `mask` contains a cycle."""
    if mask.bit_count() < 3:
        return False
    rem = mask
    while rem:
        lsb = rem & -rem
        start = lsb.bit_length() - 1
        rem ^= lsb
        comp_v = 1
        comp_deg_sum = 0
        q = [start]
        while q:
            u = q.pop()
            nbrs_mask = orig_adj[u] & mask
            comp_deg_sum += nbrs_mask.bit_count()
            unvis = nbrs_mask & rem
            while unvis:
                b = unvis & -unvis
                unvis ^= b
                rem ^= b
                comp_v += 1
                q.append(b.bit_length() - 1)
        if (comp_deg_sum // 2) >= comp_v:
            return True
    return False


def find_bad_cut_le_4(n_orig, orig_edges, is_bad_shore, budget=4):
    """
    Deterministic, 100%-exact search for ANY connected subset W of V(G) with |d_G W| <= budget
    satisfying `is_bad_shore(W_bitmask)`.

    Uses recursive spanning-tree branching with edge contraction down to budget=2,
    where ALL 1-edge and 2-edge cuts are found deterministically via exact F_2
    fundamental-cycle-space bitmask signatures.
    """
    base_calls = 0

    def check_base_le2(masks, edges, rem_budget):
        nonlocal base_calls
        base_calls += 1
        n = len(masks)
        if n <= 1 or not edges:
            return None

        adj = [[] for _ in range(n)]
        for idx, (u, v, _) in enumerate(edges):
            adj[u].append((v, idx))
            adj[v].append((u, idx))

        parent = [-1] * n
        parent_e = [-1] * n
        order = [0]
        visited = [False] * n
        visited[0] = True
        is_tree = [False] * len(edges)

        stack = [0]
        while stack:
            u = stack.pop()
            for v, idx in adj[u]:
                if not visited[v]:
                    visited[v] = True
                    parent[v] = u
                    parent_e[v] = idx
                    is_tree[idx] = True
                    order.append(v)
                    stack.append(v)

        sig = [0] * len(edges)
        diff = [0] * n
        nt_bit = 1
        for idx, (u, v, _) in enumerate(edges):
            if not is_tree[idx]:
                sig[idx] = nt_bit
                diff[u] ^= nt_bit
                diff[v] ^= nt_bit
                nt_bit <<= 1

        sub_mask = list(masks)
        all_mask = 0
        for m in masks:
            all_mask |= m

        for u in reversed(order):
            pe = parent_e[u]
            if pe != -1:
                sig[pe] = diff[u]
                p_u = parent[u]
                diff[p_u] ^= diff[u]
                sub_mask[p_u] |= sub_mask[u]

        buckets = {}
        for idx, s in enumerate(sig):
            if s in buckets:
                buckets[s].append(idx)
            else:
                buckets[s] = [idx]

        # 1-edge cuts (bridges: sig == 0)
        for idx in buckets.get(0, []):
            u, v, _ = edges[idx]
            child = v if parent[v] == u else u
            m1 = sub_mask[child]
            m2 = all_mask ^ m1
            if is_bad_shore(m1):
                return m1
            if is_bad_shore(m2):
                return m2

        if rem_budget == 1:
            return None

        # 2-edge cuts (pairs of edges sharing the same F_2 cycle-space signature)
        for elist in buckets.values():
            k = len(elist)
            if k < 2:
                continue
            for i in range(k):
                e1 = elist[i]
                for j in range(i + 1, k):
                    e2 = elist[j]
                    seen = [False] * n
                    for start in range(n):
                        if seen[start]:
                            continue
                        seen[start] = True
                        cmask = masks[start]
                        q = [start]
                        while q:
                            cu = q.pop()
                            for cv, eidx in adj[cu]:
                                if eidx != e1 and eidx != e2 and not seen[cv]:
                                    seen[cv] = True
                                    cmask |= masks[cv]
                                    q.append(cv)
                        if cmask != all_mask and is_bad_shore(cmask):
                            return cmask
        return None

    def get_components(masks, edges):
        n = len(masks)
        adj = [[] for _ in range(n)]
        for u, v, eid in edges:
            adj[u].append((v, eid))
            adj[v].append((u, eid))
        comp_id = [-1] * n
        comps = []
        for s in range(n):
            if comp_id[s] != -1:
                continue
            cid = len(comps)
            nodes = [s]
            comp_id[s] = cid
            q = [s]
            while q:
                u = q.pop()
                for v, _ in adj[u]:
                    if comp_id[v] == -1:
                        comp_id[v] = cid
                        nodes.append(v)
                        q.append(v)
            comps.append(nodes)
        return comps, comp_id

    def recurse(masks, edges, rem_budget):
        n = len(masks)
        if n <= 1 or not edges:
            return None
        if rem_budget <= 2:
            return check_base_le2(masks, edges, rem_budget)

        adj = [[] for _ in range(n)]
        for u, v, eid in edges:
            adj[u].append((v, eid))
            adj[v].append((u, eid))
        visited = [False] * n
        visited[0] = True
        tree_edges = []
        stack = [0]
        while stack:
            u = stack.pop()
            for v, eid in adj[u]:
                if not visited[v]:
                    visited[v] = True
                    tree_edges.append([u, v, eid])
                    stack.append(v)

        cur_masks = list(masks)
        cur_edges = list(edges)
        cur_n = n
        all_mask = 0
        for m in masks:
            all_mask |= m

        for t_idx in range(len(tree_edges)):
            if cur_n <= 1:
                break
            u, v, del_eid = tree_edges[t_idx]
            assert u != v

            # Branch 1: del_eid IS in the cut -> delete it
            next_edges = [e for e in cur_edges if e[2] != del_eid]
            comps, _ = get_components(cur_masks, next_edges)
            if len(comps) == 1:
                res = recurse(cur_masks, next_edges, rem_budget - 1)
                if res is not None:
                    return res
            else:
                for comp_nodes in comps:
                    cmask = 0
                    for x in comp_nodes:
                        cmask |= cur_masks[x]
                    if cmask != all_mask and is_bad_shore(cmask):
                        return cmask
                    if len(comp_nodes) >= 2 and rem_budget - 1 >= 1:
                        lmap = {x: i for i, x in enumerate(comp_nodes)}
                        c_masks = [cur_masks[x] for x in comp_nodes]
                        c_edges = [
                            (lmap[a], lmap[b], eid)
                            for a, b, eid in next_edges
                            if a in lmap and b in lmap
                        ]
                        res = recurse(c_masks, c_edges, rem_budget - 1)
                        if res is not None:
                            return res

            # Branch 2: del_eid is NOT in the cut -> contract u and v
            if u > v:
                u, v = v, u
            last = cur_n - 1
            cur_masks[u] |= cur_masks[v]
            if v != last:
                cur_masks[v] = cur_masks[last]
            cur_masks.pop()
            cur_n -= 1

            new_edges = []
            for a, b, eid in cur_edges:
                if a == v:
                    a = u
                elif a == last:
                    a = v
                if b == v:
                    b = u
                elif b == last:
                    b = v
                if a != b:
                    new_edges.append((a, b, eid))
            cur_edges = new_edges

            for j in range(t_idx + 1, len(tree_edges)):
                te = tree_edges[j]
                if te[0] == v:
                    te[0] = u
                elif te[0] == last:
                    te[0] = v
                if te[1] == v:
                    te[1] = u
                elif te[1] == last:
                    te[1] = v

        return None

    init_masks = [1 << i for i in range(n_orig)]
    init_edges = [(u, v, idx) for idx, (u, v) in enumerate(orig_edges)]
    witness = recurse(init_masks, init_edges, budget)
    return (witness is not None), witness, base_calls


def build_adj_bitmasks(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    return adj


def check_L_cuts(L_data):
    """Verify Lemma B.1: every cycle-containing W <= V(L) has |d_L W| >= 5."""
    n = L_data["n"] + 1
    g = L_data["n"]
    edges = list(L_data["edges"]) + [(v, g) for v in L_data["dangling"].values()]
    adj_mask = build_adj_bitmasks(n, edges)
    g_bit = 1 << g

    def is_bad(W_mask):
        return (W_mask & g_bit) == 0 and mask_has_cycle(adj_mask, W_mask)

    found, witness, calls = find_bad_cut_le_4(n, edges, is_bad, budget=4)
    return (not found), witness, calls


def check_G184_cuts(L_data):
    """Verify Lemma 4.3 for G_184: girth = 5 and cyclic edge-connectivity = 5."""
    n, edges, _ = build_Hm(L_data, 3)
    girth = compute_girth(n, edges)
    adj_mask = build_adj_bitmasks(n, edges)
    full_mask = (1 << n) - 1

    def is_bad(W_mask):
        return mask_has_cycle(adj_mask, W_mask) and mask_has_cycle(adj_mask, full_mask ^ W_mask)

    found, witness, calls = find_bad_cut_le_4(n, edges, is_bad, budget=4)

    # Exhibit a cyclic cut of size 5 (pentagon in negator F of copy 0: N0-N2-N3-N1-N6-N0)
    f_vs = L_data["frag_verts"]["F"]
    pent = {f_vs[0], f_vs[2], f_vs[3], f_vs[1], f_vs[6]}
    pent_mask = sum(1 << v for v in pent)
    pent_boundary = sum(1 for u, v in edges if (u in pent) != (v in pent))
    pent_is_cyclic_5cut = (
        pent_boundary == 5
        and mask_has_cycle(adj_mask, pent_mask)
        and mask_has_cycle(adj_mask, full_mask ^ pent_mask)
    )
    return {
        "girth": girth,
        "no_cyclic_cut_le_4": (not found),
        "pent_is_cyclic_5cut": pent_is_cyclic_5cut,
        "base_calls": calls,
    }


def check_H5_cuts(L_data):
    """Verify Lemma 4.3 for H_5: every W <= V(H_5) \\ {z} inducing a cycle has |d W| >= 5."""
    n, edges, z = build_Hm(L_data, 5)
    girth = compute_girth(n, edges)
    adj_mask = build_adj_bitmasks(n, edges)
    z_bit = 1 << z

    def is_bad(W_mask):
        return (W_mask & z_bit) == 0 and mask_has_cycle(adj_mask, W_mask)

    found, witness, calls = find_bad_cut_le_4(n, edges, is_bad, budget=4)
    return {
        "girth": girth,
        "no_cyclic_cut_le_4_avoiding_z": (not found),
        "base_calls": calls,
    }


# ============================================================================
# 10. Main Execution & Negative Controls
# ============================================================================

def main():
    t0 = time.time()

    # Step 1: Petersen graph foundations (Lemmas 3.1 & 3.2)
    pet = check_petersen_lemmas()
    print(f"[1] Petersen checks: {pet} ({time.time() - t0:.2f}s)")

    # Step 2: Build L, G_184 = H_3, H_5
    L_data = build_L()
    girth_L = compute_girth(L_data["n"], L_data["edges"])
    print(f"[2] Built L: n={L_data['n']}, m_int={len(L_data['edges'])}, girth={girth_L} ({time.time() - t0:.2f}s)")

    # Step 3: Exact, assumption-free verification of Lemma 4.1 on L for (14, 3)
    t_flow = time.time()
    res_14_3 = check_L_transfer_property(L_data, p=14, q=3)
    print(f"[3] L transfer check (p=14, q=3, assumption-free): {res_14_3} ({time.time() - t_flow:.2f}s)")

    # Step 4: Exact verification of Lemma 4.2 on H_3 (= G_184) and H_5
    # Together with Step 3, this proves neither H_5 nor G_184 admits a strict modular (14,3)-flow,
    # establishing the lower bound Phi_c(G_184) >= 14/3 as well as the main finite claim on H_5.
    t_l42 = time.time()
    res_H3_no_strict = verify_lemma_4_2_Hm(m=3, p=14, q=3, enforce_transfer=res_14_3["no_violation"])
    res_H5_no_strict = verify_lemma_4_2_Hm(m=5, p=14, q=3, enforce_transfer=res_14_3["no_violation"])
    print(f"[4a] Lemma 4.2 on G_184=H_3 (14,3): {res_H3_no_strict}")
    print(f"[4b] Lemma 4.2 on H_5 (14,3):       {res_H5_no_strict} ({time.time() - t_l42:.2f}s)")

    # Step 5: Appendix A modular (14,3)-flow on G_184 = H_3 AND explicit lift to a REAL 14/3-flow
    appA_ok, appA_msg, appA_arcs = verify_appendix_A_flow(L_data)
    lift_ok, lift_msg = (False, "skipped")
    if appA_ok:
        lift_ok, lift_msg = lift_modular_flow_to_real(184, appA_arcs, p=14, q=3)
    print(f"[5a] Appendix A modular (14,3)-flow on G_184: ok={appA_ok} ({appA_msg})")
    print(f"[5b] Explicit real circular 14/3-flow lift:   ok={lift_ok} ({lift_msg})")

    # Step 6: Strong snark check on G_184
    t_str = time.time()
    strong_res = check_strong_snark_G184(L_data)
    print(f"[6] Strong snark G_184: {strong_res} ({time.time() - t_str:.2f}s)")

    # Step 7: Exact cut checks on L (Lemma B.1), G_184 (Lemma 4.3), and H_5 (Lemma 4.3)
    t_cut = time.time()
    L_cut_ok, _, L_cut_calls = check_L_cuts(L_data)
    print(f"[7a] L cut check (Lemma B.1): ok={L_cut_ok}, base_calls={L_cut_calls} ({time.time() - t_cut:.2f}s)")

    t_cut = time.time()
    G184_cut = check_G184_cuts(L_data)
    print(f"[7b] G_184 cut check: {G184_cut} ({time.time() - t_cut:.2f}s)")

    t_cut = time.time()
    H5_cut = check_H5_cuts(L_data)
    print(f"[7c] H_5 cut check: {H5_cut} ({time.time() - t_cut:.2f}s)")

    # Step 8: NEGATIVE CONTROLS (all must be REJECTED)
    # NC1: Shifted parameter (p=140, q=29) on the exact same assumption-free L transfer solver.
    t_nc = time.time()
    nc_flow = check_L_transfer_property(L_data, p=140, q=29)
    nc1_rejected = (not nc_flow["no_violation"]) and bool(nc_flow["witness_info"])
    print(f"[NC1] Shifted parameter (p=140, q=29): rejected={nc1_rejected}, detail={nc_flow} ({time.time() - t_nc:.2f}s)")

    # NC2: Even cycle H_4 (m=4) in Lemma 4.2 solver -> must find an explicit feasible solution.
    nc_H4 = verify_lemma_4_2_Hm(m=4, p=14, q=3, enforce_transfer=True)
    nc2_rejected = (not nc_H4["no_solution"]) and (nc_H4["witness_l"] is not None)
    print(f"[NC2] Even cycle H_4 in Lemma 4.2: rejected={nc2_rejected}, detail={nc_H4}")

    # NC3: Perturb one edge in Appendix A's flow -> must be rejected.
    nc_appA_ok, nc_appA_msg, _ = verify_appendix_A_flow(L_data, perturb_edge=(0, "A", 0))
    nc3_rejected = not nc_appA_ok
    print(f"[NC3] Perturbed Appendix A flow: rejected={nc3_rejected} ({nc_appA_msg})")

    # NC4: Corrupt L into a 65-vertex simple cubic 5-pole containing a 4-cycle ladder of
    # boundary size 4 -> check_L_cuts must reject with a verified boundary-4 cyclic witness.
    va, vb = L_data["ext_verts"]["a"], L_data["ext_verts"]["b"]
    vx, vy = L_data["ext_verts"]["x"], L_data["ext_verts"]["y"]
    drop_keys = {
        (va, vb) if va < vb else (vb, va),
        (vx, vy) if vx < vy else (vy, vx),
    }
    corrupt_edges = [
        (u, v) for (u, v) in L_data["edges"]
        if ((u, v) if u < v else (v, u)) not in drop_keys
    ]
    assert len(corrupt_edges) == len(L_data["edges"]) - 2
    p1, q1, p2, q2 = 61, 62, 63, 64
    corrupt_edges.extend([
        (va, p1), (p1, q1), (q1, vb),
        (vx, p2), (p2, q2), (q2, vy),
        (p1, p2), (q1, q2),
    ])
    assert is_simple(corrupt_edges)
    corrupt_L = {
        "n": 65,
        "edges": corrupt_edges,
        "dangling": dict(L_data["dangling"]),
    }
    c_deg = [0] * 65
    for u, v in corrupt_edges:
        c_deg[u] += 1
        c_deg[v] += 1
    for dv in corrupt_L["dangling"].values():
        c_deg[dv] += 1
    assert all(d == 3 for d in c_deg)

    nc_cut_ok, nc_cut_witness, nc_cut_calls = check_L_cuts(corrupt_L)
    nc4_witness_valid = False
    nc4_bdry = -1
    if nc_cut_witness is not None:
        g_corrupt = 65
        c_all_edges = list(corrupt_edges) + [(dv, g_corrupt) for dv in corrupt_L["dangling"].values()]
        c_adj = build_adj_bitmasks(66, c_all_edges)
        nc4_bdry = sum(
            1 for u, v in c_all_edges
            if bool(nc_cut_witness & (1 << u)) != bool(nc_cut_witness & (1 << v))
        )
        nc4_witness_valid = (
            (nc_cut_witness & (1 << g_corrupt)) == 0
            and mask_has_cycle(c_adj, nc_cut_witness)
            and nc4_bdry <= 4
        )
    nc4_rejected = (not nc_cut_ok) and nc4_witness_valid
    print(
        f"[NC4] Corrupted cubic 5-pole L (4-cycle ladder): rejected={nc4_rejected}, "
        f"witness_size={nc_cut_witness.bit_count() if nc_cut_witness else 0}, "
        f"witness_bdry={nc4_bdry}, base_calls={nc_cut_calls}"
    )

    # NC5: Check uncolourability checker on a single negator (which IS 3-edge-colourable).
    nc5_rejected = is_3_edge_colourable(7, NEGATOR_INT_EDGES, list(NEGATOR_PORTS.values()))
    print(f"[NC5] Colourable negator: rejected_uncolourable={nc5_rejected}")

    all_controls_rejected = (
        nc1_rejected and nc2_rejected and nc3_rejected and nc4_rejected and nc5_rejected
    )

    main_holds = (
        pet["ext_bisections"] == 0
        and pet["fig1_real_5flow_ok"]
        and pet["triad_is_petersen"]
        and pet["negator_is_petersen"]
        and girth_L == 5
        and res_14_3["no_violation"]
        and res_H3_no_strict["no_solution"]
        and res_H5_no_strict["no_solution"]
        and appA_ok
        and lift_ok
        and (not strong_res["m25_colourable"])
        and (not strong_res["g184_colourable"])
        and strong_res["g184_star_colourable_count"] == 0
        and L_cut_ok
        and G184_cut["girth"] == 5
        and G184_cut["no_cyclic_cut_le_4"]
        and G184_cut["pent_is_cyclic_5cut"]
        and H5_cut["girth"] == 5
        and H5_cut["no_cyclic_cut_le_4_avoiding_z"]
    )

    elapsed = time.time() - t0
    summary = {
        "result": "HOLDS" if main_holds else "FAILS",
        "checked": (
            "Petersen Lemmas 3.1-3.2 with real 5-flow lift; assumption-free exact proof of Lemma 4.1 "
            "on L (no strict modular (14,3)-flow with |h|<4, |l|>=3); exact Bellman-Ford proof of "
            "Lemma 4.2 showing H_5 (m=5) and G_184=H_3 (m=3) admit no strict modular (14,3)-flow "
            "(giving Phi_c(G_184)>=14/3); Appendix A modular (14,3)-flow and explicit real circular "
            "14/3-flow lift on G_184 (giving Phi_c(G_184)<=14/3, hence Phi_c(G_184)=14/3); strong "
            "snark check on G_184 (25-vertex 7-pole, G_184, and all 276 edge deletions); exact "
            "cycle-cut bounds (>=5) on L, G_184, and H_5-z"
        ),
        "not_checked": "General infinite constructions for all rationals rho in (4,14/3] and all primes l>=5 (Sections 5-7)",
        "control": "REJECTED" if all_controls_rejected else "ACCEPTED",
        "numbers": (
            f"negator_valid_signs={res_14_3['negator_valid_signs']}, "
            f"triad_valid_signs={res_14_3['triad_valid_signs']}, "
            f"L_14_3_iters={res_14_3['iterations']}, L_14_3_cuts={res_14_3['cuts_added']}, "
            f"H3_branches={res_H3_no_strict['branches_checked']}, "
            f"H5_branches={res_H5_no_strict['branches_checked']}, "
            f"L_cut_calls={L_cut_calls}, G184_cut_calls={G184_cut['base_calls']}, "
            f"H5_cut_calls={H5_cut['base_calls']}, "
            f"nc1_140_29_witness={nc_flow['witness_info']}, "
            f"nc2_H4_witness={nc_H4['witness_l']}, nc4_bdry={nc4_bdry}, "
            f"elapsed_s={elapsed:.2f}"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
