#!/usr/bin/env python3
"""
Independent computational replication of:
"Thirteen lines with twenty-four triple points exist exactly in characteristics 7 and 11"

Independently:
1. Enumerates all orbits of valid leaves (C6, 2C3, bowtie) on {1..12} avoiding
   the 6 fixed pairs through vertex 0 under Z_2 wr S_6, and counts all exact-cover
   completions into PTS(13, 24) layouts.
2. Classifies all layouts up to isomorphism with exact automorphism group orders,
   and checks completeness via the orbit-counting identity (and Table 1).
3. For every isomorphism class, builds a projective frame + <=2-parameter plan
   with exact GCD factor removal, then solves the resulting polynomial system
   over Z[s,t] (tracking all bad primes) and over F_p[s,t] for every bad prime p,
   proving non-realizability for 265 classes and existence + uniqueness + prime-field
   definability for the unique char-7 and char-11 classes.
4. Directly verifies the two explicit coordinate models printed in Section 3.
5. Runs negative controls on corrupted coordinates, a shifted characteristic,
   a corrupted census, and a shifted characteristic set.
"""

import itertools
import json
import math
import sys
import time
import sympy as sp
from sympy import symbols, Poly, ZZ, QQ, GF, factorint

sys.setrecursionlimit(20000)

# =============================================================================
# Printed data from Section 3 & Table 1 of the paper (for direct checking)
# =============================================================================

PAPER_LAYOUT_A_BLOCKS = [
    (0, 1, 12), (0, 2, 11), (0, 4, 7), (0, 6, 10), (0, 8, 9), (1, 2, 10),
    (1, 3, 9), (1, 6, 11), (1, 7, 8), (2, 5, 8), (2, 6, 12), (2, 7, 9),
    (3, 4, 10), (3, 5, 11), (3, 6, 7), (3, 8, 12), (4, 5, 12), (4, 6, 8),
    (4, 9, 11), (5, 6, 9), (5, 7, 10), (7, 11, 12), (8, 10, 11), (9, 10, 12),
]

PAPER_LAYOUT_A_PTS_F7 = [
    (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 5, 2),
    (1, 6, 3), (1, 4, 6), (1, 1, 1), (1, 3, 5),
    (1, 4, 5), (1, 3, 2), (0, 1, 1), (1, 0, 1),
    (1, 1, 0),
]

PAPER_LAYOUT_B_BLOCKS = [
    (0, 1, 12), (0, 3, 10), (0, 4, 9), (0, 6, 7), (0, 8, 11), (1, 2, 8),
    (1, 5, 6), (1, 7, 10), (1, 9, 11), (2, 3, 12), (2, 5, 7), (2, 6, 11),
    (2, 9, 10), (3, 4, 11), (3, 6, 8), (3, 7, 9), (4, 5, 12), (4, 6, 10),
    (4, 7, 8), (5, 8, 9), (5, 10, 11), (6, 9, 12), (7, 11, 12), (8, 10, 12),
]

PAPER_LAYOUT_B_PTS_F11 = [
    (1, 0, 0), (1, 3, 7), (1, 9, 2), (0, 1, 0),
    (0, 0, 1), (1, 4, 10), (1, 1, 1), (1, 8, 8),
    (1, 8, 1), (1, 0, 8), (1, 1, 0), (0, 1, 7),
    (1, 4, 2),
]

PAPER_TABLE1 = {
    "C6": (191, 1075198924800),
    "2C3": (32, 155675520000),
    "bowtie": (44, 233513280000),
}

# =============================================================================
# Part 1: Direct verification of projective realizations over F_p
# =============================================================================

def normalize_vec_mod_p(v, p):
    x, y, z = v[0] % p, v[1] % p, v[2] % p
    for c in (x, y, z):
        if c != 0:
            inv = pow(c, -1, p)
            return ((x * inv) % p, (y * inv) % p, (z * inv) % p)
    return None


def cross_mod_p(u, v, p):
    return (
        (u[1] * v[2] - u[2] * v[1]) % p,
        (u[2] * v[0] - u[0] * v[2]) % p,
        (u[0] * v[1] - u[1] * v[0]) % p,
    )


def det3_mod_p(u, v, w, p):
    return (
        u[0] * (v[1] * w[2] - v[2] * w[1])
        - u[1] * (v[0] * w[2] - v[2] * w[0])
        + u[2] * (v[0] * w[1] - v[1] * w[0])
    ) % p


def verify_points_mod_p(pts, blocks, p):
    """Independently check distinctness, block/non-block collinearities, and tau_k counts."""
    if len(pts) != 13:
        return False, "wrong number of points"
    for i, pt in enumerate(pts):
        if normalize_vec_mod_p(pt, p) is None:
            return False, f"point {i} is zero"
    # Pairwise distinctness + line incidence counts
    lines = {}
    for i in range(13):
        for j in range(i + 1, 13):
            cp = cross_mod_p(pts[i], pts[j], p)
            ln = normalize_vec_mod_p(cp, p)
            if ln is None:
                return False, f"points {i} and {j} coincide"
            if ln not in lines:
                lines[ln] = set()
            lines[ln].add(i)
            lines[ln].add(j)
    # Count tau_k directly from projective lines
    tau = {}
    for s_pts in lines.values():
        k = len(s_pts)
        tau[k] = tau.get(k, 0) + 1
    if tau.get(3, 0) != 24 or tau.get(2, 0) != 6 or any(k >= 4 for k in tau):
        return False, f"wrong line multiplicities: {tau}"
    # Check all 286 determinants match blocks exactly
    block_set = {tuple(sorted(b)) for b in blocks}
    collinear = set()
    for i in range(13):
        for j in range(i + 1, 13):
            for k in range(j + 1, 13):
                if det3_mod_p(pts[i], pts[j], pts[k], p) == 0:
                    collinear.add((i, j, k))
    if collinear != block_set:
        return False, f"collinear triples mismatch ({len(collinear)} vs {len(block_set)})"
    return True, tau


# =============================================================================
# Part 2: Complete enumeration of PTS(13, 24) isomorphism classes
# =============================================================================

MATCHING_PAIRS = [(1, 2), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12)]
MATCHING_SET = set(MATCHING_PAIRS)
FIXED_BLOCKS_0 = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (0, 9, 10), (0, 11, 12)]


def canonical_edge(u, v):
    return (u, v) if u < v else (v, u)


def enumerate_leave_orbits():
    """
    Enumerate all Z_2 wr S_6 orbits of leaves (C6, 2C3, bowtie) on {1..12}
    avoiding MATCHING_SET. Returns list of (leave_type, edges_frozenset, orbit_size)
    plus total count of valid leaves.
    """
    orbits = []
    total_leaves_by_type = {"C6": 0, "2C3": 0, "bowtie": 0}

    for ltype in ("C6", "2C3", "bowtie"):
        n_verts = 5 if ltype == "bowtie" else 6
        patterns = []
        for a in range(n_verts // 2 + 1):
            b = n_verts - 2 * a
            if a + b <= 6:
                patterns.append((a, b))

        for a, b in patterns:
            # Canonical vertex subset V for pattern (a full pairs, b singletons)
            full_pairs = MATCHING_PAIRS[:a]
            singletons = [MATCHING_PAIRS[a + i][0] for i in range(b)]
            V = [x for pair in full_pairs for x in pair] + singletons
            num_subsets = math.comb(6, a) * math.comb(6 - a, b) * (2 ** b)

            # Generate all valid graphs of type ltype on V avoiding MATCHING_SET
            valid_graphs = set()
            if ltype == "C6":
                v0 = V[0]
                rest = V[1:]
                for perm in itertools.permutations(rest):
                    if perm[0] < perm[-1]:
                        cyc = (v0,) + perm
                        edges = frozenset(
                            canonical_edge(cyc[i], cyc[(i + 1) % 6]) for i in range(6)
                        )
                        if not (edges & MATCHING_SET):
                            valid_graphs.add(edges)
            elif ltype == "2C3":
                v0 = V[0]
                rest = V[1:]
                for pair in itertools.combinations(rest, 2):
                    t1 = (v0, pair[0], pair[1])
                    t2 = tuple(x for x in rest if x not in pair)
                    edges = frozenset(
                        [canonical_edge(t1[0], t1[1]), canonical_edge(t1[0], t1[2]), canonical_edge(t1[1], t1[2]),
                         canonical_edge(t2[0], t2[1]), canonical_edge(t2[0], t2[2]), canonical_edge(t2[1], t2[2])]
                    )
                    if not (edges & MATCHING_SET):
                        valid_graphs.add(edges)
            else:  # bowtie
                for idx_c, c in enumerate(V):
                    others = [x for x in V if x != c]
                    o0 = others[0]
                    for j in range(1, 4):
                        w1 = (o0, others[j])
                        w2 = tuple(others[k] for k in range(1, 4) if k != j)
                        edges = frozenset([
                            canonical_edge(c, w1[0]), canonical_edge(c, w1[1]), canonical_edge(w1[0], w1[1]),
                            canonical_edge(c, w2[0]), canonical_edge(c, w2[1]), canonical_edge(w2[0], w2[1]),
                        ])
                        if not (edges & MATCHING_SET):
                            valid_graphs.add(edges)

            total_leaves_by_type[ltype] += num_subsets * len(valid_graphs)
            if not valid_graphs:
                continue

            # Build stabilizer group H acting on V: (Z_2 wr S_a) x S_b
            H = []
            for pa in itertools.permutations(range(a)):
                for flips in range(1 << a):
                    for pb in itertools.permutations(range(b)):
                        mapping = {}
                        for i in range(a):
                            u, v = full_pairs[i]
                            tu, tv = full_pairs[pa[i]]
                            if (flips >> i) & 1:
                                mapping[u] = tv
                                mapping[v] = tu
                            else:
                                mapping[u] = tu
                                mapping[v] = tv
                        for i in range(b):
                            mapping[singletons[i]] = singletons[pb[i]]
                        H.append(mapping)

            unvisited = set(valid_graphs)
            while unvisited:
                rep = next(iter(unvisited))
                orb = set()
                for m in H:
                    img = frozenset(canonical_edge(m[u], m[v]) for (u, v) in rep)
                    orb.add(img)
                assert orb <= unvisited
                unvisited -= orb
                orbits.append((ltype, rep, num_subsets * len(orb)))

    return orbits, total_leaves_by_type


def canonical_form_and_aut(blocks):
    """
    Exact leave-anchored canonical form and automorphism group order of a PTS(13,24).
    Returns (leave_type, canonical_78_tuple, aut_order).
    """
    pair_third = [[-1] * 13 for _ in range(13)]
    for a, b, c in blocks:
        pair_third[a][b] = pair_third[b][a] = c
        pair_third[a][c] = pair_third[c][a] = b
        pair_third[b][c] = pair_third[c][b] = a

    adj = [[] for _ in range(13)]
    for i in range(13):
        for j in range(i + 1, 13):
            if pair_third[i][j] == -1:
                adj[i].append(j)
                adj[j].append(i)

    deg_nz = [v for v in range(13) if adj[v]]
    starts = []
    if len(deg_nz) == 5:
        ltype = "bowtie"
        center = [v for v in deg_nz if len(adj[v]) == 4][0]
        others = [v for v in deg_nz if v != center]
        a0 = others[0]
        a1 = [v for v in adj[a0] if v != center][0]
        b0, b1 = [v for v in others if v not in (a0, a1)]
        for w1, w2 in (((a0, a1), (b0, b1)), ((b0, b1), (a0, a1))):
            for x0, x1 in (w1, (w1[1], w1[0])):
                for y0, y1 in (w2, (w2[1], w2[0])):
                    starts.append((center, x0, x1, y0, y1))
    else:
        # 6 vertices of degree 2: C6 or 2C3
        v0 = deg_nz[0]
        cyc = [v0, adj[v0][0]]
        while True:
            nxt = [u for u in adj[cyc[-1]] if u != cyc[-2]][0]
            if nxt == v0:
                break
            cyc.append(nxt)
        if len(cyc) == 6:
            ltype = "C6"
            for r in range(6):
                rot = cyc[r:] + cyc[:r]
                starts.append(tuple(rot))
                starts.append(tuple([rot[0]] + list(reversed(rot[1:]))))
        else:
            ltype = "2C3"
            t1 = tuple(cyc)
            t2 = tuple(v for v in deg_nz if v not in t1)
            for ta, tb in ((t1, t2), (t2, t1)):
                for p1 in itertools.permutations(ta):
                    for p2 in itertools.permutations(tb):
                        starts.append(p1 + p2)

    best_M = None
    aut_count = 0

    def evaluate_order(order):
        nonlocal best_M, aut_count
        inv = [0] * 13
        for idx, v in enumerate(order):
            inv[v] = idx
        if best_M is None:
            best_M = [
                inv[pair_third[order[i]][order[j]]] if pair_third[order[i]][order[j]] != -1 else -1
                for i in range(13) for j in range(i + 1, 13)
            ]
            aut_count = 1
            return
        pos = 0
        better = False
        worse = False
        for i in range(13):
            pt_oi = pair_third[order[i]]
            for j in range(i + 1, 13):
                w = pt_oi[order[j]]
                val = inv[w] if w != -1 else -1
                bval = best_M[pos]
                if val != bval:
                    if val < bval:
                        better = True
                    else:
                        worse = True
                    break
                pos += 1
            if better or worse:
                break
        if better:
            best_M = [
                inv[pair_third[order[i]][order[j]]] if pair_third[order[i]][order[j]] != -1 else -1
                for i in range(13) for j in range(i + 1, 13)
            ]
            aut_count = 1
        elif not worse:
            aut_count += 1

    def expand(order, placed, start_j):
        j = start_j
        while j < len(order) and len(order) < 13:
            pt_vj = pair_third[order[j]]
            for i in range(j):
                w = pt_vj[order[i]]
                if w != -1 and not placed[w]:
                    placed[w] = True
                    order.append(w)
                    if len(order) == 13:
                        break
            j += 1
        if len(order) == 13:
            evaluate_order(order)
            return
        cur_len = len(order)
        for u in range(13):
            if not placed[u]:
                p2 = list(placed)
                p2[u] = True
                expand(order + [u], p2, cur_len)

    for st in starts:
        placed = [False] * 13
        for v in st:
            placed[v] = True
        expand(list(st), placed, 1)

    return ltype, tuple(best_M), aut_count


def enumerate_completions_for_leave(leave_edges, on_solution):
    """Exact-cover bitmask MRV search for all 18-triangle decompositions of K_12 \\ (M u L)."""
    forbidden = MATCHING_SET | leave_edges
    edges = []
    edge_to_idx = {}
    for u in range(1, 13):
        for v in range(u + 1, 13):
            if (u, v) not in forbidden:
                edge_to_idx[(u, v)] = len(edges)
                edges.append((u, v))
    assert len(edges) == 54

    tris = []
    tri_edges_mask = []
    edge_tris = [0] * 54
    for a in range(1, 13):
        for b in range(a + 1, 13):
            e1 = edge_to_idx.get((a, b))
            if e1 is None:
                continue
            for c in range(b + 1, 13):
                e2 = edge_to_idx.get((a, c))
                if e2 is None:
                    continue
                e3 = edge_to_idx.get((b, c))
                if e3 is None:
                    continue
                ti = len(tris)
                tris.append((a, b, c))
                tri_edges_mask.append((1 << e1) | (1 << e2) | (1 << e3))
                bit = 1 << ti
                edge_tris[e1] |= bit
                edge_tris[e2] |= bit
                edge_tris[e3] |= bit

    all_tris_mask = (1 << len(tris)) - 1
    compat = [0] * len(tris)
    for ti, (a, b, c) in enumerate(tris):
        e1 = edge_to_idx[(a, b)]
        e2 = edge_to_idx[(a, c)]
        e3 = edge_to_idx[(b, c)]
        compat[ti] = all_tris_mask ^ (edge_tris[e1] | edge_tris[e2] | edge_tris[e3])

    stack = []
    count = 0

    def dfs(uncovered, avail):
        nonlocal count
        saved_len = len(stack)
        while uncovered:
            best_c = 999
            best_m = 0
            rem = uncovered
            while rem:
                lsb = rem & -rem
                e = lsb.bit_length() - 1
                m = edge_tris[e] & avail
                c = m.bit_count()
                if c == 0:
                    del stack[saved_len:]
                    return
                if c < best_c:
                    best_c = c
                    best_m = m
                    if c == 1:
                        break
                rem ^= lsb
            if best_c == 1:
                ti = best_m.bit_length() - 1
                stack.append(ti)
                uncovered ^= tri_edges_mask[ti]
                avail &= compat[ti]
            else:
                break

        if not uncovered:
            count += 1
            blocks = FIXED_BLOCKS_0 + [tris[ti] for ti in stack]
            on_solution(blocks)
            del stack[saved_len:]
            return

        m = best_m
        while m:
            lsb = m & -m
            ti = lsb.bit_length() - 1
            stack.append(ti)
            dfs(uncovered ^ tri_edges_mask[ti], avail & compat[ti])
            stack.pop()
            m ^= lsb

        del stack[saved_len:]

    dfs((1 << 54) - 1, all_tris_mask)
    return count


def build_full_census():
    """Enumerate all PTS(13,24) classes and verify completeness via orbit-counting."""
    orbits, total_leaves_by_type = enumerate_leave_orbits()
    classes = {}  # canon_tuple -> (leave_type, blocks, aut_order)
    weighted_completions = {"C6": 0, "2C3": 0, "bowtie": 0}
    raw_solutions = 0

    for ltype, rep_edges, orb_size in orbits:
        def handle_sol(blocks):
            lt, canon, aut = canonical_form_and_aut(blocks)
            if canon not in classes:
                classes[canon] = (lt, list(blocks), aut)

        k = enumerate_completions_for_leave(rep_edges, handle_sol)
        raw_solutions += k
        weighted_completions[ltype] += orb_size * k

    # Compute labelled totals from two independent formulas:
    # (1) From exhaustive leave orbits: (13 * 11!! / v_out) * sum(|O_j| * k_j)
    # (2) From orbit-stabilizer over deduplicated classes: sum(13! / |Aut(B_i)|)
    fact13 = math.factorial(13)
    pair_factor = 13 * 10395  # 13 * 11!!
    v_out = {"C6": 7, "2C3": 7, "bowtie": 8}

    mass_from_orbits = {}
    mass_from_classes = {"C6": 0, "2C3": 0, "bowtie": 0}
    counts_by_type = {"C6": 0, "2C3": 0, "bowtie": 0}

    for lt, _blocks, aut in classes.values():
        counts_by_type[lt] += 1
        mass_from_classes[lt] += fact13 // aut

    for lt in ("C6", "2C3", "bowtie"):
        num = pair_factor * weighted_completions[lt]
        assert num % v_out[lt] == 0
        mass_from_orbits[lt] = num // v_out[lt]

    return {
        "orbits": orbits,
        "total_leaves_by_type": total_leaves_by_type,
        "raw_solutions": raw_solutions,
        "classes": classes,
        "counts_by_type": counts_by_type,
        "mass_from_orbits": mass_from_orbits,
        "mass_from_classes": mass_from_classes,
    }


# =============================================================================
# Part 3: Fast dict polynomials & projective plan construction
# =============================================================================

def dadd(a, b):
    if not a:
        return dict(b)
    if not b:
        return dict(a)
    res = dict(a)
    for k, v in b.items():
        nv = res.get(k, 0) + v
        if nv:
            res[k] = nv
        elif k in res:
            del res[k]
    return res


def dsub(a, b):
    if not b:
        return dict(a)
    res = dict(a)
    for k, v in b.items():
        nv = res.get(k, 0) - v
        if nv:
            res[k] = nv
        elif k in res:
            del res[k]
    return res


def dmul(a, b):
    if not a or not b:
        return {}
    res = {}
    for (sa, ta), ca in a.items():
        for (sb, tb), cb in b.items():
            k = (sa + sb, ta + tb)
            res[k] = res.get(k, 0) + ca * cb
    return {k: v for k, v in res.items() if v}


def ddet3(u, v, w):
    c0 = dsub(dmul(v[1], w[2]), dmul(v[2], w[1]))
    c1 = dsub(dmul(v[0], w[2]), dmul(v[2], w[0]))
    c2 = dsub(dmul(v[0], w[1]), dmul(v[1], w[0]))
    return dadd(dsub(dmul(u[0], c0), dmul(u[1], c1)), dmul(u[2], c2))


def poly_to_dict(p):
    if p.is_zero:
        return {}
    return {m: int(c) for m, c in p.terms() if int(c) != 0}


def dict_to_poly_zz(d, s, t):
    if not d:
        return Poly(0, s, t, domain=ZZ)
    return Poly.from_dict(d, s, t, domain=ZZ)


def eval_dict(d, sv, tv):
    acc = 0
    for (es, et), c in d.items():
        acc += c * (sv ** es) * (tv ** et)
    return acc


def dict_sign_norm(d):
    if not d:
        return ()
    items = sorted(d.items(), reverse=True)
    if items[0][1] < 0:
        return tuple((k, -v) for k, v in items)
    return tuple(items)


def sub_dict_var(P_dict, A_dict, negB_dict, is_s):
    """
    Substitute s = negB(t)/A(t) (if is_s) or t = negB(s)/A(s) (if not is_s)
    into P(s,t), clearing denominators by multiplying by A^{deg}.
    """
    if not P_dict:
        return {}
    deg = max(k[0] if is_s else k[1] for k in P_dict)
    if deg == 0:
        return dict(P_dict)
    by_v = [{} for _ in range(deg + 1)]
    for (es, et), c in P_dict.items():
        if is_s:
            by_v[es][(0, et)] = c
        else:
            by_v[et][(es, 0)] = c
    acc = by_v[deg]
    a_pow = {(0, 0): 1}
    for k in range(deg - 1, -1, -1):
        acc = dmul(acc, negB_dict)
        a_pow = dmul(a_pow, A_dict)
        if by_v[k]:
            acc = dadd(acc, dmul(by_v[k], a_pow))
    return acc


def find_candidate_plans(blocks, max_candidates=6):
    """Find best <=2-parameter projective plans for a layout."""
    pair_third = [[-1] * 13 for _ in range(13)]
    blocks_by_pt = [[] for _ in range(13)]
    for a, b, c in blocks:
        pair_third[a][b] = pair_third[b][a] = c
        pair_third[a][c] = pair_third[c][a] = b
        pair_third[b][c] = pair_third[c][b] = a
        blocks_by_pt[a].append((b, c))
        blocks_by_pt[b].append((a, c))
        blocks_by_pt[c].append((a, b))

    def meet_closure(placed, ds, dt):
        placed = list(placed)
        ds = list(ds)
        dt = list(dt)
        steps = []
        while True:
            best = None
            for q in range(13):
                if placed[q]:
                    continue
                avail = []
                for x, y in blocks_by_pt[q]:
                    if placed[x] and placed[y]:
                        avail.append((ds[x] + ds[y], dt[x] + dt[y], x, y))
                if len(avail) >= 2:
                    avail.sort()
                    d1s, d1t, x1, y1 = avail[0]
                    d2s, d2t, x2, y2 = avail[1]
                    nds = d1s + d2s
                    ndt = d1t + d2t
                    cost = (nds, nds + ndt, ndt, q)
                    if best is None or cost < best[0]:
                        best = (cost, q, (x1, y1), (x2, y2), nds, ndt)
            if best is None:
                break
            _, q, b1, b2, nds, ndt = best
            placed[q] = True
            ds[q] = nds
            dt[q] = ndt
            steps.append(("meet", q, b1, b2))
        return placed, ds, dt, steps

    plans_0p = []
    plans_1p = []
    stage1_cands = []

    for a in range(13):
        for b in range(a + 1, 13):
            pab = pair_third[a][b]
            for c in range(b + 1, 13):
                if c == pab:
                    continue
                pac = pair_third[a][c]
                pbc = pair_third[b][c]
                for d in range(c + 1, 13):
                    if d == pab or d == pac or d == pbc:
                        continue
                    placed = [False] * 13
                    for v in (a, b, c, d):
                        placed[v] = True
                    ds = [0] * 13
                    dt = [0] * 13
                    p0, ds0, dt0, st0 = meet_closure(placed, ds, dt)
                    n0 = sum(p0)
                    if n0 == 13:
                        plans_0p.append(((0, 0, 0), [("frame", a, b, c, d)] + st0, 0))
                        break
                    # Try placing q1 with param t on a line of S0
                    for q1 in range(13):
                        if p0[q1]:
                            continue
                        line0 = None
                        for x, y in blocks_by_pt[q1]:
                            if p0[x] and p0[y]:
                                line0 = (x, y)
                                break
                        if line0 is None:
                            continue
                        p1_in = list(p0)
                        p1_in[q1] = True
                        dt1_in = list(dt0)
                        dt1_in[q1] = 1
                        p1, ds1, dt1, st1 = meet_closure(p1_in, ds0, dt1_in)
                        n1 = sum(p1)
                        if n1 == 13:
                            plan = [("frame", a, b, c, d)] + st0 + [("param", q1, line0, "t")] + st1
                            score = (max(dt1), sum(dt1))
                            plans_1p.append((score, plan, 1))
                        else:
                            stage1_cands.append((-n1, -n0, (a, b, c, d), p0, st0, q1, line0, p1, ds1, dt1, st1))
            if plans_0p:
                break
        if plans_0p:
            break

    if plans_0p:
        return [(p, np_) for _, p, np_ in plans_0p[:1]]

    if plans_1p:
        plans_1p.sort(key=lambda x: x[0])
        return [(p, np_) for _, p, np_ in plans_1p[:max_candidates]]

    # 2-parameter plans
    stage1_cands.sort(key=lambda x: (x[0], x[1]))
    plans_2p = []
    # Scan top 80 first; if none found, scan all
    for limit in (80, len(stage1_cands)):
        for cand in stage1_cands[:limit]:
            _mn1, _mn0, frame, p0, st0, q1, line0, p1, ds1, dt1, st1 = cand
            used_in_s1 = set()
            for step in st0:
                if step[0] == "meet":
                    used_in_s1.add(tuple(sorted((step[1], step[2][0], step[2][1]))))
                    used_in_s1.add(tuple(sorted((step[1], step[3][0], step[3][1]))))
            used_in_s1.add(tuple(sorted((q1, line0[0], line0[1]))))
            for step in st1:
                if step[0] == "meet":
                    used_in_s1.add(tuple(sorted((step[1], step[2][0], step[2][1]))))
                    used_in_s1.add(tuple(sorted((step[1], step[3][0], step[3][1]))))
            n_uni_unused = sum(
                1 for b in blocks
                if p1[b[0]] and p1[b[1]] and p1[b[2]] and tuple(sorted(b)) not in used_in_s1
            )
            for q2 in range(13):
                if p1[q2]:
                    continue
                best_line = None
                for x, y in blocks_by_pt[q2]:
                    if p1[x] and p1[y]:
                        lcost = (dt1[x] + dt1[y], max(dt1[x], dt1[y]))
                        if best_line is None or lcost < best_line[0]:
                            best_line = (lcost, (x, y))
                if best_line is None:
                    continue
                line1 = best_line[1]
                p2_in = list(p1)
                p2_in[q2] = True
                ds2_in = list(ds1)
                ds2_in[q2] = 1
                dt2_in = list(dt1)
                dt2_in[q2] = max(dt1[line1[0]], dt1[line1[1]])
                p2, ds2, dt2, st2 = meet_closure(p2_in, ds2_in, dt2_in)
                if sum(p2) == 13:
                    max_s = max(ds2)
                    max_tot = max(ds2[i] + dt2[i] for i in range(13))
                    sum_tot = sum(ds2[i] + dt2[i] for i in range(13))
                    score = (0 if n_uni_unused >= 1 else 1, max_s, max_tot, sum_tot)
                    plan = (
                        [("frame",) + frame] + st0
                        + [("param", q1, line0, "t")] + st1
                        + [("param", q2, line1, "s")] + st2
                    )
                    plans_2p.append((score, plan, 2))
        if plans_2p:
            break

    assert plans_2p, "No <=2-parameter plan found!"
    plans_2p.sort(key=lambda x: x[0])
    # Pick diverse plans (avoid duplicates)
    out = []
    seen_frames = set()
    for _sc, pl, np_ in plans_2p:
        key = (pl[0], pl[-1])
        if key not in seen_frames:
            seen_frames.add(key)
            out.append((pl, np_))
            if len(out) >= max_candidates:
                break
    return out


def poly_cross(u, v):
    return [
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    ]


def reduce_poly_vec(vec, s, t):
    g = vec[0].gcd(vec[1]).gcd(vec[2])
    if g.is_zero:
        return vec, g
    if int(g.LC()) < 0:
        g = -g
    one = Poly(1, s, t, domain=ZZ)
    if g == one:
        return vec, one
    return [v.exquo(g) for v in vec], g


def build_plan_system(blocks, plan, s, t):
    """
    Build symbolic vectors V_0..V_12 in Z[s,t]^3 with exact GCD factor removal,
    compute all block determinants F_B and non-block determinants N_T (plus removed factors).
    Returns (V_dicts, F_polys, N_dicts, forced_collinear).
    """
    P0 = Poly(0, s, t, domain=ZZ)
    P1 = Poly(1, s, t, domain=ZZ)
    Ps = Poly(s, s, t, domain=ZZ)
    Pt = Poly(t, s, t, domain=ZZ)

    V = [None] * 13
    removed_factors = []
    forced_collinear = False

    for step in plan:
        kind = step[0]
        if kind == "frame":
            _, a, b, c, d = step
            V[a] = [P1, P0, P0]
            V[b] = [P0, P1, P0]
            V[c] = [P0, P0, P1]
            V[d] = [P1, P1, P1]
        elif kind == "param":
            _, q, (x, y), vname = step
            var_p = Ps if vname == "s" else Pt
            V[q] = [var_p * V[x][i] + V[y][i] for i in range(3)]
        elif kind == "meet":
            _, q, (x1, y1), (x2, y2) = step
            L1, g1 = reduce_poly_vec(poly_cross(V[x1], V[y1]), s, t)
            if g1.is_zero:
                forced_collinear = True
                return None, None, None, True
            if g1 != P1:
                removed_factors.append(poly_to_dict(g1))
            L2, g2 = reduce_poly_vec(poly_cross(V[x2], V[y2]), s, t)
            if g2.is_zero:
                forced_collinear = True
                return None, None, None, True
            if g2 != P1:
                removed_factors.append(poly_to_dict(g2))
            Vq, gq = reduce_poly_vec(poly_cross(L1, L2), s, t)
            if gq.is_zero:
                forced_collinear = True
                return None, None, None, True
            if gq != P1:
                removed_factors.append(poly_to_dict(gq))
            V[q] = Vq

    V_dicts = [[poly_to_dict(c) for c in V[i]] for i in range(13)]
    block_set = {tuple(sorted(b)) for b in blocks}

    # Block equations F_B
    F_dicts = []
    seen_F = set()
    for a, b, c in block_set:
        d = ddet3(V_dicts[a], V_dicts[b], V_dicts[c])
        if d:
            key = dict_sign_norm(d)
            if key not in seen_F:
                seen_F.add(key)
                F_dicts.append(d)

    # Non-block inequations N_T + removed_factors
    N_dicts = []
    seen_N = set()
    for rf in removed_factors:
        key = dict_sign_norm(rf)
        if key not in seen_N:
            seen_N.add(key)
            N_dicts.append(rf)

    for a in range(13):
        for b in range(a + 1, 13):
            for c in range(b + 1, 13):
                if (a, b, c) in block_set:
                    continue
                d = ddet3(V_dicts[a], V_dicts[b], V_dicts[c])
                if not d:
                    return V_dicts, None, None, True
                key = dict_sign_norm(d)
                if key not in seen_N:
                    seen_N.add(key)
                    N_dicts.append(d)

    F_polys = [dict_to_poly_zz(d, s, t) for d in F_dicts]
    return V_dicts, F_polys, N_dicts, False


# =============================================================================
# Part 4: Exact Algebraic Solver over Z[s,t] (tracking all bad primes)
# =============================================================================

def prime_factors_set(n):
    n = abs(int(n))
    if n <= 1:
        return set()
    return set(factorint(n).keys())


def uni_resultant_zz(u, v, var):
    if u.is_zero or v.is_zero:
        return 0
    du = int(u.degree())
    dv = int(v.degree())
    if du == 0 and dv == 0:
        return math.gcd(abs(int(u.LC())), abs(int(v.LC())))
    if du == 0:
        return abs(int(u.LC())) ** dv
    if dv == 0:
        return abs(int(v.LC())) ** du
    return abs(int(sp.resultant(u.as_expr(), v.as_expr(), var)))


def uni_list_gcd_and_primes(polys_1v, var):
    """
    Given nonzero primitive 1-var polynomials in Z[var], compute their GCD g in Z[var]
    and a set of bad primes such that outside those primes, all f_i(x)=0 <=> g(x)=0.
    """
    if len(polys_1v) == 1:
        return polys_1v[0], set()
    g = polys_1v[0]
    for p in polys_1v[1:]:
        g = g.gcd(p)
        if g.is_ground:
            break
    cofs = [p.exquo(g) for p in polys_1v]
    # Fast pairwise resultant GCD (sound conjunction!)
    G = 0
    m = len(cofs)
    for i in range(m):
        for j in range(i + 1, m):
            r = uni_resultant_zz(cofs[i], cofs[j], var)
            if r > 0:
                G = math.gcd(G, r)
                if G == 1:
                    return g, set()
    if G > 0:
        return g, prime_factors_set(G)
    # Fallback: iterative GCD on cofactors
    bp = set()
    cur = cofs[0]
    for nxt in cofs[1:]:
        g2 = cur.gcd(nxt)
        r = uni_resultant_zz(cur.exquo(g2), nxt.exquo(g2), var)
        bp |= prime_factors_set(r)
        cur = g2
        if cur.is_ground:
            bp |= prime_factors_set(abs(int(cur.LC())))
            break
    return g, bp


class NBank:
    """Fast divisibility checker against N in Z[s,t]."""
    def __init__(self, N_dicts, s, t):
        self.s = s
        self.t = t
        self.dicts = list(N_dicts)
        self.degs = [
            (max(k[0] for k in d), max(k[1] for k in d)) if d else (-1, -1)
            for d in self.dicts
        ]
        self.ev1 = [eval_dict(d, 17, 29) for d in self.dicts]
        self.ev2 = [eval_dict(d, 19, 31) for d in self.dicts]
        self.polys = [None] * len(self.dicts)

    def has_zero(self):
        return any(not d for d in self.dicts)

    def with_extra(self, extra_dicts):
        nb = NBank.__new__(NBank)
        nb.s = self.s
        nb.t = self.t
        nb.dicts = self.dicts + extra_dicts
        nb.degs = self.degs + [
            (max(k[0] for k in d), max(k[1] for k in d)) if d else (-1, -1)
            for d in extra_dicts
        ]
        nb.ev1 = self.ev1 + [eval_dict(d, 17, 29) for d in extra_dicts]
        nb.ev2 = self.ev2 + [eval_dict(d, 19, 31) for d in extra_dicts]
        nb.polys = self.polys + [None] * len(extra_dicts)
        return nb

    def divides_any(self, q_poly):
        qd = poly_to_dict(q_poly)
        if not qd:
            return False
        qs = max(k[0] for k in qd)
        qt = max(k[1] for k in qd)
        qv1 = eval_dict(qd, 17, 29)
        qv2 = eval_dict(qd, 19, 31)
        for i, (ns, nt) in enumerate(self.degs):
            if qs > ns or qt > nt:
                continue
            if qv1 != 0 and self.ev1[i] % qv1 != 0:
                continue
            if qv2 != 0 and self.ev2[i] % qv2 != 0:
                continue
            np_ = self.polys[i]
            if np_ is None:
                np_ = dict_to_poly_zz(self.dicts[i], self.s, self.t)
                self.polys[i] = np_
            if np_.div(q_poly)[1].is_zero:
                return True
        return False


def solve_mod_irred_Z(r_1v, other_F, nbank, elim_s, s, t):
    """
    Solve other_F(s, t) = 0, N(s, t) != 0 modulo irreducible primitive r_1v(var_base) = 0
    over Z[s, t], tracking all bad primes.
    """
    var_elim = s if elim_s else t
    var_base = t if elim_s else s

    # Step 1: Fast resultant check across pairs in other_F
    G = 0
    m = len(other_F)
    for i in range(m):
        for j in range(i + 1, min(m, i + 5)):
            res_expr = sp.resultant(other_F[i].as_expr(), other_F[j].as_expr(), var_elim)
            res_1v = Poly(res_expr, var_base, domain=ZZ)
            if not res_1v.is_zero:
                c = uni_resultant_zz(res_1v, r_1v, var_base)
                if c > 0:
                    G = math.gcd(G, c)
                    if G == 1:
                        return set(), False
    if G > 0:
        return prime_factors_set(G), False

    # Step 2: Exact Euclidean GCD over E = Q[var_base] / (r_1v)
    r_q = Poly(r_1v.as_expr(), var_base, domain=QQ)
    bad_denoms = set()
    lc_r = abs(int(r_1v.LC()))
    if lc_r > 1:
        bad_denoms.add(lc_r)

    def rec_den(pq):
        if pq.is_zero:
            return
        for _, c in pq.terms():
            den = int(sp.fraction(QQ.to_sympy(c))[1])
            if den > 1:
                bad_denoms.add(den)

    def eq_mul(a, b):
        res = (a * b).rem(r_q)
        rec_den(res)
        return res

    def eq_inv(a):
        rec_den(a)
        u, v, g = a.gcdex(r_q)
        assert g == Poly(1, var_base, domain=QQ)
        rec_den(u)
        rec_den(v)
        res = u.rem(r_q)
        rec_den(res)
        return res

    def to_eq_poly(d):
        by_e = {}
        for (es, et), c in d.items():
            ke = es if elim_s else et
            kb = et if elim_s else es
            if ke not in by_e:
                by_e[ke] = {}
            by_e[ke][(kb,)] = QQ(c)
        if not by_e:
            return []
        max_e = max(by_e)
        res = []
        for k in range(max_e + 1):
            if k in by_e:
                p_k = Poly.from_dict(by_e[k], var_base, domain=QQ).rem(r_q)
                rec_den(p_k)
                res.append(p_k)
            else:
                res.append(Poly(0, var_base, domain=QQ))
        while res and res[-1].is_zero:
            res.pop()
        return res

    def eq_monic(u):
        if not u:
            return []
        inv_lc = eq_inv(u[-1])
        return [eq_mul(c, inv_lc) for c in u]

    def eq_rem(u, v):
        r = list(u)
        dv = len(v) - 1
        inv_lcv = eq_inv(v[-1])
        while len(r) - 1 >= dv and r:
            shift = len(r) - 1 - dv
            fac = eq_mul(r[-1], inv_lcv)
            for j in range(dv + 1):
                r[j + shift] = r[j + shift] - eq_mul(fac, v[j])
                rec_den(r[j + shift])
            while r and r[-1].is_zero:
                r.pop()
        return r

    def eq_exquo(u, v):
        r = list(u)
        dv = len(v) - 1
        inv_lcv = eq_inv(v[-1])
        q = [Poly(0, var_base, domain=QQ)] * (len(u) - dv)
        for shift in range(len(u) - 1 - dv, -1, -1):
            if len(r) - 1 == shift + dv:
                fac = eq_mul(r[-1], inv_lcv)
                q[shift] = fac
                for j in range(dv + 1):
                    r[j + shift] = r[j + shift] - eq_mul(fac, v[j])
                    rec_den(r[j + shift])
                while r and r[-1].is_zero:
                    r.pop()
        assert not r
        while q and q[-1].is_zero:
            q.pop()
        return q

    def eq_gcd(u, v):
        a, b = list(u), list(v)
        while b:
            a, b = b, eq_rem(a, b)
        return eq_monic(a)

    def denoms_to_primes():
        bp = set()
        for den in bad_denoms:
            bp |= prime_factors_set(den)
        return bp

    # Check N mod r_q
    N_eq = []
    for nd in nbank.dicts:
        neq = to_eq_poly(nd)
        if not neq:
            return denoms_to_primes(), False
        N_eq.append(neq)

    # GCD of all other_F in E[var_elim]
    h = []
    for f in other_F:
        feq = to_eq_poly(poly_to_dict(f))
        if not feq:
            continue
        if not h:
            h = eq_monic(feq)
        else:
            h = eq_gcd(h, feq)
        if len(h) == 1:
            return denoms_to_primes(), False

    if not h:
        return denoms_to_primes(), True

    # Strip N factors from h
    for neq in N_eq:
        while len(h) > 1:
            g = eq_gcd(h, neq)
            if len(g) <= 1:
                break
            h = eq_monic(eq_exquo(h, g))
            _ = eq_exquo(neq, g)
        if len(h) == 1:
            return denoms_to_primes(), False

    return denoms_to_primes(), True


def solve_Z(F_polys, nbank, s, t):
    """
    Exact solver over Z[s, t].
    Returns (bad_primes, has_char0_solution).
    Guarantee: if has_char0_solution is False, then NO solution exists over ANY
    field K with char(K) = 0 or char(K) = p not in bad_primes.
    """
    if nbank.has_zero():
        return set(), False

    bad_primes = set()
    cleaned = []  # list of (poly, [irred_factors])
    seen = set()

    for f in F_polys:
        if f.is_zero:
            continue
        if f.is_ground:
            bad_primes |= prime_factors_set(abs(int(f.LC())))
            return bad_primes, False
        content, factors = f.factor_list()
        c = abs(int(content))
        if c > 1:
            bad_primes |= prime_factors_set(c)
        kept = []
        for fac, _mult in factors:
            if int(fac.LC()) < 0:
                fac = -fac
            if not nbank.divides_any(fac):
                kept.append(fac)
        if not kept:
            return bad_primes, False
        prod_p = kept[0]
        for fac in kept[1:]:
            prod_p = prod_p * fac
        if int(prod_p.LC()) < 0:
            prod_p = -prod_p
        key = dict_sign_norm(poly_to_dict(prod_p))
        if key not in seen:
            seen.add(key)
            cleaned.append((prod_p, kept))

    if not cleaned:
        return bad_primes, True

    # Partition into uni_t, uni_s, bivar
    uni_t = []
    uni_s = []
    bivar = []
    for p, facs in cleaned:
        ds = int(p.degree(s))
        dt = int(p.degree(t))
        if ds == 0:
            uni_t.append((p, facs))
        elif dt == 0:
            uni_s.append((p, facs))
        else:
            bivar.append((p, facs))

    # Case 1: Multiple univariate polynomials in t (or s)
    for is_t, uni_list, other_uni in ((True, uni_t, uni_s), (False, uni_s, uni_t)):
        if len(uni_list) >= 2:
            var = t if is_t else s
            polys_1v = [Poly(p.as_expr(), var, domain=ZZ) for p, _ in uni_list]
            g_1v, bp_g = uni_list_gcd_and_primes(polys_1v, var)
            bad_primes |= bp_g
            if g_1v.is_ground:
                bad_primes |= prime_factors_set(abs(int(g_1v.LC())))
                return bad_primes, False
            g_2v = Poly(g_1v.as_expr(), s, t, domain=ZZ)
            nxt_F = [g_2v] + [p for p, _ in other_uni] + [p for p, _ in bivar]
            bp2, sol2 = solve_Z(nxt_F, nbank, s, t)
            return bad_primes | bp2, sol2

    # Case 2: Single univariate polynomial in t (or s)
    for is_t, uni_list, other_uni in ((True, uni_t, uni_s), (False, uni_s, uni_t)):
        if len(uni_list) == 1:
            p, facs = uni_list[0]
            other_F = [q for q, _ in other_uni] + [q for q, _ in bivar]
            if len(facs) >= 2:
                prev_N = []
                for fac in facs:
                    bp_j, sol_j = solve_Z(other_F + [fac], nbank.with_extra(prev_N), s, t)
                    bad_primes |= bp_j
                    if sol_j:
                        return bad_primes, True
                    prev_N.append(poly_to_dict(fac))
                return bad_primes, False
            # Single primitive irreducible univariate polynomial r
            r = facs[0]
            var = t if is_t else s
            r_1v = Poly(r.as_expr(), var, domain=ZZ)
            if not other_F:
                return bad_primes, True
            if int(r_1v.degree()) == 1:
                # Linear: a * var + b = 0 -> var = -b / a
                a = int(r_1v.nth(1))
                b = int(r_1v.nth(0))
                bad_primes |= prime_factors_set(abs(a))
                A_d = {(0, 0): a}
                negB_d = {(0, 0): -b}
                sub_F = [
                    dict_to_poly_zz(sub_dict_var(poly_to_dict(q), A_d, negB_d, not is_t), s, t)
                    for q in other_F
                ]
                sub_N = [
                    sub_dict_var(nd, A_d, negB_d, not is_t)
                    for nd in nbank.dicts
                ]
                bp2, sol2 = solve_Z(sub_F, NBank(sub_N, s, t), s, t)
                return bad_primes | bp2, sol2
            else:
                bp2, sol2 = solve_mod_irred_Z(r_1v, other_F, nbank, is_t, s, t)
                return bad_primes | bp2, sol2

    # Case 3: Irreducible bivariate polynomial linear in s or t
    lin_cand = None
    for idx, (p, facs) in enumerate(bivar):
        if len(facs) == 1:
            ds = int(p.degree(s))
            dt = int(p.degree(t))
            if ds == 1 or dt == 1:
                elim_s = (ds == 1)
                deg_other = dt if elim_s else ds
                key = (deg_other, len(p.terms()))
                if lin_cand is None or key < lin_cand[0]:
                    lin_cand = (key, idx, p, elim_s)

    if lin_cand is not None:
        _, idx, p, elim_s = lin_cand
        other_F = [q for j, (q, _) in enumerate(bivar) if j != idx]
        pd = poly_to_dict(p)
        A_d = {}
        negB_d = {}
        for (es, et), c in pd.items():
            if elim_s:
                if es == 1:
                    A_d[(0, et)] = c
                else:
                    negB_d[(0, et)] = -c
            else:
                if et == 1:
                    A_d[(es, 0)] = c
                else:
                    negB_d[(es, 0)] = -c
        A_p = dict_to_poly_zz(A_d, s, t)
        B_p = -dict_to_poly_zz(negB_d, s, t)
        # Branch 1: A = 0 and B = 0
        if A_p.is_ground:
            bad_primes |= prime_factors_set(abs(int(A_p.LC())))
        else:
            bp1, sol1 = solve_Z(other_F + [A_p, B_p], nbank, s, t)
            bad_primes |= bp1
            if sol1:
                return bad_primes, True
        # Branch 2: A != 0, substitute var = negB / A
        sub_F = [
            dict_to_poly_zz(sub_dict_var(poly_to_dict(q), A_d, negB_d, elim_s), s, t)
            for q in other_F
        ]
        sub_N = [sub_dict_var(nd, A_d, negB_d, elim_s) for nd in nbank.dicts]
        sub_N.append(A_d)
        bp2, sol2 = solve_Z(sub_F, NBank(sub_N, s, t), s, t)
        return bad_primes | bp2, sol2

    # Case 4: Branch on a reducible bivariate polynomial
    red_cand = None
    for idx, (p, facs) in enumerate(bivar):
        if len(facs) >= 2:
            key = (len(facs), max(int(f.total_degree()) for f in facs))
            if red_cand is None or key < red_cand[0]:
                red_cand = (key, idx, facs)

    if red_cand is not None:
        _, idx, facs = red_cand
        other_F = [q for j, (q, _) in enumerate(bivar) if j != idx]
        prev_N = []
        for fac in facs:
            bp_j, sol_j = solve_Z(other_F + [fac], nbank.with_extra(prev_N), s, t)
            bad_primes |= bp_j
            if sol_j:
                return bad_primes, True
            prev_N.append(poly_to_dict(fac))
        return bad_primes, False

    # Case 5: All polynomials in bivar are distinct primitive irreducibles of deg >= 2 in both s, t
    if len(bivar) == 1:
        return bad_primes, True

    bivar_sorted = sorted(
        [p for p, _ in bivar],
        key=lambda p: (min(int(p.degree(s)), int(p.degree(t))), int(p.total_degree()), len(p.terms()))
    )
    f0 = bivar_sorted[0]
    var_elim = s if int(f0.degree(s)) <= int(f0.degree(t)) else t
    extra_res = []
    for fj in bivar_sorted[1:4]:
        res_expr = sp.resultant(f0.as_expr(), fj.as_expr(), var_elim)
        res_p = Poly(res_expr, s, t, domain=ZZ)
        extra_res.append(res_p)
    bp2, sol2 = solve_Z(bivar_sorted + extra_res, nbank, s, t)
    return bad_primes | bp2, sol2


# =============================================================================
# Part 5: Exact Algebraic Solver over F_p[s,t] (no 2-var GF(p) factoring needed)
# =============================================================================

def fp_int(c, dom, p):
    return int(dom.to_sympy(c)) % p


def dict_to_uni_fp(d, is_t, var, dom, p):
    d2 = {}
    for (es, et), c in d.items():
        cm = c % p
        if cm:
            e = et if is_t else es
            d2[(e,)] = cm
    if not d2:
        return Poly(0, var, domain=dom)
    return Poly.from_dict(d2, var, domain=dom)


def sqf_part_uni_fp(f, var, dom, p):
    """Squarefree part of nonzero 1-var Poly over GF(p)."""
    if f.is_ground:
        return Poly(1, var, domain=dom)
    f = f.monic()
    if int(f.degree()) == 1:
        return f
    res = Poly(1, var, domain=dom)
    _, facs = f.factor_list()
    for fac, _mult in facs:
        res = res * fac
    return res.monic()


def solve_Fp_1var(F_dicts, N_dicts, is_t, var, p):
    """
    Exact 1-variable solver over F_p[var].
    Returns ('NONE',), ('INF',), or ('POLY', sqf_poly_in_Fp[var]).
    """
    dom = GF(p)
    N_polys = []
    for nd in N_dicts:
        np_ = dict_to_uni_fp(nd, is_t, var, dom, p)
        if np_.is_zero:
            return ("NONE",)
        N_polys.append(np_)

    g = Poly(0, var, domain=dom)
    for fd in F_dicts:
        fp_ = dict_to_uni_fp(fd, is_t, var, dom, p)
        if fp_.is_zero:
            continue
        if fp_.is_ground:
            return ("NONE",)
        g = fp_.monic() if g.is_zero else g.gcd(fp_).monic()
        if g.is_ground:
            return ("NONE",)

    if g.is_zero:
        return ("INF",)

    for np_ in N_polys:
        while not g.is_ground:
            u = g.gcd(np_)
            if u.is_ground:
                break
            g = g.exquo(u).monic()
        if g.is_ground:
            return ("NONE",)

    return ("POLY", sqf_part_uni_fp(g, var, dom, p))


def dict_to_bivar_fp(d, t, dom, p):
    by_s = {}
    for (es, et), c in d.items():
        cm = c % p
        if cm:
            if es not in by_s:
                by_s[es] = {}
            by_s[es][(et,)] = cm
    if not by_s:
        return []
    max_s = max(by_s)
    res = [
        Poly.from_dict(by_s[k], t, domain=dom) if k in by_s else Poly(0, t, domain=dom)
        for k in range(max_s + 1)
    ]
    while res and res[-1].is_zero:
        res.pop()
    return res


def bivar_fp_to_dict(u, dom, p):
    d = {}
    for es, poly_t in enumerate(u):
        if poly_t.is_zero:
            continue
        for (et,), c in poly_t.terms():
            cm = fp_int(c, dom, p)
            if cm:
                d[(es, et)] = cm
    return d


def bivar_content_t(u, t, dom):
    if not u:
        return Poly(0, t, domain=dom)
    g = Poly(0, t, domain=dom)
    for c in u:
        if not c.is_zero:
            g = c.monic() if g.is_zero else g.gcd(c).monic()
            if g.is_ground:
                return Poly(1, t, domain=dom)
    return g


def bivar_pp_s(u, t, dom):
    if not u:
        return []
    g = bivar_content_t(u, t, dom)
    if g.is_ground:
        return list(u)
    return [c.exquo(g) for c in u]


def bivar_pseudo_rem_s(u, v):
    r = list(u)
    dv = len(v) - 1
    lcv = v[-1]
    while len(r) - 1 >= dv and r:
        shift = len(r) - 1 - dv
        lcr = r[-1]
        for k in range(len(r)):
            r[k] = r[k] * lcv
        for j in range(dv + 1):
            r[j + shift] = r[j + shift] - lcr * v[j]
        while r and r[-1].is_zero:
            r.pop()
    return r


def bivar_gcd_fp(u, v, t, dom):
    if not u:
        return list(v)
    if not v:
        return list(u)
    cu = bivar_content_t(u, t, dom)
    cv = bivar_content_t(v, t, dom)
    cg = cu.gcd(cv).monic()
    a = [c.exquo(cu) for c in u]
    b = [c.exquo(cv) for c in v]
    if len(a) < len(b):
        a, b = b, a
    if len(b) == 1:
        return [cg]
    while True:
        r = bivar_pseudo_rem_s(a, b)
        if not r:
            return [c * cg for c in b]
        r = bivar_pp_s(r, t, dom)
        if len(r) == 1:
            return [cg]
        a, b = b, r


def bivar_exquo_fp(u, v, t, dom):
    r = list(u)
    dv = len(v) - 1
    lcv = v[-1]
    q = [Poly(0, t, domain=dom)] * (len(u) - dv)
    for shift in range(len(u) - 1 - dv, -1, -1):
        if len(r) - 1 == shift + dv:
            coeff = r[-1].exquo(lcv)
            q[shift] = coeff
            for j in range(dv + 1):
                r[j + shift] = r[j + shift] - coeff * v[j]
            while r and r[-1].is_zero:
                r.pop()
    assert not r
    while q and q[-1].is_zero:
        q.pop()
    return q


def bivar_resultant_fp(u, v, t, dom):
    """Exact Sylvester resultant res_s(u, v) in GF(p)[t] via Bareiss elimination."""
    du = len(u) - 1
    dv = len(v) - 1
    if du < 0 or dv < 0:
        return Poly(0, t, domain=dom)
    if du == 0 and dv == 0:
        return Poly(1, t, domain=dom)
    if du == 0:
        return u[0] ** dv
    if dv == 0:
        return v[0] ** du

    n = du + dv
    Z0 = Poly(0, t, domain=dom)
    M = [[Z0] * n for _ in range(n)]
    for i in range(dv):
        for j in range(du + 1):
            M[i][i + j] = u[du - j]
    for i in range(du):
        for j in range(dv + 1):
            M[dv + i][i + j] = v[dv - j]

    prev_piv = Poly(1, t, domain=dom)
    sign = 1
    for k in range(n - 1):
        piv = -1
        for r in range(k, n):
            if not M[r][k].is_zero:
                piv = r
                break
        if piv == -1:
            return Z0
        if piv != k:
            M[k], M[piv] = M[piv], M[k]
            sign = -sign
        pk = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                val = M[i][j] * pk - M[i][k] * M[k][j]
                M[i][j] = val.exquo(prev_piv)
        prev_piv = pk
    res = M[n - 1][n - 1]
    return res if sign == 1 else -res


def solve_mod_irred_Fp(r_t, F_dicts, N_dicts, s, t, dom, p):
    """Solve F(s,t)=0, N(s,t)!=0 mod irreducible r_t(t) in GF(p)[t]."""
    d_r = int(r_t.degree())
    if d_r == 1:
        # Linear: t + c0 = 0 => t = -c0 mod p
        r_m = r_t.monic()
        t0 = (-fp_int(r_m.nth(0), dom, p)) % p
        sub_F = []
        for fd in F_dicts:
            sd = {}
            for (es, et), c in fd.items():
                val = (c * pow(t0, et, p)) % p
                if val:
                    sd[(es, 0)] = (sd.get((es, 0), 0) + val) % p
            sd = {k: v for k, v in sd.items() if v}
            if sd:
                sub_F.append(sd)
        sub_N = []
        for nd in N_dicts:
            sd = {}
            for (es, et), c in nd.items():
                val = (c * pow(t0, et, p)) % p
                if val:
                    sd[(es, 0)] = (sd.get((es, 0), 0) + val) % p
            sd = {k: v for k, v in sd.items() if v}
            if not sd:
                return []
            sub_N.append(sd)
        res = solve_Fp_1var(sub_F, sub_N, False, s, p)
        if res[0] == "NONE":
            return []
        if res[0] == "INF":
            return [("INF", f"t={t0}")]
        g_s = res[1]
        if int(g_s.degree()) == 1:
            s0 = (-fp_int(g_s.nth(0), dom, p)) % p
            return [("POINT", s0, t0)]
        return [("EXT", 1, int(g_s.degree()))]

    # Extension field E = GF(p)[t] / (r_t)
    def e_mul(a, b):
        return (a * b).rem(r_t)

    def e_inv(a):
        u, _, g = a.gcdex(r_t)
        assert g.is_ground and not g.is_zero
        inv_g = pow(fp_int(g.LC(), dom, p), -1, p)
        return (u * Poly(inv_g, t, domain=dom)).rem(r_t)

    def e_pow(a, exp):
        res = Poly(1, t, domain=dom)
        base = a.rem(r_t)
        while exp > 0:
            if exp & 1:
                res = e_mul(res, base)
            base = e_mul(base, base)
            exp >>= 1
        return res

    def to_E_poly(d):
        by_s = {}
        for (es, et), c in d.items():
            cm = c % p
            if cm:
                if es not in by_s:
                    by_s[es] = {}
                by_s[es][(et,)] = cm
        if not by_s:
            return []
        max_s = max(by_s)
        res = [
            Poly.from_dict(by_s[k], t, domain=dom).rem(r_t) if k in by_s else Poly(0, t, domain=dom)
            for k in range(max_s + 1)
        ]
        while res and res[-1].is_zero:
            res.pop()
        return res

    def E_monic(u):
        if not u:
            return []
        inv_lc = e_inv(u[-1])
        return [e_mul(c, inv_lc) for c in u]

    def E_rem(u, v):
        r = list(u)
        dv = len(v) - 1
        inv_lcv = e_inv(v[-1])
        while len(r) - 1 >= dv and r:
            shift = len(r) - 1 - dv
            fac = e_mul(r[-1], inv_lcv)
            for j in range(dv + 1):
                r[j + shift] = r[j + shift] - e_mul(fac, v[j])
            while r and r[-1].is_zero:
                r.pop()
        return r

    def E_exquo(u, v):
        r = list(u)
        dv = len(v) - 1
        inv_lcv = e_inv(v[-1])
        q = [Poly(0, t, domain=dom)] * (len(u) - dv)
        for shift in range(len(u) - 1 - dv, -1, -1):
            if len(r) - 1 == shift + dv:
                fac = e_mul(r[-1], inv_lcv)
                q[shift] = fac
                for j in range(dv + 1):
                    r[j + shift] = r[j + shift] - e_mul(fac, v[j])
                while r and r[-1].is_zero:
                    r.pop()
        assert not r
        while q and q[-1].is_zero:
            q.pop()
        return q

    def E_gcd(u, v):
        a, b = list(u), list(v)
        while b:
            a, b = b, E_rem(a, b)
        return E_monic(a)

    def E_mul_poly(u, v):
        if not u or not v:
            return []
        res = [Poly(0, t, domain=dom)] * (len(u) + len(v) - 1)
        for i, a in enumerate(u):
            if a.is_zero:
                continue
            for j, b in enumerate(v):
                if not b.is_zero:
                    res[i + j] = res[i + j] + e_mul(a, b)
        while res and res[-1].is_zero:
            res.pop()
        return res

    def E_sqf_part(h):
        if len(h) <= 2:
            return E_monic(h)
        # Derivative in s
        hp = [h[k] * Poly(k % p, t, domain=dom) for k in range(1, len(h))]
        while hp and hp[-1].is_zero:
            hp.pop()
        if not hp:
            # p-th power: x^{1/p} = x^{p^{d_r - 1}} in F_{p^{d_r}}
            root = []
            for k in range(0, len(h), p):
                ck = h[k]
                for _ in range(d_r - 1):
                    ck = e_pow(ck, p)
                root.append(ck)
            return E_sqf_part(root)
        g = E_gcd(h, hp)
        w = E_monic(E_exquo(h, g))
        rem = g
        while True:
            u = E_gcd(rem, w)
            if len(u) <= 1:
                break
            rem = E_monic(E_exquo(rem, u))
        if len(rem) > 1:
            root = []
            for k in range(0, len(rem), p):
                ck = rem[k]
                for _ in range(d_r - 1):
                    ck = e_pow(ck, p)
                root.append(ck)
            rem = E_sqf_part(root)
            return E_monic(E_mul_poly(w, rem))
        return w

    N_E = []
    for nd in N_dicts:
        ne = to_E_poly(nd)
        if not ne:
            return []
        N_E.append(ne)

    h = []
    for fd in F_dicts:
        fe = to_E_poly(fd)
        if not fe:
            continue
        h = E_monic(fe) if not h else E_gcd(h, fe)
        if len(h) == 1:
            return []

    if not h:
        return [("INF", f"ext_deg={d_r}")]

    for ne in N_E:
        while len(h) > 1:
            g = E_gcd(h, ne)
            if len(g) <= 1:
                break
            h = E_monic(E_exquo(h, g))
        if len(h) == 1:
            return []

    h_sqf = E_sqf_part(h)
    return [("EXT", d_r, len(h_sqf) - 1)]


def swap_dict_st(d):
    return {(et, es): c for (es, et), c in d.items()}


def solve_Fp_2var(F_dicts, N_dicts, s, t, p):
    """
    Exact solver over F_p[s, t] for 2-parameter systems.
    Returns list of disjoint solution descriptors over algebraic closure of F_p:
      ('POINT', s0, t0), ('EXT', deg_t, deg_s), or ('INF', tag).
    """
    dom = GF(p)
    # Reduce N mod p
    N_red = []
    for nd in N_dicts:
        r = {k: v % p for k, v in nd.items() if v % p}
        if not r:
            return []
        N_red.append(r)

    # Reduce F mod p into bivar representation
    F_biv = []
    seen = set()
    for fd in F_dicts:
        r = {k: v % p for k, v in fd.items() if v % p}
        if not r:
            continue
        if len(r) == 1 and (0, 0) in r:
            return []
        u = dict_to_bivar_fp(r, t, dom, p)
        if not u:
            continue
        if len(u) == 1 and u[0].is_ground:
            return []
        key = tuple(sorted(r.items()))
        if key not in seen:
            seen.add(key)
            F_biv.append((r, u))

    if not F_biv:
        return [("INF", "all_F_zero")]

    # Check univariate in t
    for idx, (fd, u) in enumerate(F_biv):
        if len(u) == 1:
            other_F = [d for j, (d, _) in enumerate(F_biv) if j != idx]
            _, facs = u[0].factor_list()
            sols = []
            for fac, _ in facs:
                sols.extend(solve_mod_irred_Fp(fac.monic(), other_F, N_red, s, t, dom, p))
            return sols

    # Check univariate in s (all t-coeffs are ground)
    for idx, (fd, u) in enumerate(F_biv):
        if all(c.is_ground for c in u):
            sw_F = [swap_dict_st(d) for d, _ in F_biv]
            sw_N = [swap_dict_st(d) for d in N_red]
            sw_sols = solve_Fp_2var(sw_F, sw_N, t, s, p)
            out = []
            for item in sw_sols:
                if item[0] == "POINT":
                    out.append(("POINT", item[2], item[1]))
                elif item[0] == "EXT":
                    out.append(("EXT", item[2], item[1]))
                else:
                    out.append(item)
            return out

    # Strip non-trivial t-content (branch on content_t = 0 vs != 0)
    for idx, (fd, u) in enumerate(F_biv):
        ct = bivar_content_t(u, t, dom)
        if not ct.is_ground:
            pp = bivar_pp_s(u, t, dom)
            other_F = [d for j, (d, _) in enumerate(F_biv) if j != idx]
            ct_dict = bivar_fp_to_dict([ct], dom, p)
            pp_dict = bivar_fp_to_dict(pp, dom, p)
            sols = solve_Fp_2var(other_F + [ct_dict], N_red, s, t, p)
            sols.extend(solve_Fp_2var(other_F + [pp_dict], N_red + [ct_dict], s, t, p))
            return sols

    # Check linear in s
    lin_s_idx = None
    for idx, (fd, u) in enumerate(F_biv):
        if len(u) == 2:
            lin_s_idx = idx
            break
    if lin_s_idx is not None:
        fd, u = F_biv[lin_s_idx]
        other_F = [d for j, (d, _) in enumerate(F_biv) if j != lin_s_idx]
        A_p = u[1]
        B_p = u[0]
        A_d = bivar_fp_to_dict([A_p], dom, p)
        B_d = bivar_fp_to_dict([B_p], dom, p)
        negB_d = {k: (-v) % p for k, v in B_d.items() if (-v) % p}
        sols = []
        # Branch 1: A(t) = 0 and B(t) = 0
        if not A_p.is_ground:
            sols.extend(solve_Fp_2var(other_F + [A_d, B_d], N_red, s, t, p))
        # Branch 2: A(t) != 0, s = -B(t)/A(t)
        sub_F = [sub_dict_var(d, A_d, negB_d, True) for d in other_F]
        sub_N = [sub_dict_var(d, A_d, negB_d, True) for d in N_red] + [A_d]
        res1 = solve_Fp_1var(sub_F, sub_N, True, t, p)
        if res1[0] == "INF":
            sols.append(("INF", "lin_sub"))
        elif res1[0] == "POLY":
            g_t = res1[1]
            dg = int(g_t.degree())
            if dg == 1:
                t0 = (-fp_int(g_t.nth(0), dom, p)) % p
                a0 = eval_dict(A_d, 0, t0) % p
                nb0 = eval_dict(negB_d, 0, t0) % p
                s0 = (nb0 * pow(a0, -1, p)) % p
                sols.append(("POINT", s0, t0))
            else:
                sols.append(("EXT", dg, 1))
        return sols

    # Check linear in t -> swap s <-> t
    for idx, (fd, u) in enumerate(F_biv):
        max_dt = max(int(c.degree()) for c in u if not c.is_zero)
        if max_dt == 1:
            sw_F = [swap_dict_st(d) for d, _ in F_biv]
            sw_N = [swap_dict_st(d) for d in N_red]
            sw_sols = solve_Fp_2var(sw_F, sw_N, t, s, p)
            out = []
            for item in sw_sols:
                if item[0] == "POINT":
                    out.append(("POINT", item[2], item[1]))
                elif item[0] == "EXT":
                    out.append(("EXT", item[2], item[1]))
                else:
                    out.append(item)
            return out

    # Single bivariate equation left: strip ALL N factors
    if len(F_biv) == 1:
        u = F_biv[0][1]
        for nd in N_red:
            nu = dict_to_bivar_fp(nd, t, dom, p)
            while True:
                g = bivar_gcd_fp(u, nu, t, dom)
                if len(g) == 1 and g[0].is_ground:
                    break
                u = bivar_exquo_fp(u, g, t, dom)
                if len(u) == 1 and u[0].is_ground:
                    return []
        return [("INF", "bivar_curve")]

    # Multiple bivariate equations of deg >= 2 in s and t
    F_sorted = sorted(
        F_biv,
        key=lambda x: (len(x[1]), max(int(c.degree()) for c in x[1] if not c.is_zero))
    )
    (d1, u1), (d2, u2) = F_sorted[0], F_sorted[1]
    g = bivar_gcd_fp(u1, u2, t, dom)
    if len(g) > 1 or not g[0].is_ground:
        rest_F = [d for d, _ in F_sorted[2:]]
        g_d = bivar_fp_to_dict(g, dom, p)
        q1_d = bivar_fp_to_dict(bivar_exquo_fp(u1, g, t, dom), dom, p)
        q2_d = bivar_fp_to_dict(bivar_exquo_fp(u2, g, t, dom), dom, p)
        sols = solve_Fp_2var(rest_F + [g_d], N_red, s, t, p)
        sols.extend(solve_Fp_2var(rest_F + [q1_d, q2_d], N_red + [g_d], s, t, p))
        return sols

    # Coprime: resultant in s gives nonzero 1-var polynomial in t
    R_t = bivar_resultant_fp(u1, u2, t, dom)
    assert not R_t.is_zero
    if R_t.is_ground:
        return []
    _, facs = R_t.factor_list()
    all_F = [d for d, _ in F_sorted]
    sols = []
    for fac, _ in facs:
        sols.extend(solve_mod_irred_Fp(fac.monic(), all_F, N_red, s, t, dom, p))
    return sols


def solve_layout_all_fields(blocks, s, t):
    """
    Determine ALL characteristics (0 or prime p) in which a layout is realizable,
    and for each realizable characteristic, whether the realization is unique up to PGL_3
    and defined over the prime field.
    """
    candidates = find_candidate_plans(blocks, max_candidates=5)
    best_build = None
    for plan, num_params in candidates:
        V_dicts, F_polys, N_dicts, forced = build_plan_system(blocks, plan, s, t)
        if forced:
            return {
                "kind": "forced_collinearity",
                "num_params": num_params,
                "char0": False,
                "realizable_primes": {},
                "bad_primes_checked": 0,
            }
        max_deg = max((int(p.total_degree()) for p in F_polys), default=0)
        sum_deg = sum(int(p.total_degree()) for p in F_polys)
        score = (num_params, max_deg, sum_deg)
        if best_build is None or score < best_build[0]:
            best_build = (score, plan, num_params, V_dicts, F_polys, N_dicts)
        if num_params <= 1 or max_deg <= 4:
            break

    _, plan, num_params, V_dicts, F_polys, N_dicts = best_build
    F_dicts = [poly_to_dict(p) for p in F_polys]

    # Step 1: Solve over Z[s, t]
    nbank = NBank(N_dicts, s, t)
    if num_params == 0:
        # Pure integer system
        bad_primes = set()
        char0 = False
        const_F = [abs(eval_dict(d, 0, 0)) for d in F_dicts if d]
        if not const_F:
            char0 = True
        else:
            G = 0
            for c in const_F:
                G = math.gcd(G, c)
            bad_primes = prime_factors_set(G)
    else:
        bad_primes, char0 = solve_Z(F_polys, nbank, s, t)

    # Filter out primes trivially forbidden by a constant nonzero element of N
    forb_primes = set()
    for nd in N_dicts:
        if len(nd) == 1 and (0, 0) in nd:
            forb_primes |= prime_factors_set(abs(nd[(0, 0)]))
    primes_to_check = sorted(bad_primes - forb_primes)

    # Step 2: Check every remaining prime p in F_p[s, t]
    realizable_primes = {}
    for p in primes_to_check:
        if num_params == 0:
            if all(eval_dict(d, 0, 0) % p == 0 for d in F_dicts) and all(eval_dict(d, 0, 0) % p != 0 for d in N_dicts):
                pts = [tuple(eval_dict(c, 0, 0) % p for c in V_dicts[i]) for i in range(13)]
                ok, _ = verify_points_mod_p(pts, blocks, p)
                realizable_primes[p] = {"unique_prime_field": ok, "sols": [("POINT_0P",)], "verified_pts": ok}
        elif num_params == 1:
            res = solve_Fp_1var(F_dicts, N_dicts, True, t, p)
            if res[0] == "INF":
                realizable_primes[p] = {"unique_prime_field": False, "sols": [res], "verified_pts": False}
            elif res[0] == "POLY":
                g_t = res[1]
                dg = int(g_t.degree())
                if dg == 1:
                    dom = GF(p)
                    t0 = (-fp_int(g_t.nth(0), dom, p)) % p
                    pts = [tuple(eval_dict(c, 0, t0) % p for c in V_dicts[i]) for i in range(13)]
                    ok, _ = verify_points_mod_p(pts, blocks, p)
                    realizable_primes[p] = {
                        "unique_prime_field": ok,
                        "sols": [("POINT_1P", t0)],
                        "verified_pts": ok,
                    }
                else:
                    realizable_primes[p] = {
                        "unique_prime_field": False,
                        "sols": [("EXT_1P", dg)],
                        "verified_pts": False,
                    }
        else:
            sols = solve_Fp_2var(F_dicts, N_dicts, s, t, p)
            if sols:
                # Deduplicate concrete points
                dedup = []
                seen_pts = set()
                for item in sols:
                    if item[0] == "POINT":
                        if item not in seen_pts:
                            seen_pts.add(item)
                            dedup.append(item)
                    else:
                        dedup.append(item)
                if len(dedup) == 1 and dedup[0][0] == "POINT":
                    _, s0, t0 = dedup[0]
                    pts = [tuple(eval_dict(c, s0, t0) % p for c in V_dicts[i]) for i in range(13)]
                    ok, _ = verify_points_mod_p(pts, blocks, p)
                    realizable_primes[p] = {
                        "unique_prime_field": ok,
                        "sols": dedup,
                        "verified_pts": ok,
                    }
                else:
                    realizable_primes[p] = {
                        "unique_prime_field": False,
                        "sols": dedup,
                        "verified_pts": False,
                    }

    return {
        "kind": "algebraic",
        "num_params": num_params,
        "char0": char0,
        "realizable_primes": realizable_primes,
        "bad_primes_checked": len(primes_to_check),
    }


# =============================================================================
# Main execution & Negative Controls
# =============================================================================

def main():
    t_start = time.time()
    s, t = symbols("s t")

    # 1. Combinatorial census from scratch
    census = build_full_census()
    t_census = time.time() - t_start

    n_orbits = len(census["orbits"])
    total_leaves = sum(census["total_leaves_by_type"].values())
    n_classes = len(census["classes"])
    mass_ok = all(
        census["mass_from_orbits"][lt] == census["mass_from_classes"][lt]
        for lt in ("C6", "2C3", "bowtie")
    )
    table1_ok = all(
        census["counts_by_type"][lt] == PAPER_TABLE1[lt][0]
        and census["mass_from_classes"][lt] == PAPER_TABLE1[lt][1]
        for lt in ("C6", "2C3", "bowtie")
    )
    print(
        f"[Census] {n_orbits} leave orbits ({total_leaves} valid leaves), "
        f"{census['raw_solutions']} raw completions -> {n_classes} classes "
        f"(C6={census['counts_by_type']['C6']}, 2C3={census['counts_by_type']['2C3']}, "
        f"bowtie={census['counts_by_type']['bowtie']}), mass_ok={mass_ok}, "
        f"table1_ok={table1_ok} ({t_census:.1f}s)",
        flush=True,
    )

    # 2. Directly verify the two explicit Section 3 constructions from the paper
    ok_A_paper, tau_A = verify_points_mod_p(PAPER_LAYOUT_A_PTS_F7, PAPER_LAYOUT_A_BLOCKS, 7)
    ok_B_paper, tau_B = verify_points_mod_p(PAPER_LAYOUT_B_PTS_F11, PAPER_LAYOUT_B_BLOCKS, 11)
    lt_A, canon_A, aut_A = canonical_form_and_aut(PAPER_LAYOUT_A_BLOCKS)
    lt_B, canon_B, aut_B = canonical_form_and_aut(PAPER_LAYOUT_B_BLOCKS)
    paper_constructions_ok = (
        ok_A_paper and ok_B_paper
        and lt_A == "C6" and aut_A == 3 and canon_A in census["classes"]
        and lt_B == "C6" and aut_B == 6 and canon_B in census["classes"]
    )
    print(
        f"[Section 3 Models] Layout A (F_7): ok={ok_A_paper}, aut={aut_A}; "
        f"Layout B (F_11): ok={ok_B_paper}, aut={aut_B}",
        flush=True,
    )

    # 3. Solve realizability & uniqueness across ALL fields for ALL 267 classes
    forced_count = 0
    alg_count = 0
    char0_classes = []
    realizable_by_prime = {}  # p -> list of (canon, info)
    total_bad_primes_checked = 0

    for idx, (canon, (lt, blocks, aut)) in enumerate(census["classes"].items()):
        info = solve_layout_all_fields(blocks, s, t)
        if info["kind"] == "forced_collinearity":
            forced_count += 1
        else:
            alg_count += 1
        total_bad_primes_checked += info["bad_primes_checked"]
        if info["char0"]:
            char0_classes.append(canon)
        for p, pinfo in info["realizable_primes"].items():
            realizable_by_prime.setdefault(p, []).append((canon, aut, pinfo))

    t_solve = time.time() - t_start - t_census
    print(
        f"[Algebraic Elimination] {n_classes} classes solved in {t_solve:.1f}s: "
        f"forced_collin={forced_count}, alg={alg_count}, char0={len(char0_classes)}, "
        f"realizable_primes={sorted(realizable_by_prime.keys())}",
        flush=True,
    )

    # Check exact Main Claim conditions
    found_primes = set(realizable_by_prime.keys())
    claim_primes_ok = (found_primes == {7, 11}) and (len(char0_classes) == 0)
    unique_7_ok = (
        7 in realizable_by_prime
        and len(realizable_by_prime[7]) == 1
        and realizable_by_prime[7][0][0] == canon_A
        and realizable_by_prime[7][0][2]["unique_prime_field"]
    )
    unique_11_ok = (
        11 in realizable_by_prime
        and len(realizable_by_prime[11]) == 1
        and realizable_by_prime[11][0][0] == canon_B
        and realizable_by_prime[11][0][2]["unique_prime_field"]
    )
    all_holds = (
        mass_ok and table1_ok and paper_constructions_ok
        and claim_primes_ok and unique_7_ok and unique_11_ok
    )

    # 4. Negative controls (using the exact same checking procedures)
    # Control 1: Corrupted coordinate in Layout A over F_7 (P_3: (1,5,2) -> (1,5,3))
    corrupted_pts = list(PAPER_LAYOUT_A_PTS_F7)
    corrupted_pts[3] = (1, 5, 3)
    ctrl1_ok, _ = verify_points_mod_p(corrupted_pts, PAPER_LAYOUT_A_BLOCKS, 7)
    ctrl1_rejected = not ctrl1_ok

    # Control 2: Shifted characteristic (Layout A tested over F_13 via exact same solver)
    plan_A = find_candidate_plans(PAPER_LAYOUT_A_BLOCKS, max_candidates=1)[0]
    _, F_A, N_A, _ = build_plan_system(PAPER_LAYOUT_A_BLOCKS, plan_A[0], s, t)
    F_A_d = [poly_to_dict(p) for p in F_A]
    if plan_A[1] == 1:
        res_A_13 = solve_Fp_1var(F_A_d, N_A, True, t, 13)
        ctrl2_rejected = (res_A_13[0] == "NONE")
    else:
        res_A_13 = solve_Fp_2var(F_A_d, N_A, s, t, 13)
        ctrl2_rejected = (len(res_A_13) == 0)

    # Control 3: Corrupted census (drop Layout A from C6 classes -> orbit-counting mass fails)
    corrupted_c6_mass = census["mass_from_classes"]["C6"] - (math.factorial(13) // aut_A)
    ctrl3_rejected = (corrupted_c6_mass != census["mass_from_orbits"]["C6"])

    # Control 4: Shifted characteristic set claim ({7, 13} instead of {7, 11})
    ctrl4_rejected = (found_primes != {7, 13})

    all_controls_rejected = (
        ctrl1_rejected and ctrl2_rejected and ctrl3_rejected and ctrl4_rejected
    )
    print(
        f"[Negative Controls] coord_corrupt={ctrl1_rejected}, char13_LayoutA={ctrl2_rejected}, "
        f"dropped_class_mass={ctrl3_rejected}, shifted_claim={ctrl4_rejected}",
        flush=True,
    )

    total_time = time.time() - t_start
    result_obj = {
        "result": "HOLDS" if all_holds else "FAILS",
        "checked": (
            "Complete enumeration of all 16 leave orbits and 267 PTS(13,24) isomorphism classes "
            "with orbit-counting completeness; exact realizability and uniqueness over Z[s,t] and "
            "all bad primes F_p[s,t] for all 267 classes; direct verification of Section 3 F_7 and "
            "F_11 constructions (286 determinants, 78 pairs, tau_3=24, tau_2=6, tau_>=4=0); 4 negative controls."
        ),
        "not_checked": (
            "Pen-and-paper projective duality and double-counting reduction (Lemmas 2.2-2.3), "
            "KST's external upper bound T_3(13)<=24, and the authors' external Lean 4 / repository files."
        ),
        "control": "REJECTED" if all_controls_rejected else "ACCEPTED",
        "numbers": (
            f"orbits={n_orbits}, valid_leaves={total_leaves}, classes={n_classes} "
            f"(C6={census['counts_by_type']['C6']}, 2C3={census['counts_by_type']['2C3']}, "
            f"bowtie={census['counts_by_type']['bowtie']}), "
            f"forced_collin={forced_count}, alg_solved={alg_count}, "
            f"bad_prime_checks={total_bad_primes_checked}, char0_classes={len(char0_classes)}, "
            f"realizable_chars={sorted(found_primes)}, "
            f"unique_F7={unique_7_ok}, unique_F11={unique_11_ok}, "
            f"elapsed_s={total_time:.1f}"
        ),
    }
    print(json.dumps(result_obj))


if __name__ == "__main__":
    main()
