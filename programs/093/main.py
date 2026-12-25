#!/usr/bin/env python3
"""Independent verification of Theorem 2 (exact domination and independent
domination of finite Menger voxel graphs G_n) from:
  Timur Bakhodirkhodzhaev, 'Domination in Perforated and Recursive Graphs'.
"""

from collections import Counter
from fractions import Fraction
import itertools
import json
import math


# Explicit data copied from Section 3 of the paper:
PAPER_GAMMA1 = 6

PAPER_D1 = {
    (0, 0, 0),
    (0, 0, 2),
    (0, 2, 1),
    (2, 0, 1),
    (2, 2, 0),
    (2, 2, 2),
}

# Nonzero replacement integer weights W = 12*w keyed by (k, u, a, b)
PAPER_WEIGHT_TABLE = {
    (0, 0, 0, 0): 6,
    (0, 0, 1, 2): 4,
    (0, 1, 0, 2): 8,
    (0, 1, 2, 2): 4,
    (0, 2, 0, 1): 3,
    (0, 2, 1, 2): 1,
    (1, 0, 0, 0): 6,
    (1, 0, 0, 1): 3,
    (1, 0, 1, 2): 3,
    (1, 0, 2, 2): 6,
    (1, 1, 0, 2): 6,
    (3, 0, 0, 0): 12,
    (3, 0, 1, 2): 6,
    (3, 1, 0, 2): 6,
    (3, 2, 0, 1): 3,
    (3, 2, 1, 2): 3,
}

# Claimed 300-load histogram for the 9 line + 6 existing adjacent blocks at s=3 (h=9)
PAPER_HIST = {
    4: 18,
    5: 4,
    6: 30,
    7: 2,
    8: 42,
    10: 24,
    12: 180,
}


def is_menger_vertex(x, y, z, n):
    for _ in range(n):
        ones = (x % 3 == 1) + (y % 3 == 1) + (z % 3 == 1)
        if ones > 1:
            return False
        x //= 3
        y //= 3
        z //= 3
    return True


def build_menger_vertices(n):
    limit = 3 ** n
    verts = []
    for x in range(limit):
        for y in range(limit):
            for z in range(limit):
                if is_menger_vertex(x, y, z, n):
                    verts.append((x, y, z))
    return verts


def manhattan_neighbors(p):
    x, y, z = p
    return (
        (x - 1, y, z),
        (x + 1, y, z),
        (x, y - 1, z),
        (x, y + 1, z),
        (x, y, z - 1),
        (x, y, z + 1),
    )


def local_weight_on_block(symbol, r, y_high, z_high, weight_table):
    """Integer weight W = 12*w on local vertex r=(u,v,t) in B=V(G_1)."""
    u, v, t = r
    if symbol == "U":
        return 4 if (u == 1 or v == 1 or t == 1) else 0
    v_eff = (2 - v) if y_high else v
    t_eff = (2 - t) if z_high else t
    a, b = (v_eff, t_eff) if v_eff <= t_eff else (t_eff, v_eff)
    if symbol == "L":
        k, u_eff = 3, u
    elif symbol == "R":
        k, u_eff = 3, 2 - u
    elif symbol == "0":
        k, u_eff = 0, u
    elif symbol == "2":
        k, u_eff = 0, 2 - u
    elif symbol == "1":
        k, u_eff = 1, min(u, 2 - u)
    else:
        raise ValueError(f"Unknown block symbol: {symbol}")
    return weight_table.get((k, u_eff, a, b), 0)


def vertex_weight_Gn(n, p, weight_table):
    h = 3 ** (n - 1)
    X, Y, Z = p
    x, u = divmod(X, 3)
    y, v = divmod(Y, 3)
    z, t = divmod(Z, 3)
    if (y == 0 or y == h - 1) and (z == 0 or z == h - 1):
        if x == 0:
            sym = "L"
        elif x == h - 1:
            sym = "R"
        elif x % 3 == 0:
            sym = "0"
        elif x % 3 == 2:
            sym = "2"
        else:
            sym = "1"
        return local_weight_on_block(sym, (u, v, t), y == h - 1, z == h - 1, weight_table)
    return local_weight_on_block("U", (u, v, t), False, False, weight_table)


def check_G1(gamma1_target, d1_set, B, B_set):
    failures = []
    if len(B) != 20:
        failures.append(f"G_1 vertex count {len(B)} != 20")

    # Verify explicit set D1 is an independent dominating set
    d1_subset = d1_set.issubset(B_set)
    d1_indep = True
    for p in d1_set:
        for nb in manhattan_neighbors(p):
            if nb in d1_set:
                d1_indep = False
                break
    d1_dom = True
    for p in B:
        if p not in d1_set and not any(nb in d1_set for nb in manhattan_neighbors(p)):
            d1_dom = False
            break
    if not (d1_subset and d1_indep and d1_dom):
        failures.append(
            f"D1 invalid (subset={d1_subset}, indep={d1_indep}, dom={d1_dom})"
        )
    if len(d1_set) != gamma1_target:
        failures.append(f"|D1|={len(d1_set)} != target {gamma1_target}")

    # Exhaustive search for minimum dominating set size of G_1
    idx = {v: i for i, v in enumerate(B)}
    closed_masks = []
    for i, v in enumerate(B):
        m = 1 << i
        for nb in manhattan_neighbors(v):
            if nb in idx:
                m |= 1 << idx[nb]
        closed_masks.append(m)
    full_mask = (1 << len(B)) - 1

    exact_gamma1 = None
    for k in range(0, 6):
        for comb in itertools.combinations(closed_masks, k):
            acc = 0
            for m in comb:
                acc |= m
            if acc == full_mask:
                exact_gamma1 = k
                break
        if exact_gamma1 is not None:
            break
    if exact_gamma1 is None and d1_subset and d1_dom and len(d1_set) == 6:
        exact_gamma1 = 6

    if exact_gamma1 != gamma1_target:
        failures.append(f"exact gamma(G_1)={exact_gamma1} != target {gamma1_target}")

    # Fractional packing certificate on G_1: 2/5 on corners, 1/5 on midpoints
    w1 = {v: Fraction(2, 5) if 1 not in v else Fraction(1, 5) for v in B}
    w1_total = sum(w1.values())
    w1_loads = {
        v: w1[v] + sum(w1[nb] for nb in manhattan_neighbors(v) if nb in w1)
        for v in B
    }
    if w1_total != Fraction(28, 5):
        failures.append(f"G_1 packing total {w1_total} != 28/5")
    if any(val != 1 for val in w1_loads.values()):
        failures.append(f"G_1 packing loads not all 1: {set(w1_loads.values())}")
    if math.ceil(w1_total) != gamma1_target:
        failures.append(f"ceil(G_1 packing)={math.ceil(w1_total)} != target {gamma1_target}")

    return failures, {
        "exact_gamma1": exact_gamma1,
        "d1_size": len(d1_set),
        "g1_packing_total": str(w1_total),
    }


def check_full_graph_level(n, weight_table, include_odd_global_corners):
    failures = []
    V_n = build_menger_vertices(n)
    V_set = set(V_n)
    expected_n_verts = 20 ** n
    if len(V_n) != expected_n_verts:
        failures.append(f"|V(G_{n})|={len(V_n)} != {expected_n_verts}")

    expected_dom = 4 * (20 ** (n - 1)) + 4

    # 1. Parity independent dominating set construction
    L_max = 3 ** n - 1
    D_n = set()
    for p in V_n:
        u, v, t = p[0] % 3, p[1] % 3, p[2] % 3
        if u != 1 and v != 1 and t != 1:
            if ((u == 2) + (v == 2) + (t == 2)) % 2 == 0:
                D_n.add(p)
    if include_odd_global_corners:
        for x in (0, L_max):
            for y in (0, L_max):
                for z in (0, L_max):
                    if ((x > 0) + (y > 0) + (z > 0)) % 2 == 1:
                        D_n.add((x, y, z))

    if not D_n.issubset(V_set):
        failures.append(f"G_{n}: D_n contains non-vertices")
    if len(D_n) != expected_dom:
        failures.append(f"G_{n}: |D_n|={len(D_n)} != {expected_dom}")

    indep_violations = 0
    for p in D_n:
        for nb in manhattan_neighbors(p):
            if nb in D_n:
                indep_violations += 1
    if indep_violations > 0:
        failures.append(f"G_{n}: D_n not independent ({indep_violations} directed edges)")

    undominated = 0
    for p in V_n:
        if p not in D_n and not any(nb in D_n for nb in manhattan_neighbors(p)):
            undominated += 1
    if undominated > 0:
        failures.append(f"G_{n}: D_n leaves {undominated} vertices undominated")

    # 2. Integer weighted neighborhood packing W = 12*w
    W = {p: vertex_weight_Gn(n, p, weight_table) for p in V_n}
    min_w = min(W.values())
    if min_w < 0:
        failures.append(f"G_{n}: negative weight {min_w}")

    total_w = sum(W.values())
    expected_total_w = 12 * expected_dom
    if total_w != expected_total_w:
        failures.append(f"G_{n}: sum(W)={total_w} != {expected_total_w}")

    loads = {}
    max_load = -1
    for p in V_n:
        s = W[p]
        for nb in manhattan_neighbors(p):
            w_nb = W.get(nb)
            if w_nb is not None:
                s += w_nb
        loads[p] = s
        if s > max_load:
            max_load = s

    if max_load > 12:
        failures.append(f"G_{n}: max closed-neighborhood load {max_load} > 12")

    return failures, loads, {
        f"G{n}_verts": len(V_n),
        f"G{n}_D_size": len(D_n),
        f"G{n}_W_sum": total_w,
        f"G{n}_max_load": max_load,
    }


def check_G3_representatives(loads_G3, B, expected_hist):
    failures = []
    rep_blocks = [(x, 0, 0) for x in range(9)] + [
        (x, 1, 0) for x in range(9) if x % 3 != 1
    ]
    if len(rep_blocks) != 15:
        failures.append(f"G_3 representative block count {len(rep_blocks)} != 15")

    rep_loads = []
    for qx, qy, qz in rep_blocks:
        for u, v, t in B:
            rep_loads.append(loads_G3[(3 * qx + u, 3 * qy + v, 3 * qz + t)])

    hist = dict(sorted(Counter(rep_loads).items()))
    if len(rep_loads) != 300:
        failures.append(f"G_3 representative vertex count {len(rep_loads)} != 300")
    if hist != expected_hist:
        failures.append(f"G_3 representative histogram {hist} != {expected_hist}")

    # Verify all 4 modified lines and their adjacent blocks have identical load multisets
    base_line_multiset = sorted(
        loads_G3[(3 * x + u, u_y, u_z)]
        for x in range(9)
        for (u, u_y, u_z) in B
    )
    for y0, z0 in ((8, 0), (0, 8), (8, 8)):
        other_multiset = sorted(
            loads_G3[(3 * x + u, 3 * y0 + v, 3 * z0 + t)]
            for x in range(9)
            for (u, v, t) in B
        )
        if other_multiset != base_line_multiset:
            failures.append(f"G_3 line ({y0},{z0}) load multiset differs from (0,0)")

    return failures, {"G3_rep_hist": hist}


def check_all_level_local_packing(weight_table, B, B_set, expected_hist):
    """Independent finite local verification certifying gamma(G_n) >= 4*20^(n-1)+4
    for EVERY n >= 3 (h = 3*s >= 9)."""
    failures = []

    if any(val < 0 for val in weight_table.values()):
        failures.append("Negative entry in weight table")

    # 1. Verify block masses across all symbols and transverse boundary reflections
    expected_masses = {"0": 42, "2": 42, "1": 60, "L": 48, "R": 48, "U": 48}
    computed_masses = {}
    for sym, exp_mass in expected_masses.items():
        for yh in (False, True):
            for zh in (False, True):
                m = sum(
                    local_weight_on_block(sym, r, yh, zh, weight_table) for r in B
                )
                if sym not in computed_masses:
                    computed_masses[sym] = m
                if m != exp_mass:
                    failures.append(
                        f"Block mass for sym={sym}, yh={yh}, zh={zh} is {m} != {exp_mass}"
                    )

    # Verify exact line-mass identity 2*m(L) + s*m(1) + (2s-2)*m(0) = 48*(3s) + 12
    m0, m1, m3 = computed_masses["0"], computed_masses["1"], computed_masses["L"]
    if m1 + 2 * m0 != 144 or 2 * m3 - 2 * m0 != 12:
        failures.append(
            f"Line mass linear identity fails: m0={m0}, m1={m1}, m3={m3}"
        )

    # 2. Verify coordinate symmetries used in the reduction to (x,0,0) and (x,1,0)
    mirror_sym = {"L": "R", "R": "L", "0": "2", "2": "0", "1": "1", "U": "U"}
    for sym in expected_masses:
        for yh in (False, True):
            for zh in (False, True):
                for u, v, t in B:
                    w = local_weight_on_block(sym, (u, v, t), yh, zh, weight_table)
                    if w != local_weight_on_block(sym, (u, t, v), zh, yh, weight_table):
                        failures.append(f"Transverse swap symmetry failed for {sym}")
                    if w != local_weight_on_block(
                        sym, (u, 2 - v, t), not yh, zh, weight_table
                    ):
                        failures.append(f"y-reflection symmetry failed for {sym}")
                    if w != local_weight_on_block(
                        sym, (u, v, 2 - t), yh, not zh, weight_table
                    ):
                        failures.append(f"z-reflection symmetry failed for {sym}")
                    if w != local_weight_on_block(
                        mirror_sym[sym], (2 - u, v, t), yh, zh, weight_table
                    ):
                        failures.append(f"Longitudinal reflection failed for {sym}")

    # 3. Verify the longitudinal class word # L 1 2 (0 1 2)^{s-2} 0 1 R # has the
    #    same 7 triples for all s >= 3
    def word_triples(s):
        word = ["#"] + ["L", "1", "2"] + ["0", "1", "2"] * (s - 2) + ["0", "1", "R", "#"]
        return [(word[i - 1], word[i], word[i + 1]) for i in range(1, len(word) - 1)]

    s3_triples_list = word_triples(3)
    s3_triples_set = set(s3_triples_list)
    if len(s3_triples_set) != 7:
        failures.append(f"Expected 7 distinct triples at s=3, got {len(s3_triples_set)}")
    for s in (4, 5, 6, 9):
        if set(word_triples(s)) != s3_triples_set:
            failures.append(f"Triple set changed at s={s}")

    # 4. Evaluate exact local loads for every triple (standalone, no G_3 needed)
    def line_block_loads(prev_c, curr_c, next_c):
        out = []
        for r in B:
            u, v, t = r
            s = local_weight_on_block(curr_c, r, False, False, weight_table)
            for nb in manhattan_neighbors(r):
                if nb in B_set:
                    s += local_weight_on_block(curr_c, nb, False, False, weight_table)
            if u == 0 and prev_c != "#":
                s += local_weight_on_block(prev_c, (2, v, t), False, False, weight_table)
            if u == 2 and next_c != "#":
                s += local_weight_on_block(next_c, (0, v, t), False, False, weight_table)
            if v == 2 and curr_c != "1":
                s += local_weight_on_block("U", (u, 0, t), False, False, weight_table)
            if t == 2 and curr_c != "1":
                s += local_weight_on_block("U", (u, v, 0), False, False, weight_table)
            out.append(s)
        return out

    def adj_block_loads(prev_c, curr_c, next_c):
        assert curr_c != "1"
        out = []
        for r in B:
            u, v, t = r
            s = local_weight_on_block("U", r, False, False, weight_table)
            for nb in manhattan_neighbors(r):
                if nb in B_set:
                    s += local_weight_on_block("U", nb, False, False, weight_table)
            if v == 0:
                s += local_weight_on_block(curr_c, (u, 2, t), False, False, weight_table)
            if v == 2:
                s += local_weight_on_block("U", (u, 0, t), False, False, weight_table)
            if u == 0 and prev_c not in ("#", "1"):
                s += local_weight_on_block("U", (2, v, t), False, False, weight_table)
            if u == 2 and next_c not in ("#", "1"):
                s += local_weight_on_block("U", (0, v, t), False, False, weight_table)
            out.append(s)
        return out

    max_triple_load = -1
    for prev_c, curr_c, next_c in sorted(s3_triples_set):
        ll = line_block_loads(prev_c, curr_c, next_c)
        max_triple_load = max(max_triple_load, max(ll))
        if curr_c != "1":
            al = adj_block_loads(prev_c, curr_c, next_c)
            max_triple_load = max(max_triple_load, max(al))
    if max_triple_load > 12:
        failures.append(f"All-level 7-triple max load {max_triple_load} > 12")

    # Recompute the 300-load s=3 histogram directly from the local triple model
    local_300_loads = []
    for prev_c, curr_c, next_c in s3_triples_list:
        local_300_loads.extend(line_block_loads(prev_c, curr_c, next_c))
        if curr_c != "1":
            local_300_loads.extend(adj_block_loads(prev_c, curr_c, next_c))
    local_hist = dict(sorted(Counter(local_300_loads).items()))
    if local_hist != expected_hist:
        failures.append(f"Local 300-load histogram {local_hist} != {expected_hist}")

    # 5. Check all 2^6 = 64 coarse neighbor bitmasks for unmodified blocks off the lines
    max_unmod_load = -1
    for mask in range(64):
        has_xm = bool(mask & 1)
        has_xp = bool(mask & 2)
        has_ym = bool(mask & 4)
        has_yp = bool(mask & 8)
        has_zm = bool(mask & 16)
        has_zp = bool(mask & 32)
        for r in B:
            u, v, t = r
            s = local_weight_on_block("U", r, False, False, weight_table)
            for nb in manhattan_neighbors(r):
                if nb in B_set:
                    s += local_weight_on_block("U", nb, False, False, weight_table)
            if u == 0 and has_xm:
                s += local_weight_on_block("U", (2, v, t), False, False, weight_table)
            if u == 2 and has_xp:
                s += local_weight_on_block("U", (0, v, t), False, False, weight_table)
            if v == 0 and has_ym:
                s += local_weight_on_block("U", (u, 2, t), False, False, weight_table)
            if v == 2 and has_yp:
                s += local_weight_on_block("U", (u, 0, t), False, False, weight_table)
            if t == 0 and has_zm:
                s += local_weight_on_block("U", (u, v, 2), False, False, weight_table)
            if t == 2 and has_zp:
                s += local_weight_on_block("U", (u, v, 0), False, False, weight_table)
            if s > max_unmod_load:
                max_unmod_load = s
    if max_unmod_load > 12:
        failures.append(f"Unmodified 64-star max load {max_unmod_load} > 12")

    return failures, {
        "masses_0_1_3": (m0, m1, m3),
        "triples_count": len(s3_triples_set),
        "local_max_load": max_triple_load,
        "unmod_64_max_load": max_unmod_load,
    }


def check_all_level_parity_induction(B, B_set):
    """Finite local & inductive verification that the parity construction yields an
    independent dominating set of size 4*20^(n-1)+4 for every n >= 2."""
    failures = []
    even_corners = {r for r in B if 1 not in r and sum(c == 2 for c in r) % 2 == 0}
    odd_corners = {r for r in B if 1 not in r and sum(c == 2 for c in r) % 2 == 1}
    midpoints = {r for r in B if 1 in r}

    if len(even_corners) != 4 or len(odd_corners) != 4 or len(midpoints) != 12:
        failures.append("Unexpected partition of B")

    # Even corners independent internally, dominate all midpoints, dominate no odd corners
    for c in even_corners:
        if any(nb in even_corners for nb in manhattan_neighbors(c)):
            failures.append("Even corners not independent inside B")
    for m in midpoints:
        even_nbs = [nb for nb in manhattan_neighbors(m) if nb in even_corners]
        odd_nbs = [nb for nb in manhattan_neighbors(m) if nb in odd_corners]
        if len(even_nbs) != 1 or len(odd_nbs) != 1:
            failures.append(f"Midpoint {m} does not have 1 even + 1 odd corner neighbor")
    for c in odd_corners:
        if any(nb in even_corners for nb in manhattan_neighbors(c)):
            failures.append("Odd corner adjacent to even corner inside B")

    # Crossing any face exchanges 0 <-> 2 on one coordinate, flipping corner parity
    for c in odd_corners:
        for d in range(3):
            flipped = list(c)
            flipped[d] = 2 - flipped[d]
            if tuple(flipped) not in even_corners:
                failures.append("Face crossing failed to map odd corner to even corner")
    for c in even_corners:
        for d in range(3):
            flipped = list(c)
            flipped[d] = 2 - flipped[d]
            if tuple(flipped) not in odd_corners:
                failures.append("Face crossing failed to map even corner to odd corner")

    # Inductive characterization of corners lacking interblock neighbors
    all_corners = sorted(even_corners | odd_corners)
    for q in midpoints:
        inward = set()
        for d in range(3):
            for step in (-1, 1):
                nb = list(q)
                nb[d] += step
                if tuple(nb) in B_set:
                    inward.add((d, step))
        # Every child corner must have an interblock neighbor along some direction in inward
        for r in all_corners:
            if not any((d, -1 if r[d] == 0 else 1) in inward for d in range(3)):
                failures.append(f"Parent midpoint {q} has child corner {r} without ext neighbor")

    for q in all_corners:
        inward = {(d, 1 if q[d] == 0 else -1) for d in range(3)}
        outward = [(d, -1 if q[d] == 0 else 1) for d in range(3)]
        for mask in range(8):
            ext = {outward[i] for i in range(3) if (mask >> i) & 1}
            avail = inward | ext
            isolated = [
                r
                for r in all_corners
                if not any((d, -1 if r[d] == 0 else 1) in avail for d in range(3))
            ]
            if ext:
                if isolated:
                    failures.append(
                        f"Non-global corner {q} with ext={ext} left isolated children {isolated}"
                    )
            else:
                if isolated != [q]:
                    failures.append(
                        f"Global corner {q} isolated children {isolated} != [{q}]"
                    )

    return failures


def run_verification(
    gamma1_target,
    d1_set,
    weight_table,
    expected_hist,
    include_odd_global_corners=True,
):
    B = build_menger_vertices(1)
    B_set = set(B)
    failures = []
    info = {}

    f1, info1 = check_G1(gamma1_target, d1_set, B, B_set)
    failures.extend(f1)
    info.update(info1)

    f2, _loads2, info2 = check_full_graph_level(2, weight_table, include_odd_global_corners)
    failures.extend(f2)
    info.update(info2)

    f3, loads3, info3 = check_full_graph_level(3, weight_table, include_odd_global_corners)
    failures.extend(f3)
    info.update(info3)

    f3_rep, info3_rep = check_G3_representatives(loads3, B, expected_hist)
    failures.extend(f3_rep)
    info.update(info3_rep)

    f_loc, info_loc = check_all_level_local_packing(weight_table, B, B_set, expected_hist)
    failures.extend(f_loc)
    info.update(info_loc)

    f_ind = check_all_level_parity_induction(B, B_set)
    failures.extend(f_ind)

    return (len(failures) == 0), failures, info


def main():
    main_ok, main_failures, main_info = run_verification(
        PAPER_GAMMA1,
        PAPER_D1,
        PAPER_WEIGHT_TABLE,
        PAPER_HIST,
        include_odd_global_corners=True,
    )
    print(f"MAIN CHECK: ok={main_ok}, failures={main_failures}")
    print(f"MAIN INFO: {main_info}")

    # Negative controls using the exact same checking procedure:
    # 1. Corrupt weight table entry (0,0,0,0): 6 -> 7 (attempts to strengthen lower bound)
    bad_table = dict(PAPER_WEIGHT_TABLE)
    bad_table[(0, 0, 0, 0)] = 7
    ctrl1_ok, ctrl1_failures, _ = run_verification(
        PAPER_GAMMA1, PAPER_D1, bad_table, PAPER_HIST, include_odd_global_corners=True
    )
    print(f"CONTROL 1 (corrupted weight table): ok={ctrl1_ok}, n_failures={len(ctrl1_failures)}")

    # 2. Shift claimed gamma(G_1) from 6 to 5
    ctrl2_ok, ctrl2_failures, _ = run_verification(
        5, PAPER_D1, PAPER_WEIGHT_TABLE, PAPER_HIST, include_odd_global_corners=True
    )
    print(f"CONTROL 2 (shifted gamma(G_1)=5): ok={ctrl2_ok}, n_failures={len(ctrl2_failures)}")

    # 3. Omit the 4 odd-parity global corners from the upper-bound construction
    ctrl3_ok, ctrl3_failures, _ = run_verification(
        PAPER_GAMMA1, PAPER_D1, PAPER_WEIGHT_TABLE, PAPER_HIST, include_odd_global_corners=False
    )
    print(f"CONTROL 3 (missing odd global corners): ok={ctrl3_ok}, n_failures={len(ctrl3_failures)}")

    all_controls_rejected = (not ctrl1_ok) and (not ctrl2_ok) and (not ctrl3_ok)
    control_status = "REJECTED" if all_controls_rejected else "ACCEPTED"
    result_status = "HOLDS" if main_ok else "FAILS"

    numbers_str = (
        f"gamma(G1)=i(G1)={main_info['exact_gamma1']} (packing={main_info['g1_packing_total']}); "
        f"G2: |V|={main_info['G2_verts']}, |D2|={main_info['G2_D_size']}, sum(W)={main_info['G2_W_sum']}, max_load={main_info['G2_max_load']}; "
        f"G3: |V|={main_info['G3_verts']}, |D3|={main_info['G3_D_size']}, sum(W)={main_info['G3_W_sum']}, max_load={main_info['G3_max_load']}; "
        f"block masses (k=0,1,3)={main_info['masses_0_1_3']}, 7-triple max_load={main_info['local_max_load']}, "
        f"64-star unmod max_load={main_info['unmod_64_max_load']}, rep_hist={main_info['G3_rep_hist']}"
    )

    summary = {
        "result": result_status,
        "checked": (
            "Exhaustive gamma(G1)=i(G1)=6 and fractional packing; full G2 (400 verts) and G3 (8000 verts) "
            "parity independent dominating sets and W=12w closed-neighborhood loads; 300-vertex G3 representative "
            "histogram; all-level finite local verification (block masses 42/60/48, coordinate symmetries, 7 word triples, "
            "64 unmodified coarse stars, and inductive parity/global-corner invariants)"
        ),
        "not_checked": "Theorem 1 (perforated square-grid masks; separate general structural theorem not part of the Menger claim)",
        "control": control_status,
        "numbers": numbers_str,
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
