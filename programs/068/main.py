#!/usr/bin/env python3
"""
Independent exact verification of Theorem A of
"Nested Regular Subdivisions and the Limits of Polytopality" (A. Guetz).

Builds from scratch (in exact arbitrary-precision integer/rational arithmetic):
  1. The Gale dual of A = {(t, t^2, t^3, t^4) : t = 0..8} and checks general affine
     and strictly convex position.
  2. The complete 4D secondary fan of A via exact Double Description + BFS across facets,
     certifying completeness (every 3-face shared by exactly two 4-cones with opposite normals)
     and checking the secondary polytope f-vector (353, 809, 597, 141).
  3. All regular subdivisions and their exact refinement order (cross-checked against cone
     inclusion), and all regular-history chains -> deduplicated families.
  4. The exact Hasse diagram of the regular-history poset (reverse inclusion + empty face):
     - gradedness and dimension 4,
     - f-vector (3798, 9312, 7414, 1900),
     - full pairwise lattice property (unique meet for every pair of elements),
     - exact count (81,574) and diamond property of every height-two interval,
     - Steinitz 3-polytopality (simple, 3-connected, cellular 2-sphere with Euler char 2
       matching every 2-face cycle) of every facet (1,900) and every vertex figure (3,798).
  5. Canonical Appendix A.1 vertex/facet labeling, full 58x49 Table 5 incidence agreement
     against the independently built lattice, and the 27-step hyperplane-incidence deduction
     trace (Table 4) proving no convex 4-polytope realizes this face lattice.
  6. Three negative controls run through the same checking procedures:
     (a) shifted 9-point configuration (p_4 moved from (4,16,64,256) to (4,16,64,263)),
     (b) corrupted 27-step trace on the true C(9,4) lattice,
     (c) corrupted facet graph passed to the Steinitz 3-polytope checker.
"""

import json
import math
from collections import deque
from fractions import Fraction
from itertools import combinations


# ============================================================================
# Printed certificate data from Appendix A.1 (Tables 4 and 5)
# ============================================================================

C94_SEED_FACETS = (31, 181)
C94_SEED_COMMON_VERTS = (
    1268, 1270, 1272, 1274, 1276, 1278, 1280,
    1282, 1284, 1286, 1288, 1290, 1292, 1294,
)
C94_SEED_OFF_VERT = 548

# Table 4 (tab:c94steps): (f1, f2, (a1, a2, a3), (forced...))
C94_STEPS = [
    (956, 1659, (548, 1270, 1272), (586, 592)),
    (345, 961, (592, 1268, 1270), (590,)),
    (354, 992, (548, 1272, 1274), (552,)),
    (952, 1654, (590, 1268, 1288), (3032, 3040)),
    (975, 1671, (552, 1274, 1276), (1104, 1178)),
    (449, 1127, (1178, 1276, 1278), (1186,)),
    (481, 1186, (1288, 1290, 3040), (3048,)),
    (56, 220, (3032, 3040, 3048), (3014, 3024, 3104, 3112)),
    (27, 174, (1104, 1178, 1186), (1162, 1170)),
    (1091, 1715, (1162, 1186, 1278), (1230,)),
    (1143, 1736, (1284, 1290, 3048), (2900,)),
    (359, 998, (590, 3024, 3032), (560,)),
    (445, 1122, (1162, 1170, 1230), (1234,)),
    (477, 1180, (1284, 1286, 2900), (2904,)),
    (486, 1193, (1230, 1292, 1294), (1260,)),
    (698, 1519, (2900, 3104, 3112), (2978,)),
    (1150, 1744, (1280, 1286, 2904), (3784,)),
    (1152, 1747, (1260, 1282, 1294), (3786,)),
    (772, 1571, (560, 3014, 3024), (96,)),
    (80, 368, (560, 590, 592), (562,)),
    (101, 500, (1230, 1234, 1260), (1264,)),
    (137, 732, (2900, 2904, 2978), (2982,)),
    (241, 789, (96, 560, 562), (98,)),
    (363, 1003, (562, 586, 592), (556,)),
    (474, 1177, (1260, 1264, 3786), (3789,)),
    (705, 1527, (2904, 2982, 3784), (3791,)),
    (777, 1577, (98, 556, 562), (88,)),
]

# End step: facets (9, 708), 3 anchors on both, 1 vertex on 9 but not 708, contradiction vertex off 9
C94_END = (9, 708, (3784, 3786, 3791), 3789, 88)

# Table 5 (tab:c94inc): for each of the 58 facets, the trace vertices on it
C94_TABLE5 = {
    9: (3784, 3786, 3789, 3791),
    27: (1104, 1162, 1170, 1178, 1186),
    31: (1268, 1270, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1290, 1292, 1294),
    56: (3014, 3024, 3032, 3040, 3048, 3104, 3112),
    80: (560, 562, 590, 592),
    101: (1230, 1234, 1260, 1264),
    137: (2900, 2904, 2978, 2982),
    174: (1104, 1162, 1170, 1178, 1186),
    181: (1268, 1270, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1290, 1292, 1294),
    220: (3014, 3024, 3032, 3040, 3048, 3104, 3112),
    241: (96, 98, 560, 562),
    345: (590, 592, 1268, 1270),
    354: (548, 552, 1272, 1274),
    359: (560, 590, 3024, 3032),
    363: (556, 562, 586, 592),
    368: (560, 562, 590, 592),
    445: (1162, 1170, 1230, 1234),
    449: (1178, 1186, 1276, 1278),
    474: (1260, 1264, 3786, 3789),
    477: (1284, 1286, 2900, 2904),
    481: (1288, 1290, 3040, 3048),
    486: (1230, 1260, 1292, 1294),
    500: (1230, 1234, 1260, 1264),
    698: (2900, 2978, 3104, 3112),
    705: (2904, 2982, 3784, 3791),
    708: (3784, 3786, 3791),
    732: (2900, 2904, 2978, 2982),
    772: (96, 560, 3014, 3024),
    777: (88, 98, 556, 562),
    789: (96, 98, 560, 562),
    952: (590, 1268, 1288, 3032, 3040),
    956: (548, 586, 592, 1270, 1272),
    961: (590, 592, 1268, 1270),
    975: (552, 1104, 1178, 1274, 1276),
    992: (548, 552, 1272, 1274),
    998: (560, 590, 3024, 3032),
    1003: (556, 562, 586, 592),
    1091: (1162, 1186, 1230, 1278, 1292),
    1122: (1162, 1170, 1230, 1234),
    1127: (1178, 1186, 1276, 1278),
    1143: (1284, 1290, 2900, 3048, 3104),
    1150: (1280, 1286, 2904, 3784),
    1152: (1260, 1282, 1294, 3786),
    1177: (1260, 1264, 3786, 3789),
    1180: (1284, 1286, 2900, 2904),
    1186: (1288, 1290, 3040, 3048),
    1193: (1230, 1260, 1292, 1294),
    1519: (2900, 2978, 3104, 3112),
    1527: (2904, 2982, 3784, 3791),
    1571: (96, 560, 3014, 3024),
    1577: (88, 98, 556, 562),
    1654: (590, 1268, 1288, 3032, 3040),
    1659: (548, 586, 592, 1270, 1272),
    1671: (552, 1104, 1178, 1274, 1276),
    1715: (1162, 1186, 1230, 1278, 1292),
    1736: (1284, 1290, 2900, 3048, 3104),
    1744: (1280, 1286, 2904, 3784),
    1747: (1260, 1282, 1294, 3786),
}

ALL_CELLS = [m for m in range(512) if m.bit_count() >= 5]
assert len(ALL_CELLS) == 256
CELL_TO_ID = {c: idx for idx, c in enumerate(ALL_CELLS)}


# ============================================================================
# Exact 4D integer geometry and Gale transform
# ============================================================================

def dot4(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]


def det3(a, b, c):
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def cross4(u, v, w):
    return (
        det3((u[1], u[2], u[3]), (v[1], v[2], v[3]), (w[1], w[2], w[3])),
        -det3((u[0], u[2], u[3]), (v[0], v[2], v[3]), (w[0], w[2], w[3])),
        det3((u[0], u[1], u[3]), (v[0], v[1], v[3]), (w[0], w[1], w[3])),
        -det3((u[0], u[1], u[2]), (v[0], v[1], v[2]), (w[0], w[1], w[2])),
    )


def det4(a, b, c, d):
    return dot4(a, cross4(b, c, d))


def prim4(v):
    g = math.gcd(v[0], v[1], v[2], v[3])
    if g == 0:
        raise ValueError("Cannot normalize zero vector")
    return (v[0] // g, v[1] // g, v[2] // g, v[3] // g)


def sign_int(x):
    return 1 if x > 0 else (-1 if x < 0 else 0)


def has_rank_at_least_3(vecs):
    v0 = None
    for v in vecs:
        if v[0] or v[1] or v[2] or v[3]:
            v0 = v
            break
    if v0 is None:
        return False
    v1 = None
    for v in vecs:
        if (
            v0[0] * v[1] != v0[1] * v[0]
            or v0[0] * v[2] != v0[2] * v[0]
            or v0[0] * v[3] != v0[3] * v[0]
            or v0[1] * v[2] != v0[2] * v[1]
            or v0[1] * v[3] != v0[3] * v[1]
            or v0[2] * v[3] != v0[3] * v[2]
        ):
            v1 = v
            break
    if v1 is None:
        return False
    for v in vecs:
        c = cross4(v0, v1, v)
        if c[0] or c[1] or c[2] or c[3]:
            return True
    return False


def verify_strictly_convex_on_parabola(points):
    """
    Certify strictly convex position when (x0, x1) lies on x1 = x0^2 with distinct x0:
    L_i(x) = x1 - 2*t_i*x0 + t_i^2 vanishes at p_i and is strictly positive on all p_j (j != i).
    """
    n = len(points)
    for i in range(n):
        t = points[i][0]
        vi = points[i][1] - 2 * t * points[i][0] + t * t
        if vi != 0:
            raise ValueError(f"Point {i} does not lie on parabola x1 = x0^2")
        for j in range(n):
            if j == i:
                continue
            vj = points[j][1] - 2 * t * points[j][0] + t * t
            if vj <= 0:
                raise ValueError(f"Point {i} not strictly exposed against point {j}")


def build_gale_vectors(points):
    """Compute exact integer Gale dual vectors G[0..8] in Z^4 from 9 points in R^4."""
    n = len(points)
    assert n == 9
    verify_strictly_convex_on_parabola(points)

    P = [[Fraction(1) for _ in range(n)]]
    for d in range(4):
        P.append([Fraction(points[i][d]) for i in range(n)])

    M = [row[:] for row in P]
    pivot_cols = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, 5):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = Fraction(1) / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(5):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(n)]
        pivot_cols.append(c)
        r += 1
        if r == 5:
            break
    if len(pivot_cols) != 5:
        raise ValueError("Configuration does not span R^4")

    free_cols = [c for c in range(n) if c not in pivot_cols]
    assert len(free_cols) == 4

    K = []
    for fc in free_cols:
        vec = [Fraction(0)] * n
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(pivot_cols):
            vec[pc] = -M[row_idx][fc]
        lcm_den = math.lcm(*(x.denominator for x in vec))
        ivec = [int(x * lcm_den) for x in vec]
        g = math.gcd(*ivec)
        K.append([x // g for x in ivec])

    # Unimodular pairwise reduction to keep Gale coordinates small
    changed = True
    while changed:
        changed = False
        for i in range(4):
            for j in range(4):
                if i == j:
                    continue
                nj = sum(x * x for x in K[j])
                if nj == 0:
                    continue
                dij = sum(K[i][c] * K[j][c] for c in range(n))
                q = (2 * dij + nj) // (2 * nj) if dij >= 0 else -((2 * (-dij) + nj) // (2 * nj))
                if q != 0:
                    cand = [K[i][c] - q * K[j][c] for c in range(n)]
                    if sum(x * x for x in cand) < sum(x * x for x in K[i]):
                        K[i] = cand
                        changed = True

    # Exact orthogonality P * K^T == 0
    for row in P:
        for krow in K:
            assert sum(row[i] * krow[i] for i in range(n)) == 0

    G = [tuple(K[row_i][i] for row_i in range(4)) for i in range(n)]

    # Exact general affine position check: every 4 Gale vectors linearly independent
    for comb in combinations(range(n), 4):
        if det4(G[comb[0]], G[comb[1]], G[comb[2]], G[comb[3]]) == 0:
            raise ValueError(f"Not in general affine position: {comb}")

    return G


# ============================================================================
# Exact 4D Double Description for pointed full-dimensional cones
# ============================================================================

def solve_cone_4d(ineqs):
    """
    Given a list of inequalities [(h_idx, sgn, n_in), ...] with distinct hyperplanes h_idx
    defining a pointed full-dimensional 4D cone {y : n_in · y >= 0}, return:
      rays   : sorted tuple of primitive 4D extreme rays
      facets : list of (h_idx, sgn, n_in, sorted_ray_tuple) for irredundant 3-faces
      faces2 : list of sorted 2-tuples (r1, r2) for all 2-faces
    """
    m = len(ineqs)
    assert m >= 4

    # Choose 4 linearly independent inequalities to seed DD
    n0 = ineqs[0][2]
    i1 = None
    for idx in range(1, m):
        v = ineqs[idx][2]
        if (
            n0[0] * v[1] != n0[1] * v[0]
            or n0[0] * v[2] != n0[2] * v[0]
            or n0[0] * v[3] != n0[3] * v[0]
            or n0[1] * v[2] != n0[2] * v[1]
            or n0[1] * v[3] != n0[3] * v[1]
            or n0[2] * v[3] != n0[3] * v[2]
        ):
            i1 = idx
            break
    assert i1 is not None
    n1 = ineqs[i1][2]

    i2 = None
    for idx in range(1, m):
        if idx == i1:
            continue
        c = cross4(n0, n1, ineqs[idx][2])
        if c[0] or c[1] or c[2] or c[3]:
            i2 = idx
            c012 = c
            break
    assert i2 is not None

    i3 = None
    for idx in range(1, m):
        if idx in (i1, i2):
            continue
        if dot4(c012, ineqs[idx][2]) != 0:
            i3 = idx
            break
    assert i3 is not None

    base_ids = [0, i1, i2, i3]
    base_set = set(base_ids)
    ordered = [ineqs[idx] for idx in base_ids] + [
        ineqs[idx] for idx in range(m) if idx not in base_set
    ]

    # Build the 4 extreme rays of the initial simplicial 4-cone
    cur_rays = []
    for k in range(4):
        others = [j for j in range(4) if j != k]
        r = cross4(ordered[others[0]][2], ordered[others[1]][2], ordered[others[2]][2])
        if dot4(r, ordered[k][2]) < 0:
            r = (-r[0], -r[1], -r[2], -r[3])
        r = prim4(r)
        assert dot4(r, ordered[k][2]) > 0
        mask = (1 << others[0]) | (1 << others[1]) | (1 << others[2])
        cur_rays.append((r, mask))

    # Incremental Double Description with Fukuda-Prodon combinatorial adjacency test
    for k in range(4, m):
        nk = ordered[k][2]
        bit_k = 1 << k
        pos = []
        zero = []
        neg = []
        all_masks = []
        for idx, (r, mask) in enumerate(cur_rays):
            d = dot4(nk, r)
            if d > 0:
                pos.append((idx, r, mask, d))
                all_masks.append(mask)
            elif d == 0:
                new_m = mask | bit_k
                zero.append((idx, r, new_m))
                all_masks.append(new_m)
            else:
                neg.append((idx, r, mask, d))
                all_masks.append(mask)

        if not neg:
            cur_rays = [(r, mask) for _, r, mask, _ in pos] + [(r, mask) for _, r, mask in zero]
            continue

        new_rays = []
        num_cur = len(all_masks)
        for idx_p, r_p, m_p, d_p in pos:
            for idx_n, r_n, m_n, d_n in neg:
                common = m_p & m_n
                if common.bit_count() < 2:
                    continue
                adjacent = True
                for idx_o in range(num_cur):
                    if idx_o != idx_p and idx_o != idx_n:
                        if (all_masks[idx_o] & common) == common:
                            adjacent = False
                            break
                if adjacent:
                    r_new = prim4((
                        d_p * r_n[0] - d_n * r_p[0],
                        d_p * r_n[1] - d_n * r_p[1],
                        d_p * r_n[2] - d_n * r_p[2],
                        d_p * r_n[3] - d_n * r_p[3],
                    ))
                    new_rays.append((r_new, common | bit_k))

        cur_rays = (
            [(r, mask) for _, r, mask, _ in pos]
            + [(r, mask) for _, r, mask in zero]
            + new_rays
        )

    # Sort rays canonically and verify uniqueness and exact zero masks
    cur_rays.sort(key=lambda item: item[0])
    rays = tuple(r for r, _ in cur_rays)
    assert len(set(rays)) == len(rays)

    nr = len(rays)
    # Identify irredundant facets (3-faces: zero-ray set has linear rank 3)
    facets = []
    facet_mask_of_ray = [0] * nr
    for k in range(m):
        h_idx, sgn, nk = ordered[k]
        r_ids = [i for i in range(nr) if dot4(nk, rays[i]) == 0]
        if len(r_ids) >= 3 and has_rank_at_least_3([rays[i] for i in r_ids]):
            f_idx = len(facets)
            f_bit = 1 << f_idx
            for i in r_ids:
                facet_mask_of_ray[i] |= f_bit
            facets.append((h_idx, sgn, nk, tuple(rays[i] for i in r_ids)))

    # Identify all 2-faces via combinatorial adjacency on irredundant facets
    faces2 = []
    for i in range(nr):
        fi = facet_mask_of_ray[i]
        for j in range(i + 1, nr):
            common = fi & facet_mask_of_ray[j]
            if common.bit_count() < 2:
                continue
            ok = True
            for o in range(nr):
                if o != i and o != j and (facet_mask_of_ray[o] & common) == common:
                    ok = False
                    break
            if ok:
                faces2.append((rays[i], rays[j]))

    # Cross-section of a 4D pointed cone is a 3-polytope => V - E + F == 2
    assert nr - len(faces2) + len(facets) == 2
    return rays, facets, faces2


# ============================================================================
# Complete secondary fan and regular-history poset construction
# ============================================================================

def build_secondary_fan(G):
    """
    Build the complete 4D secondary fan of 9 points in general affine & convex position
    from their Gale vectors G[0..8]. Certifies completeness by facet-pairing.
    """
    triples = list(combinations(range(9), 3))
    assert len(triples) == 84
    triple_to_idx = {t: idx for idx, t in enumerate(triples)}
    H_normals = [prim4(cross4(G[a], G[b], G[c])) for a, b, c in triples]
    H_G_sign = [
        tuple(sign_int(dot4(H_normals[t], G[i])) for i in range(9))
        for t in range(84)
    ]

    # Exact 4-sign criterion for y in relint(pos{g_i : i not in B}) for all 256 cells B
    cell_cone_tests = []
    for cell_mask in ALL_CELLS:
        C = [i for i in range(9) if not ((cell_mask >> i) & 1)]
        if not C:
            cell_cone_tests.append(None)
            continue
        B_elems = [i for i in range(9) if (cell_mask >> i) & 1]
        D = B_elems[: 4 - len(C)]
        E = sorted(C + D)
        C_set = set(C)
        conds = []
        for x in E:
            T_x = tuple(i for i in E if i != x)
            t_idx = triple_to_idx[T_x]
            req_s = H_G_sign[t_idx][x] if x in C_set else 0
            conds.append((t_idx, req_s))
        cell_cone_tests.append(tuple(conds))

    def subdiv_from_point(y):
        if y == (0, 0, 0, 0):
            return 1 << CELL_TO_ID[511]
        sgn = [sign_int(dot4(H_normals[t], y)) for t in range(84)]
        mask = 0
        for cid, conds in enumerate(cell_cone_tests):
            if conds is None:
                continue
            ok = True
            for t_idx, req_s in conds:
                if sgn[t_idx] != req_s:
                    ok = False
                    break
            if ok:
                mask |= (1 << cid)
        return mask

    # Find an initial generic point y0 not on any of the 84 hyperplanes
    k = 1
    while True:
        y0 = (1, k, k * k + 1, k * k * k + 3)
        if all(dot4(H_normals[t], y0) != 0 for t in range(84)):
            break
        k += 1

    T0 = subdiv_from_point(y0)
    visited_T = {T0: None}
    queue = deque([(T0, y0)])
    facet_owners = {}

    while queue:
        T_mask, y_int = queue.popleft()
        # Collect inequalities of Sigma(T) = intersection_{B in T} pos(B^c)
        ineq_map = {}
        tmp = T_mask
        while tmp:
            lsb = tmp & -tmp
            cid = lsb.bit_length() - 1
            for t_idx, req_s in cell_cone_tests[cid]:
                assert req_s != 0
                if t_idx in ineq_map:
                    assert ineq_map[t_idx] == req_s
                else:
                    ineq_map[t_idx] = req_s
            tmp ^= lsb

        ineqs = []
        for t_idx, req_s in ineq_map.items():
            nv = H_normals[t_idx]
            n_in = nv if req_s > 0 else (-nv[0], -nv[1], -nv[2], -nv[3])
            assert dot4(n_in, y_int) > 0
            ineqs.append((t_idx, req_s, n_in))

        rays, facets, faces2 = solve_cone_4d(ineqs)
        visited_T[T_mask] = (rays, facets, faces2)

        for t_idx, req_s, n_in, f_rays in facets:
            facet_owners.setdefault(f_rays, []).append((T_mask, t_idx, req_s))
            # Pick a point strictly in relint(F) avoiding all 83 other hyperplanes
            attempt = 0
            nf_rays = len(f_rays)
            while True:
                if attempt == 0:
                    w = [1] * nf_rays
                else:
                    w = [1 + ((attempt * 37 + j * 13 + j * j * 7) % 997) for j in range(nf_rays)]
                p_F = (
                    sum(w[j] * f_rays[j][0] for j in range(nf_rays)),
                    sum(w[j] * f_rays[j][1] for j in range(nf_rays)),
                    sum(w[j] * f_rays[j][2] for j in range(nf_rays)),
                    sum(w[j] * f_rays[j][3] for j in range(nf_rays)),
                )
                if all(t == t_idx or dot4(H_normals[t], p_F) != 0 for t in range(84)):
                    break
                attempt += 1
            assert dot4(n_in, p_F) == 0

            # Exact step across facet F staying strictly on same side of all 83 other hyperplanes
            M = 1
            for t in range(84):
                if t == t_idx:
                    continue
                a = abs(dot4(H_normals[t], p_F))
                b = abs(dot4(H_normals[t], n_in))
                need = b // a + 1
                if need > M:
                    M = need
            y_next = (
                M * p_F[0] - n_in[0],
                M * p_F[1] - n_in[1],
                M * p_F[2] - n_in[2],
                M * p_F[3] - n_in[3],
            )
            assert dot4(n_in, y_next) < 0
            T_next = subdiv_from_point(y_next)
            assert T_next != T_mask
            if T_next not in visited_T:
                visited_T[T_next] = None
                queue.append((T_next, y_next))

    # Certify completeness: every 3-face is shared by exactly 2 adjacent 4-cones with opposite normals
    for f_rays, owners in facet_owners.items():
        assert len(owners) == 2
        (T1, t1, s1), (T2, t2, s2) = owners
        assert T1 != T2 and t1 == t2 and s1 == -s2

    # Collect all cones of dimensions 0..4
    cones_by_dim = [set() for _ in range(5)]
    cones_by_dim[0].add(())
    for T_mask, (rays, facets, faces2) in visited_T.items():
        cones_by_dim[4].add(rays)
        for r in rays:
            cones_by_dim[1].add((r,))
        for f2 in faces2:
            cones_by_dim[2].add(f2)
        for _, _, _, f_rays in facets:
            cones_by_dim[3].add(f_rays)

    # Euler characteristic of the 3-sphere boundary of the secondary polytope
    sec_f = (
        len(cones_by_dim[4]),
        len(cones_by_dim[3]),
        len(cones_by_dim[2]),
        len(cones_by_dim[1]),
    )
    assert sec_f[3] - sec_f[2] + sec_f[1] - sec_f[0] == 0

    all_rays_sorted = sorted(r_tup[0] for r_tup in cones_by_dim[1])
    ray_to_id = {r: idx for idx, r in enumerate(all_rays_sorted)}

    cone_dims = []
    cone_ray_masks = []
    cone_subdivs = []
    for d in range(5):
        for r_tup in sorted(cones_by_dim[d]):
            cone_dims.append(d)
            rm = 0
            for r in r_tup:
                rm |= (1 << ray_to_id[r])
            cone_ray_masks.append(rm)
            if d == 0:
                yc = (0, 0, 0, 0)
            else:
                yc = (
                    sum(r[0] for r in r_tup),
                    sum(r[1] for r in r_tup),
                    sum(r[2] for r in r_tup),
                    sum(r[3] for r in r_tup),
                )
            cone_subdivs.append(subdiv_from_point(yc))

    # All cones must produce distinct regular subdivisions
    assert len(set(cone_subdivs)) == len(cone_subdivs)

    # Build refinement DAG directly from cell-refinement definition & cross-check with cone inclusion
    subcells_mask = [0] * 256
    for cid, c in enumerate(ALL_CELLS):
        m = 0
        for cid2, c2 in enumerate(ALL_CELLS):
            if (c2 & c) == c2:
                m |= (1 << cid2)
        subcells_mask[cid] = m

    num_cones = len(cone_subdivs)
    refinable_by = []
    for sm in cone_subdivs:
        rb = 0
        tmp = sm
        while tmp:
            lsb = tmp & -tmp
            cid = lsb.bit_length() - 1
            rb |= subcells_mask[cid]
            tmp ^= lsb
        refinable_by.append(rb)

    refine_adj = [[] for _ in range(num_cones)]
    for i in range(num_cones):
        rb_i = refinable_by[i]
        rm_i = cone_ray_masks[i]
        di = cone_dims[i]
        for j in range(num_cones):
            if i == j:
                continue
            by_cells = (cone_subdivs[j] & rb_i) == cone_subdivs[j]
            by_cones = (di < cone_dims[j]) and ((rm_i & cone_ray_masks[j]) == rm_i)
            assert by_cells == by_cones
            if by_cells:
                refine_adj[i].append(j)

    return sec_f, cone_subdivs, refine_adj


def build_regular_history_families(cone_subdivs, refine_adj):
    """Enumerate all chains {A} = S_0 < S_1 < ... < S_m and deduplicate their cell unions."""
    families_set = set()
    chain_count = 0

    def dfs(cur, fam_mask):
        nonlocal chain_count
        chain_count += 1
        families_set.add(fam_mask)
        for nxt in refine_adj[cur]:
            dfs(nxt, fam_mask | cone_subdivs[nxt])

    # Cone 0 is the dim-0 root {511}
    assert cone_subdivs[0] == (1 << CELL_TO_ID[511])
    dfs(0, cone_subdivs[0])
    return families_set, chain_count


# ============================================================================
# Poset analysis: Hasse diagram, gradedness, lattice, diamonds, Steinitz
# ============================================================================

def analyze_history_poset(families_set):
    """Build exact Hasse diagram and check gradedness, f-vector, lattice, and diamonds."""
    families = sorted(families_set, key=lambda x: (x.bit_count(), x))
    N = len(families)
    TOP = 0
    BOT = N
    assert families[TOP] == (1 << CELL_TO_ID[511])

    contains = [0] * 256
    for idx, fm in enumerate(families):
        bit = 1 << idx
        tmp = fm
        while tmp:
            lsb = tmp & -tmp
            cid = lsb.bit_length() - 1
            contains[cid] |= bit
            tmp ^= lsb

    all_fam_mask = (1 << N) - 1
    sup_mask = [0] * N
    cover_down = [[] for _ in range(N + 1)]
    cover_up = [[] for _ in range(N + 1)]

    for i in range(N - 1, -1, -1):
        s = all_fam_mask
        tmp = families[i]
        while tmp:
            lsb = tmp & -tmp
            cid = lsb.bit_length() - 1
            s &= contains[cid]
            tmp ^= lsb
        sup_mask[i] = s
        rem = s ^ (1 << i)
        cd = []
        while rem:
            lsb = rem & -rem
            j = lsb.bit_length() - 1
            cd.append(j)
            cover_up[j].append(i)
            rem ^= (rem & sup_mask[j])
        cover_down[i] = cd

    atoms = [i for i in range(N) if not cover_down[i]]
    cover_up[BOT] = atoms
    for v in atoms:
        cover_down[v].append(BOT)

    # Check gradedness from BOT (rank 0) up to TOP
    min_rank = [10**9] * (N + 1)
    max_rank = [-1] * (N + 1)
    min_rank[BOT] = max_rank[BOT] = 0
    for x in range(N - 1, -1, -1):
        for y in cover_down[x]:
            if min_rank[y] + 1 < min_rank[x]:
                min_rank[x] = min_rank[y] + 1
            if max_rank[y] + 1 > max_rank[x]:
                max_rank[x] = max_rank[y] + 1

    is_graded = all(min_rank[x] == max_rank[x] for x in range(N + 1))
    top_rank = max_rank[TOP]
    rank = max_rank if is_graded else None

    f_vec = None
    if is_graded:
        counts = [0] * (top_rank + 1)
        for r in rank:
            counts[r] += 1
        f_vec = tuple(counts[1:top_rank])

    # Exact lattice check: verify unique meet x ^ y for EVERY pair (x, y)
    atoms_mask = 0
    for v in atoms:
        atoms_mask |= (1 << v)
    assert all((sup_mask[x] & atoms_mask) != 0 for x in range(N))

    up_mask = {v: 0 for v in atoms}
    for u in range(1, N):
        vm = sup_mask[u] & atoms_mask
        bit_u = 1 << u
        while vm:
            lsb = vm & -vm
            v = lsb.bit_length() - 1
            up_mask[v] |= bit_u
            vm ^= lsb

    is_lattice = True
    for x in range(1, N):
        vm = sup_mask[x] & atoms_mask
        cands = 0
        while vm:
            lsb = vm & -vm
            v = lsb.bit_length() - 1
            cands |= up_mask[v]
            vm ^= lsb
        sx = sup_mask[x]
        cands ^= (cands & sx)
        cands >>= (x + 1)
        while cands:
            lsb = cands & -cands
            y = x + 1 + (lsb.bit_length() - 1)
            c = sx & sup_mask[y]
            if c:
                m = (c & -c).bit_length() - 1
                if (c & sup_mask[m]) != c:
                    is_lattice = False
                    break
            cands ^= lsb
        if not is_lattice:
            break

    # Height-two intervals (when graded)
    height2_total = 0
    non_diamond_count = 0
    if is_graded:
        for a in range(N + 1):
            mid_counts = {}
            for m in cover_up[a]:
                for b in cover_up[m]:
                    mid_counts[b] = mid_counts.get(b, 0) + 1
            height2_total += len(mid_counts)
            for cnt in mid_counts.values():
                if cnt != 2:
                    non_diamond_count += 1

    return {
        "families": families,
        "N": N,
        "TOP": TOP,
        "BOT": BOT,
        "atoms": atoms,
        "atoms_mask": atoms_mask,
        "sup_mask": sup_mask,
        "up_mask": up_mask,
        "cover_down": cover_down,
        "cover_up": cover_up,
        "is_graded": is_graded,
        "top_rank": top_rank,
        "rank": rank,
        "f_vec": f_vec,
        "is_lattice": is_lattice,
        "height2_total": height2_total,
        "non_diamond_count": non_diamond_count,
    }


def is_3polytope_face_lattice(V, E, F, e_to_v, f_to_e, f_to_v):
    """
    Exact Steinitz check for a rank-4 lattice:
      - simple 3-connected graph G = (V, E) with |V| >= 4,
      - every 2-face f in F is a simple cycle matching f_to_v[f] (all distinct),
      - every edge lies in 2 faces, every vertex link is a single cycle of length >= 3,
      - G is connected and |V| - |E| + |F| == 2 (cellular embedding on S^2 with faces F).
    """
    nv, ne, nf = len(V), len(E), len(F)
    if nv < 4 or ne < 6 or nf < 4:
        return False
    if nv - ne + nf != 2:
        return False

    v_idx = {v: i for i, v in enumerate(V)}
    adj = [[] for _ in range(nv)]
    edge_pairs = set()
    edge_endpoints = {}
    inc_edges = {v: [] for v in V}
    for e in E:
        vs = e_to_v[e]
        if len(vs) != 2 or vs[0] == vs[1]:
            return False
        u, w = vs[0], vs[1]
        if u not in v_idx or w not in v_idx:
            return False
        pair = (u, w) if u < w else (w, u)
        if pair in edge_pairs:
            return False
        edge_pairs.add(pair)
        edge_endpoints[e] = (u, w)
        ui, wi = v_idx[u], v_idx[w]
        adj[ui].append(wi)
        adj[wi].append(ui)
        inc_edges[u].append(e)
        inc_edges[w].append(e)

    e_to_f = {e: [] for e in E}
    face_vsets = set()
    for f in F:
        es = f_to_e[f]
        if len(es) < 3:
            return False
        f_adj = {}
        for e in es:
            if e not in edge_endpoints:
                return False
            e_to_f[e].append(f)
            u, w = edge_endpoints[e]
            f_adj.setdefault(u, []).append(w)
            f_adj.setdefault(w, []).append(u)
        if any(len(nbs) != 2 for nbs in f_adj.values()):
            return False
        start = next(iter(f_adj))
        seen = {start}
        prev = None
        cur = start
        while True:
            nbs = f_adj[cur]
            nxt = nbs[0] if nbs[0] != prev else nbs[1]
            if nxt == start:
                break
            if nxt in seen:
                return False
            seen.add(nxt)
            prev, cur = cur, nxt
        if len(seen) != len(f_adj) or seen != set(f_to_v[f]):
            return False
        fv = frozenset(seen)
        if fv in face_vsets:
            return False
        face_vsets.add(fv)

    for e in E:
        if len(e_to_f[e]) != 2:
            return False

    # 2-manifold condition: every vertex link is a single cycle of length >= 3
    for u in V:
        ies = inc_edges[u]
        if len(ies) < 3:
            return False
        face_edges = {}
        for e in ies:
            for f in e_to_f[e]:
                face_edges.setdefault(f, []).append(e)
        link_adj = {e: [] for e in ies}
        for fe in face_edges.values():
            if len(fe) != 2:
                return False
            e1, e2 = fe
            link_adj[e1].append(e2)
            link_adj[e2].append(e1)
        if any(len(nbs) != 2 for nbs in link_adj.values()):
            return False
        start = ies[0]
        seen = {start}
        prev = None
        cur = start
        while True:
            nbs = link_adj[cur]
            nxt = nbs[0] if nbs[0] != prev else nbs[1]
            if nxt == start:
                break
            if nxt in seen:
                return False
            seen.add(nxt)
            prev, cur = cur, nxt
        if len(seen) != len(ies):
            return False

    # Connectivity of G
    q = deque([0])
    vis = [False] * nv
    vis[0] = True
    cnt = 1
    while q:
        x = q.popleft()
        for y in adj[x]:
            if not vis[y]:
                vis[y] = True
                cnt += 1
                q.append(y)
    if cnt != nv:
        return False

    # 3-connectivity: for every removed vertex, remaining graph is 2-connected (Tarjan)
    for skip in range(nv):
        root = 1 if skip == 0 else 0
        disc = [-1] * nv
        low = [0] * nv
        parent = [-1] * nv
        it_idx = [0] * nv
        timer = 0
        disc[root] = low[root] = timer
        timer += 1
        root_children = 0
        stack = [root]
        while stack:
            x = stack[-1]
            if it_idx[x] < len(adj[x]):
                y = adj[x][it_idx[x]]
                it_idx[x] += 1
                if y == skip:
                    continue
                if disc[y] == -1:
                    parent[y] = x
                    if x == root:
                        root_children += 1
                    disc[y] = low[y] = timer
                    timer += 1
                    stack.append(y)
                elif y != parent[x]:
                    if disc[y] < low[x]:
                        low[x] = disc[y]
            else:
                stack.pop()
                p = parent[x]
                if p != -1:
                    if low[x] < low[p]:
                        low[p] = low[x]
                    if p != root and low[x] >= disc[p]:
                        return False
        if timer != nv - 1 or root_children >= 2:
            return False

    return True


def check_all_facets_and_vertex_figures(poset):
    """Check Steinitz 3-polytopality for every facet and every vertex figure."""
    rank = poset["rank"]
    sup_mask = poset["sup_mask"]
    up_mask = poset["up_mask"]
    cover_down = poset["cover_down"]
    atoms = poset["atoms"]
    atoms_mask = poset["atoms_mask"]
    TOP = poset["TOP"]

    facets_ok = 0
    facets_total = 0
    sample_facet_data = None
    for fac in cover_down[TOP]:
        facets_total += 1
        sm = sup_mask[fac] ^ (1 << fac)
        V, E, F = [], [], []
        tmp = sm
        while tmp:
            lsb = tmp & -tmp
            x = lsb.bit_length() - 1
            rx = rank[x]
            if rx == 1:
                V.append(x)
            elif rx == 2:
                E.append(x)
            elif rx == 3:
                F.append(x)
            tmp ^= lsb
        e_to_v = {e: cover_down[e] for e in E}
        f_to_e = {f: cover_down[f] for f in F}
        f_to_v = {}
        for f in F:
            vm = sup_mask[f] & atoms_mask
            vs = []
            while vm:
                lsb = vm & -vm
                vs.append(lsb.bit_length() - 1)
                vm ^= lsb
            f_to_v[f] = vs
        if sample_facet_data is None:
            sample_facet_data = (V, E, F, e_to_v, f_to_e, f_to_v)
        if is_3polytope_face_lattice(V, E, F, e_to_v, f_to_e, f_to_v):
            facets_ok += 1

    vfigs_ok = 0
    vfigs_total = 0
    for vtx in atoms:
        vfigs_total += 1
        um = up_mask[vtx] ^ (1 << vtx)
        V, E, F = [], [], []
        tmp = um
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            ru = rank[u]
            if ru == 2:
                V.append(u)
            elif ru == 3:
                E.append(u)
            elif ru == 4:
                F.append(u)
            tmp ^= lsb
        V_set = set(V)
        E_set = set(E)
        e_to_v = {e: [u for u in cover_down[e] if u in V_set] for e in E}
        f_to_e = {f: [e for e in cover_down[f] if e in E_set] for f in F}
        f_to_v = {f: [u for u in V if (sup_mask[f] >> u) & 1] for f in F}
        if is_3polytope_face_lattice(V, E, F, e_to_v, f_to_e, f_to_v):
            vfigs_ok += 1

    return facets_ok, facets_total, vfigs_ok, vfigs_total, sample_facet_data


# ============================================================================
# Canonical labeling & 27-step non-polytopality trace verifier
# ============================================================================

def family_sort_key(fm):
    """Appendix A.1 sort key: (number of cells, sum_{c in family} 2^c)."""
    cnt = 0
    s = 0
    tmp = fm
    while tmp:
        lsb = tmp & -tmp
        cid = lsb.bit_length() - 1
        c = ALL_CELLS[cid]
        cnt += 1
        s += (1 << c)
        tmp ^= lsb
    return (cnt, s)


def family_cell_set(fm):
    out = set()
    tmp = fm
    while tmp:
        lsb = tmp & -tmp
        out.add(ALL_CELLS[lsb.bit_length() - 1])
        tmp ^= lsb
    return out


def verify_nonpolytopality_trace(
    vertex_fams,
    facet_fams,
    seed_facets,
    seed_common_verts,
    seed_off_vert,
    steps,
    end_data,
    table5=None,
):
    """
    Verify the 27-step incidence deduction certificate (and optionally all 58x49
    entries of Table 5) directly against the canonically sorted vertex & facet families.
    """
    nv = len(vertex_fams)
    nf = len(facet_fams)

    def inc(v, f):
        if v < 0 or v >= nv or f < 0 or f >= nf:
            return False
        ff = facet_fams[f]
        return (vertex_fams[v] & ff) == ff

    f1, f2 = seed_facets
    if f1 == f2 or not (0 <= f1 < nf and 0 <= f2 < nf):
        return False, "invalid seed facets", {}
    if len(seed_common_verts) < 3 or len(set(seed_common_verts)) != len(seed_common_verts):
        return False, "invalid seed common vertices", {}
    for v in seed_common_verts:
        if not (inc(v, f1) and inc(v, f2)):
            return False, f"seed vertex {v} not on both seed facets", {}
    if seed_off_vert in seed_common_verts or not (0 <= seed_off_vert < nv):
        return False, "invalid seed off vertex", {}
    if inc(seed_off_vert, f1) or inc(seed_off_vert, f2):
        return False, "seed off vertex lies on a seed facet", {}

    pi = set(seed_common_verts) | {seed_off_vert}
    used_facets = {f1, f2}
    pos_incidences = 2 * len(seed_common_verts)

    for step_no, (fa, fb, anchors, forced) in enumerate(steps, start=1):
        if fa == fb or not (0 <= fa < nf and 0 <= fb < nf):
            return False, f"step {step_no}: invalid facets", {}
        used_facets.add(fa)
        used_facets.add(fb)
        if len(anchors) != 3 or len(set(anchors)) != 3:
            return False, f"step {step_no}: anchors not 3 distinct vertices", {}
        for a in anchors:
            if a not in pi:
                return False, f"step {step_no}: anchor {a} not yet in Pi", {}
            if not (inc(a, fa) and inc(a, fb)):
                return False, f"step {step_no}: anchor {a} not on both facets {fa},{fb}", {}
            pos_incidences += 2
        if not forced or len(set(forced)) != len(forced):
            return False, f"step {step_no}: invalid forced vertices", {}
        for w in forced:
            if w in pi:
                return False, f"step {step_no}: forced vertex {w} already in Pi", {}
            if not (inc(w, fa) and inc(w, fb)):
                return False, f"step {step_no}: forced vertex {w} not on both facets {fa},{fb}", {}
            pos_incidences += 2
        pi.update(forced)

    ef1, ef2, end_anchors, off_ef2_on_ef1, contra_v = end_data
    if ef1 == ef2 or not (0 <= ef1 < nf and 0 <= ef2 < nf):
        return False, "end: invalid facets", {}
    used_facets.add(ef1)
    used_facets.add(ef2)
    if len(end_anchors) != 3 or len(set(end_anchors)) != 3:
        return False, "end: anchors not 3 distinct vertices", {}
    for a in end_anchors:
        if a not in pi or not (inc(a, ef1) and inc(a, ef2)):
            return False, f"end: anchor {a} invalid", {}
        pos_incidences += 2
    if off_ef2_on_ef1 not in pi or not inc(off_ef2_on_ef1, ef1) or inc(off_ef2_on_ef1, ef2):
        return False, "end: hyperplane-identifying vertex invalid", {}
    pos_incidences += 1
    if contra_v not in pi or inc(contra_v, ef1):
        return False, "end: contradiction vertex invalid", {}

    table5_ok = True
    table5_pairs = 0
    if table5 is not None:
        if set(table5.keys()) != used_facets:
            table5_ok = False
        else:
            for f, expected_vs in table5.items():
                actual_vs = tuple(sorted(v for v in pi if inc(v, f)))
                table5_pairs += len(pi)
                if actual_vs != expected_vs:
                    table5_ok = False
                    break

    stats = {
        "trace_verts": len(pi),
        "trace_facets": len(used_facets),
        "steps": len(steps),
        "pos_incidences": pos_incidences,
        "table5_ok": table5_ok,
        "table5_pairs": table5_pairs,
    }
    if table5 is not None and not table5_ok:
        return False, "Table 5 incidence mismatch", stats
    return True, "ok", stats


# ============================================================================
# Unified Theorem A checking pipeline
# ============================================================================

def check_theorem_A(points, seed_facets, seed_common_verts, seed_off_vert, steps, end_data, table5):
    G = build_gale_vectors(points)
    sec_f, cone_subdivs, refine_adj = build_secondary_fan(G)
    families_set, chain_count = build_regular_history_families(cone_subdivs, refine_adj)
    poset = analyze_history_poset(families_set)

    expected_f = (3798, 9312, 7414, 1900)
    graded_dim4_ok = poset["is_graded"] and (poset["top_rank"] == 5)
    f_vec_ok = poset["f_vec"] == expected_f
    lattice_ok = poset["is_lattice"]
    diamonds_ok = (
        graded_dim4_ok
        and poset["height2_total"] == 81574
        and poset["non_diamond_count"] == 0
    )

    facets_ok = facets_total = vfigs_ok = vfigs_total = 0
    sample_facet_data = None
    steinitz_ok = False
    if graded_dim4_ok and f_vec_ok and diamonds_ok:
        facets_ok, facets_total, vfigs_ok, vfigs_total, sample_facet_data = (
            check_all_facets_and_vertex_figures(poset)
        )
        steinitz_ok = (facets_ok == facets_total == 1900) and (vfigs_ok == vfigs_total == 3798)

    vertex_fams = sorted((poset["families"][i] for i in poset["atoms"]), key=family_sort_key)
    facet_fams = sorted(
        (poset["families"][i] for i in poset["cover_down"][poset["TOP"]]),
        key=family_sort_key,
    )

    example_labels_ok = False
    if len(facet_fams) > 9 and len(vertex_fams) > 88:
        f9_cells = family_cell_set(facet_fams[9])
        v88_cells = family_cell_set(vertex_fams[88])
        example_labels_ok = (
            f9_cells == {63, 103, 313, 365, 455, 460, 504, 511}
            and len(v88_cells) == 19
            and {63, 103, 511}.issubset(v88_cells)
            and {313, 365, 455, 460, 504}.isdisjoint(v88_cells)
        )

    trace_ok, trace_msg, trace_stats = verify_nonpolytopality_trace(
        vertex_fams,
        facet_fams,
        seed_facets,
        seed_common_verts,
        seed_off_vert,
        steps,
        end_data,
        table5=table5,
    )

    all_passed = (
        sec_f == (353, 809, 597, 141)
        and graded_dim4_ok
        and f_vec_ok
        and lattice_ok
        and diamonds_ok
        and steinitz_ok
        and example_labels_ok
        and trace_ok
    )

    return {
        "passed": all_passed,
        "sec_f": sec_f,
        "chains": chain_count,
        "nonempty_families": poset["N"],
        "is_graded": poset["is_graded"],
        "dim": (poset["top_rank"] - 1) if poset["is_graded"] else None,
        "f_vec": poset["f_vec"],
        "is_lattice": lattice_ok,
        "height2_total": poset["height2_total"],
        "non_diamond_count": poset["non_diamond_count"],
        "facets_ok": facets_ok,
        "facets_total": facets_total,
        "vfigs_ok": vfigs_ok,
        "vfigs_total": vfigs_total,
        "example_labels_ok": example_labels_ok,
        "trace_ok": trace_ok,
        "trace_msg": trace_msg,
        "trace_stats": trace_stats,
        "vertex_fams": vertex_fams,
        "facet_fams": facet_fams,
        "sample_facet_data": sample_facet_data,
    }


def main():
    # 1. True claim check on C(9,4) with parameters t = 0..8
    c94_points = [(t, t**2, t**3, t**4) for t in range(9)]
    res = check_theorem_A(
        c94_points,
        C94_SEED_FACETS,
        C94_SEED_COMMON_VERTS,
        C94_SEED_OFF_VERT,
        C94_STEPS,
        C94_END,
        C94_TABLE5,
    )
    print(
        f"[C(9,4)] passed={res['passed']} sec_f={res['sec_f']} chains={res['chains']} "
        f"families={res['nonempty_families']} f_vec={res['f_vec']} "
        f"lattice={res['is_lattice']} diamonds={res['height2_total']} "
        f"(non_diamonds={res['non_diamond_count']}) "
        f"facets={res['facets_ok']}/{res['facets_total']} "
        f"vfigs={res['vfigs_ok']}/{res['vfigs_total']} "
        f"example_labels={res['example_labels_ok']} "
        f"trace={res['trace_ok']} ({res['trace_msg']}) stats={res['trace_stats']}"
    )

    # 2. Negative Control A: shifted point configuration p_4 = (4, 16, 64, 263)
    #    (strictly convex & general affine position, since 7 is prime > 4,
    #     so (4-a)(4-b)(4-c)(4-d)+7 != 0 for all a,b,c,d in {0..8}\{4},
    #     while flipping oriented matroid signs e.g. on {1,2,3,4,5})
    shifted_points = list(c94_points)
    shifted_points[4] = (4, 16, 64, 263)
    ctrl_shifted = check_theorem_A(
        shifted_points,
        C94_SEED_FACETS,
        C94_SEED_COMMON_VERTS,
        C94_SEED_OFF_VERT,
        C94_STEPS,
        C94_END,
        C94_TABLE5,
    )
    ctrl_shifted_rejected = not ctrl_shifted["passed"]
    print(
        f"[CTRL-SHIFTED] rejected={ctrl_shifted_rejected} sec_f={ctrl_shifted['sec_f']} "
        f"families={ctrl_shifted['nonempty_families']} f_vec={ctrl_shifted['f_vec']} "
        f"trace={ctrl_shifted['trace_ok']} ({ctrl_shifted['trace_msg']})"
    )

    # 3. Negative Control B: corrupted trace on true C(9,4) lattice
    #    Replace contradiction vertex 88 in end check with 3789 (which DOES lie on facet 9)
    bad_end = (9, 708, (3784, 3786, 3791), 3789, 3789)
    ctrl_trace_ok, ctrl_trace_msg, _ = verify_nonpolytopality_trace(
        res["vertex_fams"],
        res["facet_fams"],
        C94_SEED_FACETS,
        C94_SEED_COMMON_VERTS,
        C94_SEED_OFF_VERT,
        C94_STEPS,
        bad_end,
        table5=None,
    )
    ctrl_trace_rejected = not ctrl_trace_ok
    print(f"[CTRL-TRACE] rejected={ctrl_trace_rejected} msg={ctrl_trace_msg}")

    # 4. Negative Control C: corrupted facet passed to Steinitz 3-polytope checker
    ctrl_steinitz_rejected = False
    if res["sample_facet_data"] is not None:
        V, E, F, e_to_v, f_to_e, f_to_v = res["sample_facet_data"]
        # Drop one edge from the facet's graph -> Euler char & face cycles fail
        E_bad = E[:-1]
        ctrl_steinitz_ok = is_3polytope_face_lattice(V, E_bad, F, e_to_v, f_to_e, f_to_v)
        ctrl_steinitz_rejected = not ctrl_steinitz_ok
    print(f"[CTRL-STEINITZ] rejected={ctrl_steinitz_rejected}")

    all_controls_rejected = (
        ctrl_shifted_rejected and ctrl_trace_rejected and ctrl_steinitz_rejected
    )

    summary = {
        "result": "HOLDS" if res["passed"] else "FAILS",
        "checked": (
            "Independent exact construction of C(9,4) Gale dual, complete 4D secondary fan "
            "(with facet-pairing completeness proof), all regular-history chains and families, "
            "Hasse diagram, gradedness, full pairwise lattice property, all 81,574 height-two "
            "diamond intervals, Steinitz 3-polytopality of all 1,900 facets and 3,798 vertex "
            "figures, canonical Appendix A.1 labeling, all 58x49 Table 5 incidences, and all "
            "27 incidence-deduction steps of Table 4."
        ),
        "not_checked": (
            "Standard geometric theorems invoked in the prose (Steinitz's theorem; in R^4 two "
            "distinct facet hyperplanes sharing a vertex meet in a 2-plane spanned by any 3 "
            "distinct common vertices, and a non-incident vertex lies strictly off a facet hyperplane)."
        ),
        "control": "REJECTED" if all_controls_rejected else "ACCEPTED",
        "numbers": (
            f"sec_f={res['sec_f']}, chains={res['chains']}, families={res['nonempty_families']}, "
            f"f_vec={res['f_vec']}, height2_diamonds={res['height2_total']}/{res['non_diamond_count']}non, "
            f"facets_3poly={res['facets_ok']}/{res['facets_total']}, "
            f"vfigs_3poly={res['vfigs_ok']}/{res['vfigs_total']}, "
            f"trace_verts={res['trace_stats'].get('trace_verts')}, "
            f"trace_facets={res['trace_stats'].get('trace_facets')}, "
            f"trace_incidences={res['trace_stats'].get('pos_incidences')}, "
            f"table5_pairs={res['trace_stats'].get('table5_pairs')}, "
            f"shifted_sec_f={ctrl_shifted['sec_f']}, shifted_f_vec={ctrl_shifted['f_vec']}"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
