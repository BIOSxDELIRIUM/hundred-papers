#!/usr/bin/env python3
"""
Independent exact verification of:
  "A periodic twelve-fold tiling by the Spectre" (V. Jandhyala)

All mathematical data (edge directions, vectors a, b, v, w, matrix K, and the
54 placements of Table 1) are transcribed directly from the paper text.
Every algebraic and geometric check is performed in exact arithmetic over Z,
Z[zeta_12], and Z[sqrt(3)].
"""

import json
import math
from collections import defaultdict
from fractions import Fraction

SQRT3 = math.sqrt(3.0)

# ---------------------------------------------------------------------------
# Data copied directly from Sections 2 and 3 (including Table 1) of the paper
# ---------------------------------------------------------------------------
D_SEQ = (0, 10, 1, 3, 0, 2, 5, 7, 4, 6, 6, 8, 11, 9)

# Basis (1, zeta, zeta^2, zeta^3) of Z[zeta], where zeta = exp(i*pi/6)
A_VEC = (0, 0, 1, 1)        # zeta^2 + zeta^3
B_VEC = (-2, -1, 0, -1)     # -2 - zeta - zeta^3
V_VEC = (3, 1, 2, 3)        # 3 + zeta + 2*zeta^2 + 3*zeta^3
W_VEC = (-4, -3, 3, 1)      # -4 - 3*zeta + 3*zeta^2 + zeta^3

K_MAT = (
    (-2, 3, 0, 1),
    (1, 2, 5, -5),
)

# Table 1: (r, y, list of x values)
TABLE_1 = [
    (0, 5, [-2, -1, 2, 3]),
    (1, -10, [-8]),
    (2, -1, list(range(-2, 6))),          # -2, -1, ..., 5
    (4, -10, [-5, -4, -3, -1, 0, 1]),
    (4, -4, [-4, -3, 0, 1]),
    (4, 2, [-3, 1]),
    (5, 17, [-1, 3]),
    (6, -13, [-9, -5]),
    (6, -7, [-8, -7, -6, -4, -3, -2]),
    (6, -1, [-3, 1]),
    (7, 8, [3, 4, 8]),
    (8, -1, list(range(-10, -2))),        # -10, -9, ..., -3
    (10, 2, [-5, -1]),
    (10, 8, [-5, -4, -1, 0]),
]

PLACEMENTS = [(r, x, y) for (r, y, xs) in TABLE_1 for x in xs]

# ---------------------------------------------------------------------------
# Exact arithmetic in Z[zeta] (cyclotomic polynomial x^4 - x^2 + 1 = 0)
# ---------------------------------------------------------------------------
def z_add(u, v):
    return (u[0] + v[0], u[1] + v[1], u[2] + v[2], u[3] + v[3])

def z_sub(u, v):
    return (u[0] - v[0], u[1] - v[1], u[2] - v[2], u[3] - v[3])

def z_scale(k, u):
    return (k * u[0], k * u[1], k * u[2], k * u[3])

def z_mul_zeta(u):
    # zeta * (c0 + c1*z + c2*z^2 + c3*z^3) = -c3 + c0*z + (c1 + c3)*z^2 + c2*z^3
    return (-u[3], u[0], u[1] + u[3], u[2])

def z_rot(u, r):
    res = u
    for _ in range(r % 12):
        res = z_mul_zeta(res)
    return res

ZETA_POW = [z_rot((1, 0, 0, 0), k) for k in range(12)]
assert z_rot((1, 0, 0, 0), 12) == (1, 0, 0, 0)
assert ZETA_POW[4] == (-1, 0, 1, 0)
assert ZETA_POW[6] == (-1, 0, 0, 0)

def k_apply(K, u):
    return (
        K[0][0] * u[0] + K[0][1] * u[1] + K[0][2] * u[2] + K[0][3] * u[3],
        K[1][0] * u[0] + K[1][1] * u[1] + K[1][2] * u[2] + K[1][3] * u[3],
    )

def det_and_inv_4x4(M):
    """Exact determinant and inverse of a 4x4 integer matrix using Fractions."""
    n = 4
    A = [
        [Fraction(M[i][j]) for j in range(n)]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    det = Fraction(1)
    for col in range(n):
        pivot = None
        for row in range(col, n):
            if A[row][col] != 0:
                pivot = row
                break
        if pivot is None:
            return Fraction(0), None
        if pivot != col:
            A[col], A[pivot] = A[pivot], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for j in range(2 * n):
            A[col][j] /= pv
        for row in range(n):
            if row != col and A[row][col] != 0:
                fac = A[row][col]
                for j in range(2 * n):
                    A[row][j] -= fac * A[col][j]
    inv = [row[n:] for row in A]
    return det, inv

# ---------------------------------------------------------------------------
# Exact arithmetic in Z[sqrt(3)]: pair (a, b) represents a + b*sqrt(3)
# ---------------------------------------------------------------------------
def s_add(a, b):
    return (a[0] + b[0], a[1] + b[1])

def s_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])

def s_mul(a, b):
    return (a[0] * b[0] + 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])

def s_scale(k, a):
    return (k * a[0], k * a[1])

def s_sign(a):
    x, y = a
    if x == 0 and y == 0:
        return 0
    if x >= 0 and y >= 0:
        return 1
    if x <= 0 and y <= 0:
        return -1
    if x > 0:
        return 1 if x * x > 3 * y * y else -1
    return 1 if 3 * y * y > x * x else -1

def s_cmp(a, b):
    return s_sign((a[0] - b[0], a[1] - b[1]))

def s_to_float(a):
    return a[0] + a[1] * SQRT3

def z_to_2xy(u):
    """Map u in Z[zeta] to exact (2*Re(u), 2*Im(u)) in Z[sqrt(3)]^2."""
    c0, c1, c2, c3 = u
    return ((2 * c0 + c2, c1), (c1 + 2 * c3, c2))

ROT_2 = [z_to_2xy(ZETA_POW[k]) for k in range(12)]

# ---------------------------------------------------------------------------
# Exact 2D polygon geometry over Z[sqrt(3)]^2
# ---------------------------------------------------------------------------
def s_orient(A, B, C):
    dx1 = s_sub(B[0], A[0])
    dy1 = s_sub(B[1], A[1])
    dx2 = s_sub(C[0], A[0])
    dy2 = s_sub(C[1], A[1])
    return s_sign(s_sub(s_mul(dx1, dy2), s_mul(dy1, dx2)))

def s_dot_sign(U, V, W):
    dx1 = s_sub(U[0], V[0])
    dy1 = s_sub(U[1], V[1])
    dx2 = s_sub(W[0], V[0])
    dy2 = s_sub(W[1], V[1])
    return s_sign(s_add(s_mul(dx1, dx2), s_mul(dy1, dy2)))

def s_between(a, b, p):
    if s_cmp(a, b) <= 0:
        return s_cmp(a, p) <= 0 and s_cmp(p, b) <= 0
    return s_cmp(b, p) <= 0 and s_cmp(p, a) <= 0

def s_on_segment(A, B, P):
    return s_between(A[0], B[0], P[0]) and s_between(A[1], B[1], P[1])

def s_segments_intersect(A, B, C, D):
    o1 = s_orient(A, B, C)
    o2 = s_orient(A, B, D)
    o3 = s_orient(C, D, A)
    o4 = s_orient(C, D, B)
    if o1 * o2 < 0 and o3 * o4 < 0:
        return True
    if o1 == 0 and s_on_segment(A, B, C):
        return True
    if o2 == 0 and s_on_segment(A, B, D):
        return True
    if o3 == 0 and s_on_segment(C, D, A):
        return True
    if o4 == 0 and s_on_segment(C, D, B):
        return True
    return False

def is_simple_polygon(verts):
    """Exact simplicity test for a closed polygon in Z[sqrt(3)]^2."""
    n = len(verts)
    if n < 3 or len(set(verts)) != n:
        return False
    for i in range(n):
        A = verts[i]
        B = verts[(i + 1) % n]
        if A == B:
            return False
        for j in range(i + 1, n):
            C = verts[j]
            D = verts[(j + 1) % n]
            if j == i + 1:
                # Share vertex B = C
                if s_orient(A, B, D) == 0 and s_dot_sign(A, B, D) > 0:
                    return False
            elif i == 0 and j == n - 1:
                # Share vertex A = D
                if s_orient(B, A, C) == 0 and s_dot_sign(B, A, C) > 0:
                    return False
            else:
                if s_segments_intersect(A, B, C, D):
                    return False
    return True

def shoelace_twice_area(verts):
    """Return exact 2*Area(verts) in Z[sqrt(3)] (positive iff CCW)."""
    acc = (0, 0)
    n = len(verts)
    for i in range(n):
        x1, y1 = verts[i]
        x2, y2 = verts[(i + 1) % n]
        acc = s_add(acc, s_sub(s_mul(x1, y2), s_mul(y1, x2)))
    return acc

def winding_number_exact(poly, Q):
    """
    Exact winding number of polygon `poly` around point `Q` in Z[sqrt(3)]^2.
    Returns None if Q lies on the boundary of `poly`.
    """
    n = len(poly)
    wn = 0
    qy = Q[1]
    for i in range(n):
        A = poly[i]
        B = poly[(i + 1) % n]
        o = s_orient(A, B, Q)
        if o == 0 and s_on_segment(A, B, Q):
            return None
        ay_le = s_cmp(A[1], qy) <= 0
        by_le = s_cmp(B[1], qy) <= 0
        if ay_le and not by_le:
            if o > 0:
                wn += 1
        elif not ay_le and by_le:
            if o < 0:
                wn -= 1
    return wn

def build_tile_verts(r, x, y, p_verts, d_seq, a, b, curve_int, curve_scale):
    """
    Build exact vertices of tile zeta^r * S + x*a + y*b scaled by 2 * curve_scale
    in Z[sqrt(3)]^2, where `curve_int` lists integer coordinates of a piecewise-linear
    curve from (0, 0) to (curve_scale, 0).
    """
    t_z = z_add(z_scale(x, a), z_scale(y, b))
    verts = []
    n_edges = len(d_seq)
    for i in range(n_edges):
        if i % 2 == 0:
            base2 = z_to_2xy(z_add(t_z, z_rot(p_verts[i], r)))
            cos2, sin2 = ROT_2[(r + d_seq[i]) % 12]
            pts = curve_int[:-1]
        else:
            base2 = z_to_2xy(z_add(t_z, z_rot(p_verts[i + 1], r)))
            cos2, sin2 = ROT_2[(r + d_seq[i] + 6) % 12]
            pts = list(reversed(curve_int[1:]))
        bx = s_scale(curve_scale, base2[0])
        by = s_scale(curve_scale, base2[1])
        for u, w in pts:
            rx = s_sub(s_scale(u, cos2), s_scale(w, sin2))
            ry = s_add(s_scale(u, sin2), s_scale(w, cos2))
            verts.append((s_add(bx, rx), s_add(by, ry)))
    return verts

def check_asymmetry(d_seq):
    """Verify no nontrivial rotation zeta^k (1 <= k <= 11) + translation maps S to S."""
    # Merge consecutive collinear unit edges (cyclic) into maximal sides
    sides = []
    for d in d_seq:
        if sides and sides[-1][0] == d:
            sides[-1] = (d, sides[-1][1] + 1)
        else:
            sides.append((d, 1))
    if len(sides) > 1 and sides[0][0] == sides[-1][0]:
        sides[0] = (sides[0][0], sides[0][1] + sides[-1][1])
        sides.pop()
    m = len(sides)
    symmetries = []
    for k in range(12):
        for shift in range(m):
            if all(
                (sides[(j + shift) % m][0] + k) % 12 == sides[j][0]
                and sides[(j + shift) % m][1] == sides[j][1]
                for j in range(m)
            ):
                symmetries.append((k, shift))
    return m, symmetries

def direct_geometric_check(
    d_seq, p_verts, a, b, v, w, placements, target_n,
    curve_int, curve_scale, grid_n
):
    """
    Independent direct geometric covering-number check in exact Z[sqrt(3)]^2
    over a grid_n x grid_n array of points in the fundamental parallelogram F.
    """
    v2 = z_to_2xy(v)
    w2 = z_to_2xy(w)
    vf = (s_to_float(v2[0]) / 2.0, s_to_float(v2[1]) / 2.0)
    wf = (s_to_float(w2[0]) / 2.0, s_to_float(w2[1]) / 2.0)
    det_f = vf[0] * wf[1] - vf[1] * wf[0]
    if det_f <= 0.0:
        return False, {"reason": "non-positive lattice determinant"}

    # Check base tile (r=0, x=0, y=0) simplicity and exact area
    base_tile = build_tile_verts(0, 0, 0, p_verts, d_seq, a, b, curve_int, curve_scale)
    if not is_simple_polygon(base_tile):
        return False, {"reason": "base tile is not a simple polygon"}
    twice_area_scaled = shoelace_twice_area(base_tile)
    # base_tile is scaled by 2 * curve_scale, so 2*Area(base_tile) = 8 * curve_scale^2 * Area(S)
    expected_scaled = (24 * curve_scale * curve_scale, 24 * curve_scale * curve_scale)
    if twice_area_scaled != expected_scaled:
        return False, {"reason": f"area mismatch: {twice_area_scaled} != {expected_scaled}"}

    # Grid denominator M chosen coprime-ish so almost no sample lands on edges
    step = 101
    M = grid_n * step
    inv_scale = 1.0 / (2.0 * curve_scale)

    # Precompute scaled tiles, float bounding boxes, and lattice-coordinate bounds
    tiles_scaled = []
    bboxes = []
    lat_bounds = []
    for (r, x, y) in placements:
        verts = build_tile_verts(r, x, y, p_verts, d_seq, a, b, curve_int, curve_scale)
        # Scale by M so both tile vertices and query points share denominator 2*curve_scale*M
        verts_M = [(s_scale(M, vx), s_scale(M, vy)) for (vx, vy) in verts]
        tiles_scaled.append(verts_M)

        fverts = [(s_to_float(vx) * inv_scale, s_to_float(vy) * inv_scale) for (vx, vy) in verts]
        xs = [pt[0] for pt in fverts]
        ys = [pt[1] for pt in fverts]
        bboxes.append((min(xs) - 1e-4, max(xs) + 1e-4, min(ys) - 1e-4, max(ys) + 1e-4))

        # Express each vertex in lattice basis (v, w): (u, z) = L^{-1} * p
        us = [(wf[1] * px - wf[0] * py) / det_f for (px, py) in fverts]
        zs = [(-vf[1] * px + vf[0] * py) / det_f for (px, py) in fverts]
        lat_bounds.append((min(us), max(us), min(zs), max(zs)))

    interior_tested = 0
    boundary_skipped = 0
    counts_seen = set()

    for gi in range(grid_n):
        s_num = gi * step + 37
        s_f = s_num / M
        for gj in range(grid_n):
            t_num = gj * step + 53
            t_f = t_num / M
            cov = 0
            hit_boundary = False

            for idx in range(len(placements)):
                u_min, u_max, z_min, z_max = lat_bounds[idx]
                m_lo = math.floor(s_f - u_max) - 2
                m_hi = math.ceil(s_f - u_min) + 2
                n_lo = math.floor(t_f - z_max) - 2
                n_hi = math.ceil(t_f - z_min) + 2
                x_min, x_max, y_min, y_max = bboxes[idx]
                poly_M = tiles_scaled[idx]

                for m in range(m_lo, m_hi + 1):
                    ds_f = s_f - m
                    for n in range(n_lo, n_hi + 1):
                        dt_f = t_f - n
                        px_f = ds_f * vf[0] + dt_f * wf[0]
                        py_f = ds_f * vf[1] + dt_f * wf[1]
                        if px_f < x_min or px_f > x_max or py_f < y_min or py_f > y_max:
                            continue
                        ds_num = s_num - m * M
                        dt_num = t_num - n * M
                        qx = s_scale(
                            curve_scale,
                            s_add(s_scale(ds_num, v2[0]), s_scale(dt_num, w2[0])),
                        )
                        qy = s_scale(
                            curve_scale,
                            s_add(s_scale(ds_num, v2[1]), s_scale(dt_num, w2[1])),
                        )
                        wn = winding_number_exact(poly_M, (qx, qy))
                        if wn is None:
                            hit_boundary = True
                            break
                        if wn not in (0, 1):
                            return False, {"reason": f"invalid winding number {wn}"}
                        cov += wn
                    if hit_boundary:
                        break
                if hit_boundary:
                    break

            if hit_boundary:
                boundary_skipped += 1
            else:
                interior_tested += 1
                counts_seen.add(cov)

    ok = (
        interior_tested >= int(0.95 * grid_n * grid_n)
        and counts_seen == {target_n}
    )
    return ok, {
        "interior_tested": interior_tested,
        "boundary_skipped": boundary_skipped,
        "counts_seen": sorted(counts_seen),
    }

# ---------------------------------------------------------------------------
# Full verification pipeline (used for both main claim and negative controls)
# ---------------------------------------------------------------------------
def verify_tiling(
    d_seq, a, b, v, w, K, placements, target_n,
    check_paper_vw=False, straight_grid=20, curved_grid=12
):
    reasons = []
    stats = {}

    # 1. Verify (a, b, v, w) is a Z-basis of Z[zeta] with det = 1
    M = [[vec[row] for vec in (a, b, v, w)] for row in range(4)]
    det_M, inv_M_frac = det_and_inv_4x4(M)
    stats["basis_det"] = int(det_M) if det_M.denominator == 1 else str(det_M)
    if abs(det_M) != 1 or inv_M_frac is None:
        reasons.append(f"basis determinant is {det_M}, expected +-1")
        return False, reasons, stats
    if check_paper_vw and det_M != 1:
        reasons.append(f"basis determinant is {det_M}, paper states 1")
    inv_M = [[int(val) for val in row] for row in inv_M_frac]
    for i in range(4):
        for j in range(4):
            prod = sum(M[i][k] * inv_M[k][j] for k in range(4))
            if prod != (1 if i == j else 0):
                reasons.append("M * M_inv != I_4")

    # 2. Verify Ka = (1,0), Kb = (0,1), Kv = (0,0), Kw = (0,0) => ker(K) = Lambda
    if k_apply(K, a) != (1, 0):
        reasons.append(f"K*a = {k_apply(K, a)} != (1, 0)")
    if k_apply(K, b) != (0, 1):
        reasons.append(f"K*b = {k_apply(K, b)} != (0, 1)")
    if k_apply(K, v) != (0, 0):
        reasons.append(f"K*v = {k_apply(K, v)} != (0, 0)")
    if k_apply(K, w) != (0, 0):
        reasons.append(f"K*w = {k_apply(K, w)} != (0, 0)")

    # 3. Verify Cartesian coordinates of v, w and exact cell area det(v, w)
    v2 = z_to_2xy(v)
    w2 = z_to_2xy(w)
    if check_paper_vw:
        # Paper: v = (4 + sqrt(3)/2, 7/2 + sqrt(3)), w = (-5/2 - 3*sqrt(3)/2, -1/2 + 3*sqrt(3)/2)
        if v2 != ((8, 1), (7, 2)):
            reasons.append(f"2*v = {v2} != ((8, 1), (7, 2))")
        if w2 != ((-5, -3), (-1, 3)):
            reasons.append(f"2*w = {w2} != ((-5, -3), (-1, 3))")
    det_2v_2w = s_sub(s_mul(v2[0], w2[1]), s_mul(v2[1], w2[0]))
    stats["4_cell_area_Zsqrt3"] = det_2v_2w
    if s_sign(det_2v_2w) <= 0:
        reasons.append(f"non-positive cell area 4*det(v,w) = {det_2v_2w}")
    if check_paper_vw and det_2v_2w != (54, 54):
        reasons.append(f"4*det(v,w) = {det_2v_2w} != (54, 54)")

    # 4. Build Spectre vertices p_0..p_14, verify closure, simplicity, area, asymmetry
    p_verts = [(0, 0, 0, 0)]
    for d in d_seq:
        p_verts.append(z_add(p_verts[-1], ZETA_POW[d % 12]))
    if p_verts[-1] != (0, 0, 0, 0):
        reasons.append(f"Spectre does not close: p_14 = {p_verts[-1]}")
        return False, reasons, stats

    straight_verts = [z_to_2xy(pt) for pt in p_verts[:-1]]
    if not is_simple_polygon(straight_verts):
        reasons.append("straight Spectre is not a simple polygon")
    shoelace_8S = shoelace_twice_area(straight_verts)  # 8 * |S| in Z[sqrt(3)]
    stats["8_tile_area_Zsqrt3"] = shoelace_8S
    if check_paper_vw and shoelace_8S != (24, 24):
        reasons.append(f"8*|S| = {shoelace_8S} != (24, 24)")
    if len(d_seq) % 2 != 0:
        reasons.append("number of edges is not even (curve-area cancellation needs equal parity)")

    n_corners, symmetries = check_asymmetry(d_seq)
    stats["corners"] = n_corners
    stats["symmetries"] = symmetries
    if symmetries != [(0, 0)]:
        reasons.append(f"Spectre has nontrivial rotational symmetries: {symmetries}")

    # 5. Distinctness of placements
    stats["num_placements"] = len(placements)
    if len(placements) != len(set(placements)):
        reasons.append("duplicate placements found")
    if any(not (0 <= r < 12) for (r, _, _) in placements):
        reasons.append("placement rotation r out of range 0..11")

    # 6. Exact area ratio check: len(placements) * |S| / det(v, w) == target_n
    #    Equivalently: len(placements) * (8*|S|) == 2 * target_n * (4*det(v, w))
    lhs_area = s_scale(len(placements), shoelace_8S)
    rhs_area = s_scale(2 * target_n, det_2v_2w)
    if lhs_area != rhs_area:
        reasons.append(f"area ratio != {target_n}: {lhs_area} != {rhs_area}")

    # 7. Exact edge-cancellation check (Lemma 1) via K AND explicit Lambda shifts
    pos_buckets = defaultdict(list)
    neg_buckets = defaultdict(list)
    n_edges = len(d_seq)
    for (r, x, y) in placements:
        t_z = z_add(z_scale(x, a), z_scale(y, b))
        for i in range(n_edges):
            eps = i % 2
            theta = (r + d_seq[i] + 6 * eps) % 12
            rot_p_base = z_rot(p_verts[i + eps], r)
            base_z = z_add(t_z, rot_p_base)
            start_z = z_add(t_z, z_rot(p_verts[i], r))
            end_z = z_add(t_z, z_rot(p_verts[i + 1], r))

            # Compare K(base_z) with paper's formula (x, y) + K(zeta^r * p_{i+eps})
            kp = k_apply(K, rot_p_base)
            rec_paper = (theta, (x + kp[0], y + kp[1]))
            rec_direct = (theta, k_apply(K, base_z))
            if not reasons and rec_paper != rec_direct:
                reasons.append(f"K linearity mismatch: {rec_paper} != {rec_direct}")

            edge_obj = (theta, base_z, start_z, end_z)
            if eps == 0:
                pos_buckets[rec_direct].append(edge_obj)
            else:
                neg_buckets[rec_direct].append(edge_obj)

    matched_pairs = 0
    unmatched_edges = 0
    all_keys = set(pos_buckets.keys()) | set(neg_buckets.keys())
    max_lambda_coord = 0

    for key in all_keys:
        pl = pos_buckets.get(key, [])
        nl = neg_buckets.get(key, [])
        if len(pl) != len(nl):
            unmatched_edges += abs(len(pl) - len(nl))
            continue
        for (th_p, base_p, start_p, end_p), (th_n, base_n, start_n, end_n) in zip(pl, nl):
            diff = z_sub(base_p, base_n)
            # Express diff in basis (a, b, v, w) via exact inv_M
            coords = [
                sum(inv_M[row][col] * diff[col] for col in range(4))
                for row in range(4)
            ]
            dx, dy, m, n = coords
            if dx != 0 or dy != 0:
                reasons.append(f"edge pair difference not in Lambda: coords={coords}")
                continue
            lam = z_add(z_scale(m, v), z_scale(n, w))
            if lam != diff:
                reasons.append("lattice reconstruction mismatch")
                continue
            # Verify exact opposite endpoint orientation modulo lam
            if th_p != th_n or z_sub(start_p, end_n) != lam or z_sub(end_p, start_n) != lam:
                reasons.append("edge pair orientation/endpoints mismatch")
                continue
            max_lambda_coord = max(max_lambda_coord, abs(m), abs(n))
            matched_pairs += 1

    stats["total_edges"] = len(placements) * n_edges
    stats["matched_pairs"] = matched_pairs
    stats["unmatched_edges"] = unmatched_edges
    stats["max_lambda_coord"] = max_lambda_coord
    if unmatched_edges != 0 or matched_pairs * 2 != len(placements) * n_edges:
        reasons.append(
            f"edge cancellation failed: {matched_pairs} matched pairs, {unmatched_edges} unmatched edges"
        )

    # 8. Independent direct geometric covering-number checks (exact Z[sqrt(3)])
    if straight_grid > 0:
        geo_s_ok, geo_s_info = direct_geometric_check(
            d_seq, p_verts, a, b, v, w, placements, target_n,
            curve_int=[(0, 0), (1, 0)], curve_scale=1, grid_n=straight_grid,
        )
        stats["straight_geo"] = geo_s_info
        if not geo_s_ok:
            reasons.append(f"straight geometric check failed: {geo_s_info}")

    if curved_grid > 0:
        # Asymmetric piecewise-linear curve from (0,0) to (1,0) scaled by 100
        curved_ok, curved_info = direct_geometric_check(
            d_seq, p_verts, a, b, v, w, placements, target_n,
            curve_int=[(0, 0), (30, 8), (70, -5), (100, 0)],
            curve_scale=100, grid_n=curved_grid,
        )
        stats["curved_geo"] = curved_info
        if not curved_ok:
            reasons.append(f"curved geometric check failed: {curved_info}")

    return len(reasons) == 0, reasons, stats


def main():
    print("=== Main Verification: Periodic 12-fold Tiling by the Spectre ===")
    ok, reasons, stats = verify_tiling(
        D_SEQ, A_VEC, B_VEC, V_VEC, W_VEC, K_MAT, PLACEMENTS, target_n=12,
        check_paper_vw=True, straight_grid=20, curved_grid=12,
    )
    print(f"Main verification passed: {ok}")
    if reasons:
        print("Failure reasons:", reasons)
    print(f"  Placements: {stats['num_placements']} distinct; basis det = {stats['basis_det']}")
    print(f"  Spectre corners = {stats['corners']}, symmetries = {stats['symmetries']}")
    print(f"  Exact 8*|S| in Z[sqrt(3)] = {stats['8_tile_area_Zsqrt3']} (|S| = 3 + 3*sqrt(3))")
    print(f"  Exact 4*det(v,w) in Z[sqrt(3)] = {stats['4_cell_area_Zsqrt3']} (det = 27/2*(1+sqrt(3)))")
    print(
        f"  Edge pairs: {stats['matched_pairs']} matched / {stats['total_edges']} total "
        f"(unmatched={stats['unmatched_edges']}, max |m|,|n|={stats['max_lambda_coord']})"
    )
    print(f"  Straight-edged exact grid check: {stats.get('straight_geo')}")
    print(f"  Curved 42-gon exact grid check:  {stats.get('curved_geo')}")

    # -----------------------------------------------------------------------
    # Negative controls: corrupted inputs MUST be rejected by verify_tiling
    # -----------------------------------------------------------------------
    print("\n=== Negative Controls ===")

    # Control 1: shift first placement (0, -2, 5) -> (0, -3, 5)
    # Still 54 distinct placements, same rotation histogram, same area ratio 12.
    corrupted_placements = list(PLACEMENTS)
    corrupted_placements[0] = (0, -3, 5)
    c1_ok, c1_reasons, c1_stats = verify_tiling(
        D_SEQ, A_VEC, B_VEC, V_VEC, W_VEC, K_MAT, corrupted_placements, target_n=12,
        check_paper_vw=True, straight_grid=6, curved_grid=0,
    )
    print(
        f"Control 1 (shifted placement): accepted={c1_ok}, "
        f"unmatched_edges={c1_stats.get('unmatched_edges')}, "
        f"geo={c1_stats.get('straight_geo')}"
    )

    # Control 2: shifted covering number target_n = 11 on uncorrupted data
    c2_ok, c2_reasons, _ = verify_tiling(
        D_SEQ, A_VEC, B_VEC, V_VEC, W_VEC, K_MAT, PLACEMENTS, target_n=11,
        check_paper_vw=True, straight_grid=6, curved_grid=0,
    )
    print(f"Control 2 (shifted target n=11): accepted={c2_ok}, reasons={c2_reasons}")

    # Control 3: corrupted matrix K (entry K[0][0] changed from -2 to -1)
    bad_K = ((-1, 3, 0, 1), (1, 2, 5, -5))
    c3_ok, c3_reasons, _ = verify_tiling(
        D_SEQ, A_VEC, B_VEC, V_VEC, W_VEC, bad_K, PLACEMENTS, target_n=12,
        check_paper_vw=True, straight_grid=0, curved_grid=0,
    )
    print(f"Control 3 (corrupted matrix K): accepted={c3_ok}, reasons={c3_reasons[:2]}")

    all_controls_rejected = (not c1_ok) and (not c2_ok) and (not c3_ok)
    control_str = "REJECTED" if all_controls_rejected else "ACCEPTED"
    result_str = "HOLDS" if ok else "FAILS"

    sg = stats.get("straight_geo", {})
    cg = stats.get("curved_geo", {})
    summary = {
        "result": result_str,
        "checked": (
            "Exact Z[zeta] basis det(a,b,v,w)=1 and ker(K)=Lambda; exact Z[sqrt(3)] "
            "Spectre closure, simplicity, area 3+3*sqrt(3), and asymmetry; distinctness "
            "of 54 Table 1 placements; exact cancellation of all 756 edges into 378 "
            "oppositely oriented pairs modulo Lambda with explicit lattice shifts; exact "
            "area ratio 54*|S|/det(v,w)=12; direct exact point-in-polygon coverage on "
            "20x20 grid (straight Spectre) and 12x12 grid (asymmetric 42-gon curved Spectre)"
        ),
        "not_checked": (
            "Lean 4 proof files not compiled; analytical Green's theorem step for "
            "general smooth curves not formally proved (only checked via exact algebraic "
            "edge cancellation and direct exact geometry on one piecewise-linear curved Spectre)"
        ),
        "control": control_str,
        "numbers": (
            f"placements={stats['num_placements']}, matched_edge_pairs={stats['matched_pairs']}/378, "
            f"unmatched_edges={stats['unmatched_edges']}, basis_det={stats['basis_det']}, "
            f"straight_grid_interior={sg.get('interior_tested')}/{20*20} counts={sg.get('counts_seen')}, "
            f"curved_grid_interior={cg.get('interior_tested')}/{12*12} counts={cg.get('counts_seen')}, "
            f"ctrl1_unmatched={c1_stats.get('unmatched_edges')} ctrl1_counts={c1_stats.get('straight_geo', {}).get('counts_seen')}"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
