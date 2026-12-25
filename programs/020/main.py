#!/usr/bin/env python3
"""Independent verification of:
1. Main finite claim (Proposition 1.3 / Section 3): 40-point configuration P in S^2
   has kappa_mod(P) = 4 and kappa_Z(P) = 5.
2. Appendix A finite rotating trine certificate (engine of Theorems 1.2 and 1.4):
   73 unit vectors in Q(c)^3, R in SO(3) of infinite order, R p_i = +/- p_r,
   18x18 propagation matrix M, order-8 recurrence for u_n, and direct F_d
   linear-algebra verification of forced label equality on B_2 and B_3.
3. Negative controls: corrupted 38-point subset P \\ {+/- h_0}, shifted bound
   claim on P, and corrupted rotation matrix / recurrence on Appendix A.
"""

from fractions import Fraction
import json
import math


# ============================================================================
# Part 1: Exact arithmetic in Q(omega) for the 40-point configuration P
# ============================================================================

class QOmega:
    """Exact element of Q(omega), omega = exp(2*pi*i/5), Phi_5(omega) = 0."""
    __slots__ = ("c",)

    def __init__(self, c0=0, c1=0, c2=0, c3=0):
        self.c = (Fraction(c0), Fraction(c1), Fraction(c2), Fraction(c3))

    @staticmethod
    def from_poly5(a):
        a4 = a[4]
        return QOmega(a[0] - a4, a[1] - a4, a[2] - a4, a[3] - a4)

    def __add__(self, other):
        if not isinstance(other, QOmega):
            other = QOmega(other)
        return QOmega(*(x + y for x, y in zip(self.c, other.c)))

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        if not isinstance(other, QOmega):
            other = QOmega(other)
        return QOmega(*(x - y for x, y in zip(self.c, other.c)))

    def __rsub__(self, other):
        return QOmega(other).__sub__(self)

    def __neg__(self):
        return QOmega(*(-x for x in self.c))

    def __mul__(self, other):
        if not isinstance(other, QOmega):
            f = Fraction(other)
            return QOmega(*(x * f for x in self.c))
        res = [Fraction(0)] * 5
        for i, a in enumerate(self.c):
            if a:
                for j, b in enumerate(other.c):
                    if b:
                        res[(i + j) % 5] += a * b
        return QOmega.from_poly5(res)

    def __rmul__(self, other):
        return self.__mul__(other)

    def conj(self):
        res = [Fraction(0)] * 5
        for i, a in enumerate(self.c):
            res[(5 - i) % 5] += a
        return QOmega.from_poly5(res)

    def __eq__(self, other):
        if not isinstance(other, QOmega):
            other = QOmega(other)
        return self.c == other.c

    def __hash__(self):
        return hash(self.c)

    def to_complex(self):
        ang = 2.0 * math.pi / 5.0
        w = complex(math.cos(ang), math.sin(ang))
        return sum(float(a) * (w ** i) for i, a in enumerate(self.c))


W = QOmega(0, 1, 0, 0)
W_POW = [QOmega(1)]
for _ in range(4):
    W_POW.append(W_POW[-1] * W)

SQRT5 = QOmega(1) + 2 * W_POW[1] + 2 * W_POW[4]
B_SQ = (QOmega(5) - SQRT5) * Fraction(1, 10)
C_SQ = (SQRT5 - QOmega(1)) * Fraction(1, 2)
INV_1_MINUS_W = QOmega(4, 3, 2, 1) * Fraction(1, 5)
INV_1_PLUS_W = -W_POW[1] - W_POW[3]

B_FLT = math.sqrt((5.0 - math.sqrt(5.0)) / 10.0)
C_FLT = math.sqrt((math.sqrt(5.0) - 1.0) / 2.0)


def p_add(u, v):
    return (u[0] + v[0], u[1] + v[1], u[2] + v[2])


def p_neg(u):
    return (-u[0], -u[1], -u[2])


def p_key(u):
    return (u[0].c, u[1], u[2])


def p_to_r3(u):
    zc = u[0].to_complex()
    return (zc.real, zc.imag, u[1] * B_FLT + u[2] * C_FLT)


def build_p40():
    """Construct the 40-point configuration P from Section 3.1."""
    # Verify exact algebraic identities for Q(omega), b^2, c^2
    assert W_POW[4] * W == QOmega(1) and W != QOmega(1)
    assert SQRT5 * SQRT5 == QOmega(5)
    assert (QOmega(1) - W) * INV_1_MINUS_W == QOmega(1)
    assert (QOmega(1) + W) * INV_1_PLUS_W == QOmega(1)
    assert B_SQ == QOmega(1) - INV_1_MINUS_W * INV_1_MINUS_W.conj()
    assert C_SQ == QOmega(1) - INV_1_PLUS_W * INV_1_PLUS_W.conj()
    # (c/b)^2 = sqrt(5) => (c/b)^4 = 5 (irrational, so b and c are Q-linearly independent)
    assert C_SQ == SQRT5 * B_SQ
    assert 0.0 < B_FLT < C_FLT < 2.0 * B_FLT

    base_20 = []
    for i in range(5):
        base_20.append((W_POW[i], 0, 0))                                           # h_i
    for i in range(5):
        base_20.append((W_POW[i] * INV_1_MINUS_W, 1, 0))                           # y_i
    for j in range(10):
        base_20.append((-(W_POW[j % 5] * INV_1_PLUS_W), 0, 1 if j % 2 == 0 else -1))  # x_j

    pts = base_20 + [p_neg(p) for p in base_20]
    return base_20, pts


def extract_pairs_and_triples(pts):
    """Independently verify S^2 membership, antipodal closure, and find ALL zero-sum triples."""
    pts_set = set(pts)
    if len(pts_set) != len(pts):
        raise ValueError("Duplicate points in configuration")
    for p in pts:
        if p[1] * p[2] != 0:
            raise ValueError("Unexpected mixed b,c height")
        norm_sq = p[0] * p[0].conj() + (p[1] * p[1]) * B_SQ + (p[2] * p[2]) * C_SQ
        if norm_sq != QOmega(1):
            raise ValueError("Point does not lie on S^2")
        np = p_neg(p)
        if np not in pts_set or np == p:
            raise ValueError("Set is not antipodally closed")

    # Canonical antipodal pairs
    pair_of = {}
    reps = []
    for p in sorted(pts, key=p_key):
        if p in pair_of:
            continue
        np = p_neg(p)
        idx = len(reps)
        reps.append(p)
        pair_of[p] = (idx, 1)
        pair_of[np] = (idx, -1)

    # Exact discovery of all zero-sum triples {u, v, w}
    pts_sorted = sorted(pts, key=p_key)
    zero_pt = (QOmega(0), 0, 0)
    signed_triples = set()
    for i in range(len(pts_sorted)):
        u = pts_sorted[i]
        for j in range(i + 1, len(pts_sorted)):
            v = pts_sorted[j]
            w = p_neg(p_add(u, v))
            if w in pts_set and w != u and w != v:
                assert p_add(p_add(u, v), w) == zero_pt
                signed_triples.add(frozenset((u, v, w)))

    # Floating-point brute-force cross-check over all C(n, 3) triples
    r3 = [p_to_r3(p) for p in pts_sorted]
    for x, y, z in r3:
        assert abs(math.sqrt(x * x + y * y + z * z) - 1.0) < 1e-13
    n = len(pts_sorted)
    for i in range(n):
        xi, yi, zi = r3[i]
        for j in range(i + 1, n):
            xij = xi + r3[j][0]
            yij = yi + r3[j][1]
            zij = zi + r3[j][2]
            for k in range(j + 1, n):
                err = math.sqrt(
                    (xij + r3[k][0]) ** 2 + (yij + r3[k][1]) ** 2 + (zij + r3[k][2]) ** 2
                )
                t = frozenset((pts_sorted[i], pts_sorted[j], pts_sorted[k]))
                if t in signed_triples:
                    assert err < 1e-12, f"Exact triple failed float check: {err}"
                else:
                    assert err > 1e-3, f"Near-zero non-triple detected: {err}"

    # Deduplicate up to simultaneous negation
    canon_triples = []
    seen = set()
    for t in signed_triples:
        if t in seen:
            continue
        nt = frozenset(p_neg(p) for p in t)
        seen.add(t)
        seen.add(nt)
        canon_triples.append(tuple(sorted(t, key=p_key)))

    equations = []
    for u, v, w in canon_triples:
        eq = (pair_of[u], pair_of[v], pair_of[w])
        assert len({eq[0][0], eq[1][0], eq[2][0]}) == 3
        equations.append(eq)

    return reps, pair_of, signed_triples, equations


def solve_mod(n_pairs, equations, m):
    """Exact backtracking + unit propagation for compatible nowhere-zero Z/mZ-labelling."""
    if m < 2:
        return None
    adj = [[] for _ in range(n_pairs)]
    for ei, eq in enumerate(equations):
        for v, _ in eq:
            adj[v].append(ei)
    deg = [len(adj[v]) for v in range(n_pairs)]
    assign = [0] * n_pairs

    def backtrack(assigned_count):
        if assigned_count == n_pairs:
            return list(assign)
        best_v = -1
        best_score = (-1, -1)
        for v in range(n_pairs):
            if assign[v] != 0:
                continue
            active = 0
            for ei in adj[v]:
                eq = equations[ei]
                cnt = (assign[eq[0][0]] != 0) + (assign[eq[1][0]] != 0) + (assign[eq[2][0]] != 0)
                if cnt == 1:
                    active = 1
                    break
            score = (active, deg[v])
            if score > best_score:
                best_score = score
                best_v = v

        for val in range(1, m):
            trail = [best_v]
            assign[best_v] = val
            queue = [best_v]
            ok = True
            qi = 0
            while qi < len(queue) and ok:
                u = queue[qi]
                qi += 1
                for ei in adj[u]:
                    (a, sa), (b, sb), (c, sc) = equations[ei]
                    va, vb, vc = assign[a], assign[b], assign[c]
                    zeros = (va == 0) + (vb == 0) + (vc == 0)
                    if zeros == 0:
                        if (sa * va + sb * vb + sc * vc) % m != 0:
                            ok = False
                            break
                    elif zeros == 1:
                        if va == 0:
                            forced = (-sa * (sb * vb + sc * vc)) % m
                            target = a
                        elif vb == 0:
                            forced = (-sb * (sa * va + sc * vc)) % m
                            target = b
                        else:
                            forced = (-sc * (sa * va + sb * vb)) % m
                            target = c
                        if forced == 0:
                            ok = False
                            break
                        assign[target] = forced
                        trail.append(target)
                        queue.append(target)
            if ok:
                res = backtrack(assigned_count + len(trail))
                if res is not None:
                    return res
            for v in trail:
                assign[v] = 0
        return None

    return backtrack(0)


def solve_int(n_pairs, equations, k):
    """Exact backtracking + unit propagation for compatible nowhere-zero k-labelling."""
    if k < 2:
        return None
    adj = [[] for _ in range(n_pairs)]
    for ei, eq in enumerate(equations):
        for v, _ in eq:
            adj[v].append(ei)
    deg = [len(adj[v]) for v in range(n_pairs)]
    assign = [0] * n_pairs
    domain = [val for d in range(1, k) for val in (d, -d)]

    def backtrack(assigned_count):
        if assigned_count == n_pairs:
            return list(assign)
        best_v = -1
        best_score = (-1, -1)
        for v in range(n_pairs):
            if assign[v] != 0:
                continue
            active = 0
            for ei in adj[v]:
                eq = equations[ei]
                cnt = (assign[eq[0][0]] != 0) + (assign[eq[1][0]] != 0) + (assign[eq[2][0]] != 0)
                if cnt == 1:
                    active = 1
                    break
            score = (active, deg[v])
            if score > best_score:
                best_score = score
                best_v = v

        for val in domain:
            trail = [best_v]
            assign[best_v] = val
            queue = [best_v]
            ok = True
            qi = 0
            while qi < len(queue) and ok:
                u = queue[qi]
                qi += 1
                for ei in adj[u]:
                    (a, sa), (b, sb), (c, sc) = equations[ei]
                    va, vb, vc = assign[a], assign[b], assign[c]
                    zeros = (va == 0) + (vb == 0) + (vc == 0)
                    if zeros == 0:
                        if sa * va + sb * vb + sc * vc != 0:
                            ok = False
                            break
                    elif zeros == 1:
                        if va == 0:
                            forced = -sa * (sb * vb + sc * vc)
                            target = a
                        elif vb == 0:
                            forced = -sb * (sa * va + sc * vc)
                            target = b
                        else:
                            forced = -sc * (sa * va + sb * vb)
                            target = c
                        if forced == 0 or abs(forced) >= k:
                            ok = False
                            break
                        assign[target] = forced
                        trail.append(target)
                        queue.append(target)
            if ok:
                res = backtrack(assigned_count + len(trail))
                if res is not None:
                    return res
            for v in trail:
                assign[v] = 0
        return None

    return backtrack(0)


def verify_labelling_on_points(pts, signed_triples, q_map, mode, bound):
    """Independently verify oddness, nowhere-zero, bounds, and all zero-sum triples."""
    for p in pts:
        if p not in q_map:
            return False
        v = q_map[p]
        vn = q_map[p_neg(p)]
        if mode == "mod":
            if v % bound == 0:
                return False
            if (v + vn) % bound != 0:
                return False
        else:
            if not (1 <= abs(v) <= bound - 1):
                return False
            if v + vn != 0:
                return False
    for t in signed_triples:
        s = sum(q_map[p] for p in t)
        if mode == "mod":
            if s % bound != 0:
                return False
        else:
            if s != 0:
                return False
    return True


def check_configuration_minima(pts, expected_kmod, expected_kz, max_search=8):
    """Unified checker: compute kappa_mod and kappa_Z from scratch and compare."""
    reps, pair_of, signed_triples, equations = extract_pairs_and_triples(pts)
    n_pairs = len(reps)

    kmod = None
    mod_witness = None
    for m in range(2, max_search + 1):
        sol = solve_mod(n_pairs, equations, m)
        if sol is not None:
            q_map = {p: (s * sol[idx]) % m for p, (idx, s) in pair_of.items()}
            assert verify_labelling_on_points(pts, signed_triples, q_map, "mod", m)
            kmod = m
            mod_witness = q_map
            break

    kz = None
    int_witness = None
    for k in range(2, max_search + 1):
        sol = solve_int(n_pairs, equations, k)
        if sol is not None:
            q_map = {p: s * sol[idx] for p, (idx, s) in pair_of.items()}
            assert verify_labelling_on_points(pts, signed_triples, q_map, "int", k)
            kz = k
            int_witness = q_map
            break

    passed = (kmod == expected_kmod) and (kz == expected_kz)
    return {
        "passed": passed,
        "n_points": len(pts),
        "n_triples_mod_sign": len(equations),
        "kmod": kmod,
        "kz": kz,
        "signed_triples": signed_triples,
    }


# ============================================================================
# Part 2: Exact arithmetic in Z[c]/(c^4 + 2c^2 - 2) for Appendix A certificate
# ============================================================================

C_REAL = math.sqrt(math.sqrt(3.0) - 1.0)


def zc_add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def zc_sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3])


def zc_neg(a):
    return (-a[0], -a[1], -a[2], -a[3])


def zc_mul(a, b):
    r = [0] * 7
    for i in range(4):
        ai = a[i]
        if ai:
            for j in range(4):
                bj = b[j]
                if bj:
                    r[i + j] += ai * bj
    # c^4 = 2 - 2c^2, c^5 = 2c - 2c^3, c^6 = -4 + 6c^2
    return (
        r[0] + 2 * r[4] - 4 * r[6],
        r[1] + 2 * r[5],
        r[2] - 2 * r[4] + 6 * r[6],
        r[3] - 2 * r[5],
    )


def zc_to_float(a):
    return a[0] + a[1] * C_REAL + a[2] * (C_REAL ** 2) + a[3] * (C_REAL ** 3)


def v_add(u, v):
    return (zc_add(u[0], v[0]), zc_add(u[1], v[1]), zc_add(u[2], v[2]))


def v_sub(u, v):
    return (zc_sub(u[0], v[0]), zc_sub(u[1], v[1]), zc_sub(u[2], v[2]))


def v_neg(u):
    return (zc_neg(u[0]), zc_neg(u[1]), zc_neg(u[2]))


def v_dot(u, v):
    return zc_add(zc_add(zc_mul(u[0], v[0]), zc_mul(u[1], v[1])), zc_mul(u[2], v[2]))


def mat_vec(A, v):
    return tuple(v_dot(A[i], v) for i in range(3))


def mat_mul(A, B):
    BT = tuple(tuple(B[r][c] for r in range(3)) for c in range(3))
    return tuple(tuple(v_dot(A[r], BT[c]) for c in range(3)) for r in range(3))


def mat_det(A):
    t0 = zc_mul(A[0][0], zc_sub(zc_mul(A[1][1], A[2][2]), zc_mul(A[1][2], A[2][1])))
    t1 = zc_mul(A[0][1], zc_sub(zc_mul(A[1][0], A[2][2]), zc_mul(A[1][2], A[2][0])))
    t2 = zc_mul(A[0][2], zc_sub(zc_mul(A[1][0], A[2][1]), zc_mul(A[1][1], A[2][0])))
    return zc_add(zc_sub(t0, t1), t2)


def canonicalize_zc_vec(v):
    for comp in v:
        for coef in comp:
            if coef > 0:
                return v, 1
            if coef < 0:
                return v_neg(v), -1
    raise ValueError("Zero vector cannot be canonicalized")


# Appendix A data (Table 2, 55 signed sums, R, rotation map, recurrence)
INIT_TABLE = [
    (0, 1,   ((0, 0, 0, 0),  (3, 0, 0, 0),   (3, 0, 3, 0))),
    (2, 3,   ((0, 0, 0, 6),  (-6, 0, 6, 0),  (0, 0, 6, 0))),
    (4, 5,   ((0, 2, 0, 2),  (-4, 0, -1, 0), (0, 0, 3, 0))),
    (6, 9,   ((0, 4, 0, -2), (-3, 0, -3, 0), (5, 0, -4, 0))),
    (7, 8,   ((0, 4, 0, -2), (-2, 0, -2, 0), (0, 0, -6, 0))),
    (10, 11, ((0, 4, 0, 4),  (-3, 0, 3, 0),  (-1, 0, 2, 0))),
    (12, 14, ((0, 6, 0, -6), (3, 0, -12, 0), (3, 0, -3, 0))),
    (13, 15, ((0, 6, 0, -6), (3, 0, -9, 0),  (9, 0, -6, 0))),
    (16, 17, ((0, 6, 0, 0),  (3, 0, -3, 0),  (3, 0, 0, 0))),
]

SIGNED_SUMS = [
    (18, 2, 0, -1),   (19, 3, 1, -1),   (20, 12, 2, -1),  (21, 14, 3, -1),
    (22, 16, 4, -1),  (23, 17, 5, -1),  (24, 13, 18, -1), (25, 15, 19, -1),
    (26, 22, 7, 1),   (27, 22, 18, 1),  (28, 23, 8, 1),   (29, 23, 19, 1),
    (30, 24, 11, 1),  (31, 24, 15, 1),  (32, 25, 10, 1),  (33, 25, 13, 1),
    (34, 26, 13, 1),  (35, 27, 20, 1),  (36, 28, 15, 1),  (37, 29, 21, 1),
    (38, 31, 3, -1),  (39, 33, 2, -1),  (40, 34, 19, -1), (41, 35, 4, -1),
    (42, 36, 18, -1), (43, 37, 5, -1),  (44, 38, 17, 1),  (45, 38, 28, 1),
    (46, 39, 26, 1),  (47, 40, 7, 1),   (48, 41, 3, -1),  (49, 42, 8, 1),
    (50, 43, 2, -1),  (51, 44, 41, 1),  (52, 44, 43, 1),  (53, 47, 15, 1),
    (54, 48, 34, 1),  (55, 49, 13, 1),  (56, 50, 36, 1),  (57, 53, 32, -1),
    (58, 54, 46, 1),  (59, 54, 51, 1),  (60, 55, 30, -1), (61, 56, 45, 1),
    (62, 56, 52, 1),  (63, 57, 6, -1),  (64, 58, 2, 1),   (65, 58, 44, 1),
    (66, 59, 39, 1),  (67, 60, 9, -1),  (68, 61, 3, 1),   (69, 61, 44, 1),
    (70, 62, 38, 1),  (71, 64, 57, -1), (72, 68, 60, -1),
]

R_MAT = (
    ((1, 0, -2, 0), (0, 0, 0, -1), (0, 0, 0, -1)),
    ((0, 0, 0, 1),  (1, 0, -1, 0), (0, 0, -1, 0)),
    ((0, 0, 0, 1),  (0, 0, -1, 0), (1, 0, -1, 0)),
)

ROT_MAP = [
    (17, -1), (16, -1), (59, -1),
    (62, -1), (63, -1), (67, -1),
    (52, 1),  (71, 1),  (72, 1),
    (51, 1),  (56, -1), (54, -1),
    (69, 1),  (70, 1),  (65, 1),
    (66, 1),  (38, 1),  (39, 1),
]

REC_COEFFS = [2, -21, -57, -45, 11, 57, 45, 9]


def find_collision_mod(M, d, max_steps=10000):
    n = len(M)
    u = [0] * n
    u[0] = 1 % d
    seen = {tuple(u): 0}
    for j in range(1, max_steps + 1):
        u_next = [0] * n
        for k in range(n):
            uk = u[k]
            if uk:
                row = M[k]
                for col in range(n):
                    u_next[col] = (u_next[col] + uk * row[col]) % d
        u = u_next
        t = tuple(u)
        if t in seen:
            return seen[t], j
        seen[t] = j
    return None


def sparse_fp_insert(pivots, row, p):
    while row:
        c = max(row)
        if c in pivots:
            factor = row[c]
            for k, val in pivots[c].items():
                nv = (row.get(k, 0) - factor * val) % p
                if nv:
                    row[k] = nv
                elif k in row:
                    del row[k]
        else:
            inv = pow(row[c], -1, p)
            pivots[c] = {k: (val * inv) % p for k, val in row.items()}
            return


def sparse_fp_in_span(pivots, row, p):
    row = dict(row)
    while row:
        c = max(row)
        if c not in pivots:
            return False
        factor = row[c]
        for k, val in pivots[c].items():
            nv = (row.get(k, 0) - factor * val) % p
            if nv:
                row[k] = nv
            elif k in row:
                del row[k]
    return True


def check_trine_certificate(init_table, signed_sums, r_mat, rot_map, rec_coeffs):
    """Independently verify every claim of Appendix A and B_2, B_3 forced equalities."""
    # Verify defining relation c^4 = 2 - 2c^2
    c = (0, 1, 0, 0)
    c2 = zc_mul(c, c)
    if zc_mul(c2, c2) != (2, 0, -2, 0):
        return {"passed": False, "reason": "field relation failed"}

    # Build 6*p_0 .. 6*p_17
    vecs = [None] * 73
    for i, j, (x, y, z) in init_table:
        vecs[i] = (x, y, z)
        vecs[j] = (x, z, y)
    if any(vecs[k] is None for k in range(18)):
        return {"passed": False, "reason": "missing initial vectors"}

    # Build 6*p_18 .. 6*p_72
    for r, i, j, eps in signed_sums:
        if not (0 <= i < r and 0 <= j < r):
            return {"passed": False, "reason": f"bad index order at p_{r}"}
        vecs[r] = v_add(vecs[i], vecs[j]) if eps == 1 else v_sub(vecs[i], vecs[j])
    if any(v is None for v in vecs):
        return {"passed": False, "reason": "missing derived vectors"}

    # Check all 73 vectors lie on S^2 (||6*p_r||^2 = 36)
    norm36 = (36, 0, 0, 0)
    for r, v in enumerate(vecs):
        if v_dot(v, v) != norm36:
            return {"passed": False, "reason": f"p_{r} not unit vector"}

    # Check each of the 55 signed sums yields 3 distinct vectors summing to 0
    zero_v = ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))
    for r, i, j, eps in signed_sums:
        a = vecs[i]
        b = vecs[j] if eps == 1 else v_neg(vecs[j])
        c_vec = v_neg(vecs[r])
        if a == b or a == c_vec or b == c_vec:
            return {"passed": False, "reason": f"degenerate triple at p_{r}"}
        if v_add(v_add(a, b), c_vec) != zero_v:
            return {"passed": False, "reason": f"triple sum nonzero at p_{r}"}

    # Verify R in SO(3), axis (0,1,-1), trace 3 - 4s = 7 - 4*sqrt(3)
    rT = tuple(tuple(r_mat[row][col] for row in range(3)) for col in range(3))
    eye = (
        ((1, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)),
        ((0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 0)),
        ((0, 0, 0, 0), (0, 0, 0, 0), (1, 0, 0, 0)),
    )
    if mat_mul(rT, r_mat) != eye:
        return {"passed": False, "reason": "R^T R != I"}
    if mat_det(r_mat) != (1, 0, 0, 0):
        return {"passed": False, "reason": "det(R) != 1"}
    tr_r = zc_add(zc_add(r_mat[0][0], r_mat[1][1]), r_mat[2][2])
    if tr_r != (3, 0, -4, 0):
        return {"passed": False, "reason": "trace(R) != 3 - 4s"}
    # Galois conjugate of 7 - 4*sqrt(3) is 7 + 4*sqrt(3) > 3 (since 7 + 4*sqrt(3) > 7 > 3)
    axis = ((0, 0, 0, 0), (1, 0, 0, 0), (-1, 0, 0, 0))
    if mat_vec(r_mat, axis) != axis:
        return {"passed": False, "reason": "R does not fix (0,1,-1)"}
    if v_dot(vecs[0], axis) == (0, 0, 0, 0):
        return {"passed": False, "reason": "p_0 orthogonal to axis"}
    # Check p_0 not parallel to axis: 2 * <6p_0, axis>^2 != 36 * 2^2? Just check cross != 0
    p0_y, p0_z = vecs[0][1], vecs[0][2]
    if zc_add(p0_y, p0_z) == (0, 0, 0, 0):
        return {"passed": False, "reason": "p_0 parallel to axis"}

    # Verify all 18 identities R p_i = +/- p_r
    for i, (r_idx, sign) in enumerate(rot_map):
        lhs = mat_vec(r_mat, vecs[i])
        rhs = vecs[r_idx] if sign == 1 else v_neg(vecs[r_idx])
        if lhs != rhs:
            return {"passed": False, "reason": f"R p_{i} mismatch"}

    # Build 18x18 propagation matrix M
    rows = [[1 if k == i else 0 for k in range(18)] for i in range(18)] + [None] * 55
    for r, i, j, eps in signed_sums:
        rows[r] = [rows[i][k] + eps * rows[j][k] for k in range(18)]
    M = []
    for i, (r_idx, sign) in enumerate(rot_map):
        M.append([sign * val for val in rows[r_idx]])

    # Compute u_0 .. u_8 and verify recurrence
    u_list = [[1 if k == 0 else 0 for k in range(18)]]
    for _ in range(8):
        prev = u_list[-1]
        nxt = [sum(prev[k] * M[k][col] for k in range(18)) for col in range(18)]
        u_list.append(nxt)
    rhs_u8 = [
        sum(rec_coeffs[t] * u_list[t][col] for t in range(8))
        for col in range(18)
    ]
    if u_list[8] != rhs_u8:
        return {"passed": False, "reason": "order-8 recurrence failed"}

    # Direct F_d linear-algebra check on explicit B_d for d = 2, 3
    bd_stats = {}
    for d in (2, 3):
        coll = find_collision_mod(M, d, max_steps=5000)
        if coll is None:
            return {"passed": False, "reason": f"no collision found mod {d}"}
        ci, cj = coll
        # Generate R^t (6*p_r) for t = 0..cj-1
        cur_block = list(vecs)
        col_of = {}
        pivots = {}
        p0_orbit = [vecs[0]]
        for t in range(cj):
            # Register vectors and insert 55 zero-sum triple equations for block t
            for r, a_idx, b_idx, eps in signed_sums:
                ca, sa = canonicalize_zc_vec(cur_block[a_idx])
                cb, sb = canonicalize_zc_vec(cur_block[b_idx])
                cr, sr = canonicalize_zc_vec(cur_block[r])
                for cv in (ca, cb, cr):
                    if cv not in col_of:
                        col_of[cv] = len(col_of)
                eq_row = {}
                for col, coeff in (
                    (col_of[ca], sa),
                    (col_of[cb], eps * sb),
                    (col_of[cr], -sr),
                ):
                    nv = (eq_row.get(col, 0) + coeff) % d
                    if nv:
                        eq_row[col] = nv
                    elif col in eq_row:
                        del eq_row[col]
                sparse_fp_insert(pivots, eq_row, d)
            next_block = [mat_vec(r_mat, v) for v in cur_block]
            p0_orbit.append(next_block[0])
            cur_block = next_block

        # Verify R^ci p_0 and R^cj p_0 are neither equal nor antipodal
        vi, si = canonicalize_zc_vec(p0_orbit[ci])
        vj, sj = canonicalize_zc_vec(p0_orbit[cj])
        if vi == vj:
            return {"passed": False, "reason": f"R^{ci}p_0 == +/- R^{cj}p_0"}
        if vi not in col_of or vj not in col_of:
            return {"passed": False, "reason": f"orbit point missing from B_{d}"}
        target = {}
        target[col_of[vi]] = si % d
        target[col_of[vj]] = (-sj) % d
        target = {k: v for k, v in target.items() if v != 0}
        if not sparse_fp_in_span(pivots, target, d):
            return {"passed": False, "reason": f"forced equality failed on B_{d}"}

        # Verify angle theta in (0, pi) and equatorial chain parameter N
        cos_th = max(-1.0, min(1.0, zc_to_float(v_dot(p0_orbit[ci], p0_orbit[cj])) / 36.0))
        theta = math.acos(cos_th)
        min_ang = min(theta, math.pi - theta)
        N_chain = 2
        while 2.0 * math.pi / (3.0 * N_chain) >= 2.0 * min_ang:
            N_chain += 2
        t_param = math.cos(theta) / math.cos(math.pi / (3.0 * N_chain))
        if not (abs(t_param) < 1.0 - 1e-9):
            return {"passed": False, "reason": f"invalid bridge parameter t for B_{d}"}

        bd_stats[d] = {
            "i": ci,
            "j": cj,
            "n_pairs": len(col_of),
            "theta_deg": round(math.degrees(theta), 4),
            "N_even": N_chain,
        }

    return {"passed": True, "bd_stats": bd_stats}


def main():
    # --- 1. Main finite claim: 40-point configuration P ---
    base_20, pts_40 = build_p40()
    res_p40 = check_configuration_minima(pts_40, expected_kmod=4, expected_kz=5)

    # Also verify the explicit witnesses printed in Table 1 of the paper
    h_mod4 = [1, 2, 2, 2, 1]
    y_mod4 = [2, 1, 3, 1, 3]
    x_mod4 = [2, 1, 1, 1, 1] * 2
    vals_mod4 = h_mod4 + y_mod4 + x_mod4
    q_tab_mod4 = {}
    for p, val in zip(base_20, vals_mod4):
        q_tab_mod4[p] = val % 4
        q_tab_mod4[p_neg(p)] = (-val) % 4
    tab_mod4_ok = verify_labelling_on_points(
        pts_40, res_p40["signed_triples"], q_tab_mod4, "mod", 4
    )

    h_int = [1, 1, 3, -3, -2]
    y_int = [4, 3, 2, -1, 2]
    x_int = [-2, 1, -2, -1, 4] * 2
    vals_int = h_int + y_int + x_int
    q_tab_int = {}
    for p, val in zip(base_20, vals_int):
        q_tab_int[p] = val
        q_tab_int[p_neg(p)] = -val
    tab_int_ok = verify_labelling_on_points(
        pts_40, res_p40["signed_triples"], q_tab_int, "int", 5
    )

    main_holds = (
        res_p40["passed"]
        and res_p40["n_points"] == 40
        and res_p40["n_triples_mod_sign"] == 15
        and tab_mod4_ok
        and tab_int_ok
    )

    # --- 2. Appendix A finite rotating trine certificate ---
    res_trine = check_trine_certificate(
        INIT_TABLE, SIGNED_SUMS, R_MAT, ROT_MAP, REC_COEFFS
    )
    trine_holds = res_trine["passed"]

    # --- 3. Negative controls (exact same checking procedures, must reject) ---
    # Control A: corrupted 38-point subset P \ {+/- h_0} tested for (4, 5)
    h0 = base_20[0]
    pts_38 = [p for p in pts_40 if p != h0 and p != p_neg(h0)]
    ctrl_corrupt_p = check_configuration_minima(pts_38, expected_kmod=4, expected_kz=5)

    # Control B: shifted target value kappa_Z(P) = 4 on unmodified P
    ctrl_shifted_p = check_configuration_minima(pts_40, expected_kmod=4, expected_kz=4)

    # Control C: corrupted rotation matrix R (flip sign of R[0][1]) in Appendix A
    r_bad = (
        (R_MAT[0][0], zc_neg(R_MAT[0][1]), R_MAT[0][2]),
        R_MAT[1],
        R_MAT[2],
    )
    ctrl_corrupt_r = check_trine_certificate(
        INIT_TABLE, SIGNED_SUMS, r_bad, ROT_MAP, REC_COEFFS
    )

    # Control D: corrupted recurrence coefficient (2 -> 3) in Appendix A
    rec_bad = [3] + REC_COEFFS[1:]
    ctrl_corrupt_rec = check_trine_certificate(
        INIT_TABLE, SIGNED_SUMS, R_MAT, ROT_MAP, rec_bad
    )

    all_controls_rejected = (
        (not ctrl_corrupt_p["passed"])
        and (not ctrl_shifted_p["passed"])
        and (not ctrl_corrupt_r["passed"])
        and (not ctrl_corrupt_rec["passed"])
    )

    print(
        f"P40 check: passed={res_p40['passed']}, |P|={res_p40['n_points']}, "
        f"triples={res_p40['n_triples_mod_sign']}, kmod={res_p40['kmod']}, kz={res_p40['kz']}, "
        f"table1_mod4={tab_mod4_ok}, table1_int5={tab_int_ok}"
    )
    print(f"Appendix A trine certificate: passed={trine_holds}, details={res_trine}")
    print(
        f"Negative controls: corrupt_P38_rejected={not ctrl_corrupt_p['passed']} "
        f"(kmod={ctrl_corrupt_p['kmod']}, kz={ctrl_corrupt_p['kz']}), "
        f"shifted_P40_rejected={not ctrl_shifted_p['passed']}, "
        f"corrupt_R_rejected={not ctrl_corrupt_r['passed']}, "
        f"corrupt_rec_rejected={not ctrl_corrupt_rec['passed']}"
    )

    b2 = res_trine.get("bd_stats", {}).get(2, {})
    b3 = res_trine.get("bd_stats", {}).get(3, {})
    numbers = (
        f"|P|={res_p40['n_points']}, triples_mod_sign={res_p40['n_triples_mod_sign']}, "
        f"kmod(P)={res_p40['kmod']}, kZ(P)={res_p40['kz']}; "
        f"corrupt_P38: kmod={ctrl_corrupt_p['kmod']}, kZ={ctrl_corrupt_p['kz']}; "
        f"trine_vectors=73, signed_sums=55, "
        f"B2:(i={b2.get('i')},j={b2.get('j')},pairs={b2.get('n_pairs')},N={b2.get('N_even')}), "
        f"B3:(i={b3.get('i')},j={b3.get('j')},pairs={b3.get('n_pairs')},N={b3.get('N_even')})"
    )

    summary = {
        "result": "HOLDS" if (main_holds and trine_holds) else "FAILS",
        "checked": (
            "Exact algebraic construction of 40-point set P in Q(omega) x (Qb+Qc), "
            "all C(40,3) triples (exact + float cross-check), exhaustive search for "
            "kappa_mod(P)=4 and kappa_Z(P)=5, Table 1 witnesses; plus exact Z[c]/(c^4+2c^2-2) "
            "verification of all 73 Appendix A vectors, R in SO(3), 18x18 matrix M, "
            "order-8 recurrence, and F_2/F_3 Gaussian elimination on B_2 and B_3"
        ),
        "not_checked": (
            "General infinite families X_k (all k>=2) and A_n (all n>=0) beyond the exact "
            "Appendix A rotation certificate and explicit B_2, B_3 checks; isometric "
            "embedding of P in the external 50-point file from [Ul26]"
        ),
        "control": "REJECTED" if all_controls_rejected else "ACCEPTED",
        "numbers": numbers,
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
