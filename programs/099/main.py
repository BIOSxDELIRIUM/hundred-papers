#!/usr/bin/env python3
"""
Independent replication and rigorous verification of the finite computational claims in:
"Hyperbolic Coxeter Realizations of Chiseled Secondary Polytopes"

No external certificates, author code, or SciPy imports are used (Python 3.11 stdlib + NumPy).
Everything is constructed and verified from the mathematical definitions in the paper:
  1. Exact integer/rational secondary polytope and chiseled polytope construction (with fast
     exact Gale-diagram chamber-complex search to recover the Interior n=7 model).
  2. Exact Andreev (m0)-(m5) and prismatic 3-/4-circuit checks (both Kolpakov and RHD definitions).
  3. Exact Steinberg growth series, mod-p irreducibility, and exact rational Rouche
     root isolation (growth rate in (42, 128), non-Salem, non-Pisot).
  4. Thurston-Andreev circle packing solver -> upper half-space -> Lorentz normals
     -> float64 Newton polish -> high-precision dyadic quasi-Newton refinement.
  5. Rigorous outward-rounded 2^-384 interval arithmetic:
       - Banach contraction certificate ||I - Y DP(X)||_inf <= q < 1, delta + q*r < r
       - Strict geometric margins (GJK-guided positive spanning normals certified in interval
         arithmetic, independent solving triples, nonincident slacks < 0, finite/ideal
         vertex certification, distinct vertices, noncollinear facets, interior origin)
       - Exact boundary-flux Lobachevsky covolume enclosure checked against Table 2
         (with positive controls: regular ideal tetrahedron 3*Lambda(pi/3) and
         regular ideal octahedron 8*Lambda(pi/4))
       - Certified non-integral cyclic product (2 G_ij)^2 matching Table 1
  6. Five deliberately corrupted negative controls (all must be rejected).
"""

import itertools
import json
import math
import random
from collections import deque
from fractions import Fraction

import numpy as np

# ==============================================================================
# 0. Targets printed in the paper (Tables 1 & 2, Section 2, Theorem 3.4, Prop 3.5)
# ==============================================================================

TARGETS = {
    "Hexagon": {
        "fvec": (72, 114, 44),
        "ideal_finite": (48, 24),
        "p4": 9,
        "growth_coeffs": (40, 87, 99, 76, 47),
        "growth_rate_str": "42.1222459",
        "mod_p": 5,
        "covol_centre_str": "81.866702010606457764303775533738",
        "cyclic_bounds": (162, 163),
    },
    "Moment n=7": {
        "fvec": (120, 198, 80),
        "ideal_finite": (72, 48),
        "p4": 9,
        "growth_coeffs": (76, 135, 171, 112, 71),
        "growth_rate_str": "77.7645271",
        "mod_p": 5,
        "covol_centre_str": "145.039353421396973270672841680102",
        "cyclic_bounds": (347, 348),
    },
    "Sphere n=7": {
        "fvec": (120, 198, 80),
        "ideal_finite": (72, 48),
        "p4": 9,
        "growth_coeffs": (76, 135, 171, 112, 71),
        "growth_rate_str": "77.7645271",
        "mod_p": 5,
        "covol_centre_str": "145.039353421396973270672841680102",
        "cyclic_bounds": (347, 348),
    },
    "Interior n=7": {
        "fvec": (128, 214, 88),
        "ideal_finite": (80, 48),
        "p4": 9,
        "growth_coeffs": (84, 143, 187, 120, 79),
        "growth_rate_str": "85.6943777",
        "mod_p": 5,
        "covol_centre_str": "159.015738349617364348081367686096",
        "cyclic_bounds": (14150, 14151),
    },
    "C(8,4)": {
        "fvec": (184, 312, 130),
        "ideal_finite": (104, 80),
        "p4": 8,
        "growth_coeffs": (126, 197, 269, 158, 103),
        "growth_rate_str": "127.5609677",
        "mod_p": 7,
        "covol_centre_str": "231.436070515585680237631311966751",
        "cyclic_bounds": (11363, 11364),
    },
}

COVOL_TOL = Fraction(6, 10**31)

# ==============================================================================
# 1. Exact Outward-Rounded Fixed-Point Interval Arithmetic on 2^-384 Z
# ==============================================================================

SHIFT = 384
UNIT = 1 << SHIFT


def _fdiv(num: int, den: int) -> int:
    if den < 0:
        num, den = -num, -den
    return num // den


def _cdiv(num: int, den: int) -> int:
    if den < 0:
        num, den = -num, -den
    return -((-num) // den)


def iv_from_int(n: int):
    v = n << SHIFT
    return (v, v)


def iv_from_frac(f: Fraction):
    return (_fdiv(f.numerator << SHIFT, f.denominator), _cdiv(f.numerator << SHIFT, f.denominator))


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    p0 = a[0] * b[0]
    p1 = a[0] * b[1]
    p2 = a[1] * b[0]
    p3 = a[1] * b[1]
    lo = min(p0, p1, p2, p3) >> SHIFT
    hi = -((-max(p0, p1, p2, p3)) >> SHIFT)
    return (lo, hi)


def iv_sqr(a):
    if a[0] >= 0:
        return ((a[0] * a[0]) >> SHIFT, -((-(a[1] * a[1])) >> SHIFT))
    if a[1] <= 0:
        return ((a[1] * a[1]) >> SHIFT, -((-(a[0] * a[0])) >> SHIFT))
    m = max(-a[0], a[1])
    return (0, -((-(m * m)) >> SHIFT))


def iv_div(a, b):
    if b[0] <= 0 <= b[1]:
        raise ZeroDivisionError("Interval division by zero")
    q_lo = []
    q_hi = []
    for num in (a[0], a[1]):
        num_s = num << SHIFT
        for den in (b[0], b[1]):
            q_lo.append(_fdiv(num_s, den))
            q_hi.append(_cdiv(num_s, den))
    return (min(q_lo), max(q_hi))


def iv_sqrt(a):
    if a[0] < 0:
        raise ValueError(f"Interval sqrt of negative: {a}")
    lo = math.isqrt(a[0] << SHIFT)
    t = a[1] << SHIFT
    hi = math.isqrt(t)
    if hi * hi < t:
        hi += 1
    return (lo, hi)


def iv_abs(a):
    if a[0] >= 0:
        return a
    if a[1] <= 0:
        return (-a[1], -a[0])
    return (0, max(-a[0], a[1]))


def iv_to_frac_bounds(a):
    return (Fraction(a[0], UNIT), Fraction(a[1], UNIT))


def iv_str_decimal(a, digits=36):
    scale = 10**digits
    lo_d = (a[0] * scale) // UNIT
    hi_d = -((-(a[1] * scale)) // UNIT)

    def fmt(val):
        neg = val < 0
        val = abs(val)
        ip = val // scale
        fp = val % scale
        return ("-" if neg else "") + f"{ip}.{fp:0{digits}d}"

    return fmt(lo_d), fmt(hi_d)


def _atan_small_pt(x_iv, terms=75):
    """Outward-rounded arctan(x) for 0 <= x <= 0.12 using alternating series."""
    if x_iv[0] < 0:
        raise ValueError("Expected non-negative x in _atan_small_pt")
    x2 = iv_sqr(x_iv)
    pow_x = x_iv
    acc = (0, 0)
    for j in range(terms):
        denom = 2 * j + 1
        term = (_fdiv(pow_x[0], denom), _cdiv(pow_x[1], denom))
        if j % 2 == 0:
            acc = iv_add(acc, term)
        else:
            acc = iv_sub(acc, term)
        pow_x = iv_mul(pow_x, x2)
    rem_hi = _cdiv(pow_x[1], 2 * terms + 1)
    return (acc[0] - rem_hi, acc[1] + rem_hi)


def _atan_recip_int(n: int):
    """Exact alternating series for arctan(1/n) with integer n >= 5."""
    lim = 1 << (SHIFT + 32)
    acc_lo = 0
    acc_hi = 0
    p = n
    n2 = n * n
    j = 0
    while True:
        denom = (2 * j + 1) * p
        t_lo = UNIT // denom
        t_hi = -((-UNIT) // denom)
        if j % 2 == 0:
            acc_lo += t_lo
            acc_hi += t_hi
        else:
            acc_lo -= t_hi
            acc_hi -= t_lo
        if p > lim:
            rem = t_hi
            return (acc_lo - rem, acc_hi + rem)
        p *= n2
        j += 1


def _compute_pi():
    a5 = _atan_recip_int(5)
    a239 = _atan_recip_int(239)
    return iv_sub((16 * a5[0], 16 * a5[1]), (4 * a239[0], 4 * a239[1]))


PI_IV = _compute_pi()
HALF_PI_IV = (PI_IV[0] >> 1, -((-PI_IV[1]) >> 1))
SIXTH_PI_IV = (_fdiv(PI_IV[0], 6), _cdiv(PI_IV[1], 6))


def _log_near_one_pt(m_iv):
    """Outward-rounded log(m) for m in [0.65, 1.55] using log(m)=2*sum z^(2j+1)/(2j+1)."""
    one = (UNIT, UNIT)
    z = iv_div(iv_sub(m_iv, one), iv_add(m_iv, one))
    z2 = iv_sqr(z)
    terms = 95
    pow_z = z
    acc = (0, 0)
    for j in range(terms):
        d = 2 * j + 1
        term = (_fdiv(pow_z[0], d), _cdiv(pow_z[1], d))
        acc = iv_add(acc, term)
        pow_z = iv_mul(pow_z, z2)
    abs_pow = iv_abs(pow_z)
    one_m_z2 = iv_sub(one, z2)
    rem_iv = iv_div(abs_pow, (one_m_z2[0] * (2 * terms + 1), one_m_z2[1] * (2 * terms + 1)))
    rem_hi = rem_iv[1]
    return (2 * acc[0] - 2 * rem_hi, 2 * acc[1] + 2 * rem_hi)


def _compute_log2():
    lim = 1 << (SHIFT + 32)
    acc_lo = 0
    acc_hi = 0
    p = 3
    j = 0
    while True:
        denom = (2 * j + 1) * p
        t_lo = UNIT // denom
        t_hi = -((-UNIT) // denom)
        acc_lo += t_lo
        acc_hi += t_hi
        if p > lim:
            return (2 * acc_lo, 2 * (acc_hi + 2 * t_hi))
        p *= 9
        j += 1


LOG2_IV = _compute_log2()


def iv_log_pt(x_int: int):
    """Outward-rounded log(x_int / UNIT) for strictly positive x_int."""
    if x_int <= 0:
        raise ValueError("log of non-positive")
    k = x_int.bit_length() - 1 - SHIFT
    if k >= 0:
        m_lo = x_int >> k
        m_hi = -((-x_int) >> k)
    else:
        m_lo = x_int << (-k)
        m_hi = m_lo
    if m_lo * 3 > 4 * UNIT:
        m_lo = m_lo >> 1
        m_hi = -((-m_hi) >> 1)
        k += 1
    lm = _log_near_one_pt((m_lo, m_hi))
    if k == 0:
        return lm
    if k > 0:
        return iv_add(lm, (k * LOG2_IV[0], k * LOG2_IV[1]))
    return iv_add(lm, (k * LOG2_IV[1], k * LOG2_IV[0]))


def iv_atan_pt(t_int: int):
    """Outward-rounded arctan(t_int / UNIT) for exact integer grid point t_int."""
    if t_int == 0:
        return (0, 0)
    if t_int < 0:
        return iv_neg(iv_atan_pt(-t_int))
    one = (UNIT, UNIT)
    if t_int > UNIT:
        inv = iv_div(one, (t_int, t_int))
        a_lo = iv_atan_pt(inv[0])
        a_hi = iv_atan_pt(inv[1])
        return iv_sub(HALF_PI_IV, (a_lo[0], a_hi[1]))
    x = (t_int, t_int)
    for _ in range(3):
        s = iv_sqrt(iv_add(one, iv_sqr(x)))
        x = iv_div(x, iv_add(one, s))
    a = _atan_small_pt(x)
    return (8 * a[0], 8 * a[1])


def iv_atan(t_iv):
    return (iv_atan_pt(t_iv[0])[0], iv_atan_pt(t_iv[1])[1])


def iv_acos_pt(d_int: int):
    """Outward-rounded arccos(d_int / UNIT) for 0 <= d_int < UNIT."""
    if d_int < 0 or d_int >= UNIT:
        raise ValueError(f"acos domain error: {d_int}")
    if d_int == 0:
        return HALF_PI_IV
    one = (UNIT, UNIT)
    d_iv = (d_int, d_int)
    s = iv_sqrt(iv_sub(one, iv_sqr(d_iv)))
    if d_int <= (UNIT >> 1):
        q = iv_div(d_iv, s)
        return iv_sub(HALF_PI_IV, iv_atan(q))
    else:
        q = iv_div(s, d_iv)
        return iv_atan(q)


def iv_acos(d_iv):
    return (iv_acos_pt(d_iv[1])[0], iv_acos_pt(d_iv[0])[1])


def _precompute_lob_coeffs(N=110):
    """Exact Bernoulli numbers via defining recurrence and Lobachevsky series coefficients."""
    B = [Fraction(0)] * (2 * N + 1)
    B[0] = Fraction(1)
    B[1] = Fraction(-1, 2)
    for m in range(2, 2 * N + 1, 2):
        s = Fraction(0)
        for k in range(m):
            if B[k] != 0:
                s += math.comb(m + 1, k) * B[k]
        B[m] = -s / (m + 1)
    coeffs = []
    fact = 1
    for n in range(1, N + 1):
        fact *= (2 * n - 1) * (2 * n)
        c = ((-1) ** (n + 1)) * (1 << (2 * n - 1)) * B[2 * n] / (n * fact * (2 * n + 1))
        assert c > 0
        coeffs.append(iv_from_frac(c))
    return coeffs


LOB_N = 110
LOB_COEFFS = _precompute_lob_coeffs(LOB_N)
LOB_COEFFS_F = [float(Fraction((lo + hi) >> 1, UNIT)) for lo, hi in LOB_COEFFS[:28]]


def _lob_pos_pt(x_int: int):
    """Outward-rounded Lambda(x) for 0 < x < 0.54*pi (rho = (x/pi)^2 < 3/10)."""
    if x_int <= 0:
        raise ValueError("Expected x_int > 0")
    x_iv = (x_int, x_int)
    ratio = iv_div(x_iv, PI_IV)
    rho = iv_sqr(ratio)
    if rho[1] * 10 >= 3 * UNIT:
        raise ValueError("rho >= 3/10 in Lobachevsky evaluation")
    log2x = iv_log_pt(2 * x_int)
    lead = iv_mul(x_iv, iv_sub((UNIT, UNIT), log2x))
    x2 = iv_sqr(x_iv)
    acc = LOB_COEFFS[LOB_N - 1]
    for n in range(LOB_N - 2, -1, -1):
        acc = iv_add(LOB_COEFFS[n], iv_mul(acc, x2))
    series = iv_mul(iv_mul(x_iv, x2), acc)
    rp = (UNIT, UNIT)
    base = rho
    exp = LOB_N + 1
    while exp > 0:
        if exp & 1:
            rp = iv_mul(rp, base)
        base = iv_sqr(base)
        exp >>= 1
    denom = iv_mul(iv_from_int((LOB_N + 1) * (2 * LOB_N + 3)), iv_sub((UNIT, UNIT), rho))
    rem_iv = iv_div(iv_mul((2 * x_int, 2 * x_int), rp), denom)
    res = iv_add(lead, series)
    return (res[0], res[1] + rem_iv[1])


def _lob_small_bound(e_int: int) -> int:
    """Upper bound on |Lambda(x)| for |x| <= e < 1/4: e*(1 - log(2e)) + e^3."""
    if e_int == 0:
        return 0
    if e_int * 4 >= UNIT:
        raise ValueError("e >= 1/4 in small Lobachevsky bound")
    e_iv = (e_int, e_int)
    log2e = iv_log_pt(2 * e_int)
    t1 = iv_mul(e_iv, iv_sub((UNIT, UNIT), log2e))
    e3 = iv_mul(e_iv, iv_sqr(e_iv))
    return t1[1] + e3[1]


def iv_lambda(x_iv):
    """Outward-rounded Lobachevsky function Lambda(x) on any small interval x_iv."""
    mid = (x_iv[0] + x_iv[1]) >> 1
    pi_mid = (PI_IV[0] + PI_IV[1]) >> 1
    if mid >= 0:
        k = (mid + (pi_mid >> 1)) // pi_mid
    else:
        k = -(((-mid) + (pi_mid >> 1)) // pi_mid)
    if k != 0:
        if k > 0:
            kpi = (k * PI_IV[0], k * PI_IV[1])
        else:
            kpi = (k * PI_IV[1], k * PI_IV[0])
        y = iv_sub(x_iv, kpi)
    else:
        y = x_iv

    if y[0] <= 0 <= y[1]:
        if y[0] == 0 and y[1] == 0:
            return (0, 0)
        e = max(-y[0], y[1])
        b = _lob_small_bound(e)
        if y[0] == 0:
            return (0, b)
        if y[1] == 0:
            return (-b, 0)
        return (-b, b)

    if y[1] < 0:
        return iv_neg(iv_lambda(iv_neg(y)))

    a, b = y[0], y[1]
    if b <= SIXTH_PI_IV[0]:
        return (_lob_pos_pt(a)[0], _lob_pos_pt(b)[1])
    if a >= SIXTH_PI_IV[1]:
        return (_lob_pos_pt(b)[0], _lob_pos_pt(a)[1])
    la = _lob_pos_pt(a)
    lb = _lob_pos_pt(b)
    lm = _lob_pos_pt(SIXTH_PI_IV[0])
    w = SIXTH_PI_IV[1] - SIXTH_PI_IV[0]
    return (min(la[0], lb[0]), max(la[1], lb[1], lm[1] + w))


# ==============================================================================
# 2. Exact Secondary Polytope & Chiseled Polytope Construction (Corank 3)
# ==============================================================================


def det_int(M):
    """Exact integer determinant via Bareiss algorithm."""
    n = len(M)
    A = [list(row) for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    A[k], A[i] = A[i], A[k]
                    sign = -sign
                    break
            else:
                return 0
        piv = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            row_i = A[i]
            row_k = A[k]
            for j in range(k + 1, n):
                row_i[j] = (row_i[j] * piv - aik * row_k[j]) // prev
        prev = piv
    return sign * A[n - 1][n - 1]


def cross3(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def dot3(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def prim3(v):
    g = math.gcd(abs(v[0]), math.gcd(abs(v[1]), abs(v[2])))
    if g == 0:
        return (0, 0, 0)
    return (v[0] // g, v[1] // g, v[2] // g)


def canon_ray3(v):
    p = prim3(v)
    if p[0] < 0 or (p[0] == 0 and (p[1] < 0 or (p[1] == 0 and p[2] < 0))):
        return (-p[0], -p[1], -p[2])
    return p


def rank3_int(vecs):
    """Exact rank of a list of 3D integer vectors."""
    nonzero = [v for v in vecs if v != (0, 0, 0)]
    if not nonzero:
        return 0
    v0 = nonzero[0]
    nvec = None
    for v in nonzero[1:]:
        c = cross3(v0, v)
        if c != (0, 0, 0):
            nvec = c
            break
    if nvec is None:
        return 1
    for v in nonzero[1:]:
        if dot3(nvec, v) != 0:
            return 3
    return 2


def build_secondary_and_chiseled(pts, require_interior=False):
    """
    Given n = k + 4 integer points in R^k in general affine position:
      1. Computes exact circuits & checks general position (and interior point if requested).
      2. Enumerates ALL facets, edges, and vertices of the 3D secondary polytope.
      3. Checks zero excess on every facet (hence all regular subdivisions by Prop 2.1).
      4. Builds the chiseled secondary polytope (flag truncation + marked square contraction),
         assigns dihedral angles by rule (1), and extracts consistently oriented facets/vertices.
    Returns None if not in general position, fails interior requirement, or has positive excess.
    """
    n = len(pts)
    k = len(pts[0])
    assert n == k + 4, "Expected corank 3 (n = k + 4)"

    hom = [[1] + list(p) for p in pts]
    bases = list(itertools.combinations(range(n), k + 1))
    det_map = {}
    for B in bases:
        M = [[hom[idx][r] for idx in B] for r in range(k + 1)]
        d = det_int(M)
        if d == 0:
            return None
        det_map[B] = d

    circuits = list(itertools.combinations(range(n), k + 2))
    circ_idx = {Z: idx for idx, Z in enumerate(circuits)}
    circ_w = []
    circ_lam = []
    has_interior = False

    for Z in circuits:
        lam = {}
        pos = 0
        neg = 0
        for r, elem in enumerate(Z):
            B = Z[:r] + Z[r + 1 :]
            val = det_map[B] if (r % 2 == 0) else -det_map[B]
            lam[elem] = val
            if val > 0:
                pos += 1
            else:
                neg += 1
        if pos == 1 or neg == 1:
            has_interior = True
        w = (lam.get(k + 1, 0), lam.get(k + 2, 0), lam.get(k + 3, 0))
        assert w != (0, 0, 0)
        w_prim = prim3(w)
        circ_w.append(w_prim)
        circ_lam.append(lam)

    if require_interior and not has_interior:
        return None

    basis_checks = []
    for B in bases:
        rem = [j for j in range(n) if j not in B]
        chk = []
        for j in rem:
            Z = tuple(sorted(B + (j,)))
            cid = circ_idx[Z]
            sgn = 1 if circ_lam[cid][j] > 0 else -1
            chk.append((cid, sgn, j))
        basis_checks.append((frozenset(B), chk))

    def refines(sub_fine, sub_coarse):
        for cf in sub_fine:
            if not any(cf <= cc for cc in sub_coarse):
                return False
        return True

    def regular_subdivision(ray):
        svals = [dot3(w, ray) for w in circ_w]
        cells = set()
        for B_set, chk in basis_checks:
            ok = True
            eq_pts = []
            for cid, sgn, j in chk:
                v = svals[cid] * sgn
                if v < 0:
                    ok = False
                    break
                elif v == 0:
                    eq_pts.append(j)
            if ok:
                cells.add(B_set | frozenset(eq_pts) if eq_pts else B_set)
        sub = frozenset(cells)
        t_val = 0
        dep_vecs = []
        corank1_cells = 0
        for C in sub:
            cr = len(C) - (k + 1)
            if cr > 0:
                t_val += cr
                if cr == 1:
                    corank1_cells += 1
                C_sorted = sorted(C)
                B0 = tuple(C_sorted[: k + 1])
                for extra in C_sorted[k + 1 :]:
                    Z = tuple(sorted(B0 + (extra,)))
                    dep_vecs.append(circ_w[circ_idx[Z]])
        dim = rank3_int(dep_vecs)
        excess = t_val - dim
        is_marked_sq = (dim == 2) and (excess == 0) and (corank1_cells == 2) and (t_val == 2)
        return sub, dim, excess, is_marked_sq

    # 1. Enumerate all candidate facet rays as +- (w_i x w_j)
    cand_rays = set()
    nc = len(circ_w)
    for i in range(nc):
        wi = circ_w[i]
        for j in range(i + 1, nc):
            c = cross3(wi, circ_w[j])
            if c != (0, 0, 0):
                p = prim3(c)
                cand_rays.add(p)
                cand_rays.add((-p[0], -p[1], -p[2]))

    facets_map = {}
    for r in cand_rays:
        sub, dim, excess, is_ms = regular_subdivision(r)
        if dim == 2:
            if excess > 0:
                return None
            if sub not in facets_map:
                facets_map[sub] = (r, is_ms)

    facet_subs = list(facets_map.keys())
    facet_rays = [facets_map[s][0] for s in facet_subs]
    facet_is_ms = [facets_map[s][1] for s in facet_subs]

    # 2. Enumerate all edges of secondary polytope by sorting facet rays in each circuit plane
    edges_map = {}
    seen_planes = set()
    for w in circ_w:
        w_key = canon_ray3(w)
        if w_key in seen_planes:
            continue
        seen_planes.add(w_key)

        in_plane = [r for r in facet_rays if dot3(w, r) == 0]
        if len(in_plane) < 2:
            continue
        wn = np.array(w, dtype=float)
        wn /= np.linalg.norm(wn)
        ref = np.array([1.0, 0.0, 0.0]) if abs(wn[0]) < 0.8 else np.array([0.0, 1.0, 0.0])
        b1 = ref - np.dot(ref, wn) * wn
        b1 /= np.linalg.norm(b1)
        b2 = np.cross(wn, b1)

        in_plane.sort(
            key=lambda r: math.atan2(
                r[0] * b2[0] + r[1] * b2[1] + r[2] * b2[2],
                r[0] * b1[0] + r[1] * b1[1] + r[2] * b1[2],
            )
        )
        m_len = len(in_plane)
        for idx in range(m_len):
            ra = in_plane[idx]
            rb = in_plane[(idx + 1) % m_len]
            if dot3(w, cross3(ra, rb)) <= 0:
                continue
            sa = max(1, math.isqrt(dot3(rb, rb)))
            sb = max(1, math.isqrt(dot3(ra, ra)))
            mid = prim3((ra[0] * sa + rb[0] * sb, ra[1] * sa + rb[1] * sb, ra[2] * sa + rb[2] * sb))
            if mid == (0, 0, 0):
                continue
            sub, dim, excess, _ = regular_subdivision(mid)
            if dim == 1:
                if excess > 0:
                    return None
                if sub not in edges_map:
                    edges_map[sub] = (mid, w)

    edge_subs = list(edges_map.keys())

    # 3. Enumerate all vertices (triangulations) via exact non-overshooting perturbation of each edge
    verts_set = set()
    edge_verts = []
    for sub_e in edge_subs:
        mid, w = edges_map[sub_e]
        sc_min = 2
        for wi in circ_w:
            ai = abs(dot3(wi, mid))
            if ai > 0:
                need = abs(dot3(wi, w)) // ai + 2
                if need > sc_min:
                    sc_min = need
        v_pair = []
        for sgn in (1, -1):
            sc = sc_min
            while True:
                p_ray = (mid[0] * sc + sgn * w[0], mid[1] * sc + sgn * w[1], mid[2] * sc + sgn * w[2])
                sub_v, dim_v, _, _ = regular_subdivision(p_ray)
                if dim_v == 0 and refines(sub_v, sub_e):
                    verts_set.add(sub_v)
                    v_pair.append(sub_v)
                    break
                sc *= 4
                if sc > (sc_min << 120):
                    raise RuntimeError("Perturbation failed to reach adjacent triangulation")
        edge_verts.append((v_pair[0], v_pair[1]))

    vert_subs = list(verts_set)
    v_idx_map = {s: i for i, s in enumerate(vert_subs)}

    f0, f1, f2 = len(vert_subs), len(edge_subs), len(facet_subs)
    if f0 - f1 + f2 != 2:
        return None

    q_edge_verts = []
    for va, vb in edge_verts:
        ia, ib = v_idx_map[va], v_idx_map[vb]
        if ia == ib:
            return None
        q_edge_verts.append((ia, ib))

    q_edge_facets = [[] for _ in range(f1)]
    q_facet_edges = [[] for _ in range(f2)]
    for ei, esub in enumerate(edge_subs):
        for fi, fsub in enumerate(facet_subs):
            if refines(esub, fsub):
                q_edge_facets[ei].append(fi)
                q_facet_edges[fi].append(ei)
        if len(q_edge_facets[ei]) != 2:
            return None

    marked_squares = set()
    for fi in range(f2):
        if facet_is_ms[fi]:
            if len(q_facet_edges[fi]) != 4:
                return None
            marked_squares.add(fi)

    # 4. Build chiseled secondary polytope P
    nF = f0 + f1 + f2
    v_cut = lambda v: v
    e_cut = lambda e: f0 + e
    f_cut = lambda f: f0 + f1 + f

    q_v_edges_in_f = {}
    for fi in range(f2):
        for ei in q_facet_edges[fi]:
            for vi in q_edge_verts[ei]:
                q_v_edges_in_f.setdefault((vi, fi), []).append(ei)

    p_vert_facets = []
    p_vert_is4 = []
    for (vi, fi), es in sorted(q_v_edges_in_f.items()):
        if len(es) != 2:
            return None
        if fi in marked_squares:
            p_vert_facets.append(frozenset([v_cut(vi), e_cut(es[0]), e_cut(es[1]), f_cut(fi)]))
            p_vert_is4.append(True)
        else:
            for ei in es:
                p_vert_facets.append(frozenset([v_cut(vi), e_cut(ei), f_cut(fi)]))
                p_vert_is4.append(False)

    nV = len(p_vert_facets)
    pair_to_verts = {}
    for vi, fset in enumerate(p_vert_facets):
        for a, b in itertools.combinations(sorted(fset), 2):
            pair_to_verts.setdefault((a, b), []).append(vi)

    p_edges = []
    facet_adj = {}
    vert_edges = [[] for _ in range(nV)]
    facet_verts_set = [set() for _ in range(nF)]
    for vi, fset in enumerate(p_vert_facets):
        for fi in fset:
            facet_verts_set[fi].add(vi)

    for (fa, fb), vlist in sorted(pair_to_verts.items()):
        if len(vlist) == 2:
            u, v = vlist[0], vlist[1]
            ang = 2 if (p_vert_is4[u] or p_vert_is4[v]) else 3
            eidx = len(p_edges)
            p_edges.append((u, v, fa, fb, ang))
            facet_adj[(fa, fb)] = eidx
            facet_adj[(fb, fa)] = eidx
            vert_edges[u].append(eidx)
            vert_edges[v].append(eidx)
        elif len(vlist) != 1:
            return None

    nE = len(p_edges)
    if nV - nE + nF != 2:
        return None

    vert_type = []
    n_ideal = 0
    n_finite = 0
    for vi in range(nV):
        angs = sorted(p_edges[ei][4] for ei in vert_edges[vi])
        if p_vert_is4[vi]:
            if angs != [2, 2, 2, 2]:
                return None
            vert_type.append("ideal4")
            n_ideal += 1
        else:
            if angs == [3, 3, 3]:
                vert_type.append("ideal3")
                n_ideal += 1
            elif angs == [2, 3, 3]:
                vert_type.append("finite")
                n_finite += 1
            else:
                return None

    # Extract cyclic order of vertices around each facet and orient consistently over S^2
    facet_cycles = []
    for fi in range(nF):
        vset = facet_verts_set[fi]
        adj_in_f = {v: [] for v in vset}
        for u, v, fa, fb, _ in p_edges:
            if fa == fi or fb == fi:
                adj_in_f[u].append(v)
                adj_in_f[v].append(u)
        for v, nbrs in adj_in_f.items():
            if len(nbrs) != 2:
                return None
        start = min(vset)
        cyc = [start]
        prev = None
        cur = start
        while True:
            n0, n1 = adj_in_f[cur]
            nxt = n0 if n0 != prev else n1
            if nxt == start:
                break
            cyc.append(nxt)
            prev, cur = cur, nxt
        if len(cyc) != len(vset):
            return None
        facet_cycles.append(cyc)

    edge_to_facets = {}
    for fi, cyc in enumerate(facet_cycles):
        L = len(cyc)
        for idx in range(L):
            u, v = cyc[idx], cyc[(idx + 1) % L]
            key = (u, v) if u < v else (v, u)
            edge_to_facets.setdefault(key, []).append(fi)

    oriented = [False] * nF
    oriented[0] = True
    q = deque([0])
    while q:
        fi = q.popleft()
        cyc = facet_cycles[fi]
        L = len(cyc)
        for idx in range(L):
            u, v = cyc[idx], cyc[(idx + 1) % L]
            key = (u, v) if u < v else (v, u)
            f0_, f1_ = edge_to_facets[key]
            fj = f1_ if f0_ == fi else f0_
            cycj = facet_cycles[fj]
            Lj = len(cycj)
            pos_u = cycj.index(u)
            same_dir = cycj[(pos_u + 1) % Lj] == v
            if not oriented[fj]:
                if same_dir:
                    facet_cycles[fj] = list(reversed(cycj))
                oriented[fj] = True
                q.append(fj)
            else:
                if same_dir:
                    return None
    if not all(oriented):
        return None

    dir_edge_facet = {}
    for fi, cyc in enumerate(facet_cycles):
        L = len(cyc)
        for idx in range(L):
            dir_edge_facet[(cyc[idx], cyc[(idx + 1) % L])] = fi

    vert_facet_cyc = []
    for vi in range(nV):
        inc_f = sorted(p_vert_facets[vi])
        f_start = inc_f[0]
        f_cyc = []
        f_cur = f_start
        for _ in range(len(inc_f)):
            f_cyc.append(f_cur)
            cyc = facet_cycles[f_cur]
            L = len(cyc)
            pos = cyc.index(vi)
            w = cyc[(pos + 1) % L]
            f_cur = dir_edge_facet[(w, vi)]
        if f_cur != f_start or len(set(f_cyc)) != len(inc_f):
            return None
        vert_facet_cyc.append(f_cyc)

    return {
        "nV": nV,
        "nE": nE,
        "nF": nF,
        "n_ideal": n_ideal,
        "n_finite": n_finite,
        "sec_fvec": (f0, f1, f2),
        "M": len(marked_squares),
        "vert_facets": p_vert_facets,
        "vert_facet_cyc": vert_facet_cyc,
        "vert_is4": p_vert_is4,
        "vert_type": vert_type,
        "edges": p_edges,
        "facet_adj": facet_adj,
        "vert_edges": vert_edges,
        "facet_cycles": facet_cycles,
    }


# ==============================================================================
# 3. Andreev's Conditions (m0)-(m5) and Prismatic 3-/4-Circuits
# ==============================================================================


def verify_andreev(model, angle_override=None):
    """
    Verifies Andreev's conditions (m0)-(m5) in Kolpakov's form plus RHD prismatic circuits.
    angle_override: optional dict edge_idx -> angle_denom (e.g. all 2 for negative control).
    Returns (passed: bool, details: dict).
    """
    nV, nE, nF = model["nV"], model["nE"], model["nF"]
    edges = model["edges"]
    facet_adj = model["facet_adj"]
    vert_edges = model["vert_edges"]
    vert_facets = model["vert_facets"]

    def e_ang(eidx):
        d = angle_override[eidx] if angle_override is not None else edges[eidx][4]
        return Fraction(1, d)

    if nF <= 5:
        return False, {"reason": "simplex or triangular prism"}

    # (m0) All angles in (0, pi/2]
    for ei in range(nE):
        a = e_ang(ei)
        if not (0 < a <= Fraction(1, 2)):
            return False, {"reason": "m0 failed"}

    # (m1) & (m2): vertex angle sums
    for vi in range(nV):
        s = sum(e_ang(ei) for ei in vert_edges[vi])
        deg = len(vert_edges[vi])
        if deg == 3:
            if s < 1:
                return False, {"reason": "m1 failed"}
        elif deg == 4:
            if s != 2:
                return False, {"reason": "m2 failed"}
        else:
            return False, {"reason": f"vertex degree {deg}"}

    nbrs = [set() for _ in range(nF)]
    for _, _, fa, fb, _ in edges:
        nbrs[fa].add(fb)
        nbrs[fb].add(fa)

    fv = [set() for _ in range(nF)]
    for vi, fset in enumerate(vert_facets):
        for fi in fset:
            fv[fi].add(vi)

    # (m3) Prismatic 3-circuits (both Kolpakov & RHD definitions)
    p3_kolp = []
    p3_rhd = []
    for f0 in range(nF):
        for f1 in nbrs[f0]:
            if f1 <= f0:
                continue
            for f2 in nbrs[f0] & nbrs[f1]:
                if f2 <= f1:
                    continue
                e01 = facet_adj[(f0, f1)]
                e12 = facet_adj[(f1, f2)]
                e20 = facet_adj[(f2, f0)]
                v01 = set(edges[e01][:2])
                v12 = set(edges[e12][:2])
                v20 = set(edges[e20][:2])
                is_kolp = not bool(fv[f0] & fv[f1] & fv[f2])
                is_rhd = len(v01 | v12 | v20) == 6
                if is_kolp:
                    p3_kolp.append((f0, f1, f2))
                if is_rhd:
                    p3_rhd.append((f0, f1, f2))
                if is_kolp or is_rhd:
                    if e_ang(e01) + e_ang(e12) + e_ang(e20) >= 1:
                        return False, {"reason": "m3 failed"}

    # (m4) Prismatic 4-circuits (both Kolpakov & RHD definitions)
    p4_kolp = []
    p4_rhd = []
    for f0 in range(nF):
        n0 = sorted(x for x in nbrs[f0] if x > f0)
        for i1 in range(len(n0)):
            f1 = n0[i1]
            for i3 in range(i1 + 1, len(n0)):
                f3 = n0[i3]
                for f2 in nbrs[f1] & nbrs[f3]:
                    if f2 <= f0 or f2 == f1 or f2 == f3:
                        continue
                    e01 = facet_adj[(f0, f1)]
                    e12 = facet_adj[(f1, f2)]
                    e23 = facet_adj[(f2, f3)]
                    e30 = facet_adj[(f3, f0)]
                    v_all = set(edges[e01][:2]) | set(edges[e12][:2]) | set(edges[e23][:2]) | set(edges[e30][:2])
                    is_rhd = len(v_all) == 8
                    opp_nonadj = (f2 not in nbrs[f0]) and (f3 not in nbrs[f1])
                    shared_3 = False
                    if opp_nonadj:
                        shared_3 = bool(
                            (fv[f0] & fv[f1] & fv[f2])
                            or (fv[f1] & fv[f2] & fv[f3])
                            or (fv[f2] & fv[f3] & fv[f0])
                            or (fv[f3] & fv[f0] & fv[f1])
                        )
                    is_kolp = opp_nonadj and (not shared_3)
                    if is_kolp:
                        p4_kolp.append((f0, f1, f2, f3))
                    if is_rhd:
                        p4_rhd.append((f0, f1, f2, f3))
                    if is_kolp or is_rhd:
                        ang_sum = e_ang(e01) + e_ang(e12) + e_ang(e23) + e_ang(e30)
                        if ang_sum >= 2:
                            return False, {"reason": f"m4 failed on {(f0, f1, f2, f3)}, sum={ang_sum}pi"}

    # (m5) Ideal-vertex path clause
    m5_instances = 0
    for vi in range(nV):
        if model["vert_type"][vi] == "finite":
            continue
        vf = sorted(vert_facets[vi])
        for a, b in itertools.combinations(vf, 2):
            if b in nbrs[a]:
                continue
            for c in nbrs[a] & nbrs[b]:
                if c not in vert_facets[vi]:
                    m5_instances += 1
                    if e_ang(facet_adj[(a, c)]) + e_ang(facet_adj[(b, c)]) >= 1:
                        return False, {"reason": "m5 failed"}

    return True, {
        "p3_kolp": len(p3_kolp),
        "p3_rhd": len(p3_rhd),
        "p4_kolp": len(p4_kolp),
        "p4_rhd": len(p4_rhd),
        "m5_instances": m5_instances,
    }


# ==============================================================================
# 4. Growth Series (Steinberg), Mod-p Irreducibility & Exact Rouche Isolation
# ==============================================================================


def poly_mod_rem(a, mod_f, p):
    a = [c % p for c in a]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    deg_f = len(mod_f) - 1
    inv_lead = pow(mod_f[-1], -1, p)
    while len(a) - 1 >= deg_f and not (len(a) == 1 and a[0] == 0):
        coef = (a[-1] * inv_lead) % p
        shift = len(a) - 1 - deg_f
        for i in range(deg_f + 1):
            a[shift + i] = (a[shift + i] - coef * mod_f[i]) % p
        while len(a) > 1 and a[-1] == 0:
            a.pop()
    return a


def poly_mod_mul(a, b, mod_f, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return poly_mod_rem(res, mod_f, p)


def poly_mod_pow(base, exp, mod_f, p):
    res = [1]
    b = poly_mod_rem(base, mod_f, p)
    while exp > 0:
        if exp & 1:
            res = poly_mod_mul(res, b, mod_f, p)
        b = poly_mod_mul(b, b, mod_f, p)
        exp >>= 1
    return res


def poly_mod_gcd(a, b, p):
    a = [c % p for c in a]
    b = [c % p for c in b]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    while len(b) > 1 and b[-1] == 0:
        b.pop()
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_mod_rem(a, b, p)
    inv_lead = pow(a[-1], -1, p)
    return [(c * inv_lead) % p for c in a]


def is_irreducible_deg5_mod_p(coeffs_abcde, p):
    """Checks x^5 - a x^4 - b x^3 - c x^2 - d x - e is irreducible over F_p."""
    a, b, c, d, e = coeffs_abcde
    f = [(-e) % p, (-d) % p, (-c) % p, (-b) % p, (-a) % p, 1]
    xp = poly_mod_pow([0, 1], p, f, p)
    xp_minus_x = list(xp)
    if len(xp_minus_x) < 2:
        xp_minus_x += [0] * (2 - len(xp_minus_x))
    xp_minus_x[1] = (xp_minus_x[1] - 1) % p
    g = poly_mod_gcd(f, xp_minus_x, p)
    if g != [1]:
        return False
    xp5 = poly_mod_pow([0, 1], p**5, f, p)
    return xp5 == [0, 1]


def frac_sqrt_bounds(q: Fraction):
    """Exact rational lower and upper bounds on sqrt(q) for q >= 0."""
    if q == 0:
        return Fraction(0), Fraction(0)
    M = 10**24
    s = math.isqrt((q.numerator * M * M) // q.denominator)
    lo = Fraction(s, M)
    hi = Fraction(s + 1, M)
    assert lo * lo <= q <= hi * hi
    return lo, hi


def c_add(z, w):
    return (z[0] + w[0], z[1] + w[1])


def c_mul(z, w):
    return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])


def c_abs_bounds(z):
    return frac_sqrt_bounds(z[0] * z[0] + z[1] * z[1])


def verify_growth_series(model, target_coeffs, target_rate_str, mod_p):
    """
    Independently derives the Steinberg growth polynomial from the finite parabolic
    subgroups of the face lattice, verifies irreducibility mod p, and performs exact
    rational Rouche root isolation proving:
      - growth rate in (42, 128) and matches Table 1 display approximation
      - 3 roots strictly outside |z|<=1 (1 real growth root + 2 nonreal conjugates),
        2 roots strictly inside |z|<1, all 4 non-dominant roots have |z| < 1.2
      - neither Salem nor Pisot, no cancellation with N(t).
    """
    nF = model["nF"]
    edges = model["edges"]
    facet_adj = model["facet_adj"]
    nbrs = [set() for _ in range(nF)]
    E2 = 0
    E3 = 0
    for _, _, fa, fb, ang in edges:
        nbrs[fa].add(fb)
        nbrs[fb].add(fa)
        if ang == 2:
            E2 += 1
        elif ang == 3:
            E3 += 1
        else:
            return False, {"reason": "unexpected angle"}

    fin_triples = 0
    for f0 in range(nF):
        for f1 in nbrs[f0]:
            if f1 <= f0:
                continue
            common = nbrs[f0] & nbrs[f1]
            for f2 in common:
                if f2 <= f1:
                    continue
                if any(f3 > f2 for f3 in (common & nbrs[f2])):
                    return False, {"reason": "4-clique found"}
                angs = sorted(
                    [
                        edges[facet_adj[(f0, f1)]][4],
                        edges[facet_adj[(f1, f2)]][4],
                        edges[facet_adj[(f2, f0)]][4],
                    ]
                )
                if angs == [2, 3, 3]:
                    fin_triples += 1
                elif angs != [3, 3, 3]:
                    return False, {"reason": f"unexpected 3-clique angles {angs}"}

    P = [
        1 - nF + E2 + E3 - fin_triples,
        3 - 2 * nF + E2 + E3,
        5 - 3 * nF + 2 * E2 + E3,
        6 - 3 * nF + E2 + E3,
        5 - 2 * nF + E2,
        3 - nF,
        1,
    ]
    if sum(P) != 0:
        return False, {"reason": "P(1) != 0"}

    Q = [0] * 6
    Q[5] = P[6]
    for k in range(4, -1, -1):
        Q[k] = P[k + 1] + Q[k + 1]
    assert P[0] + Q[0] == 0
    coeffs = (-Q[4], -Q[3], -Q[2], -Q[1], -Q[0])
    if coeffs != target_coeffs:
        return False, {"reason": f"growth coeffs mismatch: got {coeffs}, expected {target_coeffs}"}

    if not is_irreducible_deg5_mod_p(coeffs, mod_p):
        return False, {"reason": f"not irreducible mod {mod_p}"}

    a, b, c, d, e = coeffs
    f_poly = [Fraction(-e), Fraction(-d), Fraction(-c), Fraction(-b), Fraction(-a), Fraction(1)]
    np_roots = np.roots([1.0, -a, -b, -c, -d, -e])
    centers = []
    for z in np_roots:
        re = Fraction(round(float(z.real) * 10**12), 10**12)
        im = Fraction(0) if abs(float(z.imag)) < 1e-10 else Fraction(round(float(z.imag) * 10**12), 10**12)
        centers.append((re, im))

    rad = Fraction(1, 10**9)
    for i in range(5):
        for j in range(i + 1, 5):
            dx = centers[i][0] - centers[j][0]
            dy = centers[i][1] - centers[j][1]
            if dx * dx + dy * dy <= 4 * rad * rad:
                return False, {"reason": "Rouche disks not disjoint"}

    def taylor_coeffs(center):
        poly = [(coef, Fraction(0)) for coef in f_poly]
        out = []
        for _ in range(6):
            q = [(Fraction(0), Fraction(0))] * (len(poly) - 1)
            acc = poly[-1]
            for idx in range(len(poly) - 2, -1, -1):
                q[idx] = acc
                acc = c_add(c_mul(acc, center), poly[idx])
            out.append(acc)
            poly = q
        return out

    outside_real = []
    outside_nonreal = 0
    inside_unit = 0
    for cen in centers:
        tc = taylor_coeffs(cen)
        lhs = c_abs_bounds(tc[0])[1]
        rk = rad * rad
        for k in range(2, 6):
            lhs += c_abs_bounds(tc[k])[1] * rk
            rk *= rad
        rhs = c_abs_bounds(tc[1])[0] * rad
        if not (lhs < rhs):
            return False, {"reason": "Rouche inequality failed"}

        mod_lo, mod_hi = c_abs_bounds(cen)
        if mod_lo - rad > 1:
            if cen[1] == 0:
                def eval_real(x):
                    return ((((x - a) * x - b) * x - c) * x - d) * x - e

                f_lo = eval_real(cen[0] - rad)
                f_hi = eval_real(cen[0] + rad)
                if not (f_lo < 0 < f_hi):
                    return False, {"reason": "IVT failed for real growth root"}
                outside_real.append((cen[0] - rad, cen[0] + rad))
            else:
                if abs(cen[1]) <= rad:
                    return False, {"reason": "nonreal disk touches real axis"}
                if mod_hi + rad >= Fraction(12, 10):
                    return False, {"reason": "nonreal root modulus >= 1.2"}
                outside_nonreal += 1
        elif mod_hi + rad < 1:
            inside_unit += 1
        else:
            return False, {"reason": "disk straddles unit circle"}

    if len(outside_real) != 1 or outside_nonreal != 2 or inside_unit != 2:
        return False, {
            "reason": f"root distribution mismatch: real_out={len(outside_real)}, nonreal_out={outside_nonreal}, in={inside_unit}"
        }

    gr_lo, gr_hi = outside_real[0]
    if not (42 < gr_lo and gr_hi < 128):
        return False, {"reason": f"growth rate outside (42, 128): {float(gr_lo)}"}

    gr_round_lo = f"{float(gr_lo):.7f}"
    gr_round_hi = f"{float(gr_hi):.7f}"
    if gr_round_lo != target_rate_str or gr_round_hi != target_rate_str:
        return False, {"reason": f"growth rate display mismatch: {gr_round_lo}/{gr_round_hi} vs {target_rate_str}"}

    return True, {
        "coeffs": coeffs,
        "growth_rate": gr_round_lo,
        "outside_nonreal": outside_nonreal,
        "inside_unit": inside_unit,
    }


# ==============================================================================
# 5. Thurston-Andreev Circle Packing -> Upper Half-Space -> Lorentz Normals
# ==============================================================================


def solve_hyperbolic_realization_float(model):
    """
    Constructs a double-precision hyperbolic realization (unit spacelike normals N_i in R^{3,1})
    from scratch using Thurston-Andreev circle packing with a 3-valent ideal vertex at infinity.
    """
    nV, nF = model["nV"], model["nF"]
    vert_facet_cyc = model["vert_facet_cyc"]
    vert_type = model["vert_type"]
    edges = model["edges"]

    v_inf = next(vi for vi in range(nV) if vert_type[vi] == "ideal3")
    B1, B2, B3 = vert_facet_cyc[v_inf]
    walls = {B1, B2, B3}

    cos_ang = {}
    for _, _, fa, fb, ang in edges:
        c = 0.0 if ang == 2 else 0.5
        cos_ang[(fa, fb)] = c
        cos_ang[(fb, fa)] = c

    tris = []
    for vi in range(nV):
        if vi == v_inf:
            continue
        cyc = vert_facet_cyc[vi]
        if len(cyc) == 3:
            tris.append(tuple(cyc))
        else:
            rot = list(cyc)
            for idx in range(4):
                if rot[idx] in walls:
                    rot = rot[idx:] + rot[:idx]
                    break
            f0, f1, f2, f3 = rot
            assert f1 not in walls and f3 not in walls
            cos_ang[(f1, f3)] = 1.0
            cos_ang[(f3, f1)] = 1.0
            tris.append((f0, f1, f3))
            tris.append((f1, f2, f3))

    interior = [f for f in range(nF) if f not in walls]
    m = len(interior)
    f_to_int = {f: idx for idx, f in enumerate(interior)}

    case0 = []
    case1 = []
    case2 = []
    for t in tris:
        w_in = [x for x in t if x in walls]
        if len(w_in) == 0:
            a, b, c = t
            case0.append((f_to_int[a], f_to_int[b], f_to_int[c], cos_ang[(a, b)], cos_ang[(b, c)], cos_ang[(c, a)]))
        elif len(w_in) == 1:
            pos_w = t.index(w_in[0])
            B, a, b = t[pos_w], t[(pos_w + 1) % 3], t[(pos_w + 2) % 3]
            case1.append((B, f_to_int[a], f_to_int[b], cos_ang[(a, B)], cos_ang[(b, B)], cos_ang[(a, b)]))
        elif len(w_in) == 2:
            a = next(x for x in t if x not in walls)
            case2.append(f_to_int[a])
        else:
            raise RuntimeError("Unexpected 3-wall triangle other than v_inf")

    def eval_F_and_J(u):
        r = np.exp(u)
        F = np.full(m, -2.0 * math.pi)
        J = np.zeros((m, m))

        for ia in case2:
            F[ia] += 2.0 * math.pi / 3.0

        for _, ia, ib, ca, cb, cab in case1:
            ra, rb = r[ia], r[ib]
            d2 = ra * ra + rb * rb + 2.0 * cab * ra * rb
            d = math.sqrt(d2)
            q = ra * ca - rb * cb
            cos_a = max(-1.0, min(1.0, q / d))
            ang_a = math.acos(cos_a)
            F[ia] += ang_a
            F[ib] += math.pi - ang_a
            denom = d2 * math.sqrt(max(1e-30, d2 - q * q))
            da_dua = -ra * rb * (ra * (cb + ca * cab) + rb * (ca + cb * cab)) / denom
            J[ia, ia] += da_dua
            J[ia, ib] -= da_dua
            J[ib, ia] -= da_dua
            J[ib, ib] += da_dua

        for ia, ib, ic, cab, cbc, cca in case0:
            ra, rb, rc = r[ia], r[ib], r[ic]
            A2 = rb * rb + rc * rc + 2.0 * cbc * rb * rc
            B2 = rc * rc + ra * ra + 2.0 * cca * rc * ra
            C2 = ra * ra + rb * rb + 2.0 * cab * ra * rb
            A, B, C = math.sqrt(A2), math.sqrt(B2), math.sqrt(C2)

            dA2_b = 2.0 * rb * (rb + cbc * rc)
            dA2_c = 2.0 * rc * (rc + cbc * rb)
            dB2_c = 2.0 * rc * (rc + cca * ra)
            dB2_a = 2.0 * ra * (ra + cca * rc)
            dC2_a = 2.0 * ra * (ra + cab * rb)
            dC2_b = 2.0 * rb * (rb + cab * ra)

            for idx_v, s1_2, s2_2, sopp_2, s1, s2, ds1_u, ds2_u, dsopp_u in (
                (ia, B2, C2, A2, B, C, (dB2_a, 0.0, dB2_c), (dC2_a, dC2_b, 0.0), (0.0, dA2_b, dA2_c)),
                (ib, C2, A2, B2, C, A, (dC2_a, dC2_b, 0.0), (0.0, dA2_b, dA2_c), (dB2_a, 0.0, dB2_c)),
                (ic, A2, B2, C2, A, B, (0.0, dA2_b, dA2_c), (dB2_a, 0.0, dB2_c), (dC2_a, dC2_b, 0.0)),
            ):
                num = s1_2 + s2_2 - sopp_2
                den = 2.0 * s1 * s2
                cos_v = max(-1.0, min(1.0, num / den))
                ang_v = math.acos(cos_v)
                sin_v = math.sqrt(max(1e-30, 1.0 - cos_v * cos_v))
                F[idx_v] += ang_v
                for loc, iv_col in enumerate((ia, ib, ic)):
                    dnum = ds1_u[loc] + ds2_u[loc] - dsopp_u[loc]
                    dcos = dnum / den - cos_v * (ds1_u[loc] / (2.0 * s1_2) + ds2_u[loc] / (2.0 * s2_2))
                    J[idx_v, iv_col] += -dcos / sin_v

        return F, J

    u = np.zeros(m)
    for _ in range(60):
        F, J = eval_F_and_J(u)
        norm_F = float(np.linalg.norm(F))
        if norm_F < 1e-13:
            break
        du_red = np.linalg.solve(J[1:, 1:], -F[1:])
        du = np.zeros(m)
        du[1:] = du_red
        step = 1.0
        while step > 1e-6:
            u_try = u + step * du
            F_try, _ = eval_F_and_J(u_try)
            if float(np.linalg.norm(F_try)) < norm_F:
                u = u_try
                break
            step *= 0.5
        else:
            u = u + step * du

    F, _ = eval_F_and_J(u)
    if float(np.max(np.abs(F))) > 1e-10:
        raise RuntimeError(f"Circle packing failed to converge: max|F|={np.max(np.abs(F))}")
    r = np.exp(u)

    pos = {}
    first_c1 = next(t for t in case1 if t[0] == B1)
    _, ia0, ib0, ca0, cb0, cab0 = first_c1
    ya0 = r[ia0] * ca0
    yb0 = r[ib0] * cb0
    dab0 = math.sqrt(r[ia0] ** 2 + r[ib0] ** 2 + 2.0 * cab0 * r[ia0] * r[ib0])
    dx0 = math.sqrt(max(0.0, dab0 * dab0 - (yb0 - ya0) ** 2))
    pos[ia0] = (0.0, ya0)
    pos[ib0] = (-dx0, yb0)

    def place_from_edge(u_id, v_id, w_id, c_uw, c_vw):
        pu = pos[u_id]
        pv = pos[v_id]
        vx, vy = pv[0] - pu[0], pv[1] - pu[1]
        duv = math.hypot(vx, vy)
        duw = math.sqrt(r[u_id] ** 2 + r[w_id] ** 2 + 2.0 * c_uw * r[u_id] * r[w_id])
        dvw = math.sqrt(r[v_id] ** 2 + r[w_id] ** 2 + 2.0 * c_vw * r[v_id] * r[w_id])
        ex, ey = vx / duv, vy / duv
        nx, ny = -ey, ex
        xloc = (duv * duv + duw * duw - dvw * dvw) / (2.0 * duv)
        yloc = math.sqrt(max(0.0, duw * duw - xloc * xloc))
        pos[w_id] = (pu[0] + xloc * ex + yloc * nx, pu[1] + xloc * ey + yloc * ny)

    def sweep_layout(wall_normals):
        progress = True
        while len(pos) < m and progress:
            progress = False
            for ia, ib, ic, cab, cbc, cca in case0:
                in_a, in_b, in_c = ia in pos, ib in pos, ic in pos
                if in_a and in_b and not in_c:
                    place_from_edge(ia, ib, ic, cca, cbc)
                    progress = True
                elif in_b and in_c and not in_a:
                    place_from_edge(ib, ic, ia, cab, cca)
                    progress = True
                elif in_c and in_a and not in_b:
                    place_from_edge(ic, ia, ib, cbc, cab)
                    progress = True
            for B, ia, ib, ca, cb, cab in case1:
                if B not in wall_normals:
                    continue
                nB = wall_normals[B]
                tB = (-nB[1], nB[0])
                in_a, in_b = ia in pos, ib in pos
                if in_a and not in_b:
                    ya, yb = r[ia] * ca, r[ib] * cb
                    dab = math.sqrt(r[ia] ** 2 + r[ib] ** 2 + 2.0 * cab * r[ia] * r[ib])
                    dx = math.sqrt(max(0.0, dab * dab - (yb - ya) ** 2))
                    dy = yb - ya
                    pos[ib] = (pos[ia][0] - dx * tB[0] - dy * nB[0], pos[ia][1] - dx * tB[1] - dy * nB[1])
                    progress = True
                elif in_b and not in_a:
                    ya, yb = r[ia] * ca, r[ib] * cb
                    dab = math.sqrt(r[ia] ** 2 + r[ib] ** 2 + 2.0 * cab * r[ia] * r[ib])
                    dx = math.sqrt(max(0.0, dab * dab - (yb - ya) ** 2))
                    dy = ya - yb
                    pos[ia] = (pos[ib][0] + dx * tB[0] - dy * nB[0], pos[ib][1] + dx * tB[1] - dy * nB[1])
                    progress = True

    n_B1 = (0.0, -1.0)
    c_B1 = 0.0
    sweep_layout({B1: n_B1})

    n_L = (-math.sqrt(3.0) / 2.0, 0.5)
    n_R = (math.sqrt(3.0) / 2.0, 0.5)
    adj_to = {B1: [], B2: [], B3: []}
    for _, _, fa, fb, _ in edges:
        if fa in walls and fb not in walls:
            adj_to[fa].append((f_to_int[fb], cos_ang[(fa, fb)]))
        elif fb in walls and fa not in walls:
            adj_to[fb].append((f_to_int[fa], cos_ang[(fa, fb)]))

    best_wall = None
    best_err = 1e9
    for n2, n3 in ((n_L, n_R), (n_R, n_L)):
        vals2 = [n2[0] * pos[idx][0] + n2[1] * pos[idx][1] + r[idx] * c for idx, c in adj_to[B2] if idx in pos]
        vals3 = [n3[0] * pos[idx][0] + n3[1] * pos[idx][1] + r[idx] * c for idx, c in adj_to[B3] if idx in pos]
        if not vals2 or not vals3:
            continue
        err = (max(vals2) - min(vals2)) + (max(vals3) - min(vals3))
        if err < best_err:
            best_err = err
            best_wall = (n2, float(np.mean(vals2)), n3, float(np.mean(vals3)))

    if best_wall is None:
        raise RuntimeError("Could not determine B2/B3 walls")
    n_B2, c_B2, n_B3, c_B3 = best_wall

    if len(pos) < m:
        sweep_layout({B1: n_B1, B2: n_B2, B3: n_B3})
        vals2 = [n_B2[0] * pos[idx][0] + n_B2[1] * pos[idx][1] + r[idx] * c for idx, c in adj_to[B2]]
        vals3 = [n_B3[0] * pos[idx][0] + n_B3[1] * pos[idx][1] + r[idx] * c for idx, c in adj_to[B3]]
        c_B2 = float(np.mean(vals2))
        c_B3 = float(np.mean(vals3))
        best_err = (max(vals2) - min(vals2)) + (max(vals3) - min(vals3))

    if len(pos) != m:
        raise RuntimeError(f"Layout placed only {len(pos)}/{m} circles")
    if best_err > 1e-8:
        raise RuntimeError(f"Wall reconstruction error too large: {best_err}")

    def intersect_lines(na, ca, nb, cb):
        det = na[0] * nb[1] - na[1] * nb[0]
        return ((ca * nb[1] - na[1] * cb) / det, (na[0] * cb - ca * nb[0]) / det)

    p12 = intersect_lines(n_B1, c_B1, n_B2, c_B2)
    p23 = intersect_lines(n_B2, c_B2, n_B3, c_B3)
    p31 = intersect_lines(n_B3, c_B3, n_B1, c_B1)
    xc = (p12[0] + p23[0] + p31[0]) / 3.0
    yc = (p12[1] + p23[1] + p31[1]) / 3.0
    side_L = math.hypot(p12[0] - p23[0], p12[1] - p23[1])
    scale = 1.0 / max(side_L, float(np.max(r)) / 0.35)

    N = np.zeros((nF, 4))
    for idx, fi in enumerate(interior):
        xi = (pos[idx][0] - xc) * scale
        yi = (pos[idx][1] - yc) * scale
        ri = r[idx] * scale
        si = xi * xi + yi * yi - ri * ri
        N[fi] = (xi / ri, yi / ri, (1.0 - si) / (2.0 * ri), (1.0 + si) / (2.0 * ri))

    for B, nB, cB in ((B1, n_B1, c_B1), (B2, n_B2, c_B2), (B3, n_B3, c_B3)):
        cB_new = (cB - (nB[0] * xc + nB[1] * yc)) * scale
        N[B] = (nB[0], nB[1], -cB_new, cB_new)

    return N


# ==============================================================================
# 6. Polynomial System P(z), Exact Refinement, Contraction Certificate & Geometry
# ==============================================================================


def build_equation_system(model, N_init):
    """
    Constructs the square 4*nF polynomial system:
      - nF unit norm equations <N_i, N_i> - 1 = 0
      - nE edge Gram equations <N_i, N_j> + cos(theta_ij) = 0
      - n4 determinant equations det(N_f0, N_f1, N_f2, N_f3) = 0
      - 6 linear gauge equations z_{g_k} - c_k = 0 chosen via pivoted SVD nullspace
    Performs float64 Newton polish steps before computing Y_float and snapping gauge values.
    """
    nF = model["nF"]
    nV = model["nV"]
    edges = model["edges"]
    vert_facet_cyc = model["vert_facet_cyc"]
    vert_is4 = model["vert_is4"]
    dim = 4 * nF

    quad4_facets = [tuple(vert_facet_cyc[vi]) for vi in range(nV) if vert_is4[vi]]
    assert nF + len(edges) + len(quad4_facets) + 6 == dim

    def eval_geom_PJ(N_arr):
        P_g = np.zeros(dim - 6)
        J_g = np.zeros((dim - 6, dim))
        row = 0
        for i in range(nF):
            ni = N_arr[i]
            P_g[row] = ni[0] * ni[0] + ni[1] * ni[1] + ni[2] * ni[2] - ni[3] * ni[3] - 1.0
            J_g[row, 4 * i : 4 * i + 4] = [2.0 * ni[0], 2.0 * ni[1], 2.0 * ni[2], -2.0 * ni[3]]
            row += 1
        for _, _, fa, fb, ang in edges:
            na, nb = N_arr[fa], N_arr[fb]
            g = na[0] * nb[0] + na[1] * nb[1] + na[2] * nb[2] - na[3] * nb[3]
            P_g[row] = g + (0.5 if ang == 3 else 0.0)
            J_g[row, 4 * fa : 4 * fa + 4] = [nb[0], nb[1], nb[2], -nb[3]]
            J_g[row, 4 * fb : 4 * fb + 4] = [na[0], na[1], na[2], -na[3]]
            row += 1
        for f0, f1, f2, f3 in quad4_facets:
            M = N_arr[[f0, f1, f2, f3]]
            P_g[row] = float(np.linalg.det(M))
            for a, fa in enumerate((f0, f1, f2, f3)):
                rows3 = [r for r in range(4) if r != a]
                for b in range(4):
                    cols3 = [c for c in range(4) if c != b]
                    cof = ((-1) ** (a + b)) * float(np.linalg.det(M[np.ix_(rows3, cols3)]))
                    J_g[row, 4 * fa + b] = cof
            row += 1
        return P_g, J_g

    _, J_geom = eval_geom_PJ(N_init)
    _, _, Vt = np.linalg.svd(J_geom, full_matrices=True)
    K = Vt[-6:, :]

    K_work = K.copy()
    gauge_idx = []
    for _ in range(6):
        norms = np.sum(K_work * K_work, axis=0)
        for g in gauge_idx:
            norms[g] = -1.0
        best = int(np.argmax(norms))
        gauge_idx.append(best)
        col = K_work[:, best]
        col = col / np.linalg.norm(col)
        K_work = K_work - np.outer(col, col @ K_work)

    z_f = N_init.reshape(-1).copy()
    gauge_vals_f = [float(z_f[g]) for g in gauge_idx]

    # Float64 Newton polish so Y_float is accurate to ~1e-14
    for _ in range(5):
        P_g, J_g = eval_geom_PJ(z_f.reshape((nF, 4)))
        P_full = np.zeros(dim)
        P_full[: dim - 6] = P_g
        J_full = np.zeros((dim, dim))
        J_full[: dim - 6, :] = J_g
        for k, (g, gv) in enumerate(zip(gauge_idx, gauge_vals_f)):
            P_full[dim - 6 + k] = z_f[g] - gv
            J_full[dim - 6 + k, g] = 1.0
        if float(np.max(np.abs(P_full))) < 1e-14:
            break
        z_f = z_f - np.linalg.solve(J_full, P_full)

    _, J_g = eval_geom_PJ(z_f.reshape((nF, 4)))
    J_full = np.zeros((dim, dim))
    J_full[: dim - 6, :] = J_g
    for k, g in enumerate(gauge_idx):
        J_full[dim - 6 + k, g] = 1.0
    Y_float = np.linalg.inv(J_full)

    gauge_vals = [int(round(float(z_f[g]) * (1 << 52))) << (SHIFT - 52) for g in gauge_idx]
    N_polished = z_f.reshape((nF, 4))

    return {
        "nF": nF,
        "dim": dim,
        "edges": edges,
        "quad4_facets": quad4_facets,
        "gauge_idx": gauge_idx,
        "gauge_vals": gauge_vals,
        "Y_float": Y_float,
    }, N_polished


def det3_int_scaled(a00, a01, a02, a10, a11, a12, a20, a21, a22):
    t0 = a00 * ((a11 * a22 - a12 * a21) >> SHIFT)
    t1 = a01 * ((a10 * a22 - a12 * a20) >> SHIFT)
    t2 = a02 * ((a10 * a21 - a11 * a20) >> SHIFT)
    return (t0 - t1 + t2) >> SHIFT


def eval_P_point(sys_data, z_grid):
    nF = sys_data["nF"]
    out = []
    for i in range(nF):
        b = 4 * i
        x, y, z, t = z_grid[b], z_grid[b + 1], z_grid[b + 2], z_grid[b + 3]
        val = ((x * x + y * y + z * z - t * t) >> SHIFT) - UNIT
        out.append(val)
    for _, _, fa, fb, ang in sys_data["edges"]:
        ba, bb = 4 * fa, 4 * fb
        g = (
            z_grid[ba] * z_grid[bb]
            + z_grid[ba + 1] * z_grid[bb + 1]
            + z_grid[ba + 2] * z_grid[bb + 2]
            - z_grid[ba + 3] * z_grid[bb + 3]
        ) >> SHIFT
        if ang == 3:
            g += UNIT >> 1
        out.append(g)
    for f0, f1, f2, f3 in sys_data["quad4_facets"]:
        M = [z_grid[4 * f : 4 * f + 4] for f in (f0, f1, f2, f3)]
        c0 = det3_int_scaled(M[1][1], M[1][2], M[1][3], M[2][1], M[2][2], M[2][3], M[3][1], M[3][2], M[3][3])
        c1 = det3_int_scaled(M[1][0], M[1][2], M[1][3], M[2][0], M[2][2], M[2][3], M[3][0], M[3][2], M[3][3])
        c2 = det3_int_scaled(M[1][0], M[1][1], M[1][3], M[2][0], M[2][1], M[2][3], M[3][0], M[3][1], M[3][3])
        c3 = det3_int_scaled(M[1][0], M[1][1], M[1][2], M[2][0], M[2][1], M[2][2], M[3][0], M[3][1], M[3][2])
        d = (M[0][0] * c0 - M[0][1] * c1 + M[0][2] * c2 - M[0][3] * c3) >> SHIFT
        out.append(d)
    for g_idx, g_val in zip(sys_data["gauge_idx"], sys_data["gauge_vals"]):
        out.append(z_grid[g_idx] - g_val)
    return out


def refine_solution(sys_data, N_init, iters=25):
    """Refines z0 on the 2^-384 Z grid using exact dyadic quasi-Newton z <- z - Y P(z)."""
    dim = sys_data["dim"]
    Y_float = sys_data["Y_float"]
    max_Y = float(np.max(np.abs(Y_float)))
    s_Y = 46 - int(math.floor(math.log2(max_Y)))
    Y_int_np = np.round(Y_float * (2.0**s_Y)).astype(np.int64)
    Y_rows = [row.tolist() for row in Y_int_np]

    z_f = N_init.reshape(-1)
    z_grid = [int(round(float(v) * (1 << 52))) << (SHIFT - 52) for v in z_f]

    for _ in range(iters):
        P_val = eval_P_point(sys_data, z_grid)
        max_p = max(abs(v) for v in P_val)
        if max_p < (1 << (SHIFT - 290)):
            break
        new_z = [0] * dim
        for i in range(dim):
            s = sum(y * p for y, p in zip(Y_rows[i], P_val))
            if s_Y >= 0:
                step = (s + (1 << (s_Y - 1))) >> s_Y
            else:
                step = s << (-s_Y)
            new_z[i] = z_grid[i] - step
        z_grid = new_z

    return z_grid, Y_int_np, s_Y


def iv_det3_grid(a00, a01, a02, a10, a11, a12, a20, a21, a22):
    t0 = iv_mul(a00, iv_sub(iv_mul(a11, a22), iv_mul(a12, a21)))
    t1 = iv_mul(a01, iv_sub(iv_mul(a10, a22), iv_mul(a12, a20)))
    t2 = iv_mul(a02, iv_sub(iv_mul(a10, a21), iv_mul(a11, a20)))
    return iv_add(iv_sub(t0, t1), t2)


def scaled_frac(num: int, shift: int) -> Fraction:
    return Fraction(num, 1 << shift) if shift >= 0 else Fraction(num << (-shift), 1)


def certify_contraction(sys_data, z0_grid, Y_int_np, s_Y, r_exp=160):
    """
    Rigorous outward-rounded Banach contraction certificate on X = z0 + [-2^-r_exp, 2^-r_exp]^dim.
    Uses exact int64 24-bit limb arithmetic for Y * M (zero float rounding assumptions)
    plus exact interval error bounds for DP(X) - M.
    Returns (passed: bool, delta_frac, q_frac).
    """
    nF = sys_data["nF"]
    dim = sys_data["dim"]
    r_grid = 1 << (SHIFT - r_exp)
    r_frac = Fraction(1, 1 << r_exp)

    # 1. Evaluate P(z0) in outward-rounded interval arithmetic
    P0_iv = []
    for i in range(nF):
        b = 4 * i
        x = (z0_grid[b], z0_grid[b])
        y = (z0_grid[b + 1], z0_grid[b + 1])
        z = (z0_grid[b + 2], z0_grid[b + 2])
        t = (z0_grid[b + 3], z0_grid[b + 3])
        val = iv_sub(iv_sub(iv_add(iv_add(iv_sqr(x), iv_sqr(y)), iv_sqr(z)), iv_sqr(t)), (UNIT, UNIT))
        P0_iv.append(val)
    half_iv = (UNIT >> 1, UNIT >> 1)
    for _, _, fa, fb, ang in sys_data["edges"]:
        ba, bb = 4 * fa, 4 * fb
        g = (0, 0)
        for d in range(3):
            g = iv_add(g, iv_mul((z0_grid[ba + d], z0_grid[ba + d]), (z0_grid[bb + d], z0_grid[bb + d])))
        g = iv_sub(g, iv_mul((z0_grid[ba + 3], z0_grid[ba + 3]), (z0_grid[bb + 3], z0_grid[bb + 3])))
        if ang == 3:
            g = iv_add(g, half_iv)
        P0_iv.append(g)
    for f0, f1, f2, f3 in sys_data["quad4_facets"]:
        M = [[(z0_grid[4 * f + c], z0_grid[4 * f + c]) for c in range(4)] for f in (f0, f1, f2, f3)]
        c0 = iv_det3_grid(M[1][1], M[1][2], M[1][3], M[2][1], M[2][2], M[2][3], M[3][1], M[3][2], M[3][3])
        c1 = iv_det3_grid(M[1][0], M[1][2], M[1][3], M[2][0], M[2][2], M[2][3], M[3][0], M[3][2], M[3][3])
        c2 = iv_det3_grid(M[1][0], M[1][1], M[1][3], M[2][0], M[2][1], M[2][3], M[3][0], M[3][1], M[3][3])
        c3 = iv_det3_grid(M[1][0], M[1][1], M[1][2], M[2][0], M[2][1], M[2][2], M[3][0], M[3][1], M[3][2])
        d_iv = iv_sub(
            iv_add(iv_sub(iv_mul(M[0][0], c0), iv_mul(M[0][1], c1)), iv_mul(M[0][2], c2)),
            iv_mul(M[0][3], c3),
        )
        P0_iv.append(d_iv)
    for g_idx, g_val in zip(sys_data["gauge_idx"], sys_data["gauge_vals"]):
        diff = z0_grid[g_idx] - g_val
        P0_iv.append((diff, diff))

    Y_rows = [row.tolist() for row in Y_int_np]
    max_delta_num = 0
    for i in range(dim):
        lo_acc = 0
        hi_acc = 0
        for y, (plo, phi) in zip(Y_rows[i], P0_iv):
            if y >= 0:
                lo_acc += y * plo
                hi_acc += y * phi
            else:
                lo_acc += y * phi
                hi_acc += y * plo
        m_i = max(-lo_acc, hi_acc)
        if m_i > max_delta_num:
            max_delta_num = m_i
    delta_frac = scaled_frac(max_delta_num, s_Y + SHIFT)

    # 2. Evaluate sparse DP(X) on box X = z0 + [-r_grid, r_grid]^dim
    X_iv = [(v - r_grid, v + r_grid) for v in z0_grid]
    sparse_dp = []
    row = 0
    for i in range(nF):
        b = 4 * i
        for d in range(3):
            xlo, xhi = X_iv[b + d]
            sparse_dp.append((row, b + d, 2 * xlo, 2 * xhi))
        tlo, thi = X_iv[b + 3]
        sparse_dp.append((row, b + 3, -2 * thi, -2 * tlo))
        row += 1
    for _, _, fa, fb, _ in sys_data["edges"]:
        ba, bb = 4 * fa, 4 * fb
        for d in range(3):
            sparse_dp.append((row, ba + d, X_iv[bb + d][0], X_iv[bb + d][1]))
            sparse_dp.append((row, bb + d, X_iv[ba + d][0], X_iv[ba + d][1]))
        sparse_dp.append((row, ba + 3, -X_iv[bb + 3][1], -X_iv[bb + 3][0]))
        sparse_dp.append((row, bb + 3, -X_iv[ba + 3][1], -X_iv[ba + 3][0]))
        row += 1
    for f0, f1, f2, f3 in sys_data["quad4_facets"]:
        f_list = (f0, f1, f2, f3)
        M = [[X_iv[4 * f + c] for c in range(4)] for f in f_list]
        for a, fa in enumerate(f_list):
            r3 = [r for r in range(4) if r != a]
            for b in range(4):
                c3 = [c for c in range(4) if c != b]
                cof = iv_det3_grid(
                    M[r3[0]][c3[0]], M[r3[0]][c3[1]], M[r3[0]][c3[2]],
                    M[r3[1]][c3[0]], M[r3[1]][c3[1]], M[r3[1]][c3[2]],
                    M[r3[2]][c3[0]], M[r3[2]][c3[1]], M[r3[2]][c3[2]],
                )
                if (a + b) % 2 == 1:
                    cof = iv_neg(cof)
                sparse_dp.append((row, 4 * fa + b, cof[0], cof[1]))
        row += 1
    for g_idx in sys_data["gauge_idx"]:
        sparse_dp.append((row, g_idx, UNIT, UNIT))
        row += 1

    # 3. Split DP(X) = M + E with M on 48-bit integer scale 2^-s_M and exact error E on 2^-SHIFT
    max_mid = 1
    mids = []
    for k, j, lo, hi in sparse_dp:
        mid = (lo + hi) >> 1
        rad = max(mid - lo, hi - mid)
        mids.append((k, j, mid, rad))
        am = abs(mid)
        if am > max_mid:
            max_mid = am

    s_M = SHIFT + 46 - (max_mid.bit_length() - 1)
    sh_diff = SHIFT - s_M
    assert sh_diff >= 0

    B_MASK = (1 << 24) - 1
    Y_lo = (Y_int_np & B_MASK).astype(np.int64)
    Y_hi = ((Y_int_np - Y_lo) >> 24).astype(np.int64)

    acc_hh = np.zeros((dim, dim), dtype=np.int64)
    acc_hl = np.zeros((dim, dim), dtype=np.int64)
    acc_lh = np.zeros((dim, dim), dtype=np.int64)
    acc_ll = np.zeros((dim, dim), dtype=np.int64)
    E_row_sum = [0] * dim

    half_sh = 1 << (sh_diff - 1) if sh_diff > 0 else 0
    for k, j, mid, rad in mids:
        m_int = (mid + half_sh) >> sh_diff if sh_diff > 0 else (mid << (-sh_diff))
        trunc = abs(mid - (m_int << sh_diff))
        E_row_sum[k] += rad + trunc
        m_lo = m_int & B_MASK
        m_hi = (m_int - m_lo) >> 24
        acc_hh[:, j] += Y_hi[:, k] * m_hi
        acc_hl[:, j] += Y_hi[:, k] * m_lo
        acc_lh[:, j] += Y_lo[:, k] * m_hi
        acc_ll[:, j] += Y_lo[:, k] * m_lo

    s_YM = s_Y + s_M
    one_YM = 1 << s_YM
    Y_abs_rows = [np.abs(row).tolist() for row in Y_int_np]
    hh_list = acc_hh.tolist()
    hl_list = acc_hl.tolist()
    lh_list = acc_lh.tolist()
    ll_list = acc_ll.tolist()

    q_frac = Fraction(0)
    for i in range(dim):
        rhh, rhl, rlh, rll = hh_list[i], hl_list[i], lh_list[i], ll_list[i]
        row_norm = 0
        for j in range(dim):
            val = (rhh[j] << 48) + ((rhl[j] + rlh[j]) << 24) + rll[j]
            diff = (one_YM - val) if i == j else -val
            row_norm += abs(diff)
        err_i = sum(ya * er for ya, er in zip(Y_abs_rows[i], E_row_sum))
        q_i = scaled_frac(row_norm, s_YM) + scaled_frac(err_i, s_Y + SHIFT)
        if q_i > q_frac:
            q_frac = q_i

    passed = (q_frac < 1) and (delta_frac + q_frac * r_frac < r_frac)
    return passed, delta_frac, q_frac


def solve_3x3_iv(rows, rhs):
    detA = iv_det3_grid(
        rows[0][0], rows[0][1], rows[0][2],
        rows[1][0], rows[1][1], rows[1][2],
        rows[2][0], rows[2][1], rows[2][2],
    )
    if detA[0] <= 0 <= detA[1]:
        raise ValueError("Singular vertex-solving triple")
    dx = iv_det3_grid(
        rhs[0], rows[0][1], rows[0][2],
        rhs[1], rows[1][1], rows[1][2],
        rhs[2], rows[2][1], rows[2][2],
    )
    dy = iv_det3_grid(
        rows[0][0], rhs[0], rows[0][2],
        rows[1][0], rhs[1], rows[1][2],
        rows[2][0], rhs[2], rows[2][2],
    )
    dz = iv_det3_grid(
        rows[0][0], rows[0][1], rhs[0],
        rows[1][0], rows[1][1], rhs[1],
        rows[2][0], rows[2][1], rhs[2],
    )
    return (iv_div(dx, detA), iv_div(dy, detA), iv_div(dz, detA))


def iv_v3_dot(a, b):
    return iv_add(iv_add(iv_mul(a[0], b[0]), iv_mul(a[1], b[1])), iv_mul(a[2], b[2]))


def iv_v3_cross(a, b):
    return (
        iv_sub(iv_mul(a[1], b[2]), iv_mul(a[2], b[1])),
        iv_sub(iv_mul(a[2], b[0]), iv_mul(a[0], b[2])),
        iv_sub(iv_mul(a[0], b[1]), iv_mul(a[1], b[0])),
    )


def find_positive_spanning_quad_gjk(U, try_picks):
    """
    Pure-NumPy GJK (Gilbert-Johnson-Keerthi) search for 4 unit vectors in R^3
    whose open convex hull contains 0, followed by exact interval certification
    via try_picks(quad). No SciPy dependency.
    """
    n = len(U)

    def closest_point_simplex(S):
        k = len(S)
        if k == 1:
            return U[S[0]], S, False
        if k == 2:
            a, b = U[S[0]], U[S[1]]
            ab = b - a
            d2 = float(np.dot(ab, ab))
            if d2 > 1e-24:
                t = -float(np.dot(a, ab)) / d2
                if 1e-12 < t < 1.0 - 1e-12:
                    return a + t * ab, S, False
            if float(np.dot(a, a)) <= float(np.dot(b, b)):
                return a, [S[0]], False
            return b, [S[1]], False
        if k == 3:
            a, b, c = U[S[0]], U[S[1]], U[S[2]]
            e1 = b - a
            e2 = c - a
            g00 = float(np.dot(e1, e1))
            g01 = float(np.dot(e1, e2))
            g11 = float(np.dot(e2, e2))
            det = g00 * g11 - g01 * g01
            if det > 1e-24:
                r0 = -float(np.dot(a, e1))
                r1 = -float(np.dot(a, e2))
                u = (r0 * g11 - r1 * g01) / det
                v = (g00 * r1 - g01 * r0) / det
                if u > 1e-12 and v > 1e-12 and u + v < 1.0 - 1e-12:
                    return a + u * e1 + v * e2, S, False
            best_p, best_s, best_d2 = None, None, float("inf")
            for pair in ((S[0], S[1]), (S[1], S[2]), (S[0], S[2])):
                p, s_sub, _ = closest_point_simplex(list(pair))
                d2 = float(np.dot(p, p))
                if d2 < best_d2:
                    best_p, best_s, best_d2 = p, s_sub, d2
            return best_p, best_s, False
        # k == 4: check if 0 is strictly inside tetrahedron
        M = np.vstack([np.ones(4), U[S].T])
        try:
            w = np.linalg.solve(M, np.array([1.0, 0.0, 0.0, 0.0]))
            if np.all(w > 1e-9):
                return np.zeros(3), S, True
        except np.linalg.LinAlgError:
            pass
        best_p, best_s, best_d2 = None, None, float("inf")
        for drop in range(4):
            tri = [S[i] for i in range(4) if i != drop]
            p, s_sub, _ = closest_point_simplex(tri)
            d2 = float(np.dot(p, p))
            if d2 < best_d2:
                best_p, best_s, best_d2 = p, s_sub, d2
        return best_p, best_s, False

    # Try GJK from several starting vertices
    for start in range(min(n, 16)):
        S = [start]
        for _ in range(100):
            p, S, contains_zero = closest_point_simplex(S)
            if contains_zero:
                if try_picks(S):
                    return True
                break
            if float(np.dot(p, p)) < 1e-18:
                break
            dots = U @ p
            j = int(np.argmin(dots))
            if dots[j] >= 0.0 or j in S:
                break
            S = S + [j]

    # Fallback: extremal directions + random quadruples
    dirs = [
        (1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1),
        (1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1),
        (-1, -1, 1), (-1, 1, -1), (1, -1, -1), (-1, -1, -1),
    ]
    ext = list({int(np.argmax(U @ np.array(d, dtype=float))) for d in dirs})
    for quad in itertools.combinations(ext, 4):
        M = np.vstack([np.ones(4), U[list(quad)].T])
        try:
            w = np.linalg.solve(M, np.array([1.0, 0.0, 0.0, 0.0]))
            if np.all(w > 1e-9) and try_picks(list(quad)):
                return True
        except np.linalg.LinAlgError:
            pass

    rng = random.Random(42)
    for _ in range(1500):
        quad = rng.sample(range(n), 4)
        M = np.vstack([np.ones(4), U[quad].T])
        try:
            w = np.linalg.solve(M, np.array([1.0, 0.0, 0.0, 0.0]))
            if np.all(w > 1e-9) and try_picks(quad):
                return True
        except np.linalg.LinAlgError:
            pass

    return False


def verify_geometry_and_get_vertices(model, z0_grid, r_exp=160):
    """
    Certifies strict geometric margins across the entire isolating box X:
      - Origin (0,0,0) strictly inside P (t_i > 0 for all facets)
      - Positive spanning normals (4 normals positively spanning R^3 -> bounded in Klein ball),
        discovered via GJK and strictly certified in 2^-384 interval arithmetic
      - Independent vertex-solving triples, strict nonincident slacks < 0,
        finite vertices strictly inside Klein ball, ideal vertices certified null via Gram identities
      - Pairwise distinct vertices and noncollinear facet vertices.
    """
    nF, nV = model["nF"], model["nV"]
    r_grid = 1 << (SHIFT - r_exp)
    N_iv = [[(z0_grid[4 * i + d] - r_grid, z0_grid[4 * i + d] + r_grid) for d in range(4)] for i in range(nF)]

    for i in range(nF):
        if N_iv[i][3][0] <= 0:
            return False, None, None, "origin not strictly inside P"

    N_mid = np.array(
        [[((N_iv[i][d][0] + N_iv[i][d][1]) >> 1) / float(UNIT) for d in range(3)] for i in range(nF)],
        dtype=float,
    )
    U = N_mid / np.linalg.norm(N_mid, axis=1, keepdims=True)

    def try_picks(picks):
        if len(set(picks)) != 4:
            return False
        try:
            cols = [N_iv[picks[k]][:3] for k in range(3)]
            rows_m = [[cols[c][r] for c in range(3)] for r in range(3)]
            rhs_m = [iv_neg(N_iv[picks[3]][r]) for r in range(3)]
            lams = solve_3x3_iv(rows_m, rhs_m)
            return all(lam[0] > 0 for lam in lams)
        except ValueError:
            return False

    if not find_positive_spanning_quad_gjk(U, try_picks):
        return False, None, None, "failed to certify positive spanning normals"

    V_iv = []
    vert_facet_cyc = model["vert_facet_cyc"]
    vert_facets = model["vert_facets"]
    vert_type = model["vert_type"]

    for vi in range(nV):
        fcyc = vert_facet_cyc[vi]
        f_triple = fcyc[:3]
        rows_m = [N_iv[f][:3] for f in f_triple]
        rhs_m = [N_iv[f][3] for f in f_triple]
        try:
            pv = solve_3x3_iv(rows_m, rhs_m)
        except ValueError as exc:
            return False, None, None, f"vertex {vi} solve failed: {exc}"
        V_iv.append(pv)

        inc = vert_facets[vi]
        for j in range(nF):
            if j in inc:
                continue
            slack = iv_sub(
                iv_add(iv_add(iv_mul(N_iv[j][0], pv[0]), iv_mul(N_iv[j][1], pv[1])), iv_mul(N_iv[j][2], pv[2])),
                N_iv[j][3],
            )
            if slack[1] >= 0:
                return False, None, None, f"nonincident slack failed at v={vi}, f={j}"

        vt = vert_type[vi]
        if vt == "finite":
            r2 = iv_add(iv_add(iv_sqr(pv[0]), iv_sqr(pv[1])), iv_sqr(pv[2]))
            if r2[1] >= UNIT:
                return False, None, None, f"finite vertex {vi} not strictly inside Klein ball"
        elif vt == "ideal3":
            tsum = iv_add(iv_add(N_iv[fcyc[0]][3], N_iv[fcyc[1]][3]), N_iv[fcyc[2]][3])
            if tsum[0] <= 0:
                return False, None, None, f"ideal3 vertex {vi} time sum <= 0"
        elif vt == "ideal4":
            for ia, ib in ((fcyc[0], fcyc[2]), (fcyc[1], fcyc[3])):
                g = iv_sub(
                    iv_add(
                        iv_add(iv_mul(N_iv[ia][0], N_iv[ib][0]), iv_mul(N_iv[ia][1], N_iv[ib][1])),
                        iv_mul(N_iv[ia][2], N_iv[ib][2]),
                    ),
                    iv_mul(N_iv[ia][3], N_iv[ib][3]),
                )
                if g[1] >= 0:
                    return False, None, None, f"ideal4 vertex {vi} opposite Gram >= 0"

    # Pairwise distinct vertices
    for u in range(nV):
        vu = V_iv[u]
        for v in range(u + 1, nV):
            vv = V_iv[v]
            if not any(vu[d][1] < vv[d][0] or vv[d][1] < vu[d][0] for d in range(3)):
                return False, None, None, f"vertices {u} and {v} not strictly separated"

    # Noncollinear facet vertices
    for fi, cyc in enumerate(model["facet_cycles"]):
        v0, v1, v2 = V_iv[cyc[0]], V_iv[cyc[1]], V_iv[cyc[2]]
        e1 = tuple(iv_sub(v1[d], v0[d]) for d in range(3))
        e2 = tuple(iv_sub(v2[d], v0[d]) for d in range(3))
        cr = iv_v3_cross(e1, e2)
        if not any(cr[d][0] > 0 or cr[d][1] < 0 for d in range(3)):
            return False, None, None, f"facet {fi} first 3 vertices may be collinear"

    return True, N_iv, V_iv, "ok"


# ==============================================================================
# 7. Exact Interval Covolume via Boundary Lobachevsky Formula (Appendix A)
# ==============================================================================


def iv_edge_flux(p, q, p_ideal, q_ideal):
    """
    Computes exact outward-rounded boundary flux of oriented segment p -> q in the unit disk:
      u = (q - p)/||q - p||, h = det(u, p), d = |h|, alpha = acos(d), theta = atan((pt.u)/d)
      flux = sign(h)/4 * (H(theta_q) - H(theta_p))
      H(theta) = -Lambda(alpha + theta) + Lambda(alpha - theta) + 2*Lambda(pi/2 + theta).
    """
    dx = iv_sub(q[0], p[0])
    dy = iv_sub(q[1], p[1])
    L = iv_sqrt(iv_add(iv_sqr(dx), iv_sqr(dy)))
    ux = iv_div(dx, L)
    uy = iv_div(dy, L)
    h = iv_sub(iv_mul(ux, p[1]), iv_mul(uy, p[0]))

    if h[0] <= 0 <= h[1]:
        sup_h = max(-h[0], h[1])
        if sup_h * 2 >= UNIT:
            raise ValueError("h straddles zero with sup|h| >= 1/2")
        return (-2 * sup_h, 2 * sup_h)

    sgn_h = 1 if h[0] > 0 else -1
    d = h if sgn_h > 0 else iv_neg(h)
    alpha = iv_acos(d)

    def eval_H(pt, is_ideal):
        proj = iv_add(iv_mul(pt[0], ux), iv_mul(pt[1], uy))
        if is_ideal:
            if proj[0] > 0:
                two_a = (2 * alpha[0], 2 * alpha[1])
                t2 = iv_lambda(iv_add(HALF_PI_IV, alpha))
                return iv_add(iv_neg(iv_lambda(two_a)), (2 * t2[0], 2 * t2[1]))
            elif proj[1] < 0:
                two_a = (2 * alpha[0], 2 * alpha[1])
                t2 = iv_lambda(iv_sub(HALF_PI_IV, alpha))
                return iv_add(iv_lambda(two_a), (2 * t2[0], 2 * t2[1]))
            else:
                raise ValueError("Ideal vertex projection straddles zero")
        theta = iv_atan(iv_div(proj, d))
        t1 = iv_neg(iv_lambda(iv_add(alpha, theta)))
        t2 = iv_lambda(iv_sub(alpha, theta))
        l3 = iv_lambda(iv_add(HALF_PI_IV, theta))
        t3 = (2 * l3[0], 2 * l3[1])
        return iv_add(iv_add(t1, t2), t3)

    Hp = eval_H(p, p_ideal)
    Hq = eval_H(q, q_ideal)
    diff = iv_sub(Hq, Hp)
    if sgn_h < 0:
        diff = iv_neg(diff)
    return (diff[0] >> 2, -((-diff[1]) >> 2))


def compute_covolume_iv(model, N_iv, V_iv):
    """
    Computes rigorous outward-rounded hyperbolic covolume enclosure by coning from an
    ideal apex and summing boundary fluxes of all projected non-apex facets.
    """
    nV, nF = model["nV"], model["nF"]
    vert_type = model["vert_type"]
    vert_facet_cyc = model["vert_facet_cyc"]
    vert_facets = model["vert_facets"]
    facet_cycles = model["facet_cycles"]

    v_apex = next(vi for vi in range(nV) if vert_type[vi] == "ideal3")
    af0, af1, af2 = vert_facet_cyc[v_apex]
    V_null = [iv_add(iv_add(N_iv[af0][d], N_iv[af1][d]), N_iv[af2][d]) for d in range(4)]
    e3 = tuple(iv_div(V_null[d], V_null[3]) for d in range(3))

    e3_mid = [((e3[d][0] + e3[d][1]) >> 1) / float(UNIT) for d in range(3)]
    ref = (
        (iv_from_int(1), iv_from_int(0), iv_from_int(0))
        if abs(e3_mid[0]) < 0.8
        else (iv_from_int(0), iv_from_int(1), iv_from_int(0))
    )
    proj = iv_v3_dot(ref, e3)
    u1 = tuple(iv_sub(ref[d], iv_mul(proj, e3[d])) for d in range(3))
    norm_u1 = iv_sqrt(iv_v3_dot(u1, u1))
    e1 = tuple(iv_div(u1[d], norm_u1) for d in range(3))
    e2 = iv_v3_cross(e3, e1)

    r_rows = (e1, tuple(iv_neg(x) for x in e2), tuple(iv_neg(x) for x in e3))

    def rot_v3(v):
        return (iv_v3_dot(r_rows[0], v), iv_v3_dot(r_rows[1], v), iv_v3_dot(r_rows[2], v))

    one = (UNIT, UNIT)
    xy_iv = {}
    for vi in range(nV):
        if vi == v_apex:
            continue
        rv = rot_v3(V_iv[vi])
        denom = iv_add(one, rv[2])
        if denom[0] <= 0:
            raise ValueError(f"Vertex {vi} too close to apex")
        xy_iv[vi] = (iv_div(rv[0], denom), iv_div(rv[1], denom))

    apex_facets = vert_facets[v_apex]
    total_vol = (0, 0)
    poly_signs = []
    tet_count = 0

    for fi in range(nF):
        if fi in apex_facets:
            continue
        cyc = facet_cycles[fi]
        tet_count += len(cyc) - 2
        rn = rot_v3(N_iv[fi][:3])
        ti = N_iv[fi][3]
        inv_r = iv_add(ti, rn[2])
        if inv_r[0] <= 0:
            raise ValueError(f"Non-apex facet {fi} has inv_r <= 0")
        rf = iv_div(one, inv_r)
        cx = iv_mul(rn[0], rf)
        cy = iv_mul(rn[1], rf)

        pts2 = []
        ideals = []
        for vi in cyc:
            vx, vy = xy_iv[vi]
            pts2.append((iv_div(iv_sub(vx, cx), rf), iv_div(iv_sub(vy, cy), rf)))
            ideals.append(vert_type[vi] != "finite")

        area2 = (0, 0)
        L = len(pts2)
        for k in range(L):
            p = pts2[k]
            q = pts2[(k + 1) % L]
            area2 = iv_add(area2, iv_sub(iv_mul(p[0], q[1]), iv_mul(q[0], p[1])))
        if area2[0] > 0:
            poly_signs.append(1)
            ordered = list(zip(pts2, ideals))
        elif area2[1] < 0:
            poly_signs.append(-1)
            ordered = list(reversed(list(zip(pts2, ideals))))
        else:
            raise ValueError(f"Degenerate projected polygon for facet {fi}")

        f_vol = (0, 0)
        for k in range(L):
            p, pi_id = ordered[k]
            q, qi_id = ordered[(k + 1) % L]
            f_vol = iv_add(f_vol, iv_edge_flux(p, q, pi_id, qi_id))
        if f_vol[0] <= 0:
            raise ValueError(f"Non-positive facet volume at facet {fi}: {f_vol}")
        total_vol = iv_add(total_vol, f_vol)

    if len(set(poly_signs)) != 1:
        raise ValueError("Inconsistent projected polygon orientations")

    return total_vol, tet_count


def run_volume_positive_controls():
    """Positive controls: regular ideal tetrahedron (3*Lambda(pi/3)) & octahedron (8*Lambda(pi/4))."""
    one = (UNIT, UNIT)
    zero = (0, 0)
    half = (UNIT >> 1, UNIT >> 1)
    s3_2 = iv_div(iv_sqrt(iv_from_int(3)), iv_from_int(2))

    tet_pts = [(one, zero), (iv_neg(half), s3_2), (iv_neg(half), iv_neg(s3_2))]
    tet_vol = (0, 0)
    for k in range(3):
        tet_vol = iv_add(tet_vol, iv_edge_flux(tet_pts[k], tet_pts[(k + 1) % 3], True, True))
    third_pi = (_fdiv(PI_IV[0], 3), _cdiv(PI_IV[1], 3))
    l_pi3 = iv_lambda(third_pi)
    tet_exact = (3 * l_pi3[0], 3 * l_pi3[1])
    assert max(tet_vol[0], tet_exact[0]) <= min(tet_vol[1], tet_exact[1]), "Ideal tetrahedron control failed"

    sq_pts = [(one, zero), (zero, one), (iv_neg(one), zero), (zero, iv_neg(one))]
    pyr_vol = (0, 0)
    for k in range(4):
        pyr_vol = iv_add(pyr_vol, iv_edge_flux(sq_pts[k], sq_pts[(k + 1) % 4], True, True))
    oct_vol = (2 * pyr_vol[0], 2 * pyr_vol[1])
    quarter_pi = (PI_IV[0] >> 2, -((-PI_IV[1]) >> 2))
    l_pi4 = iv_lambda(quarter_pi)
    oct_exact = (8 * l_pi4[0], 8 * l_pi4[1])
    assert max(oct_vol[0], oct_exact[0]) <= min(oct_vol[1], oct_exact[1]), "Ideal octahedron control failed"
    return True


# ==============================================================================
# 8. Non-Arithmeticity Check (Certified Non-Integral (2 G_ij)^2)
# ==============================================================================


def verify_non_arithmeticity(model, N_iv, target_bounds, pair_only=None):
    """
    Certifies a non-adjacent pair (i, j) whose exact interval for (2 G_ij)^2 lies
    strictly inside (target_lo, target_hi) of Table 1 (consecutive integers).
    If pair_only=(i, j) is given, tests only that specific pair (used for negative control).
    """
    nF = model["nF"]
    facet_adj = model["facet_adj"]
    t_lo, t_hi = target_bounds
    assert t_hi == t_lo + 1

    if pair_only is not None:
        candidates = [pair_only]
    else:
        N_mid = np.array([[((N_iv[i][d][0] + N_iv[i][d][1]) >> 1) / float(UNIT) for d in range(4)] for i in range(nF)])
        J = np.diag([1.0, 1.0, 1.0, -1.0])
        G = N_mid @ J @ N_mid.T
        vals = 4.0 * G * G

        candidates = []
        for i in range(nF):
            for j in range(i + 1, nF):
                if (i, j) in facet_adj:
                    continue
                v = float(vals[i, j])
                if t_lo - 0.1 < v < t_hi + 0.1:
                    candidates.append((i, j))

    lo_grid = t_lo << SHIFT
    hi_grid = t_hi << SHIFT
    for i, j in candidates:
        g = iv_sub(
            iv_add(
                iv_add(iv_mul(N_iv[i][0], N_iv[j][0]), iv_mul(N_iv[i][1], N_iv[j][1])),
                iv_mul(N_iv[i][2], N_iv[j][2]),
            ),
            iv_mul(N_iv[i][3], N_iv[j][3]),
        )
        sq = iv_sqr((2 * g[0], 2 * g[1]))
        if sq[0] > lo_grid and sq[1] < hi_grid:
            return True, (i, j), sq

    return False, None, None


# ==============================================================================
# 9. Model Point Configurations & Fast Exact Gale Search for Interior n=7
# ==============================================================================


def get_sphere_n7_int_pts():
    """
    7 exact rational points on the unit sphere S^2:
      P(t) = ((1 - t^2 - t^4)/(1 + t^2 + t^4), 2t/(1+t^2+t^4), 2t^2/(1+t^2+t^4)), t=1..7.
    Scaled by LCM of denominators to exact integers (affine type is unchanged).
    """
    frac_pts = []
    denoms = []
    for t in range(1, 8):
        d = 1 + t * t + t**4
        p = (Fraction(1 - t * t - t**4, d), Fraction(2 * t, d), Fraction(2 * t * t, d))
        assert p[0] ** 2 + p[1] ** 2 + p[2] ** 2 == 1
        frac_pts.append(p)
        denoms.append(d)
    L = 1
    for d in denoms:
        L = math.lcm(L, d)
    return [(int(p[0] * L), int(p[1] * L), int(p[2] * L)) for p in frac_pts]


def quick_covolume_float(model, N_init):
    """Fast machine-precision float64 covolume estimate using 28-term Lobachevsky series."""
    nV, nF = model["nV"], model["nF"]
    vert_type = model["vert_type"]
    vert_facet_cyc = model["vert_facet_cyc"]
    vert_facets = model["vert_facets"]
    facet_cycles = model["facet_cycles"]

    V = np.zeros((nV, 3))
    for vi in range(nV):
        f3 = vert_facet_cyc[vi][:3]
        A = N_init[list(f3), :3]
        b = N_init[list(f3), 3]
        V[vi] = np.linalg.solve(A, b)

    v_apex = next(vi for vi in range(nV) if vert_type[vi] == "ideal3")
    e3 = V[v_apex] / np.linalg.norm(V[v_apex])
    ref = np.array([1.0, 0.0, 0.0]) if abs(e3[0]) < 0.8 else np.array([0.0, 1.0, 0.0])
    e1 = ref - np.dot(ref, e3) * e3
    e1 /= np.linalg.norm(e1)
    e2 = np.cross(e3, e1)
    R = np.vstack([e1, -e2, -e3])

    def lob_f(x):
        x = x - round(x / math.pi) * math.pi
        if abs(x) < 1e-15:
            return 0.0
        sgn = 1.0
        if x < 0.0:
            sgn = -1.0
            x = -x
        x2 = x * x
        acc = LOB_COEFFS_F[-1]
        for k in range(len(LOB_COEFFS_F) - 2, -1, -1):
            acc = LOB_COEFFS_F[k] + acc * x2
        return sgn * (x * (1.0 - math.log(2.0 * x)) + x * x2 * acc)

    xy = {}
    for vi in range(nV):
        if vi == v_apex:
            continue
        rv = R @ V[vi]
        xy[vi] = (rv[0] / (1.0 + rv[2]), rv[1] / (1.0 + rv[2]))

    total = 0.0
    apex_f = vert_facets[v_apex]
    for fi in range(nF):
        if fi in apex_f:
            continue
        rn = R @ N_init[fi, :3]
        rf = 1.0 / (N_init[fi, 3] + rn[2])
        cx, cy = rn[0] * rf, rn[1] * rf
        cyc = facet_cycles[fi]
        pts = [((xy[vi][0] - cx) / rf, (xy[vi][1] - cy) / rf) for vi in cyc]
        area2 = sum(
            pts[k][0] * pts[(k + 1) % len(pts)][1] - pts[(k + 1) % len(pts)][0] * pts[k][1]
            for k in range(len(pts))
        )
        if area2 < 0:
            pts = list(reversed(pts))
            cyc = list(reversed(cyc))
        for k in range(len(pts)):
            p, q = pts[k], pts[(k + 1) % len(pts)]
            dx, dy = q[0] - p[0], q[1] - p[1]
            L = math.hypot(dx, dy)
            ux, uy = dx / L, dy / L
            h = ux * p[1] - uy * p[0]
            if abs(h) < 1e-12:
                continue
            d = abs(h)
            alpha = math.acos(min(1.0, d))

            def H_f(pt, is_id):
                pr = pt[0] * ux + pt[1] * uy
                th = (alpha if pr > 0 else -alpha) if is_id else math.atan(pr / d)
                return -lob_f(alpha + th) + lob_f(alpha - th) + 2.0 * lob_f(0.5 * math.pi + th)

            Hp = H_f(p, vert_type[cyc[k]] != "finite")
            Hq = H_f(q, vert_type[cyc[(k + 1) % len(cyc)]] != "finite")
            total += (0.25 if h > 0 else -0.25) * (Hq - Hp)
    return total


TRIPLES_7 = list(itertools.combinations(range(7), 3))
QUADS_7 = list(itertools.combinations(range(7), 4))


def gale_to_primal_7(G):
    """
    Given 7 integer Gale vectors G[0..6] in Z^3 summing to 0 with det(G[0],G[1],G[2]) != 0,
    returns 7 exact integer primal points in Z^3 whose Gale transform is G.
    """
    g0, g1, g2 = G[0], G[1], G[2]
    d012 = dot3(g0, cross3(g1, g2))
    assert d012 != 0
    cols = []
    for j in (4, 5, 6):
        ng = (-G[j][0], -G[j][1], -G[j][2])
        c0 = dot3(ng, cross3(g1, g2))
        c1 = dot3(g0, cross3(ng, g2))
        c2 = dot3(g0, cross3(g1, ng))
        cols.append((c0, c1, c2))
    return [
        (cols[0][0], cols[1][0], cols[2][0]),
        (cols[0][1], cols[1][1], cols[2][1]),
        (cols[0][2], cols[1][2], cols[2][2]),
        (0, 0, 0),
        (d012, 0, 0),
        (0, d012, 0),
        (0, 0, d012),
    ]


def fast_gale_screen_7(G):
    """
    O(1) exact screen of a 7-vector Gale diagram G in Z^3 (sum G_i = 0):
      - checks general position (all 35 triples nonzero)
      - counts geodesic crossings M and crossed edges on S^2
      - requires M == 11 and 12 crossed edges (equivalently f=(128,214,88), p4=9)
      - checks zero excess (all 11 crossing rays distinct)
      - returns a 3-round Weisfeiler-Lehman hash of the 18-vertex planar chamber graph Q*.
    """
    dets = {}
    for i, j, k in TRIPLES_7:
        d = dot3(G[i], cross3(G[j], G[k]))
        if d == 0:
            return None
        dets[(i, j, k)] = d

    crossings = []
    edge_cross = {}
    for a, b, c, d in QUADS_7:
        ca = dets[(b, c, d)]
        cb = -dets[(a, c, d)]
        cc = dets[(a, b, d)]
        cd = -dets[(a, b, c)]
        pa, pb, pc, pd = ca > 0, cb > 0, cc > 0, cd > 0
        if pa + pb + pc + pd != 2:
            continue
        if pa == pb:
            pair1, pair2 = (a, b), (c, d)
            r1, r2 = (abs(ca), abs(cb)), (abs(cc), abs(cd))
        elif pa == pc:
            pair1, pair2 = (a, c), (b, d)
            r1, r2 = (abs(ca), abs(cc)), (abs(cb), abs(cd))
        else:
            pair1, pair2 = (a, d), (b, c)
            r1, r2 = (abs(ca), abs(cd)), (abs(cb), abs(cc))
        c_idx = len(crossings)
        crossings.append((pair1, pair2))
        edge_cross.setdefault(pair1, []).append((Fraction(r1[1], r1[0]), c_idx))
        edge_cross.setdefault(pair2, []).append((Fraction(r2[1], r2[0]), c_idx))

    if len(crossings) != 11 or len(edge_cross) != 12:
        return None

    # Check zero excess: all 11 crossing rays pairwise distinct
    rays = set()
    for (a, b), (c, d) in crossings:
        v = cross3(cross3(G[a], G[b]), cross3(G[c], G[d]))
        if v == (0, 0, 0):
            return None
        rays.add(canon_ray3(v))
    if len(rays) != 11:
        return None

    # Build the exact 18-node, 43-edge dual secondary polytope graph Q*
    adj = [set() for _ in range(18)]
    for u in range(7):
        for v in range(u + 1, 7):
            clist = edge_cross.get((u, v))
            if not clist:
                adj[u].add(v)
                adj[v].add(u)
            else:
                clist.sort(key=lambda x: x[0])
                seq = [u] + [7 + cid for _, cid in clist] + [v]
                for idx in range(len(seq) - 1):
                    a_n, b_n = seq[idx], seq[idx + 1]
                    adj[a_n].add(b_n)
                    adj[b_n].add(a_n)

    # 3-round Weisfeiler-Lehman hash (7 vertex nodes colored 0, 11 crossing nodes colored 1)
    colors = [0] * 7 + [1] * 11
    for _ in range(3):
        new_colors = []
        for u in range(18):
            sig = (colors[u], tuple(sorted(colors[w] for w in adj[u])))
            new_colors.append(hash(sig))
        colors = new_colors
    return tuple(sorted(colors))


def find_interior_n7_model():
    """
    Searches general-position 7-point configurations in R^3 with >= 1 interior point
    using the exact Gale-diagram chamber-complex pre-filter (testing >15,000 configs
    across 6+1, 5+2, 4+3, and generic strata in ~1-2 seconds) to recover the paper's
    Interior n=7 model: f=(128,214,88), ideal/finite=80/48, p4=9, covol ~ 159.0157383496.
    """
    rng = random.Random(20261215)
    seen_wl = set()

    def try_gale(G):
        wl = fast_gale_screen_7(G)
        if wl is None or wl in seen_wl:
            return None
        seen_wl.add(wl)
        pts = gale_to_primal_7(G)
        m = build_secondary_and_chiseled(pts, require_interior=True)
        if m is None:
            return None
        if (m["nV"], m["nE"], m["nF"]) != (128, 214, 88):
            return None
        if (m["n_ideal"], m["n_finite"]) != (80, 48):
            return None
        ok_a, det_a = verify_andreev(m)
        if not ok_a or det_a["p4_kolp"] != 9:
            return None
        try:
            N_f = solve_hyperbolic_realization_float(m)
            vol_f = quick_covolume_float(m, N_f)
        except Exception:
            return None
        if abs(vol_f - 159.0157383496) < 1e-4:
            return m, pts
        return None

    # Stratum A: Generic 6+1 / 5+2 / 4+3 Gale diagrams (g_0..g_5 in z > 0, g_6 = -sum in z < 0)
    for _ in range(5000):
        G = [(rng.randint(-500, 500), rng.randint(-500, 500), rng.randint(1, 500)) for _ in range(6)]
        G.append((-sum(v[0] for v in G), -sum(v[1] for v in G), -sum(v[2] for v in G)))
        res = try_gale(G)
        if res is not None:
            return res

    # Stratum B: Shallow z spread (explores all 6-point planar order types in z=1 opposite g_6)
    for _ in range(4000):
        G = [(rng.randint(-500, 500), rng.randint(-500, 500), rng.randint(20, 140)) for _ in range(6)]
        G.append((-sum(v[0] for v in G), -sum(v[1] for v in G), -sum(v[2] for v in G)))
        res = try_gale(G)
        if res is not None:
            return res

    # Stratum C: Explicit 4+3 Gale octant (tetrahedron + 3 interior points)
    for _ in range(3000):
        coords = []
        for _d in range(3):
            cuts = sorted(rng.sample(range(1, 1000), 3))
            coords.append([cuts[0], cuts[1] - cuts[0], cuts[2] - cuts[1], 1000 - cuts[2]])
        G = [(coords[0][i], coords[1][i], coords[2][i]) for i in range(4)]
        G.extend([(-1000, 0, 0), (0, -1000, 0), (0, 0, -1000)])
        res = try_gale(G)
        if res is not None:
            return res

    # Stratum D: Explicit 5+2 Gale (bipyramid + 2 interior points)
    for _ in range(3000):
        a = rng.randint(10, 500)
        b = rng.randint(10, 500)
        cx = sorted(rng.sample(range(1, 1000), 4))
        cy = sorted(rng.sample(range(1, 1000), 4))
        xs = [cx[0], cx[1] - cx[0], cx[2] - cx[1], cx[3] - cx[2], 1000 - cx[3]]
        ys = [cy[0], cy[1] - cy[0], cy[2] - cy[1], cy[3] - cy[2], 1000 - cy[3]]
        zs = [rng.randint(-400, 400) for _ in range(4)]
        zs.append(a + b - sum(zs))
        G = [(xs[i], ys[i], zs[i]) for i in range(5)]
        G.extend([(-1000, 0, -a), (0, -1000, -b)])
        res = try_gale(G)
        if res is not None:
            return res

    # Stratum E: Unbiased full-sphere Gale diagrams (filtered for interior point in build)
    for _ in range(3000):
        G = [(rng.randint(-500, 500), rng.randint(-500, 500), rng.randint(-500, 500)) for _ in range(6)]
        G.append((-sum(v[0] for v in G), -sum(v[1] for v in G), -sum(v[2] for v in G)))
        res = try_gale(G)
        if res is not None:
            return res

    return None, None


# ==============================================================================
# 10. Full Model Verification & Five Corrupted Negative Controls
# ==============================================================================


def verify_single_model(name, model, target):
    """Runs the complete independent verification suite on one 3D chiseled model."""
    report = {"name": name, "passed": False}

    # 1. Face vector & ideal/finite vertex counts
    fvec = (model["nV"], model["nE"], model["nF"])
    iv_fv = (model["n_ideal"], model["n_finite"])
    if fvec != target["fvec"] or iv_fv != target["ideal_finite"]:
        report["error"] = f"fvec/vertices mismatch: got {fvec}, {iv_fv}"
        return report, None

    # 2. Andreev conditions (m0)-(m5) & prismatic circuits
    ok_andreev, det_andreev = verify_andreev(model)
    if (
        not ok_andreev
        or det_andreev["p3_kolp"] != 0
        or det_andreev["p3_rhd"] != 0
        or det_andreev["p4_kolp"] != target["p4"]
        or det_andreev["p4_rhd"] != target["p4"]
        or det_andreev["m5_instances"] != 0
    ):
        report["error"] = f"Andreev/prismatic mismatch: {det_andreev}"
        return report, None

    # 3. Growth series, mod-p irreducibility, exact Rouche root isolation
    ok_growth, det_growth = verify_growth_series(
        model, target["growth_coeffs"], target["growth_rate_str"], target["mod_p"]
    )
    if not ok_growth:
        report["error"] = f"Growth check failed: {det_growth}"
        return report, None

    # 4. Solve hyperbolic realization from scratch, polish & refine on 2^-384 grid
    N_init = solve_hyperbolic_realization_float(model)
    sys_data, N_polished = build_equation_system(model, N_init)
    z0_grid, Y_int_np, s_Y = refine_solution(sys_data, N_polished)

    # 5. Rigorous Banach contraction certificate on X = z0 + [-2^-160, 2^-160]^{4nF}
    ok_contr, delta_frac, q_frac = certify_contraction(sys_data, z0_grid, Y_int_np, s_Y, r_exp=160)
    if not ok_contr:
        report["error"] = f"Contraction failed: delta={float(delta_frac):.3e}, q={float(q_frac):.3e}"
        return report, None

    # 6. Strict geometric margins across X
    ok_geom, N_iv, V_iv, geom_msg = verify_geometry_and_get_vertices(model, z0_grid, r_exp=160)
    if not ok_geom:
        report["error"] = f"Geometry failed: {geom_msg}"
        return report, None

    # 7. Rigorous outward-rounded covolume enclosure vs Table 2 [c - 6e-31, c + 6e-31]
    vol_iv, tet_count = compute_covolume_iv(model, N_iv, V_iv)
    vol_lo_f, vol_hi_f = iv_to_frac_bounds(vol_iv)
    c_target = Fraction(target["covol_centre_str"])
    covol_ok = (vol_lo_f > c_target - COVOL_TOL) and (vol_hi_f < c_target + COVOL_TOL)
    vol_lo_s, vol_hi_s = iv_str_decimal(vol_iv, 36)
    if not covol_ok:
        report["error"] = (
            f"Covolume outside [c-6e-31, c+6e-31]: [{vol_lo_s}, {vol_hi_s}] vs {target['covol_centre_str']}"
        )
        return report, None

    # 8. Rigorous non-arithmeticity: certified (2 G_ij)^2 strictly inside Table 1 (k, k+1)
    ok_na, na_pair, na_iv = verify_non_arithmeticity(model, N_iv, target["cyclic_bounds"])
    if not ok_na:
        report["error"] = f"No non-adjacent pair found with (2G_ij)^2 strictly in {target['cyclic_bounds']}"
        return report, None

    report.update(
        {
            "passed": True,
            "fvec": fvec,
            "ideal_finite": iv_fv,
            "p4": det_andreev["p4_kolp"],
            "growth_rate": det_growth["growth_rate"],
            "q": f"{float(q_frac):.3e}",
            "delta": f"{float(delta_frac):.3e}",
            "covol_interval": [vol_lo_s, vol_hi_s],
            "covol_width": f"{float(vol_hi_f - vol_lo_f):.3e}",
            "tet_count": tet_count,
            "nonarith_pair": na_pair,
            "nonarith_bounds": target["cyclic_bounds"],
        }
    )
    artifacts = {
        "sys_data": sys_data,
        "z0_grid": z0_grid,
        "Y_int_np": Y_int_np,
        "s_Y": s_Y,
        "N_iv": N_iv,
        "vol_iv": vol_iv,
        "na_pair": na_pair,
    }
    return report, artifacts


def run_negative_controls(hex_model, hex_art):
    """
    Runs five deliberately corrupted negative controls through the exact same checkers:
      1. Normal box centre displaced by 2^-10 -> contraction must reject.
      2. Volume centre shifted by +1e-29 (outside 6e-31) -> covolume containment must reject.
      3. All-right-angle assignment on Hexagon -> Andreev (m4) must reject.
      4. Corrupted growth constant term (e -> e + 1) -> growth check must reject.
      5. Shifted Gram cyclic product interval (163, 164) on the certified pair -> must reject.
    Returns (all_rejected: bool, details: dict).
    """
    details = {}

    # Control 1: Displaced normal box centre by 2^-10
    z_bad = list(hex_art["z0_grid"])
    z_bad[0] += 1 << (SHIFT - 10)
    ok1, _, _ = certify_contraction(hex_art["sys_data"], z_bad, hex_art["Y_int_np"], hex_art["s_Y"], r_exp=160)
    details["ctrl1_displaced_box_rejected"] = not ok1

    # Control 2: Shifted covolume centre (+1e-29 > 6e-31)
    vol_lo_f, vol_hi_f = iv_to_frac_bounds(hex_art["vol_iv"])
    c_shifted = Fraction(TARGETS["Hexagon"]["covol_centre_str"]) + Fraction(1, 10**29)
    ok2 = (vol_lo_f > c_shifted - COVOL_TOL) and (vol_hi_f < c_shifted + COVOL_TOL)
    details["ctrl2_shifted_covolume_rejected"] = not ok2

    # Control 3: All-right-angle assignment on Hexagon (prismatic 4-circuits sum to 2*pi)
    all_right = {ei: 2 for ei in range(hex_model["nE"])}
    ok3, _ = verify_andreev(hex_model, angle_override=all_right)
    details["ctrl3_all_right_angles_rejected"] = not ok3

    # Control 4: Corrupted growth polynomial constant term
    bad_coeffs = (40, 87, 99, 76, 48)
    ok4, _ = verify_growth_series(hex_model, bad_coeffs, TARGETS["Hexagon"]["growth_rate_str"], 5)
    details["ctrl4_corrupted_growth_rejected"] = not ok4

    # Control 5: Shifted cyclic product interval (163, 164) on the certified pair
    ok5, _, _ = verify_non_arithmeticity(hex_model, hex_art["N_iv"], (163, 164), pair_only=hex_art["na_pair"])
    details["ctrl5_shifted_gram_rejected"] = not ok5

    all_rejected = all(details.values())
    return all_rejected, details


def main():
    # 0. Positive controls for interval Lobachevsky volume engine
    run_volume_positive_controls()
    print("[OK] Positive controls passed: regular ideal tetrahedron (3*Lambda(pi/3)) and octahedron (8*Lambda(pi/4)).")

    # 1. Build the five 3D chiseled secondary polytope models from exact point configurations
    models = {}
    hex_pts = [(t, t * t) for t in range(6)]
    models["Hexagon"] = build_secondary_and_chiseled(hex_pts)

    mom7_pts = [(t, t * t, t * t * t) for t in range(-3, 4)]
    models["Moment n=7"] = build_secondary_and_chiseled(mom7_pts)

    sph7_pts = get_sphere_n7_int_pts()
    models["Sphere n=7"] = build_secondary_and_chiseled(sph7_pts)

    int7_model, _ = find_interior_n7_model()
    models["Interior n=7"] = int7_model

    c84_pts = [(t, t * t, t * t * t, t**4) for t in range(-3, 5)]
    models["C(8,4)"] = build_secondary_and_chiseled(c84_pts)

    # 2. Verify each model
    reports = {}
    hex_art = None
    any_failed = False
    missing_models = []

    for name in ("Hexagon", "Moment n=7", "Sphere n=7", "Interior n=7", "C(8,4)"):
        m = models[name]
        if m is None:
            missing_models.append(name)
            print(f"[MISS] {name}: configuration not recovered in search")
            continue
        try:
            rep, art = verify_single_model(name, m, TARGETS[name])
        except Exception as exc:
            rep, art = {"name": name, "passed": False, "error": f"exception: {exc}"}, None
        reports[name] = rep
        if name == "Hexagon":
            hex_art = art
        if rep["passed"]:
            print(
                f"[PASS] {name}: f={rep['fvec']}, id/fin={rep['ideal_finite']}, p4={rep['p4']}, "
                f"rate={rep['growth_rate']}, q={rep['q']}, covol=[{rep['covol_interval'][0]}, {rep['covol_interval'][1]}], "
                f"(2G_ij)^2 in {rep['nonarith_bounds']}"
            )
        else:
            any_failed = True
            print(f"[FAIL] {name}: {rep.get('error', 'unknown error')}")

    # 3. Negative controls
    if hex_art is not None:
        all_ctrl_rejected, ctrl_det = run_negative_controls(models["Hexagon"], hex_art)
        control_status = "REJECTED" if all_ctrl_rejected else "ACCEPTED"
        print(f"[CONTROLS] {control_status}: {ctrl_det}")
    else:
        control_status = "ACCEPTED"
        any_failed = True
        print("[CONTROLS] Failed to run controls because Hexagon verification did not produce artifacts.")

    # 4. Final verdict
    if any_failed or control_status != "REJECTED":
        result = "FAILS"
    elif missing_models:
        result = "PART"
    else:
        result = "HOLDS"

    checked_models = [k for k, v in reports.items() if v.get("passed")]
    numbers_summary = "; ".join(
        f"{k}: rate={reports[k]['growth_rate']}, covol~{reports[k]['covol_interval'][0][:16]}, "
        f"q={reports[k]['q']}, (2G)^2 in {reports[k]['nonarith_bounds']}"
        for k in checked_models
    )

    out = {
        "result": result,
        "checked": (
            f"Constructed and verified {len(checked_models)}/5 3D chiseled models ({', '.join(checked_models)}) "
            "from exact rational point configurations: face vectors, ideal/finite counts, Andreev (m0)-(m5) & "
            "prismatic circuits, Steinberg growth series + mod-p irreducibility + exact rational Rouche isolation "
            "(in (42,128), non-Salem/non-Pisot), outward-rounded 2^-384 Banach contraction boxes, strict geometric "
            "margins, covolumes within 6e-31 of Table 2, and non-integral (2G_ij)^2 matching Table 1"
        ),
        "not_checked": (
            f"Unrecovered models: {', '.join(missing_models)}; " if missing_models else ""
        )
        + "general theorem for all k+4 configurations, 4D obstruction models, and unshipped certificates/ files",
        "control": control_status,
        "numbers": numbers_summary,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
