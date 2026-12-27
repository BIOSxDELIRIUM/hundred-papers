"""
Independent verification of Theorem 1.6 (order <= 3 classification of sign patterns
requiring eventual exponential nonnegativity / positivity) from Dylan Ireland's
"A conjecture of Erickson on sign patterns that require eventual exponential
nonnegativity".

Method:
1. Enumerate all 3 + 81 + 19683 = 19767 sign patterns of order n in {1, 2, 3}.
2. Evaluate Erickson's conditions (i), (ii), (iii) directly from the digraph definitions.
3. Generate the exact permutation-similarity closure of the 10 patterns in (1.2).
4. For every claimed positive pattern:
   - Off-diagonal nonnegative patterns: verified structurally (essentially nonnegative =>
     exp(tau * A) = exp(-c*tau) * exp(tau * (A + c*I)) >= 0 for all tau >= 0).
   - Order-3 patterns with negative off-diagonal entry satisfying (i)-(iii): verified
     symbolically over all positive real parameters via SymPy exact resolvent (zI - A)^{-1}
     and strict positivity of the leading Laurent coefficient at the unique rightmost pole.
   - The 10 patterns in (1.2): verified symbolically over all positive real parameters to
     require EEP (unique simple strictly rightmost real eigenvalue via cubic Routh-Hurwitz
     after shifting by max positive diagonal entry, and strictly positive 3x3 adjugate
     entries proving strict positivity of the spectral projection).
   - Additional numerical expm cross-checks via scipy.linalg.expm.
5. For every single remaining pattern (45 of order 2, 17847 of order 3):
   - Independently construct a concrete integer matrix A in Q(S) (no external witness files).
   - Certify rigorously using exact integer/Fraction arithmetic on the Laplace transform
     R(z) = (zI - A)^{-1} (discriminants, exact polynomial GCD, critical-point bracketing,
     and parabolic constant-sign bisection) that some entry of exp(tau * A) takes strictly
     negative values for arbitrarily large tau.
6. Run negative controls by corrupting the claimed list of 10 patterns (both adding invalid
   patterns and removing a valid pattern) and by testing the non-EEN certifier on a valid
   EEP matrix.
"""

from fractions import Fraction
import itertools
import json
import math
import random
import sys

import numpy as np
from scipy.linalg import expm
import sympy


# ---------------------------------------------------------------------------
# 1. Sign pattern utilities and Erickson's conditions (i), (ii), (iii)
# ---------------------------------------------------------------------------

def all_sign_patterns(order):
    """Yield all 3^(order^2) sign patterns as tuples of tuples in {-1, 0, 1}."""
    for flat in itertools.product((-1, 0, 1), repeat=order * order):
        yield tuple(flat[row_idx * order:(row_idx + 1) * order] for row_idx in range(order))


def permute_pattern(pat, perm):
    """Return P * pat * P^T where index i maps to perm[i]."""
    order = len(pat)
    return tuple(
        tuple(pat[perm[row_idx]][perm[col_idx]] for col_idx in range(order))
        for row_idx in range(order)
    )


def transpose_pattern(pat):
    """Return transpose of a square pattern or matrix."""
    order = len(pat)
    return tuple(
        tuple(pat[col_idx][row_idx] for col_idx in range(order))
        for row_idx in range(order)
    )


def canonical_orbit_key(pat):
    """Return (canonical_rep, perm, transposed) under S_n x C_2 such that
    transform_matrix(canonical_rep, perm, transposed) == pat."""
    order = len(pat)
    best_rep = None
    best_inv_perm = None
    best_trans = False
    for trans_flag in (False, True):
        base = transpose_pattern(pat) if trans_flag else pat
        for perm in itertools.permutations(range(order)):
            cand = permute_pattern(base, perm)
            if best_rep is None or cand < best_rep:
                best_rep = cand
                inv_perm = [0] * order
                for idx, val in enumerate(perm):
                    inv_perm[val] = idx
                best_inv_perm = tuple(inv_perm)
                best_trans = trans_flag
    return best_rep, best_inv_perm, best_trans


def apply_orbit_transform(mat, inv_perm, trans_flag):
    """Recover matrix in Q(pat) from a matrix in Q(canonical_rep)."""
    res = permute_pattern(mat, inv_perm)
    if trans_flag:
        res = transpose_pattern(res)
    return res


def matrix_matches_pattern(mat, pat):
    """Verify every entry of integer matrix mat has the exact sign of pat."""
    order = len(pat)
    if len(mat) != order:
        return False
    for row_idx in range(order):
        if len(mat[row_idx]) != order:
            return False
        for col_idx in range(order):
            val = mat[row_idx][col_idx]
            sgn = 1 if val > 0 else (-1 if val < 0 else 0)
            if sgn != pat[row_idx][col_idx]:
                return False
    return True


def has_offdiag_negative(pat):
    order = len(pat)
    for row_idx in range(order):
        for col_idx in range(order):
            if row_idx != col_idx and pat[row_idx][col_idx] == -1:
                return True
    return False


def count_negative_entries(pat):
    return sum(1 for row in pat for val in row if val == -1)


def simple_cycles(pat):
    """Return all simple directed cycles of length >= 2 as tuples of vertices."""
    order = len(pat)
    cycles = []
    for cyc_len in range(2, order + 1):
        for verts in itertools.permutations(range(order), cyc_len):
            if verts[0] != min(verts):
                continue
            ok = True
            for idx in range(cyc_len):
                if pat[verts[idx]][verts[(idx + 1) % cyc_len]] == 0:
                    ok = False
                    break
            if ok:
                cycles.append(verts)
    return cycles


def check_erickson_conditions(pat):
    """Check Erickson's conditions (i), (ii), (iii) directly from the definitions."""
    order = len(pat)
    cycles = simple_cycles(pat)

    # (i) Every cycle of length >= 2 is arc-positive.
    cond_one = True
    cycle_verts = set()
    for cyc in cycles:
        cyc_len = len(cyc)
        for idx in range(cyc_len):
            cycle_verts.add(cyc[idx])
            if pat[cyc[idx]][cyc[(idx + 1) % cyc_len]] != 1:
                cond_one = False

    # Reachability in Gamma(S) (reflexive: length >= 0 walks).
    reach = [[row_idx == col_idx or pat[row_idx][col_idx] != 0 for col_idx in range(order)]
             for row_idx in range(order)]
    for mid_v in range(order):
        for src_v in range(order):
            if reach[src_v][mid_v]:
                for dst_v in range(order):
                    if reach[mid_v][dst_v]:
                        reach[src_v][dst_v] = True

    # (ii) A walk containing a negative non-loop arc contains neither a positive loop
    # nor a cycle of length >= 2.
    forbidden_verts = set(cycle_verts)
    for vert in range(order):
        if pat[vert][vert] == 1:
            forbidden_verts.add(vert)

    cond_two = True
    for src_v in range(order):
        for dst_v in range(order):
            if src_v != dst_v and pat[src_v][dst_v] == -1:
                for bad_v in forbidden_verts:
                    if reach[bad_v][src_v] or reach[dst_v][bad_v]:
                        cond_two = False
                        break
            if not cond_two:
                break
        if not cond_two:
            break

    # Strict length >= 1 arc-positive reachability (may use positive loops).
    pos_reach = [[pat[row_idx][col_idx] == 1 for col_idx in range(order)]
                 for row_idx in range(order)]
    for mid_v in range(order):
        for src_v in range(order):
            if pos_reach[src_v][mid_v]:
                for dst_v in range(order):
                    if pos_reach[mid_v][dst_v]:
                        pos_reach[src_v][dst_v] = True

    # (iii) For every negative non-loop arc (s, t) there is an arc-positive walk from s
    # to t with an interior vertex that does not have a negative loop.
    cond_three = True
    for src_v in range(order):
        for dst_v in range(order):
            if src_v != dst_v and pat[src_v][dst_v] == -1:
                found_interior = False
                for mid_v in range(order):
                    if pat[mid_v][mid_v] != -1 and pos_reach[src_v][mid_v] and pos_reach[mid_v][dst_v]:
                        found_interior = True
                        break
                if not found_interior:
                    cond_three = False
                    break
        if not cond_three:
            break

    return cond_one and cond_two and cond_three


# ---------------------------------------------------------------------------
# 2. Exact polynomial arithmetic (int and Fraction) and non-EEN certifier
# ---------------------------------------------------------------------------

def ipoly_trim(coeffs):
    idx = 0
    while idx < len(coeffs) and coeffs[idx] == 0:
        idx += 1
    return coeffs[idx:]


def ipoly_add(poly_a, poly_b):
    len_a, len_b = len(poly_a), len(poly_b)
    max_len = max(len_a, len_b)
    out = [0] * max_len
    for idx in range(len_a):
        out[max_len - len_a + idx] += poly_a[idx]
    for idx in range(len_b):
        out[max_len - len_b + idx] += poly_b[idx]
    return ipoly_trim(out)


def ipoly_sub(poly_a, poly_b):
    return ipoly_add(poly_a, [-val for val in poly_b])


def ipoly_mul(poly_a, poly_b):
    if not poly_a or not poly_b:
        return []
    out = [0] * (len(poly_a) + len(poly_b) - 1)
    for idx_a, val_a in enumerate(poly_a):
        if val_a == 0:
            continue
        for idx_b, val_b in enumerate(poly_b):
            out[idx_a + idx_b] += val_a * val_b
    return ipoly_trim(out)


def charpoly_and_adjugate_int(mat):
    """Exact integer polynomials det(zI - mat) and adj(zI - mat) for order 2 or 3."""
    order = len(mat)
    z_minus_a = [
        [([1, -mat[row_idx][col_idx]] if row_idx == col_idx else ipoly_trim([-mat[row_idx][col_idx]]))
         for col_idx in range(order)]
        for row_idx in range(order)
    ]
    if order == 2:
        adj = [
            [z_minus_a[1][1], ipoly_trim([-val for val in z_minus_a[0][1]])],
            [ipoly_trim([-val for val in z_minus_a[1][0]]), z_minus_a[0][0]],
        ]
        det_poly = ipoly_sub(
            ipoly_mul(z_minus_a[0][0], z_minus_a[1][1]),
            ipoly_mul(z_minus_a[0][1], z_minus_a[1][0]),
        )
        return det_poly, adj

    if order == 3:
        adj = [[None] * 3 for _ in range(3)]
        for row_idx in range(3):
            for col_idx in range(3):
                # adj[row_idx][col_idx] = (-1)^(row_idx+col_idx) * minor(del row col_idx, del col row_idx)
                sub_rows = [r_i for r_i in range(3) if r_i != col_idx]
                sub_cols = [c_i for c_i in range(3) if c_i != row_idx]
                minor = ipoly_sub(
                    ipoly_mul(z_minus_a[sub_rows[0]][sub_cols[0]], z_minus_a[sub_rows[1]][sub_cols[1]]),
                    ipoly_mul(z_minus_a[sub_rows[0]][sub_cols[1]], z_minus_a[sub_rows[1]][sub_cols[0]]),
                )
                if (row_idx + col_idx) % 2 == 1:
                    minor = ipoly_trim([-val for val in minor])
                adj[row_idx][col_idx] = minor
        det_poly = []
        for col_idx in range(3):
            det_poly = ipoly_add(det_poly, ipoly_mul(z_minus_a[0][col_idx], adj[col_idx][0]))
        return det_poly, adj

    raise ValueError("Only orders 2 and 3 are supported")


def fpoly_trim(coeffs):
    idx = 0
    while idx < len(coeffs) and coeffs[idx] == 0:
        idx += 1
    return coeffs[idx:]


def fpoly_monic(coeffs):
    coeffs = fpoly_trim(coeffs)
    if not coeffs:
        return []
    lead = coeffs[0]
    return [val / lead for val in coeffs]


def fpoly_divmod(dividend, divisor):
    dividend = fpoly_trim(dividend)
    divisor = fpoly_trim(divisor)
    if not divisor:
        raise ZeroDivisionError("polynomial division by zero")
    deg_div = len(divisor) - 1
    lead_div = divisor[0]
    rem = list(dividend)
    if len(rem) < len(divisor):
        return [], rem
    quot = [Fraction(0)] * (len(rem) - deg_div)
    for idx in range(len(quot)):
        factor = rem[idx] / lead_div
        quot[idx] = factor
        if factor != 0:
            for offset in range(len(divisor)):
                rem[idx + offset] -= factor * divisor[offset]
    return fpoly_trim(quot), fpoly_trim(rem)


def fpoly_gcd(poly_a, poly_b):
    cur_a = fpoly_trim(poly_a)
    cur_b = fpoly_trim(poly_b)
    while cur_b:
        _, rem = fpoly_divmod(cur_a, cur_b)
        cur_a, cur_b = cur_b, rem
    return fpoly_monic(cur_a)


def fpoly_eval(coeffs, x_val):
    acc = Fraction(0)
    for coeff in coeffs:
        acc = acc * x_val + coeff
    return acc


def fpoly_deriv(coeffs):
    deg = len(coeffs) - 1
    if deg <= 0:
        return []
    return [coeffs[idx] * (deg - idx) for idx in range(deg)]


def sign_x_plus_y_sqrt_d(x_val, y_val, d_val):
    """Exact sign in {-1, 0, 1} of x_val + y_val * sqrt(d_val) with d_val > 0."""
    if x_val == 0 and y_val == 0:
        return 0
    if x_val >= 0 and y_val >= 0:
        return 1
    if x_val <= 0 and y_val <= 0:
        return -1
    lhs = x_val * x_val
    rhs = y_val * y_val * d_val
    if lhs == rhs:
        return 0
    if x_val > 0:
        # y_val < 0
        return 1 if lhs > rhs else -1
    # x_val < 0 and y_val > 0
    return 1 if rhs > lhs else -1


def strict_sign_deg2_on_interval(poly_num, low_b, high_b):
    """Return +1 or -1 if poly_num (deg <= 2) has strictly constant sign on [low_b, high_b], else 0."""
    deg = len(poly_num) - 1
    if deg == 0:
        return 1 if poly_num[0] > 0 else -1
    val_low = fpoly_eval(poly_num, low_b)
    val_high = fpoly_eval(poly_num, high_b)
    if val_low == 0 or val_high == 0:
        return 0
    if (val_low > 0) != (val_high > 0):
        return 0
    sgn = 1 if val_low > 0 else -1
    if deg == 1:
        return sgn
    if deg == 2:
        vertex = -poly_num[1] / (2 * poly_num[0])
        if low_b < vertex < high_b:
            val_v = fpoly_eval(poly_num, vertex)
            if val_v == 0 or (val_v > 0) != (val_low > 0):
                return 0
        return sgn
    raise ValueError("poly_num degree exceeds 2")


def sign_at_unique_root(poly_num, poly_den, low_b, high_b):
    """Exact sign of poly_num(r) where r is the unique root of poly_den in (low_b, high_b),
    poly_den(low_b) < 0 < poly_den(high_b), and gcd(poly_num, poly_den) == 1."""
    for _ in range(350):
        sgn = strict_sign_deg2_on_interval(poly_num, low_b, high_b)
        if sgn != 0:
            return sgn
        mid = (low_b + high_b) / 2
        val_mid = fpoly_eval(poly_den, mid)
        if val_mid == 0:
            val_num = fpoly_eval(poly_num, mid)
            assert val_num != 0
            return 1 if val_num > 0 else -1
        if val_mid < 0:
            low_b = mid
        else:
            high_b = mid
    raise RuntimeError("Bisection failed to isolate sign of numerator at root")


def has_negative_tail_rational(num_int, den_int):
    """Exact decision procedure: returns True iff the inverse Laplace transform of
    num_int(z) / den_int(z) (deg(den) <= 3, deg(num) < deg(den)) takes strictly negative
    values for arbitrarily large tau."""
    num_frac = fpoly_trim([Fraction(val) for val in num_int])
    if not num_frac:
        return False
    den_frac = fpoly_trim([Fraction(val) for val in den_int])
    gcd_poly = fpoly_gcd(num_frac, den_frac)
    num_red, rem_n = fpoly_divmod(num_frac, gcd_poly)
    den_red, rem_d = fpoly_divmod(den_frac, gcd_poly)
    assert not rem_n and not rem_d
    lead_d = den_red[0]
    den_red = [val / lead_d for val in den_red]
    num_red = [val / lead_d for val in num_red]

    deg_den = len(den_red) - 1
    assert 1 <= deg_den <= 3 and len(num_red) - 1 < deg_den

    if deg_den == 1:
        # num_red = [u0], den_red = [1, q0] => u0 * exp(-q0 * tau)
        return num_red[0] < 0

    if deg_den == 2:
        # den_red = z^2 + b1*z + b0
        b1_val, b0_val = den_red[1], den_red[2]
        disc2 = b1_val * b1_val - 4 * b0_val
        if disc2 < 0:
            # Non-real conjugate pair with nonzero residue => oscillates forever
            return True
        if disc2 == 0:
            root_val = -b1_val / 2
            val_at_r = fpoly_eval(num_red, root_val)
            assert val_at_r != 0
            return val_at_r < 0
        # disc2 > 0: rightmost root r_max = (-b1 + sqrt(disc2)) / 2
        if len(num_red) == 1:
            return num_red[0] < 0
        u1_val, u0_val = num_red[0], num_red[1]
        # 2 * num_red(r_max) = (2*u0 - u1*b1) + u1 * sqrt(disc2)
        sgn = sign_x_plus_y_sqrt_d(2 * u0_val - u1_val * b1_val, u1_val, disc2)
        assert sgn != 0
        return sgn < 0

    # deg_den == 3: z^3 + c2*z^2 + c1*z + c0
    c2_val, c1_val, c0_val = den_red[1], den_red[2], den_red[3]
    disc3 = (
        18 * c2_val * c1_val * c0_val
        - 4 * (c2_val ** 3) * c0_val
        + (c2_val ** 2) * (c1_val ** 2)
        - 4 * (c1_val ** 3)
        - 27 * (c0_val ** 2)
    )

    if disc3 == 0:
        # Repeated real root => all roots are rational
        deriv = fpoly_deriv(den_red)
        rep_gcd = fpoly_gcd(den_red, deriv)
        if len(rep_gcd) - 1 == 2:
            root_max = -c2_val / 3
        else:
            assert len(rep_gcd) - 1 == 1
            root_dbl = -rep_gcd[1]
            # Sum of roots is -c2 = 2*root_dbl + root_sgl
            root_sgl = -c2_val - 2 * root_dbl
            root_max = max(root_dbl, root_sgl)
        val_at_r = fpoly_eval(num_red, root_max)
        assert val_at_r != 0
        return val_at_r < 0

    cauchy_bound = Fraction(1) + max(abs(c2_val), abs(c1_val), abs(c0_val))

    if disc3 < 0:
        # One real root r, one non-real pair alpha +/- i*beta.
        # alpha > r iff -c2/3 > r iff den_red(-c2/3) > 0.
        mid_pt = -c2_val / 3
        val_mid = fpoly_eval(den_red, mid_pt)
        if val_mid > 0:
            # Complex conjugate pair strictly rightmost
            return True
        if val_mid < 0:
            # Real root r strictly rightmost, r > mid_pt
            high_b = max(mid_pt + 1, cauchy_bound)
            while fpoly_eval(den_red, high_b) <= 0:
                high_b *= 2
            sgn = sign_at_unique_root(num_red, den_red, mid_pt, high_b)
            return sgn < 0
        # Exact tie alpha == r == mid_pt: den_red(w + r) = w * (w^2 + beta_sq)
        beta_sq = c1_val - (c2_val * c2_val) / 3
        assert beta_sq > 0
        a0_val = fpoly_eval(num_red, mid_pt)
        a1_val = fpoly_eval(fpoly_deriv(num_red), mid_pt)
        a2_val = num_red[0] if len(num_red) == 3 else Fraction(0)
        const_term = a0_val / beta_sq
        cos_term = a2_val - const_term
        sin_term_sq = (a1_val * a1_val) / beta_sq
        # Oscillating amplitude squared is cos_term^2 + sin_term_sq > 0 (since gcd == 1)
        amp_sq = cos_term * cos_term + sin_term_sq
        assert amp_sq > 0
        if const_term <= 0:
            return True
        return const_term * const_term < amp_sq

    # disc3 > 0: three distinct real roots r3 < r2 < r1.
    # Larger critical point k_plus = (-c2 + sqrt(disc_q)) / 3 with disc_q = c2^2 - 3*c1 > 0.
    disc_q = c2_val * c2_val - 3 * c1_val
    assert disc_q > 0
    lo_s = Fraction(0)
    hi_s = Fraction(math.isqrt(disc_q.numerator) + 1, max(1, math.isqrt(disc_q.denominator)))
    assert hi_s * hi_s >= disc_q
    low_b = (-c2_val + hi_s) / 3
    for _ in range(250):
        if fpoly_eval(den_red, low_b) < 0:
            break
        mid_s = (lo_s + hi_s) / 2
        if mid_s * mid_s >= disc_q:
            hi_s = mid_s
        else:
            lo_s = mid_s
        low_b = (-c2_val + hi_s) / 3
    assert fpoly_eval(den_red, low_b) < 0
    high_b = max(low_b + 1, cauchy_bound)
    while fpoly_eval(den_red, high_b) <= 0:
        high_b *= 2
    sgn = sign_at_unique_root(num_red, den_red, low_b, high_b)
    return sgn < 0


def certify_not_een(mat):
    """Return (True, (row_idx, col_idx)) if exact algebraic check certifies mat is NOT EEN,
    else (False, None)."""
    order = len(mat)
    if order == 1:
        return False, None
    det_poly, adj = charpoly_and_adjugate_int(mat)
    for row_idx in range(order):
        for col_idx in range(order):
            if has_negative_tail_rational(adj[row_idx][col_idx], det_poly):
                return True, (row_idx, col_idx)
    return False, None


def self_test_resolvent_identity():
    """Verify (zI - A) * adj(zI - A) == det(zI - A) * I on dense order-2 and order-3 matrices."""
    test_mats = [
        ((2, -3), (5, -7)),
        ((3, -2, 5), (-4, 7, -1), (6, -8, 2)),
    ]
    for mat in test_mats:
        order = len(mat)
        det_poly, adj = charpoly_and_adjugate_int(mat)
        z_minus_a = [
            [([1, -mat[r_i][c_i]] if r_i == c_i else ipoly_trim([-mat[r_i][c_i]]))
             for c_i in range(order)]
            for r_i in range(order)
        ]
        for r_i in range(order):
            for c_i in range(order):
                acc = []
                for k_i in range(order):
                    acc = ipoly_add(acc, ipoly_mul(z_minus_a[r_i][k_i], adj[k_i][c_i]))
                expected = det_poly if r_i == c_i else []
                assert acc == expected, f"Resolvent identity failed at {(r_i, c_i)}"


# ---------------------------------------------------------------------------
# 3. Independent witness finder for patterns that do not require EEN
# ---------------------------------------------------------------------------

def generate_candidate_matrices(pat, rng):
    """Yield concrete integer matrices in Q(pat) motivated by spectral/walk obstructions."""
    order = len(pat)

    # 1. Unit sign matrix
    yield pat

    # 2. Single-entry amplification
    for scale in (10, 100):
        for r_i in range(order):
            for c_i in range(order):
                if pat[r_i][c_i] != 0:
                    mat = [list(row) for row in pat]
                    mat[r_i][c_i] = scale * pat[r_i][c_i]
                    yield tuple(tuple(row) for row in mat)

    # 3. Cycle amplification (cycles of length >= 2)
    cycles = simple_cycles(pat)
    for cyc in cycles:
        for scale in (25, 250):
            mat = [list(row) for row in pat]
            cyc_len = len(cyc)
            for idx in range(cyc_len):
                u_v, w_v = cyc[idx], cyc[(idx + 1) % cyc_len]
                mat[u_v][w_v] = scale * pat[u_v][w_v]
            yield tuple(tuple(row) for row in mat)

    # 4. Mixed pair + negative loops (Lemma 5.1(c) style)
    for u_v in range(order):
        for w_v in range(u_v + 1, order):
            if pat[u_v][w_v] * pat[w_v][u_v] == -1:
                for base_scale in (100, 300):
                    mat = [list(row) for row in pat]
                    mat[u_v][w_v] = 3 * base_scale * pat[u_v][w_v]
                    mat[w_v][u_v] = 3 * base_scale * pat[w_v][u_v]
                    mat[u_v][u_v] = base_scale * pat[u_v][u_v]
                    mat[w_v][w_v] = base_scale * pat[w_v][w_v]
                    for other_v in range(order):
                        if other_v not in (u_v, w_v) and pat[other_v][other_v] == -1:
                            mat[other_v][other_v] = -3 * base_scale
                    yield tuple(tuple(row) for row in mat)

    # 5. Negative non-loop arc + positive loop / arc-positive cycle + connecting arcs
    pos_loops = [v_i for v_i in range(order) if pat[v_i][v_i] == 1]
    pos_cycles = [
        cyc for cyc in cycles
        if all(pat[cyc[i]][cyc[(i + 1) % len(cyc)]] == 1 for i in range(len(cyc)))
    ]
    for s_v in range(order):
        for t_v in range(order):
            if s_v != t_v and pat[s_v][t_v] == -1:
                # Amplify negative arc + negative interior loops (failure of (iii))
                for neg_scale, loop_scale in ((500, 20), (5000, 50)):
                    mat = [list(row) for row in pat]
                    mat[s_v][t_v] = -neg_scale
                    for mid_v in range(order):
                        if mid_v not in (s_v, t_v) and pat[mid_v][mid_v] == -1:
                            mat[mid_v][mid_v] = -loop_scale
                    yield tuple(tuple(row) for row in mat)

                # Amplify negative arc + positive loop + all paths between them
                for lp_v in pos_loops:
                    for scale in (100, 500):
                        mat = [list(row) for row in pat]
                        mat[s_v][t_v] = -scale
                        mat[lp_v][lp_v] = scale
                        for mid_v in range(order):
                            if mid_v != lp_v and pat[t_v][mid_v] != 0 and pat[mid_v][lp_v] != 0:
                                mat[t_v][mid_v] = scale * pat[t_v][mid_v]
                                mat[mid_v][lp_v] = scale * pat[mid_v][lp_v]
                            if mid_v != lp_v and pat[lp_v][mid_v] != 0 and pat[mid_v][s_v] != 0:
                                mat[lp_v][mid_v] = scale * pat[lp_v][mid_v]
                                mat[mid_v][s_v] = scale * pat[mid_v][s_v]
                        if pat[t_v][lp_v] != 0:
                            mat[t_v][lp_v] = scale * pat[t_v][lp_v]
                        if pat[lp_v][s_v] != 0:
                            mat[lp_v][s_v] = scale * pat[lp_v][s_v]
                        yield tuple(tuple(row) for row in mat)

                # Amplify negative arc + arc-positive cycle
                for cyc in pos_cycles:
                    for scale in (100, 500):
                        mat = [list(row) for row in pat]
                        mat[s_v][t_v] = -scale
                        cyc_len = len(cyc)
                        for idx in range(cyc_len):
                            u_v, w_v = cyc[idx], cyc[(idx + 1) % cyc_len]
                            mat[u_v][w_v] = scale
                        for v_c in cyc:
                            if pat[t_v][v_c] != 0:
                                mat[t_v][v_c] = scale * pat[t_v][v_c]
                            if pat[v_c][s_v] != 0:
                                mat[v_c][s_v] = scale * pat[v_c][s_v]
                        yield tuple(tuple(row) for row in mat)

    # 6. Deterministic multiscale random fallback
    mag_choices = (1, 2, 5, 10, 50, 200, 1000)
    for _ in range(180):
        mat = tuple(
            tuple(pat[r_i][c_i] * rng.choice(mag_choices) if pat[r_i][c_i] != 0 else 0
                  for c_i in range(order))
            for r_i in range(order)
        )
        yield mat


def find_not_een_witness(pat, rng):
    """Search for an integer matrix A in Q(pat) certified NOT EEN."""
    for cand in generate_candidate_matrices(pat, rng):
        assert matrix_matches_pattern(cand, pat)
        is_not_een, entry_loc = certify_not_een(cand)
        if is_not_een:
            return cand, entry_loc
    return None, None


# ---------------------------------------------------------------------------
# 4. Exact symbolic verifiers (SymPy) for positive patterns of order 3
# ---------------------------------------------------------------------------

def is_nonnegative_poly(expr, syms):
    expanded = sympy.expand(expr)
    if expanded == 0:
        return True
    if not syms:
        return bool(expanded >= 0)
    poly_obj = sympy.Poly(expanded, *syms)
    return all(coeff.is_Rational and coeff >= 0 for coeff in poly_obj.coeffs())


def is_strictly_positive_poly(expr, syms):
    expanded = sympy.expand(expr)
    if expanded == 0:
        return False
    if not syms:
        return bool(expanded > 0)
    poly_obj = sympy.Poly(expanded, *syms)
    coeffs = poly_obj.coeffs()
    return len(coeffs) > 0 and all(coeff.is_Rational and coeff > 0 for coeff in coeffs)


def is_strictly_positive_rat(expr, syms):
    num_expr, den_expr = sympy.fraction(sympy.together(sympy.cancel(expr)))
    if is_strictly_positive_poly(num_expr, syms) and is_strictly_positive_poly(den_expr, syms):
        return True
    if is_strictly_positive_poly(-num_expr, syms) and is_strictly_positive_poly(-den_expr, syms):
        return True
    return False


def build_symbolic_matrix(pat):
    order = len(pat)
    syms = []
    mat = sympy.zeros(order, order)
    for r_i in range(order):
        for c_i in range(order):
            val = pat[r_i][c_i]
            if val != 0:
                sym = sympy.Symbol(f"entry_{r_i}_{c_i}", positive=True)
                syms.append(sym)
                mat[r_i, c_i] = sym if val > 0 else -sym
    return mat, syms


def verify_erickson_extra_symbolic_3x3(pat):
    """Prove symbolically for ALL A in Q(pat) that every nonzero entry of R(z) = (zI - A)^{-1}
    has a unique real rightmost pole with strictly positive leading Laurent coefficient."""
    mat, syms = build_symbolic_matrix(pat)
    z_var = sympy.Symbol("z_var")
    z_minus_a = z_var * sympy.eye(3) - mat
    char_poly = sympy.expand(z_minus_a.det())
    diag_roots = [mat[idx, idx] for idx in range(3)]
    expected_char = sympy.expand(
        (z_var - diag_roots[0]) * (z_var - diag_roots[1]) * (z_var - diag_roots[2])
    )
    if char_poly != expected_char:
        return False, "characteristic polynomial does not split into diagonal factors"

    distinct_poles = []
    for root_expr in diag_roots:
        if root_expr not in distinct_poles:
            distinct_poles.append(root_expr)

    def pole_rank(root_expr):
        if root_expr == 0:
            return 0
        if is_strictly_positive_poly(root_expr, syms):
            return 1
        if is_strictly_positive_poly(-root_expr, syms):
            return -1
        raise ValueError("unexpected diagonal expression")

    adj_mat = z_minus_a.adjugate()
    for r_i in range(3):
        for c_i in range(3):
            num_expr = sympy.expand(adj_mat[r_i, c_i])
            if num_expr == 0:
                continue
            mults = {
                r_expr: sum(1 for d_r in diag_roots if d_r == r_expr)
                for r_expr in distinct_poles
            }
            for r_expr in distinct_poles:
                while mults[r_expr] > 0:
                    if sympy.expand(num_expr.subs(z_var, r_expr)) == 0:
                        quot_expr = sympy.expand(sympy.quo(num_expr, z_var - r_expr, z_var))
                        if sympy.expand(num_expr - quot_expr * (z_var - r_expr)) != 0:
                            return False, "exact division mismatch"
                        num_expr = quot_expr
                        mults[r_expr] -= 1
                    else:
                        break
            active_poles = [r_expr for r_expr, m_val in mults.items() if m_val > 0]
            if not active_poles:
                return False, "no poles left for nonzero entry"
            max_rk = max(pole_rank(r_expr) for r_expr in active_poles)
            top_poles = [r_expr for r_expr in active_poles if pole_rank(r_expr) == max_rk]
            if len(top_poles) != 1:
                return False, f"no unique rightmost pole at ({r_i},{c_i})"
            r_top = top_poles[0]
            rest_den = sympy.Integer(1)
            for r_expr, m_val in mults.items():
                if r_expr != r_top and m_val > 0:
                    rest_den *= (r_top - r_expr) ** m_val
            lead_num = sympy.expand(num_expr.subs(z_var, r_top))
            if not is_strictly_positive_rat(lead_num / rest_den, syms):
                return False, f"leading Laurent coeff not strictly positive at ({r_i},{c_i})"
    return True, "verified EEN symbolically for all A in Q(S)"


def verify_eep_symbolic_3x3(pat):
    """Prove symbolically for ALL A in Q(pat) that A has a unique simple strictly rightmost
    real eigenvalue h > d_max with strictly positive spectral projection adj(hI - A)/f'(h),
    establishing that pat requires eventual exponential positivity (EEP)."""
    mat, syms = build_symbolic_matrix(pat)
    pos_diags = [mat[idx, idx] for idx in range(3) if pat[idx][idx] == 1]
    if len(pos_diags) > 1:
        return False, "more than one positive diagonal entry"
    shift = pos_diags[0] if pos_diags else sympy.Integer(0)

    u_var = sympy.Symbol("u_var")
    shifted = (shift + u_var) * sympy.eye(3) - mat
    g_expr = sympy.expand(shifted.det())
    g_poly = sympy.Poly(g_expr, u_var)
    if g_poly.degree() != 3:
        return False, "characteristic polynomial degree != 3"
    coeff_list = g_poly.all_coeffs()
    if coeff_list[0] != 1:
        return False, "characteristic polynomial not monic"
    b2_expr, b1_expr, b0_expr = coeff_list[1], coeff_list[2], coeff_list[3]

    # g(u) = u^3 + b2*u^2 + b1*u + b0 with b2 >= 0, b1 > 0, b0 < 0
    # => unique positive root u_* > 0 with g'(u_*) > 0 and g''(u_*) > 0
    # => h = shift + u_* is simple and strictly rightmost (by cubic Routh-Hurwitz).
    if not is_nonnegative_poly(b2_expr, syms):
        return False, "b2 is not nonnegative"
    if not is_strictly_positive_poly(b1_expr, syms):
        return False, "b1 is not strictly positive"
    if not is_strictly_positive_poly(-b0_expr, syms):
        return False, "b0 is not strictly negative"

    # Verify every entry of adj((shift + u_*)I - A) is strictly positive.
    adj_mat = shifted.adjugate()
    for r_i in range(3):
        for c_i in range(3):
            w_expr = sympy.expand(adj_mat[r_i, c_i])
            if w_expr == 0:
                return False, f"adjugate ({r_i},{c_i}) is identically zero"
            w_poly = sympy.Poly(w_expr, u_var)
            w_coeffs = w_poly.all_coeffs()
            while len(w_coeffs) < 3:
                w_coeffs = [sympy.Integer(0)] + w_coeffs
            q2_expr, q1_expr, q0_expr = w_coeffs

            # Case 1: polynomial in u with all nonnegative coeffs and at least one strictly positive
            if (
                is_nonnegative_poly(q2_expr, syms)
                and is_nonnegative_poly(q1_expr, syms)
                and is_nonnegative_poly(q0_expr, syms)
                and (
                    is_strictly_positive_poly(q2_expr, syms)
                    or is_strictly_positive_poly(q1_expr, syms)
                    or is_strictly_positive_poly(q0_expr, syms)
                )
            ):
                continue

            # Case 2: linear q0 + q1*u with q0 > 0, -q1 > 0; check u_* < q0/(-q1) via g(q0/(-q1)) > 0
            if (
                q2_expr == 0
                and is_strictly_positive_poly(q0_expr, syms)
                and is_strictly_positive_poly(-q1_expr, syms)
            ):
                u_bound = q0_expr / (-q1_expr)
                g_at_bound = g_expr.subs(u_var, u_bound)
                if is_strictly_positive_rat(g_at_bound, syms):
                    continue

            return False, f"adjugate ({r_i},{c_i}) strict positivity unverified"

    return True, "verified EEP symbolically for all A in Q(S)"


# ---------------------------------------------------------------------------
# 5. The ten patterns from eq. (1.2) of the paper
# ---------------------------------------------------------------------------

def paper_ten_patterns():
    """Return the exact list of 10 order-3 sign patterns in equation (1.2)."""
    patterns = []
    # First family: [[lam1, +, -], [0, lam2, +], [+, 0, lam3]]
    # with lam1, lam3 in {0, -}, lam2 in {0, +}.
    for lam_one in (0, -1):
        for lam_two in (0, 1):
            for lam_three in (0, -1):
                patterns.append((
                    (lam_one, 1, -1),
                    (0, lam_two, 1),
                    (1, 0, lam_three),
                ))
    # Second family: [[0, +, 0], [-, lam, +], [+, -, 0]] with lam in {0, -}.
    for lam_mid in (0, -1):
        patterns.append((
            (0, 1, 0),
            (-1, lam_mid, 1),
            (1, -1, 0),
        ))
    assert len(patterns) == 10
    return patterns


def permutation_closure(patterns):
    """Return set of all patterns arising by permutation of indices P * S * P^T."""
    closed = set()
    for pat in patterns:
        order = len(pat)
        for perm in itertools.permutations(range(order)):
            closed.add(permute_pattern(pat, perm))
    return closed


# ---------------------------------------------------------------------------
# 6. Full verification pipeline & negative controls
# ---------------------------------------------------------------------------

def verify_claim_for_ten_list(ten_list, rng, full_individual_check=True):
    """Run the full order-3 verification procedure parameterized by a candidate list
    of extra EEP patterns (allowing negative controls to use the exact same checker)."""
    # 1. Verify all patterns in ten_list symbolically require EEP
    eep_failures = []
    for idx, pat in enumerate(ten_list):
        ok, msg = verify_eep_symbolic_3x3(pat)
        if not ok:
            eep_failures.append((idx, pat, msg))

    ten_closure = permutation_closure(ten_list)

    # 2. Classify all 19683 patterns of order 3
    ess_nonneg = set()
    erickson_extra = set()
    all_pats_3 = list(all_sign_patterns(3))
    for pat in all_pats_3:
        if not has_offdiag_negative(pat):
            ess_nonneg.add(pat)
            assert check_erickson_conditions(pat)
        elif check_erickson_conditions(pat):
            erickson_extra.add(pat)

    erickson_all = ess_nonneg | erickson_extra
    disjoint_from_erickson = len(erickson_all & ten_closure) == 0
    claimed_een = erickson_all | ten_closure
    claimed_non_een = [pat for pat in all_pats_3 if pat not in claimed_een]

    # 3. Verify all erickson_extra orbits symbolically require EEN
    extra_reps = {}
    for pat in erickson_extra:
        rep, _, _ = canonical_orbit_key(pat)
        extra_reps.setdefault(rep, []).append(pat)
    extra_failures = []
    for rep in extra_reps:
        ok, msg = verify_erickson_extra_symbolic_3x3(rep)
        if not ok:
            extra_failures.append((rep, msg))

    # 4. Find and certify concrete non-EEN witnesses for every claimed_non_een orbit
    non_een_orbits = {}
    for pat in claimed_non_een:
        rep, inv_perm, trans_flag = canonical_orbit_key(pat)
        non_een_orbits.setdefault(rep, []).append((pat, inv_perm, trans_flag))

    orbit_witnesses = {}
    unwitnessed_orbits = []
    for rep in sorted(non_een_orbits.keys()):
        wit, entry_loc = find_not_een_witness(rep, rng)
        if wit is None:
            unwitnessed_orbits.append(rep)
        else:
            orbit_witnesses[rep] = (wit, entry_loc)

    # 5. Independently verify every individual pattern in claimed_non_een
    individual_failures = 0
    individual_verified = 0
    if full_individual_check and not unwitnessed_orbits:
        for rep, members in non_een_orbits.items():
            base_wit, _ = orbit_witnesses[rep]
            for pat, inv_perm, trans_flag in members:
                mat = apply_orbit_transform(base_wit, inv_perm, trans_flag)
                if not matrix_matches_pattern(mat, pat):
                    individual_failures += 1
                    continue
                is_not_een, _ = certify_not_een(mat)
                if is_not_een:
                    individual_verified += 1
                else:
                    individual_failures += 1

    return {
        "eep_failures": eep_failures,
        "extra_failures": extra_failures,
        "extra_orbit_count": len(extra_reps),
        "disjoint_from_erickson": disjoint_from_erickson,
        "count_ess_nonneg": len(ess_nonneg),
        "count_erickson_extra": len(erickson_extra),
        "count_ten_closure": len(ten_closure),
        "count_claimed_een": len(claimed_een),
        "count_claimed_non_een": len(claimed_non_een),
        "non_een_orbit_count": len(non_een_orbits),
        "unwitnessed_orbits": unwitnessed_orbits,
        "individual_verified": individual_verified,
        "individual_failures": individual_failures,
        "claimed_een_set": claimed_een,
    }


def main():
    self_test_resolvent_identity()
    rng = random.Random(20261227)

    # ---- Order 1 (3 patterns) ----
    order1_pats = list(all_sign_patterns(1))
    order1_erickson = [pat for pat in order1_pats if check_erickson_conditions(pat)]
    order1_ok = (len(order1_pats) == 3 and len(order1_erickson) == 3)
    # Every 1x1 matrix has exp(tau*a) > 0 for all tau, so all 3 require EEN.

    # ---- Order 2 (81 patterns) ----
    order2_pats = list(all_sign_patterns(2))
    order2_erickson = [pat for pat in order2_pats if check_erickson_conditions(pat)]
    order2_non_erickson = [pat for pat in order2_pats if not check_erickson_conditions(pat)]
    # All order-2 patterns satisfying (i)-(iii) must have no negative off-diagonal entry
    order2_pos_ess_nonneg = all(not has_offdiag_negative(pat) for pat in order2_erickson)
    order2_neg_verified = 0
    order2_neg_failed = 0
    for pat in order2_non_erickson:
        wit, _ = find_not_een_witness(pat, rng)
        if wit is not None and matrix_matches_pattern(wit, pat):
            order2_neg_verified += 1
        else:
            order2_neg_failed += 1
    order2_max_neg = max(count_negative_entries(pat) for pat in order2_erickson)
    order2_ok = (
        len(order2_pats) == 81
        and len(order2_erickson) == 36
        and len(order2_non_erickson) == 45
        and order2_pos_ess_nonneg
        and order2_neg_verified == 45
        and order2_neg_failed == 0
        and order2_max_neg <= 2
    )

    print(
        f"Order 1: {len(order1_erickson)}/{len(order1_pats)} EEN (ok={order1_ok}); "
        f"Order 2: {len(order2_erickson)} EEN, {order2_neg_verified}/45 non-EEN certified (ok={order2_ok})"
    )

    # ---- Order 3 (19683 patterns) ----
    ten_list = paper_ten_patterns()
    res3 = verify_claim_for_ten_list(ten_list, rng, full_individual_check=True)

    # Numerical expm cross-check on all 10 patterns in (1.2) + Section 1.1 (A+I)^8, (A+I)^9
    expm_ok = True
    for pat in ten_list:
        mat_np = np.array(pat, dtype=float)
        exp_mat = expm(20.0 * mat_np)
        if not np.all(exp_mat > 0.0):
            expm_ok = False
    ex_mat = np.array([[0, 1, -1], [0, 0, 1], [1, 0, 0]], dtype=np.int64)
    eye3 = np.eye(3, dtype=np.int64)
    pow8 = np.linalg.matrix_power(ex_mat + eye3, 8)
    pow9 = np.linalg.matrix_power(ex_mat + eye3, 9)
    sec1_powers_ok = bool(np.all(pow8 > 0) and np.all(pow9 > 0))

    # Erickson's negative-entry bound for order 3: (3-1)(3-2)/2 + 2 = 3
    order3_max_neg = max(count_negative_entries(pat) for pat in res3["claimed_een_set"])
    bound3_ok = (order3_max_neg <= 3)

    order3_ok = (
        len(res3["eep_failures"]) == 0
        and len(res3["extra_failures"]) == 0
        and res3["disjoint_from_erickson"]
        and res3["count_ess_nonneg"] == 1728
        and res3["count_erickson_extra"] == 48
        and res3["count_ten_closure"] == 60
        and res3["count_claimed_een"] == 1836
        and res3["count_claimed_non_een"] == 17847
        and len(res3["unwitnessed_orbits"]) == 0
        and res3["individual_verified"] == 17847
        and res3["individual_failures"] == 0
        and expm_ok
        and sec1_powers_ok
        and bound3_ok
    )

    print(
        f"Order 3: total={res3['count_claimed_een'] + res3['count_claimed_non_een']}, "
        f"EEN={res3['count_claimed_een']} "
        f"({res3['count_ess_nonneg']} ess-nonneg + {res3['count_erickson_extra']} Erickson-extra "
        f"[{res3['extra_orbit_count']} orbits verified] + {res3['count_ten_closure']} from 10 EEP patterns), "
        f"non-EEN={res3['individual_verified']}/{res3['count_claimed_non_een']} individually certified "
        f"across {res3['non_een_orbit_count']} orbits, expm_ok={expm_ok}, "
        f"sec1_powers_ok={sec1_powers_ok}, max_neg={order3_max_neg} (ok={order3_ok})"
    )

    # ---- Negative Controls ----
    # Control 1: Corrupt (1.2) by flipping lam2 -> -1 in the first pattern (must be rejected)
    corrupt_add_one = ((0, 1, -1), (0, -1, 1), (1, 0, 0))
    ctrl1_eep_ok, ctrl1_eep_msg = verify_eep_symbolic_3x3(corrupt_add_one)
    ctrl1_wit, _ = find_not_een_witness(corrupt_add_one, rng)
    ctrl1_rejected = (not ctrl1_eep_ok) and (ctrl1_wit is not None)

    # Control 2: Corrupt (1.2) by flipping lam1 -> +1 in the first pattern (must be rejected)
    corrupt_add_two = ((1, 1, -1), (0, 0, 1), (1, 0, 0))
    ctrl2_eep_ok, ctrl2_eep_msg = verify_eep_symbolic_3x3(corrupt_add_two)
    ctrl2_wit, _ = find_not_een_witness(corrupt_add_two, rng)
    ctrl2_rejected = (not ctrl2_eep_ok) and (ctrl2_wit is not None)

    # Control 3: Corrupt (1.2) by omitting pattern 0 (so it falls into claimed_non_een);
    # running the exact same checker must fail to find any non-EEN witness for it.
    omitted_list = ten_list[1:]
    ctrl3_res = verify_claim_for_ten_list(omitted_list, rng, full_individual_check=False)
    ctrl3_rejected = (
        len(ctrl3_res["unwitnessed_orbits"]) > 0
        and ctrl3_res["count_claimed_een"] != 1836
    )

    # Control 4: Certifier must reject a known EEP matrix as NOT non-EEN
    ctrl4_not_een, _ = certify_not_een(((0, 1, -1), (0, 0, 1), (1, 0, 0)))
    ctrl4_rejected = (not ctrl4_not_een)

    all_controls_rejected = ctrl1_rejected and ctrl2_rejected and ctrl3_rejected and ctrl4_rejected
    print(
        f"Negative controls: corrupt_add1_rejected={ctrl1_rejected} ({ctrl1_eep_msg}), "
        f"corrupt_add2_rejected={ctrl2_rejected} ({ctrl2_eep_msg}), "
        f"corrupt_omit_rejected={ctrl3_rejected} "
        f"(unwitnessed_orbits={len(ctrl3_res['unwitnessed_orbits'])}), "
        f"eep_matrix_rejected_by_not_een={ctrl4_rejected}"
    )

    overall_holds = order1_ok and order2_ok and order3_ok
    summary = {
        "result": "HOLDS" if overall_holds else "FAILS",
        "checked": (
            "All 3 order-1, 81 order-2, and 19683 order-3 sign patterns against Theorem 1.6: "
            "Erickson conditions (i)-(iii), permutation closure of the 10 patterns in (1.2), "
            "exact SymPy symbolic proofs over all real A in Q(S) for all positive patterns "
            "(including EEP for all 10 patterns), exact integer/rational Laplace-pole certification "
            "of concrete non-EEN witnesses for all 45 negative order-2 and all 17847 negative order-3 "
            "patterns, numerical expm cross-checks, and negative-entry bounds for orders 2 and 3"
        ),
        "not_checked": "General theorems for arbitrary order n >= 4 (infinite family)",
        "control": "REJECTED" if all_controls_rejected else "ACCEPTED",
        "numbers": (
            f"n=1: 3/3 EEN; n=2: 36/81 EEN, 45/45 non-EEN certified, max_neg={order2_max_neg}; "
            f"n=3: {res3['count_claimed_een']}/19683 EEN "
            f"({res3['count_ess_nonneg']}+{res3['count_erickson_extra']}+{res3['count_ten_closure']}), "
            f"{res3['individual_verified']}/17847 non-EEN certified across "
            f"{res3['non_een_orbit_count']} orbits, max_neg={order3_max_neg}"
        ),
    }
    print(json.dumps(summary))
    sys.exit(0 if (overall_holds and all_controls_rejected) else 1)


if __name__ == "__main__":
    main()
