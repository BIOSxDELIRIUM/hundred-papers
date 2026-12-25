#!/usr/bin/env python3
"""
Independent computational verification of the finite claims in:
"Universal reconstruction of finite systems of reversible moves" (Michael Reale).

Pure Python 3.11 standard library (exact rational arithmetic; no numpy/scipy).

Checks performed from definitions:
1. Exact solution of the degree-5 semi-infinite polynomial optimization problem (Theorem 6A):
   - Independent exact rational Remez / dual-simplex exchange starting from a naive basis
     {1/2, 1/3, 1/4, 1/5, 1/6, 0} (not using the paper's nodes) over ALL integers d >= 2 and 0.
   - Exact algebraic proof of 0 <= P(1/d) <= 1 for ALL integers d >= 2 via Cauchy's
     root bound and exact integer/Sturm verification.
   - Exact Lagrange dual proof of global optimality and uniqueness over R_{<=5}[t].
   - Exact match against the paper's printed P(t), P(1) = 709309/165, and A(d), B(d).
2. Parity constraint raising the five-word guarantee from 4,298 to 8,597 states
   (Theorem 6B) and the 84-state two-element-orbit lower bound:
   - Case 1: 2 * P(1) = 1418618/165 > 8597.
   - Case 2: Q2(t) = (1 + T_5(6t - 1))/2 verified to satisfy 0 <= Q2(t) <= 1 for ALL
     real t in [0, 1/3] via exact rational square-free decomposition + Sturm sequence,
     with Q2(1) = 23763 > 8597 and Q2(1/2) = 363/2 giving >= 84 excess 2-orbit states.
3. Auxiliary finite claims in the paper:
   - Table of optimal B(b, r) for k = 2..10 (Section 2).
   - 7-state Fano plane Gassmann pair (Section 8) across all 168 elements of PSL(3, 2).
   - 6-state (Z/2)^2 Gassmann pair (Section 10): index-2 parity congruence & Lemma 5 moments.
   - Partial bijection system with blocked moves: Lemma 3 domain test & Corollary 12
     degree-<=3 ring construction with L + 4m edges.
4. Negative controls:
   - Shifted thresholds (4,299 / 8,598), corrupted active node (1/25 -> 1/26),
     perturbed polynomial coefficient, perturbed Case-2 polynomial, and corrupted
     Fano move B — all must be REJECTED by the exact same checking procedures.
"""

from collections import deque
from fractions import Fraction
import json
import math


# =============================================================================
# 1. Exact rational polynomial arithmetic, square-free decomposition, and Sturm
# =============================================================================

def poly_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [
        (a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ]
    return poly_trim(res)


def poly_sub(a, b):
    n = max(len(a), len(b))
    res = [
        (a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ]
    return poly_trim(res)


def poly_scale(a, c):
    if c == 0 or not a:
        return []
    return poly_trim([x * c for x in a])


def poly_mul(a, b):
    if not a or not b:
        return []
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    return poly_trim(res)


def poly_eval(p, x):
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_divmod(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    if not b:
        raise ZeroDivisionError("Polynomial division by zero")
    db = len(b) - 1
    lb = b[-1]
    if len(a) - 1 < db:
        return [], a
    q = [Fraction(0)] * (len(a) - db)
    while len(a) - 1 >= db:
        shift = len(a) - 1 - db
        coef = a[-1] / lb
        q[shift] = coef
        for i in range(db + 1):
            a[shift + i] -= coef * b[i]
        a = poly_trim(a)
    return poly_trim(q), a


def poly_deriv(p):
    if len(p) <= 1:
        return []
    return poly_trim([p[i] * i for i in range(1, len(p))])


def poly_monic(p):
    p = poly_trim(p)
    if not p:
        return []
    inv = Fraction(1) / p[-1]
    return [c * inv for c in p]


def poly_gcd(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    while b:
        _, r = poly_divmod(a, b)
        a, b = b, r
    return poly_monic(a) if a else []


def poly_odd_sqf_part(f):
    """
    Given nonzero f in Q[x], compute exact square-free decomposition
    f = c * prod_{m >= 1} e_m^m, verify reconstruction, and return
    odd_part = sign(c) * prod_{m odd} e_m.
    Then f(x) / odd_part(x) = |c| * S(x)^2 >= 0 everywhere on R.
    """
    f = poly_trim(f)
    if not f:
        return []
    lead = f[-1]
    lead_sign = Fraction(1) if lead > 0 else Fraction(-1)
    f_cur = poly_monic(f)

    layers = []
    while len(f_cur) > 1:
        g = poly_gcd(f_cur, poly_deriv(f_cur))
        h, rem = poly_divmod(f_cur, g)
        assert not rem
        layers.append(poly_monic(h))
        f_cur = g

    odd_part = [lead_sign]
    recon = [lead]
    for m in range(1, len(layers) + 1):
        h_m = layers[m - 1]
        h_next = layers[m] if m < len(layers) else [Fraction(1)]
        e_m, rem = poly_divmod(h_m, h_next)
        assert not rem
        e_m = poly_monic(e_m)
        if m % 2 == 1:
            odd_part = poly_mul(odd_part, e_m)
        for _ in range(m):
            recon = poly_mul(recon, e_m)

    assert recon == f, "Square-free decomposition self-check failed"
    return poly_trim(odd_part)


def sturm_roots_open(h, a, b):
    """Exact number of real roots of square-free h in open interval (a, b)."""
    assert a < b
    h = poly_trim(h)
    if not h:
        raise ValueError("Zero polynomial passed to Sturm counter")
    while poly_eval(h, a) == 0:
        h, rem = poly_divmod(h, [-a, Fraction(1)])
        assert not rem
    while poly_eval(h, b) == 0:
        h, rem = poly_divmod(h, [-b, Fraction(1)])
        assert not rem
    if len(h) <= 1:
        return 0

    seq = [h, poly_deriv(h)]
    while len(seq[-1]) > 1:
        _, rem = poly_divmod(seq[-2], seq[-1])
        if not rem:
            break
        seq.append(poly_scale(rem, Fraction(-1)))

    def variations(x):
        signs = []
        for p in seq:
            v = poly_eval(p, x)
            if v != 0:
                signs.append(1 if v > 0 else -1)
        return sum(1 for i in range(len(signs) - 1) if signs[i] != signs[i + 1])

    return variations(a) - variations(b)


def poly_nonneg_on_interval(f, a, b):
    """
    Exact decision procedure: returns True iff f(t) >= 0 for ALL real t in [a, b].
    Since f = odd_part * (positive * square) with odd_part square-free, f >= 0 on [a, b]
    iff odd_part has 0 roots in (a, b) and odd_part((a + b) / 2) > 0.
    """
    f = poly_trim(f)
    if not f:
        return True
    if a == b:
        return poly_eval(f, a) >= 0
    odd_part = poly_odd_sqf_part(f)
    if sturm_roots_open(odd_part, a, b) != 0:
        return False
    mid = (a + b) / 2
    return poly_eval(odd_part, mid) > 0


def chebyshev_poly(r, arg_poly):
    """Exact T_r(arg_poly) from T_0 = 1, T_1 = z, T_{k+1} = 2 z T_k - T_{k-1}."""
    if r == 0:
        return [Fraction(1)]
    if r == 1:
        return poly_trim(arg_poly)
    t_prev = [Fraction(1)]
    t_curr = poly_trim(arg_poly)
    two_z = poly_scale(arg_poly, Fraction(2))
    for _ in range(1, r):
        t_next = poly_sub(poly_mul(two_z, t_curr), t_prev)
        t_prev, t_curr = t_curr, t_next
    return t_curr


def chebyshev_eval_int(r, z):
    """Exact integer T_r(z) from the recurrence."""
    if r == 0:
        return 1
    if r == 1:
        return z
    t0, t1 = 1, z
    for _ in range(1, r):
        t0, t1 = t1, 2 * z * t1 - t0
    return t1


# =============================================================================
# 2. Independent exact Remez/dual-simplex discovery & verification (Theorem 6A)
# =============================================================================

def _eval_int_poly(c, d):
    val = 0
    for coef in reversed(c):
        val = val * d + coef
    return val


def _find_int_neg_in_range(c, f_frac, lo, hi):
    """Return an integer d in [lo, hi] with P(d) < 0, or None if P(d) >= 0 for all int d in [lo, hi]."""
    if lo > hi:
        return None
    if _eval_int_poly(c, lo) < 0:
        return lo
    if _eval_int_poly(c, hi) < 0:
        return hi
    if hi - lo <= 16:
        for d in range(lo + 1, hi):
            if _eval_int_poly(c, d) < 0:
                return d
        return None
    if poly_nonneg_on_interval(f_frac, Fraction(lo), Fraction(hi)):
        return None
    mid = (lo + hi) // 2
    if _eval_int_poly(c, mid) < 0:
        return mid
    res = _find_int_neg_in_range(c, f_frac, lo, mid)
    if res is not None:
        return res
    return _find_int_neg_in_range(c, f_frac, mid + 1, hi)


def int_poly_nonneg_for_all_ge(coeffs, d_start=2):
    """
    Exact proof that integer polynomial P(d) = sum coeffs[j] d^j >= 0 for ALL integers d >= d_start.
    Uses Cauchy's root bound: for d >= 1 + ceil(max|a_j| / |lead|) + 1, sign(P(d)) == sign(lead).
    Returns (is_nonneg, cauchy_bound, counterexample_d_or_None).
    """
    c = list(coeffs)
    while c and c[-1] == 0:
        c.pop()
    if not c:
        return True, d_start, None
    lead = c[-1]
    max_other = max((abs(x) for x in c[:-1]), default=0)

    if lead < 0:
        bound = max(d_start, 1 + (max_other + (-lead) - 1) // (-lead) + 1)
        for d in range(d_start, min(bound, 2000) + 1):
            if _eval_int_poly(c, d) < 0:
                return False, bound, d
        assert _eval_int_poly(c, bound) < 0
        return False, bound, bound

    cauchy_int = max(d_start, 1 + (max_other + lead - 1) // lead + 1)
    if cauchy_int <= 50000:
        for d in range(d_start, cauchy_int + 1):
            if _eval_int_poly(c, d) < 0:
                return False, cauchy_int, d
        return True, cauchy_int, None

    direct_end = min(cauchy_int, 2000)
    for d in range(d_start, direct_end + 1):
        if _eval_int_poly(c, d) < 0:
            return False, cauchy_int, d
    f_frac = [Fraction(x) for x in c]
    cex = _find_int_neg_in_range(c, f_frac, direct_end + 1, cauchy_int)
    if cex is not None:
        return False, cauchy_int, cex
    return True, cauchy_int, None


def lagrange_poly_and_weights(nodes):
    """Exact interpolating polynomial and Lagrange evaluation weights at t = 1."""
    k = len(nodes)
    poly = []
    weights = []
    for i in range(k):
        ti, yi = nodes[i]
        basis = [Fraction(1)]
        denom = Fraction(1)
        for j in range(k):
            if j == i:
                continue
            tj = nodes[j][0]
            basis = poly_mul(basis, [-tj, Fraction(1)])
            denom *= (ti - tj)
        basis = poly_scale(basis, Fraction(1) / denom)
        weights.append(poly_eval(basis, Fraction(1)))
        if yi != 0:
            poly = poly_add(poly, poly_scale(basis, yi))
    return poly_trim(poly), weights


def solve_degree5_remez(scan_max_d=500, max_iters=200):
    """
    Independently solve the semi-infinite linear program:
      maximize Q(1) over deg(Q) <= 5
      subject to 0 <= Q(0) <= 1 and 0 <= Q(1/d) <= 1 for ALL integers d >= 2
    via exact rational Remez / dual-simplex exchange in pure Python.
    Starts from a naive initial basis {1/2, 1/3, 1/4, 1/5, 1/6, 0} (not the paper's nodes).
    Returns (active_nodes_max, exact_max, exact_min, iterations).
    """
    node_ts = [
        Fraction(1, 2),
        Fraction(1, 3),
        Fraction(1, 4),
        Fraction(1, 5),
        Fraction(1, 6),
        Fraction(0),
    ]
    prev_upper = None

    for it in range(1, max_iters + 1):
        node_ts.sort(reverse=True)
        L_polys = []
        weights = []
        for i in range(6):
            ti = node_ts[i]
            basis = [Fraction(1)]
            denom = Fraction(1)
            for j in range(6):
                if j == i:
                    continue
                tj = node_ts[j]
                basis = poly_mul(basis, [-tj, Fraction(1)])
                denom *= (ti - tj)
            basis = poly_scale(basis, Fraction(1) / denom)
            L_polys.append(basis)
            weights.append(poly_eval(basis, Fraction(1)))

        for i, w in enumerate(weights):
            assert (w > 0) == (i % 2 == 0), f"Unexpected Lagrange weight sign at i={i}: {w}"

        P = []
        for i in range(0, 6, 2):
            P = poly_add(P, L_polys[i])
        upper = poly_eval(P, Fraction(1))
        if prev_upper is not None:
            assert upper < prev_upper, f"Objective failed to decrease: {upper} >= {prev_upper}"
        prev_upper = upper

        # Fast float scan on {0} U {1/d : 2 <= d <= scan_max_d} to pick largest violation
        P_float = [float(c) for c in P] + [0.0] * (6 - len(P))
        c0, c1, c2, c3, c4, c5 = P_float
        best_viol = 0.0
        best_t = None

        if c0 > 1.0 and (c0 - 1.0) > best_viol:
            best_viol, best_t = c0 - 1.0, Fraction(0)
        elif c0 < 0.0 and (-c0) > best_viol:
            best_viol, best_t = -c0, Fraction(0)

        for d in range(2, scan_max_d + 1):
            t = 1.0 / d
            val = ((((c5 * t + c4) * t + c3) * t + c2) * t + c1) * t + c0
            if val > 1.0:
                viol = val - 1.0
                if viol > best_viol:
                    best_viol, best_t = viol, Fraction(1, d)
            elif val < 0.0:
                viol = -val
                if viol > best_viol:
                    best_viol, best_t = viol, Fraction(1, d)

        t_star = None
        val_star = None
        if best_t is not None and best_viol > 1e-12:
            exact_val = poly_eval(P, best_t)
            if exact_val > 1 or exact_val < 0:
                t_star, val_star = best_t, exact_val

        # Exact global feasibility check over {0} U {1/d : ALL integers d >= 2}
        if t_star is None:
            v0_exact = poly_eval(P, Fraction(0))
            if v0_exact > 1 or v0_exact < 0:
                t_star, val_star = Fraction(0), v0_exact
            else:
                M = math.lcm(1, *(c.denominator for c in P))
                N0 = [int(M * (P[5 - k] if (5 - k) < len(P) else Fraction(0))) for k in range(6)]
                N1 = [-N0[k] for k in range(6)]
                N1[5] += M
                ok0, _, cex0 = int_poly_nonneg_for_all_ge(N0, d_start=2)
                if not ok0:
                    t_star = Fraction(1, cex0)
                    val_star = poly_eval(P, t_star)
                else:
                    ok1, _, cex1 = int_poly_nonneg_for_all_ge(N1, d_start=2)
                    if not ok1:
                        t_star = Fraction(1, cex1)
                        val_star = poly_eval(P, t_star)

        if t_star is None:
            active_nodes = [
                (t, Fraction(1) if i % 2 == 0 else Fraction(0))
                for i, t in enumerate(node_ts)
            ]
            return active_nodes, upper, Fraction(1) - upper, it

        # Exact dual-simplex pivot: replace the unique leaving node with t_star
        L_vals = [poly_eval(Lp, t_star) for Lp in L_polys]
        best_ratio = None
        leave_idx = None
        if val_star > 1:
            for i in range(6):
                s_i = 1 if i % 2 == 0 else -1
                if s_i * L_vals[i] > 0:
                    ratio = weights[i] / L_vals[i]
                    if best_ratio is None or ratio < best_ratio:
                        best_ratio = ratio
                        leave_idx = i
        else:
            assert val_star < 0
            for i in range(6):
                s_i = 1 if i % 2 == 0 else -1
                if s_i * L_vals[i] < 0:
                    ratio = -weights[i] / L_vals[i]
                    if best_ratio is None or ratio < best_ratio:
                        best_ratio = ratio
                        leave_idx = i

        assert leave_idx is not None and best_ratio > 0
        node_ts[leave_idx] = t_star

    raise RuntimeError("Exact Remez exchange did not converge within max_iters")


def verify_degree5_certificate(poly, node_ts, target_n_poly, target_n_parity):
    """
    Unified exact verifier for Theorem 6A + Case 1 of Theorem 6B.
    Checks:
      1. deg(poly) <= 5.
      2. Exact feasibility: 0 <= poly(0) <= 1 and 0 <= poly(1/d) <= 1 for ALL integers d >= 2.
      3. Exact Lagrange dual optimality & uniqueness over R_{<=5}[t] using node_ts.
      4. Thresholds: |poly(1)| > target_n_poly and 2*|poly(1)| > target_n_parity.
    """
    details = {}
    poly = poly_trim(poly)
    if len(poly) > 6:
        return False, {"reason": "degree exceeds 5"}

    val0 = poly_eval(poly, Fraction(0))
    if not (0 <= val0 <= 1):
        return False, {"reason": f"infeasible at t=0: P(0)={val0}"}

    M = math.lcm(1, *(c.denominator for c in poly))
    N0 = [int(M * (poly[5 - k] if (5 - k) < len(poly) else Fraction(0))) for k in range(6)]
    N1 = [-N0[k] for k in range(6)]
    N1[5] += M

    ok0, bound0, cex0 = int_poly_nonneg_for_all_ge(N0, d_start=2)
    if not ok0:
        return False, {"reason": f"P(1/d) < 0 at d={cex0}", "P(1/d)": str(poly_eval(poly, Fraction(1, cex0)))}
    ok1, bound1, cex1 = int_poly_nonneg_for_all_ge(N1, d_start=2)
    if not ok1:
        return False, {"reason": f"P(1/d) > 1 at d={cex1}", "P(1/d)": str(poly_eval(poly, Fraction(1, cex1)))}

    details["common_denom"] = M
    details["cauchy_bounds"] = (bound0, bound1)

    if len(node_ts) != 6 or len(set(node_ts)) != 6:
        return False, {"reason": "nodes must be 6 distinct points"}
    node_ts_sorted = sorted(node_ts, reverse=True)
    for t in node_ts_sorted:
        if t != 0 and not (t.numerator == 1 and t.denominator >= 2):
            return False, {"reason": f"invalid reciprocal node {t}"}

    node_pairs = [(t, poly_eval(poly, t)) for t in node_ts_sorted]
    interp_poly, weights = lagrange_poly_and_weights(node_pairs)
    if interp_poly != poly:
        return False, {"reason": "interpolation mismatch"}

    for k in range(6):
        lhs = sum(w * (t ** k) for w, (t, _) in zip(weights, node_pairs))
        if lhs != 1:
            return False, {"reason": f"dual identity failed at power {k}"}

    if any(w == 0 for w in weights):
        return False, {"reason": "zero Lagrange weight (uniqueness not certified)"}

    upper_bound = sum(w for w in weights if w > 0)
    lower_bound = sum(w for w in weights if w < 0)
    p1 = poly_eval(poly, Fraction(1))

    if upper_bound > -lower_bound:
        if p1 != upper_bound:
            return False, {"reason": f"does not attain dual upper bound {upper_bound}"}
        for w, (t, val) in zip(weights, node_pairs):
            expected = Fraction(1) if w > 0 else Fraction(0)
            if val != expected:
                return False, {"reason": f"node {t} not at extremal bound"}
    elif -lower_bound > upper_bound:
        if p1 != lower_bound:
            return False, {"reason": f"does not attain dual lower bound {lower_bound}"}
        for w, (t, val) in zip(weights, node_pairs):
            expected = Fraction(0) if w > 0 else Fraction(1)
            if val != expected:
                return False, {"reason": f"node {t} not at extremal bound"}
    else:
        return False, {"reason": "tie between upper and lower bounds (not unique)"}

    details["P(1)"] = p1
    details["dual_lower"] = lower_bound
    details["dual_upper"] = upper_bound
    details["weights"] = weights

    if not (abs(p1) > target_n_poly):
        return False, {"reason": f"|P(1)|={p1} does not exceed target_n_poly={target_n_poly}"}
    if not (2 * abs(p1) > target_n_parity):
        return False, {"reason": f"2|P(1)|={2*abs(p1)} does not exceed target_n_parity={target_n_parity}"}

    return True, details


def verify_case2_polynomial(q_poly, target_n):
    """
    Exact verifier for Case 2 of Theorem 6B (no index-2 subgroup => nontrivial p_x in [0, 1/3]):
    Checks deg(Q) <= 5, 0 <= Q(t) <= 1 for ALL real t in [0, 1/3] via exact Sturm sequence,
    and |Q(1)| > target_n.
    """
    q_poly = poly_trim(q_poly)
    if len(q_poly) > 6:
        return False, {"reason": "degree exceeds 5"}
    a, b = Fraction(0), Fraction(1, 3)
    if not poly_nonneg_on_interval(q_poly, a, b):
        return False, {"reason": "Q(t) < 0 somewhere on [0, 1/3]"}
    one_minus_q = poly_sub([Fraction(1)], q_poly)
    if not poly_nonneg_on_interval(one_minus_q, a, b):
        return False, {"reason": "Q(t) > 1 somewhere on [0, 1/3]"}
    q1 = poly_eval(q_poly, Fraction(1))
    if not (abs(q1) > target_n):
        return False, {"reason": f"|Q(1)|={q1} does not exceed target_n={target_n}"}
    return True, {"Q(1)": q1, "Q(1/2)": poly_eval(q_poly, Fraction(1, 2))}


# =============================================================================
# 3. Auxiliary finite claims: B(b, r) table & concrete reversible systems
# =============================================================================

def verify_B_table():
    """Verify every row of the Section 2 table by optimizing b in 0..k."""
    paper_table = {
        2: (0, 2, 9, 8),
        3: (0, 3, 50, 49),
        4: (0, 4, 289, 288),
        5: (1, 4, 2401, 2400),
        6: (1, 5, 23763, 23762),
        7: (2, 5, 262088, 262087),
        8: (2, 6, 3650402, 3650401),
        9: (2, 7, 50843528, 50843527),
        10: (3, 7, 898611870, 898611869),
    }
    for k, expected in paper_table.items():
        best_val = -1
        best_pair = None
        for b in range(k + 1):
            r = k - b
            tr = chebyshev_eval_int(r, 2 * b + 3)
            assert (1 + tr) % 2 == 0
            val = math.factorial(b) * ((1 + tr) // 2)
            if val > best_val:
                best_val = val
                best_pair = (b, r)
        got = (best_pair[0], best_pair[1], best_val, best_val - 1)
        if got != expected:
            return False, f"Mismatch at k={k}: got {got}, paper {expected}"
    return True, "all 9 rows (k=2..10) match exactly"


class ReversibleSystem:
    """Finite state set {0..n-1} with partial bijections for named moves."""

    def __init__(self, n, moves):
        self.n = n
        self.moves = {}
        self.inv_moves = {}
        for name, mapping in moves.items():
            vals = list(mapping.values())
            assert len(vals) == len(set(vals)), f"Move {name} is not injective"
            assert all(0 <= k < n and 0 <= v < n for k, v in mapping.items())
            self.moves[name] = dict(mapping)
            self.inv_moves[name] = {v: k for k, v in mapping.items()}

    def apply_word(self, x, word):
        cur = x
        for name, sign in word:
            m = self.moves[name] if sign == 1 else self.inv_moves[name]
            if cur not in m:
                return None
            cur = m[cur]
        return cur

    def fixed_set(self, word_list):
        return {
            x for x in range(self.n)
            if all(self.apply_word(x, w) == x for w in word_list)
        }

    def count(self, word_list):
        return len(self.fixed_set(word_list))


def invert_word(word):
    return [(name, -sign) for name, sign in reversed(word)]


def verify_fano_pair(B_points_map):
    """
    Check Section 8's 7-state Fano plane Gassmann pair for a given point-move B.
    Returns (ok, info).
    """
    A_map = {i: (i + 1) % 7 for i in range(7)}
    B_lines_map = {0: 0, 1: 4, 2: 2, 3: 3, 4: 1, 5: 6, 6: 5}

    lines = {ell: {(ell + c) % 7 for c in (0, 1, 3)} for ell in range(7)}
    for ell in range(7):
        if {A_map[i] for i in lines[ell]} != lines[A_map[ell]]:
            return False, "A does not preserve incidence"
        if {B_points_map[i] for i in lines[ell]} != lines[B_lines_map[ell]]:
            return False, "B does not preserve incidence"

    X = ReversibleSystem(7, {"A": A_map, "B": B_points_map})
    Y = ReversibleSystem(7, {"A": A_map, "B": B_lines_map})

    id_perm = tuple(range(7))
    gens = [
        (tuple(A_map[i] for i in range(7)), tuple(A_map[i] for i in range(7))),
        (tuple(B_points_map[i] for i in range(7)), tuple(B_lines_map[i] for i in range(7))),
    ]
    seen = {(id_perm, id_perm)}
    q = deque([(id_perm, id_perm)])
    while q:
        px, py = q.popleft()
        for gx, gy in gens:
            nx = tuple(gx[px[i]] for i in range(7))
            ny = tuple(gy[py[i]] for i in range(7))
            if (nx, ny) not in seen:
                seen.add((nx, ny))
                q.append((nx, ny))

    for px, py in seen:
        fx = sum(1 for i in range(7) if px[i] == i)
        fy = sum(1 for i in range(7) if py[i] == i)
        if fx != fy:
            return False, "Singleton fixed counts disagree on some g in G"

    w1 = [("B", 1)]
    w2 = [("A", 1), ("A", 1), ("B", 1), ("A", -1)]
    fx1, fx2 = X.fixed_set([w1]), X.fixed_set([w2])
    fy1, fy2 = Y.fixed_set([w1]), Y.fixed_set([w2])
    cx12, cy12 = X.count([w1, w2]), Y.count([w1, w2])

    ok = (
        len(seen) == 168
        and fx1 == {3, 4, 6}
        and fx2 == {6}
        and fy1 == {0, 2, 3}
        and fy2 == {4}
        and cx12 == 1
        and cy12 == 0
    )
    return ok, {"|G|": len(seen), "C_X": cx12, "C_Y": cy12}


def verify_six_state_and_parity():
    """Verify Section 10's 6-state (Z/2)^2 pair, index-2 parity, and Lemma 5 moments."""
    X = ReversibleSystem(6, {
        "a": {0: 0, 1: 1, 2: 3, 3: 2, 4: 5, 5: 4},
        "b": {0: 1, 1: 0, 2: 2, 3: 3, 4: 5, 5: 4},
        "c": {0: 1, 1: 0, 2: 3, 3: 2, 4: 4, 5: 5},
    })
    Y = ReversibleSystem(6, {
        "a": {0: 1, 1: 0, 2: 3, 3: 2, 4: 4, 5: 5},
        "b": {0: 2, 1: 3, 2: 0, 3: 1, 4: 4, 5: 5},
        "c": {0: 3, 1: 2, 2: 1, 3: 0, 4: 4, 5: 5},
    })
    elems = [[], [("a", 1)], [("b", 1)], [("c", 1)]]
    if not all(X.count([w]) == Y.count([w]) for w in elems):
        return False
    xg = X.count(elems)
    yg = Y.count(elems)
    if xg != 0 or yg != 2 or (xg - yg) % 2 != 0:
        return False
    for gen in elems[1:]:
        xk, yk = X.count([gen]), Y.count([gen])
        if xk != yk or (xk % 2 != xg % 2) or (yk % 2 != yg % 2):
            return False
    pX = [Fraction(1, 2)] * 6
    pY = [Fraction(1, 4)] * 4 + [Fraction(1)] * 2
    for j in range(3):
        tuples = [[]]
        for _ in range(j):
            tuples = [t + [g] for t in tuples for g in elems]
        avg_x = Fraction(sum(X.count(t) for t in tuples), len(tuples))
        avg_y = Fraction(sum(Y.count(t) for t in tuples), len(tuples))
        if avg_x != sum(p ** j for p in pX) or avg_y != sum(p ** j for p in pY):
            return False
        if j <= 1 and avg_x != avg_y:
            return False
        if j == 2 and avg_x == avg_y:
            return False
    return True


def verify_partial_domain_and_ring():
    """
    Verify Lemma 3 (domain test s) and Corollary 12 (degree-<=3 ring construction
    with L + 4m edges) on a concrete partial bijection system with blocked moves.
    """
    X = ReversibleSystem(6, {
        "a": {0: 1, 1: 2, 2: 0, 3: 4, 4: 3},
        "b": {0: 0, 1: 3, 3: 1, 4: 4},
    })
    test_lists = [
        [[("a", 1), ("a", 1), ("a", 1)], [("b", 1)], [("a", 1), ("a", -1)]],
        [[("a", 1)], [("b", 1)]],
        [[("a", 1), ("a", 1)], [("b", 1), ("b", 1)]],
    ]
    for W in test_lists:
        m = len(W)
        L = sum(len(w) for w in W)

        next_v = 0
        u = []
        v = []
        for _ in range(m):
            u.append(next_v)
            v.append(next_v + 1)
            next_v += 2
        edges = []

        def add_path(src, dst, word):
            nonlocal next_v
            cur = src
            for idx, letter in enumerate(word):
                nxt = dst if idx == len(word) - 1 else next_v
                if idx < len(word) - 1:
                    next_v += 1
                edges.append((cur, nxt, letter))
                cur = nxt

        for i, w in enumerate(W):
            a_i = w[0]
            a_i_inv = (a_i[0], -a_i[1])
            add_path(u[i], v[i], w)
            add_path(u[i], v[i], [a_i, a_i_inv])
            add_path(v[i], u[(i + 1) % m], [a_i, a_i_inv])

        if len(edges) != L + 4 * m:
            return False

        deg = [0] * next_v
        adj = [[] for _ in range(next_v)]
        for src, dst, letter in edges:
            deg[src] += 1
            deg[dst] += 1
            adj[src].append((dst, letter))
            adj[dst].append((src, (letter[0], -letter[1])))

        junctions = set(u) | set(v)
        for vert in range(next_v):
            if vert in junctions and deg[vert] != 3:
                return False
            if vert not in junctions and deg[vert] != 2:
                return False

        valid_assignments = 0
        for root_state in range(X.n):
            assign = {u[0]: root_state}
            q = deque([u[0]])
            ok = True
            while q and ok:
                cur = q.popleft()
                st = assign[cur]
                for nb, letter in adj[cur]:
                    nxt_st = X.apply_word(st, [letter])
                    if nxt_st is None:
                        ok = False
                        break
                    if nb in assign:
                        if assign[nb] != nxt_st:
                            ok = False
                            break
                    else:
                        assign[nb] = nxt_st
                        q.append(nb)
            if ok and len(assign) == next_v:
                if all(X.apply_word(assign[s], [lt]) == assign[d] for s, d, lt in edges):
                    valid_assignments += 1

        if valid_assignments != X.count(W):
            return False

    # Check Lemma 3 domain test word s for W = [[a], [b]] on X
    gens = [("a", 1), ("a", -1), ("b", 1), ("b", -1)]
    failing = {}
    for x in range(X.n):
        visited = {x: []}
        q = deque([x])
        while q and x not in failing:
            st = q.popleft()
            path = visited[st]
            for g in gens:
                nxt = X.apply_word(st, [g])
                if nxt is None:
                    failing[x] = path + [g]
                    break
                if nxt not in visited:
                    visited[nxt] = path + [g]
                    q.append(nxt)
    D_X = set(range(X.n)) - set(failing.keys())
    s_word = []
    for v_word in failing.values():
        s_word.extend(v_word)
        s_word.extend(invert_word(v_word))
    for x in range(X.n):
        res = X.apply_word(x, s_word)
        if x in D_X and res != x:
            return False
        if x not in D_X and res is not None:
            return False

    # Also test a nonempty D_X = {0, 1, 2, 3, 4} for W = [[a]]
    s_a = [("a", 1), ("a", -1)]
    for x in range(X.n):
        res = X.apply_word(x, s_a)
        if (x in {0, 1, 2, 3, 4}) != (res == x):
            return False
    return True


# =============================================================================
# 4. Main driver + negative controls
# =============================================================================

def main():
    # --- Claim Part 1: Solve degree-5 polynomial optimization problem from scratch ---
    active_nodes, exact_max, exact_min, remez_iters = solve_degree5_remez(scan_max_d=500)
    node_ts = [t for t, _ in active_nodes]
    P_opt, _ = lagrange_poly_and_weights(active_nodes)

    deg5_ok, deg5_info = verify_degree5_certificate(
        P_opt, node_ts, target_n_poly=4298, target_n_parity=8597
    )

    # Compare independently discovered P_opt with the paper's printed formula (Section 5.2)
    paper_5940_P = [
        Fraction(0), Fraction(352381), Fraction(-6670864),
        Fraction(43793141), Fraction(-115314134), Fraction(103374600),
    ]
    paper_P = poly_scale(paper_5940_P, Fraction(1, 5940))
    paper_poly_match = (
        P_opt == paper_P
        and exact_max == Fraction(709309, 165)
        and exact_min == Fraction(-709144, 165)
        and deg5_info.get("P(1)") == Fraction(709309, 165)
        and int(deg5_info["P(1)"]) == 4298
        and int(2 * deg5_info["P(1)"]) == 8597
    )

    # Check paper's printed factorizations A(d) and B(d) in Section 5.2
    A_poly = [Fraction(4922600), Fraction(-3147054), Fraction(352381)]
    B_poly = [Fraction(516873), Fraction(-168241), Fraction(5940)]
    lhs_N0 = [Fraction(int(paper_5940_P[5 - k])) for k in range(6)]
    rhs_N0 = poly_mul(poly_mul([Fraction(-7), Fraction(1)], [Fraction(-3), Fraction(1)]), A_poly)
    lhs_N1 = poly_sub([Fraction(0)] * 5 + [Fraction(5940)], lhs_N0)
    rhs_N1 = poly_mul(
        poly_mul(
            poly_mul([Fraction(-25), Fraction(1)], [Fraction(-4), Fraction(1)]),
            [Fraction(-2), Fraction(1)],
        ),
        B_poly,
    )
    factorizations_match = (poly_trim(lhs_N0) == rhs_N0) and (poly_trim(lhs_N1) == rhs_N1)

    # --- Claim Part 2: Parity Case 2 Chebyshev bound & 84-state two-element orbit bound ---
    T5_6t_m1 = chebyshev_poly(5, [Fraction(-1), Fraction(6)])
    Q2 = poly_scale(poly_add([Fraction(1)], T5_6t_m1), Fraction(1, 2))
    case2_ok, case2_info = verify_case2_polynomial(Q2, target_n=8597)

    q2_at_1 = case2_info.get("Q(1)")
    q2_at_half = case2_info.get("Q(1/2)")
    gap_ratio = (q2_at_1 - 8597) / q2_at_half if (q2_at_1 and q2_at_half) else Fraction(0)
    gap84_ok = (
        case2_ok
        and q2_at_1 == Fraction(23763)
        and q2_at_half == Fraction(363, 2)
        and gap_ratio == Fraction(30332, 363)
        and gap_ratio > 83
        and math.ceil(gap_ratio) == 84
    )

    # --- Auxiliary finite claims ---
    table_ok, table_msg = verify_B_table()
    fano_ok, fano_info = verify_fano_pair({0: 1, 1: 0, 2: 5, 3: 3, 4: 4, 5: 2, 6: 6})
    six_ok = verify_six_state_and_parity()
    partial_ok = verify_partial_domain_and_ring()

    # --- Negative Controls (MUST ALL BE REJECTED by the exact same verifiers) ---
    # Control 1: Shifted thresholds (4298 -> 4299, 8597 -> 8598)
    ctrl1_ok, ctrl1_info = verify_degree5_certificate(
        P_opt, node_ts, target_n_poly=4299, target_n_parity=8598
    )
    # Control 2: Corrupted active node (replace 1/25 with 1/26)
    bad_nodes = [
        (Fraction(1, 2), Fraction(1)),
        (Fraction(1, 3), Fraction(0)),
        (Fraction(1, 4), Fraction(1)),
        (Fraction(1, 7), Fraction(0)),
        (Fraction(1, 26), Fraction(1)),
        (Fraction(0), Fraction(0)),
    ]
    P_bad_node, _ = lagrange_poly_and_weights(bad_nodes)
    ctrl2_ok, ctrl2_info = verify_degree5_certificate(
        P_bad_node, [t for t, _ in bad_nodes], target_n_poly=4298, target_n_parity=8597
    )
    # Control 3: Corrupted polynomial coefficient (+1/5940 on t^5)
    P_bad_coeff = poly_add(P_opt, [Fraction(0)] * 5 + [Fraction(1, 5940)])
    ctrl3_ok, ctrl3_info = verify_degree5_certificate(
        P_bad_coeff, node_ts, target_n_poly=4298, target_n_parity=8597
    )
    # Control 4: Corrupted Case-2 interval polynomial Q2(t) + t/1000
    Q2_bad = poly_add(Q2, [Fraction(0), Fraction(1, 1000)])
    ctrl4_ok, ctrl4_info = verify_case2_polynomial(Q2_bad, target_n=8597)
    # Control 5: Corrupted Fano move B = (0 1)(2 4) instead of (0 1)(2 5)
    ctrl5_ok, ctrl5_info = verify_fano_pair({0: 1, 1: 0, 2: 4, 3: 3, 4: 2, 5: 5, 6: 6})

    all_controls_rejected = not any([ctrl1_ok, ctrl2_ok, ctrl3_ok, ctrl4_ok, ctrl5_ok])
    all_claims_hold = all([
        deg5_ok,
        paper_poly_match,
        factorizations_match,
        case2_ok,
        gap84_ok,
        table_ok,
        fano_ok,
        six_ok,
        partial_ok,
    ])

    print(
        f"Exact Remez discovered active nodes in {remez_iters} iters: {[str(t) for t in node_ts]} "
        f"(max={exact_max}, min={exact_min})"
    )
    print(
        f"Exact P(1) = {deg5_info.get('P(1)')} = {float(deg5_info.get('P(1)', 0)):.6f}; "
        f"2*P(1) = {2*deg5_info.get('P(1)', 0)} = {float(2*deg5_info.get('P(1)', 0)):.6f}"
    )
    print(
        f"Degree-5 exact opt & uniqueness: {deg5_ok} | matches paper P(t): {paper_poly_match} "
        f"| factorizations A,B: {factorizations_match}"
    )
    print(
        f"Cauchy bounds verified for all integers d>=2: "
        f"N0 up to {deg5_info.get('cauchy_bounds', (None, None))[0]}, "
        f"N1 up to {deg5_info.get('cauchy_bounds', (None, None))[1]}"
    )
    print(
        f"Case 2 Q2(t) on [0,1/3]: {case2_ok} | Q2(1)={q2_at_1} | Q2(1/2)={q2_at_half} | "
        f"excess 2-orbit states >= ceil({gap_ratio})={math.ceil(gap_ratio)} (ok={gap84_ok})"
    )
    print(f"B(b,r) table (k=2..10): {table_ok} ({table_msg})")
    print(
        f"Fano 7-state pair: {fano_ok} ({fano_info}) | 6-state parity & moments: {six_ok} | "
        f"partial domain & ring: {partial_ok}"
    )
    print(
        f"Negative controls rejected: ctrl1(shift)={not ctrl1_ok} ({ctrl1_info.get('reason')}), "
        f"ctrl2(node 1/26)={not ctrl2_ok} ({ctrl2_info.get('reason')}), "
        f"ctrl3(coeff)={not ctrl3_ok} ({ctrl3_info.get('reason')}), "
        f"ctrl4(Q2+t/1000)={not ctrl4_ok} ({ctrl4_info.get('reason')}), "
        f"ctrl5(bad Fano)={not ctrl5_ok} ({ctrl5_info})"
    )

    output = {
        "result": "HOLDS" if all_claims_hold else "FAILS",
        "checked": (
            "Independent exact rational Remez/dual-simplex solution of the degree-5 optimization "
            "problem over all integers d>=2 (feasibility via Cauchy root bounds, global optimality "
            "& uniqueness over R_{<=5}[t] via Lagrange dual); exact Case 1 parity threshold "
            "(2*P(1) > 8597); exact Sturm proof of Case 2 polynomial Q2 in [0,1] on [0,1/3] with "
            "Q2(1)=23763 and 84-state 2-orbit bound; B(b,r) table k=2..10; 7-state Fano & 6-state "
            "(Z/2)^2 Gassmann pairs; Lemma 3, Lemma 5, and Corollary 12 degree-<=3 ring construction"
        ),
        "not_checked": (
            "General abstract algebraic reductions (Lemmas 2-8, subgroup descent, and Burnside "
            "index-2 parity across all arbitrary pairs of partial-bijection systems up to 8,597 states)"
        ),
        "control": "REJECTED" if all_controls_rejected else "ACCEPTED",
        "numbers": (
            f"P(1)={deg5_info.get('P(1)')} (floor={int(deg5_info.get('P(1)', 0))}), "
            f"2*P(1)={2*deg5_info.get('P(1)', 0)} (floor={int(2*deg5_info.get('P(1)', 0))}), "
            f"nodes={[str(t) for t in node_ts]}, remez_iters={remez_iters}, "
            f"Q2(1)={q2_at_1}, Q2(1/2)={q2_at_half}, "
            f"min_2orbit_excess=ceil({gap_ratio})={math.ceil(gap_ratio)}, "
            f"fano_group_order={fano_info.get('|G|') if isinstance(fano_info, dict) else None}"
        ),
    }
    print(json.dumps(output))


if __name__ == "__main__":
    main()
