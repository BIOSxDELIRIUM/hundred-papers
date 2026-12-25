#!/usr/bin/env python3
"""Independent verification of the finite claims in:
'Calibrated Verifier Refinement Paradox, Sharp Two-Action Constants,
Cascade Amplification, and Commitment Resolution in Prover-Verifier Games'.

Verifies from first principles (Definitions 1 and 2, and Section 4):
1. Theorem 6 (Minimal Helpful paradox, c5): unique equilibria, all 5 metrics, Acc 5/6 -> 37/48.
2. Theorem 7 (Minimal Sneaky paradox, c6): unique equilibria, all 5 metrics, Acc 29/40 -> 7/10.
3. Theorem 12 (Three-action cascade, c11): unique equilibria, Acc 77/100 -> 133/200, drop 21/200 > (sqrt(2)-1)/4.
4. Theorem 13 (Four-action cascade, c12): unique equilibria, all 5 metrics, Acc 311/400 -> 663/1000, drop 229/2000 > (sqrt(2)-1)/4.
5. Theorem 16 (Arbitrary Nash non-monotonicity, c15): coarse unique Nash payoff 7/10, refined Nash payoff 3/5.
6. Theorems 9 & 11 (Sharpness constructions for (sqrt(2)-1)/4 and phi^-5): symbolic identities,
   exact rational decimal enclosures, and explicit finite rational witnesses verified by the same checker.
7. Negative controls: four deliberately corrupted/shifted instances run through the exact same checkers.
"""

from fractions import Fraction as F
import json
import math
import sympy as sp
from mpmath import iv

iv.dps = 50


def is_valid_law(p):
    return len(p) >= 1 and all(x >= 0 for x in p) and sum(p, F(0)) == F(1)


def pushforward(p, pi, m_coarse):
    out = [F(0)] * m_coarse
    for j, pj in enumerate(p):
        out[pi[j]] += pj
    return tuple(out)


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), F(0))


def calibrated_report(p, q):
    rep = []
    for pj, qj in zip(p, q):
        s = pj + qj
        if s == 0:
            return None  # common null
        rep.append(pj / s)
    return tuple(rep)


def exact_metrics(p, q):
    acc = sum((max(pj, qj) for pj, qj in zip(p, q)), F(0)) / 2
    brier = sum((pj * qj / (pj + qj) for pj, qj in zip(p, q) if pj + qj > 0), F(0)) / 2
    help_m = sum((pj * pj / (pj + qj) for pj, qj in zip(p, q) if pj + qj > 0), F(0))
    sneak_m = sum((qj * pj / (pj + qj) for pj, qj in zip(p, q) if pj + qj > 0), F(0))
    # Lemma 1 identities check
    identities_ok = (brier == sneak_m / 2) and (help_m + sneak_m == F(1))
    return {
        "acc": acc,
        "brier": brier,
        "help": help_m,
        "sneak": sneak_m,
        "identities_ok": identities_ok,
    }


def log_loss_strictly_increases(p_c, q_c, p_f, q_f):
    """Exact integer likelihood-product comparison certifying Log(p_f, q_f) > Log(p_c, q_c).
    Log(p, q) = -(1 / (2*L)) * ln( prod_j (a_j^a_j * b_j^b_j) / (a_j + b_j)^(a_j + b_j) )
    where a_j = L*p_j, b_j = L*q_j are nonnegative integers.
    """
    denoms = [x.denominator for vec in (p_c, q_c, p_f, q_f) for x in vec]
    L = math.lcm(*denoms)

    def lik_nd(p, q):
        num = 1
        den = 1
        for pj, qj in zip(p, q):
            a = int(pj * L)
            b = int(qj * L)
            if a + b > 0:
                if a > 0:
                    num *= pow(a, a)
                if b > 0:
                    num *= pow(b, b)
                den *= pow(a + b, a + b)
        return num, den

    nc, dc = lik_nd(p_c, q_c)
    nf, df = lik_nd(p_f, q_f)
    # Log_f > Log_c  <==>  Lambda_f < Lambda_c  <==>  nf * dc < nc * df
    return nf * dc < nc * df


def log_loss_interval(p, q):
    """50-digit rigorous interval enclosure of Log(p, q) in nats."""
    total = iv.mpf(0)
    for pj, qj in zip(p, q):
        sj = pj + qj
        if sj == 0:
            continue
        if pj > 0:
            p_iv = iv.mpf(pj.numerator) / iv.mpf(pj.denominator)
            w = pj / sj
            w_iv = iv.mpf(w.numerator) / iv.mpf(w.denominator)
            total -= p_iv * iv.log(w_iv)
        if qj > 0:
            q_iv = iv.mpf(qj.numerator) / iv.mpf(qj.denominator)
            w = qj / sj
            w_iv = iv.mpf(w.numerator) / iv.mpf(w.denominator)
            total -= q_iv * iv.log(w_iv)
    return total / 2


def iv_lt_frac(x_iv, bound):
    b_iv = iv.mpf(bound.numerator) / iv.mpf(bound.denominator)
    return bool(x_iv.b < b_iv.a)


def iv_gt_frac(x_iv, bound):
    b_iv = iv.mpf(bound.numerator) / iv.mpf(bound.denominator)
    return bool(x_iv.a > b_iv.b)


def frac_to_sp(x):
    return sp.Rational(x.numerator, x.denominator)


def check_two_action_unique_eq(A0, A1, B, mover, expected_idx):
    """Proves from Definition 1 that expected_idx (0 or 1) is the UNIQUE calibrated
    equilibrium over all mixtures z in [0, 1] of (A0, A1) against fixed law B.
    Uses exact Sturm real-root counting (sympy.Poly.count_roots) on g(z) = (A1 - A0) . v(z).
    """
    if not (is_valid_law(A0) and is_valid_law(A1) and is_valid_law(B)):
        return False, None, None, "invalid probability distribution"
    if not (len(A0) == len(A1) == len(B)):
        return False, None, None, "dimension mismatch"

    z = sp.Symbol("z", real=True)
    A0_r = [frac_to_sp(x) for x in A0]
    A1_r = [frac_to_sp(x) for x in A1]
    B_r = [frac_to_sp(x) for x in B]

    if mover == "helpful":
        p_z = [(1 - z) * a0 + z * a1 for a0, a1 in zip(A0_r, A1_r)]
        q_z = B_r
    elif mover == "sneaky":
        p_z = B_r
        q_z = [(1 - z) * a0 + z * a1 for a0, a1 in zip(A0_r, A1_r)]
    else:
        return False, None, None, "invalid mover"

    # Verify strictly positive denominators on all of [0, 1] (linear in z => check endpoints)
    for pj, qj in zip(p_z, q_z):
        s0 = sp.cancel((pj + qj).subs(z, 0))
        s1 = sp.cancel((pj + qj).subs(z, 1))
        if not (s0 > 0 and s1 > 0):
            return False, None, None, "common null exists on [0, 1]"

    g_expr = sp.Integer(0)
    for a0, a1, pj, qj in zip(A0_r, A1_r, p_z, q_z):
        if a1 != a0:
            g_expr += (a1 - a0) * pj / (pj + qj)

    g_can = sp.cancel(g_expr)
    num, den = sp.fraction(g_can)
    num_poly = sp.Poly(sp.expand(num), z)
    den_poly = sp.Poly(sp.expand(den), z)

    if den_poly.is_zero:
        return False, None, None, "zero denominator"
    if den_poly.degree() > 0:
        if den_poly.count_roots(0, 1) > 0:
            return False, None, None, "denominator vanishes on [0, 1]"
    elif den_poly.eval(0) == 0:
        return False, None, None, "constant zero denominator"

    if num_poly.is_zero:
        return False, None, None, "gain g(z) is identically zero"
    if num_poly.degree() > 0 and num_poly.count_roots(0, 1) > 0:
        return False, None, None, "gain g(z) changes sign or vanishes on [0, 1]"

    g0_s = sp.cancel(g_can.subs(z, 0))
    g1_s = sp.cancel(g_can.subs(z, 1))
    g0 = F(int(g0_s.p), int(g0_s.q))
    g1 = F(int(g1_s.p), int(g1_s.q))

    if expected_idx == 0:
        if not (g0 < 0 and g1 < 0):
            return False, g0, g1, f"expected g(z) < 0 on [0,1], got g(0)={g0}, g(1)={g1}"
    elif expected_idx == 1:
        if not (g0 > 0 and g1 > 0):
            return False, g0, g1, f"expected g(z) > 0 on [0,1], got g(0)={g0}, g(1)={g1}"
    else:
        return False, g0, g1, "invalid expected_idx"

    return True, g0, g1, "ok"


def check_two_action_paradox(
    name, mover, A0, A1, B, pi, m_coarse, expected
):
    """Checks a two-action paradox (Theorem 6 or Theorem 7) completely."""
    A0_c = pushforward(A0, pi, m_coarse)
    A1_c = pushforward(A1, pi, m_coarse)
    B_c = pushforward(B, pi, m_coarse)

    ok_c, gc0, gc1, msg_c = check_two_action_unique_eq(A0_c, A1_c, B_c, mover, 0)
    ok_f, gf0, gf1, msg_f = check_two_action_unique_eq(A0, A1, B, mover, 1)
    if not (ok_c and ok_f):
        return False, {"name": name, "reason": f"eq_fail: coarse=({msg_c}), refined=({msg_f})"}

    if mover == "helpful":
        p_c, q_c = A0_c, B_c
        p_f, q_f = A1, B
    else:
        p_c, q_c = B_c, A0_c
        p_f, q_f = B, A1

    mc = exact_metrics(p_c, q_c)
    mf = exact_metrics(p_f, q_f)
    if not (mc["identities_ok"] and mf["identities_ok"]):
        return False, {"name": name, "reason": "metric identity failed"}

    # Check all five metrics strictly worsen
    five_worsen = (
        mf["acc"] < mc["acc"]
        and mf["brier"] > mc["brier"]
        and mf["help"] < mc["help"]
        and mf["sneak"] > mc["sneak"]
        and log_loss_strictly_increases(p_c, q_c, p_f, q_f)
    )
    if not five_worsen:
        return False, {"name": name, "reason": "not all five metrics strictly worsened"}

    # Check exact match with every claimed value in the paper
    log_c_iv = log_loss_interval(p_c, q_c)
    log_f_iv = log_loss_interval(p_f, q_f)
    checks = [
        ("acc_c", mc["acc"] == expected["acc_c"]),
        ("acc_f", mf["acc"] == expected["acc_f"]),
        ("brier_c", mc["brier"] == expected["brier_c"]),
        ("brier_f", mf["brier"] == expected["brier_f"]),
        ("help_c", mc["help"] == expected["help_c"]),
        ("help_f", mf["help"] == expected["help_f"]),
        ("sneak_c", mc["sneak"] == expected["sneak_c"]),
        ("sneak_f", mf["sneak"] == expected["sneak_f"]),
        ("log_c_ub", iv_lt_frac(log_c_iv, expected["log_c_ub"])),
        ("log_f_lb", iv_gt_frac(log_f_iv, expected["log_f_lb"])),
    ]
    if "gain_c_at" in expected:
        val = gc0 if expected["gain_c_at"] == 0 else gc1
        checks.append(("gain_c", val == expected["gain_c"]))
    if "gain_f_at" in expected:
        val = gf0 if expected["gain_f_at"] == 0 else gf1
        checks.append(("gain_f", val == expected["gain_f"]))
    if "rep_c" in expected:
        checks.append(("rep_c", calibrated_report(p_c, q_c) == expected["rep_c"]))
    if "rep_f" in expected:
        checks.append(("rep_f", calibrated_report(p_f, q_f) == expected["rep_f"]))

    failed = [k for k, v in checks if not v]
    if failed:
        return False, {"name": name, "reason": f"mismatch on {failed}"}

    return True, {
        "name": name,
        "acc_c": str(mc["acc"]),
        "acc_f": str(mf["acc"]),
        "drop": str(mc["acc"] - mf["acc"]),
        "brier": f"{mc['brier']}->{mf['brier']}",
        "help": f"{mc['help']}->{mf['help']}",
        "sneak": f"{mc['sneak']}->{mf['sneak']}",
        "log_exact_increases": True,
    }


def check_cascade(name, rows, q, pi, expected):
    """Checks a multi-action ternary-to-binary Helpful cascade (Theorems 12 and 13)
    directly from Definitions 1 and 2.
    """
    n = len(rows) - 1
    if n < 2 or not is_valid_law(q) or any(not is_valid_law(r) for r in rows):
        return False, {"name": name, "reason": "invalid laws"}
    if len(q) != 3 or any(len(r) != 3 for r in rows):
        return False, {"name": name, "reason": "expected ternary laws"}

    # 1. Coarse uniqueness (binary coarse signal, pi merges 1 and 2)
    rows_c = [pushforward(r, pi, 2) for r in rows]
    q_c = pushforward(q, pi, 2)
    if not (q_c[0] > 0 and q_c[1] > 0):
        return False, {"name": name, "reason": "coarse q not full support"}
    if not all(rc[0] < q_c[0] for rc in rows_c):
        return False, {"name": name, "reason": "coarse first coord not < q_c[0]"}
    if not all(rows_c[0][0] < rows_c[k][0] for k in range(1, n + 1)):
        return False, {"name": name, "reason": "row 0 not strictly smallest coarse first coord"}
    # Explicit best-response check at row 0
    v_c0 = calibrated_report(rows_c[0], q_c)
    if v_c0 is None or not all(dot(rows_c[0], v_c0) > dot(rows_c[k], v_c0) for k in range(1, n + 1)):
        return False, {"name": name, "reason": "row 0 fails coarse best-response check"}

    # 2. Refined uniqueness via coordinate monotonicity + positive step margins
    # Verify no common nulls for ANY Helpful mixture h in Delta_n
    for j in range(3):
        if not (q[j] > 0 or min(r[j] for r in rows) > 0):
            return False, {"name": name, "reason": f"possible common null at message {j}"}

    # Verify coordinate monotonicity (+, -, +)
    for k in range(n):
        if not (rows[k + 1][0] > rows[k][0] and rows[k + 1][1] < rows[k][1] and rows[k + 1][2] > rows[k][2]):
            return False, {"name": name, "reason": f"coordinate monotonicity fails at step {k}"}

    # Verify positive cascade margins d_k . v(R_k) > 0
    # Because x -> x/(x+q_j) is nondecreasing and d_k has sign (+,-,+) while any mixture
    # supported on {i, ..., n} has p_0 >= R_{i,0}, p_1 <= R_{i,1}, p_2 >= R_{i,2},
    # we have d_i . v(p) >= d_i . v(R_i) > 0, ruling out every mixture with support < n.
    margins = []
    for k in range(n):
        vk = calibrated_report(rows[k], q)
        dk = tuple(rows[k + 1][j] - rows[k][j] for j in range(3))
        mk = dot(dk, vk)
        if not (mk > 0):
            return False, {"name": name, "reason": f"nonpositive cascade margin at step {k}: {mk}"}
        margins.append(mk)

    # Verify existence at R_n: every R_k (k < n) strictly loses to R_n against v(R_n)
    vn = calibrated_report(rows[n], q)
    if not all(dot(rows[k], vn) < dot(rows[n], vn) for k in range(n)):
        return False, {"name": name, "reason": "R_n fails refined best-response check"}

    # Verify direct-switch gain (R_n - R_0) . v(R_0) < 0
    v0 = calibrated_report(rows[0], q)
    direct_gain = dot(tuple(rows[n][j] - rows[0][j] for j in range(3)), v0)
    if not (direct_gain < 0):
        return False, {"name": name, "reason": f"direct gain not negative: {direct_gain}"}

    # Metrics
    mc = exact_metrics(rows_c[0], q_c)
    mf = exact_metrics(rows[n], q)
    drop = mc["acc"] - mf["acc"]

    # Exact algebraic test that drop > (sqrt(2) - 1)/4  <==>  (4*drop + 1)^2 > 2
    beats_universal = (drop > 0) and ((4 * drop + 1) ** 2 > 2)
    if not beats_universal:
        return False, {"name": name, "reason": f"drop {drop} does not exceed (sqrt(2)-1)/4"}

    checks = [
        ("acc_c", mc["acc"] == expected["acc_c"]),
        ("acc_f", mf["acc"] == expected["acc_f"]),
        ("drop", drop == expected["drop"]),
        ("margins", margins == expected["margins"]),
        ("direct_gain", direct_gain == expected["direct_gain"]),
        ("identities", mc["identities_ok"] and mf["identities_ok"]),
    ]

    if expected.get("check_five_metrics", False):
        log_c_iv = log_loss_interval(rows_c[0], q_c)
        log_f_iv = log_loss_interval(rows[n], q)
        checks.extend([
            ("brier_c", mc["brier"] == expected["brier_c"]),
            ("brier_f", mf["brier"] == expected["brier_f"]),
            ("help_c", mc["help"] == expected["help_c"]),
            ("help_f", mf["help"] == expected["help_f"]),
            ("sneak_c", mc["sneak"] == expected["sneak_c"]),
            ("sneak_f", mf["sneak"] == expected["sneak_f"]),
            ("five_worsen", (
                mf["acc"] < mc["acc"]
                and mf["brier"] > mc["brier"]
                and mf["help"] < mc["help"]
                and mf["sneak"] > mc["sneak"]
                and log_loss_strictly_increases(rows_c[0], q_c, rows[n], q)
            )),
            ("log_c_ub", iv_lt_frac(log_c_iv, expected["log_c_ub"])),
            ("log_f_lb", iv_gt_frac(log_f_iv, expected["log_f_lb"])),
        ])

    failed = [k for k, v in checks if not v]
    if failed:
        return False, {"name": name, "reason": f"mismatch on {failed}"}

    return True, {
        "name": name,
        "acc_c": str(mc["acc"]),
        "acc_f": str(mf["acc"]),
        "drop": str(drop),
        "beats_universal_bound": True,
    }


def check_threshold_nonmonotone(P0, P1, q, pi, expected):
    """Checks Theorem 16 (randomized-rule game at alpha = 1/2)."""
    if not (is_valid_law(P0) and is_valid_law(P1) and is_valid_law(q)):
        return False, {"reason": "invalid laws"}
    alpha = F(1, 2)

    P0_c = pushforward(P0, pi, 2)
    P1_c = pushforward(P1, pi, 2)
    q_c = pushforward(q, pi, 2)

    # Coarse: every Helpful mixture p_c has p_c[0] < q_c[0] and p_c[1] > q_c[1]
    if not (max(P0_c[0], P1_c[0]) < q_c[0] and min(P0_c[1], P1_c[1]) > q_c[1]):
        return False, {"reason": "coarse verifier best response is not uniquely (0, 1) for all mixtures"}
    v_c = (F(0), F(1))
    marg_c = dot(P0_c, v_c) - dot(P1_c, v_c)
    if not (marg_c > 0):
        return False, {"reason": f"P0 does not strictly beat P1 against (0,1): margin={marg_c}"}
    pay_c = alpha * dot(P0_c, v_c) + (1 - alpha) * (1 - dot(q_c, v_c))
    acc_c = exact_metrics(P0_c, q_c)["acc"]

    # Refined bad Nash: v_bad = (0, 0, 1), Helpful plays P1
    diff_bad = tuple(P1[j] - q[j] for j in range(3))
    if not (diff_bad[0] < 0 and diff_bad[1] < 0 and diff_bad[2] > 0):
        return False, {"reason": f"v=(0,0,1) not unique verifier BR to P1: diff={diff_bad}"}
    v_bad = (F(0), F(0), F(1))
    marg_bad = dot(P1, v_bad) - dot(P0, v_bad)
    if not (marg_bad > 0):
        return False, {"reason": f"P1 does not beat P0 against (0,0,1): margin={marg_bad}"}
    pay_bad = alpha * dot(P1, v_bad) + (1 - alpha) * (1 - dot(q, v_bad))
    acc_bad = exact_metrics(P1, q)["acc"]

    # Refined good Nash: v_good = (0, 1, 1), Helpful plays P0
    diff_good = tuple(P0[j] - q[j] for j in range(3))
    if not (diff_good[0] < 0 and diff_good[1] > 0 and diff_good[2] > 0):
        return False, {"reason": f"v=(0,1,1) not unique verifier BR to P0: diff={diff_good}"}
    v_good = (F(0), F(1), F(1))
    marg_good = dot(P0, v_good) - dot(P1, v_good)
    pay_good = alpha * dot(P0, v_good) + (1 - alpha) * (1 - dot(q, v_good))

    checks = [
        ("pay_c", pay_c == expected["pay_c"] == acc_c),
        ("pay_bad", pay_bad == expected["pay_bad"] == acc_bad),
        ("pay_good", pay_good == expected["pay_c"]),
        ("marg_c", marg_c == expected["marg_c"]),
        ("marg_bad", marg_bad == expected["marg_bad"]),
        ("marg_good", marg_good == expected["marg_good"]),
        ("degrades", pay_bad < pay_c),
    ]
    failed = [k for k, v in checks if not v]
    if failed:
        return False, {"reason": f"mismatch on {failed}"}
    return True, {
        "pay_c": str(pay_c),
        "pay_bad": str(pay_bad),
        "pay_good": str(pay_good),
    }


def check_sharpness_and_constants():
    """Symbolic verification of Theorems 9 & 11 plus exact rational enclosures and
    explicit finite rational sharpness witnesses verified by check_two_action_unique_eq.
    """
    e = sp.Symbol("e", positive=True)

    # --- Theorem 9: universal bound (sqrt(2)-1)/4 ---
    k = sp.sqrt(2) - 1
    b = sp.sqrt(2) / 4
    u = 1 - 2 * b
    P0 = [sp.Integer(0), k * b, 1 - k * b - e, e]
    P1 = [sp.Integer(0), b - 3 * e, b, u + 3 * e]
    q = [u, b, b, sp.Integer(0)]

    assert sp.simplify(sum(P0) - 1) == 0
    assert sp.simplify(sum(P1) - 1) == 0
    assert sp.simplify(sum(q) - 1) == 0

    # Refined gain at z = 0
    v_ref0 = [
        sp.Integer(0),
        k / (1 + k),
        (1 - k * b - e) / (1 - k * b - e + b),
        sp.Integer(1),
    ]
    G9 = sum((p1 - p0) * vj for p0, p1, vj in zip(P0, P1, v_ref0))
    G9_0 = sp.simplify(G9.subs(e, 0))
    G9_d0 = sp.simplify(sp.diff(G9, e).subs(e, 0))
    assert G9_0 == 0
    assert sp.simplify(G9_d0 - (7 * sp.sqrt(2) - 6) / 2) == 0
    assert sp.N(G9_d0, 30) > 0

    # Exact accuracy drop formula
    acc9_c = (u + b + (1 - k * b)) / 2
    acc9_f = (u + b + b + (u + 3 * e)) / 2
    assert sp.simplify(acc9_c - acc9_f - ((sp.sqrt(2) - 1) / 4 - sp.Rational(3, 2) * e)) == 0

    # Exact rational enclosure for (sqrt(2)-1)/4
    k4_lo = F(10355339, 10**8)
    k4_hi = F(10355340, 10**8)
    assert (4 * k4_lo + 1) ** 2 < 2 < (4 * k4_hi + 1) ** 2

    # Explicit finite rational witness near the limit (19601/13860 approximates sqrt(2) to 2e-9)
    r2 = F(19601, 13860)
    k_r, b_r = r2 - 1, r2 / 4
    u_r = 1 - 2 * b_r
    e_r = F(1, 10000)
    P0_9 = (F(0), k_r * b_r, 1 - k_r * b_r - e_r, e_r)
    P1_9 = (F(0), b_r - 3 * e_r, b_r, u_r + 3 * e_r)
    q_9 = (u_r, b_r, b_r, F(0))
    pi_9 = (0, 1, 2, 2)
    ok9c, _, _, _ = check_two_action_unique_eq(
        pushforward(P0_9, pi_9, 3), pushforward(P1_9, pi_9, 3), pushforward(q_9, pi_9, 3), "helpful", 0
    )
    ok9f, _, _, _ = check_two_action_unique_eq(P0_9, P1_9, q_9, "helpful", 1)
    assert ok9c and ok9f
    drop9_witness = exact_metrics(pushforward(P0_9, pi_9, 3), pushforward(q_9, pi_9, 3))["acc"] - exact_metrics(P1_9, q_9)["acc"]
    assert drop9_witness > k4_lo - F(2, 10000)

    # --- Theorem 11: golden-ratio bound phi^-5 = (5*sqrt(5)-11)/2 ---
    b11 = (sp.sqrt(5) - 1) / 2
    c11 = 1 - b11
    t11 = 2 * sp.sqrt(5) - 4
    u0_11 = 7 - 3 * sp.sqrt(5)
    P0_s = [b11 - t11, c11 + t11 - e, e]
    P1_s = [b11 - u0_11 - 3 * e, c11, u0_11 + 3 * e]
    q_s = [b11, c11, sp.Integer(0)]

    assert sp.simplify(sum(P0_s) - 1) == 0
    assert sp.simplify(sum(P1_s) - 1) == 0
    assert sp.simplify(sum(q_s) - 1) == 0

    v11_0 = [
        (b11 - t11) / (2 * b11 - t11),
        (c11 + t11 - e) / (2 * c11 + t11 - e),
        sp.Integer(1),
    ]
    G11 = sum((p1 - p0) * vj for p0, p1, vj in zip(P0_s, P1_s, v11_0))
    G11_0 = sp.simplify(G11.subs(e, 0))
    G11_d0 = sp.simplify(sp.diff(G11, e).subs(e, 0))
    assert G11_0 == 0
    assert sp.simplify(G11_d0 - sp.sqrt(5)) == 0

    acc11_c = (1 + t11) / 2
    acc11_f = (1 + u0_11 + 3 * e) / 2
    assert sp.simplify(acc11_c - acc11_f - ((5 * sp.sqrt(5) - 11) / 2 - sp.Rational(3, 2) * e)) == 0
    assert sp.simplify(((sp.sqrt(5) - 1) / 2) ** 5 - (5 * sp.sqrt(5) - 11) / 2) == 0

    # Exact rational enclosures for phi^-5, t*, u0
    phi5_lo = F(9016994, 10**8)
    phi5_hi = F(9016995, 10**8)
    assert (2 * phi5_lo + 11) ** 2 < 125 < (2 * phi5_hi + 11) ** 2
    assert (F(4721, 10000) + 4) ** 2 < 20
    assert (7 - F(2917, 10000)) ** 2 > 45

    # Explicit finite rational witness near the limit (12238/5473 approximates sqrt(5) to 8e-9)
    r5 = F(12238, 5473)
    b_g = (r5 - 1) / 2
    c_g = 1 - b_g
    t_g = 2 * r5 - 4
    u0_g = 7 - 3 * r5
    P0_11 = (b_g - t_g, c_g + t_g - e_r, e_r)
    P1_11 = (b_g - u0_g - 3 * e_r, c_g, u0_g + 3 * e_r)
    q_11 = (b_g, c_g, F(0))
    pi_11 = (0, 1, 1)
    ok11c, _, _, _ = check_two_action_unique_eq(
        pushforward(P0_11, pi_11, 2), pushforward(P1_11, pi_11, 2), pushforward(q_11, pi_11, 2), "helpful", 0
    )
    ok11f, _, _, _ = check_two_action_unique_eq(P0_11, P1_11, q_11, "helpful", 1)
    assert ok11c and ok11f
    drop11_witness = exact_metrics(pushforward(P0_11, pi_11, 2), pushforward(q_11, pi_11, 2))["acc"] - exact_metrics(P1_11, q_11)["acc"]
    assert drop11_witness > phi5_lo - F(2, 10000)

    return True, {
        "k4_witness_drop": f"{float(drop9_witness):.6f}",
        "phi5_witness_drop": f"{float(drop11_witness):.6f}",
    }


def main():
    # --- 1. Theorem 6 (Minimal Helpful paradox, c5) ---
    c5_P0 = (F(0), F(49, 50), F(1, 50))
    c5_P1 = (F(1, 8), F(1, 3), F(13, 24))
    c5_q = (F(2, 3), F(1, 3), F(0))
    c5_pi = (0, 1, 1)
    c5_expected = {
        "acc_c": F(5, 6),
        "acc_f": F(37, 48),
        "brier_c": F(1, 8),
        "brier_f": F(31, 228),
        "help_c": F(3, 4),
        "help_f": F(83, 114),
        "sneak_c": F(1, 4),
        "sneak_f": F(31, 114),
        "gain_c_at": 1,
        "gain_c": F(-39, 551),
        "gain_f_at": 0,
        "gain_f": F(185, 4728),
        "rep_c": (F(0), F(3, 4)),
        "rep_f": (F(3, 19), F(1, 2), F(1)),
        "log_c_ub": F(374891, 10**6),
        "log_f_lb": F(403696, 10**6),
    }
    ok_c5, info_c5 = check_two_action_paradox("Thm6_c5", "helpful", c5_P0, c5_P1, c5_q, c5_pi, 2, c5_expected)

    # --- 2. Theorem 7 (Minimal Sneaky paradox, c6) ---
    c6_p = (F(1, 2), F(1, 20), F(2, 5), F(1, 20))
    c6_Q0 = (F(1, 20), F(3, 10), F(7, 20), F(3, 10))
    c6_Q1 = (F(1, 10), F(2, 5), F(2, 5), F(1, 10))
    c6_pi = (0, 1, 2, 2)
    c6_expected = {
        "acc_c": F(29, 40),
        "acc_f": F(7, 10),
        "brier_c": F(1091, 6160),
        "brier_f": F(13, 72),
        "help_c": F(1989, 3080),
        "help_f": F(23, 36),
        "sneak_c": F(1091, 3080),
        "sneak_f": F(13, 36),
        "gain_c_at": 0,
        "gain_c": F(-1, 616),
        "gain_f_at": 1,
        "gain_f": F(1, 90),
        "log_c_ub": F(527635, 10**6),
        "log_f_lb": F(538653, 10**6),
    }
    ok_c6, info_c6 = check_two_action_paradox("Thm7_c6", "sneaky", c6_Q0, c6_Q1, c6_p, c6_pi, 3, c6_expected)

    # --- 3. Theorem 12 (Three-action cascade, c11) ---
    c11_rows = [
        (F(11, 100), F(177, 200), F(1, 200)),
        (F(21, 100), F(23, 40), F(43, 200)),
        (F(8, 25), F(7, 20), F(33, 100)),
    ]
    c11_q = (F(13, 20), F(34999, 100000), F(1, 100000))
    c11_expected = {
        "acc_c": F(77, 100),
        "acc_f": F(133, 200),
        "drop": F(21, 200),
        "margins": [F(29890863, 15674493080), F(11338374923, 5701286863800)],
        "direct_gain": F(-13466413231, 470234792400),
        "check_five_metrics": False,
    }
    ok_c11, info_c11 = check_cascade("Thm12_c11", c11_rows, c11_q, (0, 1, 1), c11_expected)

    # --- 4. Theorem 13 (Four-action cascade with five worse metrics, c12) ---
    c12_rows = [
        (F(21, 200), F(447, 500), F(1, 1000)),
        (F(39, 250), F(183, 250), F(14, 125)),
        (F(227, 1000), F(11, 20), F(223, 1000)),
        (F(167, 500), F(17, 50), F(163, 500)),
    ]
    c12_q = (F(33, 50), F(17, 50), F(0))
    c12_expected = {
        "acc_c": F(311, 400),
        "acc_f": F(663, 1000),
        "drop": F(229, 2000),
        "margins": [F(49, 77125), F(271, 911200), F(48, 78943)],
        "direct_gain": F(-176714, 3933375),
        "check_five_metrics": True,
        "brier_c": F(1415, 8398),
        "brier_f": F(19471, 99400),
        "help_c": F(2784, 4199),
        "help_f": F(30229, 49700),
        "sneak_c": F(1415, 4199),
        "sneak_f": F(19471, 49700),
        "log_c_ub": F(516357, 10**6),
        "log_f_lb": F(552933, 10**6),
    }
    ok_c12, info_c12 = check_cascade("Thm13_c12", c12_rows, c12_q, (0, 1, 1), c12_expected)

    # --- 5. Theorem 16 (Arbitrary Nash non-monotonicity, c15) ---
    c15_P0 = (F(0), F(3, 5), F(2, 5))
    c15_P1 = (F(3, 10), F(1, 5), F(1, 2))
    c15_q = (F(2, 5), F(3, 10), F(3, 10))
    c15_expected = {
        "pay_c": F(7, 10),
        "pay_bad": F(3, 5),
        "marg_c": F(3, 10),
        "marg_bad": F(1, 10),
        "marg_good": F(3, 10),
    }
    ok_c15, info_c15 = check_threshold_nonmonotone(c15_P0, c15_P1, c15_q, (0, 1, 1), c15_expected)

    # --- 6. Theorems 9 & 11 (Sharpness constructions & enclosures) ---
    try:
        ok_sharp, info_sharp = check_sharpness_and_constants()
    except AssertionError as exc:
        ok_sharp, info_sharp = False, {"reason": f"sharpness check failed: {exc}"}

    # --- 7. NEGATIVE CONTROLS (all must be REJECTED by the exact same checkers) ---
    # Control A: Corrupted refined law P1 in c5 (breaks refined equilibrium switch)
    ctrl_a_ok, ctrl_a_info = check_two_action_paradox(
        "CtrlA_corrupt_P1", "helpful", c5_P0, (F(1, 4), F(1, 2), F(1, 4)), c5_q, c5_pi, 2, c5_expected
    )
    # Control B: Shifted accuracy claim in c5 (38/48 instead of 37/48)
    c5_shifted = dict(c5_expected, acc_f=F(38, 48))
    ctrl_b_ok, ctrl_b_info = check_two_action_paradox(
        "CtrlB_shifted_acc", "helpful", c5_P0, c5_P1, c5_q, c5_pi, 2, c5_shifted
    )
    # Control C: Corrupted intermediate row R1 in c12 (preserves coordinate order, breaks cascade margin)
    c12_corrupt_rows = list(c12_rows)
    c12_corrupt_rows[1] = (F(1, 5), F(3, 4), F(1, 20))
    ctrl_c_ok, ctrl_c_info = check_cascade("CtrlC_corrupt_cascade", c12_corrupt_rows, c12_q, (0, 1, 1), c12_expected)
    # Control D: Corrupted P0 in c15 (breaks coarse verifier best response uniqueness)
    ctrl_d_ok, ctrl_d_info = check_threshold_nonmonotone(
        (F(1, 2), F(1, 4), F(1, 4)), c15_P1, c15_q, (0, 1, 1), c15_expected
    )

    all_controls_rejected = not any([ctrl_a_ok, ctrl_b_ok, ctrl_c_ok, ctrl_d_ok])
    control_status = "REJECTED" if all_controls_rejected else "ACCEPTED"

    all_positive_hold = all([ok_c5, ok_c6, ok_c11, ok_c12, ok_c15, ok_sharp])
    result = "HOLDS" if all_positive_hold else "FAILS"

    print("Thm6_c5:", ok_c5, info_c5)
    print("Thm7_c6:", ok_c6, info_c6)
    print("Thm12_c11:", ok_c11, info_c11)
    print("Thm13_c12:", ok_c12, info_c12)
    print("Thm16_c15:", ok_c15, info_c15)
    print("Sharpness_Thm9_Thm11:", ok_sharp, info_sharp)
    print("Controls (expect all False):", {
        "CtrlA": (ctrl_a_ok, ctrl_a_info.get("reason")),
        "CtrlB": (ctrl_b_ok, ctrl_b_info.get("reason")),
        "CtrlC": (ctrl_c_ok, ctrl_c_info.get("reason")),
        "CtrlD": (ctrl_d_ok, ctrl_d_info.get("reason")),
    })

    summary = {
        "result": result,
        "checked": (
            "Thm 6 (Helpful paradox c5: Sturm equilibrium uniqueness, 5 metrics, Acc 5/6->37/48), "
            "Thm 7 (Sneaky paradox c6: Sturm equilibrium uniqueness, 5 metrics, Acc 29/40->7/10), "
            "Thm 12 (3-action cascade c11: unique equilibria, drop 21/200 > (sqrt(2)-1)/4), "
            "Thm 13 (4-action cascade c12: unique equilibria, 5 metrics, drop 229/2000 > (sqrt(2)-1)/4), "
            "Thm 16 (randomized-rule Nash c15: payoff 7/10->3/5), "
            "Thms 9 & 11 (symbolic sharpness identities, exact enclosures, rational witnesses)"
        ),
        "not_checked": (
            "Universal analytical bounds over arbitrary finite alphabets (Thms 4, 8, 10, 14, 15) "
            "and independent Lean 4 kernel replay"
        ),
        "control": control_status,
        "numbers": (
            f"c5 Acc {info_c5.get('acc_c')}->{info_c5.get('acc_f')}; "
            f"c6 Acc {info_c6.get('acc_c')}->{info_c6.get('acc_f')}; "
            f"c11 drop {info_c11.get('drop')}; "
            f"c12 drop {info_c12.get('drop')}; "
            f"c15 Nash {info_c15.get('pay_c')}->{info_c15.get('pay_bad')}; "
            f"sharpness witnesses k4~{info_sharp.get('k4_witness_drop')}, phi^-5~{info_sharp.get('phi5_witness_drop')}"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
