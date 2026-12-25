"""Independent exact verifier for Proposition 5 of
'A two-fifths bound for union-closed families' (Yang & Zhang, 2026).

Uses only independent definitions from Sections 2-5, reading only the
certificate data ./paper/anc/tables.json. All inequalities are certified
with exact arbitrary-precision integer arithmetic (128-bit Mercator log
bounds and Taylor-plus-squaring exp upper bounds).
"""

import copy
import decimal
from decimal import Decimal
from fractions import Fraction
import json
import math
from pathlib import Path

import numpy as np

M0 = 10**16
M0_SQ = M0 * M0
M0_CU = M0_SQ * M0
M0_POW4 = M0_SQ * M0_SQ
M0_POW12 = M0_POW4**3
HALF_M0 = M0 // 2
THREE_FIFTHS_M0 = 6 * 10**15
FIVE_HALVES_M0 = 25 * 10**15
CORNER_THRESH_NUM = 10**40  # 10^{-8} * M0^3

SCALE_BITS = 128
S = 1 << SCALE_BITS
S_MASK = S - 1

# Table 1 from Section 5: (10^6 l, 10^6 r, n, m, d_v, corners, pairs, margin_1e-9)
TABLE_1 = [
    (200, 800, 76, 100, 1, 11704, 5050, 262),
    (800, 2700, 70, 103, 1, 9940, 5356, 434),
    (2700, 8000, 64, 123, 1, 8320, 7626, 1313),
    (8000, 20000, 59, 127, 1, 7080, 8128, 5331),
    (20000, 44000, 54, 131, 1, 5940, 8646, 935),
    (44000, 85000, 51, 119, 1, 5304, 7140, 3698),
    (85000, 155000, 48, 104, 1, 4704, 5460, 45460),
    (155000, 260000, 45, 109, 1, 4140, 5995, 34986),
    (260000, 350000, 42, 85, 1, 3612, 3655, 101109),
    (350000, 440000, 50, 80, 3, 5100, 3240, 4108),
    (440000, 555000, 50, 81, 2, 5100, 3321, 87930),
    (555000, 700000, 50, 59, 0, 5100, 1770, 99372),
]


def _log_near_one_bounds(num: int, den: int) -> tuple[int, int]:
    """Rigorous integers (lo, hi) with lo/S <= log(num/den) <= hi/S
    for rational num/den in [2/3, 4/3], via the Mercator series.
    """
    if not (num > 0 and den > 0 and 2 * den <= 3 * num <= 4 * den):
        raise ValueError("argument outside [2/3, 4/3]")
    if num == den:
        return 0, 0
    n_terms = 70  # even; (1/3)^71 / 71 < 2e-36
    if num > den:
        # w = (num - den)/den in (0, 1/3]; alternating series sum_{j>=1} (-1)^{j-1} w^j / j
        wn = num - den
        wd = den
        p_lo = S
        p_hi = S
        s_lo = 0
        s_hi = 0
        for j in range(1, n_terms + 2):
            p_lo = (p_lo * wn) // wd
            p_hi = (p_hi * wn + wd - 1) // wd
            t_lo = p_lo // j
            t_hi = (p_hi + j - 1) // j
            if j <= n_terms:
                if j & 1:
                    s_lo += t_lo
                    s_hi += t_hi
                else:
                    s_lo -= t_hi
                    s_hi -= t_lo
            else:
                # j = 71 (odd): partial sum up to 71 is an upper bound
                s_hi += t_hi
        assert s_lo <= s_hi
        return s_lo, s_hi
    else:
        # z = (den - num)/den in (0, 1/3]; log(1 - z) = -sum_{j>=1} z^j / j
        zn = den - num
        zd = den
        p_lo = S
        p_hi = S
        sum_lo = 0
        sum_hi = 0
        for j in range(1, n_terms + 1):
            p_lo = (p_lo * zn) // zd
            p_hi = (p_hi * zn + zd - 1) // zd
            sum_lo += p_lo // j
            sum_hi += (p_hi + j - 1) // j
        # Tail sum_{j>=71} z^j/j <= (z^71 / 71) / (1 - z) <= (3/2) * z^71 / 71
        p_hi = (p_hi * zn + zd - 1) // zd
        t_tail = (p_hi + n_terms) // (n_terms + 1)
        tail_hi = (3 * t_tail + 1) // 2
        s_lo = -(sum_hi + tail_hi)
        s_hi = -sum_lo
        assert s_lo <= s_hi
        return s_lo, s_hi


# log(2) = log(4/3) - log(2/3)
_LN43_LO, _LN43_HI = _log_near_one_bounds(4, 3)
_LN23_LO, _LN23_HI = _log_near_one_bounds(2, 3)
LN2_LO = _LN43_LO - _LN23_HI
LN2_HI = _LN43_HI - _LN23_LO


def log_bounds(num: int, den: int) -> tuple[int, int]:
    """Rigorous integers (lo, hi) with lo/S <= log(num/den) <= hi/S for 0 < num <= den."""
    if not (0 < num <= den):
        raise ValueError("log argument out of (0, 1]")
    k = 0
    n_cur = num
    while 3 * n_cur < 2 * den:
        n_cur <<= 1
        k += 1
    t_lo, t_hi = _log_near_one_bounds(n_cur, den)
    lo = t_lo - k * LN2_HI
    hi = min(0, t_hi - k * LN2_LO)
    assert lo <= hi
    return lo, hi


def entropy_lower_bound(x_int: int) -> int:
    """Rigorous integer h_lo with h_lo / S <= h(x_int / M0)."""
    if x_int == 0 or x_int == M0:
        return 0
    _, lx_hi = log_bounds(x_int, M0)
    _, l1x_hi = log_bounds(M0 - x_int, M0)
    # Both lx_hi and l1x_hi <= 0, so numerator >= 0; floor division gives a lower bound
    return (-x_int * lx_hi - (M0 - x_int) * l1x_hi) // M0


def exp_upper_bound(c_int: int, denom: int) -> int:
    """Rigorous integer E > 0 with E / S >= exp(c_int / denom) for any integer c_int."""
    if c_int == 0:
        return S
    ac = abs(c_int)
    k = 0
    d_y = denom
    while 16 * ac > d_y:
        d_y <<= 1
        k += 1
    # Now y = c_int / d_y satisfies |y| <= 1/16, and exp(c_int / denom) = exp(y)^(2^k)
    n_terms = 16  # even
    if c_int > 0:
        u_term = S
        e0 = S
        for j in range(1, n_terms + 1):
            jd = j * d_y
            u_term = (u_term * ac + jd - 1) // jd
            e0 += u_term
        # Remainder sum_{j>=17} y^j/j! <= (y^17/17!) / (1 - 1/(16*18)) < 2 * y^17/17!
        jd_rem = (n_terms + 1) * d_y
        u_rem = (u_term * ac + jd_rem - 1) // jd_rem
        e0 += 2 * u_rem
    else:
        # Alternating series for exp(-z) with 0 < z <= 1/16; even partial sum is an upper bound
        l_term = S
        u_term = S
        e0 = S
        for j in range(1, n_terms + 1):
            jd = j * d_y
            l_term = (l_term * ac) // jd
            u_term = (u_term * ac + jd - 1) // jd
            if j & 1:
                e0 -= l_term
            else:
                e0 += u_term
    assert e0 > 0
    e = e0
    for _ in range(k):
        e = (e * e + S_MASK) >> SCALE_BITS
    return e


def self_check_primitives() -> None:
    """Sanity-check rigorous log/exp primitives against known mathematical bounds."""
    assert 6931471805599453 * S // 10**16 < LN2_LO <= LN2_HI < 6931471805599454 * S // 10**16
    assert 7 * S > 10 * LN2_HI  # 0.7 > log 2
    e1 = exp_upper_bound(1, 1)
    assert 2718281828459045 * S // 10**15 < e1 < 2718281828459046 * S // 10**15
    em1 = exp_upper_bound(-1, 1)
    assert 3678794411714423 * S // 10**16 < em1 < 3678794411714424 * S // 10**16
    # Verify Section 3 (Lemma 4) elementary numerical inequalities
    assert 12 * LN2_HI * 3 < 25 * S  # 12 log 2 < 25/3
    assert Fraction(6, 55) > Fraction(33, 100) ** 2  # sqrt(2 * (3/5)/11) - 0.004 > 0.326
    m0 = Fraction(3, 5)
    low_val = (12 - Fraction(25, 33)) * m0 - 7 + 10 * (Fraction(9998, 10000) - m0) / (1 + m0) * Fraction(326, 1000) ** 2
    assert low_val > 0


def solve_trials_float64(records: list[list[int]]) -> np.ndarray:
    """Heuristic vectorized solver for Lemma 3 trial ratios r_i = q_i / t
    for all unordered pairs (i <= j) in a band. Uncertified; every output is
    verified in exact integer arithmetic.
    """
    m = len(records)
    ii, jj = np.triu_indices(m)
    s_int = np.array([r[0] for r in records], dtype=object)
    a_int = np.array([r[1] for r in records], dtype=object)
    u_int = np.array([r[2] for r in records], dtype=object)

    # Compute exact integer masses first to avoid cancellation in 1 - mass and 1 - a
    s = np.array([r[0] / M0 for r in records], dtype=np.float64)
    a = np.array([r[1] / M0 for r in records], dtype=np.float64)
    oma = np.array([(M0 - r[1]) / M0 for r in records], dtype=np.float64)
    u = np.array([r[2] / M0 for r in records], dtype=np.float64)

    mass = s[ii] * s[jj] + u[ii] * u[jj]
    rem_mass = np.empty(len(ii), dtype=np.float64)
    for idx in range(len(ii)):
        r1 = records[ii[idx]]
        r2 = records[jj[idx]]
        mass_exact = r1[0] * r2[0] + r1[2] * r2[2]
        rem_mass[idx] = (M0_SQ - mass_exact) / float(M0_SQ)

    ai, aj = a[ii], a[jj]
    omai, omaj = oma[ii], oma[jj]
    rho = np.stack([
        mass * ai * aj,
        mass * ai * omaj,
        mass * omai * aj,
        mass * omai * omaj,
        rem_mass,
    ])
    rho = np.maximum(rho, 1e-300)
    q = rho.copy()

    def solve_u(qv: np.ndarray) -> np.ndarray:
        q1, q2, q3, q4, q5 = qv[0], qv[1], qv[2], qv[3], qv[4]
        e2 = q1 * q2 + q1 * q3 + q1 * q4 + q2 * q3 + q2 * q4 + q3 * q4
        e3 = q1 * q2 * q3 + q1 * q2 * q4 + q1 * q3 * q4 + q2 * q3 * q4
        e4 = q1 * q2 * q3 * q4
        u_cur = q5 / np.maximum(e2, 1e-300)
        u_cur = np.minimum(u_cur, np.sqrt(q5 / np.maximum(e3, 1e-300)))
        u_cur = np.minimum(u_cur, np.cbrt(q5 / np.maximum(e4, 1e-300)))
        for _ in range(10):
            f = ((e4 * u_cur + e3) * u_cur + e2) * u_cur - q5
            df = (3.0 * e4 * u_cur + 2.0 * e3) * u_cur + e2
            u_cur = np.maximum(u_cur - f / np.maximum(df, 1e-300), 1e-300)
        return u_cur

    u_val = solve_u(q)
    for _ in range(35):
        q1, q2, q3, q4, q5 = q[0], q[1], q[2], q[3], q[4]
        others0 = q2 + q3 + q4 + q5
        others1 = q1 + q3 + q4 + q5
        others2 = q1 + q2 + q4 + q5
        others3 = q1 + q2 + q3 + q5
        w0 = rho[0] * np.cbrt((1.0 + q1 * u_val) / np.maximum(u_val * others0, 1e-300))
        w1 = rho[1] * np.cbrt((1.0 + q2 * u_val) / np.maximum(u_val * others1, 1e-300))
        w2 = rho[2] * np.cbrt((1.0 + q3 * u_val) / np.maximum(u_val * others2, 1e-300))
        w3 = rho[3] * np.cbrt((1.0 + q4 * u_val) / np.maximum(u_val * others3, 1e-300))
        w4 = rho[4]
        w = np.stack([w0, w1, w2, w3, w4])
        q = w / w.sum(axis=0)
        u_val = solve_u(q)

    return q[:4] * u_val  # shape (4, num_pairs)


def solve_trial_high_prec(p_ints: list[int]) -> list[tuple[int, int]]:
    """60-digit Decimal fallback solver for Lemma 3 trial ratios r_i."""
    with decimal.localcontext() as ctx:
        ctx.prec = 60
        denom = Decimal(M0_POW4)
        rho = [Decimal(x) / denom for x in p_ints]
        q = list(rho)

        def cbrt_dec(val: Decimal) -> Decimal:
            x = Decimal(10) ** (val.adjusted() // 3)
            three = Decimal(3)
            for _ in range(18):
                x = (2 * x + val / (x * x)) / three
            return x

        def solve_u(qv: list[Decimal]) -> Decimal:
            q1, q2, q3, q4, q5 = qv
            e2 = q1 * q2 + q1 * q3 + q1 * q4 + q2 * q3 + q2 * q4 + q3 * q4
            e3 = q1 * q2 * q3 + q1 * q2 * q4 + q1 * q3 * q4 + q2 * q3 * q4
            e4 = q1 * q2 * q3 * q4
            u = q5 / e2
            u2 = (q5 / e3).sqrt()
            if u2 < u:
                u = u2
            u3 = cbrt_dec(q5 / e4)
            if u3 < u:
                u = u3
            for _ in range(20):
                f = ((e4 * u + e3) * u + e2) * u - q5
                df = (3 * e4 * u + 2 * e3) * u + e2
                step = f / df
                u -= step
                if abs(step) <= u * Decimal("1e-50"):
                    break
            return u

        u = solve_u(q)
        for _ in range(80):
            q1, q2, q3, q4, q5 = q
            others = [
                q2 + q3 + q4 + q5,
                q1 + q3 + q4 + q5,
                q1 + q2 + q4 + q5,
                q1 + q2 + q3 + q5,
            ]
            w = [
                rho[idx] * cbrt_dec((1 + q[idx] * u) / (u * others[idx]))
                for idx in range(4)
            ]
            w.append(rho[4])
            tot = sum(w)
            q_new = [x / tot for x in w]
            u = solve_u(q_new)
            if max(abs(q_new[idx] - q[idx]) / q_new[idx] for idx in range(5)) < Decimal("1e-45"):
                q = q_new
                break
            q = q_new
        return [Fraction(q[idx] * u).as_integer_ratio() for idx in range(4)]


def check_pair_exact(p_ints: list[int], c_int: int, r_rats: list[tuple[int, int]]) -> bool:
    """Exact integer verification of the 5 class inequalities in Lemma 3."""
    if len(r_rats) != 4:
        return False
    for ai, bi in r_rats:
        if type(ai) is not int or type(bi) is not int or ai <= 0 or bi <= 0:
            return False
    (a1, b1), (a2, b2), (a3, b3), (a4, b4) = r_rats
    B = b1 * b2 * b3 * b4
    P = (b1 + a1) * (b2 + a2) * (b3 + a3) * (b4 + a4)
    D = P - B
    Q1 = a1 * b2 * b3 * b4
    Q2 = b1 * a2 * b3 * b4
    Q3 = b1 * b2 * a3 * b4
    Q4 = b1 * b2 * b3 * a4
    Q5 = D - (Q1 + Q2 + Q3 + Q4)
    if D <= 0 or Q5 <= 0:
        return False
    Q = (Q1, Q2, Q3, Q4)
    if any(D <= qi for qi in Q):
        return False
    H = (D - Q1) * (D - Q2) * (D - Q3) * (D - Q4)
    E = exp_upper_bound(c_int, M0_SQ)
    eh = E * H
    rhs_base = P * M0_POW12 * S
    for idx in range(4):
        qi = Q[idx]
        pi = p_ints[idx]
        if eh * (pi**3) * (B + qi) > rhs_base * (qi**3) * (D - qi):
            return False
    if eh * (p_ints[4] ** 3) > rhs_base * (Q5**3):
        return False
    return True


def verify_band(case: dict, lo_ppm: int, hi_ppm: int, band_idx: int) -> dict:
    """Independently verify structural constraints, corner test, and pair test on one interval."""
    nodes = case["nodes"]
    cols = case["columns"]
    records = case["records"]
    indices = case["indices"]

    if not (type(lo_ppm) is int and type(hi_ppm) is int and lo_ppm < hi_ppm):
        return {"ok": False, "stage": "structure", "error": f"band {band_idx}: invalid interval endpoints"}

    n = len(nodes) - 1
    m = len(records)
    if n <= 0 or m <= 0:
        return {"ok": False, "stage": "structure", "error": f"band {band_idx}: empty grid or records"}
    if not all(type(x) is int for x in nodes) or not all(type(x) is int for x in indices):
        return {"ok": False, "stage": "structure", "error": f"band {band_idx}: non-integer node/index"}
    if nodes[0] != 0 or nodes[-1] != M0 or not all(nodes[i] < nodes[i + 1] for i in range(n)):
        return {"ok": False, "stage": "structure", "error": f"band {band_idx}: invalid grid nodes"}
    if len(cols) != n + 1 or len(indices) != n * (n + 1) // 2:
        return {"ok": False, "stage": "structure", "error": f"band {band_idx}: dimension mismatch"}
    if not all(len(c) == 3 and all(type(x) is int for x in c) for c in cols):
        return {"ok": False, "stage": "structure", "error": f"band {band_idx}: malformed columns"}
    if not all(c[0] >= 0 and c[1] >= 0 and c[2] >= 0 and 2 * c[1] <= 5 * M0 for c in cols):
        return {"ok": False, "stage": "structure", "error": f"band {band_idx}: multiplier range violation"}

    rec_len = len(records[0])
    if rec_len < 4 or not all(len(r) == rec_len and all(type(x) is int for x in r) for r in records):
        return {"ok": False, "stage": "structure", "error": f"band {band_idx}: malformed records"}
    if not all(0 <= idx < m for idx in indices):
        return {"ok": False, "stage": "structure", "error": f"band {band_idx}: record index out of range"}

    # Validate each record and precompute rigorous lower bounds for log(R_d)
    log_r_lo = []
    for r_idx, rec in enumerate(records):
        s, a, u = rec[0], rec[1], rec[2]
        if not (0 < s < M0 and 0 < a < M0 and 0 <= u and 2 * u <= s and u <= 2 * (M0 - s)):
            return {"ok": False, "stage": "structure", "error": f"band {band_idx} rec {r_idx}: range violation"}
        # Check s_0 = s + u/2 in (0, 1] and s_1 = s - 2u in [0, 1)
        if not (0 < 2 * s + u <= 2 * M0 and 0 <= s - 2 * u < M0):
            return {"ok": False, "stage": "structure", "error": f"band {band_idx} rec {r_idx}: label prob violation"}
        r1 = s * a
        r2 = s * (M0 - a)
        r3 = M0 * (M0 - s)
        log_r_lo.append((
            log_bounds(r1, M0_SQ)[0],
            log_bounds(r2, M0_SQ)[0],
            log_bounds(r3, M0_SQ)[0],
        ))

    # Precompute rigorous lower bounds for h(x_i)
    h_lo = [entropy_lower_bound(x) for x in nodes]

    # Precompute nonnegative entropy coefficients M0 * (5/2 - L_i + M_i)
    alpha_m0 = [FIVE_HALVES_M0 - c[1] + c[2] for c in cols]
    assert all(val >= 0 for val in alpha_m0)

    # Corner test (Section 4, Eq. 4.1)
    lo_m0 = lo_ppm * 10**10  # l * M0
    hi_m0 = hi_ppm * 10**10  # r * M0
    min_delta_num = None
    rect_idx = 0
    for i in range(n):
        for j in range(i, n):
            k = indices[rect_idx]
            rect_idx += 1
            g_k = records[k][3]
            lr0, lr1, lr2 = log_r_lo[k]
            for a_idx in (i, i + 1):
                xa = nodes[a_idx]
                ka, la, ma = cols[a_idx]
                ha = h_lo[a_idx]
                aa = alpha_m0[a_idx]
                for b_idx in (j, j + 1):
                    xb = nodes[b_idx]
                    kb, lb, mb = cols[b_idx]
                    hb = h_lo[b_idx]
                    ab = alpha_m0[b_idx]
                    # First forecast x = xb (interval j), second forecast y = xa (interval i)
                    p1 = xb * (M0 - xa)
                    p2 = xa * (M0 - xb)
                    p3 = (M0 - xb) * (M0 - xa)
                    ent_term = M0_SQ * (aa * hb + ab * ha)
                    log_term = 6 * M0 * (p1 * lr0 + p2 * lr1 + p3 * lr2)
                    g_term = (M0_SQ - xb * xa) * g_k * S
                    lin_term = M0 * (
                        -(xb - THREE_FIFTHS_M0) * ka
                        - (xa - THREE_FIFTHS_M0) * kb
                        + lo_m0 * (la + lb)
                        - hi_m0 * (ma + mb)
                    ) * S
                    delta_num = ent_term + log_term + g_term + lin_term
                    if min_delta_num is None or delta_num < min_delta_num:
                        min_delta_num = delta_num

    if min_delta_num is None or min_delta_num <= CORNER_THRESH_NUM * S:
        margin_ppb = (min_delta_num * 10**9) // (M0_CU * S) if min_delta_num is not None else -1
        return {
            "ok": False,
            "stage": "corner",
            "error": f"band {band_idx}: corner inequality failed (min margin={margin_ppb}/10^9)",
        }

    # Pair test (Section 4 & Lemma 3)
    r_float = solve_trials_float64(records)
    fallback_used = 0
    pair_idx = 0
    for i in range(m):
        ri = records[i]
        si, ai, ui, gi = ri[0], ri[1], ri[2], ri[3]
        vi = ri[4:]
        s0i_2 = 2 * si + ui
        s1i = si - 2 * ui
        omai = M0 - ai
        for j in range(i, m):
            rj = records[j]
            sj, aj, uj, gj = rj[0], rj[1], rj[2], rj[3]
            vj = rj[4:]
            # Direct evaluation of lambda_0 * s0 * s0' + lambda_1 * s1 * s1'
            mass_num = s0i_2 * (2 * sj + uj) + s1i * (sj - 2 * uj)
            if mass_num % 5 != 0:
                return {"ok": False, "stage": "pair", "error": f"band {band_idx} pair ({i},{j}): mass not divisible by 5"}
            mass = mass_num // 5
            omaj = M0 - aj
            p_ints = [
                mass * ai * aj,
                mass * ai * omaj,
                mass * omai * aj,
                mass * omai * omaj,
                (M0_SQ - mass) * M0_SQ,
            ]
            if min(p_ints) <= 0 or sum(p_ints) != M0_POW4:
                return {"ok": False, "stage": "pair", "error": f"band {band_idx} pair ({i},{j}): invalid reference law"}
            dot_v = sum(x * y for x, y in zip(vi, vj))
            c_int = HALF_M0 * (gi + gj) + dot_v

            r_col = r_float[:, pair_idx]
            pair_idx += 1
            passed = False
            if all(math.isfinite(float(x)) and float(x) > 0.0 for x in r_col):
                r_rats = [float(x).as_integer_ratio() for x in r_col]
                passed = check_pair_exact(p_ints, c_int, r_rats)
            if not passed:
                fallback_used += 1
                r_rats_hp = solve_trial_high_prec(p_ints)
                passed = check_pair_exact(p_ints, c_int, r_rats_hp)
            if not passed:
                return {
                    "ok": False,
                    "stage": "pair",
                    "error": f"band {band_idx} pair ({i},{j}): class inequalities failed",
                }

    margin_ppb = (min_delta_num * 10**9) // (M0_CU * S)
    return {
        "ok": True,
        "stage": "done",
        "lo_ppm": lo_ppm,
        "hi_ppm": hi_ppm,
        "n": n,
        "m": m,
        "d_v": rec_len - 4,
        "corners": 4 * len(indices),
        "pairs": m * (m + 1) // 2,
        "margin_ppb": margin_ppb,
        "fallback_used": fallback_used,
    }


def verify_certificate(cases: list[dict], check_table1: bool = True, verbose: bool = False) -> dict:
    """Verify the entire certificate covering [1/5000, 7/10]."""
    lo_ppm = 200  # 1/5000 = 200 / 10^6
    total_corners = 0
    total_pairs = 0
    total_fallbacks = 0
    min_margin_ppb = None
    band_results = []
    table_mismatches = []

    if check_table1 and len(cases) != len(TABLE_1):
        table_mismatches.append(f"interval count {len(cases)} != {len(TABLE_1)}")

    for idx, case in enumerate(cases):
        hi_ppm = case.get("end")
        if type(hi_ppm) is not int or lo_ppm >= hi_ppm:
            return {
                "ok": False,
                "stage": "coverage",
                "error": f"band {idx}: invalid endpoint {hi_ppm} after {lo_ppm}",
            }
        res = verify_band(case, lo_ppm, hi_ppm, idx)
        if not res["ok"]:
            return res
        total_corners += res["corners"]
        total_pairs += res["pairs"]
        total_fallbacks += res["fallback_used"]
        if min_margin_ppb is None or res["margin_ppb"] < min_margin_ppb:
            min_margin_ppb = res["margin_ppb"]
        band_results.append(res)

        if check_table1 and idx < len(TABLE_1):
            t_lo, t_hi, t_n, t_m, t_dv, t_c, t_p, t_mg = TABLE_1[idx]
            if (res["lo_ppm"], res["hi_ppm"], res["n"], res["m"], res["d_v"], res["corners"], res["pairs"]) != (
                t_lo, t_hi, t_n, t_m, t_dv, t_c, t_p
            ):
                table_mismatches.append(f"band {idx}: metadata mismatch with Table 1")
            if res["margin_ppb"] < t_mg:
                table_mismatches.append(f"band {idx}: margin {res['margin_ppb']} < Table 1 bound {t_mg}")

        if verbose:
            print(
                f"Band {idx+1:2d} [{lo_ppm/1e6:.6f}, {hi_ppm/1e6:.6f}]: "
                f"n={res['n']} m={res['m']} d_v={res['d_v']} "
                f"corners={res['corners']} pairs={res['pairs']} "
                f"margin>={res['margin_ppb']}/10^9 (hp_fallback={res['fallback_used']})",
                flush=True,
            )
        lo_ppm = hi_ppm

    if lo_ppm < 700000 or lo_ppm * S <= 10**6 * LN2_HI:
        return {"ok": False, "stage": "coverage", "error": f"incomplete coverage ending at {lo_ppm}/10^6"}
    if table_mismatches:
        return {"ok": False, "stage": "table1", "error": "; ".join(table_mismatches)}

    return {
        "ok": True,
        "stage": "done",
        "corners": total_corners,
        "pairs": total_pairs,
        "min_margin_ppb": min_margin_ppb,
        "fallbacks": total_fallbacks,
        "end_ppm": lo_ppm,
    }


def main() -> None:
    self_check_primitives()

    cert_path = Path("./paper/anc/tables.json")
    cases = json.loads(cert_path.read_text(encoding="ascii"))

    # 1. Verify the distributed certificate
    main_res = verify_certificate(cases, check_table1=True, verbose=True)

    # 2. Negative Control A (corrupt pair test: increase g of record 0 in band 0 by +0.001)
    neg_pair_cases = copy.deepcopy(cases)
    neg_pair_cases[0]["records"][0][3] += 10**13
    neg_pair_res = verify_certificate(neg_pair_cases, check_table1=False, verbose=False)

    # 3. Negative Control B (corrupt corner test: decrease g of all records in band 0 by -0.01)
    neg_corner_cases = copy.deepcopy(cases)
    for rec in neg_corner_cases[0]["records"]:
        rec[3] -= 10**14
    neg_corner_res = verify_certificate(neg_corner_cases, check_table1=False, verbose=False)

    print(f"Negative control (pair corruption): ok={neg_pair_res['ok']}, stage={neg_pair_res.get('stage')}, err={neg_pair_res.get('error')}")
    print(f"Negative control (corner corruption): ok={neg_corner_res['ok']}, stage={neg_corner_res.get('stage')}, err={neg_corner_res.get('error')}")

    controls_rejected = (
        (not neg_pair_res["ok"])
        and neg_pair_res.get("stage") == "pair"
        and (not neg_corner_res["ok"])
        and neg_corner_res.get("stage") == "corner"
    )
    control_status = "REJECTED" if controls_rejected else "ACCEPTED"

    if main_res["ok"]:
        result = "HOLDS"
        numbers = (
            f"12 intervals [0.0002, {main_res['end_ppm']/1e6:.6f}] (> ln 2), "
            f"{main_res['corners']} corners, {main_res['pairs']} pairs ({5*main_res['pairs']} class inequalities), "
            f"min corner margin >= {main_res['min_margin_ppb']}/10^9 (> 10/10^9), "
            f"high-prec fallbacks={main_res['fallbacks']}"
        )
    else:
        result = "FAILS"
        numbers = f"failed at stage={main_res.get('stage')}: {main_res.get('error')}"

    summary = {
        "result": result,
        "checked": (
            "Full exact integer verification of Proposition 5 on ./paper/anc/tables.json: "
            "coverage of [1/5000, 7/10] (> ln 2), all structural/range constraints, "
            "all 76,044 corner inequalities (Eq. 4.1) via 128-bit Mercator log bounds, "
            "all 65,387 record pairs (326,935 Lemma 3 class inequalities) via independent trial solver "
            "and 128-bit Taylor-plus-squaring exp bounds, Table 1 match, plus Lemma 4 numerical bounds."
        ),
        "not_checked": (
            "Analytic proofs in Sections 1-4 (Theorem 1 reduction, Lemma 2 entropy inequality, "
            "Lemma 3 convexity proof, analytic derivations in Lemma 4) and re-running generate.py."
        ),
        "control": control_status,
        "numbers": numbers,
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
