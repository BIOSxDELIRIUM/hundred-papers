#!/usr/bin/env python3
"""
Independent replication of the finite computational claims in:
  "Feedback or Recording? A Discrete Threshold and the Cost of Distinguishability"

Zero dependency on scipy/sympy (uses only Python stdlib + numpy + mpmath).

Checks all concrete finite claims announced in the abstract from first principles:
  0. Brute-force verification of Krawtchouk identity on all 2^9 = 512 masks and
     Theorem 7 hyperplane construction for (n=9, d=5, s=8).
  1. Single-read protocol at (n, d) = (9, 5):
     - Exact rational primal-dual simplex certificates over Q for beta(9,5,7),
       beta(9,5,8), and shared-mask order-9 beta(9,9,8).
     - Independent normal-approximation search + 80-digit self-certified
       binomial tail computation verifying T_min = 4,418,917 for 95% power
       at 5% false-alarm level.
  2. Two-read repeated-set protocol at (n, d, s) = (9, 5, 8), eps = 30%:
     - Exact rational primal-dual simplex certificate over Q for theta(0.30).
     - Exact rational binomial power search for fixed set & fresh random set at
       eta = 0 (64, 18) and eta = 0.5 (429, 41).
  3. Arbitrary finite joint hint channels K_1, K_2, K_3:
     - Exact rational product-guessing accuracy (75% for all three).
     - Exact rational primal-dual simplex certificates over Q for rho_*(K_i) and
       imitation thresholds eps_crit(K_i) (49.375%, 98.75%, 98.75%).
     - Theorem 10 observation-tree LPs at T = 1 (direct simplex) and T = 2
       (exact Benders cone projection with dual-certified T=1 facet cuts +
       full 1,600-leaf strategy reconstruction + independent full-tree backward
       DP verification), showing K_2 and K_3 have strictly different finite-sample
       powers despite identical guessing accuracy and imitation threshold.
  4. Five negative controls (all run through the same checkers and required to
     be REJECTED).
"""

from decimal import Decimal, localcontext
from fractions import Fraction
import itertools
import json
import math
import mpmath
import numpy as np


# ---------------------------------------------------------------------------
# 1. Exact Krawtchouk polynomials and brute-force checks on {0, 1}^9
# ---------------------------------------------------------------------------

def krawtchouk_q(n: int, r: int, m: int) -> Fraction:
    num = sum(((-1) ** j) * math.comb(m, j) * math.comb(n - m, r - j) for j in range(r + 1))
    return Fraction(num, math.comb(n, r))


def verify_krawtchouk_bruteforce(n: int) -> bool:
    """Verify q_r(m) = E_{|E|=m}[(-1)^{|E cap A|}] directly over all 2^n masks."""
    sums = [[0] * (n + 1) for _ in range(n + 1)]
    counts = [0] * (n + 1)
    for mask in range(1 << n):
        m = mask.bit_count()
        counts[m] += 1
        for r in range(n + 1):
            a_mask = (1 << r) - 1
            inter = (mask & a_mask).bit_count()
            sums[r][m] += -1 if (inter & 1) else 1
    for r in range(n + 1):
        for m in range(n + 1):
            if Fraction(sums[r][m], counts[m]) != krawtchouk_q(n, r, m):
                return False
    return True


def verify_hyperplane_construction(n: int, d: int) -> bool:
    """Verify Theorem 7 hyperplane construction for s = n-1, 1 <= d <= n-2."""
    all_ones = (1 << n) - 1
    for w in range(n + 1):
        D = (1 << w) - 1
        v = all_ones if (w % 2 == 0) else (all_ones ^ 1)
        if (v & D).bit_count() % 2 != 0:
            return False
        target_parity = (1 + (v & all_ones).bit_count()) % 2
        e1_list = [e1 for e1 in range(1 << n) if (v & e1).bit_count() % 2 == target_parity]
        for e1 in e1_list:
            e2 = e1 ^ D
            if e1.bit_count() >= n or e2.bit_count() >= n:
                return False
        for r in range(1, d + 1):
            for comb in itertools.combinations(range(n), r):
                a_mask = 0
                for idx in comb:
                    a_mask |= 1 << idx
                s_val = sum(-1 if ((e1 & a_mask).bit_count() & 1) else 1 for e1 in e1_list)
                if s_val != 0:
                    return False
    return True


# ---------------------------------------------------------------------------
# 2. Self-contained LP solvers: exact Fraction simplex & fast NumPy simplex
#    Canonical form: min c^T x  s.t.  A_ub x <= b_ub,  A_eq x = b_eq,  x >= 0
#    Dual form:      max y_ub^T b_ub + y_eq^T b_eq
#                    s.t. A_ub^T y_ub + A_eq^T y_eq <= c,  y_ub <= 0
# ---------------------------------------------------------------------------

def _pivot_exact(T, basis, leave, enter):
    piv = T[leave][enter]
    row_l = [v / piv for v in T[leave]]
    T[leave] = row_l
    n_rows = len(T)
    n_cols = len(row_l)
    for i in range(n_rows):
        if i == leave:
            continue
        f = T[i][enter]
        if f != 0:
            row_i = T[i]
            for j in range(n_cols):
                if row_l[j] != 0:
                    row_i[j] -= f * row_l[j]
    basis[leave] = enter


def _run_simplex_exact(T, basis, max_enter_col, max_iters=50000):
    m = len(T) - 1
    rhs_col = len(T[0]) - 1
    stalled = 0
    for _ in range(max_iters):
        obj_row = T[m]
        use_bland = stalled >= 15
        enter = -1
        if use_bland:
            for j in range(max_enter_col):
                if obj_row[j] < 0:
                    enter = j
                    break
        else:
            best_rc = Fraction(0)
            for j in range(max_enter_col):
                if obj_row[j] < best_rc:
                    best_rc = obj_row[j]
                    enter = j
        if enter == -1:
            return True  # optimal

        leave = -1
        best_ratio = None
        for i in range(m):
            a_ij = T[i][enter]
            if a_ij > 0:
                ratio = T[i][rhs_col] / a_ij
                if (
                    best_ratio is None
                    or ratio < best_ratio
                    or (ratio == best_ratio and basis[i] < basis[leave])
                ):
                    best_ratio = ratio
                    leave = i
        if leave == -1:
            raise RuntimeError("Exact LP is unbounded")

        prev_obj = T[m][rhs_col]
        _pivot_exact(T, basis, leave, enter)
        if T[m][rhs_col] == prev_obj:
            stalled += 1
        else:
            stalled = 0
    raise RuntimeError("Exact simplex exceeded max iterations")


def simplex_exact_fraction(c, A_ub, b_ub, A_eq, b_eq):
    """Exact two-phase simplex over Q with built-in primal-dual verification."""
    n = len(c)
    m_u = len(b_ub)
    m_e = len(b_eq)
    m = m_u + m_e

    rows = []
    rhs = []
    row_sign = []
    basis = []
    art_cols_info = []  # (row_idx, is_eq, eq_idx)

    for i in range(m_u):
        row = list(A_ub[i]) + [Fraction(1) if k == i else Fraction(0) for k in range(m_u)]
        b_val = b_ub[i]
        if b_val >= 0:
            rows.append(row)
            rhs.append(b_val)
            row_sign.append(1)
            basis.append(n + i)
        else:
            rows.append([-v for v in row])
            rhs.append(-b_val)
            row_sign.append(-1)
            basis.append(-1)
            art_cols_info.append((i, False, -1))

    for k in range(m_e):
        row = list(A_eq[k]) + [Fraction(0)] * m_u
        b_val = b_eq[k]
        if b_val >= 0:
            rows.append(row)
            rhs.append(b_val)
            row_sign.append(1)
        else:
            rows.append([-v for v in row])
            rhs.append(-b_val)
            row_sign.append(-1)
        basis.append(-1)
        art_cols_info.append((m_u + k, True, k))

    n_art = len(art_cols_info)
    n_non_art = n + m_u
    n_tot = n_non_art + n_art
    eq_art_col = [0] * m_e

    T = []
    for i in range(m):
        T.append(rows[i] + [Fraction(0)] * n_art + [rhs[i]])
    for a_idx, (r_idx, is_eq, eq_idx) in enumerate(art_cols_info):
        col = n_non_art + a_idx
        T[r_idx][col] = Fraction(1)
        basis[r_idx] = col
        if is_eq:
            eq_art_col[eq_idx] = col

    # Phase I
    if n_art > 0:
        obj1 = [Fraction(0)] * n_non_art + [Fraction(1)] * n_art + [Fraction(0)]
        T.append(obj1)
        for i in range(m):
            if basis[i] >= n_non_art:
                for j in range(n_tot + 1):
                    T[m][j] -= T[i][j]
        _run_simplex_exact(T, basis, n_tot)
        if T[m][n_tot] != 0:
            raise RuntimeError(f"Exact LP infeasible: Phase I obj = {-T[m][n_tot]}")
        # Drive out any basic artificial variables at zero level
        for i in range(m):
            if basis[i] >= n_non_art:
                for j in range(n_non_art):
                    if T[i][j] != 0:
                        _pivot_exact(T, basis, i, j)
                        break
        T.pop()

    # Phase II
    obj2 = list(c) + [Fraction(0)] * (m_u + n_art) + [Fraction(0)]
    T.append(obj2)
    for i in range(m):
        cb = T[m][basis[i]]
        if cb != 0:
            for j in range(n_tot + 1):
                T[m][j] -= cb * T[i][j]
    _run_simplex_exact(T, basis, n_non_art)

    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = T[i][n_tot]
    obj = -T[m][n_tot]

    y_ub = [-T[m][n + i] for i in range(m_u)]
    y_eq = [-row_sign[m_u + k] * T[m][eq_art_col[k]] for k in range(m_e)]

    # Independent exact primal-dual verification
    assert all(v >= 0 for v in x), "Primal nonnegativity failed"
    for i in range(m_u):
        assert sum(A_ub[i][j] * x[j] for j in range(n)) <= b_ub[i], "Primal ub failed"
    for k in range(m_e):
        assert sum(A_eq[k][j] * x[j] for j in range(n)) == b_eq[k], "Primal eq failed"
    assert all(v <= 0 for v in y_ub), "Dual sign failed"
    for j in range(n):
        lhs = sum(A_ub[i][j] * y_ub[i] for i in range(m_u)) + sum(
            A_eq[k][j] * y_eq[k] for k in range(m_e)
        )
        assert lhs <= c[j], "Dual feasibility failed"
    p_obj = sum(c[j] * x[j] for j in range(n))
    d_obj = sum(y_ub[i] * b_ub[i] for i in range(m_u)) + sum(
        y_eq[k] * b_eq[k] for k in range(m_e)
    )
    assert p_obj == d_obj == obj, f"Exact duality mismatch: {p_obj} vs {d_obj}"
    return x, obj, y_ub, y_eq


def _pivot_float(T, basis, leave, enter):
    piv = T[leave, enter]
    piv_row = T[leave, :] / piv
    col = T[:, enter].copy()
    T -= np.outer(col, piv_row)
    T[leave, :] = piv_row
    # Clamp tiny negative rounding noise in RHS of constraint rows
    rhs = T[:-1, -1]
    rhs[(rhs < 0.0) & (rhs > -1e-12)] = 0.0
    basis[leave] = enter


def _run_simplex_float(T, basis, max_enter_col, max_iters=50000):
    m = T.shape[0] - 1
    rhs_col = T.shape[1] - 1
    tol_rc = 1e-10
    tol_piv = 1e-10
    stalled = 0

    for _ in range(max_iters):
        rc = T[m, :max_enter_col]
        use_bland = stalled >= 30
        if use_bland:
            neg = np.where(rc < -tol_rc)[0]
            if neg.size == 0:
                return True
            enter = int(neg[0])
        else:
            enter = int(np.argmin(rc))
            if rc[enter] >= -tol_rc:
                return True

        col = T[:m, enter]
        elig = np.where(col > tol_piv)[0]
        if elig.size == 0:
            elig = np.where(col > 1e-13)[0]
            if elig.size == 0:
                raise RuntimeError("Float LP is unbounded")

        rhs = np.maximum(T[elig, rhs_col], 0.0)
        ratios = rhs / col[elig]
        min_r = float(np.min(ratios))
        tied = elig[ratios <= min_r + 1e-12]
        if tied.size == 1:
            leave = int(tied[0])
        elif use_bland:
            leave = int(tied[int(np.argmin(basis[tied]))])
        else:
            leave = int(tied[int(np.argmax(col[tied]))])

        prev_obj = float(T[m, rhs_col])
        _pivot_float(T, basis, leave, enter)
        if abs(float(T[m, rhs_col]) - prev_obj) < 1e-13:
            stalled += 1
        else:
            stalled = 0

    raise RuntimeError("Float simplex exceeded max iterations")


def simplex_float(c, A_ub, b_ub, A_eq, b_eq):
    """Fast NumPy two-phase simplex with built-in primal-dual verification."""
    c = np.asarray(c, dtype=np.float64)
    n = c.shape[0]
    A_ub = np.asarray(A_ub, dtype=np.float64).reshape((-1, n)) if len(b_ub) else np.zeros((0, n), dtype=np.float64)
    b_ub = np.asarray(b_ub, dtype=np.float64)
    A_eq = np.asarray(A_eq, dtype=np.float64).reshape((-1, n)) if len(b_eq) else np.zeros((0, n), dtype=np.float64)
    b_eq = np.asarray(b_eq, dtype=np.float64)

    m_u = b_ub.shape[0]
    m_e = b_eq.shape[0]
    m = m_u + m_e

    row_sign = np.ones(m, dtype=np.float64)
    basis = np.full(m, -1, dtype=np.int64)
    art_rows = []
    eq_art_col = np.zeros(m_e, dtype=np.int64)

    for i in range(m_u):
        if b_ub[i] >= 0.0:
            basis[i] = n + i
        else:
            row_sign[i] = -1.0
            art_rows.append((i, False, -1))
    for k in range(m_e):
        if b_eq[k] < 0.0:
            row_sign[m_u + k] = -1.0
        art_rows.append((m_u + k, True, k))

    n_art = len(art_rows)
    n_non_art = n + m_u
    n_tot = n_non_art + n_art

    T = np.zeros((m + 1, n_tot + 1), dtype=np.float64)
    for i in range(m_u):
        s = row_sign[i]
        T[i, :n] = s * A_ub[i]
        T[i, n + i] = s
        T[i, n_tot] = s * b_ub[i]
    for k in range(m_e):
        s = row_sign[m_u + k]
        T[m_u + k, :n] = s * A_eq[k]
        T[m_u + k, n_tot] = s * b_eq[k]
    for a_idx, (r_idx, is_eq, eq_idx) in enumerate(art_rows):
        col = n_non_art + a_idx
        T[r_idx, col] = 1.0
        basis[r_idx] = col
        if is_eq:
            eq_art_col[eq_idx] = col

    # Phase I
    if n_art > 0:
        T[m, n_non_art:n_tot] = 1.0
        for i in range(m):
            if basis[i] >= n_non_art:
                T[m, :] -= T[i, :]
        _run_simplex_float(T, basis, n_tot)
        if -T[m, n_tot] > 1e-7:
            raise RuntimeError(f"Float LP infeasible: Phase I obj = {-T[m, n_tot]}")
        for i in range(m):
            if basis[i] >= n_non_art:
                T[i, n_tot] = 0.0
                j = int(np.argmax(np.abs(T[i, :n_non_art])))
                if abs(T[i, j]) > 1e-9:
                    _pivot_float(T, basis, i, j)
                else:
                    T[i, :n_non_art] = 0.0

    # Phase II
    T[m, :] = 0.0
    T[m, :n] = c
    for i in range(m):
        bi = basis[i]
        if bi < n and T[m, bi] != 0.0:
            T[m, :] -= T[m, bi] * T[i, :]
    _run_simplex_float(T, basis, n_non_art)

    x = np.zeros(n, dtype=np.float64)
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = max(0.0, float(T[i, n_tot]))
    obj = float(-T[m, n_tot])
    y_ub = -T[m, n : n + m_u].copy()
    y_eq = np.array(
        [-row_sign[m_u + k] * T[m, eq_art_col[k]] for k in range(m_e)],
        dtype=np.float64,
    )

    # Independent primal-dual feasibility and optimality check
    if m_u > 0:
        assert float(np.max(A_ub @ x - b_ub)) <= 1e-6, "Float LP primal ub violation"
        assert float(np.max(y_ub)) <= 1e-6, "Float LP dual sign violation"
    if m_e > 0:
        assert float(np.max(np.abs(A_eq @ x - b_eq))) <= 1e-6, "Float LP primal eq violation"
    dual_lhs = np.zeros(n, dtype=np.float64)
    if m_u > 0:
        dual_lhs += A_ub.T @ y_ub
    if m_e > 0:
        dual_lhs += A_eq.T @ y_eq
    assert float(np.min(c - dual_lhs)) >= -1e-6, "Float LP dual feasibility violation"
    p_obj = float(c @ x)
    d_obj = float((y_ub @ b_ub if m_u else 0.0) + (y_eq @ b_eq if m_e else 0.0))
    assert abs(p_obj - d_obj) <= 1e-6, f"Float LP duality gap: {abs(p_obj - d_obj)}"
    return x, p_obj, y_ub, y_eq, d_obj


# ---------------------------------------------------------------------------
# 3. Exact rational LP certifiers for beta, theta, rho_*, eps_crit
# ---------------------------------------------------------------------------

def solve_beta_exact(n: int, d: int, s: int):
    """Exact rational beta(n, d, s) = min_p max_{1<=r<=d} |E_p[q_r]| with primal & dual."""
    Q = {r: [krawtchouk_q(n, r, m) for m in range(s + 1)] for r in range(1, d + 1)}
    c = [Fraction(0)] * (s + 1) + [Fraction(1)]
    A_eq = [[Fraction(1)] * (s + 1) + [Fraction(0)]]
    b_eq = [Fraction(1)]
    A_ub = []
    b_ub = []
    for r in range(1, d + 1):
        A_ub.append(list(Q[r]) + [Fraction(-1)])
        b_ub.append(Fraction(0))
        A_ub.append([-v for v in Q[r]] + [Fraction(-1)])
        b_ub.append(Fraction(0))

    x, _, y_ub, y_eq = simplex_exact_fraction(c, A_ub, b_ub, A_eq, b_eq)
    p = x[: s + 1]
    w = [(-y_ub[2 * (r - 1)]) - (-y_ub[2 * (r - 1) + 1]) for r in range(1, d + 1)]

    assert sum(p) == 1 and all(v >= 0 for v in p)
    assert sum(abs(v) for v in w) <= 1
    beta_primal = max(abs(sum(p[m] * Q[r][m] for m in range(s + 1))) for r in range(1, d + 1))
    beta_dual = min(sum(w[r - 1] * Q[r][m] for r in range(1, d + 1)) for m in range(s + 1))
    assert beta_primal == beta_dual == y_eq[0]
    return beta_primal, p, w


def solve_theta_exact(n: int, d: int, eps: Fraction):
    """Exact rational theta(eps) = min_{p_0 >= 1-eps} max_{1<=r<=d} |E_p[q_r]|."""
    Q = {r: [krawtchouk_q(n, r, w) for w in range(n + 1)] for r in range(1, d + 1)}
    one_minus_eps = Fraction(1) - eps
    c = [Fraction(0)] * (n + 1) + [Fraction(1)]
    A_eq = [[Fraction(1)] * (n + 1) + [Fraction(0)]]
    b_eq = [Fraction(1)]
    A_ub = [[Fraction(-1)] + [Fraction(0)] * (n + 1)]
    b_ub = [-one_minus_eps]
    for r in range(1, d + 1):
        A_ub.append(list(Q[r]) + [Fraction(-1)])
        b_ub.append(Fraction(0))
        A_ub.append([-v for v in Q[r]] + [Fraction(-1)])
        b_ub.append(Fraction(0))

    x, _, y_ub, y_eq = simplex_exact_fraction(c, A_ub, b_ub, A_eq, b_eq)
    p = x[: n + 1]
    mu = -y_ub[0]
    w_vec = [(-y_ub[1 + 2 * (r - 1)]) - (-y_ub[1 + 2 * (r - 1) + 1]) for r in range(1, d + 1)]
    t_val = y_eq[0]

    assert sum(p) == 1 and all(v >= 0 for v in p) and p[0] >= one_minus_eps
    assert mu >= 0 and sum(abs(v) for v in w_vec) <= 1
    vals = [sum(w_vec[r - 1] * Q[r][w] for r in range(1, d + 1)) for w in range(n + 1)]
    assert vals[0] >= t_val + mu and all(vals[w] >= t_val for w in range(1, n + 1))
    theta_primal = max(abs(sum(p[w] * Q[r][w] for w in range(n + 1))) for r in range(1, d + 1))
    theta_dual = t_val + one_minus_eps * mu
    assert theta_primal == theta_dual
    return theta_primal, p, (w_vec, t_val, mu)


def channel_guessing_accuracy(K) -> Fraction:
    """Exact optimal probability of guessing p_r = r_1 r_2 from C under uniform r."""
    p_r = [1, -1, -1, 1]
    C = len(K[0])
    total = Fraction(0)
    for c_idx in range(C):
        prob_pos = sum(Fraction(1, 4) * K[r][c_idx] for r in range(4) if p_r[r] == 1)
        prob_neg = sum(Fraction(1, 4) * K[r][c_idx] for r in range(4) if p_r[r] == -1)
        total += max(prob_pos, prob_neg)
    return total


def solve_rho_star_exact(K):
    """Exact rational rho_*(K) = max{t >= 0 : exists |h|<=1, K h = t p_r}."""
    p_r = [Fraction(1), Fraction(-1), Fraction(-1), Fraction(1)]
    C = len(K[0])
    # Substitute h_c = z_c - 1 with 0 <= z_c <= 2; since sum_c K[r][c] = 1, K h = K z - 1
    c = [Fraction(0)] * C + [Fraction(-1)]
    A_ub = [[Fraction(1) if j == idx else Fraction(0) for j in range(C + 1)] for idx in range(C)]
    b_ub = [Fraction(2)] * C
    A_eq = [list(K[r]) + [-p_r[r]] for r in range(4)]
    b_eq = [Fraction(1)] * 4

    x, _, _, y_eq = simplex_exact_fraction(c, A_ub, b_ub, A_eq, b_eq)
    h_vec = [x[idx] - Fraction(1) for idx in range(C)]
    t_primal = x[C]
    s = sum(y_eq[r] * p_r[r] for r in range(4))
    assert s >= 1
    v_vec = [y_eq[r] / s for r in range(4)]

    assert t_primal >= 0 and all(abs(v) <= 1 for v in h_vec)
    assert all(sum(K[r][idx] * h_vec[idx] for idx in range(C)) == t_primal * p_r[r] for r in range(4))
    assert sum(v_vec[r] * p_r[r] for r in range(4)) == 1
    t_dual = sum(abs(sum(v_vec[r] * K[r][idx] for r in range(4))) for idx in range(C))
    assert t_primal == t_dual
    return t_primal, h_vec, v_vec


def solve_eps_crit_exact(n: int, d: int, rho_star: Fraction):
    """Exact rational imitation threshold from Section 10.2 LP."""
    Q = {r: [krawtchouk_q(n, r, w) for w in range(n + 1)] for r in range(1, d + 1)}
    c = [Fraction(-1)] + [Fraction(0)] * n
    A_eq = [[Fraction(1)] * (n + 1)]
    b_eq = [Fraction(1)]
    A_ub = []
    b_ub = []
    for r in range(1, d + 1):
        A_ub.append(list(Q[r]))
        b_ub.append(rho_star)
        A_ub.append([-v for v in Q[r]])
        b_ub.append(rho_star)

    p, _, y_ub, y_eq = simplex_exact_fraction(c, A_ub, b_ub, A_eq, b_eq)
    c_vec = [(-y_ub[2 * (r - 1)]) - (-y_ub[2 * (r - 1) + 1]) for r in range(1, d + 1)]
    t_val = -y_eq[0]

    assert sum(p) == 1 and all(v >= 0 for v in p)
    assert all(abs(sum(p[w] * Q[r][w] for w in range(n + 1))) <= rho_star for r in range(1, d + 1))
    for w in range(n + 1):
        lhs = t_val + sum(c_vec[r - 1] * Q[r][w] for r in range(1, d + 1))
        assert lhs >= (Fraction(1) if w == 0 else Fraction(0))
    p0_dual = t_val + rho_star * sum(abs(v) for v in c_vec)
    assert p[0] == p0_dual
    return Fraction(1) - p[0], p, (c_vec, t_val)


# ---------------------------------------------------------------------------
# 4. Binomial Neyman-Pearson power (exact rational & 80-digit certified)
# ---------------------------------------------------------------------------

def binom_np_power_exact(T: int, p0: Fraction, p1: Fraction, alpha: Fraction) -> Fraction:
    """Exact rational power of optimal level-alpha test of Bin(T, p0) vs Bin(T, p1)."""
    assert Fraction(0) < p0 < p1 < Fraction(1)
    a0, b0 = p0.numerator, p0.denominator
    a1, b1 = p1.numerator, p1.denominator
    q0, q1 = b0 - a0, b1 - a1
    denom0 = b0 ** T
    denom1 = b1 ** T
    alpha_num, alpha_den = alpha.numerator, alpha.denominator

    tail0_gt = 0
    k = None
    gamma = None
    for j in range(T, -1, -1):
        w0 = math.comb(T, j) * pow(a0, j) * pow(q0, T - j)
        if (tail0_gt + w0) * alpha_den >= alpha_num * denom0:
            k = j
            gamma = Fraction(alpha_num * denom0 - tail0_gt * alpha_den, alpha_den * w0)
            break
        tail0_gt += w0
    assert k is not None and Fraction(0) <= gamma <= Fraction(1)

    tail1_gt = sum(math.comb(T, j) * pow(a1, j) * pow(q1, T - j) for j in range(k + 1, T + 1))
    w1_k = math.comb(T, k) * pow(a1, k) * pow(q1, T - k)
    return Fraction(tail1_gt, denom1) + gamma * Fraction(w1_k, denom1)


def find_min_T_exact(p0: Fraction, p1: Fraction, alpha: Fraction, target_power: Fraction):
    """Find exact minimum T achieving target_power using exact rational arithmetic."""
    if binom_np_power_exact(1, p0, p1, alpha) >= target_power:
        return 1, Fraction(0), binom_np_power_exact(1, p0, p1, alpha)
    lo, hi = 1, 1
    while binom_np_power_exact(hi, p0, p1, alpha) < target_power:
        lo = hi
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if binom_np_power_exact(mid, p0, p1, alpha) >= target_power:
            hi = mid
        else:
            lo = mid
    p_prev = binom_np_power_exact(hi - 1, p0, p1, alpha)
    p_curr = binom_np_power_exact(hi, p0, p1, alpha)
    assert p_prev < target_power <= p_curr
    return hi, p_prev, p_curr


def normal_sf(z: float) -> float:
    return 0.5 * math.erfc(z / math.sqrt(2.0))


def normal_isf(alpha: float) -> float:
    lo, hi = -10.0, 10.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if normal_sf(mid) > alpha:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def binom_np_power_normal_approx(T: int, p0: float, p1: float, alpha: float) -> float:
    z_a = normal_isf(alpha)
    sd0 = math.sqrt(T * p0 * (1.0 - p0))
    sd1 = math.sqrt(T * p1 * (1.0 - p1))
    thresh = T * p0 + z_a * sd0
    return normal_sf((thresh - T * p1) / sd1)


def binom_tail_certified(T: int, p_frac: Fraction, k: int):
    """
    Self-certified high-precision computation of (pmf(k), P(K > k), err_bound)
    at 80 decimal digits. Verifies L + U == 1 to < 1e-45 with geometric tail bounds.
    """
    a = p_frac.numerator
    b = p_frac.denominator
    ba = b - a
    with mpmath.workdps(95):
        p_mp = mpmath.mpf(a) / mpmath.mpf(b)
        q_mp = mpmath.mpf(ba) / mpmath.mpf(b)
        log_pmf = (
            mpmath.loggamma(T + 1)
            - mpmath.loggamma(k + 1)
            - mpmath.loggamma(T - k + 1)
            + k * mpmath.log(p_mp)
            + (T - k) * mpmath.log(q_mp)
        )
        pmf_k_str = mpmath.nstr(mpmath.exp(log_pmf), 80)

    with localcontext() as ctx:
        ctx.prec = 80
        a_d = Decimal(a)
        ba_d = Decimal(ba)
        cutoff = Decimal("1e-60")
        pmf_k = Decimal(pmf_k_str)

        U = Decimal(0)
        cur = pmf_k
        err_U = Decimal(0)
        for j in range(k, T):
            ratio = (Decimal(T - j) * a_d) / (Decimal(j + 1) * ba_d)
            cur = cur * ratio
            U += cur
            if ratio < 1 and cur < cutoff:
                if j + 1 < T:
                    next_ratio = (Decimal(T - (j + 1)) * a_d) / (Decimal(j + 2) * ba_d)
                    err_U = cur * next_ratio / (Decimal(1) - next_ratio)
                break

        L = pmf_k
        cur = pmf_k
        err_L = Decimal(0)
        for j in range(k, 0, -1):
            ratio = (Decimal(j) * ba_d) / (Decimal(T - j + 1) * a_d)
            cur = cur * ratio
            L += cur
            if ratio < 1 and cur < cutoff:
                if j - 1 > 0:
                    next_ratio = (Decimal(j - 1) * ba_d) / (Decimal(T - (j - 1) + 1) * a_d)
                    err_L = cur * next_ratio / (Decimal(1) - next_ratio)
                break

        norm_err = abs(L + U - Decimal(1))
        total_err = norm_err + err_U + err_L
        if total_err > Decimal("1e-45"):
            raise RuntimeError(f"Binomial normalization check failed at T={T}, k={k}: err={total_err}")
        return pmf_k, U, total_err


def binom_np_power_certified(T: int, p0: Fraction, p1: Fraction, alpha: Fraction):
    """Return (power_decimal, err_bound, k) certified to >35 decimal digits."""
    with localcontext() as ctx:
        ctx.prec = 80
        alpha_d = Decimal(alpha.numerator) / Decimal(alpha.denominator)
        p0_f = float(p0)
        k_init = int(round(T * p0_f + normal_isf(float(alpha)) * math.sqrt(T * p0_f * (1.0 - p0_f))))
        k = max(0, min(T, k_init))
        while True:
            pmf0, sf0, err0 = binom_tail_certified(T, p0, k)
            if sf0 > alpha_d:
                k += 1
            elif sf0 + pmf0 < alpha_d:
                k -= 1
            else:
                break
        assert sf0 - err0 <= alpha_d <= sf0 + pmf0 + err0
        gamma = (alpha_d - sf0) / pmf0
        err_gamma = (err0 + abs(gamma) * err0) / pmf0

        pmf1, sf1, err1 = binom_tail_certified(T, p1, k)
        power = sf1 + gamma * pmf1
        err_power = err1 + err_gamma * pmf1 + abs(gamma) * err1 + Decimal("1e-45")
        return power, err_power, k


def find_min_T_large_certified(p0: Fraction, p1: Fraction, alpha: Fraction, target_power: Fraction):
    """Independent binary search + 80-digit self-certified verification of T_min-1 and T_min."""
    p0_f, p1_f, a_f, tgt_f = float(p0), float(p1), float(alpha), float(target_power)
    lo, hi = 1, 1024
    while binom_np_power_normal_approx(hi, p0_f, p1_f, a_f) < tgt_f:
        lo = hi
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if binom_np_power_normal_approx(mid, p0_f, p1_f, a_f) >= tgt_f:
            hi = mid
        else:
            lo = mid

    with localcontext() as ctx:
        ctx.prec = 80
        tgt_d = Decimal(target_power.numerator) / Decimal(target_power.denominator)
        T = hi
        while True:
            pow_T, err_T, _ = binom_np_power_certified(T, p0, p1, alpha)
            if pow_T + err_T < tgt_d:
                T += 1
                continue
            pow_prev, err_prev, _ = binom_np_power_certified(T - 1, p0, p1, alpha)
            if pow_prev - err_prev >= tgt_d:
                T -= 1
                continue
            assert pow_prev + err_prev < tgt_d <= pow_T - err_T
            return T, pow_prev, err_prev, pow_T, err_T


# ---------------------------------------------------------------------------
# 5. Theorem 10 observation-tree LPs (T=1 direct & T=2 exact Benders + full DP)
# ---------------------------------------------------------------------------

def build_channel_kernels(K, n: int, d: int, eps: Fraction):
    actions = list(range(1, d + 1))
    n_act = len(actions)
    obs_list = [(r_idx, z) for r_idx in range(4) for z in (1, -1)]
    n_obs = len(obs_list)
    p_r = [1, -1, -1, 1]
    C = len(K[0])

    q_vertices = list(itertools.product((-1, 1), repeat=C))
    n_q = len(q_vertices)
    P0 = np.zeros((n_q, n_obs), dtype=np.float64)
    for qi, q in enumerate(q_vertices):
        for oi, (r_idx, z) in enumerate(obs_list):
            mean_h = sum(float(K[r_idx][c_idx]) * q[c_idx] for c_idx in range(C))
            P0[qi, oi] = (1.0 + z * p_r[r_idx] * mean_h) / 8.0

    Q = {r: [krawtchouk_q(n, r, w) for w in range(n + 1)] for r in actions}
    P1 = np.zeros((n + 1, n_act, n_obs), dtype=np.float64)
    for w in range(n + 1):
        for ai, a in enumerate(actions):
            g_a = float((Fraction(1) - eps) + eps * Q[a][w])
            for oi, (_, z) in enumerate(obs_list):
                P1[w, ai, oi] = (1.0 + z * g_a) / 8.0

    return P0, P1


def solve_tree_lp_T1(P0, P1, alpha_float: float):
    """
    Solve the exact Theorem 10 LP at T=1 and return:
      - x_a (shape n_act), ell (shape (n_act, n_obs))
      - power_dp, false_alarm_dp (via independent backward DP)
      - dual_upper_bound, duality_gap
      - global Benders facet (mu, lam) certified by the T=1 LP dual:
          v <= mu * x + lam * u  for all (x, u, v) in the T=1 feasible cone.
    """
    n_q, n_obs = P0.shape
    n_w, n_act, _ = P1.shape

    # Vars: [x_a (n_act), ell_{a,o} (n_act*n_obs), u_a (n_act), v (1)] >= 0
    off_ell = n_act
    off_u = n_act + n_act * n_obs
    idx_v = off_u + n_act
    n_vars = idx_v + 1

    c = np.zeros(n_vars, dtype=np.float64)
    c[idx_v] = -1.0

    A_eq = np.zeros((1, n_vars), dtype=np.float64)
    A_eq[0, :n_act] = 1.0
    b_eq = np.array([1.0], dtype=np.float64)

    n_ub = n_act * n_obs + n_act * n_q + n_w + 1
    A_ub = np.zeros((n_ub, n_vars), dtype=np.float64)
    b_ub = np.zeros(n_ub, dtype=np.float64)
    row = 0

    # 1) ell_{a,o} - x_a <= 0
    for ai in range(n_act):
        for oi in range(n_obs):
            A_ub[row, off_ell + ai * n_obs + oi] = 1.0
            A_ub[row, ai] = -1.0
            row += 1

    # 2) sum_o P0[qi, oi] * ell_{a,o} - u_a <= 0
    for ai in range(n_act):
        for qi in range(n_q):
            A_ub[row, off_ell + ai * n_obs : off_ell + (ai + 1) * n_obs] = P0[qi]
            A_ub[row, off_u + ai] = -1.0
            row += 1

    # 3) v - sum_{a,o} P1[w, a, o] * ell_{a,o} <= 0
    for w in range(n_w):
        A_ub[row, idx_v] = 1.0
        A_ub[row, off_ell : off_ell + n_act * n_obs] = -P1[w].ravel()
        row += 1

    # 4) sum_a u_a <= alpha_float
    alpha_row = row
    A_ub[alpha_row, off_u : off_u + n_act] = 1.0
    b_ub[alpha_row] = alpha_float
    row += 1
    assert row == n_ub

    x_sol, p_obj, y_ub, y_eq, d_obj = simplex_float(c, A_ub, b_ub, A_eq, b_eq)

    x_a = x_sol[:n_act].copy()
    ell = x_sol[off_ell : off_ell + n_act * n_obs].reshape((n_act, n_obs)).copy()

    # Independent primal DP check on the depth-1 tree
    assert abs(float(np.sum(x_a)) - 1.0) <= 1e-8
    assert float(np.min(x_a)) >= -1e-9
    assert float(np.min(ell)) >= -1e-9
    assert float(np.max(ell - x_a[:, None])) <= 1e-8

    u_dp = sum(float(np.max(P0 @ ell[ai])) for ai in range(n_act))
    v_dp = float(np.min(np.tensordot(P1, ell, axes=([1, 2], [0, 1]))))
    dual_power = -d_obj

    # Global Benders cut v <= mu * x + lam * u (certified by dual feasibility)
    mu = float(-y_eq[0])
    lam = float(-y_ub[alpha_row])
    assert lam >= -1e-9
    lam = max(0.0, lam)
    assert abs((mu + lam * alpha_float) - dual_power) <= 1e-6
    assert u_dp <= alpha_float + 1e-7
    assert abs(dual_power - v_dp) <= 1e-6

    return {
        "x_a": x_a,
        "ell": ell,
        "power_dp": v_dp,
        "false_alarm_dp": u_dp,
        "dual_upper_bound": dual_power,
        "duality_gap": abs(dual_power - v_dp),
        "facet": (mu, lam),
    }


def solve_tree_lp_T2(P0, P1, alpha_float: float):
    """
    Solve the exact depth-2 Theorem 10 LP via Benders cone projection:
      - Master LP enforces all depth-0 Theorem 10 constraints plus dual-certified
        valid facet cuts v_h <= mu * x_{a1} + lam * u_h for each depth-1 subtree h.
      - Upon convergence, reconstructs the explicit adaptive strategy on all
        (n_act * n_obs)^2 = 1,600 leaves and verifies:
          1) Independent full-tree backward DP gives U_dp <= alpha and V_dp.
          2) Master dual objective gives rigorous upper bound V_dual >= OPT(T=2).
          3) V_dual - V_dp <= 1e-6 (sandwiches exact OPT(T=2)).
    """
    n_q, n_obs = P0.shape
    n_w, n_act, _ = P1.shape
    n_d1 = n_act * n_obs  # 40 depth-1 nodes

    # Seed with trivial cut v <= x and exact right-slope cut near alpha=0
    seed_t1 = solve_tree_lp_T1(P0, P1, 1e-6)
    cuts = [(1.0, 0.0), seed_t1["facet"]]

    # Master vars: [x1 (n_act), u_h (n_d1), v_h (n_d1), u_a1 (n_act), v_root (1)] >= 0
    off_uh = n_act
    off_vh = off_uh + n_d1
    off_ua = off_vh + n_d1
    idx_vr = off_ua + n_act
    n_vars = idx_vr + 1

    c = np.zeros(n_vars, dtype=np.float64)
    c[idx_vr] = -1.0

    A_eq = np.zeros((1, n_vars), dtype=np.float64)
    A_eq[0, :n_act] = 1.0
    b_eq = np.array([1.0], dtype=np.float64)

    t1_cache = {}

    def query_t1(a_val: float):
        key = round(a_val, 10)
        if key not in t1_cache:
            t1_cache[key] = solve_tree_lp_T1(P0, P1, a_val)
        return t1_cache[key]

    x1_sol = None
    uh_sol = None
    vh_sol = None
    master_dual_power = None

    for _it in range(30):
        n_ub = n_act * n_q + 1 + n_w + len(cuts) * n_d1
        A_ub = np.zeros((n_ub, n_vars), dtype=np.float64)
        b_ub = np.zeros(n_ub, dtype=np.float64)
        row = 0

        # 1) sum_{o1} P0[qi, o1] u_{(a1, o1)} - u_{a1} <= 0
        for a1 in range(n_act):
            for qi in range(n_q):
                A_ub[row, off_uh + a1 * n_obs : off_uh + (a1 + 1) * n_obs] = P0[qi]
                A_ub[row, off_ua + a1] = -1.0
                row += 1

        # 2) sum_{a1} u_{a1} <= alpha_float
        A_ub[row, off_ua : off_ua + n_act] = 1.0
        b_ub[row] = alpha_float
        row += 1

        # 3) v_root - sum_{a1, o1} P1[w, a1, o1] v_{(a1, o1)} <= 0
        for w in range(n_w):
            A_ub[row, idx_vr] = 1.0
            A_ub[row, off_vh : off_vh + n_d1] = -P1[w].ravel()
            row += 1

        # 4) Global dual-certified facet cuts: v_h - mu * x_{a1} - lam * u_h <= 0
        for mu, lam in cuts:
            for a1 in range(n_act):
                for o1 in range(n_obs):
                    h_idx = a1 * n_obs + o1
                    A_ub[row, off_vh + h_idx] = 1.0
                    A_ub[row, a1] = -mu
                    A_ub[row, off_uh + h_idx] = -lam
                    row += 1
        assert row == n_ub

        sol, _, _, _, d_obj = simplex_float(c, A_ub, b_ub, A_eq, b_eq)
        master_dual_power = -d_obj
        x1_sol = sol[:n_act].copy()
        uh_sol = sol[off_uh : off_uh + n_d1].reshape((n_act, n_obs)).copy()
        vh_sol = sol[off_vh : off_vh + n_d1].reshape((n_act, n_obs)).copy()

        # Check all depth-1 nodes against the exact T=1 subproblem
        new_cuts = []
        max_viol = 0.0
        for a1 in range(n_act):
            if x1_sol[a1] <= 1e-11:
                continue
            for o1 in range(n_obs):
                a_h = min(1.0, max(0.0, float(uh_sol[a1, o1] / x1_sol[a1])))
                probe = max(a_h, 1e-6)
                res_sub = query_t1(probe)
                mu_s, lam_s = res_sub["facet"]
                rhs_bound = mu_s * x1_sol[a1] + lam_s * uh_sol[a1, o1]
                viol = float(vh_sol[a1, o1] - rhs_bound)
                if viol > max_viol:
                    max_viol = viol
                if viol > 1e-8:
                    if not any(abs(m0 - mu_s) < 1e-7 and abs(l0 - lam_s) < 1e-7 for m0, l0 in cuts + new_cuts):
                        new_cuts.append((mu_s, lam_s))

        if max_viol <= 1e-8 or not new_cuts:
            break
        cuts.extend(new_cuts)

    # Reconstruct full explicit depth-2 test on all (n_act * n_obs)^2 = 1,600 leaves
    x2 = np.zeros((n_act, n_obs, n_act), dtype=np.float64)
    ell2 = np.zeros((n_act, n_obs, n_act, n_obs), dtype=np.float64)
    for a1 in range(n_act):
        if x1_sol[a1] <= 1e-11:
            continue
        for o1 in range(n_obs):
            a_h = min(1.0, max(0.0, float(uh_sol[a1, o1] / x1_sol[a1])))
            if a_h <= 1e-12:
                x2[a1, o1, 0] = x1_sol[a1]
            else:
                sub = query_t1(a_h)
                x2[a1, o1, :] = x1_sol[a1] * sub["x_a"]
                ell2[a1, o1, :, :] = x1_sol[a1] * sub["ell"]

    # Independent primal feasibility & full-tree backward DP on all 1,600 leaves
    assert abs(float(np.sum(x1_sol)) - 1.0) <= 1e-8
    assert float(np.min(x1_sol)) >= -1e-9
    for a1 in range(n_act):
        for o1 in range(n_obs):
            assert abs(float(np.sum(x2[a1, o1])) - float(x1_sol[a1])) <= 1e-8
            assert float(np.min(x2[a1, o1])) >= -1e-9
            assert float(np.min(ell2[a1, o1])) >= -1e-9
            assert float(np.max(ell2[a1, o1] - x2[a1, o1, :, None])) <= 1e-8

    # Depth 1 -> Depth 0 backward DP
    U_d1 = np.zeros((n_act, n_obs), dtype=np.float64)
    V_d1 = np.zeros((n_act, n_obs), dtype=np.float64)
    for a1 in range(n_act):
        for o1 in range(n_obs):
            U_d1[a1, o1] = sum(float(np.max(P0 @ ell2[a1, o1, a2])) for a2 in range(n_act))
            V_d1[a1, o1] = float(np.min(np.tensordot(P1, ell2[a1, o1], axes=([1, 2], [0, 1]))))

    U_root = sum(float(np.max(P0 @ U_d1[a1])) for a1 in range(n_act))
    V_root = float(np.min(np.tensordot(P1, V_d1, axes=([1, 2], [0, 1]))))

    assert U_root <= alpha_float + 1e-7, f"T=2 full-tree FA violation: {U_root}"
    assert master_dual_power + 1e-7 >= V_root, "Dual upper bound below primal DP"
    assert master_dual_power - V_root <= 1e-6, f"T=2 duality gap too large: {master_dual_power - V_root}"

    return {
        "power_dp": V_root,
        "false_alarm_dp": U_root,
        "dual_upper_bound": master_dual_power,
        "duality_gap": abs(master_dual_power - V_root),
        "n_facets": len(cuts),
    }


# ---------------------------------------------------------------------------
# 6. Main verification routine + negative controls
# ---------------------------------------------------------------------------

def main():
    failures = []
    alpha = Fraction(1, 20)          # 5% false-alarm level
    target_power = Fraction(19, 20)  # 95% power
    eps = Fraction(3, 10)            # 30% mask-change probability

    print("=== 0. Raw Definitions Check ===")
    kr_ok = verify_krawtchouk_bruteforce(9)
    hp_ok = verify_hyperplane_construction(9, 5)
    print(f"Krawtchouk brute-force identity on all 2^9=512 masks: {kr_ok}")
    print(f"Theorem 7 hyperplane construction for (n=9,d=5,s=8):  {hp_ok}")
    if not kr_ok:
        failures.append("Krawtchouk brute-force identity failed")
    if not hp_ok:
        failures.append("Theorem 7 hyperplane construction failed")

    # -----------------------------------------------------------------------
    # Part 1: Single-read (9,5,7) and (9,5,8), plus shared-mask (9,9,8)
    # -----------------------------------------------------------------------
    print("\n=== 1. Single-Read Protocol at (n,d)=(9,5) ===")
    beta_957, _, _ = solve_beta_exact(9, 5, 7)
    beta_958, _, _ = solve_beta_exact(9, 5, 8)
    beta_998, _, _ = solve_beta_exact(9, 9, 8)
    print(f"Exact certified beta(9,5,7) = {beta_957} (primal=dual exact over Q)")
    print(f"Exact certified beta(9,5,8) = {beta_958} (exact imitation possible: {beta_958 == 0})")
    print(f"Exact certified beta(9,9,8) = {beta_998} (shared-mask order-9 breaks imitation: {beta_998 > 0})")

    if beta_958 != 0:
        failures.append(f"Expected beta(9,5,8)=0, got {beta_958}")
    if beta_957 <= 0:
        failures.append(f"Expected beta(9,5,7)>0, got {beta_957}")
    if beta_998 <= 0:
        failures.append(f"Expected beta(9,9,8)>0 for shared-mask order 9, got {beta_998}")

    p0_single = Fraction(1, 2)
    p1_single = (Fraction(1) + beta_957) / 2
    T_957, pow_prev_957, err_prev_957, pow_curr_957, err_curr_957 = find_min_T_large_certified(
        p0_single, p1_single, alpha, target_power
    )
    print(f"Certified T_min for (9,5,7) [p0={p0_single}, p1={p1_single}]: {T_957:,}")
    print(f"  Power({T_957 - 1:,}) = {pow_prev_957:.16f} +/- {err_prev_957:.2e}")
    print(f"  Power({T_957:,}) = {pow_curr_957:.16f} +/- {err_curr_957:.2e}")
    if T_957 != 4_418_917:
        failures.append(f"Single-read (9,5,7) T_min mismatch: got {T_957}, claimed 4418917")

    # -----------------------------------------------------------------------
    # Part 2: Probabilistic mask persistence (eps=0.30) & hints (eta=0, 0.5)
    # -----------------------------------------------------------------------
    print("\n=== 2. Repeated-Set Protocol at (9,5,8), eps=30% ===")
    theta_fix = max(Fraction(0), Fraction(1) - 2 * eps)
    theta_rand, _, _ = solve_theta_exact(9, 5, eps)
    p1_fix = (Fraction(1) + theta_fix) / 2
    p1_rand = (Fraction(1) + theta_rand) / 2
    print(f"theta_fix(30%)  = {theta_fix}  -> p1_fix  = {p1_fix}")
    print(f"theta_rand(30%) = {theta_rand} -> p1_rand = {p1_rand} (exact primal=dual over Q)")

    p0_eta0 = Fraction(1, 2)
    p0_eta05 = (Fraction(1) + Fraction(1, 2) ** 2) / 2

    T_fix_0, pf0_prev, pf0_curr = find_min_T_exact(p0_eta0, p1_fix, alpha, target_power)
    T_rand_0, pr0_prev, pr0_curr = find_min_T_exact(p0_eta0, p1_rand, alpha, target_power)
    T_fix_05, pf5_prev, pf5_curr = find_min_T_exact(p0_eta05, p1_fix, alpha, target_power)
    T_rand_05, pr5_prev, pr5_curr = find_min_T_exact(p0_eta05, p1_rand, alpha, target_power)

    print(f"eta=0,   fixed set:  T_min={T_fix_0}  (power({T_fix_0-1})={float(pf0_prev):.6%}, power({T_fix_0})={float(pf0_curr):.6%})")
    print(f"eta=0,   random set: T_min={T_rand_0}  (power({T_rand_0-1})={float(pr0_prev):.6%}, power({T_rand_0})={float(pr0_curr):.6%})")
    print(f"eta=0.5, fixed set:  T_min={T_fix_05} (power({T_fix_05-1})={float(pf5_prev):.6%}, power({T_fix_05})={float(pf5_curr):.6%})")
    print(f"eta=0.5, random set: T_min={T_rand_05}  (power({T_rand_05-1})={float(pr5_prev):.6%}, power({T_rand_05})={float(pr5_curr):.6%})")

    for label, got, claimed in [
        ("fixed, eta=0", T_fix_0, 64),
        ("random, eta=0", T_rand_0, 18),
        ("fixed, eta=0.5", T_fix_05, 429),
        ("random, eta=0.5", T_rand_05, 41),
    ]:
        if got != claimed:
            failures.append(f"Block count mismatch ({label}): got {got}, claimed {claimed}")

    # -----------------------------------------------------------------------
    # Part 3: Arbitrary finite joint hint channels K_1, K_2, K_3 & Tree LPs
    # -----------------------------------------------------------------------
    print("\n=== 3. Arbitrary Finite Joint Hint Channels K_1, K_2, K_3 ===")
    # Rows ordered: (+,+), (+,-), (-,+), (-,-); columns ordered: +, -, *
    K1 = [
        [Fraction(1, 2), Fraction(0), Fraction(1, 2)],
        [Fraction(0), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(0), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 2), Fraction(0), Fraction(1, 2)],
    ]
    K2 = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    K3 = [
        [Fraction(2, 3), Fraction(0), Fraction(1, 3)],
        [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)],
        [Fraction(0), Fraction(2, 3), Fraction(1, 3)],
        [Fraction(2, 3), Fraction(0), Fraction(1, 3)],
    ]

    chan_results = {}
    for name, K in [("K1", K1), ("K2", K2), ("K3", K3)]:
        acc = channel_guessing_accuracy(K)
        rho_s, _, _ = solve_rho_star_exact(K)
        eps_c, _, _ = solve_eps_crit_exact(9, 5, rho_s)
        P0, P1 = build_channel_kernels(K, 9, 5, eps)
        lp_t1 = solve_tree_lp_T1(P0, P1, float(alpha))
        lp_t2 = solve_tree_lp_T2(P0, P1, float(alpha))
        chan_results[name] = {
            "acc": acc,
            "rho_star": rho_s,
            "eps_crit": eps_c,
            "T1": lp_t1,
            "T2": lp_t2,
        }
        print(
            f"{name}: acc={acc} ({float(acc)*100:.3f}%), rho_*={rho_s}, "
            f"eps_crit={eps_c} ({float(eps_c)*100:.3f}%), "
            f"TreeLP T=1: {lp_t1['power_dp']*100:.4f}% (gap={lp_t1['duality_gap']:.1e}), "
            f"T=2: {lp_t2['power_dp']*100:.4f}% (gap={lp_t2['duality_gap']:.1e}, facets={lp_t2['n_facets']})"
        )

    for name in ("K1", "K2", "K3"):
        if chan_results[name]["acc"] != Fraction(3, 4):
            failures.append(f"{name} guessing accuracy mismatch: {chan_results[name]['acc']}")
    if chan_results["K1"]["eps_crit"] != Fraction(79, 160):
        failures.append(f"K1 imitation threshold mismatch: {chan_results['K1']['eps_crit']}")
    if chan_results["K2"]["eps_crit"] != Fraction(79, 80):
        failures.append(f"K2 imitation threshold mismatch: {chan_results['K2']['eps_crit']}")
    if chan_results["K3"]["eps_crit"] != Fraction(79, 80):
        failures.append(f"K3 imitation threshold mismatch: {chan_results['K3']['eps_crit']}")

    diff_t1 = abs(chan_results["K2"]["T1"]["power_dp"] - chan_results["K3"]["T1"]["power_dp"])
    diff_t2 = abs(chan_results["K2"]["T2"]["power_dp"] - chan_results["K3"]["T2"]["power_dp"])
    if not (diff_t1 > 0.01 and diff_t2 > 0.04):
        failures.append(f"K2 vs K3 finite-sample powers failed to separate: dT1={diff_t1}, dT2={diff_t2}")

    # Cross-check against Section 11.2 closed-form expressions
    p_live = p1_rand
    expected_tree_powers = {
        ("K1", "T1"): float(alpha * (Fraction(4, 3) * p_live)),
        ("K1", "T2"): float(alpha * (Fraction(4, 3) * p_live) ** 2),
        ("K2", "T1"): float(alpha * (2 * p_live)),
        ("K2", "T2"): float(alpha * (2 * p_live) ** 2),
        ("K3", "T1"): float(alpha * (p_live + Fraction(1, 2))),
        ("K3", "T2"): float(alpha * (p_live + Fraction(1, 2)) ** 2),
    }
    for (cname, tkey), exp_val in expected_tree_powers.items():
        got_val = chan_results[cname][tkey]["power_dp"]
        if abs(got_val - exp_val) > 1e-6:
            failures.append(f"Tree LP mismatch for {cname} {tkey}: got {got_val}, expected {exp_val}")

    # -----------------------------------------------------------------------
    # Part 4: Negative Controls (ALL must be REJECTED by the same checkers)
    # -----------------------------------------------------------------------
    print("\n=== 4. Negative Controls (all must be REJECTED) ===")
    controls = {}

    # NC1: Shifted pair count T = 4,418,916 must NOT achieve 95% power
    with localcontext() as ctx:
        ctx.prec = 80
        tgt_d = Decimal(19) / Decimal(20)
        nc1_accepted = (pow_prev_957 - err_prev_957) >= tgt_d
    controls["NC1_shifted_T_4418916"] = "ACCEPTED" if nc1_accepted else "REJECTED"

    # NC2: Shifted radius s = 7 must NOT permit exact imitation (beta == 0)
    controls["NC2_shifted_radius_s7_exact_imitation"] = "ACCEPTED" if (beta_957 == 0) else "REJECTED"

    # NC3: Shifted block counts (63, 17, 428, 40) must NOT achieve 95% power
    nc3_powers = [
        binom_np_power_exact(63, p0_eta0, p1_fix, alpha),
        binom_np_power_exact(17, p0_eta0, p1_rand, alpha),
        binom_np_power_exact(428, p0_eta05, p1_fix, alpha),
        binom_np_power_exact(40, p0_eta05, p1_rand, alpha),
    ]
    controls["NC3_shifted_blocks_63_17_428_40"] = "ACCEPTED" if any(pw >= target_power for pw in nc3_powers) else "REJECTED"

    # NC4: Corrupted channel K3_bad (replace (+,-) row with [0, 2/3, 1/3])
    K3_bad = [
        [Fraction(2, 3), Fraction(0), Fraction(1, 3)],
        [Fraction(0), Fraction(2, 3), Fraction(1, 3)],
        [Fraction(0), Fraction(2, 3), Fraction(1, 3)],
        [Fraction(2, 3), Fraction(0), Fraction(1, 3)],
    ]
    acc_bad = channel_guessing_accuracy(K3_bad)
    rho_bad, _, _ = solve_rho_star_exact(K3_bad)
    eps_bad, _, _ = solve_eps_crit_exact(9, 5, rho_bad)
    nc4_accepted = (acc_bad == Fraction(3, 4)) and (eps_bad == Fraction(79, 80))
    controls["NC4_corrupted_K3_threshold"] = "ACCEPTED" if nc4_accepted else "REJECTED"

    # NC5: False hypothesis that K2 and K3 have equal T=1 power (within 1e-4)
    controls["NC5_false_equal_power_K2_K3"] = "ACCEPTED" if (diff_t1 < 1e-4) else "REJECTED"

    for k_name, verdict in controls.items():
        print(f"  {k_name}: {verdict}")
    print(f"  (Corrupted K3_bad details: acc={acc_bad}, rho_*={rho_bad}, eps_crit={eps_bad})")

    all_controls_rejected = all(v == "REJECTED" for v in controls.values())
    control_status = "REJECTED" if all_controls_rejected else "ACCEPTED"
    result_status = "HOLDS" if (not failures and all_controls_rejected) else "FAILS"

    if failures:
        print("\nFAILURES DETECTED:")
        for msg in failures:
            print("  -", msg)

    summary = {
        "result": result_status,
        "checked": (
            "Brute-force Krawtchouk identity on all 2^9 masks and Theorem 7 hyperplane construction; "
            "exact rational primal-dual simplex LPs over Q for beta(9,5,7), beta(9,5,8), beta(9,9,8), "
            "theta(0.30), rho_*(K1..K3), and eps_crit(K1..K3); 80-digit self-certified binomial power "
            "for T=4418916/4418917; exact rational binomial block counts at (9,5,8) eps=0.30 for eta=0 "
            "and eta=0.5; Theorem 10 observation-tree LPs at T=1 and T=2 (full-tree backward DP over "
            "all 40/1600 leaves + dual-certified upper bounds) for K1, K2, K3; 5 negative controls."
        ),
        "not_checked": (
            "General asymptotic scaling theorems (Theorem 4 for fixed d as n->infinity), "
            "critical radii for general 1<=d<=n, and non-finite-alphabet hint channels."
        ),
        "control": control_status,
        "numbers": (
            f"beta(9,5,7)={beta_957}, beta(9,5,8)={beta_958}, beta(9,9,8)={beta_998}, "
            f"T_min(9,5,7)={T_957} [P(T-1)={pow_prev_957:.14f}, P(T)={pow_curr_957:.14f}]; "
            f"theta_rand(0.30)={theta_rand}, blocks(eta=0: fix={T_fix_0}, rand={T_rand_0}; "
            f"eta=0.5: fix={T_fix_05}, rand={T_rand_05}); "
            f"acc(K1,K2,K3)=({chan_results['K1']['acc']},{chan_results['K2']['acc']},{chan_results['K3']['acc']}), "
            f"eps_crit(K1,K2,K3)=({float(chan_results['K1']['eps_crit'])*100:.3f}%,"
            f"{float(chan_results['K2']['eps_crit'])*100:.3f}%,"
            f"{float(chan_results['K3']['eps_crit'])*100:.3f}%), "
            f"TreeLP_T1(K1,K2,K3)=({chan_results['K1']['T1']['power_dp']*100:.2f}%,"
            f"{chan_results['K2']['T1']['power_dp']*100:.2f}%,"
            f"{chan_results['K3']['T1']['power_dp']*100:.2f}%), "
            f"TreeLP_T2(K1,K2,K3)=({chan_results['K1']['T2']['power_dp']*100:.2f}%,"
            f"{chan_results['K2']['T2']['power_dp']*100:.2f}%,"
            f"{chan_results['K3']['T2']['power_dp']*100:.2f}%)"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
