#!/usr/bin/env python3
"""
Independent primal verification of the seven explicit finite fewnomial lower bounds:
    B(2, 3) >= 14, B(2, 4) >= 17, B(2, 5) >= 23, B(2, 6) >= 30,
    B(3, 4) >= 36, B(3, 5) >= 57, B(3, 6) >= 87.

For each (n, k), we build an explicit primal Laurent system of n equations supported on
m = n + k + 1 pairwise distinct integer exponent vectors in Z^n (equivalent to a polynomial
system on m common monomials via multiplication by a single positive monomial x^gamma) and
independently certify the claimed number of distinct, nondegenerate, strictly positive roots
in R_{>0}^n using a self-contained Banach fixed-point (Krawczyk box contraction) certificate
in arbitrary-precision mpmath arithmetic, never assuming symmetry during certification.
"""

import json
import sys

try:
    import mpmath as mp
except ImportError:
    from sympy import mpmath as mp

# High working precision so even large elevator-lift exponents are represented exactly
# with hundreds of digits of headroom.
mp.mp.dps = 550


def prepare_system(exps, coeffs):
    """Precompute signs, log(|c_ij|), and exponent l1 norms from exact mpf coefficients."""
    n = len(coeffs)
    m = len(exps)
    sgn = []
    logc = []
    for i in range(n):
        s_row = []
        l_row = []
        for j in range(m):
            c = coeffs[i][j]
            if c == 0:
                s_row.append(0)
                l_row.append(None)
            elif c > 0:
                s_row.append(1)
                l_row.append(mp.log(c))
            else:
                s_row.append(-1)
                l_row.append(mp.log(-c))
        sgn.append(s_row)
        logc.append(l_row)
    e_l1 = [sum(abs(v) for v in e) for e in exps]
    log_e_l1 = [mp.log(v + 1) for v in e_l1]
    return sgn, logc, e_l1, log_e_l1


def eval_rescaled(exps, sgn, logc, e_l1, log_e_l1, u):
    """
    Evaluate the row-rescaled primal Laurent system F_hat_i(u) = exp(-alpha_i) * F_i(exp(u))
    and its exact log-Jacobian J_hat_{i,r}(u) = d F_hat_i / d u_r, together with rigorous
    tail bounds for terms with log-magnitude < -2000.
    """
    n = len(sgn)
    m = len(exps)
    exp_m2000 = mp.exp(-2000)

    dots = [mp.fsum(mp.mpf(exps[j][r]) * u[r] for r in range(n)) for j in range(m)]

    F_hat = [mp.mpf(0)] * n
    J_hat = [[mp.mpf(0)] * n for _ in range(n)]
    tail_F = [mp.mpf(0)] * n
    tail_J = [[mp.mpf(0)] * n for _ in range(n)]
    args_mat = [[None] * m for _ in range(n)]
    alphas = [mp.mpf(0)] * n

    for i in range(n):
        t_vals = []
        for j in range(m):
            if sgn[i][j] != 0:
                t_vals.append(logc[i][j] + dots[j])
        if not t_vals:
            raise ValueError(f"Row {i} is identically zero")
        alpha_i = max(t_vals)
        alphas[i] = alpha_i

        f_i = mp.mpf(0)
        j_row = [mp.mpf(0)] * n
        tf_i = mp.mpf(0)
        tj_row = [mp.mpf(0)] * n

        for j in range(m):
            s = sgn[i][j]
            if s == 0:
                continue
            arg = logc[i][j] + dots[j] - alpha_i
            args_mat[i][j] = arg
            if arg + log_e_l1[j] < -2000:
                tf_i += exp_m2000
                for r in range(n):
                    if exps[j][r] != 0:
                        tj_row[r] += exp_m2000
            else:
                val = mp.exp(arg)
                if s < 0:
                    val = -val
                f_i += val
                for r in range(n):
                    ejr = exps[j][r]
                    if ejr != 0:
                        j_row[r] += val * mp.mpf(ejr)

        F_hat[i] = f_i
        J_hat[i] = j_row
        tail_F[i] = tf_i
        tail_J[i] = tj_row

    return F_hat, J_hat, tail_F, tail_J, args_mat, alphas


def invert_matrix(M, n):
    """Compute inverse of an n x n mpmath matrix via column-wise LU solves."""
    A = mp.matrix(n, n)
    for col in range(n):
        rhs = mp.matrix([mp.mpf(1) if r == col else mp.mpf(0) for r in range(n)])
        x = mp.lu_solve(M, rhs)
        for r in range(n):
            A[r, col] = x[r, 0]
    return A


def polish_root(exps, sgn, logc, e_l1, log_e_l1, u0, max_iter=50):
    """Damped Newton polishing of a root u in log-coordinates on the primal system."""
    n = len(u0)
    m = len(exps)
    u = [mp.mpf(v) for v in u0]
    tol = mp.power(10, -(mp.mp.dps - 100))

    for _ in range(max_iter):
        F_hat, J_hat, _, _, args_mat, _ = eval_rescaled(exps, sgn, logc, e_l1, log_e_l1, u)
        res = max(abs(v) for v in F_hat)
        J_mat = mp.matrix(J_hat)
        rhs = mp.matrix([-v for v in F_hat])
        delta_mat = mp.lu_solve(J_mat, rhs)
        delta = [delta_mat[r, 0] for r in range(n)]

        # Clamp step only relative to active monomials so dead high-floor terms do not over-damp.
        max_exp_step = mp.mpf(0)
        for j in range(m):
            active = False
            for i in range(n):
                a = args_mat[i][j]
                if a is not None and a > -100:
                    active = True
                    break
            if active:
                ed = abs(mp.fsum(mp.mpf(exps[j][r]) * delta[r] for r in range(n)))
                if ed > max_exp_step:
                    max_exp_step = ed

        if max_exp_step > 5:
            scale = mp.mpf(5) / max_exp_step
            delta = [d * scale for d in delta]

        u = [u[r] + delta[r] for r in range(n)]
        if res < tol and max_exp_step < tol:
            break

    return u


def certify_system(exps, coeffs, roots_u, expected_n, expected_k):
    """
    Rigorous independent primal verifier using a Banach fixed-point (Krawczyk) box
    contraction certificate in the weighted l_inf norm ||w||_rho = max_p |w_p| / rho_p.

    Proves directly on the primal Laurent equations F(e^u) = 0:
      1. Exact dimension n and monomial count m = n + k + 1 with pairwise distinct exponents.
      2. Each candidate root u lies inside a certified box B(u, rho) containing a unique
         true zero v* of F(e^v) = 0 with invertible log-Jacobian (nondegenerate).
      3. All certified boxes are pairwise disjoint, proving all roots are distinct in R_{>0}^n.
    """
    n = len(coeffs)
    m = len(exps)
    expected_m = expected_n + expected_k + 1
    if n != expected_n or m != expected_m:
        return False, f"shape mismatch: got ({n}, {m}), expected ({expected_n}, {expected_m})", {}
    if len(set(exps)) != m:
        return False, "duplicate exponent vectors", {}
    for row in coeffs:
        if len(row) != m:
            return False, "coefficient row length mismatch", {}
    if not roots_u:
        return False, "no roots provided", {}

    sgn, logc, e_l1, log_e_l1 = prepare_system(exps, coeffs)
    exp_m2000 = mp.exp(-2000)

    boxes = []
    max_L = mp.mpf(0)
    max_res = mp.mpf(0)
    min_det_log = None

    for idx, u in enumerate(roots_u):
        if len(u) != n:
            return False, f"root {idx} wrong dimension", {}
        try:
            F_hat, J_hat, tail_F, tail_J, args_mat, _ = eval_rescaled(
                exps, sgn, logc, e_l1, log_e_l1, u
            )
            J_mat = mp.matrix(J_hat)
            A = invert_matrix(J_mat, n)
        except Exception as exc:
            return False, f"root {idx} evaluation/inversion failed: {exc}", {}

        res_i = max(abs(v) for v in F_hat)
        if res_i > max_res:
            max_res = res_i

        det_val = abs(mp.det(J_mat))
        if det_val == 0:
            return False, f"root {idx} singular Jacobian", {}
        if min_det_log is None or det_val < min_det_log:
            min_det_log = det_val

        # Exact Newton displacement and residual tail bound
        step = [mp.fsum(A[p, i] * F_hat[i] for i in range(n)) for p in range(n)]
        step_err = [mp.fsum(abs(A[p, i]) * tail_F[i] for i in range(n)) for p in range(n)]

        # Defect I - A * J_hat(u)
        I_minus_AJ = [
            [
                (mp.mpf(1) if p == k else mp.mpf(0))
                - mp.fsum(A[p, i] * J_hat[i][k] for i in range(n))
                for k in range(n)
            ]
            for p in range(n)
        ]

        # Active exponent scale per coordinate (ignoring dead terms with arg < -1000)
        active_scale = []
        for p in range(n):
            sc = 1
            for j in range(m):
                ejp = abs(exps[j][p])
                if ejp <= sc:
                    continue
                for i in range(n):
                    a = args_mat[i][j]
                    if a is not None and a + log_e_l1[j] > -1000:
                        sc = ejp
                        break
            active_scale.append(mp.mpf(sc))

        certified_box = None
        for k_exp in (25, 45, 75, 115, 165, 220, 280):
            rho = [mp.power(10, -k_exp) / active_scale[p] for p in range(n)]
            taus = [
                mp.fsum(mp.mpf(abs(exps[j][p])) * rho[p] for p in range(n))
                for j in range(m)
            ]

            Delta = [[mp.mpf(0)] * n for _ in range(n)]
            overflow = False
            for i in range(n):
                for j in range(m):
                    if sgn[i][j] == 0:
                        continue
                    tj = taus[j]
                    if tj == 0:
                        continue
                    arg = args_mat[i][j]
                    log_tj = mp.log(tj)
                    base_log = log_tj + arg + tj
                    for k in range(n):
                        ejk = abs(exps[j][k])
                        if ejk == 0:
                            continue
                        lc = mp.log(ejk) + base_log
                        if lc > 500:
                            overflow = True
                            break
                        elif lc < -2000:
                            Delta[i][k] += exp_m2000
                        else:
                            Delta[i][k] += mp.exp(lc)
                    if overflow:
                        break
                if overflow:
                    break

            if overflow:
                continue

            # Weighted operator norm bound L on DT(v) over B(u, rho)
            L_val = mp.mpf(0)
            for p in range(n):
                row_sum = mp.mpf(0)
                for k in range(n):
                    entry_bound = abs(I_minus_AJ[p][k]) + mp.fsum(
                        abs(A[p, i]) * (tail_J[i][k] + Delta[i][k]) for i in range(n)
                    )
                    row_sum += entry_bound * rho[k]
                ratio = row_sum / rho[p]
                if ratio > L_val:
                    L_val = ratio

            if L_val >= mp.mpf("0.5"):
                continue

            # Self-mapping condition ||T(u) - u||_rho <= (1 - L) / 2
            self_map = max((abs(step[p]) + step_err[p]) / rho[p] for p in range(n))
            if self_map <= (mp.mpf(1) - L_val) * mp.mpf("0.5"):
                certified_box = (u, rho, L_val)
                break

        if certified_box is None:
            return False, f"root {idx} failed Banach contraction certification", {}

        if certified_box[2] > max_L:
            max_L = certified_box[2]
        boxes.append((certified_box[0], certified_box[1]))

    # Pairwise strict disjointness of all certified boxes
    num = len(boxes)
    for a in range(num):
        ua, ra = boxes[a]
        for b in range(a + 1, num):
            ub, rb = boxes[b]
            if not any(abs(ua[p] - ub[p]) > ra[p] + rb[p] for p in range(n)):
                return False, f"certified boxes {a} and {b} overlap (roots not proven distinct)", {}

    stats = {
        "n": n,
        "k": expected_k,
        "m": m,
        "roots": num,
        "max_res": mp.nstr(max_res, 4),
        "max_L": mp.nstr(max_L, 4),
        "min_det_scaled": mp.nstr(min_det_log, 4),
    }
    return True, "ok", stats


def bisect_root_1d(func, a, b, iters=120):
    """High-precision bisection for a sign change on [a, b]."""
    fa = func(a)
    fb = func(b)
    if fa == 0:
        return a
    if fb == 0:
        return b
    if (fa > 0 and fb > 0) or (fa < 0 and fb < 0):
        raise ValueError("No sign change on bracket")
    lo, hi = a, b
    flo = fa
    for _ in range(iters):
        mid = (lo + hi) / 2
        fmid = func(mid)
        if fmid == 0:
            return mid
        if (flo > 0 and fmid > 0) or (flo < 0 and fmid < 0):
            lo, flo = mid, fmid
        else:
            hi = mid
    return (lo + hi) / 2


def scan_1d_roots(func, grid, refine_iters=140):
    """Scan a sorted 1D grid for sign changes and refine each bracket by bisection."""
    roots = []
    prev_x = grid[0]
    prev_f = func(prev_x)
    for x in grid[1:]:
        fx = func(x)
        if prev_f == 0:
            roots.append(prev_x)
        elif (prev_f < 0 < fx) or (prev_f > 0 > fx):
            roots.append(bisect_root_1d(func, prev_x, x, iters=refine_iters))
        prev_x, prev_f = x, fx
    return roots


# =============================================================================
# Part 1: Explicit Witness W_14 (Section 5.1) -> B(2, 3) >= 14
# =============================================================================

def build_W14_raw(w0_shift=mp.mpf(0)):
    """Return raw exponents and exact rational coefficients of W_14 (Section 5.1)."""
    exps = [
        (0, 0),
        (116, 0),
        (0, 116),
        (108, 108),
        (-653, 159),
        (159, -653),
    ]
    p1 = mp.mpf(-10964711) / mp.mpf(500000000)
    w0 = mp.mpf(-1097628801) / mp.mpf(1250000000) + w0_shift
    w1 = mp.mpf(-5041687523) / mp.mpf(5000000000)
    coeffs = [
        [w0, mp.mpf(1), mp.mpf(1), w1, p1, p1],
        [mp.mpf(0), mp.mpf(1), mp.mpf(-1), mp.mpf(0), mp.mpf(1), mp.mpf(-1)],
    ]
    return exps, coeffs, p1, w0, w1


def solve_W14_floors(w0_shift=mp.mpf(0)):
    """Find and polish roots of W_14 Floors 0, 1, and 3 (and return Floor 2 = empty)."""
    exps, coeffs, p1, w0, w1 = build_W14_raw(w0_shift=w0_shift)

    # Floor 0 (3 monomials): exact diagonal root x = y = (-w0/2)^(1/116)
    exps0 = exps[:3]
    coeffs0 = [row[:3] for row in coeffs]
    s0, l0, e0_l1, le0 = prepare_system(exps0, coeffs0)
    f0_roots = []
    if w0 < 0:
        u0_val = mp.log(-w0 / 2) / 116
        f0_roots = [polish_root(exps0, s0, l0, e0_l1, le0, [u0_val, u0_val])]

    # Floor 1 (4 monomials): w0 + 2 s^58 + w1 s^108 = 0
    exps1 = exps[:4]
    coeffs1 = [row[:4] for row in coeffs]
    s1, l1, e1_l1, le1 = prepare_system(exps1, coeffs1)
    f1_func = lambda s: w0 + 2 * mp.power(s, 58) + w1 * mp.power(s, 108)
    grid1 = [mp.mpf(50 + i) / 100 for i in range(100)]
    s_roots_1 = scan_1d_roots(f1_func, grid1, refine_iters=140)
    f1_roots = [
        polish_root(exps1, s1, l1, e1_l1, le1, [mp.log(sv) / 2, mp.log(sv) / 2])
        for sv in s_roots_1
    ]

    # Floor 3 (6 monomials): 2 diagonal roots + 6 pairs of off-diagonal roots
    s3, l3, e3_l1, le3 = prepare_system(exps, coeffs)

    # Diagonal: D_14(s) = w0 + 2 s^58 + 2 p1 s^-247 + w1 s^108 = 0
    def D14(s):
        return w0 + 2 * mp.power(s, 58) + 2 * p1 * mp.power(s, -247) + w1 * mp.power(s, 108)

    # Fine scan around s in [0.95, 1.05]
    diag_grid = [mp.mpf("0.95") + mp.mpf(i) / 2000 for i in range(201)]
    # Insert pitchfork point 7^(1/305) to guarantee separation if a root sits very close to it
    s_pf = mp.power(7, mp.mpf(1) / 305)
    diag_grid.append(s_pf)
    diag_grid.sort()
    s_diag = scan_1d_roots(D14, diag_grid, refine_iters=180)

    f3_roots = []
    for sv in s_diag:
        u_d = mp.log(sv) / 2
        f3_roots.append(polish_root(exps, s3, l3, e3_l1, le3, [u_d, u_d]))

    # Off-diagonal: G_14(u) = 0 on u > 1
    # Use lower precision (80 digits) for fast grid scanning, then refine at full precision.
    def G14_eval(u, p1_v, w0_v, w1_v):
        u2 = u * u
        inv_u = 1 / u
        inv_u2 = inv_u * inv_u
        R = 1 + (u2 + inv_u2) + (u2 * u2 + inv_u2 * inv_u2) + (u2 * u2 * u2 + inv_u2 * inv_u2 * inv_u2)
        r = mp.power(R, mp.mpf(1) / 305)
        u7 = mp.power(u, 7)
        return R * (u + inv_u) + p1_v * (u7 + 1 / u7) + w0_v * mp.power(r, 247) + w1_v * mp.power(r, 355)

    saved_dps = mp.mp.dps
    mp.mp.dps = 80
    p1_lo, w0_lo, w1_lo = mp.mpf(p1), mp.mpf(w0), mp.mpf(w1)
    # Hybrid log-spaced grid from 1 + 10^-10 to 11 plus fine uniform grid on [1.0001, 4.0]
    t_vals = [mp.power(10, mp.mpf(-10) + mp.mpf(i) / 100) for i in range(1101)]
    u_grid = [mp.mpf(1) + t for t in t_vals]
    u_grid += [mp.mpf("1.0001") + mp.mpf(i) / 500 for i in range(1500)]
    u_grid.sort()

    brackets = []
    prev_u = u_grid[0]
    prev_g = G14_eval(prev_u, p1_lo, w0_lo, w1_lo)
    for u_val in u_grid[1:]:
        if u_val <= prev_u:
            continue
        gv = G14_eval(u_val, p1_lo, w0_lo, w1_lo)
        if (prev_g < 0 < gv) or (prev_g > 0 > gv):
            brackets.append((prev_u, u_val))
        prev_u, prev_g = u_val, gv
    mp.mp.dps = saved_dps

    for ua, ub in brackets:
        u_root = bisect_root_1d(
            lambda z: G14_eval(z, p1, w0, w1), mp.mpf(ua), mp.mpf(ub), iters=180
        )
        u2 = u_root * u_root
        inv_u2 = 1 / u2
        R = 1 + (u2 + inv_u2) + (u2 * u2 + inv_u2 * inv_u2) + (u2 * u2 * u2 + inv_u2 * inv_u2 * inv_u2)
        ln_w = mp.log(R) / 610
        ln_u_scaled = mp.log(u_root) / 116
        f3_roots.append(
            polish_root(exps, s3, l3, e3_l1, le3, [ln_w + ln_u_scaled, ln_w - ln_u_scaled])
        )
        f3_roots.append(
            polish_root(exps, s3, l3, e3_l1, le3, [ln_w - ln_u_scaled, ln_w + ln_u_scaled])
        )

    return exps, coeffs, p1, [f0_roots, f1_roots, [], f3_roots]


# =============================================================================
# Part 2: 2D Exponential-Step Slice Induction on W_14 -> B(2,4), B(2,5), B(2,6)
# =============================================================================

def eval_row_1d(exps, row_coeffs, v_val, u_val):
    """Evaluate rescaled 1D exponential sum F(e^u, e^v) and its u-derivative."""
    terms = []
    for (a, b), c in zip(exps, row_coeffs):
        if c == 0:
            continue
        s = 1 if c > 0 else -1
        t = mp.log(abs(c)) + mp.mpf(a) * u_val + mp.mpf(b) * v_val
        terms.append((s, a, t))
    alpha = max(t for _, _, t in terms)
    val = mp.mpf(0)
    dval = mp.mpf(0)
    max_a = 1
    for s, a, t in terms:
        arg = t - alpha
        if arg > -2000:
            e = mp.exp(arg)
            if s < 0:
                e = -e
            val += e
            dval += e * mp.mpf(a)
            if arg > -100 and abs(a) > max_a:
                max_a = abs(a)
    return val, dval, alpha, max_a


def eval_row_log_signed(exps, row_coeffs, u_val, v_val):
    """Return (sign, log(|F(e^u, e^v)|), log(sum |term|)) for a 2D row."""
    terms = []
    for (a, b), c in zip(exps, row_coeffs):
        if c == 0:
            continue
        s = 1 if c > 0 else -1
        t = mp.log(abs(c)) + mp.mpf(a) * u_val + mp.mpf(b) * v_val
        terms.append((s, t))
    alpha = max(t for _, t in terms)
    signed_sum = mp.mpf(0)
    abs_sum = mp.mpf(0)
    for s, t in terms:
        arg = t - alpha
        if arg > -2000:
            e = mp.exp(arg)
            abs_sum += e
            signed_sum += e if s > 0 else -e
    if signed_sum == 0:
        return 0, -mp.inf, alpha + mp.log(abs_sum)
    sgn_val = 1 if signed_sum > 0 else -1
    return sgn_val, alpha + mp.log(abs(signed_sum)), alpha + mp.log(abs_sum)


def polish_1d_slice_root(exps, row0_coeffs, v_val, u_guess, max_iter=60):
    """Polish a simple 1D slice zero u of F_1(e^u, e^v_val) = 0."""
    u = mp.mpf(u_guess)
    tol = mp.power(10, -(mp.mp.dps - 100))
    for _ in range(max_iter):
        val, dval, _, max_a = eval_row_1d(exps, row0_coeffs, v_val, u)
        if abs(val) < tol:
            break
        du = -val / dval
        cap = mp.mpf(5) / mp.mpf(max_a)
        if abs(du) > cap:
            du = cap if du > 0 else -cap
        u += du
        if abs(du) * mp.mpf(max_a) < tol:
            break
    val, dval, _, _ = eval_row_1d(exps, row0_coeffs, v_val, u)
    if abs(dval) == 0 or abs(val) > mp.power(10, -200):
        raise RuntimeError(f"1D slice root polishing failed: val={val}, dval={dval}")
    return u


def prepare_W14_slice_tower(exps_raw, coeffs_raw, p1, raw_floors):
    """
    Apply GL_2(Z) matrix A = [[0, 1], [-1, 16]] (det = 1) and row combination
    F1 -> F1 + (-p1 + eps) F2 (Proposition 5.2), returning transformed exponents,
    coefficients, transformed floor roots, v_* = log(27/20), 5 simple slice roots,
    and active sign sigma2 = +1.
    """
    # Coordinate map: (U, V) = (v, -u + 16 v); exponent map: (a', b') = (16 a + b, -a).
    exps_t = [(16 * a + b, -a) for (a, b) in exps_raw]
    eps = mp.power(10, -100)
    lam = -p1 + eps
    coeffs_t = [
        [coeffs_raw[0][j] + lam * coeffs_raw[1][j] for j in range(len(exps_t))],
        [coeffs_raw[1][j] for j in range(len(exps_t))],
    ]

    # Transform all base floor roots and polish on the transformed primal system.
    t_floors = []
    for l_idx, rlist in enumerate(raw_floors):
        sub_e = exps_t[: l_idx + 3]
        sub_c = [row[: l_idx + 3] for row in coeffs_t]
        s_f, l_f, el1_f, lel1_f = prepare_system(sub_e, sub_c)
        t_roots = []
        for u_val, v_val in rlist:
            U_val = v_val
            V_val = -u_val + 16 * v_val
            t_roots.append(polish_root(sub_e, s_f, l_f, el1_f, lel1_f, [U_val, V_val]))
        t_floors.append(t_roots)

    v_star = mp.log(mp.mpf(27) / mp.mpf(20))
    max_v = max(rv[1] for rv in t_floors[3])
    if not (max_v < v_star):
        raise RuntimeError("Transformed W14 base roots not strictly below v_* = log(27/20)")

    # Locate the 5 simple slice zeros of F1_new(e^U, 27/20) = 0
    saved_dps = mp.mp.dps
    mp.mp.dps = 120
    exps_lo = exps_t
    row0_lo = [mp.mpf(c) for c in coeffs_t[0]]
    v_star_lo = mp.mpf(v_star)

    grid_u = [mp.mpf("-0.01") + mp.mpf(i) / 10000 for i in range(401)]  # [-0.01, 0.03]
    grid_u += [mp.mpf("0.03") + mp.mpf(i) / 200 for i in range(200)]    # [0.03, 1.025]
    brackets = []
    prev_u = grid_u[0]
    prev_val = eval_row_1d(exps_lo, row0_lo, v_star_lo, prev_u)[0]
    for u_val in grid_u[1:]:
        if u_val <= prev_u:
            continue
        val = eval_row_1d(exps_lo, row0_lo, v_star_lo, u_val)[0]
        if (prev_val < 0 < val) or (prev_val > 0 > val):
            brackets.append((prev_u, u_val))
        prev_u, prev_val = u_val, val
    mp.mp.dps = saved_dps

    slice_u = []
    for ua, ub in brackets:
        u_mid = bisect_root_1d(
            lambda z: eval_row_1d(exps_t, coeffs_t[0], v_star, z)[0],
            mp.mpf(ua),
            mp.mpf(ub),
            iters=100,
        )
        slice_u.append(polish_1d_slice_root(exps_t, coeffs_t[0], v_star, u_mid))

    if len(slice_u) != 5:
        raise RuntimeError(f"Expected 5 slice roots on W_14, found {len(slice_u)}")

    return exps_t, coeffs_t, t_floors, v_star, slice_u, 1


def slice_induction_step(exps, coeffs, base_roots, v_star, slice_u, sigma2):
    """
    Execute one constructive step of Theorem 3.3 (2D Exponential-Step Slice Induction):
    appends one new monomial (A_max + 1, D) with exact mpf coefficients (c_new, d_new),
    producing R + |A| certified roots below v_next and S + 1 fully active simple slice
    roots on v = v_next with flipped sign -sigma2.
    """
    m = len(exps)
    j_lead = max(range(m), key=lambda j: exps[j][0])
    A_max, b_lead = exps[j_lead]
    c0_lead = coeffs[0][j_lead]
    if c0_lead == 0:
        raise RuntimeError("Leading coefficient c_{0, j_lead} is zero")

    max_abs_b = max(abs(b) for (_, b) in exps)
    min_slice_gap = min(slice_u[q + 1] - slice_u[q] for q in range(len(slice_u) - 1))

    # Compute exact F2 signs/magnitudes at all S slice roots
    active_indices = []
    s_shifts = {}
    M_s = mp.mpf(0)
    for q, uq in enumerate(slice_u):
        sgn2, log_f2, log_f2_sum = eval_row_log_signed(exps, coeffs[1], uq, v_star)
        ms_q = log_f2_sum - mp.mpf(A_max + 1) * uq
        if ms_q > M_s:
            M_s = ms_q
        if sgn2 == sigma2:
            active_indices.append(q)
            s_shifts[q] = log_f2 - mp.mpf(A_max + 1) * uq

    if not active_indices:
        raise RuntimeError("No active slice roots found")

    margin = mp.mpf(40)
    max_abs_s = max(abs(v) for v in s_shifts.values())

    # Requirement 1: suppress new F2 term by < e^-200 at every base root below v_star
    req1 = mp.mpf(0)
    for u_q, v_q in base_roots:
        dv = v_star - v_q
        if dv <= 0:
            raise RuntimeError("Base root not strictly below v_star")
        _, _, log_f2_sum_base = eval_row_log_signed(exps, coeffs[1], u_q, v_q)
        need = (mp.mpf(A_max + 1) * u_q - log_f2_sum_base + 200) / dv
        if need > req1:
            req1 = need

    # Requirement 2 & 3: keep slice shift and active-root shift tiny relative to exponents & gaps
    req2 = (M_s + margin) * mp.mpf(max_abs_b) * mp.mpf(100000)
    req3 = (M_s + margin) * mp.mpf(10000) / min_slice_gap
    req4 = max_abs_s * mp.mpf(max_abs_b) * mp.mpf(100000)

    D = max(10000, int(mp.ceil(max(req1, req2, req3, req4))))

    v_next = v_star + (M_s + margin) / mp.mpf(D)
    d_new = -mp.mpf(sigma2) * mp.exp(-mp.mpf(D) * v_star)

    # Stage B: create (S+1)-st simple slice root near u_S + 60
    u_new_guess = slice_u[-1] + mp.mpf(60)
    sgn_lead = mp.mpf(1) if c0_lead > 0 else mp.mpf(-1)
    c_new = -sgn_lead * abs(c0_lead) * mp.exp(
        mp.mpf(b_lead - D) * v_next - u_new_guess
    )

    new_exps = list(exps) + [(A_max + 1, D)]
    new_coeffs = [list(coeffs[0]) + [c_new], list(coeffs[1]) + [d_new]]

    # Polish all R base roots + |A| newly created roots directly on the primal system
    s_new, l_new, el1_new, lel1_new = prepare_system(new_exps, new_coeffs)
    new_roots = []
    for u_q, v_q in base_roots:
        new_roots.append(polish_root(new_exps, s_new, l_new, el1_new, lel1_new, [u_q, v_q]))
    for q in active_indices:
        u_init = slice_u[q]
        v_init = v_star + s_shifts[q] / mp.mpf(D)
        new_roots.append(polish_root(new_exps, s_new, l_new, el1_new, lel1_new, [u_init, v_init]))

    # Verify all new roots lie strictly below v_next
    if any(rv[1] >= v_next for rv in new_roots):
        raise RuntimeError("New slice-step root not strictly below v_next")

    # Polish all S + 1 simple slice roots on v = v_next and verify full activation with -sigma2
    new_slice_u = []
    for uq in slice_u:
        new_slice_u.append(polish_1d_slice_root(new_exps, new_coeffs[0], v_next, uq))
    new_slice_u.append(polish_1d_slice_root(new_exps, new_coeffs[0], v_next, u_new_guess))
    new_slice_u.sort()

    for q in range(len(new_slice_u) - 1):
        if not (new_slice_u[q] < new_slice_u[q + 1]):
            raise RuntimeError("Slice roots not strictly increasing")

    next_sigma2 = -sigma2
    for uq in new_slice_u:
        sgn2, _, _ = eval_row_log_signed(new_exps, new_coeffs[1], uq, v_next)
        if sgn2 != next_sigma2:
            raise RuntimeError("Not all slice roots active with flipped sign on v_next")

    return new_exps, new_coeffs, new_roots, v_next, new_slice_u, next_sigma2


# =============================================================================
# Part 3: Origin-Spike Tower T_16 (Section 6.2) -> 2D Floors (1, 3, 3, 13, 16)
# =============================================================================

def R13_eval(u):
    """Cancellation-free evaluation of R_13(u) = (u^(11/2) - u^(-11/2)) / (u - u^-1)."""
    inv_u = 1 / u
    num = mp.mpf(1)
    up = u
    ip = inv_u
    for _ in range(5):
        num += up + ip
        up *= u
        ip *= inv_u
    su = mp.sqrt(u)
    return num / (su + 1 / su)


def build_T16_tower():
    """
    Construct the 7-monomial Origin-Spike tower T_16 (Section 6.2), shifted by -e_0 = (-20, 0)
    so e'_0 = (0, 0), and return its 5 floors with counts (1, 3, 3, 13, 16).
    """
    raw_exps6 = [
        (20, 0),
        (0, 20),
        (-87, 23),
        (23, -87),
        (0, 0),
        (-40, -40),
    ]
    p1 = mp.mpf(-5016667) / mp.mpf(5000000)
    c0 = mp.mpf(-872683) / mp.mpf(400000)
    p2 = mp.mpf(-3449251) / mp.mpf(2500000)
    raw_coeffs6 = [
        [mp.mpf(1), mp.mpf(1), p1, p1, c0, p2],
        [mp.mpf(1), mp.mpf(-1), mp.mpf(1), mp.mpf(-1), mp.mpf(0), mp.mpf(0)],
    ]

    # Floor 0 (3 monomials): exact closed-form positive root
    q_ratio = mp.power(-(1 - p1) / (1 + p1), mp.mpf(1) / 20)
    x0 = mp.power(mp.power(q_ratio, 23) / (mp.power(q_ratio, 20) - 1), mp.mpf(1) / 84)
    y0 = q_ratio * x0
    f0_init = [[mp.log(x0), mp.log(y0)]]

    # Floor 1 (4 monomials): 1 diagonal + 2 off-diagonal roots
    x1_diag = mp.power(-p1, mp.mpf(1) / 84)
    f1_init = [[mp.log(x1_diag), mp.log(x1_diag)]]

    def g1(u):
        R = R13_eval(u)
        su = mp.sqrt(u)
        u11_2 = mp.power(su, 11)
        return R * (u + 1 / u) + p1 * (u11_2 + 1 / u11_2)

    u_f1 = bisect_root_1d(g1, mp.mpf("1.0001"), mp.mpf("500.0"), iters=160)
    ln_w1 = mp.log(R13_eval(u_f1)) / 84
    lu1 = mp.log(u_f1) / 20
    f1_init.append([ln_w1 + lu1, ln_w1 - lu1])
    f1_init.append([ln_w1 - lu1, ln_w1 + lu1])

    # Floor 2 (5 monomials): 1 diagonal + 2 off-diagonal roots
    f2_diag_func = lambda x: 2 * mp.power(x, 20) + c0 + 2 * p1 * mp.power(x, -64)
    x2_diag = bisect_root_1d(f2_diag_func, mp.mpf("0.5"), mp.mpf("2.0"), iters=160)
    f2_init = [[mp.log(x2_diag), mp.log(x2_diag)]]

    def g2(u):
        R = R13_eval(u)
        su = mp.sqrt(u)
        u11_2 = mp.power(su, 11)
        return R * (u + 1 / u) + p1 * (u11_2 + 1 / u11_2) + c0 * mp.power(R, mp.mpf(16) / 21)

    u_f2 = bisect_root_1d(g2, mp.mpf("1.0001"), mp.mpf("500.0"), iters=160)
    ln_w2 = mp.log(R13_eval(u_f2)) / 84
    lu2 = mp.log(u_f2) / 20
    f2_init.append([ln_w2 + lu2, ln_w2 - lu2])
    f2_init.append([ln_w2 - lu2, ln_w2 + lu2])

    # Floor 3 (6 monomials): 1 diagonal + 12 off-diagonal roots
    r1 = mp.power(mp.mpf(11) / 2, mp.mpf(1) / 21)

    def P_diag(r):
        return 2 * mp.power(r, 25) + 2 * p1 * mp.power(r, 4) + c0 * mp.power(r, 20) + p2

    G13_at_1 = P_diag(r1)
    if not (G13_at_1 < 0):
        raise RuntimeError(f"Expected G_13(1) < 0, got {G13_at_1}")

    r_diag = bisect_root_1d(P_diag, r1, mp.mpf("1.5"), iters=200)
    f3_init = [[mp.log(r_diag) / 4, mp.log(r_diag) / 4]]

    def G13_eval(u, p1_v, c0_v, p2_v):
        R = R13_eval(u)
        r = mp.power(R, mp.mpf(1) / 21)
        su = mp.sqrt(u)
        u11_2 = mp.power(su, 11)
        return (
            mp.power(r, 25) * (u + 1 / u)
            + p1_v * mp.power(r, 4) * (u11_2 + 1 / u11_2)
            + c0_v * mp.power(r, 20)
            + p2_v
        )

    saved_dps = mp.mp.dps
    mp.mp.dps = 80
    p1_lo, c0_lo, p2_lo = mp.mpf(p1), mp.mpf(c0), mp.mpf(p2)
    t_vals = [mp.power(10, mp.mpf(-10) + mp.mpf(i) / 100) for i in range(1301)]
    u_grid = [mp.mpf(1) + t for t in t_vals]
    u_grid += [mp.mpf("1.0001") + mp.mpf(i) / 500 for i in range(2000)]
    u_grid += [mp.mpf("5.0") + mp.mpf(i) / 20 for i in range(900)]
    u_grid.sort()

    brackets = []
    prev_u = u_grid[0]
    prev_g = G13_eval(prev_u, p1_lo, c0_lo, p2_lo)
    for u_val in u_grid[1:]:
        if u_val <= prev_u:
            continue
        gv = G13_eval(u_val, p1_lo, c0_lo, p2_lo)
        if (prev_g < 0 < gv) or (prev_g > 0 > gv):
            brackets.append((prev_u, u_val))
        prev_u, prev_g = u_val, gv
    mp.mp.dps = saved_dps

    u_f3_list = []
    for ua, ub in brackets:
        ur = bisect_root_1d(
            lambda z: G13_eval(z, p1, c0, p2), mp.mpf(ua), mp.mpf(ub), iters=200
        )
        u_f3_list.append(ur)
        ln_w = mp.log(R13_eval(ur)) / 84
        lu = mp.log(ur) / 20
        f3_init.append([ln_w + lu, ln_w - lu])
        f3_init.append([ln_w - lu, ln_w + lu])

    if len(u_f3_list) != 6:
        raise RuntimeError(f"Expected 6 off-diagonal roots in T_16 Floor 3, found {len(u_f3_list)}")

    # Floor 4 (Origin-Spike +3 roots): choose K dynamically so the spike flips sign at u=1, r=r1
    # while leaving r_mid and u_mid practically unperturbed.
    r_mid = (r1 + r_diag) / 2
    u_mid = (mp.mpf(1) + u_f3_list[0]) / 2
    gap_diag = mp.log(r_mid / r1)
    gap_off = mp.log(mp.power(R13_eval(u_mid), mp.mpf(1) / 21) / r1)
    K = int(mp.ceil(20 + mp.mpf(70) / min(gap_diag, gap_off)))
    p3 = 2 * (-G13_at_1) * mp.power(r1, K - 20)

    def P_diag_new(r):
        return P_diag(r) + 2 * (-G13_at_1) * mp.power(r1 / r, K - 20)

    r_new_diag = bisect_root_1d(P_diag_new, r1, r_mid, iters=200)
    r_old_diag = bisect_root_1d(P_diag_new, r_mid, mp.mpf("1.5"), iters=200)

    def G16_eval(u):
        r = mp.power(R13_eval(u), mp.mpf(1) / 21)
        return G13_eval(u, p1, c0, p2) + 2 * (-G13_at_1) * mp.power(r1 / r, K - 20)

    u_new_off = bisect_root_1d(G16_eval, mp.mpf(1), u_mid, iters=200)
    ln_wn = mp.log(R13_eval(u_new_off)) / 84
    lun = mp.log(u_new_off) / 20

    f4_init = [
        [mp.log(r_new_diag) / 4, mp.log(r_new_diag) / 4],
        [mp.log(r_old_diag) / 4, mp.log(r_old_diag) / 4],
        [ln_wn + lun, ln_wn - lun],
        [ln_wn - lun, ln_wn + lun],
    ] + f3_init[1:]  # old 12 off-diagonal roots persist to within ~10^-30

    # Shift all exponents by -e_0 = (-20, 0) so e'_0 = (0, 0) for the Elevator Lift.
    exps7 = [(a - 20, b) for (a, b) in raw_exps6] + [(-2 * K - 20, -2 * K)]
    coeffs7 = [raw_coeffs6[0] + [p3], raw_coeffs6[1] + [mp.mpf(0)]]

    inits = [f0_init, f1_init, f2_init, f3_init, f4_init]
    floors = []
    for l_idx, rlist in enumerate(inits):
        sub_e = exps7[: l_idx + 3]
        sub_c = [row[: l_idx + 3] for row in coeffs7]
        s_f, l_f, el1_f, lel1_f = prepare_system(sub_e, sub_c)
        polished = [polish_root(sub_e, s_f, l_f, el1_f, lel1_f, u0) for u0 in rlist]
        ok, msg, _ = certify_system(sub_e, sub_c, polished, 2, l_idx)
        if not ok:
            raise RuntimeError(f"T_16 Floor {l_idx} certification failed: {msg}")
        floors.append(polished)

    return exps7, coeffs7, floors


# =============================================================================
# Part 4: Universal Nested Elevator Lift (2D -> 3D, Theorem 2.3)
# =============================================================================

def elevator_lift_3d(exps_2d, coeffs_2d, floor_roots):
    """
    Construct an explicit 3D primal system of 3 equations on m = k + 4 distinct integer
    monomials lifting the 2D nested tower `floor_roots` (codimension k), and polish all
    sum_l |floor_roots[l]| lifted roots directly on the 3D primal equations.
    """
    k = len(floor_roots) - 1
    if len(exps_2d) != k + 3 or exps_2d[0] != (0, 0):
        raise ValueError("2D tower must have k + 3 monomials with e_0 = (0, 0)")

    e_xy = list(exps_2d) + [(0, 0)]
    # Precompute row scales of the 2D system at each base root of each floor
    row_scales = {}
    for l in range(k + 1):
        sub_e = exps_2d[: l + 3]
        sub_c = [row[: l + 3] for row in coeffs_2d]
        rs_l = []
        for u in floor_roots[l]:
            sc_u = []
            for i in range(2):
                vals = [
                    mp.log(abs(sub_c[i][j])) + mp.mpf(sub_e[j][0]) * u[0] + mp.mpf(sub_e[j][1]) * u[1]
                    for j in range(l + 3)
                    if sub_c[i][j] != 0
                ]
                sc_u.append(max(vals))
            rs_l.append(sc_u)
        row_scales[l] = rs_l

    def dot2(e, u):
        return mp.mpf(e[0]) * u[0] + mp.mpf(e[1]) * u[1]

    d = [0, 0, 0]
    log_W = []
    eta_min_list = []

    for l in range(k + 1):
        p_l = 0 if l == 0 else 2 + l
        d_prev = d[p_l]
        log_W_prev = mp.mpf(0) if l == 0 else log_W[l - 1]

        if l == 0:
            # d_3 = 1; active monomials j = 0, 1, 2 have d_j = 0 identically.
            d_l = 1
            req_log_W0 = mp.mpf(50)
            # Keep j = 3 OFF in rows 0, 1 at floor 0
            for idx, u in enumerate(floor_roots[0]):
                for i in range(2):
                    c = coeffs_2d[i][3]
                    if c != 0:
                        need = mp.log(abs(c)) + dot2(e_xy[0], u) - row_scales[0][idx][i] + 150
                        if need > req_log_W0:
                            req_log_W0 = need
                # Ensure -ln z_0 >= 50
                need_z = 50 - dot2((e_xy[3][0] - e_xy[0][0], e_xy[3][1] - e_xy[0][1]), u)
                if need_z > req_log_W0:
                    req_log_W0 = need_z
            # Ensure j = 3 dominates j = 0 in row 2 at all future floors l' > 0
            for lp in range(1, k + 1):
                for u in floor_roots[lp]:
                    need_dom = dot2((e_xy[0][0] - e_xy[3][0], e_xy[0][1] - e_xy[3][1]), u) + 150
                    if need_dom > req_log_W0:
                        req_log_W0 = need_dom
            log_W_l = req_log_W0 + 50
            d.append(d_l)
            log_W.append(log_W_l)
            eta0_min = min(
                log_W_l + dot2((e_xy[3][0] - e_xy[0][0], e_xy[3][1] - e_xy[0][1]), u)
                for u in floor_roots[0]
            )
            eta_min_list.append(eta0_min)
            continue

        # l >= 1: choose target eta_l = 10^-25 / d[2 + l] so active monomials stay 1 + O(10^-25)
        eta_l = mp.power(10, -25) / mp.mpf(d[2 + l])
        roots_l = floor_roots[l]
        if roots_l:
            diffs = [
                dot2((e_xy[p_l][0] - e_xy[3 + l][0], e_xy[p_l][1] - e_xy[3 + l][1]), u)
                for u in roots_l
            ]
            mid_l = (min(diffs) + max(diffs)) / 2
            span_l = (max(diffs) - min(diffs)) / 2
        else:
            mid_l = mp.mpf(0)
            span_l = mp.mpf(0)

        # Requirement 1: keep -ln z in [0.5 * eta_l, 1.5 * eta_l] at every root of floor l
        T_l = 2 * span_l + 250

        # Requirement 2: keep j = 3 + l OFF in rows 0, 1 at floor l (when l < k)
        if l < k:
            for idx, u in enumerate(roots_l):
                for i in range(2):
                    c = coeffs_2d[i][3 + l]
                    if c != 0:
                        need = 2 * (mp.log(abs(c)) + dot2(e_xy[3 + l], u) - row_scales[l][idx][i] + 150)
                        if need > T_l:
                            T_l = need

        # Requirement 3: ensure j = 3 + l dominates all lower switching terms at all future floors
        for lp in range(l + 1, k + 1):
            for u in floor_roots[lp]:
                for rp in range(-1, l):
                    j_rp = 0 if rp == -1 else 3 + rp
                    lw_rp = mp.mpf(0) if rp == -1 else log_W[rp]
                    need = (
                        lw_rp
                        - log_W_prev
                        - mid_l
                        + dot2((e_xy[j_rp][0] - e_xy[3 + l][0], e_xy[j_rp][1] - e_xy[3 + l][1]), u)
                        + 150
                    )
                    if need > T_l:
                        T_l = need

        # Requirement 4: ensure j = 3 + l is crushed at all earlier floors l' < l
        for lp in range(l):
            if not floor_roots[lp]:
                continue
            eta_prev_min = eta_min_list[lp]
            ratio_minus_1 = eta_prev_min / eta_l - 1
            p_lp = 0 if lp == 0 else 2 + lp
            lw_lp_prev = mp.mpf(0) if lp == 0 else log_W[lp - 1]
            for idx, u in enumerate(floor_roots[lp]):
                num_row2 = (
                    log_W_prev
                    + mid_l
                    - lw_lp_prev
                    + dot2((e_xy[3 + l][0] - e_xy[p_lp][0], e_xy[3 + l][1] - e_xy[p_lp][1]), u)
                    + 200
                )
                need_r2 = num_row2 / ratio_minus_1
                if need_r2 > T_l:
                    T_l = need_r2
                if l < k:
                    for i in range(2):
                        c = coeffs_2d[i][3 + l]
                        if c != 0:
                            num_r = mp.log(abs(c)) + dot2(e_xy[3 + l], u) - row_scales[lp][idx][i] + 200
                            need_r = num_r / (eta_prev_min / eta_l)
                            if need_r > T_l:
                                T_l = need_r

        Delta_l = max(10 * d_prev, int(mp.ceil(T_l / eta_l)), 1)
        d_l = d_prev + Delta_l
        log_W_l = log_W_prev + mid_l + mp.mpf(Delta_l) * eta_l

        d.append(d_l)
        log_W.append(log_W_l)
        eta_min_list.append(mp.mpf("0.5") * eta_l)

    # Dynamically ensure working precision exceeds the largest exponent's digits + 250
    needed_dps = max(mp.mp.dps, len(str(d[-1])) + 250)
    if needed_dps > mp.mp.dps:
        mp.mp.dps = needed_dps

    exps_3d = [(e_xy[j][0], e_xy[j][1], d[j]) for j in range(k + 4)]
    row0_3d = list(coeffs_2d[0]) + [mp.mpf(0)]
    row1_3d = list(coeffs_2d[1]) + [mp.mpf(0)]
    row2_3d = [mp.mpf(1), mp.mpf(0), mp.mpf(0)] + [
        (mp.mpf(-1) if (r % 2 == 0) else mp.mpf(1)) * mp.exp(log_W[r])
        for r in range(k + 1)
    ]
    coeffs_3d = [row0_3d, row1_3d, row2_3d]

    s3, l3, el1_3, lel1_3 = prepare_system(exps_3d, coeffs_3d)
    roots_3d = []
    for l in range(k + 1):
        p_l = 0 if l == 0 else 2 + l
        Delta_l = mp.mpf(d[3 + l] - d[p_l])
        log_W_prev = mp.mpf(0) if l == 0 else log_W[l - 1]
        for u in floor_roots[l]:
            u3_init = -(
                (log_W[l] - log_W_prev)
                + dot2((e_xy[3 + l][0] - e_xy[p_l][0], e_xy[3 + l][1] - e_xy[p_l][1]), u)
            ) / Delta_l
            u_pol = polish_root(exps_3d, s3, l3, el1_3, lel1_3, [u[0], u[1], u3_init])
            roots_3d.append(u_pol)

    return exps_3d, coeffs_3d, roots_3d


# =============================================================================
# Main Execution & Negative Controls
# =============================================================================

def main():
    results = {}
    all_passed = True

    try:
        # 1. W_14 -> B(2, 3) >= 14
        print("Checking B(2, 3) >= 14 (explicit W_14)...")
        exps_w14, coeffs_w14, p1_w14, floors_w14 = solve_W14_floors()
        ok_23, msg_23, st_23 = certify_system(exps_w14, coeffs_w14, floors_w14[3], 2, 3)
        ok_23 = ok_23 and (st_23.get("roots", 0) >= 14)
        results["B(2,3)"] = (ok_23, st_23.get("roots", 0), msg_23)
        print(f"  B(2,3): ok={ok_23}, roots={st_23.get('roots', 0)}, msg={msg_23}")
        all_passed = all_passed and ok_23

        # Prepare GL_2(Z) + row-sheared slice tower on W_14
        exps_s, coeffs_s, floors_s, v_star, slice_u, sigma2 = prepare_W14_slice_tower(
            exps_w14, coeffs_w14, p1_w14, floors_w14
        )
        # Verify base floors 0, 1, 3 of the transformed tower
        for l_chk, exp_cnt in ((0, 1), (1, 2), (3, 14)):
            ok_fl, msg_fl, st_fl = certify_system(
                exps_s[: l_chk + 3], [row[: l_chk + 3] for row in coeffs_s], floors_s[l_chk], 2, l_chk
            )
            if not (ok_fl and st_fl.get("roots", 0) == exp_cnt):
                raise RuntimeError(f"Transformed W_14 Floor {l_chk} failed: {msg_fl}")

        # 2. Slice Step 1 -> B(2, 4) >= 17
        print("Checking B(2, 4) >= 17 (Slice Step 1 on W_14)...")
        exps_24, coeffs_24, roots_24, v_next1, slice_u1, sigma2_1 = slice_induction_step(
            exps_s, coeffs_s, floors_s[3], v_star, slice_u, sigma2
        )
        ok_24, msg_24, st_24 = certify_system(exps_24, coeffs_24, roots_24, 2, 4)
        ok_24 = ok_24 and (st_24.get("roots", 0) >= 17)
        results["B(2,4)"] = (ok_24, st_24.get("roots", 0), msg_24)
        print(f"  B(2,4): ok={ok_24}, roots={st_24.get('roots', 0)}, msg={msg_24}")
        all_passed = all_passed and ok_24

        # 3. Slice Step 2 -> B(2, 5) >= 23
        print("Checking B(2, 5) >= 23 (Slice Step 2 on W_14)...")
        exps_25, coeffs_25, roots_25, v_next2, slice_u2, sigma2_2 = slice_induction_step(
            exps_24, coeffs_24, roots_24, v_next1, slice_u1, sigma2_1
        )
        ok_25, msg_25, st_25 = certify_system(exps_25, coeffs_25, roots_25, 2, 5)
        ok_25 = ok_25 and (st_25.get("roots", 0) >= 23)
        results["B(2,5)"] = (ok_25, st_25.get("roots", 0), msg_25)
        print(f"  B(2,5): ok={ok_25}, roots={st_25.get('roots', 0)}, msg={msg_25}")
        all_passed = all_passed and ok_25

        # 4. Slice Step 3 -> B(2, 6) >= 30
        print("Checking B(2, 6) >= 30 (Slice Step 3 on W_14)...")
        exps_26, coeffs_26, roots_26, _, _, _ = slice_induction_step(
            exps_25, coeffs_25, roots_25, v_next2, slice_u2, sigma2_2
        )
        ok_26, msg_26, st_26 = certify_system(exps_26, coeffs_26, roots_26, 2, 6)
        ok_26 = ok_26 and (st_26.get("roots", 0) >= 30)
        results["B(2,6)"] = (ok_26, st_26.get("roots", 0), msg_26)
        print(f"  B(2,6): ok={ok_26}, roots={st_26.get('roots', 0)}, msg={msg_26}")
        all_passed = all_passed and ok_26

        # 5. Origin-Spike T_16 + 3D Elevator Lift -> B(3, 4) >= 36
        print("Checking B(3, 4) >= 36 (3D Elevator Lift of Origin-Spike T_16)...")
        exps_t16, coeffs_t16, floors_t16 = build_T16_tower()
        exps_34, coeffs_34, roots_34 = elevator_lift_3d(exps_t16, coeffs_t16, floors_t16)
        ok_34, msg_34, st_34 = certify_system(exps_34, coeffs_34, roots_34, 3, 4)
        ok_34 = ok_34 and (st_34.get("roots", 0) >= 36)
        results["B(3,4)"] = (ok_34, st_34.get("roots", 0), msg_34)
        print(f"  B(3,4): ok={ok_34}, roots={st_34.get('roots', 0)}, msg={msg_34}")
        all_passed = all_passed and ok_34

        # 6. 3D Elevator Lift of W_14 Slice Tower (Floors 0..5) -> B(3, 5) >= 57
        print("Checking B(3, 5) >= 57 (3D Elevator Lift of W_14 Slice Tower Floors 0..5)...")
        floors_w14_k5 = floors_s + [roots_24, roots_25]
        exps_35, coeffs_35, roots_35 = elevator_lift_3d(exps_25, coeffs_25, floors_w14_k5)
        ok_35, msg_35, st_35 = certify_system(exps_35, coeffs_35, roots_35, 3, 5)
        ok_35 = ok_35 and (st_35.get("roots", 0) >= 57)
        results["B(3,5)"] = (ok_35, st_35.get("roots", 0), msg_35)
        print(f"  B(3,5): ok={ok_35}, roots={st_35.get('roots', 0)}, msg={msg_35}")
        all_passed = all_passed and ok_35

        # 7. 3D Elevator Lift of W_14 Slice Tower (Floors 0..6) -> B(3, 6) >= 87
        print("Checking B(3, 6) >= 87 (3D Elevator Lift of W_14 Slice Tower Floors 0..6)...")
        floors_w14_k6 = floors_s + [roots_24, roots_25, roots_26]
        exps_36, coeffs_36, roots_36 = elevator_lift_3d(exps_26, coeffs_26, floors_w14_k6)
        ok_36, msg_36, st_36 = certify_system(exps_36, coeffs_36, roots_36, 3, 6)
        ok_36 = ok_36 and (st_36.get("roots", 0) >= 87)
        results["B(3,6)"] = (ok_36, st_36.get("roots", 0), msg_36)
        print(f"  B(3,6): ok={ok_36}, roots={st_36.get('roots', 0)}, msg={msg_36}")
        all_passed = all_passed and ok_36

        # ---------------------------------------------------------------------
        # NEGATIVE CONTROLS (all must be REJECTED by the same checker)
        # ---------------------------------------------------------------------
        print("Running negative controls...")
        # Control A: Corrupted coefficient w0 -> w0 - 1/10 in W_14, re-solved and checked for >= 14 roots
        exps_bad, coeffs_bad, _, floors_bad = solve_W14_floors(w0_shift=mp.mpf(-1) / mp.mpf(10))
        ok_bad_a, _, st_bad_a = certify_system(exps_bad, coeffs_bad, floors_bad[3], 2, 3)
        ctrl_a_rejected = not (ok_bad_a and st_bad_a.get("roots", 0) >= 14)

        # Control B: Pass uncorrupted W_14 roots into corrupted W_14 coefficients (w0 + 10^-3)
        coeffs_corrupt = [list(coeffs_w14[0]), list(coeffs_w14[1])]
        coeffs_corrupt[0][0] += mp.mpf("1e-3")
        ok_bad_b, _, _ = certify_system(exps_w14, coeffs_corrupt, floors_w14[3], 2, 3)
        ctrl_b_rejected = not ok_bad_b

        # Control C: Attempt to claim 15 roots on W_14 by appending a shifted duplicate of root 0
        fake_15 = list(floors_w14[3]) + [[floors_w14[3][0][0] + mp.mpf("1e-12"), floors_w14[3][0][1]]]
        ok_bad_c, _, _ = certify_system(exps_w14, coeffs_w14, fake_15, 2, 3)
        ctrl_c_rejected = not ok_bad_c

        control_status = "REJECTED" if (ctrl_a_rejected and ctrl_b_rejected and ctrl_c_rejected) else "ACCEPTED"
        print(
            f"  Controls rejected: A(w0-0.1, found {len(floors_bad[3])} roots)={ctrl_a_rejected}, "
            f"B(corrupt coeffs)={ctrl_b_rejected}, C(fake 15th root)={ctrl_c_rejected} -> {control_status}"
        )

        verdict = "HOLDS" if (all_passed and control_status == "REJECTED") else "FAILS"
        summary_nums = ", ".join(f"{k}={v[1]}" for k, v in results.items())
        out = {
            "result": verdict,
            "checked": (
                "Explicit primal multivariate Laurent systems and Banach fixed-point (Krawczyk) "
                "box contraction certificates for all 7 bounds: B(2,3)>=14, B(2,4)>=17, "
                "B(2,5)>=23, B(2,6)>=30, B(3,4)>=36, B(3,5)>=57, B(3,6)>=87"
            ),
            "not_checked": (
                "General infinite-family theorems (all k for n=2,3; all n for k=2,3,4; "
                "lower half-plane n>k>=2; upper cone k>=3n) and higher-dimensional diagonals "
                "n=k in {4,5,6} (73, 257, 930) proved symbolically in Lean 4"
            ),
            "control": control_status,
            "numbers": f"{summary_nums}; control_A_roots={len(floors_bad[3])}",
        }
    except Exception as exc:
        out = {
            "result": "FAILS",
            "checked": f"Partial run aborted with error: {exc}",
            "not_checked": "Remaining systems after exception",
            "control": "ACCEPTED",
            "numbers": ", ".join(f"{k}={v[1]}" for k, v in results.items()),
        }

    print(json.dumps(out))


if __name__ == "__main__":
    main()
