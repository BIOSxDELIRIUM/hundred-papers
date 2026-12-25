import itertools
import json
import math
from collections import defaultdict
from fractions import Fraction

import networkx as nx
import sympy as sp


# ============================================================================
# Exact linear algebra and polynomial utilities (pure Fraction arithmetic)
# ============================================================================

def det_exact(mat):
    n = len(mat)
    A = [[Fraction(mat[i][j]) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if A[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            return Fraction(0)
        if pivot != col:
            A[col], A[pivot] = A[pivot], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            factor = A[r][col] / pv
            if factor != 0:
                for c in range(col, n):
                    A[r][c] -= factor * A[col][c]
    return det


def rank_exact(mat):
    if not mat:
        return 0
    rows = len(mat)
    cols = len(mat[0])
    A = [[Fraction(mat[i][j]) for j in range(cols)] for i in range(rows)]
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if A[i][c] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        A[r], A[pivot] = A[pivot], A[r]
        pv = A[r][c]
        for j in range(c, cols):
            A[r][j] /= pv
        for i in range(rows):
            if i != r and A[i][c] != 0:
                factor = A[i][c]
                for j in range(c, cols):
                    A[i][j] -= factor * A[r][j]
        r += 1
        if r == rows:
            break
    return r


def poly_trim(p):
    res = list(p)
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res if res else [Fraction(0)]


def poly_add(p, q):
    n = max(len(p), len(q))
    res = [Fraction(0)] * n
    for i in range(len(p)):
        res[i] += p[i]
    for i in range(len(q)):
        res[i] += q[i]
    return poly_trim(res)


def poly_sub(p, q):
    n = max(len(p), len(q))
    res = [Fraction(0)] * n
    for i in range(len(p)):
        res[i] += p[i]
    for i in range(len(q)):
        res[i] -= q[i]
    return poly_trim(res)


def poly_mul(p, q):
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            if b != 0:
                res[i + j] += a * b
    return poly_trim(res)


def poly_scale(p, c):
    return poly_trim([a * c for a in p])


def poly_eval(p, x):
    acc = Fraction(0)
    for a in reversed(p):
        acc = acc * x + a
    return acc


def poly_compose(p, q):
    res = [Fraction(0)]
    for a in reversed(p):
        res = poly_add(poly_mul(res, q), [a])
    return poly_trim(res)


def bernstein_coeffs(p, a, w, n):
    """Exact Bernstein coefficients of p(a + w*x) on x in [0, 1] at degree n."""
    q = poly_compose(p, [a, w])
    if len(q) - 1 > n:
        raise ValueError(f"Polynomial degree {len(q) - 1} exceeds n={n}")
    q = q + [Fraction(0)] * (n + 1 - len(q))
    coeffs = []
    for j in range(n + 1):
        c_j = Fraction(0)
        for i in range(j + 1):
            c_j += q[i] * Fraction(math.comb(j, i), math.comb(n, i))
        coeffs.append(c_j)
    return coeffs


def exact_udu_decomp(G):
    """Exact rational decomposition G = U^T D U with U unit upper triangular."""
    n = len(G)
    U = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for i in range(n):
        s = Fraction(G[i][i])
        for k in range(i):
            s -= D[k] * U[k][i] * U[k][i]
        if s <= 0:
            raise ValueError("Matrix is not positive definite")
        D[i] = s
        for j in range(i + 1, n):
            t = Fraction(G[i][j])
            for k in range(i):
                t -= D[k] * U[k][i] * U[k][j]
            U[i][j] = t / D[i]
    return U, D


def fincke_pohst_pairs(G_int, max_norm2):
    """
    Enumerate all nonzero integer vector pairs {z, -z} (canonicalized with
    highest nonzero coordinate > 0) satisfying z^T G_int z <= max_norm2.
    Uses exact rational U^T D U converted to float with generous margin for
    branching, and exact integer evaluation at leaves.
    Returns dict: norm2 -> list of tuples z.
    """
    n = len(G_int)
    U_frac, D_frac = exact_udu_decomp(G_int)
    U = [[float(U_frac[i][j]) for j in range(n)] for i in range(n)]
    D = [float(D_frac[i]) for i in range(n)]

    by_norm = defaultdict(list)
    z = [0] * n
    eps = 1e-6

    def dfs(level, rem, nonzero_seen):
        shift = 0.0
        row_u = U[level]
        for j in range(level + 1, n):
            zj = z[j]
            if zj:
                shift += row_u[j] * zj
        d_i = D[level]
        rad = math.sqrt(max(0.0, rem + eps) / d_i)
        center = -shift
        lo = math.ceil(center - rad - 1e-9)
        hi = math.floor(center + rad + 1e-9)
        if not nonzero_seen:
            if lo < 0:
                lo = 0
        if level == 0:
            for val in range(lo, hi + 1):
                if not nonzero_seen and val == 0:
                    continue
                z[0] = val
                # Quick float check then exact integer norm
                diff = val + shift
                if rem - d_i * diff * diff < -eps:
                    continue
                norm2 = 0
                for a in range(n):
                    za = z[a]
                    if za:
                        row_g = G_int[a]
                        acc = 0
                        for b in range(n):
                            zb = z[b]
                            if zb:
                                acc += row_g[b] * zb
                        norm2 += za * acc
                if 0 < norm2 <= max_norm2:
                    by_norm[norm2].append(tuple(z))
            z[0] = 0
            return

        for val in range(lo, hi + 1):
            diff = val + shift
            new_rem = rem - d_i * diff * diff
            if new_rem < -eps:
                continue
            z[level] = val
            dfs(level - 1, new_rem, nonzero_seen or (val != 0))
        z[level] = 0

    dfs(n - 1, float(max_norm2), False)
    return by_norm


# ============================================================================
# Module 1 & 2: Hexacode K_12 witness, frames X_k, and 207,900 relations
# ============================================================================

def mul_w(e):
    """Multiply Eisenstein integer a + b*omega by omega (omega^2 = -1 - omega)."""
    a, b = e
    return (-b, a - b)


def double_real_ip_eisenstein(e1, e2):
    """Exact integer 2 * Re(e1 * conj(e2)) for e1, e2 in Z[omega]."""
    a1, b1 = e1
    a2, b2 = e2
    return 2 * a1 * a2 + 2 * b1 * b2 - a1 * b2 - b1 * a2


def build_hexacode_gram(fourier_block):
    """
    Build the 12-vector Z-basis of the preimage in R^6 of [I_3 | fourier_block]
    mod 2, in the exact order of Section 1.2:
      twice unit vectors of last 3 coords (indices 5, 4, 3),
      their omega multiples,
      the 3 lifted rows,
      their omega multiples.
    Returns G_2 = 2 * G_raw (always an integer matrix).
    """
    zero = (0, 0)
    one = (1, 0)
    two = (2, 0)

    basis = []
    # Twice unit vectors of last three coordinates in order 2, 1, 0 (cols 5, 4, 3)
    for col in (5, 4, 3):
        v = [zero] * 6
        v[col] = two
        basis.append(v)
    # Their multiples by omega
    for i in range(3):
        basis.append([mul_w(x) for x in basis[i]])
    # The three displayed rows lifted to R
    for r in range(3):
        v = [zero] * 6
        v[r] = one
        for c in range(3):
            v[3 + c] = fourier_block[r][c]
        basis.append(v)
    # Their multiples by omega
    for i in range(6, 9):
        basis.append([mul_w(x) for x in basis[i]])

    G_2 = [[0] * 12 for _ in range(12)]
    for i in range(12):
        for j in range(12):
            G_2[i][j] = sum(
                double_real_ip_eisenstein(basis[i][k], basis[j][k]) for k in range(6)
            )
    return G_2


def canon_line(vec):
    for x in vec:
        if x != 0:
            return vec if x > 0 else tuple(-c for c in vec)
    return vec


def check_hexacode_witness(fourier_block, check_frames_and_relations=True):
    """
    Check the hexacode lattice construction:
      - G_raw = G_2 / 2 is integral with det = 729
      - squared minimum = 4 (i.e. G_2-norm 8), exactly 756 shortest vectors (378 lines)
      - if check_frames_and_relations:
          X_6 = 1701, all other X_k = 0 (k >= 1),
          and exactly 207,900 four-line relations (each appearing in 3 partitions).
    """
    G_2 = build_hexacode_gram(fourier_block)
    all_even = all(G_2[i][j] % 2 == 0 for i in range(12) for j in range(12))
    det_raw = det_exact(G_2) / (2 ** 12)

    max_g2_norm = 16 if check_frames_and_relations else 8
    by_norm = fincke_pohst_pairs(G_2, max_g2_norm)
    if not by_norm:
        return {"ok": False, "reason": "no nonzero vectors found"}

    min_g2 = min(by_norm.keys())
    min_raw = Fraction(min_g2, 2)
    shortest_lines = by_norm[min_g2]
    num_shortest_vectors = 2 * len(shortest_lines)

    info = {
        "ok": True,
        "all_even_G2": all_even,
        "det_raw": det_raw,
        "min_raw": min_raw,
        "num_shortest_vectors": num_shortest_vectors,
        "num_shortest_lines": len(shortest_lines),
        "G_raw": [[G_2[i][j] // 2 for j in range(12)] for i in range(12)] if all_even else None,
        "shortest_lines": shortest_lines,
        "frames": None,
        "frame_hist": None,
        "num_relations": None,
        "reasons": [],
    }

    if not all_even:
        info["ok"] = False
        info["reasons"].append("G_raw is not integral")
    if det_raw != 729:
        info["ok"] = False
        info["reasons"].append(f"det_raw={det_raw} != 729")
    if min_raw != 4:
        info["ok"] = False
        info["reasons"].append(f"min_raw={min_raw} != 4")
    if num_shortest_vectors != 756:
        info["ok"] = False
        info["reasons"].append(f"num_shortest_vectors={num_shortest_vectors} != 756")

    if not check_frames_and_relations or not info["ok"]:
        return info

    G_raw = info["G_raw"]
    # Frame vectors: raw squared norm 8 (G_2-norm 16), i.e. squared norm 4 after scaling to min 2
    norm8_lines = by_norm[16]
    frames = defaultdict(list)
    for v in norm8_lines:
        parity = tuple(c % 2 for c in v)
        frames[parity].append(v)

    zero_class = (0,) * 12
    if zero_class in frames:
        info["ok"] = False
        info["reasons"].append("zero parity class contains a norm-8 line")

    # Verify pairwise orthogonality within every parity class
    for parity, vecs in frames.items():
        for i in range(len(vecs)):
            for j in range(i + 1, len(vecs)):
                vi, vj = vecs[i], vecs[j]
                ip = sum(vi[a] * G_raw[a][b] * vj[b] for a in range(12) for b in range(12))
                if ip != 0:
                    info["ok"] = False
                    info["reasons"].append("non-orthogonal lines in same parity class")
                    break

    frame_hist = defaultdict(int)
    for vecs in frames.values():
        frame_hist[len(vecs)] += 1
    info["frames"] = frames
    info["frame_hist"] = dict(frame_hist)
    info["num_norm6_lines"] = len(by_norm[12])
    info["num_norm8_lines"] = len(norm8_lines)

    if dict(frame_hist) != {6: 1701}:
        info["ok"] = False
        info["reasons"].append(f"frame_hist={dict(frame_hist)} != {{6: 1701}}")

    # Reconstruct all four-line relations x + y + z + w = 0 directly from shortest_lines
    Gv = [
        tuple(sum(G_raw[r][c] * v[c] for c in range(12)) for r in range(12))
        for v in shortest_lines
    ]
    buckets = defaultdict(list)
    m = len(shortest_lines)
    for a in range(m):
        va = shortest_lines[a]
        gva = Gv[a]
        for b in range(a + 1, m):
            vb = shortest_lines[b]
            ip = sum(gva[k] * vb[k] for k in range(12))
            if ip <= 0:
                s_plus = canon_line(tuple(va[k] + vb[k] for k in range(12)))
                buckets[s_plus].append((a, b))
            if ip >= 0:
                s_minus = canon_line(tuple(va[k] - vb[k] for k in range(12)))
                buckets[s_minus].append((a, b))

    rel_counts = defaultdict(int)
    disjoint_violation = False
    for pairs in buckets.values():
        r = len(pairs)
        for i in range(r):
            a, b = pairs[i]
            for j in range(i + 1, r):
                c, d = pairs[j]
                if len({a, b, c, d}) != 4:
                    disjoint_violation = True
                    continue
                quad = tuple(sorted((a, b, c, d)))
                rel_counts[quad] += 1

    all_three_partitions = all(cnt == 3 for cnt in rel_counts.values())
    info["num_relations"] = len(rel_counts)
    if disjoint_violation or not all_three_partitions:
        info["ok"] = False
        info["reasons"].append("relation partition structure violated")
    if len(rel_counts) != 207900:
        info["ok"] = False
        info["reasons"].append(f"num_relations={len(rel_counts)} != 207900")

    return info


# ============================================================================
# Module 3: Section 2 rational certificate & Bernstein table verification
# ============================================================================

def check_section2_certificate(m_target=378, p_val=Fraction(169, 10)):
    """
    Independently verify every rational inequality, endpoint check, Gegenbauer
    tensor identity, symmetric affinity of C in tuv, and all 6 rows of the
    Bernstein table in Section 2.
    """
    reasons = []
    h = Fraction(1, 2)
    p = p_val
    c = Fraction(1785, 100)
    lam = Fraction(322, 1000)

    # Polynomials in t:
    # P(t) = (224 t^4 - 84 t^2 + 3) / 143
    P_poly = [Fraction(3, 143), Fraction(0), Fraction(-84, 143), Fraction(0), Fraction(224, 143)]
    # Q(t) = (11 t^2 - 1) / 10
    Q_poly = [Fraction(-1, 10), Fraction(0), Fraction(11, 10)]
    # F(t) = 1 + (17/2) P(t)
    F_poly = poly_add([Fraction(1)], poly_scale(P_poly, Fraction(17, 2)))

    # Verify Gegenbauer tensor identities symbolically (Section 2.3):
    # (a) Q in dim 11: tr((x x^T - I/11)(y y^T - I/11)) = t^2 - 1/11 = (10/11) Q(t)
    t_s, u_s, v_s = sp.symbols("t u v")
    Q_sym = (11 * t_s**2 - 1) / 10
    if sp.expand((t_s**2 - sp.Rational(1, 11)) - sp.Rational(10, 11) * Q_sym) != 0:
        reasons.append("Gegenbauer Q identity failed")
    # (b) P in dim 12: traceless tensor T(x) contraction with y^{\otimes 4}
    #     t^4 - (6/16) t^2 + (3/(16*14)) = (143/224) P(t)
    #     and trace in any two slots:
    #     coeff of (x \otimes x): 1 - (1/16)*(12 + 4) = 0
    #     coeff of I: -(1/16)*1 + (1/(16*14))*(12 + 2) = 0
    P_sym = (224 * t_s**4 - 84 * t_s**2 + 3) / 143
    contraction_diff = sp.expand(
        (t_s**4 - sp.Rational(6, 16) * t_s**2 + sp.Rational(3, 16 * 14))
        - sp.Rational(143, 224) * P_sym
    )
    tr_xx = Fraction(1) - Fraction(1, 16) * (12 + 4)
    tr_I = -Fraction(1, 16) + Fraction(1, 16 * 14) * (12 + 2)
    if contraction_diff != 0 or tr_xx != 0 or tr_I != 0:
        reasons.append("Gegenbauer P tensor tracelessness/contraction failed")

    # Endpoints
    Z0, b0 = Fraction(307, 10000), Fraction(0)
    Zh, bh = Fraction(-12, 1000), Fraction(1484, 10000)

    # Legendre basis in x = 4t - 1
    x_poly = [Fraction(-1), Fraction(4)]  # 4t - 1
    L0 = [Fraction(1)]
    L1 = x_poly
    L2 = poly_scale(poly_sub(poly_scale(poly_mul(x_poly, x_poly), Fraction(3)), [Fraction(1)]), Fraction(1, 2))
    L3 = poly_scale(
        poly_sub(
            poly_scale(poly_mul(poly_mul(x_poly, x_poly), x_poly), Fraction(5)),
            poly_scale(x_poly, Fraction(3)),
        ),
        Fraction(1, 2),
    )

    Z_star = poly_scale(
        poly_add(
            poly_add(poly_scale(L0, Fraction(-6040)), poly_scale(L1, Fraction(6620))),
            poly_add(poly_scale(L2, Fraction(-2895)), poly_scale(L3, Fraction(1028))),
        ),
        Fraction(1, 100000),
    )
    B_poly = poly_scale(
        poly_add(
            poly_add(poly_scale(L0, Fraction(68200)), poly_scale(L1, Fraction(-78530))),
            poly_add(poly_scale(L2, Fraction(34630)), poly_scale(L3, Fraction(-17310))),
        ),
        Fraction(1, 100000),
    )

    # Check (3) at t = 0: C(k,2)*(F(0) + 2*(k-2)*Z(0)) + lam * delta_k <= p for 2 <= k <= 12
    F0 = poly_eval(F_poly, Fraction(0))
    delta = {2: Fraction(0), 3: Fraction(0), 4: Fraction(4), 5: Fraction(10), 6: Fraction(-14)}
    for k in range(7, 13):
        delta[k] = -Fraction(46, 35) * math.comb(k, 4)

    slacks_at0 = {}
    for k in range(2, 13):
        lhs = math.comb(k, 2) * (F0 + 2 * (k - 2) * Z0) + lam * delta[k]
        slacks_at0[k] = p - lhs
    min_slack_at0 = min(slacks_at0.values())
    if min_slack_at0 < 0:
        reasons.append(f"eq:at0 violated, min slack = {min_slack_at0}")
    if p_val == Fraction(169, 10) and min_slack_at0 != Fraction(879, 17875):
        reasons.append(f"eq:at0 min slack {min_slack_at0} != 879/17875")

    # Check (4) at t = h: Z(h) < 0 and -4*c*Z(h) > (F(h) + b(h) - Z(h))^2
    Fh = poly_eval(F_poly, h)
    disc_h = -4 * c * Zh - (Fh + bh - Zh) ** 2
    if not (Zh < 0 and disc_h > 0):
        reasons.append(f"eq:atr at t=h failed: disc_h={disc_h}")

    # Check vertex (0, h, h) of (2): Z(0) + 2*Z(h) - 2*b(h)/45 > 0
    vertex_val = Z0 + 2 * Zh - Fraction(2, 45) * bh
    if vertex_val <= 0:
        reasons.append(f"vertex (0,h,h) failed: {vertex_val}")

    # Check final m contradiction: m^2 - m*F(1) - 2*m*(c - p) - 8190*p > 0 at m = m_target
    F1 = poly_eval(F_poly, Fraction(1))
    lin_coeff = F1 + 2 * (c - p)  # should be 11.4 = 57/5 when p = 16.9
    m_lhs = Fraction(m_target) ** 2 - lin_coeff * m_target - 8190 * p
    m_deriv = 2 * Fraction(m_target) - lin_coeff
    if m_lhs <= 0 or m_deriv <= 0:
        reasons.append(f"m={m_target} inequality failed: lhs={m_lhs}, deriv={m_deriv}")
    if m_target == 378 and p_val == Fraction(169, 10):
        if lin_coeff != Fraction(57, 5) or m_lhs != Fraction(819, 5):
            reasons.append(f"m=378 exact value mismatch: lin={lin_coeff}, lhs={m_lhs}")

    # Verify symbolically that C(t, u, v) is symmetric of total degree <= 5 and affine in e3 = tuv
    def to_sympy(poly, var):
        return sum(sp.Rational(a.numerator, a.denominator) * var**i for i, a in enumerate(poly))

    def W_star_sym(a, b, c_arg):
        return to_sympy(Z_star, a) + to_sympy(B_poly, a) * ((1 + a) ** 2 - 11 * (b - c_arg) ** 2) / 10

    C_sym = sp.expand(W_star_sym(t_s, u_s, v_s) + W_star_sym(u_s, v_s, t_s) + W_star_sym(v_s, t_s, u_s))
    C_deg = sp.Poly(C_sym, t_s, u_s, v_s).total_degree()
    sym_swap = sp.expand(C_sym - C_sym.subs({t_s: u_s, u_s: t_s}, simultaneous=True))
    sym_cyc = sp.expand(C_sym - C_sym.subs({t_s: u_s, u_s: v_s, v_s: t_s}, simultaneous=True))
    if C_deg > 5 or sym_swap != 0 or sym_cyc != 0:
        reasons.append(f"C(t,u,v) symmetry/degree check failed: deg={C_deg}")

    # Explicitly verify C(t, u, 1-t-u) = c0 + c1*e2 + c2*e2^2 + c3*e3 + c4*e2*e3 (affine in e3)
    C_slice = sp.expand(C_sym.subs(v_s, 1 - t_s - u_s))
    e2_expr = sp.expand(t_s * u_s + (t_s + u_s) * (1 - t_s - u_s))
    e3_expr = sp.expand(t_s * u_s * (1 - t_s - u_s))
    c0, c1, c2, c3, c4 = sp.symbols("c0 c1 c2 c3 c4")
    ansatz = sp.expand(c0 + c1 * e2_expr + c2 * e2_expr**2 + c3 * e3_expr + c4 * e2_expr * e3_expr)
    poly_diff = sp.Poly(C_slice - ansatz, t_s, u_s)
    sol_e = sp.solve(poly_diff.coeffs(), [c0, c1, c2, c3, c4])
    if not sol_e or sp.expand(C_slice - ansatz.subs(sol_e)) != 0:
        reasons.append("C(t,u,1-t-u) failed exact affine decomposition in e3=tuv")

    # Build the 6 univariate polynomials for the Bernstein table:
    # 1. B(t)
    # 2. -Z_*(t)
    neg_Z_star = poly_scale(Z_star, Fraction(-1))
    # 3. D(t) = -4*p*Z_*(t) - (F(t) + (1+t)^2 B(t) - Z_*(t))^2
    one_plus_t_sq = [Fraction(1), Fraction(2), Fraction(1)]
    inner_D = poly_sub(poly_add(F_poly, poly_mul(one_plus_t_sq, B_poly)), Z_star)
    D_poly = poly_sub(poly_scale(Z_star, -4 * p), poly_mul(inner_D, inner_D))

    def W_star_poly(a_p, b_p, c_p):
        # Z_*(a) + B(a) * ((1+a)^2 - 11*(b-c)^2) / 10
        za = poly_compose(Z_star, a_p)
        ba = poly_compose(B_poly, a_p)
        ap1 = poly_add([Fraction(1)], a_p)
        bmc = poly_sub(b_p, c_p)
        bracket = poly_sub(poly_mul(ap1, ap1), poly_scale(poly_mul(bmc, bmc), Fraction(11)))
        return poly_add(za, poly_scale(poly_mul(ba, bracket), Fraction(1, 10)))

    t_p = [Fraction(0), Fraction(1)]
    one_m_2t = [Fraction(1), Fraction(-2)]
    h_m_t = [h, Fraction(-1)]
    h_p = [h]

    # 4. C(t, t, 1-2t)
    C_diag = poly_add(
        poly_scale(W_star_poly(t_p, t_p, one_m_2t), Fraction(2)),
        W_star_poly(one_m_2t, t_p, t_p),
    )
    # 5. C(t, h-t, h)
    C_edge = poly_add(
        poly_add(W_star_poly(t_p, h_m_t, h_p), W_star_poly(h_m_t, h_p, t_p)),
        W_star_poly(h_p, t_p, h_m_t),
    )
    # 6. E(t) = W_*(t, h-t, h) + W_*(h-t, t, h) + W(h, t, h-t)
    #    W(h, t, h-t) = Z(h) - b(h) * Q((2t - h) / (1 + h))
    arg_Q = poly_scale(poly_sub(t_p, h_m_t), Fraction(1) / (1 + h))
    W_h_term = poly_sub([Zh], poly_scale(poly_compose(Q_poly, arg_Q), bh))
    E_poly = poly_add(
        poly_add(W_star_poly(t_p, h_m_t, h_p), W_star_poly(h_m_t, t_p, h_p)),
        W_h_term,
    )

    table_specs = [
        ("B", B_poly, Fraction(0), h, 3, Fraction(699, 10000)),
        ("-Z_*", neg_Z_star, Fraction(0), h, 3, Fraction(1287, 100000)),
        ("D", D_poly, Fraction(0), h, 10, Fraction(67, 100000)),
        ("C(t,t,1-2t)", C_diag, Fraction(1, 4), h, 5, Fraction(56, 1000000)),
        ("C(t,h-t,h)", C_edge, Fraction(0), h, 5, Fraction(56, 1000000)),
        ("E", E_poly, Fraction(0), h, 5, Fraction(38, 1000000)),
    ]

    bernstein_mins = {}
    for name, poly, lo, hi, deg_n, paper_lb in table_specs:
        mid = (lo + hi) / 2
        w = (hi - lo) / 2
        c_left = bernstein_coeffs(poly, lo, w, deg_n)
        c_right = bernstein_coeffs(poly, mid, w, deg_n)
        min_coeff = min(min(c_left), min(c_right))
        bernstein_mins[name] = float(min_coeff)
        if min_coeff <= 0:
            reasons.append(f"Bernstein {name} not strictly positive: min={float(min_coeff)}")
        if min_coeff < paper_lb:
            reasons.append(
                f"Bernstein {name} min={float(min_coeff):.8f} < table bound {float(paper_lb)}"
            )

    return {
        "ok": len(reasons) == 0,
        "reasons": reasons,
        "min_slack_at0": str(min_slack_at0),
        "disc_h": float(disc_h),
        "vertex_val": str(vertex_val),
        "m_lhs": str(m_lhs),
        "bernstein_mins": bernstein_mins,
    }


# ============================================================================
# Module 4: Section 4.4 trace/rank bound over ALL 7-vertex, 8-edge graphs
# ============================================================================

def check_section4_graphs(const_shift=64):
    """
    Enumerate every non-isomorphic simple graph on 7 vertices with 8 edges
    from NetworkX's Graph Atlas, prove completeness via orbit-stabilizer
    sum(7! / |Aut(G)|) == C(21, 8) = 203490, and compute the exact rational
    global minimum of Q_2(alpha) over alpha in [0, 1]^7 (with alpha_i = 0 for
    deg_i not in {1, 2}), plus verify Q_1(alpha*) >= Q_2(alpha*) > 0.
    """
    atlas = nx.graph_atlas_g()
    graphs = [G for G in atlas if G.number_of_nodes() == 7 and G.number_of_edges() == 8]

    labeled_total = 0
    global_min_q2 = None
    global_min_q1_at_opt = None
    reasons = []

    for idx, G in enumerate(graphs):
        aut = sum(1 for _ in nx.algorithms.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
        labeled_total += math.factorial(7) // aut

        nodes = list(G.nodes())
        deg = dict(G.degree())
        C = sum(deg[v] * (deg[v] - 1) // 2 for v in nodes)

        active = []
        for v in nodes:
            dv = deg[v]
            if dv in (1, 2):
                cv = 0
                for u in G.neighbors(v):
                    du = deg[u]
                    cv += 67 - 10 * dv - 15 * du + (5 if du >= 3 else 0)
                active.append((Fraction(cv, dv), dv, cv, v))
        active.sort(key=lambda item: item[0])

        const_term = Fraction(10 * C - const_shift)
        min_q2 = const_term
        best_alpha = {v: Fraction(0) for v in nodes}

        R_lo = Fraction(0)
        lin_lo = Fraction(0)
        prefix_alpha = {v: Fraction(0) for v in nodes}

        for slope, dv, cv, v in active:
            R_hi = R_lo + dv
            R_opt = -slope / 2
            if R_opt < R_lo:
                R_opt = R_lo
            elif R_opt > R_hi:
                R_opt = R_hi
            val = const_term + R_opt * R_opt + lin_lo + slope * (R_opt - R_lo)
            if val < min_q2:
                min_q2 = val
                best_alpha = dict(prefix_alpha)
                best_alpha[v] = (R_opt - R_lo) / dv
            prefix_alpha[v] = Fraction(1)
            R_lo = R_hi
            lin_lo += cv

        # Verify Q_1(best_alpha) >= Q_2(best_alpha) == min_q2
        R_val = sum(deg[v] * best_alpha[v] for v in nodes)
        edge_sum = Fraction(0)
        for u, v in G.edges():
            re = best_alpha[u] + best_alpha[v]
            edge_sum += re * (72 - 10 * deg[u] - 10 * deg[v] - 5 * re)
        S_val = Fraction(0)
        for v in nodes:
            nbrs = list(G.neighbors(v))
            for i in range(len(nbrs)):
                for j in range(i + 1, len(nbrs)):
                    S_val += best_alpha[nbrs[i]] * best_alpha[nbrs[j]]
        q1_val = const_term + R_val * R_val + edge_sum - 10 * S_val

        if q1_val < min_q2:
            reasons.append(f"graph {idx}: Q1 < Q2 ({q1_val} < {min_q2})")
        if min_q2 <= 0:
            reasons.append(f"graph {idx}: min_q2 = {min_q2} <= 0")

        if global_min_q2 is None or min_q2 < global_min_q2:
            global_min_q2 = min_q2
        if global_min_q1_at_opt is None or q1_val < global_min_q1_at_opt:
            global_min_q1_at_opt = q1_val

    expected_labeled = math.comb(21, 8)
    if labeled_total != expected_labeled:
        reasons.append(f"orbit-stabilizer count {labeled_total} != {expected_labeled}")

    return {
        "ok": len(reasons) == 0,
        "reasons": reasons,
        "num_iso_graphs": len(graphs),
        "labeled_total": labeled_total,
        "global_min_q2": str(global_min_q2),
        "global_min_q1_at_opt": str(global_min_q1_at_opt),
    }


# ============================================================================
# Module 5: Lemma 5.3 signed averages & Section 5.7 64-coset uniqueness + isometry
# ============================================================================

def enumerate_D6_mod_2D6():
    """Return 64 exact coset representatives of D_6 / 2D_6."""
    reps = []
    for mask in itertools.product((0, 1), repeat=6):
        if sum(mask) % 2 == 0:
            reps.append(tuple(mask))
            shifted = list(mask)
            shifted[0] += 2
            reps.append(tuple(shifted))
    assert len(reps) == 64
    return reps


def check_lemma_5_3():
    """
    Verify Lemma 5.3 (lem:internal) over all 64 classes d0 in D_6 / 2D_6:
      - k = 3: mean min ||D||^2 <= 11/4 < 15/4 = 6 - 9/4 for all 64 classes.
      - k = 4: mean min ||D||^2 <= 3 = 6 - 3 for all 64 classes; whenever
        equality (= 3) holds, the parity-correction patterns force z_0=z_1=z_2=z_3=0.
    """
    reps = enumerate_D6_mod_2D6()
    reasons = []
    max_mean_k3 = Fraction(0)
    max_mean_k4 = Fraction(0)
    k4_eq_classes = 0

    for k in (3, 4):
        # Fix s[0] = +1 to pair each s with -s (antisymmetric D(-s) = -D(s))
        half_signs = [(1,) + rest for rest in itertools.product((-1, 1), repeat=k - 1)]
        for d0 in reps:
            total_D2 = Fraction(0)
            flip_eqs = []
            flip_count = 0
            for s in half_signs:
                # Doubled coordinates: 2*v_j = 2*d0_j + sum_{i<k, i!=j} s_i
                u = [
                    2 * d0[j] + sum(s[i] for i in range(k) if i != j)
                    for j in range(6)
                ]
                w = []
                for val in u:
                    r = val % 4
                    w.append(-1 if r == 3 else r)
                delta = sum(w[j] - u[j] for j in range(6)) % 8
                if delta not in (0, 4):
                    reasons.append(f"unexpected delta={delta}")
                    continue
                base = sum(x * x for x in w)
                has_unit = any((val % 4) == 2 for val in u)
                has_half = any((val % 4) in (1, 3) for val in u)

                if delta == 0:
                    min_w2 = base
                elif has_unit:
                    min_w2 = base
                elif has_half:
                    min_w2 = base + 8
                    if k == 4:
                        flip_count += 1
                        prod_s = 1
                        for si in s:
                            prod_s *= si
                        # Check paper's formula w[j] = -(-1)^{d0[j]} * prod(s) * s[j]
                        for j in range(4):
                            expected_wj = -((-1) ** d0[j]) * prod_s * s[j]
                            if w[j] != expected_wj:
                                reasons.append(f"k=4 closed-form D_j mismatch at d0={d0}, s={s}")
                        # Equations D_0 z_0 = D_j z_j for j=1,2,3 (same as w_0 z_0 - w_j z_j = 0)
                        for j in range(1, 4):
                            row = [0, 0, 0, 0]
                            row[0] = w[0]
                            row[j] = -w[j]
                            flip_eqs.append(row)
                else:
                    min_w2 = base + 16
                total_D2 += Fraction(min_w2, 4)

            mean_D2 = total_D2 / len(half_signs)
            if k == 3:
                if mean_D2 > max_mean_k3:
                    max_mean_k3 = mean_D2
                if mean_D2 >= Fraction(15, 4):
                    reasons.append(f"k=3 violated at d0={d0}: mean={mean_D2}")
            else:
                if mean_D2 > max_mean_k4:
                    max_mean_k4 = mean_D2
                if mean_D2 > 3:
                    reasons.append(f"k=4 violated at d0={d0}: mean={mean_D2}")
                elif mean_D2 == 3:
                    k4_eq_classes += 1
                    if flip_count != 4:
                        reasons.append(f"k=4 equality flip_count={flip_count} != 4 at d0={d0}")
                    if rank_exact(flip_eqs) != 4:
                        reasons.append(f"k=4 equality does not force z=0 at d0={d0}")

    return {
        "ok": len(reasons) == 0,
        "reasons": reasons,
        "max_mean_k3": str(max_mean_k3),
        "max_mean_k4": str(max_mean_k4),
        "k4_eq_classes": k4_eq_classes,
    }


def dist2_to_D6(x_vec):
    """Exact squared Euclidean distance from x_vec in Q^6 to D_6."""
    rounded = []
    errs = []
    for x in x_vec:
        f = x.numerator // x.denominator
        if x - f <= Fraction(1, 2):
            r = f
            err = x - f
        else:
            r = f + 1
            err = (f + 1) - x
        rounded.append(r)
        errs.append(err)
    base = sum(e * e for e in errs)
    if sum(rounded) % 2 == 0:
        return base
    return base + (1 - 2 * max(errs))


def check_section5_uniqueness_and_isometry(witness_info):
    """
    1. Test all 64 horizontal classes z in D_6 / 2D_6 for x = (5/4)*1 + (1/2)*z
       over q = (1/2)*sum(n_i) and q - n_j (Section 5.7), proving uniqueness of
       the surviving class (z = 2*e_0, i.e. x = e_0 + (1/4)*1 mod D_6).
    2. Build exact Gram matrix 2 * G_recon of the reconstructed lattice L_recon.
    3. Extract a size-6 frame from hexacode K_12, construct its D_6, its 6
       exceptional lifts w_0..w_5, and u = (e_0 + (1/4)*1, q), forming an
       explicit unimodular M in GL(12, Z) with M G_raw M^T = 2 * G_recon.
    """
    reasons = []
    reps = enumerate_D6_mod_2D6()
    b_vecs = [
        [Fraction(0 if j == i else 1, 2) for j in range(6)]
        for i in range(6)
    ]

    survivors = []
    for z in reps:
        x = [Fraction(5, 4) + Fraction(z[j], 2) for j in range(6)]
        # Over q and over q - n_j, vertical norm^2 = 9/8, so need dist2 >= 7/8
        ok_z = dist2_to_D6(x) >= Fraction(7, 8)
        if ok_z:
            for j in range(6):
                xj = [x[k] - b_vecs[j][k] for k in range(6)]
                if dist2_to_D6(xj) < Fraction(7, 8):
                    ok_z = False
                    break
        if ok_z:
            survivors.append(z)

    if len(survivors) != 1:
        reasons.append(f"expected 1 surviving coset over q, got {len(survivors)}: {survivors}")
    else:
        z_uniq = survivors[0]
        # Verify z_uniq == 2*e_0 mod 2D_6 (all entries even, half-sum odd)
        if not (all(c % 2 == 0 for c in z_uniq) and (sum(c // 2 for c in z_uniq) % 2 == 1)):
            reasons.append(f"unique survivor {z_uniq} is not 2*e_0 mod 2D_6")

    # Build 2 * G_recon directly from Section 5.7 generators:
    # Basis vectors as (x_part, y_part) representing (x_part, sqrt(3) * y_part) in R^12
    # Doubled inner product = 2 * (<x, x'> + 3 * <y, y'>)
    zero6 = [Fraction(0)] * 6
    recon_basis = [
        ([Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)], zero6),
        ([Fraction(1), Fraction(-1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)], zero6),
        ([Fraction(0), Fraction(1), Fraction(-1), Fraction(0), Fraction(0), Fraction(0)], zero6),
        ([Fraction(0), Fraction(0), Fraction(1), Fraction(-1), Fraction(0), Fraction(0)], zero6),
        ([Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(-1), Fraction(0)], zero6),
        ([Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(-1)], zero6),
    ]
    for i in range(5):
        yi = [Fraction(1, 2) if j == i else Fraction(0) for j in range(6)]
        recon_basis.append((b_vecs[i], yi))
    x_q = [Fraction(5, 4) if j == 0 else Fraction(1, 4) for j in range(6)]
    y_q = [Fraction(1, 4)] * 6
    recon_basis.append((x_q, y_q))

    G_recon2 = [[0] * 12 for _ in range(12)]
    for i in range(12):
        xi, yi = recon_basis[i]
        for j in range(12):
            xj, yj = recon_basis[j]
            val = 2 * (sum(xi[k] * xj[k] for k in range(6)) + 3 * sum(yi[k] * yj[k] for k in range(6)))
            if val.denominator != 1:
                reasons.append(f"2*G_recon[{i}][{j}]={val} not integral")
            G_recon2[i][j] = val.numerator

    det_recon = det_exact(G_recon2)
    if det_recon != 729:
        reasons.append(f"det(2*G_recon)={det_recon} != 729")

    # Explicit unimodular isometry from hexacode K_12 to L_recon
    isometry_det = None
    isometry_exact = False
    if witness_info["ok"] and witness_info["frames"]:
        G_raw = witness_info["G_raw"]
        shortest_lines = witness_info["shortest_lines"]
        # Pick the first size-6 frame F = [f_0, ..., f_5]
        F = next(iter(witness_info["frames"].values()))
        # Precompute G_raw * f_i
        Gf = [
            [sum(G_raw[r][c] * f[c] for c in range(12)) for r in range(12)]
            for f in F
        ]
        # Basis of D_6 in hexacode coordinates
        d_rows = [
            tuple((F[0][k] + F[1][k]) // 2 for k in range(12)),
            tuple((F[0][k] - F[1][k]) // 2 for k in range(12)),
            tuple((F[1][k] - F[2][k]) // 2 for k in range(12)),
            tuple((F[2][k] - F[3][k]) // 2 for k in range(12)),
            tuple((F[3][k] - F[4][k]) // 2 for k in range(12)),
            tuple((F[4][k] - F[5][k]) // 2 for k in range(12)),
        ]
        # Extract the 6 exceptional lifts w_i with horizontal part b_i = (1 - e_i)/2
        w_by_idx = {}
        for v in shortest_lines:
            # 4 * c_j = v^T G_raw f_j
            four_c = [sum(v[k] * Gf[j][k] for k in range(12)) for j in range(6)]
            if four_c.count(0) == 1 and all(abs(x) == 2 for x in four_c if x != 0):
                u_idx = four_c.index(0)
                if u_idx in w_by_idx:
                    continue
                # Orient so the number of -2s is even
                neg_positions = [j for j in range(6) if four_c[j] == -2]
                v_oriented = v
                if len(neg_positions) % 2 == 1:
                    v_oriented = tuple(-c for c in v)
                    neg_positions = [j for j in range(6) if four_c[j] == 2]
                # Add sum_{j in neg_positions} e_j = sum_{j in neg_positions} f_j / 2
                corr = [0] * 12
                for j in neg_positions:
                    for k in range(12):
                        corr[k] += F[j][k]
                w_vec = tuple(v_oriented[k] + corr[k] // 2 for k in range(12))
                w_by_idx[u_idx] = w_vec

        if len(w_by_idx) != 6:
            reasons.append(f"found {len(w_by_idx)} exceptional directions in K_12, expected 6")
        else:
            w_list = [w_by_idx[i] for i in range(6)]
            # u = (f_0 - sum(f_j) + sum(w_i)) / 2
            u_num = [
                F[0][k] - sum(F[j][k] for j in range(6)) + sum(w_list[i][k] for i in range(6))
                for k in range(12)
            ]
            if any(c % 2 != 0 for c in u_num):
                reasons.append("u = (e_0 + 1/4*1, q) is not in K_12")
            else:
                u_vec = tuple(c // 2 for c in u_num)
                M = list(d_rows) + w_list[:5] + [u_vec]
                isometry_det = det_exact(M)
                # Compute M * G_raw * M^T
                MG = [
                    [sum(M[i][k] * G_raw[k][j] for k in range(12)) for j in range(12)]
                    for i in range(12)
                ]
                MGMT = [
                    [sum(MG[i][k] * M[j][k] for k in range(12)) for j in range(12)]
                    for i in range(12)
                ]
                isometry_exact = (abs(isometry_det) == 1) and (MGMT == G_recon2)
                if not isometry_exact:
                    reasons.append(f"isometry failed: det(M)={isometry_det}, gram_match={MGMT == G_recon2}")

    return {
        "ok": len(reasons) == 0,
        "reasons": reasons,
        "num_survivors": len(survivors),
        "unique_survivor": survivors[0] if len(survivors) == 1 else None,
        "det_recon": str(det_recon),
        "isometry_det": str(isometry_det),
        "isometry_exact": isometry_exact,
    }


# ============================================================================
# Main driver + Negative Controls
# ============================================================================

def main():
    one = (1, 0)
    w = (0, 1)
    w2 = (-1, -1)

    # True hexacode Fourier block (omega^{ij})_{0 <= i,j <= 2}
    true_fourier = [
        [one, one, one],
        [one, w, w2],
        [one, w2, w],
    ]

    print("=== 1. Hexacode K_12 witness, frames X_k, and 207,900 relations ===")
    witness = check_hexacode_witness(true_fourier, check_frames_and_relations=True)
    print(
        f"ok={witness['ok']}, det={witness['det_raw']}, min={witness['min_raw']}, "
        f"shortest={witness['num_shortest_vectors']}, frames={witness['frame_hist']}, "
        f"relations={witness['num_relations']}"
    )

    print("=== 2. Section 2 exact rational certificate & Bernstein table ===")
    sec2 = check_section2_certificate(m_target=378, p_val=Fraction(169, 10))
    print(
        f"ok={sec2['ok']}, min_slack_at0={sec2['min_slack_at0']}, "
        f"vertex={sec2['vertex_val']}, m378_lhs={sec2['m_lhs']}, "
        f"bernstein_mins={sec2['bernstein_mins']}"
    )

    print("=== 3. Section 4.4 trace/rank bound over all 7-vertex 8-edge graphs ===")
    sec4 = check_section4_graphs(const_shift=64)
    print(
        f"ok={sec4['ok']}, iso_graphs={sec4['num_iso_graphs']}, "
        f"labeled_total={sec4['labeled_total']}, min_Q2={sec4['global_min_q2']}"
    )

    print("=== 4. Lemma 5.3 signed averages over all 64 classes of D_6/2D_6 ===")
    lem53 = check_lemma_5_3()
    print(
        f"ok={lem53['ok']}, max_mean_k3={lem53['max_mean_k3']}, "
        f"max_mean_k4={lem53['max_mean_k4']}, k4_eq_classes={lem53['k4_eq_classes']}"
    )

    print("=== 5. Section 5.7 64-coset uniqueness & unimodular isometry to K_12 ===")
    sec57 = check_section5_uniqueness_and_isometry(witness)
    print(
        f"ok={sec57['ok']}, survivors={sec57['num_survivors']}, "
        f"det_recon={sec57['det_recon']}, isometry_det={sec57['isometry_det']}, "
        f"isometry_exact={sec57['isometry_exact']}"
    )

    print("=== 6. Negative controls (must ALL be rejected) ===")
    # Control A: corrupt one entry of the hexacode Fourier block (omega -> 1)
    corrupt_fourier = [
        [one, one, one],
        [one, w, w2],
        [one, w2, one],
    ]
    ctrl_witness = check_hexacode_witness(corrupt_fourier, check_frames_and_relations=False)
    print(
        f"Control A (corrupt hexacode): ok={ctrl_witness['ok']}, "
        f"min={ctrl_witness['min_raw']}, shortest={ctrl_witness['num_shortest_vectors']}"
    )

    # Control B: shifted target m = 377 (cannot contradict, since K_12 has m = 378)
    ctrl_m377 = check_section2_certificate(m_target=377, p_val=Fraction(169, 10))
    print(f"Control B (shifted m=377): ok={ctrl_m377['ok']}, m377_lhs={ctrl_m377['m_lhs']}")

    # Control C: corrupted certificate parameter p = 16.85 (violates eq:at0 at k=6)
    ctrl_p = check_section2_certificate(m_target=378, p_val=Fraction(1685, 100))
    print(f"Control C (corrupted p=16.85): ok={ctrl_p['ok']}, min_slack_at0={ctrl_p['min_slack_at0']}")

    all_passed = witness["ok"] and sec2["ok"] and sec4["ok"] and lem53["ok"] and sec57["ok"]
    all_controls_rejected = (not ctrl_witness["ok"]) and (not ctrl_m377["ok"]) and (not ctrl_p["ok"])

    # Coverage is PART because the continuous/analytic upper-bound proof over all
    # 12-dimensional real lattices is not exhaustively verified by finite computation.
    result = "PART" if all_passed else "FAILS"
    control = "REJECTED" if all_controls_rejected else "ACCEPTED"

    summary = {
        "result": result,
        "checked": (
            "Hexacode K_12 witness via exact Fincke-Pohst enumeration (min^2=4, 756 shortest vectors, "
            "X_6=1701, 207900 four-line relations); complete Section 2 exact rational certificate, "
            "Gegenbauer identities, C affinity in tuv, and all 6 Bernstein table rows on both halves; "
            "Section 4.4 exact rational Q_2/Q_1 positivity on all 7-vertex 8-edge graphs; "
            "Lemma 5.3 signed averages (k=3,4) over all 64 classes of D_6/2D_6; "
            "Section 5.7 64-coset uniqueness over q and explicit GL(12,Z) isometry L_recon ~= K_12"
        ),
        "not_checked": (
            "Continuous/analytic upper-bound and uniqueness proof steps over all 12-dimensional real "
            "Euclidean lattices (Sections 2.1-2.4 parity-class reductions, Section 3 E_8/E_7 bounds, "
            "Sections 4.1-4.3 & 4.5 incidence counting, Sections 5.1-5.6 layer/code bounds)"
        ),
        "control": control,
        "numbers": (
            f"det(K12)={witness['det_raw']}, min^2={witness['min_raw']}, "
            f"|Min(K12)|={witness['num_shortest_vectors']}, X_6={witness['frame_hist'].get(6, 0) if witness['frame_hist'] else 0}, "
            f"relations={witness['num_relations']}, slack_at0={sec2['min_slack_at0']}, "
            f"m378_lhs={sec2['m_lhs']}, graphs_7_8={sec4['num_iso_graphs']} (labeled={sec4['labeled_total']}), "
            f"min_Q2={sec4['global_min_q2']}, lem53_max_k3={lem53['max_mean_k3']}, "
            f"lem53_max_k4={lem53['max_mean_k4']}, q_survivors={sec57['num_survivors']}, "
            f"isom_det={sec57['isometry_det']}, ctrlA_min^2={ctrl_witness['min_raw']}, "
            f"ctrlB_m377_lhs={ctrl_m377['m_lhs']}, ctrlC_slack={ctrl_p['min_slack_at0']}"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
