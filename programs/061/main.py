import json
import math
from fractions import Fraction
import numpy as np


# ============================================================================
# Exact arithmetic and linear algebra utilities (Z, Q, Q(i), Q(omega), F_2)
# Zero floating-point types used anywhere.
# ============================================================================

def rank_int_bareiss(rows) -> int:
    """Exact rank over Q of an integer matrix via fraction-free Bareiss elimination."""
    if not rows:
        return 0
    mat = [[int(v) for v in row] for row in rows]
    m, n = len(mat), len(mat[0])
    r = 0
    prev_piv = 1
    for col in range(n):
        piv = None
        for i in range(r, m):
            if mat[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            mat[r], mat[piv] = mat[piv], mat[r]
        pv = mat[r][col]
        mr = mat[r]
        for i in range(r + 1, m):
            mi = mat[i]
            factor = mi[col]
            for j in range(col + 1, n):
                num = mi[j] * pv - factor * mr[j]
                assert num % prev_piv == 0
                mi[j] = num // prev_piv
            mi[col] = 0
        prev_piv = pv
        r += 1
        if r == m:
            break
    return r


def rank_rational(rows) -> int:
    """Exact rank over Q of a matrix of Fractions by clearing row denominators."""
    if not rows:
        return 0
    int_rows = []
    for row in rows:
        f_row = [Fraction(v) for v in row]
        denom_lcm = 1
        for v in f_row:
            denom_lcm = math.lcm(denom_lcm, v.denominator)
        int_rows.append([int(v * denom_lcm) for v in f_row])
    return rank_int_bareiss(int_rows)


def rank_f2(rows) -> int:
    """Exact rank over F_2 of a binary matrix."""
    if not rows:
        return 0
    mat = [[int(v) & 1 for v in row] for row in rows]
    m, n = len(mat), len(mat[0])
    r = 0
    for col in range(n):
        piv = None
        for i in range(r, m):
            if mat[i][col]:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        mr = mat[r]
        for i in range(r + 1, m):
            if mat[i][col]:
                mi = mat[i]
                for j in range(col, n):
                    mi[j] ^= mr[j]
        r += 1
        if r == m:
            break
    return r


# Gaussian rationals Q(i) represented as (re, im) pairs
def qi_is_zero(z) -> bool:
    return z[0] == 0 and z[1] == 0


def qi_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def qi_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def qi_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qi_conj(a):
    return (a[0], -a[1])


def qi_inv(a):
    d = a[0] * a[0] + a[1] * a[1]
    return (a[0] / d, -a[1] / d)


def rank_gaussian(mat_re: np.ndarray, mat_im: np.ndarray) -> int:
    """Exact rank over Q(i) via Fraction Gaussian elimination."""
    m, n = mat_re.shape
    mat = [
        [(Fraction(int(mat_re[i, j])), Fraction(int(mat_im[i, j]))) for j in range(n)]
        for i in range(m)
    ]
    r = 0
    for col in range(n):
        piv = None
        for i in range(r, m):
            if not qi_is_zero(mat[i][col]):
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv_pv = qi_inv(mat[r][col])
        row_r = mat[r]
        for j in range(col, n):
            row_r[j] = qi_mul(row_r[j], inv_pv)
        for i in range(r + 1, m):
            factor = mat[i][col]
            if not qi_is_zero(factor):
                row_i = mat[i]
                for j in range(col, n):
                    row_i[j] = qi_sub(row_i[j], qi_mul(factor, row_r[j]))
        r += 1
        if r == m:
            break
    return r


def qmat_mul(A, B):
    Ar, Ai = A
    Br, Bi = B
    return (Ar @ Br - Ai @ Bi, Ar @ Bi + Ai @ Br)


def qmat_conj_t(A):
    return (A[0].T, -A[1].T)


def qmat_kron(A, B):
    Ar, Ai = A
    Br, Bi = B
    return (np.kron(Ar, Br) - np.kron(Ai, Bi), np.kron(Ar, Bi) + np.kron(Ai, Br))


def qmat_eq(A, B) -> bool:
    return bool(np.array_equal(A[0], B[0]) and np.array_equal(A[1], B[1]))


# Eisenstein integers Z[omega], omega^2 + omega + 1 = 0, elements (p, q) = p + q*omega
def qw_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def qw_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


def qw_conj(a):
    return (a[0] - a[1], -a[1])


def qw_norm2(a) -> int:
    return a[0] * a[0] - a[0] * a[1] + a[1] * a[1]


# ============================================================================
# 1. Unsigned Fano multiplication, Octonions, and Sedenions (Cayley-Dickson)
# ============================================================================

def cd_basis_mul(level: int, i: int, j: int):
    """
    Cayley-Dickson doubling (a, b)(c, d) = (ac - d* b, da + b c*).
    Returns (sign, idx) such that e_i * e_j = sign * e_idx.
    """
    if level == 0:
        return (1, 0)
    half = 1 << (level - 1)
    if i < half and j < half:
        return cd_basis_mul(level - 1, i, j)
    if i < half and j >= half:
        s, k = cd_basis_mul(level - 1, j - half, i)
        return (s, k + half)
    if i >= half and j < half:
        conj_j = 1 if j == 0 else -1
        s, k = cd_basis_mul(level - 1, i - half, j)
        return (s * conj_j, k + half)
    conj_d = 1 if (j - half) == 0 else -1
    s, k = cd_basis_mul(level - 1, j - half, i - half)
    return (-conj_d * s, k)


def build_cd_tables(level: int):
    n = 1 << level
    sign_tbl = [[0] * n for _ in range(n)]
    idx_tbl = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            s, k = cd_basis_mul(level, i, j)
            sign_tbl[i][j] = s
            idx_tbl[i][j] = k
    return sign_tbl, idx_tbl


def check_unsigned_fano(sign_tbl, idx_tbl):
    if len(sign_tbl) != 8 or len(idx_tbl) != 8:
        return False, {"error": "wrong_dim"}
    comm_viol = 0
    for a in range(8):
        for b in range(8):
            if sign_tbl[a][b] != sign_tbl[b][a] or idx_tbl[a][b] != idx_tbl[b][a]:
                comm_viol += 1
    assoc_viol = 0
    for a in range(8):
        for b in range(8):
            for c in range(8):
                s1 = sign_tbl[a][b] * sign_tbl[idx_tbl[a][b]][c]
                k1 = idx_tbl[idx_tbl[a][b]][c]
                s2 = sign_tbl[b][c] * sign_tbl[a][idx_tbl[b][c]]
                k2 = idx_tbl[a][idx_tbl[b][c]]
                if s1 != s2 or k1 != k2:
                    assoc_viol += 1
    # Verify PG(2, F_2) incidence structure: 7 points, 7 lines of size 3, unique line per pair,
    # unique intersection per pair of distinct lines.
    lines = set()
    for a in range(1, 8):
        for b in range(a + 1, 8):
            c = idx_tbl[a][b]
            if c != 0 and c != a and c != b:
                lines.add(tuple(sorted((a, b, c))))
    lines_list = sorted(lines)
    pair_line_ok = all(
        sum(1 for L in lines_list if a in L and b in L) == 1
        for a in range(1, 8)
        for b in range(a + 1, 8)
    )
    line_inter_ok = all(
        len(set(lines_list[i]) & set(lines_list[j])) == 1
        for i in range(len(lines_list))
        for j in range(i + 1, len(lines_list))
    )
    ok = (
        comm_viol == 0
        and assoc_viol == 0
        and len(lines_list) == 7
        and pair_line_ok
        and line_inter_ok
    )
    return ok, {
        "comm_viol": comm_viol,
        "assoc_viol": assoc_viol,
        "fano_lines": len(lines_list),
    }


def check_octonions(sign_tbl, idx_tbl):
    if len(sign_tbl) != 8 or len(idx_tbl) != 8:
        return False, {"error": "wrong_dim"}
    index_xor_ok = all(idx_tbl[a][b] == (a ^ b) for a in range(8) for b in range(8))
    unit_ok = all(sign_tbl[0][a] == 1 and sign_tbl[a][0] == 1 for a in range(8))
    im_sq_ok = all(sign_tbl[a][a] == -1 for a in range(1, 8))
    anticomm_ok = all(
        sign_tbl[a][b] == -sign_tbl[b][a]
        for a in range(1, 8)
        for b in range(a + 1, 8)
    )

    assoc_eq = 0
    anti_assoc = 0
    other_assoc = 0
    lin_alt_viol = 0
    moufang_viol = 0

    for a in range(8):
        for b in range(8):
            for c in range(8):
                # 3-coboundary of sign 2-cochain
                s1 = sign_tbl[a][b] * sign_tbl[idx_tbl[a][b]][c]
                k1 = idx_tbl[idx_tbl[a][b]][c]
                s2 = sign_tbl[b][c] * sign_tbl[a][idx_tbl[b][c]]
                k2 = idx_tbl[a][idx_tbl[b][c]]
                if k1 == k2 and s1 == s2:
                    assoc_eq += 1
                elif k1 == k2 and s1 == -s2:
                    anti_assoc += 1
                else:
                    other_assoc += 1

                # Linearized left alternativity: (e_a e_b + e_b e_a) e_c == e_a(e_b e_c) + e_b(e_a e_c)
                lhs = [0] * 8
                rhs = [0] * 8
                lhs[idx_tbl[idx_tbl[a][b]][c]] += sign_tbl[a][b] * sign_tbl[idx_tbl[a][b]][c]
                lhs[idx_tbl[idx_tbl[b][a]][c]] += sign_tbl[b][a] * sign_tbl[idx_tbl[b][a]][c]
                rhs[idx_tbl[a][idx_tbl[b][c]]] += sign_tbl[b][c] * sign_tbl[a][idx_tbl[b][c]]
                rhs[idx_tbl[b][idx_tbl[a][c]]] += sign_tbl[a][c] * sign_tbl[b][idx_tbl[a][c]]
                if lhs != rhs:
                    lin_alt_viol += 1

                # Linearized right alternativity: e_c (e_a e_b + e_b e_a) == (e_c e_a) e_b + (e_c e_b) e_a
                lhs = [0] * 8
                rhs = [0] * 8
                lhs[idx_tbl[c][idx_tbl[a][b]]] += sign_tbl[a][b] * sign_tbl[c][idx_tbl[a][b]]
                lhs[idx_tbl[c][idx_tbl[b][a]]] += sign_tbl[b][a] * sign_tbl[c][idx_tbl[b][a]]
                rhs[idx_tbl[idx_tbl[c][a]][b]] += sign_tbl[c][a] * sign_tbl[idx_tbl[c][a]][b]
                rhs[idx_tbl[idx_tbl[c][b]][a]] += sign_tbl[c][b] * sign_tbl[idx_tbl[c][b]][a]
                if lhs != rhs:
                    lin_alt_viol += 1

                # Left Moufang on basis triples: ((e_a e_b) e_a) e_c == e_a (e_b (e_a e_c))
                ab_k, ab_s = idx_tbl[a][b], sign_tbl[a][b]
                aba_k, aba_s = idx_tbl[ab_k][a], ab_s * sign_tbl[ab_k][a]
                ml_k, ml_s = idx_tbl[aba_k][c], aba_s * sign_tbl[aba_k][c]
                ac_k, ac_s = idx_tbl[a][c], sign_tbl[a][c]
                bac_k, bac_s = idx_tbl[b][ac_k], ac_s * sign_tbl[b][ac_k]
                mr_k, mr_s = idx_tbl[a][bac_k], bac_s * sign_tbl[a][bac_k]
                if ml_k != mr_k or ml_s != mr_s:
                    moufang_viol += 1

    # Composition norm check N(xy) = N(x)N(y) on dense integer octonions
    def oct_mul(x, y):
        out = [0] * 8
        for i in range(8):
            if x[i]:
                for j in range(8):
                    if y[j]:
                        out[idx_tbl[i][j]] += x[i] * y[j] * sign_tbl[i][j]
        return out

    samples = [
        [1, 2, -1, 3, 0, -2, 1, 4],
        [2, -3, 1, 0, 5, -1, 2, -1],
        [-1, 1, 1, 1, 1, 1, 1, 1],
    ]
    norm_ok = all(
        sum(v * v for v in oct_mul(x, y)) == sum(v * v for v in x) * sum(v * v for v in y)
        for x in samples
        for y in samples
    )

    ok = (
        index_xor_ok
        and unit_ok
        and im_sq_ok
        and anticomm_ok
        and anti_assoc == 168
        and other_assoc == 0
        and lin_alt_viol == 0
        and moufang_viol == 0
        and norm_ok
    )
    return ok, {
        "assoc_eq": assoc_eq,
        "anti_assoc": anti_assoc,
        "lin_alt_viol": lin_alt_viol,
        "moufang_viol": moufang_viol,
        "norm_ok": norm_ok,
    }


def check_sedenions(sign_tbl, idx_tbl):
    if len(sign_tbl) != 16 or len(idx_tbl) != 16:
        return False, {"error": "wrong_dim"}

    def sed_mul(x, y):
        out = [0] * 16
        for i in range(16):
            if x[i]:
                for j in range(16):
                    if y[j]:
                        out[idx_tbl[i][j]] += x[i] * y[j] * sign_tbl[i][j]
        return out

    def binomial_prod_is_zero(a, s_b, b, c, s_d, d) -> bool:
        acc = {}
        for k, val in (
            (idx_tbl[a][c], sign_tbl[a][c]),
            (idx_tbl[a][d], s_d * sign_tbl[a][d]),
            (idx_tbl[b][c], s_b * sign_tbl[b][c]),
            (idx_tbl[b][d], s_b * s_d * sign_tbl[b][d]),
        ):
            acc[k] = acc.get(k, 0) + val
        return all(v == 0 for v in acc.values())

    # Paper witnesses from GATE-II05-04
    w_signs = (
        idx_tbl[10][4] == 14
        and sign_tbl[10][4] == -1
        and idx_tbl[1][15] == 14
        and sign_tbl[1][15] == -1
    )
    w1 = binomial_prod_is_zero(1, 1, 10, 4, -1, 15)
    w2 = binomial_prod_is_zero(3, 1, 10, 6, -1, 15)

    # Exhaustive enumeration of all unordered pairs of 2-basis binomials (e_a + e_b)(e_c + s e_d) = 0
    quartets = []
    pairs = [(a, b) for a in range(16) for b in range(a + 1, 16)]
    for i in range(len(pairs)):
        a, b = pairs[i]
        for j in range(i + 1, len(pairs)):
            c, d = pairs[j]
            for s in (-1, 1):
                if binomial_prod_is_zero(a, 1, b, c, s, d):
                    quartets.append((a, b, c, d, s))

    struct_ok = all(
        1 <= a < c <= 7
        and 9 <= b <= 15
        and 9 <= d <= 15
        and b != d
        and binomial_prod_is_zero(a, -1, b, c, -s, d)
        and binomial_prod_is_zero(c, s, d, a, 1, b)
        for (a, b, c, d, s) in quartets
    )

    # Direct verification that alternativity fails: ((e_1+e_10)^2)(e_4-e_15) != (e_1+e_10)((e_1+e_10)(e_4-e_15))
    x = [0] * 16
    x[1], x[10] = 1, 1
    y = [0] * 16
    y[4], y[15] = 1, -1
    alt_broken = sed_mul(sed_mul(x, x), y) != sed_mul(x, sed_mul(x, y))

    ok = w_signs and w1 and w2 and len(quartets) == 84 and struct_ok and alt_broken
    return ok, {
        "zero_divisor_quartets": len(quartets),
        "witnesses_ok": w_signs and w1 and w2,
        "alt_broken": alt_broken,
    }


# ============================================================================
# 2. Paige's Simple Moufang Loop M_120 in Oct(F_2) (Zorn Vector-Matrices)
# ============================================================================

def dot3_f2(p: int, q: int) -> int:
    m = p & q
    return (m & 1) ^ ((m >> 1) & 1) ^ ((m >> 2) & 1)


def cross3_f2(p: int, q: int) -> int:
    p0, p1, p2 = p & 1, (p >> 1) & 1, (p >> 2) & 1
    q0, q1, q2 = q & 1, (q >> 1) & 1, (q >> 2) & 1
    r0 = (p1 & q2) ^ (p2 & q1)
    r1 = (p2 & q0) ^ (p0 & q2)
    r2 = (p0 & q1) ^ (p1 & q0)
    return r0 | (r1 << 1) | (r2 << 2)


def zorn_mul_f2(x: int, y: int) -> int:
    a, d, u, v = x & 1, (x >> 1) & 1, (x >> 2) & 7, (x >> 5) & 7
    ap, dp, up, vp = y & 1, (y >> 1) & 1, (y >> 2) & 7, (y >> 5) & 7
    na = (a & ap) ^ dot3_f2(u, vp)
    nd = dot3_f2(v, up) ^ (d & dp)
    nu = (up if a else 0) ^ (u if dp else 0) ^ cross3_f2(v, vp)
    nv = (v if ap else 0) ^ (vp if d else 0) ^ cross3_f2(u, up)
    return na | (nd << 1) | (nu << 2) | (nv << 5)


def zorn_norm_f2(x: int) -> int:
    return ((x & 1) & ((x >> 1) & 1)) ^ dot3_f2((x >> 2) & 7, (x >> 5) & 7)


def build_paige_loop():
    norm_mult_ok = True
    for x in range(256):
        nx = zorn_norm_f2(x)
        for y in range(256):
            if zorn_norm_f2(zorn_mul_f2(x, y)) != (nx & zorn_norm_f2(y)):
                norm_mult_ok = False
                break
        if not norm_mult_ok:
            break

    elems = [x for x in range(256) if zorn_norm_f2(x) == 1]
    idx_of = {x: i for i, x in enumerate(elems)}
    n = len(elems)
    mul = np.zeros((n, n), dtype=np.uint8)
    for i, x in enumerate(elems):
        for j, y in enumerate(elems):
            mul[i, j] = idx_of[zorn_mul_f2(x, y)]

    tr0 = sum(1 for x in elems if ((x & 1) ^ ((x >> 1) & 1)) == 0)
    tr1 = n - tr0
    q0_0 = sum(1 for x in elems if dot3_f2((x >> 2) & 7, (x >> 5) & 7) == 0)
    q0_1 = n - q0_0
    idemp = sum(1 for x in range(256) if x != 0 and x != 3 and zorn_mul_f2(x, x) == x)
    return mul, (tr0, tr1), (q0_0, q0_1), norm_mult_ok, idemp


def normal_closure_size(mul: np.ndarray, inv: np.ndarray, e: int, g: int) -> int:
    """Normal closure of g in a loop via conjugates T_x and inner mappings L_{x,y}, R_{x,y}."""
    n = mul.shape[0]
    S = {e, g, int(inv[g])}
    for x in range(n):
        S.add(int(mul[inv[x], mul[g, x]]))
    changed = True
    while changed and len(S) < n:
        changed = False
        cur = list(S)
        for a in cur:
            ia = int(inv[a])
            if ia not in S:
                S.add(ia)
                changed = True
            for b in cur:
                p = int(mul[a, b])
                if p not in S:
                    S.add(p)
                    changed = True
                    if len(S) == n:
                        return n
        if not changed and len(S) < n:
            for a in list(S):
                for x in range(n):
                    c = int(mul[inv[x], mul[a, x]])
                    if c not in S:
                        S.add(c)
                        changed = True
                        if len(S) == n:
                            return n
        if not changed and len(S) < n:
            for a in list(S):
                for x in range(n):
                    xa = int(mul[x, a])
                    ax = int(mul[a, x])
                    for y in range(n):
                        lxy = int(mul[inv[mul[y, x]], mul[y, xa]])
                        if lxy not in S:
                            S.add(lxy)
                            changed = True
                            if len(S) == n:
                                return n
                        rxy = int(mul[mul[ax, y], inv[mul[x, y]]])
                        if rxy not in S:
                            S.add(rxy)
                            changed = True
                            if len(S) == n:
                                return n
    return len(S)


def check_paige_loop(mul: np.ndarray, trace_counts, q0_counts, norm_mult_ok: bool):
    n = mul.shape[0]
    if mul.shape != (120, 120):
        return False, {"order": n}

    arange_n = np.arange(n, dtype=np.uint8)
    is_latin = all(len(set(mul[i].tolist())) == n for i in range(n)) and all(
        len(set(mul[:, j].tolist())) == n for j in range(n)
    )

    ident = None
    for i in range(n):
        if np.array_equal(mul[i], arange_n) and np.array_equal(mul[:, i], arange_n):
            ident = i
            break

    inv = np.zeros(n, dtype=np.uint8)
    has_two_sided_inv = False
    if ident is not None and is_latin:
        has_two_sided_inv = True
        for x in range(n):
            matches = np.where(mul[x] == ident)[0]
            if len(matches) != 1:
                has_two_sided_inv = False
                break
            inv_x = int(matches[0])
            if int(mul[inv_x, x]) != ident:
                has_two_sided_inv = False
                break
            inv[x] = inv_x

    # Exhaustive check of all 120^3 = 1,728,000 triples for Left, Right, Middle Moufang identities
    moufang_left_viol = 0
    moufang_right_viol = 0
    moufang_mid_viol = 0
    non_assoc = 0
    for x in range(n):
        mx = mul[x]
        xm = mul[:, x]

        # Left Moufang: ((xy)x)z == x(y(xz))
        a = mul[mx, x]
        moufang_left_viol += int(np.count_nonzero(mul[a] != mul[x, mul[:, mx]]))

        # Right Moufang: ((zx)y)x == z(x(yx))
        b = mul[x, xm]
        moufang_right_viol += int(np.count_nonzero(mul[mul[xm, :], x] != mul[:, b]))

        # Middle Moufang: (xy)(zx) == x((yz)x)
        moufang_mid_viol += int(np.count_nonzero(mul[np.ix_(mx, xm)] != mul[x, mul[mul, x]]))

        # Associativity check: (xy)z vs x(yz)
        non_assoc += int(np.count_nonzero(mul[mx] != mul[x, mul]))

    moufang_viol = moufang_left_viol + moufang_right_viol + moufang_mid_viol

    is_simple = False
    if is_latin and ident is not None and has_two_sided_inv and moufang_viol == 0:
        is_simple = all(
            normal_closure_size(mul, inv, ident, g) == n
            for g in range(n)
            if g != ident
        )

    ok = (
        norm_mult_ok
        and n == 120
        and is_latin
        and ident is not None
        and has_two_sided_inv
        and moufang_viol == 0
        and non_assoc > 0
        and is_simple
        and trace_counts == (64, 56)
        and q0_counts == (36, 84)
    )
    return ok, {
        "order": n,
        "trace_split": trace_counts,
        "q0_split": q0_counts,
        "moufang_viol": moufang_viol,
        "non_assoc_triples": non_assoc,
        "is_simple": is_simple,
    }


# ============================================================================
# 3. Walsh-Bloch Transform on S_4 = F_2^2, Positivity Cascade 16 -> 8 -> 2,
#    and Isotropic Qubit SIC-POVM Tetrahedron at lambda = 1/sqrt(3)
# ============================================================================

def check_walsh_bloch(lambda_sq_crit: Fraction):
    # S_4 = {(0,0), (0,1), (1,0), (1,1)} indexed 0..3
    pts = [(0, 0), (0, 1), (1, 0), (1, 1)]
    tables = []
    for mask in range(16):
        q = [(mask >> i) & 1 for i in range(4)]
        c0 = Fraction(sum(q), 4)
        c1 = Fraction(sum(q[i] * (1 if pts[i][0] == 0 else -1) for i in range(4)), 4)
        c2 = Fraction(sum(q[i] * (1 if pts[i][1] == 0 else -1) for i in range(4)), 4)
        c3 = Fraction(sum(q[i] * (1 if (pts[i][0] ^ pts[i][1]) == 0 else -1) for i in range(4)), 4)
        c_vec = (c1, c2, c3)
        c_norm2 = c1 * c1 + c2 * c2 + c3 * c3
        tables.append((mask, sum(q), c0, c_vec, c_norm2))

    # Parseval identity c_0^2 + ||c||_2^2 = c_0 and complement symmetry E(not q) = I_2 - E(q)
    parseval_ok = all(c0 * c0 + cn2 == c0 for (_, _, c0, _, cn2) in tables)
    comp_ok = True
    for mask, _, c0, cvec, _ in tables:
        _, _, nc0, ncvec, _ = tables[15 ^ mask]
        if c0 + nc0 != 1 or any(cvec[k] + ncvec[k] != 0 for k in range(3)):
            comp_ok = False

    # Weight layer counts (Appendix Q): 1, 4, 6, 4, 1
    layer_counts = [sum(1 for t in tables if t[1] == w) for w in range(5)]
    layers_ok = layer_counts == [1, 4, 6, 4, 1]

    # Exact positivity condition 0 <= E_lambda(q) <= I_2:
    # eigenvalues are c0 +/- |lambda| ||c||_2, so both lie in [0, 1] iff
    # lambda^2 ||c||_2^2 <= min(c0, 1 - c0)^2.
    def count_admissible(lam_sq: Fraction) -> int:
        cnt = 0
        for _, _, c0, _, cn2 in tables:
            m = min(c0, Fraction(1) - c0)
            if lam_sq * cn2 <= m * m:
                cnt += 1
        return cnt

    # Exact thresholds for all 16 and for the 6 slices (weight 2)
    w13_thresholds = [
        min(c0, Fraction(1) - c0) ** 2 / cn2
        for (_, w, c0, _, cn2) in tables
        if w in (1, 3)
    ]
    w2_thresholds = [
        min(c0, Fraction(1) - c0) ** 2 / cn2
        for (_, w, c0, _, cn2) in tables
        if w == 2
    ]
    exact_sic_thresh_sq = min(w13_thresholds)
    exact_mub_thresh_sq = min(w2_thresholds)

    c_at_crit = count_admissible(lambda_sq_crit)
    c_mid = count_admissible(Fraction(1, 1))
    c_above = count_admissible(Fraction(9, 4))
    c_just_above_crit = count_admissible(lambda_sq_crit + Fraction(1, 100))

    # Isotropic qubit SIC-POVM tetrahedron from weight-1 indicators delta_s at lambda_sq_crit:
    # P_s = 2 E_lambda(delta_s) = (1/2)(I_2 + n_s . sigma), with n_s = 4 * lambda * c(delta_s).
    w1 = [t for t in tables if t[1] == 1]
    povm_sum_ok = (
        sum(t[2] for t in w1) == 1
        and all(sum(t[3][k] for t in w1) == 0 for k in range(3))
    )
    rank1_proj_ok = all(16 * lambda_sq_crit * t[4] == 1 for t in w1)
    sic_overlaps = []
    for i in range(4):
        for j in range(i + 1, 4):
            dot_c = sum(w1[i][3][k] * w1[j][3][k] for k in range(3))
            # tr(P_i P_j) = (1/2)(1 + n_i . n_j) = (1/2)(1 + 16 * lambda^2 * (c_i . c_j))
            sic_overlaps.append(Fraction(1, 2) * (Fraction(1) + 16 * lambda_sq_crit * dot_c))
    sic_equiangular_ok = all(ov == Fraction(1, 3) for ov in sic_overlaps)

    # Weight-2 slices at lambda^2 = 1 form 3 Pauli MUBs
    w2 = [t for t in tables if t[1] == 2]
    mub_ok = all(4 * t[4] == 1 for t in w2)

    ok = (
        parseval_ok
        and comp_ok
        and layers_ok
        and exact_sic_thresh_sq == Fraction(1, 3)
        and exact_mub_thresh_sq == Fraction(1, 1)
        and c_at_crit == 16
        and c_just_above_crit == 8
        and c_mid == 8
        and c_above == 2
        and povm_sum_ok
        and rank1_proj_ok
        and sic_equiangular_ok
        and mub_ok
    )
    return ok, {
        "cascade": (c_at_crit, c_mid, c_above),
        "exact_sic_lambda_sq": str(exact_sic_thresh_sq),
        "exact_mub_lambda_sq": str(exact_mub_thresh_sq),
        "sic_overlaps": sorted({str(x) for x in sic_overlaps}),
    }


# ============================================================================
# 4. 64 Hoggar Lines in C^8 over Q(i) and Frame Potential Gap 7/810 > 0
# ============================================================================

def build_pauli_group_3qubit():
    I2 = (np.array([[1, 0], [0, 1]], dtype=np.int64), np.zeros((2, 2), dtype=np.int64))
    X2 = (np.array([[0, 1], [1, 0]], dtype=np.int64), np.zeros((2, 2), dtype=np.int64))
    Y2 = (np.zeros((2, 2), dtype=np.int64), np.array([[0, -1], [1, 0]], dtype=np.int64))
    Z2 = (np.array([[1, 0], [0, -1]], dtype=np.int64), np.zeros((2, 2), dtype=np.int64))
    s1 = [I2, X2, Y2, Z2]
    paulis = []
    for a in range(4):
        for b in range(4):
            ab = qmat_kron(s1[a], s1[b])
            for c in range(4):
                paulis.append(qmat_kron(ab, s1[c]))
    return paulis


def check_hoggar(fid_re: np.ndarray, fid_im: np.ndarray):
    paulis = build_pauli_group_3qubit()
    W_re = np.zeros((8, 64), dtype=np.int64)
    W_im = np.zeros((8, 64), dtype=np.int64)
    for j, (Pr, Pi) in enumerate(paulis):
        W_re[:, j] = Pr @ fid_re - Pi @ fid_im
        W_im[:, j] = Pr @ fid_im + Pi @ fid_re

    N0 = int(np.sum(fid_re * fid_re + fid_im * fid_im))
    W = (W_re, W_im)
    Wt = qmat_conj_t(W)

    # Frame operator F = (1/N0) W W^dagger == 8 I_8
    F_scaled = qmat_mul(W, Wt)
    I8 = (np.eye(8, dtype=np.int64), np.zeros((8, 8), dtype=np.int64))
    frame_ok = qmat_eq(F_scaled, (8 * N0 * I8[0], np.zeros((8, 8), dtype=np.int64)))

    # Scaled Gram matrix M = W^dagger W = N0 * G_frame
    M = qmat_mul(Wt, W)
    M_re, M_im = M
    M_abs2 = M_re * M_re + M_im * M_im

    diag_ok = all(int(M_re[j, j]) == N0 and int(M_im[j, j]) == 0 for j in range(64))
    off_mask = ~np.eye(64, dtype=bool)
    off_abs2_vals = set(int(v) for v in M_abs2[off_mask])
    # Exact overlap 1/9 means |M_{jk}|^2 / N0^2 == 1/9, i.e. 9 * |M_{jk}|^2 == N0^2
    equiangular_ok = (len(off_abs2_vals) == 1) and (9 * next(iter(off_abs2_vals)) == N0 * N0)

    # G_frame^2 == 8 G_frame  <=>  M^2 == 8 * N0 * M
    M2 = qmat_mul(M, M)
    gram_idem_ok = qmat_eq(M2, (8 * N0 * M_re, 8 * N0 * M_im))

    # Exact rank of G_frame over Q(i)
    rank_G = rank_gaussian(M_re, M_im)

    # Signature matrix S = 3 * (G_frame - I_64) = (3 / N0) * (M - N0 * I_64)
    I64_int = np.eye(64, dtype=np.int64)
    D_re = 3 * (M_re - N0 * I64_int)
    D_im = 3 * M_im
    S_div_ok = bool(np.all(D_re % N0 == 0) and np.all(D_im % N0 == 0))
    S_eq_ok = False
    if S_div_ok:
        S = (D_re // N0, D_im // N0)
        S2 = qmat_mul(S, S)
        rhs_S = (63 * I64_int + 18 * S[0], 18 * S[1])
        S_eq_ok = qmat_eq(S, qmat_conj_t(S)) and qmat_eq(S2, rhs_S)

    # Projector Gram matrix H_{jk} = |<psi_j | psi_k>|^2 = M_abs2[j,k] / N0^2
    rank_H = rank_int_bareiss(M_abs2.tolist())

    # Exact rational frame potentials Phi_2 and Phi_3
    sum_h2 = sum(int(v) ** 2 for v in M_abs2.ravel())
    sum_h3 = sum(int(v) ** 3 for v in M_abs2.ravel())
    phi2 = Fraction(sum_h2, 64 * 64 * (N0 ** 4))
    phi3 = Fraction(sum_h3, 64 * 64 * (N0 ** 6))
    welch2 = Fraction(1, math.comb(8 + 2 - 1, 2))
    welch3 = Fraction(1, math.comb(8 + 3 - 1, 3))
    gap3 = phi3 - welch3

    ok = (
        N0 == 12
        and frame_ok
        and diag_ok
        and equiangular_ok
        and gram_idem_ok
        and rank_G == 8
        and S_div_ok
        and S_eq_ok
        and rank_H == 64
        and phi2 == welch2 == Fraction(1, 36)
        and phi3 == Fraction(11, 648)
        and welch3 == Fraction(1, 120)
        and gap3 == Fraction(7, 810)
        and gap3 > 0
    )
    return ok, {
        "norm2": N0,
        "off_abs2": sorted(off_abs2_vals),
        "rank_G": rank_G,
        "rank_H": rank_H,
        "S_eq_ok": S_eq_ok,
        "phi2": str(phi2),
        "phi3": str(phi3),
        "gap3": str(gap3),
    }


# ============================================================================
# 5. Peres-Mermin Coboundary Obstruction (3x3 Two-Qubit Magic Square)
# ============================================================================

def build_peres_mermin_square():
    I2 = (np.array([[1, 0], [0, 1]], dtype=np.int64), np.zeros((2, 2), dtype=np.int64))
    X2 = (np.array([[0, 1], [1, 0]], dtype=np.int64), np.zeros((2, 2), dtype=np.int64))
    Y2 = (np.zeros((2, 2), dtype=np.int64), np.array([[0, -1], [1, 0]], dtype=np.int64))
    Z2 = (np.array([[1, 0], [0, -1]], dtype=np.int64), np.zeros((2, 2), dtype=np.int64))
    return [
        [qmat_kron(I2, X2), qmat_kron(X2, I2), qmat_kron(X2, X2)],
        [qmat_kron(Z2, I2), qmat_kron(I2, Z2), qmat_kron(Z2, Z2)],
        [qmat_kron(Z2, X2), qmat_kron(X2, Z2), qmat_kron(Y2, Y2)],
    ]


def check_peres_mermin(square, target_beta):
    I4 = (np.eye(4, dtype=np.int64), np.zeros((4, 4), dtype=np.int64))
    mI4 = (-np.eye(4, dtype=np.int64), np.zeros((4, 4), dtype=np.int64))

    herm_invol_ok = True
    for r in range(3):
        for c in range(3):
            A = square[r][c]
            if not qmat_eq(A, qmat_conj_t(A)) or not qmat_eq(qmat_mul(A, A), I4):
                herm_invol_ok = False

    contexts = [
        [(0, 0), (0, 1), (0, 2)],
        [(1, 0), (1, 1), (1, 2)],
        [(2, 0), (2, 1), (2, 2)],
        [(0, 0), (1, 0), (2, 0)],
        [(0, 1), (1, 1), (2, 1)],
        [(0, 2), (1, 2), (2, 2)],
    ]
    comm_ok = True
    actual_beta = []
    prod_ok = True
    for ctx in contexts:
        mats = [square[r][c] for (r, c) in ctx]
        for i in range(3):
            for j in range(i + 1, 3):
                if not qmat_eq(qmat_mul(mats[i], mats[j]), qmat_mul(mats[j], mats[i])):
                    comm_ok = False
        p = qmat_mul(qmat_mul(mats[0], mats[1]), mats[2])
        if qmat_eq(p, I4):
            actual_beta.append(0)
        elif qmat_eq(p, mI4):
            actual_beta.append(1)
        else:
            actual_beta.append(-1)
            prod_ok = False
    actual_beta = tuple(actual_beta)

    # Coboundary matrix delta : F_2^9 -> F_2^6
    delta = [[0] * 9 for _ in range(6)]
    for ci, ctx in enumerate(contexts):
        for (r, c) in ctx:
            delta[ci][3 * r + c] = 1
    rk_delta = rank_f2(delta)

    # Exhaustive check over all 2^9 = 512 assignments b in F_2^9
    all_even_sum = True
    sol_count = 0
    for mask in range(512):
        b = [(mask >> k) & 1 for k in range(9)]
        db = tuple(sum(delta[ci][k] * b[k] for k in range(9)) & 1 for ci in range(6))
        if (sum(db) & 1) != 0:
            all_even_sum = False
        if db == target_beta:
            sol_count += 1

    ok = (
        herm_invol_ok
        and comm_ok
        and prod_ok
        and actual_beta == target_beta
        and rk_delta == 5
        and all_even_sum
        and (sum(target_beta) & 1) == 1
        and sol_count == 0
    )
    return ok, {
        "actual_beta": actual_beta,
        "rank_delta_f2": rk_delta,
        "solutions_of_512": sol_count,
    }


# ============================================================================
# 6. Branch Closure W_infinity (Qubit Stabilization + Qutrit MUB Completeness)
# ============================================================================

def mat2_mul_qi(A, B):
    out = [[(Fraction(0), Fraction(0)) for _ in range(2)] for _ in range(2)]
    for i in range(2):
        for j in range(2):
            s = (Fraction(0), Fraction(0))
            for k in range(2):
                s = qi_add(s, qi_mul(A[i][k], B[k][j]))
            out[i][j] = s
    return out


def mat2_conj_t_qi(A):
    return [[qi_conj(A[j][i]) for j in range(2)] for i in range(2)]


def mat2_scale_qi(A, s: Fraction):
    return [[(A[i][j][0] * s, A[i][j][1] * s) for j in range(2)] for i in range(2)]


def herm2_to_q4(E):
    return [E[0][0][0], E[1][1][0], E[0][1][0], E[0][1][1]]


def build_default_branch_inputs():
    F0, F1, Fm1 = Fraction(0), Fraction(1), Fraction(-1)
    # Hadamard U1 = (1/sqrt(2)) [[1, 1], [1, -1]] (scale = 1/2), Phase U2 = diag(1, i) (scale = 1)
    U1 = [[(F1, F0), (F1, F0)], [(F1, F0), (Fm1, F0)]]
    U2 = [[(F1, F0), (F0, F0)], [(F0, F0), (F0, F1)]]
    qubit_channels = [(U1, Fraction(1, 2)), (U2, Fraction(1, 1))]

    # 4 MUBs in C^3 over Z[omega] (omega = (0,1), omega^2 = (-1,-1))
    o0, o1, ow, ow2 = (0, 0), (1, 0), (0, 1), (-1, -1)
    qutrit_mubs = [
        [[o1, o0, o0], [o0, o1, o0], [o0, o0, o1]],
        [[o1, o1, o1], [o1, ow, ow2], [o1, ow2, ow]],
        [[o1, ow, ow], [o1, ow2, o1], [o1, o1, ow2]],
        [[o1, ow2, ow2], [o1, o1, ow], [o1, ow, o1]],
    ]
    return qubit_channels, qutrit_mubs


def check_branch_closure(qubit_channels, qutrit_mubs):
    F0, F1, Fm1 = Fraction(0), Fraction(1), Fraction(-1)
    I2 = [[(F1, F0), (F0, F0)], [(F0, F0), (F1, F0)]]
    Z2 = [[(F1, F0), (F0, F0)], [(F0, F0), (Fm1, F0)]]

    def dual_apply(U, scale, E):
        Ut = mat2_conj_t_qi(U)
        return mat2_scale_qi(mat2_mul_qi(mat2_mul_qi(Ut, E), U), scale)

    # Check unitality Phi^dagger(I_2) == I_2 for each channel
    unital_ok = all(dual_apply(U, sc, I2) == I2 for (U, sc) in qubit_channels)

    # Build ascending subspace chain W_0 <= W_1 <= ... <= W_infty
    basis = [I2, Z2]
    basis_vecs = [herm2_to_q4(E) for E in basis]
    dims = [rank_rational(basis_vecs)]
    for _ in range(6):
        new_basis = list(basis)
        new_vecs = list(basis_vecs)
        cur_rk = dims[-1]
        for (U, sc) in qubit_channels:
            for E in basis:
                E2 = dual_apply(U, sc, E)
                v2 = herm2_to_q4(E2)
                if rank_rational(new_vecs + [v2]) > cur_rk:
                    new_basis.append(E2)
                    new_vecs.append(v2)
                    cur_rk += 1
        dims.append(cur_rk)
        basis, basis_vecs = new_basis, new_vecs
        if dims[-1] == dims[-2]:
            break

    steps_to_stab = len(dims) - 2
    qubit_stab_ok = (dims == [2, 3, 4, 4]) and (steps_to_stab <= 4 - 1)

    # Verify qutrit MUB orthogonality, unbiasedness (overlap 1/3), and rank 9 in Herm_3(C)
    mub_inner_ok = True
    mub_rows_q9 = []
    for bi, B in enumerate(qutrit_mubs):
        if len(B) != 3:
            mub_inner_ok = False
            continue
        for vi, v in enumerate(B):
            nv = sum(qw_norm2(c) for c in v)
            if nv <= 0:
                mub_inner_ok = False
                continue
            # Within-basis orthogonality
            for vj in range(vi + 1, 3):
                w = B[vj]
                ip = (0, 0)
                for k in range(3):
                    ip = qw_add(ip, qw_mul(qw_conj(v[k]), w[k]))
                if ip != (0, 0):
                    mub_inner_ok = False
            # Between-basis overlap 1/3
            for bj in range(bi + 1, len(qutrit_mubs)):
                for w in qutrit_mubs[bj]:
                    nw = sum(qw_norm2(c) for c in w)
                    ip = (0, 0)
                    for k in range(3):
                        ip = qw_add(ip, qw_mul(qw_conj(v[k]), w[k]))
                    if 3 * qw_norm2(ip) != nv * nw:
                        mub_inner_ok = False
            # Projector (1/nv) v v^dagger mapped via exact R-rank-preserving Q^9 embedding
            # Re(p + q*omega) = p - q/2, Im(p + q*omega)/sqrt(3) = q/2
            P = [[qw_mul(v[r], qw_conj(v[s])) for s in range(3)] for r in range(3)]
            if any(P[r][r][1] != 0 for r in range(3)):
                mub_inner_ok = False
            row = [Fraction(P[r][r][0], nv) for r in range(3)]
            for r, s in ((0, 1), (0, 2), (1, 2)):
                p_val, q_val = P[r][s]
                row.append(Fraction(2 * p_val - q_val, 2 * nv))
                row.append(Fraction(q_val, 2 * nv))
            mub_rows_q9.append(row)

    rank_mub_qutrit = rank_rational(mub_rows_q9)

    # 16 distinct rational real projectors in Herm_3(C) -> rank 6 < 9
    rat_rays = [
        (1, 0, 0), (0, 1, 0), (0, 0, 1),
        (1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1),
        (1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1),
        (2, 1, 0), (2, 0, 1), (0, 2, 1),
    ]
    rat_rows_q9 = []
    for v in rat_rays:
        nv = sum(c * c for c in v)
        row = [Fraction(v[r] * v[r], nv) for r in range(3)]
        for r, s in ((0, 1), (0, 2), (1, 2)):
            row.append(Fraction(v[r] * v[s], nv))
            row.append(Fraction(0))
        rat_rows_q9.append(row)
    rank_rat_qutrit = rank_rational(rat_rows_q9)

    ok = (
        unital_ok
        and qubit_stab_ok
        and mub_inner_ok
        and rank_mub_qutrit == 9
        and rank_rat_qutrit == 6
    )
    return ok, {
        "qubit_dims": dims,
        "rank_mub_qutrit": rank_mub_qutrit,
        "rank_rat_qutrit": rank_rat_qutrit,
    }


# ============================================================================
# Main execution: primary checks + independent negative controls
# ============================================================================

def main():
    # --- Primary checks ---
    unsigned_sign = [[1] * 8 for _ in range(8)]
    unsigned_idx = [[a ^ b for b in range(8)] for a in range(8)]
    ok_fano, info_fano = check_unsigned_fano(unsigned_sign, unsigned_idx)

    oct_sign, oct_idx = build_cd_tables(3)
    ok_oct, info_oct = check_octonions(oct_sign, oct_idx)

    paige_mul, tr_split, q0_split, norm_mult_ok, idemp_cnt = build_paige_loop()
    ok_paige, info_paige = check_paige_loop(paige_mul, tr_split, q0_split, norm_mult_ok)

    sed_sign, sed_idx = build_cd_tables(4)
    ok_sed, info_sed = check_sedenions(sed_sign, sed_idx)

    ok_wb, info_wb = check_walsh_bloch(Fraction(1, 3))

    fid_re = np.array([-1, 1, 1, 1, 1, 1, 1, 1], dtype=np.int64)
    fid_im = np.array([2, 0, 0, 0, 0, 0, 0, 0], dtype=np.int64)
    ok_hoggar, info_hoggar = check_hoggar(fid_re, fid_im)

    pm_square = build_peres_mermin_square()
    ok_pm, info_pm = check_peres_mermin(pm_square, (0, 0, 0, 0, 0, 1))

    q_ch, q_mubs = build_default_branch_inputs()
    ok_branch, info_branch = check_branch_closure(q_ch, q_mubs)

    main_checks = {
        "unsigned_fano": ok_fano,
        "octonions": ok_oct,
        "paige_M120": ok_paige,
        "sedenions_84": ok_sed,
        "walsh_bloch_SIC": ok_wb,
        "hoggar_64": ok_hoggar,
        "peres_mermin": ok_pm,
        "branch_closure": ok_branch,
    }

    # --- Negative controls (same checking procedures on corrupted/shifted inputs) ---
    # 1. Unsigned Fano: flip one sign entry
    bad_usign = [row[:] for row in unsigned_sign]
    bad_usign[1][2] = -1
    ctrl_fano, _ = check_unsigned_fano(bad_usign, unsigned_idx)

    # 2. Octonions: flip one anticommuting pair (e_1 e_2 and e_2 e_1)
    bad_osign = [row[:] for row in oct_sign]
    bad_osign[1][2] *= -1
    bad_osign[2][1] *= -1
    ctrl_oct, _ = check_octonions(bad_osign, oct_idx)

    # 3. Paige loop: swap two entries in row 1 of multiplication table
    bad_pmul = paige_mul.copy()
    bad_pmul[1, 2], bad_pmul[1, 3] = bad_pmul[1, 3], bad_pmul[1, 2]
    ctrl_paige, _ = check_paige_loop(bad_pmul, tr_split, q0_split, norm_mult_ok)

    # 4. Sedenions: flip sign of e_10 e_4 and e_4 e_10
    bad_ssign = [row[:] for row in sed_sign]
    bad_ssign[10][4] *= -1
    bad_ssign[4][10] *= -1
    ctrl_sed, _ = check_sedenions(bad_ssign, sed_idx)

    # 5. Walsh-Bloch: shift critical threshold from lambda^2 = 1/3 to lambda^2 = 1/2
    ctrl_wb, _ = check_walsh_bloch(Fraction(1, 2))

    # 6. Hoggar lines: flip real sign of fiducial entry 0 (-1+2i -> +1+2i, same norm^2=12)
    bad_fid_re = fid_re.copy()
    bad_fid_re[0] = 1
    ctrl_hoggar, _ = check_hoggar(bad_fid_re, fid_im)

    # 7. Peres-Mermin: shift target coboundary parity to even (0,0,0,0,0,0)
    ctrl_pm, _ = check_peres_mermin(pm_square, (0, 0, 0, 0, 0, 0))

    # 8. Branch closure: drop phase gate (replace with I_2) and duplicate MUB basis 0
    F0, F1 = Fraction(0), Fraction(1)
    I2 = [[(F1, F0), (F0, F0)], [(F0, F0), (F1, F0)]]
    bad_q_ch = [q_ch[0], (I2, Fraction(1, 1))]
    bad_q_mubs = [q_mubs[0], q_mubs[1], q_mubs[2], q_mubs[0]]
    ctrl_branch, _ = check_branch_closure(bad_q_ch, bad_q_mubs)

    neg_controls = {
        "unsigned_fano": ctrl_fano,
        "octonions": ctrl_oct,
        "paige_M120": ctrl_paige,
        "sedenions_84": ctrl_sed,
        "walsh_bloch_SIC": ctrl_wb,
        "hoggar_64": ctrl_hoggar,
        "peres_mermin": ctrl_pm,
        "branch_closure": ctrl_branch,
    }

    print("MAIN CHECKS:", main_checks)
    print("DETAILS:", {
        "unsigned_fano": info_fano,
        "octonions": info_oct,
        "paige_M120": {**info_paige, "nontrivial_idempotents": idemp_cnt},
        "sedenions": info_sed,
        "walsh_bloch": info_wb,
        "hoggar": info_hoggar,
        "peres_mermin": info_pm,
        "branch_closure": info_branch,
    })
    print("NEGATIVE CONTROLS (False = properly rejected):", neg_controls)

    all_main_ok = all(main_checks.values())
    all_ctrl_rejected = all(not v for v in neg_controls.values())

    summary = {
        "result": "HOLDS" if all_main_ok else "FAILS",
        "checked": (
            "Unsigned PG(2,F_2) multiplication (64 pairs, 512 triples, 7 Fano lines); "
            "octonion signed 2-cochain (512 triples: 168 anti-associative, 0 alternativity/Moufang violations, norm multiplicativity); "
            "Paige loop M_120 in Oct(F_2) (256^2 norm check, order 120, splits 64+56 and 36+84, 72 idempotents, all 120^3=1728000 Left/Right/Middle Moufang triples, simplicity); "
            "sedenion 84 elementary zero-divisor quartets + explicit witnesses; "
            "Walsh-Bloch transform of all 16 S_4 Boolean tables (cascade 16->8->2, SIC threshold lambda^2=1/3, 3 Pauli MUBs); "
            "64 Hoggar lines in Q(i)^8 (overlaps 1/9, F=8I_8, G^2=8G rank 8, rank H=64, S^2=63I+18S, Phi_2=1/36, Phi_3-Welch=7/810); "
            "Peres-Mermin 3x3 square (commutativity, products +/-I_4, rank(delta)=5, 0/512 solutions); "
            "branch closure W_infty (qubit dims 2->3->4 in 2<=3 steps, 12 qutrit MUB projectors rank 9 vs 16 rational projectors rank 6); "
            "plus 8 independent negative controls"
        ),
        "not_checked": "none within the quoted third-pillar abstract claim (other monograph chapters outside the quoted claim, such as Fano flag SOS projector P_{perp,c}, are not part of this claim)",
        "control": "REJECTED" if all_ctrl_rejected else "ACCEPTED",
        "numbers": (
            f"fano_lines={info_fano['fano_lines']}; oct_anti_assoc={info_oct['anti_assoc']}; "
            f"paige_order={info_paige['order']},tr={info_paige['trace_split']},q0={info_paige['q0_split']},moufang_viol={info_paige['moufang_viol']},idemp={idemp_cnt}; "
            f"sedenion_quartets={info_sed['zero_divisor_quartets']}; "
            f"wb_cascade={info_wb['cascade']},sic_lam2={info_wb['exact_sic_lambda_sq']}; "
            f"hoggar_rankG={info_hoggar['rank_G']},rankH={info_hoggar['rank_H']},phi2={info_hoggar['phi2']},phi3={info_hoggar['phi3']},gap3={info_hoggar['gap3']}; "
            f"pm_sols={info_pm['solutions_of_512']}; "
            f"branch_dims={info_branch['qubit_dims']},mub_rk={info_branch['rank_mub_qutrit']},rat_rk={info_branch['rank_rat_qutrit']}"
        ),
    }
    print(json.dumps(summary, ensure_ascii=True))


if __name__ == "__main__":
    main()
