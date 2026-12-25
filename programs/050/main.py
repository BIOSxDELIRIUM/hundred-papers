#!/usr/bin/env python3
"""
Independent verification of the lower-bound witnesses, Landsberg Toeplitz
blow-up unitriangularity, and H_12 recursion for the finite claim:
  (M(0), M(1), ..., M(8)) = (0, 1, 3, 4, 6, 7, 10, 11, 13)
from Tomar (2026), "Super-Logarithmic Gaps for Non-Commutative Rank,
Dimension-Dependent Bounds, and Tightness of the Multilinear
Partition-Rank Constant 2^d".
"""

from collections import deque
import itertools
import json
import math


# ---------------------------------------------------------------------------
# Exact integer linear algebra primitives
# ---------------------------------------------------------------------------

def zero_mat(rows, cols):
    return [[0] * cols for _ in range(rows)]


def eye_mat(n):
    M = zero_mat(n, n)
    for i in range(n):
        M[i][i] = 1
    return M


def mat_add(A, B):
    rows = len(A)
    cols = len(A[0]) if rows else 0
    return [[A[i][j] + B[i][j] for j in range(cols)] for i in range(rows)]


def mat_mul(A, B):
    ra = len(A)
    ca = len(A[0]) if ra else 0
    cb = len(B[0]) if B else 0
    out = zero_mat(ra, cb)
    for i in range(ra):
        row_a = A[i]
        row_out = out[i]
        for k in range(ca):
            aik = row_a[k]
            if aik:
                row_b = B[k]
                for j in range(cb):
                    row_out[j] += aik * row_b[j]
    return out


def is_zero_mat(A):
    return all(x == 0 for row in A for x in row)


def submatrix(A, row_indices, col_indices):
    return [[A[r][c] for c in col_indices] for r in row_indices]


def kron(A, B):
    ra = len(A)
    ca = len(A[0]) if ra else 0
    rb = len(B)
    cb = len(B[0]) if rb else 0
    out = zero_mat(ra * rb, ca * cb)
    for i in range(ra):
        for j in range(ca):
            aij = A[i][j]
            if aij:
                r0 = i * rb
                c0 = j * cb
                for p in range(rb):
                    row_out = out[r0 + p]
                    row_b = B[p]
                    for q in range(cb):
                        row_out[c0 + q] = aij * row_b[q]
    return out


def exact_int_det(mat):
    """Exact fraction-free integer determinant via Bareiss algorithm."""
    n = len(mat)
    if n == 0:
        return 1
    A = [[int(x) for x in row] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        piv = None
        best_abs = None
        for i in range(k, n):
            v = abs(A[i][k])
            if v != 0 and (best_abs is None or v < best_abs):
                best_abs = v
                piv = i
                if v == 1:
                    break
        if piv is None:
            return 0
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        ak = A[k][k]
        row_k = A[k]
        for i in range(k + 1, n):
            row_i = A[i]
            aik = row_i[k]
            for j in range(k + 1, n):
                num = ak * row_i[j] - aik * row_k[j]
                if num % prev_pivot != 0:
                    raise RuntimeError("Exact division failed in Bareiss algorithm")
                row_i[j] = num // prev_pivot
            row_i[k] = 0
        prev_pivot = ak
    return sign * A[n - 1][n - 1]


def toeplitz_shift(k, r):
    """k x k Toeplitz shift matrix S_r with (S_r)_{j,c} = 1 iff j - c = r."""
    S = zero_mat(k, k)
    for j in range(k):
        c = j - r
        if 0 <= c < k:
            S[j][c] = 1
    return S


# ---------------------------------------------------------------------------
# Witness builders from the definitions in the paper
# ---------------------------------------------------------------------------

def build_E11():
    return {
        "n": 1,
        "r": 1,
        "basis_mats": [[[1]]],
        "ker_mats": [[[]]],  # 1 x 0
        "eval_pt": [1],
        "rank_rows": [0],
        "rank_cols": [0],
        "ker_rows": [],
        "blowup_k": 1,
        "blowup_T": [[[1]]],
    }


def build_Alt3():
    # Alt_3(u, s, t) as defined in Lemma 3.2 of the paper.
    Au = [
        [0, 1, 0],
        [-1, 0, 0],
        [0, 0, 0],
    ]
    As = [
        [0, 0, 0],
        [0, 0, -1],
        [0, 1, 0],
    ]
    At = [
        [0, 0, 1],
        [0, 0, 0],
        [-1, 0, 0],
    ]
    # Exact symbolic kernel K(u, s, t) = (s, t, -u)^T
    Ku = [[0], [0], [-1]]
    Ks = [[1], [0], [0]]
    Kt = [[0], [1], [0]]
    # 2 x 2 Toeplitz blow-up (u, s, t) -> (S_0, S_{-1}, S_1) from Theorem 1.4(2)
    T = [toeplitz_shift(2, 0), toeplitz_shift(2, -1), toeplitz_shift(2, 1)]
    return {
        "n": 3,
        "r": 2,
        "basis_mats": [Au, As, At],
        "ker_mats": [Ku, Ks, Kt],
        "eval_pt": [1, 0, 0],
        "rank_rows": [0, 1],
        "rank_cols": [0, 1],
        "ker_rows": [2],
        "blowup_k": 2,
        "blowup_T": T,
    }


def build_exterior_X(p):
    """Build X(p, 2p+1)(v): Lambda^p Z^{2p+1} -> Lambda^{p+1} Z^{2p+1}."""
    m = 2 * p + 1
    k = p + 1
    basis_p = list(itertools.combinations(range(1, m + 1), p))
    basis_p1 = list(itertools.combinations(range(1, m + 1), p + 1))
    basis_pm1 = list(itertools.combinations(range(2, m + 1), p - 1))

    n = len(basis_p)
    ker_dim = len(basis_pm1)
    r = n - ker_dim

    col_idx = {S: idx for idx, S in enumerate(basis_p)}
    row_idx = {T: idx for idx, T in enumerate(basis_p1)}

    basis_mats = []
    ker_mats = []
    for v in range(1, m + 1):
        Lv = zero_mat(n, n)
        for c, S in enumerate(basis_p):
            if v in S:
                continue
            T = tuple(sorted(S + (v,)))
            pos = T.index(v)
            Lv[row_idx[T]][c] = 1 if (pos % 2 == 0) else -1
        basis_mats.append(Lv)

        Kv = zero_mat(n, ker_dim)
        for c, U in enumerate(basis_pm1):
            if v in U:
                continue
            S = tuple(sorted(U + (v,)))
            pos = S.index(v)
            Kv[col_idx[S]][c] = 1 if (pos % 2 == 0) else -1
        ker_mats.append(Kv)

    eval_pt = [1] + [0] * (m - 1)
    rank_rows = [row_idx[T] for T in basis_p1 if 1 in T]
    rank_cols = [col_idx[S] for S in basis_p if 1 not in S]
    ker_rows = [col_idx[S] for S in basis_p if 1 in S]
    blowup_T = [toeplitz_shift(k, r_shift) for r_shift in range(-p, p + 1)]

    return {
        "n": n,
        "r": r,
        "basis_mats": basis_mats,
        "ker_mats": ker_mats,
        "eval_pt": eval_pt,
        "rank_rows": rank_rows,
        "rank_cols": rank_cols,
        "ker_rows": ker_rows,
        "blowup_k": k,
        "blowup_T": blowup_T,
    }


def direct_sum_witnesses(blocks):
    """Direct sum in independent variables of witness blocks."""
    if not blocks:
        return {
            "n": 0,
            "r": 0,
            "basis_mats": [],
            "ker_mats": [],
            "eval_pt": [],
            "rank_rows": [],
            "rank_cols": [],
            "ker_rows": [],
            "blowup_k": 1,
            "blowup_T": [],
        }

    total_n = sum(b["n"] for b in blocks)
    total_r = sum(b["r"] for b in blocks)
    total_ker = total_n - total_r

    k_lcm = 1
    for b in blocks:
        k_lcm = math.lcm(k_lcm, b["blowup_k"])

    basis_mats = []
    ker_mats = []
    eval_pt = []
    rank_rows = []
    rank_cols = []
    ker_rows = []
    blowup_T = []

    n_off = 0
    k_off = 0
    for b in blocks:
        nb = b["n"]
        kb = nb - b["r"]
        mult = k_lcm // b["blowup_k"]
        eye_mult = eye_mat(mult)

        for Am, Km, Tm in zip(b["basis_mats"], b["ker_mats"], b["blowup_T"]):
            A_full = zero_mat(total_n, total_n)
            for i in range(nb):
                for j in range(nb):
                    A_full[n_off + i][n_off + j] = Am[i][j]
            basis_mats.append(A_full)

            K_full = zero_mat(total_n, total_ker)
            for i in range(nb):
                for j in range(kb):
                    K_full[n_off + i][k_off + j] = Km[i][j]
            ker_mats.append(K_full)

            blowup_T.append(kron(Tm, eye_mult))

        eval_pt.extend(b["eval_pt"])
        rank_rows.extend(n_off + idx for idx in b["rank_rows"])
        rank_cols.extend(n_off + idx for idx in b["rank_cols"])
        ker_rows.extend(n_off + idx for idx in b["ker_rows"])
        n_off += nb
        k_off += kb

    return {
        "n": total_n,
        "r": total_r,
        "basis_mats": basis_mats,
        "ker_mats": ker_mats,
        "eval_pt": eval_pt,
        "rank_rows": rank_rows,
        "rank_cols": rank_cols,
        "ker_rows": ker_rows,
        "blowup_k": k_lcm,
        "blowup_T": blowup_T,
    }


# ---------------------------------------------------------------------------
# Direct exhaustive F_2 compression verifier (independent of blow-up)
# ---------------------------------------------------------------------------

def exact_ncrk_f2(basis_mats, n):
    """Compute ncrk_{F_2}(L) = min_{U <= F_2^n} (n - dim U + dim L(U)) exhaustively."""
    if n == 0:
        return 0, 1

    d = len(basis_mats)
    col_masks = []
    for A in basis_mats:
        cm = []
        for j in range(n):
            mask = 0
            for i in range(n):
                if A[i][j] & 1:
                    mask |= (1 << i)
            cm.append(mask)
        col_masks.append(cm)

    # Precompute a reduced XOR basis of {A_m u : m=0..d-1} for every u in F_2^n
    vec_span = [[] for _ in range(1 << n)]
    for u in range(1, 1 << n):
        piv = [0] * n
        sp = []
        for m in range(d):
            cm = col_masks[m]
            x = 0
            uu = u
            j = 0
            while uu:
                if uu & 1:
                    x ^= cm[j]
                uu >>= 1
                j += 1
            while x:
                hb = x.bit_length() - 1
                p = piv[hb]
                if p:
                    x ^= p
                else:
                    piv[hb] = x
                    sp.append(x)
                    break
        vec_span[u] = sp

    best = n
    subspaces_checked = 0

    for k in range(n + 1):
        codim = n - k
        if codim >= best:
            # Even with dim L(U) = 0, n - k >= best; still count subspaces for completeness
            pass
        for pivots in itertools.combinations(range(n), k):
            piv_set = set(pivots)
            row_choices = []
            for p_col in pivots:
                free_cols = [c for c in range(p_col + 1, n) if c not in piv_set]
                choices = []
                base = 1 << p_col
                nf = len(free_cols)
                for mask in range(1 << nf):
                    vec = base
                    for bi in range(nf):
                        if (mask >> bi) & 1:
                            vec |= (1 << free_cols[bi])
                    choices.append(vec)
                row_choices.append(choices)

            for basis_vecs in itertools.product(*row_choices):
                subspaces_checked += 1
                if codim >= best:
                    continue
                piv_row = [0] * n
                dim_lu = 0
                for u in basis_vecs:
                    for v in vec_span[u]:
                        x = v
                        while x:
                            hb = x.bit_length() - 1
                            p = piv_row[hb]
                            if p:
                                x ^= p
                            else:
                                piv_row[hb] = x
                                dim_lu += 1
                                break
                    if codim + dim_lu >= best:
                        break
                if codim + dim_lu < best:
                    best = codim + dim_lu

    # Independently verify the number of enumerated subspaces equals sum_k [n choose k]_2
    expected_subspaces = 0
    for k in range(n + 1):
        num = 1
        den = 1
        for i in range(k):
            num *= (1 << (n - i)) - 1
            den *= (1 << (i + 1)) - 1
        expected_subspaces += num // den
    if subspaces_checked != expected_subspaces:
        raise RuntimeError(
            f"Subspace enumeration mismatch: {subspaces_checked} != {expected_subspaces}"
        )

    return best, subspaces_checked


# ---------------------------------------------------------------------------
# Unified witness verification procedure (used for both main checks & controls)
# ---------------------------------------------------------------------------

def verify_witness(claimed_r, claimed_ncrk, witness, run_f2_exhaustive=False):
    """
    Independently verify that a linear matrix space L has:
      (1) crk_F(L) = claimed_r over every field F, via exact Z[x] kernel identity
          and unimodular (det = +-1) evaluation minors;
      (2) ncrk_F(L) = claimed_ncrk over every field F, via matrix size n <= claimed_ncrk
          and a unimodular (det = +-1) integer Kronecker blow-up of block size k;
      (3) optionally, ncrk_{F_2}(L) = claimed_ncrk by exhaustive subspace search.
    Returns (ok: bool, info: dict).
    """
    n = witness["n"]
    basis_mats = witness["basis_mats"]
    ker_mats = witness["ker_mats"]
    eval_pt = witness["eval_pt"]
    rank_rows = witness["rank_rows"]
    rank_cols = witness["rank_cols"]
    ker_rows = witness["ker_rows"]
    k = witness["blowup_k"]
    blowup_T = witness["blowup_T"]

    d = len(basis_mats)
    info = {
        "n": n,
        "dim_ambient": d,
        "claimed_r": claimed_r,
        "claimed_ncrk": claimed_ncrk,
        "blowup_k": k,
        "blowup_size": k * n,
    }

    # Check matrix format against claimed_ncrk
    if n < claimed_ncrk:
        info["reason"] = f"matrix size {n} < claimed_ncrk {claimed_ncrk}"
        return False, info

    ker_dim = n - claimed_r
    if ker_dim < 0 or len(rank_rows) != claimed_r or len(rank_cols) != claimed_r:
        info["reason"] = "invalid rank minor dimensions"
        return False, info
    if len(ker_rows) != ker_dim:
        info["reason"] = "invalid kernel minor dimensions"
        return False, info

    # 1. Verify exact polynomial identity M(x) * K(x) == 0 in Z[x_1, ..., x_d]
    for a in range(d):
        if not is_zero_mat(mat_mul(basis_mats[a], ker_mats[a])):
            info["reason"] = f"M(x)K(x) != 0 at diagonal monomial x_{a}^2"
            return False, info
        for b in range(a + 1, d):
            cross = mat_add(
                mat_mul(basis_mats[a], ker_mats[b]),
                mat_mul(basis_mats[b], ker_mats[a]),
            )
            if not is_zero_mat(cross):
                info["reason"] = f"M(x)K(x) != 0 at cross monomial x_{a}*x_{b}"
                return False, info
    info["symbolic_kernel_ok"] = True

    # 2. Verify unimodular evaluation minors for crk_F(L) >= claimed_r and <= claimed_r
    M_eval = zero_mat(n, n)
    K_eval = zero_mat(n, ker_dim)
    for c_val, Am, Km in zip(eval_pt, basis_mats, ker_mats):
        if c_val:
            for i in range(n):
                for j in range(n):
                    M_eval[i][j] += c_val * Am[i][j]
                for j in range(ker_dim):
                    K_eval[i][j] += c_val * Km[i][j]

    det_rank = exact_int_det(submatrix(M_eval, rank_rows, rank_cols))
    det_ker = exact_int_det(submatrix(K_eval, ker_rows, list(range(ker_dim))))
    info["det_rank_minor"] = det_rank
    info["det_ker_minor"] = det_ker
    if abs(det_rank) != 1 or abs(det_ker) != 1:
        info["reason"] = f"non-unimodular crk certificate: det_rank={det_rank}, det_ker={det_ker}"
        return False, info

    # 3. Verify unimodular integer blow-up Phi(L) = sum_a A_a \otimes T_a
    Phi = zero_mat(k * n, k * n)
    for Am, Tm in zip(basis_mats, blowup_T):
        term = kron(Am, Tm)
        for i in range(k * n):
            row_p = Phi[i]
            row_t = term[i]
            for j in range(k * n):
                row_p[j] += row_t[j]

    det_phi = exact_int_det(Phi)
    info["det_blowup"] = det_phi
    if abs(det_phi) != 1:
        info["reason"] = f"blow-up not unimodular: det(Phi)={det_phi}"
        return False, info

    if n != claimed_ncrk:
        info["reason"] = f"n={n} != claimed_ncrk={claimed_ncrk}"
        return False, info

    # 4. Optional exhaustive F_2 compression check directly from definition
    if run_f2_exhaustive:
        ncrk_f2, n_sub = exact_ncrk_f2(basis_mats, n)
        info["ncrk_f2_exhaustive"] = ncrk_f2
        info["f2_subspaces_checked"] = n_sub
        if ncrk_f2 != claimed_ncrk:
            info["reason"] = f"exhaustive F_2 ncrk={ncrk_f2} != {claimed_ncrk}"
            return False, info

    return True, info


# ---------------------------------------------------------------------------
# Verification of Theorem 1.1(3): Landsberg blow-up B_p unitriangularity
# ---------------------------------------------------------------------------

def build_Bp(p):
    m = 2 * p + 1
    k = p + 1
    basis_p = list(itertools.combinations(range(1, m + 1), p))
    basis_p1 = list(itertools.combinations(range(1, m + 1), p + 1))
    col_idx = {S: idx for idx, S in enumerate(basis_p)}
    row_idx = {T: idx for idx, T in enumerate(basis_p1)}
    n = len(basis_p)
    N_p = n * k

    L_mats = []
    for v in range(1, m + 1):
        Lv = zero_mat(n, n)
        for c, S in enumerate(basis_p):
            if v in S:
                continue
            T = tuple(sorted(S + (v,)))
            pos = T.index(v)
            Lv[row_idx[T]][c] = 1 if (pos % 2 == 0) else -1
        L_mats.append(Lv)

    B_p = zero_mat(N_p, N_p)
    for r_shift in range(-p, p + 1):
        Lv = L_mats[p + r_shift]
        Sr = toeplitz_shift(k, r_shift)
        term = kron(Lv, Sr)
        for i in range(N_p):
            row_b = B_p[i]
            row_t = term[i]
            for j in range(N_p):
                row_b[j] += row_t[j]

    return B_p, basis_p, basis_p1, col_idx


def verify_Bp_unitriangular(p, B_p=None, check_exact_det=False):
    """
    Verify Theorem 1.1(3): bijection Psi, diagonal = (-1)^{j-1}, acyclicity of G_p,
    and permutation equivalence of B_p to an upper-triangular +-1-diagonal Z-matrix.
    """
    m = 2 * p + 1
    k = p + 1
    built_Bp, basis_p, basis_p1, col_idx = build_Bp(p)
    if B_p is None:
        B_p = built_Bp

    n = len(basis_p)
    N_p = n * k

    # Build bijection Psi: R -> C
    psi_map = []
    for T_idx, T in enumerate(basis_p1):
        for j0 in range(k):
            j = j0 + 1
            t_j = T[j0]
            S = T[:j0] + T[j0 + 1:]
            c = j + p + 1 - t_j
            if not (1 <= c <= k) or S not in col_idx:
                return False, {"p": p, "reason": "Psi out of range"}
            psi_map.append(col_idx[S] * k + (c - 1))

    if len(set(psi_map)) != N_p:
        return False, {"p": p, "reason": "Psi is not bijective"}

    # Permute columns by Psi and check diagonal + build directed graph G_p
    adj = [[] for _ in range(N_p)]
    in_deg = [0] * N_p
    edge_count = 0
    for r_idx in range(N_p):
        j0 = r_idx % k
        expected_diag = 1 if (j0 % 2 == 0) else -1
        diag_val = B_p[r_idx][psi_map[r_idx]]
        if diag_val != expected_diag:
            return False, {
                "p": p,
                "reason": f"diagonal mismatch at row {r_idx}: got {diag_val}, expected {expected_diag}",
            }
        row_b = B_p[r_idx]
        for c_idx in range(N_p):
            if c_idx != r_idx and row_b[psi_map[c_idx]] != 0:
                adj[r_idx].append(c_idx)
                in_deg[c_idx] += 1
                edge_count += 1

    # Kahn's topological sort
    q = deque(i for i in range(N_p) if in_deg[i] == 0)
    topo = []
    while q:
        u = q.popleft()
        topo.append(u)
        for v in adj[u]:
            in_deg[v] -= 1
            if in_deg[v] == 0:
                q.append(v)

    if len(topo) != N_p:
        return False, {"p": p, "reason": f"G_{p} has a directed cycle (sorted {len(topo)}/{N_p})"}

    # Explicitly verify U_p is upper-triangular with +-1 diagonal
    for i in range(N_p):
        ri = topo[i]
        row_b = B_p[ri]
        if abs(row_b[psi_map[ri]]) != 1:
            return False, {"p": p, "reason": f"non-unit diagonal in U_{p} at {i}"}
        for j in range(i):
            if row_b[psi_map[topo[j]]] != 0:
                return False, {"p": p, "reason": f"nonzero below diagonal in U_{p} at ({i},{j})"}

    info = {"p": p, "N_p": N_p, "edges": edge_count, "unitriangular": True}
    if check_exact_det:
        det_val = exact_int_det(B_p)
        info["det_Z"] = det_val
        if abs(det_val) != 1:
            return False, {"p": p, "reason": f"det(B_{p}) = {det_val} != +-1"}

    return True, info


# ---------------------------------------------------------------------------
# Verification of H_12 recursion, closed form, Table 1, and r >= 7 threshold
# ---------------------------------------------------------------------------

def I_interval(r, a, b):
    t = 0
    while (a << t) <= r:
        if r < (b << t):
            return 1
        t += 1
    return 0


def verify_H12(r_max=10000):
    base = {0: 0, 4: 6, 5: 7, 8: 13, 12: 21}
    H = [0] * (r_max + 1)
    for r in range(1, r_max + 1):
        H[r] = base[r] if r in base else r + H[r // 2]

    # Check closed form for 1 <= r <= r_max
    for r in range(1, r_max + 1):
        s2 = bin(r).count("1")
        H_cl = (
            2 * r
            - s2
            - I_interval(r, 4, 6)
            - I_interval(r, 8, 9)
            - I_interval(r, 12, 13)
        )
        if H[r] != H_cl:
            return False, {"reason": f"closed form mismatch at r={r}: {H[r]} != {H_cl}"}

    # Check strict monotonicity
    for r in range(1, r_max + 1):
        if H[r] <= H[r - 1]:
            return False, {"reason": f"not strictly increasing at r={r}"}

    # Check Table 1 values (r = 0..12) and paper's explicit list (r = 13..25)
    expected_0_12 = [0, 1, 3, 4, 6, 7, 10, 11, 13, 15, 17, 18, 21]
    expected_13_25 = [23, 25, 26, 29, 30, 33, 34, 37, 38, 40, 41, 45, 46]
    if H[0:13] != expected_0_12:
        return False, {"reason": f"H12[0..12] mismatch: {H[0:13]}"}
    if H[13:26] != expected_13_25:
        return False, {"reason": f"H12[13..25] mismatch: {H[13:26]}"}

    # Check threshold Delta(r) >= 2r - H_12(r) >= 3 for 7 <= r <= r_max and exactness at r = 6
    if 2 * 6 - H[6] != 2:
        return False, {"reason": f"2*6 - H12(6) = {2*6 - H[6]} != 2"}
    min_defect_ge7 = min(2 * r - H[r] for r in range(7, r_max + 1))
    if min_defect_ge7 < 3:
        return False, {"reason": f"defect < 3 found for r >= 7: {min_defect_ge7}"}

    return True, {
        "r_max": r_max,
        "H12_0_to_12": H[0:13],
        "min_defect_r_ge_7": min_defect_ge7,
    }


# ---------------------------------------------------------------------------
# Main execution
# ---------------------------------------------------------------------------

def main():
    E11 = build_E11()
    Alt3 = build_Alt3()
    X25 = build_exterior_X(2)

    claimed_M = [0, 1, 3, 4, 6, 7, 10, 11, 13]
    witness_specs = [
        (0, 0, "0", [], True),
        (1, 1, "E11", [E11], True),
        (2, 3, "Alt3", [Alt3], True),
        (3, 4, "Alt3 + E11", [Alt3, E11], True),
        (4, 6, "Alt3^2", [Alt3, Alt3], True),
        (5, 7, "Alt3^2 + E11", [Alt3, Alt3, E11], True),
        (6, 10, "X(2,5)", [X25], False),
        (7, 11, "X(2,5) + E11", [X25, E11], False),
        (8, 13, "X(2,5) + Alt3", [X25, Alt3], False),
    ]

    all_ok = True
    verified_lower_bounds = []
    f2_verified = []

    print("=== 1. Lower-bound witnesses for M(r), r = 0..8 (valid over every field F) ===")
    for r, m_val, label, blocks, run_f2 in witness_specs:
        w = direct_sum_witnesses(blocks)
        ok, info = verify_witness(r, m_val, w, run_f2_exhaustive=run_f2)
        status = "OK" if ok else "FAIL"
        f2_str = (
            f", F2_exhaustive={info['ncrk_f2_exhaustive']} ({info['f2_subspaces_checked']} subspaces)"
            if run_f2 and "ncrk_f2_exhaustive" in info
            else ""
        )
        print(
            f"  r={r}: {label:14s} | claimed M(r)={m_val:2d} | "
            f"det_rk={info.get('det_rank_minor')} det_ker={info.get('det_ker_minor')} "
            f"blowup={info['blowup_size']}x{info['blowup_size']} det={info.get('det_blowup')}"
            f"{f2_str} -> {status}"
        )
        if not ok:
            print(f"    FAILURE DETAIL: {info.get('reason')}")
            all_ok = False
        else:
            verified_lower_bounds.append(m_val)
            if run_f2:
                f2_verified.append(info["ncrk_f2_exhaustive"])

    print("\n=== 2. Theorem 1.1(3) unitriangular permutation of Landsberg B_p (p = 1..4) ===")
    bp_summary = []
    for p in (1, 2, 3, 4):
        ok_bp, info_bp = verify_Bp_unitriangular(p, check_exact_det=(p <= 2))
        print(f"  p={p}: {info_bp} -> {'OK' if ok_bp else 'FAIL'}")
        if not ok_bp:
            all_ok = False
        else:
            bp_summary.append(f"B_{p}({info_bp['N_p']}x{info_bp['N_p']})")

    print("\n=== 3. Theorem 1.2(1) H_12 recursion, closed form, Table 1, r >= 7 threshold ===")
    ok_h12, info_h12 = verify_H12(r_max=10000)
    print(f"  H_12(0..10000): {info_h12} -> {'OK' if ok_h12 else 'FAIL'}")
    if not ok_h12:
        all_ok = False

    print("\n=== 4. Negative controls (all must be REJECTED by the same verifier) ===")
    controls_rejected = True

    # Control A: Shifted value M(6) >= 11 on X(2,5) padded by a zero row & column
    X25_pad = {
        "n": 11,
        "r": 6,
        "basis_mats": [
            [row + [0] for row in A] + [[0] * 11] for A in X25["basis_mats"]
        ],
        "ker_mats": [
            [row + [0] for row in K] + [[0] * 5] for K in X25["ker_mats"]
        ],
        "eval_pt": X25["eval_pt"],
        "rank_rows": X25["rank_rows"],
        "rank_cols": X25["rank_cols"],
        "ker_rows": X25["ker_rows"] + [10],
        "blowup_k": X25["blowup_k"],
        "blowup_T": X25["blowup_T"],
    }
    ok_c1, info_c1 = verify_witness(6, 11, X25_pad, run_f2_exhaustive=False)
    print(f"  Control A (shifted M(6)=11 on padded X(2,5)): accepted={ok_c1}, reason={info_c1.get('reason')}")
    if ok_c1:
        controls_rejected = False

    # Control B: Corrupted X(2,5) with 5th variable dropped (dim=4, crk=6 => ncrk <= 9 < 10)
    X25_4var = {
        "n": 10,
        "r": 6,
        "basis_mats": X25["basis_mats"][:4],
        "ker_mats": X25["ker_mats"][:4],
        "eval_pt": X25["eval_pt"][:4],
        "rank_rows": X25["rank_rows"],
        "rank_cols": X25["rank_cols"],
        "ker_rows": X25["ker_rows"],
        "blowup_k": X25["blowup_k"],
        "blowup_T": X25["blowup_T"][:4],
    }
    ok_c2, info_c2 = verify_witness(6, 10, X25_4var, run_f2_exhaustive=False)
    print(f"  Control B (corrupted X(2,5)|_{{v5=0}}, claimed M(6)=10): accepted={ok_c2}, reason={info_c2.get('reason')}")
    if ok_c2:
        controls_rejected = False

    # Control C: Corrupted Alt_3 with 3rd variable dropped (dim=2, crk=2 => ncrk=2 < 3)
    Alt3_2var = {
        "n": 3,
        "r": 2,
        "basis_mats": Alt3["basis_mats"][:2],
        "ker_mats": Alt3["ker_mats"][:2],
        "eval_pt": Alt3["eval_pt"][:2],
        "rank_rows": Alt3["rank_rows"],
        "rank_cols": Alt3["rank_cols"],
        "ker_rows": Alt3["ker_rows"],
        "blowup_k": Alt3["blowup_k"],
        "blowup_T": Alt3["blowup_T"][:2],
    }
    ok_c3, info_c3 = verify_witness(2, 3, Alt3_2var, run_f2_exhaustive=True)
    # Also directly check exhaustive F_2 value on corrupted Alt_3
    corrupt_f2_ncrk, _ = exact_ncrk_f2(Alt3_2var["basis_mats"], 3)
    print(
        f"  Control C (corrupted Alt_3|_{{t=0}}, claimed M(2)=3): accepted={ok_c3}, "
        f"exhaustive_F2_ncrk={corrupt_f2_ncrk}, reason={info_c3.get('reason')}"
    )
    if ok_c3 or corrupt_f2_ncrk != 2:
        controls_rejected = False

    # Control D: Corrupted B_2 with an injected cycle in G_2 (preserving +-1 diagonal)
    B2_bad, _, basis_p1_2, col_idx_2 = build_Bp(2)
    psi2 = []
    for T in basis_p1_2:
        for j0 in range(3):
            S = T[:j0] + T[j0 + 1:]
            c = (j0 + 1) + 2 + 1 - T[j0]
            psi2.append(col_idx_2[S] * 3 + (c - 1))
    # Find an existing off-diagonal edge u -> v and inject reverse edge v -> u
    injected = False
    for u in range(len(psi2)):
        for v in range(len(psi2)):
            if u != v and B2_bad[u][psi2[v]] != 0 and B2_bad[v][psi2[u]] == 0:
                B2_bad[v][psi2[u]] = 1
                injected = True
                break
        if injected:
            break
    ok_c4, info_c4 = verify_Bp_unitriangular(2, B_p=B2_bad, check_exact_det=False)
    print(f"  Control D (corrupted B_2 with injected 2-cycle): accepted={ok_c4}, reason={info_c4.get('reason')}")
    if ok_c4:
        controls_rejected = False

    # Final verdict: PART when all lower bounds & finite checks pass (upper bound over all fields/formats not exhaustively checkable)
    result = "PART" if (all_ok and controls_rejected) else "FAILS"
    control_str = "REJECTED" if controls_rejected else "ACCEPTED"

    summary = {
        "result": result,
        "checked": (
            "Exact lower bound M(r) >= (0,1,3,4,6,7,10,11,13) for r=0..8 over every field F "
            "(exact Z[x] kernel identity, unimodular rank/kernel evaluation minors, unimodular integer "
            "Kronecker blow-ups up to 78x78); direct exhaustive F_2 compression search for r=0..5; "
            "Theorem 1.1(3) unitriangular permutation of B_p for p=1..4; Theorem 1.2(1) H_12 recursion, "
            "closed form, strict monotonicity, Table 1, and r>=7 defect>=3 threshold for r<=10000"
        ),
        "not_checked": (
            "Universal upper bound M(r) <= (0,1,3,4,6,7,10,11,13) over all fields F and all "
            "linear matrix spaces of arbitrary dimensions c x b (infinite domain)"
        ),
        "control": control_str,
        "numbers": (
            f"verified M(0..8) >= {verified_lower_bounds}; "
            f"F2 exhaustive ncrk(0..5) = {f2_verified}; "
            f"unitriangular {', '.join(bp_summary)}; "
            f"H12(0..12) = {info_h12.get('H12_0_to_12')}; "
            f"min(2r-H12(r), 7<=r<=10000) = {info_h12.get('min_defect_r_ge_7')}; "
            f"4/4 negative controls rejected"
        ),
    }
    print()
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
