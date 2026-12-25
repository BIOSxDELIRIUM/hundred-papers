import json
import math
from fractions import Fraction
import sympy as sp


# =============================================================================
# Part 1: Exact symbolic verification of N = 2, 4, 6 codes from definitions
# =============================================================================

def ket(N: int, a: int) -> sp.Matrix:
    """Fock basis vector |a, N-a> in H_N = Sym^N(C^2), indexed by a in 0..N."""
    v = sp.zeros(N + 1, 1)
    v[a, 0] = sp.Integer(1)
    return v


def build_splitting_isometry_sympy(N: int) -> sp.Matrix:
    """
    Exact one-particle splitting isometry V: H_N -> H_{N-1} tensor C^2,
      V |a, N-a> = sqrt(a/N)|a-1, N-a>|0> + sqrt((N-a)/N)|a, N-1-a>|1>.
    Output basis index: 2*b + i for b in 0..N-1 (|b, N-1-b>) and i in {0, 1}.
    """
    V = sp.zeros(2 * N, N + 1)
    for a in range(N + 1):
        if a >= 1:
            V[2 * (a - 1) + 0, a] = sp.sqrt(sp.Rational(a, N))
        if a <= N - 1:
            V[2 * a + 1, a] = sp.sqrt(sp.Rational(N - a, N))
    # Verify V^dagger V = I_{N+1}
    gram = V.H * V
    for r in range(N + 1):
        for c in range(N + 1):
            assert sp.simplify(gram[r, c] - (1 if r == c else 0)) == 0
    return V


def phi_1_sympy(V: sp.Matrix, N: int, rho: sp.Matrix) -> sp.Matrix:
    """Loss channel Phi_1(rho) = Tr_E(V rho V^dagger) on H_{N-1}."""
    M = V * rho * V.H
    out = sp.zeros(N, N)
    for b1 in range(N):
        for b2 in range(N):
            val = M[2 * b1, 2 * b2] + M[2 * b1 + 1, 2 * b2 + 1]
            out[b1, b2] = sp.simplify(val) if val != 0 else sp.Integer(0)
    return out


def phi_Nm1_sympy(V: sp.Matrix, N: int, rho: sp.Matrix) -> sp.Matrix:
    """Complementary channel Phi_{N-1}(rho) = Tr_A(V rho V^dagger) on C^2."""
    M = V * rho * V.H
    out = sp.zeros(2, 2)
    for i in range(2):
        for j in range(2):
            s = sp.Integer(0)
            for b in range(N):
                s += M[2 * b + i, 2 * b + j]
            out[i, j] = sp.simplify(s)
    return out


def verify_code(N: int, basis: list[sp.Matrix]) -> dict:
    """
    Independently verify that `basis` spans a K = N/2 bosonic one-loss code in
    H_N = Sym^N(C^2) directly from the definitions of V, Phi_1, and Phi_{N-1}.
    """
    K = len(basis)
    assert K == N // 2 and N % 2 == 0

    # 1. Exact orthonormality
    orthonormal = True
    for k in range(K):
        for l in range(K):
            val = sp.simplify((basis[k].H * basis[l])[0, 0] - (1 if k == l else 0))
            if val != 0:
                orthonormal = False

    # 2. Build V and check Knill-Laflamme condition: Phi_{N-1}(|psi_k><psi_l|) = delta_{kl} sigma
    V = build_splitting_isometry_sympy(N)
    sigma = phi_Nm1_sympy(V, N, basis[0] * basis[0].H)
    sigma_herm = all(
        sp.simplify(sigma[i, j] - sp.conjugate(sigma[j, i])) == 0
        for i in range(2) for j in range(2)
    )
    sigma_tr1 = (sp.simplify(sigma.trace() - 1) == 0)
    sigma_det = sp.simplify(sigma.det())
    sigma_psd = bool(sigma_herm and sigma_tr1 and (sigma_det >= 0))

    kl_ok = sigma_psd
    for k in range(K):
        for l in range(K):
            target = sigma if k == l else sp.zeros(2, 2)
            got = phi_Nm1_sympy(V, N, basis[k] * basis[l].H)
            for i in range(2):
                for j in range(2):
                    if sp.simplify(got[i, j] - target[i, j]) != 0:
                        kl_ok = False

    # 3. Construct explicit recovery channel R and verify CPTP + R(Phi_1(rho)) = rho
    A1 = sp.zeros(N, N + 1)
    A2 = sp.zeros(N, N + 1)
    for a in range(N + 1):
        if a >= 1:
            A1[a - 1, a] = sp.sqrt(a)
        if a <= N - 1:
            A2[a, a] = sp.sqrt(N - a)

    # Diagonalize sigma = I/2 when uniform; otherwise fall back to standard A1, A2 Kraus maps
    R_list = []
    for B in (A1, A2):
        R = sp.zeros(N + 1, N)
        for k in range(K):
            u = B * basis[k] / sp.sqrt(sp.Rational(N, 2))
            R += basis[k] * u.H
        R_list.append(R)

    tp_sum = sum((R.H * R for R in R_list), sp.zeros(N, N))
    cptp_ok = all(
        sp.simplify(tp_sum[r, c] - (1 if r == c else 0)) == 0
        for r in range(N) for c in range(N)
    )

    recovery_ok = cptp_ok
    if recovery_ok:
        for k in range(K):
            for l in range(K):
                rho_in = basis[k] * basis[l].H
                rho_lost = phi_1_sympy(V, N, rho_in)
                rho_rec = sum((R * rho_lost * R.H for R in R_list), sp.zeros(N + 1, N + 1))
                for r in range(N + 1):
                    for c in range(N + 1):
                        if sp.simplify(rho_rec[r, c] - rho_in[r, c]) != 0:
                            recovery_ok = False

    sigma_uniform = all(
        sp.simplify(sigma[i, j] - (sp.Rational(1, 2) if i == j else 0)) == 0
        for i in range(2) for j in range(2)
    )

    return {
        "N": N,
        "K": K,
        "orthonormal": orthonormal,
        "kl_ok": kl_ok,
        "sigma_uniform": sigma_uniform,
        "cptp_ok": cptp_ok,
        "recovery_ok": recovery_ok,
        "passed": bool(orthonormal and kl_ok and recovery_ok),
    }


def cross_check_code_to_sym2N(N: int, basis: list[sp.Matrix]) -> dict:
    """
    For an explicit perfect code at even N (2, 4, 6), verify the paper's map
    P -> Q = P - cI -> v in H_{2N} with uniform (N-1)-body marginal, and
    (for N >= 4) check G_actual[E_pu v, E_{p'u'} v] == (1/(2N+1)) Tr(E_pu^dag E_{p'u'}).
    """
    K = N // 2
    V = build_splitting_isometry_sympy(N)
    P = sum((psi * psi.H for psi in basis), sp.zeros(N + 1, N + 1))
    c = sp.Rational(K, N + 1)
    Q = P - c * sp.eye(N + 1)

    # Check Phi_1(Q) == 0
    phiQ = phi_1_sympy(V, N, Q)
    phiQ_zero = all(phiQ[r, col] == 0 for r in range(N) for col in range(N))

    # Map Q to H_N tensor H_N via intertwiner |a, N-a><b, N-b| -> (-1)^b |a, N-a>|N-b, b>
    psi_Q = sp.zeros((N + 1) ** 2, 1)
    for a in range(N + 1):
        for b in range(N + 1):
            if Q[a, b] != 0:
                psi_Q[a * (N + 1) + (N - b), 0] = ((-1) ** b) * Q[a, b]
    norm_sq = sp.simplify((psi_Q.H * psi_Q)[0, 0])
    v_tensor = psi_Q / sp.sqrt(norm_sq)

    # Symmetric embedding W: H_{2N} -> H_N tensor H_N
    twoN = 2 * N
    W = sp.zeros((N + 1) ** 2, twoN + 1)
    for A in range(twoN + 1):
        denom = math.comb(twoN, A)
        for a in range(max(0, A - N), min(N, A) + 1):
            W[a * (N + 1) + (A - a), A] = sp.sqrt(
                sp.Rational(math.comb(N, a) * math.comb(N, A - a), denom)
            )
    v = sp.Matrix([sp.simplify(x) for x in (W.H * v_tensor)])
    diff = W * v - v_tensor
    in_sym2N = all(sp.simplify(diff[i, 0]) == 0 for i in range((N + 1) ** 2))
    v_unit = (sp.simplify((v.H * v)[0, 0] - 1) == 0)

    # Compute (N-1)-body marginal of v in H_{2N} directly from splitting V_{2N, N-1}
    r_part = N - 1
    s_part = N + 1
    # Amp[b, c] = (V_{2N, N-1} v)_{b, c}
    Amp = sp.zeros(r_part + 1, s_part + 1)
    for b in range(r_part + 1):
        for c_idx in range(s_part + 1):
            A = b + c_idx
            if v[A, 0] != 0:
                coeff = sp.sqrt(
                    sp.Rational(math.comb(r_part, b) * math.comb(s_part, c_idx), math.comb(twoN, A))
                )
                Amp[b, c_idx] = sp.simplify(coeff * v[A, 0])
    rho_Nm1 = Amp * Amp.H
    marginal_uniform = all(
        sp.simplify(rho_Nm1[b1, b2] - (sp.Rational(1, N) if b1 == b2 else 0)) == 0
        for b1 in range(N) for b2 in range(N)
    )

    # For N >= 4, check exact Gram matrix equality on E_{pu} v
    gram_match = True
    if N >= 4:
        j = N // 2
        H_in = [math.factorial(a) * math.factorial(twoN - a) for a in range(twoN + 1)]
        H_out = [math.factorial(b) * math.factorial(twoN - 1 - b) for b in range(twoN)]
        ops_poly = []
        vecs = []
        for p in range(j):
            for u in range(j + 1):
                E_poly = build_E_poly(twoN, j, j - 1, p, u)
                ops_poly.append(E_poly)
                # Convert to orthonormal basis and apply to v
                w = sp.zeros(twoN, 1)
                for b in range(twoN):
                    row = E_poly[b]
                    acc = sp.Integer(0)
                    for a in range(twoN + 1):
                        if row[a] and v[a, 0] != 0:
                            acc += row[a] * sp.sqrt(sp.Rational(H_out[b], H_in[a])) * v[a, 0]
                    w[b, 0] = sp.simplify(acc) if acc != 0 else sp.Integer(0)
                vecs.append(w)
        ops_dag = [poly_adjoint(E, twoN, twoN - 1) for E in ops_poly]
        M = len(vecs)
        for i in range(M):
            for k in range(i, M):
                g_act = sp.simplify((vecs[i].H * vecs[k])[0, 0])
                # Exact HS trace (1/(2N+1)) Tr(E_i^dag E_k)
                tr_val = 0
                for a in range(twoN + 1):
                    row_d = ops_dag[i][a]
                    for b in range(twoN):
                        if row_d[b] and ops_poly[k][b][a]:
                            tr_val += row_d[b] * ops_poly[k][b][a]
                g_hs = sp.Rational(tr_val, twoN + 1)
                if sp.simplify(g_act - g_hs) != 0:
                    gram_match = False

    return {
        "N": N,
        "phiQ_zero": phiQ_zero,
        "in_sym2N": in_sym2N,
        "v_unit": v_unit,
        "marginal_uniform": marginal_uniform,
        "gram_match": gram_match,
        "passed": bool(phiQ_zero and in_sym2N and v_unit and marginal_uniform and gram_match),
    }


# =============================================================================
# Part 2: Exact rational arithmetic verification of the obstruction (N even)
# Polynomial basis e_a^{(m)} = z_1^a z_2^{m-a} = sqrt(a!(m-a)!) |a, m-a>
# Metric H_m = diag(a!(m-a)!). All creation/annihilation matrices are exact ints.
# =============================================================================

def a1_mat(m: int) -> list[list[int]]:
    """Annihilation a_1 = d/dz_1: H_m -> H_{m-1} (size m x (m+1))."""
    M = [[0] * (m + 1) for _ in range(m)]
    for a in range(1, m + 1):
        M[a - 1][a] = a
    return M


def a2_mat(m: int) -> list[list[int]]:
    """Annihilation a_2 = d/dz_2: H_m -> H_{m-1} (size m x (m+1))."""
    M = [[0] * (m + 1) for _ in range(m)]
    for a in range(m):
        M[a][a] = m - a
    return M


def z1_mat(m: int) -> list[list[int]]:
    """Creation a_1^dagger = mult by z_1: H_m -> H_{m+1} (size (m+2) x (m+1))."""
    M = [[0] * (m + 1) for _ in range(m + 2)]
    for a in range(m + 1):
        M[a + 1][a] = 1
    return M


def z2_mat(m: int) -> list[list[int]]:
    """Creation a_2^dagger = mult by z_2: H_m -> H_{m+1} (size (m+2) x (m+1))."""
    M = [[0] * (m + 1) for _ in range(m + 2)]
    for a in range(m + 1):
        M[a][a] = 1
    return M


def mat_mul_int(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    m = len(A)
    k_len = len(B)
    n = len(B[0])
    C = [[0] * n for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        Ci = C[i]
        for k in range(k_len):
            aik = Ai[k]
            if aik:
                Bk = B[k]
                for j in range(n):
                    if Bk[j]:
                        Ci[j] += aik * Bk[j]
    return C


def build_E_poly(twoN: int, j_ann: int, j_cre: int, p: int, u: int) -> list[list[int]]:
    """
    Build E_{p,u} = (a_1^dagger)^p (a_2^dagger)^{j_cre-p} a_1^u a_2^{j_ann-u}
    acting on H_{twoN} -> H_{twoN - j_ann + j_cre} in the polynomial basis.
    """
    cur = twoN
    M = [[1 if i == j else 0 for j in range(cur + 1)] for i in range(cur + 1)]
    for _ in range(j_ann - u):
        M = mat_mul_int(a2_mat(cur), M)
        cur -= 1
    for _ in range(u):
        M = mat_mul_int(a1_mat(cur), M)
        cur -= 1
    for _ in range(j_cre - p):
        M = mat_mul_int(z2_mat(cur), M)
        cur += 1
    for _ in range(p):
        M = mat_mul_int(z1_mat(cur), M)
        cur += 1
    return M


def poly_adjoint(E: list[list[int]], m_in: int, m_out: int) -> list[list[int]]:
    """Hilbert-space adjoint E^dagger = H_{m_in}^{-1} E^T H_{m_out} in polynomial basis."""
    H_in = [math.factorial(a) * math.factorial(m_in - a) for a in range(m_in + 1)]
    H_out = [math.factorial(b) * math.factorial(m_out - b) for b in range(m_out + 1)]
    E_dag = [[0] * (m_out + 1) for _ in range(m_in + 1)]
    for a in range(m_in + 1):
        ha = H_in[a]
        for b in range(m_out + 1):
            val = E[b][a]
            if val:
                num = val * H_out[b]
                assert num % ha == 0
                E_dag[a][b] = num // ha
    return E_dag


def exact_rref(M_int: list[list[int]]):
    R = len(M_int)
    if R == 0:
        return [], []
    C = len(M_int[0])
    M = [[Fraction(x) for x in row] for row in M_int]
    piv_cols = []
    row_idx = 0
    for col in range(C):
        if row_idx == R:
            break
        piv = -1
        for r in range(row_idx, R):
            if M[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        if piv != row_idx:
            M[row_idx], M[piv] = M[piv], M[row_idx]
        pv = M[row_idx][col]
        M[row_idx] = [x / pv for x in M[row_idx]]
        for r in range(R):
            if r != row_idx and M[r][col] != 0:
                f = M[r][col]
                for j in range(col, C):
                    M[r][j] -= f * M[row_idx][j]
        piv_cols.append(col)
        row_idx += 1
    return M, piv_cols


def invert_full_col_rank(B_int: list[list[int]]):
    """
    Given R x C integer matrix B_int (R >= C) of full column rank C, find C
    linearly independent rows `piv_rows` and exact integer inverse (C_inv_int, D_denom)
    such that C_inv_int @ B_piv == D_denom * I_C.
    """
    R = len(B_int)
    C = len(B_int[0])
    M = [[Fraction(x) for x in row] for row in B_int]
    perm = list(range(R))
    for col in range(C):
        piv = -1
        for r in range(col, R):
            if M[r][col] != 0:
                piv = r
                break
        assert piv != -1, "Matrix is not full column rank"
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            perm[col], perm[piv] = perm[piv], perm[col]
        pv = M[col][col]
        for r in range(col + 1, R):
            if M[r][col] != 0:
                f = M[r][col] / pv
                for j in range(col, C):
                    M[r][j] -= f * M[col][j]
    piv_rows = perm[:C]

    # Gauss-Jordan inversion of B_piv (C x C)
    aug = [
        [Fraction(B_int[r][j]) for j in range(C)] + [Fraction(1 if i == j else 0) for j in range(C)]
        for i, r in enumerate(piv_rows)
    ]
    for col in range(C):
        piv = -1
        for r in range(col, C):
            if aug[r][col] != 0:
                piv = r
                break
        assert piv != -1
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        row_c = aug[col]
        for j in range(col, 2 * C):
            row_c[j] /= pv
        for r in range(C):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                row_r = aug[r]
                for j in range(col, 2 * C):
                    row_r[j] -= f * row_c[j]

    B_inv = [aug[i][C:] for i in range(C)]
    D_denom = 1
    for i in range(C):
        for j in range(C):
            D_denom = math.lcm(D_denom, B_inv[i][j].denominator)
    C_inv_int = [[int(B_inv[i][j] * D_denom) for j in range(C)] for i in range(C)]
    # Verify exact inverse identity
    for i in range(C):
        for j in range(C):
            s = sum(C_inv_int[i][k] * B_int[piv_rows[k]][j] for k in range(C))
            assert s == (D_denom if i == j else 0)
    return piv_rows, C_inv_int, D_denom


def check_kernel_and_intertwiner(N: int) -> bool:
    """
    Verify directly from Phi_1(X) = (1/N)(a_1 X a_1^dag + a_2 X a_2^dag) that:
      1. Phi_1(I_{N+1}) = ((N+1)/N) I_N,
      2. Phi_1 preserves diagonal offset Delta = a - b,
      3. dim ker(Phi_1) = 2N + 1 (1D kernel on each diagonal Delta in -N..N),
      4. The unitary SU(2) intertwiner Psi maps ker(Phi_1) onto H_{2N} subset H_N tensor H_N.
    """
    a1 = a1_mat(N)
    a2 = a2_mat(N)
    z1 = z1_mat(N - 1)
    z2 = z2_mat(N - 1)

    # 1. Check a1*I*z1 + a2*I*z2 == (N+1)*I_N
    t1 = mat_mul_int(a1, z1)
    t2 = mat_mul_int(a2, z2)
    for r in range(N):
        for c in range(N):
            expected = (N + 1) if r == c else 0
            if t1[r][c] + t2[r][c] != expected:
                return False

    # 2. Verify diagonal preservation on all (N+1)^2 basis matrices E_{a, b}
    # and build the diagonal block matrices Phi_Delta
    diag_blocks = {
        Delta: [[0] * (N + 1 - abs(Delta)) for _ in range(max(0, N - abs(Delta)))]
        for Delta in range(-N, N + 1)
    }
    for a in range(N + 1):
        for b in range(N + 1):
            Delta = a - b
            b_start = max(0, -Delta)
            col_idx = b - b_start
            # Compute Y = a1 * E_{a,b} * z1 + a2 * E_{a,b} * z2
            # (a1 * E_{a,b} * z1)[r, c] = a1[r][a] * z1[b][c]
            entries = {}
            if a >= 1 and b >= 1:
                entries[(a - 1, b - 1)] = entries.get((a - 1, b - 1), 0) + a1[a - 1][a] * z1[b][b - 1]
            if a <= N - 1 and b <= N - 1:
                entries[(a, b)] = entries.get((a, b), 0) + a2[a][a] * z2[b][b]
            # Double check directly that no other (r, c) can be nonzero
            for r in range(N):
                if a1[r][a]:
                    for c in range(N):
                        if z1[b][c] and (r, c) not in entries:
                            return False
                if a2[r][a]:
                    for c in range(N):
                        if z2[b][c] and (r, c) not in entries:
                            return False
            c_start = max(0, -Delta)
            for (r, c), val in entries.items():
                if r - c != Delta:
                    return False
                diag_blocks[Delta][c - c_start][col_idx] = val

    # 3 & 4. Compute exact 1D nullspace on each diagonal Delta and check Psi(ker) == H_{2N}
    twoN = 2 * N
    total_null_dim = 0
    for Delta in range(-N, N + 1):
        C = N + 1 - abs(Delta)
        R = max(0, N - abs(Delta))
        if R == 0:
            x_null = [Fraction(1)]
            total_null_dim += 1
        else:
            M_rref, piv_cols = exact_rref(diag_blocks[Delta])
            if len(piv_cols) != R:
                return False
            free_cols = [c for c in range(C) if c not in piv_cols]
            if len(free_cols) != 1:
                return False
            fc = free_cols[0]
            x_null = [Fraction(0)] * C
            x_null[fc] = Fraction(1)
            for i, pc in enumerate(piv_cols):
                x_null[pc] = -M_rref[i][fc]
            # Verify M_int @ x_null == 0
            for r in range(R):
                if sum(diag_blocks[Delta][r][j] * x_null[j] for j in range(C)) != 0:
                    return False
            total_null_dim += 1

        # Map x_null via Psi_poly and compare to column A = N + Delta of V_tilde_{2N, N}
        A = N + Delta
        b_start = max(0, -Delta)
        ratio = None
        for idx in range(C):
            b = b_start + idx
            a = b + Delta
            psi_val = Fraction((-1) ** b, math.factorial(b) * math.factorial(N - b)) * x_null[idx]
            v_col_val = math.comb(A, a) * math.comb(twoN - A, N - a)
            if v_col_val == 0:
                if psi_val != 0:
                    return False
            else:
                cur_ratio = psi_val / v_col_val
                if ratio is None:
                    if cur_ratio == 0:
                        return False
                    ratio = cur_ratio
                elif cur_ratio != ratio:
                    return False

    return total_null_dim == twoN + 1


def build_marginal_subspace(twoN: int, r: int):
    """
    Build the exact linear map E(A) = V_{2N,r}^dagger (A tensor I) V_{2N,r} from
    the combinatorial splitting isometry V_{2N,r}: H_{2N} -> H_r tensor H_{2N-r}.
    Verifies V^dagger V = I_{2N+1} and returns per-diagonal exact integer solvers.
    """
    s = twoN - r
    H_2N = [math.factorial(A) * math.factorial(twoN - A) for A in range(twoN + 1)]
    H_r = [math.factorial(a) * math.factorial(r - a) for a in range(r + 1)]
    H_s = [math.factorial(c) * math.factorial(s - c) for c in range(s + 1)]
    binom_2N_r = math.comb(twoN, r)

    # Verify V_{2N,r}^dagger V_{2N,r} == I_{2N+1} directly from V_tilde
    isometry_ok = True
    for A in range(twoN + 1):
        acc = 0
        for a in range(max(0, A - s), min(r, A) + 1):
            c = A - a
            vt = math.comb(A, a) * math.comb(twoN - A, r - a)
            acc += vt * vt * H_r[a] * H_s[c]
        if acc != binom_2N_r * H_2N[A]:
            isometry_ok = False

    # Build diagonal-block matrices B_int[Delta] = binom(2N, r) * E(E_{a, b})
    solvers = {}
    for Delta in range(-r, r + 1):
        b_start = max(0, -Delta)
        C = r + 1 - abs(Delta)
        A_start = max(0, -Delta)
        R = twoN + 1 - abs(Delta)
        B_int = [[0] * C for _ in range(R)]
        for idx in range(C):
            b = b_start + idx
            a = b + Delta
            for row_idx in range(R):
                A = A_start + row_idx
                A_prime = A + Delta
                c = A - b
                if 0 <= c <= s:
                    vt_left = math.comb(A_prime, a) * math.comb(twoN - A_prime, r - a)
                    vt_right = math.comb(A, b) * math.comb(twoN - A, r - b)
                    num = vt_left * H_r[a] * H_s[c] * vt_right
                    assert num % H_2N[A_prime] == 0
                    B_int[row_idx][idx] = num // H_2N[A_prime]
        piv_rows, C_inv_int, D_denom = invert_full_col_rank(B_int)
        solvers[Delta] = (B_int, piv_rows, C_inv_int, D_denom, A_start)

    return isometry_ok, binom_2N_r, solvers


def is_exact_spd(A_int: list[list[int]]):
    """Exact rational LDL^T decomposition verifying strict positive definiteness."""
    n = len(A_int)
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for i in range(n):
        L[i][i] = Fraction(1)
        for k in range(i):
            s = Fraction(A_int[i][k])
            for t in range(k):
                if L[i][t] and L[k][t]:
                    s -= L[i][t] * L[k][t] * D[t]
            L[i][k] = s / D[k]
        d = Fraction(A_int[i][i])
        for t in range(i):
            if L[i][t]:
                d -= L[i][t] * L[i][t] * D[t]
        if d <= 0:
            return False, D
        D[i] = d
    return True, D


def is_exact_spd_blocks(G_int: list[list[int]]):
    """Verify exact symmetry and strict positive definiteness via connected components."""
    M = len(G_int)
    for i in range(M):
        for k in range(i + 1, M):
            if G_int[i][k] != G_int[k][i]:
                return False, 0
    visited = [False] * M
    total_pos_pivots = 0
    for start in range(M):
        if visited[start]:
            continue
        comp = []
        stack = [start]
        visited[start] = True
        while stack:
            u = stack.pop()
            comp.append(u)
            row = G_int[u]
            for v in range(M):
                if not visited[v] and row[v] != 0:
                    visited[v] = True
                    stack.append(v)
        comp.sort()
        sub = [[G_int[r][c] for c in comp] for r in comp]
        ok, pivots = is_exact_spd(sub)
        if not ok:
            return False, total_pos_pivots
        total_pos_pivots += len(pivots)
    return (total_pos_pivots == M), total_pos_pivots


def check_obstruction(N: int, j_ann: int, j_cre: int) -> dict:
    """
    Independently verify the exact algebraic obstruction at even N >= 4 using
    operators E_{pu} = (a_1^dag)^p (a_2^dag)^{j_cre-p} a_1^u a_2^{j_ann-u}.
    """
    assert N >= 4 and N % 2 == 0
    K = N // 2
    twoN = 2 * N
    r = N - 1
    m_out = twoN - j_ann + j_cre
    target_dim = m_out + 1

    # 1. Balance lemma (Lemma 5): Tr(n_1) = (N-1)K and rank(n_1) = N-1 > K on H_{N-1}
    n1_diag = list(range(N))
    balance_ok = (sum(n1_diag) == (N - 1) * K) and (sum(1 for x in n1_diag if x > 0) > K)

    # 2. Kernel of Phi_1 and unitary intertwiner to H_{2N}
    kernel_ok = check_kernel_and_intertwiner(N)

    # 3. Build (N-1)-body marginal operator subspace S_{N-1} subset End(H_{2N})
    isometry_ok, binom_2N_r, solvers = build_marginal_subspace(twoN, r)

    # 4. Build all operators E_{pu} and their Hilbert-space adjoints E_{pu}^dag
    op_labels = [(p, u) for p in range(j_cre + 1) for u in range(j_ann + 1)]
    M = len(op_labels)
    E_rows = []
    E_dag_rows = []
    for p, u in op_labels:
        E = build_E_poly(twoN, j_ann, j_cre, p, u)
        E_dag = poly_adjoint(E, twoN, m_out)
        E_rows.append([[(c, val) for c, val in enumerate(row) if val] for row in E])
        E_dag_rows.append([[(c, val) for c, val in enumerate(row) if val] for row in E_dag])

    # 5. For EVERY pair (i, k), compute E_i^dag E_k, verify membership in S_{N-1},
    #    verify trace identity (1/N) Tr(A) == (1/(2N+1)) Tr(E_i^dag E_k), and build G_int
    marginal_ok = True
    trace_ok = True
    G_int = [[0] * M for _ in range(M)]

    for i in range(M):
        p_i, u_i = op_labels[i]
        ed_i = E_dag_rows[i]
        for k in range(M):
            p_k, u_k = op_labels[k]
            e_k = E_rows[k]
            Delta = (u_i - p_i) - (u_k - p_k)

            # Sparse multiplication E_dag[i] @ E[k]
            prod = {}
            for a in range(twoN + 1):
                for b, v1 in ed_i[a]:
                    for a2, v2 in e_k[b]:
                        if a - a2 != Delta:
                            marginal_ok = False
                        prod[(a, a2)] = prod.get((a, a2), 0) + v1 * v2

            if Delta == 0:
                tr_val = sum(prod.get((a, a), 0) for a in range(twoN + 1))
                G_int[i][k] = tr_val

            if not marginal_ok:
                continue

            if abs(Delta) > r:
                if any(v != 0 for v in prod.values()):
                    marginal_ok = False
                continue

            B_int, piv_rows, C_inv_int, D_denom, A_start = solvers[Delta]
            R = len(B_int)
            C = len(B_int[0])
            y = [prod.get((A_start + row_idx + Delta, A_start + row_idx), 0) for row_idx in range(R)]
            y_piv = [y[pr] for pr in piv_rows]
            x_num = [sum(C_inv_int[ci][cj] * y_piv[cj] for cj in range(C)) for ci in range(C)]

            # Verify B_int @ x_num == D_denom * y across all R rows
            for row_idx in range(R):
                lhs = sum(B_int[row_idx][ci] * x_num[ci] for ci in range(C))
                if lhs != D_denom * y[row_idx]:
                    marginal_ok = False
                    break

            if marginal_ok and Delta == 0:
                # Verify (1/N) Tr(A) == (1/(2N+1)) Tr(E_i^dag E_k)
                if (twoN + 1) * binom_2N_r * sum(x_num) != N * D_denom * G_int[i][k]:
                    trace_ok = False

    # 6. Verify strict positive definiteness of G_int via exact rational LDL^T
    gram_spd, gram_rank = is_exact_spd_blocks(G_int)
    obstructed = bool(
        balance_ok and kernel_ok and isometry_ok and marginal_ok and trace_ok
        and gram_spd and (gram_rank > target_dim)
    )

    return {
        "N": N,
        "j_ann": j_ann,
        "j_cre": j_cre,
        "balance_ok": balance_ok,
        "kernel_ok": kernel_ok,
        "isometry_ok": isometry_ok,
        "marginal_ok": marginal_ok,
        "trace_ok": trace_ok,
        "gram_spd": gram_spd,
        "gram_rank": gram_rank,
        "target_dim": target_dim,
        "obstructed": obstructed,
    }


# =============================================================================
# Main execution: positive cases, obstruction cases, and negative controls
# =============================================================================

def main():
    # --- 1. Positive codes printed in Section 6 (Proof of Theorem 2) ---
    code_N2 = [ket(2, 1)]
    code_N4 = [
        (ket(4, 4) + ket(4, 0)) / sp.sqrt(2),
        ket(4, 2),
    ]
    code_N6 = [
        ket(6, 3),
        sp.sqrt(sp.Rational(3, 5)) * ket(6, 5) + sp.sqrt(sp.Rational(2, 5)) * ket(6, 0),
        sp.sqrt(sp.Rational(3, 5)) * ket(6, 1) - sp.sqrt(sp.Rational(2, 5)) * ket(6, 6),
    ]

    pos_results = []
    cross_results = []
    for N, basis in [(2, code_N2), (4, code_N4), (6, code_N6)]:
        r_code = verify_code(N, basis)
        r_cross = cross_check_code_to_sym2N(N, basis)
        pos_results.append(r_code)
        cross_results.append(r_cross)
        print(f"Positive N={N} (K={N//2}): code={r_code['passed']}, "
              f"KL={r_code['kl_ok']}, recovery={r_code['recovery_ok']}, "
              f"sym2N_cross={r_cross['passed']}")

    # --- 2. Obstruction checks for even N in [4, 24] ---
    # N = 4, 6 must NOT be obstructed (consistency); N = 8..24 MUST be obstructed.
    even_max = 24
    obs_allowed = []
    obs_excluded = []
    for N in range(4, even_max + 1, 2):
        j = N // 2
        res = check_obstruction(N, j, j - 1)
        print(f"Obstruction check N={N} (j={j}): balance={res['balance_ok']}, "
              f"ker={res['kernel_ok']}, marg={res['marginal_ok']}, "
              f"trace={res['trace_ok']}, spd={res['gram_spd']}, "
              f"rank={res['gram_rank']} vs dim={res['target_dim']} -> "
              f"obstructed={res['obstructed']}")
        if N <= 6:
            obs_allowed.append(res)
        else:
            obs_excluded.append(res)

    # --- 3. Negative controls (all MUST be rejected) ---
    # Control A: Corrupted N=6 code (flip minus sign to plus in |psi_3>; still orthonormal!)
    bad_code_N6 = [
        ket(6, 3),
        sp.sqrt(sp.Rational(3, 5)) * ket(6, 5) + sp.sqrt(sp.Rational(2, 5)) * ket(6, 0),
        sp.sqrt(sp.Rational(3, 5)) * ket(6, 1) + sp.sqrt(sp.Rational(2, 5)) * ket(6, 6),
    ]
    ctrl_code_N6 = verify_code(6, bad_code_N6)

    # Control B: Corrupted N=4 code (skewed amplitudes in |psi_1>; still orthonormal!)
    bad_code_N4 = [
        sp.sqrt(sp.Rational(3, 5)) * ket(4, 4) + sp.sqrt(sp.Rational(2, 5)) * ket(4, 0),
        ket(4, 2),
    ]
    ctrl_code_N4 = verify_code(4, bad_code_N4)

    # Control C: Shifted operator degree at N=6 (j_ann=4, j_cre=3 -> 20 ops > dim 12,
    # would falsely obstruct N=6 unless the (N-1)-body marginal check rejects it!)
    ctrl_obs_N6 = check_obstruction(6, j_ann=4, j_cre=3)

    print(f"Control A (corrupted N=6 code): passed={ctrl_code_N6['passed']} "
          f"(orthonormal={ctrl_code_N6['orthonormal']}, KL={ctrl_code_N6['kl_ok']}, "
          f"recovery={ctrl_code_N6['recovery_ok']})")
    print(f"Control B (corrupted N=4 code): passed={ctrl_code_N4['passed']} "
          f"(orthonormal={ctrl_code_N4['orthonormal']}, KL={ctrl_code_N4['kl_ok']}, "
          f"recovery={ctrl_code_N4['recovery_ok']})")
    print(f"Control C (shifted degree ops at N=6): obstructed={ctrl_obs_N6['obstructed']} "
          f"(marginal_ok={ctrl_obs_N6['marginal_ok']}, rank={ctrl_obs_N6['gram_rank']} "
          f"vs dim={ctrl_obs_N6['target_dim']})")

    # --- 4. Aggregate verdicts ---
    all_pos_ok = all(r["passed"] for r in pos_results) and all(r["passed"] for r in cross_results)
    all_allowed_ok = all(
        (r["balance_ok"] and r["kernel_ok"] and r["isometry_ok"] and r["marginal_ok"]
         and r["trace_ok"] and r["gram_spd"] and not r["obstructed"])
        for r in obs_allowed
    )
    all_excluded_ok = all(r["obstructed"] for r in obs_excluded)

    all_controls_rejected = (
        (not ctrl_code_N6["passed"])
        and (not ctrl_code_N4["passed"])
        and (not ctrl_obs_N6["marginal_ok"])
        and (not ctrl_obs_N6["obstructed"])
    )

    control_status = "REJECTED" if all_controls_rejected else "ACCEPTED"
    if all_pos_ok and all_allowed_ok and all_excluded_ok and all_controls_rejected:
        # PART because infinitely many even N > 24 are not checked by finite computation
        result_status = "PART"
    else:
        result_status = "FAILS"

    excluded_pairs = ", ".join(
        f"N={r['N']}:{r['gram_rank']}>{r['target_dim']}" for r in obs_excluded
    )
    allowed_pairs = ", ".join(
        f"N={r['N']}:{r['gram_rank']}<={r['target_dim']}" for r in obs_allowed
    )

    summary = {
        "result": result_status,
        "checked": (
            "Exact symbolic verification of existence at N=2,4,6 (K=1,2,3: orthonormality, "
            "Knill-Laflamme via Phi_{N-1}, explicit CPTP recovery channels, and projector-to-H_{2N} "
            "Gram identity); exact rational verification of non-existence obstruction for all "
            f"even N in [8,{even_max}] (balance lemma, ker(Phi_1) iso H_{{2N}}, (N-1)-body marginal "
            "membership of all E_{pu}^dag E_{p'u'}, and exact rational LDL^T positive definiteness "
            "of the Gram matrix); odd N trivially excluded since N/2 is not an integer."
        ),
        "not_checked": f"Infinitely many even N > {even_max} (proved algebraically for all even N >= 8 in Theorem 2, not checked individually beyond N={even_max}).",
        "control": control_status,
        "numbers": (
            f"positive codes verified at N=2(K=1),4(K=2),6(K=3); "
            f"allowed Gram ranks ({allowed_pairs}); "
            f"excluded Gram ranks ({excluded_pairs}); "
            f"controls rejected: bad_N6_KL={ctrl_code_N6['kl_ok']}, "
            f"bad_N4_KL={ctrl_code_N4['kl_ok']}, shifted_N6_marg={ctrl_obs_N6['marginal_ok']}"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
