#!/usr/bin/env python3
"""
Independent verification of the finite Fano split-tree obstruction certificate
(Theorem 4(iii) / Section 6) from:
"Semigroup-graded bar filtrations, Römer's conjecture for toric face rings,
and matroid 2-sums".

Uses only Python 3.11 standard library, numpy, and pysat (no scipy).
"""

import json
import math
import time
from collections import defaultdict
from fractions import Fraction

import numpy as np
from pysat.solvers import Glucose4


# ---------------------------------------------------------------------------
# 1. Fano matroid F_7 and GL_3(F_2) symmetry group
# ---------------------------------------------------------------------------

def build_fano():
    """Return the 28 bases of F_7 in lex order of increasing triples (0..6)."""
    bases = []
    for a in range(1, 8):
        for b in range(a + 1, 8):
            for c in range(b + 1, 8):
                if (a ^ b ^ c) != 0:
                    bases.append((a - 1, b - 1, c - 1))
    assert len(bases) == 28
    base_to_idx = {b: i for i, b in enumerate(bases)}

    gl3_perms = []
    for v1 in range(1, 8):
        for v2 in range(1, 8):
            if v2 == v1:
                continue
            v12 = v1 ^ v2
            for v3 in range(1, 8):
                if v3 in (v1, v2, v12):
                    continue
                pt_map = [0] * 7
                for x in range(1, 8):
                    y = (
                        (v1 if (x & 1) else 0)
                        ^ (v2 if (x & 2) else 0)
                        ^ (v3 if (x & 4) else 0)
                    )
                    pt_map[x - 1] = y - 1
                perm = tuple(
                    base_to_idx[tuple(sorted((pt_map[a], pt_map[b], pt_map[c])))]
                    for a, b, c in bases
                )
                gl3_perms.append(perm)
    assert len(gl3_perms) == 168
    assert len(set(gl3_perms)) == 168
    return bases, gl3_perms


def canonical_mask(mask, gl3_perms):
    idxs = [i for i in range(28) if (mask >> i) & 1]
    best = mask
    for perm in gl3_perms:
        nm = 0
        for i in idxs:
            nm |= 1 << perm[i]
        if nm < best:
            best = nm
    return best


# ---------------------------------------------------------------------------
# 2. Candidate hyperplane enumeration (Section 6.2)
# ---------------------------------------------------------------------------

def normalize_row(row):
    g = math.gcd(*row)
    if g > 1:
        row = tuple(x // g for x in row)
    else:
        row = tuple(row)
    for x in row:
        if x != 0:
            if x < 0:
                row = tuple(-v for v in row)
            break
    return row


def enumerate_hyperplanes(bases):
    """Enumerate all orthogonal complements of 6 linearly independent columns."""
    id7 = tuple(tuple(1 if i == j else 0 for j in range(7)) for i in range(7))
    current = {id7}
    codim_counts = []
    for _codim in range(1, 7):
        nxt = set()
        for basis in current:
            m = len(basis)
            for a, b, c in bases:
                fs = [row[a] + row[b] + row[c] for row in basis]
                j = -1
                for i in range(m - 1, -1, -1):
                    if fs[i] != 0:
                        j = i
                        break
                if j == -1:
                    continue
                fj = fs[j]
                bj = basis[j]
                new_basis = []
                for i in range(m):
                    if i == j:
                        continue
                    fi = fs[i]
                    if fi == 0:
                        new_basis.append(basis[i])
                    else:
                        bi = basis[i]
                        nr = (
                            fj * bi[0] - fi * bj[0],
                            fj * bi[1] - fi * bj[1],
                            fj * bi[2] - fi * bj[2],
                            fj * bi[3] - fi * bj[3],
                            fj * bi[4] - fi * bj[4],
                            fj * bi[5] - fi * bj[5],
                            fj * bi[6] - fi * bj[6],
                        )
                        new_basis.append(normalize_row(nr))
                nxt.add(tuple(new_basis))
        codim_counts.append(len(nxt))
        current = nxt
    planes = [basis[0] for basis in current]
    return codim_counts, planes


# ---------------------------------------------------------------------------
# 3. Branching tests (i) and (ii) (Section 6.3, Table 1)
# ---------------------------------------------------------------------------

def passes_triple_connectivity(mask, bases, cache, gl3_perms):
    cm = canonical_mask(mask, gl3_perms)
    if cm in cache:
        return cache[cm]
    idxs = [i for i in range(28) if (cm >> i) & 1]
    m = len(idxs)
    # Encode basis vectors in base 4 (sum of 3 0-1 vectors has entries in 0..3)
    codes = [
        (1 << (2 * bases[i][0]))
        + (1 << (2 * bases[i][1]))
        + (1 << (2 * bases[i][2]))
        for i in idxs
    ]
    groups = defaultdict(list)
    for a in range(m):
        ca = codes[a]
        for b in range(a, m):
            cab = ca + codes[b]
            for c in range(b, m):
                groups[cab + codes[c]].append((a, b, c))

    ok = True
    for triples in groups.values():
        n_t = len(triples)
        if n_t <= 1:
            continue
        by_letter = defaultdict(list)
        for tidx, (a, b, c) in enumerate(triples):
            by_letter[a].append(tidx)
            if b != a:
                by_letter[b].append(tidx)
            if c != a and c != b:
                by_letter[c].append(tidx)
        visited = {0}
        stack = [0]
        used_letters = set()
        while stack:
            tidx = stack.pop()
            for let in triples[tidx]:
                if let not in used_letters:
                    used_letters.add(let)
                    for nxt in by_letter[let]:
                        if nxt not in visited:
                            visited.add(nxt)
                            stack.append(nxt)
        if len(visited) < n_t:
            ok = False
            break
    cache[cm] = ok
    return ok


def analyze_node(mask, bases, plane_vals, gl3_perms, t2_cache):
    u_idxs = [i for i in range(28) if (mask >> i) & 1]
    # Find unique unordered pairs with distinct vertices in U
    pair_groups = defaultdict(list)
    codes = {
        i: (
            (1 << (2 * bases[i][0]))
            + (1 << (2 * bases[i][1]))
            + (1 << (2 * bases[i][2]))
        )
        for i in u_idxs
    }
    for idx_a in range(len(u_idxs)):
        i = u_idxs[idx_a]
        ci = codes[i]
        for idx_b in range(idx_a + 1, len(u_idxs)):
            j = u_idxs[idx_b]
            pair_groups[ci + codes[j]].append((i, j))
    unique_pairs = [
        pairs[0] for pairs in pair_groups.values() if len(pairs) == 1
    ]

    strict_planes = 0
    after_t1 = 0
    rej_t2 = 0
    surviving_pairs = defaultdict(int)

    for vals in plane_vals:
        has_pos = False
        has_neg = False
        for i in u_idxs:
            v = vals[i]
            if v > 0:
                has_pos = True
            elif v < 0:
                has_neg = True
            if has_pos and has_neg:
                break
        if not (has_pos and has_neg):
            continue
        strict_planes += 1

        # Test (i): no unique pair strictly separated
        sep = False
        for i, j in unique_pairs:
            vi = vals[i]
            vj = vals[j]
            if (vi > 0 and vj < 0) or (vi < 0 and vj > 0):
                sep = True
                break
        if sep:
            continue
        after_t1 += 1

        # Closed children
        c_pos = 0
        c_neg = 0
        for i in u_idxs:
            v = vals[i]
            if v >= 0:
                c_pos |= 1 << i
            if v <= 0:
                c_neg |= 1 << i

        # Test (ii): quadratic generation in degree 3 for both children
        ok_pos = passes_triple_connectivity(c_pos, bases, t2_cache, gl3_perms)
        ok_neg = ok_pos and passes_triple_connectivity(
            c_neg, bases, t2_cache, gl3_perms
        )
        if not ok_neg:
            rej_t2 += 1
        else:
            cp = canonical_mask(c_pos, gl3_perms)
            cn = canonical_mask(c_neg, gl3_perms)
            pair = (cp, cn) if cp <= cn else (cn, cp)
            surviving_pairs[pair] += 1

    return strict_planes, after_t1, rej_t2, dict(surviving_pairs)


# ---------------------------------------------------------------------------
# 4. Integral bar complex and universal-characteristic rank (Section 6.4)
# ---------------------------------------------------------------------------

def exact_unit_pivot_rank(col_dicts):
    """
    Right-looking Markowitz sparse Gaussian elimination over Z using only +/-1
    pivots. Returns (rank, True) iff every pivot is +/-1 and the remaining
    Schur complement is identically zero, proving rank_F(M) == rank over EVERY
    field F.
    """
    rows = {}
    cols = {}
    for c, cd in enumerate(col_dicts):
        if not cd:
            continue
        cols[c] = {}
        for r, v in cd.items():
            if v != 0:
                cols[c][r] = v
                if r not in rows:
                    rows[r] = {}
                rows[r][c] = v
        if not cols[c]:
            del cols[c]

    sing_rows = [r for r, rd in rows.items() if len(rd) == 1]
    sing_cols = [c for c, cd in cols.items() if len(cd) == 1]

    rank = 0
    while rows:
        piv_r = piv_c = None

        while sing_rows:
            r = sing_rows.pop()
            rd = rows.get(r)
            if rd is not None and len(rd) == 1:
                c, v = next(iter(rd.items()))
                if v == 1 or v == -1:
                    piv_r, piv_c = r, c
                    break

        if piv_r is None:
            while sing_cols:
                c = sing_cols.pop()
                cd = cols.get(c)
                if cd is not None and len(cd) == 1:
                    r, v = next(iter(cd.items()))
                    if v == 1 or v == -1:
                        piv_r, piv_c = r, c
                        break

        if piv_r is None:
            best_score = None
            for r, rd in rows.items():
                lr = len(rd) - 1
                if best_score is not None and lr > best_score:
                    continue
                for c, v in rd.items():
                    if v == 1 or v == -1:
                        score = lr * (len(cols[c]) - 1)
                        if best_score is None or score < best_score:
                            best_score = score
                            piv_r, piv_c = r, c
                            if best_score <= 2:
                                break
                if best_score is not None and best_score <= 2:
                    break

        if piv_r is None:
            return None, False

        piv_val = rows[piv_r][piv_c]
        piv_row = rows.pop(piv_r)
        del piv_row[piv_c]
        piv_col = cols.pop(piv_c)
        del piv_col[piv_r]

        for c2 in piv_row:
            del cols[c2][piv_r]
            if not cols[c2]:
                del cols[c2]

        for r2 in piv_col:
            del rows[r2][piv_c]
            if not rows[r2]:
                del rows[r2]

        if piv_row and piv_col:
            for r2, v_r2 in piv_col.items():
                fac = v_r2 * piv_val
                rd2 = rows.get(r2)
                if rd2 is None:
                    rd2 = {}
                    rows[r2] = rd2
                for c2, v_c2 in piv_row.items():
                    nv = rd2.get(c2, 0) - fac * v_c2
                    if nv == 0:
                        if c2 in rd2:
                            del rd2[c2]
                            del cols[c2][r2]
                            if not cols[c2]:
                                del cols[c2]
                    else:
                        rd2[c2] = nv
                        cd2 = cols.get(c2)
                        if cd2 is None:
                            cd2 = {}
                            cols[c2] = cd2
                        cd2[r2] = nv
                if not rd2:
                    del rows[r2]

        for c2 in piv_row:
            cd2 = cols.get(c2)
            if cd2 is not None and len(cd2) == 1:
                sing_cols.append(c2)
        for r2 in piv_col:
            rd2 = rows.get(r2)
            if rd2 is not None and len(rd2) == 1:
                sing_rows.append(r2)

        rank += 1

    return rank, True


def col_unit_pivot_rank(col_dicts):
    """Sequential column-by-column unit-pivot elimination over Z (Section 6.4)."""
    pivots = []
    for cd in col_dicts:
        if not cd:
            continue
        vec = dict(cd)
        for pr, pcol in pivots:
            coeff = vec.get(pr, 0)
            if coeff != 0:
                for r, pv in pcol.items():
                    nv = vec.get(r, 0) - coeff * pv
                    if nv == 0:
                        vec.pop(r, None)
                    else:
                        vec[r] = nv
        if not vec:
            continue
        pr = None
        sign = 1
        for r, v in vec.items():
            if v == 1:
                pr, sign = r, 1
                break
            if v == -1:
                pr, sign = r, -1
                break
        if pr is None:
            return None, False
        if sign == -1:
            vec = {r: -v for r, v in vec.items()}
        pivots.append((pr, vec))
    return len(pivots), True


def check_bar_defect(mask, n, w_code, bases):
    """Build the fibre bar complex at exponent w_code, verify d^2=0, c(w), and Z-ranks."""
    w = tuple((w_code // (10 ** i)) % 10 for i in range(1, 8))
    if sum(w) != 3 * n or sum(w[i] * (10 ** (i + 1)) for i in range(7)) != w_code:
        raise ValueError(f"Invalid exponent code {w_code} for n={n}")

    U = []
    for idx in range(28):
        if (mask >> idx) & 1:
            vec = [0] * 7
            a, b, c = bases[idx]
            vec[a] = 1
            vec[b] = 1
            vec[c] = 1
            U.append(tuple(vec))

    # Build jU pruned coordinatewise by w
    zero = (0, 0, 0, 0, 0, 0, 0)
    sum_sets = [{zero}]
    for _j in range(1, n + 1):
        prev = sum_sets[-1]
        cur = set()
        for v in prev:
            for u in U:
                nv = (
                    v[0] + u[0], v[1] + u[1], v[2] + u[2], v[3] + u[3],
                    v[4] + u[4], v[5] + u[5], v[6] + u[6],
                )
                if (
                    nv[0] <= w[0] and nv[1] <= w[1] and nv[2] <= w[2]
                    and nv[3] <= w[3] and nv[4] <= w[4] and nv[5] <= w[5]
                    and nv[6] <= w[6]
                ):
                    cur.add(nv)
        sum_sets.append(cur)

    if w not in sum_sets[n]:
        return {"in_monoid": False, "has_defect": False}

    # Independent Euler characteristic recursion eq. (6.2)
    c_memo = {(0, zero): 1}

    def calc_c(deg, target):
        key = (deg, target)
        if key in c_memo:
            return c_memo[key]
        total = 0
        for j in range(1, deg + 1):
            sign = 1 if (j & 1) else -1
            rem_set = sum_sets[deg - j]
            for v in sum_sets[j]:
                rem = (
                    target[0] - v[0], target[1] - v[1], target[2] - v[2],
                    target[3] - v[3], target[4] - v[4], target[5] - v[5],
                    target[6] - v[6],
                )
                if rem in rem_set:
                    total += sign * calc_c(deg - j, rem)
        c_memo[key] = total
        return total

    cw = calc_c(n, w)

    # Enumerate basis words of each length i = 1..n
    basis_words = [[] for _ in range(n + 1)]

    def enum_words(rem_deg, rem_vec, prefix):
        if rem_deg == 0:
            basis_words[len(prefix)].append(tuple(prefix))
            return
        for j in range(1, rem_deg + 1):
            rem_set = sum_sets[rem_deg - j]
            for v in sum_sets[j]:
                nv = (
                    rem_vec[0] - v[0], rem_vec[1] - v[1], rem_vec[2] - v[2],
                    rem_vec[3] - v[3], rem_vec[4] - v[4], rem_vec[5] - v[5],
                    rem_vec[6] - v[6],
                )
                if nv in rem_set:
                    prefix.append(v)
                    enum_words(rem_deg - j, nv, prefix)
                    prefix.pop()

    enum_words(n, w, [])
    s = tuple(len(basis_words[i]) for i in range(1, n + 1))
    euler_from_s = sum(((-1) ** (n - i)) * len(basis_words[i]) for i in range(1, n + 1))
    euler_ok = (euler_from_s == cw)

    # Build boundary matrices d_i : C_i -> C_{i-1} for i = 2..n
    word_to_idx = [
        {word: idx for idx, word in enumerate(basis_words[i])}
        for i in range(n + 1)
    ]
    mats = {}
    for i in range(2, n + 1):
        target_map = word_to_idx[i - 1]
        col_dicts = []
        for word in basis_words[i]:
            cd = {}
            for pos in range(i - 1):
                sign = -1 if (pos % 2 == 0) else 1
                a = word[pos]
                b = word[pos + 1]
                ab = (
                    a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3],
                    a[4] + b[4], a[5] + b[5], a[6] + b[6],
                )
                merged = word[:pos] + (ab,) + word[pos + 2:]
                r = target_map[merged]
                nv = cd.get(r, 0) + sign
                if nv == 0:
                    cd.pop(r, None)
                else:
                    cd[r] = nv
            col_dicts.append(cd)
        mats[i] = col_dicts

    # Verify d_{i-1} o d_i == 0
    d2_zero = True
    for i in range(3, n + 1):
        m_prev = mats[i - 1]
        for cd in mats[i]:
            acc = {}
            for r, v in cd.items():
                for r2, v2 in m_prev[r].items():
                    nv = acc.get(r2, 0) + v * v2
                    if nv == 0:
                        acc.pop(r2, None)
                    else:
                        acc[r2] = nv
            if acc:
                d2_zero = False
                break
        if not d2_zero:
            break

    # Universal-characteristic ranks via unit pivots
    rhos = []
    unit_ok = True
    for i in range(2, n + 1):
        rk, ok = exact_unit_pivot_rank(mats[i])
        if not ok:
            rk, ok = col_unit_pivot_rank(mats[i])
        if not ok:
            unit_ok = False
            rhos.append(None)
        else:
            rhos.append(rk)

    betti = None
    has_defect = False
    b_top = None
    if unit_ok and d2_zero and euler_ok:
        rho_full = [0] + rhos + [0]  # rho_1 = 0, rho_2..rho_n, rho_{n+1} = 0
        betti = tuple(
            s[i - 1] - rho_full[i - 1] - rho_full[i]
            for i in range(1, n + 1)
        )
        b_top = betti[n - 1]
        has_defect = any(betti[i] > 0 for i in range(n - 1))

    return {
        "in_monoid": True,
        "c": cw,
        "euler_ok": euler_ok,
        "d2_zero": d2_zero,
        "unit_ok": unit_ok,
        "s": s,
        "rhos": tuple(rhos),
        "betti": betti,
        "b": b_top,
        "has_defect": has_defect,
    }


# ---------------------------------------------------------------------------
# 5. Leaf obstruction prover: triples + height inequalities + Exact Farkas SMT
# ---------------------------------------------------------------------------

def simplex_farkas_or_height(A):
    """
    Self-contained NumPy Simplex solver (no SciPy) for the always-feasible LP:
        min  sum_{j=0}^{k-1} (u_j + v_j)
        s.t. A^T y + u - v = 0,  sum_i y_i = 1,  y >= 0, u >= 0, v >= 0.
    Dual is:
        max  t
        s.t. A h_tilde >= t * 1,  -1 <= h_tilde <= 1.
    Returns (opt_obj, y, h_tilde).
    """
    m, k = A.shape
    R = k + 1
    N = m + 2 * k
    T = np.zeros((R + 1, N + 1), dtype=np.float64)
    basis = np.empty(R, dtype=np.int64)

    # Row k: sum_i y_i = 1, basic var = y_0
    T[k, :m] = 1.0
    T[k, N] = 1.0
    basis[k] = 0

    # Rows 0..k-1: A^T y + u - v = 0 after eliminating y_0 using row k
    for j in range(k):
        a0 = A[0, j]
        diff = A[:, j] - a0
        if a0 <= 0.0:
            T[j, :m] = diff
            T[j, m + j] = 1.0
            T[j, m + k + j] = -1.0
            T[j, N] = -a0
            basis[j] = m + j
        else:
            T[j, :m] = -diff
            T[j, m + j] = -1.0
            T[j, m + k + j] = 1.0
            T[j, N] = a0
            basis[j] = m + k + j

    # Objective row R: reduced costs c - c_B^T B^{-1} M and -z in col N
    T[R, m:N] = 1.0
    T[R, :] -= T[:k, :].sum(axis=0)

    eps_rc = 1e-9
    eps_piv = 1e-9
    max_iters = 10000
    stall_count = 0
    use_bland = False
    last_obj = float(-T[R, N])

    for _it in range(max_iters):
        rc = T[R, :N]
        if use_bland:
            neg = np.flatnonzero(rc < -eps_rc)
            if neg.size == 0:
                break
            pc = int(neg[0])
        else:
            pc = int(np.argmin(rc))
            if rc[pc] >= -eps_rc:
                break

        col = T[:R, pc]
        pos = np.flatnonzero(col > eps_piv)
        if pos.size == 0:
            break

        ratios = T[pos, N] / col[pos]
        min_ratio = float(np.min(ratios))
        ties = pos[ratios <= min_ratio + 1e-11 * (1.0 + min_ratio)]
        if use_bland:
            pr = int(ties[int(np.argmin(basis[ties]))])
        else:
            pr = int(ties[int(np.argmax(col[ties]))])

        piv = T[pr, pc]
        T[pr, :] /= piv
        factors = T[:, pc].copy()
        factors[pr] = 0.0
        T -= np.outer(factors, T[pr, :])
        T[:, pc] = 0.0
        T[pr, pc] = 1.0
        T[:R, N] = np.maximum(T[:R, N], 0.0)
        basis[pr] = pc

        cur_obj = float(-T[R, N])
        if cur_obj < last_obj - 1e-9:
            last_obj = cur_obj
            stall_count = 0
            use_bland = False
        else:
            stall_count += 1
            if stall_count >= 25:
                use_bland = True

    obj = max(0.0, float(-T[R, N]))
    y = np.zeros(m, dtype=np.float64)
    for r in range(R):
        bv = int(basis[r])
        if bv < m and T[r, N] > 0.0:
            y[bv] = float(T[r, N])
    h_tilde = T[R, m:m + k] - 1.0
    return obj, y, h_tilde


def exact_nullspace(mat):
    """Exact rational nullspace basis of integer matrix mat (nrows x ncols)."""
    nrows = len(mat)
    ncols = len(mat[0]) if nrows else 0
    M = [[Fraction(x) for x in row] for row in mat]
    piv_cols = []
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, nrows):
            if M[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        M[r], M[piv] = M[piv], M[r]
        scale = M[r][c]
        M[r] = [x / scale for x in M[r]]
        for i in range(nrows):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(ncols)]
        piv_cols.append(c)
        r += 1
        if r == nrows:
            break
    piv_set = set(piv_cols)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * ncols
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(piv_cols):
            vec[pc] = -M[row_idx][fc]
        basis.append(vec)
    return free_cols, basis


def frac_vec_to_int(vec):
    lcm_den = 1
    for x in vec:
        lcm_den = math.lcm(lcm_den, x.denominator)
    ints = [int(x * lcm_den) for x in vec]
    g = math.gcd(*ints)
    if g > 1:
        ints = [v // g for v in ints]
    for v in ints:
        if v != 0:
            if v < 0:
                ints = [-x for x in ints]
            break
    return ints


def build_A(active_ineqs, indices, n_verts):
    A = np.zeros((len(indices), n_verts), dtype=np.float64)
    for row, idx in enumerate(indices):
        _, a2, b2, a1, b1 = active_ineqs[idx]
        A[row, a2] += 1.0
        A[row, b2] += 1.0
        A[row, a1] -= 1.0
        A[row, b1] -= 1.0
    return A


def solve_farkas_or_height(active_ineqs, n_verts):
    """
    active_ineqs: list of (choice_id, a2, b2, a1, b1) representing
                  h[a2] + h[b2] - h[a1] - h[b1] > 0.
    Returns:
      ("INFEASIBLE", cert_choices_frozenset) with EXACT integer Farkas proof
      OR
      ("FEASIBLE", h_int_list) with EXACT integer strict height proof.
    """
    m = len(active_ineqs)
    all_idx = list(range(m))
    A_all = build_A(active_ineqs, all_idx, n_verts)
    obj, y, h_tilde = simplex_farkas_or_height(A_all)

    if obj < 1e-7:
        S = [i for i in range(m) if y[i] > 1e-8]
        if not S or simplex_farkas_or_height(
            build_A(active_ineqs, S, n_verts)
        )[0] >= 1e-7:
            S = list(range(m))

        # Phase 1: minimize distinct choice_ids in S for stronger SAT clauses
        seen_cids = list(dict.fromkeys(active_ineqs[idx][0] for idx in S))
        for cid in seen_cids:
            cand = [idx for idx in S if active_ineqs[idx][0] != cid]
            if not cand:
                continue
            obj2, y2, _ = simplex_farkas_or_height(
                build_A(active_ineqs, cand, n_verts)
            )
            if obj2 < 1e-7:
                S_new = [cand[j] for j in range(len(cand)) if y2[j] > 1e-8]
                if S_new and simplex_farkas_or_height(
                    build_A(active_ineqs, S_new, n_verts)
                )[0] < 1e-7:
                    S = S_new
                else:
                    S = cand

        # Phase 2: minimize S to an irreducible infeasible subsystem (IIS)
        i = 0
        while i < len(S):
            cand = S[:i] + S[i + 1:]
            if not cand:
                break
            obj2, y2, _ = simplex_farkas_or_height(
                build_A(active_ineqs, cand, n_verts)
            )
            if obj2 < 1e-7:
                S_new = [cand[j] for j in range(len(cand)) if y2[j] > 1e-8]
                if S_new and simplex_farkas_or_height(
                    build_A(active_ineqs, S_new, n_verts)
                )[0] < 1e-7:
                    S = S_new
                    i = 0
                    continue
                S = cand
                continue
            i += 1

        # Build exact integer matrix A_S^T (n_verts x len(S))
        mat = [[0] * len(S) for _ in range(n_verts)]
        for col, idx in enumerate(S):
            _, a2, b2, a1, b1 = active_ineqs[idx]
            mat[a2][col] += 1
            mat[b2][col] += 1
            mat[a1][col] -= 1
            mat[b1][col] -= 1

        free_cols, basis = exact_nullspace(mat)
        y_int = None
        if len(basis) == 1:
            cand_int = frac_vec_to_int(basis[0])
            if all(v > 0 for v in cand_int):
                y_int = cand_int
        elif len(basis) > 1:
            obj_s, y_s, _ = simplex_farkas_or_height(
                build_A(active_ineqs, S, n_verts)
            )
            if obj_s < 1e-7:
                for lim in (10**4, 10**6, 10**9):
                    alphas = [
                        Fraction(float(y_s[fc])).limit_denominator(lim)
                        for fc in free_cols
                    ]
                    vec = [
                        sum(alphas[t] * basis[t][j] for t in range(len(basis)))
                        for j in range(len(S))
                    ]
                    if all(v >= 0 for v in vec) and any(v > 0 for v in vec):
                        cand_int = frac_vec_to_int(vec)
                        keep = [j for j, v in enumerate(cand_int) if v > 0]
                        S = [S[j] for j in keep]
                        y_int = [cand_int[j] for j in keep]
                        break

        if y_int is not None:
            # Exact integer verification: y_int > 0 and A_S^T y_int == 0
            assert all(v > 0 for v in y_int)
            for row in range(n_verts):
                total = 0
                for j, idx in enumerate(S):
                    _, a2, b2, a1, b1 = active_ineqs[idx]
                    coeff = (
                        (1 if a2 == row else 0)
                        + (1 if b2 == row else 0)
                        - (1 if a1 == row else 0)
                        - (1 if b1 == row else 0)
                    )
                    total += y_int[j] * coeff
                assert total == 0, "Farkas certificate exact check failed!"
            cert_choices = frozenset(active_ineqs[idx][0] for idx in S)
            return "INFEASIBLE", cert_choices

    # Feasible primal: round dual vector h_tilde to exact integer strict heights
    margin = max(obj, 1e-9)
    for mult in (10**4, 10**6, 10**9, 10**12):
        scale = max(mult, int(math.ceil(100.0 / margin)))
        h_int = [int(round(float(h_tilde[v]) * scale)) for v in range(n_verts)]
        if all(
            h_int[a2] + h_int[b2] - h_int[a1] - h_int[b1] > 0
            for _, a2, b2, a1, b1 in active_ineqs
        ):
            return "FEASIBLE", h_int

    raise RuntimeError("LP solver returned neither exact Farkas certificate nor exact height")


def has_fibre_conflict(mask, choice_to_fib):
    seen = 0
    x = mask
    while x:
        lsb = x & -x
        c = lsb.bit_length() - 1
        fb = 1 << choice_to_fib[c]
        if seen & fb:
            return True
        seen |= fb
        x ^= lsb
    return False


def check_leaf_obstructed(mask, bases, use_len5=True, use_smt_farkas=True,
                          sym_vertex_perms=None):
    """
    Check whether polytope P(U) (given by mask of F_7 bases) is obstructed from
    having a regular unimodular flag triangulation.
    """
    u_idxs = [i for i in range(28) if (mask >> i) & 1]
    k = len(u_idxs)
    vec_codes = [
        (1 << (2 * bases[i][0]))
        + (1 << (2 * bases[i][1]))
        + (1 << (2 * bases[i][2]))
        for i in u_idxs
    ]

    # Pair fibres
    pair_groups = defaultdict(list)
    for a in range(k):
        ca = vec_codes[a]
        for b in range(a, k):
            pair_groups[ca + vec_codes[b]].append((a, b))

    fibres = []
    pair_to_choice = {}
    choice_to_fib = []
    choice_pairs = []
    for pairs in pair_groups.values():
        if len(pairs) >= 2:
            fib_id = len(fibres)
            f_choices = []
            for p in pairs:
                cid = len(choice_pairs)
                choice_pairs.append(p)
                choice_to_fib.append(fib_id)
                pair_to_choice[p] = cid
                f_choices.append(cid)
            fibres.append(f_choices)

    n_fibres = len(fibres)
    n_choices = len(choice_pairs)

    # Strict height inequalities h_a2 + h_b2 - h_a1 - h_b1 > 0
    ineqs = []  # (choice_id, a2, b2, a1, b1, code16)
    for f_choices in fibres:
        for c1 in f_choices:
            a1, b1 = choice_pairs[c1]
            c1_neg = (1 << (4 * a1)) + (1 << (4 * b1))
            for c2 in f_choices:
                if c2 == c1:
                    continue
                a2, b2 = choice_pairs[c2]
                code16 = (1 << (4 * a2)) + (1 << (4 * b2)) - c1_neg
                ineqs.append((c1, a2, b2, a1, b1, code16))
    n_ineqs = len(ineqs)

    raw_prohibitions = set()

    # Source (i): triple test
    triple_groups = defaultdict(list)
    for a in range(k):
        ca = vec_codes[a]
        for b in range(a, k):
            cab = ca + vec_codes[b]
            for c in range(b, k):
                triple_groups[cab + vec_codes[c]].append((a, b, c))

    for triples in triple_groups.values():
        if len(triples) < 2:
            continue
        req_masks = []
        for a, b, c in triples:
            rm = 0
            for p in ((a, b), (a, c), (b, c)):
                cid = pair_to_choice.get(p)
                if cid is not None:
                    rm |= 1 << cid
            req_masks.append(rm)
        nt = len(req_masks)
        for i in range(nt):
            ri = req_masks[i]
            for j in range(i + 1, nt):
                comb = ri | req_masks[j]
                if not has_fibre_conflict(comb, choice_to_fib):
                    raw_prohibitions.add(comb)

    # Source (ii): short zero-sum combinations of height inequalities
    ineq_codes = [x[5] for x in ineqs]
    ineq_cmask = [1 << x[0] for x in ineqs]
    ineq_cid = [x[0] for x in ineqs]
    ineq_fib = [choice_to_fib[x[0]] for x in ineqs]

    # Build left_map: sums of 1 or 2 forms (pruning supersets per code)
    left_map = defaultdict(list)

    def add_left(code, cmask):
        lst = left_map[code]
        for prev in lst:
            if (prev & cmask) == prev:
                return
        lst[:] = [prev for prev in lst if (cmask & prev) != cmask]
        lst.append(cmask)

    for i in range(n_ineqs):
        add_left(ineq_codes[i], ineq_cmask[i])

    for i in range(n_ineqs):
        ci_code = ineq_codes[i]
        ci_mask = ineq_cmask[i]
        ci_id = ineq_cid[i]
        ci_fib = ineq_fib[i]
        for j in range(i, n_ineqs):
            if ineq_fib[j] == ci_fib and ineq_cid[j] != ci_id:
                continue
            add_left(ci_code + ineq_codes[j], ci_mask | ineq_cmask[j])

    if use_len5:
        # Match left_map (1..2 forms) against 1, 2, or 3 forms -> lengths 2..5
        for i in range(n_ineqs):
            l_list = left_map.get(-ineq_codes[i])
            if l_list:
                rm = ineq_cmask[i]
                for lm in l_list:
                    full = lm | rm
                    if not has_fibre_conflict(full, choice_to_fib):
                        raw_prohibitions.add(full)
        for i in range(n_ineqs):
            c1 = ineq_codes[i]
            m1 = ineq_cmask[i]
            id1 = ineq_cid[i]
            f1 = ineq_fib[i]
            for j in range(i, n_ineqs):
                id2 = ineq_cid[j]
                f2 = ineq_fib[j]
                if f2 == f1 and id2 != id1:
                    continue
                c12 = c1 + ineq_codes[j]
                m12 = m1 | ineq_cmask[j]
                l_list = left_map.get(-c12)
                if l_list:
                    for lm in l_list:
                        full = lm | m12
                        if not has_fibre_conflict(full, choice_to_fib):
                            raw_prohibitions.add(full)
                for l in range(j, n_ineqs):
                    id3 = ineq_cid[l]
                    f3 = ineq_fib[l]
                    if (f3 == f1 and id3 != id1) or (f3 == f2 and id3 != id2):
                        continue
                    l_list = left_map.get(-(c12 + ineq_codes[l]))
                    if l_list:
                        m123 = m12 | ineq_cmask[l]
                        for lm in l_list:
                            full = lm | m123
                            if not has_fibre_conflict(full, choice_to_fib):
                                raw_prohibitions.add(full)
    else:
        # Match left_map (1..2 forms) against left_map (1..2 forms) -> lengths 2..4
        for code, l_list in left_map.items():
            if code < 0:
                continue
            r_list = left_map.get(-code)
            if not r_list:
                continue
            for lm in l_list:
                for rm in r_list:
                    full = lm | rm
                    if not has_fibre_conflict(full, choice_to_fib):
                        raw_prohibitions.add(full)

    # Discard supersets of smaller prohibitions (all masks have popcount <= 6)
    minimal = set()
    for m in sorted(raw_prohibitions, key=int.bit_count):
        if m == 0:
            minimal = {0}
            break
        sub = (m - 1) & m
        dominated = False
        while sub:
            if sub in minimal:
                dominated = True
                break
            sub = (sub - 1) & m
        if not dominated:
            minimal.add(m)

    n_prohibitions = len(minimal)

    # First check exact Section 6.5 SAT (at-least-one + prohibitions only)
    clauses = []
    for f_choices in fibres:
        clauses.append([c + 1 for c in f_choices])
    for m in minimal:
        cl = []
        x = m
        while x:
            lsb = x & -x
            cl.append(-(lsb.bit_length()))
            x ^= lsb
        clauses.append(cl)

    with Glucose4(bootstrap_with=clauses) as solver:
        sat = solver.solve()
        if not sat:
            return {
                "obstructed": True,
                "paper_unsat": True,
                "choices": n_choices,
                "fibres": n_fibres,
                "ineqs": n_ineqs,
                "prohibitions": n_prohibitions,
                "smt_iters": 0,
                "farkas_cuts": 0,
            }

        if not use_smt_farkas:
            return {
                "obstructed": False,
                "paper_unsat": False,
                "choices": n_choices,
                "fibres": n_fibres,
                "ineqs": n_ineqs,
                "prohibitions": n_prohibitions,
                "smt_iters": 0,
                "farkas_cuts": 0,
            }

        # Add at-most-one per fibre (unique pair per fibre in unimodular triangulation)
        for f_choices in fibres:
            for i in range(len(f_choices)):
                for j in range(i + 1, len(f_choices)):
                    solver.add_clause([-(f_choices[i] + 1), -(f_choices[j] + 1)])

        # Optional WLOG symmetry breaking + orbit amplification of Farkas cuts
        choice_perms = []
        sym_fixed = []
        if sym_vertex_perms is not None and k == 28:
            for vp in sym_vertex_perms:
                cp = []
                for a, b in choice_pairs:
                    pa, pb = vp[a], vp[b]
                    p_img = (pa, pb) if pa <= pb else (pb, pa)
                    cp.append(pair_to_choice[p_img])
                choice_perms.append(tuple(cp))

            # Subgroup orbit symmetry breaking: if all choices of a fibre lie
            # in the stab-orbit of c0, any solution can be mapped by an element
            # of stab (which fixes all previously fixed choices) to select c0.
            stab = list(choice_perms)
            used_fibs = set()
            while True:
                chosen_fix = None
                for f_id, f_choices in sorted(
                    enumerate(fibres), key=lambda x: -len(x[1])
                ):
                    if f_id in used_fibs:
                        continue
                    c0 = f_choices[0]
                    orbit = {p[c0] for p in stab}
                    if set(f_choices).issubset(orbit):
                        chosen_fix = (f_id, c0)
                        break
                if chosen_fix is None:
                    break
                f_id, c0 = chosen_fix
                used_fibs.add(f_id)
                sym_fixed.append(c0)
                solver.add_clause([c0 + 1])
                stab = [p for p in stab if p[c0] == c0]

        ineqs_by_choice = [[] for _ in range(n_choices)]
        for c1, a2, b2, a1, b1, _code16 in ineqs:
            ineqs_by_choice[c1].append((c1, a2, b2, a1, b1))

        smt_iters = 0
        farkas_cuts = 0
        seen_cuts = set()
        while solver.solve():
            smt_iters += 1
            model = solver.get_model()
            chosen = [c for c in range(n_choices) if model[c] > 0]
            assert len(chosen) == n_fibres
            active_ineqs = []
            for c in chosen:
                active_ineqs.extend(ineqs_by_choice[c])

            status, payload = solve_farkas_or_height(active_ineqs, k)
            if status == "FEASIBLE":
                h_int = payload
                # Independent exact check: every chosen pair strictly minimizes
                # its fibre and no two distinct triples with equal sum survive.
                chosen_set = set(chosen)
                for f_choices in fibres:
                    sel = [c for c in f_choices if c in chosen_set]
                    assert len(sel) == 1
                    a1, b1 = choice_pairs[sel[0]]
                    h1 = h_int[a1] + h_int[b1]
                    for c2 in f_choices:
                        if c2 != sel[0]:
                            a2, b2 = choice_pairs[c2]
                            assert h_int[a2] + h_int[b2] > h1
                for triples in triple_groups.values():
                    if len(triples) < 2:
                        continue
                    good_triples = 0
                    for a, b, c in triples:
                        all_sel = True
                        for p in ((a, b), (a, c), (b, c)):
                            cid = pair_to_choice.get(p)
                            if cid is not None and cid not in chosen_set:
                                all_sel = False
                                break
                        if all_sel:
                            good_triples += 1
                    assert good_triples <= 1
                return {
                    "obstructed": False,
                    "paper_unsat": False,
                    "choices": n_choices,
                    "fibres": n_fibres,
                    "ineqs": n_ineqs,
                    "prohibitions": n_prohibitions,
                    "smt_iters": smt_iters,
                    "farkas_cuts": farkas_cuts,
                    "witness_h": h_int,
                }

            cert_choices = payload
            if choice_perms:
                for cp in choice_perms:
                    img = frozenset(cp[c] for c in cert_choices)
                    if img not in seen_cuts:
                        seen_cuts.add(img)
                        solver.add_clause([-(c + 1) for c in img])
                        farkas_cuts += 1
            else:
                if cert_choices not in seen_cuts:
                    seen_cuts.add(cert_choices)
                    solver.add_clause([-(c + 1) for c in cert_choices])
                    farkas_cuts += 1

        return {
            "obstructed": True,
            "paper_unsat": False,
            "choices": n_choices,
            "fibres": n_fibres,
            "ineqs": n_ineqs,
            "prohibitions": n_prohibitions,
            "smt_iters": smt_iters,
            "farkas_cuts": farkas_cuts,
            "sym_fixed": len(sym_fixed),
        }


# ---------------------------------------------------------------------------
# 6. Main verification driver
# ---------------------------------------------------------------------------

def main():
    t0 = time.time()
    mismatches = []

    bases, gl3_perms = build_fano()
    root_mask = (1 << 28) - 1  # 268435455

    # Step A: Enumerate candidate hyperplanes (Section 6.2)
    codim_counts, planes = enumerate_hyperplanes(bases)
    expected_codim = [28, 378, 2646, 8953, 11298, 3339]
    if codim_counts != expected_codim:
        mismatches.append(f"codim_counts={codim_counts} != {expected_codim}")

    plane_vals = [
        tuple(n[a] + n[b] + n[c] for a, b, c in bases)
        for n in planes
    ]

    # Step B: Branching table (Section 6.3, Table 1)
    t2_cache = {}
    expected_tree = {
        268435455: (84, 63, {(1048575, 58195967): 21}),
        1048575: (28, 16, {
            (81907, 1007615): 4,
            (259057, 524287): 4,
            (259057, 1015679): 4,
        }),
        1007615: (15, 9, {
            (127985, 483327): 2,
            (238577, 1007487): 2,
            (259057, 524239): 1,
            (226161, 524095): 1,
        }),
    }
    tree_results = {}
    root_strict = None
    for node_mask, (exp_t1, exp_r2, exp_pairs) in expected_tree.items():
        strict_n, after_t1, rej_t2, surv = analyze_node(
            node_mask, bases, plane_vals, gl3_perms, t2_cache
        )
        tree_results[node_mask] = (strict_n, after_t1, rej_t2, surv)
        if node_mask == root_mask:
            root_strict = strict_n
            if strict_n != 3318:
                mismatches.append(f"root_strict_planes={strict_n} != 3318")
        if (after_t1, rej_t2, surv) != (exp_t1, exp_r2, exp_pairs):
            mismatches.append(
                f"tree[{node_mask}]: got ({after_t1}, {rej_t2}, {surv}) "
                f"!= ({exp_t1}, {exp_r2}, {exp_pairs})"
            )

    # Step C: Six integral bar defects (Section 6.4, Tables 2 & 3)
    table2_3 = [
        (524287, 5, 22220430, 27, (1, 100, 774, 1608, 960), (1, 99, 675, 932), 28),
        (1015679, 5, 23301330, 27, (1, 100, 774, 1608, 960), (1, 99, 675, 932), 28),
        (524239, 5, 22220430, 27, (1, 100, 774, 1608, 960), (1, 99, 675, 932), 28),
        (483327, 5, 22121430, 69, (1, 142, 1260, 2820, 1770), (1, 141, 1119, 1700), 70),
        (524095, 4, 11211330, 54, (1, 70, 327, 312), (1, 69, 257), 55),
        (1007487, 4, 12301230, 9, (1, 40, 150, 120), (1, 39, 110), 10),
    ]
    bar_obstructed = set()
    for mask, n, w_code, exp_c, exp_s, exp_rhos, exp_b in table2_3:
        res = check_bar_defect(mask, n, w_code, bases)
        if res["has_defect"]:
            bar_obstructed.add(mask)
        else:
            mismatches.append(f"bar[{mask}] failed to prove defect: {res}")
        if (res["c"], res["s"], res["rhos"], res["b"]) != (
            exp_c, exp_s, exp_rhos, exp_b
        ):
            mismatches.append(
                f"bar[{mask}] stats mismatch: got "
                f"({res['c']}, {res['s']}, {res['rhos']}, {res['b']}) != "
                f"({exp_c}, {exp_s}, {exp_rhos}, {exp_b})"
            )
        exp_betti = tuple([0] * (n - 2) + [1, exp_b])
        if res["betti"] != exp_betti:
            mismatches.append(f"bar[{mask}] betti={res['betti']} != {exp_betti}")

    # Step D: Leaf obstructions for intermediate nodes (Section 6.5)
    expected_leaves = {
        1048575: (98, 45, 130, 3698),
        1007615: (66, 31, 78, 892),
    }
    leaf_obstructed = set()
    leaf_stats = {}
    for mask, (ec, ef, ei, ep) in expected_leaves.items():
        res = check_leaf_obstructed(mask, bases, use_len5=True, use_smt_farkas=False)
        leaf_stats[mask] = res
        if res["obstructed"]:
            leaf_obstructed.add(mask)
        else:
            mismatches.append(f"leaf[{mask}] not UNSAT under Section 6.5 rules")
        got = (res["choices"], res["fibres"], res["ineqs"], res["prohibitions"])
        if got != (ec, ef, ei, ep):
            mismatches.append(f"leaf[{mask}] counts={got} != {(ec, ef, ei, ep)}")

    # Step E: Independent root leaf obstruction for P(F_7) (268435455)
    root_leaf_res = check_leaf_obstructed(
        root_mask,
        bases,
        use_len5=False,
        use_smt_farkas=True,
        sym_vertex_perms=gl3_perms,
    )
    leaf_stats[root_mask] = root_leaf_res
    if root_leaf_res["obstructed"]:
        leaf_obstructed.add(root_mask)
    else:
        mismatches.append("root 268435455 was NOT leaf-obstructed!")

    # Step F: Verify logical closure of the obstruction tree from root 268435455
    excluded = set(bar_obstructed)
    changed = True
    while changed:
        changed = False
        for node_mask, (_, _, _, surv) in tree_results.items():
            if node_mask in excluded:
                continue
            if node_mask not in leaf_obstructed:
                continue
            if all((c1 in excluded or c2 in excluded) for c1, c2 in surv):
                excluded.add(node_mask)
                changed = True

    tree_closed = (root_mask in excluded)
    if not tree_closed:
        mismatches.append("Obstruction tree did NOT close at root 268435455")

    # Step G: Negative Controls
    # Control 1: Contraction F_7 / 7 (12 bases containing element 7) is a rank-2
    # graphic/series-parallel matroid (no F_7 or F_7^* minor) admitting a regular
    # unimodular flag triangulation; leaf-obstruction prover MUST reject obstruction.
    f7_contract_7 = sum(1 << i for i, b in enumerate(bases) if 6 in b)
    ctrl1 = check_leaf_obstructed(
        f7_contract_7, bases, use_len5=True, use_smt_farkas=True
    )
    ctrl1_rejected = (not ctrl1["obstructed"]) and ("witness_h" in ctrl1)

    # Control 2: Non-defect control exponent from Section 6.6 at full mask
    # (n=4, code=21122220) where b = c(w) = 695 and H_3 = 0; bar defect prover
    # MUST reject it as a Koszulness obstruction.
    ctrl2 = check_bar_defect(root_mask, 4, 21122220, bases)
    ctrl2_rejected = (
        (not ctrl2["has_defect"])
        and ctrl2["unit_ok"]
        and ctrl2["d2_zero"]
        and ctrl2["c"] == 695
        and ctrl2["b"] == 695
    )

    control_status = "REJECTED" if (ctrl1_rejected and ctrl2_rejected) else "ACCEPTED"
    result = "HOLDS" if (tree_closed and len(mismatches) == 0) else "FAILS"
    elapsed = time.time() - t0

    print(f"Elapsed: {elapsed:.2f}s")
    print(f"Codimension hyperplane counts: {codim_counts} (root strict: {root_strict})")
    print(
        f"Root leaf obstruction (F_7): obstructed={root_leaf_res['obstructed']}, "
        f"choices={root_leaf_res['choices']}, fibres={root_leaf_res['fibres']}, "
        f"smt_iters={root_leaf_res['smt_iters']}, farkas_cuts={root_leaf_res['farkas_cuts']}, "
        f"sym_fixed={root_leaf_res.get('sym_fixed', 0)}"
    )
    print(
        f"Intermediate leaf obstructions: 1048575={leaf_stats[1048575]['prohibitions']} prohibs UNSAT, "
        f"1007615={leaf_stats[1007615]['prohibitions']} prohibs UNSAT"
    )
    print(f"Bar-obstructed terminal masks verified: {sorted(bar_obstructed)}")
    print(f"Tree closed at root 268435455: {tree_closed}")
    print(
        f"Negative Control 1 (F_7/7 leaf): obstructed={ctrl1['obstructed']}, "
        f"exact_h_found={'witness_h' in ctrl1}"
    )
    print(
        f"Negative Control 2 (F_7 bar control n=4, 21122220): has_defect={ctrl2['has_defect']}, "
        f"c={ctrl2['c']}, b={ctrl2['b']}, betti={ctrl2['betti']}"
    )
    if mismatches:
        print("MISMATCHES:", mismatches)

    summary = {
        "result": result,
        "checked": (
            "Full finite F_7 split-tree obstruction certificate: all 3339 candidate "
            "hyperplanes (codim 1..6), root P(F_7) leaf obstruction via SAT + exact "
            "integer Farkas certificates, full branching reduction at 268435455, "
            "1048575, 1007615 (Table 1), Section 6.5 leaf UNSAT proofs for 1048575 "
            "and 1007615, universal-characteristic integral bar homology defects "
            "for all 6 terminal masks (Tables 2-3), and tree closure."
        ),
        "not_checked": (
            "Theoretical face-restriction, duality, and Lemma 6.1 reduction from "
            "an arbitrary matroid with an F_7 or F_7^* minor to P(F_7) (Section 6)."
        ),
        "control": control_status,
        "numbers": (
            f"codims={codim_counts}; root_strict={root_strict}; "
            f"prohibs=(1048575:{leaf_stats[1048575]['prohibitions']},"
            f"1007615:{leaf_stats[1007615]['prohibitions']}); "
            f"root_smt_iters={root_leaf_res['smt_iters']}; "
            f"root_farkas_cuts={root_leaf_res['farkas_cuts']}; "
            f"bar_defects={len(bar_obstructed)}/6; "
            f"ctrl1_obstructed={ctrl1['obstructed']}; "
            f"ctrl2_b_eq_c={ctrl2['b']}=={ctrl2['c']}; "
            f"mismatches={len(mismatches)}; elapsed_s={elapsed:.2f}"
        ),
    }
    print(json.dumps(summary), flush=True)


if __name__ == "__main__":
    main()
