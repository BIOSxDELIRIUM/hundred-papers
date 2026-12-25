#!/usr/bin/env python3
"""Independent verification of the main computational claims in
'Full Lines in Vertices of the Tristochastic Polytope'.

Checks performed from definitions (using only the Python 3.11 standard library
and exact rational/integer arithmetic):
1. Exhaustive vertex enumeration of Delta_1, Delta_2, Delta_3 via exact rational
   Double Description, verifying M(1)=1, M(2)=1, M(3)=2.
2. Independent construction and verification of the paper's explicit vertices
   for every 5 <= n <= 100 (Section 5 for n=5; Section 4 for 6 <= n <= 100,
   also cross-checked against Figure 3 at n=6):
   - Nonnegativity and all 3*n^2 axis-parallel line sums equal to 1.
   - Entry value set contained in {0, 1/n, 1-1/n, 1}.
   - Exactly 6 full lines (2 in each coordinate direction), all uniform (1/n),
     and every other line having 1 or 2 positive entries.
   - Exact extremality (ker(A_S) = {0} over Q) via equivalence-preserving signed
     elimination plus exact rational RREF, independently cross-checked by raw
     sparse full-column-rank elimination mod 10^9+7 for 5 <= n <= 15.
3. Negative controls run through the exact same verifier, all required to be
   rejected.
"""

from fractions import Fraction
import itertools
import json
import sys


# ---------------------------------------------------------------------------
# Exact linear algebra utilities (over Q and F_p)
# ---------------------------------------------------------------------------

def exact_nullspace_basis(num_vars, eq_rows):
    """Return a basis of {v in Q^num_vars : M v = 0} via exact Fraction RREF.

    eq_rows: iterable of dicts {col_idx: int_or_Fraction}.
    """
    if num_vars == 0:
        return []
    mat = []
    for row in eq_rows:
        if not row:
            continue
        r = [Fraction(0)] * num_vars
        nonzero = False
        for c, val in row.items():
            if val != 0:
                r[c] = Fraction(val)
                nonzero = True
        if nonzero:
            mat.append(r)

    pivot_cols = []
    pivot_row = 0
    num_rows = len(mat)
    for col in range(num_vars):
        found = -1
        for r in range(pivot_row, num_rows):
            if mat[r][col] != 0:
                found = r
                break
        if found == -1:
            continue
        mat[pivot_row], mat[found] = mat[found], mat[pivot_row]
        piv = mat[pivot_row][col]
        if piv != 1:
            mat[pivot_row] = [val / piv for val in mat[pivot_row]]
        prow = mat[pivot_row]
        for r in range(num_rows):
            if r != pivot_row and mat[r][col] != 0:
                factor = mat[r][col]
                mrow = mat[r]
                for c in range(col, num_vars):
                    if prow[c] != 0:
                        mrow[c] -= factor * prow[c]
        pivot_cols.append(col)
        pivot_row += 1
        if pivot_row == num_rows:
            break

    pivot_set = set(pivot_cols)
    free_cols = [c for c in range(num_vars) if c not in pivot_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * num_vars
        vec[fc] = Fraction(1)
        for r_idx, pc in enumerate(pivot_cols):
            vec[pc] = -mat[r_idx][fc]
        basis.append(vec)
    return basis


def sparse_rank_mod_p(num_cols, lines, p=1_000_000_007):
    """Independently compute the rank of the 0-1 line-incidence matrix over F_p.

    Full column rank (rank == num_cols) over F_p rigorously proves full column
    rank over Q (some num_cols x num_cols minor is nonzero mod p, hence in Z).
    """
    rows = [{c: 1 for c in line} for line in lines if line]
    col_to_rows = [set() for _ in range(num_cols)]
    for ri, row in enumerate(rows):
        for c in row:
            col_to_rows[c].add(ri)
    used = [False] * len(rows)
    rank = 0
    for col in range(num_cols):
        cands = [ri for ri in col_to_rows[col] if not used[ri]]
        if not cands:
            continue
        piv_ri = min(cands, key=lambda ri: len(rows[ri]))
        used[piv_ri] = True
        rank += 1
        piv_row = rows[piv_ri]
        inv_piv = pow(piv_row[col], p - 2, p)
        for c in piv_row:
            col_to_rows[c].discard(piv_ri)
        for ri in list(col_to_rows[col]):
            row = rows[ri]
            factor = (row[col] * inv_piv) % p
            for c, pv in piv_row.items():
                nv = (row.get(c, 0) - factor * pv) % p
                if nv == 0:
                    if c in row:
                        del row[c]
                        col_to_rows[c].discard(ri)
                else:
                    if c not in row:
                        col_to_rows[c].add(ri)
                    row[c] = nv
    return rank


def check_extremality(n, W_dict):
    """Decide exactly whether a feasible point with support supp = W_dict.keys()
    is an extreme point of Delta_n (i.e. ker(A_supp) = {0} over Q).

    Returns (is_vertex, null_vector_dict_or_None).
    If is_vertex is False, null_vector_dict is a verified nonzero element of
    ker(A_supp) satisfying all 3*n^2 homogeneous line-sum equations.
    """
    supp = sorted(W_dict.keys())
    m = len(supp)
    rc_lines = [[] for _ in range(n * n)]
    rs_lines = [[] for _ in range(n * n)]
    cs_lines = [[] for _ in range(n * n)]
    for idx, (r, c, s) in enumerate(supp):
        rc_lines[r * n + c].append(idx)
        rs_lines[r * n + s].append(idx)
        cs_lines[c * n + s].append(idx)
    all_lines = rc_lines + rs_lines + cs_lines

    # Stage 1: exact equivalence-preserving elimination of 1-term and equal-
    # magnitude 2-term homogeneous equations via signed Union-Find.
    parent = list(range(m))
    sign = [1] * m        # d[i] = sign[i] * d[parent[i]]
    is_zero = [False] * m # valid at roots

    def find(x):
        path = []
        while parent[x] != x:
            path.append(x)
            x = parent[x]
        root = x
        acc = 1
        for node in reversed(path):
            acc *= sign[node]
            parent[node] = root
            sign[node] = acc
        if is_zero[root]:
            return -1, 0
        return root, (acc if path else 1)

    def set_zero(x):
        r, _ = find(x)
        if r != -1:
            is_zero[r] = True
            return True
        return False

    def union_eq(x, cx, y, cy):
        rx, sx = find(x)
        ry, sy = find(y)
        if rx == -1 and ry == -1:
            return False
        if rx == -1:
            is_zero[ry] = True
            return True
        if ry == -1:
            is_zero[rx] = True
            return True
        ex = cx * sx
        ey = cy * sy
        if rx == ry:
            if ex + ey != 0:
                is_zero[rx] = True
                return True
            return False
        rel = -1 if (ex * ey > 0) else 1
        parent[ry] = rx
        sign[ry] = rel
        return True

    active_eqs = [[(idx, 1) for idx in line] for line in all_lines if line]
    while True:
        changed = False
        next_eqs = []
        for eq in active_eqs:
            terms = {}
            for var, coeff in eq:
                r, s = find(var)
                if r == -1:
                    continue
                nv = terms.get(r, 0) + coeff * s
                if nv == 0:
                    terms.pop(r, None)
                else:
                    terms[r] = nv
            tlen = len(terms)
            if tlen == 0:
                continue
            elif tlen == 1:
                (r1, _), = terms.items()
                if set_zero(r1):
                    changed = True
            elif tlen == 2:
                (r1, c1), (r2, c2) = terms.items()
                if abs(c1) == abs(c2):
                    if union_eq(r1, c1, r2, c2):
                        changed = True
                else:
                    next_eqs.append(list(terms.items()))
            else:
                next_eqs.append(list(terms.items()))
        active_eqs = next_eqs
        if not changed:
            break

    roots = sorted({find(i)[0] for i in range(m)} - {-1})
    if not roots:
        return True, None

    # Stage 2: exact rational RREF on the surviving reduced system.
    root_to_col = {r: ci for ci, r in enumerate(roots)}
    reduced_rows = []
    for eq in active_eqs:
        row = {}
        for var, coeff in eq:
            r, s = find(var)
            if r == -1:
                continue
            c = root_to_col[r]
            nv = row.get(c, 0) + coeff * s
            if nv == 0:
                row.pop(c, None)
            else:
                row[c] = nv
        if row:
            reduced_rows.append(row)

    basis = exact_nullspace_basis(len(roots), reduced_rows)
    if not basis:
        return True, None

    # Lift a nonzero reduced nullspace vector back to the original support and
    # independently verify all 3*n^2 homogeneous line sums equal 0.
    v = basis[0]
    d_list = [Fraction(0)] * m
    for i in range(m):
        r, s = find(i)
        if r != -1:
            d_list[i] = s * v[root_to_col[r]]
    if not any(val != 0 for val in d_list):
        raise RuntimeError("Internal error: lifted nullspace vector is zero")
    for line in all_lines:
        if sum(d_list[idx] for idx in line) != 0:
            raise RuntimeError("Internal error: lifted nullspace vector fails line sum")
    d_dict = {supp[i]: d_list[i] for i in range(m) if d_list[i] != 0}
    return False, d_dict


# ---------------------------------------------------------------------------
# General independent verifier for a candidate array of order n
# ---------------------------------------------------------------------------

def verify_claim_on_array(n, W_dict, scale, do_modp_check=False):
    """Independently check all properties of Theorem 1 / Abstract on X = W/scale.

    W_dict maps (r, c, s) -> positive integer weight; missing entries are 0.
    """
    if scale <= 0:
        return {"passes_all": False, "reason": "non-positive scale"}

    # 1. Positivity of stored weights & coordinate bounds
    for (r, c, s), w in W_dict.items():
        if not (0 <= r < n and 0 <= c < n and 0 <= s < n):
            return {"passes_all": False, "reason": "index out of range"}
        if w <= 0:
            return {"passes_all": False, "reason": "non-positive entry in support"}

    # 2. Tristochasticity and line-support statistics
    rc_lines = [[] for _ in range(n * n)]
    rs_lines = [[] for _ in range(n * n)]
    cs_lines = [[] for _ in range(n * n)]
    for (r, c, s), w in W_dict.items():
        rc_lines[r * n + c].append(w)
        rs_lines[r * n + s].append(w)
        cs_lines[c * n + s].append(w)

    is_tristochastic = True
    full_per_dir = []
    all_full_uniform = True
    non_full_at_most_2 = True
    max_non_full_support = 0

    for lines in (rc_lines, rs_lines, cs_lines):
        full_cnt = 0
        for line in lines:
            if sum(line) != scale:
                is_tristochastic = False
            ln = len(line)
            if ln == n:
                full_cnt += 1
                if not all(w * n == scale for w in line):
                    all_full_uniform = False
            else:
                if ln > max_non_full_support:
                    max_non_full_support = ln
                if ln not in (1, 2):
                    non_full_at_most_2 = False
        full_per_dir.append(full_cnt)

    # 3. Four-value set {0, 1/n, 1 - 1/n, 1}
    allowed_vals = {
        Fraction(0),
        Fraction(1, n),
        Fraction(n - 1, n),
        Fraction(1),
    }
    distinct_vals = {Fraction(w, scale) for w in W_dict.values()}
    if len(W_dict) < n * n * n:
        distinct_vals.add(Fraction(0))
    values_ok = distinct_vals.issubset(allowed_vals)

    # 4. Exact extremality check (over Q)
    is_vertex, null_vec = check_extremality(n, W_dict)

    # 5. Optional independent raw sparse rank check over F_p
    modp_ok = None
    if do_modp_check:
        supp = sorted(W_dict.keys())
        m = len(supp)
        rc_idx = [[] for _ in range(n * n)]
        rs_idx = [[] for _ in range(n * n)]
        cs_idx = [[] for _ in range(n * n)]
        for idx, (r, c, s) in enumerate(supp):
            rc_idx[r * n + c].append(idx)
            rs_idx[r * n + s].append(idx)
            cs_idx[c * n + s].append(idx)
        rk = sparse_rank_mod_p(m, rc_idx + rs_idx + cs_idx)
        modp_ok = (rk == m) if is_vertex else (rk < m)

    passes_all = (
        is_tristochastic
        and values_ok
        and tuple(full_per_dir) == (2, 2, 2)
        and all_full_uniform
        and non_full_at_most_2
        and is_vertex
        and (modp_ok is not False)
    )
    return {
        "passes_all": passes_all,
        "is_tristochastic": is_tristochastic,
        "values_ok": values_ok,
        "full_per_dir": tuple(full_per_dir),
        "all_full_uniform": all_full_uniform,
        "non_full_at_most_2": non_full_at_most_2,
        "max_non_full_support": max_non_full_support,
        "is_vertex": is_vertex,
        "has_null_witness": null_vec is not None,
        "modp_ok": modp_ok,
        "support_size": len(W_dict),
    }


# ---------------------------------------------------------------------------
# Exhaustive exact vertex enumeration for Delta_1, Delta_2, Delta_3
# ---------------------------------------------------------------------------

def enumerate_vertices_delta(n):
    """Compute the exact complete vertex set of Delta_n for n in {1, 2, 3}
    via exact rational Double Description starting from B_n^(n-1).
    """
    if n == 1:
        return [(Fraction(1),)]

    d = (n - 1) ** 3
    n2 = n * n
    n3 = n * n * n
    perms = list(itertools.permutations(range(n)))

    verts = []
    for ps in itertools.product(perms, repeat=n - 1):
        x = [Fraction(0)] * n3
        for r in range(n - 1):
            base = r * n2
            p = ps[r]
            for c in range(n):
                x[base + c * n + p[c]] = Fraction(1)
        last_base = (n - 1) * n2
        for c in range(n):
            for s in range(n):
                total = sum(x[r * n2 + c * n + s] for r in range(n - 1))
                x[last_base + c * n + s] = Fraction(1) - total
        mask = 0
        for idx in range(last_base):
            if x[idx] == 0:
                mask |= (1 << idx)
        verts.append((tuple(x), mask))

    # Intersect sequentially with X_{n-1, c, s} >= 0
    for m in range((n - 1) * n2, n3):
        pos_idx = []
        zero_idx = []
        neg_idx = []
        masks = []
        for i, (x, mk) in enumerate(verts):
            masks.append(mk)
            v = x[m]
            if v > 0:
                pos_idx.append(i)
            elif v == 0:
                zero_idx.append(i)
            else:
                neg_idx.append(i)

        new_verts = []
        if neg_idx:
            for ui in pos_idx:
                xu, mu = verts[ui]
                au = xu[m]
                for vi in neg_idx:
                    xv, mv = verts[vi]
                    common = mu & mv
                    if common.bit_count() < d - 1:
                        continue
                    # Combinatorial adjacency test (exact for bounded polytopes)
                    adj = True
                    for wi, mw in enumerate(masks):
                        if wi != ui and wi != vi and (mw & common) == common:
                            adj = False
                            break
                    if not adj:
                        continue
                    bv = -xv[m]
                    denom = au + bv
                    xw = tuple((bv * xu[k] + au * xv[k]) / denom for k in range(n3))
                    if xw[m] != 0:
                        raise RuntimeError("Exact DD intersection failed")
                    new_verts.append((xw, common | (1 << m)))

        next_verts = [verts[i] for i in pos_idx]
        next_verts.extend((verts[i][0], verts[i][1] | (1 << m)) for i in zero_idx)
        next_verts.extend(new_verts)
        verts = next_verts

    return [x for x, _ in verts]


def verify_small_order_exact(n):
    """Exhaustively verify all vertices of Delta_n and compute M(n)."""
    verts = enumerate_vertices_delta(n)
    if len(set(verts)) != len(verts):
        raise RuntimeError(f"Duplicate vertex produced for Delta_{n}")

    n2 = n * n
    max_line_supp = 0
    for x in verts:
        if any(val < 0 for val in x):
            raise RuntimeError(f"Negative entry in vertex of Delta_{n}")
        # Verify all 3*n^2 line sums == 1 and track max line support
        rc_s = [Fraction(0)] * n2
        rs_s = [Fraction(0)] * n2
        cs_s = [Fraction(0)] * n2
        rc_c = [0] * n2
        rs_c = [0] * n2
        cs_c = [0] * n2
        supp_dict = {}
        for r in range(n):
            for c in range(n):
                for s in range(n):
                    val = x[r * n2 + c * n + s]
                    if val > 0:
                        supp_dict[(r, c, s)] = 1
                        rc_s[r * n + c] += val
                        rs_s[r * n + s] += val
                        cs_s[c * n + s] += val
                        rc_c[r * n + c] += 1
                        rs_c[r * n + s] += 1
                        cs_c[c * n + s] += 1
        if any(v != 1 for v in rc_s + rs_s + cs_s):
            raise RuntimeError(f"Line sum != 1 in vertex of Delta_{n}")
        # Independently verify extremality via exact RREF on full support
        supp = sorted(supp_dict.keys())
        eqs = []
        for r in range(n):
            for c in range(n):
                row = {i: 1 for i, (rr, cc, _) in enumerate(supp) if rr == r and cc == c}
                if row:
                    eqs.append(row)
        for r in range(n):
            for s in range(n):
                row = {i: 1 for i, (rr, _, ss) in enumerate(supp) if rr == r and ss == s}
                if row:
                    eqs.append(row)
        for c in range(n):
            for s in range(n):
                row = {i: 1 for i, (_, cc, ss) in enumerate(supp) if cc == c and ss == s}
                if row:
                    eqs.append(row)
        if exact_nullspace_basis(len(supp), eqs):
            raise RuntimeError(f"Non-extreme point returned for Delta_{n}")

        v_max = max(rc_c + rs_c + cs_c)
        if v_max > max_line_supp:
            max_line_supp = v_max

    return len(verts), max_line_supp


# ---------------------------------------------------------------------------
# Paper constructions: Section 5 (n=5) and Section 4 (n >= 6)
# ---------------------------------------------------------------------------

def build_n5_construction():
    """Explicit order-5 squares P and Q copied directly from Section 5."""
    n = 5
    P = [
        [None, 1, 2, 3, 4],
        [1, 0, None, 4, 2],
        [2, 3, 4, 0, 1],
        [0, 4, 1, 2, 3],
        [4, 2, 3, 1, 0],
    ]
    Q_table = {
        (2, 1): 1, (2, 3): 2, (2, 4): 4,
        (3, 1): 2, (3, 3): 4, (3, 4): 1,
        (4, 1): 4, (4, 3): 1, (4, 4): 2,
    }
    return n, P, Q_table, 0, 1, 0, 2, 0, 3


def build_cyclic_construction(n):
    """Cyclic construction from Section 4 for n >= 6."""
    P = [[(i + j) % n for j in range(n)] for i in range(n)]
    if P[0][0] != 0 or P[3][n - 2] != 1:
        raise RuntimeError(f"Unexpected deleted symbols at n={n}")
    P[0][0] = None
    P[3][n - 2] = None

    for i in (1, 2):
        j0 = P[i].index(0)
        j1 = P[i].index(1)
        if j0 != (-i) % n or j1 != (1 - i) % n:
            raise RuntimeError(f"Switch column mismatch at n={n}, row={i}")
        P[i][j0], P[i][j1] = 1, 0

    r0, r1 = 0, 3
    c0, c1 = 0, n - 2
    a, b = 0, 1

    R = [r for r in range(n) if r not in (r0, r1)]
    C = [c for c in range(n) if c not in (c0, c1)]
    S = [s for s in range(n) if s not in (a, b)]
    Q_table = {
        (R[u], C[v]): S[(u + v) % (n - 2)]
        for u in range(n - 2)
        for v in range(n - 2)
    }

    # Cross-check n=6 directly against Figure 3 printed in the paper
    if n == 6:
        fig3_P = [
            [None, 1, 2, 3, 4, 5],
            [0, 2, 3, 4, 5, 1],
            [2, 3, 4, 5, 1, 0],
            [3, 4, 5, 0, None, 2],
            [4, 5, 0, 1, 2, 3],
            [5, 0, 1, 2, 3, 4],
        ]
        fig3_Q = {
            (1, 1): 2, (1, 2): 3, (1, 3): 4, (1, 5): 5,
            (2, 1): 3, (2, 2): 4, (2, 3): 5, (2, 5): 2,
            (4, 1): 4, (4, 2): 5, (4, 3): 2, (4, 5): 3,
            (5, 1): 5, (5, 2): 2, (5, 3): 3, (5, 5): 4,
        }
        if P != fig3_P or Q_table != fig3_Q:
            raise RuntimeError("n=6 cyclic construction disagrees with Figure 3")

    return n, P, Q_table, r0, r1, c0, c1, a, b


def assemble_two_square_weights(n, P, Q_table, r0, r1, c0, c1, a, b):
    """Validate P and Q independently and assemble W = n*X = (n-1)*1_H + 1_T."""
    # Validate partial Latin square P and its two crossed holes
    all_syms = set(range(n))
    holes = []
    for r in range(n):
        seen = set()
        for c in range(n):
            v = P[r][c]
            if v is None:
                holes.append((r, c))
            else:
                if v in seen or not (0 <= v < n):
                    raise ValueError(f"Invalid row {r} in P at n={n}")
                seen.add(v)
        missing = all_syms - seen
        if r == r0 and missing != {a}:
            raise ValueError(f"Row r0 missing {missing} != {{{a}}} at n={n}")
        elif r == r1 and missing != {b}:
            raise ValueError(f"Row r1 missing {missing} != {{{b}}} at n={n}")
        elif r not in (r0, r1) and missing:
            raise ValueError(f"Ordinary row {r} misses {missing} at n={n}")

    for c in range(n):
        seen = {P[r][c] for r in range(n) if P[r][c] is not None}
        missing = all_syms - seen
        if c == c0 and missing != {b}:
            raise ValueError(f"Col c0 missing {missing} != {{{b}}} at n={n}")
        elif c == c1 and missing != {a}:
            raise ValueError(f"Col c1 missing {missing} != {{{a}}} at n={n}")
        elif c not in (c0, c1) and missing:
            raise ValueError(f"Ordinary col {c} misses {missing} at n={n}")

    if set(holes) != {(r0, c0), (r1, c1)}:
        raise ValueError(f"Holes {holes} mismatch at n={n}")

    # Validate Latin square Q of order n-2 on R x C -> S
    R = [r for r in range(n) if r not in (r0, r1)]
    C = [c for c in range(n) if c not in (c0, c1)]
    S_set = set(range(n)) - {a, b}
    if len(Q_table) != (n - 2) * (n - 2):
        raise ValueError(f"Wrong Q size at n={n}")
    for r in R:
        if {Q_table[(r, c)] for c in C} != S_set:
            raise ValueError(f"Q row {r} not Latin at n={n}")
    for c in C:
        if {Q_table[(r, c)] for r in R} != S_set:
            raise ValueError(f"Q col {c} not Latin at n={n}")

    H = {
        (r, c, P[r][c])
        for r in range(n)
        for c in range(n)
        if P[r][c] is not None
    }
    T = {(r, c, s) for (r, c), s in Q_table.items()}
    # Six exceptional lines from Figure 1 cycle: r0 - c0 - b - r1 - c1 - a - r0
    for s in range(n):
        T.add((r0, c0, s))
        T.add((r1, c1, s))
    for r in range(n):
        T.add((r, c0, b))
        T.add((r, c1, a))
    for c in range(n):
        T.add((r1, c, b))
        T.add((r0, c, a))

    W = {}
    for triple in H | T:
        W[triple] = (n - 1 if triple in H else 0) + (1 if triple in T else 0)
    return W


# ---------------------------------------------------------------------------
# Negative controls (must all be rejected by the same checking procedure)
# ---------------------------------------------------------------------------

def run_negative_controls(m3_exact):
    controls = {}

    # Control 1: 1-hole tristochastic 4-value array at n=6 (tristochastic,
    # values in {0, 1/6, 5/6, 1}, all non-full lines have <= 2 entries, but
    # only 3 full lines and NOT a vertex because H extends to a Latin square).
    n = 6
    H1 = {
        (r, c, (r + c) % n)
        for r in range(n)
        for c in range(n)
        if (r, c) != (0, 0)
    }
    T1 = {
        (r, c, 1 + ((r - 1) + (c - 1)) % (n - 1))
        for r in range(1, n)
        for c in range(1, n)
    }
    for k in range(n):
        T1.add((0, 0, k))
        T1.add((0, k, 0))
        T1.add((k, 0, 0))
    W1 = {
        p: (n - 1 if p in H1 else 0) + (1 if p in T1 else 0)
        for p in H1 | T1
    }
    rep1 = verify_claim_on_array(n, W1, scale=n, do_modp_check=True)
    controls["ctrl1_one_hole_nonvertex"] = {
        "rejected": (
            not rep1["passes_all"]
            and rep1["is_tristochastic"]
            and rep1["values_ok"]
            and not rep1["is_vertex"]
            and rep1["has_null_witness"]
            and rep1["modp_ok"] is True
        ),
        "report": rep1,
    }

    # Control 2: Midpoint of valid n=6 vertex X and symbol-swapped X' (swapping
    # symbols 2 <-> 3, which preserves all 6 uniform full lines). Strictly
    # tristochastic with 6 uniform full lines, but NOT a vertex.
    args6 = build_cyclic_construction(6)
    W6 = assemble_two_square_weights(*args6)
    swap23 = {0: 0, 1: 1, 2: 3, 3: 2, 4: 4, 5: 5}
    W_mid = {}
    for (r, c, s), w in W6.items():
        W_mid[(r, c, s)] = W_mid.get((r, c, s), 0) + w
        s2 = swap23[s]
        W_mid[(r, c, s2)] = W_mid.get((r, c, s2), 0) + w
    rep2 = verify_claim_on_array(6, W_mid, scale=12, do_modp_check=True)
    controls["ctrl2_midpoint_6_full_lines_nonvertex"] = {
        "rejected": (
            not rep2["passes_all"]
            and rep2["is_tristochastic"]
            and rep2["full_per_dir"] == (2, 2, 2)
            and rep2["all_full_uniform"]
            and not rep2["is_vertex"]
            and rep2["has_null_witness"]
            and rep2["modp_ok"] is True
        ),
        "report": rep2,
    }

    # Control 3: Corrupt a single line of the valid n=6 vertex (+1 at (0,0,0),
    # -1 at (0,0,1), deleting the zeroed entry). Must fail tristochasticity.
    W_bad = dict(W6)
    W_bad[(0, 0, 0)] += 1
    W_bad[(0, 0, 1)] -= 1
    if W_bad[(0, 0, 1)] == 0:
        del W_bad[(0, 0, 1)]
    rep3 = verify_claim_on_array(6, W_bad, scale=6, do_modp_check=False)
    controls["ctrl3_perturbed_line_sums"] = {
        "rejected": (not rep3["passes_all"] and not rep3["is_tristochastic"]),
        "report": rep3,
    }

    # Control 4: Shifted values for M(3) (claiming M(3)=1 or M(3)=3) must fail
    # against exact vertex enumeration of Delta_3.
    controls["ctrl4_shifted_M3"] = {
        "rejected": (m3_exact != 1 and m3_exact != 3),
        "m3_exact": m3_exact,
    }

    all_rejected = all(c["rejected"] for c in controls.values())
    return all_rejected, controls


# ---------------------------------------------------------------------------
# Main driver
# ---------------------------------------------------------------------------

def main():
    max_order = 100
    modp_max_order = 15

    # 1. Exact exhaustive verification for n = 1, 2, 3
    small_stats = {}
    small_ok = True
    expected_small = {1: 1, 2: 1, 3: 2}
    for n in (1, 2, 3):
        vcount, m_val = verify_small_order_exact(n)
        small_stats[n] = {"vertices": vcount, "M": m_val}
        print(f"Delta_{n}: {vcount} exact vertices, M({n}) = {m_val}")
        if m_val != expected_small[n]:
            small_ok = False

    # 2. Verify explicit vertex constructions for 5 <= n <= 100
    failures = []
    verified_orders = []
    modp_verified_orders = []
    sample_supports = {}

    for n in range(5, max_order + 1):
        if n == 5:
            args = build_n5_construction()
        else:
            args = build_cyclic_construction(n)
        W = assemble_two_square_weights(*args)
        do_modp = (n <= modp_max_order)
        rep = verify_claim_on_array(n, W, scale=n, do_modp_check=do_modp)
        if rep["passes_all"]:
            verified_orders.append(n)
            if do_modp and rep["modp_ok"] is True:
                modp_verified_orders.append(n)
        else:
            failures.append((n, rep))
        if n in (5, 6, 10, 50, 100):
            sample_supports[n] = rep["support_size"]

    print(
        f"Checked explicit constructions for 5 <= n <= {max_order}: "
        f"{len(verified_orders)}/{max_order - 4} passed "
        f"(raw F_p rank cross-check passed for {len(modp_verified_orders)}/"
        f"{modp_max_order - 4} orders 5..{modp_max_order})."
    )
    if failures:
        print(f"FAILURES: {failures[:5]}")

    # 3. Run negative controls
    all_controls_rejected, ctrl_details = run_negative_controls(small_stats[3]["M"])
    for name, info in ctrl_details.items():
        print(f"Negative control {name}: {'REJECTED' if info['rejected'] else 'ACCEPTED'}")

    # 4. Determine overall verdict
    if (not small_ok) or failures:
        result = "FAILS"
    else:
        # The claim in the abstract is quantified over all n >= 5 (infinite);
        # checking 5 <= n <= 100 plus exact n = 1, 2, 3 verifies a finite range.
        result = "PART"

    summary = {
        "result": result,
        "checked": (
            f"Exhaustive exact vertex enumeration of Delta_1, Delta_2, Delta_3 "
            f"(verifying M(1)=1, M(2)=1, M(3)=2); exact tristochasticity, "
            f"4-value membership {{0,1/n,1-1/n,1}}, 6 uniform full lines (2 per "
            f"direction), <=2 positive entries on all other lines, and exact "
            f"extremality over Q for every explicit construction 5 <= n <= {max_order} "
            f"(with independent raw sparse F_p rank cross-check for 5 <= n <= {modp_max_order} "
            f"and exact Figure 3 match at n=6)."
        ),
        "not_checked": (
            f"Orders n > {max_order} (infinitely many), cited order-4 Fischer-Swart "
            f"example (not printed in paper), and universal four-value lower bound "
            f"of 6 full lines for all n >= 3 (Proposition 2)."
        ),
        "control": "REJECTED" if all_controls_rejected else "ACCEPTED",
        "numbers": (
            f"|V(Delta_1)|={small_stats[1]['vertices']} (M=1), "
            f"|V(Delta_2)|={small_stats[2]['vertices']} (M=1), "
            f"|V(Delta_3)|={small_stats[3]['vertices']} (M={small_stats[3]['M']}); "
            f"verified {len(verified_orders)}/{max_order - 4} orders in [5,{max_order}], "
            f"failures={len(failures)}; "
            f"support sizes n=5:{sample_supports.get(5)}, n=6:{sample_supports.get(6)}, "
            f"n=10:{sample_supports.get(10)}, n=50:{sample_supports.get(50)}, "
            f"n=100:{sample_supports.get(100)}; "
            f"negative controls rejected={sum(c['rejected'] for c in ctrl_details.values())}/{len(ctrl_details)}"
        ),
    }
    print(json.dumps(summary))
    if result == "FAILS" or not all_controls_rejected:
        sys.exit(1)


if __name__ == "__main__":
    main()
