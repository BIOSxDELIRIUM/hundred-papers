#!/usr/bin/env python3
"""
Independent, pure-stdlib Python 3.11 exact verification of the main finite claim
(Proposition 12, announced in the abstract) in:
  "Sharp Interaction Thresholds for Local Certification of Hypergraph Cut Costs"
  (m = 5, 11 sites: beta_{4,4}(q_5) = beta_{6,2}(q_5) = 13, beta_{7,2}(q_5) = 16 = beta_rep(q_5)).

RESPONSE TO REFEREE ON FOURTH-ORDER WORDS IN R_{6,2}(J) AND R_{7,2}(J):
-----------------------------------------------------------------------
By Section 2 of the paper, a normalized complement-symmetric profile f belongs to
R_{K,r}(J) iff it satisfies ALL THREE defining axioms:
  (2) f^pi in HC(pi) = cone{chi_E : E subset pi, |E| >= 2} for EVERY partition pi with |pi| <= K;
  (3) (-1)^|X| M_X(f^pi) <= 0 for EVERY partition pi and nonempty X subset pi;
  (5) Delta_X f^pi(B) <= 0 for EVERY partition pi, disjoint X, B subset pi, 2 <= |X| <= r, |X| even.

In particular, R_{K,2}(J) is NOT restricted to even differences of order <= 2: it ALSO
enforces defining Axiom (2), i.e. full hypergraph cut-cone membership f^pi in HC(pi)
on every quotient partition pi with |pi| <= K.

For each fourth-order B-word u in certificates A and B' (4 distinct digits, 'B', and '.'),
the distinct symbols of u partition the 11 sites J into exactly |pi_u| = 6 nonempty blocks.
Every site subset evaluated in D_u(f) is a union of blocks of pi_u (block 'B' plus a subset
of the 4 digit blocks), so D_u(f) = L_u(f^{pi_u}) is a linear functional on profiles over
the 6-block quotient pi_u.

When K >= 6 (i.e., for BOTH R_{6,2}(J) and R_{7,2}(J)), Axiom (2) gives
    f^{pi_u} in HC(pi_u) = cone{chi_E : E subset pi_u, |E| >= 2},
so f^{pi_u} = sum_{|E|>=2} c_E chi_E with c_E >= 0.
Our checker `verify_quotient_cone_functional` explicitly evaluates L_u(chi_E) on ALL
2^6 - 6 - 1 = 57 extreme-ray generators chi_E of HC(pi_u) and confirms L_u(chi_E) >= 0
for every single one. By linearity on HC(pi_u), D_u(f) = sum c_E L_u(chi_E) >= 0 holds
for EVERY f in R_{6,2}(J) and R_{7,2}(J) directly from defining Axiom (2), with zero
unproved shortcuts — by the exact same cone-duality check used for the 7-block
inequalities Q_{u_y, w^y} and Q_{u_x, w^x} (120 generators).

Meanwhile, for R_{4,4}(J), |pi_u| = 6 > 4 so Axiom (2) does NOT apply, and the fourth-order
B-words are instead certified directly by defining Axiom (5) (order 4 <= r = 4). All
non-B words are certified directly by defining Axiom (3) (empty-base signs on arbitrary
partitions). Negative controls NC4a and NC4b explicitly verify that a 6-block fourth-order
word is REJECTED at (K=5, r=2) and an invalid 5-block odd-order B-word is REJECTED by the
HC(pi_u) generator check at (K=6, r=2).
"""

import itertools
import json
import math
import time
from collections import Counter, defaultdict
from fractions import Fraction

# ---------------------------------------------------------------------------
# 1. Definitions and data transcribed directly from the paper (Sections 3 & 6)
# ---------------------------------------------------------------------------
M = 5
N_SITES = 2 * M + 1  # 11 sites: 0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5
ALL_MASK = (1 << N_SITES) - 1

# Table of numerators of 21*x indexed by (s, t) on the shore containing site 0,
# where s = # split pairs, t = # pairs wholly present (Section 6, "Upper certificate").
PAPER_TABLE_21X_ROWS_T = {
    0: [273, 409, 488, 529, 551, 552],
    1: [391, 468, 509, 531, 530],
    2: [433, 474, 494, 487],
    3: [409, 423, 404],
    4: [301, 262],
    5: [0],
}

PAPER_TABLE_21X = {
    (s, t): val
    for t, row in PAPER_TABLE_21X_ROWS_T.items()
    for s, val in enumerate(row)
}

FREE_COORDS = sorted(k for k in PAPER_TABLE_21X if k != (0, 5))
assert len(FREE_COORDS) == 20

# Certificate A for beta_{4,4}(q_5) >= 13 and beta_{6,2}(q_5) >= 13 (Section 6.1)
PAPER_CERT_A = [
    ("x", "0.....BB123", Fraction(7, 2)),
    ("y", "0...BB1B2B3", Fraction(6, 1)),
    ("y", "0..B1B1B2B3", Fraction(1, 1)),
    ("x", "0.B.B.B1123", Fraction(13, 4)),
    ("y", "0.B.1.1.2.3", Fraction(1, 1)),
    ("y", "0.B.B.B.B11", Fraction(5, 2)),
    ("x", "0.111232425", Fraction(1, 2)),
    ("x", "01122343545", Fraction(1, 4)),
]

# Certificate B' and 7-block vectors for beta_{7,2}(q_5) >= 16 (Sections 6.1-6.2)
PAPER_CERT_BPRIME = [
    ("x", "0.B.B.B1123", Fraction(240, 1)),
    ("y", "01122334567", Fraction(11, 1)),
    ("y", "0.1.2334455", Fraction(6, 1)),
    ("y", "0.1.2.34567", Fraction(20, 1)),
    ("y", "0....B1B2B3", Fraction(240, 1)),
]

PAPER_UY = "01234454634"
PAPER_UX = "01234442526"

PAPER_WY_SPEC = [
    (8, "-++-+--+"),
    (18, "-+-++-"),
    (40, "+--+-+"),
    (48, "-++-+--+"),
]

PAPER_WX_SPEC = [
    (8, "-++-+--+"),
    (20, "-++-+--+"),
    (40, "+--+-++-"),
    (52, "+--+-++-"),
]


def decode_w_vector(spec):
    w = [0] * 64
    for start, pat in spec:
        for offset, ch in enumerate(pat):
            idx = start + offset
            assert 1 <= idx <= 63
            assert w[idx] == 0, f"Overlapping index {idx}"
            if ch == "+":
                w[idx] = 240
            elif ch == "-":
                w[idx] = -240
            else:
                raise ValueError(f"Unexpected symbol {ch}")
    return w


def shore_type(sites_mask):
    """Return (s, t) on the shore containing site 0."""
    if (sites_mask & 1) == 0:
        sites_mask = ALL_MASK ^ sites_mask
    s = 0
    t = 0
    for i in range(M):
        c = ((sites_mask >> (2 * i + 1)) & 1) + ((sites_mask >> (2 * i + 2)) & 1)
        if c == 1:
            s += 1
        elif c == 2:
            t += 1
    return (s, t)


def q_formula(s, t):
    return s + (1 if s + t < M else 0)


def verify_g_orbit_structure():
    """
    Verify on all 2^10 = 1024 unordered bipartitions {S, J\\S} that the 21 shore
    types (s, t) are in exact 1-to-1 correspondence with the G-orbits of bipartitions
    under G = S_5 \\ltimes (Z/2)^5, with |(0,0)| = 1 (central singleton {0}) and
    |(0,5)| = 1 (trivial cut empty/J). This rigorously justifies reducing G-averaged
    lower-bound identities to the 20 free (s, t) coordinates even for non-symmetric
    feasible profiles (x, y).
    """
    counts = Counter()
    for mask in range(1, 1 << N_SITES, 2):  # shores containing site 0
        counts[shore_type(mask)] += 1
    ok = (sum(counts.values()) == (1 << (N_SITES - 1))) and (len(counts) == 21)
    for s in range(M + 1):
        for t in range(M + 1 - s):
            expected = math.comb(M, s) * math.comb(M - s, t) * (1 << s)
            if counts[(s, t)] != expected:
                ok = False
    ok = ok and (counts[(0, 0)] == 1) and (counts[(0, 5)] == 1) and (counts[(1, 4)] == 2 * M)
    return ok


# ---------------------------------------------------------------------------
# 2. Construct q_5 directly from the binary linear code C_5 over F_2
#    and verify beta_rep(q_5) = 16 (Theorem 3 for m = 5) from first principles.
# ---------------------------------------------------------------------------
def f2_rank(cols):
    basis = []
    for x in cols:
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def verify_code_and_exact_rep():
    # Generator matrix columns of C_5 over F_2^(m+1):
    # col 0 = e_0; col (2i-1) = e_i; col (2i) = e_0 + e_i.
    cols = [1]
    for i in range(1, M + 1):
        cols.append(1 << i)
        cols.append(1 | (1 << i))

    rank_full = f2_rank(cols)
    assert rank_full == M + 1

    ranks = [0] * (1 << N_SITES)
    for mask in range(1 << N_SITES):
        sub = [cols[j] for j in range(N_SITES) if (mask >> j) & 1]
        ranks[mask] = f2_rank(sub)

    q5 = [0] * (1 << N_SITES)
    formula_ok = True
    for mask in range(1 << N_SITES):
        q5[mask] = ranks[mask] + ranks[ALL_MASK ^ mask] - rank_full
        s, t = shore_type(mask)
        if q5[mask] != q_formula(s, t):
            formula_ok = False

    sym_ok = (q5[0] == 0) and all(q5[m] == q5[ALL_MASK ^ m] for m in range(1 << N_SITES))
    singletons_ok = all(q5[1 << j] == 1 for j in range(N_SITES))

    # Primal optimal signed hypergraph representation eq. (7) for m = 5
    pos_gens = []
    neg_gens = []
    for subset in range(1, 1 << M):
        k = subset.bit_count()
        d_I = 1 if (k % 2 == 1) else -1
        L_mask = 0
        for i in range(M):
            if (subset >> i) & 1:
                L_mask |= (1 << (2 * i + 1)) | (1 << (2 * i + 2))
        D_mask = 1 | L_mask
        if d_I > 0:
            pos_gens.append(D_mask)
        else:
            neg_gens.append(D_mask)
        if k >= 2:
            if -d_I > 0:
                pos_gens.append(L_mask)
            else:
                neg_gens.append(L_mask)

    x0 = [0] * (1 << N_SITES)
    y0 = [0] * (1 << N_SITES)
    for g in pos_gens:
        g_cnt = g.bit_count()
        for mask in range(1 << N_SITES):
            c = (mask & g).bit_count()
            if 0 < c < g_cnt:
                x0[mask] += 1
    for g in neg_gens:
        g_cnt = g.bit_count()
        for mask in range(1 << N_SITES):
            c = (mask & g).bit_count()
            if 0 < c < g_cnt:
                y0[mask] += 1

    primal_diff_ok = all(x0[m] - y0[m] == q5[m] for m in range(1 << N_SITES))
    primal_cost = max(max(x0[1 << j], y0[1 << j]) for j in range(N_SITES))

    # Dual functional F(f) = sum_{I subset [m]} (-1)^|I| M_{D_I}(f)
    # Expanded directly from the definition M_X(f) = sum_{A subset X} (-1)^{|X|-|A|} f(A)
    # without assuming Grishuhin's identity eq. (1).
    c_F = [0] * (1 << N_SITES)
    for subset in range(1 << M):
        k_i = subset.bit_count()
        sign_I = 1 if (k_i % 2 == 0) else -1
        L_mask = 0
        for i in range(M):
            if (subset >> i) & 1:
                L_mask |= (1 << (2 * i + 1)) | (1 << (2 * i + 2))
        d_mask = 1 | L_mask
        d_sz = d_mask.bit_count()
        A = d_mask
        while True:
            sign_A = 1 if ((d_sz - A.bit_count()) % 2 == 0) else -1
            c_F[A] += sign_I * sign_A
            if A == 0:
                break
            A = (A - 1) & d_mask

    nz_F = [(A, coeff) for A, coeff in enumerate(c_F) if coeff != 0]
    F_q5 = sum(coeff * q5[A] for A, coeff in nz_F)

    # Verify |F(chi_T)| <= 1_{0 in T} directly on all 2036 generators T (|T| >= 2)
    dual_gens_ok = True
    dual_checked = 0
    for T in range(1 << N_SITES):
        t_sz = T.bit_count()
        if t_sz < 2:
            continue
        dual_checked += 1
        f_val = 0
        for A, coeff in nz_F:
            c = (A & T).bit_count()
            if 0 < c < t_sz:
                f_val += coeff
        bound = 1 if (T & 1) else 0
        if abs(f_val) > bound:
            dual_gens_ok = False
            break
    assert dual_checked == (1 << N_SITES) - N_SITES - 1

    # F(q_5) = 31 <= P_0 + N_0 and P_0 - N_0 = 1 => P_0 >= 16.
    exact_rep_ok = (
        formula_ok
        and sym_ok
        and singletons_ok
        and primal_diff_ok
        and primal_cost == 16
        and dual_gens_ok
        and F_q5 == 31
    )
    return exact_rep_ok, q5, {
        "formula_ok": formula_ok,
        "primal_diff_ok": primal_diff_ok,
        "primal_cost": primal_cost,
        "F_q5": F_q5,
        "dual_gens_ok": dual_gens_ok,
        "dual_checked": dual_checked,
    }


# ---------------------------------------------------------------------------
# 3. Complete enumeration of all G-orbits of partitions of 11 sites
#    (G = S_5 \ltimes (Z/2)^5), verified per block count k=1..11 against
#    Stirling numbers S(11, k), Bell(11) = 678,570, total sign checks = 66,298,808,
#    and K=6 counts (12,594 multisets / 241 representatives).
# ---------------------------------------------------------------------------
def canonicalize_rooted_multigraph(k, edges):
    """
    Canonicalize a rooted multigraph on vertices {0, ..., k-1} with root 0
    and no isolated vertices in {1, ..., k-1}.
    Returns (canon_key, edges_rep, aut_size).
    """
    adj = [[] for _ in range(k)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    visited = [False] * k
    comps = []
    for start in range(k):
        if not visited[start]:
            stack = [start]
            visited[start] = True
            comp = []
            while stack:
                x = stack.pop()
                comp.append(x)
                for y in adj[x]:
                    if not visited[y]:
                        visited[y] = True
                        stack.append(y)
            comps.append(comp)

    comp_id = [0] * k
    for cid, comp in enumerate(comps):
        for v in comp:
            comp_id[v] = cid

    comp_edges = [[] for _ in range(len(comps))]
    for u, v in edges:
        comp_edges[comp_id[u]].append((u, v))

    # Component 0 always contains root 0
    c0_verts = comps[0]
    c0_edges = comp_edges[0]
    other0 = [v for v in c0_verts if v != 0]
    r0 = len(other0)

    if r0 == 0:
        best0 = tuple(sorted(c0_edges))
        aut0 = 1
    else:
        deg = Counter()
        loops = Counter()
        to0 = Counter()
        for u, v in c0_edges:
            if u == v:
                deg[u] += 2
                loops[u] += 1
            else:
                deg[u] += 1
                deg[v] += 1
                if u == 0:
                    to0[v] += 1
                elif v == 0:
                    to0[u] += 1
        groups = defaultdict(list)
        for v in other0:
            groups[(deg[v], loops[v], to0[v])].append(v)
        sigs = sorted(groups.keys())
        group_verts = [groups[s] for s in sigs]
        perm_lists = []
        pos = 1
        for gv in group_verts:
            perm_lists.append(list(itertools.permutations(range(pos, pos + len(gv)))))
            pos += len(gv)

        best0 = None
        aut0 = 0
        for choice in itertools.product(*perm_lists):
            mp = {0: 0}
            for gv, pl in zip(group_verts, choice):
                for v, lbl in zip(gv, pl):
                    mp[v] = lbl
            mapped = tuple(
                sorted((mp[u], mp[v]) if mp[u] <= mp[v] else (mp[v], mp[u]) for u, v in c0_edges)
            )
            if best0 is None or mapped < best0:
                best0 = mapped
                aut0 = 1
            elif mapped == best0:
                aut0 += 1

    # Non-root components
    nz_keys = []
    nz_aut_prod = 1
    for cid in range(1, len(comps)):
        cv = comps[cid]
        ce = comp_edges[cid]
        rc = len(cv)
        deg = Counter()
        loops = Counter()
        for u, v in ce:
            if u == v:
                deg[u] += 2
                loops[u] += 1
            else:
                deg[u] += 1
                deg[v] += 1
        groups = defaultdict(list)
        for v in cv:
            groups[(deg[v], loops[v])].append(v)
        sigs = sorted(groups.keys())
        group_verts = [groups[s] for s in sigs]
        perm_lists = []
        pos = 0
        for gv in group_verts:
            perm_lists.append(list(itertools.permutations(range(pos, pos + len(gv)))))
            pos += len(gv)

        best_c = None
        aut_c = 0
        for choice in itertools.product(*perm_lists):
            mp = {}
            for gv, pl in zip(group_verts, choice):
                for v, lbl in zip(gv, pl):
                    mp[v] = lbl
            mapped = tuple(
                sorted((mp[u], mp[v]) if mp[u] <= mp[v] else (mp[v], mp[u]) for u, v in ce)
            )
            if best_c is None or mapped < best_c:
                best_c = mapped
                aut_c = 1
            elif mapped == best_c:
                aut_c += 1
        nz_keys.append((rc, best_c))
        nz_aut_prod *= aut_c

    nz_keys.sort()
    nz_mults = Counter(nz_keys)
    aut_size = aut0 * nz_aut_prod
    for cnt in nz_mults.values():
        aut_size *= math.factorial(cnt)

    edges_rep = list(best0)
    offset = 1 + r0
    for rc, best_c in nz_keys:
        for u, v in best_c:
            edges_rep.append((u + offset, v + offset))
        offset += rc
    assert offset == k
    edges_rep = tuple(sorted(edges_rep))
    canon_key = (r0, best0, tuple(nz_keys))
    return canon_key, edges_rep, aut_size


def enumerate_all_partition_orbits():
    cur = {(0, (), ()): (1, (), 1)}
    for _step in range(M):
        nxt = {}
        for k, edges_rep, _aut in cur.values():
            # Case 1: both endpoints in {0..k-1}
            for u in range(k):
                for v in range(u, k):
                    ne = edges_rep + ((u, v),)
                    ck, er, aut = canonicalize_rooted_multigraph(k, ne)
                    if ck not in nxt:
                        nxt[ck] = (k, er, aut)
            # Case 2: one endpoint in {0..k-1}, one new vertex k
            for u in range(k):
                ne = edges_rep + ((u, k),)
                ck, er, aut = canonicalize_rooted_multigraph(k + 1, ne)
                if ck not in nxt:
                    nxt[ck] = (k + 1, er, aut)
            # Case 3: loop on new vertex k
            ne = edges_rep + ((k, k),)
            ck, er, aut = canonicalize_rooted_multigraph(k + 1, ne)
            if ck not in nxt:
                nxt[ck] = (k + 1, er, aut)
            # Case 4: edge between two new vertices k, k+1
            ne = edges_rep + ((k, k + 1),)
            ck, er, aut = canonicalize_rooted_multigraph(k + 2, ne)
            if ck not in nxt:
                nxt[ck] = (k + 2, er, aut)
        cur = nxt

    # Independently compute Stirling numbers of the second kind S(11, k)
    stirling = [[0] * (N_SITES + 1) for _ in range(N_SITES + 1)]
    stirling[0][0] = 1
    for n in range(1, N_SITES + 1):
        for k in range(1, n + 1):
            stirling[n][k] = k * stirling[n - 1][k] + stirling[n - 1][k - 1]

    orbits = []
    partitions_by_k = [0] * (N_SITES + 1)
    total_partitions = 0
    total_sign_checks = 0
    k6_orbits = 0
    k6_multisets = 0
    fact_m = math.factorial(M)
    for k, edges_rep, aut_size in cur.values():
        ec = Counter(edges_rep)
        denom_mult = 1
        for cnt in ec.values():
            denom_mult *= math.factorial(cnt)
        num_non_loops = sum(1 for u, v in edges_rep if u != v)
        num = fact_m * (1 << num_non_loops)
        den = denom_mult * aut_size
        assert num % den == 0, f"Orbit size non-integer: {num}/{den}"
        orbit_sz = num // den
        orbits.append((k, edges_rep, aut_size, orbit_sz))
        partitions_by_k[k] += orbit_sz
        total_partitions += orbit_sz
        total_sign_checks += orbit_sz * 2 * ((1 << k) - 1)
        if k == 6:
            k6_orbits += 1
            assert 120 % aut_size == 0
            k6_multisets += 120 // aut_size

    stirling_ok = all(partitions_by_k[k] == stirling[N_SITES][k] for k in range(1, N_SITES + 1))

    stats = {
        "num_orbits": len(orbits),
        "stirling_per_k_ok": stirling_ok,
        "total_partitions": total_partitions,
        "total_sign_checks": total_sign_checks,
        "k6_orbits": k6_orbits,
        "k6_multisets": k6_multisets,
    }
    return orbits, stats


# ---------------------------------------------------------------------------
# 4. Exact upper-certificate feasibility verifier (pure stdlib):
#    - eq. (3) empty-base signs on ALL 678,570 partitions (exact integer SOS DP)
#    - eq. (5) even differences at r=2 and r=4 on discrete partition (exact int)
#    - eq. (2) HC(pi) membership on ALL |pi| <= 6 partitions via self-contained
#      Phase-I Simplex + exact integer Gauss-Jordan + exact all-shore verification
#      (with exact Fraction Bland's-rule simplex fallback if ever degenerate).
# ---------------------------------------------------------------------------
def build_hc_matrix(k):
    gens = [T for T in range(1, 1 << k) if T.bit_count() >= 2]
    shores = [S for S in range(1, (1 << k) - 1) if (S & 1) == 1]
    A = []
    for S in shores:
        row = []
        for T in gens:
            c = (S & T).bit_count()
            row.append(1 if (0 < c < T.bit_count()) else 0)
        A.append(row)
    return gens, shores, A


HC_CACHE = {k: build_hc_matrix(k) for k in range(2, 7)}


def eval_quotient_profiles(k, edges_rep, table_21x):
    """Return exact integer lists (21*x^pi, 21*y^pi) of length 2^k."""
    full = (1 << k) - 1
    vx = [0] * (1 << k)
    vy = [0] * (1 << k)
    for mask in range(1, 1 << k, 2):  # shores containing block 0
        s = 0
        t = 0
        for u, v in edges_rep:
            c = ((mask >> u) & 1) + ((mask >> v) & 1)
            if c == 1:
                s += 1
            elif c == 2:
                t += 1
        xv = table_21x[(s, t)]
        yv = xv - 21 * q_formula(s, t)
        vx[mask] = xv
        vx[full ^ mask] = xv
        vy[mask] = yv
        vy[full ^ mask] = yv
    return vx, vy


def check_signs_sos(vals_int, k):
    """Check (-1)^|X| M_X(f^pi) <= 0 for all nonempty X subset {0..k-1}."""
    arr = [(-v if (m.bit_count() & 1) else v) for m, v in enumerate(vals_int)]
    size = 1 << k
    for i in range(k):
        step = 1 << i
        step2 = step << 1
        for start in range(0, size, step2):
            for j in range(start, start + step):
                arr[j + step] += arr[j]
    max_val = max(arr[1:])
    return max_val <= 0, max_val


def solve_exact_linear_nonneg(A_int, col_indices, b_int):
    """
    Exact integer Gauss-Jordan solve of A[:, col_indices] * y = b.
    Returns list of Fraction >= 0 if full-column-rank consistent nonnegative solution exists,
    else None.
    """
    M_rows = len(b_int)
    p = len(col_indices)
    if p == 0:
        return [] if all(v == 0 for v in b_int) else None
    if p > M_rows:
        return None

    mat = [
        [A_int[r][c] for c in col_indices] + [b_int[r]]
        for r in range(M_rows)
    ]
    for col in range(p):
        piv = -1
        for r in range(col, M_rows):
            if mat[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return None
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
        if mat[col][col] < 0:
            mat[col] = [-v for v in mat[col]]
        pv = mat[col][col]
        row_p = mat[col]
        for i in range(M_rows):
            if i != col and mat[i][col] != 0:
                fv = mat[i][col]
                g = math.gcd(pv, fv)
                m1 = pv // g
                m2 = fv // g
                row_i = mat[i]
                new_row = [row_i[j] * m1 - row_p[j] * m2 for j in range(p + 1)]
                rg = math.gcd(*new_row)
                if rg > 1:
                    new_row = [v // rg for v in new_row]
                mat[i] = new_row

    for r in range(p, M_rows):
        if mat[r][p] != 0:
            return None

    sol = []
    for r in range(p):
        if mat[r][p] < 0:
            return None
        sol.append(Fraction(mat[r][p], mat[r][r]))
    return sol


def select_independent_basis_modp(A_int, order):
    """Select M_rows linearly independent columns from `order` via exact mod-p elimination."""
    MOD = 1_000_000_007
    M_rows = len(A_int)
    basis_cols = []
    pivots = {}
    for j in order:
        v = [A_int[r][j] % MOD for r in range(M_rows)]
        for r_piv, pvec in pivots.items():
            f = v[r_piv]
            if f:
                v = [(v[i] - f * pvec[i]) % MOD for i in range(M_rows)]
        lead = -1
        for i in range(M_rows):
            if v[i] != 0:
                lead = i
                break
        if lead != -1:
            inv = pow(v[lead], MOD - 2, MOD)
            pivots[lead] = [(x * inv) % MOD for x in v]
            basis_cols.append(j)
            if len(basis_cols) == M_rows:
                break
    return basis_cols


def phase1_simplex_float(A_int, b_int):
    """
    Self-contained float64 Phase-I Simplex for A x = b, x >= 0 (b >= 0).
    Uses Dantzig's rule with automatic Bland's rule anti-cycling fallback.
    Returns (obj_val, x_approx, basis_orig).
    """
    M_rows = len(b_int)
    N_cols = len(A_int[0])
    RHS = N_cols + M_rows
    total_cols = RHS + 1

    tab = [[0.0] * total_cols for _ in range(M_rows + 1)]
    col_sums = [0.0] * N_cols
    rhs_sum = 0.0
    for i in range(M_rows):
        row_a = A_int[i]
        row_t = tab[i]
        for j in range(N_cols):
            v = float(row_a[j])
            row_t[j] = v
            col_sums[j] += v
        row_t[N_cols + i] = 1.0
        bi = float(b_int[i])
        row_t[RHS] = bi
        rhs_sum += bi

    obj_row = tab[M_rows]
    for j in range(N_cols):
        obj_row[j] = -col_sums[j]
    obj_row[RHS] = -rhs_sum

    basis = [N_cols + i for i in range(M_rows)]

    EPS_RC = 1e-9
    EPS_PIV = 1e-9
    best_obj = rhs_sum
    stall = 0

    for _it in range(4000):
        use_bland = stall >= 30
        piv_c = -1
        if use_bland:
            for j in range(RHS):
                if obj_row[j] < -EPS_RC:
                    piv_c = j
                    break
        else:
            min_rc = -EPS_RC
            for j in range(RHS):
                v = obj_row[j]
                if v < min_rc:
                    min_rc = v
                    piv_c = j
        if piv_c == -1:
            break

        piv_r = -1
        best_ratio = 1e300
        best_tie = None
        for i in range(M_rows):
            a_ic = tab[i][piv_c]
            if a_ic > EPS_PIV:
                r_val = tab[i][RHS]
                if r_val < 0.0:
                    r_val = 0.0
                ratio = r_val / a_ic
                if piv_r == -1 or ratio < best_ratio - 1e-11:
                    piv_r = i
                    best_ratio = ratio
                    best_tie = basis[i] if use_bland else a_ic
                elif abs(ratio - best_ratio) <= 1e-11:
                    if use_bland:
                        if basis[i] < best_tie:
                            piv_r = i
                            best_ratio = ratio
                            best_tie = basis[i]
                    else:
                        if a_ic > best_tie:
                            piv_r = i
                            best_ratio = ratio
                            best_tie = a_ic
        if piv_r == -1:
            break

        piv_row = tab[piv_r]
        inv_p = 1.0 / piv_row[piv_c]
        for j in range(total_cols):
            piv_row[j] *= inv_p
        piv_row[piv_c] = 1.0
        nz = [j for j in range(total_cols) if piv_row[j] != 0.0]

        for i in range(M_rows + 1):
            if i == piv_r:
                continue
            row = tab[i]
            f = row[piv_c]
            if f != 0.0:
                for j in nz:
                    row[j] -= f * piv_row[j]
                row[piv_c] = 0.0
                if i < M_rows and -1e-11 < row[RHS] < 0.0:
                    row[RHS] = 0.0

        basis[piv_r] = piv_c
        cur_obj = -obj_row[RHS]
        if cur_obj < best_obj - 1e-9:
            best_obj = cur_obj
            stall = 0
        else:
            stall += 1
        if cur_obj <= 1e-10 and all(b < N_cols for b in basis):
            break

    cur_obj = -obj_row[RHS]

    # If feasible, pivot out any degenerate artificial variables still in the basis
    if cur_obj <= 1e-5:
        basis_set = set(basis)
        for i in range(M_rows):
            if basis[i] >= N_cols and abs(tab[i][RHS]) <= 1e-5:
                best_j = -1
                best_abs = 1e-8
                row_i = tab[i]
                for j in range(N_cols):
                    if j not in basis_set:
                        av = abs(row_i[j])
                        if av > best_abs:
                            best_abs = av
                            best_j = j
                if best_j != -1:
                    inv_p = 1.0 / row_i[best_j]
                    for j in range(total_cols):
                        row_i[j] *= inv_p
                    row_i[best_j] = 1.0
                    nz = [j for j in range(total_cols) if row_i[j] != 0.0]
                    for r in range(M_rows + 1):
                        if r == i:
                            continue
                        row = tab[r]
                        f = row[best_j]
                        if f != 0.0:
                            for j in nz:
                                row[j] -= f * row_i[j]
                            row[best_j] = 0.0
                    basis_set.remove(basis[i])
                    basis[i] = best_j
                    basis_set.add(best_j)

    x_approx = [0.0] * N_cols
    for i in range(M_rows):
        b_col = basis[i]
        if b_col < N_cols:
            v = tab[i][RHS]
            x_approx[b_col] = v if v > 0.0 else 0.0
    basis_orig = [b for b in basis if b < N_cols]
    return cur_obj, x_approx, basis_orig


def phase1_simplex_exact(A_int, b_int):
    """Exact Fraction Phase-I Simplex with Bland's rule (fallback for degenerate cases)."""
    M_rows = len(b_int)
    N_cols = len(A_int[0])
    RHS = N_cols + M_rows
    total_cols = RHS + 1
    ZERO = Fraction(0)
    ONE = Fraction(1)

    tab = [[ZERO] * total_cols for _ in range(M_rows + 1)]
    col_sums = [0] * N_cols
    rhs_sum = 0
    for i in range(M_rows):
        for j in range(N_cols):
            v = A_int[i][j]
            if v:
                tab[i][j] = Fraction(v)
                col_sums[j] += v
        tab[i][N_cols + i] = ONE
        tab[i][RHS] = Fraction(b_int[i])
        rhs_sum += b_int[i]

    for j in range(N_cols):
        if col_sums[j]:
            tab[M_rows][j] = Fraction(-col_sums[j])
    tab[M_rows][RHS] = Fraction(-rhs_sum)

    basis = [N_cols + i for i in range(M_rows)]

    while True:
        obj_row = tab[M_rows]
        piv_c = -1
        for j in range(RHS):
            if obj_row[j] < ZERO:
                piv_c = j
                break
        if piv_c == -1:
            break

        piv_r = -1
        best_ratio = None
        best_bid = None
        for i in range(M_rows):
            a_ic = tab[i][piv_c]
            if a_ic > ZERO:
                ratio = tab[i][RHS] / a_ic
                if piv_r == -1 or ratio < best_ratio or (ratio == best_ratio and basis[i] < best_bid):
                    piv_r = i
                    best_ratio = ratio
                    best_bid = basis[i]
        if piv_r == -1:
            return None

        piv_row = tab[piv_r]
        pv = piv_row[piv_c]
        for j in range(total_cols):
            if piv_row[j] != ZERO:
                piv_row[j] /= pv
        nz = [j for j in range(total_cols) if piv_row[j] != ZERO]
        for i in range(M_rows + 1):
            if i == piv_r:
                continue
            row = tab[i]
            f = row[piv_c]
            if f != ZERO:
                for j in nz:
                    row[j] -= f * piv_row[j]
                row[piv_c] = ZERO
        basis[piv_r] = piv_c

    if tab[M_rows][RHS] != ZERO:
        return None
    sol = {}
    for i in range(M_rows):
        b_col = basis[i]
        val = tab[i][RHS]
        if b_col < N_cols and val > ZERO:
            sol[b_col] = val
    return sol


def _check_all_shores(active_gens_weights, vals_int, k):
    if not active_gens_weights:
        return all(v == 0 for v in vals_int)
    if any(w < 0 for _, w in active_gens_weights):
        return False
    L = math.lcm(*(w.denominator for _, w in active_gens_weights))
    int_active = [
        (T, T.bit_count(), w.numerator * (L // w.denominator))
        for T, w in active_gens_weights
    ]
    for S in range(1 << k):
        total = 0
        for T, t_sz, wi in int_active:
            c = (S & T).bit_count()
            if 0 < c < t_sz:
                total += wi
        if total != vals_int[S] * L:
            return False
    return True


def verify_hc_exact(vals_int, k):
    """
    Find and independently verify an EXACT RATIONAL nonnegative realization
    in HC({0..k-1}) for vals_int (length 2^k).
    Returns True iff an exact nonnegative realization is found and verified on all 2^k shores.
    """
    if k == 1:
        return vals_int[0] == 0 and vals_int[1] == 0

    full = (1 << k) - 1
    if vals_int[0] != 0:
        return False
    for S in range(1 << k):
        if vals_int[S] != vals_int[full ^ S]:
            return False

    gens, shores, A_int = HC_CACHE[k]
    M_rows = len(shores)
    N_cols = len(gens)
    b_int = [vals_int[S] for S in shores]
    if any(v < 0 for v in b_int):
        return False
    if all(v == 0 for v in b_int):
        return all(v == 0 for v in vals_int)
    if k == 2:
        return _check_all_shores([(gens[0], Fraction(b_int[0]))], vals_int, 2)

    cur_obj, x_approx, basis_orig = phase1_simplex_float(A_int, b_int)

    # Clearly infeasible in Phase I -> reject immediately
    if cur_obj > 1e-4:
        return False

    # Attempt 1: exact Gauss-Jordan solve on strictly positive support
    for tol in (1e-9, 1e-7, 1e-11, 1e-5, 1e-13):
        s_pos = [j for j in range(N_cols) if x_approx[j] > tol]
        if 0 < len(s_pos) <= M_rows:
            sol = solve_exact_linear_nonneg(A_int, s_pos, b_int)
            if sol is not None:
                active = [(gens[s_pos[idx]], sol[idx]) for idx in range(len(s_pos)) if sol[idx] != 0]
                if _check_all_shores(active, vals_int, k):
                    return True

    # Attempt 2: exact Gauss-Jordan solve on simplex original basis
    if len(basis_orig) == M_rows:
        sol = solve_exact_linear_nonneg(A_int, basis_orig, b_int)
        if sol is not None:
            active = [(gens[basis_orig[idx]], sol[idx]) for idx in range(M_rows) if sol[idx] != 0]
            if _check_all_shores(active, vals_int, k):
                return True

    # Attempt 3: greedy independent basis ordered by descending x_approx
    order = sorted(range(N_cols), key=lambda j: -x_approx[j])
    basis_cols = select_independent_basis_modp(A_int, order)
    if len(basis_cols) == M_rows:
        sol = solve_exact_linear_nonneg(A_int, basis_cols, b_int)
        if sol is not None:
            active = [(gens[basis_cols[idx]], sol[idx]) for idx in range(M_rows) if sol[idx] != 0]
            if _check_all_shores(active, vals_int, k):
                return True

    # Attempt 4: exact Fraction Phase-I Simplex fallback (guaranteed exact)
    exact_sol = phase1_simplex_exact(A_int, b_int)
    if exact_sol is not None:
        active = [(gens[j], w) for j, w in exact_sol.items()]
        if _check_all_shores(active, vals_int, k):
            return True

    return False


def diff_along_bit(arr, p):
    half = len(arr) >> 1
    low_mask = (1 << p) - 1
    bit_p = 1 << p
    out = [0] * half
    for m in range(half):
        m0 = ((m >> p) << (p + 1)) | (m & low_mask)
        out[m] = arr[m0 | bit_p] - arr[m0]
    return out


def check_even_diffs_discrete(table_21x):
    """
    Check Delta_X f(B) <= 0 on the discrete partition for all even |X| in {2, 4}.
    By exact telescoping of block increments into single-site increments, nonpositivity
    on the discrete partition implies nonpositivity on every partition pi (Section 2.1).
    """
    fx = [0] * (1 << N_SITES)
    fy = [0] * (1 << N_SITES)
    for mask in range(1 << N_SITES):
        s, t = shore_type(mask)
        xv = table_21x[(s, t)]
        fx[mask] = xv
        fy[mask] = xv - 21 * q_formula(s, t)

    def max_r2_r4(f_arr):
        max2 = -10**18
        max4 = -10**18
        cnt2 = 0
        cnt4 = 0
        for p1 in range(N_SITES):
            d1 = diff_along_bit(f_arr, p1)
            for p2 in range(p1):
                d2 = diff_along_bit(d1, p2)
                cnt2 += 1
                m2 = max(d2)
                if m2 > max2:
                    max2 = m2
                for p3 in range(p2):
                    d3 = diff_along_bit(d2, p3)
                    for p4 in range(p3):
                        d4 = diff_along_bit(d3, p4)
                        cnt4 += 1
                        m4 = max(d4)
                        if m4 > max4:
                            max4 = m4
        assert cnt2 == math.comb(N_SITES, 2)
        assert cnt4 == math.comb(N_SITES, 4)
        return max2, max4

    mx2, mx4 = max_r2_r4(fx)
    my2, my4 = max_r2_r4(fy)
    worst = {2: (mx2, my2), 4: (mx4, my4)}
    all_ok = (mx2 <= 0) and (my2 <= 0) and (mx4 <= 0) and (my4 <= 0)
    return all_ok, worst


def verify_upper_feasibility(table_21x, orbits, target_cost=Fraction(13, 1)):
    """
    Full exact feasibility check of (x, y = x - q_5) in R_{6,2}(J) and R_{4,4}(J)
    with singleton load <= target_cost.
    """
    if table_21x[(0, 5)] != 0:
        return False, {"reason": "not normalized"}

    # Singleton loads: site 0 has type (0,0), endpoints have type (1,4)
    x0 = Fraction(table_21x[(0, 0)], 21)
    y0 = x0 - q_formula(0, 0)
    xe = Fraction(table_21x[(1, 4)], 21)
    ye = xe - q_formula(1, 4)
    load = max(x0, y0, xe, ye)
    load_ok = load <= target_cost

    signs_ok = True
    max_sign_x = -10**18
    max_sign_y = -10**18
    sign_violations = 0

    hc_ok = True
    hc_checked_k6 = 0
    hc_checked_all_le6 = 0
    hc_failures = 0

    for k, edges_rep, _aut, orbit_sz in orbits:
        vx, vy = eval_quotient_profiles(k, edges_rep, table_21x)

        ok_x, mx = check_signs_sos(vx, k)
        ok_y, my = check_signs_sos(vy, k)
        if mx > max_sign_x:
            max_sign_x = mx
        if my > max_sign_y:
            max_sign_y = my
        if not ok_x or not ok_y:
            signs_ok = False
            sign_violations += orbit_sz

        if k <= 6:
            hc_checked_all_le6 += 1
            if k == 6:
                hc_checked_k6 += 1
            if not verify_hc_exact(vx, k) or not verify_hc_exact(vy, k):
                hc_ok = False
                hc_failures += 1

    even_ok, worst_even = check_even_diffs_discrete(table_21x)

    feasible = load_ok and signs_ok and hc_ok and even_ok
    return feasible, {
        "load": str(load),
        "x0": str(x0),
        "xe": str(xe),
        "load_ok": load_ok,
        "signs_ok": signs_ok,
        "max_sign_21x": max_sign_x,
        "max_sign_21y": max_sign_y,
        "sign_violations_partitions": sign_violations,
        "hc_ok": hc_ok,
        "hc_checked_k6": hc_checked_k6,
        "hc_checked_all_le6": hc_checked_all_le6,
        "hc_failures": hc_failures,
        "even_ok": even_ok,
        "worst_even_21": worst_even,
    }


# ---------------------------------------------------------------------------
# 5. Exact verification of lower-bound certificates A (K=4,r=4 & K=6,r=2)
#    and B' + Q (K=7,r=2), certifying EVERY inequality directly from
#    defining axioms (2), (3), and (5) of R_{K,r}(J).
# ---------------------------------------------------------------------------
def verify_quotient_cone_functional(k_blocks, shore_coeffs):
    """
    Verify directly from the definition of HC(pi) = cone{chi_E : E subset pi, |E| >= 2}
    that the linear functional L(g) = sum_{(S, w)} w * g(S) satisfies L(chi_E) >= 0
    for ALL 2^{k_blocks} - k_blocks - 1 extreme-ray generators chi_E of HC(pi).

    Since f^pi in HC(pi) for every partition pi with |pi| <= K is DEFINING AXIOM (2)
    of R_K(J) (and R_{K,r}(J) subseteq R_K(J)), passing this exhaustive check proves
    L(f^pi) >= 0 for EVERY f in R_{K,r}(J) whenever |pi| <= K, directly by linearity.
    """
    if k_blocks == 1:
        return True, 0, 0, 0
    min_val = 10**18
    checked = 0
    tight = 0
    for E in range(1, 1 << k_blocks):
        e_sz = E.bit_count()
        if e_sz < 2:
            continue
        checked += 1
        s = 0
        for shore_mask, w in shore_coeffs:
            c = (shore_mask & E).bit_count()
            if 0 < c < e_sz:
                s += w
        if s < min_val:
            min_val = s
        if s == 0:
            tight += 1
        if s < 0:
            return False, s, tight, checked
    assert checked == (1 << k_blocks) - k_blocks - 1
    return True, min_val, tight, checked


def check_D_word_valid(word, max_K, max_r):
    """
    Certify D_u(f) >= 0 for every f in R_{max_K, max_r}(J) directly from the three
    defining axioms of R_{K,r}(J) in Section 2:
      - Axiom (2) [eq2_quotient_cone]: |pi_u| <= max_K and L_u(chi_E) >= 0 on ALL
                  2^{|pi_u|} - |pi_u| - 1 extreme-ray generators chi_E of HC(pi_u).
      - Axiom (3) [eq3_empty_sign]:    no 'B', and D_u(f) == -(-1)^|X| M_X(f^{pi_u}).
      - Axiom (5) [eq5_even_diff]:     has 'B', 2 <= |X| <= max_r even, and
                  D_u(f) == -Delta_X f^{pi_u}({B}).

    Rejects unless at least one defining axiom of R_{max_K, max_r}(J) explicitly holds.
    """
    if len(word) != N_SITES:
        return False, "wrong length"
    for ch in word:
        if not (ch.isdigit() or ch in ("B", ".")):
            return False, f"invalid char {ch}"

    digits = sorted(set(ch for ch in word if ch.isdigit()))
    if not digits:
        return False, "no digits"
    has_B = "B" in word
    has_dot = "." in word

    # Build the explicit symbol partition pi_u of J = {0, ..., 10}
    block_labels = list(digits)
    b_idx = None
    if has_B:
        b_idx = len(block_labels)
        block_labels.append("B")
    if has_dot:
        block_labels.append(".")
    k_blocks = len(block_labels)

    # Verify pi_u is a genuine partition of J into k_blocks nonempty disjoint blocks
    covered = 0
    for lbl in block_labels:
        bm = 0
        for pos, ch in enumerate(word):
            if ch == lbl:
                bm |= 1 << pos
        if bm == 0:
            return False, f"empty block {lbl}"
        if (covered & bm) != 0:
            return False, f"overlapping block {lbl}"
        covered |= bm
    if covered != ALL_MASK:
        return False, "partition does not cover all sites"

    # Express D_u(f) = L_u(f^{pi_u}) explicitly as a linear functional on quotient pi_u
    d_cnt = len(digits)
    b_mask = (1 << b_idx) if b_idx is not None else 0
    shore_coeffs = []
    for s_mask in range(1 << d_cnt):
        sign = -1 if (s_mask.bit_count() % 2 == 0) else 1
        shore_coeffs.append((s_mask | b_mask, sign))

    reasons = []

    # Check Axiom (3): empty-base alternating sign (-1)^|X| M_X(f^{pi_u}) <= 0
    if not has_B:
        eq3_match = True
        for s_mask, coeff in shore_coeffs:
            s_sz = s_mask.bit_count()
            expected = -1 if (s_sz % 2 == 0) else 1
            if coeff != expected:
                eq3_match = False
                break
        if eq3_match:
            reasons.append(f"eq3_empty_sign(order={d_cnt},blocks={k_blocks})")

    # Check Axiom (5): even difference at base B, Delta_X f^{pi_u}({B}) <= 0, 2 <= |X| <= max_r
    if has_B and (d_cnt >= 2) and (d_cnt % 2 == 0) and (d_cnt <= max_r):
        x_mask = (1 << d_cnt) - 1
        assert (x_mask & b_mask) == 0
        eq5_match = True
        for q_shore, coeff in shore_coeffs:
            s_sz = (q_shore & x_mask).bit_count()
            expected = -1 if ((d_cnt - s_sz) % 2 == 0) else 1
            if coeff != expected:
                eq5_match = False
                break
        if eq5_match:
            reasons.append(f"eq5_even_diff(order={d_cnt}<=r={max_r},blocks={k_blocks})")

    # Check Axiom (2): quotient cone HC(pi_u) when |pi_u| <= max_K
    if k_blocks <= max_K:
        ok_cone, min_val, _tight, checked = verify_quotient_cone_functional(k_blocks, shore_coeffs)
        if ok_cone:
            reasons.append(f"eq2_quotient_cone(blocks={k_blocks}<=K={max_K},gens={checked},min={min_val})")
        elif not reasons:
            return False, f"fails HC(pi_u) cone check on {k_blocks} blocks (min={min_val} < 0)"

    if not reasons:
        return False, (
            f"not certified by any axiom of R_{{{max_K},{max_r}}}: "
            f"has_B={has_B}, order={d_cnt}, blocks={k_blocks}"
        )

    return True, "; ".join(reasons)


def accumulate_D_word(prof, word, weight, coeffs, const_box):
    digits = sorted(set(ch for ch in word if ch.isdigit()))
    d_cnt = len(digits)
    digit_masks = []
    for d in digits:
        m = 0
        for pos, ch in enumerate(word):
            if ch == d:
                m |= 1 << pos
        digit_masks.append(m)
    b_mask = 0
    for pos, ch in enumerate(word):
        if ch == "B":
            b_mask |= 1 << pos

    for s_mask in range(1 << d_cnt):
        sites_mask = b_mask
        for i in range(d_cnt):
            if (s_mask >> i) & 1:
                sites_mask |= digit_masks[i]
        sign = -1 if (s_mask.bit_count() % 2 == 0) else 1
        st = shore_type(sites_mask)
        if st != (0, 5):
            w_signed = weight * sign
            coeffs[st] += w_signed
            if prof == "y":
                const_box[0] -= w_signed * q_formula(*st)


def verify_lower_A(cert_A, target_lb=Fraction(13, 1)):
    coeffs = {k: Fraction(0) for k in FREE_COORDS}
    const_box = [Fraction(0)]
    cert_log = []
    for prof, word, weight in cert_A:
        if prof not in ("x", "y") or weight <= 0:
            return False, {"reason": "bad prof or nonpositive weight"}
        ok44, msg44 = check_D_word_valid(word, max_K=4, max_r=4)
        ok62, msg62 = check_D_word_valid(word, max_K=6, max_r=2)
        if not (ok44 and ok62):
            return False, {"reason": f"invalid word {word}: R44={msg44} | R62={msg62}"}
        cert_log.append((prof, word, msg44, msg62))
        accumulate_D_word(prof, word, weight, coeffs, const_box)

    c00 = coeffs[(0, 0)]
    other_zero = all(coeffs[k] == 0 for k in FREE_COORDS if k != (0, 0))
    if c00 <= 0 or not other_zero:
        return False, {"c00": str(c00), "other_zero": other_zero, "const": str(const_box[0])}

    implied_lb = -const_box[0] / c00
    ok = (c00 == Fraction(1)) and other_zero and (const_box[0] == -target_lb) and (implied_lb == target_lb)
    return ok, {
        "c00": str(c00),
        "other_zero": other_zero,
        "const": str(const_box[0]),
        "implied_lb": str(implied_lb),
        "word_axioms": cert_log,
    }


def accumulate_Q_word(prof, word, w, coeffs, const_box):
    block_masks = [0] * 7
    for pos, ch in enumerate(word):
        lbl = int(ch)
        assert 0 <= lbl <= 6
        block_masks[lbl] |= 1 << pos

    for j in range(1, 64):
        wj = w[j]
        if wj == 0:
            continue
        sites_mask = 0
        for lbl in range(6):  # label 6 omitted
            if (j >> lbl) & 1:
                sites_mask |= block_masks[lbl]
        st = shore_type(sites_mask)
        if st != (0, 5):
            w_frac = Fraction(wj)
            coeffs[st] += w_frac
            if prof == "y":
                const_box[0] -= w_frac * q_formula(*st)


def verify_lower_K7(cert_Bprime, u_y, w_y, u_x, w_x, target_lb=Fraction(16, 1)):
    if len(u_y) != N_SITES or len(u_x) != N_SITES:
        return False, {"reason": "bad u_y or u_x length"}
    if set(u_y) != set("0123456") or set(u_x) != set("0123456"):
        return False, {"reason": "u_y or u_x does not form a 7-block partition"}
    if len(w_y) != 64 or w_y[0] != 0 or len(w_x) != 64 or w_x[0] != 0:
        return False, {"reason": "bad w_y or w_x format"}

    wy_coeffs = [(j, w_y[j]) for j in range(1, 64) if w_y[j] != 0]
    wx_coeffs = [(j, w_x[j]) for j in range(1, 64) if w_x[j] != 0]
    wy_ok, wy_min, wy_tight, wy_checked = verify_quotient_cone_functional(7, wy_coeffs)
    wx_ok, wx_min, wx_tight, wx_checked = verify_quotient_cone_functional(7, wx_coeffs)
    if not (wy_ok and wx_ok):
        return False, {
            "wy_ok": wy_ok,
            "wy_min": wy_min,
            "wx_ok": wx_ok,
            "wx_min": wx_min,
        }

    coeffs = {k: Fraction(0) for k in FREE_COORDS}
    const_box = [Fraction(0)]
    cert_log = []
    for prof, word, weight in cert_Bprime:
        if prof not in ("x", "y") or weight <= 0:
            return False, {"reason": "bad B' entry"}
        ok72, msg72 = check_D_word_valid(word, max_K=7, max_r=2)
        if not ok72:
            return False, {"reason": f"invalid B' word {word}: {msg72}"}
        cert_log.append((prof, word, msg72))
        accumulate_D_word(prof, word, weight, coeffs, const_box)

    accumulate_Q_word("y", u_y, w_y, coeffs, const_box)
    accumulate_Q_word("x", u_x, w_x, coeffs, const_box)

    c00 = coeffs[(0, 0)]
    other_zero = all(coeffs[k] == 0 for k in FREE_COORDS if k != (0, 0))
    if c00 <= 0 or not other_zero:
        return False, {
            "c00": str(c00),
            "other_zero": other_zero,
            "const": str(const_box[0]),
            "wy_min": wy_min,
            "wx_min": wx_min,
        }

    implied_lb = -const_box[0] / c00
    ok = (
        (c00 == Fraction(48))
        and other_zero
        and (const_box[0] == Fraction(-768))
        and (implied_lb == target_lb)
    )
    return ok, {
        "c00": str(c00),
        "other_zero": other_zero,
        "const": str(const_box[0]),
        "implied_lb": str(implied_lb),
        "wy_min": wy_min,
        "wy_tight": wy_tight,
        "wy_gens": wy_checked,
        "wx_min": wx_min,
        "wx_tight": wx_tight,
        "wx_gens": wx_checked,
        "word_axioms": cert_log,
    }


# ---------------------------------------------------------------------------
# 6. Main execution and negative controls
# ---------------------------------------------------------------------------
def main():
    t0 = time.time()

    # Step 0: Verify G-orbit structure of bipartitions of the 11 sites
    orbit_struct_ok = verify_g_orbit_structure()
    print(f"[0] G-orbit bipartition structure (21 types, |(0,0)|=1): ok={orbit_struct_ok}")

    # Step 1: Code C_5 -> q_5 and exact beta_rep(q_5) = 16
    exact_rep_ok, _q5, rep_info = verify_code_and_exact_rep()
    print(f"[1] Code C_5 & beta_rep(q_5)=16: ok={exact_rep_ok} info={rep_info}")

    # Step 2: Enumerate all G-orbits of partitions of 11 sites
    orbits, orbit_stats = enumerate_all_partition_orbits()
    counts_ok = (
        orbit_stats["stirling_per_k_ok"]
        and orbit_stats["total_partitions"] == 678570
        and orbit_stats["total_sign_checks"] == 66298808
        and orbit_stats["k6_orbits"] == 241
        and orbit_stats["k6_multisets"] == 12594
    )
    print(f"[2] Partition orbit enumeration: ok={counts_ok} stats={orbit_stats}")

    # Step 3: Upper certificate (beta_{6,2}(q_5) <= 13 and beta_{4,4}(q_5) <= 13)
    upper_ok, upper_info = verify_upper_feasibility(PAPER_TABLE_21X, orbits, target_cost=Fraction(13, 1))
    print(f"[3] Upper certificate (K=6,r=2 & K=4,r=4 <= 13): ok={upper_ok} info={upper_info}")

    # Step 4: Lower certificate A (beta_{4,4}(q_5) >= 13 and beta_{6,2}(q_5) >= 13)
    lower_A_ok, lower_A_info = verify_lower_A(PAPER_CERT_A, target_lb=Fraction(13, 1))
    print(
        f"[4] Lower certificate A (>= 13): ok={lower_A_ok} "
        f"c00={lower_A_info.get('c00')} const={lower_A_info.get('const')} "
        f"implied_lb={lower_A_info.get('implied_lb')}"
    )
    for prof, word, m44, m62 in lower_A_info.get("word_axioms", []):
        print(f"    A[{prof}] {word}: R44=[{m44}] | R62=[{m62}]")

    # Step 5: Lower certificate K=7 (beta_{7,2}(q_5) >= 16)
    w_y = decode_w_vector(PAPER_WY_SPEC)
    w_x = decode_w_vector(PAPER_WX_SPEC)
    lower_K7_ok, lower_K7_info = verify_lower_K7(
        PAPER_CERT_BPRIME, PAPER_UY, w_y, PAPER_UX, w_x, target_lb=Fraction(16, 1)
    )
    print(
        f"[5] Lower certificate K=7 (>= 16): ok={lower_K7_ok} "
        f"c00={lower_K7_info.get('c00')} const={lower_K7_info.get('const')} "
        f"implied_lb={lower_K7_info.get('implied_lb')} "
        f"wy_gens={lower_K7_info.get('wy_gens')} wx_gens={lower_K7_info.get('wx_gens')}"
    )
    for prof, word, m72 in lower_K7_info.get("word_axioms", []):
        print(f"    B'[{prof}] {word}: R72=[{m72}]")

    # Step 6: Negative controls (must ALL be rejected by the exact same checkers)
    # NC1: Shift 21*x(0,0) from 273 down to 272 (attempting cost 272/21 < 13)
    bad_table = dict(PAPER_TABLE_21X)
    bad_table[(0, 0)] = 272
    ctrl1_accepted, ctrl1_info = verify_upper_feasibility(bad_table, orbits, target_cost=Fraction(13, 1))
    print(f"[NC1] Corrupted upper table (273->272): accepted={ctrl1_accepted} info={ctrl1_info}")

    # NC2: Corrupted lower certificate A (shift weight 7/2 -> 3)
    bad_A = list(PAPER_CERT_A)
    bad_A[0] = (bad_A[0][0], bad_A[0][1], Fraction(3, 1))
    ctrl2_accepted, ctrl2_info = verify_lower_A(bad_A, target_lb=Fraction(13, 1))
    print(f"[NC2] Corrupted lower A (7/2->3): accepted={ctrl2_accepted} info={ctrl2_info}")

    # NC3: Corrupted 7-block vector w^x (flip w^x[9] from +240 to -240 -> breaks HC(pi) validity)
    bad_wx = list(w_x)
    bad_wx[9] = -bad_wx[9]
    ctrl3_accepted, ctrl3_info = verify_lower_K7(
        PAPER_CERT_BPRIME, PAPER_UY, w_y, PAPER_UX, bad_wx, target_lb=Fraction(16, 1)
    )
    print(f"[NC3] Corrupted w^x[9] (+240->-240): accepted={ctrl3_accepted} info={ctrl3_info}")

    # NC4a: Fourth-order 6-block B-word tested against R_{5,2} (neither r>=4 nor K>=6) -> must reject
    ctrl4a_accepted, ctrl4a_msg = check_D_word_valid("0.....BB123", max_K=5, max_r=2)
    print(f"[NC4a] 4th-order 6-block B-word in R_{{5,2}}: accepted={ctrl4a_accepted} msg={ctrl4a_msg}")

    # NC4b: Invalid odd-order 5-block B-word tested against R_{6,2} -> must fail HC(pi_u) cone check
    ctrl4b_accepted, ctrl4b_msg = check_D_word_valid("0.....BB12", max_K=6, max_r=2)
    print(f"[NC4b] Odd-order 5-block B-word in R_{{6,2}}: accepted={ctrl4b_accepted} msg={ctrl4b_msg}")

    all_controls_rejected = (
        (not ctrl1_accepted)
        and (not ctrl2_accepted)
        and (not ctrl3_accepted)
        and (not ctrl4a_accepted)
        and (not ctrl4b_accepted)
    )
    all_claim_holds = (
        orbit_struct_ok
        and exact_rep_ok
        and counts_ok
        and upper_ok
        and lower_A_ok
        and lower_K7_ok
    )

    elapsed = time.time() - t0
    print(f"[Done] elapsed={elapsed:.2f}s")

    out = {
        "result": "HOLDS" if all_claim_holds else "FAILS",
        "checked": (
            "m=5 (11 sites): G-orbit bipartition structure (21 types, |(0,0)|=1); q_5 from F_2 code C_5 "
            "on all 2048 subsets; exact beta_rep(q_5)=16 (primal eq.(7) + dual F expanded from M_X definition "
            "and verified on all 2036 generators); all 678570 partitions via exact G-orbits verified per k=1..11 "
            "against Stirling S(11,k) (66298808 empty-base sign checks in exact integer SOS DP); exact rational "
            "HC(pi) realizations for all 241 K=6 and all coarser K<=5 orbits (both x and y) verified on all 2^k "
            "shores; discrete r=2,4 even differences in exact integer arithmetic; lower certificate A (>=13 for "
            "R_{4,4} via axioms (3),(5) and for R_{6,2} via axioms (3),(2) with all 57 HC(pi_u) generators checked "
            "for each 6-block 4th-order word); lower certificate B'+Q (>=16 for R_{7,2} via axioms (3),(2) with "
            "57 HC generators for 6-block words and 120 HC generators each for w^y,w^x)."
        ),
        "not_checked": "General analytic theorems for arbitrary m (Theorems 2, 3 for m!=5, Theorem 7, Corollaries 10-11).",
        "control": "REJECTED" if all_controls_rejected else "ACCEPTED",
        "numbers": (
            f"partitions={orbit_stats['total_partitions']}, "
            f"sign_checks={orbit_stats['total_sign_checks']}, "
            f"k6_multisets={orbit_stats['k6_multisets']}, "
            f"k6_reps={orbit_stats['k6_orbits']}, "
            f"upper_load={upper_info['load']}, "
            f"lower_A={lower_A_info.get('implied_lb')}, "
            f"lower_K7={lower_K7_info.get('implied_lb')}, "
            f"beta_rep={rep_info['primal_cost']}, "
            f"nc1_sign_violations={ctrl1_info['sign_violations_partitions']}, "
            f"nc1_hc_failures={ctrl1_info['hc_failures']}, "
            f"nc3_wx_min={ctrl3_info.get('wx_min')}, "
            f"elapsed_s={elapsed:.2f}"
        ),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
