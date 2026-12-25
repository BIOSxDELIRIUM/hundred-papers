#!/usr/bin/env python3
"""Independent exact replication of the finite computational claims in:
'Proof of Conjecture 4.11 on Reduced Universal Grobner Bases of Critical Ideals of Trees'.

Zero external dependencies beyond the Python 3.11 standard library.
"""

from fractions import Fraction
import heapq
import itertools
import json
import math
from operator import add, sub
import time


# Expected census counts from Table 1, Section 1, Section 5, and numbers.gen.tex
EXPECTED_TREES = {1: 1, 2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47}
EXPECTED_MINMAX = {
    1: 2, 2: 4, 3: 8, 4: 32, 5: 96, 6: 384, 7: 1408, 8: 5888, 9: 24064
}
EXPECTED_ORDERS = {1: 1, 2: 2, 3: 3, 4: 8, 5: 15, 6: 36, 7: 77, 8: 184, 9: 423}
EXPECTED_OVERLAP_DEGLEX = {
    1: 0, 2: 0, 3: 0, 4: 0, 5: 12, 6: 99, 7: 514, 8: 2532, 9: 11655
}
EXPECTED_COPRIME_DEGLEX = {
    1: 0, 2: 0, 3: 0, 4: 3, 5: 12, 6: 43, 7: 143, 8: 514, 9: 1934
}
EXPECTED_TOTAL_OVERLAP_4ORDERS_N1_8 = 12628
EXPECTED_TOTAL_SPAIRS_4ORDERS_N1_8 = 15488
EXPECTED_EXACT_Q_RANK_SPECS_N1_5 = 154

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)


# ---------------------------------------------------------------------------
# 1. Tree generation and AHU canonical isomorphism classification
# ---------------------------------------------------------------------------

def build_adj(n, edges):
    adj = [[] for _ in range(n)]
    adj_mask = [0] * n
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
        adj_mask[u] |= (1 << v)
        adj_mask[v] |= (1 << u)
    return adj, adj_mask


def is_tree(n, edges):
    if len(edges) != n - 1:
        return False
    adj, _ = build_adj(n, edges)
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == n


def tree_centers(n, adj):
    if n <= 2:
        return list(range(n))
    deg = [len(adj[v]) for v in range(n)]
    removed = [False] * n
    rem = n
    leaves = [v for v in range(n) if deg[v] <= 1]
    while rem > 2:
        rem -= len(leaves)
        new_leaves = []
        for u in leaves:
            removed[u] = True
            for v in adj[u]:
                if not removed[v]:
                    deg[v] -= 1
                    if deg[v] == 1:
                        new_leaves.append(v)
        leaves = new_leaves
    return leaves


def ahu_code(u, parent, adj):
    children = [ahu_code(v, u, adj) for v in adj[u] if v != parent]
    children.sort()
    return tuple(children)


def canonical_tree_key(n, adj):
    return min(ahu_code(c, -1, adj) for c in tree_centers(n, adj))


def generate_nonisomorphic_trees(max_n):
    trees_by_n = {1: [[]]}
    for n in range(2, max_n + 1):
        seen_keys = set()
        current = []
        for prev_edges in trees_by_n[n - 1]:
            for u in range(n - 1):
                cand_edges = prev_edges + [(u, n - 1)]
                adj, _ = build_adj(n, cand_edges)
                key = canonical_tree_key(n, adj)
                if key not in seen_keys:
                    seen_keys.add(key)
                    if not is_tree(n, cand_edges):
                        raise AssertionError("Generated non-tree")
                    current.append(cand_edges)
        trees_by_n[n] = current
    return trees_by_n


# ---------------------------------------------------------------------------
# 2. Direct brute-force 2-matching enumeration from the definition
# ---------------------------------------------------------------------------

def exact_two_matchings(n, edges):
    """Enumerate all valid loop-free 2-matchings E <= E(G) directly from
    the degree <= 2 definition, and compute:
      - max_e[f_mask]: max |E| disjoint from F
      - witness_e[f_mask]: witnessing edge list E achieving max_e[f_mask]
      - nu2_B[b_mask]: max |E| + |F| over all 2-matchings (E, F) with F <= B
    """
    m = len(edges)
    best_by_inc = {}
    for emask in range(1 << m):
        deg = [0] * n
        ok = True
        inc_mask = 0
        chosen = []
        for i in range(m):
            if (emask >> i) & 1:
                u, v = edges[i]
                deg[u] += 1
                deg[v] += 1
                if deg[u] > 2 or deg[v] > 2:
                    ok = False
                    break
                inc_mask |= (1 << u) | (1 << v)
                chosen.append((u, v))
        if ok:
            sz = len(chosen)
            prev = best_by_inc.get(inc_mask)
            if prev is None or sz > prev[0]:
                best_by_inc[inc_mask] = (sz, chosen)

    inc_items = list(best_by_inc.items())
    num_masks = 1 << n
    max_e = [0] * num_masks
    witness_e = [None] * num_masks
    for f_mask in range(num_masks):
        best_sz = -1
        best_ed = []
        for inc_mask, (sz, chosen) in inc_items:
            if (inc_mask & f_mask) == 0 and sz > best_sz:
                best_sz = sz
                best_ed = chosen
        max_e[f_mask] = best_sz
        witness_e[f_mask] = best_ed

    # SOS DP: nu2_B[B] = max_{F subseteq B} (|F| + max_e[F])
    nu2_B = [f.bit_count() + max_e[f] for f in range(num_masks)]
    for bit in range(n):
        step = 1 << bit
        for mask in range(num_masks):
            if mask & step:
                alt = nu2_B[mask ^ step]
                if alt > nu2_B[mask]:
                    nu2_B[mask] = alt

    return max_e, witness_e, nu2_B


def minimal_feasible_loop_sets(n, j, max_e):
    feasible = [
        f for f in range(1 << n)
        if f.bit_count() <= j <= f.bit_count() + max_e[f]
    ]
    feasible.sort(key=lambda f: (f.bit_count(), f))
    minimal = []
    for f in feasible:
        if not any((g & f) == g for g in minimal):
            minimal.append(f)
    return minimal


# ---------------------------------------------------------------------------
# 3. Path-cover construction, verification, and separator component counting
# ---------------------------------------------------------------------------

def count_R_components(n, adj_mask, r_mask, sep_mask):
    """Exact count c_R(G - S) of connected components of G - S meeting R."""
    alive = ((1 << n) - 1) ^ sep_mask
    rem = alive & r_mask
    comps = 0
    while rem:
        lsb = rem & -rem
        comp = lsb
        frontier = lsb
        while frontier:
            u_bit = frontier & -frontier
            frontier ^= u_bit
            u = u_bit.bit_length() - 1
            nxt = adj_mask[u] & alive & ~comp
            comp |= nxt
            frontier |= nxt
        comps += 1
        rem &= ~comp
    return comps


def components_meeting_R(n, adj_mask, r_mask, sep_mask):
    """Return sorted vertex lists of connected components of G - S meeting R."""
    alive = ((1 << n) - 1) ^ sep_mask
    rem = alive & r_mask
    comps = []
    while rem:
        lsb = rem & -rem
        comp = lsb
        frontier = lsb
        while frontier:
            u_bit = frontier & -frontier
            frontier ^= u_bit
            u = u_bit.bit_length() - 1
            nxt = adj_mask[u] & alive & ~comp
            comp |= nxt
            frontier |= nxt
        verts = [v for v in range(n) if (comp >> v) & 1]
        comps.append(verts)
        rem &= ~comp
    return comps


def build_path_cover_and_separator(n, adj, r_mask):
    """Constructive bottom-up path cover P of R and separator S on a tree T."""
    parent = [-1] * n
    order = [0]
    for u in order:
        for v in adj[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)

    hang = [None] * n
    paths = []
    sep_mask = 0
    for u in reversed(order):
        c_paths = [
            hang[v] for v in adj[u] if v != parent[u] and hang[v] is not None
        ]
        b = len(c_paths)
        if b == 0:
            if (r_mask >> u) & 1:
                hang[u] = [u]
        elif b == 1:
            hang[u] = [u] + c_paths[0]
        else:
            paths.append(list(reversed(c_paths[0])) + [u] + c_paths[1])
            for p in c_paths[2:]:
                paths.append(p)
            sep_mask |= (1 << u)
            hang[u] = None
    if hang[0] is not None:
        paths.append(hang[0])
    return paths, sep_mask


def verify_path_cover(n, adj_mask, r_mask, paths):
    """Directly verify that paths is a valid pairwise vertex-disjoint simple
    path cover of R in G."""
    seen = 0
    for p in paths:
        if not p:
            return False
        for idx, v in enumerate(p):
            if v < 0 or v >= n:
                return False
            if (seen >> v) & 1:
                return False
            seen |= (1 << v)
            if idx > 0 and not ((adj_mask[p[idx - 1]] >> v) & 1):
                return False
    return (r_mask & ~seen) == 0


def check_minmax_graph(n, edges, brute_sep=False):
    """Check path-cover min-max identity against brute-force 2-matchings."""
    adj, adj_mask = build_adj(n, edges)
    _, _, nu2_B = exact_two_matchings(n, edges)
    full_mask = (1 << n) - 1
    checked_pairs = 0
    for b_mask in range(1 << n):
        r_mask = full_mask ^ b_mask
        if is_tree(n, edges):
            paths, sep_mask = build_path_cover_and_separator(n, adj, r_mask)
            if not verify_path_cover(n, adj_mask, r_mask, paths):
                return False, checked_pairs, f"Invalid path cover for B={b_mask}"
            p_count = len(paths)
            lb_witness = (
                count_R_components(n, adj_mask, r_mask, sep_mask)
                - sep_mask.bit_count()
            )
            if lb_witness != p_count:
                return False, checked_pairs, (
                    f"Separator mismatch: {lb_witness} != {p_count}"
                )
        else:
            # On a non-tree, compute max_S [c_R(G - S) - |S|] directly
            p_count = max(
                count_R_components(n, adj_mask, r_mask, s_mask)
                - s_mask.bit_count()
                for s_mask in range(1 << n)
            )
        if p_count != n - nu2_B[b_mask]:
            return False, checked_pairs, (
                f"2-matching duality mismatch for B={b_mask}: "
                f"p(R)={p_count} vs n-nu2={n - nu2_B[b_mask]}"
            )
        if brute_sep:
            brute_max = max(
                count_R_components(n, adj_mask, r_mask, s_mask)
                - s_mask.bit_count()
                for s_mask in range(1 << n)
            )
            if brute_max != p_count:
                return False, checked_pairs, (
                    f"Brute separator max mismatch for B={b_mask}: "
                    f"{brute_max} != {p_count}"
                )
        checked_pairs += 1
    return True, checked_pairs, ""


# ---------------------------------------------------------------------------
# 4. General multivariate Z[X] arithmetic, exact determinants, Buchberger
# ---------------------------------------------------------------------------

def make_order_neg_key(order_name):
    """Return a memoized negated monomial-order key (min-heap pops max)."""
    cache = {}
    if order_name == "deglex":
        def neg_key(m):
            res = cache.get(m)
            if res is None:
                res = (-sum(m),) + tuple(-e for e in m)
                cache[m] = res
            return res
    elif order_name == "lex":
        def neg_key(m):
            res = cache.get(m)
            if res is None:
                res = tuple(-e for e in m)
                cache[m] = res
            return res
    elif order_name == "rev_lex":
        def neg_key(m):
            res = cache.get(m)
            if res is None:
                res = tuple(-e for e in reversed(m))
                cache[m] = res
            return res
    elif order_name == "prime_lex":
        def neg_key(m):
            res = cache.get(m)
            if res is None:
                w = sum(p * e for p, e in zip(PRIMES, m))
                res = (-w,) + tuple(-e for e in m)
                cache[m] = res
            return res
    else:
        raise ValueError(f"Unknown monomial order: {order_name}")
    return neg_key


def mon_supp_mask(m):
    mask = 0
    for i, e in enumerate(m):
        if e:
            mask |= (1 << i)
    return mask


def det_submatrix_poly(n, adj_mask, rows, cols):
    """Compute det L(G, X)[rows, cols] in Z[X] directly from Leibniz formula."""
    k = len(rows)
    if k == 0:
        return {(0,) * n: 1}
    options = []
    for r in rows:
        opts = []
        for c, col in enumerate(cols):
            if r == col:
                opts.append((c, r, 1))
            elif (adj_mask[r] >> col) & 1:
                opts.append((c, -1, -1))
        if not opts:
            return {}
        options.append(opts)

    row_order = sorted(range(k), key=lambda i: len(options[i]))
    poly = {}
    perm = [0] * k

    def backtrack(step, used_mask, sign_acc, exp_list):
        if step == k:
            inv = 0
            for a in range(k):
                pa = perm[a]
                for b in range(a + 1, k):
                    if pa > perm[b]:
                        inv += 1
            sgn = -sign_acc if (inv & 1) else sign_acc
            mon = tuple(exp_list)
            val = poly.get(mon, 0) + sgn
            if val:
                poly[mon] = val
            else:
                poly.pop(mon, None)
            return
        orig_r = row_order[step]
        for c, var_idx, coeff in options[orig_r]:
            if not ((used_mask >> c) & 1):
                perm[orig_r] = c
                if var_idx >= 0:
                    exp_list[var_idx] += 1
                    backtrack(
                        step + 1, used_mask | (1 << c),
                        sign_acc * coeff, exp_list
                    )
                    exp_list[var_idx] -= 1
                else:
                    backtrack(
                        step + 1, used_mask | (1 << c),
                        sign_acc * coeff, exp_list
                    )

    backtrack(0, 0, 1, [0] * n)
    return poly


def check_flow_minor_identity(n, adj_mask, f_mask, j, witness_e, d_f):
    """Verify Lemma 1: construct row/col sets I, J from oriented paths of E
    and check det L(G, X)[I, J] == +/- D_F directly."""
    f_list = [v for v in range(n) if (f_mask >> v) & 1]
    need_e = j - len(f_list)
    used_edges = witness_e[:need_e]

    e_adj = [[] for _ in range(n)]
    for u, v in used_edges:
        e_adj[u].append(v)
        e_adj[v].append(u)

    visited_edges = set()
    tails = []
    heads = []

    def walk_from(start):
        cur = start
        while True:
            moved = False
            for nxt in e_adj[cur]:
                ek = (cur, nxt) if cur < nxt else (nxt, cur)
                if ek not in visited_edges:
                    visited_edges.add(ek)
                    tails.append(cur)
                    heads.append(nxt)
                    cur = nxt
                    moved = True
                    break
            if not moved:
                break

    for v in range(n):
        if len(e_adj[v]) == 1:
            walk_from(v)
    for v in range(n):
        if e_adj[v]:
            walk_from(v)

    if len(tails) != need_e or len(heads) != need_e:
        return False
    rows = sorted(f_list + tails)
    cols = sorted(f_list + heads)
    if len(set(rows)) != j or len(set(cols)) != j:
        return False
    minor_poly = det_submatrix_poly(n, adj_mask, rows, cols)
    if minor_poly == d_f:
        return True
    neg_df = {m: -c for m, c in d_f.items()}
    return minor_poly == neg_df


def s_polynomial(p1, lp1, lc1, p2, lp2, lc2):
    lcm_m = tuple(max(a, b) for a, b in zip(lp1, lp2))
    q1 = tuple(map(sub, lcm_m, lp1))
    q2 = tuple(map(sub, lcm_m, lp2))
    g = math.gcd(abs(lc1), abs(lc2))
    c1 = lc2 // g
    c2 = lc1 // g
    sp = {}
    for m, c in p1.items():
        nm = tuple(map(add, q1, m))
        sp[nm] = sp.get(nm, 0) + c1 * c
    for m, c in p2.items():
        nm = tuple(map(add, q2, m))
        nv = sp.get(nm, 0) - c2 * c
        if nv:
            sp[nm] = nv
        else:
            sp.pop(nm, None)
    return {m: c for m, c in sp.items() if c != 0}


def reduce_poly(poly, basis_entries, neg_key_fn):
    """Exact multivariate division over Z[X] with respect to neg_key_fn."""
    r = dict(poly)
    rem = {}
    heap = []
    in_heap = set()
    for m in r:
        heapq.heappush(heap, (neg_key_fn(m), m))
        in_heap.add(m)
    while heap:
        _, m = heapq.heappop(heap)
        in_heap.discard(m)
        c = r.get(m, 0)
        if c == 0:
            continue
        m_supp = mon_supp_mask(m)
        reduced = False
        for lp, lc, lp_supp, items in basis_entries:
            if (lp_supp & ~m_supp) != 0:
                continue
            if c % lc != 0:
                continue
            if all(a <= b for a, b in zip(lp, m)):
                q_coeff = c // lc
                q_mon = tuple(map(sub, m, lp))
                for bm, bc in items:
                    nm = tuple(map(add, q_mon, bm))
                    nv = r.get(nm, 0) - q_coeff * bc
                    if nv:
                        r[nm] = nv
                        if nm not in in_heap:
                            heapq.heappush(heap, (neg_key_fn(nm), nm))
                            in_heap.add(nm)
                    else:
                        r.pop(nm, None)
                reduced = True
                break
        if not reduced:
            rem[m] = c
            del r[m]
    return rem


def check_reduced_gb(basis_polys, expected_lps, neg_key_fn,
                     reduce_coprime=False):
    """Verify monicity, universal leading terms (if expected_lps provided),
    inter-reducedness, and Buchberger's S-polynomial criterion over Z[X]."""
    basis_entries = []
    for idx, p in enumerate(basis_polys):
        if not p:
            return False, 0, 0, "Zero polynomial in candidate basis"
        lp = min(p.keys(), key=neg_key_fn)
        lc = p[lp]
        if lc != 1:
            return False, 0, 0, f"Non-monic leading coefficient {lc}"
        if expected_lps is not None and lp != expected_lps[idx]:
            return False, 0, 0, f"Leading monomial {lp} != expected {expected_lps[idx]}"
        # Check every term divides lp when expected_lps is given (Lemma 3)
        if expected_lps is not None:
            for m in p:
                if not all(a <= b for a, b in zip(m, lp)):
                    return False, 0, 0, f"Support monomial {m} does not divide {lp}"
        basis_entries.append((lp, lc, mon_supp_mask(lp), list(p.items())))

    # Check reducedness: no term of p_i divisible by lp(p_k) for i != k
    num_b = len(basis_entries)
    for i in range(num_b):
        for m in basis_polys[i]:
            m_supp = mon_supp_mask(m)
            for k in range(num_b):
                if i == k:
                    continue
                lp_k, _, lp_k_supp, _ = basis_entries[k]
                if (lp_k_supp & ~m_supp) == 0 and all(
                    a <= b for a, b in zip(lp_k, m)
                ):
                    return False, 0, 0, (
                        f"Not reduced: term {m} of poly {i} divisible by {lp_k}"
                    )

    overlap_cnt = 0
    coprime_cnt = 0
    for i in range(num_b):
        lp1, lc1, supp1, _ = basis_entries[i]
        p1 = basis_polys[i]
        for k in range(i + 1, num_b):
            lp2, lc2, supp2, _ = basis_entries[k]
            p2 = basis_polys[k]
            if (supp1 & supp2) == 0:
                coprime_cnt += 1
                if reduce_coprime:
                    sp = s_polynomial(p1, lp1, lc1, p2, lp2, lc2)
                    rem = reduce_poly(sp, basis_entries, neg_key_fn)
                    if rem:
                        return False, overlap_cnt, coprime_cnt, (
                            f"Coprime S-pair ({i},{k}) nonzero remainder"
                        )
            else:
                overlap_cnt += 1
                sp = s_polynomial(p1, lp1, lc1, p2, lp2, lc2)
                rem = reduce_poly(sp, basis_entries, neg_key_fn)
                if rem:
                    return False, overlap_cnt, coprime_cnt, (
                        f"Overlapping S-pair ({i},{k}) nonzero remainder"
                    )
    return True, overlap_cnt, coprime_cnt, ""


# ---------------------------------------------------------------------------
# 5. Exact Q-rank Schur-complement specializations
# ---------------------------------------------------------------------------

def solve_linear_Q(A, b):
    m = len(A)
    M = [list(A[i]) + [b[i]] for i in range(m)]
    for col in range(m):
        piv = -1
        for r in range(col, m):
            if M[r][col] != 0:
                piv = r
                break
        if piv == -1:
            raise ValueError("Singular matrix in Schur complement")
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(m):
            if r != col and M[r][col] != 0:
                factor = M[r][col] / pv
                for c in range(col, m + 1):
                    M[r][c] -= factor * M[col][c]
    return [M[i][m] / M[i][i] for i in range(m)]


def rank_Q(A):
    rows = len(A)
    if rows == 0:
        return 0
    cols = len(A[0])
    M = [list(row) for row in A]
    r = 0
    for c in range(cols):
        piv = -1
        for i in range(r, rows):
            if M[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        for i in range(r + 1, rows):
            if M[i][c] != 0:
                factor = M[i][c] / pv
                for j in range(c, cols):
                    M[i][j] -= factor * M[r][j]
        r += 1
        if r == rows:
            break
    return r


def build_schur_specialization(n, adj_mask, b_mask, sep_mask, t_val):
    """Construct x(t) over Q via Eq. (11)-(13) and return (x_vec, rank_Q)."""
    r_mask = ((1 << n) - 1) ^ b_mask
    comps = components_meeting_R(n, adj_mask, r_mask, sep_mask)
    marked = {}
    for comp in comps:
        w = min(v for v in comp if (r_mask >> v) & 1)
        marked[w] = comp

    x = [Fraction(0)] * n
    for v in range(n):
        if (b_mask >> v) & 1:
            x[v] = Fraction(v + 1) * t_val * t_val
        elif v not in marked:
            x[v] = t_val

    for w, comp in marked.items():
        U = [v for v in comp if v != w]
        if not U:
            x[w] = Fraction(0)
        else:
            H = [
                [
                    x[u] if u == v else (
                        Fraction(-1) if (adj_mask[u] >> v) & 1 else Fraction(0)
                    )
                    for v in U
                ]
                for u in U
            ]
            b_vec = [
                Fraction(-1) if (adj_mask[u] >> w) & 1 else Fraction(0)
                for u in U
            ]
            y_vec = solve_linear_Q(H, b_vec)
            x[w] = sum(bi * yi for bi, yi in zip(b_vec, y_vec))

    L = [
        [
            x[u] if u == v else (
                Fraction(-1) if (adj_mask[u] >> v) & 1 else Fraction(0)
            )
            for v in range(n)
        ]
        for u in range(n)
    ]
    return x, rank_Q(L)


# ---------------------------------------------------------------------------
# 6. Main verification driver + Negative Controls
# ---------------------------------------------------------------------------

def main():
    t0 = time.time()
    failures = []

    # Step 1: Generate all non-isomorphic trees on 1 <= n <= 9
    trees_by_n = generate_nonisomorphic_trees(9)
    tree_counts = {n: len(trees_by_n[n]) for n in range(1, 10)}
    total_trees = sum(tree_counts.values())
    if tree_counts != EXPECTED_TREES:
        failures.append(
            f"Tree counts mismatch: got {tree_counts}, expected {EXPECTED_TREES}"
        )

    minmax_counts = {n: 0 for n in range(1, 10)}
    order_counts = {n: 0 for n in range(1, 10)}
    overlap_deglex = {n: 0 for n in range(1, 10)}
    coprime_deglex = {n: 0 for n in range(1, 10)}
    overlap_4orders_n1_8 = 0
    spairs_4orders_n1_8 = 0
    brute_minmax_n1_7 = 0
    exact_q_rank_specs_n1_5 = 0
    flow_minors_checked = 0
    all_minors_ideal_checked_n1_5 = 0

    four_orders = ("deglex", "lex", "rev_lex", "prime_lex")
    neg_keys = {
        (n, oname): make_order_neg_key(oname)
        for n in range(1, 10)
        for oname in four_orders
    }

    for n in range(1, 10):
        for tidx, edges in enumerate(trees_by_n[n]):
            adj, adj_mask = build_adj(n, edges)
            max_e, witness_e, nu2_B = exact_two_matchings(n, edges)

            # Check path-cover min-max for all 2^n subsets B (brute separator for n <= 7)
            ok_mm, cnt_mm, err_mm = check_minmax_graph(
                n, edges, brute_sep=(n <= 7)
            )
            minmax_counts[n] += cnt_mm
            if n <= 7:
                brute_minmax_n1_7 += cnt_mm
            if not ok_mm:
                failures.append(f"Min-max failed n={n} tree={tidx}: {err_mm}")

            # Check each 1 <= j <= n
            for j in range(1, n + 1):
                order_counts[n] += 1
                min_f = minimal_feasible_loop_sets(n, j, max_e)
                basis_polys = []
                expected_lps = []
                for f_mask in min_f:
                    f_list = [v for v in range(n) if (f_mask >> v) & 1]
                    d_f = det_submatrix_poly(n, adj_mask, f_list, f_list)
                    basis_polys.append(d_f)
                    lp_exp = tuple(1 if (f_mask >> v) & 1 else 0 for v in range(n))
                    expected_lps.append(lp_exp)

                    # Verify Lemma 1 (flow minor identity det L[I, J] = +/- D_F)
                    if not check_flow_minor_identity(
                        n, adj_mask, f_mask, j, witness_e[f_mask], d_f
                    ):
                        failures.append(
                            f"Flow minor identity failed n={n} tree={tidx} j={j} F={f_list}"
                        )
                    flow_minors_checked += 1

                # Degree lexicographic Buchberger check for all 1 <= n <= 9
                ok_gb, ov, cp, err_gb = check_reduced_gb(
                    basis_polys,
                    expected_lps,
                    neg_keys[(n, "deglex")],
                    reduce_coprime=(n <= 7),
                )
                overlap_deglex[n] += ov
                coprime_deglex[n] += cp
                if not ok_gb:
                    failures.append(
                        f"deglex GB failed n={n} tree={tidx} j={j}: {err_gb}"
                    )

                # Multi-order check (4 orders) for 1 <= n <= 8
                if n <= 8:
                    overlap_4orders_n1_8 += ov
                    spairs_4orders_n1_8 += ov + cp
                    for oname in four_orders[1:]:
                        ok_o, ov_o, cp_o, err_o = check_reduced_gb(
                            basis_polys, expected_lps, neg_keys[(n, oname)]
                        )
                        overlap_4orders_n1_8 += ov_o
                        spairs_4orders_n1_8 += ov_o + cp_o
                        if not ok_o or ov_o != ov or cp_o != cp:
                            failures.append(
                                f"Order {oname} failed n={n} tree={tidx} j={j}: {err_o}"
                            )

                # Direct ideal-generation check for 1 <= n <= 5:
                # every j x j minor det L[I, J] reduces to 0 mod B_j(T)
                if n <= 5:
                    deglex_entries = [
                        (
                            expected_lps[i],
                            1,
                            mon_supp_mask(expected_lps[i]),
                            list(basis_polys[i].items()),
                        )
                        for i in range(len(basis_polys))
                    ]
                    subsets_j = list(itertools.combinations(range(n), j))
                    for I_set in subsets_j:
                        for J_set in subsets_j:
                            mp = det_submatrix_poly(
                                n, adj_mask, list(I_set), list(J_set)
                            )
                            rem = reduce_poly(
                                mp, deglex_entries, neg_keys[(n, "deglex")]
                            )
                            if rem:
                                failures.append(
                                    f"Minor L[{I_set},{J_set}] not reduced to 0 "
                                    f"for n={n} tree={tidx} j={j}"
                                )
                            all_minors_ideal_checked_n1_5 += 1

                # Exact Q-rank specialization check for all infeasible (T, j, B), n <= 5
                if n <= 5:
                    full_mask = (1 << n) - 1
                    t_val = Fraction(n + 5)
                    for b_mask in range(1 << n):
                        if nu2_B[b_mask] < j:
                            r_mask = full_mask ^ b_mask
                            _, sep_mask = build_path_cover_and_separator(
                                n, adj, r_mask
                            )
                            _, rk = build_schur_specialization(
                                n, adj_mask, b_mask, sep_mask, t_val
                            )
                            exact_q_rank_specs_n1_5 += 1
                            if rk > j - 1:
                                failures.append(
                                    f"Rank specialization failed n={n} tree={tidx} "
                                    f"j={j} B={b_mask}: rank={rk} > {j - 1}"
                                )

    # Compare all census counts against Table 1 & Section 5
    if minmax_counts != EXPECTED_MINMAX:
        failures.append(f"minmax_counts {minmax_counts} != {EXPECTED_MINMAX}")
    if order_counts != EXPECTED_ORDERS:
        failures.append(f"order_counts {order_counts} != {EXPECTED_ORDERS}")
    if overlap_deglex != EXPECTED_OVERLAP_DEGLEX:
        failures.append(
            f"overlap_deglex {overlap_deglex} != {EXPECTED_OVERLAP_DEGLEX}"
        )
    if coprime_deglex != EXPECTED_COPRIME_DEGLEX:
        failures.append(
            f"coprime_deglex {coprime_deglex} != {EXPECTED_COPRIME_DEGLEX}"
        )
    if overlap_4orders_n1_8 != EXPECTED_TOTAL_OVERLAP_4ORDERS_N1_8:
        failures.append(
            f"overlap_4orders_n1_8 {overlap_4orders_n1_8} != "
            f"{EXPECTED_TOTAL_OVERLAP_4ORDERS_N1_8}"
        )
    if spairs_4orders_n1_8 != EXPECTED_TOTAL_SPAIRS_4ORDERS_N1_8:
        failures.append(
            f"spairs_4orders_n1_8 {spairs_4orders_n1_8} != "
            f"{EXPECTED_TOTAL_SPAIRS_4ORDERS_N1_8}"
        )
    if exact_q_rank_specs_n1_5 != EXPECTED_EXACT_Q_RANK_SPECS_N1_5:
        failures.append(
            f"exact_q_rank_specs_n1_5 {exact_q_rank_specs_n1_5} != "
            f"{EXPECTED_EXACT_Q_RANK_SPECS_N1_5}"
        )

    # Step 2: Check the T_7 running example from Section 1
    t7_edges = [(0, 1), (1, 2), (1, 4), (1, 5), (2, 3), (2, 6)]
    t7_adj, t7_adj_mask = build_adj(7, t7_edges)
    t7_max_e, _, t7_nu2_B = exact_two_matchings(7, t7_edges)
    t7_nu2 = t7_nu2_B[0]
    t7_b5 = minimal_feasible_loop_sets(7, 5, t7_max_e)
    t7_b6 = minimal_feasible_loop_sets(7, 6, t7_max_e)
    t7_b7 = minimal_feasible_loop_sets(7, 7, t7_max_e)
    if (t7_nu2, len(t7_b5), len(t7_b6), len(t7_b7)) != (4, 4, 10, 1):
        failures.append(
            f"T_7 summary mismatch: {(t7_nu2, len(t7_b5), len(t7_b6), len(t7_b7))}"
        )
    b_t7 = (1 << 0) | (1 << 2) | (1 << 6)
    r_t7 = ((1 << 7) - 1) ^ b_t7
    s_t7 = 1 << 1
    t7_c_r = count_R_components(7, t7_adj_mask, r_t7, s_t7)
    t7_x, t7_rank = build_schur_specialization(
        7, t7_adj_mask, b_t7, s_t7, Fraction(12)
    )
    if (
        t7_c_r != 3
        or t7_x[0] != 144
        or t7_x[1] != 12
        or t7_x[2] != 432
        or t7_x[6] != 1008
        or t7_x[4] != 0
        or t7_x[5] != 0
        or t7_x[3] != Fraction(1008, 435455)
        or t7_rank != 5
    ):
        failures.append(
            f"T_7 specialization mismatch: c_r={t7_c_r}, x={t7_x}, rank={t7_rank}"
        )

    # -----------------------------------------------------------------------
    # Step 3: NEGATIVE CONTROLS (all must be REJECTED by the same checkers)
    # -----------------------------------------------------------------------
    controls_rejected = {}

    # Control 1: Non-tree graph C_4 breaks path-cover min-max duality & flow minor identity
    c4_edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    ok_c4_mm, _, err_c4_mm = check_minmax_graph(4, c4_edges, brute_sep=True)
    _, c4_adj_mask = build_adj(4, c4_edges)
    c4_max_e, c4_wit_e, _ = exact_two_matchings(4, c4_edges)
    c4_d0 = det_submatrix_poly(4, c4_adj_mask, [], [])
    ok_c4_flow = check_flow_minor_identity(
        4, c4_adj_mask, 0, 4, c4_wit_e[0], c4_d0
    )
    controls_rejected["non_tree_C4_minmax"] = not ok_c4_mm
    controls_rejected["non_tree_C4_flow_minor"] = not ok_c4_flow

    # Control 2: Corrupted basis B_6(T_7) (dropping D_{0,4,6} and perturbing D_{0,2,3,6})
    t7_b6_polys = [
        det_submatrix_poly(
            7, t7_adj_mask,
            [v for v in range(7) if (fm >> v) & 1],
            [v for v in range(7) if (fm >> v) & 1],
        )
        for fm in t7_b6
    ]
    drop_mask = (1 << 0) | (1 << 4) | (1 << 6)
    dropped_polys = [
        p for fm, p in zip(t7_b6, t7_b6_polys) if fm != drop_mask
    ]
    ok_drop, _, _, _ = check_reduced_gb(
        dropped_polys, None, neg_keys[(7, "deglex")]
    )
    controls_rejected["dropped_generator_B6_T7"] = not ok_drop

    perturb_mask = (1 << 0) | (1 << 2) | (1 << 3) | (1 << 6)
    perturbed_polys = []
    for fm, p in zip(t7_b6, t7_b6_polys):
        q = dict(p)
        if fm == perturb_mask:
            z = (0,) * 7
            q[z] = q.get(z, 0) + 1
        perturbed_polys.append(q)
    ok_pert, _, _, _ = check_reduced_gb(
        perturbed_polys, None, neg_keys[(7, "deglex")]
    )
    controls_rejected["perturbed_poly_B6_T7"] = not ok_pert

    # Control 3: Shifted Schur entry x_3 -> x_3 + 1 on T_7 breaks rank <= j - 1
    bad_x = list(t7_x)
    bad_x[3] += Fraction(1)
    bad_L = [
        [
            bad_x[u] if u == v else (
                Fraction(-1) if (t7_adj_mask[u] >> v) & 1 else Fraction(0)
            )
            for v in range(7)
        ]
        for u in range(7)
    ]
    bad_rank = rank_Q(bad_L)
    controls_rejected["shifted_schur_rank_T7"] = not (bad_rank <= 5)

    all_controls_rejected = all(controls_rejected.values())
    control_status = "REJECTED" if all_controls_rejected else "ACCEPTED"
    result_status = (
        "HOLDS" if (not failures and all_controls_rejected) else "FAILS"
    )

    elapsed = time.time() - t0
    print(f"Elapsed: {elapsed:.2f}s")
    print(f"Trees n=1..9: {tree_counts} (total={total_trees})")
    print(f"Min-max (T,B) pairs: {minmax_counts} (total={sum(minmax_counts.values())})")
    print(f"Brute separator (T,B) n=1..7: {brute_minmax_n1_7}")
    print(f"(T,j) pairs: {order_counts} (total={sum(order_counts.values())})")
    print(f"Flow minor checks: {flow_minors_checked}")
    print(f"Deglex overlap S-pairs: {overlap_deglex} (total={sum(overlap_deglex.values())})")
    print(f"Deglex coprime S-pairs: {coprime_deglex} (total={sum(coprime_deglex.values())})")
    print(f"4-order n=1..8: overlap={overlap_4orders_n1_8}, total={spairs_4orders_n1_8}")
    print(f"Full minor ideal checks n=1..5: {all_minors_ideal_checked_n1_5}")
    print(f"Exact Q-rank specs n=1..5: {exact_q_rank_specs_n1_5}")
    print(f"T_7 check: nu2={t7_nu2}, x3={t7_x[3]}, rank={t7_rank}")
    print(f"Negative controls rejected: {controls_rejected} (shifted_rank={bad_rank})")
    if failures:
        print("FAILURES:")
        for msg in failures[:20]:
            print(" -", msg)

    summary = {
        "result": result_status,
        "checked": (
            "All 95 non-isomorphic trees on 1<=n<=9: path-cover construction & "
            "separator witnesses vs brute-force 2-matchings across 31,886 (T,B) pairs "
            "(plus exhaustive separator max across 1,934 pairs for n<=7); flow minor "
            "identity across all minimal feasible loop sets; monicity, reducedness, "
            "and deglex Buchberger S-polynomial criterion across all 749 (T,j) pairs "
            "(14,812 overlapping + 2,649 coprime = 17,461 S-pairs); 4 monomial orders "
            "for n<=8 (12,628 overlapping / 15,488 total S-pairs); full j x j minor "
            "reduction for n<=5 (916 minors); exact Q-rank <= j-1 specializations for "
            "all 154 infeasible triples for n<=5; and the T_7 running example."
        ),
        "not_checked": (
            "General theorem for trees with n >= 10 vertices and Lean 4 formal proof replay."
        ),
        "control": control_status,
        "numbers": (
            f"trees={total_trees}, minmax_pairs={sum(minmax_counts.values())}, "
            f"brute_minmax_n1_7={brute_minmax_n1_7}, tree_j_pairs={sum(order_counts.values())}, "
            f"deglex_overlap={sum(overlap_deglex.values())}, "
            f"deglex_coprime={sum(coprime_deglex.values())}, "
            f"deglex_total_spairs={sum(overlap_deglex.values()) + sum(coprime_deglex.values())}, "
            f"four_order_overlap_n1_8={overlap_4orders_n1_8}, "
            f"q_rank_specs_n1_5={exact_q_rank_specs_n1_5}, "
            f"flow_minors={flow_minors_checked}, "
            f"all_minors_n1_5={all_minors_ideal_checked_n1_5}, "
            f"t7_x3={t7_x[3]}, t7_rank={t7_rank}, failures={len(failures)}"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
