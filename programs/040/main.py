import json
import math
import time
from collections import deque
from fractions import Fraction
from itertools import combinations, product

import numpy as np


# ---------------------------------------------------------------------------
# 1. Exact rational pivoted LDL^T verifier for PSD / PD symmetric matrices
# ---------------------------------------------------------------------------
def exact_psd_check(mat, require_pd=False):
    """
    Independently verify whether a symmetric rational/integer matrix is PSD
    (or strictly PD if require_pd=True) using exact rational complete diagonal
    pivoting P^T A P = L D L^T, plus an independent entry-by-entry check of
    L D L^T == P^T A P.
    """
    n = len(mat)
    A = [[Fraction(mat[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                return False, "not_symmetric", 0, None

    W = [row[:] for row in A]
    perm = list(range(n))
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [Fraction(0) for _ in range(n)]
    rank = n

    for k in range(n):
        min_diag = W[k][k]
        max_diag = W[k][k]
        piv = k
        for i in range(k + 1, n):
            v = W[i][i]
            if v < min_diag:
                min_diag = v
            if v > max_diag:
                max_diag = v
                piv = i

        if min_diag < 0:
            return False, "negative_diagonal_pivot", k, min_diag

        if max_diag == 0:
            for i in range(k, n):
                for j in range(i + 1, n):
                    if W[i][j] != 0:
                        return False, "nonzero_offdiag_with_zero_diag", k, None
            rank = k
            break

        if piv != k:
            perm[k], perm[piv] = perm[piv], perm[k]
            W[k], W[piv] = W[piv], W[k]
            for i in range(n):
                W[i][k], W[i][piv] = W[i][piv], W[i][k]
            for c in range(k):
                L[k][c], L[piv][c] = L[piv][c], L[k][c]

        d = W[k][k]
        D[k] = d
        for i in range(k + 1, n):
            L[i][k] = W[i][k] / d
        for i in range(k + 1, n):
            lik = L[i][k]
            if lik != 0:
                row_k = W[k]
                row_i = W[i]
                for j in range(i, n):
                    val = row_i[j] - lik * row_k[j]
                    row_i[j] = val
                    W[j][i] = val

    # Independent exact reconstruction check: L D L^T == P^T A P
    for i in range(n):
        pi = perm[i]
        Li = L[i]
        for j in range(i, n):
            Lj = L[j]
            s = Fraction(0)
            for r in range(i + 1):
                if D[r] != 0 and Li[r] != 0 and Lj[r] != 0:
                    s += Li[r] * D[r] * Lj[r]
            if s != A[pi][perm[j]]:
                raise AssertionError("Internal LDL^T reconstruction mismatch")

    if require_pd and rank < n:
        return False, "rank_deficient", rank, Fraction(0)
    return True, "ok", rank, min(D)


# ---------------------------------------------------------------------------
# 2. Construct the 33-vertex graph J from AG(2, 3) = F_3^2
# ---------------------------------------------------------------------------
def build_graph_J():
    points = [(x, y) for x in range(3) for y in range(3)]  # 0..8
    # Four parallel classes: x=c, y=c, x-y=c, x+y=c (mod 3)
    dir_forms = [(1, 0), (0, 1), (1, 2), (1, 1)]
    lines = []
    line_dirs = []
    for d, (a, b) in enumerate(dir_forms):
        for c in range(3):
            L = frozenset((x, y) for (x, y) in points if (a * x + b * y) % 3 == c)
            lines.append(L)
            line_dirs.append(d)

    # Vertices: 0..8 in A (colour 0), 9..20 in B (colour 1), 21..32 in C (colour 2)
    n = 9 + 12 + 12
    colours = [0] * 9 + [1] * 12 + [2] * 12
    edges = []
    for i, p in enumerate(points):
        for l_idx, L in enumerate(lines):
            if p in L:
                edges.append((i, 9 + l_idx))
                edges.append((i, 21 + l_idx))
    for l1 in range(12):
        for l2 in range(12):
            if lines[l1].isdisjoint(lines[l2]):
                edges.append((9 + l1, 21 + l2))
    edges = sorted((min(u, v), max(u, v)) for u, v in edges)
    return n, colours, edges, points, lines, line_dirs, dir_forms


# ---------------------------------------------------------------------------
# 3. Certificate verifier for q(H) >= 3 (PSD, support, sum >= 3*tr)
# ---------------------------------------------------------------------------
def verify_theta3_certificate(n, edges, M_mat):
    edge_set = {(min(u, v), max(u, v)) for u, v in edges}
    M = [[Fraction(M_mat[i][j]) for j in range(n)] for i in range(n)]

    for i in range(n):
        for j in range(i + 1, n):
            if M[i][j] != M[j][i]:
                return False, "not_symmetric", {}
            if (i, j) not in edge_set and M[i][j] != 0:
                return False, "support_violation", {"nonedge": (i, j)}

    tr = sum(M[i][i] for i in range(n))
    if tr <= 0:
        return False, "nonpositive_trace", {"trace": str(tr)}

    total_sum = sum(M[i][j] for i in range(n) for j in range(n))
    if total_sum < 3 * tr:
        return False, "sum_below_3tr", {"ratio": float(total_sum / tr)}

    ok_psd, reason, rank, _ = exact_psd_check(M, require_pd=False)
    if not ok_psd:
        return False, f"not_psd:{reason}", {"rank": rank}

    return True, "ok", {
        "rank": rank,
        "trace": str(tr),
        "entry_sum": str(total_sum),
        "ratio": str(total_sum / tr),
    }


# ---------------------------------------------------------------------------
# 4. Pure-NumPy L-BFGS + exact rational dual verifier for q(H) < 3
# ---------------------------------------------------------------------------
def certify_theta_lt_3(n, edges, colours):
    """
    Attempts to find an exact rational matrix G with G_uu = 1, G_uv = -1/2 on
    edges of H, and G - t*I > 0 (certified by exact rational LDL^T) for t > 0.
    By weak duality, for every PSD Z supported on diagonal + edges with tr(Z)=1,
        tr(G Z) = (3 - 1^T Z 1)/2 > t  =>  q(H) < 3 - 2*t < 3.
    Uses a self-contained NumPy two-loop L-BFGS minimizer of the smooth
    log-sum-exp upper bound on -lambda_min(G).
    """
    edge_set = {(min(u, v), max(u, v)) for u, v in edges}
    free_pairs = [
        (i, j) for i in range(n) for j in range(i + 1, n) if (i, j) not in edge_set
    ]
    free_u = np.array([u for u, _ in free_pairs], dtype=np.intp)
    free_v = np.array([v for _, v in free_pairs], dtype=np.intp)

    G_base = np.zeros((n, n), dtype=np.float64)
    np.fill_diagonal(G_base, 1.0)
    for u, v in edge_set:
        G_base[u, v] = -0.5
        G_base[v, u] = -0.5

    # Initialize on the 3-colouring simplex Gram matrix (lambda_min = 0)
    x = np.array(
        [1.0 if colours[u] == colours[v] else -0.5 for u, v in free_pairs],
        dtype=np.float64,
    )

    def eval_lse(xv, mu):
        M = G_base.copy()
        M[free_u, free_v] = xv
        M[free_v, free_u] = xv
        evals, evecs = np.linalg.eigh(M)
        lam_min = float(evals[0])
        shifted = -(evals - lam_min) / mu
        w = np.exp(shifted)
        sw = float(np.sum(w))
        val = -lam_min + mu * math.log(sw)
        p = w / sw
        grad_M = -(evecs * p) @ evecs.T
        grad_x = 2.0 * grad_M[free_u, free_v]
        return val, grad_x, lam_min

    best_lam = -1e9
    best_x = x.copy()

    for mu in (0.1, 0.02, 0.005, 0.001, 0.0002, 5e-5):
        f, g, lam_cur = eval_lse(x, mu)
        if lam_cur > best_lam:
            best_lam = lam_cur
            best_x = x.copy()
        if best_lam > 0.05:
            break

        history = []
        m_hist = 10
        for _ in range(300):
            gnorm = float(np.linalg.norm(g))
            if gnorm < 1e-8:
                break

            q = g.copy()
            alphas = []
            for s_i, y_i, rho_i in reversed(history):
                a = rho_i * float(np.dot(s_i, q))
                alphas.append(a)
                q = q - a * y_i
            if history:
                s_last, y_last, _ = history[-1]
                yy = float(np.dot(y_last, y_last))
                gamma = float(np.dot(s_last, y_last)) / yy if yy > 1e-30 else 1.0
                if gamma <= 0.0:
                    gamma = 1.0
            else:
                gamma = 1.0
            r = gamma * q
            for (s_i, y_i, rho_i), a in zip(history, reversed(alphas)):
                b = rho_i * float(np.dot(y_i, r))
                r = r + s_i * (a - b)
            d = -r

            gd = float(np.dot(g, d))
            if gd >= 0.0:
                history.clear()
                d = -g
                gd = float(np.dot(g, d))
                if gd >= 0.0:
                    break

            step = (
                1.0
                if history
                else min(1.0, 1.0 / max(1.0, float(np.linalg.norm(d))))
            )
            accepted = False
            for _ in range(30):
                x_new = x + step * d
                f_new, g_new, lam_new = eval_lse(x_new, mu)
                if f_new <= f + 1e-4 * step * gd:
                    accepted = True
                    break
                step *= 0.5

            if not accepted:
                if history:
                    history.clear()
                    continue
                break

            s_vec = x_new - x
            y_vec = g_new - g
            sy = float(np.dot(s_vec, y_vec))
            sn = float(np.linalg.norm(s_vec))
            yn = float(np.linalg.norm(y_vec))
            if sy > 1e-14 * sn * yn:
                if len(history) >= m_hist:
                    history.pop(0)
                history.append((s_vec, y_vec, 1.0 / sy))

            f_prev = f
            x, f, g = x_new, f_new, g_new
            if lam_new > best_lam:
                best_lam = lam_new
                best_x = x.copy()
            if best_lam > 0.05:
                break
            if abs(f_prev - f) <= 1e-13 * max(1.0, abs(f_prev)):
                break

        if best_lam > 0.05:
            break

    if best_lam <= 1e-7:
        return False, Fraction(0), best_lam

    # Round free entries to exact rationals and certify G - t*I > 0 exactly
    for denom in (10, 20, 50, 100, 250, 1000, 5000, 25000, 100000, 1000000):
        x_int = [int(round(float(v) * denom)) for v in best_x]
        M_flt = G_base.copy()
        x_flt = np.array([v / denom for v in x_int], dtype=np.float64)
        M_flt[free_u, free_v] = x_flt
        M_flt[free_v, free_u] = x_flt
        lam_rat = float(np.linalg.eigvalsh(M_flt)[0])
        if lam_rat <= 0.0:
            continue

        t = Fraction(1, max(10, int(math.ceil(2.0 / lam_rat))))
        G_rat = [[Fraction(0) for _ in range(n)] for _ in range(n)]
        for i in range(n):
            G_rat[i][i] = Fraction(1) - t
        for u, v in edge_set:
            G_rat[u][v] = Fraction(-1, 2)
            G_rat[v][u] = Fraction(-1, 2)
        for k, (u, v) in enumerate(free_pairs):
            fv = Fraction(x_int[k], denom)
            G_rat[u][v] = fv
            G_rat[v][u] = fv

        ok_pd, _, _, _ = exact_psd_check(G_rat, require_pd=True)
        if ok_pd:
            return True, t, lam_rat

    return False, Fraction(0), best_lam


# ---------------------------------------------------------------------------
# 5. Pure-Python graph helpers, exhaustive pinchability & 3-colourings
# ---------------------------------------------------------------------------
def connected_components_subset(edges, keep_nodes):
    keep_set = set(keep_nodes)
    adj = {v: [] for v in keep_nodes}
    for u, v in edges:
        if u in keep_set and v in keep_set:
            adj[u].append(v)
            adj[v].append(u)
    visited = set()
    comps = []
    for v in keep_nodes:
        if v in visited:
            continue
        comp = []
        q = deque([v])
        visited.add(v)
        while q:
            cur = q.popleft()
            comp.append(cur)
            for nb in adj[cur]:
                if nb not in visited:
                    visited.add(nb)
                    q.append(nb)
        comps.append(sorted(comp))
    return comps


def is_connected_mask(mask, adj):
    """Returns True if subgraph on bitmask has <= 1 connected component."""
    if mask == 0:
        return True
    lsb = mask & -mask
    seen = lsb
    frontier = lsb
    while frontier:
        v = (frontier & -frontier).bit_length() - 1
        frontier &= frontier - 1
        nxt = adj[v] & mask & ~seen
        seen |= nxt
        frontier |= nxt
    return seen == mask


def check_pinchability_tripartite(n, edges, colours):
    """
    Checks whether every connected subgraph on >= 3 vertices admits a
    monochromatic vertex cut (in the given proper 3-colouring).
    Because removing a colour class C_i disconnects a connected subgraph S on
    vertex set U iff it disconnects the induced subgraph H[U] (any cut of H[U]
    cuts S, and if H[U] has a monochromatic cut it is nonempty and leaves >= 2
    components), it is equivalent to check all connected induced subgraphs H[U]
    with |U| >= 3. Any U meeting >= 2 components of H - C_0 is disconnected
    upon deleting C_0; all remaining U lie inside C_0 union K_r for a single
    component K_r of H - C_0 and are checked exhaustively.
    """
    if any(colours[u] == colours[v] for u, v in edges):
        return False, "not_proper_3_colouring", 0

    A_nodes = [v for v in range(n) if colours[v] == 0]
    nonA_nodes = [v for v in range(n) if colours[v] != 0]
    comps = connected_components_subset(edges, nonA_nodes)

    total_connected_checked = 0
    for comp in comps:
        sub_nodes = A_nodes + comp
        m = len(sub_nodes)
        if m > 20:
            return False, f"component_too_large:{m}", total_connected_checked
        idx_map = {v: i for i, v in enumerate(sub_nodes)}
        adj = [0] * m
        col_masks = [0, 0, 0]
        for i, v in enumerate(sub_nodes):
            col_masks[colours[v]] |= 1 << i
        for u, v in edges:
            if u in idx_map and v in idx_map:
                iu, iv = idx_map[u], idx_map[v]
                adj[iu] |= 1 << iv
                adj[iv] |= 1 << iu

        c0, c1, c2 = col_masks
        for mask in range((1 << m) - 1, 0, -1):
            if mask.bit_count() < 3:
                continue
            if not is_connected_mask(mask, adj):
                continue
            total_connected_checked += 1
            if (
                is_connected_mask(mask & ~c0, adj)
                and is_connected_mask(mask & ~c1, adj)
                and is_connected_mask(mask & ~c2, adj)
            ):
                witness = [sub_nodes[i] for i in range(m) if (mask >> i) & 1]
                return False, f"no_monochromatic_cut:{witness}", total_connected_checked

    return True, "ok", total_connected_checked


def enumerate_3_colourings_via_cutset(n, edges, cut_nodes):
    """
    Exhaustively enumerates ALL proper 3-colourings of (n, edges) by branching
    over all 3^|cut_nodes| colourings of an independent cutset `cut_nodes` and
    independently backtracking over each connected component of G - cut_nodes.
    """
    cut_set = set(cut_nodes)
    if any(u in cut_set and v in cut_set for u, v in edges):
        raise ValueError("cut_nodes must be an independent set")

    rest_nodes = [v for v in range(n) if v not in cut_set]
    comps = connected_components_subset(edges, rest_nodes)

    adj_full = [[] for _ in range(n)]
    for u, v in edges:
        adj_full[u].append(v)
        adj_full[v].append(u)

    cut_pos = {v: i for i, v in enumerate(cut_nodes)}
    comp_specs = []
    for comp in comps:
        m = len(comp)
        idx_map = {v: i for i, v in enumerate(comp)}
        back_nbrs = [[] for _ in range(m)]
        cut_nbrs = [[] for _ in range(m)]
        for i, v in enumerate(comp):
            for nb in adj_full[v]:
                if nb in cut_pos:
                    cut_nbrs[i].append(cut_pos[nb])
                elif nb in idx_map and idx_map[nb] < i:
                    back_nbrs[i].append(idx_map[nb])
        comp_specs.append((comp, back_nbrs, cut_nbrs))

    colourings = []
    for c_cut in product((0, 1, 2), repeat=len(cut_nodes)):
        all_comp_exts = []
        feasible = True
        for comp, back_nbrs, cut_nbrs in comp_specs:
            m = len(comp)
            avail = [7] * m
            ok_comp = True
            for i in range(m):
                mask = 7
                for cp in cut_nbrs[i]:
                    mask &= ~(1 << c_cut[cp])
                if mask == 0:
                    ok_comp = False
                    break
                avail[i] = mask
            if not ok_comp:
                feasible = False
                break

            exts = []
            assign = [0] * m

            def dfs(pos):
                if pos == m:
                    exts.append(tuple(assign))
                    return
                mask = avail[pos]
                for b in back_nbrs[pos]:
                    mask &= ~(1 << assign[b])
                for c in (0, 1, 2):
                    if (mask >> c) & 1:
                        assign[pos] = c
                        dfs(pos + 1)

            dfs(0)
            if not exts:
                feasible = False
                break
            all_comp_exts.append(exts)

        if not feasible:
            continue

        for prod_ext in product(*all_comp_exts):
            col = [0] * n
            for i, v in enumerate(cut_nodes):
                col[v] = c_cut[i]
            for (comp, _, _), ext in zip(comp_specs, prod_ext):
                for v, c in zip(comp, ext):
                    col[v] = c
            col_t = tuple(col)
            assert all(col_t[u] != col_t[v] for u, v in edges)
            colourings.append(col_t)

    assert len(set(colourings)) == len(colourings)
    return colourings


# ---------------------------------------------------------------------------
# 6. Main verification driver
# ---------------------------------------------------------------------------
def main():
    t0 = time.time()
    all_main_ok = True

    # --- A. Build J and check basic graph properties ---
    n, colours, edges, points, lines, line_dirs, dir_forms = build_graph_J()
    edge_set = set(edges)

    ok_size = (n == 33) and (len(edges) == 96)
    ok_affine = (
        len(points) == 9
        and len(set(lines)) == 12
        and all(len(L) == 3 for L in lines)
        and all(
            sum(1 for L in lines if p1 in L and p2 in L) == 1
            for p1, p2 in combinations(points, 2)
        )
    )
    ok_tripartite = all(colours[u] != colours[v] for u, v in edges)

    adj_np = np.zeros((n, n), dtype=np.int64)
    for u, v in edges:
        adj_np[u, v] = 1
        adj_np[v, u] = 1
    tri_trace = int(np.trace(adj_np @ adj_np @ adj_np))
    tri_brute = sum(
        1
        for a, b, c in combinations(range(n), 3)
        if adj_np[a, b] and adj_np[b, c] and adj_np[a, c]
    )
    ok_triangle_free = (tri_trace == 0) and (tri_brute == 0)

    # Check J is an induced subgraph of G_9 (GHIM Section 4.1)
    g9_edges = set()
    pt_index = {p: i for i, p in enumerate(points)}
    line_sets = [frozenset(pt_index[p] for p in L) for L in lines]
    for i in range(9):
        for l_idx, S in enumerate(line_sets):
            if i in S:
                g9_edges.add((i, 9 + l_idx))
                g9_edges.add((i, 21 + l_idx))
    for l1 in range(12):
        for l2 in range(12):
            if line_sets[l1].isdisjoint(line_sets[l2]):
                g9_edges.add((9 + l1, 21 + l2))
    ok_g9_embed = (g9_edges == edge_set)

    print(
        f"[A] J basic: n={n}, |E|={len(edges)}, affine={ok_affine}, "
        f"tripartite={ok_tripartite}, triangles={tri_brute}, in_G9={ok_g9_embed}"
    )
    all_main_ok &= ok_size and ok_affine and ok_tripartite and ok_triangle_free and ok_g9_embed

    # --- B. Four pieces, intersections, GHIM 2.7/2.9 recipe, GL(2,3) isomorphisms ---
    A_set = set(range(9))
    piece_verts = []
    piece_edges = []
    for d in range(4):
        b_d = [9 + l for l in range(12) if line_dirs[l] == d]
        c_d = [21 + l for l in range(12) if line_dirs[l] == d]
        v_d = A_set | set(b_d) | set(c_d)
        e_d = {(u, v) for u, v in edges if u in v_d and v in v_d}
        piece_verts.append(v_d)
        piece_edges.append(e_d)

    ok_piece_sizes = all(
        len(v_d) == 15 and len(e_d) == 24
        for v_d, e_d in zip(piece_verts, piece_edges)
    )
    ok_piece_meet = all(
        (piece_verts[i] & piece_verts[j]) == A_set
        and len(piece_verts[i] & piece_verts[j]) == 9
        and all(colours[v] == 0 for v in (piece_verts[i] & piece_verts[j]))
        for i, j in combinations(range(4), 2)
    )
    ok_edge_partition = (
        all(piece_edges[i].isdisjoint(piece_edges[j]) for i, j in combinations(range(4), 2))
        and (set().union(*piece_edges) == edge_set)
    )

    # Verify GHIM Thm 2.7 + Thm 2.9 constructive recipe reproduces each piece identically
    ok_ghim_recipe = True
    for d in range(4):
        b_d = [9 + l for l in range(12) if line_dirs[l] == d]
        c_d = [21 + l for l in range(12) if line_dirs[l] == d]
        constructed = set()
        for b in b_d:
            for c in c_d:
                constructed.add((min(b, c), max(b, c)))
        for idx in range(3):
            b_v, c_v = b_d[idx], c_d[idx]
            l_idx = b_v - 9
            assert (b_v, c_v) in constructed
            constructed.remove((b_v, c_v))
            for p in lines[l_idx]:
                a_v = pt_index[p]
                constructed.add((a_v, b_v))
                constructed.add((a_v, c_v))
        if constructed != piece_edges[d]:
            ok_ghim_recipe = False

    # Verify GL(2,3) colour-preserving automorphisms act 2-transitively on the 4 directions
    gl23 = [
        ((a, b), (c, d_val))
        for a, b, c, d_val in product(range(3), repeat=4)
        if (a * d_val - b * c) % 3 != 0
    ]
    line_to_idx = {L: idx for idx, L in enumerate(lines)}

    dir_maps_seen = []
    for (a, b), (c, d_val) in gl23:
        p_map = {
            i: pt_index[((a * x + b * y) % 3, (c * x + d_val * y) % 3)]
            for i, (x, y) in enumerate(points)
        }
        l_map = {}
        dir_map = {}
        for l_idx, L in enumerate(lines):
            img_L = frozenset(
                ((a * x + b * y) % 3, (c * x + d_val * y) % 3) for (x, y) in L
            )
            img_idx = line_to_idx[img_L]
            l_map[l_idx] = img_idx
            dir_map[line_dirs[l_idx]] = line_dirs[img_idx]
        v_map = {i: p_map[i] for i in range(9)}
        for l_idx in range(12):
            v_map[9 + l_idx] = 9 + l_map[l_idx]
            v_map[21 + l_idx] = 21 + l_map[l_idx]
        assert len(set(v_map.values())) == 33
        assert all(colours[v_map[v]] == colours[v] for v in range(33))
        assert {
            (min(v_map[u], v_map[v]), max(v_map[u], v_map[v])) for u, v in edges
        } == edge_set
        dir_maps_seen.append(dir_map)

    ok_2trans = all(
        any({dm[d1], dm[d2]} == {e1, e2} for dm in dir_maps_seen)
        for d1, d2 in combinations(range(4), 2)
        for e1, e2 in combinations(range(4), 2)
    )

    print(
        f"[B] Pieces: sizes={ok_piece_sizes}, meet_in_9_colour0={ok_piece_meet}, "
        f"edge_partition={ok_edge_partition}, ghim_recipe={ok_ghim_recipe}, "
        f"|GL(2,3)|={len(gl23)}, pairs_iso={ok_2trans}"
    )
    all_main_ok &= (
        ok_piece_sizes
        and ok_piece_meet
        and ok_edge_partition
        and ok_ghim_recipe
        and ok_2trans
    )

    # --- C. Exhaustive pinchability check on J ---
    ok_pinchable, pinch_reason, n_conn_checked = check_pinchability_tripartite(
        n, edges, colours
    )
    print(
        f"[C] Pinchability of J: {ok_pinchable} ({pinch_reason}, "
        f"checked {n_conn_checked} connected subgraphs)"
    )
    all_main_ok &= ok_pinchable

    # --- D. Paper's matrix K and exact rational Z = S K S (scaled by 72) ---
    M_inc = np.zeros((9, 12), dtype=np.float64)
    for i, p in enumerate(points):
        for l_idx, L in enumerate(lines):
            if p in L:
                M_inc[i, l_idx] = 1.0
    D_disj = np.zeros((12, 12), dtype=np.float64)
    for l1 in range(12):
        for l2 in range(12):
            if lines[l1].isdisjoint(lines[l2]):
                D_disj[l1, l2] = 1.0

    P_blk = M_inc / math.sqrt(12.0)
    Q_blk = D_disj / 2.0
    K_num = np.block([
        [np.eye(9), P_blk, P_blk],
        [P_blk.T, np.eye(12), Q_blk],
        [P_blk.T, Q_blk, np.eye(12)],
    ])
    k_min_eval = float(np.linalg.eigvalsh(K_num)[0])

    S_diag = np.array(
        [1.0 / 3.0] * 9 + [1.0 / math.sqrt(12.0)] * 24, dtype=np.float64
    )
    Z_num = (S_diag[:, None] * K_num) * S_diag[None, :]

    # Exact integer matrix M_Z = 72 * Z
    M_Z = [[0 for _ in range(n)] for _ in range(n)]
    for i in range(9):
        M_Z[i][i] = 8
    for i in range(9, 33):
        M_Z[i][i] = 6
    for i, p in enumerate(points):
        for l_idx, L in enumerate(lines):
            if p in L:
                M_Z[i][9 + l_idx] = 2
                M_Z[9 + l_idx][i] = 2
                M_Z[i][21 + l_idx] = 2
                M_Z[21 + l_idx][i] = 2
    for l1 in range(12):
        for l2 in range(12):
            if lines[l1].isdisjoint(lines[l2]):
                M_Z[9 + l1][21 + l2] = 3
                M_Z[21 + l2][9 + l1] = 3

    max_diff_Z = float(np.max(np.abs(72.0 * Z_num - np.array(M_Z, dtype=np.float64))))
    ok_Z_matches_K = max_diff_Z < 1e-13

    ok_cert_J, cert_reason, cert_info = verify_theta3_certificate(n, edges, M_Z)

    # Cross-check: dual solver must NOT certify q(J) < 3
    dual_J_lt3, _, dual_J_lam = certify_theta_lt_3(n, edges, colours)
    ok_dual_J_consistent = not dual_J_lt3

    print(
        f"[D] Certificate Z for J: matches_SKS={ok_Z_matches_K} (err={max_diff_Z:.2e}), "
        f"K_min_eval={k_min_eval:.2e}, exact_cert={ok_cert_J} ({cert_info}), "
        f"dual_J_lt3={dual_J_lt3} (best_lam={dual_J_lam:.2e})"
    )
    all_main_ok &= ok_Z_matches_K and ok_cert_J and ok_dual_J_consistent

    # --- E. Exhaustive enumeration of ALL proper 3-colourings + exact stress Omega ---
    colourings = enumerate_3_colourings_via_cutset(n, edges, list(range(9)))
    ok_all_cols_found = len(colourings) > 0
    ok_stress_all = True
    x_test = [(7 * i + 3) % 11 for i in range(n)]

    for col in colourings:
        d = [1 if c == 0 else (-2 if c == 1 else 1) for c in col]
        Omega = [[d[i] * M_Z[i][j] * d[j] for j in range(n)] for i in range(n)]
        if sum(Omega[i][i] for i in range(n)) <= 0:
            ok_stress_all = False
            break
        if any(
            Omega[i][j] != 0
            for i in range(n)
            for j in range(i + 1, n)
            if (i, j) not in edge_set
        ):
            ok_stress_all = False
            break
        if any(sum(Omega[i][j] for j in range(n)) != 0 for i in range(n)):
            ok_stress_all = False
            break
        if any(sum(Omega[i][j] * col[j] for j in range(n)) != 0 for i in range(n)):
            ok_stress_all = False
            break
        ok_om_psd, _, om_rank, _ = exact_psd_check(Omega, require_pd=False)
        if not ok_om_psd or om_rank != cert_info["rank"]:
            ok_stress_all = False
            break
        lhs_t = sum(
            Omega[i][j] * x_test[i] * x_test[j] for i in range(n) for j in range(n)
        )
        rhs_t = -sum(Omega[u][v] * (x_test[u] - x_test[v]) ** 2 for u, v in edges)
        rhs_p = -sum(Omega[u][v] * (col[u] - col[v]) ** 2 for u, v in edges)
        if lhs_t != rhs_t or rhs_p != 0:
            ok_stress_all = False
            break

    print(
        f"[E] Proper 3-colourings of J: count={len(colourings)}, "
        f"all_stress_exact_ok={ok_stress_all}"
    )
    all_main_ok &= ok_all_cols_found and ok_stress_all

    # --- F. Finite Behrend / Ruzsa-Szemeredi host + blow-up check (a=3, m=4, l=5) ---
    a_beh, m_beh = 3, 4
    by_r2 = {}
    for vec in product(range(1, m_beh + 1), repeat=a_beh):
        r2 = sum(c * c for c in vec)
        by_r2.setdefault(r2, []).append(vec)
    R2, S_sphere = max(by_r2.items(), key=lambda kv: len(kv[1]))
    ok_sphere_bound = len(S_sphere) >= (m_beh ** a_beh) / (a_beh * m_beh * m_beh + 1)

    seen_host_edges = set()
    ok_edge_disjoint = True
    ok_edge_dist = True
    n_tris = 0
    for x_vec in product(range(1, m_beh + 1), repeat=a_beh):
        for s_vec in S_sphere:
            v0 = (0, x_vec)
            v1 = (1, tuple(x_vec[k] + s_vec[k] for k in range(a_beh)))
            v2 = (2, tuple(x_vec[k] + 2 * s_vec[k] for k in range(a_beh)))
            for u, v in ((v0, v1), (v1, v2), (v0, v2)):
                if (u, v) in seen_host_edges:
                    ok_edge_disjoint = False
                seen_host_edges.add((u, v))
                dist2 = sum((u[1][k] - v[1][k]) ** 2 for k in range(a_beh))
                if dist2 != R2 * (u[0] - v[0]) ** 2:
                    ok_edge_dist = False
            n_tris += 1

    l_blow = 5
    blow_edges = set()
    ok_blowup = True
    for i_c in range(l_blow):
        for j_c in range(l_blow):
            k_c = (i_c + j_c) % l_blow
            for e in (((0, i_c), (1, j_c)), ((1, j_c), (2, k_c)), ((0, i_c), (2, k_c))):
                if e in blow_edges:
                    ok_blowup = False
                blow_edges.add(e)
    ok_blowup &= len(blow_edges) == 3 * l_blow * l_blow

    print(
        f"[F] Finite Behrend host (a={a_beh}, m={m_beh}): |S|={len(S_sphere)} (R^2={R2}), "
        f"bound={ok_sphere_bound}, packed_tris={n_tris}, edge_disjoint={ok_edge_disjoint}, "
        f"dist_law={ok_edge_dist}, blowup_l{l_blow}={ok_blowup}"
    )
    all_main_ok &= ok_sphere_bound and ok_edge_disjoint and ok_edge_dist and ok_blowup

    # -----------------------------------------------------------------------
    # G. NEGATIVE CONTROLS (all 6 must be REJECTED by the same verifiers)
    # -----------------------------------------------------------------------
    # Control 1a: Shifted certificate (scale off-diagonals of M_Z by 101/100)
    M_Z_shifted = [
        [
            Fraction(M_Z[i][j]) if i == j else Fraction(M_Z[i][j] * 101, 100)
            for j in range(n)
        ]
        for i in range(n)
    ]
    c1a_accepted, c1a_reason, _ = verify_theta3_certificate(n, edges, M_Z_shifted)

    # Control 1b: Corrupted support (nonzero entry on a non-edge of J)
    M_Z_nonedge = [[Fraction(M_Z[i][j]) for j in range(n)] for i in range(n)]
    M_Z_nonedge[0][1] = Fraction(1, 10)
    M_Z_nonedge[1][0] = Fraction(1, 10)
    c1b_accepted, c1b_reason, _ = verify_theta3_certificate(n, edges, M_Z_nonedge)

    # Control 2: Shifted graph = only 3 directions H_{012} (27 vertices)
    sub27_nodes = sorted(piece_verts[0] | piece_verts[1] | piece_verts[2])
    sub27_map = {v: i for i, v in enumerate(sub27_nodes)}
    sub27_edges = [
        (sub27_map[u], sub27_map[v])
        for u, v in edges
        if u in sub27_map and v in sub27_map
    ]
    sub27_cols = [colours[v] for v in sub27_nodes]
    M_3dir = [[Fraction(0) for _ in range(27)] for _ in range(27)]
    for i in range(27):
        M_3dir[i][i] = Fraction(1, 27)
    for u, v in sub27_edges:
        cu, cv = sub27_cols[u], sub27_cols[v]
        w_val = Fraction(1, 81) if (cu == 0 or cv == 0) else Fraction(1, 54)
        M_3dir[u][v] = w_val
        M_3dir[v][u] = w_val
    c2_primal_acc, c2_primal_reason, _ = verify_theta3_certificate(
        27, sub27_edges, M_3dir
    )
    c2_dual_lt3, c2_t, c2_lam = certify_theta_lt_3(27, sub27_edges, sub27_cols)
    c2_rejected = (not c2_primal_acc) and c2_dual_lt3

    # Control 3: Shifted graph = J minus 1 point vertex a_0 (32 vertices, |A'|=8 < 9)
    sub32_nodes = [v for v in range(n) if v != 0]
    sub32_map = {v: i for i, v in enumerate(sub32_nodes)}
    sub32_edges = [
        (sub32_map[u], sub32_map[v])
        for u, v in edges
        if u in sub32_map and v in sub32_map
    ]
    sub32_cols = [colours[v] for v in sub32_nodes]
    c3_dual_lt3, c3_t, c3_lam = certify_theta_lt_3(32, sub32_edges, sub32_cols)
    c3_rejected = c3_dual_lt3

    # Control 4: Corrupted graph = J plus diagonal edge (b_0, c_0)
    corrupt_edges = sorted(edges + [(9, 21)])
    corrupt_adj = adj_np.copy()
    corrupt_adj[9, 21] = 1
    corrupt_adj[21, 9] = 1
    c4_tris = int(np.trace(corrupt_adj @ corrupt_adj @ corrupt_adj)) // 6
    c4_pinch_ok, c4_pinch_reason, _ = check_pinchability_tripartite(
        n, corrupt_edges, colours
    )
    c4_rejected = (c4_tris > 0) and (not c4_pinch_ok)

    # Control 5: Triangle-free tripartite non-pinchable 15-vertex graph on Z_5 x {0,1,2}
    # Edges: a_i~b_{i+0,1}, b_i~c_{i+0,1}, c_i~a_{i+1,2} (mod 5); {0,1}+{0,1}+{1,2}={1,2,3,4}
    c5_cols = [0] * 5 + [1] * 5 + [2] * 5
    c5_edges = []
    for i in range(5):
        c5_edges.append((i, 5 + i))
        c5_edges.append((i, 5 + (i + 1) % 5))
        c5_edges.append((5 + i, 10 + i))
        c5_edges.append((5 + i, 10 + (i + 1) % 5))
        c5_edges.append(((i + 1) % 5, 10 + i))
        c5_edges.append(((i + 2) % 5, 10 + i))
    c5_edges = sorted((min(u, v), max(u, v)) for u, v in c5_edges)
    c5_adj = np.zeros((15, 15), dtype=np.int64)
    for u, v in c5_edges:
        c5_adj[u, v] = 1
        c5_adj[v, u] = 1
    c5_tris = int(np.trace(c5_adj @ c5_adj @ c5_adj)) // 6
    c5_pinch_ok, c5_pinch_reason, _ = check_pinchability_tripartite(
        15, c5_edges, c5_cols
    )
    c5_rejected = (c5_tris == 0) and (not c5_pinch_ok)

    all_controls_rejected = (
        (not c1a_accepted)
        and (not c1b_accepted)
        and c2_rejected
        and c3_rejected
        and c4_rejected
        and c5_rejected
    )

    print(
        f"[G] Negative controls: "
        f"C1a(shifted_Z)={'REJECTED' if not c1a_accepted else 'ACCEPTED'}({c1a_reason}), "
        f"C1b(nonedge_Z)={'REJECTED' if not c1b_accepted else 'ACCEPTED'}({c1b_reason}), "
        f"C2(3_dirs_27v)={'REJECTED' if c2_rejected else 'ACCEPTED'}(primal={c2_primal_reason}, q<3-2*{c2_t}), "
        f"C3(J_minus_pt_32v)={'REJECTED' if c3_rejected else 'ACCEPTED'}(q<3-2*{c3_t}), "
        f"C4(J+edge)={'REJECTED' if c4_rejected else 'ACCEPTED'}(tris={c4_tris}, pinch={c4_pinch_reason}), "
        f"C5(tf_nonpinch_15v)={'REJECTED' if c5_rejected else 'ACCEPTED'}(tris={c5_tris}, pinch={c5_pinch_reason})"
    )

    elapsed = time.time() - t0
    result_str = "HOLDS" if all_main_ok else "FAILS"
    control_str = "REJECTED" if all_controls_rejected else "ACCEPTED"

    summary = {
        "result": result_str,
        "checked": (
            "33-vertex graph J from AG(2,3): tripartiteness (9,12,12), triangle-freeness (0 triangles), "
            "induced embedding in G_9, 4-piece decomposition meeting pairwise in 9 colour-0 vertices, "
            "GHIM Thm 2.7/2.9 recipe for each piece, GL(2,3) colour-isomorphisms of all pieces and all 6 pairs, "
            "exhaustive pinchability over all connected subgraphs of order>=3, exact rational LDL^T PSD check "
            "of Z=SKS (tr=3, sum=9, q(J)=3), exhaustive enumeration of all proper 3-colourings with exact "
            "stress matrices Omega=DZD, finite Behrend/Ruzsa-Szemeredi host (a=3,m=4) and blow-up (l=5), "
            "and 6 negative controls including exact rational dual proofs q<3 for 3 directions (27v) and J-a0 (32v)"
        ),
        "not_checked": (
            "Asymptotic n->infinity limit in the Behrend/Ruzsa-Szemeredi host proof of non-abundance and "
            "external cited theorems GHIM Theorems 2.7 and 2.9 establishing asymptotic abundance of each piece"
        ),
        "control": control_str,
        "numbers": (
            f"|V(J)|={n}, |E(J)|={len(edges)}, triangles={tri_brute}, pieces=4x15v(24e), shared=9, "
            f"proper_3_colourings={len(colourings)}, rank(Z)={cert_info.get('rank')}, "
            f"tr(72Z)={cert_info.get('trace')}, sum(72Z)={cert_info.get('entry_sum')}, "
            f"pinch_connected_checked={n_conn_checked}, "
            f"q(3_dirs)<3-{2*c2_t} ({float(3-2*c2_t):.6f}), "
            f"q(J-a0)<3-{2*c3_t} ({float(3-2*c3_t):.6f}), elapsed={elapsed:.2f}s"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
