from collections import deque
from fractions import Fraction
import json
import math
import numpy as np
from scipy.linalg import expm
from scipy.optimize import linprog, minimize

VERTICES = [
    "A_0",
    "A_1",
    "B_0",
    "B_1",
    "z_00",
    "z_01",
    "z_10",
    "c",
    "z_b",
    "z_a",
]
IDX = {name: index for index, name in enumerate(VERTICES)}

G2_EDGE_NAMES = [
    ("A_1", "B_0"),
    ("B_0", "A_0"),
    ("A_0", "B_1"),
    ("B_1", "c"),
    ("c", "A_1"),
    ("A_1", "B_1"),
    ("z_10", "A_1"),
    ("z_10", "B_0"),
    ("z_00", "A_0"),
    ("z_00", "B_0"),
    ("z_01", "A_0"),
    ("z_01", "B_1"),
    ("z_b", "B_1"),
    ("z_b", "c"),
    ("z_a", "c"),
    ("z_a", "A_1"),
]
G2_EDGES = [(IDX[u], IDX[v]) for u, v in G2_EDGE_NAMES]


def build_adj(num_vertices, edges):
    adj = [set() for _ in range(num_vertices)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def is_bipartite(subset_set, adj):
    color = {}
    for start in subset_set:
        if start in color:
            continue
        color[start] = 0
        queue = deque([start])
        while queue:
            node = queue.popleft()
            next_color = 1 - color[node]
            for nbr in adj[node]:
                if nbr not in subset_set:
                    continue
                if nbr not in color:
                    color[nbr] = next_color
                    queue.append(nbr)
                elif color[nbr] != next_color:
                    return False
    return True


def compute_alpha_two(num_vertices, adj):
    all_nodes = set(range(num_vertices))
    best_single = 0
    best_both = 0
    witness_single = []
    witness_both = []
    for mask in range(1 << num_vertices):
        subset_set = {v for v in range(num_vertices) if (mask >> v) & 1}
        size = len(subset_set)
        if size <= best_both and size <= best_single:
            continue
        if is_bipartite(subset_set, adj):
            if size > best_single:
                best_single = size
                witness_single = sorted(subset_set)
            if size > best_both and is_bipartite(all_nodes - subset_set, adj):
                best_both = size
                witness_both = sorted(subset_set)
    return best_single, best_both, witness_single, witness_both


def clique_number(subset_set, adj):
    nodes = sorted(subset_set)
    best = 0

    def backtrack(clique_size, candidates):
        nonlocal best
        if clique_size + len(candidates) <= best:
            return
        if not candidates:
            if clique_size > best:
                best = clique_size
            return
        first = candidates[0]
        rest = candidates[1:]
        nbrs = adj[first]
        backtrack(clique_size + 1, [node for node in rest if node in nbrs])
        backtrack(clique_size, rest)

    backtrack(0, nodes)
    return best


def is_k_colorable(subset_set, adj, num_colors):
    if not subset_set:
        return True
    if num_colors <= 0:
        return False
    nodes = sorted(subset_set, key=lambda v: -len(adj[v] & subset_set))
    coloring = {}

    def backtrack(pos):
        if pos == len(nodes):
            return True
        node = nodes[pos]
        used = {coloring[nbr] for nbr in adj[node] if nbr in coloring}
        for col in range(num_colors):
            if col not in used:
                coloring[node] = col
                if backtrack(pos + 1):
                    return True
                del coloring[node]
        return False

    return backtrack(0)


def check_perfect(num_vertices, adj):
    max_omega = 0
    for mask in range(1, 1 << num_vertices):
        subset_set = {v for v in range(num_vertices) if (mask >> v) & 1}
        omega = clique_number(subset_set, adj)
        if omega > max_omega:
            max_omega = omega
        if not is_k_colorable(subset_set, adj, omega):
            return False, max_omega
        if is_k_colorable(subset_set, adj, omega - 1):
            return False, max_omega
    return True, max_omega


def find_maximal_cliques(num_vertices, adj):
    maximal = []

    def bron_kerbosch(current, candidates, excluded):
        if not candidates and not excluded:
            maximal.append(sorted(current))
            return
        pivot_pool = candidates | excluded
        pivot = max(pivot_pool, key=lambda v: len(adj[v] & candidates))
        for vertex in list(candidates - adj[pivot]):
            bron_kerbosch(
                current | {vertex},
                candidates & adj[vertex],
                excluded & adj[vertex],
            )
            candidates = candidates - {vertex}
            excluded = excluded | {vertex}

    bron_kerbosch(set(), set(range(num_vertices)), set())
    return maximal


def compute_theta_two_lp(num_vertices, adj):
    cliques = find_maximal_cliques(num_vertices, adj)
    a_ub = np.zeros((len(cliques), num_vertices), dtype=float)
    for row_idx, clique in enumerate(cliques):
        for vertex in clique:
            a_ub[row_idx, vertex] = 1.0
    b_ub = np.full(len(cliques), 2.0, dtype=float)
    c_obj = -np.ones(num_vertices, dtype=float)
    res = linprog(c_obj, A_ub=a_ub, b_ub=b_ub, bounds=(0.0, 1.0), method="highs")
    return res.success, -float(res.fun), len(cliques)


def exact_matrix_rank(matrix):
    num_rows = len(matrix)
    num_cols = len(matrix[0]) if num_rows > 0 else 0
    work = [list(row) for row in matrix]
    rank = 0
    for col in range(num_cols):
        pivot_row = None
        for row in range(rank, num_rows):
            if work[row][col] != 0:
                pivot_row = row
                break
        if pivot_row is None:
            continue
        work[rank], work[pivot_row] = work[pivot_row], work[rank]
        pivot_val = work[rank][col]
        for row in range(rank + 1, num_rows):
            if work[row][col] != 0:
                factor = work[row][col] / pivot_val
                for col_idx in range(col, num_cols):
                    work[row][col_idx] -= factor * work[rank][col_idx]
        rank += 1
        if rank == num_rows:
            break
    return rank


def verify_rational_witness(num_vertices, edges, vectors, proj_matrix, expected_rank=2):
    dim = len(proj_matrix)
    if len(vectors) != num_vertices:
        return False, {"reason": "vertex_count_mismatch"}
    for row in proj_matrix:
        if len(row) != dim:
            return False, {"reason": "projection_not_square"}
    for vec in vectors:
        if len(vec) != dim:
            return False, {"reason": "vector_dim_mismatch"}

    for row in range(dim):
        for col in range(dim):
            if proj_matrix[row][col] != proj_matrix[col][row]:
                return False, {"reason": "projection_not_symmetric"}
            sq_entry = sum(
                proj_matrix[row][mid] * proj_matrix[mid][col] for mid in range(dim)
            )
            if sq_entry != proj_matrix[row][col]:
                return False, {"reason": "projection_not_idempotent"}

    trace_val = sum((proj_matrix[idx][idx] for idx in range(dim)), Fraction(0))
    rank_val = exact_matrix_rank(proj_matrix)
    if trace_val != Fraction(expected_rank) or rank_val != expected_rank:
        return False, {"reason": "projection_wrong_rank"}

    norm_sq = []
    for vec in vectors:
        val = sum((coord * coord for coord in vec), Fraction(0))
        if val <= 0:
            return False, {"reason": "zero_vector"}
        norm_sq.append(val)

    for u, v in edges:
        dot_uv = sum(
            (vectors[u][coord] * vectors[v][coord] for coord in range(dim)),
            Fraction(0),
        )
        if dot_uv != 0:
            return False, {"reason": "orthogonality_failed", "bad_edge": (u, v)}

    captures = []
    for idx, vec in enumerate(vectors):
        proj_vec = [
            sum((proj_matrix[row][col] * vec[col] for col in range(dim)), Fraction(0))
            for row in range(dim)
        ]
        quad = sum((vec[row] * proj_vec[row] for row in range(dim)), Fraction(0))
        cap = quad / norm_sq[idx]
        if cap < 0 or cap > 1:
            return False, {"reason": "capture_out_of_range"}
        captures.append(cap)

    total = sum(captures, Fraction(0))
    return True, {
        "captures": captures,
        "total": total,
        "dim": dim,
        "rank": rank_val,
    }


def check_claim(num_vertices, edges, vectors, proj_matrix, alpha_limit, capture_threshold):
    adj = build_adj(num_vertices, edges)
    alpha_two, alpha_two_both, witness_single, witness_both = compute_alpha_two(
        num_vertices, adj
    )
    if alpha_two > alpha_limit:
        return False, {
            "reason": "alpha_two_exceeded",
            "alpha_two": alpha_two,
            "witness_single": witness_single,
        }

    witness_ok, witness_info = verify_rational_witness(
        num_vertices, edges, vectors, proj_matrix, expected_rank=2
    )
    if not witness_ok:
        return False, witness_info

    if not (witness_info["total"] > capture_threshold):
        return False, {
            "reason": "capture_below_threshold",
            "total": witness_info["total"],
            "threshold": capture_threshold,
        }

    return True, {
        "alpha_two": alpha_two,
        "alpha_two_both": alpha_two_both,
        "witness_both": witness_both,
        "captures": witness_info["captures"],
        "total": witness_info["total"],
    }


def build_theorem_ten_witness():
    gamma = Fraction(2623, 2785)
    sigma = Fraction(936, 2785)
    if gamma * gamma + sigma * sigma != Fraction(1):
        raise ValueError("Expected unit Pythagorean angle")

    def quarter_turn(vec_two):
        return (-vec_two[1], vec_two[0])

    vec_a0 = (Fraction(1), Fraction(0))
    vec_a1 = (gamma * gamma - sigma * sigma, Fraction(2) * gamma * sigma)
    vec_b0 = (gamma, sigma)
    vec_b1 = (gamma, -sigma)

    j_a0 = quarter_turn(vec_a0)
    j_a1 = quarter_turn(vec_a1)
    j_b0 = quarter_turn(vec_b0)
    j_b1 = quarter_turn(vec_b1)

    zero = Fraction(0)
    u_a0 = [vec_a0[0], vec_a0[1], zero, zero]
    u_a1 = [vec_a1[0], vec_a1[1], zero, zero]
    u_b0 = [zero, zero, vec_b0[0], vec_b0[1]]
    u_b1 = [zero, zero, vec_b1[0], vec_b1[1]]

    u_z00 = [j_a0[0], j_a0[1], j_b0[0], j_b0[1]]
    u_z01 = [j_a0[0], j_a0[1], j_b1[0], j_b1[1]]
    u_z10 = [j_a1[0], j_a1[1], j_b0[0], j_b0[1]]

    x_vec = [j_a1[0], j_a1[1], zero, zero]
    y_vec = [zero, zero, j_b1[0], j_b1[1]]
    u_c = [x_vec[idx] + y_vec[idx] for idx in range(4)]

    diff_xy = [x_vec[idx] - y_vec[idx] for idx in range(4)]
    u_zb = [Fraction(15) * u_a1[idx] - Fraction(7) * diff_xy[idx] for idx in range(4)]
    u_za = [Fraction(15) * u_b1[idx] - Fraction(7) * diff_xy[idx] for idx in range(4)]

    vectors = [u_a0, u_a1, u_b0, u_b1, u_z00, u_z01, u_z10, u_c, u_zb, u_za]
    half = Fraction(1, 2)
    proj = [
        [half, zero, half, zero],
        [zero, half, zero, half],
        [half, zero, half, zero],
        [zero, half, zero, half],
    ]
    return vectors, proj


def build_small_integer_witness():
    rows = [
        [1, 0, 0, 0],
        [3, 4, 0, 0],
        [0, 0, 12, 5],
        [0, 0, 12, -5],
        [0, 13, -5, 12],
        [0, 13, 5, 12],
        [-52, 39, -25, 60],
        [-52, 39, 25, 60],
        [130, 65, 25, 60],
        [52, -39, 145, 10],
    ]
    vectors = [[Fraction(entry) for entry in row] for row in rows]
    half = Fraction(1, 2)
    zero = Fraction(0)
    proj = [
        [half, zero, half, zero],
        [zero, half, zero, half],
        [half, zero, half, zero],
        [zero, half, zero, half],
    ]
    return vectors, proj


def opt_poly(s_val):
    return (3 - 4 * s_val) ** 2 * ((1 - 4 * s_val) ** 2 * (1 - s_val) - s_val) - 1


def skew_to_proj(angles_six):
    ang0, ang1, ang2, ang3, ang4, ang5 = angles_six
    skew = np.array(
        [
            [0.0, ang0, ang1, ang2],
            [-ang0, 0.0, ang3, ang4],
            [-ang1, -ang3, 0.0, ang5],
            [-ang2, -ang4, -ang5, 0.0],
        ],
        dtype=float,
    )
    rot = expm(skew)
    basis = rot[:, :2]
    return basis @ basis.T


def rim_and_tips_from_params(params):
    alpha_one, beta_one, psi = params[0], params[1], params[2]
    skew_angles = params[3:9]

    a_zero = np.array([1.0, 0.0, 0.0, 0.0], dtype=float)
    a_one = np.array([math.cos(alpha_one), math.sin(alpha_one), 0.0, 0.0], dtype=float)
    b_zero = np.array([0.0, 0.0, 1.0, 0.0], dtype=float)
    b_one = np.array([0.0, 0.0, math.cos(beta_one), math.sin(beta_one)], dtype=float)

    j_a_one = np.array([-math.sin(alpha_one), math.cos(alpha_one), 0.0, 0.0], dtype=float)
    j_b_one = np.array([0.0, 0.0, -math.sin(beta_one), math.cos(beta_one)], dtype=float)
    c_vec = math.cos(psi) * j_a_one + math.sin(psi) * j_b_one

    proj = skew_to_proj(skew_angles)

    def best_tip(u_vec, v_vec):
        mat_uv = np.vstack([u_vec, v_vec])
        _, _, vt = np.linalg.svd(mat_uv, full_matrices=True)
        null_basis = vt[2:, :].T
        comp = null_basis.T @ proj @ null_basis
        _, evecs = np.linalg.eigh(comp)
        return null_basis @ evecs[:, 1]

    z_00 = best_tip(a_zero, b_zero)
    z_01 = best_tip(a_zero, b_one)
    z_10 = best_tip(a_one, b_zero)
    z_b = best_tip(b_one, c_vec)
    z_a = best_tip(c_vec, a_one)

    vectors = [a_zero, a_one, b_zero, b_one, z_00, z_01, z_10, c_vec, z_b, z_a]
    total = sum(float(vec @ proj @ vec) for vec in vectors)
    return total, vectors, proj


def verify_float_witness(edges, vectors, proj, tol=1e-10):
    if proj.shape != (4, 4):
        return False, 0.0
    if np.max(np.abs(proj - proj.T)) > tol:
        return False, 0.0
    if np.max(np.abs(proj @ proj - proj)) > tol:
        return False, 0.0
    if abs(float(np.trace(proj)) - 2.0) > tol:
        return False, 0.0
    evals = np.linalg.eigvalsh(proj)
    if np.max(np.abs(evals - np.array([0.0, 0.0, 1.0, 1.0]))) > tol:
        return False, 0.0
    for vec in vectors:
        if abs(float(np.linalg.norm(vec)) - 1.0) > tol:
            return False, 0.0
    for u, v in edges:
        if abs(float(np.dot(vectors[u], vectors[v]))) > tol:
            return False, 0.0
    total = sum(float(vec @ proj @ vec) for vec in vectors)
    return True, total


def run_independent_optimization(edges, num_starts=14):
    rng = np.random.default_rng(20261228)

    def neg_objective(params):
        total, _, _ = rim_and_tips_from_params(params)
        return -total

    best_params = None
    best_val = -1.0
    for _ in range(num_starts):
        init = rng.uniform(-math.pi, math.pi, size=9)
        res = minimize(neg_objective, init, method="BFGS", options={"gtol": 1e-9, "maxiter": 400})
        val = -float(res.fun)
        if val > best_val:
            best_val = val
            best_params = res.x

    polished = minimize(
        neg_objective,
        best_params,
        method="Nelder-Mead",
        options={"xatol": 1e-12, "fatol": 1e-12, "maxiter": 6000},
    )
    if -float(polished.fun) > best_val:
        best_params = polished.x

    _, best_vecs, best_proj = rim_and_tips_from_params(best_params)
    return verify_float_witness(edges, best_vecs, best_proj)


def main():
    adj = build_adj(len(VERTICES), G2_EDGES)

    # 1. Exhaustive perfectness check
    perfect_ok, omega_val = check_perfect(len(VERTICES), adj)

    # 2. Main claim check using exact rational witness from Theorem 3
    thm_vecs, thm_proj = build_theorem_ten_witness()
    threshold = Fraction(7071, 1000)
    main_ok, main_info = check_claim(
        len(VERTICES), G2_EDGES, thm_vecs, thm_proj, alpha_limit=7, capture_threshold=threshold
    )

    expected_delta = Fraction(29159056934, 410420645875)
    exact_delta_match = main_ok and (main_info["total"] == Fraction(7) + expected_delta)
    exact_alpha_match = main_ok and (main_info["alpha_two"] == 7) and (main_info["alpha_two_both"] == 7)

    # Check the paper's shaded 7-vertex set and complement explicitly
    shaded_set = {IDX[name] for name in ["A_1", "A_0", "z_10", "z_01", "z_00", "z_a", "z_b"]}
    shaded_ok = (
        len(shaded_set) == 7
        and is_bipartite(shaded_set, adj)
        and is_bipartite(set(range(len(VERTICES))) - shaded_set, adj)
    )

    # 3. Small integer witness check (Section 4)
    small_vecs, small_proj = build_small_integer_witness()
    small_ok, small_info = verify_rational_witness(
        len(VERTICES), G2_EDGES, small_vecs, small_proj, expected_rank=2
    )
    expected_small_nums = [195, 195, 195, 195, 375, 375, 363, 243, 305, 305]
    small_match = (
        small_ok
        and small_info["total"] == Fraction(7) + Fraction(8, 195)
        and [cap * 390 for cap in small_info["captures"]] == [Fraction(n) for n in expected_small_nums]
    )

    # 4. Fractional clique bound theta_2(G_2) = 15/2
    lp_ok, theta_two_val, num_cliques = compute_theta_two_lp(len(VERTICES), adj)
    theta_match = lp_ok and abs(theta_two_val - 7.5) < 1e-9

    # 5. Exact algebraic optimum polynomial check (Section 6)
    sign_ninth_ok = opt_poly(Fraction(1, 9)) > 0
    sign_eighth_ok = opt_poly(Fraction(1, 8)) < 0
    s_low_exact = Fraction(11288388921793, 10**14)
    s_high_exact = Fraction(11288388921794, 10**14)
    bracket_ok = (opt_poly(s_low_exact) > 0) and (opt_poly(s_high_exact) < 0)

    low_f = float(s_low_exact)
    high_f = float(s_high_exact)
    for _ in range(60):
        mid_f = 0.5 * (low_f + high_f)
        if opt_poly(mid_f) > 0.0:
            low_f = mid_f
        else:
            high_f = mid_f
    s_star = 0.5 * (low_f + high_f)
    exact_opt_val = 5.0 + 0.5 * (
        3.0 * math.sqrt(1.0 - s_star) + math.sqrt(1.0 + s_star * (3.0 - 4.0 * s_star) ** 2)
    )
    witness_gap = exact_opt_val - float(main_info["total"]) if main_ok else float("inf")
    exact_opt_ok = (
        sign_ninth_ok
        and sign_eighth_ok
        and bracket_ok
        and abs(exact_opt_val - 7.0710472051) < 1e-9
        and 0.0 < witness_gap < 4.46e-7
    )

    # 6. Independent numerical optimization over orthogonal representations in R^4
    indep_valid, indep_val = run_independent_optimization(G2_EDGES)
    indep_ok = indep_valid and (indep_val > 7.071) and (abs(indep_val - exact_opt_val) < 1e-6)

    # 7. Negative controls (all must be rejected by the same check_claim procedure)
    # Control A: delete one tip edge (A_1, z_a), creating an 8-vertex bipartite subgraph
    corrupted_edges = [edge for edge in G2_EDGES if edge != (IDX["z_a"], IDX["A_1"])]
    neg_graph_ok, neg_graph_info = check_claim(
        len(VERTICES), corrupted_edges, thm_vecs, thm_proj, alpha_limit=7, capture_threshold=threshold
    )

    # Control B: perturb one coordinate of u_A0, breaking edge orthogonalities
    corrupted_vecs = [list(vec) for vec in thm_vecs]
    corrupted_vecs[IDX["A_0"]][1] += Fraction(1, 100)
    neg_vec_ok, neg_vec_info = check_claim(
        len(VERTICES), G2_EDGES, corrupted_vecs, thm_proj, alpha_limit=7, capture_threshold=threshold
    )

    # Control C: shift capture threshold above the true optimum (7.0711)
    shifted_threshold = Fraction(70711, 10000)
    neg_thresh_ok, neg_thresh_info = check_claim(
        len(VERTICES), G2_EDGES, thm_vecs, thm_proj, alpha_limit=7, capture_threshold=shifted_threshold
    )

    control_rejected = (
        (not neg_graph_ok and neg_graph_info.get("reason") == "alpha_two_exceeded")
        and (not neg_vec_ok and neg_vec_info.get("reason") == "orthogonality_failed")
        and (not neg_thresh_ok and neg_thresh_info.get("reason") == "capture_below_threshold")
    )

    all_holds = (
        perfect_ok
        and omega_val == 3
        and main_ok
        and exact_alpha_match
        and exact_delta_match
        and shaded_ok
        and small_match
        and theta_match
        and exact_opt_ok
        and indep_ok
    )

    print(f"Perfectness of G_2 (1023 nonempty induced subgraphs): {perfect_ok}, omega={omega_val}")
    print(f"Main claim check (alpha_2 <= 7, exact witness > 7.071): {main_ok}")
    print(f"alpha_2(G_2)={main_info.get('alpha_two')}, with bipartite complement={main_info.get('alpha_two_both')}, shaded_ok={shaded_ok}")
    print(f"Exact Theorem 3 witness total={main_info.get('total')} (~{float(main_info.get('total', 0)):.12f}), matches 7+Delta: {exact_delta_match}")
    print(f"Small integer witness total={small_info.get('total')} (~{float(small_info.get('total', 0)):.12f}), exact match: {small_match}")
    print(f"Fractional clique bound theta_2(G_2)={theta_two_val:.6f} over {num_cliques} maximal cliques (match 7.5: {theta_match})")
    print(f"Exact algebraic optimum={exact_opt_val:.10f}, bracket_ok={bracket_ok}, gap_to_witness={witness_gap:.3e}")
    print(f"Independent R^4 numerical optimization={indep_val:.10f}, valid={indep_valid}, matches_exact={indep_ok}")
    print(
        f"Negative controls rejected={control_rejected} "
        f"(corrupted_graph={neg_graph_info.get('reason')}, "
        f"corrupted_vec={neg_vec_info.get('reason')}, "
        f"shifted_threshold={neg_thresh_info.get('reason')})"
    )

    summary = {
        "result": "HOLDS" if all_holds else "FAILS",
        "checked": (
            "Exhaustive check over all 1024 vertex subsets of G_2 for perfectness and alpha_2 <= 7 "
            "(also with 2-colorable complement); exact rational verification of Theorem 3 witness "
            "(> 7.071) and small integer witness (7 + 8/195); LP check of theta_2(G_2)=7.5; "
            "exact rational sign-change check for the Section 6 optimum root; independent numerical "
            "optimization in R^4; three negative controls."
        ),
        "not_checked": "Higher-rank extensions G_k for k>=3, infinite family H_L for L>=5, and general theorems outside the 10-vertex Berge graph.",
        "control": "REJECTED" if control_rejected else "ACCEPTED",
        "numbers": (
            f"alpha_2={main_info.get('alpha_two')}, "
            f"witness={float(main_info.get('total', 0)):.10f} (7+29159056934/410420645875), "
            f"small_int={float(small_info.get('total', 0)):.10f} (7+8/195), "
            f"exact_opt={exact_opt_val:.10f}, "
            f"indep_opt={indep_val:.10f}, "
            f"theta_2={theta_two_val:.4f}, "
            f"corrupted_alpha_2={neg_graph_info.get('alpha_two')}"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
