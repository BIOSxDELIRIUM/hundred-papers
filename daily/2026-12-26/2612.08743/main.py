import json
import random
import sys
import time

sys.setrecursionlimit(2000)


def convolve(poly_a, poly_b):
    out = {}
    for da, (ea, oa) in poly_a.items():
        for db, (eb, ob) in poly_b.items():
            d = da + db
            ev = ea * eb + oa * ob
            od = ea * ob + oa * eb
            if d in out:
                prev_e, prev_o = out[d]
                out[d] = (prev_e + ev, prev_o + od)
            else:
                out[d] = (ev, od)
    return out


def compute_is_distribution(num_vertices, adj_masks, weights):
    """Exact general-purpose counter for independent sets grouped by
    (weight_sum, size_parity) using connected-component decomposition,
    general true-twin reduction, and memoization.
    """
    memo = {}
    calls = 0

    def solve(mask):
        nonlocal calls
        if mask == 0:
            return {0: (1, 0)}
        cached = memo.get(mask)
        if cached is not None:
            return cached
        calls += 1

        # Extract the connected component of the lowest-index vertex in mask.
        first_bit = mask & -mask
        comp = first_bit
        frontier = first_bit
        while frontier:
            low = frontier & -frontier
            frontier ^= low
            v_idx = low.bit_length() - 1
            nbrs = adj_masks[v_idx] & mask & ~comp
            comp |= nbrs
            frontier |= nbrs

        if comp != mask:
            res = convolve(solve(comp), solve(mask ^ comp))
            memo[mask] = res
            return res

        # Single-vertex base case.
        if (mask & (mask - 1)) == 0:
            v_idx = mask.bit_length() - 1
            w = weights[v_idx]
            if w == 0:
                res = {0: (1, 1)}
            else:
                res = {0: (1, 0), w: (0, 1)}
            memo[mask] = res
            return res

        # Partition vertices of this component into true-twin classes with equal weight:
        # u and v are true twins in G[mask] iff N[u] intersect mask == N[v] intersect mask.
        # Every true-twin class is a clique, so an independent set uses at most one vertex of it.
        classes = {}
        rem = mask
        while rem:
            low = rem & -rem
            rem ^= low
            v_idx = low.bit_length() - 1
            closed_nb = (adj_masks[v_idx] | low) & mask
            key = (closed_nb, weights[v_idx])
            if key in classes:
                cmask, cnt = classes[key]
                classes[key] = (cmask | low, cnt + 1)
            else:
                classes[key] = (low, 1)

        # Branch on the class eliminating the most vertices on inclusion.
        best_key = None
        best_score = (-1, -1)
        for key, (cmask, cnt) in classes.items():
            closed_nb, _ = key
            score = (closed_nb.bit_count(), cnt)
            if score > best_score:
                best_score = score
                best_key = key

        best_closed_nb, best_w = best_key
        best_cmask, best_cnt = classes[best_key]

        poly_excl = solve(mask & ~best_cmask)
        poly_incl = solve(mask & ~best_closed_nb)

        res = dict(poly_excl)
        for d, (ev, od) in poly_incl.items():
            nd = d + best_w
            add_ev = best_cnt * od
            add_od = best_cnt * ev
            if nd in res:
                prev_e, prev_o = res[nd]
                res[nd] = (prev_e + add_ev, prev_o + add_od)
            else:
                res[nd] = (add_ev, add_od)

        memo[mask] = res
        return res

    full_mask = (1 << num_vertices) - 1
    return solve(full_mask), calls


def brute_force_is_distribution(num_vertices, adj_masks, weights):
    dist = {}
    for subset in range(1 << num_vertices):
        ok = True
        rem = subset
        while rem:
            low = rem & -rem
            rem ^= low
            v_idx = low.bit_length() - 1
            if adj_masks[v_idx] & subset:
                ok = False
                break
        if not ok:
            continue
        sz = subset.bit_count()
        w_sum = 0
        rem = subset
        while rem:
            low = rem & -rem
            rem ^= low
            w_sum += weights[low.bit_length() - 1]
        ev, od = dist.get(w_sum, (0, 0))
        if (sz & 1) == 0:
            dist[w_sum] = (ev + 1, od)
        else:
            dist[w_sum] = (ev, od + 1)
    return dist


def run_engine_self_test():
    """Verify compute_is_distribution against 2^n brute-force enumeration."""
    rng = random.Random(20261227)

    # Small named examples from Section 1.1: P_4, K_3, and K_3 disjoint union K_1.
    named_cases = [
        (4, [0b0010, 0b0101, 0b1010, 0b0100], [1, -1, 1, -1]),
        (3, [0b110, 0b101, 0b011], [1, 1, -1]),
        (4, [0b0110, 0b0101, 0b0011, 0b0000], [1, 1, -1, 0]),
    ]
    for n, adj, w in named_cases:
        got, _ = compute_is_distribution(n, adj, w)
        expected = brute_force_is_distribution(n, adj, w)
        if got != expected:
            raise AssertionError("Self-test failed on named small graph")

    # Random graphs (including graphs with forced true twins and isolated components).
    for trial in range(24):
        n = 10
        prob = [0.2, 0.5, 0.8][trial % 3]
        adj = [0] * n
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < prob:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
        # On half of trials, force vertices 0, 1, 2 to be true twins.
        if trial % 2 == 0:
            common = adj[0] & ~0b111
            for u in range(3):
                adj[u] = common | (0b111 ^ (1 << u))
            for v in range(3, n):
                if (common >> v) & 1:
                    adj[v] |= 0b111
                else:
                    adj[v] &= ~0b111
        w = [rng.choice([-1, 0, 1]) for _ in range(n)]
        got, _ = compute_is_distribution(n, adj, w)
        expected = brute_force_is_distribution(n, adj, w)
        if got != expected:
            raise AssertionError(f"Self-test failed on random graph trial {trial}")


def build_graph(include_b_arrows=True, drop_r_aux_edge=False):
    """Construct H_114 (or a corrupted variant) directly from Sections 3.2-3.3."""
    adj = []
    weights = []
    groups_left = []
    groups_right = []

    def add_vertex(w):
        idx = len(adj)
        adj.append(0)
        weights.append(w)
        return idx

    def add_edge(u, v):
        if u != v:
            adj[u] |= 1 << v
            adj[v] |= 1 << u

    def make_clique(verts):
        for i in range(len(verts)):
            for j in range(i + 1, len(verts)):
                add_edge(verts[i], verts[j])

    def add_arrow(left_verts, right_verts):
        for u in left_verts:
            for v in right_verts:
                add_edge(u, v)

    # Group 0 of type A: triangle {l, r, o_0} with L_0={l}, R_0={r},
    # plus two auxiliary vertices adjacent to each other and to r.
    v_l = add_vertex(1)
    v_r = add_vertex(-1)
    v_o_zero = add_vertex(0)
    v_aux_a = add_vertex(0)
    v_aux_b = add_vertex(0)
    make_clique([v_l, v_r, v_o_zero])
    add_edge(v_aux_a, v_aux_b)
    add_edge(v_aux_a, v_r)
    if not drop_r_aux_edge:
        add_edge(v_aux_b, v_r)
    a_left = [[v_l]]
    a_right = [[v_r]]
    groups_left.append([v_l])
    groups_right.append([v_r])

    # Group 1 of type A: clique with 9 vertices (4 left, 4 right, 1 private).
    a_one_l = [add_vertex(1) for _ in range(4)]
    a_one_r = [add_vertex(-1) for _ in range(4)]
    v_o_one = add_vertex(0)
    make_clique(a_one_l + a_one_r + [v_o_one])
    a_left.append(a_one_l)
    a_right.append(a_one_r)
    groups_left.append(a_one_l)
    groups_right.append(a_one_r)

    # 10 groups of type B: cliques of 10 vertices (5 left, 5 right).
    b_left = []
    b_right = []
    for _ in range(10):
        bl = [add_vertex(1) for _ in range(5)]
        br = [add_vertex(-1) for _ in range(5)]
        make_clique(bl + br)
        b_left.append(bl)
        b_right.append(br)
        groups_left.append(bl)
        groups_right.append(br)

    # (1) Cyclic permutation rho exchanging groups 0 and 1 of type A.
    add_arrow(a_left[0], a_right[1])
    add_arrow(a_left[1], a_right[0])

    # (2) Arrows between type A and type B.
    for idx in range(5):
        add_arrow(a_left[0], b_right[idx])
        add_arrow(b_left[idx], a_right[0])
    for idx in range(5, 10):
        add_arrow(a_left[1], b_right[idx])
        add_arrow(b_left[idx], a_right[1])

    # (3) Arrows between groups of type B: shift by 1..5 modulo 10.
    if include_b_arrows:
        for idx in range(10):
            for shift in range(1, 6):
                add_arrow(b_left[idx], b_right[(idx + shift) % 10])

    # Verify that every left vertex of type A is already adjacent to every right vertex of type A,
    # confirming that the bijection beta adds no new edges for m = 2.
    all_a_left = a_left[0] + a_left[1]
    all_a_right = a_right[0] + a_right[1]
    beta_redundant = all(
        ((adj[u] >> v) & 1) == 1
        for u in all_a_left
        for v in all_a_right
    )

    return len(adj), adj, weights, groups_left, groups_right, beta_redundant


def verify_graph_claim(num_vertices, adj_masks, weights, groups_left, groups_right):
    # Check simple undirected graph.
    simple_ok = True
    for u in range(num_vertices):
        if (adj_masks[u] >> u) & 1:
            simple_ok = False
        for v in range(u + 1, num_vertices):
            if ((adj_masks[u] >> v) & 1) != ((adj_masks[v] >> u) & 1):
                simple_ok = False

    # Check connectivity by BFS from vertex 0.
    visited = 1
    frontier = 1
    while frontier:
        low = frontier & -frontier
        frontier ^= low
        v_idx = low.bit_length() - 1
        nbrs = adj_masks[v_idx] & ~visited
        visited |= nbrs
        frontier |= nbrs
    is_connected = visited == ((1 << num_vertices) - 1)

    degrees = [adj_masks[u].bit_count() for u in range(num_vertices)]
    max_deg = max(degrees)

    # Check that all L_g, R_g are pairwise disjoint, each L_g U R_g is a clique,
    # and weights match (+1 on L_g, -1 on R_g, 0 elsewhere).
    # This guarantees |X(S)| - |Y(S)| == sum_{v in S} weights[v] and boundary(A) subset of Z.
    seen_side = set()
    partition_clique_ok = True
    expected_weights = [0] * num_vertices
    for g_idx in range(len(groups_left)):
        l_side = groups_left[g_idx]
        r_side = groups_right[g_idx]
        for v in l_side:
            if v in seen_side:
                partition_clique_ok = False
            seen_side.add(v)
            expected_weights[v] = 1
        for v in r_side:
            if v in seen_side:
                partition_clique_ok = False
            seen_side.add(v)
            expected_weights[v] = -1
        side_union = l_side + r_side
        for i in range(len(side_union)):
            for j in range(i + 1, len(side_union)):
                if ((adj_masks[side_union[i]] >> side_union[j]) & 1) == 0:
                    partition_clique_ok = False
    if expected_weights != weights:
        partition_clique_ok = False

    dist, calls = compute_is_distribution(num_vertices, adj_masks, weights)

    even_is = sum(ev for ev, od in dist.values())
    odd_is = sum(od for ev, od in dist.values())
    total_is = even_is + odd_is
    s_val = even_is - odd_is
    d_region = sum(ev - od for d, (ev, od) in dist.items() if d > 0)
    z_pair = dist.get(0, (0, 0))
    z_size = z_pair[0] + z_pair[1]
    uncovered_lb = abs(d_region) - z_size

    holds = (
        simple_ok
        and num_vertices == 114
        and is_connected
        and max_deg == 38
        and partition_clique_ok
        and s_val == 0
        and uncovered_lb > 1_700_000
    )

    return {
        "holds": holds,
        "simple_ok": simple_ok,
        "num_vertices": num_vertices,
        "is_connected": is_connected,
        "max_deg": max_deg,
        "partition_clique_ok": partition_clique_ok,
        "total_is": total_is,
        "even_is": even_is,
        "odd_is": odd_is,
        "s_val": s_val,
        "d_region": d_region,
        "z_size": z_size,
        "uncovered_lb": uncovered_lb,
        "calls": calls,
    }


def main():
    t_start = time.perf_counter()

    # 1. Self-test the independent-set polynomial engine against brute force.
    run_engine_self_test()
    print("Engine self-test against brute-force enumeration: PASSED")

    # 2. Build and verify H_114 (Proposition 3.3).
    n, adj, weights, gl, gr, beta_redundant = build_graph(
        include_b_arrows=True, drop_r_aux_edge=False
    )
    main_res = verify_graph_claim(n, adj, weights, gl, gr)
    exact_counts_ok = (
        beta_redundant
        and main_res["total_is"] == 5_812_183_284
        and main_res["s_val"] == 0
        and main_res["d_region"] == -(4 ** 11)
        and main_res["z_size"] == 978_412
    )
    print(f"H_114 check: {main_res}, beta_redundant={beta_redundant}, exact_counts_ok={exact_counts_ok}")

    # 3. Negative control A: delete edge (r, aux_b) in group A_0 (breaks s(H) = 0 while keeping n=114, connected, max_deg=38).
    n_a, adj_a, w_a, gl_a, gr_a, _ = build_graph(
        include_b_arrows=True, drop_r_aux_edge=True
    )
    ctrl_parity_res = verify_graph_claim(n_a, adj_a, w_a, gl_a, gr_a)
    print(f"Negative control A (drop edge (r, p')): {ctrl_parity_res}")

    # 4. Negative control B: omit inter-B arrows (keeps s(H)=0 and D(A)=-4^11, but destroys the Hall bottleneck).
    n_b, adj_b, w_b, gl_b, gr_b, _ = build_graph(
        include_b_arrows=False, drop_r_aux_edge=False
    )
    ctrl_bottleneck_res = verify_graph_claim(n_b, adj_b, w_b, gl_b, gr_b)
    print(f"Negative control B (omit B-to-B arrows): {ctrl_bottleneck_res}")

    all_controls_rejected = (
        (not ctrl_parity_res["holds"])
        and (ctrl_parity_res["s_val"] != 0)
        and (not ctrl_bottleneck_res["holds"])
        and (ctrl_bottleneck_res["s_val"] == 0)
        and (ctrl_bottleneck_res["uncovered_lb"] <= 1_700_000)
    )

    elapsed = time.perf_counter() - t_start
    final_result = "HOLDS" if (main_res["holds"] and exact_counts_ok and all_controls_rejected) else "FAILS"

    summary = {
        "result": final_result,
        "checked": (
            "Constructed H_114 from Sections 3.2-3.3; verified 114 vertices, simple, connected, "
            "max degree 38, beta redundancy, L_g U R_g cliques and disjointness (boundary(A) subset Z), "
            "and exact independent-set counts (|I(H_114)|, s(H_114), D(A), |Z|, |D(A)|-|Z|>1.7e6) "
            "via brute-force-tested general graph recursion; ran two negative controls."
        ),
        "not_checked": (
            "Asymptotic theorems (Theorems A, B, C), rational certificate of Lemma 4.4 for m>=300000, "
            "and Lean 4 formalization."
        ),
        "control": "REJECTED" if all_controls_rejected else "ACCEPTED",
        "numbers": (
            f"n={main_res['num_vertices']}, max_deg={main_res['max_deg']}, "
            f"|I(H_114)|={main_res['total_is']}, s={main_res['s_val']}, "
            f"D(A)={main_res['d_region']}, |Z|={main_res['z_size']}, "
            f"|D(A)|-|Z|={main_res['uncovered_lb']}, calls={main_res['calls']}, "
            f"ctrlA_s={ctrl_parity_res['s_val']}, ctrlB_lb={ctrl_bottleneck_res['uncovered_lb']}, "
            f"elapsed_s={elapsed:.3f}"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
