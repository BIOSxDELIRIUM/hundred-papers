import itertools
import json


def is_simple_graph(adj):
    vertex_count = len(adj)
    for row in adj:
        if len(row) != vertex_count:
            return False
    for u in range(vertex_count):
        if adj[u][u]:
            return False
        for v in range(vertex_count):
            if adj[u][v] != adj[v][u]:
                return False
    return True


def make_cycle_graph(vertex_count):
    adj = [[False] * vertex_count for _ in range(vertex_count)]
    for u in range(vertex_count):
        for v in range(vertex_count):
            if u != v and (
                (u + 1) % vertex_count == v or (v + 1) % vertex_count == u
            ):
                adj[u][v] = True
    return adj


def make_interval_graph(intervals):
    vertex_count = len(intervals)
    for lo, hi in intervals:
        if lo > hi:
            raise ValueError(f"Invalid closed interval: [{lo}, {hi}]")
    adj = [[False] * vertex_count for _ in range(vertex_count)]
    for u in range(vertex_count):
        lo_u, hi_u = intervals[u]
        for v in range(vertex_count):
            if u == v:
                continue
            lo_v, hi_v = intervals[v]
            if lo_u <= hi_v and lo_v <= hi_u:
                adj[u][v] = True
    return adj


def induced_subgraph(adj, vertex_map):
    sub_count = len(vertex_map)
    return [
        [adj[vertex_map[i]][vertex_map[j]] for j in range(sub_count)]
        for i in range(sub_count)
    ]


def is_clique(adj, vertices):
    if len(vertices) != len(set(vertices)):
        return False
    for idx_a in range(len(vertices)):
        u = vertices[idx_a]
        for idx_b in range(idx_a + 1, len(vertices)):
            v = vertices[idx_b]
            if not adj[u][v]:
                return False
    return True


def is_indep(adj, vertices):
    if len(vertices) != len(set(vertices)):
        return False
    for idx_a in range(len(vertices)):
        u = vertices[idx_a]
        for idx_b in range(idx_a + 1, len(vertices)):
            v = vertices[idx_b]
            if adj[u][v]:
                return False
    return True


def is_proper_coloring(adj, color_count, coloring):
    vertex_count = len(adj)
    if len(coloring) != vertex_count:
        return False
    for color in coloring:
        if not (0 <= color < color_count):
            return False
    for u in range(vertex_count):
        for v in range(u + 1, vertex_count):
            if adj[u][v] and coloring[u] == coloring[v]:
                return False
    return True


def is_clique_cover(adj, cover_size, cliques):
    if len(cliques) != cover_size:
        return False
    covered = set()
    for clique in cliques:
        if not is_clique(adj, clique):
            return False
        covered.update(clique)
    return covered == set(range(len(adj)))


def compute_omega(adj):
    vertex_count = len(adj)
    best_clique = []
    for size in range(vertex_count, -1, -1):
        for subset in itertools.combinations(range(vertex_count), size):
            if is_clique(adj, subset):
                best_clique = list(subset)
                return size, best_clique
    return 0, best_clique


def compute_alpha(adj):
    vertex_count = len(adj)
    best_indep = []
    for size in range(vertex_count, -1, -1):
        for subset in itertools.combinations(range(vertex_count), size):
            if is_indep(adj, subset):
                best_indep = list(subset)
                return size, best_indep
    return 0, best_indep


def compute_chi(adj):
    vertex_count = len(adj)
    if vertex_count == 0:
        return 0, []
    for color_count in range(1, vertex_count + 1):
        coloring = [-1] * vertex_count

        def backtrack(vertex):
            if vertex == vertex_count:
                return True
            forbidden = {
                coloring[neighbor]
                for neighbor in range(vertex)
                if adj[vertex][neighbor]
            }
            for color in range(color_count):
                if color not in forbidden:
                    coloring[vertex] = color
                    if backtrack(vertex + 1):
                        return True
                    coloring[vertex] = -1
            return False

        if backtrack(0):
            if not is_proper_coloring(adj, color_count, coloring):
                raise RuntimeError("Internal error: invalid coloring found")
            return color_count, coloring
    raise RuntimeError("Unreachable: every n-vertex graph is n-colorable")


def compute_theta(adj):
    vertex_count = len(adj)
    if vertex_count == 0:
        return 0, []
    all_nonempty_cliques = []
    for size in range(1, vertex_count + 1):
        for subset in itertools.combinations(range(vertex_count), size):
            if is_clique(adj, subset):
                all_nonempty_cliques.append(frozenset(subset))
    maximal_cliques = [
        clique
        for clique in all_nonempty_cliques
        if not any(clique < other for other in all_nonempty_cliques)
    ]
    all_vertices = set(range(vertex_count))
    for cover_size in range(1, vertex_count + 1):
        for chosen in itertools.combinations(maximal_cliques, cover_size):
            union_vertices = set()
            for clique in chosen:
                union_vertices.update(clique)
            if union_vertices == all_vertices:
                cover_list = [sorted(clique) for clique in chosen]
                if not is_clique_cover(adj, cover_size, cover_list):
                    raise RuntimeError("Internal error: invalid clique cover")
                return cover_size, cover_list
    raise RuntimeError("Unreachable: singleton cliques always cover V")


def is_simplicial_order(adj, order):
    for idx in range(len(order)):
        vertex = order[idx]
        later_neighbors = [u for u in order[idx + 1 :] if adj[vertex][u]]
        if not is_clique(adj, later_neighbors):
            return False
    return True


def is_peo(adj, order):
    vertex_count = len(adj)
    if len(order) != vertex_count or set(order) != set(range(vertex_count)):
        return False
    return is_simplicial_order(adj, order)


def has_peo(adj):
    vertex_count = len(adj)
    for perm in itertools.permutations(range(vertex_count)):
        order = list(perm)
        if is_peo(adj, order):
            return True, order
    return False, None


def has_induced_cycle(adj, cycle_len):
    vertex_count = len(adj)
    if cycle_len < 3 or cycle_len > vertex_count:
        return False, None
    target_cycle = make_cycle_graph(cycle_len)
    for vertex_map in itertools.permutations(range(vertex_count), cycle_len):
        if induced_subgraph(adj, vertex_map) == target_cycle:
            return True, list(vertex_map)
    return False, None


def is_chordal(adj):
    vertex_count = len(adj)
    for cycle_len in range(4, vertex_count + 1):
        found, _ = has_induced_cycle(adj, cycle_len)
        if found:
            return False
    return True


def is_interval_graph_exact(adj):
    """Exact decision procedure over all integer closed intervals [lo_i, hi_i].

    Encodes endpoint inequalities as integer difference constraints:
      - validity: lo_i - hi_i <= 0
      - edge (u, v): lo_u - hi_v <= 0 and lo_v - hi_u <= 0
      - non-edge (u, v): either hi_u - lo_v <= -1 or hi_v - lo_u <= -1
    Checks every non-edge orientation with Bellman-Ford; no negative cycle
    exists iff an integer solution exists (total unimodularity).
    """
    vertex_count = len(adj)
    if vertex_count == 0:
        return True, []
    num_vars = 2 * vertex_count
    base_edges = []
    for i in range(vertex_count):
        # lo_i <= hi_i  <=>  dist[2*i] <= dist[2*i + 1] + 0
        base_edges.append((2 * i + 1, 2 * i, 0))
    non_edges = []
    for u in range(vertex_count):
        for v in range(u + 1, vertex_count):
            if adj[u][v]:
                # lo_u <= hi_v and lo_v <= hi_u
                base_edges.append((2 * v + 1, 2 * u, 0))
                base_edges.append((2 * u + 1, 2 * v, 0))
            else:
                non_edges.append((u, v))

    for orientation in itertools.product((0, 1), repeat=len(non_edges)):
        edges = list(base_edges)
        for (u, v), direction in zip(non_edges, orientation):
            if direction == 0:
                # hi_u <= lo_v - 1
                edges.append((2 * v, 2 * u + 1, -1))
            else:
                # hi_v <= lo_u - 1
                edges.append((2 * u, 2 * v + 1, -1))

        dist = [0] * num_vars
        for _ in range(num_vars - 1):
            updated = False
            for src, dst, weight in edges:
                if dist[src] + weight < dist[dst]:
                    dist[dst] = dist[src] + weight
                    updated = True
            if not updated:
                break

        has_negative_cycle = False
        for src, dst, weight in edges:
            if dist[src] + weight < dist[dst]:
                has_negative_cycle = True
                break

        if not has_negative_cycle:
            raw_intervals = [(dist[2 * i], dist[2 * i + 1]) for i in range(vertex_count)]
            min_lo = min(lo for lo, _ in raw_intervals)
            shifted = [(lo - min_lo, hi - min_lo) for lo, hi in raw_intervals]
            if make_interval_graph(shifted) != adj:
                raise RuntimeError("Internal error: Bellman-Ford witness mismatch")
            return True, shifted

    return False, None


def check_perfection_all_induced(adj):
    vertex_count = len(adj)
    is_perfect = True
    is_dually_perfect = True
    all_bounds_hold = True
    for size in range(vertex_count + 1):
        for subset in itertools.combinations(range(vertex_count), size):
            sub_adj = induced_subgraph(adj, subset)
            omega_val, _ = compute_omega(sub_adj)
            chi_val, _ = compute_chi(sub_adj)
            alpha_val, _ = compute_alpha(sub_adj)
            theta_val, _ = compute_theta(sub_adj)
            if not (omega_val <= chi_val and alpha_val <= theta_val):
                all_bounds_hold = False
            if omega_val != chi_val:
                is_perfect = False
            if alpha_val != theta_val:
                is_dually_perfect = False
    return is_perfect, is_dually_perfect, all_bounds_hold


def insert_by_key(item, sorted_list, key_fn, descending=False):
    result = []
    inserted = False
    item_key = key_fn(item)
    for elem in sorted_list:
        elem_key = key_fn(elem)
        if not inserted and (
            (item_key >= elem_key) if descending else (item_key <= elem_key)
        ):
            result.append(item)
            inserted = True
        result.append(elem)
    if not inserted:
        result.append(item)
    return result


def sort_by_right(intervals):
    ordered = []
    for vertex in range(len(intervals)):
        ordered = insert_by_key(
            vertex, ordered, lambda idx: intervals[idx][1], descending=False
        )
    return ordered


def sort_by_left_desc(intervals):
    ordered = []
    for vertex in range(len(intervals)):
        ordered = insert_by_key(
            vertex, ordered, lambda idx: intervals[idx][0], descending=True
        )
    return ordered


def eft_select(intervals):
    remaining = sort_by_right(intervals)
    selected = []
    while remaining:
        head = remaining[0]
        head_hi = intervals[head][1]
        selected.append(head)
        remaining = [u for u in remaining[1:] if head_hi < intervals[u][0]]
    return selected


def stab_clique(intervals, point):
    return [
        u
        for u, (lo, hi) in enumerate(intervals)
        if lo <= point <= hi
    ]


def greedy_color_reverse_peo(adj, color_count, order):
    coloring = {}
    for idx in range(len(order) - 1, -1, -1):
        vertex = order[idx]
        later_neighbors = [u for u in order[idx + 1 :] if adj[vertex][u]]
        used_colors = {coloring[u] for u in later_neighbors}
        chosen = None
        for color in range(color_count):
            if color not in used_colors:
                chosen = color
                break
        if chosen is None:
            return None
        coloring[vertex] = chosen
    return [coloring[v] for v in range(len(adj))]


def greedy_is_and_cover_forward_peo(adj, order):
    remaining = list(order)
    indep_set = []
    clique_cover = []
    while remaining:
        head = remaining[0]
        rest = remaining[1:]
        later_neighbors = [u for u in rest if adj[head][u]]
        indep_set.append(head)
        clique_cover.append([head] + later_neighbors)
        remaining = [u for u in rest if not adj[head][u]]
    return indep_set, clique_cover


def check_helly_property(intervals, adj):
    vertex_count = len(intervals)
    for size in range(1, vertex_count + 1):
        for subset in itertools.combinations(range(vertex_count), size):
            if is_clique(adj, subset):
                common_lo = max(intervals[u][0] for u in subset)
                common_hi = min(intervals[u][1] for u in subset)
                if common_lo > common_hi:
                    return False
    return True


def verify_all_claims(c4_adj, c5_adj, intervals, expected):
    failures = []
    metrics = {}

    # 1. C_4 witness checks
    if not (is_simple_graph(c4_adj) and len(c4_adj) == 4):
        failures.append("C_4 is not a valid 4-vertex simple graph")
    c4_chordal = is_chordal(c4_adj)
    c4_has_peo, _ = has_peo(c4_adj)
    c4_is_interval, _ = is_interval_graph_exact(c4_adj)
    metrics["c4"] = {
        "chordal": c4_chordal,
        "has_peo": c4_has_peo,
        "interval": c4_is_interval,
    }
    if c4_chordal:
        failures.append("C_4 unexpectedly chordal")
    if c4_has_peo:
        failures.append("C_4 unexpectedly admits a PEO")
    if c4_is_interval:
        failures.append("C_4 unexpectedly interval")

    # 2. C_5 witness checks
    if not (is_simple_graph(c5_adj) and len(c5_adj) == 5):
        failures.append("C_5 is not a valid 5-vertex simple graph")
    c5_chordal = is_chordal(c5_adj)
    c5_has_peo, _ = has_peo(c5_adj)
    c5_is_interval, _ = is_interval_graph_exact(c5_adj)
    c5_omega, _ = compute_omega(c5_adj)
    c5_chi, _ = compute_chi(c5_adj)
    c5_alpha, _ = compute_alpha(c5_adj)
    c5_theta, _ = compute_theta(c5_adj)
    c5_perf, c5_dual_perf, c5_bounds = check_perfection_all_induced(c5_adj)
    metrics["c5"] = {
        "chordal": c5_chordal,
        "has_peo": c5_has_peo,
        "interval": c5_is_interval,
        "omega": c5_omega,
        "chi": c5_chi,
        "alpha": c5_alpha,
        "theta": c5_theta,
        "perfect": c5_perf,
        "dually_perfect": c5_dual_perf,
    }
    if c5_chordal or c5_has_peo or c5_is_interval:
        failures.append("C_5 failed non-chordal/non-PEO/non-interval check")
    if not c5_bounds:
        failures.append("C_5 failed fundamental duality inequalities")
    if (c5_omega, c5_chi, c5_alpha, c5_theta) != (
        expected["c5_omega"],
        expected["c5_chi"],
        expected["c5_alpha"],
        expected["c5_theta"],
    ):
        failures.append(
            f"C_5 invariants mismatch: got {(c5_omega, c5_chi, c5_alpha, c5_theta)}"
        )
    if not (c5_omega < c5_chi and not c5_perf):
        failures.append("C_5 failed imperfection check")
    if not (c5_alpha < c5_theta and not c5_dual_perf):
        failures.append("C_5 failed dual imperfection check")

    # 3. Unsorted 5-interval witness checks
    if len(intervals) != 5 or any(lo > hi for lo, hi in intervals):
        failures.append("Five-interval family invalid")
        return False, failures, metrics

    witness_adj = make_interval_graph(intervals)
    w_is_interval, _ = is_interval_graph_exact(witness_adj)
    w_right_order = sort_by_right(intervals)
    w_left_desc_order = sort_by_left_desc(intervals)
    w_right_is_peo = is_peo(witness_adj, w_right_order)
    w_left_is_peo = is_peo(witness_adj, w_left_desc_order)
    w_chordal = is_chordal(witness_adj)
    w_perf, w_dual_perf, w_bounds = check_perfection_all_induced(witness_adj)
    w_omega, _ = compute_omega(witness_adj)
    w_chi, _ = compute_chi(witness_adj)
    w_alpha, _ = compute_alpha(witness_adj)
    w_theta, _ = compute_theta(witness_adj)
    w_eft = eft_select(intervals)
    w_stab_cover = [stab_clique(intervals, intervals[u][1]) for u in w_eft]
    w_greedy_coloring = greedy_color_reverse_peo(witness_adj, w_omega, w_right_order)
    w_fwd_indep, w_fwd_cover = greedy_is_and_cover_forward_peo(
        witness_adj, w_right_order
    )
    w_helly = check_helly_property(intervals, witness_adj)

    metrics["witness"] = {
        "interval": w_is_interval,
        "chordal": w_chordal,
        "perfect": w_perf,
        "dually_perfect": w_dual_perf,
        "right_order": w_right_order,
        "left_desc_order": w_left_desc_order,
        "omega": w_omega,
        "chi": w_chi,
        "alpha": w_alpha,
        "theta": w_theta,
        "eft_schedule": w_eft,
        "stab_cover": w_stab_cover,
        "helly": w_helly,
    }

    if not w_is_interval:
        failures.append("witnessGraph failed interval check")
    if w_right_order != expected["w_right_order"]:
        failures.append(f"rightEndpointOrder mismatch: got {w_right_order}")
    if not (w_right_is_peo and w_left_is_peo):
        failures.append("Endpoint orders failed PEO check")
    if not (w_chordal and w_perf and w_dual_perf and w_bounds):
        failures.append("witnessGraph failed chordal/perfect/dually-perfect check")
    if (w_omega, w_chi, w_alpha, w_theta) != (
        expected["w_omega"],
        expected["w_chi"],
        expected["w_alpha"],
        expected["w_theta"],
    ):
        failures.append(
            f"witnessGraph invariants mismatch: got {(w_omega, w_chi, w_alpha, w_theta)}"
        )
    if not (
        is_clique(witness_adj, expected["w_clique_witness"])
        and len(expected["w_clique_witness"]) == w_omega
    ):
        failures.append("Claimed clique witness {1, 4, 3} invalid")
    if not (
        is_indep(witness_adj, expected["w_indep_witness"])
        and len(expected["w_indep_witness"]) == w_alpha
    ):
        failures.append("Claimed independent-set witness {1, 0} invalid")
    if w_eft != expected["w_eft_schedule"]:
        failures.append(f"eftSelect mismatch: got {w_eft}")
    if not (is_indep(witness_adj, w_eft) and len(w_eft) == w_alpha == w_theta):
        failures.append("eftSelect failed optimality/independence check")
    if not is_clique_cover(witness_adj, len(w_eft), w_stab_cover):
        failures.append("EFT stabbing cliques failed clique-cover check")
    if w_greedy_coloring is None or not is_proper_coloring(
        witness_adj, w_omega, w_greedy_coloring
    ):
        failures.append("Reverse-PEO greedy coloring failed")
    if not (
        is_indep(witness_adj, w_fwd_indep)
        and is_clique_cover(witness_adj, len(w_fwd_indep), w_fwd_cover)
        and len(w_fwd_indep) == w_alpha == w_theta
    ):
        failures.append("Forward-PEO greedy IS/cover failed")
    if not w_helly:
        failures.append("witnessGraph failed 1D Helly property")

    return len(failures) == 0, failures, metrics


def main():
    c4_adj = make_cycle_graph(4)
    c5_adj = make_cycle_graph(5)
    witness_intervals = [
        (3, 6),  # 0
        (0, 2),  # 1
        (5, 7),  # 2
        (2, 5),  # 3
        (1, 4),  # 4
    ]
    expected = {
        "c5_omega": 2,
        "c5_chi": 3,
        "c5_alpha": 2,
        "c5_theta": 3,
        "w_omega": 3,
        "w_chi": 3,
        "w_alpha": 2,
        "w_theta": 2,
        "w_right_order": [1, 4, 3, 0, 2],
        "w_eft_schedule": [1, 0],
        "w_clique_witness": [1, 4, 3],
        "w_indep_witness": [1, 0],
    }

    main_ok, main_failures, metrics = verify_all_claims(
        c4_adj, c5_adj, witness_intervals, expected
    )
    print("Main claim passed:", main_ok)
    if main_failures:
        print("Main failures:", main_failures)

    # Negative controls: run the exact same checking procedure on corrupted inputs
    # Control A: chorded C_4 (becomes chordal, PEO, and interval)
    c4_chorded = [row[:] for row in c4_adj]
    c4_chorded[0][2] = True
    c4_chorded[2][0] = True
    ctrl_c4_ok, ctrl_c4_fail, _ = verify_all_claims(
        c4_chorded, c5_adj, witness_intervals, expected
    )

    # Control B: chorded C_5 (changes omega/chi and removes imperfection)
    c5_chorded = [row[:] for row in c5_adj]
    c5_chorded[0][2] = True
    c5_chorded[2][0] = True
    ctrl_c5_ok, ctrl_c5_fail, _ = verify_all_claims(
        c4_adj, c5_chorded, witness_intervals, expected
    )

    # Control C: shifted interval 1 from [0, 2] to [0, 3] (omega=chi=4, eft=[1, 2])
    corrupted_intervals = list(witness_intervals)
    corrupted_intervals[1] = (0, 3)
    ctrl_iv_ok, ctrl_iv_fail, _ = verify_all_claims(
        c4_adj, c5_adj, corrupted_intervals, expected
    )

    # Control D: shifted claimed invariant (omega=2 instead of 3)
    shifted_expected = dict(expected)
    shifted_expected["w_omega"] = 2
    ctrl_shift_ok, ctrl_shift_fail, _ = verify_all_claims(
        c4_adj, c5_adj, witness_intervals, shifted_expected
    )

    print("Control A (chorded C_4) rejected:", not ctrl_c4_ok, ctrl_c4_fail)
    print("Control B (chorded C_5) rejected:", not ctrl_c5_ok, ctrl_c5_fail)
    print("Control C (shifted interval) rejected:", not ctrl_iv_ok, ctrl_iv_fail)
    print("Control D (shifted invariant) rejected:", not ctrl_shift_ok, ctrl_shift_fail)

    all_controls_rejected = not (
        ctrl_c4_ok or ctrl_c5_ok or ctrl_iv_ok or ctrl_shift_ok
    )

    summary = {
        "result": "HOLDS" if main_ok else "FAILS",
        "checked": (
            "Exhaustive verification of C_4 (non-chordal, non-PEO, exact integer "
            "non-interval via difference-constraint Bellman-Ford), C_5 (non-chordal, "
            "non-PEO, non-interval, exact omega=2<3=chi and alpha=2<3=theta), and "
            "5-interval witnessGraph (interval, chordal, both endpoint PEOs, all 32 "
            "induced subgraphs perfect and dually perfect, exact omega=chi=3, "
            "alpha=theta=2, rightEndpointOrder=[1,4,3,0,2], eftSelect=[1,0], "
            "stabbing clique cover, reverse/forward PEO greedy algorithms, 1D Helly)"
        ),
        "not_checked": (
            "General theorems (i)-(vi) for arbitrary n and k >= 4, and Lean 4.37.1 "
            "compilation/axiom audit of IntervalChordal.lean (source file not attached)"
        ),
        "control": "REJECTED" if all_controls_rejected else "ACCEPTED",
        "numbers": (
            f"C4(chordal={metrics['c4']['chordal']},peo={metrics['c4']['has_peo']},"
            f"interval={metrics['c4']['interval']}); "
            f"C5(omega={metrics['c5']['omega']},chi={metrics['c5']['chi']},"
            f"alpha={metrics['c5']['alpha']},theta={metrics['c5']['theta']},"
            f"chordal={metrics['c5']['chordal']},interval={metrics['c5']['interval']}); "
            f"witness(omega={metrics['witness']['omega']},chi={metrics['witness']['chi']},"
            f"alpha={metrics['witness']['alpha']},theta={metrics['witness']['theta']},"
            f"right_order={metrics['witness']['right_order']},"
            f"eft={metrics['witness']['eft_schedule']},"
            f"stab_cover={metrics['witness']['stab_cover']})"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
