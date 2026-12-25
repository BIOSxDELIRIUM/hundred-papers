import itertools
import json


def build_iso_classes(max_n: int):
    """Exact enumeration and canonicalization of all simple graphs on 0 <= n <= max_n vertices."""
    pairs = {}
    pair_idx = {}
    canon = {}
    reps = {}
    orbit_sizes = {}

    for n in range(max_n + 1):
        p = [(u, v) for u in range(n) for v in range(u + 1, n)]
        pairs[n] = p
        pidx = {e: i for i, e in enumerate(p)}
        pair_idx[n] = pidx
        m = len(p)
        num_graphs = 1 << m

        if m == 0:
            canon[n] = [0]
            reps[n] = [0]
            orbit_sizes[n] = {0: 1}
            continue

        perm_emaps = []
        for perm in itertools.permutations(range(n)):
            emap = [0] * m
            for idx, (u, v) in enumerate(p):
                pu, pv = perm[u], perm[v]
                if pu > pv:
                    pu, pv = pv, pu
                emap[idx] = 1 << pidx[(pu, pv)]
            perm_emaps.append(tuple(emap))

        c = [-1] * num_graphs
        r = []
        osizes = {}
        for mask in range(num_graphs):
            if c[mask] != -1:
                continue
            r.append(mask)
            active_edges = [i for i in range(m) if (mask >> i) & 1]
            ocount = 0
            for emap in perm_emaps:
                pm = 0
                for e in active_edges:
                    pm |= emap[e]
                if c[pm] == -1:
                    c[pm] = mask
                    ocount += 1
                elif c[pm] != mask:
                    raise RuntimeError("Isomorphism orbit partition inconsistency")
            osizes[mask] = ocount

        if sum(osizes.values()) != num_graphs or -1 in c:
            raise RuntimeError(f"Incomplete canonicalization for n={n}")

        canon[n] = c
        reps[n] = r
        orbit_sizes[n] = osizes

    return {
        "pairs": pairs,
        "pair_idx": pair_idx,
        "canon": canon,
        "reps": reps,
        "orbit_sizes": orbit_sizes,
    }


def edges_to_mask(n: int, edges, pair_idx) -> int:
    mask = 0
    for u, v in edges:
        if u == v or not (0 <= u < n and 0 <= v < n):
            raise ValueError(f"Invalid edge ({u}, {v}) for n={n}")
        a, b = (u, v) if u < v else (v, u)
        mask |= 1 << pair_idx[n][(a, b)]
    return mask


def mask_to_adj(n: int, mask: int, pairs):
    adj = [[0] * n for _ in range(n)]
    for idx, (u, v) in enumerate(pairs[n]):
        if (mask >> idx) & 1:
            adj[u][v] = 1
            adj[v][u] = 1
    return adj


def mod2_step(n: int, mask: int, v: int, pairs, degree_bound: int) -> int:
    """Perform one mod2-YD step eliminating vertex v with deg(v) <= degree_bound."""
    adj = mask_to_adj(n, mask, pairs)
    if sum(adj[v]) > degree_bound:
        raise ValueError(f"Vertex {v} has degree {sum(adj[v])} > {degree_bound}")
    rem = [u for u in range(n) if u != v]
    new_mask = 0
    for idx, (i, j) in enumerate(pairs[n - 1]):
        u, w = rem[i], rem[j]
        if adj[u][w] ^ (adj[u][v] & adj[w][v]):
            new_mask |= 1 << idx
    return new_mask


def simulate_elimination_order(n: int, edges, order, degree_bound: int):
    """Independent adjacency-set simulator for a labeled mod2-YD elimination sequence."""
    active = set(range(n))
    adj = {u: set() for u in range(n)}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    for v in order:
        if v not in active or len(adj[v]) > degree_bound:
            return False, active, adj
        nbrs = list(adj[v])
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                u, w = nbrs[i], nbrs[j]
                if w in adj[u]:
                    adj[u].remove(w)
                    adj[w].remove(u)
                else:
                    adj[u].add(w)
                    adj[w].add(u)
        for u in nbrs:
            adj[u].remove(v)
        del adj[v]
        active.remove(v)
    return True, active, adj


def analyze_system(iso, max_n: int, degree_bound: int):
    """Compute exact reachable normal forms (up to isomorphism) for all n <= max_n."""
    pairs = iso["pairs"]
    canon = iso["canon"]
    reps = iso["reps"]

    normal_forms = {0: {0: frozenset({(0, 0)})}}
    reducible = {0: {0: True}}
    has_step_to_irred = {0: {0: False}}

    for n in range(1, max_n + 1):
        normal_forms[n] = {}
        reducible[n] = {}
        has_step_to_irred[n] = {}
        for rep in reps[n]:
            adj = mask_to_adj(n, rep, pairs)
            degs = [sum(row) for row in adj]
            valid_vs = [v for v in range(n) if degs[v] <= degree_bound]
            if not valid_vs:
                normal_forms[n][rep] = frozenset({(n, rep)})
                reducible[n][rep] = False
                has_step_to_irred[n][rep] = False
            else:
                nfs = set()
                step_irred = False
                for v in valid_vs:
                    child_mask = mod2_step(n, rep, v, pairs, degree_bound)
                    child_rep = canon[n - 1][child_mask]
                    nfs.update(normal_forms[n - 1][child_rep])
                    if not reducible[n - 1][child_rep]:
                        step_irred = True
                normal_forms[n][rep] = frozenset(nfs)
                reducible[n][rep] = (0, 0) in nfs
                has_step_to_irred[n][rep] = step_irred

    return {
        "normal_forms": normal_forms,
        "reducible": reducible,
        "has_step_to_irred": has_step_to_irred,
    }


def verify_classification_claim(
    iso,
    degree_bound: int,
    expected_n6_total: int,
    expected_n5_irred_reps: set,
    expected_n6_delta4_reps: set,
    expected_n6_extra_irred_reps: set,
    expected_n6_nonconf_rep: int,
    witness_edges,
    witness_bad_vertex: int,
    witness_good_order,
):
    """Run the full independent check of the n <= 6 classification claim."""
    res = analyze_system(iso, 6, degree_bound)
    normal_forms = res["normal_forms"]
    reducible = res["reducible"]
    has_step_to_irred = res["has_step_to_irred"]

    reasons = []
    iso_counts = {n: len(iso["reps"][n]) for n in range(1, 7)}
    irred_sets = {
        n: {r for r in iso["reps"][n] if not reducible[n][r]} for n in range(1, 7)
    }
    nonconf_sets = {
        n: {r for r in iso["reps"][n] if len(normal_forms[n][r]) > 1}
        for n in range(1, 7)
    }
    red_with_bad_step_n6 = {
        r
        for r in iso["reps"][6]
        if reducible[6][r] and has_step_to_irred[6][r]
    }

    if iso_counts[6] != expected_n6_total:
        reasons.append(f"n=6 iso count {iso_counts[6]} != {expected_n6_total}")

    for n in range(1, 5):
        if irred_sets[n]:
            reasons.append(f"n={n} has {len(irred_sets[n])} irreducible graphs (expected 0)")
        if nonconf_sets[n]:
            reasons.append(f"n={n} has {len(nonconf_sets[n])} non-confluent graphs (expected 0)")

    if irred_sets[5] != expected_n5_irred_reps:
        reasons.append(
            f"n=5 irreducible set mismatch: found {len(irred_sets[5])}, expected {len(expected_n5_irred_reps)}"
        )
    if nonconf_sets[5]:
        reasons.append(f"n=5 has {len(nonconf_sets[5])} non-confluent graphs (expected 0)")

    actual_n6_delta4 = {
        r
        for r in iso["reps"][6]
        if min(sum(row) for row in mask_to_adj(6, r, iso["pairs"])) >= 4
    }
    if len(actual_n6_delta4) != 4 or actual_n6_delta4 != expected_n6_delta4_reps:
        reasons.append(
            f"n=6 delta>=4 set mismatch: found {len(actual_n6_delta4)}, expected {len(expected_n6_delta4_reps)}"
        )

    expected_n6_irred = expected_n6_delta4_reps | expected_n6_extra_irred_reps
    if len(expected_n6_irred) != 7:
        reasons.append(f"Expected n=6 irreducible set has size {len(expected_n6_irred)} != 7")
    if irred_sets[6] != expected_n6_irred:
        reasons.append(
            f"n=6 irreducible set mismatch: found {len(irred_sets[6])} graphs, "
            f"symmetric diff size {len(irred_sets[6] ^ expected_n6_irred)}"
        )

    if nonconf_sets[6] != {expected_n6_nonconf_rep}:
        reasons.append(
            f"n=6 non-confluent set mismatch: found {len(nonconf_sets[6])} graphs, "
            f"expected unique rep {expected_n6_nonconf_rep}"
        )
    if red_with_bad_step_n6 != {expected_n6_nonconf_rep}:
        reasons.append(
            f"n=6 reducible-with-bad-step set mismatch: found {len(red_with_bad_step_n6)} graphs"
        )

    # Check explicit Proposition 2.1 witnesses for the claimed minimal non-confluent graph
    w_mask = edges_to_mask(6, witness_edges, iso["pair_idx"])
    if iso["canon"][6][w_mask] != expected_n6_nonconf_rep:
        reasons.append("Witness graph does not match expected minimal non-confluent rep")

    ok_a, active_a, adj_a = simulate_elimination_order(
        6, witness_edges, [witness_bad_vertex], degree_bound
    )
    if not ok_a or len(active_a) != 5:
        reasons.append("Bad-step witness failed to eliminate vertex")
    else:
        sorted_active = sorted(active_a)
        relabel = {old: i for i, old in enumerate(sorted_active)}
        rem_edges = [
            (relabel[u], relabel[w])
            for u in sorted_active
            for w in adj_a[u]
            if u < w
        ]
        rem_rep = iso["canon"][5][edges_to_mask(5, rem_edges, iso["pair_idx"])]
        if rem_rep not in expected_n5_irred_reps:
            reasons.append("Bad-step witness did not land in irreducible 5-vertex graph K_5")

    ok_b, active_b, _ = simulate_elimination_order(
        6, witness_edges, witness_good_order, degree_bound
    )
    if not ok_b or len(active_b) != 0:
        reasons.append("Good-order witness failed to reduce graph to empty")

    stats = {
        "iso_counts": iso_counts,
        "irred_counts": {n: len(irred_sets[n]) for n in range(1, 7)},
        "nonconf_counts": {n: len(nonconf_sets[n]) for n in range(1, 7)},
        "n6_delta4_count": len(actual_n6_delta4),
    }
    return len(reasons) == 0, reasons, stats


def main():
    iso = build_iso_classes(6)
    pidx = iso["pair_idx"]
    canon = iso["canon"]

    def canon_rep(n: int, edges) -> int:
        return canon[n][edges_to_mask(n, edges, pidx)]

    # Explicitly build all named graphs from their mathematical definitions
    k5_edges = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    k6_edges = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    k6_minus_e_edges = [e for e in k6_edges if e != (0, 1)]
    k6_minus_2k2_edges = [e for e in k6_edges if e not in {(0, 1), (2, 3)}]
    k6_minus_3k2_edges = [e for e in k6_edges if e not in {(0, 1), (2, 3), (4, 5)}]

    k5_disjoint_k1_edges = list(k5_edges)
    k5_plus_pendant_edges = k5_edges + [(0, 5)]
    k5_subdiv_edges = [e for e in k5_edges if e != (0, 1)] + [(0, 5), (1, 5)]

    k33_edges = [(u, w) for u in (0, 1, 2) for w in (3, 4, 5)]
    k33_plus_e_edges = k33_edges + [(0, 1)]

    k5_rep = canon_rep(5, k5_edges)
    delta4_reps = {
        canon_rep(6, k6_edges),
        canon_rep(6, k6_minus_e_edges),
        canon_rep(6, k6_minus_2k2_edges),
        canon_rep(6, k6_minus_3k2_edges),
    }
    extra_irred_reps = {
        canon_rep(6, k5_disjoint_k1_edges),
        canon_rep(6, k5_plus_pendant_edges),
        canon_rep(6, k5_subdiv_edges),
    }
    k33_rep = canon_rep(6, k33_edges)
    k33_plus_e_rep = canon_rep(6, k33_plus_e_edges)

    # 1. Main claim verification
    main_ok, main_reasons, stats = verify_classification_claim(
        iso=iso,
        degree_bound=3,
        expected_n6_total=156,
        expected_n5_irred_reps={k5_rep},
        expected_n6_delta4_reps=delta4_reps,
        expected_n6_extra_irred_reps=extra_irred_reps,
        expected_n6_nonconf_rep=k33_plus_e_rep,
        witness_edges=k33_plus_e_edges,
        witness_bad_vertex=2,
        witness_good_order=[3, 4, 2, 5, 0, 1],
    )
    print(f"MAIN CHECK: {'PASS' if main_ok else 'FAIL'}")
    print(f"  Iso counts (n=1..6):          {stats['iso_counts']}")
    print(f"  Irreducible counts (n=1..6):  {stats['irred_counts']}")
    print(f"  Non-confluent counts (n=1..6): {stats['nonconf_counts']}")
    print(f"  n=6 graphs with delta >= 4:   {stats['n6_delta4_count']}")
    if main_reasons:
        print(f"  Failure reasons: {main_reasons}")

    # 2. Negative controls using the exact same checking procedure
    controls = [
        (
            "corrupted_irreducible_list_replace_subdivK5_with_K33",
            dict(
                degree_bound=3,
                expected_n6_total=156,
                expected_n5_irred_reps={k5_rep},
                expected_n6_delta4_reps=delta4_reps,
                expected_n6_extra_irred_reps={
                    canon_rep(6, k5_disjoint_k1_edges),
                    canon_rep(6, k5_plus_pendant_edges),
                    k33_rep,
                },
                expected_n6_nonconf_rep=k33_plus_e_rep,
                witness_edges=k33_plus_e_edges,
                witness_bad_vertex=2,
                witness_good_order=[3, 4, 2, 5, 0, 1],
            ),
        ),
        (
            "corrupted_nonconfluent_graph_K33_instead_of_K33_plus_e",
            dict(
                degree_bound=3,
                expected_n6_total=156,
                expected_n5_irred_reps={k5_rep},
                expected_n6_delta4_reps=delta4_reps,
                expected_n6_extra_irred_reps=extra_irred_reps,
                expected_n6_nonconf_rep=k33_rep,
                witness_edges=k33_edges,
                witness_bad_vertex=2,
                witness_good_order=[3, 4, 2, 5, 0, 1],
            ),
        ),
        (
            "shifted_degree_bound_2_instead_of_3",
            dict(
                degree_bound=2,
                expected_n6_total=156,
                expected_n5_irred_reps={k5_rep},
                expected_n6_delta4_reps=delta4_reps,
                expected_n6_extra_irred_reps=extra_irred_reps,
                expected_n6_nonconf_rep=k33_plus_e_rep,
                witness_edges=k33_plus_e_edges,
                witness_bad_vertex=2,
                witness_good_order=[3, 4, 2, 5, 0, 1],
            ),
        ),
    ]

    rejected_count = 0
    for name, kwargs in controls:
        ctrl_ok, ctrl_reasons, _ = verify_classification_claim(iso=iso, **kwargs)
        rejected = not ctrl_ok
        if rejected:
            rejected_count += 1
        print(
            f"NEGATIVE CONTROL [{name}]: {'REJECTED' if rejected else 'ACCEPTED'} "
            f"({'; '.join(ctrl_reasons[:2])})"
        )

    all_controls_rejected = rejected_count == len(controls)

    summary = {
        "result": "HOLDS" if main_ok else "FAILS",
        "checked": (
            "Exhaustive classification of all non-isomorphic simple graphs on n <= 6 "
            "vertices under mod2-YD (deg <= 3): total isomorphism counts, exact "
            "reducibility/irreducibility, all 7 named irreducible 6-vertex graphs "
            "(4 with delta >= 4 plus K_5 u K_1, K_5 + pendant, single-edge subdivision "
            "of K_5), exact confluence via complete reachable normal-form sets across "
            "n <= 6, uniqueness of K_{3,3}+e as minimal non-confluent graph, and its "
            "explicit Proposition 2.1 witnesses"
        ),
        "not_checked": (
            "General theorems (1)-(6) for arbitrary n, Petersen family invariance, "
            "asymptotics for K_n, K_{m,m}, planar families, and polyhedra/fullerenes"
        ),
        "control": "REJECTED" if all_controls_rejected else "ACCEPTED",
        "numbers": (
            f"iso_counts_n1_to_6={[stats['iso_counts'][n] for n in range(1, 7)]}; "
            f"irred_counts_n1_to_6={[stats['irred_counts'][n] for n in range(1, 7)]}; "
            f"nonconf_counts_n1_to_6={[stats['nonconf_counts'][n] for n in range(1, 7)]}; "
            f"n6_delta_ge_4={stats['n6_delta4_count']}; "
            f"controls_rejected={rejected_count}/{len(controls)}"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
