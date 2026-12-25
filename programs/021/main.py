import json


def build_graph():
    """Build G = Q_3[K_2] directly from Theorem 1:
    V = {0,1}^3 x {0,1}, indexed by v = 2*x + b for x in 0..7, b in 0..1.
    Distinct (x,b) and (y,c) are adjacent iff x == y or x,y differ in 1 bit.
    """
    n = 16
    vertices = [(x, b) for x in range(8) for b in range(2)]
    adj = [0] * n
    for u, (x, b) in enumerate(vertices):
        for v, (y, c) in enumerate(vertices):
            if u == v:
                continue
            if x == y or (x ^ y).bit_count() == 1:
                adj[u] |= 1 << v
    return n, adj


def build_antichain(n, adj):
    """Build A = Q^(3)(G) union P directly from the abstract and Theorem 1:
    all independent triples of G together with the 16 pairs lying over
    opposite corners {x, x^7} of Q_3.
    """
    triples = []
    for i in range(n):
        for j in range(i + 1, n):
            if (adj[i] >> j) & 1:
                continue
            for k in range(j + 1, n):
                if ((adj[i] >> k) & 1) or ((adj[j] >> k) & 1):
                    continue
                triples.append((1 << i) | (1 << j) | (1 << k))

    antipodal_pairs = []
    for x in range(8):
        x_bar = x ^ 7
        if x < x_bar:
            for b in range(2):
                for c in range(2):
                    u = 2 * x + b
                    v = 2 * x_bar + c
                    antipodal_pairs.append((1 << u) | (1 << v))

    return triples + antipodal_pairs, len(triples), len(antipodal_pairs)


def is_connected(n, adj):
    if n == 0:
        return True
    visited = 1
    stack = [0]
    while stack:
        u = stack.pop()
        nbrs = adj[u] & ~visited
        while nbrs:
            lsb = nbrs & -nbrs
            v = lsb.bit_length() - 1
            visited |= lsb
            stack.append(v)
            nbrs ^= lsb
    return visited == (1 << n) - 1


def is_automorphism(n, adj, perm):
    if len(perm) != n or len(set(perm)) != n:
        return False
    if any(p < 0 or p >= n for p in perm):
        return False
    for u in range(n):
        pu = perm[u]
        for v in range(u + 1, n):
            pv = perm[v]
            if ((adj[u] >> v) & 1) != ((adj[pu] >> pv) & 1):
                return False
    return True


def find_automorphism_mapping(n, adj, src, dst):
    """Find an automorphism perm of (n, adj) with perm[src] == dst."""
    order = [src] + [v for v in range(n) if v != src]
    prev_adj_indices = []
    for k in range(n):
        uk = order[k]
        prev_adj_indices.append([j for j in range(k) if (adj[uk] >> order[j]) & 1])

    perm_order = [-1] * n
    perm_order[0] = dst

    def backtrack(k, placed_mask):
        if k == n:
            return True
        want = 0
        for j in prev_adj_indices[k]:
            want |= 1 << perm_order[j]
        for cand in range(n):
            bit = 1 << cand
            if placed_mask & bit:
                continue
            if (adj[cand] & placed_mask) == want:
                perm_order[k] = cand
                if backtrack(k + 1, placed_mask | bit):
                    return True
        perm_order[k] = -1
        return False

    if not backtrack(1, 1 << dst):
        return None

    perm = [-1] * n
    for k, u in enumerate(order):
        perm[u] = perm_order[k]
    if perm[src] != dst or not is_automorphism(n, adj, perm):
        return None
    return perm


def check_vertex_transitive(n, adj):
    """Verify vertex-transitivity directly: find automorphisms p_t mapping 0 -> t
    and verify p_v o p_u^{-1} is an automorphism mapping u -> v for all u, v.
    """
    if n == 0:
        return True, 0
    if len({m.bit_count() for m in adj}) != 1:
        return False, 0

    auts = []
    for t in range(n):
        p = find_automorphism_mapping(n, adj, 0, t)
        if p is None:
            return False, 0
        auts.append(p)

    inv_auts = []
    for p in auts:
        inv = [0] * n
        for i, pi in enumerate(p):
            inv[pi] = i
        inv_auts.append(inv)

    verified_pairs = 0
    for u in range(n):
        inv_u = inv_auts[u]
        for v in range(n):
            pv = auts[v]
            comp = [pv[inv_u[w]] for w in range(n)]
            if comp[u] != v or not is_automorphism(n, adj, comp):
                return False, 0
            verified_pairs += 1
    return True, verified_pairs


def enumerate_independent_sets(n, adj):
    """Exhaustively check all 2^n subsets of V for independence."""
    layer_counts = [0] * (n + 1)
    indep_sets = set()
    for mask in range(1 << n):
        m = mask
        is_indep = True
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if adj[v] & mask:
                is_indep = False
                break
            m ^= lsb
        if is_indep:
            indep_sets.add(mask)
            layer_counts[mask.bit_count()] += 1
    return indep_sets, layer_counts


def verify_claim(n, adj, antichain, expected_layer_counts, expected_antichain_size):
    """Independent end-to-end verifier for the finite claim."""
    failures = []

    if len(adj) != n:
        return False, ["wrong_vertex_count"], {}
    for u in range(n):
        if (adj[u] >> u) & 1:
            failures.append("self_loop")
        if adj[u] < 0 or adj[u] >= (1 << n):
            failures.append("invalid_neighbor_bit")
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) != ((adj[v] >> u) & 1):
                failures.append("asymmetric_adjacency")
    if failures:
        return False, failures, {}

    num_edges = sum(m.bit_count() for m in adj) // 2
    degrees = sorted({m.bit_count() for m in adj})
    connected = is_connected(n, adj)

    vt, verified_vt_pairs = check_vertex_transitive(n, adj)
    if not vt:
        failures.append("not_vertex_transitive")

    indep_sets, layer_counts = enumerate_independent_sets(n, adj)
    max_layer = max(layer_counts)
    if layer_counts != expected_layer_counts:
        failures.append(f"layer_counts_mismatch:{layer_counts}")
    if max_layer != max(expected_layer_counts):
        failures.append(f"max_layer_mismatch:{max_layer}")

    valid_masks = all(isinstance(s, int) and 0 <= s < (1 << n) for s in antichain)
    if not valid_masks:
        failures.append("invalid_antichain_mask")
    else:
        if len(antichain) != expected_antichain_size:
            failures.append(
                f"antichain_size_mismatch:{len(antichain)}!={expected_antichain_size}"
            )
        if len(set(antichain)) != len(antichain):
            failures.append("antichain_has_duplicates")
        if not all(s in indep_sets for s in antichain):
            failures.append("antichain_contains_non_independent_set")

        comparable_found = False
        m = len(antichain)
        for i in range(m):
            a = antichain[i]
            for j in range(i + 1, m):
                b = antichain[j]
                ab = a & b
                if ab == a or ab == b:
                    comparable_found = True
                    break
            if comparable_found:
                break
        if comparable_found:
            failures.append("antichain_has_comparable_pair")

        if len(set(antichain)) <= max_layer:
            failures.append(
                f"antichain_not_larger_than_max_layer:{len(set(antichain))}<={max_layer}"
            )

    stats = {
        "n": n,
        "edges": num_edges,
        "degrees": degrees,
        "connected": connected,
        "vertex_transitive": vt,
        "verified_vt_pairs": verified_vt_pairs,
        "total_subsets_checked": 1 << n,
        "total_independent_sets": len(indep_sets),
        "layer_counts": layer_counts,
        "max_layer": max_layer,
        "antichain_size": len(antichain),
    }
    return len(failures) == 0, failures, stats


def main():
    n, adj = build_graph()
    antichain, num_triples, num_antipodal_pairs = build_antichain(n, adj)
    expected_layers = [1, 16, 64, 64, 32] + [0] * 12

    main_ok, main_failures, stats = verify_claim(
        n, adj, antichain, expected_layers, expected_antichain_size=80
    )
    if num_triples != 64:
        main_ok = False
        main_failures.append(f"triple_count_mismatch:{num_triples}")
    if num_antipodal_pairs != 16:
        main_ok = False
        main_failures.append(f"antipodal_pair_count_mismatch:{num_antipodal_pairs}")

    print(f"Main verification: ok={main_ok}, failures={main_failures}")
    print(f"Stats: {stats}")

    # Negative controls using the exact same verify_claim procedure:
    # 1. Replace an antipodal pair with the non-antipodal independent pair {(000,0),(011,0)},
    #    which is contained in the independent triple {(000,0),(011,0),(101,0)}.
    bad_antichain_comp = list(antichain)
    bad_antichain_comp[-1] = (1 << (2 * 0 + 0)) | (1 << (2 * 3 + 0))

    # 2. Replace an antipodal pair with an adjacent twin pair {(000,0),(000,1)}.
    bad_antichain_nonindep = list(antichain)
    bad_antichain_nonindep[-1] = (1 << 0) | (1 << 1)

    # 3. Delete one edge (0, 1) from G, destroying vertex-transitivity.
    bad_adj = list(adj)
    bad_adj[0] &= ~(1 << 1)
    bad_adj[1] &= ~(1 << 0)

    controls = [
        (
            "comparable_pair_in_antichain",
            n,
            adj,
            bad_antichain_comp,
            expected_layers,
            80,
            "antichain_has_comparable_pair",
        ),
        (
            "non_independent_in_antichain",
            n,
            adj,
            bad_antichain_nonindep,
            expected_layers,
            80,
            "antichain_contains_non_independent_set",
        ),
        (
            "edge_deleted_not_vt",
            n,
            bad_adj,
            antichain,
            expected_layers,
            80,
            "not_vertex_transitive",
        ),
        (
            "shifted_antichain_size_81",
            n,
            adj,
            antichain,
            expected_layers,
            81,
            "antichain_size_mismatch:80!=81",
        ),
    ]

    all_controls_rejected = True
    for name, cn, cadj, canti, clayers, csize, expected_reason in controls:
        c_ok, c_failures, _ = verify_claim(cn, cadj, canti, clayers, csize)
        rejected_properly = (not c_ok) and (expected_reason in c_failures)
        print(
            f"Negative control [{name}]: ok={c_ok}, failures={c_failures}, "
            f"rejected_as_expected={rejected_properly}"
        )
        if not rejected_properly:
            all_controls_rejected = False

    summary = {
        "result": "HOLDS" if main_ok else "FAILS",
        "checked": (
            "Constructed G=Q_3[K_2] on 16 vertices; verified vertex-transitivity "
            "across all 256 ordered vertex pairs via automorphisms; exhaustively "
            "checked all 65,536 vertex subsets for independence and layer sizes "
            "0..16; verified the 80-set antichain (64 independent triples + 16 "
            "antipodal pairs) is independent, pairwise incomparable, and larger "
            "than max layer size 64."
        ),
        "not_checked": (
            "None for the main finite claim; exact width s(G) and smallest "
            "counterexample order are not claimed by the paper."
        ),
        "control": "REJECTED" if all_controls_rejected else "ACCEPTED",
        "numbers": (
            f"n={stats['n']}, edges={stats['edges']}, degrees={stats['degrees']}, "
            f"connected={stats['connected']}, vt_pairs_verified={stats['verified_vt_pairs']}, "
            f"subsets_checked={stats['total_subsets_checked']}, "
            f"layers_0_to_4={stats['layer_counts'][:5]}, "
            f"layers_5_to_16_sum={sum(stats['layer_counts'][5:])}, "
            f"total_indep={stats['total_independent_sets']}, "
            f"max_layer={stats['max_layer']}, "
            f"antichain_size={stats['antichain_size']} "
            f"(triples={num_triples}, antipodal_pairs={num_antipodal_pairs})"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
