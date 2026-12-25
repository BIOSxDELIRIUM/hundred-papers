#!/usr/bin/env python3
"""
Independent verification of the checkable parts of R(B_4, B_10) = 28:
1. Full verification of the lower bound R(B_4, B_10) >= 28 from definitions
   using the attached 27-vertex witness (./paper/anc/witness_b410_27v.json),
   cross-checked by two independent evaluators (bitmask + NumPy matrix squaring)
   and two graph6 decoders (standalone + NetworkX).
2. Verification of the witness's secondary properties (135 edges, 10-regularity,
   3-block circulant symmetry, all 351/351 single-edge criticality flips).
3. Partial upper-bound checks on N = 28:
   - Exact branch-and-bound proof that the 27-vertex witness cannot be extended
     by 1 vertex to a 28-vertex (B_4, B_10)-free graph (with positive control on
     the 26-vertex induced subgraph).
   - Exhaustive check of all 2^14 = 16,384 circulant graphs on 28 vertices.
4. Explicit negative controls using the exact same checking procedure on
   corrupted graphs (+1 edge, -1 edge, +1 isolated vertex) and shifted
   book parameters ((B_3, B_10) and (B_4, B_9)).
"""

import json
import sys
import numpy as np
import networkx as nx


WITNESS_PATH = "./paper/anc/witness_b410_27v.json"


def decode_graph6_standalone(s: str) -> tuple[int, list[int]]:
    """Decode a graph6 string (n <= 62) directly from the graph6 specification."""
    data = s.strip().encode("ascii")
    if not data:
        raise ValueError("Empty graph6 string")
    if data[0] == 126:
        raise ValueError("Extended graph6 header not expected for n <= 62")
    n = data[0] - 63
    if not (0 <= n <= 62):
        raise ValueError(f"Invalid graph6 vertex count: {n}")
    bits = []
    for byte in data[1:]:
        val = byte - 63
        if not (0 <= val < 64):
            raise ValueError(f"Invalid graph6 payload byte: {byte}")
        for shift in (5, 4, 3, 2, 1, 0):
            bits.append((val >> shift) & 1)
    need = n * (n - 1) // 2
    if len(bits) < need:
        raise ValueError(f"Truncated graph6 payload: {len(bits)} < {need}")
    if any(bits[need:]):
        raise ValueError("Non-zero padding bits in graph6 string")
    adj = [0] * n
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            idx += 1
    return n, adj


def check_book_ramsey_free(adj: list[int], red_book: int, blue_book: int) -> dict:
    """
    Directly check from definitions whether the graph given by bitmask adjacency
    list `adj` avoids a red B_{red_book} (edge with >= red_book common neighbors)
    and a blue B_{blue_book} (non-edge with >= blue_book common non-neighbors).
    """
    n = len(adj)
    all_mask = (1 << n) - 1
    for u in range(n):
        if (adj[u] >> u) & 1:
            raise ValueError(f"Self-loop at vertex {u}")
        if adj[u] & ~all_mask:
            raise ValueError(f"Out-of-range neighbor bit at vertex {u}")
    for u in range(n):
        for v in range(u + 1, n):
            if ((adj[u] >> v) & 1) != ((adj[v] >> u) & 1):
                raise ValueError(f"Asymmetric adjacency between {u} and {v}")

    comp = [all_mask ^ adj[u] ^ (1 << u) for u in range(n)]
    max_red_common = -1
    max_blue_common = -1
    red_violations = 0
    blue_violations = 0
    num_edges = 0
    num_non_edges = 0

    for u in range(n):
        au = adj[u]
        cu = comp[u]
        for v in range(u + 1, n):
            if (au >> v) & 1:
                num_edges += 1
                c_red = (au & adj[v]).bit_count()
                if c_red > max_red_common:
                    max_red_common = c_red
                if c_red >= red_book:
                    red_violations += 1
            else:
                num_non_edges += 1
                c_blue = (cu & comp[v]).bit_count()
                if c_blue > max_blue_common:
                    max_blue_common = c_blue
                if c_blue >= blue_book:
                    blue_violations += 1

    return {
        "is_free": (red_violations == 0 and blue_violations == 0),
        "max_red_common": max_red_common,
        "max_blue_common": max_blue_common,
        "red_violations": red_violations,
        "blue_violations": blue_violations,
        "num_edges": num_edges,
        "num_non_edges": num_non_edges,
    }


def check_book_ramsey_numpy(adj: list[int], red_book: int, blue_book: int) -> tuple[bool, int, int]:
    """Independent NumPy matrix-squaring verifier for (B_{red_book}, B_{blue_book})-freeness."""
    n = len(adj)
    A = np.zeros((n, n), dtype=np.int64)
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                A[u, v] = 1
    assert np.array_equal(A, A.T)
    assert np.all(np.diag(A) == 0)
    B = (1 - A) - np.eye(n, dtype=np.int64)
    A2 = A @ A
    B2 = B @ B
    red_vals = A2[A == 1]
    blue_vals = B2[B == 1]
    max_r = int(red_vals.max()) if red_vals.size > 0 else -1
    max_b = int(blue_vals.max()) if blue_vals.size > 0 else -1
    return (max_r < red_book and max_b < blue_book), max_r, max_b


def is_three_block_circulant(adj: list[int]) -> bool:
    """Check whether a 27-vertex graph is invariant under the 3x9 cyclic shift."""
    if len(adj) != 27:
        return False
    perm = [9 * (u // 9) + ((u % 9) + 1) % 9 for u in range(27)]
    for u in range(27):
        pu = perm[u]
        for v in range(u + 1, 27):
            pv = perm[v]
            if ((adj[u] >> v) & 1) != ((adj[pu] >> pv) & 1):
                return False
    return True


def check_single_edge_criticality(adj: list[int], red_book: int, blue_book: int) -> dict:
    """Test all C(n, 2) single-edge additions and deletions with check_book_ramsey_free."""
    n = len(adj)
    additions_total = 0
    additions_rejected = 0
    deletions_total = 0
    deletions_rejected = 0
    for u in range(n):
        for v in range(u + 1, n):
            was_edge = bool((adj[u] >> v) & 1)
            mod = adj.copy()
            mod[u] ^= 1 << v
            mod[v] ^= 1 << u
            res = check_book_ramsey_free(mod, red_book, blue_book)
            if was_edge:
                deletions_total += 1
                if not res["is_free"]:
                    deletions_rejected += 1
            else:
                additions_total += 1
                if not res["is_free"]:
                    additions_rejected += 1
    return {
        "additions_total": additions_total,
        "additions_rejected": additions_rejected,
        "deletions_total": deletions_total,
        "deletions_rejected": deletions_rejected,
    }


def find_one_vertex_extension(adj: list[int], red_book: int, blue_book: int) -> tuple[int | None, int]:
    """
    Exact branch-and-bound + unit propagation search deciding whether a
    (B_{red_book}, B_{blue_book})-free graph `adj` on n vertices can be extended
    by one new vertex to a (B_{red_book}, B_{blue_book})-free graph on n+1 vertices.
    Returns (neighbor_mask_of_new_vertex_or_None, dfs_nodes_visited).
    """
    n = len(adj)
    all_mask = (1 << n) - 1
    comp = [all_mask ^ adj[u] ^ (1 << u) for u in range(n)]
    forbid_11 = [0] * n
    forbid_00 = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] >> v) & 1:
                if (adj[u] & adj[v]).bit_count() >= red_book - 1:
                    forbid_11[u] |= 1 << v
                    forbid_11[v] |= 1 << u
            else:
                if (comp[u] & comp[v]).bit_count() >= blue_book - 1:
                    forbid_00[u] |= 1 << v
                    forbid_00[v] |= 1 << u

    nodes = 0

    def propagate(T: int, F: int) -> tuple[int, int] | None:
        while True:
            if T & F:
                return None
            new_T, new_F = T, F

            t_cur = T
            while t_cur:
                lsb = t_cur & -t_cur
                u = lsb.bit_length() - 1
                t_cur ^= lsb
                new_F |= forbid_11[u]
                c = (adj[u] & T).bit_count()
                if c >= red_book:
                    return None
                if c == red_book - 1:
                    new_F |= adj[u] & ~T

            f_cur = F
            while f_cur:
                lsb = f_cur & -f_cur
                u = lsb.bit_length() - 1
                f_cur ^= lsb
                new_T |= forbid_00[u]
                c = (comp[u] & F).bit_count()
                if c >= blue_book:
                    return None
                if c == blue_book - 1:
                    new_T |= comp[u] & ~F

            unassigned = all_mask ^ (T | F)
            u_cur = unassigned
            while u_cur:
                lsb = u_cur & -u_cur
                u = lsb.bit_length() - 1
                u_cur ^= lsb
                if (adj[u] & T).bit_count() >= red_book:
                    new_F |= lsb
                if (comp[u] & F).bit_count() >= blue_book:
                    new_T |= lsb

            if new_T == T and new_F == F:
                return T, F
            T, F = new_T, new_F

    def dfs(T: int, F: int) -> int | None:
        nonlocal nodes
        nodes += 1
        res = propagate(T, F)
        if res is None:
            return None
        T, F = res
        unassigned = all_mask ^ (T | F)
        if unassigned == 0:
            return T
        best_u = -1
        best_score = -1
        u_cur = unassigned
        while u_cur:
            lsb = u_cur & -u_cur
            u = lsb.bit_length() - 1
            u_cur ^= lsb
            score = ((forbid_11[u] | forbid_00[u]) & unassigned).bit_count()
            if score > best_score:
                best_score = score
                best_u = u
        bit = 1 << best_u
        ans = dfs(T | bit, F)
        if ans is not None:
            return ans
        return dfs(T, F | bit)

    sol = dfs(0, 0)
    return sol, nodes


def build_extended_graph(adj: list[int], new_mask: int) -> list[int]:
    n = len(adj)
    ext = adj.copy() + [new_mask]
    for u in range(n):
        if (new_mask >> u) & 1:
            ext[u] |= 1 << n
    return ext


def search_circulants(n: int, red_book: int, blue_book: int) -> tuple[int, list[int]]:
    """
    Exhaustively check all 2^(n // 2) circulant graphs on n vertices for
    (B_{red_book}, B_{blue_book})-freeness.
    """
    half = n // 2
    all_mask = (1 << n) - 1
    gen_masks = [(1 << d) | (1 << (n - d)) for d in range(1, half + 1)]

    total = 1 << half
    adj0_table = [0] * total
    for bit_idx in range(half):
        step = 1 << bit_idx
        gm = gen_masks[bit_idx]
        for base in range(step):
            adj0_table[base | step] = adj0_table[base] | gm

    survivors = []
    for mask in range(total):
        adj0 = adj0_table[mask]
        comp0 = all_mask ^ adj0 ^ 1
        ok = True
        for v in range(1, half + 1):
            adj_v = ((adj0 << v) | (adj0 >> (n - v))) & all_mask
            if (adj0 >> v) & 1:
                if (adj0 & adj_v).bit_count() >= red_book:
                    ok = False
                    break
            else:
                comp_v = all_mask ^ adj_v ^ (1 << v)
                if (comp0 & comp_v).bit_count() >= blue_book:
                    ok = False
                    break
        if ok:
            full_adj = [((adj0 << u) | (adj0 >> (n - u))) & all_mask for u in range(n)]
            res = check_book_ramsey_free(full_adj, red_book, blue_book)
            assert res["is_free"], "Internal consistency failure in circulant search"
            survivors.append(mask)
    return total, survivors


def main() -> None:
    # 1. Load and independently decode the 27-vertex witness graph
    with open(WITNESS_PATH, "r", encoding="utf-8") as fh:
        witness_json = json.load(fh)
    g6 = witness_json["witness_b410_27v.g6"]
    n, adj = decode_graph6_standalone(g6)

    # Cross-check graph6 decoding against NetworkX
    G_nx = nx.from_graph6_bytes(g6.strip().encode("ascii"))
    assert G_nx.number_of_nodes() == n, "Graph6 decoder vertex count mismatch"
    for u in range(n):
        nx_mask = 0
        for v in G_nx.neighbors(u):
            nx_mask |= 1 << v
        assert nx_mask == adj[u], f"Graph6 decoder adjacency mismatch at vertex {u}"

    # 2. Verify (B_4, B_10)-freeness by two independent implementations
    witness_res = check_book_ramsey_free(adj, 4, 10)
    np_is_free, np_max_r, np_max_b = check_book_ramsey_numpy(adj, 4, 10)
    assert witness_res["is_free"] == np_is_free
    assert witness_res["max_red_common"] == np_max_r
    assert witness_res["max_blue_common"] == np_max_b

    degrees = [m.bit_count() for m in adj]
    is_3block = is_three_block_circulant(adj)
    crit = check_single_edge_criticality(adj, 4, 10)

    print(
        f"Witness n={n}, edges={witness_res['num_edges']}, "
        f"deg_range=[{min(degrees)},{max(degrees)}], 3block_circulant={is_3block}, "
        f"max_red_common={witness_res['max_red_common']}, "
        f"max_blue_common={witness_res['max_blue_common']}, "
        f"is_(B4,B10)_free={witness_res['is_free']}"
    )
    print(
        f"Single-edge criticality: additions_rejected={crit['additions_rejected']}/{crit['additions_total']}, "
        f"deletions_rejected={crit['deletions_rejected']}/{crit['deletions_total']}"
    )

    # 3. Partial upper-bound checks on N = 28
    ext28_sol, ext28_nodes = find_one_vertex_extension(adj, 4, 10)
    ext28_valid = False
    if ext28_sol is not None:
        ext28_adj = build_extended_graph(adj, ext28_sol)
        ext28_valid = check_book_ramsey_free(ext28_adj, 4, 10)["is_free"]
        assert ext28_valid, "Internal error: extension solver returned invalid graph"

    # Positive control for the extension solver: deleting vertex 26 from valid G_27
    # must leave an extendable 26-vertex graph.
    ext26_control_ok = False
    ext26_nodes = 0
    if witness_res["is_free"] and n == 27:
        mask26 = (1 << 26) - 1
        adj26 = [m & mask26 for m in adj[:26]]
        ext26_sol, ext26_nodes = find_one_vertex_extension(adj26, 4, 10)
        if ext26_sol is not None:
            ext26_adj = build_extended_graph(adj26, ext26_sol)
            ext26_control_ok = check_book_ramsey_free(ext26_adj, 4, 10)["is_free"]
        assert ext26_control_ok, "Positive control failed: G_26 should extend to 27 vertices"

    # Exhaustive circulant check on N = 28 (with positive sanity check on N = 11)
    circ11_total, circ11_surv = search_circulants(11, 4, 10)
    assert len(circ11_surv) > 0, "Positive sanity check failed: N=11 has (B4,B10)-free circulants"
    circ28_total, circ28_surv = search_circulants(28, 4, 10)

    print(
        f"Partial upper-bound checks: witness_27->28_ext={ext28_valid} (nodes={ext28_nodes}, "
        f"26->27_pos_ctrl={ext26_control_ok} nodes={ext26_nodes}); "
        f"circulants_28_survivors={len(circ28_surv)}/{circ28_total} "
        f"(N=11_pos_ctrl={len(circ11_surv)}/{circ11_total})"
    )

    # 4. Negative controls using the exact same checking procedure check_book_ramsey_free
    first_non_edge = None
    first_edge = None
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] >> v) & 1:
                if first_edge is None:
                    first_edge = (u, v)
            else:
                if first_non_edge is None:
                    first_non_edge = (u, v)
        if first_edge is not None and first_non_edge is not None:
            break

    # Control 1: corrupt witness by adding 1 edge
    adj_plus1 = adj.copy()
    u0, v0 = first_non_edge
    adj_plus1[u0] |= 1 << v0
    adj_plus1[v0] |= 1 << u0
    ctrl1 = check_book_ramsey_free(adj_plus1, 4, 10)

    # Control 2: corrupt witness by deleting 1 edge
    adj_minus1 = adj.copy()
    u1, v1 = first_edge
    adj_minus1[u1] ^= 1 << v1
    adj_minus1[v1] ^= 1 << u1
    ctrl2 = check_book_ramsey_free(adj_minus1, 4, 10)

    # Control 3: shifted red parameter B_3 instead of B_4 on unmodified witness
    ctrl3 = check_book_ramsey_free(adj, 3, 10)

    # Control 4: shifted blue parameter B_9 instead of B_10 on unmodified witness
    ctrl4 = check_book_ramsey_free(adj, 4, 9)

    # Control 5: corrupted 28-vertex graph (witness + 1 isolated vertex)
    adj_28_iso = adj.copy() + [0]
    ctrl5 = check_book_ramsey_free(adj_28_iso, 4, 10)

    controls_rejected = (
        (not ctrl1["is_free"])
        and (not ctrl2["is_free"])
        and (not ctrl3["is_free"])
        and (not ctrl4["is_free"])
        and (not ctrl5["is_free"])
    )
    control_status = "REJECTED" if controls_rejected else "ACCEPTED"

    print(
        f"Negative controls (all must be False): "
        f"+1_edge={ctrl1['is_free']}, -1_edge={ctrl2['is_free']}, "
        f"shift_B3={ctrl3['is_free']}, shift_B9={ctrl4['is_free']}, "
        f"28v_iso={ctrl5['is_free']} -> {control_status}"
    )

    # 5. Final verdict
    lower_bound_holds = (n == 27 and witness_res["is_free"])
    upper_counterexample = ext28_valid or (len(circ28_surv) > 0)

    if (not lower_bound_holds) or upper_counterexample:
        result = "FAILS"
    else:
        result = "PART"

    summary = {
        "result": result,
        "checked": (
            "Full lower bound R(B_4, B_10) >= 28 via attached 27-vertex witness "
            "(dual decoders, dual evaluators, 3-block circulant check, all 351 single-edge flips, "
            "and exact non-extendability to 28 vertices); partial upper bound via exhaustive check "
            "of all 16,384 circulant graphs on 28 vertices"
        ),
        "not_checked": (
            "Full upper bound R(B_4, B_10) <= 28 across general 28-vertex graphs "
            "(Lean 4 proofs, 160,745 W17 certificates, 10,739 exact Farkas duals, and "
            "49 dual SAT/cake_lpr refutations are not attached and exceed 1 core / 9 min from scratch)"
        ),
        "control": control_status,
        "numbers": (
            f"n={n}, edges={witness_res['num_edges']}, deg={min(degrees)}..{max(degrees)}, "
            f"3block_circulant={is_3block}, max_red_common={witness_res['max_red_common']}, "
            f"max_blue_common={witness_res['max_blue_common']}, "
            f"crit_add_rej={crit['additions_rejected']}/{crit['additions_total']}, "
            f"crit_del_rej={crit['deletions_rejected']}/{crit['deletions_total']}, "
            f"ext28_found={ext28_valid} (dfs_nodes={ext28_nodes}), "
            f"circ28_found={len(circ28_surv)}/{circ28_total}, "
            f"neg_controls_rejected={int(not ctrl1['is_free'])+int(not ctrl2['is_free'])+int(not ctrl3['is_free'])+int(not ctrl4['is_free'])+int(not ctrl5['is_free'])}/5"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
