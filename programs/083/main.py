import json
from collections import deque


def cycle_vertices_walk(out):
    """Find all vertices on directed cycles in a graph of outdegree <= 1 via path walking."""
    n = len(out)
    state = [0] * n  # 0: unvisited, 1: active path, 2: done
    cyc = []
    for start in range(n):
        if state[start] != 0 or out[start] == -1:
            continue
        path = []
        pos = {}
        u = start
        while u != -1 and out[u] != -1 and state[u] == 0:
            state[u] = 1
            pos[u] = len(path)
            path.append(u)
            u = out[u]
        if u != -1 and state[u] == 1:
            cyc.extend(path[pos[u]:])
        for v in path:
            state[v] = 2
    cyc.sort()
    return cyc


def cycle_vertices_prune(out):
    """Find all vertices on directed cycles in a graph of outdegree <= 1 via indegree pruning."""
    n = len(out)
    indeg = [0] * n
    active = []
    for u in range(n):
        if out[u] != -1:
            active.append(u)
            v = out[u]
            if out[v] != -1:
                indeg[v] += 1
    q = deque(u for u in active if indeg[u] == 0)
    removed = [False] * n
    while q:
        u = q.popleft()
        removed[u] = True
        v = out[u]
        if out[v] != -1:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    return [u for u in active if not removed[u]]


def run_bg_algorithm(k, n, mode="lowest", step=1):
    """Run Butler-Graham Section 2.1 algorithm from scratch.

    mode='lowest': lowest uncrossed row i (0 -> k-1).
    mode='highest': highest uncrossed row i (k-1 -> 0).
    step: weight increment per round (+1 or -1).
    """
    N = k * n
    phi = [None] * N
    if mode == "lowest":
        row = [0] * n
    elif mode == "highest":
        row = [k - 1] * n
    else:
        raise ValueError(f"Unknown mode: {mode}")

    weight = 0
    round_sizes = []
    disagreements = 0
    remaining = N

    while remaining > 0:
        out = [-1] * n
        for j in range(n):
            r = row[j]
            if 0 <= r < k:
                out[j] = (r + k * j) % n

        cyc_w = cycle_vertices_walk(out)
        cyc_p = cycle_vertices_prune(out)
        if cyc_w != cyc_p:
            disagreements += 1
        if not cyc_w:
            raise RuntimeError(
                f"Stalled with {remaining} uncrossed cells for (k={k}, n={n}, mode={mode})"
            )

        for j in cyc_w:
            r = row[j]
            a = r + k * j
            if phi[a] is not None:
                raise RuntimeError(f"Duplicate assignment at a={a} for ({k},{n})")
            phi[a] = weight
            row[j] += 1 if mode == "lowest" else -1
            remaining -= 1

        round_sizes.append(len(cyc_w))
        weight += step

    return phi, round_sizes, disagreements


def check_def1(phi, k, n):
    """Verify Definition 1 of Butler & Graham (2010): multiset equality (i) and strict block increase (ii)."""
    N = k * n
    if len(phi) != N or any(v is None for v in phi):
        return False, False, False
    ok_i = True
    ok_ii = True
    for ell in range(n):
        col = [phi[ell + i * n] for i in range(k)]
        blk = [phi[k * ell + t] for t in range(k)]
        if sorted(col) != sorted(blk):
            ok_i = False
        if any(blk[t] >= blk[t + 1] for t in range(k - 1)):
            ok_ii = False
    return (ok_i and ok_ii), ok_i, ok_ii


def symmetry_analysis(phi):
    """Check whether phi(i) + phi(N - 1 - i) is independent of i."""
    N = len(phi)
    base = phi[0] + phi[N - 1]
    bad = [i for i in range(N) if phi[i] + phi[N - 1 - i] != base]
    pair_sums = sorted(set(phi[i] + phi[N - 1 - i] for i in range(N)))
    is_sym = len(pair_sums) == 1
    return is_sym, base, bad, pair_sums


def check_counterexample_claim(phi, k, n, expected_bad, expected_base, expected_bad_sum):
    """Unified checker used for both the main claim and negative controls."""
    N = k * n
    def1_ok, ok_i, ok_ii = check_def1(phi, k, n)
    is_sym, base, bad, pair_sums = symmetry_analysis(phi)
    base_ok = base == expected_base
    bad_set_ok = bad == expected_bad
    bad_sum_ok = bool(bad) and all(
        phi[i] + phi[N - 1 - i] == expected_bad_sum for i in bad
    )
    accepted = def1_ok and (not is_sym) and base_ok and bad_set_ok and bad_sum_ok
    return accepted, {
        "def1_ok": def1_ok,
        "def1_i": ok_i,
        "def1_ii": ok_ii,
        "is_sym": is_sym,
        "base": base,
        "bad": bad,
        "pair_sums": pair_sums,
    }


def compute_shuffling_map_f(phi, k, n):
    """Construct the bijection f mapping each column to its block in increasing order of weight."""
    N = k * n
    f = [None] * N
    for ell in range(n):
        col_indices = [ell + i * n for i in range(k)]
        col_sorted = sorted(col_indices, key=lambda idx: (phi[idx], idx))
        for t, src in enumerate(col_sorted):
            f[src] = k * ell + t
    return f


def count_cycles(perm):
    n = len(perm)
    seen = [False] * n
    cycles = []
    for i in range(n):
        if not seen[i]:
            cyc = []
            u = i
            while not seen[u]:
                seen[u] = True
                cyc.append(u)
                u = perm[u]
            cycles.append(cyc)
    return cycles


def main():
    failures = []
    total_disagreements = 0

    # 1. Main counterexample: (k, n) = (6, 32), N = 192
    phi_6_32, rounds_6_32, d = run_bg_algorithm(6, 32, mode="lowest", step=1)
    total_disagreements += d

    ce_ok, ce_info = check_counterexample_claim(
        phi_6_32,
        k=6,
        n=32,
        expected_bad=[38, 76, 115, 153],
        expected_base=14,
        expected_bad_sum=13,
    )
    if not ce_ok:
        failures.append(f"(6,32) main counterexample check failed: {ce_info}")

    expected_vals_6_32 = {0: 0, 191: 14, 38: 3, 153: 10, 76: 7, 115: 6}
    for idx, val in expected_vals_6_32.items():
        if phi_6_32[idx] != val:
            failures.append(f"phi_6_32[{idx}] = {phi_6_32[idx]}, expected {val}")

    expected_rounds_6_32 = [1, 6, 15, 21, 15, 12, 16, 21, 15, 12, 16, 20, 15, 6, 1]
    if len(rounds_6_32) != 15 or rounds_6_32 != expected_rounds_6_32:
        failures.append(
            f"(6,32) round sizes = {rounds_6_32}, expected {expected_rounds_6_32}"
        )

    # Cross-check against Tables 1 and 2 printed in the paper
    tab_left = [
        [0, 1, 3, 4, 1, 2, 1, 2, 2, 3, 2, 3, 3, 4, 3, 4],
        [1, 2, 4, 5, 2, 3, 2, 3, 3, 4, 3, 4, 4, 5, 4, 5],
        [7, 8, 6, 7, 6, 7, 3, 5, 7, 8, 5, 6, 5, 6, 6, 7],
        [8, 9, 7, 8, 7, 8, 5, 6, 8, 9, 6, 7, 6, 7, 7, 8],
        [10, 11, 10, 11, 9, 10, 11, 12, 10, 11, 10, 11, 7, 9, 11, 12],
        [11, 12, 11, 12, 10, 11, 12, 13, 11, 12, 11, 12, 9, 10, 12, 13],
    ]
    tab_right = [
        [1, 2, 4, 5, 2, 3, 2, 3, 1, 2, 3, 4, 2, 3, 2, 3],
        [2, 3, 5, 6, 3, 4, 3, 4, 2, 3, 4, 5, 3, 4, 3, 4],
        [6, 7, 7, 8, 7, 8, 5, 6, 8, 9, 6, 7, 6, 7, 5, 6],
        [7, 8, 8, 9, 8, 9, 6, 7, 9, 10, 7, 8, 7, 8, 6, 7],
        [9, 10, 9, 10, 10, 11, 10, 11, 11, 12, 11, 12, 9, 10, 12, 13],
        [10, 11, 10, 11, 11, 12, 11, 12, 12, 13, 12, 13, 10, 11, 13, 14],
    ]
    phi_from_tables = [None] * 192
    for i in range(6):
        row_full = tab_left[i] + tab_right[i]
        for j in range(32):
            phi_from_tables[i + 6 * j] = row_full[j]
    table_matches = phi_6_32 == phi_from_tables
    if not table_matches:
        mismatches = [a for a in range(192) if phi_6_32[a] != phi_from_tables[a]]
        failures.append(f"Printed Tables 1-2 mismatch at subscripts: {mismatches[:10]}")

    # 2. Highest-cell variants for (6, 32)
    h_inc, _, d1 = run_bg_algorithm(6, 32, mode="highest", step=1)
    h_dec, _, d2 = run_bg_algorithm(6, 32, mode="highest", step=-1)
    total_disagreements += d1 + d2
    h_ref = [max(h_inc) - x for x in h_inc]

    if h_inc != [phi_6_32[191 - i] for i in range(192)]:
        failures.append("Highest-increasing h does not equal phi(191 - i)")
    if h_dec != [-x for x in h_inc]:
        failures.append("Highest-decreasing does not equal -h")

    h_inc_sym, h_inc_base, h_inc_bad, _ = symmetry_analysis(h_inc)
    h_inc_def1, _, h_inc_def1_ii = check_def1(h_inc, 6, 32)
    if h_inc_sym or h_inc_base != 14 or h_inc_bad != [38, 76, 115, 153] or h_inc_def1 or h_inc_def1_ii:
        failures.append(
            f"Highest-increasing check failed: sym={h_inc_sym}, base={h_inc_base}, bad={h_inc_bad}, def1={h_inc_def1}"
        )

    h_dec_ok, h_dec_info = check_counterexample_claim(
        h_dec, 6, 32, [38, 76, 115, 153], -14, -13
    )
    if not h_dec_ok:
        failures.append(f"Highest-decreasing check failed: {h_dec_info}")

    h_ref_ok, h_ref_info = check_counterexample_claim(
        h_ref, 6, 32, [38, 76, 115, 153], 14, 15
    )
    if not h_ref_ok or (h_ref[38], h_ref[153]) != (4, 11):
        failures.append(f"Highest-reflected check failed: {h_ref_info}")

    # Check phi_up + phi_down symmetry
    sum_dec = [phi_6_32[i] + h_dec[i] for i in range(192)]
    sum_ref = [phi_6_32[i] + h_ref[i] for i in range(192)]
    s_dec_sym, s_dec_base, _, _ = symmetry_analysis(sum_dec)
    s_ref_sym, s_ref_base, _, _ = symmetry_analysis(sum_ref)
    if not (s_dec_sym and s_dec_base == 0 and s_ref_sym and s_ref_base == 28):
        failures.append("phi_up + phi_down symmetry check failed")
    if not (check_def1(sum_dec, 6, 32)[0] and check_def1(sum_ref, 6, 32)[0]):
        failures.append("phi_up + phi_down Definition 1 check failed")

    # 3. Full scan of all pairs (k, n) with k >= 1, n >= 1, k * n <= 400
    asymmetric_pairs = []
    def1_failures_scan = []
    count_k1 = 0
    count_kge2 = 0
    phi_6_64 = None
    rounds_6_64 = None

    for k in range(1, 401):
        for n in range(1, 400 // k + 1):
            if k == 1:
                count_k1 += 1
            else:
                count_kge2 += 1
            phi, r_sizes, d_scan = run_bg_algorithm(k, n, mode="lowest", step=1)
            total_disagreements += d_scan
            def1_ok, _, _ = check_def1(phi, k, n)
            if not def1_ok:
                def1_failures_scan.append((k, n))
            is_sym, _, _, _ = symmetry_analysis(phi)
            if not is_sym:
                asymmetric_pairs.append((k, n))
            if (k, n) == (6, 64):
                phi_6_64 = phi
                rounds_6_64 = r_sizes

    if count_k1 != 400 or count_kge2 != 2068:
        failures.append(f"Pair count mismatch: k=1 -> {count_k1}, k>=2 -> {count_kge2}")
    if def1_failures_scan:
        failures.append(f"Definition 1 failed in scan for: {def1_failures_scan[:10]}")
    if asymmetric_pairs != [(6, 32), (6, 64)]:
        failures.append(f"Asymmetric pairs for kn<=400: {asymmetric_pairs}, expected [(6, 32), (6, 64)]")

    # Verify (6, 64) details reported in Section 5
    if phi_6_64 is not None:
        ok_6_64, info_6_64 = check_counterexample_claim(
            phi_6_64, 6, 64, [76, 153, 230, 307], 17, 16
        )
        vals_6_64 = {0: 0, 383: 17, 76: 9, 307: 7, 153: 12, 230: 4}
        vals_ok = all(phi_6_64[idx] == val for idx, val in vals_6_64.items())
        if not ok_6_64 or not vals_ok or len(rounds_6_64) != 18 or max(phi_6_64) != 17:
            failures.append(f"(6,64) detail check failed: ok={ok_6_64}, rounds={len(rounds_6_64)}, info={info_6_64}")

    # 4. Anchor tables from Butler & Graham (2010)
    anchors = {
        (3, 4): [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2],
        (6, 4): [0, 1, 4, 5, 6, 7, 1, 2, 5, 6, 7, 8, 1, 2, 3, 4, 7, 8, 2, 3, 4, 5, 8, 9],
        (4, 8): [
            0, 1, 2, 3, 1, 2, 3, 4, 2, 3, 4, 5, 3, 4, 5, 6,
            1, 2, 3, 4, 2, 3, 4, 5, 3, 4, 5, 6, 4, 5, 6, 7,
        ],
    }
    for (ak, an), expected_phi in anchors.items():
        got_phi, _, d_a = run_bg_algorithm(ak, an, mode="lowest", step=1)
        total_disagreements += d_a
        if got_phi != expected_phi:
            failures.append(f"Anchor table ({ak},{an}) mismatch")

    # 5. Observation 3 bijection f for (6, 32)
    f_map = compute_shuffling_map_f(phi_6_32, 6, 32)
    f_is_bijection = sorted(f_map) == list(range(192))
    f_preserves_phi = all(phi_6_32[f_map[a]] == phi_6_32[a] for a in range(192))
    f_sym_violations = sum(1 for i in range(192) if f_map[191 - i] != 191 - f_map[i])
    f_cycles = count_cycles(f_map)
    f_fixed = sorted(i for i in range(192) if f_map[i] == i)
    if not (
        f_is_bijection
        and f_preserves_phi
        and f_sym_violations == 0
        and len(f_cycles) == 42
        and f_fixed == [0, 38, 76, 115, 153, 191]
    ):
        failures.append(
            f"Observation 3 map f check failed: bij={f_is_bijection}, pres={f_preserves_phi}, "
            f"sym_viol={f_sym_violations}, cycles={len(f_cycles)}, fixed={f_fixed}"
        )

    if total_disagreements != 0:
        failures.append(f"Cycle-finder disagreement count = {total_disagreements}")

    # 6. NEGATIVE CONTROLS (using the exact same checking procedures)
    # Control 1: Corrupt a single entry of phi_6_32 (breaks Definition 1 and symmetry set)
    phi_ctrl1 = list(phi_6_32)
    phi_ctrl1[1] += 1
    ctrl1_def1_ok, _, _ = check_def1(phi_ctrl1, 6, 32)
    ctrl1_ce_ok, _ = check_counterexample_claim(
        phi_ctrl1, 6, 32, [38, 76, 115, 153], 14, 13
    )

    # Control 2: Symmetrized valid shuffling weight function (must be rejected as a counterexample)
    ctrl2_ce_ok, ctrl2_info = check_counterexample_claim(
        sum_ref, 6, 32, [38, 76, 115, 153], 14, 13
    )
    ctrl2_asym = not ctrl2_info["is_sym"]

    # Control 3: Shifted parameter (6, 31) (must be rejected as a counterexample)
    phi_6_31, _, _ = run_bg_algorithm(6, 31, mode="lowest", step=1)
    ctrl3_is_sym, _, ctrl3_bad, _ = symmetry_analysis(phi_6_31)
    ctrl3_asym = not ctrl3_is_sym

    controls_all_rejected = (
        (not ctrl1_def1_ok)
        and (not ctrl1_ce_ok)
        and (not ctrl2_ce_ok)
        and (not ctrl2_asym)
        and (not ctrl3_asym)
    )

    # Print diagnostics
    print(f"(6,32): rounds={len(rounds_6_32)}, min={min(phi_6_32)}, max={max(phi_6_32)}, def1={ce_info['def1_ok']}")
    print(f"(6,32): phi(0)+phi(191)={phi_6_32[0]}+{phi_6_32[191]}={phi_6_32[0]+phi_6_32[191]}, "
          f"phi(38)+phi(153)={phi_6_32[38]}+{phi_6_32[153]}={phi_6_32[38]+phi_6_32[153]}, "
          f"bad={ce_info['bad']}, tables_match={table_matches}")
    print(f"(6,32) highest-cell: inc_bad={h_inc_bad} (def1={h_inc_def1}), "
          f"dec_ok={h_dec_ok}, ref_ok={h_ref_ok}")
    print(f"Scan kn<=400: k=1 count={count_k1}, k>=2 count={count_kge2}, "
          f"asymmetric={asymmetric_pairs}, def1_failures={len(def1_failures_scan)}")
    print(f"Observation 3 map f: cycles={len(f_cycles)}, fixed={f_fixed}, sym_violations={f_sym_violations}")
    print(f"Negative controls: ctrl1_def1={ctrl1_def1_ok}, ctrl1_ce={ctrl1_ce_ok}, "
          f"ctrl2_ce={ctrl2_ce_ok}, ctrl2_asym={ctrl2_asym}, ctrl3_(6,31)_asym={ctrl3_asym} "
          f"(bad={ctrl3_bad})")
    if failures:
        print("FAILURES:")
        for msg in failures:
            print("  -", msg)

    result_obj = {
        "result": "HOLDS" if not failures else "FAILS",
        "checked": (
            "(6,32) algorithm output, Definition 1, symmetry violation set {38,76,115,153}, "
            "printed Tables 1-2, highest-cell variants (increasing/decreasing/reflected) and phi_up+phi_down, "
            "full scan of all 2468 pairs (k>=1,n>=1,kn<=400) with Definition 1 and (6,64) details, "
            "3 Butler-Graham anchor tables, and Observation 3 bijection f; two independent cycle finders cross-checked every round"
        ),
        "not_checked": "Lean 4 formalization artifact (Proofs/BGShuffle.lean not attached and Lean 4 not in runtime environment)",
        "control": "REJECTED" if controls_all_rejected else "ACCEPTED",
        "numbers": (
            f"(6,32): phi(0)+phi(191)={phi_6_32[0]}+{phi_6_32[191]}={phi_6_32[0]+phi_6_32[191]}, "
            f"phi(38)+phi(153)={phi_6_32[38]}+{phi_6_32[153]}={phi_6_32[38]+phi_6_32[153]}, "
            f"bad={ce_info['bad']}, rounds={len(rounds_6_32)}; "
            f"highest_bad={h_inc_bad}; "
            f"scan_pairs={count_k1+count_kge2} (k>=2:{count_kge2}, k=1:{count_k1}), "
            f"asymmetric={asymmetric_pairs}; "
            f"(6,64): rounds={len(rounds_6_64) if rounds_6_64 else None}, "
            f"f_cycles={len(f_cycles)}, cycle_finder_disagreements={total_disagreements}"
        ),
    }
    print(json.dumps(result_obj))


if __name__ == "__main__":
    main()
