#!/usr/bin/env python3
"""
Independent computational verification of:
  "The Last Exception for Two-Colour Rado Numbers of x + y + c = kz for Every k >= 3"

Checks directly from the definitions (using PySAT + independent brute-force
colouring verification):
  1. Main named finite claim nu(5) = 66 across the full finite gap 0 <= c <= 295
     (up to the Kim-Song-Hwang 2023 sufficient bound 2*5^3 + 2*5^2 - 5 = 295):
       - R(65, 5) = 20 = LB(65, 5) + 1 (good colouring on [1, 19], forced on [1, 20])
       - R(c, 5) = LB(c, 5) for every c in [66, 295]
       - Exact exception count (48) in 0 <= c <= 65 and equality at c = 64
  2. Boundary values R(c*(k), k) = LB(c*(k), k) + 1, local cutoffs on
     c*(k) < c <= c*(k) + 20, and exact exception counts on 0 <= c <= c*(k)
     for all 3 <= k <= 9 (952 valid pairs).
  3. Explicit boundary colourings from Theorem 1 Part (2) on [1, LB(c*(k), k)]
     for 3 <= k <= 30 (and exact triple count 32,956, plus k=3 worked examples).
  4. Arithmetic Reflection Bridge (Lemma 6) for 3 <= k <= 40 on
     c*(k) < c <= c*(k) + 3*k^2 (49,191 valid cases).
  5. Negative controls (shifted cutoffs nu(5)=65 and nu(5)=67, plus a corrupted
     boundary colouring at k=5, c=65) using the same checking procedures.
"""

import json
import time
from pysat.solvers import Solver


def pick_solver() -> str:
    for name in ("cadical195", "cadical153", "glucose4", "glucose3", "minisat22"):
        try:
            with Solver(name=name) as s:
                s.solve()
            return name
        except Exception:
            continue
    raise RuntimeError("No usable PySAT solver found")


def ceil_div(a: int, b: int) -> int:
    assert b > 0
    return (a + b - 1) // b


def is_valid(c: int, k: int) -> bool:
    return (k % 2 == 1) or (c % 2 == 0)


def lb(c: int, k: int) -> int:
    """Two-block lower bound LB(c, k) = ceil((2*ceil((c+2)/k) + c) / k)."""
    a = ceil_div(c + 2, k)
    return ceil_div(2 * a + c, k)


def c_star(k: int) -> int:
    """Last exception formula c*(k)."""
    if k % 2 == 1:
        return k * (k * k + k - 4) // 2
    return k * (k * k - 2) // 2


def nu_formula(k: int) -> int:
    """Least valid cutoff nu(k) = c*(k) + 1 (odd k) or c*(k) + 2 (even k)."""
    return c_star(k) + (1 if k % 2 == 1 else 2)


def find_mono_triple(c: int, k: int, n: int, col: list[int]):
    """
    Independently scan all solution triples (x, y, z) in [1, n]^3 with x <= y
    and x + y + c = k * z.
    Returns (first_monochromatic_triple_or_None, total_triple_count).
    """
    first_mono = None
    count = 0
    if n <= 0:
        return None, 0
    z_lo = max(1, ceil_div(c + 2, k))
    z_hi = min(n, (2 * n + c) // k)
    for z in range(z_lo, z_hi + 1):
        cz = col[z]
        s = k * z - c
        x_lo = max(1, s - n)
        x_hi = s // 2
        for x in range(x_lo, x_hi + 1):
            y = s - x
            count += 1
            if first_mono is None and col[x] == cz and col[y] == cz:
                assert 1 <= x <= y <= n and 1 <= z <= n and x + y + c == k * z
                first_mono = (x, y, z)
    return first_mono, count


def two_block_colouring(c: int, k: int) -> list[int]:
    """Martinelli-Schaal two-block colouring on [1, LB(c, k) - 1]."""
    n = lb(c, k) - 1
    a = ceil_div(c + 2, k)
    col = [0] * (n + 1)
    for x in range(1, n + 1):
        col[x] = 1 if x < a else 0
    return col


def paper_boundary_colouring(k: int) -> list[int]:
    """Explicit good 2-colouring on [1, LB(c*(k), k)] from Proof of Theorem 1 Part (2)."""
    c = c_star(k)
    n = lb(c, k)
    col = [0] * (n + 1)
    if k % 2 == 1:
        j = (k - 1) // 2
        thresh = k * (j // 2 + 2)
        for x in range(1, n + 1):
            r = x % k
            if (1 <= r <= j) or (r == 0 and x >= thresh):
                col[x] = 1
            else:
                col[x] = 0
    else:
        q = k * (k - 2) // 2
        for x in range(1, n + 1):
            if x == q + 1 or (q + k <= x <= q + 2 * k - 2):
                col[x] = 0
            else:
                col[x] = 1
    return col


def check_good_colouring_exists(c: int, k: int, n: int, solver_name: str):
    """
    Decide from definitions whether [1, n] admits a 2-colouring with no
    monochromatic solution of x + y + c = k * z.
    Returns (is_sat, witness_col_or_None).
    Whenever is_sat is True, the witness is independently verified by brute force.
    """
    if n <= 0:
        return True, [0]

    # Global colour-flip symmetry: fixing col[n] = 1 is equisatisfiable.
    clauses = [[n]]
    z_lo = max(1, ceil_div(c + 2, k))
    z_hi = min(n, (2 * n + c) // k)
    for z in range(z_lo, z_hi + 1):
        s = k * z - c
        x_lo = max(1, s - n)
        x_hi = s // 2
        for x in range(x_lo, x_hi + 1):
            y = s - x
            if x == y == z:
                return False, None
            elif x == y:
                clauses.append([-x, -z])
                clauses.append([x, z])
            elif x == z:
                clauses.append([-x, -y])
                clauses.append([x, y])
            elif y == z:
                clauses.append([-x, -y])
                clauses.append([x, y])
            else:
                clauses.append([-x, -y, -z])
                clauses.append([x, y, z])

    with Solver(name=solver_name, bootstrap_with=clauses) as solver:
        sat = solver.solve()
        if not sat:
            return False, None
        model = solver.get_model()

    col = [0] * (n + 1)
    for lit in model:
        v = abs(lit)
        if 1 <= v <= n:
            col[v] = 1 if lit > 0 else 0

    bad, _ = find_mono_triple(c, k, n, col)
    if bad is not None:
        raise AssertionError(
            f"SAT witness verification failed for (c={c}, k={k}, n={n}): {bad}"
        )
    return True, col


def verify_cutoff_claim(k: int, claimed_nu: int, c_upper: int, solver_name: str):
    """
    Verify a claimed least valid cutoff nu(k) = claimed_nu up to c_upper:
      1. claimed_nu is valid for k.
      2. The immediately preceding valid constant c_prev is an exception with
         R(c_prev, k) = LB(c_prev, k) + 1 (SAT at LB, UNSAT at LB + 1).
      3. Every valid c in [claimed_nu, c_upper] satisfies R(c, k) = LB(c, k)
         (verified good two-block colouring at LB - 1, UNSAT at LB).
    """
    reasons = []
    step = 1 if k % 2 == 1 else 2

    if claimed_nu < 0 or not is_valid(claimed_nu, k):
        reasons.append(f"claimed_nu={claimed_nu} is not valid for k={k}")
        return False, reasons, {}

    c_prev = claimed_nu - step
    if c_prev < 0 or not is_valid(c_prev, k):
        reasons.append(f"c_prev={c_prev} is not a nonnegative valid constant for k={k}")
        return False, reasons, {}

    l_prev = lb(c_prev, k)
    sat_prev_l, _ = check_good_colouring_exists(c_prev, k, l_prev, solver_name)
    if not sat_prev_l:
        reasons.append(
            f"c_prev={c_prev} is NOT an exception: [1, {l_prev}] is forced"
        )
    sat_prev_l1, _ = check_good_colouring_exists(c_prev, k, l_prev + 1, solver_name)
    if sat_prev_l1:
        reasons.append(
            f"c_prev={c_prev} is NOT forced at LB+1={l_prev + 1}"
        )

    checked_valid_above = 0
    for c in range(claimed_nu, c_upper + 1, step):
        n = lb(c, k)
        # Lower bound check: two-block colouring on [1, n - 1]
        tb_col = two_block_colouring(c, k)
        bad_tb, _ = find_mono_triple(c, k, n - 1, tb_col)
        if bad_tb is not None:
            reasons.append(
                f"c={c}: two-block colouring on [1, {n - 1}] failed at {bad_tb}"
            )
            break
        # Upper bound check: [1, n] is forced
        sat_n, _ = check_good_colouring_exists(c, k, n, solver_name)
        if sat_n:
            reasons.append(
                f"c={c}: [1, LB={n}] is NOT forced (exception found >= claimed_nu)"
            )
            break
        checked_valid_above += 1

    ok = len(reasons) == 0
    details = {
        "k": k,
        "claimed_nu": claimed_nu,
        "c_prev": c_prev,
        "lb_prev": l_prev,
        "checked_valid_above": checked_valid_above,
    }
    return ok, reasons, details


def check_bridge_lemma(k_max: int = 40):
    """Check Lemma 6 (Arithmetic Reflection Bridge) for 3 <= k <= k_max, c*(k) < c <= c*(k) + 3*k^2."""
    total = 0
    failures = []
    for k in range(3, k_max + 1):
        cs = c_star(k)
        step = 1 if k % 2 == 1 else 2
        start = cs + step
        end = cs + 3 * k * k
        for c in range(start, end + 1, step):
            total += 1
            n = lb(c, k)
            b = c - (k - 2) * (n + 1)
            if b < 1 or (k % 2 == 0 and b % 2 != 0):
                failures.append((k, c, "b_range_or_parity", b))
                continue
            if b >= k + 1:
                h0 = ceil_div(k + b, 2)
                n1 = ceil_div(k * h0 + b, 2)
                if n < n1:
                    failures.append((k, c, "n<n1", (n, n1, b)))
            else:
                j0 = k + 1 if (k * (k + 1) + b) % 2 == 0 else k + 2
                n2 = (k * j0 + b) // 2
                if n < n2:
                    failures.append((k, c, "n<n2", (n, n2, b)))
    return total, failures


def main():
    t0 = time.monotonic()
    solver_name = pick_solver()
    print(f"Using PySAT solver: {solver_name}")

    all_ok = True
    failures = []

    # ------------------------------------------------------------------
    # 1. Main named finite claim: nu(5) = 66 up to KSH threshold c = 295
    # ------------------------------------------------------------------
    ksh_5 = 2 * (5 ** 3) + 2 * (5 ** 2) - 5
    assert ksh_5 == 295
    ok_k5, reasons_k5, det_k5 = verify_cutoff_claim(5, 66, ksh_5, solver_name)
    print(
        f"[k=5, nu=66..295] ok={ok_k5}, LB(65,5)={det_k5['lb_prev']}, "
        f"R(65,5)={det_k5['lb_prev'] + 1 if ok_k5 else '?'}, "
        f"R(66,5)=LB(66,5)={lb(66, 5)}, checked_above={det_k5['checked_valid_above']}"
    )
    if not ok_k5:
        all_ok = False
        failures.append(f"k=5 cutoff check failed: {reasons_k5}")

    # Check all exceptions in 0 <= c <= 65 for k = 5
    k5_exceptions = []
    for c in range(0, 66):
        sat, _ = check_good_colouring_exists(c, 5, lb(c, 5), solver_name)
        if sat:
            k5_exceptions.append(c)
    print(
        f"[k=5, 0<=c<=65] exception_count={len(k5_exceptions)} (paper: 48), "
        f"last_exception={k5_exceptions[-1] if k5_exceptions else None}, "
        f"c=64_is_exception={64 in k5_exceptions}"
    )
    if len(k5_exceptions) != 48 or k5_exceptions[-1] != 65 or (64 in k5_exceptions):
        all_ok = False
        failures.append(f"k=5 exception list mismatch: count={len(k5_exceptions)}")

    # ------------------------------------------------------------------
    # 2. Full grid check for 3 <= k <= 9 on 0 <= c <= c*(k) + 20
    # ------------------------------------------------------------------
    paper_cutoffs_3_10 = [13, 30, 66, 104, 183, 250, 388, 492]
    computed_cutoffs_3_10 = [nu_formula(k) for k in range(3, 11)]
    if computed_cutoffs_3_10 != paper_cutoffs_3_10:
        all_ok = False
        failures.append(f"cutoffs mismatch: {computed_cutoffs_3_10}")

    paper_boundary_lb = [8, 11, 19, 23, 34, 39, 53]
    paper_boundary_r = [9, 12, 20, 24, 35, 40, 54]
    paper_exc_counts = [10, 9, 48, 33, 147, 94, 317]

    grid_valid_pairs = 0
    computed_boundary_lb = []
    computed_boundary_r = []
    computed_exc_counts = []

    for idx, k in enumerate(range(3, 10)):
        cs = c_star(k)
        nu_k = nu_formula(k)
        step = 1 if k % 2 == 1 else 2

        if k != 5:
            ok_k, reasons_k, det_k = verify_cutoff_claim(k, nu_k, cs + 20, solver_name)
            if not ok_k:
                all_ok = False
                failures.append(f"k={k} cutoff check failed: {reasons_k}")
            exc_count = 0
            for c in range(0, cs + 1, step):
                sat, _ = check_good_colouring_exists(c, k, lb(c, k), solver_name)
                if sat:
                    exc_count += 1
        else:
            ok_k = ok_k5
            exc_count = len(k5_exceptions)

        # Count valid pairs in 0 <= c <= cs + 20
        valid_pairs_k = len(range(0, cs + 21, step))
        grid_valid_pairs += valid_pairs_k
        l_k = lb(cs, k)
        computed_boundary_lb.append(l_k)
        computed_boundary_r.append(l_k + 1 if ok_k else -1)
        computed_exc_counts.append(exc_count)
        print(
            f"[k={k}] c*={cs}, nu={nu_k}, LB={l_k}, R={l_k + 1 if ok_k else '?'}, "
            f"exceptions={exc_count} (paper: {paper_exc_counts[idx]}), "
            f"valid_pairs={valid_pairs_k}"
        )

    if grid_valid_pairs != 952:
        all_ok = False
        failures.append(f"grid_valid_pairs={grid_valid_pairs} != 952")
    if computed_boundary_lb != paper_boundary_lb:
        all_ok = False
        failures.append(f"boundaryLB mismatch: {computed_boundary_lb}")
    if computed_boundary_r != paper_boundary_r:
        all_ok = False
        failures.append(f"boundaryR mismatch: {computed_boundary_r}")
    if computed_exc_counts != paper_exc_counts:
        all_ok = False
        failures.append(f"exceptionCounts mismatch: {computed_exc_counts}")

    # ------------------------------------------------------------------
    # 3. Explicit boundary colourings for 3 <= k <= 30 + k=3 examples
    # ------------------------------------------------------------------
    total_boundary_triples = 0
    for k in range(3, 31):
        cs = c_star(k)
        n = lb(cs, k)
        col = paper_boundary_colouring(k)
        bad, cnt = find_mono_triple(cs, k, n, col)
        total_boundary_triples += cnt
        if bad is not None:
            all_ok = False
            failures.append(f"Boundary colouring failed at k={k}, c={cs}: {bad}")
        if k == 3:
            expected_bits = [1, 0, 0, 1, 0, 1, 1, 0]
            if col[1:] != expected_bits or cnt != 11:
                all_ok = False
                failures.append(f"k=3 c=12 witness mismatch: bits={col[1:]}, cnt={cnt}")

    # Check k=3, c=13 worked example triple count on [1, 8]
    _, k3_c13_triples = find_mono_triple(13, 3, 8, [0] * 9)
    print(
        f"[Explicit colourings 3<=k<=30] total_triples={total_boundary_triples} "
        f"(paper: 32956), k=3 c=13 triples={k3_c13_triples} (paper: 10)"
    )
    if total_boundary_triples != 32956 or k3_c13_triples != 10:
        all_ok = False
        failures.append(
            f"Triple count mismatch: boundary={total_boundary_triples}, k3_c13={k3_c13_triples}"
        )

    # ------------------------------------------------------------------
    # 4. Lemma 6 Arithmetic Reflection Bridge for 3 <= k <= 40
    # ------------------------------------------------------------------
    bridge_total, bridge_failures = check_bridge_lemma(40)
    print(
        f"[Bridge Lemma 6, 3<=k<=40] checked={bridge_total} (paper: 49191), "
        f"failures={len(bridge_failures)}"
    )
    if bridge_total != 49191 or bridge_failures:
        all_ok = False
        failures.append(f"Bridge check failed: total={bridge_total}, fails={bridge_failures[:3]}")

    # ------------------------------------------------------------------
    # 5. NEGATIVE CONTROLS (all must be REJECTED by the same checkers)
    # ------------------------------------------------------------------
    # Control A: shift claimed nu(5) down by 1 to 65 (must fail: c=65 is an exception, c=64 is not)
    ctrl_a_ok, ctrl_a_reasons, _ = verify_cutoff_claim(5, 65, 85, solver_name)
    ctrl_a_rejected = not ctrl_a_ok

    # Control B: shift claimed nu(5) up by 1 to 67 (must fail: c=66 is NOT an exception)
    ctrl_b_ok, ctrl_b_reasons, _ = verify_cutoff_claim(5, 67, 85, solver_name)
    ctrl_b_rejected = not ctrl_b_ok

    # Control C: corrupt the k=5, c=65 explicit boundary colouring by flipping x=17 (1 -> 0)
    corrupted_col = paper_boundary_colouring(5)
    assert corrupted_col[17] == 1
    corrupted_col[17] = 0
    ctrl_c_bad, _ = find_mono_triple(65, 5, 19, corrupted_col)
    ctrl_c_rejected = ctrl_c_bad is not None

    all_controls_rejected = ctrl_a_rejected and ctrl_b_rejected and ctrl_c_rejected
    print(
        f"[Negative Controls] "
        f"nu(5)=65 rejected={ctrl_a_rejected} ({ctrl_a_reasons}); "
        f"nu(5)=67 rejected={ctrl_b_rejected} ({ctrl_b_reasons}); "
        f"corrupted k=5 colouring rejected={ctrl_c_rejected} (triple={ctrl_c_bad})"
    )

    elapsed = time.monotonic() - t0
    print(f"Elapsed: {elapsed:.2f}s")

    # Because nu(5)=66 has an infinite quantifier c >= 66 (though c >= 295 is covered by
    # Kim-Song-Hwang 2023) and the general theorem covers all k >= 3, a passing finite
    # check reports PART; any discrepancy reports FAILS.
    result_status = "PART" if all_ok else "FAILS"
    control_status = "REJECTED" if all_controls_rejected else "ACCEPTED"

    summary = {
        "result": result_status,
        "checked": (
            "From definitions via PySAT + independent brute-force colouring verification: "
            "nu(5)=66 across 0<=c<=295 (R(65,5)=20=LB(65,5)+1, R(c,5)=LB(c,5) for all 66<=c<=295 "
            "closing the finite gap to the Kim-Song-Hwang 2023 bound 295, and all 48 exceptions "
            "in 0<=c<=65); full grid 0<=c<=c*(k)+20 for 3<=k<=9 (952 valid pairs, boundary R=LB+1, "
            "exception counts); explicit boundary colourings for 3<=k<=30 (32,956 triples); "
            "Lemma 6 bridge inequalities for 3<=k<=40 (49,191 valid cases)."
        ),
        "not_checked": (
            "Infinite tail c > 295 for k = 5 (covered analytically by Theorem 1 and "
            "Kim-Song-Hwang 2023), c > c*(k)+20 for k in {3,4,6,7,8,9}, and general k > 9."
        ),
        "control": control_status,
        "numbers": (
            f"R(65,5)=20, LB(65,5)=19, R(66,5)=LB(66,5)=19, k=5_checked_above=230(66..295), "
            f"grid_valid_pairs={grid_valid_pairs}, boundaryLB={computed_boundary_lb}, "
            f"boundaryR={computed_boundary_r}, exceptionCounts={computed_exc_counts}, "
            f"boundaryTriples={total_boundary_triples}, bridgeChecks={bridge_total}, "
            f"corrupted_ctrl_triple={ctrl_c_bad}"
            + (f", failures={failures}" if failures else "")
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
