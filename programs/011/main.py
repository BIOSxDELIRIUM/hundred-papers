#!/usr/bin/env python3
"""
Independent replication of the finite computational claims in:
  "Formal Lean 4 Upper Bounds for Binary Quantum Stabilizer Codes up to 256 Qubits
   via High-Precision Rains Shadow Certificates" (Romain Kocupyr, 2026)

Implemented from scratch from the mathematical definitions in Sections 1-3,
without reusing any code from the authors' repository.
"""

from pathlib import Path
import csv
import hashlib
import json
import math
import sys
import time

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def find_data_files(base: Path) -> tuple[Path, Path, bool, int, int]:
    dual_paths = sorted(base.rglob("dual_v2.json"))
    csv_paths = sorted(base.rglob("grassl_updates_v2.csv"))
    if not dual_paths:
        raise FileNotFoundError(f"dual_v2.json not found under {base}")
    if not csv_paths:
        raise FileNotFoundError(f"grassl_updates_v2.csv not found under {base}")

    def pick(paths: list[Path]) -> Path:
        for p in paths:
            if "github_qec-grassl-bounds-lean4" in str(p):
                return p
        return paths[0]

    dual_path = pick(dual_paths)
    csv_path = pick(csv_paths)
    dual_hashes = {sha256_file(p) for p in dual_paths}
    csv_hashes = {sha256_file(p) for p in csv_paths}
    copies_identical = (len(dual_hashes) == 1) and (len(csv_hashes) == 1)
    return dual_path, csv_path, copies_identical, len(dual_paths), len(csv_paths)


def krawtchouk_row_direct(n: int, i: int) -> list[int]:
    """Compute [K_0(i), ..., K_n(i)] directly from the definition
    K_j(i) = [z^j] (1 + 3z)^(n - i) (1 - z)^i."""
    m = n - i
    poly = [0] * (n + 1)
    p3 = 1
    for j in range(m + 1):
        poly[j] = math.comb(m, j) * p3
        p3 *= 3
    deg = m
    for _ in range(i):
        deg += 1
        for j in range(deg, 0, -1):
            poly[j] -= poly[j - 1]
    return poly


def krawtchouk_entry_binom(n: int, i: int, j: int) -> int:
    """Explicit binomial expansion of K_j(i) = [z^j] (1 + 3z)^(n - i) (1 - z)^i."""
    r_lo = max(0, j - (n - i))
    r_hi = min(j, i)
    total = 0
    for r in range(r_lo, r_hi + 1):
        term = math.comb(i, r) * math.comb(n - i, j - r) * (3 ** (j - r))
        if r & 1:
            total -= term
        else:
            total += term
    return total


def compute_T(f: list[int], n: int) -> list[int]:
    """Exact computation of T_i(f) = sum_{j=0}^n f[j] K_j(i) for i = 0..n,
    using the exact algebraic identity T_i(f) = (U_{-4}^i h)(0),
    where h(j) = (U_3^(n-j) f)(j) and (U_a g)(j) = g(j) + a g(j+1)."""
    assert len(f) == n + 1
    last_nz = n
    while last_nz >= 0 and f[last_nz] == 0:
        last_nz -= 1
    if last_nz < 0:
        return [0] * (n + 1)
    m = last_nz + 1

    # Step 1: h[j] = (U_3^(n-j) f)(j)
    v = f[:]
    h = [0] * (n + 1)
    h[n] = v[n]
    for step in range(1, n + 1):
        lim = n - step + 1
        if lim > m:
            lim = m
        for j in range(lim):
            v[j] += 3 * v[j + 1]
        h[n - step] = v[n - step]

    # Step 2: T[i] = (U_{-4}^i h)(0)
    w = h
    T = [0] * (n + 1)
    T[0] = w[0]
    for i in range(1, n + 1):
        lim = n - i + 1
        if lim > m:
            lim = m
        for j in range(lim):
            w[j] -= 4 * w[j + 1]
        T[i] = w[0]
    return T


def verify_foundations_small_codes() -> dict:
    """First-principles check of Definition 1.1, the local parity law,
    Theorem 1.2 (MacWilliams equality and Rains shadow identity/inequality),
    and length propagation on explicit pure and degenerate binary stabilizer codes."""
    def symp(x, y):
        s = 0
        for (a1, a2), (b1, b2) in zip(x, y):
            s ^= (a1 & b2) ^ (a2 & b1)
        return s

    def add_w(x, y):
        return tuple((a1 ^ b1, a2 ^ b2) for (a1, a2), (b1, b2) in zip(x, y))

    def wt(x):
        return sum(1 for a1, a2 in x if a1 or a2)

    def all_words(n):
        letters = [(0, 0), (1, 0), (0, 1), (1, 1)]
        res = [()]
        for _ in range(n):
            res = [w + (lt,) for w in res for lt in letters]
        return res

    # 1. Exhaustive check of local parity law for n = 1, 2, 3
    parity_checks = 0
    for n in (1, 2, 3):
        W = all_words(n)
        for x in W:
            wx = wt(x)
            for y in W:
                lhs = -1 if (wt(add_w(x, y)) & 1) else 1
                rhs = -1 if ((wx + wt(y) + symp(x, y)) & 1) else 1
                if lhs != rhs:
                    raise AssertionError(f"Local parity law failed at n={n}")
                parity_checks += 1

    # 2. Cross-check polynomial and binomial Krawtchouk definitions for n = 6
    for i in range(7):
        row = krawtchouk_row_direct(6, i)
        for j in range(7):
            if row[j] != krawtchouk_entry_binom(6, i, j):
                raise AssertionError(f"Krawtchouk mismatch at n=6, i={i}, j={j}")

    P = {"I": (0, 0), "X": (1, 0), "Z": (0, 1), "Y": (1, 1)}

    def parse_pauli(s: str):
        return tuple(P[ch] for ch in s)

    def gen_subgroup(gens, n):
        S = {((0, 0),) * n}
        for g in gens:
            S = S | {add_w(x, g) for x in S}
        return sorted(S)

    def check_code(name, n, k, d, S, expect_degenerate=False):
        assert len(S) == (1 << (n - k)), f"{name}: unexpected |S|"
        S_set = set(S)
        for x in S:
            for y in S:
                assert add_w(x, y) in S_set, f"{name}: not closed under addition"
                assert symp(x, y) == 0, f"{name}: not isotropic"
        W = all_words(n)
        A = [0] * (n + 1)
        B = [0] * (n + 1)
        Sh = [0] * (n + 1)
        for x in S:
            A[wt(x)] += 1
        for e in W:
            we = wt(e)
            in_perp = True
            in_shad = True
            for x in S:
                sp = symp(x, e)
                if sp != 0:
                    in_perp = False
                if ((wt(x) + sp) & 1) != 0:
                    in_shad = False
                if not in_perp and not in_shad:
                    break
            if in_perp:
                B[we] += 1
                if we < d:
                    assert e in S_set, f"{name}: weight {we} < {d} word in S^perp not in S"
            if in_shad:
                Sh[we] += 1
        has_low_wt_stab = any(A[j] > 0 for j in range(1, d))
        if expect_degenerate:
            assert has_low_wt_stab, f"{name}: expected degenerate code"
        K_mat = [krawtchouk_row_direct(n, i) for i in range(n + 1)]
        M = len(S)
        for j in range(n + 1):
            mw_lhs = sum(K_mat[wt(x)][j] for x in S)
            assert mw_lhs == M * B[j], f"{name}: MacWilliams failed at j={j}"
            sh_lhs = sum(((-1) ** wt(x)) * K_mat[wt(x)][j] for x in S)
            assert sh_lhs == M * Sh[j] and sh_lhs >= 0, f"{name}: Rains shadow failed at j={j}"
        return name

    S_422 = gen_subgroup([parse_pauli("XXXX"), parse_pauli("ZZZZ")], 4)
    c1 = check_code("[[4,2,2]]", 4, 2, 2, S_422, expect_degenerate=False)

    S_513 = gen_subgroup([parse_pauli(s) for s in ("XZZXI", "IXZZX", "XIXZZ", "ZXIXZ")], 5)
    c2 = check_code("[[5,1,3]]", 5, 1, 3, S_513, expect_degenerate=False)

    # Length propagation: append single-qubit stabilizer Z_6 -> degenerate [[6,1,3]]_2
    S_613 = [x + ((0, 0),) for x in S_513] + [x + ((0, 1),) for x in S_513]
    c3 = check_code("[[6,1,3]]_deg", 6, 1, 3, S_613, expect_degenerate=True)

    return {"parity_checks": parity_checks, "codes_verified": [c1, c2, c3]}


def verify_certificate(cert: dict, direct_crosscheck: bool = False) -> tuple[bool, str, dict]:
    """Independently verify Proposition 2.1 on a single integer Rains dual certificate.
    Checks C_j >= 0, C_j = 0 for j >= d, Y_j >= 0, and
    R_i = T_i(C) - (-1)^i T_i(Y) - 2^(n - k_0) C_i > 0 for all 0 <= i <= n."""
    if not isinstance(cert, dict):
        return False, "certificate is not a JSON object", {}
    for key in ("n", "k", "d", "C", "Y"):
        if key not in cert:
            return False, f"missing key {key}", {}

    n, k0, d = cert["n"], cert["k"], cert["d"]
    if not (type(n) is int and type(k0) is int and type(d) is int):
        return False, "n, k, d must be exact integers", {}
    if not (1 <= n <= 256 and 0 <= k0 <= n and 1 <= d <= n + 1):
        return False, f"out-of-range parameters (n={n}, k={k0}, d={d})", {}

    raw_C = cert["C"]
    raw_Y = cert["Y"]
    if not (isinstance(raw_C, list) and isinstance(raw_Y, list)):
        return False, "C and Y must be lists", {}
    if len(raw_C) == 0 or len(raw_C) > n + 1 or len(raw_Y) > n + 1:
        return False, f"invalid vector lengths (len(C)={len(raw_C)}, len(Y)={len(raw_Y)}, n={n})", {}

    for j, val in enumerate(raw_C):
        if type(val) is not int:
            return False, f"C[{j}] is not an exact integer", {}
        if val < 0:
            return False, f"C[{j}] < 0", {}
        if j >= d and val != 0:
            return False, f"C[{j}] != 0 for j >= d={d}", {}

    for j, val in enumerate(raw_Y):
        if type(val) is not int:
            return False, f"Y[{j}] is not an exact integer", {}
        if val < 0:
            return False, f"Y[{j}] < 0", {}

    C = raw_C + [0] * (n + 1 - len(raw_C))
    Y = raw_Y + [0] * (n + 1 - len(raw_Y))

    TC = compute_T(C, n)
    TY = compute_T(Y, n)

    if direct_crosscheck:
        sample_is = sorted({0, 1, n // 2, n - 1, n})
        for i in sample_is:
            K_row = krawtchouk_row_direct(n, i)
            tc_dir = sum(C[j] * K_row[j] for j in range(d))
            ty_dir = sum(Y[j] * K_row[j] for j in range(n + 1))
            if tc_dir != TC[i] or ty_dir != TY[i]:
                return False, f"direct Krawtchouk cross-check mismatch at i={i}", {}

    M = 1 << (n - k0)
    min_R = None
    R0 = None
    for i in range(n + 1):
        if i & 1:
            Ri = TC[i] + TY[i] - M * C[i]
        else:
            Ri = TC[i] - TY[i] - M * C[i]
        if i == 0:
            R0 = Ri
        if min_R is None or Ri < min_R:
            min_R = Ri
        if Ri <= 0:
            return False, f"residual R_{i} <= 0 (R_{i}={Ri})", {"failed_i": i, "R_i": Ri, "R0": R0}

    return True, "ok", {"n": n, "k": k0, "d": d, "ineqs": n + 1, "R0": R0, "min_R": min_R}


def classify_pair_coverage(
    n: int, k: int, d_req: int, certs_by_n: dict[int, list[tuple[int, int]]], all_certs: list[tuple[int, int, int]]
) -> str:
    """Return 'direct' if a cert at length n excludes [[n, k, d_req]]_2,
    'propagated' if a cert at length n_c > n excludes it via length propagation,
    or 'none' if not excluded."""
    if any(kc <= k and dc <= d_req for kc, dc in certs_by_n.get(n, ())):
        return "direct"
    if any(nc > n and kc <= k and dc <= d_req for nc, kc, dc in all_certs):
        return "propagated"
    return "none"


def verify_csv_against_certs(
    rows: list[dict], valid_certs: list[tuple[int, int, int]]
) -> tuple[bool, list[str], dict]:
    """Verify all 1,355 pairs in deliverable/grassl_updates_v2.csv against the verified
    dual certificates and check all numerical claims in the abstract and Section 3."""
    errors: list[str] = []
    certs_by_n: dict[int, list[tuple[int, int]]] = {}
    for nc, kc, dc in valid_certs:
        certs_by_n.setdefault(nc, []).append((kc, dc))

    seen_pairs: set[tuple[int, int]] = set()
    lengths: set[int] = set()
    cum_reduction = 0
    gain_ge_2 = 0
    direct_count = 0
    prop_only_count = 0
    uncovered: list[tuple[int, int, int]] = []
    method_counts: dict[str, int] = {}

    non_monotone = {(68, 16), (96, 50), (113, 73), (252, 216)}
    max_gain_excl_nm = -1
    max_gain_excl_nm_pairs: list[tuple[int, int]] = []
    row_by_pair: dict[tuple[int, int], tuple[int, int, int, int, str]] = {}

    for idx, row in enumerate(rows, start=1):
        try:
            n = int(row["n"])
            k = int(row["k"])
            d_low = int(row["d_lower_grassl"])
            d_up_old = int(row["d_upper_grassl"])
            d_up_new = int(row["d_upper_new"])
            gain = int(row["gain"])
        except Exception as exc:
            errors.append(f"row {idx}: parse error {exc}")
            continue

        method = row.get("method", "").strip()
        method_counts[method] = method_counts.get(method, 0) + 1

        if not (1 <= k <= n <= 256):
            errors.append(f"row {idx}: invalid (n,k)=({n},{k})")

        pair = (n, k)
        if pair in seen_pairs:
            errors.append(f"row {idx}: duplicate pair {pair}")
        seen_pairs.add(pair)
        row_by_pair[pair] = (d_low, d_up_old, d_up_new, gain, method)
        lengths.add(n)

        if d_up_new >= d_up_old:
            errors.append(f"row {idx} {pair}: d_upper_new={d_up_new} not < d_upper_grassl={d_up_old}")
        actual_gain = d_up_old - d_up_new
        if gain != actual_gain:
            errors.append(f"row {idx} {pair}: gain={gain} != {actual_gain}")
        if d_low >= d_up_new:
            errors.append(f"row {idx} {pair}: closed or invalid interval ({d_low}..{d_up_new})")

        cum_reduction += actual_gain
        if actual_gain >= 2:
            gain_ge_2 += 1
        if pair not in non_monotone:
            if actual_gain > max_gain_excl_nm:
                max_gain_excl_nm = actual_gain
                max_gain_excl_nm_pairs = [pair]
            elif actual_gain == max_gain_excl_nm:
                max_gain_excl_nm_pairs.append(pair)

        d_req = d_up_new + 1
        cov = classify_pair_coverage(n, k, d_req, certs_by_n, valid_certs)
        if cov == "direct":
            direct_count += 1
        elif cov == "propagated":
            prop_only_count += 1
        else:
            uncovered.append((n, k, d_up_new))
            errors.append(f"row {idx} {pair}: non-existence at d >= {d_req} not implied by verified certificates")

    if len(rows) != 1355 or len(seen_pairs) != 1355:
        errors.append(f"expected 1355 distinct pairs, got rows={len(rows)}, distinct={len(seen_pairs)}")
    if len(lengths) != 154:
        errors.append(f"expected 154 distinct lengths, got {len(lengths)}")
    if cum_reduction != 3366:
        errors.append(f"expected cumulative reduction 3366, got {cum_reduction}")
    if gain_ge_2 != 931:
        errors.append(f"expected 931 pairs with gain >= 2, got {gain_ge_2}")
    if direct_count != 1227 or prop_only_count != 128:
        errors.append(
            f"expected 1227 direct + 128 propagated pairs, got {direct_count} direct + {prop_only_count} propagated"
        )
    if max_gain_excl_nm != 7 or (251, 19) not in max_gain_excl_nm_pairs:
        errors.append(
            f"expected max reduction excl 4 non-monotone entries = 7 at (251,19), "
            f"got {max_gain_excl_nm} at {max_gain_excl_nm_pairs}"
        )

    table1_expected = {
        (251, 19): (44, 85, 78),
        (256, 20): (45, 86, 80),
        (109, 6): (22, 37, 35),
        (115, 6): (22, 39, 37),
        (68, 16): (12, 27, 19),
        (96, 50): (10, 24, 15),
        (113, 73): (9, 21, 12),
        (252, 216): (6, 19, 10),
    }
    for pair, (exp_low, exp_old, exp_new) in table1_expected.items():
        if pair not in row_by_pair:
            errors.append(f"Table 1 pair {pair} missing from CSV")
        else:
            d_low, d_up_old, d_up_new, _, _ = row_by_pair[pair]
            if (d_low, d_up_old, d_up_new) != (exp_low, exp_old, exp_new):
                errors.append(
                    f"Table 1 mismatch at {pair}: expected ({exp_low},{exp_old},{exp_new}), "
                    f"got ({d_low},{d_up_old},{d_up_new})"
                )

    stats = {
        "rows": len(rows),
        "distinct_pairs": len(seen_pairs),
        "distinct_lengths": len(lengths),
        "cum_reduction": cum_reduction,
        "gain_ge_2": gain_ge_2,
        "direct_covered": direct_count,
        "prop_only_covered": prop_only_count,
        "uncovered": len(uncovered),
        "max_gain_excl_nm": max_gain_excl_nm,
        "max_gain_excl_nm_pairs": max_gain_excl_nm_pairs,
        "method_counts": method_counts,
    }
    return len(errors) == 0, errors, stats


def run_negative_controls(
    certs: list[dict],
    cert_stats: list[dict],
    rows: list[dict],
    valid_certs: list[tuple[int, int, int]],
) -> tuple[bool, dict]:
    """Run the EXACT SAME checking procedures on deliberately corrupted certificates
    and shifted distance bounds. Every control must be rejected."""
    total_controls = 0
    rejected_controls = 0
    accepted_details: list[str] = []

    # Select 25 evenly spaced valid certificates across the dataset
    step = max(1, len(certs) // 25)
    sample_indices = list(range(0, len(certs), step))[:25]

    for idx in sample_indices:
        orig = certs[idx]
        st = cert_stats[idx]
        n, k0, d, r0 = orig["n"], orig["k"], orig["d"], st["R0"]

        # Control A: Perturb Y[0] by +(R0 + 1) -> passes all side conditions, forces R_0 = -1 <= 0
        c_a = dict(orig)
        y_a = list(orig["Y"]) if orig["Y"] else [0]
        y_a[0] += r0 + 1
        c_a["Y"] = y_a
        total_controls += 1
        ok, _, _ = verify_certificate(c_a, direct_crosscheck=False)
        if not ok:
            rejected_controls += 1
        else:
            accepted_details.append(f"Control A (Y[0]+=R0+1) accepted on cert {idx}")

        # Control B: Perturb C[0] by +(R0 + 1) (when k0 < n) -> passes all side conditions, forces R_0 <= -1
        if k0 < n:
            c_b = dict(orig)
            c_vec = list(orig["C"])
            c_vec[0] += r0 + 1
            c_b["C"] = c_vec
            total_controls += 1
            ok, _, _ = verify_certificate(c_b, direct_crosscheck=False)
            if not ok:
                rejected_controls += 1
            else:
                accepted_details.append(f"Control B (C[0]+=R0+1) accepted on cert {idx}")

        # Control C: Set C[d] = 1 (violating C_j = 0 for j >= d) when d <= n
        if d <= n:
            c_c = dict(orig)
            c_vec = list(orig["C"])
            if len(c_vec) <= d:
                c_vec.extend([0] * (d + 1 - len(c_vec)))
            c_vec[d] = 1
            c_c["C"] = c_vec
            total_controls += 1
            ok, _, _ = verify_certificate(c_c, direct_crosscheck=False)
            if not ok:
                rejected_controls += 1
            else:
                accepted_details.append(f"Control C (C[d]=1) accepted on cert {idx}")

        # Control D: Set Y[0] = -1 (violating Y_j >= 0)
        c_d = dict(orig)
        y_d = list(orig["Y"]) if orig["Y"] else [0]
        y_d[0] = -1
        c_d["Y"] = y_d
        total_controls += 1
        ok, _, _ = verify_certificate(c_d, direct_crosscheck=False)
        if not ok:
            rejected_controls += 1
        else:
            accepted_details.append(f"Control D (Y[0]=-1) accepted on cert {idx}")

    # Control E: Known existing code [[5, 1, 3]]_2 with trivial candidate dual
    total_controls += 1
    dummy_513 = {"n": 5, "k": 1, "d": 3, "C": [1, 0, 0, 0, 0, 0], "Y": [0, 0, 0, 0, 0, 0]}
    ok, _, _ = verify_certificate(dummy_513, direct_crosscheck=True)
    if not ok:
        rejected_controls += 1
    else:
        accepted_details.append("Control E (dummy [[5,1,3]] cert) accepted")

    # Control F: Shifted upper bound at [[251, 19]] (78 -> 77, i.e., requiring exclusion at d >= 78)
    certs_by_n: dict[int, list[tuple[int, int]]] = {}
    for nc, kc, dc in valid_certs:
        certs_by_n.setdefault(nc, []).append((kc, dc))
    total_controls += 1
    cov_251_shifted = classify_pair_coverage(251, 19, 78, certs_by_n, valid_certs)
    corrupted_rows = [dict(r) for r in rows]
    for r in corrupted_rows:
        if int(r["n"]) == 251 and int(r["k"]) == 19:
            r["d_upper_new"] = "77"
            r["gain"] = "8"
    csv_ok_f, _, csv_stats_f = verify_csv_against_certs(corrupted_rows, valid_certs)
    if cov_251_shifted == "none" and (not csv_ok_f) and csv_stats_f["uncovered"] >= 1:
        rejected_controls += 1
    else:
        accepted_details.append(f"Control F (shifted [[251,19]] to 77) accepted: cov={cov_251_shifted}")

    # Control G: Shift all certificates' distance thresholds d -> d + 1
    total_controls += 1
    shifted_certs = [(nc, kc, dc + 1) for nc, kc, dc in valid_certs]
    csv_ok_g, _, csv_stats_g = verify_csv_against_certs(rows, shifted_certs)
    if (not csv_ok_g) and csv_stats_g["uncovered"] > 0:
        rejected_controls += 1
    else:
        accepted_details.append(f"Control G (all cert d -> d+1) accepted: uncovered={csv_stats_g['uncovered']}")

    all_rejected = (rejected_controls == total_controls)
    return all_rejected, {
        "total_controls": total_controls,
        "rejected_controls": rejected_controls,
        "shifted_certs_uncovered_rows": csv_stats_g["uncovered"],
        "accepted_details": accepted_details,
    }


def main() -> None:
    t0 = time.monotonic()
    paper_dir = Path("./paper")
    dual_path, csv_path, copies_identical, n_dual_copies, n_csv_copies = find_data_files(paper_dir)
    print(f"[info] dual_v2.json: {dual_path} ({n_dual_copies} copies, identical={copies_identical})")
    print(f"[info] grassl_updates_v2.csv: {csv_path} ({n_csv_copies} copies)")

    # 1. Verify small-code foundations from definitions
    foundations = verify_foundations_small_codes()
    print(
        f"[foundations] parity_checks={foundations['parity_checks']}, "
        f"codes_verified={foundations['codes_verified']}"
    )

    # 2. Load and verify all integer Rains dual certificates
    with dual_path.open("r", encoding="utf-8") as f:
        certs = json.load(f)
    if not isinstance(certs, list):
        raise ValueError("dual_v2.json root is not a list")

    valid_certs: list[tuple[int, int, int]] = []
    cert_stats: list[dict] = []
    cert_failures: list[tuple[int, str]] = []
    total_ineqs = 0
    min_global_R = None

    for idx, cert in enumerate(certs):
        ok, reason, st = verify_certificate(cert, direct_crosscheck=True)
        if ok:
            valid_certs.append((st["n"], st["k"], st["d"]))
            cert_stats.append(st)
            total_ineqs += st["ineqs"]
            if min_global_R is None or st["min_R"] < min_global_R:
                min_global_R = st["min_R"]
        else:
            cert_failures.append((idx, reason))

    # Extra binomial Krawtchouk cross-check on first 3 certificates
    binom_checks = 0
    for cert in certs[:3]:
        n = cert["n"]
        for i in (0, 1, n // 2, n):
            row = krawtchouk_row_direct(n, i)
            for j in (0, 1, n // 2, n):
                if row[j] != krawtchouk_entry_binom(n, i, j):
                    cert_failures.append((-1, f"binomial Krawtchouk mismatch at n={n}, i={i}, j={j}"))
                binom_checks += 1

    print(
        f"[certs] total={len(certs)}, valid={len(valid_certs)}, failed={len(cert_failures)}, "
        f"ineqs={total_ineqs}, min_R={min_global_R}, binom_checks={binom_checks}"
    )
    if cert_failures:
        print(f"[certs] sample failures: {cert_failures[:5]}")

    # 3. Load and verify all 1,355 CSV entries against verified certificates
    with csv_path.open("r", encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))

    csv_ok, csv_errors, csv_stats = verify_csv_against_certs(rows, valid_certs)
    print(f"[csv] ok={csv_ok}, stats={csv_stats}")
    if csv_errors:
        print(f"[csv] sample errors: {csv_errors[:10]}")

    # 4. Run negative controls (only if we have valid certificates)
    if len(valid_certs) == len(certs) and len(certs) > 0:
        controls_rejected, ctrl_info = run_negative_controls(certs, cert_stats, rows, valid_certs)
    else:
        controls_rejected = False
        ctrl_info = {"total_controls": 0, "rejected_controls": 0, "accepted_details": ["skipped due to cert failures"]}
    print(f"[control] all_rejected={controls_rejected}, info={ctrl_info}")

    elapsed = time.monotonic() - t0
    print(f"[timing] elapsed={elapsed:.2f}s")

    certs_ok = (len(certs) == 399) and (len(cert_failures) == 0) and (total_ineqs == 80914)
    control_str = "REJECTED" if controls_rejected else "ACCEPTED"
    overall_ok = certs_ok and csv_ok and controls_rejected
    result = "HOLDS" if overall_ok else "FAILS"

    summary = {
        "result": result,
        "checked": (
            f"All {len(certs)} integer Rains dual certificates ({total_ineqs} exact weight inequalities, "
            f"with direct Krawtchouk polynomial cross-checks on 5 weights per certificate and binomial cross-checks), "
            f"all {csv_stats['rows']} pairs in deliverable/grassl_updates_v2.csv (direct and length-propagated exclusion, "
            f"154 lengths, cumulative reduction, max reduction outside 4 non-monotone entries, open-interval check, Table 1), "
            f"plus first-principles MacWilliams/Rains/length-propagation checks on [[4,2,2]], [[5,1,3]], and degenerate [[6,1,3]]."
        ),
        "not_checked": (
            "Lean 4.36.0 / Mathlib compilation and axiom check of the 146 declarations in Solution.lean / Challenge.lean "
            "(no Lean toolchain in environment), Palomar registry status (no network), and verification of transcribed "
            "bounds or full-table monotonicity closure against the unredistributed codetables.de HTML snapshot grassl_v2.html."
        ),
        "control": control_str,
        "numbers": (
            f"certs={len(valid_certs)}/{len(certs)}; ineqs={total_ineqs}; min_R={min_global_R}; "
            f"pairs={csv_stats['distinct_pairs']}; lengths={csv_stats['distinct_lengths']}; "
            f"direct={csv_stats['direct_covered']}; propagated={csv_stats['prop_only_covered']}; "
            f"uncovered={csv_stats['uncovered']}; cum_reduction={csv_stats['cum_reduction']}; "
            f"gain_ge_2={csv_stats['gain_ge_2']}; max_gain_excl_4nm={csv_stats['max_gain_excl_nm']} "
            f"at {csv_stats['max_gain_excl_nm_pairs']}; "
            f"controls_rejected={ctrl_info['rejected_controls']}/{ctrl_info['total_controls']}; "
            f"copies_identical={copies_identical}; elapsed={elapsed:.2f}s"
        ),
    }
    print(json.dumps(summary, ensure_ascii=False))


if __name__ == "__main__":
    main()
