#!/usr/bin/env python3
"""Independent verification of 'A Large Set of Affine Planes of Order Five'."""

from collections import Counter
import itertools
import json
import sys

LETTERS = "ABCDEFGHIJKLMNOPQRSTUVWXY"
CHAR_TO_IDX = {ch: i for i, ch in enumerate(LETTERS)}

# Matrices over F_5 from Section 2
I2 = ((1, 0), (0, 1))
NEG_I2 = ((4, 0), (0, 4))
A0 = ((2, 0), (0, 3))
B0 = ((0, 1), (4, 0))
C0 = ((1, 1), (2, 3))

# Starting permutations and orbit bounds from Table 1
SEED_STRINGS = [
    "ABCDEFGHIJKLMNOPQRSTUVWXY",  # 0
    "AGRNYTCPSWHFQBJXVEOULIMKD",  # 1
    "ABGYEFWPDJRLMXONQHSTUVCKI",  # 2
    "AUJNRBVFOSTCWGKHLPDXQEYIM",  # 3
    "ABTQIUEXJVPLDRGKONSYWCMHF",  # 4
    "ABRVFYXNUIHLJKMWDCSQTEPGO",  # 5
    "ABTHYQEXNFPLIRVWJCSDOUMGK",  # 6
    "ABNGRUHYCVILXDJEOMSPQFKTW",  # 7
    "ABNXUYHFRIJLVQECDGSOMTKWP",  # 8
    "ABJVCXQTUPELGMYKRNSWIDFHO",  # 9
    "ABRDGNXUIHVLWOEFKJSCMTPQY",  # 10
]

EXPECTED_ORBIT_BOUNDS = [1, 150, 100, 120, 200, 200, 200, 200, 200, 200, 200]

# Block keys and multiplicities from Table 2
EXPECTED_TABLE2 = {
    0: [("CDE", 20)],
    1: [
        ("CFK", 1), ("CFS", 1), ("CFW", 2), ("CGV", 4), ("CIJ", 1),
        ("CJO", 1), ("CKR", 2), ("CLP", 1), ("CLQ", 4), ("CMO", 1),
    ],
    2: [("CDG", 1), ("CGN", 1), ("CGU", 1), ("CHU", 2), ("CJR", 1), ("CMP", 2)],
    3: [("CDH", 1), ("CFN", 1), ("CFQ", 1), ("CJT", 1), ("FHM", 1), ("FJQ", 1)],
    4: [
        ("CDF", 1), ("CDI", 1), ("CFG", 1), ("CFJ", 1), ("CFL", 1),
        ("CHN", 1), ("CHP", 1), ("CHT", 1), ("CIS", 1), ("CLO", 1),
    ],
    5: [
        ("CFI", 1), ("CGI", 1), ("CGK", 1), ("CGQ", 1), ("CHI", 1),
        ("CHS", 1), ("CJP", 1), ("CJQ", 1), ("CMN", 1), ("CNS", 1),
    ],
    6: [
        ("CFH", 1), ("CGT", 1), ("CHO", 1), ("CIM", 1), ("CIP", 1),
        ("CKM", 1), ("CKN", 1), ("CKO", 1), ("CLN", 1), ("FLM", 1),
    ],
    7: [
        ("CDJ", 1), ("CFR", 1), ("CFT", 1), ("CGR", 1), ("CHJ", 1),
        ("CHL", 1), ("CIN", 1), ("CKS", 1), ("CLM", 1), ("FMQ", 1),
    ],
    8: [
        ("CFO", 1), ("CFP", 1), ("CFU", 1), ("CGH", 1), ("CHY", 1),
        ("CIQ", 1), ("CIX", 1), ("CNO", 1), ("FGN", 1), ("FHR", 1),
    ],
    9: [
        ("CFM", 1), ("CGJ", 1), ("CGP", 1), ("CGX", 1), ("CHK", 1),
        ("CJK", 1), ("CKL", 1), ("CMT", 1), ("FIV", 1), ("FJL", 1),
    ],
    10: [
        ("CFV", 1), ("CFX", 1), ("CGM", 1), ("CGO", 1), ("CGY", 1),
        ("CIR", 1), ("CKQ", 1), ("FHL", 1), ("FHV", 1), ("FIM", 1),
    ],
}


def idx_to_vec(idx: int) -> tuple[int, int]:
    return (idx % 5, idx // 5)


def vec_to_idx(x: int, y: int) -> int:
    return (x % 5) + 5 * (y % 5)


def mat_mul(m1, m2):
    return (
        ((m1[0][0] * m2[0][0] + m1[0][1] * m2[1][0]) % 5,
         (m1[0][0] * m2[0][1] + m1[0][1] * m2[1][1]) % 5),
        ((m1[1][0] * m2[0][0] + m1[1][1] * m2[1][0]) % 5,
         (m1[1][0] * m2[0][1] + m1[1][1] * m2[1][1]) % 5),
    )


def mat_neg(m):
    return (
        ((-m[0][0]) % 5, (-m[0][1]) % 5),
        ((-m[1][0]) % 5, (-m[1][1]) % 5),
    )


def mat_det(m) -> int:
    return (m[0][0] * m[1][1] - m[0][1] * m[1][0]) % 5


def mat_vec(m, v: tuple[int, int]) -> tuple[int, int]:
    x, y = v
    return ((m[0][0] * x + m[0][1] * y) % 5, (m[1][0] * x + m[1][1] * y) % 5)


def mat_pow(m, exp: int):
    res = I2
    base = m
    while exp > 0:
        if exp & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        exp >>= 1
    return res


def affine_perm(m, t: tuple[int, int]) -> tuple[int, ...]:
    tx, ty = t
    out = []
    for idx in range(25):
        nx, ny = mat_vec(m, idx_to_vec(idx))
        out.append(vec_to_idx(nx + tx, ny + ty))
    return tuple(out)


def compose(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(p[q[i]] for i in range(25))


def perm_order(p: tuple[int, ...]) -> int:
    ident = tuple(range(25))
    cur = p
    k = 1
    while cur != ident:
        cur = compose(p, cur)
        k += 1
        if k > 600:
            raise RuntimeError("permutation order exceeded 600")
    return k


def parse_perm(s: str) -> tuple[int, ...] | None:
    if len(s) != 25 or any(ch not in CHAR_TO_IDX for ch in s):
        return None
    p = tuple(CHAR_TO_IDX[ch] for ch in s)
    if len(set(p)) != 25:
        return None
    return p


def build_group():
    # Generate H = <A0, B0, C0> by closure
    gens = (A0, B0, C0)
    h_set = {I2}
    queue = [I2]
    while queue:
        cur = queue.pop()
        for g in gens:
            for nxt in (mat_mul(cur, g), mat_mul(g, cur)):
                if nxt not in h_set:
                    h_set.add(nxt)
                    queue.append(nxt)

    h_prod = [
        mat_mul(mat_mul(mat_pow(A0, i), mat_pow(B0, j)), mat_pow(C0, k))
        for i in range(4)
        for j in range(2)
        for k in range(3)
    ]

    c0_inv = mat_pow(C0, 2)
    relations_ok = (
        mat_mul(A0, A0) == NEG_I2
        and mat_mul(B0, B0) == NEG_I2
        and mat_mul(B0, A0) == mat_neg(mat_mul(A0, B0))
        and mat_pow(C0, 3) == I2
        and mat_mul(mat_mul(C0, A0), c0_inv) == B0
        and mat_mul(mat_mul(C0, B0), c0_inv) == mat_mul(A0, B0)
        and mat_mul(mat_mul(C0, mat_mul(A0, B0)), c0_inv) == A0
        and len(h_prod) == 24
        and len(set(h_prod)) == 24
        and set(h_prod) == h_set
        and all(mat_det(m) == 1 for m in h_set)
    )

    # Check regular action of H on V \ {0} and build normalization map
    norm_mat = {}
    regular_ok = True
    for x in range(5):
        for y in range(5):
            if (x, y) == (0, 0):
                continue
            hits = [m for m in h_prod if mat_vec(m, (x, y)) == (1, 0)]
            if len(hits) != 1:
                regular_ok = False
            else:
                norm_mat[(x, y)] = hits[0]
    regular_ok = regular_ok and len(norm_mat) == 24 and len(set(norm_mat.values())) == 24

    g_perms = [
        affine_perm(m, (tx, ty))
        for m in h_prod
        for tx in range(5)
        for ty in range(5)
    ]
    g_ok = (
        len(g_perms) == 600
        and len(set(g_perms)) == 600
        and all(len(set(g)) == 25 for g in g_perms)
    )

    return {
        "H": h_prod,
        "G": g_perms,
        "G_set": set(g_perms),
        "norm_mat": norm_mat,
        "group_ok": relations_ok and regular_ok and g_ok,
        "H_order": len(h_set),
        "G_order": len(set(g_perms)),
    }


def build_standard_plane():
    # Standard AG(2,5): lines y = m*x + b (m,b in F_5) and x = b (b in F_5)
    lines_pts = []
    for m in range(5):
        for b in range(5):
            pts = tuple(sorted(vec_to_idx(x, (m * x + b) % 5) for x in range(5)))
            lines_pts.append(pts)
    for b in range(5):
        pts = tuple(sorted(vec_to_idx(b, y) for y in range(5)))
        lines_pts.append(pts)
    lines_pts.sort()
    masks = tuple(sorted(
        (1 << a) | (1 << b) | (1 << c) | (1 << d) | (1 << e)
        for a, b, c, d, e in lines_pts
    ))
    return lines_pts, masks


def apply_perm_to_plane_pts(perm: tuple[int, ...], plane_pts: list[tuple[int, ...]]) -> tuple[int, ...]:
    return tuple(sorted(
        (1 << perm[a]) | (1 << perm[b]) | (1 << perm[c]) | (1 << perm[d]) | (1 << perm[e])
        for a, b, c, d, e in plane_pts
    ))


def verify_affine_plane_axioms(plane_masks: tuple[int, ...]) -> tuple[bool, str]:
    if len(plane_masks) != 30 or len(set(plane_masks)) != 30:
        return False, "expected 30 distinct blocks"
    pair_counts = [0] * 625
    for mask in plane_masks:
        if mask < 0 or mask >= (1 << 25) or mask.bit_count() != 5:
            return False, "block is not a 5-subset of 0..24"
        pts = []
        x = mask
        while x:
            lsb = x & -x
            pts.append(lsb.bit_length() - 1)
            x ^= lsb
        for i in range(5):
            row = pts[i] * 25
            for j in range(i + 1, 5):
                pair_counts[row + pts[j]] += 1
    for i in range(25):
        row = i * 25
        for j in range(i + 1, 25):
            if pair_counts[row + j] != 1:
                return False, f"pair ({i},{j}) covered {pair_counts[row + j]} times"

    # Check resolvability into 6 parallel classes of 5 pairwise-disjoint blocks
    classes = set()
    full_mask = (1 << 25) - 1
    for blk in plane_masks:
        cls = tuple(c for c in plane_masks if c == blk or (c & blk) == 0)
        if len(cls) != 5:
            return False, f"parallel class size {len(cls)} != 5"
        union = 0
        for c in cls:
            if union & c:
                return False, "parallel class blocks not pairwise disjoint"
            union |= c
        if union != full_mask:
            return False, "parallel class does not partition all 25 points"
        classes.add(cls)
    if len(classes) != 6:
        return False, f"expected 6 parallel classes, got {len(classes)}"
    if len({c for cls in classes for c in cls}) != 30:
        return False, "parallel classes do not cover all 30 blocks"
    return True, "ok"


def block_key_and_mult(block_pts: tuple[int, ...], norm_mat: dict) -> tuple[str, int]:
    best_key = None
    best_count = 0
    for u in block_pts:
        ux, uy = idx_to_vec(u)
        for v in block_pts:
            if v == u:
                continue
            vx, vy = idx_to_vec(v)
            m = norm_mat[((vx - ux) % 5, (vy - uy) % 5)]
            others = []
            for w in block_pts:
                if w == u or w == v:
                    continue
                wx, wy = idx_to_vec(w)
                ox, oy = mat_vec(m, ((wx - ux) % 5, (wy - uy) % 5))
                others.append(LETTERS[vec_to_idx(ox, oy)])
            others.sort()
            key = "".join(others)
            if best_key is None or key < best_key:
                best_key = key
                best_count = 1
            elif key == best_key:
                best_count += 1
    return best_key, best_count


def verify_construction(
    seed_strings: list[str],
    group_data: dict,
    w_pts: list[tuple[int, ...]],
    w_masks: tuple[int, ...],
    all_5subsets: frozenset[int],
    expected_orbit_bounds: list[int],
    expected_table2: dict[int, list[tuple[str, int]]],
) -> dict:
    g_perms = group_data["G"]
    g_set = group_data["G_set"]
    norm_mat = group_data["norm_mat"]

    perms = [parse_perm(s) for s in seed_strings]
    seeds_valid = len(perms) == 11 and all(p is not None for p in perms)
    if not seeds_valid:
        return {
            "all_ok": False,
            "partition_ok": False,
            "stab_ok": False,
            "table2_ok": False,
            "reason": "invalid seed permutation string",
        }

    # Check Section 2 stabilizer identities and orders
    a0_p = affine_perm(A0, (0, 0))
    neg_c0_p = affine_perm(mat_neg(C0), (0, 0))
    c0_p = affine_perm(C0, (0, 0))
    t_p = affine_perm(I2, (1, 0))
    l_p = affine_perm(((1, 1), (0, 1)), (0, 1))

    g_fixes_w = all(apply_perm_to_plane_pts(g, w_pts) == w_masks for g in g_perms)
    rhs_fix_w = all(
        apply_perm_to_plane_pts(m, w_pts) == w_masks
        for m in (a0_p, neg_c0_p, l_p, c0_p)
    )
    lhs_orders = [perm_order(a0_p), perm_order(neg_c0_p), perm_order(t_p), perm_order(c0_p)]
    lhs_in_g = all(m in g_set for m in (a0_p, neg_c0_p, t_p, c0_p))
    eq_ok = (
        compose(a0_p, perms[1]) == compose(perms[1], a0_p)
        and compose(neg_c0_p, perms[2]) == compose(perms[2], neg_c0_p)
        and compose(t_p, perms[3]) == compose(perms[3], l_p)
        and all(compose(c0_p, perms[i]) == compose(perms[i], c0_p) for i in range(4, 11))
    )
    stab_ok = g_fixes_w and rhs_fix_w and lhs_in_g and lhs_orders == [4, 6, 5, 3] and eq_ok

    # Full orbit expansion of all 11 starting planes
    all_planes: dict[tuple[int, ...], tuple[int, tuple[int, ...]]] = {}
    orbit_sizes = []
    inter_orbit_plane_overlaps = 0
    starting_planes_pts = []

    for i, pi_i in enumerate(perms):
        p_pts = [tuple(pi_i[p] for p in line) for line in w_pts]
        starting_planes_pts.append(p_pts)
        orbit_i: dict[tuple[int, ...], tuple[int, ...]] = {}
        for g in g_perms:
            plane = apply_perm_to_plane_pts(g, p_pts)
            if plane not in orbit_i:
                orbit_i[plane] = g
        orbit_sizes.append(len(orbit_i))
        for plane, witness_g in orbit_i.items():
            if plane in all_planes:
                inter_orbit_plane_overlaps += 1
            else:
                all_planes[plane] = (i, witness_g)

    # Verify every constituent plane directly (axioms + explicit AG(2,5) isomorphism)
    valid_planes = 0
    invalid_plane_reason = ""
    for plane, (i, witness_g) in all_planes.items():
        ax_ok, ax_msg = verify_affine_plane_axioms(plane)
        phi = compose(witness_g, perms[i])
        iso_ok = len(set(phi)) == 25 and apply_perm_to_plane_pts(phi, w_pts) == plane
        if ax_ok and iso_ok:
            valid_planes += 1
        elif not invalid_plane_reason:
            invalid_plane_reason = ax_msg if not ax_ok else "isomorphism witness mismatch"

    # Verify exact partition of all 53,130 five-element subsets
    block_counts: Counter[int] = Counter()
    for plane in all_planes:
        for blk in plane:
            block_counts[blk] += 1

    covered_keys = set(block_counts.keys())
    missing_5subsets = len(all_5subsets - covered_keys)
    unexpected_subsets = len(covered_keys - all_5subsets)
    overlapping_blocks = sum(c - 1 for c in block_counts.values() if c > 1)
    distinct_5subsets_covered = len(covered_keys & all_5subsets)

    partition_ok = (
        len(all_planes) == 1771
        and valid_planes == 1771
        and inter_orbit_plane_overlaps == 0
        and orbit_sizes == expected_orbit_bounds
        and distinct_5subsets_covered == 53130
        and missing_5subsets == 0
        and unexpected_subsets == 0
        and overlapping_blocks == 0
    )

    # Independently recompute Table 2 keys, multiplicities, and G-stabilizer orders
    table2_mismatches = []
    stab_mult_mismatches = 0
    global_keys: dict[str, int] = {}
    key_collisions = 0

    for i, p_pts in enumerate(starting_planes_pts):
        row_map: dict[str, set[int]] = {}
        for blk_pts in p_pts:
            key, mult = block_key_and_mult(blk_pts, norm_mat)
            row_map.setdefault(key, set()).add(mult)
            a, b, c, d, e = blk_pts
            blk_mask = (1 << a) | (1 << b) | (1 << c) | (1 << d) | (1 << e)
            stab_sz = sum(
                1 for g in g_perms
                if ((1 << g[a]) | (1 << g[b]) | (1 << g[c]) | (1 << g[d]) | (1 << g[e])) == blk_mask
            )
            if stab_sz != mult:
                stab_mult_mismatches += 1

        if any(len(ms) != 1 for ms in row_map.values()):
            table2_mismatches.append(f"row {i}: inconsistent multiplicity for same key")
            row_pairs = []
        else:
            row_pairs = sorted((k, next(iter(ms))) for k, ms in row_map.items())

        exp_pairs = sorted(expected_table2[i])
        if row_pairs != exp_pairs:
            table2_mismatches.append(f"row {i}: computed {row_pairs} != expected {exp_pairs}")

        for k, mult in row_pairs:
            if k in global_keys:
                key_collisions += 1
            else:
                global_keys[k] = mult

    mult_hist = dict(sorted(Counter(global_keys.values()).items()))
    orbit_sum = sum(600 // mult for mult in global_keys.values())
    table2_ok = (
        len(table2_mismatches) == 0
        and stab_mult_mismatches == 0
        and key_collisions == 0
        and len(global_keys) == 93
        and mult_hist == {1: 86, 2: 4, 4: 2, 20: 1}
        and orbit_sum == 53130
    )

    all_ok = group_data["group_ok"] and stab_ok and partition_ok and table2_ok
    return {
        "all_ok": all_ok,
        "group_ok": group_data["group_ok"],
        "stab_ok": stab_ok,
        "partition_ok": partition_ok,
        "table2_ok": table2_ok,
        "orbit_sizes": orbit_sizes,
        "distinct_planes": len(all_planes),
        "valid_planes": valid_planes,
        "invalid_plane_reason": invalid_plane_reason,
        "inter_orbit_plane_overlaps": inter_orbit_plane_overlaps,
        "distinct_5subsets_covered": distinct_5subsets_covered,
        "missing_5subsets": missing_5subsets,
        "unexpected_subsets": unexpected_subsets,
        "overlapping_blocks": overlapping_blocks,
        "table2_key_count": len(global_keys),
        "table2_mult_hist": mult_hist,
        "table2_orbit_sum": orbit_sum,
        "table2_mismatches": table2_mismatches[:3],
        "stab_mult_mismatches": stab_mult_mismatches,
        "key_collisions": key_collisions,
    }


def main() -> int:
    group_data = build_group()
    w_pts, w_masks = build_standard_plane()
    w_ok, w_msg = verify_affine_plane_axioms(w_masks)
    all_5subsets = frozenset(
        (1 << a) | (1 << b) | (1 << c) | (1 << d) | (1 << e)
        for a, b, c, d, e in itertools.combinations(range(25), 5)
    )
    assert len(all_5subsets) == 53130

    # Primary check on the paper's 11 starting permutations
    main_res = verify_construction(
        SEED_STRINGS,
        group_data,
        w_pts,
        w_masks,
        all_5subsets,
        EXPECTED_ORBIT_BOUNDS,
        EXPECTED_TABLE2,
    )

    # Negative control: transpose the first two letters ('A' and 'B') of pi_10
    corrupted_seeds = list(SEED_STRINGS)
    corrupted_seeds[10] = corrupted_seeds[10][1] + corrupted_seeds[10][0] + corrupted_seeds[10][2:]
    ctrl_res = verify_construction(
        corrupted_seeds,
        group_data,
        w_pts,
        w_masks,
        all_5subsets,
        EXPECTED_ORBIT_BOUNDS,
        EXPECTED_TABLE2,
    )

    # Control must be rejected by the core partition check itself (not only Table 2)
    control_rejected = (not ctrl_res["partition_ok"]) and (not ctrl_res["all_ok"])
    overall_holds = w_ok and main_res["all_ok"] and control_rejected

    print(f"Standard plane W valid: {w_ok} ({w_msg})")
    print(f"Group H order={group_data['H_order']}, G order={group_data['G_order']}, ok={group_data['group_ok']}")
    print(f"Main check: all_ok={main_res['all_ok']}, partition_ok={main_res['partition_ok']}, "
          f"stab_ok={main_res['stab_ok']}, table2_ok={main_res['table2_ok']}")
    print(f"Main orbit sizes: {main_res['orbit_sizes']} (sum={sum(main_res['orbit_sizes'])})")
    print(f"Main planes={main_res['distinct_planes']} (valid={main_res['valid_planes']}), "
          f"covered_5subsets={main_res['distinct_5subsets_covered']}/53130, "
          f"missing={main_res['missing_5subsets']}, overlaps={main_res['overlapping_blocks']}")
    print(f"Main Table 2: keys={main_res['table2_key_count']}, mult_hist={main_res['table2_mult_hist']}, "
          f"orbit_sum={main_res['table2_orbit_sum']}, mismatches={main_res['table2_mismatches']}")
    print(f"Negative control (pi_10 A<->B): partition_ok={ctrl_res['partition_ok']}, "
          f"all_ok={ctrl_res['all_ok']}, planes={ctrl_res['distinct_planes']}, "
          f"covered={ctrl_res['distinct_5subsets_covered']}/53130, "
          f"missing={ctrl_res['missing_5subsets']}, overlaps={ctrl_res['overlapping_blocks']}")

    summary = {
        "result": "HOLDS" if overall_holds else "FAILS",
        "checked": (
            "Group H (order 24, det 1, regular on V\\{0}) and G=V rtimes H (order 600); "
            "standard plane W=AG(2,5); Table 1 permutations and stabilizer equations; "
            "full expansion of all 11 G-orbits to 1,771 distinct planes; "
            "affine-plane axioms (S(2,5,25) + 6 parallel classes) and explicit AG(2,5) isomorphism for all planes; "
            "exact partition of all C(25,5)=53,130 5-subsets; "
            "recomputation of all 93 block keys, multiplicities, and exact G-stabilizers in Table 2."
        ),
        "not_checked": "",
        "control": "REJECTED" if control_rejected else "ACCEPTED",
        "numbers": (
            f"|H|={group_data['H_order']}, |G|={group_data['G_order']}, "
            f"orbits={main_res['orbit_sizes']}, planes={main_res['distinct_planes']}, "
            f"valid_planes={main_res['valid_planes']}, "
            f"covered_5subsets={main_res['distinct_5subsets_covered']}/53130, "
            f"missing={main_res['missing_5subsets']}, overlaps={main_res['overlapping_blocks']}, "
            f"table2_keys={main_res['table2_key_count']}, mult_hist={main_res['table2_mult_hist']}, "
            f"table2_orbit_sum={main_res['table2_orbit_sum']}; "
            f"control(pi_10 A<->B): planes={ctrl_res['distinct_planes']}, "
            f"covered={ctrl_res['distinct_5subsets_covered']}/53130, "
            f"missing={ctrl_res['missing_5subsets']}, overlaps={ctrl_res['overlapping_blocks']}"
        ),
    }
    print(json.dumps(summary))
    return 0 if overall_holds else 1


if __name__ == "__main__":
    sys.exit(main())
