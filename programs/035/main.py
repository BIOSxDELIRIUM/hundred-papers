#!/usr/bin/env python3
"""
Independent verification of the named finite claim in:
"Cyclic convolution gradings of coset complements exist exactly under a quotient parity condition"
Claim: "An example on $C_9$ separates this lift condition from quotient parity." (Example 2.2)
"""

import json
import sys


class FiniteGroup:
    """Explicit finite group with direct axiom verification and convolution."""

    def __init__(self, elements, mul_fn, inv_fn, identity):
        self.elements = tuple(elements)
        self.elem_set = frozenset(elements)
        self.mul = mul_fn
        self.inv = inv_fn
        self.e = identity
        self._verify_group_axioms()

    def _verify_group_axioms(self):
        assert self.e in self.elem_set, "Identity not in group"
        for x in self.elements:
            assert self.mul(self.e, x) == x and self.mul(x, self.e) == x
            ix = self.inv(x)
            assert ix in self.elem_set
            assert self.mul(x, ix) == self.e and self.mul(ix, x) == self.e
            for y in self.elements:
                xy = self.mul(x, y)
                assert xy in self.elem_set
                for z in self.elements:
                    assert self.mul(xy, z) == self.mul(x, self.mul(y, z))

    def pow(self, x, n):
        if n < 0:
            x = self.inv(x)
            n = -n
        res = self.e
        base = x
        while n > 0:
            if n & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            n >>= 1
        return res

    def left_coset(self, g, subset):
        return frozenset(self.mul(g, s) for s in subset)

    def conjugate(self, g, subset):
        ig = self.inv(g)
        return frozenset(self.mul(self.mul(g, s), ig) for s in subset)

    def reflect(self, h, subset):
        """Compute h * subset^{-1} from Definition 1.1."""
        return frozenset(self.mul(h, self.inv(s)) for s in subset)

    def is_proper_subgroup(self, K):
        if not K or K == self.elem_set or not (K <= self.elem_set):
            return False
        if self.e not in K:
            return False
        for a in K:
            if self.inv(a) not in K:
                return False
            for b in K:
                if self.mul(a, b) not in K:
                    return False
        return True

    def in_normalizer(self, v, K):
        return v in self.elem_set and self.conjugate(v, K) == K

    def indicator(self, subset):
        return {x: (1 if x in subset else 0) for x in self.elements}

    def convolve(self, f, g):
        """Exact convolution (f * g)(x) = sum_{y in G} f(y) g(y^{-1} x)."""
        out = {}
        for x in self.elements:
            total = 0
            for y in self.elements:
                total += f[y] * g[self.mul(self.inv(y), x)]
            out[x] = total
        return out


def make_cyclic_group(n):
    return FiniteGroup(
        elements=range(n),
        mul_fn=lambda a, b: (a + b) % n,
        inv_fn=lambda a: (-a) % n,
        identity=0,
    )


def is_chain(family):
    """Return True iff family is linearly ordered by set inclusion."""
    sets = list(family)
    for i in range(len(sets)):
        for j in range(i + 1, len(sets)):
            if not (sets[i] <= sets[j] or sets[j] <= sets[i]):
                return False
    return True


def decompose_in_chain_cone(G, func, family):
    """
    Exact check whether integer-valued func lies in the nonnegative cone
    C = {sum_{A in family} c_A 1_A : c_A >= 0} for a chain family.
    Returns (ok, list_of_(set, coeff), reason).
    """
    if not is_chain(family):
        return False, None, "family is not a chain"

    nonempty = sorted({A for A in family if len(A) > 0}, key=len)
    for i in range(len(nonempty) - 1):
        if not (nonempty[i] < nonempty[i + 1]):
            return False, None, "chain strict inclusion failed"

    if not nonempty:
        if all(val == 0 for val in func.values()):
            return True, [], "zero function in empty cone"
        return False, None, "nonzero function in empty cone"

    # Must vanish outside the largest set in the chain
    for x in G.elem_set - nonempty[-1]:
        if func[x] != 0:
            return False, None, f"nonzero outside largest generator at x={x}"

    # Must be constant on each stratum D_k = A_k \ A_{k-1}
    stratum_vals = []
    prev = frozenset()
    for A in nonempty:
        stratum = A - prev
        vals = {func[x] for x in stratum}
        if len(vals) != 1:
            return False, None, "not constant on a chain stratum"
        stratum_vals.append(next(iter(vals)))
        prev = A

    # Coefficients c_k = val_k - val_{k+1} must all be >= 0
    m = len(stratum_vals)
    coeffs = []
    for k in range(m - 1):
        c = stratum_vals[k] - stratum_vals[k + 1]
        if c < 0:
            return False, None, "negative cone coefficient required"
        coeffs.append(c)
    if stratum_vals[-1] < 0:
        return False, None, "negative top cone coefficient required"
    coeffs.append(stratum_vals[-1])

    # Independent forward reconstruction check
    for x in G.elements:
        recon = sum(c for A, c in zip(nonempty, coeffs) if x in A)
        if recon != func[x]:
            return False, None, f"reconstruction mismatch at x={x}"

    return True, list(zip(nonempty, coeffs)), "ok"


def check_quotient_parity(G, K, v, r):
    """Check Eq. (1.2): q^r = K (r even) or q^{2r} = K != q^r (r odd)."""
    qr = G.left_coset(G.pow(v, r), K)
    q2r = G.left_coset(G.pow(v, 2 * r), K)
    if r % 2 == 0:
        return (qr == K), {"r_parity": "even", "qr_eq_K": (qr == K)}
    return (q2r == K and qr != K), {
        "r_parity": "odd",
        "q2r_eq_K": (q2r == K),
        "qr_ne_K": (qr != K),
    }


def check_aligned_chain_grading(G, K, v, r, families, max_nonempty=3):
    """Directly verify Definition 1.1 (chains, closure, target, alignment)."""
    if len(families) != r:
        return False, {"reason": f"expected {r} families, got {len(families)}"}

    max_gen_seen = 0
    for j, fam in enumerate(families):
        for A in fam:
            if not (A <= G.elem_set):
                return False, {"reason": f"set outside G in family {j}"}
        if not is_chain(fam):
            return False, {"reason": f"family {j} is not linearly ordered by inclusion"}
        nonempty_cnt = len({A for A in fam if len(A) > 0})
        max_gen_seen = max(max_gen_seen, nonempty_cnt)
        if nonempty_cnt > max_nonempty:
            return False, {
                "reason": f"family {j} has {nonempty_cnt} > {max_nonempty} nonempty sets"
            }

    # Target indicator 1_{G \ vK} in C_{1 mod r}
    target_set = G.elem_set - G.left_coset(v, K)
    target_ind = G.indicator(target_set)
    target_ok, target_decomp, target_reason = decompose_in_chain_cone(
        G, target_ind, families[1 % r]
    )
    if not target_ok:
        return False, {"reason": f"target not in C_1: {target_reason}"}

    # Exhaustive convolution closure over all generator pairs
    convolutions_checked = 0
    product_decomps = {}
    for a in range(r):
        for b in range(r):
            target_fam = families[(a + b) % r]
            for idx_a, A in enumerate(families[a]):
                ind_A = G.indicator(A)
                for idx_b, B in enumerate(families[b]):
                    ind_B = G.indicator(B)
                    conv = G.convolve(ind_A, ind_B)
                    ok, decomp, reason = decompose_in_chain_cone(G, conv, target_fam)
                    convolutions_checked += 1
                    if not ok:
                        return False, {
                            "reason": f"closure failed for (a={a}, b={b}, idx=({idx_a},{idx_b})): {reason}",
                            "convolutions_checked": convolutions_checked,
                        }
                    product_decomps[(a, b, idx_a, idx_b)] = decomp

    # Exhaustive alignment check over all label pairs (a, b)
    alignment_pairs_checked = 0
    for a in range(r):
        for b in range(r):
            aligned = False
            for t in G.elements:
                shifted_b = [G.left_coset(t, B) for B in families[b]]
                if is_chain(list(families[a]) + shifted_b):
                    aligned = True
                    break
            alignment_pairs_checked += 1
            if not aligned:
                return False, {
                    "reason": f"alignment failed for (a={a}, b={b})",
                    "convolutions_checked": convolutions_checked,
                    "alignment_pairs_checked": alignment_pairs_checked,
                }

    return True, {
        "max_nonempty_generators": max_gen_seen,
        "convolutions_checked": convolutions_checked,
        "alignment_pairs_checked": alignment_pairs_checked,
        "target_decomp": [(sorted(A), c) for A, c in target_decomp],
        "product_decomps": product_decomps,
    }


def check_lift_condition(G, K, v, r):
    """Check Eq. (1.3): whether some h in v^2 K satisfies h^r = e."""
    v2K = G.left_coset(G.pow(v, 2), K)
    powers = {h: G.pow(h, r) for h in sorted(v2K)}
    lifts = [h for h, p in powers.items() if p == G.e]
    return (len(lifts) > 0), {
        "v2K": sorted(v2K),
        "powers": powers,
        "lifts": lifts,
    }


def check_reflection_homomorphisms(G, K, v, r, families=None):
    """
    Independently enumerate ALL group homomorphisms rho: C_r -> G and test:
    1) Whether ANY C_r-core system with rho can have 1_{G \ vK} in C_{1 mod r}
       (checked directly via symmetry identity f(x) = f(x^{-1} rho(1)) and
       exhaustive enumeration of all 2^|G| subsets when |G| <= 12).
    2) Whether rho makes the supplied `families` a valid core system.
    """
    seen_rhos = set()
    homomorphisms = []
    for h in G.elements:
        rho = tuple(G.pow(h, j) for j in range(r))
        if rho in seen_rhos:
            continue
        is_hom = True
        for a in range(r):
            for b in range(r):
                if rho[(a + b) % r] != G.mul(rho[a], rho[b]):
                    is_hom = False
                    break
            if not is_hom:
                break
        if is_hom:
            seen_rhos.add(rho)
            homomorphisms.append(rho)

    target_set = G.elem_set - G.left_coset(v, K)
    target = G.indicator(target_set)

    obstructions = []
    possible_rhos = []
    explicit_core_systems = []
    all_labels_blocked = True

    for rho in homomorphisms:
        h1 = rho[1 % r]

        # Exhaustively verify every h1-reflected subset satisfies indicator symmetry
        sym_subset_count = None
        if len(G.elements) <= 12:
            sym_count = 0
            for mask in range(1 << len(G.elements)):
                A = frozenset(
                    G.elements[i]
                    for i in range(len(G.elements))
                    if (mask >> i) & 1
                )
                if G.reflect(h1, A) == A:
                    sym_count += 1
                    for x in G.elements:
                        assert (x in A) == (G.mul(G.inv(x), h1) in A)
            sym_subset_count = sym_count

        # Check whether target violates f(x) == f(x^{-1} h1)
        witness = None
        for x in G.elements:
            partner = G.mul(G.inv(x), h1)
            if target[x] != target[partner]:
                witness = (x, partner, target[x], target[partner])
                break

        # Also check whether ANY label a in C_r could reflect target under rho
        for a in range(r):
            ha = rho[a]
            label_blocked = any(
                target[x] != target[G.mul(G.inv(x), ha)] for x in G.elements
            )
            if not label_blocked:
                all_labels_blocked = False

        if witness is not None:
            obstructions.append(
                {
                    "rho_1": h1,
                    "witness_x": witness[0],
                    "partner_x_inv_h1": witness[1],
                    "f_x": witness[2],
                    "f_partner": witness[3],
                    "symmetric_subsets_of_G": sym_subset_count,
                }
            )
        else:
            possible_rhos.append(rho)
            if families is not None and len(families) == r:
                reflects_all = True
                for j in range(r):
                    for A in families[j]:
                        if G.reflect(rho[j], A) != A:
                            reflects_all = False
                            break
                    if not reflects_all:
                        break
                if reflects_all:
                    explicit_core_systems.append(rho)

    return {
        "num_homomorphisms": len(homomorphisms),
        "homomorphism_generators": [rho[1 % r] for rho in homomorphisms],
        "no_core_system_possible": (len(possible_rhos) == 0),
        "all_labels_blocked": all_labels_blocked,
        "obstructions": obstructions,
        "explicit_core_system_found": (len(explicit_core_systems) > 0),
        "explicit_core_system_generators": [
            rho[1 % r] for rho in explicit_core_systems
        ],
    }


def check_separation_example(G, K, v, r, families):
    """
    Full verifier for a candidate example separating the torsion lift condition
    from quotient parity:
      1. K < G proper subgroup, v in N_G(K)
      2. Quotient parity holds
      3. `families` is a valid aligned C_r-chain grading with <= 3 nonempty
         generators per family and 1_{G \ vK} in C_{1 mod r}
      4. Torsion lift condition FAILS (no h in v^2 K has h^r = e)
      5. No reflection homomorphism rho: C_r -> G makes ANY C_r-chain grading
         with 1_{G \ vK} in C_{1 mod r} into a core system
    """
    subgroup_ok = G.is_proper_subgroup(K)
    normalizer_ok = G.in_normalizer(v, K) if subgroup_ok else False
    parity_ok, parity_info = (
        check_quotient_parity(G, K, v, r)
        if (subgroup_ok and normalizer_ok)
        else (False, {"reason": "invalid subgroup/normalizer"})
    )
    grading_ok, grading_info = (
        check_aligned_chain_grading(G, K, v, r, families, max_nonempty=3)
        if (subgroup_ok and normalizer_ok)
        else (False, {"reason": "invalid subgroup/normalizer"})
    )
    lift_exists, lift_info = (
        check_lift_condition(G, K, v, r)
        if (subgroup_ok and normalizer_ok)
        else (False, {"reason": "invalid subgroup/normalizer"})
    )
    refl_info = (
        check_reflection_homomorphisms(G, K, v, r, families)
        if (subgroup_ok and normalizer_ok)
        else {"no_core_system_possible": False}
    )

    passed = (
        subgroup_ok
        and normalizer_ok
        and parity_ok
        and grading_ok
        and (not lift_exists)
        and refl_info["no_core_system_possible"]
    )
    return passed, {
        "subgroup_ok": subgroup_ok,
        "normalizer_ok": normalizer_ok,
        "parity_ok": parity_ok,
        "parity_info": parity_info,
        "grading_ok": grading_ok,
        "grading_info": grading_info,
        "lift_exists": lift_exists,
        "lift_info": lift_info,
        "refl_info": refl_info,
    }


def main():
    # --- Main Finite Claim: Example 2.2 on G = C_9 ---
    G = make_cyclic_group(9)
    K = frozenset({0, 3, 6})
    v = 1
    r = 6

    # Cosets K_j = j + K and table T_j copied directly from Example 2.2
    K0 = frozenset({0, 3, 6})
    K1 = frozenset({1, 4, 7})
    K2 = frozenset({2, 5, 8})
    G_all = G.elem_set

    T_paper = [
        K0,            # j = 0: K_0
        G_all - K1,    # j = 1: G \ K_1
        K2,            # j = 2: K_2
        G_all - K0,    # j = 3: G \ K_0
        K1,            # j = 4: K_1
        G_all - K2,    # j = 5: G \ K_2
    ]
    families_paper = [[T_paper[j], G_all] for j in range(r)]

    main_passed, main_report = check_separation_example(G, K, v, r, families_paper)

    # Check every explicit numeric statement printed in Example 2.2
    s = len(K)
    N = len(G.elements)
    paper_numbers_ok = (s == 3) and (N - 2 * s == 3)

    # Verify the product table coefficients for T_i * T_j match s=3 and N-2s=3
    product_table_matches_paper = False
    if main_report["grading_ok"]:
        decomps = main_report["grading_info"]["product_decomps"]
        product_table_matches_paper = True
        for i in range(r):
            for j in range(r):
                d = dict(decomps[(i, j, 0, 0)])
                T_sum = T_paper[(i + j) % r]
                if i % 2 == 1 and j % 2 == 1:
                    expected = {T_sum: 3, G_all: 3}
                else:
                    expected = {T_sum: 3, G_all: 0}
                if d != expected:
                    product_table_matches_paper = False

    # Verify the paper's exact lift calculation: h in {2,5,8} => 6h = 3 in C_9
    lift_info = main_report["lift_info"]
    paper_lift_values_ok = (
        lift_info["v2K"] == [2, 5, 8]
        and all(lift_info["powers"][h] == 3 for h in (2, 5, 8))
    )

    all_main_ok = (
        main_passed
        and paper_numbers_ok
        and product_table_matches_paper
        and paper_lift_values_ok
    )

    print("=== MAIN CLAIM CHECK (Example 2.2: C_9, K={0,3,6}, v=1, r=6) ===")
    print(f"subgroup_ok={main_report['subgroup_ok']}, normalizer_ok={main_report['normalizer_ok']}")
    print(f"quotient_parity_ok={main_report['parity_ok']} ({main_report['parity_info']})")
    print(
        f"aligned_chain_grading_ok={main_report['grading_ok']}, "
        f"convolutions_checked={main_report['grading_info'].get('convolutions_checked')}, "
        f"alignment_pairs_checked={main_report['grading_info'].get('alignment_pairs_checked')}, "
        f"max_nonempty={main_report['grading_info'].get('max_nonempty_generators')}"
    )
    print(
        f"paper_table_coeffs_ok={product_table_matches_paper} (s={s}, N-2s={N-2*s})"
    )
    print(
        f"lift_exists={main_report['lift_exists']}, v2K={lift_info['v2K']}, "
        f"6*h mod 9={lift_info['powers']}, paper_lift_values_ok={paper_lift_values_ok}"
    )
    refl = main_report["refl_info"]
    print(
        f"homomorphisms C_6->C_9: {refl['num_homomorphisms']} "
        f"(rho(1) in {refl['homomorphism_generators']}), "
        f"no_core_system_possible={refl['no_core_system_possible']}, "
        f"all_labels_blocked={refl['all_labels_blocked']}"
    )
    for obs in refl["obstructions"]:
        print(f"  obstruction for rho(1)={obs['rho_1']}: {obs}")

    # --- NEGATIVE CONTROLS (all run through the exact same checker) ---
    print("\n=== NEGATIVE CONTROLS ===")

    # Control 1: Corrupted grading table on C_9, r=6 (replace T_2 = K_2 with K_0)
    families_corrupted = [list(fam) for fam in families_paper]
    families_corrupted[2] = [K0, G_all]
    c1_passed, c1_report = check_separation_example(G, K, v, r, families_corrupted)
    print(
        f"Control 1 (corrupted T_2=K_0): passed={c1_passed}, "
        f"grading_ok={c1_report['grading_ok']} ({c1_report['grading_info'].get('reason')})"
    )

    # Control 2: Shifted r = 18 on C_9, K={0,3,6}, v=1 (lift holds & core system exists)
    r_shift_18 = 18
    families_r18 = [
        [G.left_coset(j % 9, K), G_all]
        if j % 2 == 0
        else [G_all - G.left_coset(j % 9, K), G_all]
        for j in range(r_shift_18)
    ]
    c2_passed, c2_report = check_separation_example(G, K, v, r_shift_18, families_r18)
    print(
        f"Control 2 (shifted r=18): passed={c2_passed}, "
        f"parity_ok={c2_report['parity_ok']}, grading_ok={c2_report['grading_ok']}, "
        f"lift_exists={c2_report['lift_exists']} (lifts={c2_report['lift_info']['lifts']}), "
        f"explicit_core_system_found={c2_report['refl_info']['explicit_core_system_found']} "
        f"(rho(1) in {c2_report['refl_info']['explicit_core_system_generators']})"
    )

    # Control 3: Shifted odd r = 3 on C_9, K={0,3,6}, v=1 (quotient parity fails: q^3 = K)
    r_shift_3 = 3
    families_r3 = [[K0, G_all], [G_all - K1, G_all], [K2, G_all]]
    c3_passed, c3_report = check_separation_example(G, K, v, r_shift_3, families_r3)
    print(
        f"Control 3 (shifted r=3): passed={c3_passed}, "
        f"parity_ok={c3_report['parity_ok']} ({c3_report['parity_info']}), "
        f"grading_ok={c3_report['grading_ok']}"
    )

    controls_rejected = (
        (not c1_passed)
        and (not c2_passed)
        and c2_report["grading_ok"]
        and c2_report["refl_info"]["explicit_core_system_found"]
        and (not c3_passed)
    )
    control_status = "REJECTED" if controls_rejected else "ACCEPTED"

    if all_main_ok and controls_rejected:
        result = "HOLDS"
    else:
        result = "FAILS"

    final_json = {
        "result": result,
        "checked": (
            "Example 2.2 on G=C_9, K={0,3,6}, v=1, r=6 directly from Definition 1.1: "
            "proper subgroup and normalizer, quotient parity q^6=K, chain structure and "
            "<=3 nonempty generators, 1_{G\\K_1} in C_1, all 144 generator convolutions "
            "with exact integer cone coefficients (confirming s=3, N-2s=3), all 36 alignment "
            "pairs, lift failure 6h=3 mod 9 for all h in {2,5,8}, and exhaustive non-existence "
            "of any reflection homomorphism rho: C_6 -> C_9 across all 3 homomorphisms and all "
            "2^9=512 subsets of C_9; plus 3 negative controls (corrupted T_2, shifted r=18 with "
            "verified core system, shifted r=3 failing parity)."
        ),
        "not_checked": (
            "General universal statements of Theorem A and Corollary 3.1 across arbitrary finite "
            "groups beyond the named finite C_9 separation claim."
        ),
        "control": control_status,
        "numbers": (
            f"N={N}, s={s}, N-2s={N-2*s}, r={r}, "
            f"convolutions_checked={main_report['grading_info'].get('convolutions_checked')}, "
            f"alignment_pairs_checked={main_report['grading_info'].get('alignment_pairs_checked')}, "
            f"max_nonempty_generators={main_report['grading_info'].get('max_nonempty_generators')}, "
            f"v2K_6h_mod_9={lift_info['powers']}, "
            f"homomorphisms_C6_to_C9={refl['num_homomorphisms']}, "
            f"symmetric_subsets_per_hom=32/512, "
            f"r18_verified_core_system_lifts={c2_report['refl_info']['explicit_core_system_generators']}"
        ),
    }
    print(json.dumps(final_json))


if __name__ == "__main__":
    main()
