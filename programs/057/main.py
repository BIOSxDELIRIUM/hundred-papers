#!/usr/bin/env python3
"""
Independent exact-arithmetic verifier for:
  - Theorem 2.1 (545,061-vertex bipartite hub counterexample H_phi),
  - Section 3 (70,949-vertex explicit split and bipartite counterexamples G_split, G_bip),
  - Section 5.5 exact rational mean-gap inequality,
  - Direct brute-force verification of the graph-theoretic polynomial and
    transfer-matrix identities on small instances constructed from definitions,
  - Negative controls using shifted parameters run through the exact same checkers.
"""

from fractions import Fraction
import json
import math
import time


# ---------------------------------------------------------------------------
# Exact integer utilities
# ---------------------------------------------------------------------------

def ceil_div(num: int, den: int) -> int:
    if den <= 0:
        raise ValueError("Denominator must be positive")
    if num >= 0:
        return (num + den - 1) // den
    return -((-num) // den)


def ceil_rshift(num: int, shift: int) -> int:
    if shift <= 0:
        return num << (-shift)
    if num == 0:
        return 0
    if num > 0:
        return ((num - 1) >> shift) + 1
    return -((-num) >> shift)


def sieve_primes(limit: int) -> list[int]:
    if limit < 2:
        return []
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = 0
    is_prime[1] = 0
    r = math.isqrt(limit)
    for p in range(2, r + 1):
        if is_prime[p]:
            start = p * p
            count = (limit - start) // p + 1
            is_prime[start : limit + 1 : p] = bytearray(count)
    return [i for i, flag in enumerate(is_prime) if flag]


def product_tree(factors: list[int]) -> int:
    if not factors:
        return 1
    cur = factors
    while len(cur) > 1:
        nxt = [cur[i] * cur[i + 1] for i in range(0, len(cur) - 1, 2)]
        if len(cur) & 1:
            nxt.append(cur[-1])
        cur = nxt
    return cur[0]


def fast_comb(n: int, k: int, primes: list[int]) -> int:
    """Exact binomial coefficient via Legendre's formula and a product tree."""
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    k = min(k, n - k)
    nk = n - k
    factors = []
    for p in primes:
        if p > n:
            break
        e = 0
        q = p
        while q <= n:
            e += (n // q) - (k // q) - (nk // q)
            q *= p
        if e == 1:
            factors.append(p)
        elif e > 1:
            factors.append(p ** e)
    return product_tree(factors)


def pow_up(base: int, exp: int, bits: int) -> int:
    """Upward-rounded fixed-point exponentiation on grid S = 2^bits."""
    S = 1 << bits
    mask = S - 1
    res = S
    while exp:
        if exp & 1:
            res = (res * base + mask) >> bits
        exp >>= 1
        if exp:
            base = (base * base + mask) >> bits
    return res


def pow_lo(base: int, exp: int, bits: int) -> int:
    """Downward-rounded fixed-point exponentiation on grid S = 2^bits."""
    res = 1 << bits
    while exp:
        if exp & 1:
            res = (res * base) >> bits
        exp >>= 1
        if exp:
            base = (base * base) >> bits
    return res


def poly_mul(p: list[int], q: list[int]) -> list[int]:
    out = [0] * (len(p) + len(q) - 1)
    for i, pi in enumerate(p):
        if pi:
            for j, qj in enumerate(q):
                out[i + j] += pi * qj
    return out


# ---------------------------------------------------------------------------
# Part 1: Direct brute-force graph checks of the underlying identities
# ---------------------------------------------------------------------------

def domination_poly_bruteforce(n: int, adj: list[int]) -> list[int]:
    """Compute D_G(t) directly from the definition by enumerating all 2^n subsets."""
    closed = [adj[v] | (1 << v) for v in range(n)]
    poly = [0] * (n + 1)
    for mask in range(1 << n):
        ok = True
        for v in range(n):
            if (mask & closed[v]) == 0:
                ok = False
                break
        if ok:
            poly[mask.bit_count()] += 1
    return poly


def verify_small_hub() -> bool:
    """Verify Eqs. (1), (2), (3), bipartition, and greedy conditional expectations on (a=2,b=2,d=2)."""
    a, b, d = 2, 2, 2
    m = a * d
    M = m + 2 * b
    n_QG = a + 3 * b + m
    n_H = a + 5 * b + m + 1
    phi = {(0, 0): 0, (0, 1): 1, (1, 0): 1, (1, 1): 0}

    def add_edge(adj: list[int], u: int, v: int) -> None:
        if u == v:
            raise AssertionError("Self-loop created")
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    adj_Q = [0] * n_QG
    # Token vertices Z: a+b .. a+b+m-1
    for l in range(a):
        for j in range(d):
            z = a + b + l * d + j
            add_edge(adj_Q, z, l)
            add_edge(adj_Q, z, a + phi[(l, j)])
    # Private u-leaves U: a+b+m .. a+b+m+2b-1
    for r in range(b):
        for s in range(2):
            u = a + b + m + 2 * r + s
            add_edge(adj_Q, u, a + r)

    # Split graph G_phi: make L u R a clique
    adj_G = adj_Q[:]
    for u in range(a + b):
        for v in range(u + 1, a + b):
            add_edge(adj_G, u, v)

    # Bipartite hub extension H_phi: add hub h and 2b private v-leaves
    adj_H = adj_Q[:] + [0] * (1 + 2 * b)
    h = n_QG
    for u in range(a + b):
        add_edge(adj_H, h, u)
    for i in range(2 * b):
        add_edge(adj_H, h, n_QG + 1 + i)

    # Verify bipartition A = L u R u V_h, B = Z u U u {h}
    part_A = set(range(a + b)) | set(range(n_QG + 1, n_H))
    part_B = set(range(a + b, n_QG)) | {h}
    assert part_A.isdisjoint(part_B) and len(part_A | part_B) == n_H
    for u in range(n_H):
        for v in range(n_H):
            if (adj_H[u] >> v) & 1:
                assert (u in part_A) != (v in part_A)

    D_Q = domination_poly_bruteforce(n_QG, adj_Q)
    D_G = domination_poly_bruteforce(n_QG, adj_G)
    D_H = domination_poly_bruteforce(n_H, adj_H)

    # Precompute (1+t)^k
    pow_1pt = [[1]]
    for _ in range(a + M + 2 * b):
        pow_1pt.append(poly_mul(pow_1pt[-1], [1, 1]))

    # Check Eq. (1) for D_G and extract C_phi
    D_G_eq1 = [0] * (n_QG + 1)
    C_phi = [0] * (n_QG + 1)
    for X_mask in range(1 << a):
        x_sz = X_mask.bit_count()
        for Y_mask in range(1 << b):
            y_sz = Y_mask.bit_count()
            e_xy = sum(
                1
                for (l, j), r in phi.items()
                if ((X_mask >> l) & 1) and ((Y_mask >> r) & 1)
            )
            shift = a + b - x_sz + y_sz + e_xy
            free = M - 2 * y_sz - e_xy
            for k, coeff in enumerate(pow_1pt[free]):
                D_G_eq1[shift + k] += coeff
                if x_sz > 0 and y_sz > 0:
                    C_phi[shift + k] += coeff
    assert D_G == D_G_eq1

    # Check Eq. (2) for D_H
    t1 = [0] + poly_mul(pow_1pt[2 * b], D_G)
    t2 = [0] * (2 * b) + D_Q
    D_H_eq2 = [0] * (n_H + 1)
    for k, val in enumerate(t1):
        D_H_eq2[k] += val
    for k, val in enumerate(t2):
        D_H_eq2[k] += val
    assert D_H == D_H_eq2

    # Check F_A, F_B bounds on D_H
    F_A = [0] * (b + 1) + pow_1pt[a + m + 4 * b]
    q_factor = [1]
    for _ in range(b):
        q_factor = poly_mul(q_factor, [1, 3, 1])
    F_B = [0] * (a + b + 1) + poly_mul(pow_1pt[m + 2 * b], q_factor)
    mixed_H = [0] + poly_mul(pow_1pt[2 * b], C_phi)
    for k in range(n_H + 1):
        fa = F_A[k] if k < len(F_A) else 0
        fb = F_B[k] if k < len(F_B) else 0
        mh = mixed_H[k] if k < len(mixed_H) else 0
        oh = t2[k] if k < len(t2) else 0
        assert D_H[k] >= fa
        assert D_H[k] >= fb
        assert D_H[k] <= fa + fb + mh + oh

    # Check Eq. (3) by averaging C_phi(1)/W over ALL b^(a*d) maps phi
    W = 1 << (a + M)
    total_C1 = 0
    num_maps = b ** m
    tokens = [(l, j) for l in range(a) for j in range(d)]
    for code in range(num_maps):
        cur_phi = {}
        tmp = code
        for tok in tokens:
            cur_phi[tok] = tmp % b
            tmp //= b
        for X_mask in range(1, 1 << a):
            for Y_mask in range(1, 1 << b):
                y_sz = Y_mask.bit_count()
                e_xy = sum(
                    1
                    for (l, j), r in cur_phi.items()
                    if ((X_mask >> l) & 1) and ((Y_mask >> r) & 1)
                )
                total_C1 += 1 << (M - 2 * y_sz - e_xy)
    avg_C1_over_W = Fraction(total_C1, num_maps * W)
    eq3 = Fraction(0)
    for y in range(1, b + 1):
        eq3 += (
            Fraction(math.comb(b, y), 4 ** y)
            * ((1 + (1 - Fraction(y, 2 * b)) ** d) ** a - 1)
        )
    eq3 /= 1 << a
    assert avg_C1_over_W == eq3

    # Check the deterministic conditional-expectation algorithm on (a=2,b=2,d=2)
    def cond_exp(partial: dict[tuple[int, int], int]) -> Fraction:
        s_val = Fraction(0)
        for X_mask in range(1, 1 << a):
            q_psi = sum(
                1 for (l, j) in tokens if ((X_mask >> l) & 1) and (l, j) not in partial
            )
            for Y_mask in range(1, 1 << b):
                y_sz = Y_mask.bit_count()
                e_psi = sum(
                    1
                    for (l, j), r in partial.items()
                    if ((X_mask >> l) & 1) and ((Y_mask >> r) & 1)
                )
                s_val += Fraction(1 << (M - 2 * y_sz - e_psi), 1) * (
                    (1 - Fraction(y_sz, 2 * b)) ** q_psi
                )
        return s_val

    partial: dict[tuple[int, int], int] = {}
    cur_ce = cond_exp(partial)
    assert cur_ce / W == eq3
    for tok in tokens:
        cands = []
        for r in range(b):
            partial[tok] = r
            cands.append(cond_exp(partial))
        del partial[tok]
        assert sum(cands) == b * cur_ce
        best_r = min(range(b), key=lambda r: cands[r])
        assert cands[best_r] <= cur_ce
        partial[tok] = best_r
        cur_ce = cands[best_r]
    assert cur_ce / W <= eq3
    return True


def verify_small_sec3(m: int, A: int, b: int) -> bool:
    """Verify Section 3 bipartition, Eq. (5), Eq. (6), Eq. (8), and bipartite bound by brute force."""
    B = m * b
    E = 2 * b * A
    n = 3 * A + B + E
    a_list = [((i + 1) * A) // m - (i * A) // m for i in range(m)]
    assert sum(a_list) == A

    # Build vertex groups
    A_groups = []
    idx = 0
    for ai in a_list:
        A_groups.append(list(range(idx, idx + ai)))
        idx += ai
    B_groups = []
    for i in range(m):
        B_groups.append(list(range(idx, idx + b)))
        idx += b
    assert idx == A + B

    adj_bip = [0] * n

    def add_edge(adj: list[int], u: int, v: int) -> None:
        assert u != v
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    # 2 private leaves per A-core
    for u in range(A):
        for _ in range(2):
            add_edge(adj_bip, u, idx)
            idx += 1
    # Incidence vertices
    for i in range(m):
        b_nbrs = B_groups[(i - 1) % m] + B_groups[i]
        for u in A_groups[i]:
            for v in b_nbrs:
                add_edge(adj_bip, u, idx)
                add_edge(adj_bip, v, idx)
                idx += 1
    assert idx == n

    # Check bipartition: cores [0..A+B-1] vs non-cores [A+B..n-1]
    for u in range(n):
        for v in range(n):
            if (adj_bip[u] >> v) & 1:
                assert (u < A + B) != (v < A + B)

    adj_split = adj_bip[:]
    for u in range(A + B):
        for v in range(u + 1, A + B):
            add_edge(adj_split, u, v)

    D_bip = domination_poly_bruteforce(n, adj_bip)
    D_split = domination_poly_bruteforce(n, adj_split)

    # Check Eq. (5)
    pow_1pt = [[1]]
    for _ in range(E + 2 * A + B):
        pow_1pt.append(poly_mul(pow_1pt[-1], [1, 1]))
    D_split_eq5 = [0] * (n + 1)
    for U_mask in range(1 << (A + B)):
        r_U = (U_mask & ((1 << A) - 1)).bit_count()
        s_U = (U_mask >> A).bit_count()
        a_cnt = [sum((U_mask >> u) & 1 for u in A_groups[i]) for i in range(m)]
        b_cnt = [sum((U_mask >> v) & 1 for v in B_groups[i]) for i in range(m)]
        h_U = sum(a_cnt[i] * (b_cnt[(i - 1) % m] + b_cnt[i]) for i in range(m))
        shift = A + B + r_U - s_U + h_U
        free = E + 2 * A - 2 * r_U - h_U
        for k, coeff in enumerate(pow_1pt[free]):
            D_split_eq5[shift + k] += coeff
    assert D_split == D_split_eq5

    # Check Eq. (6) transfer matrix identity exactly as Fraction
    dim = b + 1
    M_mat = [[Fraction(1 if r == c else 0) for c in range(dim)] for r in range(dim)]
    for a_val in a_list:
        T_mat = [
            [
                Fraction(math.comb(b, l), 1 << b)
                * ((1 + Fraction(1, 1 << (2 + k + l))) ** a_val)
                for l in range(dim)
            ]
            for k in range(dim)
        ]
        nxt = [[Fraction(0) for _ in range(dim)] for _ in range(dim)]
        for r in range(dim):
            for c in range(dim):
                nxt[r][c] = sum(M_mat[r][t] * T_mat[t][c] for t in range(dim))
        M_mat = nxt
    tr_exact = sum(M_mat[k][k] for k in range(dim))
    Z = sum(D_split)
    C = 1 << (E + 2 * A)
    assert Fraction(Z, C * (1 << B)) == tr_exact

    # Check Eq. (8) coefficient enclosure and bipartite union bound
    P_A = [0] * A + pow_1pt[E + 2 * A + B]
    q_fac = [1]
    for _ in range(A):
        q_fac = poly_mul(q_fac, [1, 3, 1])
    P_B = [0] * (A + B) + poly_mul(pow_1pt[E], q_fac)
    P_AB = [0] * (A + B) + pow_1pt[E + 2 * A]
    R_exact = Z - sum(P_A) - sum(P_B) + sum(P_AB)
    L = E - A - B
    assert L >= 0
    u_frac = Fraction(math.comb(L, L // 2), 1 << L)
    min_B_deg = min(a_list[i] + a_list[(i + 1) % m] for i in range(m))
    bip_loss = Fraction(B * Z, 1 << min_B_deg)
    for j in range(n + 1):
        pa = P_A[j] if j < len(P_A) else 0
        pb = P_B[j] if j < len(P_B) else 0
        pab = P_AB[j] if j < len(P_AB) else 0
        c_j = pa + pb - pab
        assert c_j <= D_split[j] <= c_j + u_frac * R_exact + C
        assert 0 <= D_split[j] - D_bip[j] <= bip_loss
    return True


# ---------------------------------------------------------------------------
# Part 2: Exact verifier for Theorem 2.1 (bipartite hub graph H_phi)
# ---------------------------------------------------------------------------

def check_hub_counterexample(
    a: int,
    b: int,
    d: int,
    primes: list[int],
    check_paper_thresholds: bool = False,
) -> dict:
    m = a * d
    n_H = a + 5 * b + m + 1
    N_A = a + m + 4 * b
    N_B = m + 4 * b
    N_min = m + 2 * b
    assert N_A % 2 == 0 and N_B % 2 == 0 and a % 4 == 0

    mu_A = b + 1 + N_A // 2
    mu_B = a + 3 * b + 1 + m // 2
    s = (mu_B - mu_A) // 2
    k0 = mu_A + s
    assert k0 == mu_B - s
    mono_ok = (4 * s * s) > (N_B + 2)

    rho_num = 5 ** b
    rho_den = 1 << (a + 2 * b)
    rho_lt_1 = rho_num < rho_den

    # Exact integer enclosure of E[C_phi(1)] / W on grid S = 2^4096
    BITS = 4096
    assert BITS > a
    S = 1 << BITS
    two_neg_a = 1 << (BITS - a)
    den_d = (2 * b) ** d

    comb_by = 1
    R_up = 0
    R_lo = 0
    for y in range(1, b + 1):
        comb_by = comb_by * (b - y + 1) // y
        num_d = (2 * b - y) ** d
        num_d_scaled = num_d << BITS
        q_up = ceil_div(num_d_scaled, den_d)
        r_up = (S + q_up + 1) >> 1
        p_up = pow_up(r_up, a, BITS)
        diff_up = p_up - two_neg_a
        assert diff_up >= 0
        R_up += ceil_rshift(comb_by * diff_up, 2 * y)

        # Lower-bound enclosure (summing first 25 nonnegative terms already gives >15 digits)
        if y <= 25:
            q_lo = num_d_scaled // den_d
            r_lo = (S + q_lo) >> 1
            p_lo = pow_lo(r_lo, a, BITS)
            diff_lo = p_lo - two_neg_a
            if diff_lo > 0:
                R_lo += (comb_by * diff_lo) >> (2 * y)
    assert comb_by == 1
    assert R_lo <= R_up

    # Upper bound on D_{G_phi}(1) / W = 1 + rho + C_phi(1)/W
    K_omit = 1 + ceil_div(rho_num, rho_den) + ceil_div(R_up, S)

    # Exact binomial coefficients
    cA0 = fast_comb(N_A, N_A // 2, primes)
    cA_s = fast_comb(N_A, N_A // 2 + s, primes)
    cB0 = fast_comb(N_B, N_B // 2, primes)
    cB_s = fast_comb(N_B, N_B // 2 + s, primes)

    # Independent ratio cross-checks on the computed giant binomials
    def verify_shift_ratio(N: int, shift: int, c0: int, cs: int) -> None:
        half = N // 2
        num_f = 1
        den_f = 1
        for i in range(shift):
            num_f *= half - i
            den_f *= half + 1 + i
        assert cs * den_f == c0 * num_f

    verify_shift_ratio(N_A, s, cA0, cA_s)
    verify_shift_ratio(N_B, s, cB0, cB_s)

    # Put all normalized terms over exact common denominator 2^(N_A + 2b)
    D_COMMON = N_A + 2 * b
    assert D_COMMON >= BITS
    pA0_num = cA0 << (2 * b)
    pAs_num = cA_s << (2 * b)
    rho_pB0_num = rho_num * cB0
    rho_pBs_num = rho_num * cB_s
    mixed_num = R_up << (D_COMMON - BITS)
    omit_num = K_omit << N_A

    mid_upper_exact = pAs_num + rho_pBs_num + mixed_num + omit_num
    valley_left = pA0_num > mid_upper_exact
    valley_right = rho_pB0_num > mid_upper_exact
    holds = mono_ok and valley_left and valley_right

    # Exact 9-digit floor/ceiling summaries
    pA0_9_lo = (10 ** 9 * cA0) >> N_A
    rho_pB0_9_lo = (10 ** 9 * rho_pB0_num) >> D_COMMON
    mid_exact_9_hi = ceil_rshift(10 ** 9 * mid_upper_exact, D_COMMON)
    R_12_lo = (10 ** 12 * R_lo) >> BITS
    R_12_hi = ceil_rshift(10 ** 12 * R_up, BITS)

    paper_checks = {}
    paper_thresholds_ok = True
    if check_paper_thresholds:
        # Paper's exact middle bound using 1/500000 and 3*2^{-12424}
        mid_paper_lhs = (
            10 ** 9 * (pAs_num + rho_pBs_num + (3 << N_A)) + (2000 << D_COMMON)
        )
        mid_paper_9_hi = ceil_rshift(mid_paper_lhs, D_COMMON)
        paper_checks = {
            "n_H_eq_545061": n_H == 545061,
            "indices_match": (mu_A, k0, mu_B) == (275637, 276137, 276637),
            "N_bounds_match": (N_min, N_B, N_A) == (524424, 536848, 538848),
            "rho_lt_1": rho_lt_1,
            "K_omit_eq_3": K_omit == 3,
            "R_lt_1945977e-12": (10 ** 12 * R_up) < (1945977 * S),
            "R_lt_1_over_500000": (500000 * R_up) < S,
            "pA0_gt_1086942e-9": (10 ** 9 * cA0) > (1086942 << N_A),
            "rho_pB0_gt_959452e-9": (10 ** 9 * rho_pB0_num) > (959452 << D_COMMON),
            "mid_lt_809798e-9": mid_paper_lhs < (809798 << D_COMMON),
            "mid_paper_9_hi": mid_paper_9_hi,
        }
        paper_thresholds_ok = all(
            v for k, v in paper_checks.items() if isinstance(v, bool)
        )

    return {
        "params": (a, b, d),
        "n_H": n_H,
        "indices": (mu_A, k0, mu_B),
        "mono_ok": mono_ok,
        "rho_lt_1": rho_lt_1,
        "R_12_enclosure": (R_12_lo, R_12_hi),
        "pA0_9_lo": pA0_9_lo,
        "rho_pB0_9_lo": rho_pB0_9_lo,
        "mid_exact_9_hi": mid_exact_9_hi,
        "valley_left": valley_left,
        "valley_right": valley_right,
        "holds": holds,
        "paper_thresholds_ok": paper_thresholds_ok,
        "paper_checks": paper_checks,
    }


# ---------------------------------------------------------------------------
# Part 3: Exact verifier for Section 3 (70,949-vertex explicit graphs)
# ---------------------------------------------------------------------------

def compute_f_direct(E: int, A: int, t: int, primes: list[int]) -> int:
    """[x^t] (1+x)^E (1+3x+x^2)^A via direct expansion ((1+x)^2 + x)^A."""
    r_max = min(A, t, E + 2 * A - t)
    if r_max < 0:
        return 0
    total = 0
    comb_A_r = 1
    N_r = E + 2 * A
    k_r = t
    binom_r = fast_comb(N_r, k_r, primes)
    for r in range(r_max + 1):
        total += comb_A_r * binom_r
        if r < r_max:
            comb_A_r = comb_A_r * (A - r) // (r + 1)
            num = binom_r * k_r * (N_r - k_r)
            den = N_r * (N_r - 1)
            binom_r, rem = divmod(num, den)
            if rem != 0:
                raise AssertionError(f"Non-exact binomial step at r={r}")
            N_r -= 2
            k_r -= 1
    return total


def compute_f_recurrence(E: int, A: int, targets: set[int]) -> dict[int, int]:
    """[x^t] (1+x)^E (1+3x+x^2)^A via the paper's 3-term ODE recurrence."""
    t_max = max(targets)
    f3 = 0
    f2 = 0
    f1 = 1
    out = {}
    if 0 in targets:
        out[0] = 1
    c1_base = E + 3 * A
    c2_base = 3 * E + 5 * A
    c3_base = E + 2 * A
    for t in range(1, t_max + 1):
        rhs = (
            (c1_base - 4 * (t - 1)) * f1
            + (c2_base - 4 * (t - 2)) * f2
            + (c3_base - (t - 3)) * f3
        )
        ft, rem = divmod(rhs, t)
        if rem != 0:
            raise AssertionError(f"Non-exact division in recurrence at t={t}: rem={rem}")
        if t in targets:
            out[t] = ft
        f3, f2, f1 = f2, f1, ft
    return out


def check_section3(
    m: int,
    A: int,
    b: int,
    j_left: int,
    j_mid: int,
    j_right: int,
    primes: list[int],
    check_paper_thresholds: bool = False,
) -> dict:
    B = m * b
    E = 2 * b * A
    n = 3 * A + B + E
    edges_bip = 2 * E + 2 * A
    a_list = [((i + 1) * A) // m - (i * A) // m for i in range(m)]
    assert sum(a_list) == A

    min_B_deg = min(a_list[i] + a_list[(i + 1) % m] for i in range(m))
    max_B_deg = max(a_list[i] + a_list[(i + 1) % m] for i in range(m))
    count_52 = a_list.count(52)
    count_53 = a_list.count(53)

    # Transfer-matrix upper and lower enclosures with Q = 2^96
    Q_BITS = 96
    Q = 1 << Q_BITS
    dim = b + 1
    comb_b = [math.comb(b, l) for l in range(dim)]
    T_up: dict[int, list[list[int]]] = {}
    T_lo: dict[int, list[list[int]]] = {}
    for a_val in set(a_list):
        mu = [[0] * dim for _ in range(dim)]
        ml = [[0] * dim for _ in range(dim)]
        for k in range(dim):
            for l in range(dim):
                s_kl = 2 + k + l
                num = comb_b[l] * (((1 << s_kl) + 1) ** a_val)
                shift = b + a_val * s_kl
                mu[k][l] = ceil_rshift(num, shift - Q_BITS)
                ml[k][l] = (
                    num >> (shift - Q_BITS)
                    if shift >= Q_BITS
                    else (num << (Q_BITS - shift))
                )
        T_up[a_val] = mu
        T_lo[a_val] = ml

    M_up = [[Q if r == c else 0 for c in range(dim)] for r in range(dim)]
    M_lo = [[Q if r == c else 0 for c in range(dim)] for r in range(dim)]
    for a_val in a_list:
        tu = T_up[a_val]
        tl = T_lo[a_val]
        nxt_up = [[0] * dim for _ in range(dim)]
        nxt_lo = [[0] * dim for _ in range(dim)]
        for r in range(dim):
            row_u = M_up[r]
            row_l = M_lo[r]
            for c in range(dim):
                su = 0
                sl = 0
                for t_idx in range(dim):
                    su += row_u[t_idx] * tu[t_idx][c]
                    sl += row_l[t_idx] * tl[t_idx][c]
                nxt_up[r][c] = ceil_rshift(su, Q_BITS)
                nxt_lo[r][c] = sl >> Q_BITS
        M_up = nxt_up
        M_lo = nxt_lo

    tr_up = sum(M_up[k][k] for k in range(dim))
    tr_lo = sum(M_lo[k][k] for k in range(dim))
    assert tr_lo <= tr_up

    exp_CB = E + 2 * A + B
    assert exp_CB >= Q_BITS
    Z_plus = tr_up << (exp_CB - Q_BITS)
    Z_minus = tr_lo << (exp_CB - Q_BITS)

    C = 1 << (E + 2 * A)
    P_A_1 = 1 << exp_CB
    P_B_1 = (1 << E) * (5 ** A)
    P_AB_1 = C
    R = Z_plus - P_A_1 - P_B_1 + P_AB_1
    assert R >= 0

    # Compute f_t by TWO independent methods and cross-check exact equality
    indices = (j_left, j_mid, j_right)
    targets = {j - A - B for j in indices}
    f_rec = compute_f_recurrence(E, A, targets)
    f_dir = {t: compute_f_direct(E, A, t, primes) for t in targets}
    assert f_rec == f_dir

    c_vals = {}
    for j in indices:
        pa_j = fast_comb(E + 2 * A + B, j - A, primes)
        pb_j = f_dir[j - A - B]
        pab_j = fast_comb(E + 2 * A, j - A - B, primes)
        c_vals[j] = pa_j + pb_j - pab_j

    L = E - A - B
    assert L > 104
    u_num = fast_comb(L, L // 2, primes)

    # Split-graph enclosures scaled by 2^L
    lo_split_scaled = {j: c_vals[j] << L for j in indices}
    hi_split_scaled = {j: ((c_vals[j] + C) << L) + u_num * R for j in indices}

    # Bipartite-graph lower bound using B * 2^(-deg_exp) * Z_+
    deg_exp = min(104, min_B_deg)
    bip_loss_scaled = (B * Z_plus) << (L - deg_exp)
    lo_bip_scaled = {j: lo_split_scaled[j] - bip_loss_scaled for j in indices}

    split_valley = (
        lo_split_scaled[j_left] > hi_split_scaled[j_mid]
        and lo_split_scaled[j_right] > hi_split_scaled[j_mid]
    )
    bip_valley = (
        lo_bip_scaled[j_left] > hi_split_scaled[j_mid]
        and lo_bip_scaled[j_right] > hi_split_scaled[j_mid]
    )
    holds = split_valley and bip_valley

    lo_left_9 = (10 ** 9 * c_vals[j_left]) // Z_plus
    hi_mid_9 = ceil_div(10 ** 9 * hi_split_scaled[j_mid], Z_plus << L)
    lo_right_9 = (10 ** 9 * c_vals[j_right]) // Z_plus

    paper_checks = {}
    paper_thresholds_ok = True
    if check_paper_thresholds:
        paper_checks = {
            "n_eq_70949": n == 70949,
            "edges_bip_eq_133070": edges_bip == 133070,
            "L_eq_62121": L == 62121,
            "max_B_deg_eq_106": max_B_deg == 106,
            "min_B_deg_ge_104": min_B_deg >= 104,
            "table_left_ge_1606136": lo_left_9 >= 1606136,
            "table_mid_le_1580012": hi_mid_9 <= 1580012,
            "table_right_ge_1612364": lo_right_9 >= 1612364,
            "bip_loss_lt_26124e-9": (612 * 10 ** 9) < (26124 << 104),
        }
        paper_thresholds_ok = all(paper_checks.values())

    return {
        "params": (m, A, b),
        "n": n,
        "edges_bip": edges_bip,
        "indices": indices,
        "a_counts": (count_52, count_53),
        "a_counts_match_prose_5_31": (count_52 == 5 and count_53 == 31),
        "min_B_deg": min_B_deg,
        "max_B_deg": max_B_deg,
        "tr_ratio_diff": tr_up - tr_lo,
        "bounds_9": (lo_left_9, hi_mid_9, lo_right_9),
        "split_valley": split_valley,
        "bip_valley": bip_valley,
        "holds": holds,
        "paper_thresholds_ok": paper_thresholds_ok,
        "paper_checks": paper_checks,
    }


# ---------------------------------------------------------------------------
# Part 4: Section 5.5 exact rational inequality
# ---------------------------------------------------------------------------

def check_section5_rational() -> dict:
    a = Fraction(467, 2000)
    r_a = (1 + a) / (2 + a)
    phi_a = (2 * a * a + 3 * a + 2) / ((2 + a) * (1 + a) * (2 * a * a + 7 * a + 8))
    # Piecewise linear on [0, 1/2] with kink at g = 1/4: slopes -2*phi_a < 0 and 2/3 - 2*phi_a > 0
    slope_left = -2 * phi_a
    slope_right = Fraction(2, 3) - 2 * phi_a
    val_at_quarter = Fraction(1, 2) - (r_a - phi_a + 2 * phi_a * Fraction(1, 4))
    expected = Fraction(5707437, 96149297126)
    holds = (
        slope_left < 0
        and slope_right > 0
        and val_at_quarter == expected
        and val_at_quarter > 0
    )
    return {
        "holds": holds,
        "val": f"{val_at_quarter.numerator}/{val_at_quarter.denominator}",
        "expected": f"{expected.numerator}/{expected.denominator}",
    }


# ---------------------------------------------------------------------------
# Main execution
# ---------------------------------------------------------------------------

def main() -> None:
    t0 = time.perf_counter()

    # 0. Precompute primes and cross-check fast_comb against math.comb
    primes = sieve_primes(550000)
    for n_chk, k_chk in ((100, 37), (200, 100), (1000, 500)):
        assert fast_comb(n_chk, k_chk, primes) == math.comb(n_chk, k_chk)

    # 1. Brute-force verification of graph-theoretic identities on small instances
    small_hub_ok = verify_small_hub()
    small_sec3_a_ok = verify_small_sec3(m=2, A=2, b=1)
    small_sec3_b_ok = verify_small_sec3(m=2, A=3, b=1)
    small_ok = small_hub_ok and small_sec3_a_ok and small_sec3_b_ok
    print(
        f"[Small brute-force checks] hub={small_hub_ok}, "
        f"sec3(2,2,1)={small_sec3_a_ok}, sec3(2,3,1)={small_sec3_b_ok}"
    )

    # 2. Theorem 2.1 exact verification (545,061-vertex bipartite hub graph H_phi)
    hub_res = check_hub_counterexample(
        a=2000, b=6212, d=256, primes=primes, check_paper_thresholds=True
    )
    print(
        f"[Theorem 2.1] holds={hub_res['holds']} paper_thresholds_ok={hub_res['paper_thresholds_ok']} "
        f"n_H={hub_res['n_H']} indices={hub_res['indices']} "
        f"10^9*bounds=(>={hub_res['pA0_9_lo']}, <={hub_res['paper_checks']['mid_paper_9_hi']}, "
        f">={hub_res['rho_pB0_9_lo']}) "
        f"10^12*E[C]/W in [{hub_res['R_12_enclosure'][0]}, {hub_res['R_12_enclosure'][1]}]"
    )

    # 3. Negative control for Theorem 2.1: shift b from 6212 to 6200 (unbalances F_A vs F_B)
    hub_ctrl = check_hub_counterexample(
        a=2000, b=6200, d=256, primes=primes, check_paper_thresholds=False
    )
    print(
        f"[Negative control Theorem 2.1 (b=6200)] holds={hub_ctrl['holds']} "
        f"valley_left={hub_ctrl['valley_left']} valley_right={hub_ctrl['valley_right']} "
        f"10^9*bounds=(>={hub_ctrl['pA0_9_lo']}, <={hub_ctrl['mid_exact_9_hi']}, "
        f">={hub_ctrl['rho_pB0_9_lo']})"
    )

    # 4. Section 3 exact verification (70,949-vertex explicit split and bipartite graphs)
    sec3_res = check_section3(
        m=36,
        A=1901,
        b=17,
        j_left=36456,
        j_mid=36577,
        j_right=36700,
        primes=primes,
        check_paper_thresholds=True,
    )
    print(
        f"[Section 3] holds={sec3_res['holds']} paper_thresholds_ok={sec3_res['paper_thresholds_ok']} "
        f"n={sec3_res['n']} bounds_9={sec3_res['bounds_9']} "
        f"a_i_counts(52,53)={sec3_res['a_counts']} (paper prose states 5,31: typo; 7*52+29*53=1901, 5*52+31*53=1903) "
        f"min_B_deg={sec3_res['min_B_deg']} max_B_deg={sec3_res['max_B_deg']}"
    )

    # 5. Negative control for Section 3: shift A from 1901 to 1880 (collapses P_B relative to P_A)
    sec3_ctrl = check_section3(
        m=36,
        A=1880,
        b=17,
        j_left=36057,
        j_mid=36179,
        j_right=36301,
        primes=primes,
        check_paper_thresholds=False,
    )
    print(
        f"[Negative control Section 3 (A=1880)] holds={sec3_ctrl['holds']} "
        f"split_valley={sec3_ctrl['split_valley']} bip_valley={sec3_ctrl['bip_valley']} "
        f"bounds_9={sec3_ctrl['bounds_9']}"
    )

    # 6. Section 5.5 exact rational inequality
    sec5_res = check_section5_rational()
    print(
        f"[Section 5.5 rational gap] holds={sec5_res['holds']} "
        f"val={sec5_res['val']} expected={sec5_res['expected']}"
    )

    elapsed = time.perf_counter() - t0
    print(f"[Elapsed] {elapsed:.2f}s")

    all_main_ok = (
        small_ok
        and hub_res["holds"]
        and hub_res["paper_thresholds_ok"]
        and sec3_res["holds"]
        and sec3_res["paper_thresholds_ok"]
        and sec5_res["holds"]
    )
    controls_rejected = (not hub_ctrl["holds"]) and (not sec3_ctrl["holds"])

    result = "HOLDS" if all_main_ok else "FAILS"
    control_status = "REJECTED" if controls_rejected else "ACCEPTED"

    summary = {
        "result": result,
        "checked": (
            "Theorem 2.1 exact integer certificate for 545,061-vertex bipartite hub graph H_phi "
            "(all binomials, 4096-bit upward/downward enclosure of E[C_phi(1)]/W, exact valley "
            "d_275637 > d_276137 < d_276637); Section 3 exact integer certificate for 70,949-vertex "
            "G_split and G_bip (96-bit transfer-matrix enclosure, dual-method exact f_t, residual and "
            "bipartite bounds, exact valley d_36456 > d_36577 < d_36700); Section 5.5 rational gap "
            "5707437/96149297126; brute-force verification of Eqs. (1)-(3), (5)-(6), (8) on small graphs"
        ),
        "not_checked": (
            "Asymptotic tree theorem (Theorem 5.1, non-finite threshold N_0 and unprinted Fisher-contraction "
            "certificates); uncertified floating-point 76,195-vertex note (Sec. 2.2); unrerun 317,440-vertex "
            "predecessor (Sec. 4); explicit adjacency list of H_phi (defined existentially via deterministic "
            "conditional expectations)"
        ),
        "control": control_status,
        "numbers": (
            f"Thm2.1: n_H={hub_res['n_H']}, 10^9*(pA0,mid_hi,rho_pB0)="
            f"({hub_res['pA0_9_lo']},{hub_res['paper_checks']['mid_paper_9_hi']},{hub_res['rho_pB0_9_lo']}), "
            f"10^12*E[C]/W in [{hub_res['R_12_enclosure'][0]},{hub_res['R_12_enclosure'][1]}]; "
            f"Sec3: n={sec3_res['n']}, 10^9*(lo_36456,hi_36577,lo_36700)={sec3_res['bounds_9']}, "
            f"prose_mismatch_a_i_counts(52,53)={sec3_res['a_counts']}_vs_paper_(5,31); "
            f"Sec5.5_gap={sec5_res['val']}; "
            f"Controls: hub_b6200_holds={hub_ctrl['holds']}, sec3_A1880_holds={sec3_ctrl['holds']}"
        ),
    }
    print(json.dumps(summary, ensure_ascii=True))


if __name__ == "__main__":
    main()
