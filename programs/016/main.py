from decimal import Decimal, getcontext
from fractions import Fraction
import json
import math
import sympy as sp

getcontext().prec = 50

# Explicit 10x10 matrix A copied verbatim from Section 1 of the paper
MATRIX_A = [
    [5, 6, 4, 3, 8, 9, 1, 2, 7, 10],
    [8, 4, 9, 1, 7, 3, 6, 5, 10, 2],
    [9, 2, 5, 10, 3, 8, 7, 1, 6, 4],
    [10, 9, 3, 6, 2, 1, 4, 7, 5, 8],
    [1, 10, 2, 7, 6, 5, 8, 4, 9, 3],
    [3, 5, 8, 2, 1, 7, 10, 6, 4, 9],
    [6, 8, 7, 5, 4, 10, 2, 9, 3, 1],
    [2, 1, 6, 9, 5, 4, 3, 10, 8, 7],
    [7, 3, 1, 4, 10, 6, 9, 8, 2, 5],
    [4, 7, 10, 8, 9, 2, 5, 3, 1, 6],
]

CLAIMED_PIVOTS = [
    5,
    -28,
    176,
    -1534,
    24232,
    395096,
    -2361468,
    -10878120,
    209226564,
    36990043200,
]

CLAIMED_DET = 36990043200
OEIS_BASELINE = 36860608125
CLAIMED_DIFF = 129435075
CLAIMED_PCT_STR = "0.351147"
CLAIMED_UPPER = 37160294985

CLAIMED_F_23_20 = Fraction(8490339475187887223, 8589934592000000000)
CLAIMED_D2_OVER_B = Fraction(356119358068694495232, 359794264373779296875)
CLAIMED_C = Fraction(9099, 20000)
CLAIMED_DET2_UPPER = Fraction(2057713994022071361541748046875000, 1490138735553)


def is_latin_square(M, n=10):
    if len(M) != n or any(len(row) != n for row in M):
        return False, "wrong dimensions"
    expected = set(range(1, n + 1))
    for i, row in enumerate(M):
        if set(row) != expected:
            return False, f"row {i} is not a permutation of 1..{n}"
    for j in range(n):
        col = [M[i][j] for i in range(n)]
        if set(col) != expected:
            return False, f"column {j} is not a permutation of 1..{n}"
    return True, "ok"


def bareiss_elimination(M):
    """Fraction-free Bareiss elimination without pivoting, per Section 1."""
    n = len(M)
    b = [row[:] for row in M]
    pivots = []
    p = 1
    for k in range(n):
        piv = b[k][k]
        if piv == 0:
            return None, f"zero pivot at k={k}"
        pivots.append(piv)
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = b[k][k] * b[i][j] - b[i][k] * b[k][j]
                if num % p != 0:
                    return None, f"inexact division at k={k}, i={i}, j={j}"
                b[i][j] = num // p
        p = piv
    return pivots, None


def det_subset_dp(M):
    """Independent exact determinant via Laplace expansion with bitmask DP."""
    n = len(M)
    full = (1 << n) - 1
    dp = [0] * (1 << n)
    dp[full] = 1
    for mask in range(full - 1, -1, -1):
        r = mask.bit_count()
        total = 0
        pos = 0
        for c in range(n):
            if not (mask & (1 << c)):
                term = M[r][c] * dp[mask | (1 << c)]
                if pos & 1:
                    total -= term
                else:
                    total += term
                pos += 1
        dp[mask] = total
    return dp[0]


def verify_symbolic_gram_proof():
    """Verify every symbolic identity used in Section 2's Gram-matrix proof."""
    errors = []

    # 1. Derivative of f(x) = x * ((9 - x) / 8)^8: strictly decreasing on [1, 9]
    x = sp.Symbol("x", real=True)
    f_expr = x * ((9 - x) / sp.Integer(8)) ** 8
    f_prime_expected = sp.Integer(9) * (1 - x) * (9 - x) ** 7 / sp.Integer(8) ** 8
    if sp.simplify(sp.diff(f_expr, x) - f_prime_expected) != 0:
        errors.append("symbolic derivative of f(x) failed")

    # 2. Variance identity: sum (lambda_i - 92)^2 = sum (lambda_i - mu)^2 + 1
    #    under sum_{i=1}^9 lambda_i = 825, mu = 275/3
    lams = sp.symbols("l1:10")
    l_sub = list(lams[:8]) + [sp.Integer(825) - sum(lams[:8])]
    mu_sym = sp.Rational(275, 3)
    lhs = sum((li - 92) ** 2 for li in l_sub)
    rhs = sum((li - mu_sym) ** 2 for li in l_sub) + 1
    if sp.expand(lhs - rhs) != 0:
        errors.append("symbolic eigenvalue variance identity failed")

    # 3. Integral identity: x - 1 - log(x) = (x - 1)^2 * int_0^1 t / (1 + (x-1)*t) dt
    a, t = sp.symbols("a t", real=True)
    antideriv = (a * t - sp.log(1 + a * t)) / a**2
    if sp.simplify(sp.diff(antideriv, t) - t / (1 + a * t)) != 0:
        errors.append("integral antiderivative check failed")
    if sp.simplify(antideriv.subs(t, 0)) != 0:
        errors.append("integral lower endpoint check failed")
    if sp.simplify(antideriv.subs(t, 1) - (a - sp.log(1 + a)) / a**2) != 0:
        errors.append("integral upper endpoint check failed")
    # Monotonicity of integrand in x: d/dx [t / (1 + (x-1)t)] = -t^2 / (1 + (x-1)t)^2 <= 0
    if sp.simplify(sp.diff(t / (1 + (x - 1) * t), x) + t**2 / (1 + (x - 1) * t) ** 2) != 0:
        errors.append("integrand monotonicity derivative check failed")

    # 4. Remainder identity 1/(1+y) = 1 - y + y^2 - y^3 + y^4/(1+y) and polynomial integral
    y, u = sp.symbols("y u", real=True)
    if sp.simplify(1 / (1 + y) - (1 - y + y**2 - y**3) - y**4 / (1 + y)) != 0:
        errors.append("geometric series remainder identity failed")
    c_integral = sp.integrate(t * (1 - u * t + u**2 * t**2 - u**3 * t**3), (t, 0, 1))
    c_formula = sp.Rational(1, 2) - u / 3 + u**2 / 4 - u**3 / 5
    if sp.simplify(c_integral - c_formula) != 0:
        errors.append("polynomial integral for c failed")

    return errors


def verify_claim(
    matrix,
    claimed_pivots,
    claimed_det,
    claimed_upper,
    oeis_baseline,
    claimed_diff,
    claimed_pct_str,
    claimed_f_23_20,
    claimed_d2_over_b,
    claimed_c,
    claimed_det2_upper,
):
    """Unified checker run on both the paper's data and negative controls."""
    failures = []
    details = {}

    # --- Part 1: Latin square & exact determinant checks ---
    ls_ok, ls_msg = is_latin_square(matrix, n=10)
    if not ls_ok:
        failures.append(f"Latin square check failed: {ls_msg}")

    pivots, b_err = bareiss_elimination(matrix)
    if b_err is not None:
        failures.append(f"Bareiss elimination failed: {b_err}")
    else:
        details["bareiss_det"] = pivots[-1]
        if pivots != claimed_pivots:
            failures.append(f"Bareiss pivots mismatch: got {pivots}")
        if pivots[-1] != claimed_det:
            failures.append(f"Bareiss final determinant {pivots[-1]} != {claimed_det}")

    det_dp = det_subset_dp(matrix)
    det_sympy = int(sp.Matrix(matrix).det())
    details["det_dp"] = det_dp
    details["det_sympy"] = det_sympy
    if det_dp != det_sympy:
        failures.append(f"Independent determinant mismatch: dp={det_dp}, sympy={det_sympy}")
    if det_dp != claimed_det:
        failures.append(f"Independent determinant {det_dp} != claimed {claimed_det}")

    # Divisibility by 55 (row-sum factorization check on the concrete matrix)
    if det_dp % 55 != 0:
        failures.append(f"Determinant {det_dp} is not divisible by 55")
    if ls_ok:
        reduced = [row[:-1] + [sum(row) // 55] for row in matrix]
        if 55 * det_subset_dp(reduced) != det_dp:
            failures.append("Row-sum factor-of-55 determinant identity failed on A")

    # Relative increase against paper's quoted OEIS baseline
    diff = claimed_det - oeis_baseline
    pct = (Decimal(diff) * Decimal(100)) / Decimal(oeis_baseline)
    pct_str = f"{pct:.6f}"
    details["diff"] = diff
    details["pct_6dp"] = pct_str
    if diff != claimed_diff:
        failures.append(f"Difference {diff} != claimed {claimed_diff}")
    if pct_str != claimed_pct_str:
        failures.append(f"Percentage increase {pct_str}% != claimed {claimed_pct_str}%")

    # --- Part 2: Gram-matrix upper-bound proof verification ---
    sym_errors = verify_symbolic_gram_proof()
    failures.extend(sym_errors)

    n = 10
    row_sum = sum(range(1, n + 1))          # 55
    row_sq_norm = sum(k * k for k in range(1, n + 1))  # 385
    tr_G = n * row_sq_norm                  # 3850
    top_eig = row_sum * row_sum             # 3025
    rem_sum = tr_G - top_eig                # 825
    mu = Fraction(rem_sum, n - 1)           # 275/3
    B = Fraction(top_eig, 1) * (mu ** (n - 1))

    if (row_sum, row_sq_norm, tr_G, top_eig, rem_sum, mu) != (
        55, 385, 3850, 3025, 825, Fraction(275, 3)
    ):
        failures.append("Basic Gram invariants mismatch")

    # Concrete Gram-matrix sanity check on A
    if ls_ok:
        G = [
            [sum(matrix[i][k] * matrix[j][k] for k in range(n)) for j in range(n)]
            for i in range(n)
        ]
        if any(G[i][i] != 385 for i in range(n)):
            failures.append("G diagonal != 385 on A")
        if any(sum(G[i]) != 3025 for i in range(n)):
            failures.append("G*1 != 3025*1 on A")
        E = [
            [G[i][j] - 293 - (92 if i == j else 0) for j in range(n)]
            for i in range(n)
        ]
        if any(E[i][i] != 0 for i in range(n)):
            failures.append("E diagonal != 0 on A")
        if any(sum(E[i]) != 3 for i in range(n)):
            failures.append("E row sum != 3 on A")
        tr_E2_A = sum(E[i][j] ** 2 for i in range(n) for j in range(n))
        details["tr_E2_on_A"] = tr_E2_A
        if tr_E2_A < 30:
            failures.append(f"tr(E^2) on A is {tr_E2_A} < 30")

    # Exact rational checks for the upper bound using D = abs(claimed_det)
    D = abs(claimed_det)
    x_thresh = Fraction(23, 20)
    f_val = x_thresh * ((9 - x_thresh) / 8) ** 8
    d2_over_b = Fraction(D * D, 1) / B

    if f_val != claimed_f_23_20:
        failures.append(f"f(23/20)={f_val} != claimed {claimed_f_23_20}")
    if d2_over_b != claimed_d2_over_b:
        failures.append(f"D^2/B={d2_over_b} != claimed {claimed_d2_over_b}")
    if not (f_val < d2_over_b):
        failures.append("Inequality f(23/20) < D^2/B does not hold")

    u = x_thresh - 1  # 3/20
    c = Fraction(1, 2) - u / 3 + (u**2) / 4 - (u**3) / 5
    if c != claimed_c:
        failures.append(f"c={c} != claimed {claimed_c}")

    t_exp = Fraction(20, 1) * c / (mu**2)
    if not (t_exp > 0):
        failures.append("Exponent 20c/mu^2 is not positive")
    # Independent high-precision check of exp(-t) <= 1/(1+t)
    t_sp = sp.Rational(t_exp.numerator, t_exp.denominator)
    if not (sp.N(sp.exp(-t_sp), 50) < sp.N(1 / (1 + t_sp), 50)):
        failures.append("Numerical sanity check exp(-t) < 1/(1+t) failed")

    det2_upper = B / (1 + t_exp)
    if det2_upper != claimed_det2_upper:
        failures.append(f"det^2 upper bound {det2_upper} != claimed {claimed_det2_upper}")

    # Exact integer square root of floor(det2_upper) and round down to multiple of 55
    num, den = det2_upper.numerator, det2_upper.denominator
    r = math.isqrt(num // den)
    if not (r * r * den <= num < (r + 1) * (r + 1) * den):
        failures.append("Exact integer square root bracket verification failed")

    computed_upper = (r // 55) * 55
    if not (
        computed_upper * computed_upper * den <= num
        and (computed_upper + 55) * (computed_upper + 55) * den > num
    ):
        failures.append("Multiple-of-55 rounding verification failed")

    details["isqrt_upper"] = r
    details["computed_upper"] = computed_upper
    if computed_upper != claimed_upper:
        failures.append(f"Upper bound {computed_upper} != claimed {claimed_upper}")
    if D > computed_upper:
        failures.append(f"Lower bound {D} exceeds upper bound {computed_upper}")

    return len(failures) == 0, failures, details


def main():
    # 1. Verify the paper's exact claim
    main_ok, main_failures, details = verify_claim(
        matrix=MATRIX_A,
        claimed_pivots=CLAIMED_PIVOTS,
        claimed_det=CLAIMED_DET,
        claimed_upper=CLAIMED_UPPER,
        oeis_baseline=OEIS_BASELINE,
        claimed_diff=CLAIMED_DIFF,
        claimed_pct_str=CLAIMED_PCT_STR,
        claimed_f_23_20=CLAIMED_F_23_20,
        claimed_d2_over_b=CLAIMED_D2_OVER_B,
        claimed_c=CLAIMED_C,
        claimed_det2_upper=CLAIMED_DET2_UPPER,
    )

    print("MAIN CHECK:", "PASS" if main_ok else "FAIL")
    if main_failures:
        for msg in main_failures:
            print("  FAILURE:", msg)
    print("  DETAILS:", details)

    # 2. Negative controls using the exact same checking procedure
    controls = []

    # Control A: corrupt one entry of A (breaks Latin square, pivots, determinant)
    corrupted_entry = [row[:] for row in MATRIX_A]
    corrupted_entry[0][0] = 6
    ok_a, fail_a, _ = verify_claim(
        matrix=corrupted_entry,
        claimed_pivots=CLAIMED_PIVOTS,
        claimed_det=CLAIMED_DET,
        claimed_upper=CLAIMED_UPPER,
        oeis_baseline=OEIS_BASELINE,
        claimed_diff=CLAIMED_DIFF,
        claimed_pct_str=CLAIMED_PCT_STR,
        claimed_f_23_20=CLAIMED_F_23_20,
        claimed_d2_over_b=CLAIMED_D2_OVER_B,
        claimed_c=CLAIMED_C,
        claimed_det2_upper=CLAIMED_DET2_UPPER,
    )
    controls.append(("corrupted_entry_A00_5_to_6", ok_a, fail_a))

    # Control B: swap two rows (valid Latin square, flips det sign & breaks pivots)
    swapped_rows = [row[:] for row in MATRIX_A]
    swapped_rows[0], swapped_rows[1] = swapped_rows[1], swapped_rows[0]
    ok_b, fail_b, _ = verify_claim(
        matrix=swapped_rows,
        claimed_pivots=CLAIMED_PIVOTS,
        claimed_det=CLAIMED_DET,
        claimed_upper=CLAIMED_UPPER,
        oeis_baseline=OEIS_BASELINE,
        claimed_diff=CLAIMED_DIFF,
        claimed_pct_str=CLAIMED_PCT_STR,
        claimed_f_23_20=CLAIMED_F_23_20,
        claimed_d2_over_b=CLAIMED_D2_OVER_B,
        claimed_c=CLAIMED_C,
        claimed_det2_upper=CLAIMED_DET2_UPPER,
    )
    controls.append(("swapped_rows_0_1", ok_b, fail_b))

    # Control C: shifted upper bound (-55)
    ok_c, fail_c, _ = verify_claim(
        matrix=MATRIX_A,
        claimed_pivots=CLAIMED_PIVOTS,
        claimed_det=CLAIMED_DET,
        claimed_upper=CLAIMED_UPPER - 55,
        oeis_baseline=OEIS_BASELINE,
        claimed_diff=CLAIMED_DIFF,
        claimed_pct_str=CLAIMED_PCT_STR,
        claimed_f_23_20=CLAIMED_F_23_20,
        claimed_d2_over_b=CLAIMED_D2_OVER_B,
        claimed_c=CLAIMED_C,
        claimed_det2_upper=CLAIMED_DET2_UPPER,
    )
    controls.append(("shifted_upper_bound_minus_55", ok_c, fail_c))

    # Control D: shifted claimed determinant (+55)
    ok_d, fail_d, _ = verify_claim(
        matrix=MATRIX_A,
        claimed_pivots=CLAIMED_PIVOTS[:-1] + [CLAIMED_DET + 55],
        claimed_det=CLAIMED_DET + 55,
        claimed_upper=CLAIMED_UPPER,
        oeis_baseline=OEIS_BASELINE,
        claimed_diff=CLAIMED_DIFF + 55,
        claimed_pct_str=CLAIMED_PCT_STR,
        claimed_f_23_20=CLAIMED_F_23_20,
        claimed_d2_over_b=CLAIMED_D2_OVER_B,
        claimed_c=CLAIMED_C,
        claimed_det2_upper=CLAIMED_DET2_UPPER,
    )
    controls.append(("shifted_det_plus_55", ok_d, fail_d))

    for name, ok, fails in controls:
        print(f"NEGATIVE CONTROL [{name}]:", "ACCEPTED (BAD)" if ok else f"REJECTED ({len(fails)} reasons)")

    all_controls_rejected = all(not ok for _, ok, _ in controls)
    control_status = "REJECTED" if all_controls_rejected else "ACCEPTED"
    result_status = "HOLDS" if main_ok else "FAILS"

    summary = {
        "result": result_status,
        "checked": (
            "10x10 Latin square property of A; exact Bareiss elimination and all 10 pivots; "
            "independent exact determinants via bitmask subset-DP and SymPy; divisibility by 55; "
            "difference and percentage increase over 36,860,608,125; symbolic and exact rational "
            "verification of every step of the Gram-matrix upper-bound proof yielding 37,160,294,985"
        ),
        "not_checked": (
            "External OEIS A309985 historical entry (6 August 2026 value 36,860,608,125) "
            "and external Zenodo deposit (offline environment)"
        ),
        "control": control_status,
        "numbers": (
            f"det_bareiss={details.get('bareiss_det')}, det_dp={details.get('det_dp')}, "
            f"det_sympy={details.get('det_sympy')}, diff={details.get('diff')}, "
            f"pct={details.get('pct_6dp')}%, tr(E^2)_on_A={details.get('tr_E2_on_A')}, "
            f"isqrt_upper={details.get('isqrt_upper')}, upper_bound={details.get('computed_upper')}"
        ),
    }
    print(json.dumps(summary, ensure_ascii=False))


if __name__ == "__main__":
    main()
