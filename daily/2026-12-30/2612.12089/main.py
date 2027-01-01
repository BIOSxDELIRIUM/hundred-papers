"""Independent verification of the 8-leaf cutoff classifications, sharpness witness,
and 8-leaf Yule perturbation in 'Counterexamples to Aldous's group-elimination conjecture'."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
import json
from math import comb, factorial
import sympy as sp


# =============================================================================
# 1. Rooted binary cladograms (unlabelled canonical shapes + labelled cross-check)
# =============================================================================

def double_fact_odd(k):
    """D_0 = 1, D_k = 1 * 3 * ... * (2k - 1)."""
    val = 1
    for m in range(1, k + 1):
        val *= (2 * m - 1)
    return val


def canon_fork(left, right):
    return (left, right) if left <= right else (right, left)


@lru_cache(maxsize=None)
def leaf_count(shape):
    if shape == ():
        return 1
    return leaf_count(shape[0]) + leaf_count(shape[1])


@lru_cache(maxsize=None)
def all_shapes(num_leaves):
    if num_leaves == 1:
        return ((),)
    found = set()
    for left_sz in range(1, num_leaves // 2 + 1):
        right_sz = num_leaves - left_sz
        for left_sh in all_shapes(left_sz):
            for right_sh in all_shapes(right_sz):
                found.add(canon_fork(left_sh, right_sh))
    return tuple(sorted(found))


@lru_cache(maxsize=None)
def labelled_count(shape):
    """Number of labelled binary cladograms on {1..n} with unlabelled shape."""
    if shape == ():
        return 1
    left_sh, right_sh = shape
    left_sz = leaf_count(left_sh)
    right_sz = leaf_count(right_sh)
    ways = comb(left_sz + right_sz, left_sz)
    if left_sh == right_sh:
        ways //= 2
    return ways * labelled_count(left_sh) * labelled_count(right_sh)


@lru_cache(maxsize=None)
def comb_shape(num_leaves):
    if num_leaves == 1:
        return ()
    return canon_fork((), comb_shape(num_leaves - 1))


@lru_cache(maxsize=None)
def deletion_operator(shape, clade_size):
    """Formal sum D_k(shape) of surviving shapes over proper k-leaf clades (with multiplicities)."""
    if shape == ():
        return {}
    left_sh, right_sh = shape
    out = defaultdict(int)
    for surv, mult in deletion_operator(left_sh, clade_size).items():
        out[canon_fork(surv, right_sh)] += mult
    for surv, mult in deletion_operator(right_sh, clade_size).items():
        out[canon_fork(left_sh, surv)] += mult
    if leaf_count(left_sh) == clade_size:
        out[right_sh] += 1
    if leaf_count(right_sh) == clade_size:
        out[left_sh] += 1
    return dict(out)


def joint_after_deletion(shape_probs_n, num_leaves, clade_size, zero_val=Fraction(0)):
    """Compute joint probability P(C in clades(T), shape(T|_{X\\C}) = sigma) for prescribed C."""
    denom = comb(num_leaves, clade_size)
    joint = {sh: zero_val for sh in all_shapes(num_leaves - clade_size)}
    for tau, mass in shape_probs_n.items():
        for surv, mult in deletion_operator(tau, clade_size).items():
            joint[surv] = joint[surv] + mass * mult / denom
    return joint


def check_sampling_consistency(law_by_size, max_n):
    """Verify total mass = 1 and 1-leaf marginalization through max_n."""
    for n in range(1, max_n + 1):
        total = sum(law_by_size[n].values(), Fraction(0))
        if total != 1:
            return False, f"total mass at n={n} is {total}"
    for n in range(2, max_n + 1):
        marg = joint_after_deletion(law_by_size[n], n, 1)
        for sh in all_shapes(n - 1):
            if marg[sh] != law_by_size[n - 1][sh]:
                return False, f"consistency mismatch at n={n}, shape={sh}"
    return True, "ok"


def check_group_elimination_exact(law_by_size, max_n, clade_sizes=None, is_zero_fn=None):
    """Verify group elimination for all n <= max_n and given clade sizes (default: all 1 <= c < n)."""
    if is_zero_fn is None:
        is_zero_fn = lambda val: val == 0
    for n in range(2, max_n + 1):
        sizes = range(1, n) if clade_sizes is None else [c for c in clade_sizes if 1 <= c < n]
        for c in sizes:
            surv_n = n - c
            zero_val = next(iter(law_by_size[n].values())) * 0
            joint = joint_after_deletion(law_by_size[n], n, c, zero_val=zero_val)
            rate = sum(joint.values(), zero_val)
            if is_zero_fn(rate):
                return False, f"zero clade probability at n={n}, c={c}"
            for sh in all_shapes(surv_n):
                diff = joint[sh] - rate * law_by_size[surv_n][sh]
                if not is_zero_fn(diff):
                    return False, f"elimination failure at n={n}, c={c}, surv={sh}"
    return True, "ok"


# --- Brute-force labelled tree cross-check for n <= 5 ---

def gen_labelled_trees(labels):
    """Generate all rooted binary cladograms on sorted tuple `labels`."""
    if len(labels) == 1:
        return [labels[0]]
    trees = []
    first = labels[0]
    rest = labels[1:]
    for left_extra_sz in range(0, len(rest)):
        for left_extra in combinations(rest, left_extra_sz):
            left_set = (first,) + left_extra
            right_set = tuple(x for x in rest if x not in left_extra)
            for left_tr in gen_labelled_trees(left_set):
                for right_tr in gen_labelled_trees(right_set):
                    trees.append((left_tr, right_tr))
    return trees


def clades_of_labelled(tree):
    if isinstance(tree, int):
        return {frozenset([tree])}, frozenset([tree])
    left_clades, left_leaves = clades_of_labelled(tree[0])
    right_clades, right_leaves = clades_of_labelled(tree[1])
    both = left_leaves | right_leaves
    return left_clades | right_clades | {both}, both


def restrict_labelled_shape(tree, keep_set):
    """Restrict a labelled tree to keep_set by clade intersection (Section 1.1) and return shape."""
    clades, _ = clades_of_labelled(tree)
    restricted = set()
    for cl in clades:
        inter = cl & keep_set
        if inter:
            restricted.add(inter)

    def build_shape(node_set):
        if len(node_set) == 1:
            return ()
        proper = [c for c in restricted if c < node_set]
        maximal = [c for c in proper if not any(c < other for other in proper)]
        if len(maximal) != 2:
            raise ValueError(f"Expected binary split, got {len(maximal)}")
        return canon_fork(build_shape(maximal[0]), build_shape(maximal[1]))

    return build_shape(frozenset(keep_set))


# =============================================================================
# 2. Exact construction of the five laws C, M, U, P, Y from definitions
# =============================================================================

def build_comb_law(max_n):
    law = {}
    for n in range(1, max_n + 1):
        c_sh = comb_shape(n)
        law[n] = {sh: (Fraction(1) if sh == c_sh else Fraction(0)) for sh in all_shapes(n)}
    return law


def build_uniform_law(max_n):
    law = {}
    for n in range(1, max_n + 1):
        tot = double_fact_odd(n - 1)
        law[n] = {sh: Fraction(labelled_count(sh), tot) for sh in all_shapes(n)}
    return law


def build_product_law(max_n):
    """P_X(t) = 8ab / (2^n n!) for n >= 2, root split sizes a, b."""
    law = {1: {(): Fraction(1)}}
    for n in range(2, max_n + 1):
        denom = (2 ** n) * factorial(n)
        row = {}
        for sh in all_shapes(n):
            sz_a = leaf_count(sh[0])
            sz_b = leaf_count(sh[1])
            row[sh] = Fraction(labelled_count(sh) * 8 * sz_a * sz_b, denom)
        law[n] = row
    return law


def build_marked_order_law(max_n):
    """M_X: uniform permutation of X union {*}, read combs from ends to marker and join."""
    law = {1: {(): Fraction(1)}}
    for n in range(2, max_n + 1):
        row = {sh: Fraction(0) for sh in all_shapes(n)}
        for marker_pos in range(n + 1):
            left_sz = marker_pos
            right_sz = n - marker_pos
            if left_sz == 0 or right_sz == 0:
                sh = comb_shape(n)
            else:
                sh = canon_fork(comb_shape(left_sz), comb_shape(right_sz))
            row[sh] += Fraction(1, n + 1)
        law[n] = row
    return law


def build_yule_law(max_n):
    """Y_X: recursively choose ordered first-child size uniformly in {1..n-1}."""
    law = {1: {(): Fraction(1)}}
    for n in range(2, max_n + 1):
        row = {sh: Fraction(0) for sh in all_shapes(n)}
        for left_sz in range(1, n):
            right_sz = n - left_sz
            split_wt = Fraction(1, n - 1)
            for left_sh, left_wt in law[left_sz].items():
                for right_sh, right_wt in law[right_sz].items():
                    row[canon_fork(left_sh, right_sh)] += split_wt * left_wt * right_wt
        law[n] = row
    return law


def build_marked_order_bruteforce(n):
    """Direct enumeration of all (n+1)! permutations of {1..n, '*'}."""
    items = list(range(1, n + 1)) + ["*"]
    counts = defaultdict(int)
    total = 0
    for perm in permutations(items):
        total += 1
        idx = perm.index("*")
        left_sz = idx
        right_sz = n - idx
        if left_sz == 0 or right_sz == 0:
            sh = comb_shape(n)
        else:
            sh = canon_fork(comb_shape(left_sz), comb_shape(right_sz))
        counts[sh] += 1
    return {sh: Fraction(counts[sh], total) for sh in all_shapes(n)}


def check_markov_branching_law(law_by_size, max_n):
    """Check if law_by_size satisfies Markov branching: root children are independent with own laws."""
    for n in range(2, max_n + 1):
        split_masses = defaultdict(Fraction)
        for sh, mass in law_by_size[n].items():
            key = tuple(sorted((leaf_count(sh[0]), leaf_count(sh[1]))))
            split_masses[key] += mass
        for sh, mass in law_by_size[n].items():
            left_sh, right_sh = sh
            sz_a, sz_b = leaf_count(left_sh), leaf_count(right_sh)
            key = (sz_a, sz_b) if sz_a <= sz_b else (sz_b, sz_a)
            if sz_a != sz_b:
                expected = split_masses[key] * law_by_size[sz_a][left_sh] * law_by_size[sz_b][right_sh]
            else:
                factor = 1 if left_sh == right_sh else 2
                expected = split_masses[key] * factor * law_by_size[sz_a][left_sh] * law_by_size[sz_b][right_sh]
            if mass != expected:
                return False, f"fails Markov branching at n={n}, shape={sh}: got {mass}, expected {expected}"
    return True, "ok"


# =============================================================================
# 3. Exact algebraic number field Q[u] / (10u^3 - 15u^2 + 8u - 1) and polynomials
# =============================================================================

CUBIC_MOD = [Fraction(-1), Fraction(8), Fraction(-15), Fraction(10)]


def poly_trim(coeffs, zero_val=Fraction(0)):
    out = list(coeffs)
    while out and out[-1] == zero_val:
        out.pop()
    return out


def poly_sub(first_poly, second_poly, zero_val=Fraction(0)):
    length = max(len(first_poly), len(second_poly))
    out = []
    for idx in range(length):
        va = first_poly[idx] if idx < len(first_poly) else zero_val
        vb = second_poly[idx] if idx < len(second_poly) else zero_val
        out.append(va - vb)
    return poly_trim(out, zero_val)


def poly_mul(first_poly, second_poly, zero_val=Fraction(0)):
    if not first_poly or not second_poly:
        return []
    out = [zero_val] * (len(first_poly) + len(second_poly) - 1)
    for idx_a, va in enumerate(first_poly):
        if va == zero_val:
            continue
        for idx_b, vb in enumerate(second_poly):
            if vb == zero_val:
                continue
            out[idx_a + idx_b] = out[idx_a + idx_b] + va * vb
    return poly_trim(out, zero_val)


def poly_divmod(num_poly, den_poly, zero_val=Fraction(0)):
    rem = poly_trim(num_poly, zero_val)
    den = poly_trim(den_poly, zero_val)
    if not den:
        raise ZeroDivisionError("Polynomial division by zero")
    if len(rem) < len(den):
        return [], rem
    quot = [zero_val] * (len(rem) - len(den) + 1)
    lead_den = den[-1]
    deg_den = len(den) - 1
    while len(rem) >= len(den):
        shift = len(rem) - len(den)
        coeff = rem[-1] / lead_den
        quot[shift] = coeff
        for idx in range(deg_den + 1):
            rem[shift + idx] = rem[shift + idx] - coeff * den[idx]
        rem = poly_trim(rem, zero_val)
    return poly_trim(quot, zero_val), rem


def poly_egcd(first_poly, second_poly):
    old_r, cur_r = poly_trim(first_poly), poly_trim(second_poly)
    old_s, cur_s = [Fraction(1)], []
    old_t, cur_t = [], [Fraction(1)]
    while cur_r:
        quot, rem = poly_divmod(old_r, cur_r)
        old_r, cur_r = cur_r, rem
        old_s, cur_s = cur_s, poly_sub(old_s, poly_mul(quot, cur_s))
        old_t, cur_t = cur_t, poly_sub(old_t, poly_mul(quot, cur_t))
    if old_r:
        lead = old_r[-1]
        old_r = [c / lead for c in old_r]
        old_s = [c / lead for c in old_s]
        old_t = [c / lead for c in old_t]
    return old_r, old_s, old_t


class CubicFieldElem:
    """Exact element c0 + c1*u + c2*u^2 of Q[u] / (10u^3 - 15u^2 + 8u - 1)."""

    __slots__ = ("c0", "c1", "c2")

    def __init__(self, c0=0, c1=0, c2=0):
        self.c0 = Fraction(c0)
        self.c1 = Fraction(c1)
        self.c2 = Fraction(c2)

    @staticmethod
    def coerce(val):
        if isinstance(val, CubicFieldElem):
            return val
        return CubicFieldElem(Fraction(val), 0, 0)

    def __bool__(self):
        return bool(self.c0 or self.c1 or self.c2)

    def __eq__(self, other):
        if isinstance(other, (int, Fraction)):
            other = CubicFieldElem.coerce(other)
        if not isinstance(other, CubicFieldElem):
            return False
        return self.c0 == other.c0 and self.c1 == other.c1 and self.c2 == other.c2

    def __neg__(self):
        return CubicFieldElem(-self.c0, -self.c1, -self.c2)

    def __add__(self, other):
        other = CubicFieldElem.coerce(other)
        return CubicFieldElem(self.c0 + other.c0, self.c1 + other.c1, self.c2 + other.c2)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        other = CubicFieldElem.coerce(other)
        return CubicFieldElem(self.c0 - other.c0, self.c1 - other.c1, self.c2 - other.c2)

    def __rsub__(self, other):
        return CubicFieldElem.coerce(other).__sub__(self)

    def __mul__(self, other):
        other = CubicFieldElem.coerce(other)
        r0 = self.c0 * other.c0
        r1 = self.c0 * other.c1 + self.c1 * other.c0
        r2 = self.c0 * other.c2 + self.c1 * other.c1 + self.c2 * other.c0
        r3 = self.c1 * other.c2 + self.c2 * other.c1
        r4 = self.c2 * other.c2
        # u^3 = (3/2)u^2 - (4/5)u + 1/10
        r3 += r4 * Fraction(3, 2)
        r2 -= r4 * Fraction(4, 5)
        r1 += r4 * Fraction(1, 10)
        r2 += r3 * Fraction(3, 2)
        r1 -= r3 * Fraction(4, 5)
        r0 += r3 * Fraction(1, 10)
        return CubicFieldElem(r0, r1, r2)

    def __rmul__(self, other):
        return self.__mul__(other)

    def inv(self):
        if not self:
            raise ZeroDivisionError("Inverse of zero in cubic field")
        gcd_poly, bez_s, _ = poly_egcd([self.c0, self.c1, self.c2], CUBIC_MOD)
        if not (len(gcd_poly) == 1 and gcd_poly[0] == 1):
            raise ZeroDivisionError("Non-unit in cubic field")
        _, rem = poly_divmod(bez_s, CUBIC_MOD)
        rem += [Fraction(0)] * (3 - len(rem))
        return CubicFieldElem(rem[0], rem[1], rem[2])

    def __truediv__(self, other):
        other = CubicFieldElem.coerce(other)
        return self * other.inv()

    def __rtruediv__(self, other):
        return CubicFieldElem.coerce(other) * self.inv()

    def eval_interval(self, u_lo, u_hi):
        """Certified [lo, hi] interval bound for c0 + c1*u + c2*u^2 on 0 < u_lo <= u <= u_hi."""
        lo = self.c0
        hi = self.c0
        for coeff, base_lo, base_hi in (
            (self.c1, u_lo, u_hi),
            (self.c2, u_lo * u_lo, u_hi * u_hi),
        ):
            if coeff >= 0:
                lo += coeff * base_lo
                hi += coeff * base_hi
            else:
                lo += coeff * base_hi
                hi += coeff * base_lo
        return lo, hi

    def eval_mod37(self):
        """Evaluate at u = 27 mod 37, returning representative in [-18, 18]."""
        val = 0
        for idx, coeff in enumerate((self.c0, self.c1, self.c2)):
            if coeff.denominator % 37 == 0:
                raise ZeroDivisionError("Denominator divisible by 37")
            term = (coeff.numerator * pow(coeff.denominator, -1, 37)) % 37
            val = (val + term * pow(27, idx, 37)) % 37
        return val - 37 if val > 18 else val

    def __repr__(self):
        return f"CF({self.c0}, {self.c1}, {self.c2})"


CF_ZERO = CubicFieldElem(0, 0, 0)
CF_ONE = CubicFieldElem(1, 0, 0)
CF_U = CubicFieldElem(0, 1, 0)


class MPolyCF:
    """Sparse trivariate polynomial in (x, y, z) over CubicFieldElem."""

    def __init__(self, terms=None):
        self.terms = {}
        if terms:
            for exp, coeff in terms.items():
                cf_val = CubicFieldElem.coerce(coeff)
                if cf_val:
                    self.terms[exp] = cf_val

    @staticmethod
    def const(val):
        return MPolyCF({(0, 0, 0): CubicFieldElem.coerce(val)})

    @staticmethod
    def var(idx):
        exp = [0, 0, 0]
        exp[idx] = 1
        return MPolyCF({tuple(exp): CF_ONE})

    def __add__(self, other):
        if not isinstance(other, MPolyCF):
            other = MPolyCF.const(other)
        out = dict(self.terms)
        for exp, coeff in other.terms.items():
            new_val = out.get(exp, CF_ZERO) + coeff
            if new_val:
                out[exp] = new_val
            else:
                out.pop(exp, None)
        return MPolyCF(out)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        if not isinstance(other, MPolyCF):
            other = MPolyCF.const(other)
        out = dict(self.terms)
        for exp, coeff in other.terms.items():
            new_val = out.get(exp, CF_ZERO) - coeff
            if new_val:
                out[exp] = new_val
            else:
                out.pop(exp, None)
        return MPolyCF(out)

    def __rsub__(self, other):
        return MPolyCF.const(other).__sub__(self)

    def __neg__(self):
        return MPolyCF({exp: -coeff for exp, coeff in self.terms.items()})

    def __mul__(self, other):
        if not isinstance(other, MPolyCF):
            other = MPolyCF.const(other)
        out = {}
        for (ax, ay, az), ca in self.terms.items():
            for (bx, by, bz), cb in other.terms.items():
                key = (ax + bx, ay + by, az + bz)
                new_val = out.get(key, CF_ZERO) + ca * cb
                if new_val:
                    out[key] = new_val
                else:
                    out.pop(key, None)
        return MPolyCF(out)

    def __rmul__(self, other):
        return self.__mul__(other)

    def div_scalar(self, scalar):
        inv_s = CubicFieldElem.coerce(scalar).inv()
        return MPolyCF({exp: coeff * inv_s for exp, coeff in self.terms.items()})

    def max_deg(self, var_idx):
        if not self.terms:
            return -1
        return max(exp[var_idx] for exp in self.terms)

    def coeff_of(self, var_idx, deg):
        out = {}
        for exp, coeff in self.terms.items():
            if exp[var_idx] == deg:
                new_exp = list(exp)
                new_exp[var_idx] = 0
                out[tuple(new_exp)] = coeff
        return MPolyCF(out)

    def to_univariate_x(self):
        deg = self.max_deg(0)
        if deg < 0:
            return []
        coeffs = [CF_ZERO] * (deg + 1)
        for (dx, dy, dz), val in self.terms.items():
            if dy != 0 or dz != 0:
                raise ValueError("Expected univariate polynomial in x")
            coeffs[dx] = val
        return poly_trim(coeffs, CF_ZERO)


# =============================================================================
# 4. Markov branching classification at N=8 & sharpness witness at N=7 (Thm D)
# =============================================================================

def build_pascal_array(u_val, v_val, w_val, max_n=8):
    """Build Pascal array Q_{ij} through max_n from Q_{11}=1, Q_{22}=u, Q_{33}=v, Q_{44}=w."""
    one_val = u_val * 0 + 1
    q_arr = {(1, 1): one_val}
    q_arr[(1, 2)] = q_arr[(2, 1)] = one_val / 2
    if max_n >= 4:
        q_arr[(2, 2)] = u_val
        q_arr[(1, 3)] = q_arr[(3, 1)] = q_arr[(1, 2)] - q_arr[(2, 2)]
    if max_n >= 5:
        q_arr[(2, 3)] = q_arr[(3, 2)] = q_arr[(2, 2)] / 2
        q_arr[(1, 4)] = q_arr[(4, 1)] = q_arr[(1, 3)] - q_arr[(2, 3)]
    if max_n >= 6:
        q_arr[(3, 3)] = v_val
        q_arr[(2, 4)] = q_arr[(4, 2)] = q_arr[(2, 3)] - q_arr[(3, 3)]
        q_arr[(1, 5)] = q_arr[(5, 1)] = q_arr[(1, 4)] - q_arr[(2, 4)]
    if max_n >= 7:
        q_arr[(3, 4)] = q_arr[(4, 3)] = q_arr[(3, 3)] / 2
        q_arr[(2, 5)] = q_arr[(5, 2)] = q_arr[(2, 4)] - q_arr[(3, 4)]
        q_arr[(1, 6)] = q_arr[(6, 1)] = q_arr[(1, 5)] - q_arr[(2, 5)]
    if max_n >= 8:
        q_arr[(4, 4)] = w_val
        q_arr[(3, 5)] = q_arr[(5, 3)] = q_arr[(3, 4)] - q_arr[(4, 4)]
        q_arr[(2, 6)] = q_arr[(6, 2)] = q_arr[(2, 5)] - q_arr[(3, 5)]
        q_arr[(1, 7)] = q_arr[(7, 1)] = q_arr[(1, 6)] - q_arr[(2, 6)]
    z_arr = {2: q_arr[(1, 1)]}
    for n in range(3, max_n + 1):
        z_arr[n] = z_arr[n - 1] + q_arr[(1, n - 1)]
    v_arr = {(i, j): q_arr[(i, j)] / z_arr[i + j] for (i, j) in q_arr}
    return q_arr, z_arr, v_arr


def shape_law_from_splits(v_arr, max_n, one_val):
    """Construct Markov branching shape probabilities on all shapes through max_n."""
    law = {1: {(): one_val}}
    for n in range(2, max_n + 1):
        row = {}
        for sh in all_shapes(n):
            left_sh, right_sh = sh
            sz_a = leaf_count(left_sh)
            sz_b = leaf_count(right_sh)
            mult = comb(n, sz_a) if left_sh != right_sh else comb(n, sz_a) // 2
            row[sh] = v_arr[(sz_a, sz_b)] * mult * law[sz_a][left_sh] * law[sz_b][right_sh]
        law[n] = row
    return law


def compute_clade_rates(v_arr, clade_size, max_s, one_val):
    """Compute R_s(c) from eq. (14)."""
    rates = {0: one_val}
    for s in range(1, max_s + 1):
        total = one_val * 0
        for h in range(s):
            total = total + comb(s, h) * v_arr[(clade_size + h, s - h)] * rates[h]
        rates[s] = total
    return rates


def check_markov_obstruction_at_eight(u_field_val, v_field_val, zero_val, one_val):
    """Check whether T_{24}(w) = 0 and T_{33}(w) = 0 have a common solution w.
    Returns (is_inconsistent, det_value)."""
    q_arr, _, v_arr = build_pascal_array(u_field_val, v_field_val, zero_val, max_n=7)
    rates = compute_clade_rates(v_arr, 2, 5, one_val)

    # Row 8 as affine functions (const_part, w_coeff) of w = Q_{44}
    q44_c, q44_w = zero_val, one_val
    q35_c, q35_w = q_arr[(3, 4)], -one_val
    q26_c, q26_w = q_arr[(2, 5)] - q_arr[(3, 4)], one_val
    q17_c, q17_w = q_arr[(1, 6)] - q_arr[(2, 5)] + q_arr[(3, 4)], -one_val

    # A_{ij} = Q_{i+2, j} R_i + Q_{i, j+2} R_j for s = 6
    a15_c = q35_c * rates[1] + q17_c * rates[5]
    a15_w = q35_w * rates[1] + q17_w * rates[5]

    a24_c = q44_c * rates[2] + q26_c * rates[4]
    a24_w = q44_w * rates[2] + q26_w * rates[4]

    a33_c = q35_c * (rates[3] + rates[3])
    a33_w = q35_w * (rates[3] + rates[3])

    # T_{24} = A_{24} Q_{15} - A_{15} Q_{24}
    t24_c = a24_c * q_arr[(1, 5)] - a15_c * q_arr[(2, 4)]
    t24_w = a24_w * q_arr[(1, 5)] - a15_w * q_arr[(2, 4)]

    # T_{33} = A_{33} Q_{15} - A_{15} Q_{33}
    t33_c = a33_c * q_arr[(1, 5)] - a15_c * q_arr[(3, 3)]
    t33_w = a33_w * q_arr[(1, 5)] - a15_w * q_arr[(3, 3)]

    det = t24_w * t33_c - t33_w * t24_c
    return (det != zero_val), det


def verify_markov_classification_and_sharpness(classical_laws):
    """Verify Theorem D at N=8 and its full-support sharpness witness at N=7."""
    u_sym, v_sym, w_sym = sp.symbols("u_sym v_sym w_sym")
    _, _, v_sym_arr = build_pascal_array(u_sym, v_sym, w_sym, max_n=8)
    mb_law = shape_law_from_splits(v_sym_arr, 8, sp.Integer(1))

    # Verify symbolic normalization and sampling consistency through n=8
    for n in range(1, 9):
        if sp.simplify(sum(mb_law[n].values()) - 1) != 0:
            return False, f"Markov symbolic normalization failed at n={n}", {}
    for n in range(2, 9):
        marg = joint_after_deletion(mb_law[n], n, 1, zero_val=sp.Integer(0))
        for sh in all_shapes(n - 1):
            if sp.simplify(marg[sh] - mb_law[n - 1][sh]) != 0:
                return False, f"Markov symbolic consistency failed at n={n}", {}

    # Pair elimination at n=6 (s=4) directly from shape distribution
    joint_six = joint_after_deletion(mb_law[6], 6, 2, zero_val=sp.Integer(0))
    rate_four = sum(joint_six.values(), sp.Integer(0))
    bal4 = canon_fork(comb_shape(2), comb_shape(2))
    res_six_num, _ = sp.fraction(sp.together(joint_six[bal4] - rate_four * mb_law[4][bal4]))
    sol_v = sp.solve(res_six_num, v_sym)
    if len(sol_v) != 1:
        return False, f"Expected unique v(u), got {sol_v}", {}
    v_of_u = sp.together(sol_v[0])
    v_expected = (u_sym - 2 * u_sym**2 + 17 * u_sym**3 - 25 * u_sym**4) / (5 + 3 * u_sym - 14 * u_sym**2)
    if sp.simplify(v_of_u - v_expected) != 0:
        return False, "v(u) mismatch with eq. (16)", {}

    # Check denominator of v_of_u has no root in [0, 1/3]
    _, v_den = sp.fraction(v_of_u)
    for rt in sp.Poly(v_den, u_sym, domain="QQ").real_roots():
        if 0 <= rt <= sp.Rational(1, 3):
            return False, f"v(u) denominator vanishes at {rt}", {}

    # Pair elimination at n=7 (s=5) directly from shape distribution
    joint_seven = joint_after_deletion(mb_law[7], 7, 2, zero_val=sp.Integer(0))
    rate_five = sum(joint_seven.values(), sp.Integer(0))
    nums_seven = []
    for sh in all_shapes(5):
        expr = sp.together((joint_seven[sh] - rate_five * mb_law[5][sh]).subs(v_sym, v_of_u))
        num_e, den_e = sp.fraction(expr)
        for rt in sp.Poly(den_e, u_sym, domain="QQ").real_roots():
            if 0 <= rt <= sp.Rational(1, 3):
                return False, f"n=7 pair-test denominator vanishes at {rt}", {}
        if sp.expand(num_e) != 0:
            nums_seven.append(sp.Poly(num_e, u_sym, domain="QQ"))
    if not nums_seven:
        return False, "n=7 pair-test equations all trivial", {}
    gcd_seven = nums_seven[0]
    for poly_item in nums_seven[1:]:
        gcd_seven = sp.gcd(gcd_seven, poly_item)

    _, factors = sp.factor_list(gcd_seven.as_expr())
    admissible_u_factors = []
    cubic_expected = 10 * u_sym**3 - 15 * u_sym**2 + 8 * u_sym - 1
    for fac, _ in factors:
        poly_f = sp.Poly(fac, u_sym, domain="QQ")
        roots_in_range = [rt for rt in poly_f.real_roots() if 0 <= rt <= sp.Rational(1, 3)]
        if roots_in_range:
            admissible_u_factors.append(sp.expand(fac))

    expected_factors = [u_sym, 5 * u_sym - 1, 8 * u_sym - 1, cubic_expected]
    if len(admissible_u_factors) != 4 or not all(
        any(sp.simplify(fac - exp_f) == 0 or sp.simplify(fac + exp_f) == 0 for fac in admissible_u_factors)
        for exp_f in expected_factors
    ):
        return False, f"Unexpected admissible u factors: {admissible_u_factors}", {}

    if not sp.Poly(cubic_expected, u_sym, domain="QQ").is_irreducible:
        return False, "Cubic C(u) is not irreducible over Q", {}

    # Check classical roots u in {0, 1/8, 1/5} at n=8 uniquely yield C, U, Y
    joint_eight = joint_after_deletion(mb_law[8], 8, 2, zero_val=sp.Integer(0))
    rate_six = sum(joint_eight.values(), sp.Integer(0))
    classical_u_map = [
        (Fraction(0), "C"),
        (Fraction(1, 8), "U"),
        (Fraction(1, 5), "Y"),
    ]
    for u_frac, law_name in classical_u_map:
        u_sp = sp.Rational(u_frac.numerator, u_frac.denominator)
        v_sp = sp.simplify(v_of_u.subs(u_sym, u_sp))
        eqs_w = []
        for sh in all_shapes(6):
            res_expr = sp.together(
                (joint_eight[sh] - rate_six * mb_law[6][sh]).subs({u_sym: u_sp, v_sym: v_sp})
            )
            num_w, _ = sp.fraction(res_expr)
            if sp.expand(num_w) != 0:
                eqs_w.append(num_w)
        sol_w = sp.solve(eqs_w, w_sym)
        if not (isinstance(sol_w, dict) and w_sym in sol_w):
            return False, f"Failed to solve unique w for {law_name}", {}
        w_sp = sp.simplify(sol_w[w_sym])
        w_frac = Fraction(int(w_sp.p), int(w_sp.q))
        v_frac = Fraction(int(v_sp.p), int(v_sp.q))
        _, _, v_num_arr = build_pascal_array(u_frac, v_frac, w_frac, max_n=8)
        rebuilt = shape_law_from_splits(v_num_arr, 8, Fraction(1))
        for n in range(1, 9):
            if rebuilt[n] != classical_laws[law_name][n]:
                return False, f"Rebuilt {law_name} differs at n={n}", {}

    # Exact proof over Q[u]/(C(u)) that the cubic root has NO solution w at n=8
    v_cf = (175 * CF_U * CF_U + 22 * CF_U - 3) / 176
    v_cf_direct = (CF_U - 2 * CF_U * CF_U + 17 * CF_U * CF_U * CF_U - 25 * (CF_U * CF_U) * (CF_U * CF_U)) / (
        5 + 3 * CF_U - 14 * CF_U * CF_U
    )
    if v_cf != v_cf_direct:
        return False, "Reduced cubic formula for v disagrees with v(u)", {}
    inconsistent, det_cf = check_markov_obstruction_at_eight(CF_U, v_cf, CF_ZERO, CF_ONE)
    if not inconsistent:
        return False, "Cubic root did not produce inconsistency at n=8", {}
    if v_cf.eval_mod37() != -8 or det_cf.eval_mod37() != 18:
        return False, f"Mod-37 cross-check mismatch: v={v_cf.eval_mod37()}, det={det_cf.eval_mod37()}", {}

    # Verify sharpness witness (Section 6.5): unique real root u_* in (176/1000, 177/1000)
    def eval_cubic(x_frac):
        return 10 * x_frac**3 - 15 * x_frac**2 + 8 * x_frac - 1

    u_lo = Fraction(176, 1000)
    u_hi = Fraction(177, 1000)
    if not (eval_cubic(u_lo) < 0 < eval_cubic(u_hi)):
        return False, "Cubic root bracket (176/1000, 177/1000) failed", {}
    for _ in range(100):
        mid = (u_lo + u_hi) / 2
        if eval_cubic(mid) < 0:
            u_lo = mid
        else:
            u_hi = mid

    # Certified inequalities: 0 < u_*^2 < v_* < u_*/4 and 1/12 < V_{22} < 1/9
    v_lo, v_hi = v_cf.eval_interval(u_lo, u_hi)
    if not (0 < u_hi * u_hi < v_lo and v_hi < u_lo / 4):
        return False, "Moment inequality 0 < u^2 < v < u/4 failed", {}
    v22_cf = CF_U / (2 - CF_U)
    v22_lo, v22_hi = v22_cf.eval_interval(u_lo, u_hi)
    if not (Fraction(1, 12) < v22_lo and v22_hi < Fraction(1, 9)):
        return False, "Inequality 1/12 < V22 < 1/9 failed", {}

    # Witness 8-leaf moment w_* = E[H^3] = v_*^2 / u_*
    w_cf = (v_cf * v_cf) / CF_U
    _, _, witness_v = build_pascal_array(CF_U, v_cf, w_cf, max_n=8)
    witness_law = shape_law_from_splits(witness_v, 8, CF_ONE)

    # Check strict positivity of every tree shape probability through n=8
    for n in range(1, 9):
        for sh, mass in witness_law[n].items():
            m_lo, _ = mass.eval_interval(u_lo, u_hi)
            if m_lo <= 0:
                return False, f"Witness mass not strictly positive at n={n}, shape={sh}", {}

    # Check ALL group elimination tests (1 <= c < n <= 7) pass identically on shapes
    ok_seven, msg_seven = check_group_elimination_exact(
        witness_law, max_n=7, clade_sizes=None, is_zero_fn=lambda val: not val
    )
    if not ok_seven:
        return False, f"Sharpness witness failed at n<=7: {msg_seven}", {}

    # Check pair elimination FAILS at n=8
    ok_eight, _ = check_group_elimination_exact(
        witness_law, max_n=8, clade_sizes=[2], is_zero_fn=lambda val: not val
    )
    if ok_eight:
        return False, "Sharpness witness unexpectedly passed pair elimination at n=8", {}

    return True, "ok", {
        "u_interval": (float(u_lo), float(u_hi)),
        "v22_interval": (float(v22_lo), float(v22_hi)),
        "det_mod37": det_cf.eval_mod37(),
        "v_cf": v_cf,
    }


# =============================================================================
# 5. Independent children with a common consistent law at N=8 (Theorem E)
# =============================================================================

def parent_row_recursion(w_child, x_var, y_var, z_var, one_val, div_scalar_fn=None):
    """Solve parent split probabilities v_{ij} (i+j <= 8) from eq. (20).
    Returns (v_parent, middle_f1_coeffs)."""
    if div_scalar_fn is None:
        div_scalar_fn = lambda expr, denom: expr / denom

    v_par = {(1, 1): one_val}
    mid_coeffs = []

    def get_v(i, j):
        return v_par[(i, j)] if i <= j else v_par[(j, i)]

    def get_w(i, j):
        return w_child[(i, j)] if i <= j else w_child[(j, i)]

    for n in range(3, 9):
        zero_e = x_var * 0
        f_const = {1: zero_e}
        f_coeff = {1: one_val}
        half = n // 2
        limit = half if n % 2 == 0 else half + 1
        for i in range(1, limit):
            f_const[i + 1] = get_v(i, n - 1 - i) - f_const[i]
            f_coeff[i + 1] = -f_coeff[i] - get_w(i, n - 1 - i)

        if n % 2 == 1:
            lin_coeff = f_coeff[half + 1] - f_coeff[half]
            lin_rhs = f_const[half] - f_const[half + 1]
        else:
            target = {4: x_var, 6: y_var, 8: z_var}[n]
            lin_coeff = f_coeff[half]
            lin_rhs = target - f_const[half]

        mid_coeffs.append(lin_coeff)
        f1_val = div_scalar_fn(lin_rhs, lin_coeff)
        for i in range(1, half + 1):
            val_i = f_const[i] + f1_val * f_coeff[i]
            v_par[(i, n - i)] = val_i
            v_par[(n - i, i)] = val_i

    return v_par, mid_coeffs


def parent_shape_law(v_par, child_law, max_n, one_val):
    """Build parent shape probabilities from p((t,r)) = v_{ij} q(t) q(r)."""
    law = {1: {(): one_val}}
    for n in range(2, max_n + 1):
        row = {}
        for sh in all_shapes(n):
            left_sh, right_sh = sh
            sz_a = leaf_count(left_sh)
            sz_b = leaf_count(right_sh)
            mult = comb(n, sz_a) if left_sh != right_sh else comb(n, sz_a) // 2
            row[sh] = v_par[(sz_a, sz_b)] * mult * child_law[sz_a][left_sh] * child_law[sz_b][right_sh]
        law[n] = row
    return law


def verify_independent_children_classification(classical_laws, v_cf):
    """Verify Theorem E at N=8 for all four 7-leaf child laws (C, U, Y, and cubic)."""
    x_sym, y_sym, z_sym = sp.symbols("x_sym y_sym z_sym")
    child_specs = [
        ("C", Fraction(0), [(Fraction(0), "C"), (Fraction(1, 15), "M")]),
        ("U", Fraction(1, 8), [(Fraction(1, 15), "U"), (Fraction(1, 12), "P")]),
        ("Y", Fraction(1, 5), [(Fraction(1, 9), "Y")]),
    ]
    found_parent_laws = []

    for child_name, u_frac, expected_x_list in child_specs:
        v_val = (u_frac - 2 * u_frac**2 + 17 * u_frac**3 - 25 * u_frac**4) / (
            5 + 3 * u_frac - 14 * u_frac**2
        )
        _, _, w_child = build_pascal_array(u_frac, v_val, Fraction(0), max_n=7)
        w_sp = {k: sp.Rational(val.numerator, val.denominator) for k, val in w_child.items()}
        r_child = compute_clade_rates(w_sp, 2, 5, sp.Integer(1))

        v_par, _ = parent_row_recursion(w_sp, x_sym, y_sym, z_sym, sp.Integer(1))
        child_sp_law = {
            n: {sh: sp.Rational(val.numerator, val.denominator) for sh, val in classical_laws[child_name][n].items()}
            for n in range(1, 8)
        }
        parent_law = parent_shape_law(v_par, child_sp_law, 8, sp.Integer(1))

        for n in range(1, 9):
            if sp.simplify(sum(parent_law[n].values()) - 1) != 0:
                return False, f"Parent symbolic normalization failed for child {child_name} at n={n}", {}
        for n in range(2, 9):
            marg = joint_after_deletion(parent_law[n], n, 1, zero_val=sp.Integer(0))
            for sh in all_shapes(n - 1):
                if sp.simplify(marg[sh] - parent_law[n - 1][sh]) != 0:
                    return False, f"Parent symbolic consistency failed for child {child_name} at n={n}", {}

        def calc_j(i, j):
            s = i + j
            return v_par[(i + 2, j)] * r_child[i] + v_par[(i, j + 2)] * r_child[j] + v_par[(2, s)] * w_sp[(i, j)]

        def calc_k(i, j):
            s = i + j
            return sp.expand(calc_j(i, j) * v_par[(1, s - 1)] - calc_j(1, s - 1) * v_par[(i, j)])

        k_a = calc_k(2, 2)
        k_b = calc_k(2, 3)
        k_f = calc_k(2, 4)
        k_g = calc_k(3, 3)

        poly_a_y = sp.Poly(k_a, y_sym)
        poly_b_y = sp.Poly(k_b, y_sym)
        if poly_a_y.degree() != 1 or poly_b_y.degree() != 1:
            return False, f"A or B not linear in y for child {child_name}", {}
        a1_x, a0_x = poly_a_y.all_coeffs()
        b1_x, b0_x = poly_b_y.all_coeffs()
        res_y = sp.expand(a1_x * b0_x - b1_x * a0_x)

        if sp.gcd(sp.Poly(a1_x, x_sym, domain="QQ"), sp.Poly(a0_x, x_sym, domain="QQ")).degree() != 0:
            return False, f"Degenerate A1=A0=0 root for child {child_name}", {}

        # Deduplicate real_roots() since Yule child has a double root at x = 1/9
        cand_x = []
        for rt in sp.Poly(res_y, x_sym, domain="QQ").real_roots():
            if rt >= 0 and all(rt != prev_rt for prev_rt in cand_x):
                cand_x.append(rt)

        admissible_for_child = []
        for x_rt in cand_x:
            if not x_rt.is_rational:
                return False, f"Non-rational admissible x={x_rt} for child {child_name}", {}
            x_frac = Fraction(int(x_rt.p), int(x_rt.q))
            sol_y = sp.solve([k_a.subs(x_sym, x_rt), k_b.subs(x_sym, x_rt)], y_sym)
            if not (isinstance(sol_y, dict) and y_sym in sol_y):
                return False, f"Failed to solve y at x={x_frac} for child {child_name}", {}
            y_val = sp.simplify(sol_y[y_sym])
            if y_val < 0:
                if not (child_name == "Y" and x_frac == Fraction(1, 45) and y_val == sp.Rational(-1, 75)):
                    return False, f"Unexpected negative y={y_val} at x={x_frac} for child {child_name}", {}
                continue
            sol_z = sp.solve(
                [k_f.subs({x_sym: x_rt, y_sym: y_val}), k_g.subs({x_sym: x_rt, y_sym: y_val})],
                z_sym,
            )
            if not (isinstance(sol_z, dict) and z_sym in sol_z):
                return False, f"Failed to solve z at x={x_frac} for child {child_name}", {}
            z_val = sp.simplify(sol_z[z_sym])
            subs_map = {x_sym: x_rt, y_sym: y_val, z_sym: z_val}
            if not all(sp.simplify(val.subs(subs_map)) >= 0 for val in v_par.values()):
                continue
            concrete_law = {
                n: {
                    sh: Fraction(int(sp.simplify(val.subs(subs_map)).p), int(sp.simplify(val.subs(subs_map)).q))
                    for sh, val in parent_law[n].items()
                }
                for n in range(1, 9)
            }
            ok_pe, msg_pe = check_group_elimination_exact(concrete_law, max_n=8, clade_sizes=[2])
            if not ok_pe:
                return False, f"Solved parent for child {child_name}, x={x_frac} failed pair elimination: {msg_pe}", {}
            matched = [
                name for name, ref in classical_laws.items()
                if all(concrete_law[n] == ref[n] for n in range(1, 9))
            ]
            if len(matched) != 1:
                return False, f"Solved parent for child {child_name}, x={x_frac} matched {matched}", {}
            admissible_for_child.append((x_frac, matched[0]))
            found_parent_laws.append(matched[0])

        if sorted(admissible_for_child) != sorted(expected_x_list):
            return False, f"Child {child_name}: got {admissible_for_child}, expected {expected_x_list}", {}

    if set(found_parent_laws) != {"C", "M", "U", "P", "Y"}:
        return False, f"Found parent laws {found_parent_laws}", {}

    # --- Exceptional child law (cubic field Q[u]/(C(u))) ---
    _, _, w_cf = build_pascal_array(CF_U, v_cf, CF_ZERO, max_n=7)
    r_cf = compute_clade_rates(w_cf, 2, 5, CF_ONE)

    mx = MPolyCF.var(0)
    my = MPolyCF.var(1)
    mz = MPolyCF.var(2)

    def div_mpoly_by_cf(poly_val, scalar_poly):
        if not isinstance(scalar_poly, MPolyCF) or set(scalar_poly.terms.keys()) != {(0, 0, 0)}:
            raise ValueError("Expected nonzero constant MPolyCF divisor")
        cf_scalar = scalar_poly.terms[(0, 0, 0)]
        if cf_scalar == CF_ZERO:
            raise ZeroDivisionError("Zero scalar divisor in parent recursion")
        return poly_val.div_scalar(cf_scalar)

    v_par_cf, mid_coeffs_cf = parent_row_recursion(
        w_cf, mx, my, mz, MPolyCF.const(CF_ONE), div_scalar_fn=div_mpoly_by_cf
    )
    mid_mod37 = [mc.terms[(0, 0, 0)].eval_mod37() for mc in mid_coeffs_cf]
    if mid_mod37 != [-3, 11, -17, -7, -18, 4]:
        return False, f"Middle f1 coeffs mod 37 mismatch: {mid_mod37}", {}

    def calc_j_cf(i, j):
        s = i + j
        return v_par_cf[(i + 2, j)] * r_cf[i] + v_par_cf[(i, j + 2)] * r_cf[j] + v_par_cf[(2, s)] * w_cf[(i, j)]

    def calc_k_cf(i, j):
        s = i + j
        return calc_j_cf(i, j) * v_par_cf[(1, s - 1)] - calc_j_cf(1, s - 1) * v_par_cf[(i, j)]

    poly_a = calc_k_cf(2, 2)
    poly_b = calc_k_cf(2, 3)
    poly_f = calc_k_cf(2, 4)
    poly_g = calc_k_cf(3, 3)

    if not (
        poly_a.max_deg(2) <= 0
        and poly_b.max_deg(2) <= 0
        and poly_a.max_deg(1) == 1
        and poly_b.max_deg(1) == 1
        and poly_f.max_deg(2) == 1
        and poly_g.max_deg(2) == 1
    ):
        return False, "Unexpected degree structure of A, B, F, G over cubic field", {}

    a1, a0 = poly_a.coeff_of(1, 1), poly_a.coeff_of(1, 0)
    b1, b0 = poly_b.coeff_of(1, 1), poly_b.coeff_of(1, 0)
    f1, f0 = poly_f.coeff_of(2, 1), poly_f.coeff_of(2, 0)
    g1, g0 = poly_g.coeff_of(2, 1), poly_g.coeff_of(2, 0)

    poly_e = a1 * b0 - b1 * a0
    poly_h = f1 * g0 - g1 * f0
    if poly_h.max_deg(1) > 3:
        return False, f"Unexpected y-degree of H: {poly_h.max_deg(1)}", {}

    neg_a0 = -a0
    poly_k = MPolyCF.const(CF_ZERO)
    for deg_i in range(4):
        h_i = poly_h.coeff_of(1, deg_i)
        term = h_i
        for _ in range(deg_i):
            term = term * neg_a0
        for _ in range(3 - deg_i):
            term = term * a1
        poly_k = poly_k + term

    e_uni = poly_e.to_univariate_x()
    k_uni = poly_k.to_univariate_x()
    if len(e_uni) - 1 != 3 or len(k_uni) - 1 != 6:
        return False, f"Unexpected degrees deg(E)={len(e_uni)-1}, deg(K)={len(k_uni)-1}", {}

    # Exact Euclidean algorithm over Q[u]/(C(u))[x]
    rem_a, rem_b = k_uni, e_uni
    rem_degrees = []
    rem_mod37_list = []
    while rem_b:
        _, rem_next = poly_divmod(rem_a, rem_b, zero_val=CF_ZERO)
        if rem_next:
            rem_degrees.append(len(rem_next) - 1)
            rem_mod37_list.append([c.eval_mod37() for c in rem_next])
        rem_a, rem_b = rem_b, rem_next

    if not (len(rem_a) == 1 and rem_a[0] != CF_ZERO):
        return False, "E and K are not coprime over Q[u]/(C(u))", {}
    if rem_degrees != [2, 1, 0] or rem_mod37_list != [[9, -16, 15], [8, -14], [4]]:
        return False, f"Mod-37 Euclidean remainder mismatch: {rem_mod37_list}", {}

    return True, "ok", {
        "found_parent_laws": sorted(set(found_parent_laws)),
        "cubic_euclid_degrees": rem_degrees,
        "cubic_final_rem_mod37": rem_mod37_list[-1][0],
    }


# =============================================================================
# 6. 8-leaf Yule perturbation separating pair tests from 4-leaf deletion (Thm I/J)
# =============================================================================

def build_paper_yule_perturbation():
    """Exact 12-term signed mass h on 8-leaf shapes from Section 10.2."""
    bal4 = canon_fork(comb_shape(2), comb_shape(2))

    def op_l(sh):
        return canon_fork(comb_shape(1), sh)

    def op_m(sh):
        return canon_fork(comb_shape(2), sh)

    def op_n(sh):
        return canon_fork(comb_shape(3), sh)

    terms = [
        (2, op_l(op_l(op_l(op_l(bal4))))),
        (-4, op_l(op_m(op_l(bal4)))),
        (-2, op_l(op_m(op_m(comb_shape(3))))),
        (4, op_l(op_n(bal4))),
        (-4, op_m(comb_shape(6))),
        (2, op_m(op_l(op_m(comb_shape(3))))),
        (10, op_m(op_m(comb_shape(4)))),
        (-1, op_m(op_m(bal4))),
        (-8, op_m(op_n(comb_shape(3)))),
        (4, op_n(op_m(comb_shape(3)))),
        (-2, canon_fork(comb_shape(4), bal4)),
        (-1, canon_fork(bal4, bal4)),
    ]
    signed_mass = {sh: Fraction(0) for sh in all_shapes(8)}
    seen = set()
    for coeff, sh in terms:
        if leaf_count(sh) != 8 or sh in seen:
            raise ValueError("Invalid or duplicate shape in paper perturbation h")
        seen.add(sh)
        signed_mass[sh] = Fraction(coeff)
    return signed_mass


def solve_linear_fraction(mat_a, vec_b):
    """Exact Gaussian elimination over Q."""
    size = len(vec_b)
    aug = [[Fraction(mat_a[r][c]) for c in range(size)] + [Fraction(vec_b[r])] for r in range(size)]
    for col in range(size):
        pivot = None
        for r in range(col, size):
            if aug[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            raise ValueError("Singular matrix in solve_linear_fraction")
        aug[col], aug[pivot] = aug[pivot], aug[col]
        piv_val = aug[col][col]
        for c in range(col, size + 1):
            aug[col][c] /= piv_val
        for r in range(size):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                for c in range(col, size + 1):
                    aug[r][c] -= factor * aug[col][c]
    return [aug[r][size] for r in range(size)]


@lru_cache(maxsize=None)
def signed_allocation_domination(sz_a, sz_b):
    """Compute certified Theorem J constant M(a,b) = sum |c_d| for fork sizes (a, b)."""
    total_m = sz_a + sz_b

    def beta_u(i, j):
        return Fraction(factorial(i) * factorial(j), factorial(i + j + 1))

    mat = [[beta_u(i + d, total_m - i) for d in range(total_m + 1)] for i in range(total_m + 1)]
    rhs = [Fraction(1, comb(total_m, sz_a)) if i == sz_a else Fraction(0) for i in range(total_m + 1)]
    coeffs = solve_linear_fraction(mat, rhs)
    for i in range(total_m + 1):
        val = sum(coeffs[d] * beta_u(i + d, total_m - i) for d in range(total_m + 1))
        if val != rhs[i]:
            raise ValueError("Allocation interpolation verification failed")
    w00 = sum(coeffs[d] * beta_u(d, 0) for d in range(total_m + 1))
    if w00 != 1:
        raise ValueError("Allocation normalization w00 != 1")
    return sum(abs(c) for c in coeffs)


@lru_cache(maxsize=None)
def shape_domination_const(shape):
    """Certified K_T from Theorem J valid for all sample sizes X."""
    if shape == ():
        return Fraction(1)
    left_sh, right_sh = shape
    sz_a, sz_b = leaf_count(left_sh), leaf_count(right_sh)
    m_const = min(signed_allocation_domination(sz_a, sz_b), signed_allocation_domination(sz_b, sz_a))
    return m_const * shape_domination_const(left_sh) * shape_domination_const(right_sh)


def check_yule_perturbation(yule_law, signed_h):
    """Check whether signed_h yields a valid 8-leaf Yule perturbation passing pair tests and failing 4-leaf deletion."""
    if sum(signed_h.values(), Fraction(0)) != 0:
        return False, "total signed mass nonzero"
    for k in (1, 2):
        dk = joint_after_deletion(signed_h, 8, k)
        if any(val != 0 for val in dk.values()):
            return False, f"D_{k}(h) is nonzero"

    d4 = joint_after_deletion(signed_h, 8, 4)
    bal4 = canon_fork(comb_shape(2), comb_shape(2))
    c4 = comb_shape(4)
    raw_d4 = {sh: val * comb(8, 4) for sh, val in d4.items()}
    if raw_d4[bal4] == 0 and raw_d4[c4] == 0:
        return False, "D_4(h) vanishes"

    # Compute certified domination constant K_h (valid at ALL sizes via Theorem J)
    k_total = sum(abs(mass) * shape_domination_const(sh) for sh, mass in signed_h.items() if mass != 0)
    eps = Fraction(1, 2) / k_total
    pert_law = {n: dict(yule_law[n]) for n in range(1, 8)}
    pert_law[8] = {sh: yule_law[8][sh] + eps * signed_h[sh] for sh in all_shapes(8)}

    if any(val <= 0 for val in pert_law[8].values()):
        return False, "not full support at n=8"

    ok_sc, msg_sc = check_sampling_consistency(pert_law, 8)
    if not ok_sc:
        return False, msg_sc
    ok_pe, msg_pe = check_group_elimination_exact(pert_law, 8, clade_sizes=[2, 3])
    if not ok_pe:
        return False, msg_pe

    ok_four, _ = check_group_elimination_exact(pert_law, 8, clade_sizes=[4])
    if ok_four:
        return False, "4-leaf deletion unexpectedly passed"

    return True, {
        "raw_d4_bal4": str(raw_d4[bal4]),
        "raw_d4_comb4": str(raw_d4[c4]),
        "domination_K": float(k_total),
        "certified_eps": float(eps),
    }


# =============================================================================
# 7. Main verification driver + Negative controls
# =============================================================================

def main():
    failures = []

    # 0. Verify shape counts and labelled tree counts through n=8
    expected_shape_counts = [1, 1, 1, 2, 3, 6, 11, 23]
    for n in range(1, 9):
        shapes_n = all_shapes(n)
        if len(shapes_n) != expected_shape_counts[n - 1]:
            failures.append(f"shape count mismatch at n={n}")
        if sum(labelled_count(sh) for sh in shapes_n) != double_fact_odd(n - 1):
            failures.append(f"labelled tree count mismatch at n={n}")

    # Cross-check unlabelled deletion_operator against brute-force labelled tree enumeration for n=2..5
    prod_law = build_product_law(8)
    for n in range(2, 6):
        all_lab = gen_labelled_trees(tuple(range(n)))
        if len(all_lab) != double_fact_odd(n - 1):
            failures.append(f"brute-force tree count mismatch at n={n}")
        denom = (2 ** n) * factorial(n)
        for c in range(1, n):
            clade_c = frozenset(range(c))
            keep_s = frozenset(range(c, n))
            bf_joint = {sh: Fraction(0) for sh in all_shapes(n - c)}
            for tr in all_lab:
                clades, _ = clades_of_labelled(tr)
                if clade_c in clades:
                    left_sz = len(clades_of_labelled(tr[0])[1])
                    right_sz = len(clades_of_labelled(tr[1])[1])
                    wt = Fraction(8 * left_sz * right_sz, denom)
                    surv_sh = restrict_labelled_shape(tr, keep_s)
                    bf_joint[surv_sh] += wt
            op_joint = joint_after_deletion(prod_law[n], n, c)
            if bf_joint != op_joint:
                failures.append(f"brute-force vs operator mismatch at n={n}, c={c}")

    # Cross-check marked order formula against brute-force (n+1)! permutation enumeration for n=2..6
    marked_law = build_marked_order_law(8)
    for n in range(2, 7):
        if marked_law[n] != build_marked_order_bruteforce(n):
            failures.append(f"marked-order brute-force mismatch at n={n}")

    # 1. Verify all five laws C, M, U, P, Y through n=8
    laws = {
        "C": build_comb_law(8),
        "M": marked_law,
        "U": build_uniform_law(8),
        "P": prod_law,
        "Y": build_yule_law(8),
    }
    for name, law_obj in laws.items():
        ok_sc, msg_sc = check_sampling_consistency(law_obj, 8)
        ok_ge, msg_ge = check_group_elimination_exact(law_obj, 8)
        if not (ok_sc and ok_ge):
            failures.append(f"law {name} failed: {msg_sc}, {msg_ge}")

    # Verify full support of P, distinctness of all 5 laws, and Markov branching status
    if not all(val > 0 for n in range(1, 9) for val in laws["P"][n].values()):
        failures.append("P does not have full support")
    bal4 = canon_fork(comb_shape(2), comb_shape(2))
    giraffe5 = canon_fork((), bal4)
    bal4_tree_probs = {name: laws[name][4][bal4] / labelled_count(bal4) for name in ("C", "M", "U", "P", "Y")}
    expected_bal4 = {
        "C": Fraction(0),
        "M": Fraction(1, 15),
        "U": Fraction(1, 15),
        "P": Fraction(1, 12),
        "Y": Fraction(1, 9),
    }
    if bal4_tree_probs != expected_bal4:
        failures.append(f"bal4 tree probs mismatch: {bal4_tree_probs}")
    if not (laws["M"][5][giraffe5] == 0 and laws["U"][5][giraffe5] / labelled_count(giraffe5) == Fraction(1, 105)):
        failures.append("giraffe5 separation of M and U failed")
    for name in ("C", "U", "Y"):
        ok_mb, msg_mb = check_markov_branching_law(laws[name], 8)
        if not ok_mb:
            failures.append(f"{name} failed Markov branching: {msg_mb}")
    for name in ("P", "M"):
        ok_mb, _ = check_markov_branching_law(laws[name], 5)
        if ok_mb:
            failures.append(f"{name} unexpectedly satisfied Markov branching")

    # 2. Verify Theorem D (Markov branching at N=8 + sharpness witness at N=7)
    ok_markov, msg_markov, markov_info = verify_markov_classification_and_sharpness(laws)
    if not ok_markov:
        failures.append(f"Markov classification/sharpness failed: {msg_markov}")

    # 3. Verify Theorem E (Independent children with a common consistent law at N=8)
    children_info = {}
    if ok_markov:
        ok_children, msg_children, children_info = verify_independent_children_classification(
            laws, markov_info["v_cf"]
        )
        if not ok_children:
            failures.append(f"Independent children classification failed: {msg_children}")

    # 4. Verify Theorem I/J (8-leaf Yule perturbation separating pair tests from 4-leaf deletion)
    paper_h = build_paper_yule_perturbation()
    ok_pert, pert_info = check_yule_perturbation(laws["Y"], paper_h)
    if not ok_pert:
        failures.append(f"Yule perturbation failed: {pert_info}")

    # 5. NEGATIVE CONTROLS (all corrupted/shifted instances must be rejected)
    controls_rejected = True

    # Control A: Corrupted product law with (a*b + 1) weighting instead of a*b
    corrupted_prod = {1: {(): Fraction(1)}}
    for n in range(2, 9):
        raw_row = {
            sh: Fraction(labelled_count(sh) * (leaf_count(sh[0]) * leaf_count(sh[1]) + 1))
            for sh in all_shapes(n)
        }
        tot = sum(raw_row.values(), Fraction(0))
        corrupted_prod[n] = {sh: val / tot for sh, val in raw_row.items()}
    ok_ctrl_a, _ = check_group_elimination_exact(corrupted_prod, 8, clade_sizes=[2])
    if ok_ctrl_a:
        controls_rejected = False

    # Control B: Corrupted sharpness witness (u shifted to rational 176/1000 off cubic root)
    bad_u = Fraction(176, 1000)
    bad_v = (175 * bad_u**2 + 22 * bad_u - 3) / 176
    bad_w = bad_v**2 / bad_u
    _, _, bad_v_arr = build_pascal_array(bad_u, bad_v, bad_w, max_n=8)
    bad_witness_law = shape_law_from_splits(bad_v_arr, 8, Fraction(1))
    ok_ctrl_b, _ = check_group_elimination_exact(bad_witness_law, max_n=7, clade_sizes=[2])
    if ok_ctrl_b:
        controls_rejected = False

    # Control C: Obstruction checker applied to valid Yule root u=1/5 (must NOT report inconsistency)
    u_yule = Fraction(1, 5)
    v_yule = (u_yule - 2 * u_yule**2 + 17 * u_yule**3 - 25 * u_yule**4) / (5 + 3 * u_yule - 14 * u_yule**2)
    is_incons_yule, det_yule = check_markov_obstruction_at_eight(u_yule, v_yule, Fraction(0), Fraction(1))
    if is_incons_yule or det_yule != 0:
        controls_rejected = False

    # Control D: Corrupted 8-leaf Yule perturbation h (shift two coefficients while keeping sum 0)
    corrupted_h = dict(paper_h)
    sh_m2c4 = canon_fork(comb_shape(2), canon_fork(comb_shape(2), comb_shape(4)))
    sh_bb = canon_fork(bal4, bal4)
    corrupted_h[sh_m2c4] -= 1
    corrupted_h[sh_bb] += 1
    ok_ctrl_d, _ = check_yule_perturbation(laws["Y"], corrupted_h)
    if ok_ctrl_d:
        controls_rejected = False

    if not controls_rejected:
        failures.append("one or more negative controls were not rejected")

    num_parts = []
    if ok_markov:
        num_parts.append(
            f"u* in [{markov_info['u_interval'][0]:.10f}, {markov_info['u_interval'][1]:.10f}], "
            f"V22* in [{markov_info['v22_interval'][0]:.10f}, {markov_info['v22_interval'][1]:.10f}], "
            f"markov_det_mod37={markov_info['det_mod37']}"
        )
    if children_info:
        num_parts.append(
            f"children_laws={children_info['found_parent_laws']}, "
            f"cubic_euclid_deg={children_info['cubic_euclid_degrees']}, "
            f"cubic_rem_mod37={children_info['cubic_final_rem_mod37']}"
        )
    if isinstance(pert_info, dict):
        num_parts.append(
            f"D4h_bal4={pert_info['raw_d4_bal4']}, "
            f"D4h_comb4={pert_info['raw_d4_comb4']}, "
            f"K_h={pert_info['domination_K']:.3e}"
        )
    if failures:
        num_parts.append("failures=" + "; ".join(failures))

    summary = {
        "result": "HOLDS" if not failures else "FAILS",
        "checked": (
            "All 5 laws (C,M,U,P,Y) on 1..8 leaves (exact group elimination, distinctness, Markov branching); "
            "Markov branching pair-elimination classification at N=8 over Q and Q[u]/(10u^3-15u^2+8u-1); "
            "independent common-law children classification at N=8 across all 4 seven-leaf child laws over Q and Q[u]/(C(u)); "
            "full-support sharpness witness passing all group tests for 1<=c<n<=7 and failing pair test at n=8; "
            "8-leaf Yule perturbation h (D1h=D2h=0, D4h=B, Theorem J domination constant)."
        ),
        "not_checked": (
            "Analytic inductive propagation of classifications for arbitrary N>8 (proved by sign arguments in Sections 6.4 and 7.2) "
            "and direct tree enumeration beyond n=8 for the Theorem J infinite extension."
        ),
        "control": "REJECTED" if controls_rejected else "ACCEPTED",
        "numbers": "; ".join(num_parts),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
