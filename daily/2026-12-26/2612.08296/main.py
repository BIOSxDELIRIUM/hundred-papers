import itertools
import json
import math
from functools import lru_cache

import sympy as sy


# All scalar calculations use integers or exact rationals.
# The symbolic part checks parameter-independent certificates.
# The numerical part independently instantiates the construction.

Rat = sy.Rational
half = Rat(1, 2)
delta = Rat(1, 6)
budget = Rat(2, 3)

tau, alpha, beta = sy.symbols("tau alpha beta")
motion = sy.Symbol("motion")
charge_change, left_change, right_change = sy.symbols(
    "charge_change left_change right_change"
)

# Four-label bit order.
a, b, c, d = 1, 2, 4, 8

# Five-label bit order.
X, C, D, left, right = 1, 2, 4, 8, 16
charged = C | D
free_left = charged | left
free_right = charged | right

supports = (a | b | c, a | b | d, b | c, b | d)
selectors = (left, right, left | right)

coefficients = (delta, delta + tau, half - tau)
weights = (
    (0, delta, 0, delta),
    (budget, budget, alpha, beta),
    (budget, budget, budget, budget),
)

statistics = {
    "symbolic_identities": 0,
    "elemental_squares": 0,
    "group_placements": 0,
    "local_book_certificates": 0,
    "cone_rays": 0,
    "direct_book_contexts": 0,
}


class CheckFailure(Exception):
    pass


def demand(condition, description):
    if not bool(condition):
        raise CheckFailure(str(description))


def equal(actual, expected, description="identity"):
    difference = sy.cancel(actual - expected)
    demand(
        difference == 0,
        "%s, obtained %s instead of %s" % (
            description, actual, expected
        ),
    )
    statistics["symbolic_identities"] += 1


def triangular(value):
    return value * (value + 1) * half


def information(table, first, second, condition=0):
    return (
        table[first | condition]
        + table[second | condition]
        - table[condition]
        - table[first | second | condition]
    )


def tuple_data(table, first, second, third, fourth, condition=0):
    principal = information(table, first, second, third | condition)
    other_first = information(table, first, third, second | condition)
    other_second = information(table, second, third, first | condition)

    gap = (
        principal
        + information(table, first, second, fourth | condition)
        + information(table, third, fourth, condition)
        - information(table, first, second, condition)
    )

    reverse_sum = (
        information(table, first, fourth, second | condition)
        + information(table, second, fourth, first | condition)
    )
    return gap, principal, other_first, other_second, reverse_sum


def polymatroid(table, description):
    size = len(table)
    demand(size > 0 and size & (size - 1) == 0, description)
    demand(table[0] == 0, description + " normalization")

    dimension = size.bit_length() - 1
    bits = [1 << index for index in range(dimension)]

    for mask, value in enumerate(table):
        missing = [bit for bit in bits if not mask & bit]

        for bit in missing:
            demand(
                table[mask | bit] >= value,
                (description, "negative increment", mask, bit),
            )

        for bit, other in itertools.combinations(missing, 2):
            slack = (
                table[mask | bit]
                + table[mask | other]
                - value
                - table[mask | bit | other]
            )
            demand(
                slack >= 0,
                (description, "negative square", mask, bit, other, slack),
            )
            statistics["elemental_squares"] += 1


def binary_rank(vectors):
    span = {0}
    for vector in vectors:
        span |= {element ^ vector for element in span}
    return len(span).bit_length() - 1


def binary_table(assignment):
    return [
        binary_rank(
            vector
            for index, vectors in enumerate(assignment)
            if mask & (1 << index)
            for vector in vectors
        )
        for mask in range(1 << len(assignment))
    ]


def coverage(mask, support):
    return int(bool(mask & support))


uniform = [
    min(1, mask.bit_count()) + min(3, mask.bit_count())
    for mask in range(16)
]
exceptional = [
    uniform[mask] + int(mask == (c | d))
    for mask in range(16)
]

linear_four = binary_table(
    ((1, 2), (1, 4), (1, 8), (1, 2 ^ 4 ^ 8))
)

linear_five = binary_table(
    (
        (1, 2),
        (1, 4),
        (1, 8),
        (16, 32),
        (16 ^ 1, 32 ^ 2 ^ 4 ^ 8),
    )
)


def project(mask, selector):
    return (
        (mask & X)
        | ((mask & (C | D)) << 1)
        | (b if mask & selector else 0)
    )


def coverage_sum(mask, coefficients_for_supports):
    return sum(
        amount * coverage(mask, support)
        for amount, support in zip(coefficients_for_supports, supports)
    )


def summand(amount, support_weights):
    return [
        amount * exceptional[mask]
        + coverage_sum(mask, support_weights)
        for mask in range(16)
    ]


def extra_terms(mask):
    return (
        (budget - alpha - beta) * coverage(mask, right)
        + 2 * delta * coverage(mask, left | right)
        + Rat(25, 3) * coverage(mask, X)
    )


def make_table(amounts):
    result = []
    for mask in range(32):
        value = extra_terms(mask)
        for index, selector in enumerate(selectors):
            image = project(mask, selector)
            value += (
                coefficients[index] * uniform[image]
                + amounts[index] * int(image == (c | d))
                + coverage_sum(image, weights[index])
            )
        result.append(sy.expand(value))
    return result


reference = make_table(coefficients)

path_amounts = (
    delta - motion,
    delta + tau - motion,
    half - tau + motion,
)
path_table = make_table(path_amounts)


def effective_group_scan(table, expected_negative, description):
    # Once the conditioner is fixed, each other ground label has
    # 16 possible membership patterns in the four groups.
    # This covers repeated, empty and overlapping groups.
    size = len(table)
    negatives = set()
    count = 0

    for condition in range(size):
        available = [
            condition | subset
            for subset in range(size)
            if not subset & condition
        ]
        for first, second, third, fourth in itertools.product(
            available, repeat=4
        ):
            gap = (
                table[first | second]
                + table[first | third]
                + table[first | fourth]
                + table[second | third]
                + table[second | fourth]
                - table[first]
                - table[second]
                - table[first | second | third]
                - table[first | second | fourth]
                - table[third | fourth]
            )
            count += 1
            if gap < 0:
                key = (condition, first, second, third, fourth)
                demand(
                    key in expected_negative,
                    (description, "unexpected negative grouping", key, gap),
                )
                negatives.add(key)

    demand(negatives == expected_negative, description + " negative list")
    dimension = size.bit_length() - 1
    demand(count == 17 ** dimension, description + " placement count")
    statistics["group_placements"] += count


def verify_rank_construction():
    demand(linear_four == uniform, "four-label binary realization")

    polymatroid(uniform, "uniform sum")
    polymatroid(exceptional, "exceptional rank")
    polymatroid(linear_five, "five-label linear residual")

    expected = {
        (0, first, second, third, fourth)
        for first, second in ((a, b), (b, a))
        for third, fourth in ((c, d), (d, c))
    }

    effective_group_scan(exceptional, expected, "exceptional rank")
    effective_group_scan(uniform, set(), "uniform sum")
    effective_group_scan(linear_five, set(), "linear residual")
    effective_group_scan([0, 1], set(), "one-dimensional coverage rank")

    # A coverage rank on an arbitrary support is a pullback of
    # the last two-entry table. Pullbacks preserve union.

    for mask in range(32):
        expected_linear = (
            uniform[project(mask, left)]
            + uniform[project(mask, right)]
            - uniform[project(mask, left | right)]
            + 2 * coverage(mask, left | right)
        )
        demand(
            linear_five[mask] == expected_linear,
            ("linear residual identity", mask),
        )

    equal(reference[0], 0, "empty rank")
    equal(reference[31], 17, "total rank")
    equal(reference[X | C], Rat(43, 3) + alpha, "fixed denominator witness")

    variable_amounts = (
        delta + right_change,
        delta + tau + left_change,
        half - tau + charge_change - right_change - left_change,
    )
    competitor = make_table(variable_amounts)
    variable_changes = {
        charged: charge_change,
        free_left: left_change,
        free_right: right_change,
    }

    fixed_count = 0
    for mask in range(32):
        equal(
            competitor[mask] - reference[mask],
            variable_changes.get(mask, 0),
            "general competitor at mask %d" % mask,
        )
        if mask and mask not in variable_changes:
            fixed_count += 1

        equal(
            path_table[mask] - reference[mask],
            -motion if mask in variable_changes else 0,
            "simultaneous displacement at mask %d" % mask,
        )

        # Independently check the positive decomposition of the path.
        split_value = (
            motion * linear_five[mask]
            + 2 * (delta - motion) * coverage(mask, left | right)
            + (budget - alpha - beta) * coverage(mask, right)
            + Rat(25, 3) * coverage(mask, X)
        )

        for index, selector in enumerate(selectors):
            image = project(mask, selector)
            split_value += (
                path_amounts[index] * exceptional[image]
                + coverage_sum(image, weights[index])
            )

        equal(path_table[mask], split_value, "positive decomposition")

    demand(fixed_count == 28, "number of fixed nonempty ranks")

    # Submodularity of an unrestricted competitor transfers the
    # charged-coordinate lower bound to both uncharged triples.
    for label, change in ((left, left_change), (right, right_change)):
        equal(
            information(competitor, X, label, charged),
            change - charge_change,
            "transfer from conditional information",
        )

    expected_corrections = (
        ((delta, 0, 0), (0, 0, delta)),
        ((budget, 0, alpha), (budget, 0, beta)),
        ((budget, 0, budget), (budget, 0, budget)),
    )

    for index in range(3):
        component = summand(path_amounts[index], weights[index])

        for orientation, (third, fourth) in enumerate(((c, d), (d, c))):
            expected_triple = expected_corrections[index][orientation]
            reverse = expected_corrections[index][1 - orientation]

            for first, second in ((a, b), (b, a)):
                gap, principal, cross_first, cross_second, reverse_sum = (
                    tuple_data(component, first, second, third, fourth)
                )
                equal(gap, -path_amounts[index], "component gap")

                target = expected_triple
                if first == b:
                    target = (target[0], target[2], target[1])

                for actual, wanted in zip(
                    (principal, cross_first, cross_second), target
                ):
                    equal(actual, wanted, "component correction")
                equal(reverse_sum, reverse[1] + reverse[2], "reverse correction")

            if index < 2:
                label, other_label = (
                    (left, right) if index == 0 else (right, left)
                )
                third_five, fourth_five = (
                    (C, D) if orientation == 0 else (D, C)
                )
                values = tuple_data(
                    competitor, X, label, third_five, fourth_five, other_label
                )
                equal(values[0], -variable_amounts[index], "necessary gap")
                for actual, wanted in zip(values[1:4], expected_triple):
                    equal(actual, wanted, "necessary correction")
                equal(values[4], reverse[1] + reverse[2], "necessary reverse")

    # Ingleton optimum, an additional check on the construction.
    combined_gap = tuple_data(competitor, X, left | right, C, D)[0]
    equal(combined_gap, -Rat(5, 6) - charge_change, "Ingleton lower bound")

    linear_completion = make_table((0, 0, 0))
    equal(
        linear_completion[charged] - reference[charged],
        -Rat(5, 6),
        "Ingleton witness cost",
    )
    for mask in range(32):
        if mask not in variable_changes:
            equal(linear_completion[mask], reference[mask], "Ingleton fixed rank")

    # In the linear completion only nonnegative combinations of
    # uniform and coverage ranks occur. Their complete grouping scans
    # were performed above.
    return expected_corrections


def verify_order_and_shape_certificates(corrections):
    order, excess = sy.symbols("order excess", positive=True)
    cell_first, cell_second = sy.symbols(
        "cell_first cell_second", nonnegative=True
    )

    equal(triangular(order) - order, order * (order - 1) * half)
    equal(
        order * (delta - delta * (1 - 1 / order)),
        delta,
        "selected-order witness",
    )
    equal(budget - delta, half)

    # If T >= 1, the largest distinguished correction gives the
    # weakest row. The two nonnegative residuals below certify this
    # simultaneously for all three possible distinguished entries.
    for index, orientations in enumerate(corrections):
        largest = (delta, budget, budget)[index]
        smallest_other = (0, alpha, budget)[index]

        for triple in orientations:
            correction_total = sum(triple)
            surplus = sy.expand(correction_total - largest - smallest_other)
            demand(
                surplus == 0 or sy.expand(surplus - beta + alpha) == 0,
                ("correction surplus", index, triple),
            )
            for distinguished in triple:
                tested = (
                    distinguished
                    + (1 + excess) * (correction_total - distinguished)
                )
                minimum = largest + (1 + excess) * smallest_other
                equal(
                    tested - minimum,
                    excess * (largest - distinguished)
                    + (1 + excess) * surplus,
                    "all distinguished placements",
                )

    # Both independent series have a first-component placement
    # whose whole correction is exactly delta.
    principal_triple = corrections[0][0]
    reversed_triple = corrections[0][1]
    equal(
        principal_triple[0]
        + triangular(order) * sum(principal_triple[1:]),
        delta,
    )
    equal(
        reversed_triple[2]
        + triangular(order) * (reversed_triple[0] + reversed_triple[1]),
        delta,
    )

    # In the third component the exceptional coefficient never
    # exceeds the correction budget on the allowed path.
    equal(budget - path_amounts[2], delta - motion + tau)
    equal(budget - coefficients[1], half - tau)

    # At fixed groups, the negative cell contributions form a
    # down-set. Its binomially weighted deficit is the exact maximum
    # over every legal shape, including all partial triangles.
    forward = (
        (cell_first + 1) * alpha + cell_second * beta
    )
    reverse_transposed = (
        (cell_second + 1) * beta + cell_first * alpha
    )
    equal(
        reverse_transposed - forward,
        beta - alpha,
        "reverse orientation domination",
    )

    # The first component has threshold l*delta in one orientation
    # and (k+1)*delta in the other. Only the horizontal axis can
    # contribute a positive deficit when its coefficient is <= delta.
    for orientation in range(2):
        triple = corrections[0][orientation]
        opposite = corrections[0][1 - orientation]
        threshold = (
            (cell_first + 1) * (triple[1] + triple[2])
            + cell_second * (opposite[1] + opposite[2])
        )
        equal(
            threshold,
            cell_second * delta if orientation == 0
            else (cell_first + 1) * delta,
        )

    # A horizontal segment of length s has moments (s,T_s,0).
    # Pascal's rule supplies the weights for binary recursion trees.
    equal(triangular(order) - triangular(order - 1), order)

    total_weight, diagonal = sy.symbols("total_weight diagonal")
    equal(total_weight + total_weight, 2 * total_weight)
    equal(
        (diagonal + 1) * total_weight,
        diagonal * total_weight + total_weight,
    )

    # Thus the mass of all diagonals before n is 2**n-1.
    # Increasing a cell's argument by epsilon increases its positive
    # part by at most epsilon, giving a uniform strictness witness.


def parameters_for(integer):
    height = 1
    while height * (height + 1) * (height + 2) < integer * (integer + 1):
        height += 1

    first = Rat(1, integer)
    second = Rat(1, integer * (integer + 1))
    third = (
        first
        - Rat(2 * height + 1, 3) * second
        - Rat(1, 3 * height * (height + 1))
    )
    return {tau: first, alpha: second, beta: third}, height


def nonnegative_polynomial(expression, variable, description):
    polynomial = sy.Poly(sy.expand(expression), variable)
    demand(all(value >= 0 for value in polynomial.all_coeffs()), description)


def verify_parameter_family():
    integer, height, order, index = sy.symbols(
        "integer height order index", positive=True, integer=True
    )
    shift = sy.Symbol("shift", nonnegative=True, integer=True)

    mass = integer * (integer + 1)
    height_mass = height * (height + 1)

    first = 1 / integer
    second = 1 / mass
    third = first - (2 * height + 1) * second / 3 - 1 / (3 * height_mass)
    distance = (first - third) / second

    # Minimality of height gives positive lower_slack and
    # nonnegative upper_slack for every integer parameter.
    lower_slack = mass - (height - 1) * height_mass
    upper_slack = (height + 2) * height_mass - mass

    equal(distance - height, lower_slack / (3 * height_mass))
    equal(height + 1 - distance, upper_slack / (3 * height_mass))

    # For even m=2j, j>=1, and odd m=2j+1, j>=3, verify
    # h<=floor(m/2) by polynomials with nonnegative coefficients.
    for parity, offset in ((0, 1), (1, 3)):
        candidate = shift + offset
        test_integer = 2 * candidate + parity
        difference = (
            candidate * (candidate + 1) * (candidate + 2)
            - test_integer * (test_integer + 1)
        )
        nonnegative_polynomial(difference, shift, "height bound")

    equal(
        second + 2 * third - first,
        second * (integer - 2 * height)
        + 2 * second * (height + 1 - distance),
        "no positive cells above the second row",
    )

    for small in (3, 5):
        values, small_height = parameters_for(small)
        demand(small_height <= small - 1, "small height")
        demand(
            values[alpha] + 2 * values[beta] >= values[tau],
            "small second-row bound",
        )

    # These identities certify beta>=m*alpha/2>=alpha.
    # Also beta<tau<=1/2, alpha<=1/6 and alpha+beta<=2/3.
    equal(
        third - integer * second / 2,
        (second + 2 * third - first) / 2,
    )
    equal(first, (integer + 1) * second)

    # The quadratic deficit has its maximum at m and m+1.
    # Consecutive integer factors always have nonnegative product.
    equal(
        half - (order * first - second * triangular(order)),
        (order - integer) * (order - integer - 1) / (2 * mass),
        "all positive integer Matus orders",
    )

    # Verify the two finite summations by telescoping identities.
    def axis_sum(length):
        return length * first - triangular(length) * second

    def upper_sum(length):
        return (
            triangular(length) * (first - third)
            - second * length * (length + 1) * (2 * length + 1) / 6
        )

    equal(axis_sum(0), 0)
    equal(upper_sum(0), 0)
    equal(
        axis_sum(index) - axis_sum(index - 1),
        first - index * second,
    )
    equal(
        upper_sum(index) - upper_sum(index - 1),
        index * (first - third - index * second),
    )
    equal(axis_sum(integer), half, "entire positive axis")
    equal(upper_sum(height), delta, "entire positive second row")
    equal(axis_sum(integer) + upper_sum(height), budget)

    equal(first - integer * second, second, "last positive axis cell")
    equal(first - (integer + 1) * second, 0, "axis boundary")

    # For n<m, (m-1,0) is absent, so the deficit at tau is
    # at most budget-alpha. Choose epsilon=alpha/2**m.
    # The whole earlier triangle has mass 2**n-1<2**m.
    # Its increase is strictly less than alpha, and n*epsilon<=delta.
    # This gives a feasible cost delta-epsilon at every earlier cap.
    # At n=m all positive cells are included. Raising the argument
    # above tau increases their sum strictly, forcing cost >= delta.
    #
    # At the infinite parameter take tau=0, alpha=beta=delta.
    # At each finite cap n the path at cost delta*(1-1/n)
    # has second coefficient delta/n<=alpha and zero shape deficit.
    equal(
        path_amounts[1].subs(
            {tau: 0, motion: delta * (1 - 1 / order)}
        ),
        delta / order,
    )

    # Exact polynomial integrality of the advertised common
    # denominator for every reference entry.
    substitutions = {tau: first, alpha: second, beta: third}
    denominator = 6 * mass * height_mass
    for mask, original in enumerate(reference):
        scaled = sy.cancel(denominator * original.subs(substitutions))
        try:
            sy.Poly(scaled, integer, height, domain=sy.ZZ)
        except Exception as error:
            raise CheckFailure(("denominator", mask, str(error)))

    equal(
        reference[X | C].subs(substitutions) - Rat(43, 3),
        1 / mass,
    )

    # If the reduced denominator of this fixed entry is q, then
    # m(m+1) divides 3q. The upper denominator is polynomial in m
    # because h<=m-1. There are constantly many entries and their
    # magnitudes are bounded by the verified total rank 17.


def verify_extension_lower_identity():
    # Work with a completely unspecified rank on a,b,c,d,T.
    # T is an aggregate of previously selected page labels.
    # Conditioning on ab makes a fresh page independent of T.
    table = list(sy.symbols("entry0:32"))
    table[0] = sy.Integer(0)
    context = 16
    spine = a | b

    for subset in (c, d, c | d):
        table[spine | context | subset] = (
            table[spine | context]
            + table[spine | subset]
            - table[spine]
        )

    def mutual_at(subset):
        return information(table, a, b, subset)

    def penalty(subset):
        return (
            information(table, a, subset, b)
            + information(table, b, subset, a)
        )

    gap = tuple_data(table, a, b, c, d)[0]

    for fresh in (c, d):
        equal(
            penalty(context) + penalty(fresh) - penalty(context | fresh),
            information(table, fresh, context, a)
            + information(table, fresh, context, b),
            "page penalty subadditivity",
        )

    left_side = (
        mutual_at(context)
        - mutual_at(context | c)
        - mutual_at(context | d)
        + gap
        + penalty(context)
    )

    right_side = (
        information(table, c, d, context)
        + information(table, spine, context, c | d)
        + information(table, c, context, a)
        + information(table, c, context, b)
        + information(table, d, context, a)
        + information(table, d, context, b)
    )

    equal(left_side, right_side, "conditional-independence lower certificate")

    # Every right-side term is a conditional mutual information.
    # If T contains i single c pages and j single d pages, repeated
    # penalty subadditivity gives penalty(T)<=i*A+j*B.
    #
    # Expand the resulting lower bound for I(a;b|T) starting with
    # T consisting of one c page. Expand a node precisely when its
    # cell belongs to the chosen down-set. The two children append
    # a c or d on a fresh page. The multiplicity at (k,l) is
    # binomial(k+l,k), by Pascal's rule. Unexpanded leaf mutual
    # informations are nonnegative. This gives every book shape row
    # directly from the definition of an N-page extension.
    #
    # Contracting the other Y label in a five-label book on
    # {X,Y_left,Y_right} supplies both four-label lower certificates.

    for level in range(1, 30):
        previous = [math.comb(level - 1, position) for position in range(level)]
        for position in range(level + 1):
            count = (
                (previous[position - 1] if position else 0)
                + (previous[position] if position < level else 0)
            )
            demand(count == math.comb(level, position), "tree multiplicity")


# The following independent upper construction uses symmetric books.
#
# For a spine of size two, let i,j,t count pages containing just the
# first nonspine label, just the second, or both. Every table considered
# below has the same conditional rank x for any nonempty part of a page.
#
# A proposed extension has rank
#
#    H(spine) + x*(i+j+t) - J_K(i,j,t),
#
# where K is the portion of the spine actually present.
# The residual tuple is ordered as empty, first, second, both.
#
# To check every elemental square at any number of pages, hold all
# but two pages fixed. Two added labels touch at most two pages.
# The resulting 64-entry local rank includes both spine labels and
# two complete active pages. Every required increment and square
# appears in one such rank. Constants from the background cancel.
#
# The conditional independence equation is checked on those ranks
# and follows globally from the zero residual on the complete spine.

active_states = []
for mask in range(64):
    page_states = ((mask >> 2) & 3, (mask >> 4) & 3)
    active_states.append(
        (mask & 3, page_states.count(1), page_states.count(2),
         page_states.count(3))
    )


def local_values(rate, residual):
    values = []
    for spine_part, single_first, single_second, both in active_states:
        residuals = residual(single_first, single_second, both)
        demand(len(residuals) == 4, "residual dimension")
        demand(residuals[3] == 0, "complete-spine residual")
        values.append(
            rate * (single_first + single_second + both)
            - residuals[spine_part]
        )
    origin = values[0]
    return [value - origin for value in values]


def check_local(rate, residual, expected=None, description="book"):
    values = local_values(rate, residual)
    polymatroid(values, description)

    if expected is not None:
        demand(
            values[:16] == expected,
            (description, "incorrect one-page restriction",
             values[:16], expected),
        )

    for mask, (_, first, second, both) in enumerate(active_states):
        demand(
            values[mask | 3] == values[3] + rate * (first + second + both),
            (description, "independence", mask),
        )

    statistics["local_book_certificates"] += 1
    return values


def dot(first, second):
    return sum(value * other for value, other in zip(first, second))


def cone_generators(dimension, restrictions, breaks):
    # A pointed polyhedral cone in the nonnegative orthant intersects
    # sum(x)=1 in a compact polytope. Its vertices come from
    # dimension-1 independent active homogeneous hyperplanes.
    #
    # Include all break hyperplanes of every positive-part expression.
    # Enumeration covers the vertices of every linearity region.
    # The additional hyperplanes need no prescribed sign.
    axes = [
        tuple(int(row == column) for column in range(dimension))
        for row in range(dimension)
    ]
    required = axes + list(restrictions)
    boundaries = list(dict.fromkeys(required + list(breaks)))
    rays = set()

    for selected in itertools.combinations(boundaries, dimension - 1):
        nullspace = sy.Matrix(selected).nullspace()
        if len(nullspace) != 1:
            continue
        vector = nullspace[0]
        scale = math.lcm(
            *(int(value.as_numer_denom()[1]) for value in vector)
        )
        integral = tuple(int(scale * value) for value in vector)
        first_nonzero = next(value for value in integral if value)
        if first_nonzero < 0:
            integral = tuple(-value for value in integral)

        if any(dot(row, integral) < 0 for row in required):
            continue

        divisor = math.gcd(*(abs(value) for value in integral))
        rays.add(tuple(value // divisor for value in integral))

    demand(rays, "empty generating set")
    statistics["cone_rays"] += len(rays)
    return sorted(rays)


def make_shared_residual(rate, remaining_first, gap_function):
    def residual(first, second, both):
        if both:
            return (0, 0, 0, 0)
        first_residual = remaining_first(first, second)
        mutual = gap_function(first, second)
        return (
            first_residual + rate + mutual,
            first_residual,
            rate,
            0,
        )
    return residual


def verify_shared_spine_books():
    # Construction for spine ab and pages cd.
    #
    # Write the nonnegative coverage coefficients as
    # P*r_abc + Q*r_abd + R*r_bc + S*r_bd.
    #
    # In contexts without a completed page, set
    # J_a(i,j) = [x+(1-i)*R+(1-j)*S]_+
    # J_b(i,j) = x
    # J_empty  = J_a + J_b + G(i,j).
    #
    # All residuals vanish once a page is completed.
    #
    # For the second and third summands P=Q=U. Use
    # G(0,0)=x+2U, G(1,0)=G(0,1)=U.
    # From depth two onward use the recurrence
    #
    # G(i,j)=G(i+1,j)+G(i,j+1)+[x-iR-jS]_+
    #
    # with G=0 at depth N. At depth one the same formula is a
    # lower bound. Its right side is exactly the weighted positive
    # deficit of the orientation starting with c or d.
    #
    # The following finite cone checks verify all local ranks
    # permitted by this recurrence, at every possible depth.

    zero_residual = lambda first, second, both: (0, 0, 0, 0)
    check_local(1, zero_residual, description="completed background")

    # At the root use variables
    # x,R,S,U-x,G(2,0),G(1,1),G(0,2).
    # The four inequalities express the two depth-one bounds,
    # with each positive part split into its two affine pieces.
    root_restrictions = [
        (1, 0, 0, 1, -1, -1, 0),
        (1, 0, 0, 1, 0, -1, -1),
        (0, 1, 0, 1, -1, -1, 0),
        (0, 0, 1, 1, 0, -1, -1),
    ]
    root_breaks = [
        (1, -1, 1, 0, 0, 0, 0),
        (1, 1, -1, 0, 0, 0, 0),
    ]
    root_rays = cone_generators(7, root_restrictions, root_breaks)

    for rate, first_cost, second_cost, extra, outer, middle, inner in root_rays:
        allowance = rate + extra
        gaps = {
            (0, 0): rate + 2 * allowance,
            (1, 0): allowance,
            (0, 1): allowance,
            (2, 0): outer,
            (1, 1): middle,
            (0, 2): inner,
        }

        def remaining(first, second):
            return max(
                0,
                rate + (1 - first) * first_cost
                + (1 - second) * second_cost,
            )

        def gap_function(first, second):
            return gaps[first, second]

        residual = make_shared_residual(rate, remaining, gap_function)
        expected = summand(
            rate, (allowance, allowance, first_cost, second_cost)
        )
        check_local(rate, residual, expected, "shared-spine root ray")

    # For a nonempty background without completed pages, write
    # z=x+R+S-w, where w=iR+jS>=0. The independent variables are
    # x,R,S,w. All residual positive-part breakpoints are listed.
    breakpoint_cells = (
        (0, 0), (1, 0), (0, 1),
        (2, 0), (1, 1), (0, 2),
        (2, 1), (1, 2),
    )
    internal_breaks = [
        (1, 1 - first, 1 - second, -1)
        for first, second in breakpoint_cells
    ]
    internal_rays = cone_generators(4, [], internal_breaks)

    # The three grandchildren and an optional depth-one surplus
    # enter linearly and independently. Add their coordinate rays.
    augmented = [
        tuple(ray) + (0, 0, 0, 0) for ray in internal_rays
    ]
    for index in range(4):
        augmented.append(
            (0, 0, 0, 0)
            + tuple(int(index == other) for other in range(4))
        )

    for ray in augmented:
        rate, first_cost, second_cost, used, outer, middle, inner, extra = ray
        origin = rate + first_cost + second_cost - used

        def remaining(first, second):
            return max(0, origin - first * first_cost - second * second_cost)

        child_first = outer + middle + remaining(2, 1)
        child_second = middle + inner + remaining(1, 2)

        gaps = {
            (0, 0): child_first + child_second + remaining(1, 1) + extra,
            (1, 0): child_first,
            (0, 1): child_second,
            (2, 0): outer,
            (1, 1): middle,
            (0, 2): inner,
        }

        def gap_function(first, second):
            return gaps[first, second]

        residual = make_shared_residual(rate, remaining, gap_function)
        check_local(rate, residual, description="shared-spine internal ray")

    # First summand P=R=0, Q=S=delta.
    # Whenever n*x<=delta, use
    #
    # G(i,0)=delta+(1-i)*x, G(i,j)=0 for j>=1.
    #
    # In a two-active-page context with no second-type background,
    # write v=delta-i*x. Necessarily v>=x since i<=N-2.
    # The cone x>=0, delta>=x, v>=x has these three generators.
    for rate, amount, remainder in ((1, 1, 1), (0, 1, 0), (0, 0, 1)):
        def remaining(first, second):
            return max(0, rate + (1 - second) * amount)

        def gap_function(first, second):
            return remainder + (1 - first) * rate if second == 0 else 0

        residual = make_shared_residual(rate, remaining, gap_function)
        check_local(rate, residual, description="first shared-spine ray")

    # Root restriction for generators of delta>=x.
    for rate, amount in ((1, 1), (0, 1)):
        def remaining(first, second):
            return max(0, rate + (1 - second) * amount)

        def gap_function(first, second):
            return amount + (1 - first) * rate if second == 0 else 0

        residual = make_shared_residual(rate, remaining, gap_function)
        expected = summand(rate, (0, amount, 0, amount))
        check_local(rate, residual, expected, "first shared-spine root")

    # Background containing at least one d-only page.
    for second_background in (1, 2):
        def remaining(first, second):
            return int(second_background + second == 1)

        residual = make_shared_residual(
            1, remaining, lambda first, second: 0
        )
        check_local(1, residual, description="first shared-spine upper row")


def permute_mask(mask, images):
    result = 0
    for index, image in enumerate(images):
        if mask & (1 << index):
            result |= image
    return result


def cross_expected(support, amount):
    # Active order is a,c,b,d instead of a,b,c,d.
    result = []
    for mask in range(16):
        original = permute_mask(mask, (a, c, b, d))
        result.append(
            exceptional[original] + amount * coverage(original, support)
        )
    return result


def verify_cross_spine_books():
    # Explicit books for spine ac, pages bd, in three normalized
    # families. The remaining coverage terms can be added separately.
    #
    # Family "triangle": W+r_abd.
    # Family "opposite": W+r_bc.
    # Family "spine": W+n*r_ac, N=n+1.
    #
    # The first two templates saturate at background counts two.
    # Consequently 3**3 background states suffice at arbitrary N.

    for family, support in (("triangle", a | b | d), ("opposite", b | c)):
        for background_first, background_second, background_both in (
            itertools.product(range(3), repeat=3)
        ):
            def residual(first, second, both):
                first += background_first
                second += background_second
                both += background_both

                if both:
                    return (
                        int(both == 1 and first + second == 0),
                        0, 0, 0,
                    )

                if family == "triangle":
                    total = first + second
                    empty = 4 if total == 0 else (2 if total == 1 else 1)
                    first_only = 1
                    second_only = max(0, 2 - first) if second == 0 else 0
                else:
                    first_only = max(0, 2 - first)
                    second_only = int(second == 0)
                    mutual = int(first == 0 and second <= 1)
                    empty = first_only + second_only + mutual

                return empty, first_only, second_only, 0

            expected = None
            if background_first + background_second + background_both == 0:
                expected = cross_expected(support, 1)
            check_local(1, residual, expected, "cross-spine " + family)

    # In the third template put
    # J_empty=[N+2-i-j-2t]_+,
    # J_a=1(t=0), J_c=1(t=0 and j=0).
    #
    # Two active pages consume at most four label occurrences.
    # In a background with no completed page the remaining budget
    # is >=4. With a completed page it can be any integer.
    # Values <=0 coincide, and values >=4 are affine.
    def spine_residual(remaining, completed, has_second):
        def residual(first, second, both):
            empty = max(0, remaining - first - second - 2 * both)
            first_only = int(not completed and both == 0)
            second_only = int(
                not completed and both == 0
                and not has_second and second == 0
            )
            return empty, first_only, second_only, 0
        return residual

    for completed in (False, True):
        for has_second in (False, True):
            candidates = range(5) if completed else (4,)
            for remaining in candidates:
                check_local(
                    1,
                    spine_residual(remaining, completed, has_second),
                    description="cross-spine variable budget",
                )

            base = local_values(1, spine_residual(4, completed, has_second))
            next_table = local_values(
                1, spine_residual(5, completed, has_second)
            )
            slope = [
                higher - lower for higher, lower in zip(next_table, base)
            ]
            polymatroid(slope, "cross-spine affine tail")

    for cap in (1, 2):
        check_local(
            1,
            spine_residual(cap + 3, False, False),
            cross_expected(a | c, cap),
            "cross-spine one-page restriction",
        )

    # Identify a permitted template for every mixed spine of every
    # summand. Swapping within {a,b} and within {c,d} preserves W.
    # In the first component both available coverage coefficients
    # are delta>=n*x. In the other components each triple support
    # has coefficient budget>=x.
    for index in range(3):
        for spine_first in (a, b):
            for spine_second in (c, d):
                other_first = a | b
                other_first ^= spine_first
                other_second = c | d
                other_second ^= spine_second
                images = (spine_first, other_first, spine_second, other_second)

                for mask in range(16):
                    demand(
                        exceptional[mask] == exceptional[permute_mask(mask, images)],
                        "permutation invariance",
                    )

                choices = (
                    (spine_first | other_first | other_second, "ordinary"),
                    (other_first | spine_second, "ordinary"),
                    (spine_first | spine_second, "multiple"),
                )

                available = dict(zip(supports, weights[index]))
                found = False
                for support, requirement in choices:
                    amount = available.get(support, 0)
                    if index == 0 and amount == delta:
                        found = True
                    if index != 0 and requirement == "ordinary" and amount == budget:
                        found = True
                demand(found, ("missing mixed-spine template", index, images))

    # Every triple and the pair cd span each of the three
    # four-label summands. Parallel copies therefore give a book.
    for mask in range(16):
        if mask.bit_count() >= 3 or mask == (c | d):
            demand(exceptional[mask] == exceptional[15], "spanning spine")
            for support in supports:
                demand(coverage(mask, support) == 1, "coverage spanning spine")

    # Empty spine uses direct sums. For a singleton spine v, a
    # general extension formula for an arbitrary polymatroid h is
    # the following, with page subsets T_i outside the spine.
    #
    #   F0 = sum h(T_i)
    #   F1 = sum h(T_i union v) - (N-1)*h(v)
    #
    # With v present take F1. Otherwise take min(F0,F1).
    # On the enlarged ground set the function before minimization
    # is the sum of the page ranks minus a modular singleton term.
    # It is submodular and monotone off v. Minimizing over optional
    # inclusion of v preserves submodularity by union/intersection
    # of minimizing sets. Monotonicity in v follows from the minimum.
    #
    # For one occupied page, F1=h(T union v)>=h(T)=F0.
    # With v present the displayed sum is precisely independence.
    #
    # Finally a subspace rank admits a book on every spine by
    # retaining its shared span and using independent copies of a
    # complementary space. Pulling a book back through a union map
    # preserves the page restrictions and the independence equation.
    # Nonnegative sums of books preserve both as well.


def evaluate_table(table, substitutions):
    return [
        sy.cancel(sy.sympify(value).subs(substitutions))
        for value in table
    ]


def direct_shared_book(rate, support_weights, page_count, first_component):
    # Direct construction at actual rational parameters. The whole
    # dynamic program is evaluated, independently of the cone proof.
    principal_support, opposite_support, first_cost, second_cost = (
        support_weights
    )

    @lru_cache(None)
    def tail(first, second):
        if first + second >= page_count:
            return sy.Integer(0)
        return (
            max(0, rate - first * first_cost - second * second_cost)
            + tail(first + 1, second)
            + tail(first, second + 1)
        )

    demand(tail(1, 0) <= opposite_support, "direct c-oriented deficit")
    demand(tail(0, 1) <= principal_support, "direct d-oriented deficit")

    def mutual(first, second):
        if first_component:
            return (
                opposite_support + (1 - first) * rate
                if second == 0 else 0
            )
        if first + second == 0:
            return rate + principal_support + opposite_support
        if first + second == 1:
            return opposite_support if first else principal_support
        return tail(first, second)

    for background_first in range(page_count - 1):
        for background_second in range(page_count - 1 - background_first):
            def remaining(first, second):
                return max(
                    0,
                    rate
                    + (1 - first - background_first) * first_cost
                    + (1 - second - background_second) * second_cost,
                )

            def gap_function(first, second):
                return mutual(
                    first + background_first,
                    second + background_second,
                )

            residual = make_shared_residual(rate, remaining, gap_function)
            expected = None
            if background_first == 0 and background_second == 0:
                expected = summand(rate, support_weights)

            check_local(rate, residual, expected, "direct rational book")
            statistics["direct_book_contexts"] += 1


def cell_deficits(values, cap):
    gap, principal, first_cross, second_cross, other_sum = values
    first_sum = first_cross + second_cross
    positive = []

    for diagonal in range(cap):
        for first in range(diagonal + 1):
            second = diagonal - first
            weight = math.comb(diagonal, first)
            contribution = weight * (
                -gap - (first + 1) * first_sum - second * other_sum
            )
            if contribution > 0:
                positive.append((first, second, contribution))
    return positive


def check_cutoff(integer, claimed_pages, direct_books=False):
    substitutions, height = parameters_for(integer)
    original = evaluate_table(reference, substitutions)
    polymatroid(original, "reference m=%d" % integer)
    demand(original[31] == 17, "numerical total rank")

    endpoint = original.copy()
    for mask in (charged, free_left, free_right):
        endpoint[mask] -= delta
    polymatroid(endpoint, "limiting witness m=%d" % integer)

    first_values = tuple_data(endpoint, X, left, C, D, right)
    second_values = tuple_data(endpoint, X, right, C, D, left)
    reversed_values = tuple_data(endpoint, X, right, D, C, left)

    demand(first_values[0] == 0, "limiting first gap")
    demand(second_values[0] == -substitutions[tau], "limiting second gap")

    first_sum = second_values[2] + second_values[3]
    reverse_sum = second_values[4]
    demand(first_sum > 0 and reverse_sum >= first_sum, "positive thresholds")

    # Beyond this diagonal every threshold is at least the
    # magnitude of the gap, proving that the scan is exhaustive.
    stop = int(sy.ceiling(-second_values[0] / first_sum))
    positives = cell_deficits(second_values, stop)
    reversed_positives = cell_deficits(reversed_values, stop)

    demand(positives, "missing positive cells")
    demand(
        sum(value for _, _, value in positives) == second_values[1],
        "limiting shape equality",
    )
    demand(
        sum(value for _, _, value in reversed_positives) <= reversed_values[1],
        "reverse limiting shape bound",
    )
    demand(
        -second_values[0] <= stop * min(first_sum, reverse_sum),
        "finite support certificate",
    )

    positive_positions = {(first, second) for first, second, _ in positives}
    expected_positions = (
        {(first, 0) for first in range(integer)}
        | {(first, 1) for first in range(height)}
    )
    demand(positive_positions == expected_positions, "positive cell support")

    # A cap is exact exactly when it has collected the entire
    # positive deficit. Every one of these cells has positive weight.
    computed_cap = max(first + second + 1 for first, second in positive_positions)
    computed_pages = computed_cap + 1

    # Construct an explicit strict upper witness at the largest
    # preceding cap. Its restrictions work at every earlier cap.
    epsilon = substitutions[alpha] / (2 ** integer)
    strict_motion = delta - epsilon
    strict = original.copy()

    for mask in (charged, free_left, free_right):
        strict[mask] -= strict_motion

    polymatroid(strict, "strict preceding witness")
    demand(abs(strict[charged] - original[charged]) < delta, "strict cost")

    preceding = computed_cap - 1
    for label, other in ((left, right), (right, left)):
        for third, fourth in ((C, D), (D, C)):
            values = tuple_data(strict, X, label, third, fourth, other)
            positive = cell_deficits(values, preceding)
            demand(
                sum(value for _, _, value in positive) <= values[1],
                ("preceding shape feasibility", integer, label, third),
            )

            for order in range(1, preceding + 1):
                for distinguished in (values[2], values[3]):
                    correction = (
                        distinguished
                        + triangular(order) * (sum(values[1:4]) - distinguished)
                    )
                    demand(
                        order * values[0] + correction >= 0,
                        ("preceding cross feasibility", integer, order),
                    )

    if direct_books:
        for cap, displacement in (
            (computed_cap, delta),
            (preceding, strict_motion),
        ):
            assignment = dict(substitutions)
            assignment[motion] = displacement

            for index in range(3):
                rate = sy.cancel(path_amounts[index].subs(assignment))
                evaluated_weights = tuple(
                    sy.cancel(sy.sympify(value).subs(assignment))
                    for value in weights[index]
                )
                direct_shared_book(
                    rate, evaluated_weights, cap + 1, index == 0
                )

    return claimed_pages == computed_pages, {
        "parameter": integer,
        "height": height,
        "cap": computed_cap,
        "pages": computed_pages,
        "positive_cells": len(positive_positions),
        "limiting_deficit": str(sum(v for _, _, v in positives)),
        "strict_preceding_cost": str(strict_motion),
    }


def moments(cells):
    mass = 0
    first_moment = 0
    second_moment = 0
    for first, second in cells:
        weight = math.comb(first + second, first)
        mass += weight
        first_moment += weight * (first + 1)
        second_moment += weight * second
    return mass, first_moment, second_moment


def full_triangle(size):
    return {
        (first, diagonal - first)
        for diagonal in range(size)
        for first in range(diagonal + 1)
    }


def shape_required_cost(values, shape_moments):
    gap, principal, cross_first, cross_second, reverse_sum = values
    mass, first_moment, second_moment = shape_moments
    return sy.cancel(
        -(
            mass * gap + principal
            + first_moment * (cross_first + cross_second)
            + second_moment * reverse_sum
        ) / sy.Integer(mass)
    )


def named_five_cell_example():
    substitutions, height = parameters_for(3)
    demand(height == 2, "five-cell height")
    demand(
        (substitutions[tau], substitutions[alpha], substitutions[beta])
        == (Rat(1, 3), Rat(1, 12), Rat(5, 36)),
        "five-cell parameters",
    )

    original = evaluate_table(reference, substitutions)
    designated = [
        tuple_data(original, X, label, third, fourth, other)
        for label, other in ((left, right), (right, left))
        for third, fourth in ((C, D), (D, C))
    ]

    full = full_triangle(3)
    five = full - {(0, 2)}
    five_moments = moments(five)
    full_moments = moments(full)

    demand(five_moments == (6, 11, 3), "five-cell moment triple")
    demand(full_moments == (7, 12, 5), "full third triangle moments")

    endpoint = original.copy()
    for mask in (charged, free_left, free_right):
        endpoint[mask] -= delta

    values = tuple_data(endpoint, X, right, C, D, left)
    signed = {}
    for first, second in full:
        signed[first, second] = (
            36 * math.comb(first + second, first)
            * (
                -values[0]
                - (first + 1) * (values[2] + values[3])
                - second * values[4]
            )
        )
    demand(
        signed == {
            (0, 0): 9, (1, 0): 6, (2, 0): 3,
            (0, 1): 4, (1, 1): 2, (0, 2): -1,
        },
        ("signed contribution mismatch", signed),
    )

    # Compute the optimum using the actual lower rows of the
    # unrestricted competitor. The same displacement path attains
    # their maximum by the grouping and component certificates.
    order_bounds = [sy.Integer(0)]
    triangle_bounds = [sy.Integer(0)]

    for current in designated:
        gap = current[0]
        total = sum(current[1:4])
        for order in range(1, 4):
            for distinguished in current[1:4]:
                correction = (
                    distinguished + triangular(order) * (total - distinguished)
                )
                order_bounds.append(
                    sy.cancel(-(order * gap + correction) / sy.Integer(order))
                )

        for size in range(1, 4):
            triangle_bounds.append(
                shape_required_cost(current, moments(full_triangle(size)))
            )

    triangle_cost = max(order_bounds + triangle_bounds)
    five_cost = max(
        triangle_cost,
        *(shape_required_cost(current, five_moments) for current in designated),
    )

    # Prove exhaustiveness over every larger full triangle.
    # Diagonal j has total weight 2**j. Its weighted mean threshold
    # is A+j*(A+B)/2. This is nondecreasing in j.
    # At the computed cost check the first omitted diagonal j=3.
    for current in designated:
        gap = current[0]
        first_sum = current[2] + current[3]
        second_sum = current[4]
        demand(first_sum >= 0 and second_sum >= 0, "diagonal monotonicity")
        mean_slack = (
            gap + triangle_cost + first_sum
            + Rat(3, 2) * (first_sum + second_sum)
        )
        demand(mean_slack >= 0, "infinite full-triangle tail")

    demand(
        tuple(
            sy.cancel(
                -designated[2][0]
                - shape_required_cost(
                    designated[2], moments(full_triangle(size))
                )
            )
            for size in range(1, 4)
        ) == (Rat(3, 4), Rat(41, 108), Rat(85, 252)),
        "first three second-component triangle bounds",
    )

    demand(triangle_cost == Rat(41, 252), "all full triangles optimum")
    demand(five_cost == Rat(42, 252), "five-cell optimum")
    demand(
        shape_required_cost(designated[2], five_moments) == delta,
        "single decisive placement",
    )

    return {
        "five_cell_moments": five_moments,
        "triangle_moments": full_moments,
        "all_full_triangles_and_orders_through_three": str(triangle_cost),
        "with_five_cell_row": str(five_cost),
        "difference": str(five_cost - triangle_cost),
    }


def verify_infinite_example():
    substitutions = {tau: 0, alpha: delta, beta: delta}
    original = evaluate_table(reference, substitutions)
    polymatroid(original, "infinite parameter reference")
    demand(original[31] == 17, "infinite parameter total rank")

    endpoint = original.copy()
    for mask in (charged, free_left, free_right):
        endpoint[mask] -= delta
    polymatroid(endpoint, "infinite parameter limiting witness")

    observed = {}
    for cap in (1, 2, 3, 4, 8, 16, 32, 64, 127):
        displacement = delta * (1 - Rat(1, cap))
        concrete = original.copy()
        for mask in (charged, free_left, free_right):
            concrete[mask] -= displacement

        polymatroid(concrete, "infinite parameter finite-cap witness")
        demand(displacement < delta, "strict finite cost")
        observed[str(cap)] = str(displacement)

        values = tuple_data(concrete, X, left, C, D, right)
        demand(
            cap * values[0] + values[1]
            + triangular(cap) * (values[2] + values[3]) == 0,
            "tight horizontal row",
        )

        for third, fourth in ((C, D), (D, C)):
            values = tuple_data(concrete, X, right, third, fourth, left)
            demand(
                -values[0] <= values[2] + values[3],
                "zero second-component shape deficit",
            )

    return observed


def main():
    control = "ACCEPTED"
    numbers = {}
    try:
        # Negative control. Only the claimed first page count is
        # shifted. The reference, construction, exhaustive deficit
        # check and strict preceding-cap test are unchanged.
        accepted, corrupted = check_cutoff(3, 5)
        control = "ACCEPTED" if accepted else "REJECTED"
        numbers["control_claimed_pages"] = 5
        numbers["control_computed_pages"] = corrupted["pages"]
        demand(not accepted, "shifted cutoff accepted")

        corrections = verify_rank_construction()
        verify_order_and_shape_certificates(corrections)
        verify_parameter_family()
        verify_extension_lower_identity()
        verify_shared_spine_books()
        verify_cross_spine_books()

        samples = []
        for integer in range(2, 65):
            accepted, details = check_cutoff(
                integer, integer + 1, direct_books=(integer <= 8)
            )
            demand(
                accepted,
                ("incorrect first page count", integer, details["pages"]),
            )
            samples.append(details)

        named = named_five_cell_example()
        infinite = verify_infinite_example()

        numbers["fixed_nonempty_coordinates"] = sum(
            mask not in (charged, free_left, free_right)
            for mask in range(1, 32)
        )
        numbers["total_rank"] = str(reference[31])
        numbers["finite_parameters_instantiated"] = len(samples)
        numbers["first_instantiation"] = samples[0]
        numbers["third_parameter"] = samples[1]
        numbers["last_instantiation"] = samples[-1]
        numbers["five_cell_example"] = named
        numbers["infinite_parameter_finite_costs"] = infinite
        numbers["limiting_cost"] = str(
            sum(
                value for _, _, value in cell_deficits(
                    tuple_data(
                        evaluate_table(
                            path_table,
                            dict(parameters_for(3)[0], motion=delta),
                        ),
                        X, right, C, D, left
                    ),
                    3,
                )
            ) - half
        )
        demand(numbers["limiting_cost"] == str(delta), "limiting cost")
        numbers["verification_counts"] = dict(statistics)

        result = {
            "result": "HOLDS",
            "checked": (
                "Exact five-label construction and unrestricted-competitor "
                "lower rows. Exhaustive grouped gap scans. Symbolic "
                "all-integer parameter, order and shape certificates. "
                "Independent book lower identity and explicit upper "
                "extension templates checked on rational cone generators "
                "and all local elemental squares. Direct rational cutoff "
                "checks for m=2 through 64, the infinite-parameter "
                "family, and the five-cell versus all-triangles example."
            ),
            "not_checked": (
                "The separate four-label minimum-ground-set converse, "
                "graph projection, Lean development, and appendix results "
                "outside the quoted five-label claim."
            ),
            "control": control,
            "numbers": json.dumps(numbers, sort_keys=True),
        }

    except CheckFailure as error:
        numbers["verification_counts"] = dict(statistics)
        numbers["failed_check"] = str(error)
        result = {
            "result": "FAILS",
            "checked": (
                "Exact certificate and instance verification stopped "
                "at the reported mismatch."
            ),
            "not_checked": (
                "Checks following the reported failure. A failing "
                "auxiliary extension certificate is identified separately "
                "from a numerical mismatch in the claimed optimum."
            ),
            "control": control,
            "numbers": json.dumps(numbers, sort_keys=True),
        }

    print(json.dumps(result, ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
