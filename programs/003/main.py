import itertools
import json
import math
import sys
import time
import numpy as np
from pysat.solvers import Solver


# ============================================================================
# 1. Concrete definitions of Q_2 and Q_3 from Eq. (1)
# ============================================================================

def build_Q(N: int, r: int):
    """Return (Q_dict, raw_terms) for Q_r on N >= 6 parties (labels 1..N; O omitted)."""
    assert N >= 6 and r in (2, 3)
    k = N - 6
    a_list = [7 + r * t for t in range(N) if 7 + r * t <= N]
    b_list = [8 + r * t for t in range(N) if 8 + r * t <= N]
    c_list = [9 + 3 * t for t in range(N) if 9 + 3 * t <= N] if r == 3 else []

    def U(t):
        return frozenset(a_list[t:])

    def V(t):
        return frozenset(b_list[:t])

    def D(t):
        return frozenset(c_list[t:])

    def P_set(t):
        return frozenset({2}) | V(t)

    def Z(t):
        return frozenset({5, 6}) | U(t) | D(t)

    A = frozenset({1}) | U(0)
    B = frozenset({2}) | V(k)
    C = frozenset({3}) | D(0)
    Z0 = Z(0)

    raw = []
    # L0
    for i in (1, 2, 3, 4):
        raw.append((1, frozenset({i}) | Z0))
    raw.append((1, C | frozenset({4})))
    raw.append((2, A | B | frozenset({5})))
    raw.append((1, A | B | C | frozenset({6})))
    raw.append((1, A | B | frozenset({4, 6})))
    raw.append((1, A | C | frozenset({4, 6})))
    raw.append((1, B | C | frozenset({4, 6})))
    # -R0
    raw.append((-2, Z0))
    raw.append((-1, A))
    raw.append((-1, B))
    raw.append((-1, C))
    raw.append((-1, frozenset({4})))
    raw.append((-1, A | frozenset({5})))
    raw.append((-1, B | frozenset({5})))
    raw.append((-1, A | B | frozenset({6})))
    raw.append((-2, C | frozenset({4, 6})))
    raw.append((-1, A | B | C | frozenset({4, 6})))
    raw.append((-1, A | B | C | frozenset({5, 6})))
    raw.append((-1, A | B | frozenset({4, 5, 6})))
    # a_t steps
    for t in range(len(a_list)):
        raw.append((1, frozenset({5, 6, 4}) | U(t + 1) | P_set(t) | C))
        raw.append((-1, frozenset({5, 6, 4}) | U(t) | P_set(t) | C))
    # b_t steps
    for t in range(len(b_list)):
        raw.append((1, Z(t + 1) | P_set(t + 1)))
        raw.append((-1, Z(t + 1) | P_set(t)))
    # c_t steps
    for t in range(len(c_list)):
        raw.append((1, frozenset({5, 6, 4}) | A | P_set(t) | D(t + 1)))
        raw.append((-1, frozenset({5, 6, 4}) | A | P_set(t) | D(t)))

    Q = {}
    for coeff, s in raw:
        Q[s] = Q.get(s, 0) + coeff
    Q = {s: c for s, c in Q.items() if c != 0}
    return Q, raw


def eval_Q_on_star(Q_dict, weights_dict):
    """Evaluate Q on star entropy S_w with weights_dict mapping label (1..N or 'O') -> int."""
    total_w = sum(weights_dict.values())
    val = 0
    for s, coeff in Q_dict.items():
        ws = sum(weights_dict.get(x, 0) for x in s)
        val += coeff * (ws if ws <= total_w - ws else total_w - ws)
    return val


def eval_Q_on_W(Q_dict, M_set):
    """Evaluate Q on parity function W_M (M_set subset of {1..N, 'O'} of even size)."""
    val = 0
    for s, coeff in Q_dict.items():
        if len(s & M_set) & 1:
            val += coeff
    return val


# ============================================================================
# 2. K_{2,4} contraction tables (validity on all graphs for ALL N >= 6)
# ============================================================================

P0, P1, Q1, Q2, Q3, Q4 = 0, 1, 2, 3, 4, 5


def phi_k24(s1: int, s2: int) -> int:
    if s1 == s2:
        return 0
    return 2 if (s1 < 2) == (s2 < 2) else 1


def pick_solver_name() -> str:
    for name in ("cadical195", "cadical153", "cadical103", "glucose42", "glucose4", "minisat22"):
        try:
            with Solver(name=name) as s:
                s.add_clause([1])
                if s.solve():
                    return name
        except Exception:
            continue
    raise RuntimeError("No working PySAT solver found")


def add_atmost(cnf, lits, k, new_var):
    """Encode sum(lits) <= k into CNF."""
    n = len(lits)
    if k >= n:
        return
    if k < 0:
        cnf.append([])
        return
    if k == 0:
        for x in lits:
            cnf.append([-x])
        return
    if k == 1:
        for i in range(n):
            for j in range(i + 1, n):
                cnf.append([-lits[i], -lits[j]])
        return
    # Sinz sequential counter for k >= 2
    s = [[new_var() for _ in range(k)] for _ in range(n - 1)]
    cnf.append([-lits[0], s[0][0]])
    for j in range(1, k):
        cnf.append([-s[0][j]])
    for i in range(1, n - 1):
        cnf.append([-lits[i], s[i][0]])
        cnf.append([-s[i - 1][0], s[i][0]])
        for j in range(1, k):
            cnf.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
            cnf.append([-s[i - 1][j], s[i][j]])
        cnf.append([-lits[i], -s[i - 1][k - 1]])
    cnf.append([-lits[n - 1], -s[n - 2][k - 1]])


def build_and_verify_initializer():
    """Explicit 16-entry initializer: {0,1}^4 -> V(K_{2,4}) x {0,1}^2."""
    table = {}
    for u in range(16):
        wt = u.bit_count()
        if wt == 0:
            table[u] = (P0, 0)
        elif wt == 1:
            bit = (u & -u).bit_length() - 1
            table[u] = (Q1 + bit, 0)
        elif wt == 2:
            table[u] = (P1, 0)
        elif wt == 3:
            table[u] = (P1, 1)  # (1, 0)
        else:
            table[u] = (P1, 3)  # (1, 1)

    ok = verify_initializer_table(table)
    return table, ok


def verify_initializer_table(table) -> bool:
    if len(table) != 16:
        return False
    # Check boundary assignments: O/b=0000->(P0,00), 1..4=e_i->(Q_i,00), 5/6/a/c=1111->(P1,11)
    expected = {0: (P0, 0), 1: (Q1, 0), 2: (Q2, 0), 4: (Q3, 0), 8: (Q4, 0), 15: (P1, 3)}
    for u, tv in expected.items():
        if table.get(u) != tv:
            return False
    for u1 in range(16):
        t1, v1 = table[u1]
        for u2 in range(u1 + 1, 16):
            t2, v2 = table[u2]
            if (v1 ^ v2).bit_count() + phi_k24(t1, t2) > (u1 ^ u2).bit_count():
                return False
    return True


def step_boundaries(r: int):
    """Boundary transitions (s, u) -> (t, v) for step map (r=2 or r=3)."""
    if r == 2:
        # u = (u_a, u_b) packed as u_a + 2*u_b
        return {
            (Q1, 0b00): (Q1, 0b00),  # party 1, past a
            (Q2, 0b11): (Q2, 0b11),  # party 2, past b
            (Q3, 0b01): (Q3, 0b01),  # party 3 (u_a=1, u_b=0)
            (Q4, 0b01): (Q4, 0b01),  # party 4 (u_a=1, u_b=0)
            (P1, 0b11): (P1, 0b11),  # 5, 6, future a
            (P0, 0b00): (P0, 0b00),  # O, future b
            (P1, 0b00): (Q1, 0b01),  # current a_t: u=(0,0) -> v=(1,0)
            (P0, 0b10): (Q2, 0b00),  # current b_t: u=(0,1) -> v=(0,0)
        }
    else:
        # u = (u_a, u_b, u_c) packed as u_a + 2*u_b + 4*u_c
        return {
            (Q1, 0b100): (Q1, 0b100),  # party 1, past a: (0,0,1)->(0,0,1)
            (Q2, 0b111): (Q2, 0b111),  # party 2, past b: (1,1,1)->(1,1,1)
            (Q3, 0b001): (Q3, 0b001),  # party 3, past c: (1,0,0)->(1,0,0)
            (Q4, 0b101): (Q4, 0b101),  # party 4: (1,0,1)->(1,0,1)
            (P1, 0b111): (P1, 0b111),  # 5, 6, future a, future c
            (P0, 0b000): (P0, 0b000),  # O, future b
            (P1, 0b100): (Q1, 0b101),  # current a_t: (0,0,1)->(1,0,1)
            (P0, 0b010): (Q2, 0b000),  # current b_t: (0,1,0)->(0,0,0)
            (P1, 0b001): (Q3, 0b101),  # current c_t: (1,0,0)->(1,0,1)
        }


def solve_step_table(r: int, solver_name: str):
    """Synthesize a K_{2,4} step contraction table for r in {2, 3} via SAT."""
    bounds = step_boundaries(r)
    n_u = 1 << r
    verts = [(s, u) for s in range(6) for u in range(n_u)]
    v_idx = {v: i for i, v in enumerate(verts)}
    nv = len(verts)

    var_count = [0]

    def new_var():
        var_count[0] += 1
        return var_count[0]

    st = [[new_var() for _ in range(6)] for _ in range(nv)]
    part = [new_var() for _ in range(nv)]
    out = [[new_var() for _ in range(r)] for _ in range(nv)]
    cnf = []

    for i in range(nv):
        # Exactly one outgoing state
        cnf.append(st[i][:])
        for a in range(6):
            for b in range(a + 1, 6):
                cnf.append([-st[i][a], -st[i][b]])
        # part[i] = 1 iff state in {Q1..Q4}
        cnf.append([-st[i][0], -part[i]])
        cnf.append([-st[i][1], -part[i]])
        for a in range(2, 6):
            cnf.append([-st[i][a], part[i]])

    # Fix boundary entries
    for (s, u), (t, v) in bounds.items():
        i = v_idx[(s, u)]
        cnf.append([st[i][t]])
        for j in range(r):
            bit = (v >> j) & 1
            cnf.append([out[i][j] if bit else -out[i][j]])

    # Weight-1 edges of K_{2,4} x Q_r
    edges = []
    for u in range(n_u):
        for s1 in (0, 1):
            for s2 in (2, 3, 4, 5):
                edges.append((v_idx[(s1, u)], v_idx[(s2, u)]))
    for s in range(6):
        for u in range(n_u):
            for b in range(r):
                if not ((u >> b) & 1):
                    edges.append((v_idx[(s, u)], v_idx[(s, u | (1 << b))]))

    same_part_pairs = [(0, 1), (1, 0)] + [(a, b) for a in range(2, 6) for b in range(2, 6) if a != b]
    for i, j in edges:
        # Forbid phi(t(i), t(j)) == 2
        for a, b in same_part_pairs:
            cnf.append([-st[i][a], -st[j][b]])
        # (part[i] ^ part[j]) + sum_b (out[i][b] ^ out[j][b]) <= 1
        d_lits = []
        dp = new_var()
        cnf.append([-part[i], part[j], dp])
        cnf.append([part[i], -part[j], dp])
        d_lits.append(dp)
        for b in range(r):
            db = new_var()
            cnf.append([-out[i][b], out[j][b], db])
            cnf.append([out[i][b], -out[j][b], db])
            d_lits.append(db)
        add_atmost(cnf, d_lits, 1, new_var)

    with Solver(name=solver_name, bootstrap_with=cnf) as solver:
        if not solver.solve():
            return None
        model = set(solver.get_model())

    table = {}
    for (s, u), i in v_idx.items():
        t_vals = [a for a in range(6) if st[i][a] in model]
        assert len(t_vals) == 1
        v_bits = sum((1 << b) for b in range(r) if out[i][b] in model)
        table[(s, u)] = (t_vals[0], v_bits)
    return table


def verify_step_table(table, r: int) -> bool:
    if table is None or len(table) != 6 * (1 << r):
        return False
    bounds = step_boundaries(r)
    for k_in, expected in bounds.items():
        if table.get(k_in) != expected:
            return False
    keys = list(table.keys())
    for i in range(len(keys)):
        s1, u1 = keys[i]
        t1, v1 = table[keys[i]]
        for j in range(i + 1, len(keys)):
            s2, u2 = keys[j]
            t2, v2 = table[keys[j]]
            lhs = (v1 ^ v2).bit_count() + phi_k24(t1, t2)
            rhs = (u1 ^ u2).bit_count() + phi_k24(s1, s2)
            if lhs > rhs:
                return False
    return True


def cap_boundaries():
    """7 boundary points (s, u) -> v (12-bit int) for the cap map.
    Input bits (u): 0=C4(wt1), 1=AB5(wt2), 2=ABC6(wt1), 3=AB46(wt1), 4=AC46(wt1), 5=BC46(wt1).
    Output bits (v): 0=A, 1=B, 2=C, 3=4, 4=A5, 5=B5, 6=AB6, 7=C46, 8=C46, 9=ABC46, 10=ABC56, 11=AB456.
    """
    def pack(bits):
        return sum((b << i) for i, b in enumerate(bits))

    return {
        (Q1, pack((0, 1, 1, 1, 1, 0))): pack((1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1)),  # A
        (Q2, pack((0, 1, 1, 1, 0, 1))): pack((0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1)),  # B
        (Q3, pack((1, 0, 1, 0, 1, 1))): pack((0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0)),  # C
        (Q4, pack((1, 0, 0, 1, 1, 1))): pack((0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1)),  # 4
        (P1, pack((0, 1, 0, 0, 0, 0))): pack((0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1)),  # 5
        (P1, pack((0, 0, 1, 1, 1, 1))): pack((0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1)),  # 6
        (P0, pack((0, 0, 0, 0, 0, 0))): pack((0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)),  # O
    }


def cap_dist(x, y) -> int:
    s1, u1 = x
    s2, u2 = y
    diff = u1 ^ u2
    # bit 1 has weight 2, all other bits have weight 1
    return phi_k24(s1, s2) + diff.bit_count() + ((diff >> 1) & 1)


def _solve_cap_cnf(solver_name: str, use_symmetry: bool, conf_limit=None):
    bounds = cap_boundaries()
    b_list = list(bounds.items())
    # Verify all 21 boundary pairs are tight
    for i in range(len(b_list)):
        for j in range(i + 1, len(b_list)):
            x1, v1 = b_list[i]
            x2, v2 = b_list[j]
            assert (v1 ^ v2).bit_count() == cap_dist(x1, x2)

    verts = [(s, u) for s in range(6) for u in range(64)]
    v_idx = {v: i for i, v in enumerate(verts)}
    nv = len(verts)

    # Sound shortest-path interval propagation from all 21 tight boundary pairs
    fixed = [[None] * 12 for _ in range(nv)]
    for x, v in b_list:
        i = v_idx[x]
        for bit in range(12):
            fixed[i][bit] = (v >> bit) & 1

    for i, x in enumerate(verts):
        for a in range(len(b_list)):
            b1, v1 = b_list[a]
            d1 = cap_dist(b1, x)
            for b in range(a + 1, len(b_list)):
                b2, v2 = b_list[b]
                if d1 + cap_dist(x, b2) == cap_dist(b1, b2):
                    same = ~(v1 ^ v2)
                    for bit in range(12):
                        if (same >> bit) & 1:
                            val = (v1 >> bit) & 1
                            if fixed[i][bit] is not None and fixed[i][bit] != val:
                                return None
                            fixed[i][bit] = val

    var_count = [0]

    def new_var():
        var_count[0] += 1
        return var_count[0]

    vvar = [[new_var() for _ in range(12)] for _ in range(nv)]
    cnf = []

    for i in range(nv):
        for bit in range(12):
            if fixed[i][bit] is not None:
                cnf.append([vvar[i][bit] if fixed[i][bit] else -vvar[i][bit]])

    # Direct boundary distance constraints for small distances (d <= 3)
    for i, x in enumerate(verts):
        for bx, bv in b_list:
            d = cap_dist(x, bx)
            if 1 <= d <= 3:
                rem = d
                dlits = []
                for bit in range(12):
                    bval = (bv >> bit) & 1
                    fx = fixed[i][bit]
                    if fx is not None:
                        if fx != bval:
                            rem -= 1
                    else:
                        dlits.append(vvar[i][bit] if bval == 0 else -vvar[i][bit])
                add_atmost(cnf, dlits, rem, new_var)

    def add_hamming_le(i, j, bound):
        rem = bound
        dlits = []
        for bit in range(12):
            fx, fy = fixed[i][bit], fixed[j][bit]
            if fx is not None and fy is not None:
                if fx != fy:
                    rem -= 1
            elif fx is not None:
                dlits.append(vvar[j][bit] if fx == 0 else -vvar[j][bit])
            elif fy is not None:
                dlits.append(vvar[i][bit] if fy == 0 else -vvar[i][bit])
            else:
                d = new_var()
                vx, vy = vvar[i][bit], vvar[j][bit]
                cnf.append([-vx, vy, d])
                cnf.append([vx, -vy, d])
                dlits.append(d)
        add_atmost(cnf, dlits, rem, new_var)

    # Edges of K_{2,4} x Q_6^{wt}
    for u in range(64):
        for s1 in (0, 1):
            for s2 in (2, 3, 4, 5):
                add_hamming_le(v_idx[(s1, u)], v_idx[(s2, u)], 1)
    for s in range(6):
        for u in range(64):
            for bit in range(6):
                if not ((u >> bit) & 1):
                    w = 2 if bit == 1 else 1
                    add_hamming_le(v_idx[(s, u)], v_idx[(s, u | (1 << bit))], w)

    if use_symmetry:
        # sigma_AB: Q1<->Q2, u4<->u5, v0<->v1, v4<->v5
        st_ab = (0, 1, 3, 2, 4, 5)
        out_ab = (1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11)
        # sigma_C4: Q3<->Q4, u2<->u3, v2<->v3, v10<->v11
        st_c4 = (0, 1, 2, 3, 5, 4)
        out_c4 = (0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 11, 10)

        def swap_bits(u, b1, b2):
            v1 = (u >> b1) & 1
            v2 = (u >> b2) & 1
            if v1 != v2:
                u ^= (1 << b1) | (1 << b2)
            return u

        for s, u in verts:
            i = v_idx[(s, u)]
            j_ab = v_idx[(st_ab[s], swap_bits(u, 4, 5))]
            if i <= j_ab:
                for bit in range(12):
                    a, b = vvar[i][bit], vvar[j_ab][out_ab[bit]]
                    if a != b:
                        cnf.append([-a, b])
                        cnf.append([a, -b])
            j_c4 = v_idx[(st_c4[s], swap_bits(u, 2, 3))]
            if i <= j_c4:
                for bit in range(12):
                    a, b = vvar[i][bit], vvar[j_c4][out_c4[bit]]
                    if a != b:
                        cnf.append([-a, b])
                        cnf.append([a, -b])

    with Solver(name=solver_name, bootstrap_with=cnf) as solver:
        if conf_limit is not None:
            try:
                solver.conf_budget(conf_limit)
                res = solver.solve_limited()
            except NotImplementedError:
                res = solver.solve()
        else:
            res = solver.solve()
        if res is not True:
            return None
        model = set(solver.get_model())

    table = {}
    for (s, u), i in v_idx.items():
        table[(s, u)] = sum((1 << bit) for bit in range(12) if vvar[i][bit] in model)
    return table


def solve_cap_table(solver_name: str):
    table = _solve_cap_cnf(solver_name, use_symmetry=True, conf_limit=250000)
    if table is not None:
        return table, "symmetric"
    table = _solve_cap_cnf(solver_name, use_symmetry=False, conf_limit=None)
    return table, "unsymmetrized"


def verify_cap_table(table) -> bool:
    if table is None or len(table) != 384:
        return False
    bounds = cap_boundaries()
    for k_in, expected in bounds.items():
        if table.get(k_in) != expected:
            return False
    keys = list(table.keys())
    vals = [table[k] for k in keys]
    n = len(keys)
    for i in range(n):
        s1, u1 = keys[i]
        v1 = vals[i]
        for j in range(i + 1, n):
            s2, u2 = keys[j]
            diff = u1 ^ u2
            rhs = phi_k24(s1, s2) + diff.bit_count() + ((diff >> 1) & 1)
            if (v1 ^ vals[j]).bit_count() > rhs:
                return False
    return True


def verify_boundary_composition(init_tbl, step2_tbl, step3_tbl, cap_tbl) -> bool:
    """Verify end-to-end Init -> Steps -> Cap matches Eq. (1) on all boundary labels
    for N=6..12 (covering all partial final blocks) and both r=2, 3."""
    for r, step_tbl in ((2, step2_tbl), (3, step3_tbl)):
        for N in range(6, 13):
            k = N - 6
            a_list = [7 + r * t for t in range(N) if 7 + r * t <= N]
            b_list = [8 + r * t for t in range(N) if 8 + r * t <= N]
            c_list = [9 + 3 * t for t in range(N) if 9 + 3 * t <= N] if r == 3 else []
            n_blocks = (k + r - 1) // r  # includes partial final block

            def U(t):
                return frozenset(a_list[t:])

            def V(t):
                return frozenset(b_list[:t])

            def D(t):
                return frozenset(c_list[t:])

            def P_set(t):
                return frozenset({2}) | V(t)

            def Z(t):
                return frozenset({5, 6}) | U(t) | D(t)

            A = frozenset({1}) | U(0)
            B = frozenset({2}) | V(k)
            C = frozenset({3}) | D(0)
            Z0 = Z(0)

            init_in_sets = [frozenset({i}) | Z0 for i in (1, 2, 3, 4)]
            init_out_sets = [Z0, Z0]
            cap_in_sets = [
                C | frozenset({4}),
                A | B | frozenset({5}),
                A | B | C | frozenset({6}),
                A | B | frozenset({4, 6}),
                A | C | frozenset({4, 6}),
                B | C | frozenset({4, 6}),
            ]
            cap_out_sets = [
                A, B, C, frozenset({4}),
                A | frozenset({5}), B | frozenset({5}), A | B | frozenset({6}),
                C | frozenset({4, 6}), C | frozenset({4, 6}),
                A | B | C | frozenset({4, 6}), A | B | C | frozenset({5, 6}),
                A | B | frozenset({4, 5, 6}),
            ]

            step_in_all = []
            step_out_all = []
            for t in range(n_blocks):
                if r == 2:
                    s_in = [
                        frozenset({5, 6, 4}) | U(t + 1) | P_set(t) | C,
                        Z(t + 1) | P_set(t + 1),
                    ]
                    s_out = [
                        frozenset({5, 6, 4}) | U(t) | P_set(t) | C,
                        Z(t + 1) | P_set(t),
                    ]
                else:
                    s_in = [
                        frozenset({5, 6, 4}) | U(t + 1) | P_set(t) | C,
                        Z(t + 1) | P_set(t + 1),
                        frozenset({5, 6, 4}) | A | P_set(t) | D(t + 1),
                    ]
                    s_out = [
                        frozenset({5, 6, 4}) | U(t) | P_set(t) | C,
                        Z(t + 1) | P_set(t),
                        frozenset({5, 6, 4}) | A | P_set(t) | D(t),
                    ]
                step_in_all.append(s_in)
                step_out_all.append(s_out)

            # Check net polynomial of (init + steps + cap) equals build_Q(N, r)
            poly = {}
            for s in init_in_sets:
                poly[s] = poly.get(s, 0) + 1
            for s in init_out_sets:
                poly[s] = poly.get(s, 0) - 1
            for t in range(n_blocks):
                for s in step_in_all[t]:
                    poly[s] = poly.get(s, 0) + 1
                for s in step_out_all[t]:
                    poly[s] = poly.get(s, 0) - 1
            for idx_c, s in enumerate(cap_in_sets):
                poly[s] = poly.get(s, 0) + (2 if idx_c == 1 else 1)
            for s in cap_out_sets:
                poly[s] = poly.get(s, 0) - 1
            poly = {s: c for s, c in poly.items() if c != 0}
            Q_ref, _ = build_Q(N, r)
            if poly != Q_ref:
                return False

            # Trace every boundary label x in {1..N, 'O'} through Init -> Steps -> Cap
            for x in list(range(1, N + 1)) + ["O"]:
                u0 = sum((1 << j) for j, s in enumerate(init_in_sets) if x in s)
                v0_exp = sum((1 << j) for j, s in enumerate(init_out_sets) if x in s)
                st_cur, v0 = init_tbl[u0]
                if v0 != v0_exp:
                    return False
                for t in range(n_blocks):
                    ut = sum((1 << j) for j, s in enumerate(step_in_all[t]) if x in s)
                    vt_exp = sum((1 << j) for j, s in enumerate(step_out_all[t]) if x in s)
                    st_cur, vt = step_tbl[(st_cur, ut)]
                    if vt != vt_exp:
                        return False
                uc = sum((1 << j) for j, s in enumerate(cap_in_sets) if x in s)
                vc_exp = sum((1 << j) for j, s in enumerate(cap_out_sets) if x in s)
                vc = cap_tbl[(st_cur, uc)]
                if vc != vc_exp:
                    return False
    return True


# ============================================================================
# 3. Exact linear algebra modulo prime (exact lower bound on real/rational rank)
# ============================================================================

class EchelonModP:
    def __init__(self, ncols: int, p: int = 998244353):
        self.ncols = ncols
        self.p = p
        self.pivots = {}

    def add(self, vec) -> bool:
        row = np.asarray(vec, dtype=np.int64) % self.p
        for col, prow in self.pivots.items():
            val = int(row[col])
            if val != 0:
                row = (row - val * prow) % self.p
        nz = np.nonzero(row)[0]
        if len(nz) == 0:
            return False
        col = int(nz[0])
        inv = pow(int(row[col]), self.p - 2, self.p)
        row = (row * inv) % self.p
        self.pivots[col] = row
        return True

    def rank(self) -> int:
        return len(self.pivots)


def star_vector_concrete(N: int, weights):
    """Return length-(2^N - 1) integer star entropy vector for weights[0..N] (idx N = O)."""
    w = np.asarray(weights, dtype=np.int64)
    tot = int(w.sum())
    # Subset sums for masks 1..(2^N - 1) using DP
    dp = np.zeros(1 << N, dtype=np.int64)
    for bit in range(N):
        wb = w[bit]
        step = 1 << bit
        dp[step : 2 * step] = dp[:step] + wb
    s = dp[1:]
    return np.minimum(s, tot - s)


def check_base_rank(Q6_dict, max_w: int = 4):
    """Find saturating integer stars on 6 base parties + O, verify exact rank 62."""
    terms_masks = []
    for s, coeff in Q6_dict.items():
        m = sum(1 << (x - 1) for x in s)
        terms_masks.append((m, coeff))

    # Build (7, n_terms) incidence matrix for fast vectorized screening
    n_terms = len(terms_masks)
    inc = np.zeros((7, n_terms), dtype=np.int64)
    coeffs = np.zeros(n_terms, dtype=np.int64)
    for idx, (m, c) in enumerate(terms_masks):
        coeffs[idx] = c
        for bit in range(6):
            if (m >> bit) & 1:
                inc[bit, idx] = 1

    ech1 = EchelonModP(63, 998244353)
    ech2 = EchelonModP(63, 1000000007)
    basis_weights = []

    def try_add_weight(w_tuple):
        # Exact integer check of Q(S_w) == 0
        w_dict = {i + 1: w_tuple[i] for i in range(6)}
        w_dict["O"] = w_tuple[6]
        if eval_Q_on_star(Q6_dict, w_dict) != 0:
            return False
        vec = star_vector_concrete(6, w_tuple)
        # Verify orthogonality on the 63-dim vector directly
        dot = sum(int(vec[m - 1]) * c for m, c in terms_masks)
        assert dot == 0
        if ech1.add(vec):
            ech2.add(vec)
            basis_weights.append(w_tuple)
            return True
        return False

    # 1. All 21 Bell pairs first
    bell_sat = 0
    for i in range(7):
        for j in range(i + 1, 7):
            w = [0] * 7
            w[i] = 1
            w[j] = 1
            w_dict = {k + 1: w[k] for k in range(6)}
            w_dict["O"] = w[6]
            if eval_Q_on_star(Q6_dict, w_dict) == 0:
                bell_sat += 1
                try_add_weight(tuple(w))

    # 2. Vectorized search over {0..max_w}^7 (increasing weight shells)
    for top in range(1, max_w + 1):
        if ech1.rank() == 62:
            break
        # Generate tuples in {0..top}^7 with max == top
        grid = np.array(
            [w for w in itertools.product(range(top + 1), repeat=7) if max(w) == top],
            dtype=np.int64,
        )
        if len(grid) == 0:
            continue
        tot = grid.sum(axis=1, keepdims=True)
        ws = grid @ inc
        ent = np.minimum(ws, tot - ws)
        vals = ent @ coeffs
        sat_idx = np.nonzero(vals == 0)[0]
        for idx in sat_idx:
            try_add_weight(tuple(int(x) for x in grid[idx]))
            if ech1.rank() == 62:
                break

    assert ech1.rank() == ech2.rank()
    return ech1.rank(), bell_sat, basis_weights, ech1


# ============================================================================
# 4. Bounded-size ALL-N verification of Proposition 3 (rank 2^N - 2 for ALL N >= 6)
# ============================================================================

def gen_ladder_configs_by_size(r: int, max_L: int):
    """All canonical non-empty block sequences with total ladder sites <= max_L."""
    block_choices = list(range(1, (1 << r)))
    out = {L: [] for L in range(max_L + 1)}

    def dfs(seq, cur_L):
        out[cur_L].append(tuple(seq))
        if cur_L == max_L:
            return
        for b in block_choices:
            bc = b.bit_count()
            if cur_L + bc <= max_L:
                seq.append(b)
                dfs(seq, cur_L + bc)
                seq.pop()

    dfs([], 0)
    return out


def gen_ladder_configs_le2_per_chain(r: int):
    """All canonical non-empty block sequences with <= 2 sites on each chain."""
    block_choices = list(range(1, (1 << r)))
    configs = []

    def dfs(seq, c0, c1, c2):
        configs.append(tuple(seq))
        for b in block_choices:
            n0 = c0 + (b & 1)
            n1 = c1 + ((b >> 1) & 1)
            n2 = c2 + ((b >> 2) & 1)
            if n0 <= 2 and n1 <= 2 and n2 <= 2:
                seq.append(b)
                dfs(seq, n0, n1, n2)
                seq.pop()

    dfs([], 0, 0, 0)
    return configs


def restricted_terms(blocks, r: int):
    """Return (terms, lad_sites) for canonical ladder block tuple.
    Bit positions: 0..5 = parties 1..6, 6 = purifier O, 7..7+L-1 = ladder sites.
    lad_sites is list of (blk_idx, chain_type, bit_pos).
    """
    lad_sites = []
    a_sites, b_sites, c_sites = [], [], []
    pos = 7
    for blk_i, bmask in enumerate(blocks):
        for typ in range(r):
            if (bmask >> typ) & 1:
                lad_sites.append((blk_i, typ, pos))
                if typ == 0:
                    a_sites.append((blk_i, pos))
                elif typ == 1:
                    b_sites.append((blk_i, pos))
                else:
                    c_sites.append((blk_i, pos))
                pos += 1

    b1, b2, b3, b4, b5, b6 = 1, 2, 4, 8, 16, 32
    all_a = sum(1 << p for _, p in a_sites)
    all_b = sum(1 << p for _, p in b_sites)
    all_c = sum(1 << p for _, p in c_sites)
    A = b1 | all_a
    B = b2 | all_b
    C = b3 | all_c
    Z0 = b5 | b6 | all_a | all_c

    terms = [
        (1, b1 | Z0), (1, b2 | Z0), (1, b3 | Z0), (1, b4 | Z0),
        (1, C | b4), (2, A | B | b5),
        (1, A | B | C | b6), (1, A | B | b4 | b6),
        (1, A | C | b4 | b6), (1, B | C | b4 | b6),
        (-2, Z0), (-1, A), (-1, B), (-1, C), (-1, b4),
        (-1, A | b5), (-1, B | b5), (-1, A | B | b6),
        (-2, C | b4 | b6), (-1, A | B | C | b4 | b6),
        (-1, A | B | C | b5 | b6), (-1, A | B | b4 | b5 | b6),
    ]
    for t, p in a_sites:
        U_t1 = sum(1 << pp for jj, pp in a_sites if jj > t)
        U_t = U_t1 | (1 << p)
        P_t = b2 | sum(1 << pp for jj, pp in b_sites if jj < t)
        terms.append((1, b5 | b6 | U_t1 | P_t | C | b4))
        terms.append((-1, b5 | b6 | U_t | P_t | C | b4))
    for t, p in b_sites:
        U_t1 = sum(1 << pp for jj, pp in a_sites if jj > t)
        D_t1 = sum(1 << pp for jj, pp in c_sites if jj > t)
        Z_t1 = b5 | b6 | U_t1 | D_t1
        P_t = b2 | sum(1 << pp for jj, pp in b_sites if jj < t)
        P_t1 = P_t | (1 << p)
        terms.append((1, Z_t1 | P_t1))
        terms.append((-1, Z_t1 | P_t))
    for t, p in c_sites:
        P_t = b2 | sum(1 << pp for jj, pp in b_sites if jj < t)
        D_t1 = sum(1 << pp for jj, pp in c_sites if jj > t)
        D_t = D_t1 | (1 << p)
        terms.append((1, b5 | b6 | A | P_t | D_t1 | b4))
        terms.append((-1, b5 | b6 | A | P_t | D_t | b4))
    return terms, lad_sites


def eval_K_bits(terms, M_mask: int) -> int:
    m = M_mask.bit_count()
    res = 0
    for coeff, tmask in terms:
        c = (tmask & M_mask).bit_count()
        res += coeff * (c if c <= m - c else m - c)
    return res


def eval_F_bits(terms, M_mask: int, h: int) -> int:
    m = M_mask.bit_count()
    tot = 2 * m - 4
    res = 0
    for coeff, tmask in terms:
        x = tmask & M_mask
        cnt = x.bit_count()
        h_in = (x >> h) & 1
        w_side = cnt + (m - 4) * h_in
        w_other = tot - w_side
        res += coeff * (w_side if w_side < w_other else w_other)
    return res


def remove_ladder_site(blocks, blk_i: int, typ: int):
    new_b = blocks[blk_i] ^ (1 << typ)
    if new_b == 0:
        return blocks[:blk_i] + blocks[blk_i + 1 :]
    return blocks[:blk_i] + (new_b,) + blocks[blk_i + 1 :]


def verify_all_N_parity_elimination(r: int):
    """Complete bounded-size check of Proposition 3 for family Q_r (all N >= 6)."""
    # 1. All canonical 2-sets (superbalancedness for all N >= 6)
    cfgs_le2 = gen_ladder_configs_by_size(r, 2)
    pair_checked = 0
    for L in range(3):
        for blocks in cfgs_le2[L]:
            terms, lad_sites = restricted_terms(blocks, r)
            lad_mask = sum(1 << p for _, _, p in lad_sites)
            for base_mask in range(128):
                if base_mask.bit_count() + L == 2:
                    pair_checked += 1
                    if eval_K_bits(terms, base_mask | lad_mask) != 0:
                        return False, {"stage": "pairs", "failed_at": (base_mask, blocks)}

    # 2. All canonical 4-sets: spectrum in {0,2,4} + well-founded base/F(M+q,h) elimination
    cfgs_le4 = gen_ladder_configs_by_size(r, 4)
    all_4sets = []
    cache_terms = {}
    four_values = set()
    rank_map = {}

    for L in range(5):
        for blocks in cfgs_le4[L]:
            terms, lad_sites = restricted_terms(blocks, r)
            lad_mask = sum(1 << p for _, _, p in lad_sites)
            cache_terms[blocks] = (terms, lad_sites, lad_mask)
            for base_mask in range(128):
                if base_mask.bit_count() + L == 4:
                    M = (base_mask, blocks)
                    all_4sets.append(M)
                    val = eval_K_bits(terms, base_mask | lad_mask)
                    four_values.add(val)
                    if blocks == ():
                        rank_map[M] = 0
                    elif val == 0:
                        rank_map[M] = 1

    if not four_values.issubset({0, 2, 4}):
        return False, {"stage": "four_values", "values": sorted(four_values)}

    changed = True
    round_num = 1
    while changed:
        changed = False
        round_num += 1
        newly_solved = []
        for M in all_4sets:
            if M in rank_map:
                continue
            base_mask, blocks = M
            terms, lad_sites, lad_mask = cache_terms[blocks]
            solved = False
            for q in range(7):
                if (base_mask >> q) & 1:
                    continue
                bm5 = base_mask | (1 << q)
                others_ok = True
                for b in range(7):
                    if (base_mask >> b) & 1:
                        if (bm5 ^ (1 << b), blocks) not in rank_map:
                            others_ok = False
                            break
                if not others_ok:
                    continue
                for blk_i, typ, _ in lad_sites:
                    if (bm5, remove_ladder_site(blocks, blk_i, typ)) not in rank_map:
                        others_ok = False
                        break
                if not others_ok:
                    continue
                M5 = bm5 | lad_mask
                tmp = M5
                while tmp:
                    lsb = tmp & -tmp
                    h = lsb.bit_length() - 1
                    tmp ^= lsb
                    if eval_F_bits(terms, M5, h) == 0:
                        solved = True
                        break
                if solved:
                    break
            if solved:
                newly_solved.append(M)
        for M in newly_solved:
            rank_map[M] = round_num
            changed = True

    if len(rank_map) != len(all_4sets):
        return False, {
            "stage": "four_elimination",
            "solved": len(rank_map),
            "total": len(all_4sets),
        }

    # 3. Chain monotonicity check: along a and c nondecreasing, along b nonincreasing
    # Check every single term of a 3-block config containing all chains in all 3 blocks
    full_blk = (1 << r) - 1
    mono_terms, mono_sites = restricted_terms((full_blk, full_blk, full_blk), r)
    for typ in range(r):
        positions = [p for _, tt, p in mono_sites if tt == typ]
        assert len(positions) == 3
        p0, p1, p2 = positions
        allowed = {(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1)} if typ != 1 else {
            (0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1)
        }
        for _, tmask in mono_terms:
            pat = ((tmask >> p0) & 1, (tmask >> p1) & 1, (tmask >> p2) & 1)
            if pat not in allowed:
                return False, {"stage": "monotonicity", "chain": typ, "pattern": pat}

    # 4. All canonical even supports of size >= 6 with <= 2 sites per chain
    le2_configs = gen_ladder_configs_le2_per_chain(r)
    n_large_total = 0
    n_base6 = 0
    n_direct = 0
    n_via5 = 0
    for blocks in le2_configs:
        terms, lad_sites = restricted_terms(blocks, r)
        L = len(lad_sites)
        lad_mask = sum(1 << p for _, _, p in lad_sites)
        for base_mask in range(128):
            m = base_mask.bit_count() + L
            if m < 6 or (m & 1):
                continue
            n_large_total += 1
            if L == 0:
                n_base6 += 1
                continue
            M_mask = base_mask | lad_mask
            # Fast pass to find arms h with isolating sum == 0
            iso_sum = {}
            for coeff, tmask in terms:
                inter = tmask & M_mask
                if inter and (inter & (inter - 1)) == 0:
                    iso_sum[inter] = iso_sum.get(inter, 0) + coeff
                comp = M_mask ^ inter
                if comp and (comp & (comp - 1)) == 0:
                    iso_sum[comp] = iso_sum.get(comp, 0) + coeff

            settled = False
            tmp = M_mask
            while tmp:
                lsb = tmp & -tmp
                if iso_sum.get(lsb, 0) == 0:
                    h = lsb.bit_length() - 1
                    if eval_F_bits(terms, M_mask, h) == 0:
                        settled = True
                        break
                tmp ^= lsb

            if settled:
                n_direct += 1
            else:
                # Must be a 6-set without label 5 (bit 4) for which F(M u {5}, 5) saturates
                if m == 6 and not ((base_mask >> 4) & 1):
                    if eval_F_bits(terms, M_mask | (1 << 4), 4) == 0:
                        n_via5 += 1
                        continue
                return False, {"stage": "large_support", "failed_at": (base_mask, blocks)}

    return True, {
        "pairs": pair_checked,
        "four_sets": len(all_4sets),
        "four_rounds": max(rank_map.values()),
        "four_values": sorted(four_values),
        "le2_ladder_configs": len(le2_configs),
        "large_even_supports": n_large_total,
        "large_base6": n_base6,
        "large_direct": n_direct,
        "large_via5": n_via5,
    }


# ============================================================================
# 5. Direct concrete full-space rank checks (N = 6..9), Table 1, Separation, Tripartite
# ============================================================================

def verify_concrete_full_rank(N: int, r: int, base_weights_6):
    """Directly verify rank 2^N - 2 over F_p (exact lower bound on real rank)
    for concrete Q_r on N parties using saturating integer stars."""
    Q_dict, _ = build_Q(N, r)
    d = (1 << N) - 1
    target_rank = d - 1
    ech = EchelonModP(d, 998244353)
    Q_masks = [(sum(1 << (x - 1) for x in s), c) for s, c in Q_dict.items()]

    def try_star(w_list):
        w_dict = {i + 1: w_list[i] for i in range(N)}
        w_dict["O"] = w_list[N]
        if eval_Q_on_star(Q_dict, w_dict) != 0:
            return False
        vec = star_vector_concrete(N, w_list)
        dot = sum(int(vec[m - 1]) * c for m, c in Q_masks)
        assert dot == 0
        return ech.add(vec)

    # 1. Base stars from N=6 extended by 0 on ladder sites
    for w6 in base_weights_6:
        wN = list(w6[:6]) + [0] * (N - 6) + [w6[6]]
        try_star(wN)
        if ech.rank() == target_rank:
            return ech.rank()

    # 2. All Bell pairs (m=2) and 4-arm unit stars (m=4)
    n_labels = N + 1
    for m in (2, 4):
        for comb in itertools.combinations(range(n_labels), m):
            w = [0] * n_labels
            for idx in comb:
                w[idx] = 1
            try_star(w)
            if ech.rank() == target_rank:
                return ech.rank()

    # 3. Heavy-arm stars F(M, h) for m >= 5
    for m in range(5, n_labels + 1):
        for comb in itertools.combinations(range(n_labels), m):
            for h in comb:
                w = [0] * n_labels
                for idx in comb:
                    w[idx] = (m - 3) if idx == h else 1
                try_star(w)
                if ech.rank() == target_rank:
                    return ech.rank()

    return ech.rank()


def four_arm_spectrum(N: int, r: int):
    Q_dict, _ = build_Q(N, r)
    labels = list(range(1, N + 1)) + ["O"]
    counts = {}
    for comb in itertools.combinations(labels, 4):
        w = {x: 1 for x in comb}
        v = eval_Q_on_star(Q_dict, w)
        counts[v] = counts.get(v, 0) + 1
    return counts


def check_separation_certificate(N: int) -> bool:
    """Check whether Q_2 has a positive size-2 term while every positive term of Q_3
    has min(|X|, |P\\X|) >= 3 (which implies inequivalence under P-permutations & scaling)."""
    Q2, _ = build_Q(N, 2)
    Q3, _ = build_Q(N, 3)
    p_size = N + 1
    q2_min = min(min(len(s), p_size - len(s)) for s, c in Q2.items() if c > 0)
    q3_min = min(min(len(s), p_size - len(s)) for s, c in Q3.items() if c > 0)
    return (q2_min == 2) and (q3_min >= 3)


def check_coincidence(N: int) -> bool:
    Q2, _ = build_Q(N, 2)
    Q3, _ = build_Q(N, 3)
    return Q2 == Q3


def verify_all_N_distinctness_and_separation() -> bool:
    """Verify the general N >= 6 distinctness/primitivity proof and the general N >= 9
    separation proof (3 inside and 3 outside for every positive term of Q_3)."""
    # Base traces on {1..6} of the 22 base terms (using N=6)
    _, raw6 = build_Q(6, 2)
    base_traces = [s for _, s in raw6]
    if len(set(base_traces)) != 22:
        return False
    # Step traces: a_t -> 23456, b_t -> 256, c_t -> 12456
    t_a = frozenset({2, 3, 4, 5, 6})
    t_b = frozenset({2, 5, 6})
    t_c = frozenset({1, 2, 4, 5, 6})
    if t_a in base_traces:
        return False
    # Only matching base traces for b and c are 2Z0 (contains a_0) and AB456 (contains all b_j)
    if base_traces.count(t_b) != 1 or base_traces.count(t_c) != 1:
        return False
    # Check witness table from Section 4 on N=9..15 directly as well as symbolically:
    # For N >= 9, a0=7, b0=8, c0=9 exist; every positive base term of Q_3 has >=3 in and >=3 out,
    # and positive steps satisfy inside >= {2,3,4}/{2,5,6}/{1,2,4} and outside >= {1,7,O}/{1,3,4}/{3,9,O}.
    for N in range(9, 16):
        if not check_separation_certificate(N):
            return False
        for r in (2, 3):
            Q, raw = build_Q(N, r)
            k = N - 6
            if len(raw) != 22 + 2 * k or len(Q) != 22 + 2 * k:
                return False
            if math.gcd(*Q.values()) != 1:
                return False
    return True


def build_Q2_tripartite(N: int):
    """Build Q_2 from the Section 5 tripartite identity and check disjointness & term count."""
    k = N - 6
    a_list = [7 + 2 * t for t in range(N) if 7 + 2 * t <= N]
    b_list = [8 + 2 * t for t in range(N) if 8 + 2 * t <= N]
    U = frozenset(a_list)
    V = frozenset(b_list)
    A = frozenset({1}) | U
    B = frozenset({2}) | V
    a = len(a_list)

    def U_t(t):
        return frozenset(a_list[t:])

    def P_t(t):
        return frozenset({2}) | frozenset(b_list[:t])

    tri_terms = [
        (frozenset({3}), frozenset({4}), frozenset({6}) | U, frozenset()),
        (frozenset({1}) | B, frozenset({4}), frozenset({5}), frozenset({6}) | U),
        (frozenset({1}) | B, frozenset({3, 6}), frozenset({5}), U),
        (frozenset({1}), B, frozenset({6}), frozenset({5}) | U),
        (A, B, frozenset({3, 4, 6}), frozenset()),
    ]
    if k >= 1:
        tri_terms.append((frozenset({2, 5}), frozenset({3, 4, 6}), U, frozenset()))
    if k >= 2:
        tri_terms.append((frozenset({6}), U, V, frozenset({2, 5})))
    for j in range(a - 1):
        tri_terms.append((frozenset({3, 4}), U_t(j + 1), frozenset({b_list[j]}), frozenset({5, 6}) | P_t(j)))

    expected_count = 5 if k == 0 else (6 if k == 1 else 6 + (k + 1) // 2)
    if len(tri_terms) != expected_count:
        return None

    poly = {}

    def add_S(s, c):
        if len(s) == 0:
            return
        poly[s] = poly.get(s, 0) + c

    for X, Y, Z, W in tri_terms:
        # Verify pairwise disjointness
        blocks = [X, Y, Z, W]
        if sum(len(b) for b in blocks) != len(X | Y | Z | W):
            return None
        add_S(X | Y | W, 1)
        add_S(X | Z | W, 1)
        add_S(Y | Z | W, 1)
        add_S(W, 1)
        add_S(X | W, -1)
        add_S(Y | W, -1)
        add_S(Z | W, -1)
        add_S(X | Y | Z | W, -1)

    return {s: c for s, c in poly.items() if c != 0}


# ============================================================================
# 6. Main driver + Negative Controls
# ============================================================================

PAPER_TABLE_1 = {
    6:  ((16, 16, 3),   (16, 16, 3)),
    7:  ((39, 25, 6),   (39, 25, 6)),
    8:  ((73, 44, 9),   (73, 44, 9)),
    9:  ((137, 58, 15), (126, 72, 12)),
    10: ((223, 88, 19), (218, 92, 20)),
    11: ((358, 109, 28), (329, 141, 25)),
    12: ((530, 152, 33), (491, 192, 32)),
}


def main():
    t0 = time.time()
    failures = []
    not_checked = []
    numbers = {}

    solver_name = pick_solver_name()
    print(f"Using PySAT solver: {solver_name}")

    # --- A. Contraction tables (Validity for ALL N >= 6) ---
    init_tbl, init_ok = build_and_verify_initializer()
    step2_tbl = solve_step_table(2, solver_name)
    step2_ok = verify_step_table(step2_tbl, 2)
    step3_tbl = solve_step_table(3, solver_name)
    step3_ok = verify_step_table(step3_tbl, 3)
    cap_tbl, cap_mode = solve_cap_table(solver_name)
    cap_ok = verify_cap_table(cap_tbl)
    comp_ok = bool(init_ok and step2_ok and step3_ok and cap_ok and verify_boundary_composition(init_tbl, step2_tbl, step3_tbl, cap_tbl))
    print(f"Contraction tables: init={init_ok}, step2={step2_ok}, step3={step3_ok}, cap={cap_ok} ({cap_mode}), boundary_comp={comp_ok}")
    if not comp_ok:
        failures.append("contraction_validity")
    numbers["contraction_tables_verified"] = f"init(16)={init_ok},step2(24)={step2_ok},step3(48)={step3_ok},cap(384,{cap_mode})={cap_ok},comp={comp_ok}"

    # --- B. Support size, primitivity, coincidence (N=6,7,8), separation (N>=9) ---
    coinc_ok = all(check_coincidence(N) for N in (6, 7, 8))
    dist_sep_ok = verify_all_N_distinctness_and_separation()
    for N in range(6, 13):
        for r in (2, 3):
            Q, raw = build_Q(N, r)
            k = N - 6
            if len(raw) != 22 + 2 * k or len(Q) != 22 + 2 * k or math.gcd(*Q.values()) != 1:
                failures.append(f"support_primitivity_N{N}_r{r}")
    if not coinc_ok:
        failures.append("coincidence_N6_7_8")
    if not dist_sep_ok:
        failures.append("distinctness_or_separation_Nge9")
    print(f"Coincidence(6,7,8)={coinc_ok}, Distinctness+Separation(>=9)={dist_sep_ok}")

    # --- C. Base case N=6 exact rank 62 + normalization values ---
    Q6, _ = build_Q(6, 2)
    q6_k126o = eval_Q_on_star(Q6, {1: 1, 2: 1, 6: 1, "O": 1})
    q6_wh = eval_Q_on_W(Q6, {1, 2, 3, 5})
    base_rank, bell_sat_6, base_weights_6, ech6 = check_base_rank(Q6, max_w=4)
    # Verify W_H is outside the 62-dim span of saturating stars (raises rank to 63)
    wh_vec = np.array(
        [1 if (m & 0b010111).bit_count() & 1 else 0 for m in range(1, 64)],
        dtype=np.int64,
    )
    wh_indep = ech6.add(wh_vec)
    base_ok = (q6_k126o == 4) and (q6_wh == -4) and (bell_sat_6 == 21) and (base_rank == 62) and wh_indep
    print(f"Base N=6: rank={base_rank}/62, bells={bell_sat_6}/21, Q(K_126O)={q6_k126o}, Q(W_H)={q6_wh}, W_H_indep={wh_indep}")
    if not base_ok:
        failures.append("base_N6_rank")
    numbers["N6_base_rank"] = base_rank

    # --- D. Complete bounded-size ALL-N parity elimination (Proposition 3) ---
    elim2_ok, elim2_info = verify_all_N_parity_elimination(2)
    elim3_ok, elim3_info = verify_all_N_parity_elimination(3)
    print(f"All-N elimination Q2={elim2_ok}: {elim2_info}")
    print(f"All-N elimination Q3={elim3_ok}: {elim3_info}")
    if not elim2_ok:
        failures.append("all_N_elimination_Q2")
    if not elim3_ok:
        failures.append("all_N_elimination_Q3")
    numbers["Q2_all_N_4sets_large"] = f"{elim2_info.get('four_sets')}/{elim2_info.get('large_even_supports')}"
    numbers["Q3_all_N_4sets_large"] = f"{elim3_info.get('four_sets')}/{elim3_info.get('large_even_supports')}"

    # --- E. Direct concrete full-space rank checks for N=6,7,8,9 ---
    concrete_ranks = {}
    for N in (6, 7, 8, 9):
        for r in ((2,) if N <= 8 else (2, 3)):
            rk = verify_concrete_full_rank(N, r, base_weights_6)
            expected_rk = (1 << N) - 2
            concrete_ranks[f"N{N}_Q{r}"] = f"{rk}/{expected_rk}"
            if rk != expected_rk:
                failures.append(f"concrete_rank_N{N}_Q{r}")
    print(f"Concrete full-space exact ranks: {concrete_ranks}")
    numbers["concrete_ranks"] = concrete_ranks

    # --- F. Table 1 (4-arm unit star spectra for N=6..12) & Tripartite identity ---
    table1_ok = True
    for N, (exp2, exp3) in PAPER_TABLE_1.items():
        s2 = four_arm_spectrum(N, 2)
        s3 = four_arm_spectrum(N, 3)
        got2 = (s2.get(0, 0), s2.get(2, 0), s2.get(4, 0))
        got3 = (s3.get(0, 0), s3.get(2, 0), s3.get(4, 0))
        if set(s2.keys()) - {0, 2, 4} or set(s3.keys()) - {0, 2, 4} or got2 != exp2 or got3 != exp3:
            table1_ok = False
            failures.append(f"table1_N{N}")
    tri_ok = True
    for N in range(6, 13):
        Q2, _ = build_Q(N, 2)
        Q2_tri = build_Q2_tripartite(N)
        if Q2_tri != Q2:
            tri_ok = False
            failures.append(f"tripartite_N{N}")
    print(f"Table 1 (N=6..12)={table1_ok}, Tripartite Q2 (N=6..12)={tri_ok}")

    # --- G. NEGATIVE CONTROLS (all must be REJECTED by the exact same checkers) ---
    # Control 1: Valid superbalanced non-facet Q_ctrl = Q6 + MMI(1,2,3) -> must fail rank 62
    Q_ctrl = dict(Q6)
    mmi_123 = {
        frozenset({1, 2}): 1, frozenset({1, 3}): 1, frozenset({2, 3}): 1,
        frozenset({1}): -1, frozenset({2}): -1, frozenset({3}): -1, frozenset({1, 2, 3}): -1,
    }
    for s, c in mmi_123.items():
        Q_ctrl[s] = Q_ctrl.get(s, 0) + c
    Q_ctrl = {s: c for s, c in Q_ctrl.items() if c != 0}
    ctrl1_rank, ctrl1_bells, _, _ = check_base_rank(Q_ctrl, max_w=4)
    ctrl1_rejected = (ctrl1_bells == 21) and (ctrl1_rank < 62)

    # Control 2: Corrupted cap contraction table (flip bit 0 on O) -> must fail verify_cap_table
    if cap_tbl is not None:
        bad_cap = dict(cap_tbl)
        bad_cap[(P0, 0)] ^= 1
        ctrl2_rejected = not verify_cap_table(bad_cap)
    else:
        bad_init = dict(init_tbl)
        bad_init[0] = (P0, 1)
        ctrl2_rejected = not verify_initializer_table(bad_init)

    # Control 3: Shifted separation threshold N=8 -> must be rejected by check_separation_certificate
    ctrl3_rejected = not check_separation_certificate(8)

    # Control 4: Shifted coincidence threshold N=9 -> must be rejected by check_coincidence
    ctrl4_rejected = not check_coincidence(9)

    all_controls_rejected = ctrl1_rejected and ctrl2_rejected and ctrl3_rejected and ctrl4_rejected
    print(
        f"Negative controls rejected: nonfacet_rank({ctrl1_rank}<62,bells={ctrl1_bells})={ctrl1_rejected}, "
        f"corrupted_contraction={ctrl2_rejected}, shifted_sep_N8={ctrl3_rejected}, shifted_coinc_N9={ctrl4_rejected}"
    )

    elapsed = round(time.time() - t0, 2)
    numbers["ctrl1_nonfacet_rank"] = ctrl1_rank
    numbers["elapsed_sec"] = elapsed

    if failures:
        result = "FAILS"
    elif not_checked:
        result = "PART"
    else:
        result = "HOLDS"

    summary = {
        "result": result,
        "checked": (
            "All discrete components of Theorems 1 & 2 for ALL N >= 6: "
            "exhaustive pairwise verification of synthesized K_{2,4} contraction tables (init, step2, step3, cap) and boundary composition; "
            "support size 22+2k, primitivity, superbalancedness; "
            "complete bounded-size parity-elimination proof of Proposition 3 (N=6 exact rank 62, all canonical 4-sets & {0,2,4} values, chain monotonicity, all canonical even sets >=6 with <=2/chain); "
            "coincidence for N=6..8 and separation for all N>=9; "
            "direct full-space exact rank 2^N-2 for N=6..9; Table 1 and Section 5 tripartite identity for N=6..12."
        ),
        "not_checked": (
            "Continuous extension from rational to real edge weights (follows by continuity of min-cut on finitely many cuts) "
            "and equality of Q-rank and R-rank (follows from nonzero minors), which are analytic/algebraic arguments in the text."
            if not not_checked else "; ".join(not_checked)
        ),
        "control": "REJECTED" if all_controls_rejected else "ACCEPTED",
        "numbers": json.dumps(numbers, sort_keys=True),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
