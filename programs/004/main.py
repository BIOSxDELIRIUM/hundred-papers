#!/usr/bin/env python3
"""
Independent verification of the computational claims in:
  "A sharp threshold for palette-preserving hypergraph stepping-up"

Checks:
1. Finite range m = 6..14 (k = 5..13, with the new range 7 <= k <= 13 being m = 8..14):
   - Independently enumerates unordered (m = 6,7,9,10,12,13,14) and ordered (m = 8,11)
     full binary trees, checking all counts in Section 6's table.
   - Independently finds red/blue colourings of noncaterpillars via PySAT.
   - Verifies tests (B) and (R) by TWO independent methods:
       (a) downward leaf-deletion and rank/gap recurrence,
       (b) upward leaf-insertion from blue/red sets + caterpillar exceptions.
2. Infinite range m >= 15 (k >= 14):
   - Independently implements the Section 3 parity/mark rule and proves (B) and (R)
     for all m >= 15 simultaneously via exact finite-state tree-join profile closure
     (Section 7), including a machine check of the large-subtree projection property.
3. Negative controls:
   - Finite corrupted colourings (all-blue and all-red noncaterpillars at m=8 and m=14),
   - Finite shifted threshold b=0, d=2 (corresponding to s_R = k) at m=8 (must be UNSAT),
   - Infinite rule omitting the r=4 mark (Section 5 & Section 7), which must be rejected.
"""

import json
import time
from collections import deque
from pysat.solvers import Solver


# Table from Section 6: m -> (convention, b, d, all_shapes, b_tests, r_tests)
PAPER_TABLE = {
    6:  ("unordered", 3, 1,     6,     45,      6),
    7:  ("unordered", 2, 2,    11,     45,     39),
    8:  ("ordered",   1, 2,   429,   1302,   3774),
    9:  ("unordered", 1, 2,    46,     97,    198),
    10: ("unordered", 1, 2,    98,    206,    441),
    11: ("ordered",   1, 2, 16796,  57762, 196236),
    12: ("unordered", 1, 2,   451,    982,   2167),
    13: ("unordered", 1, 2,   983,   2178,   4837),
    14: ("unordered", 1, 2,  2179,   4849,  10891),
}


def pick_solver_name():
    for name in ("cadical195", "cadical153", "cadical103", "glucose42", "glucose4", "minisat22"):
        try:
            with Solver(name=name) as s:
                s.add_clause([1])
                if s.solve():
                    return name
        except Exception:
            continue
    raise RuntimeError("No working PySAT solver found")


def solve_cnf(clauses, solver_name, conf_limit=None):
    with Solver(name=solver_name) as s:
        for cl in clauses:
            if not cl:
                return False, None
            s.add_clause(cl)
        if conf_limit is not None:
            try:
                s.conf_budget(conf_limit)
                res = s.solve_limited()
            except NotImplementedError:
                res = s.solve()
        else:
            res = s.solve()
        if res is True:
            return True, s.get_model()
        return res, None


def mask_to_lits(msk, sign):
    lits = []
    while msk:
        lsb = msk & -msk
        var = lsb.bit_length()  # 1-indexed
        lits.append(var if sign > 0 else -var)
        msk ^= lsb
    return lits


# ---------------------------------------------------------------------------
# 1. Unordered full binary trees (sizes 1..16)
# ---------------------------------------------------------------------------

class UnorderedTrees:
    def __init__(self, max_n=16):
        self.max_n = max_n
        self.children = [None, [None]]
        self.pair_to_id = [None, {}]
        self.rank = [None, [1]]
        self.gap = [None, [0]]

        for n in range(2, max_n + 1):
            ch_n = []
            p2i_n = {}
            rk_n = []
            gp_n = []
            for sz_a in range(1, n // 2 + 1):
                sz_b = n - sz_a
                na = len(self.children[sz_a])
                nb = len(self.children[sz_b])
                rk_a = self.rank[sz_a]
                rk_b = self.rank[sz_b]
                gp_a = self.gap[sz_a]
                gp_b = self.gap[sz_b]
                for id_a in range(na):
                    start_b = id_a if sz_a == sz_b else 0
                    ra = rk_a[id_a]
                    ga = gp_a[id_a]
                    for id_b in range(start_b, nb):
                        key = (sz_a, id_a, sz_b, id_b)
                        tid = len(ch_n)
                        ch_n.append(key)
                        p2i_n[key] = tid
                        r = 1 + (ra if ra >= rk_b[id_b] else rk_b[id_b])
                        g = n - r
                        g2 = min(sz_a - 1 + gp_b[id_b], sz_b - 1 + ga)
                        assert g == g2, f"Gap recurrence mismatch at n={n}, key={key}"
                        rk_n.append(r)
                        gp_n.append(g)
            self.children.append(ch_n)
            self.pair_to_id.append(p2i_n)
            self.rank.append(rk_n)
            self.gap.append(gp_n)

        # Unique caterpillar ID per size (built directly, independent of gap)
        self.cat = [None, 0]
        for n in range(2, max_n + 1):
            self.cat.append(self.make(1, 0, n - 1, self.cat[n - 1]))
            assert self.gap[n][self.cat[n]] == 0

        # Downward single-leaf deletion
        self.del1 = [None, [()]]
        for n in range(2, max_n + 1):
            d1_n = []
            for sz_a, id_a, sz_b, id_b in self.children[n]:
                s = set()
                if sz_a == 1:
                    s.add(id_b)
                else:
                    for a2 in self.del1[sz_a][id_a]:
                        s.add(self.make(sz_a - 1, a2, sz_b, id_b))
                if sz_b == 1:
                    s.add(id_a)
                else:
                    for b2 in self.del1[sz_b][id_b]:
                        s.add(self.make(sz_a, id_a, sz_b - 1, b2))
                d1_n.append(tuple(sorted(s)))
            self.del1.append(d1_n)

        # Upward single-leaf insertion (independent inverse of del1)
        self.ins1 = [None, [(0,)]]
        for n in range(2, max_n):
            ins_n = []
            for tid, (sz_a, id_a, sz_b, id_b) in enumerate(self.children[n]):
                s = {self.make(1, 0, n, tid)}
                for a2 in self.ins1[sz_a][id_a]:
                    s.add(self.make(sz_a + 1, a2, sz_b, id_b))
                for b2 in self.ins1[sz_b][id_b]:
                    s.add(self.make(sz_a, id_a, sz_b + 1, b2))
                ins_n.append(tuple(sorted(s)))
            self.ins1.append(ins_n)

        # Self-check exact duality between del1 and ins1
        for n in range(1, max_n):
            from_ins = set()
            for u, vs in enumerate(self.ins1[n]):
                for v in vs:
                    from_ins.add((u, v))
            from_del = set()
            for v, us in enumerate(self.del1[n + 1]):
                for u in us:
                    from_del.add((u, v))
            assert from_ins == from_del, f"Unordered del1/ins1 duality failed at n={n}"

    def make(self, sz1, id1, sz2, id2):
        if sz1 > sz2 or (sz1 == sz2 and id1 > id2):
            return self.pair_to_id[sz1 + sz2][(sz2, id2, sz1, id1)]
        return self.pair_to_id[sz1 + sz2][(sz1, id1, sz2, id2)]

    def delk(self, n, tid, k):
        cur = {tid}
        sz = n
        for _ in range(k):
            nxt = set()
            d1 = self.del1[sz]
            for x in cur:
                nxt.update(d1[x])
            cur = nxt
            sz -= 1
        return cur

    def solve_coloring(self, m, b, d, solver_name):
        n_m = len(self.children[m])
        var_of_tid = [-1] * n_m
        next_var = 1
        for t in range(n_m):
            if self.gap[m][t] >= 1:
                var_of_tid[t] = next_var
                next_var += 1

        clauses_set = set()
        # (B) clauses: noncaterpillars of size m + b need a blue noncaterpillar m-restriction
        nb = m + b
        for tid in range(len(self.children[nb])):
            if self.gap[nb][tid] >= 1:
                lits = sorted(-var_of_tid[t] for t in self.delk(nb, tid, b) if var_of_tid[t] > 0)
                if not lits:
                    return None
                clauses_set.add(tuple(lits))

        # (R) clauses: gap >= 2 trees of size m + d need a red noncaterpillar m-restriction
        nd = m + d
        for tid in range(len(self.children[nd])):
            if self.gap[nd][tid] >= 2:
                lits = sorted(var_of_tid[t] for t in self.delk(nd, tid, d) if var_of_tid[t] > 0)
                if not lits:
                    return None
                clauses_set.add(tuple(lits))

        clauses = [list(cl) for cl in clauses_set]
        sat, model = solve_cnf(clauses, solver_name)
        if sat is not True:
            return None
        pos = {lit for lit in model if lit > 0}
        is_red = [var_of_tid[t] > 0 and (var_of_tid[t] in pos) for t in range(n_m)]
        return is_red

    def verify_downward(self, m, b, d, is_red):
        nb = m + b
        b_tests = 0
        b_ok = True
        for tid in range(len(self.children[nb])):
            if self.gap[nb][tid] >= 1:
                b_tests += 1
                if not any(self.gap[m][t] >= 1 and not is_red[t] for t in self.delk(nb, tid, b)):
                    b_ok = False
                    break

        nd = m + d
        r_tests = 0
        r_ok = True
        for tid in range(len(self.children[nd])):
            if self.gap[nd][tid] >= 2:
                r_tests += 1
                if not any(self.gap[m][t] >= 1 and is_red[t] for t in self.delk(nd, tid, d)):
                    r_ok = False
                    break

        return b_ok and r_ok, b_ok, r_ok, b_tests, r_tests

    def verify_upward(self, m, b, d, is_red):
        n_m = len(self.children[m])
        cat_m = self.cat[m]

        # Expand blue noncaterpillars b times and add caterpillars
        cur_b = {t for t in range(n_m) if t != cat_m and not is_red[t]}
        sz = m
        for _ in range(b):
            nxt = set()
            ins = self.ins1[sz]
            for t in cur_b:
                nxt.update(ins[t])
            cur_b = nxt
            sz += 1
        cur_b.add(self.cat[m + b])
        b_ok = (len(cur_b) == len(self.children[m + b]))

        # Expand red noncaterpillars d times and add gap <= 1 trees (1-leaf extensions of caterpillars)
        cur_r = {t for t in range(n_m) if t != cat_m and is_red[t]}
        sz = m
        for _ in range(d):
            nxt = set()
            ins = self.ins1[sz]
            for t in cur_r:
                nxt.update(ins[t])
            cur_r = nxt
            sz += 1
        cur_r.add(self.cat[m + d])
        cur_r.update(self.ins1[m + d - 1][self.cat[m + d - 1]])
        r_ok = (len(cur_r) == len(self.children[m + d]))

        return b_ok and r_ok, b_ok, r_ok


# ---------------------------------------------------------------------------
# 2. Ordered full binary trees (stored up to size 12, streamed at size 13)
# ---------------------------------------------------------------------------

class OrderedTrees:
    def __init__(self, unordered: UnorderedTrees, max_store=12, max_stream=13):
        self.unordered = unordered
        self.max_store = max_store
        self.max_stream = max_stream

        # Catalan counts C[n] = number of ordered full binary trees on n leaves
        self.C = [0] * (max_stream + 1)
        self.C[1] = 1
        for n in range(2, max_stream + 1):
            self.C[n] = sum(self.C[i] * self.C[n - i] for i in range(1, n))

        # Offset tables off[n][l_sz] for O(1) bijection (l_sz, l_id, r_id) <-> tid
        self.off = [None, None]
        for n in range(2, max_stream + 1):
            o = [0] * n
            acc = 0
            for l_sz in range(1, n):
                o[l_sz] = acc
                acc += self.C[l_sz] * self.C[n - l_sz]
            assert acc == self.C[n]
            self.off.append(o)

        # Gap (capped at 2) and unordered projection o_to_u for sizes 1..max_store
        self.gap = [None, bytearray([0])]
        self.to_u = [None, [0]]
        for n in range(2, max_store + 1):
            gp_n = bytearray(self.C[n])
            ou_n = [0] * self.C[n]
            p2i = unordered.pair_to_id[n]
            idx = 0
            for l_sz in range(1, n):
                r_sz = n - l_sz
                gl = self.gap[l_sz]
                gr = self.gap[r_sz]
                oul = self.to_u[l_sz]
                our = self.to_u[r_sz]
                lm1 = l_sz - 1
                rm1 = r_sz - 1
                cr = self.C[r_sz]
                for l_id in range(self.C[l_sz]):
                    g_l = gl[l_id]
                    ua = oul[l_id]
                    for r_id in range(cr):
                        a = lm1 + gr[r_id]
                        b = rm1 + g_l
                        g = a if a < b else b
                        gp_n[idx] = 2 if g > 2 else g
                        ub = our[r_id]
                        if l_sz > r_sz or (l_sz == r_sz and ua > ub):
                            ou_n[idx] = p2i[(r_sz, ub, l_sz, ua)]
                        else:
                            ou_n[idx] = p2i[(l_sz, ua, r_sz, ub)]
                        idx += 1
            assert idx == self.C[n]
            self.gap.append(gp_n)
            self.to_u.append(ou_n)

        # Caterpillars for sizes 1..max_store (built directly, independent of gap)
        self.cats = [None, (0,)]
        for n in range(2, max_store + 1):
            s = set()
            off_l = self.off[n][1]
            off_r = self.off[n][n - 1]
            for c in self.cats[n - 1]:
                s.add(off_l + c)
                s.add(off_r + c)
            self.cats.append(tuple(sorted(s)))
            expected = 1 if n <= 2 else (1 << (n - 2))
            assert len(self.cats[n]) == expected

        # Downward single-leaf deletion del1 for sizes 2..max_store
        self.del1 = [None, [()]]
        for n in range(2, max_store + 1):
            d1_n = []
            off_prev = self.off[n - 1]
            for l_sz in range(1, n):
                r_sz = n - l_sz
                cr = self.C[r_sz]
                cr_prev = self.C[r_sz - 1] if r_sz > 1 else 0
                base_l_minus = off_prev[l_sz - 1] if l_sz > 1 else 0
                base_l_same = off_prev[l_sz] if r_sz > 1 else 0
                d1_l = self.del1[l_sz]
                d1_r = self.del1[r_sz]
                for l_id in range(self.C[l_sz]):
                    ldels = d1_l[l_id] if l_sz > 1 else ()
                    r_off = base_l_same + l_id * cr_prev
                    for r_id in range(cr):
                        if l_sz == 1 and r_sz == 1:
                            res = (0,)
                        elif l_sz == 1:
                            tmp = [r_id]
                            for r2 in d1_r[r_id]:
                                v = base_l_same + r2
                                if v != r_id:
                                    tmp.append(v)
                            res = tuple(tmp)
                        elif r_sz == 1:
                            tmp = [l_id]
                            for l2 in ldels:
                                v = base_l_minus + l2
                                if v != l_id:
                                    tmp.append(v)
                            res = tuple(tmp)
                        else:
                            res = tuple(
                                [base_l_minus + l2 * cr + r_id for l2 in ldels]
                                + [r_off + r2 for r2 in d1_r[r_id]]
                            )
                        d1_n.append(res)
            assert len(d1_n) == self.C[n]
            self.del1.append(d1_n)

        # Upward single-leaf insertion ins1 for sizes 1..max_store-1
        self.ins1 = [None, [(0,)]]
        for n in range(2, max_store):
            ins_n = []
            off_np1 = self.off[n + 1]
            base_left_root = off_np1[1]
            base_right_root = off_np1[n]
            tid = 0
            for l_sz in range(1, n):
                r_sz = n - l_sz
                cr = self.C[r_sz]
                cr_plus = self.C[r_sz + 1]
                base_l_ins = off_np1[l_sz + 1]
                base_r_ins = off_np1[l_sz]
                ins_l = self.ins1[l_sz]
                ins_r = self.ins1[r_sz]
                for l_id in range(self.C[l_sz]):
                    l_list = ins_l[l_id]
                    r_off = base_r_ins + l_id * cr_plus
                    for r_id in range(cr):
                        s = {base_left_root + tid, base_right_root + tid}
                        for l2 in l_list:
                            s.add(base_l_ins + l2 * cr + r_id)
                        for r2 in ins_r[r_id]:
                            s.add(r_off + r2)
                        ins_n.append(tuple(s))
                        tid += 1
            assert tid == self.C[n]
            self.ins1.append(ins_n)

        # Self-check exact duality between del1 and ins1 on sizes 1..8
        for n in range(1, 9):
            from_ins = set()
            for u, vs in enumerate(self.ins1[n]):
                for v in vs:
                    from_ins.add((u, v))
            from_del = set()
            for v, us in enumerate(self.del1[n + 1]):
                for u in us:
                    from_del.add((u, v))
            assert from_ins == from_del, f"Ordered del1/ins1 duality failed at n={n}"

    def build_quotient(self, m, mode):
        """
        Map every noncaterpillar ordered tree of size m to a 0-based variable index
        (caterpillars map to -1).
        Modes (strictly refining subsets of the ordered colouring space):
          'd1':           stem direction ignored, first fork ordered, children unordered
          'd2':           stem direction ignored, top 2 levels of core ordered
          'stem_ignored': stem direction ignored, full ordered core
          'full':         all ordered noncaterpillars distinct
        """
        if mode == "full":
            q = [-1] * self.C[m]
            nv = 0
            gp = self.gap[m]
            for t in range(self.C[m]):
                if gp[t] >= 1:
                    q[t] = nv
                    nv += 1
            return q, nv

        sub_d1 = None
        if mode == "d2":
            sub_d1 = [None] * (m + 1)
            sub_d1[1] = [0]
            sub_d1[2] = [0]
            for n in range(3, m - 1):
                arr = [None] * self.C[n]
                idx = 0
                for l_sz in range(1, n):
                    r_sz = n - l_sz
                    oul = self.to_u[l_sz]
                    our = self.to_u[r_sz]
                    for l_id in range(self.C[l_sz]):
                        ua = oul[l_id]
                        for r_id in range(self.C[r_sz]):
                            arr[idx] = (l_sz, ua, r_sz, our[r_id])
                            idx += 1
                sub_d1[n] = arr

        keys = [None] * (m + 1)
        for n in range(1, m + 1):
            kn = [None] * self.C[n]
            gp = self.gap[n]
            idx = 0
            for l_sz in range(1, n):
                r_sz = n - l_sz
                oul = self.to_u[l_sz]
                our = self.to_u[r_sz]
                for l_id in range(self.C[l_sz]):
                    for r_id in range(self.C[r_sz]):
                        if gp[idx] >= 1:
                            if l_sz == 1:
                                r, ck = keys[r_sz][r_id]
                                kn[idx] = (r + 1, ck)
                            elif r_sz == 1:
                                r, ck = keys[l_sz][l_id]
                                kn[idx] = (r + 1, ck)
                            else:
                                if mode == "d1":
                                    kn[idx] = (0, (l_sz, oul[l_id], r_sz, our[r_id]))
                                elif mode == "d2":
                                    kn[idx] = (0, (l_sz, sub_d1[l_sz][l_id], r_sz, sub_d1[r_sz][r_id]))
                                elif mode == "stem_ignored":
                                    kn[idx] = (0, (n, idx))
                        idx += 1
            keys[n] = kn

        key_to_id = {}
        q = [-1] * self.C[m]
        for t, k in enumerate(keys[m]):
            if k is not None:
                vid = key_to_id.get(k)
                if vid is None:
                    vid = len(key_to_id)
                    key_to_id[k] = vid
                q[t] = vid
        return q, len(key_to_id)

    def solve_coloring(self, m, solver_name):
        """Solve ordered (B) and (R) for b=1, d=2 using progressive quotient hierarchy."""
        modes = [("d1", 50000), ("d2", 100000), ("stem_ignored", 200000), ("full", None)]
        if m <= 8:
            modes = [("full", None)]

        for mode, conf_limit in modes:
            q_of_tid, num_vars = self.build_quotient(m, mode)
            if num_vars <= 2500:
                res, model = self._solve_bitmask(m, q_of_tid, solver_name, conf_limit)
            else:
                res, model = self._solve_streaming(m, q_of_tid, solver_name, conf_limit)
            if res is True:
                pos = {lit for lit in model if lit > 0}
                is_red = [q_of_tid[t] >= 0 and ((q_of_tid[t] + 1) in pos) for t in range(self.C[m])]
                return is_red, mode, num_vars
        return None, None, 0

    def _solve_bitmask(self, m, q_of_tid, solver_name, conf_limit):
        mp1 = m + 1
        mp2 = m + 2
        mask_mp1 = [0] * self.C[mp1]
        b_masks = set()
        gp_mp1 = self.gap[mp1]
        d1_mp1 = self.del1[mp1]
        for u in range(self.C[mp1]):
            msk = 0
            for v in d1_mp1[u]:
                qv = q_of_tid[v]
                if qv >= 0:
                    msk |= 1 << qv
            mask_mp1[u] = msk
            if gp_mp1[u] >= 1:
                if msk == 0:
                    return False, None
                b_masks.add(msk)

        r_masks = set()
        off_mp1 = self.off[mp1]
        for l_sz in range(1, mp2):
            r_sz = mp2 - l_sz
            gl = self.gap[l_sz]
            gr = self.gap[r_sz]
            cr = self.C[r_sz]
            cr_prev = self.C[r_sz - 1] if r_sz > 1 else 0
            base_l_minus = off_mp1[l_sz - 1] if l_sz > 1 else 0
            base_l_same = off_mp1[l_sz] if r_sz > 1 else 0
            lm1 = l_sz - 1
            rm1 = r_sz - 1
            d1_l = self.del1[l_sz]
            d1_r = self.del1[r_sz]
            for l_id in range(self.C[l_sz]):
                g_l = gl[l_id]
                ldels = d1_l[l_id] if l_sz > 1 else ()
                r_off = base_l_same + l_id * cr_prev
                for r_id in range(cr):
                    if lm1 + gr[r_id] < 2 or rm1 + g_l < 2:
                        continue
                    msk = 0
                    if l_sz == 1:
                        msk |= mask_mp1[r_id]
                        for r2 in d1_r[r_id]:
                            msk |= mask_mp1[base_l_same + r2]
                    elif r_sz == 1:
                        msk |= mask_mp1[l_id]
                        for l2 in ldels:
                            msk |= mask_mp1[base_l_minus + l2]
                    else:
                        for l2 in ldels:
                            msk |= mask_mp1[base_l_minus + l2 * cr + r_id]
                        for r2 in d1_r[r_id]:
                            msk |= mask_mp1[r_off + r2]
                    if msk == 0:
                        return False, None
                    r_masks.add(msk)

        clauses = [mask_to_lits(msk, -1) for msk in b_masks]
        clauses.extend(mask_to_lits(msk, 1) for msk in r_masks)
        return solve_cnf(clauses, solver_name, conf_limit=conf_limit)

    def _solve_streaming(self, m, q_of_tid, solver_name, conf_limit):
        mp1 = m + 1
        mp2 = m + 2
        noncat_mp1 = [None] * self.C[mp1]
        gp_mp1 = self.gap[mp1]
        d1_mp1 = self.del1[mp1]
        with Solver(name=solver_name) as s:
            for u in range(self.C[mp1]):
                vs = tuple(sorted({q_of_tid[v] + 1 for v in d1_mp1[u] if q_of_tid[v] >= 0}))
                noncat_mp1[u] = vs
                if gp_mp1[u] >= 1:
                    if not vs:
                        return False, None
                    s.add_clause([-x for x in vs])

            off_mp1 = self.off[mp1]
            for l_sz in range(1, mp2):
                r_sz = mp2 - l_sz
                gl = self.gap[l_sz]
                gr = self.gap[r_sz]
                cr = self.C[r_sz]
                cr_prev = self.C[r_sz - 1] if r_sz > 1 else 0
                base_l_minus = off_mp1[l_sz - 1] if l_sz > 1 else 0
                base_l_same = off_mp1[l_sz] if r_sz > 1 else 0
                lm1 = l_sz - 1
                rm1 = r_sz - 1
                d1_l = self.del1[l_sz]
                d1_r = self.del1[r_sz]
                for l_id in range(self.C[l_sz]):
                    g_l = gl[l_id]
                    ldels = d1_l[l_id] if l_sz > 1 else ()
                    r_off = base_l_same + l_id * cr_prev
                    for r_id in range(cr):
                        if lm1 + gr[r_id] < 2 or rm1 + g_l < 2:
                            continue
                        cl = set()
                        if l_sz == 1:
                            cl.update(noncat_mp1[r_id])
                            for r2 in d1_r[r_id]:
                                cl.update(noncat_mp1[base_l_same + r2])
                        elif r_sz == 1:
                            cl.update(noncat_mp1[l_id])
                            for l2 in ldels:
                                cl.update(noncat_mp1[base_l_minus + l2])
                        else:
                            for l2 in ldels:
                                cl.update(noncat_mp1[base_l_minus + l2 * cr + r_id])
                            for r2 in d1_r[r_id]:
                                cl.update(noncat_mp1[r_off + r2])
                        if not cl:
                            return False, None
                        s.add_clause(list(cl))

            if conf_limit is not None:
                try:
                    s.conf_budget(conf_limit)
                    res = s.solve_limited()
                except NotImplementedError:
                    res = s.solve()
            else:
                res = s.solve()
            if res is True:
                return True, s.get_model()
            return res, None

    def solve_shifted_b0(self, m, solver_name):
        """Negative control: shifted threshold b=0, d=2 (s_R = k) at size m (must be UNSAT)."""
        q_of_tid, _ = self.build_quotient(m, "full")
        mp1 = m + 1
        mp2 = m + 2
        with Solver(name=solver_name) as s:
            # b = 0: every noncaterpillar of size m must be blue
            for t in range(self.C[m]):
                if q_of_tid[t] >= 0:
                    s.add_clause([-(q_of_tid[t] + 1)])
            noncat_mp1 = [
                tuple(sorted({q_of_tid[v] + 1 for v in self.del1[mp1][u] if q_of_tid[v] >= 0}))
                for u in range(self.C[mp1])
            ]
            off_mp1 = self.off[mp1]
            for l_sz in range(1, mp2):
                r_sz = mp2 - l_sz
                gl = self.gap[l_sz]
                gr = self.gap[r_sz]
                cr = self.C[r_sz]
                cr_prev = self.C[r_sz - 1] if r_sz > 1 else 0
                base_l_minus = off_mp1[l_sz - 1] if l_sz > 1 else 0
                base_l_same = off_mp1[l_sz] if r_sz > 1 else 0
                lm1 = l_sz - 1
                rm1 = r_sz - 1
                d1_l = self.del1[l_sz]
                d1_r = self.del1[r_sz]
                for l_id in range(self.C[l_sz]):
                    g_l = gl[l_id]
                    ldels = d1_l[l_id] if l_sz > 1 else ()
                    r_off = base_l_same + l_id * cr_prev
                    for r_id in range(cr):
                        if lm1 + gr[r_id] < 2 or rm1 + g_l < 2:
                            continue
                        cl = set()
                        if l_sz == 1:
                            cl.update(noncat_mp1[r_id])
                            for r2 in d1_r[r_id]:
                                cl.update(noncat_mp1[base_l_same + r2])
                        elif r_sz == 1:
                            cl.update(noncat_mp1[l_id])
                            for l2 in ldels:
                                cl.update(noncat_mp1[base_l_minus + l2])
                        else:
                            for l2 in ldels:
                                cl.update(noncat_mp1[base_l_minus + l2 * cr + r_id])
                            for r2 in d1_r[r_id]:
                                cl.update(noncat_mp1[r_off + r2])
                        if not cl:
                            return False
                        s.add_clause(list(cl))
            return s.solve() is True

    def verify_downward(self, m, is_red):
        mp1 = m + 1
        mp2 = m + 2
        gp_m = self.gap[m]
        gp_mp1 = self.gap[mp1]
        d1_mp1 = self.del1[mp1]

        b_tests = 0
        b_ok = True
        has_red_mp1 = bytearray(self.C[mp1])
        for u in range(self.C[mp1]):
            dels = d1_mp1[u]
            has_blue = False
            has_red = False
            for v in dels:
                if gp_m[v] >= 1:
                    if is_red[v]:
                        has_red = True
                    else:
                        has_blue = True
            if has_red:
                has_red_mp1[u] = 1
            if gp_mp1[u] >= 1:
                b_tests += 1
                if not has_blue:
                    b_ok = False

        r_tests = 0
        r_ok = True
        off_mp1 = self.off[mp1]
        for l_sz in range(1, mp2):
            r_sz = mp2 - l_sz
            gl = self.gap[l_sz]
            gr = self.gap[r_sz]
            cr = self.C[r_sz]
            cr_prev = self.C[r_sz - 1] if r_sz > 1 else 0
            base_l_minus = off_mp1[l_sz - 1] if l_sz > 1 else 0
            base_l_same = off_mp1[l_sz] if r_sz > 1 else 0
            lm1 = l_sz - 1
            rm1 = r_sz - 1
            d1_l = self.del1[l_sz]
            d1_r = self.del1[r_sz]
            for l_id in range(self.C[l_sz]):
                g_l = gl[l_id]
                ldels = d1_l[l_id] if l_sz > 1 else ()
                r_off = base_l_same + l_id * cr_prev
                for r_id in range(cr):
                    if lm1 + gr[r_id] < 2 or rm1 + g_l < 2:
                        continue
                    r_tests += 1
                    found = False
                    if l_sz == 1:
                        if has_red_mp1[r_id]:
                            found = True
                        else:
                            for r2 in d1_r[r_id]:
                                if has_red_mp1[base_l_same + r2]:
                                    found = True
                                    break
                    elif r_sz == 1:
                        if has_red_mp1[l_id]:
                            found = True
                        else:
                            for l2 in ldels:
                                if has_red_mp1[base_l_minus + l2]:
                                    found = True
                                    break
                    else:
                        for l2 in ldels:
                            if has_red_mp1[base_l_minus + l2 * cr + r_id]:
                                found = True
                                break
                        if not found:
                            for r2 in d1_r[r_id]:
                                if has_red_mp1[r_off + r2]:
                                    found = True
                                    break
                    if not found:
                        r_ok = False

        return b_ok and r_ok, b_ok, r_ok, b_tests, r_tests

    def verify_upward(self, m, is_red):
        mp1 = m + 1
        mp2 = m + 2
        cat_m = set(self.cats[m])
        ins_m = self.ins1[m]

        # (B) upward: expand blue noncaterpillars once + add caterpillars of size m+1
        cov_b = bytearray(self.C[mp1])
        red_mp1 = bytearray(self.C[mp1])
        for t in range(self.C[m]):
            if t in cat_m:
                continue
            if is_red[t]:
                for u in ins_m[t]:
                    red_mp1[u] = 1
            else:
                for u in ins_m[t]:
                    cov_b[u] = 1
        for c in self.cats[mp1]:
            cov_b[c] = 1
        b_ok = (sum(cov_b) == self.C[mp1])

        # (R) upward: expand (red_mp1 union cats[m+1]) once to size m+2
        seed_mp1 = bytearray(red_mp1)
        for c in self.cats[mp1]:
            seed_mp1[c] = 1

        cov_r = bytearray(self.C[mp2])
        off_mp2 = self.off[mp2]
        base_left_root = off_mp2[1]
        base_right_root = off_mp2[mp1]
        tid = 0
        for l_sz in range(1, mp1):
            r_sz = mp1 - l_sz
            cr = self.C[r_sz]
            cr_plus = self.C[r_sz + 1]
            base_l_ins = off_mp2[l_sz + 1]
            base_r_ins = off_mp2[l_sz]
            ins_l = self.ins1[l_sz]
            ins_r = self.ins1[r_sz]
            for l_id in range(self.C[l_sz]):
                l_list = ins_l[l_id]
                r_off = base_r_ins + l_id * cr_plus
                for r_id in range(cr):
                    if seed_mp1[tid]:
                        cov_r[base_left_root + tid] = 1
                        cov_r[base_right_root + tid] = 1
                        for l2 in l_list:
                            cov_r[base_l_ins + l2 * cr + r_id] = 1
                        for r2 in ins_r[r_id]:
                            cov_r[r_off + r2] = 1
                    tid += 1
        assert tid == self.C[mp1]
        r_ok = (sum(cov_r) == self.C[mp2])
        return b_ok and r_ok, b_ok, r_ok


# ---------------------------------------------------------------------------
# 3. Infinite rule (m >= 15) via exact finite-state tree-join profile closure
# ---------------------------------------------------------------------------

def clip_sz(x):
    return x if x <= 16 else (17 if (x & 1) else 18)


def in_I(sa, sb, m_par):
    if sb == 2:
        return False
    if m_par == 1:  # odd m: {3, 5, 8, 10, ..., m-3}
        if sa < 8:
            return sa == 3 or sa == 5
        return (sa & 1) == 0
    else:           # even m: {3, 5, 8, 11, ..., m-3}
        if sa < 11:
            return sa == 3 or sa == 5 or sa == 8
        return (sa & 1) == 1


def in_J(sa, m1_par):
    if m1_par == 1:  # odd m: {2, 4, 6, ..., m-3}
        return (sa & 1) == 0
    else:            # even m: {2, 4, 6, 7, 9, ..., m-3}
        if sa < 7:
            return sa == 2 or sa == 4 or sa == 6
        return (sa & 1) == 1


def state_colour(st):
    if st is None:
        return None
    sz, gap, stem, h4, c0, c1 = st
    assert sz >= 15, f"state_colour called below size 15: {st}"
    if gap == 0:
        return None
    if stem == 0:
        return "R" if c0 else "B"
    if stem == 1:
        return "R" if c1 else "B"
    if h4:
        return "B"
    if (sz & 1) == 1:  # odd m: S_m = {3, 6, 8, ..., m-5}
        is_red = (stem == 3) or (stem >= 6 and (stem & 1) == 0)
    else:              # even m: S_m = {3, 5, 7, ..., m-5}
        is_red = (stem >= 3) and ((stem & 1) == 1)
    return "R" if is_red else "B"


def check_infinite_rule(mark_stems=(1, 4)):
    mark_set = frozenset(mark_stems)
    join_cache = {}

    def join_state(sa, sb):
        key = (sa, sb)
        res = join_cache.get(key)
        if res is not None or key in join_cache:
            return res
        if sa is None:
            res = sb
        elif sb is None:
            res = sa
        else:
            sza, ga, sta, h4a, c0a, c1a = sa
            szb, gb, stb, h4b, c0b, c1b = sb
            sz = clip_sz(sza + szb)
            a = sza - 1 + gb
            b = szb - 1 + ga
            g = a if a < b else b
            if g > 2:
                g = 2
            if g == 0:
                res = (sz, 0, -1, False, None, None)
            elif sza >= 2 and szb >= 2:
                h4 = (sza == 2 and szb == 2)
                ma = (ga >= 1) and (h4a or (sta in mark_set))
                mb = (gb >= 1) and (h4b or (stb in mark_set))
                rev = ((sza == 2 or sza == 3) and mb) or ((szb == 2 or szb == 3) and ma)
                m_par = (sza + szb) & 1
                c0 = in_I(sza, szb, m_par) ^ rev
                c1 = in_J(sza, m_par ^ 1) ^ rev
                res = (sz, g, 0, h4, c0, c1)
            else:
                child = sb if sza == 1 else sa
                _, _, stc, h4c, _, c1c = child
                rn = stc + 1
                if rn >= 6:
                    rn = 6 + (rn & 1)
                c1 = c1c if rn == 1 else None
                res = (sz, g, rn, h4c, None, c1)
        join_cache[key] = res
        return res

    large_state_cache = {}

    def join_large_state(sza, szb):
        key = (sza, szb)
        res = large_state_cache.get(key)
        if res is None:
            sz = clip_sz(sza + szb)
            m_par = (sza + szb) & 1
            res = (sz, 2, 0, False, in_I(sza, szb, m_par), in_J(sza, m_par ^ 1))
            large_state_cache[key] = res
        return res

    def join_profile(pa, pb):
        sa, d1a, d2a = pa
        sb, d1b, d2b = pb
        st = join_state(sa, sb)
        d1 = {join_state(a1, sb) for a1 in d1a}
        for b1 in d1b:
            d1.add(join_state(sa, b1))
        d2 = {join_state(a2, sb) for a2 in d2a}
        for a1 in d1a:
            for b1 in d1b:
                d2.add(join_state(a1, b1))
        for b2 in d2b:
            d2.add(join_state(sa, b2))
        return (st, frozenset(d1), frozenset(d2))

    def join_large_sig(sig_a, sig_b):
        sa, d1a, d2a = sig_a
        sb, d1b, d2b = sig_b
        st = join_large_state(sa, sb)
        d1 = {join_large_state(a1, sb) for a1 in d1a}
        for b1 in d1b:
            d1.add(join_large_state(sa, b1))
        d2 = {join_large_state(a2, sb) for a2 in d2a}
        for a1 in d1a:
            for b1 in d1b:
                d2.add(join_large_state(a1, b1))
        for b2 in d2b:
            d2.add(join_large_state(sa, b2))
        return (st, frozenset(d1), frozenset(d2))

    leaf_state = (1, 0, -1, False, None, None)
    leaf_profile = (leaf_state, frozenset([None]), frozenset())

    seen = {leaf_profile}
    queue = deque([leaf_profile])
    small_list = []
    all_list = []
    large_sigs = set()
    large_sig_list = []

    def add_profile(p):
        if p not in seen:
            seen.add(p)
            queue.append(p)

    while queue:
        p = queue.popleft()
        sz = p[0][0]
        if sz <= 5:
            small_list.append(p)
            all_list.append(p)
            for q in all_list:
                add_profile(join_profile(p, q))
                if q is not p:
                    add_profile(join_profile(q, p))
        else:
            all_list.append(p)
            for q in small_list:
                add_profile(join_profile(p, q))
                add_profile(join_profile(q, p))
            sig = (sz, frozenset(x[0] for x in p[1]), frozenset(x[0] for x in p[2]))
            if sig not in large_sigs:
                large_sigs.add(sig)
                large_sig_list.append(sig)
                for sig2 in large_sig_list:
                    add_profile(join_large_sig(sig, sig2))
                    if sig2 is not sig:
                        add_profile(join_large_sig(sig2, sig))

    # Machine-verify the large-state projection on every encountered basic state pair with sz >= 4
    basic_states = set()
    for st, d1, d2 in seen:
        basic_states.add(st)
        for x in d1:
            if x is not None:
                basic_states.add(x)
        for x in d2:
            if x is not None:
                basic_states.add(x)

    large_basics = [x for x in basic_states if x[0] >= 4]
    projection_ok = True
    for a in large_basics:
        for b in large_basics:
            if join_state(a, b) != join_large_state(a[0], b[0]):
                projection_ok = False
                break
        if not projection_ok:
            break

    # Evaluate (B) at sz >= 16, gap >= 1 and (R) at sz >= 17, gap >= 2
    b_checked = 0
    r_checked = 0
    b_fails = 0
    r_fails = 0
    for st, d1, d2 in seen:
        sz, gap = st[0], st[1]
        if sz >= 16 and gap >= 1:
            b_checked += 1
            if not any(state_colour(u) == "B" for u in d1):
                b_fails += 1
        if sz >= 17 and gap >= 2:
            r_checked += 1
            if not any(state_colour(u) == "R" for u in d2):
                r_fails += 1

    passed = projection_ok and (b_fails == 0) and (r_fails == 0)
    return {
        "passed": passed,
        "projection_ok": projection_ok,
        "profiles": len(seen),
        "basic_states": len(basic_states),
        "large_sigs": len(large_sigs),
        "b_checked": b_checked,
        "r_checked": r_checked,
        "b_fails": b_fails,
        "r_fails": r_fails,
    }


# ---------------------------------------------------------------------------
# Main driver
# ---------------------------------------------------------------------------

def main():
    t0 = time.time()
    solver_name = pick_solver_name()
    print(f"Using PySAT solver: {solver_name}")

    ut = UnorderedTrees(max_n=16)
    ot = OrderedTrees(ut, max_store=12, max_stream=13)
    print(f"Built unordered (1..16) and ordered (1..12, streaming 13) trees in {time.time() - t0:.2f}s")

    finite_ok = True
    table_counts_ok = True
    found_colorings = {}
    finite_summary = []

    for m in range(6, 15):
        conv, b, d, exp_shapes, exp_b, exp_r = PAPER_TABLE[m]
        tm = time.time()
        if conv == "unordered":
            shapes = len(ut.children[m])
            is_red = ut.solve_coloring(m, b, d, solver_name)
            if is_red is None:
                print(f"m={m} (unordered): SAT FAILED")
                finite_ok = False
                continue
            down_ok, down_b, down_r, b_tests, r_tests = ut.verify_downward(m, b, d, is_red)
            up_ok, up_b, up_r = ut.verify_upward(m, b, d, is_red)
            mode_note = "unordered"
        else:
            shapes = ot.C[m]
            is_red, mode, nvars = ot.solve_coloring(m, solver_name)
            if is_red is None:
                print(f"m={m} (ordered): SAT FAILED")
                finite_ok = False
                continue
            down_ok, down_b, down_r, b_tests, r_tests = ot.verify_downward(m, is_red)
            up_ok, up_b, up_r = ot.verify_upward(m, is_red)
            mode_note = f"ordered[{mode}:{nvars}v]"

        counts_match = (shapes == exp_shapes and b_tests == exp_b and r_tests == exp_r)
        if not counts_match:
            table_counts_ok = False
        row_ok = down_ok and up_ok and counts_match
        if not row_ok:
            finite_ok = False
        red_cnt = sum(1 for x in is_red if x)
        found_colorings[m] = is_red
        finite_summary.append(f"m={m}({red_cnt}R)")
        print(
            f"m={m:2d} {mode_note:22s} shapes={shapes:5d} red={red_cnt:5d} "
            f"B={b_tests:5d} R={r_tests:6d} counts={counts_match} "
            f"down={down_ok} up={up_ok} ({time.time() - tm:.2f}s)"
        )

    # Infinite rule check (m >= 15)
    ti = time.time()
    inf_res = check_infinite_rule(mark_stems=(1, 4))
    print(
        f"Infinite m>=15 rule: passed={inf_res['passed']} profiles={inf_res['profiles']} "
        f"proj_ok={inf_res['projection_ok']} B_fails={inf_res['b_fails']}/{inf_res['b_checked']} "
        f"R_fails={inf_res['r_fails']}/{inf_res['r_checked']} ({time.time() - ti:.2f}s)"
    )

    # Negative controls (every control MUST be rejected)
    tc = time.time()
    ctrl_results = {}

    # Control 1: m=8 ordered all-blue noncaterpillars (must fail R in both verifiers)
    all_blue_8 = [False] * ot.C[8]
    c1_down = ot.verify_downward(8, all_blue_8)[0]
    c1_up = ot.verify_upward(8, all_blue_8)[0]
    ctrl_results["m8_all_blue_rejected"] = (not c1_down) and (not c1_up)

    # Control 2: m=8 ordered all-red noncaterpillars (must fail B in both verifiers)
    all_red_8 = [ot.gap[8][t] >= 1 for t in range(ot.C[8])]
    c2_down = ot.verify_downward(8, all_red_8)[0]
    c2_up = ot.verify_upward(8, all_red_8)[0]
    ctrl_results["m8_all_red_rejected"] = (not c2_down) and (not c2_up)

    # Control 3: m=14 unordered all-blue noncaterpillars (must fail R in both verifiers)
    all_blue_14 = [False] * len(ut.children[14])
    c3_down = ut.verify_downward(14, 1, 2, all_blue_14)[0]
    c3_up = ut.verify_upward(14, 1, 2, all_blue_14)[0]
    ctrl_results["m14_all_blue_rejected"] = (not c3_down) and (not c3_up)

    # Control 4: shifted threshold b=0, d=2 (s_R = k) at m=8 ordered (must be UNSAT)
    c4_sat = ot.solve_shifted_b0(8, solver_name)
    ctrl_results["m8_shifted_b0_rejected"] = (not c4_sat)

    # Control 5: infinite rule without r=4 mark (must fail R in profile closure)
    inf_ctrl = check_infinite_rule(mark_stems=(1,))
    ctrl_results["inf_no_r4_mark_rejected"] = (not inf_ctrl["passed"]) and (inf_ctrl["r_fails"] > 0)

    all_controls_rejected = all(ctrl_results.values())
    print(
        f"Negative controls ({time.time() - tc:.2f}s): {ctrl_results}, "
        f"inf_no_r4_mark R_fails={inf_ctrl['r_fails']}/{inf_ctrl['r_checked']}"
    )

    overall_ok = finite_ok and table_counts_ok and inf_res["passed"]
    out = {
        "result": "HOLDS" if overall_ok else "FAILS",
        "checked": (
            "m=6..14 (k=5..13) tree counts vs Section 6 table, SAT colourings verified by both "
            "downward leaf-deletion and upward leaf-insertion, and m>=15 (k>=14) Section 3 rule "
            "verified for all m>=15 by exact tree-join profile closure"
        ),
        "not_checked": (
            "Section 1-3 reduction from hypergraph stepping-up to tree tests (B)/(R), "
            "and external Ramsey bounds cited in Corollaries 4-6"
        ),
        "control": "REJECTED" if all_controls_rejected else "ACCEPTED",
        "numbers": (
            f"solver={solver_name}; finite={','.join(finite_summary)}; "
            f"table_counts_match={table_counts_ok}; inf_profiles={inf_res['profiles']}; "
            f"inf_no_r4_r_fails={inf_ctrl['r_fails']}; elapsed={time.time() - t0:.2f}s"
        ),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
