import itertools
import json

def gen_antichains(n):
    subsets = []
    for mask in range(1 << n):
        s = frozenset(i + 1 for i in range(n) if (mask >> i) & 1)
        subsets.append(s)
    subsets.sort(key=lambda s: (len(s), sorted(s)))

    def rec(idx, chosen):
        if idx == len(subsets):
            if chosen:
                yield frozenset(chosen)
            return
        S = subsets[idx]
        yield from rec(idx + 1, chosen)
        if all(not (S <= T or T <= S) for T in chosen):
            yield from rec(idx + 1, chosen + [S])

    yield from rec(0, [])

_clutter_cache = {}

def get_clutters(n):
    if n not in _clutter_cache:
        _clutter_cache[n] = list(gen_antichains(n))
    return _clutter_cache[n]

def get_extremals(n):
    extremals = set()
    S_n = frozenset(frozenset([i]) for i in range(1, n + 1))
    coS_n = frozenset(frozenset(j for j in range(1, n + 1) if j != i) for i in range(1, n + 1))
    extremals.add(S_n)
    extremals.add(coS_n)
    if n == 4:
        base_C4 = frozenset([frozenset([1, 2]), frozenset([2, 3]), frozenset([3, 4]), frozenset([4, 1])])
        for perm in itertools.permutations(range(1, n + 1)):
            H = frozenset(frozenset(perm[i - 1] for i in e) for e in base_C4)
            extremals.add(H)
    return extremals

def count_isolating(H, n, d, g):
    count = 0
    for w in itertools.product(range(1, d + 1), repeat=n):
        min_w = None
        min_count = 0
        for e in H:
            weight = sum(g[w[i - 1] - 1] for i in e)
            if min_w is None or weight < min_w:
                min_w = weight
                min_count = 1
            elif weight == min_w:
                min_count += 1
        if min_count == 1:
            count += 1
    return count

def count_isolating_layer1(H, n, d, g):
    count = 0
    for w in itertools.product(range(1, d + 1), repeat=n):
        if min(w) != 1:
            continue
        min_w = None
        min_count = 0
        for e in H:
            weight = sum(g[w[i - 1] - 1] for i in e)
            if min_w is None or weight < min_w:
                min_w = weight
                min_count = 1
            elif weight == min_w:
                min_count += 1
        if min_count == 1:
            count += 1
    return count

def count_isolating_X(H, n, d, g):
    count = 0
    for w in itertools.product(range(1, d + 1), repeat=n):
        if min(w) != 1:
            continue
        if all(x == 1 for x in w):
            continue
        min_w = None
        min_count = 0
        for e in H:
            weight = sum(g[w[i - 1] - 1] for i in e)
            if min_w is None or weight < min_w:
                min_w = weight
                min_count = 1
            elif weight == min_w:
                min_count += 1
        if min_count == 1:
            count += 1
    return count

def floor_bound(n, d):
    return n * sum(j ** (n - 1) for j in range(d))

def layer1_bound(n, d):
    return n * (d - 1) ** (n - 1)

def check_profile(n, d, g, extremals):
    clutters = get_clutters(n)
    counts = []
    for H in clutters:
        c = count_isolating(H, n, d, g)
        c1 = count_isolating_layer1(H, n, d, g)
        cX = count_isolating_X(H, n, d, g)
        counts.append((H, c, c1, cX))
    min_c = min(c for _, c, _, _ in counts)
    floor = floor_bound(n, d)
    l1b = layer1_bound(n, d)
    for H, c, c1, cX in counts:
        if c < floor:
            return False, f"total bound fails for H={H}"
        if c1 < l1b:
            return False, f"layer1 bound fails for H={H}"
        if cX < l1b:
            return False, f"X bound fails for H={H}"
    for H in extremals:
        found = False
        for H2, c, c1, cX in counts:
            if H2 == H:
                found = True
                if c != floor:
                    return False, f"extremal {H} does not attain floor: {c} != {floor}"
                break
        if not found:
            return False, f"extremal {H} not in clutters"
    minimizers = set(H for H, c, _, _ in counts if c == floor)
    if minimizers != extremals:
        return False, f"minimizers != extremals: extra={minimizers - extremals}, missing={extremals - minimizers}"
    S_n = frozenset(frozenset([i]) for i in range(1, n + 1))
    for H, c, c1, cX in counts:
        if H == S_n:
            if c1 != l1b or cX != l1b:
                return False, f"S_n layer1/X sharpness fails: c1={c1}, cX={cX}, expected={l1b}"
            break
    W1_size = d ** n - (d - 1) ** n
    X_size = W1_size - 1
    if X_size <= 0:
        return False, "X_size <= 0"
    for H, c, c1, cX in counts:
        if l1b * X_size >= cX * W1_size:
            return False, f"conditioning inequality fails for H={H}"
    min_cX = min(cX for _, _, _, cX in counts)
    if min_cX != l1b:
        return False, f"min cX {min_cX} != l1b {l1b}"
    return True, "ok"

def main():
    profiles = []
    for n in [2, 3, 4, 5]:
        for g in [(1, 2), (1, 100), (5, 6)]:
            profiles.append((n, 2, g))
    for n in [2, 3, 4]:
        profiles.append((n, 3, (1, 2, 3)))
        profiles.append((n, 4, (1, 5, 6, 99)))

    expected_ext = {2: 1, 3: 2, 4: 5, 5: 2}
    table1 = {
        (2, 2): (5, 1, 2, 4, 2),
        (3, 2): (19, 2, 3, 4, 1),
        (4, 2): (167, 5, 4, 5, 1),
        (4, 3): (167, 5, 36, 39, 3),
        (4, 4): (167, 5, 144, 150, 6),
        (5, 2): (7580, 2, 5, 6, 1),
    }

    all_ok = True
    results = []
    for n, d, g in profiles:
        extremals = get_extremals(n)
        ok, msg = check_profile(n, d, g, extremals)
        if not ok:
            all_ok = False
            results.append({'n': n, 'd': d, 'g': g, 'ok': False, 'msg': msg})
            continue
        clutters = get_clutters(n)
        counts = []
        for H in clutters:
            c = count_isolating(H, n, d, g)
            counts.append((H, c))
        min_c = min(c for _, c in counts)
        floor = floor_bound(n, d)
        ext_count = len(extremals)
        non_ext_counts = [c for H, c in counts if H not in extremals]
        next_c = min(non_ext_counts) if non_ext_counts else None
        gap = next_c - min_c if next_c is not None else None
        if (n, d) in table1:
            exp = table1[(n, d)]
            D = len(clutters)
            if D != exp[0] or ext_count != exp[1] or min_c != exp[2] or next_c != exp[3] or gap != exp[4]:
                all_ok = False
                results.append({'n': n, 'd': d, 'g': g, 'ok': False,
                                'msg': f'table1 mismatch: got D={D}, ext={ext_count}, B={min_c}, B+={next_c}, gap={gap}; expected {exp}'})
                continue
        results.append({'n': n, 'd': d, 'g': g, 'ok': True, 'D': len(clutters),
                        'ext': ext_count, 'B': min_c, 'Bplus': next_c, 'gap': gap})

    C4 = frozenset([frozenset([1, 2]), frozenset([2, 3]), frozenset([3, 4]), frozenset([4, 1])])
    c4_ok = True
    c4_results = []
    for d in [2, 3, 4, 5]:
        g = tuple(range(1, d + 1))
        c = count_isolating(C4, 4, d, g)
        expected = d * d * (d - 1) * (d - 1)
        nicomachus = 4 * sum(j ** 3 for j in range(d))
        if c != expected or c != nicomachus:
            c4_ok = False
            c4_results.append({'d': d, 'g': g, 'count': c, 'expected': expected, 'nicomachus': nicomachus, 'ok': False})
        else:
            c4_results.append({'d': d, 'g': g, 'count': c, 'expected': expected, 'nicomachus': nicomachus, 'ok': True})
    c = count_isolating(C4, 4, 4, (1, 5, 6, 99))
    if c != 144:
        c4_ok = False
        c4_results.append({'d': 4, 'g': (1, 5, 6, 99), 'count': c, 'expected': 144, 'ok': False})
    else:
        c4_results.append({'d': 4, 'g': (1, 5, 6, 99), 'count': c, 'expected': 144, 'ok': True})

    sn_cosn_ok = True
    sn_cosn_results = []
    for n in [2, 3, 4, 5]:
        S_n = frozenset(frozenset([i]) for i in range(1, n + 1))
        coS_n = frozenset(frozenset(j for j in range(1, n + 1) if j != i) for i in range(1, n + 1))
        for d in [2, 3, 4, 5]:
            g = tuple(range(1, d + 1))
            cS = count_isolating(S_n, n, d, g)
            cCo = count_isolating(coS_n, n, d, g)
            floor = floor_bound(n, d)
            if cS != floor or cCo != floor:
                sn_cosn_ok = False
                sn_cosn_results.append({'n': n, 'd': d, 'S_n': cS, 'coS_n': cCo, 'floor': floor, 'ok': False})
            else:
                sn_cosn_results.append({'n': n, 'd': d, 'S_n': cS, 'coS_n': cCo, 'floor': floor, 'ok': True})

    table2_rows = [(2, 2), (2, 3), (3, 2), (3, 3), (4, 2), (4, 3), (4, 4), (5, 2)]
    table2_expected = {
        (2, 2): (2, 3, 2, 6666, 10000, 5000),
        (2, 3): (4, 5, 4, 8000, 10000, 2500),
        (3, 2): (3, 7, 6, 4285, 5000, 1666),
        (3, 3): (12, 19, 18, 6315, 6666, 555),
        (4, 2): (4, 15, 14, 2666, 2857, 714),
        (4, 3): (32, 65, 64, 4923, 5000, 156),
        (4, 4): (108, 175, 174, 6171, 6206, 57),
        (5, 2): (5, 31, 30, 1612, 1666, 333),
    }
    table2_ok = True
    table2_results = []
    for n, d in table2_rows:
        num = n * (d - 1) ** (n - 1)
        W1 = d ** n - (d - 1) ** n
        X = W1 - 1
        pW1_cents = (10000 * num) // W1
        pX_cents = (10000 * num) // X
        rel_gain_cents = 10000 // X
        exp = table2_expected[(n, d)]
        if (num, W1, X, pW1_cents, pX_cents, rel_gain_cents) != exp:
            table2_ok = False
            table2_results.append({'n': n, 'd': d, 'got': (num, W1, X, pW1_cents, pX_cents, rel_gain_cents), 'expected': exp, 'ok': False})
        else:
            table2_results.append({'n': n, 'd': d, 'got': (num, W1, X, pW1_cents, pX_cents, rel_gain_cents), 'expected': exp, 'ok': True})

    control_ok = True
    control_msgs = []
    corrupted_C4 = frozenset([frozenset([1, 2]), frozenset([2, 3]), frozenset([3, 4]), frozenset([1, 3])])
    c_corrupt = count_isolating(corrupted_C4, 4, 3, (1, 2, 3))
    extremals4 = get_extremals(4)
    if c_corrupt == 36 or corrupted_C4 in extremals4:
        control_ok = False
        control_msgs.append("corrupted C4 not rejected")
    else:
        control_msgs.append("corrupted C4 rejected")
    if floor_bound(4, 3) == 37:
        control_ok = False
        control_msgs.append("shifted floor not rejected")
    else:
        control_msgs.append("shifted floor rejected")
    n_test, d_test, g_test = 3, 2, (1, 2)
    extremals_test = get_extremals(n_test)
    S_n_test = frozenset(frozenset([i]) for i in range(1, n_test + 1))
    corrupted_extremals = set(extremals_test)
    corrupted_extremals.discard(S_n_test)
    ok_corrupt, msg_corrupt = check_profile(n_test, d_test, g_test, corrupted_extremals)
    if ok_corrupt:
        control_ok = False
        control_msgs.append("corrupted extremals set not rejected")
    else:
        control_msgs.append("corrupted extremals set rejected")

    if not (all_ok and c4_ok and sn_cosn_ok and table2_ok and control_ok):
        result = "FAILS"
    else:
        result = "PART"

    out = {
        "result": result,
        "checked": "Exhaustive enumeration of all nonempty clutters for n=2..5 across 18 score profiles; verified min isolating count equals floor n*sum_{j=0}^{d-1} j^{n-1}, extremal labeled counts 1,2,5,2, and Table 1 B/B+/gap for 6 profiles; verified C4 Nicomachus identity for d=2..5 and g=(1,5,6,99) at d=4; verified S_n and coS_n attain total floor for n=2..5,d=2..5; verified layer1 and X bounds, S_n sharpness, conditioning inequality, and Table 2 values for 8 rows.",
        "not_checked": "General all-d proof, Lean formal verification, arbitrary strictly increasing g beyond tested profiles, n>5.",
        "control": "REJECTED" if control_ok else "ACCEPTED",
        "numbers": f"profiles_checked={len(profiles)}, c4_checks={len(c4_results)}, sn_cosn_checks={len(sn_cosn_results)}, table2_checks={len(table2_results)}, all_ok={all_ok}, c4_ok={c4_ok}, sn_cosn_ok={sn_cosn_ok}, table2_ok={table2_ok}, control_ok={control_ok}"
    }
    print(json.dumps(out))

if __name__ == "__main__":
    main()
