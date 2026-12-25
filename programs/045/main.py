import json, os, math, copy

BASE = "./paper/external/zenodo_24253901/Furedi_Through_48_V1_Support/certificates"

def C(n, k):
    if k < 0 or k > n:
        return 0
    return math.comb(n, k)

def check_partition(n, chains):
    N = 1 << n
    W = C(n, n // 2)
    s = (1 << n) / W
    lo = math.floor(s)
    hi = math.ceil(s)

    if len(chains) != W:
        return False, f"chain count {len(chains)} != {W}"

    seen = [0] * N

    for chain in chains:
        if not (lo <= len(chain) <= hi):
            return False, f"chain length {len(chain)} not in [{lo},{hi}]"

        for v in chain:
            if v < 0 or v >= N:
                return False, f"vertex {v} out of range"
            seen[v] += 1
            if seen[v] > 1:
                return False, f"duplicate vertex {v}"

        for i in range(len(chain)):
            for j in range(i + 1, len(chain)):
                a, b = chain[i], chain[j]
                if a == b:
                    return False, f"duplicate in chain {a}"
                if not ((a & ~b) == 0 or (b & ~a) == 0):
                    return False, f"incomparable {a},{b}"

    if any(x != 1 for x in seen):
        missing = [i for i, x in enumerate(seen) if x == 0]
        extra = [i for i, x in enumerate(seen) if x > 1]
        return False, f"coverage not exact: missing {missing[:5]}, extra {extra[:5]}"

    return True, "ok"

def load_chains(n):
    path = os.path.join(BASE, f"chains_{n}.json")
    with open(path, "r") as f:
        data = json.load(f)
    if data.get("n") != n:
        raise ValueError(f"n mismatch in {path}")
    return data["chains"]

def main():
    all_ok = True
    results = []

    for n in range(0, 17):
        try:
            chains = load_chains(n)
            ok, msg = check_partition(n, chains)
        except Exception as e:
            ok, msg = False, str(e)
        results.append((n, ok, msg))
        if not ok:
            all_ok = False
        print(f"n={n}: {'OK' if ok else 'FAIL'} {msg}")

    # Negative control: corrupt a valid partition and require rejection.
    n_ctrl = 3
    chains_ctrl = load_chains(n_ctrl)
    bad = copy.deepcopy(chains_ctrl)
    if len(bad) > 1 and len(bad[0]) > 0:
        bad[0][-1] = bad[1][0]
    else:
        bad[0].append(bad[0][0])
    ok_ctrl, msg_ctrl = check_partition(n_ctrl, bad)
    print(f"control n={n_ctrl}: {'ACCEPTED' if ok_ctrl else 'REJECTED'} {msg_ctrl}")

    # Arithmetic checks from the paper.
    M49 = C(49, 24)
    size9_49 = (1 << 49) - 8 * M49
    size8_49 = 9 * M49 - (1 << 49)
    arith_ok = (
        M49 == 63205303218876 and
        size9_49 == 57307527670304 and
        size8_49 == 5897775548572
    )

    W50 = 2 * M49
    size8_50 = 2 * size8_49
    size9_50 = 2 * size9_49
    arith_ok &= (
        W50 == 126410606437752 and
        size8_50 == 11795551097144 and
        size9_50 == 114615055340608
    )

    W51 = C(51, 25)
    size9_51 = 227792851055272
    size10_51 = 20166415418780
    arith_ok &= (
        W51 == 247959266474052 and
        size9_51 + size10_51 == W51 and
        9 * size9_51 + 10 * size10_51 == (1 << 51)
    )

    W47 = C(47, 23)
    g47 = C(47, 22)
    D = (1 << 46) - 4 * W47
    Delta = W47 - g47
    prop_ok = (
        D + Delta == 7163440958788 and
        C(46, 21) == 6943526580276 and
        (D + Delta) - C(46, 21) == 219914378512
    )

    print(f"arithmetic 49-52: {'OK' if arith_ok else 'FAIL'}")
    print(f"prop49 arithmetic: {'OK' if prop_ok else 'FAIL'}")

    final = {
        "result": "PART" if all_ok and arith_ok and prop_ok else "FAILS",
        "checked": "explicit chain partitions for n=0..16 from attached chains_*.json; arithmetic counts for dimensions 49,50,51 and Proposition 49 deficit",
        "not_checked": "prescribed perfect matching extension for odd n in {1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,51}; existence for n=17..52 beyond arithmetic counts; certificates for dimensions 49 and 51",
        "control": "REJECTED" if not ok_ctrl else "ACCEPTED",
        "numbers": f"n=0..16 partitions checked; M49={M49}; size9_49={size9_49}; size8_49={size8_49}; W51={W51}; prop49_deficit={(D + Delta) - C(46, 21)}"
    }
    print(json.dumps(final))

if __name__ == "__main__":
    main()
