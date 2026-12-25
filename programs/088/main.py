import json

def gen_d(max_sq, dim):
    """All integer vectors in Z^dim with sum of squares <= max_sq."""
    res = []
    def rec(pos, rem, cur):
        if pos == dim:
            res.append(tuple(cur))
            return
        maxv = int(rem ** 0.5)
        for v in range(-maxv, maxv + 1):
            rec(pos + 1, rem - v * v, cur + [v])
    rec(0, max_sq, [])
    return res

# All d in Z^8 with ||d||^2 <= 8.  These are the only possible
# scaled horizontal differences X+H for total squared norm <= 2.
D8 = gen_d(8, 8)

def check_lattice(corrupted=False):
    """
    Enumerate all nonzero vectors of squared norm <= 2 in the explicit
    Lambda_11 construction from the paper:
        (B x {0}) + Z(a,e) + Z(b,f) + Z(a+b,g),
    where B = E8 = D8 union (1/2 + D8), a = e1,
    b = (1/2,1/2,1/2,1/2,0,0,0,0), and
    Gram(e,f,g) = [[1,1/2,1/2],[1/2,1,1/2],[1/2,1/2,1]].
    Returns (minimum scaled squared norm N4, count at that minimum).
    N4 = 4 * squared_norm.
    """
    tally = {}

    # Vertical part: v = i e + j f + k g.
    # Its squared norm is V = i^2+j^2+k^2+ij+ik+jk.
    # If V > 2, total squared norm > 2, so skip.
    for i in range(-5, 6):
        for j in range(-5, 6):
            for k in range(-5, 6):
                V = i*i + j*j + k*k + i*j + i*k + j*k
                if V > 2:
                    continue

                # H = 2 * horizontal offset h, where
                # h = i a + j b + k(a+b) = (i+k)a + (j+k)b.
                # a = e1, b = (1/2,1/2,1/2,1/2,0,0,0,0).
                # Thus H = (2i+j+3k, j+k, j+k, j+k, 0,0,0,0).
                H = [2*i + j + 3*k, j + k, j + k, j + k, 0, 0, 0, 0]

                if corrupted:
                    # Deliberate corruption: change the fourth coordinate
                    # of b from 1/2 to 0.  This must be rejected.
                    H[3] = 0

                max_d_sq = 4 * (2 - V)  # since total N4 <= 8

                for d in D8:
                    sd = sum(x*x for x in d)
                    if sd > max_d_sq:
                        continue

                    # X = 2x, where x in B.  We have d = X + H.
                    X = [d[t] - H[t] for t in range(8)]

                    # Check X in 2B.
                    # 2B = {all even, sum ≡ 0 mod 4} ∪ {all odd, sum ≡ 0 mod 4}.
                    all_even = True
                    all_odd = True
                    for x in X:
                        if x % 2 == 0:
                            all_odd = False
                        else:
                            all_even = False
                    if not (all_even or all_odd):
                        continue
                    if sum(X) % 4 != 0:
                        continue

                    N4 = 4 * V + sd
                    if N4 == 0:
                        continue  # zero vector
                    tally[N4] = tally.get(N4, 0) + 1

    if not tally:
        return None, None
    minN4 = min(tally.keys())
    return minN4, tally[minN4]

# Main check
minN4, count = check_lattice(False)
minN4_cor, count_cor = check_lattice(True)

result = "PART" if (minN4 == 8 and count == 438) else "FAILS"
control = "REJECTED" if (minN4_cor != 8 or count_cor != 438) else "ACCEPTED"

print(json.dumps({
    "result": result,
    "checked": "Enumerated all nonzero vectors of squared norm <=2 in the explicit Lambda_11 construction from eq. (laminated); verified minimum squared norm is 2 and exactly 438 shortest vectors.",
    "not_checked": "Upper bound over all 11-dimensional lattices (main theorem) and the computational assumptions from earlier work.",
    "control": control,
    "numbers": f"Lambda_11: min squared norm = {minN4/4 if minN4 else None}, count at min = {count}; corrupted: min squared norm = {minN4_cor/4 if minN4_cor else None}, count at min = {count_cor}"
}))
