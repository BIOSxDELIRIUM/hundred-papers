import json
from collections import deque


def build_maquette(cells, cover_signs, minimal_cells):
    """Build oriented incidence data (M, rev, inc, pos_lifts_minimal) from cell covers and signs."""
    M = [(c, 1) for c in cells] + [(c, -1) for c in cells]
    rev = {(c, s): (c, -s) for c in cells for s in (1, -1)}
    inc = set()
    for y, x, s in cover_signs:
        assert s in (1, -1)
        inc.add(((y, s), (x, 1)))
        inc.add(((y, -s), (x, -1)))
    pos_lifts_minimal = {(v, 1) for v in minimal_cells}
    return M, rev, inc, pos_lifts_minimal


def build_torus_55():
    """
    Build a 55-cell maquette:
      - 3x3 triangulated torus on (Z/3Z)^2: 9 vertices, 27 edges, 18 triangles (54 cells)
      - 1 three-cell bounded by the 18 coherently oriented triangles
      Total = 55 cells (110 oriented elements).
    """
    verts = [("V", i, j) for i in range(3) for j in range(3)]
    eh = [("EH", i, j) for i in range(3) for j in range(3)]
    ev = [("EV", i, j) for i in range(3) for j in range(3)]
    ed = [("ED", i, j) for i in range(3) for j in range(3)]
    t1 = [("T1", i, j) for i in range(3) for j in range(3)]
    t2 = [("T2", i, j) for i in range(3) for j in range(3)]
    c3 = [("C3", 0, 0)]
    cells = verts + eh + ev + ed + t1 + t2 + c3

    cover_signs = []
    for i in range(3):
        for j in range(3):
            ip = (i + 1) % 3
            jp = (j + 1) % 3
            # Edges oriented from (i,j) to neighbor
            cover_signs.append((("V", i, j), ("EH", i, j), -1))
            cover_signs.append((("V", ip, j), ("EH", i, j), +1))
            cover_signs.append((("V", i, j), ("EV", i, j), -1))
            cover_signs.append((("V", i, jp), ("EV", i, j), +1))
            cover_signs.append((("V", i, j), ("ED", i, j), -1))
            cover_signs.append((("V", ip, jp), ("ED", i, j), +1))
            # Lower-right triangle T1(i,j): (i,j) -> (i+1,j) -> (i+1,j+1) -> (i,j)
            cover_signs.append((("EH", i, j), ("T1", i, j), +1))
            cover_signs.append((("EV", ip, j), ("T1", i, j), +1))
            cover_signs.append((("ED", i, j), ("T1", i, j), -1))
            # Upper-left triangle T2(i,j): (i,j) -> (i+1,j+1) -> (i,j+1) -> (i,j)
            cover_signs.append((("ED", i, j), ("T2", i, j), +1))
            cover_signs.append((("EH", i, jp), ("T2", i, j), -1))
            cover_signs.append((("EV", i, j), ("T2", i, j), -1))
            # 3-cell bounded by all 18 coherently oriented triangles
            cover_signs.append((("T1", i, j), ("C3", 0, 0), +1))
            cover_signs.append((("T2", i, j), ("C3", 0, 0), +1))

    return build_maquette(cells, cover_signs, verts)


def build_corrupted_sign_torus_55():
    """Negative control 1: flip the incidence sign of one triangle-to-3-cell cover."""
    M, rev, inc, pos_lifts_minimal = build_torus_55()
    inc = set(inc)
    t0 = ("T1", 0, 0)
    c0 = ("C3", 0, 0)
    inc.remove(((t0, 1), (c0, 1)))
    inc.remove(((t0, -1), (c0, -1)))
    inc.add(((t0, -1), (c0, 1)))
    inc.add(((t0, 1), (c0, -1)))
    return M, rev, inc, pos_lifts_minimal


def build_sphere_pyramid_55():
    """
    Negative control 2: a 55-cell regular CW 3-ball (13-gonal pyramid):
      - 14 vertices, 26 edges, 14 faces (one 13-gon + 13 triangles) = 54 boundary cells
      - 1 three-cell bounded by S^2 (not a torus).
    """
    verts = [("V", i, 0) for i in range(13)] + [("VA", 0, 0)]
    eb = [("EB", i, 0) for i in range(13)]
    es = [("ES", i, 0) for i in range(13)]
    fb = [("FB", 0, 0)]
    fs = [("FS", i, 0) for i in range(13)]
    c3 = [("C3", 0, 0)]
    cells = verts + eb + es + fb + fs + c3

    cover_signs = []
    for i in range(13):
        ip = (i + 1) % 13
        cover_signs.append((("V", i, 0), ("EB", i, 0), -1))
        cover_signs.append((("V", ip, 0), ("EB", i, 0), +1))
        cover_signs.append((("V", i, 0), ("ES", i, 0), -1))
        cover_signs.append((("VA", 0, 0), ("ES", i, 0), +1))
        cover_signs.append((("EB", i, 0), ("FB", 0, 0), +1))
        cover_signs.append((("EB", i, 0), ("FS", i, 0), -1))
        cover_signs.append((("ES", i, 0), ("FS", i, 0), +1))
        cover_signs.append((("ES", ip, 0), ("FS", i, 0), -1))
        cover_signs.append((("FS", i, 0), ("C3", 0, 0), +1))
    cover_signs.append((("FB", 0, 0), ("C3", 0, 0), +1))

    return build_maquette(cells, cover_signs, verts)


def order_complex(nodes, lt):
    """Build the abstract simplicial complex Delta(Q) of all finite nonempty chains in Q."""
    nodes = list(nodes)
    n = len(nodes)
    out = {i: [j for j in range(n) if (nodes[i], nodes[j]) in lt] for i in range(n)}
    K = {}

    def dfs(chain):
        simplex = tuple(sorted(chain))
        K.setdefault(len(simplex) - 1, set()).add(simplex)
        last = chain[-1]
        for nxt in out[last]:
            dfs(chain + (nxt,))

    for i in range(n):
        dfs((i,))
    return K


def num_connected_components(K):
    verts = [s[0] for s in K.get(0, set())]
    if not verts:
        return 0
    adj = {v: set() for v in verts}
    for a, b in K.get(1, set()):
        adj[a].add(b)
        adj[b].add(a)
    seen = set()
    comps = 0
    for v in verts:
        if v not in seen:
            comps += 1
            q = deque([v])
            seen.add(v)
            while q:
                u = q.popleft()
                for w in adj[u]:
                    if w not in seen:
                        seen.add(w)
                        q.append(w)
    return comps


def is_connected(K):
    return num_connected_components(K) == 1


def is_0_sphere(K):
    return len(K.get(0, set())) == 2 and all(len(ss) == 0 for d, ss in K.items() if d >= 1)


def is_1_sphere(K):
    if any(len(ss) > 0 for d, ss in K.items() if d >= 2):
        return False
    verts = {s[0] for s in K.get(0, set())}
    edges = K.get(1, set())
    if len(verts) < 3 or len(edges) != len(verts):
        return False
    adj = {v: set() for v in verts}
    for a, b in edges:
        if a not in adj or b not in adj or a == b:
            return False
        adj[a].add(b)
        adj[b].add(a)
    if any(len(nbrs) != 2 for nbrs in adj.values()):
        return False
    return is_connected(K)


def vertex_link(K, u):
    lk = {}
    for d, ss in K.items():
        if d == 0:
            continue
        for s in ss:
            if u in s:
                face = tuple(x for x in s if x != u)
                lk.setdefault(d - 1, set()).add(face)
    return lk


def is_closed_2_manifold(K):
    max_dim = max((d for d, ss in K.items() if ss), default=-1)
    if max_dim != 2:
        return False
    verts = {s[0] for s in K.get(0, set())}
    edges = K.get(1, set())
    tris = K.get(2, set())
    if not tris:
        return False
    edge_count = {e: 0 for e in edges}
    vert_in_tri = set()
    for a, b, c in tris:
        vert_in_tri.update((a, b, c))
        for e in ((a, b), (b, c), (a, c)):
            if e not in edge_count:
                return False
            edge_count[e] += 1
    if vert_in_tri != verts:
        return False
    if any(cnt != 2 for cnt in edge_count.values()):
        return False
    for u in verts:
        if not is_1_sphere(vertex_link(K, u)):
            return False
    return True


def is_orientable_closed_2_manifold(K):
    if not is_closed_2_manifold(K) or not is_connected(K):
        return False
    tris = sorted(K[2])
    edge_inc = {e: [] for e in K[1]}
    tri_edges = []
    for ti, (a, b, c) in enumerate(tris):
        es = [((a, b), +1), ((b, c), +1), ((a, c), -1)]
        tri_edges.append(es)
        for e, sgn in es:
            edge_inc[e].append((ti, sgn))
    ori = {0: 1}
    q = deque([0])
    while q:
        u = q.popleft()
        for e, s_u in tri_edges[u]:
            for v, s_v in edge_inc[e]:
                if v == u:
                    continue
                req = -ori[u] * s_u * s_v
                if v in ori:
                    if ori[v] != req:
                        return False
                else:
                    ori[v] = req
                    q.append(v)
    if len(ori) != len(tris):
        return False
    for e, inc_list in edge_inc.items():
        if sum(ori[ti] * sgn for ti, sgn in inc_list) != 0:
            return False
    return True


def rank_mod(rows, ncols, p):
    M = [row[:] for row in rows]
    nrows = len(M)
    r = 0
    for c in range(ncols):
        if r == nrows:
            break
        pivot = None
        for i in range(r, nrows):
            if M[i][c] % p != 0:
                pivot = i
                break
        if pivot is None:
            continue
        M[r], M[pivot] = M[pivot], M[r]
        inv = pow(M[r][c], p - 2, p)
        row_r = M[r]
        for j in range(c, ncols):
            row_r[j] = (row_r[j] * inv) % p
        for i in range(r + 1, nrows):
            factor = M[i][c]
            if factor != 0:
                row_i = M[i]
                for j in range(c, ncols):
                    row_i[j] = (row_i[j] - factor * row_r[j]) % p
        r += 1
    return r


def betti_numbers_mod(K, p):
    max_dim = max((d for d, ss in K.items() if ss), default=-1)
    if max_dim < 0:
        return []
    C = [sorted(K.get(k, set())) for k in range(max_dim + 1)]
    idx = [{s: i for i, s in enumerate(C[k])} for k in range(max_dim + 1)]
    ranks = [0] * (max_dim + 2)
    for k in range(1, max_dim + 1):
        nrows = len(C[k - 1])
        ncols = len(C[k])
        mat = [[0] * ncols for _ in range(nrows)]
        for j, s in enumerate(C[k]):
            for r in range(k + 1):
                face = s[:r] + s[r + 1:]
                i = idx[k - 1][face]
                sgn = 1 if (r % 2 == 0) else (p - 1)
                mat[i][j] = (mat[i][j] + sgn) % p
        ranks[k] = rank_mod(mat, ncols, p)
    return [len(C[k]) - ranks[k] - ranks[k + 1] for k in range(max_dim + 1)]


def verify_torus_counterexample(M, rev, inc, pos_lifts_minimal):
    """
    Independently check all properties of the abstract's 55-cell torus counterexample claim:
      1. Free reversal involution and equivariant immediate incidence relation on M.
      2. Projected relation generates a 55-element poset P with finite principal ideals.
      3. Theorem 1.5 conditions (1), (2), and (4) hold:
         - immediate incidences project exactly to covers of P,
         - unique incident lower orientation for each cover and upper orientation,
         - graded poset P with 1 three-cell,
         - every edge has 2 vertices with opposite signs relative to distinguished lifts,
         - every rank-2 interval is a diamond with opposite incidence-sign products,
         - cellular boundary satisfies d^2 = 0.
      4. Connected boundaries (for dim >= 2), spherical lower intervals for dim <= 2,
         and connected links (open intervals of rank diff >= 3, upper links, and
         simplicial vertex links in the 3-cell boundary).
      5. The 3-cell boundary |Delta(P_{<c})| is a closed connected orientable 2-manifold
         with chi = 0 (genus 1, i.e., a 2-torus T^2) and Betti numbers (1, 2, 1) over F_2
         and F_p, hence NOT homeomorphic to S^2 (so Theorem 1.5 condition (3) fails).
    """
    failures = []
    report = {"failures": failures}

    M_set = set(M)
    if len(M_set) != len(M):
        failures.append("Duplicate elements in M")
    if set(rev.keys()) != M_set or set(rev.values()) != M_set:
        failures.append("Reversal map is not a bijection on M")
        return False, report
    for m in M_set:
        if rev[m] == m or rev[rev[m]] != m:
            failures.append("Reversal map is not a free involution")
            return False, report

    # Equivariance of immediate incidence
    for n, m in inc:
        if n not in M_set or m not in M_set:
            failures.append("Incidence pair outside M")
            return False, report
        if (rev[n], rev[m]) not in inc:
            failures.append("Immediate incidence is not equivariant under reversal")
            return False, report

    # Quotient poset P
    orb_of = {m: frozenset((m, rev[m])) for m in M_set}
    P = sorted(set(orb_of.values()), key=lambda o: min(o))
    report["n_cells"] = len(P)
    if len(P) != 55:
        failures.append(f"Expected 55 cells, got {len(P)}")

    proj = set()
    for n, m in inc:
        u, v = orb_of[n], orb_of[m]
        if u == v:
            failures.append("Self-incidence in quotient")
            return False, report
        proj.add((u, v))

    # Transitive closure via BFS from each element of P
    adj_proj = {x: [] for x in P}
    for y, x in proj:
        adj_proj[y].append(x)
    lt = set()
    for y in P:
        q = deque(adj_proj[y])
        seen = set(adj_proj[y])
        while q:
            cur = q.popleft()
            lt.add((y, cur))
            for nxt in adj_proj[cur]:
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
    if any((x, x) in lt for x in P):
        failures.append("Projected relation has a cycle (does not generate a poset)")
        return False, report

    # Exact cover relation of P
    covers = set()
    for y, x in lt:
        if not any((y, z) in lt and (z, x) in lt for z in P):
            covers.add((y, x))
    report["n_covers"] = len(covers)
    if proj != covers:
        failures.append("Immediate incidences do not project exactly to covers of P")

    # Condition (2): unique lower orientation for each cover and upper orientation
    for y, x in covers:
        for m in x:
            lowers = [n for n in y if (n, m) in inc]
            if len(lowers) != 1:
                failures.append("Cover lacks unique incident lower orientation")
                break

    # Condition (1): finite principal ideals (explicitly built)
    ideals = {x: [y for y in P if y == x or (y, x) in lt] for x in P}
    if any(len(ideals[x]) < 1 for x in P):
        failures.append("Invalid principal ideal")

    # Minimal orbits and distinguished positive lifts
    minimals = [x for x in P if not any((y, x) in lt for y in P)]
    pos_lifts_minimal = set(pos_lifts_minimal)
    if not pos_lifts_minimal.issubset(M_set):
        failures.append("Distinguished lifts not subset of M")
        return False, report
    plus = {}
    for x in P:
        inter = x & pos_lifts_minimal
        if x in minimals:
            if len(inter) != 1:
                failures.append("Minimal orbit does not have a unique distinguished positive lift")
                return False, report
            plus[x] = next(iter(inter))
        else:
            if len(inter) != 0:
                failures.append("Non-minimal orbit has a minimal distinguished lift")
                return False, report
            plus[x] = min(x)

    # Derive incidence signs eps(y, x) directly from inc
    eps = {}
    for y, x in covers:
        if (plus[y], plus[x]) in inc:
            eps[(y, x)] = +1
        elif (rev[plus[y]], plus[x]) in inc:
            eps[(y, x)] = -1
        else:
            failures.append("Missing incidence sign on cover")
            return False, report

    # Check grading
    preds_cover = {x: [y for y in P if (y, x) in covers] for x in P}
    memo_len = {}

    def chain_lengths(x):
        if x in memo_len:
            return memo_len[x]
        if not preds_cover[x]:
            memo_len[x] = {0}
            return memo_len[x]
        res = set()
        for y in preds_cover[x]:
            for L in chain_lengths(y):
                res.add(L + 1)
        memo_len[x] = res
        return res

    dim = {}
    for x in P:
        lens = chain_lengths(x)
        if len(lens) != 1:
            failures.append("Poset P is not graded")
            return False, report
        dim[x] = next(iter(lens))

    dim_counts = {}
    for x in P:
        dim_counts[dim[x]] = dim_counts.get(dim[x], 0) + 1
    report["dim_counts"] = dim_counts

    # Condition (4): edges have 2 vertices with opposite signs
    for e in P:
        if dim[e] == 1:
            vs = [v for v in P if (v, e) in lt]
            if len(vs) != 2 or any((v, e) not in covers for v in vs):
                failures.append("Edge does not have exactly 2 vertex covers")
            elif eps[(vs[0], e)] + eps[(vs[1], e)] != 0:
                failures.append("Edge does not have opposite vertex signs")

    # Condition (4): rank-2 diamonds and opposite sign products
    n_diamonds = 0
    for z in P:
        for x in P:
            if (z, x) in lt and dim[x] - dim[z] == 2:
                n_diamonds += 1
                mids = [y for y in P if (z, y) in lt and (y, x) in lt]
                if len(mids) != 2:
                    failures.append("Rank-2 interval is not a diamond")
                else:
                    y1, y2 = mids
                    if (z, y1) not in covers or (y1, x) not in covers or (z, y2) not in covers or (y2, x) not in covers:
                        failures.append("Diamond intermediate element not a cover")
                    elif eps[(z, y1)] * eps[(y1, x)] + eps[(z, y2)] * eps[(y2, x)] != 0:
                        failures.append("Signed diamond product sum is nonzero")
    report["n_diamonds"] = n_diamonds

    # Explicit d^2 = 0 check across all dimensions k >= 2
    max_cell_dim = max(dim.values())
    for k in range(2, max_cell_dim + 1):
        for x in P:
            if dim[x] != k:
                continue
            for z in P:
                if dim[z] != k - 2:
                    continue
                total = sum(
                    eps[(z, y)] * eps[(y, x)]
                    for y in P
                    if dim[y] == k - 1 and (z, y) in covers and (y, x) in covers
                )
                if total != 0:
                    failures.append(f"Cellular d^2 != 0 at dim {k}")

    # Check single 3-cell and all lower intervals P_{<x}
    three_cells = [x for x in P if dim[x] == 3]
    if len(three_cells) != 1 or max_cell_dim != 3:
        failures.append(f"Expected exactly one 3-cell and max dim 3, got {len(three_cells)} and max dim {max_cell_dim}")
        return False, report
    c3 = three_cells[0]

    all_dim_le2_spherical = True
    all_boundaries_connected = True
    for x in P:
        lower = [y for y in P if (y, x) in lt]
        K_low = order_complex(lower, lt)
        if dim[x] == 0:
            if len(lower) != 0:
                all_dim_le2_spherical = False
        elif dim[x] == 1:
            if not is_0_sphere(K_low):
                all_dim_le2_spherical = False
        elif dim[x] == 2:
            if not is_1_sphere(K_low):
                all_dim_le2_spherical = False
            if not is_connected(K_low):
                all_boundaries_connected = False
        elif dim[x] == 3:
            if not is_connected(K_low):
                all_boundaries_connected = False

    report["all_dim_le2_spherical"] = all_dim_le2_spherical
    report["all_boundaries_connected"] = all_boundaries_connected
    if not all_dim_le2_spherical:
        failures.append("Some cell of dimension <= 2 does not have a spherical lower interval")
    if not all_boundaries_connected:
        failures.append("Some cell of dimension >= 2 has a disconnected boundary")

    # Check all open-interval links (x, y) with dim(y) - dim(x) >= 3
    all_interval_links_connected = True
    all_interval_links_spherical = True
    n_rank3_intervals = 0
    for x in P:
        for y in P:
            if (x, y) in lt and dim[y] - dim[x] >= 3:
                n_rank3_intervals += 1
                interval = [z for z in P if (x, z) in lt and (z, y) in lt]
                K_int = order_complex(interval, lt)
                if not is_connected(K_int):
                    all_interval_links_connected = False
                if dim[y] - dim[x] == 3 and not is_1_sphere(K_int):
                    all_interval_links_spherical = False
    report["n_rank3_intervals"] = n_rank3_intervals
    report["all_interval_links_connected"] = all_interval_links_connected
    report["all_interval_links_spherical"] = all_interval_links_spherical
    if not all_interval_links_connected:
        failures.append("Some open-interval link of rank difference >= 3 is disconnected")

    # Check all upper links P_{>x} for non-maximal x
    all_upper_links_connected = True
    for x in P:
        upper = [y for y in P if (x, y) in lt]
        if upper:
            if not is_connected(order_complex(upper, lt)):
                all_upper_links_connected = False
    report["all_upper_links_connected"] = all_upper_links_connected
    if not all_upper_links_connected:
        failures.append("Some upper link P_{>x} is disconnected")

    # Analyze the 3-cell boundary Delta(P_{<c3})
    bdy_nodes = [y for y in P if (y, c3) in lt]
    K_bdy = order_complex(bdy_nodes, lt)
    f0 = len(K_bdy.get(0, set()))
    f1 = len(K_bdy.get(1, set()))
    f2 = len(K_bdy.get(2, set()))
    chi = f0 - f1 + f2
    closed_2mfd = is_closed_2_manifold(K_bdy)
    orientable = is_orientable_closed_2_manifold(K_bdy)
    bdy_vlinks_connected = all(
        is_connected(vertex_link(K_bdy, v[0])) for v in K_bdy.get(0, set())
    )
    betti_f2 = betti_numbers_mod(K_bdy, 2)
    betti_fp = betti_numbers_mod(K_bdy, 1000000007)

    report["c3_bdy_fvec"] = [f0, f1, f2]
    report["c3_chi"] = chi
    report["c3_is_closed_2_manifold"] = closed_2mfd
    report["c3_is_orientable"] = orientable
    report["all_vertex_links_in_c3_connected"] = bdy_vlinks_connected
    report["c3_betti_f2"] = betti_f2
    report["c3_betti_fp"] = betti_fp

    if not bdy_vlinks_connected:
        failures.append("Some vertex link in Delta(P_{<c3}) is disconnected")

    # Verify |Delta(P_{<c3})| is homeomorphic to the 2-torus T^2 (and NOT S^2)
    # By classification of compact surfaces: closed connected orientable 2-manifold with chi = 0 <=> genus 1 <=> T^2.
    if not (closed_2mfd and orientable):
        failures.append("3-cell boundary is not a closed connected orientable 2-manifold")
    if chi != 0:
        failures.append(f"3-cell boundary Euler characteristic is {chi}, not 0 (not a torus)")
    else:
        report["c3_genus"] = (2 - chi) // 2
    if betti_f2 != [1, 2, 1] or betti_fp != [1, 2, 1]:
        failures.append(f"3-cell boundary Betti numbers F2={betti_f2}, Fp={betti_fp} != [1, 2, 1]")

    return len(failures) == 0, report


def main():
    main_ok, main_rep = verify_torus_counterexample(*build_torus_55())
    print("MAIN 55-CELL TORUS EXAMPLE:", "PASS" if main_ok else "FAIL", main_rep)

    ctrl1_ok, ctrl1_rep = verify_torus_counterexample(*build_corrupted_sign_torus_55())
    print("NEGATIVE CONTROL 1 (corrupted cover sign):", "ACCEPTED" if ctrl1_ok else "REJECTED", ctrl1_rep["failures"])

    ctrl2_ok, ctrl2_rep = verify_torus_counterexample(*build_sphere_pyramid_55())
    print("NEGATIVE CONTROL 2 (55-cell S^2 pyramid):", "ACCEPTED" if ctrl2_ok else "REJECTED", ctrl2_rep["failures"])

    result = "HOLDS" if main_ok else "FAILS"
    control = "REJECTED" if (not ctrl1_ok and not ctrl2_ok) else "ACCEPTED"

    out = {
        "result": result,
        "checked": (
            "Constructed 55-cell oriented maquette (9 vertices, 27 edges, 18 triangles, 1 three-cell); "
            "verified free reversal involution, equivariant immediate incidence projecting exactly to covers, "
            "unique lower orientations, finite principal ideals, grading, opposite edge-vertex signs, "
            "all signed rank-2 diamonds and d^2=0, spherical boundaries for dim<=2, connected boundaries "
            "for dim>=2, connected open-interval/upper/vertex links, and that Delta(P_{<c3}) is a closed "
            "connected orientable 2-manifold with chi=0 (genus 1, T^2) and Betti numbers (1,2,1) over F_2 and F_p."
        ),
        "not_checked": (
            "Exact cell labeling used in the omitted Counterexample ex:torus-55 text (existence of a 55-cell "
            "torus-bounded example with all stated properties is verified by our independent construction)."
        ),
        "control": control,
        "numbers": (
            f"cells={main_rep['n_cells']}, dims={main_rep['dim_counts']}, covers={main_rep['n_covers']}, "
            f"diamonds={main_rep['n_diamonds']}, bdy_fvec={main_rep['c3_bdy_fvec']}, "
            f"chi={main_rep['c3_chi']}, betti_F2={main_rep['c3_betti_f2']}, betti_Fp={main_rep['c3_betti_fp']}, "
            f"ctrl2_chi={ctrl2_rep['c3_chi']}, ctrl2_betti_Fp={ctrl2_rep['c3_betti_fp']}"
        ),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
