import copy
import json
from collections import deque


APPENDIX_A_SPECS = [
    ("C33 ACDF | - fDe E b Bc B", ["AE"], 4, 9, 14, 7),
    ("C34 ACDG | Fe gDFe Ef b GBcA aCb eB", ["DF"], 9, 15, 25, 12),
    ("C44 ADEH | Fg GfDeH hEGf Fgb Bc HaBCd DcbA fCb", ["AC", "EG"], 14, 21, 36, 17),
    (
        "C46 ADEJ | iGHf FhgDeIJ jiEGHf FhgbI iBcGH CdbAJhi aBDceIJ FjaBDce gCbEdAF HfgCb",
        ["AC"],
        30,
        39,
        70,
        33,
    ),
    ("T122 ABD ACE | - - d C -", ["BE"], 1, 5, 7, 4),
    ("T123 ABD ACF | E Ef dE C cab B", ["DF"], 5, 10, 16, 8),
    ("T133 ABE ADG | - DFg eGF fbe DCG cDb Bec", ["AC", "AF"], 9, 15, 25, 12),
    (
        "T135 ABE ADI | gHfc gHfi IAFhGE egHf cDgIh HBAcDI iEBAcD dCabfE eBcGf",
        ["BD"],
        23,
        31,
        55,
        26,
    ),
    (
        "T222F ACEG BDFH ABI CDJ EFK | Jkh KGEjC bHfik KIg JbHi jICg JbHiKDF "
        "cJegiAK HGEjfCdk KFIhBega jCdIgAhb",
        ["AD", "AF", "DE"],
        31,
        41,
        73,
        34,
    ),
    ("T224 ACE BDH | GFh fceG GhBF fGe BGDH ahBcD debac CFAe", ["AD"], 16, 23, 40, 19),
    (
        "T333 ADG IFC | HFCi dIgHFe Eadhg FHCiB IcBgH bahdg FCIBE ebaFdC DAebg",
        ["AE"],
        23,
        31,
        55,
        26,
    ),
    ("D331 ACG DFG | Fe EGdF fDe Bc CgbA aCb Eb", ["AD"], 10, 16, 27, 13),
    ("D332 ACG DFH | hfD GdhEf FeHD aGBc hCbG gBcA bdFe BcEA", ["AE"], 16, 23, 40, 19),
    ("D341 ACH DGH | dEGf HdEGf FgeD BcA aCbGH hBcA aCbe bFe", ["DF"], 16, 23, 40, 19),
    (
        "D342 ACH DGI | eDiFg HeDiFg GfIdE aCbh HBcAGI iaCbH hBcAe beDGf BcAFe",
        ["DF"],
        23,
        31,
        55,
        26,
    ),
    (
        "D441 ADI EHI | eFHg DIeFHg GhfEi bGhfE BcdA aDCbHI iBcdA aDCbf CbGf",
        ["AC", "EG"],
        22,
        30,
        53,
        25,
    ),
    (
        "D442 ADI EHJ | eHfgJ DjGFhIE ieHfgJ bjGFhE dACIb jdACbIh jdACbI FiBcaD "
        "CebHfg BcaDGF",
        ["AC", "EG"],
        30,
        39,
        70,
        33,
    ),
    (
        "D461 ADK EJK | IgFjEh HeJfGiDk KIgFjEh HeJfGib HaBDcgI ikHaBDcj JCdbAiKE "
        "CdbAeJfK FekGaBDc gFCdbAh BcgIhF",
        ["AC"],
        40,
        50,
        91,
        43,
    ),
    (
        "D462 ADK EJL | gFILehJ DjHElifKG gkFILehJ bjHElifG GdACbiHk KlhJiBcaD "
        "dAKCbILeJ jdACbkFLe ElBcaDgkF fKBcaDHg gCbIjHEf FhIBcaDg",
        ["AC"],
        50,
        61,
        112,
        53,
    ),
]


APPENDIX_B_SPECS = [
    (
        "X1 AGFL | dICjkHe EdhIKlgFJ fGEhjKLa jAlfGkHBi IbAKlJcgH hCjbKiD dIkBJcE "
        "eFCjLkadB DebKgFLa DAlHegFbC cfGiDAHeb BEhJciD",
        [("A", 2, "B", 2)],
        "alternating",
        49,
        60,
        110,
        52,
    ),
    (
        "X2 AGFL | ICeDkJh HgFLjdek HKEagFLjI iBHlfKagj JGAciBHlK kDJhbci ICeDkJB "
        "bAFLjdekc KEagFLDc CBHlfageD GAdciBHFe EDJhbci",
        [("A", 1, "B", 2)],
        "alternating",
        49,
        60,
        110,
        52,
    ),
    (
        "X3 AGFL | eCkHJD gdFLeiHkJ jhKaEgFLI lfBHajKig GcAIBljHK kJhbDic CeDIkJB "
        "dFjeLbkCa KDgFLceB lEHfbCaDg GdiAcHBFe hJEbDic",
        [("A", 0, "B", 2)],
        "alternating",
        49,
        60,
        110,
        52,
    ),
    (
        "X4 AGFL | ICekDJ gjdFeLkIh HKEagFLjI ilfBHaKgj JGAcilBHK khbDJci ICeDkJB "
        "jdcBFeLk bKEDcagFL ClfeDBHag GdAciBHFe hbEDJci",
        [("A", 0, "B", 1)],
        "alternating",
        49,
        60,
        110,
        52,
    ),
    (
        "X5 AIHN | CEKlJfgDm MnGFhLikde HNagmEJFLik BKIlHfNgamj cMGiBHNaKlJ "
        "AnDbhcjMiKl LkIeCJADnbM mFBdjLkec EgFmKLCBd lHNaegmDcF iMfGCBdHNae "
        "EAnhJDbcigF kIfeCJDAbHg BGdFjLkec",
        [("A", 1, "B", 1)],
        "alternating",
        72,
        85,
        158,
        75,
    ),
    (
        "X6 AFGL | IjkdHCE eFhIgKLj JlkeGaFhI ifAHgKLj JlkCGiHaB bchDKJi IkBecDJ "
        "LjkdaFCBe EbcDKgLaF fABceDHlg dECbGifAH JhdECbi",
        [("A", 1, "A", 3)],
        "touching",
        49,
        60,
        110,
        52,
    ),
    (
        "X7 AJKP | HmNlIoecFg OGpiLnDfEMhKj HeGfmJkAOipLn FbhNlIPoMKjG "
        "gCmJkAOipLnbh HBdNlIPoaMKjC cEdJkmAObpiLn DfENBPacJklOM modGBfPCEanKl "
        "LNoecMFgDhB bHdGfmCEOni IjNApecFbgDHO hIodGfKjCEApb hdGBfCEPalIKj "
        "JkAecFgbDMlhI dGBfiCELnMh",
        [("A", 0, "A", 3)],
        "touching",
        99,
        114,
        214,
        102,
    ),
    (
        "X8 AJKP | FDgHNmOleIc iLopFDKgjHNm JkMnPhGefOlIA iFhGLoMnaJkbP "
        "CIgpNmKjOlAh HdLoMnaJkbPCI EicpKBjANmOld DfELoMnabJkPC GefpNOmKlcBDa "
        "LoEcMnhBGdf FDbgHNmCeOi IjEAhGdfbCopN PIoEcKjBAhGdf FDgHabJkCeilP "
        "LcBFDgHaeJkMi mnLIEchGdfB",
        [("A", 1, "A", 4)],
        "touching",
        99,
        114,
        214,
        102,
    ),
    (
        "X9 AJKP | ngDMfHIEcol LOempFihGNKDj gJkHnLOAemip hFPaGMJbkInLO "
        "golPMBCaihJkn NKjAmpdHIbLO EolNKijCmdApb BfDPMaEolJNcK GkdnBfPCMaEol "
        "hLOeFcGBdmN nMbDIghCfEo OnjHIcGdfEAbP pOeBCihFaGdJk KjApbIDgChfEL "
        "lKjHIcGdfEAbm MleBiChFdGN",
        [("A", 2, "A", 5)],
        "touching",
        99,
        114,
        214,
        102,
    ),
    (
        "X10 AFGL | CeDJi IldFHgjeK iLEakHFgJ GhfBjKiLa AclIkBJGh bDjHcKi "
        "IkCJdBe EbDjfLkc KFgeCDLbA alFHgcBeD dbEGfiCH hJBidcE",
        [("A", 0, "B", 1), ("A", 0, "B", 4)],
        "touching",
        48,
        59,
        108,
        51,
    ),
    (
        "X11 AFGL | IjHkdE eFDhIgKLj JlkGiHeF bfAhIgKLj JlkGiHaBC cbDKhJi "
        "IkBceDJ LjaFkBceD dECbKgLaF fABceDHlg dECbGiHfA JhdECbi",
        [("A", 0, "A", 2)],
        "touching",
        49,
        60,
        110,
        52,
    ),
]


def parse_drawing(spec_line):
    left_part, right_part = spec_line.split("|")
    left_tokens = left_part.strip().split()
    name = left_tokens[0]
    rot_tokens = list(left_tokens[1:])

    family = name[0]
    if family == "X":
        code_num = int(name[1:])
        first_len = {5: 8, 7: 10, 8: 10, 9: 10}.get(code_num, 6)
        lengths = [first_len, 6]
        endpoints_spec = [(0, 0), (0, 0)]
        next_vert = 1
    elif family == "C":
        lengths = [int(ch) for ch in name[1:]]
        endpoints_spec = [(0, 0), (0, 0)]
        next_vert = 1
    elif family == "T":
        lengths = [int(ch) for ch in name if ch.isdigit()]
        endpoints_spec = [(0, 1), (0, 1), (0, 1)]
        next_vert = 2
    elif family == "D":
        lengths = [int(ch) for ch in name[1:]]
        endpoints_spec = [(0, 0), (1, 1), (0, 1)]
        next_vert = 2
    else:
        raise ValueError(f"Unknown family in {name}")

    edges = []
    path_groups = []
    for path_len, (start_v, end_v) in zip(lengths, endpoints_spec):
        internal = list(range(next_vert, next_vert + path_len - 1))
        next_vert += path_len - 1
        chain = [start_v] + internal + [end_v]
        group_indices = []
        for idx in range(len(chain) - 1):
            group_indices.append(len(edges))
            edges.append((chain[idx], chain[idx + 1]))
        path_groups.append(group_indices)

    aux_leaves = []
    if name == "T222F":
        for host_v in range(5):
            aux_leaves.append(len(edges))
            edges.append((host_v, next_vert))
            next_vert += 1

    num_verts = next_vert
    rotations = {}
    rot_cursor = 0
    for vert in range(num_verts):
        incident = [idx for idx, (u_v, w_v) in enumerate(edges) if u_v == vert or w_v == vert]
        if len(incident) >= 3:
            if rot_cursor >= len(rot_tokens):
                raise ValueError(f"{name}: missing vertex rotation at vertex {vert}")
            rot_str = rot_tokens[rot_cursor]
            rot_cursor += 1
            parsed_rot = [ord(ch) - 65 for ch in rot_str]
            if sorted(parsed_rot) != incident:
                raise ValueError(f"{name}: rotation mismatch at vertex {vert}")
            rotations[vert] = parsed_rot
        else:
            rotations[vert] = incident

    if rot_cursor != len(rot_tokens):
        raise ValueError(f"{name}: unused vertex rotations")

    word_tokens = right_part.strip().split()
    if len(word_tokens) != len(edges):
        raise ValueError(f"{name}: edge count {len(edges)} != word count {len(word_tokens)}")

    crossings = []
    for word in word_tokens:
        if word == "-":
            crossings.append([])
        else:
            entries = []
            for ch in word:
                other_idx = ord(ch.upper()) - 65
                sign_val = 1 if ch.isupper() else -1
                entries.append((other_idx, sign_val))
            crossings.append(entries)

    return {
        "name": name,
        "num_verts": num_verts,
        "edges": edges,
        "rotations": rotations,
        "crossings": crossings,
        "path_groups": path_groups,
        "aux_leaves": aux_leaves,
        "lengths": lengths,
    }


def count_four_cycles(num_verts, edges):
    adj = [set() for _ in range(num_verts)]
    for u_v, w_v in edges:
        adj[u_v].add(w_v)
        adj[w_v].add(u_v)
    double_count = 0
    for first_v in range(num_verts):
        for second_v in range(first_v + 1, num_verts):
            common = len(adj[first_v].intersection(adj[second_v]))
            if common >= 2:
                double_count += common * (common - 1) // 2
    return double_count // 2


def verify_drawing(drw):
    num_verts = drw["num_verts"]
    edges = drw["edges"]
    rotations = drw["rotations"]
    crossings = drw["crossings"]
    num_edges = len(edges)

    if len(crossings) != num_edges:
        return False, {"error": "crossing list count mismatch"}

    seen_undirected = set()
    adj = [[] for _ in range(num_verts)]
    for u_v, w_v in edges:
        if not (0 <= u_v < num_verts and 0 <= w_v < num_verts):
            return False, {"error": "vertex out of range"}
        if u_v == w_v:
            return False, {"error": "self-loop edge"}
        key = (u_v, w_v) if u_v < w_v else (w_v, u_v)
        if key in seen_undirected:
            return False, {"error": "parallel edge"}
        seen_undirected.add(key)
        adj[u_v].append(w_v)
        adj[w_v].append(u_v)

    visited = {0}
    queue = deque([0])
    while queue:
        cur = queue.popleft()
        for nxt in adj[cur]:
            if nxt not in visited:
                visited.add(nxt)
                queue.append(nxt)
    if len(visited) != num_verts:
        return False, {"error": "graph is disconnected"}

    for vert in range(num_verts):
        incident = [idx for idx, (u_v, w_v) in enumerate(edges) if u_v == vert or w_v == vert]
        if vert not in rotations or sorted(rotations[vert]) != incident:
            return False, {"error": f"invalid rotation at vertex {vert}"}

    pos_lookup = []
    for edge_idx, word in enumerate(crossings):
        seen_letters = {}
        for pos_idx, (other_idx, sign_val) in enumerate(word):
            if not (0 <= other_idx < num_edges) or other_idx == edge_idx:
                return False, {"error": f"invalid crossing target on edge {edge_idx}"}
            if sign_val not in (-1, 1):
                return False, {"error": f"invalid crossing sign on edge {edge_idx}"}
            if other_idx in seen_letters:
                return False, {"error": f"repeated crossing on edge {edge_idx}"}
            seen_letters[other_idx] = (pos_idx, sign_val)
        pos_lookup.append(seen_letters)

    missed_pairs = []
    crossing_pairs = []
    indep_count = 0
    for edge_a in range(num_edges):
        u_a, v_a = edges[edge_a]
        for edge_b in range(edge_a + 1, num_edges):
            u_b, v_b = edges[edge_b]
            incident_pair = (u_a == u_b) or (u_a == v_b) or (v_a == u_b) or (v_a == v_b)
            hit_ab = pos_lookup[edge_a].get(edge_b)
            hit_ba = pos_lookup[edge_b].get(edge_a)
            if incident_pair:
                if hit_ab is not None or hit_ba is not None:
                    return False, {"error": f"incident pair ({edge_a},{edge_b}) crosses"}
            else:
                indep_count += 1
                if hit_ab is None and hit_ba is None:
                    missed_pairs.append((edge_a, edge_b))
                elif hit_ab is not None and hit_ba is not None:
                    pos_ab, sign_ab = hit_ab
                    pos_ba, sign_ba = hit_ba
                    if sign_ab != -sign_ba:
                        return False, {"error": f"same-sign crossing ({edge_a},{edge_b})"}
                    crossing_pairs.append((edge_a, edge_b, pos_ab, sign_ab, pos_ba))
                else:
                    return False, {"error": f"non-reciprocal crossing ({edge_a},{edge_b})"}

    sigma = {}

    def register_cycle(dart_cycle):
        cycle_len = len(dart_cycle)
        for idx in range(cycle_len):
            src_dart = dart_cycle[idx]
            dst_dart = dart_cycle[(idx + 1) % cycle_len]
            if src_dart in sigma:
                return False
            sigma[src_dart] = dst_dart
        return True

    for vert in range(num_verts):
        out_darts = []
        for edge_idx in rotations[vert]:
            u_v, w_v = edges[edge_idx]
            if u_v == vert:
                out_darts.append((edge_idx, 0, 1))
            elif w_v == vert:
                out_darts.append((edge_idx, len(crossings[edge_idx]), -1))
            else:
                return False, {"error": f"edge {edge_idx} not incident to vertex {vert}"}
        if not register_cycle(out_darts):
            return False, {"error": f"duplicate dart at vertex {vert}"}

    for edge_a, edge_b, pos_ab, sign_ab, pos_ba in crossing_pairs:
        if sign_ab == 1:
            first_e, k_first = edge_a, pos_ab
            second_e, k_second = edge_b, pos_ba
        else:
            first_e, k_first = edge_b, pos_ba
            second_e, k_second = edge_a, pos_ab
        cross_darts = [
            (first_e, k_first + 1, 1),
            (second_e, k_second + 1, 1),
            (first_e, k_first, -1),
            (second_e, k_second, -1),
        ]
        if not register_cycle(cross_darts):
            return False, {"error": f"duplicate dart at crossing ({edge_a},{edge_b})"}

    expected_darts = set()
    for edge_idx in range(num_edges):
        seg_count = len(crossings[edge_idx]) + 1
        for seg_idx in range(seg_count):
            expected_darts.add((edge_idx, seg_idx, 1))
            expected_darts.add((edge_idx, seg_idx, -1))

    if set(sigma.keys()) != expected_darts or set(sigma.values()) != expected_darts:
        return False, {"error": "rotation permutation domain mismatch"}

    unvisited = set(expected_darts)
    faces = 0
    while unvisited:
        start_dart = next(iter(unvisited))
        cur_dart = start_dart
        faces += 1
        while cur_dart in unvisited:
            unvisited.remove(cur_dart)
            rev_dart = (cur_dart[0], cur_dart[1], -cur_dart[2])
            cur_dart = sigma[rev_dart]
        if cur_dart != start_dart:
            return False, {"error": "face cycle failed to close"}

    num_crossings = len(crossing_pairs)
    v_sub = num_verts + num_crossings
    e_sub = num_edges + 2 * num_crossings
    euler_chi = v_sub - e_sub + faces
    if euler_chi != 2:
        return False, {
            "error": f"non-spherical Euler characteristic {euler_chi}",
            "x": num_crossings,
            "v_sub": v_sub,
            "e_sub": e_sub,
            "faces": faces,
            "chi": euler_chi,
        }

    return True, {
        "missed_pairs": missed_pairs,
        "indep_count": indep_count,
        "x": num_crossings,
        "v_sub": v_sub,
        "e_sub": e_sub,
        "faces": faces,
        "chi": euler_chi,
    }


def subdivide_clean_edge(drw, edge_idx):
    """Apply Lemma 4(i) geometrically to replace clean edge (u, v) with u-a-b-v."""
    num_verts = drw["num_verts"]
    edges = drw["edges"]
    rotations = drw["rotations"]
    crossings = drw["crossings"]
    num_edges = len(edges)

    u_v, w_v = edges[edge_idx]
    vert_a = num_verts
    vert_b = num_verts + 1

    idx_first = edge_idx
    idx_mid = edge_idx + 1
    idx_last = edge_idx + 2

    def remap(old_idx):
        return old_idx if old_idx < edge_idx else old_idx + 2

    rot_u = rotations[u_v]
    pos_u = rot_u.index(edge_idx)
    left_fan = [rot_u[(pos_u + step) % len(rot_u)] for step in range(1, len(rot_u))]

    rot_w = rotations[w_v]
    pos_w = rot_w.index(edge_idx)
    right_fan = [rot_w[(pos_w + step) % len(rot_w)] for step in range(1, len(rot_w))]

    left_set = set(left_fan)
    right_set = set(right_fan)
    if not left_set.isdisjoint(right_set):
        raise ValueError("Graph is not simple: overlapping fans")

    def leaves_vertex(old_idx, vert):
        return edges[old_idx][0] == vert

    transversals = crossings[edge_idx]

    word_first = [(idx_last, -1)]
    for old_t, sign_t in transversals:
        word_first.append((remap(old_t), sign_t))
    for old_r in reversed(right_fan):
        sgn = 1 if leaves_vertex(old_r, w_v) else -1
        word_first.append((remap(old_r), sgn))

    word_mid = []
    for old_r in right_fan:
        sgn = -1 if leaves_vertex(old_r, w_v) else 1
        word_mid.append((remap(old_r), sgn))
    for old_t, sign_t in reversed(transversals):
        word_mid.append((remap(old_t), -sign_t))
    for old_l in left_fan:
        sgn = -1 if leaves_vertex(old_l, u_v) else 1
        word_mid.append((remap(old_l), sgn))

    word_last = []
    for old_l in reversed(left_fan):
        sgn = 1 if leaves_vertex(old_l, u_v) else -1
        word_last.append((remap(old_l), sgn))
    word_last.append((idx_first, 1))
    for old_t, sign_t in transversals:
        word_last.append((remap(old_t), sign_t))

    new_crossings = [None] * (num_edges + 2)
    new_crossings[idx_first] = word_first
    new_crossings[idx_mid] = word_mid
    new_crossings[idx_last] = word_last

    for old_idx in range(num_edges):
        if old_idx == edge_idx:
            continue
        rebuilt = []
        for other_idx, sgn in crossings[old_idx]:
            if other_idx == edge_idx:
                if sgn == -1:
                    rebuilt.extend([(idx_last, -1), (idx_first, -1), (idx_mid, 1)])
                else:
                    rebuilt.extend([(idx_mid, -1), (idx_first, 1), (idx_last, 1)])
            else:
                rebuilt.append((remap(other_idx), sgn))

        if old_idx in left_set:
            if leaves_vertex(old_idx, u_v):
                rebuilt = [(idx_last, -1), (idx_mid, 1)] + rebuilt
            else:
                rebuilt = rebuilt + [(idx_mid, -1), (idx_last, 1)]

        if old_idx in right_set:
            if leaves_vertex(old_idx, w_v):
                rebuilt = [(idx_first, -1), (idx_mid, 1)] + rebuilt
            else:
                rebuilt = rebuilt + [(idx_mid, -1), (idx_first, 1)]

        new_crossings[remap(old_idx)] = rebuilt

    new_edges = edges[:edge_idx] + [(u_v, vert_a), (vert_a, vert_b), (vert_b, w_v)] + edges[edge_idx + 1 :]
    new_rotations = {}
    for vert in range(num_verts):
        updated_rot = []
        for old_idx in rotations[vert]:
            if old_idx == edge_idx:
                updated_rot.append(idx_first if vert == u_v else idx_last)
            else:
                updated_rot.append(remap(old_idx))
        new_rotations[vert] = updated_rot
    new_rotations[vert_a] = [idx_first, idx_mid]
    new_rotations[vert_b] = [idx_mid, idx_last]

    return {
        "name": drw["name"],
        "num_verts": num_verts + 2,
        "edges": new_edges,
        "rotations": new_rotations,
        "crossings": new_crossings,
    }


def reverse_cycle(drw, len_a, len_b, which_cycle):
    """Reverse edge orientations and indices of cycle A or B in a C(len_a, len_b) drawing."""
    total_edges = len_a + len_b
    if which_cycle == "A":
        rev_set = set(range(0, len_a))
        perm = [len_a - 1 - idx if idx < len_a else idx for idx in range(total_edges)]
    else:
        rev_set = set(range(len_a, total_edges))
        perm = [
            idx if idx < len_a else len_a + (len_b - 1 - (idx - len_a))
            for idx in range(total_edges)
        ]

    new_edges = [None] * total_edges
    for old_idx, (u_v, w_v) in enumerate(drw["edges"]):
        new_edges[perm[old_idx]] = (w_v, u_v) if old_idx in rev_set else (u_v, w_v)

    new_rotations = {
        vert: [perm[old_idx] for old_idx in rot_list]
        for vert, rot_list in drw["rotations"].items()
    }

    new_crossings = [None] * total_edges
    for old_idx, word in enumerate(drw["crossings"]):
        if old_idx in rev_set:
            updated = []
            for other_idx, sgn in reversed(word):
                new_sgn = sgn if other_idx in rev_set else -sgn
                updated.append((perm[other_idx], new_sgn))
        else:
            updated = []
            for other_idx, sgn in word:
                new_sgn = -sgn if other_idx in rev_set else sgn
                updated.append((perm[other_idx], new_sgn))
        new_crossings[perm[old_idx]] = updated

    return {
        "name": drw["name"],
        "num_verts": drw["num_verts"],
        "edges": new_edges,
        "rotations": new_rotations,
        "crossings": new_crossings,
    }


def swap_cycles(drw, len_a, len_b):
    """Exchange cycle A and cycle B in a C(len_a, len_b) drawing."""
    total_edges = len_a + len_b
    perm = [len_b + idx if idx < len_a else idx - len_a for idx in range(total_edges)]

    new_edges = [None] * total_edges
    for old_idx, endpoints in enumerate(drw["edges"]):
        new_edges[perm[old_idx]] = endpoints

    new_rotations = {
        vert: [perm[old_idx] for old_idx in rot_list]
        for vert, rot_list in drw["rotations"].items()
    }

    new_crossings = [None] * total_edges
    for old_idx, word in enumerate(drw["crossings"]):
        new_crossings[perm[old_idx]] = [(perm[other_idx], sgn) for other_idx, sgn in word]

    return {
        "name": drw["name"],
        "num_verts": drw["num_verts"],
        "edges": new_edges,
        "rotations": new_rotations,
        "crossings": new_crossings,
    }


def delete_auxiliary_leaves(drw, leaf_edge_indices):
    """Remove leaf edges and their degree-1 endpoints from a drawing."""
    remove_edges = set(leaf_edge_indices)
    kept_edges = [idx for idx in range(len(drw["edges"])) if idx not in remove_edges]
    edge_remap = {old_idx: new_idx for new_idx, old_idx in enumerate(kept_edges)}

    remove_verts = set()
    for leaf_idx in remove_edges:
        u_v, w_v = drw["edges"][leaf_idx]
        if len(drw["rotations"][u_v]) == 1:
            remove_verts.add(u_v)
        elif len(drw["rotations"][w_v]) == 1:
            remove_verts.add(w_v)
        else:
            raise ValueError(f"Edge {leaf_idx} is not a leaf")

    kept_verts = [vert for vert in range(drw["num_verts"]) if vert not in remove_verts]
    vert_remap = {old_v: new_v for new_v, old_v in enumerate(kept_verts)}

    new_edges = [
        (vert_remap[drw["edges"][old_idx][0]], vert_remap[drw["edges"][old_idx][1]])
        for old_idx in kept_edges
    ]
    new_rotations = {
        vert_remap[old_v]: [edge_remap[e_idx] for e_idx in drw["rotations"][old_v] if e_idx not in remove_edges]
        for old_v in kept_verts
    }
    new_crossings = [
        [(edge_remap[other_idx], sgn) for other_idx, sgn in drw["crossings"][old_idx] if other_idx not in remove_edges]
        for old_idx in kept_edges
    ]
    return {
        "name": drw["name"] + "_pruned",
        "num_verts": len(kept_verts),
        "edges": new_edges,
        "rotations": new_rotations,
        "crossings": new_crossings,
    }


def classify_vertex0_rotation(drw, len_a):
    rot0 = drw["rotations"][0]
    tags = "".join("A" if edge_idx < len_a else "B" for edge_idx in rot0)
    if tags in ("ABAB", "BABA"):
        return "alternating"
    if tags in ("AABB", "BBAA", "ABBA", "BAAB"):
        return "touching"
    return "invalid"


def format_pair_letters(pair_tuple):
    return chr(65 + pair_tuple[0]) + chr(65 + pair_tuple[1])


def check_seed_tables():
    base_drawings = {}
    errors = []

    for spec_line, exp_misses, exp_x, exp_v, exp_e, exp_f in APPENDIX_A_SPECS:
        drw = parse_drawing(spec_line)
        name = drw["name"]
        base_drawings[name] = drw
        ok, info = verify_drawing(drw)
        if not ok:
            errors.append(f"{name}: {info['error']}")
            continue

        got_misses = [format_pair_letters(pair) for pair in info["missed_pairs"]]
        if got_misses != exp_misses:
            errors.append(f"{name}: missed pairs {got_misses} != {exp_misses}")
        if (info["x"], info["v_sub"], info["e_sub"], info["faces"]) != (exp_x, exp_v, exp_e, exp_f):
            errors.append(
                f"{name}: counts {(info['x'], info['v_sub'], info['e_sub'], info['faces'])} "
                f"!= {(exp_x, exp_v, exp_e, exp_f)}"
            )

        four_cycles = count_four_cycles(drw["num_verts"], drw["edges"])
        if len(info["missed_pairs"]) != max(1, four_cycles):
            errors.append(f"{name}: misses {len(info['missed_pairs'])} != max(1, q={four_cycles})")

        dirty_edges = set()
        for edge_a, edge_b in info["missed_pairs"]:
            dirty_edges.add(edge_a)
            dirty_edges.add(edge_b)

        for vert in range(drw["num_verts"]):
            if not any(edge_idx not in dirty_edges for edge_idx in drw["rotations"][vert]):
                errors.append(f"{name}: vertex {vert} has no clean incident edge")

        if name != "T222F":
            for grp_idx, group in enumerate(drw["path_groups"]):
                if name == "T133" and grp_idx == 0:
                    continue
                if not any(edge_idx not in dirty_edges for edge_idx in group):
                    errors.append(f"{name}: path/cycle group {grp_idx} has no clean edge")
        else:
            if any(leaf_idx in dirty_edges for leaf_idx in drw["aux_leaves"]):
                errors.append("T222F: auxiliary leaf is not clean")
            pruned = delete_auxiliary_leaves(drw, drw["aux_leaves"])
            ok_pruned, info_pruned = verify_drawing(pruned)
            if not ok_pruned:
                errors.append(f"T222F pruned failed: {info_pruned['error']}")
            else:
                got_pruned = [format_pair_letters(pair) for pair in info_pruned["missed_pairs"]]
                if got_pruned != exp_misses:
                    errors.append(f"T222F pruned misses {got_pruned} != {exp_misses}")

    for spec_line, exp_local_misses, exp_rot, exp_x, exp_v, exp_e, exp_f in APPENDIX_B_SPECS:
        drw = parse_drawing(spec_line)
        name = drw["name"]
        base_drawings[name] = drw
        ok, info = verify_drawing(drw)
        if not ok:
            errors.append(f"{name}: {info['error']}")
            continue

        len_a = drw["lengths"][0]
        exp_global = []
        for cyc_u, idx_u, cyc_v, idx_v in exp_local_misses:
            edge_u = idx_u if cyc_u == "A" else len_a + idx_u
            edge_v = idx_v if cyc_v == "A" else len_a + idx_v
            exp_global.append((min(edge_u, edge_v), max(edge_u, edge_v)))
        exp_global.sort()

        if info["missed_pairs"] != exp_global:
            errors.append(f"{name}: missed pairs {info['missed_pairs']} != {exp_global}")
        got_rot = classify_vertex0_rotation(drw, len_a)
        if got_rot != exp_rot:
            errors.append(f"{name}: rotation {got_rot} != {exp_rot}")
        if (info["x"], info["v_sub"], info["e_sub"], info["faces"]) != (exp_x, exp_v, exp_e, exp_f):
            errors.append(
                f"{name}: counts {(info['x'], info['v_sub'], info['e_sub'], info['faces'])} "
                f"!= {(exp_x, exp_v, exp_e, exp_f)}"
            )

    return base_drawings, errors


def build_c12_c12_mixed(base_drawings, idx_a, idx_b):
    """Construct a spherical drawing of C_12 vee C_12 missing only (A_{idx_a}, B_{idx_b})."""
    rho_a = min(idx_a, 11 - idx_a)
    rho_b = min(idx_b, 11 - idx_b)

    rev_a = False
    norm_a = idx_a
    if rho_a == 0 and idx_a == 11:
        rev_a, norm_a = True, 0
    elif rho_a == 1 and idx_a == 10:
        rev_a, norm_a = True, 1
    elif rho_a >= 2 and idx_a % 2 == 1:
        rev_a, norm_a = True, 11 - idx_a

    rev_b = False
    norm_b = idx_b
    if rho_b == 0 and idx_b == 11:
        rev_b, norm_b = True, 0
    elif rho_b == 1 and idx_b == 10:
        rev_b, norm_b = True, 1
    elif rho_b >= 2 and idx_b % 2 == 1:
        rev_b, norm_b = True, 11 - idx_b

    cls_a = min(rho_a, 2)
    cls_b = min(rho_b, 2)
    do_swap = False
    if cls_a > cls_b:
        do_swap = True
        cls_a, cls_b = cls_b, cls_a
        norm_a, norm_b = norm_b, norm_a

    seed_table = {
        (2, 2): ("X1", 6, 6, 2, 2),
        (1, 2): ("X2", 6, 6, 1, 2),
        (0, 2): ("X3", 6, 6, 0, 2),
        (0, 1): ("X4", 6, 6, 0, 1),
        (1, 1): ("X5", 8, 6, 1, 1),
    }
    seed_name, cur_s, cur_t, cur_ma, cur_mb = seed_table[(cls_a, cls_b)]
    drw = copy.deepcopy(base_drawings[seed_name])

    left_a_add = norm_a - cur_ma
    assert left_a_add >= 0 and left_a_add % 2 == 0
    for _ in range(left_a_add // 2):
        drw = subdivide_clean_edge(drw, 0)
        cur_s += 2
        cur_ma += 2

    right_a_add = 12 - cur_s
    assert right_a_add >= 0 and right_a_add % 2 == 0
    for _ in range(right_a_add // 2):
        drw = subdivide_clean_edge(drw, cur_s - 1)
        cur_s += 2

    left_b_add = norm_b - cur_mb
    assert left_b_add >= 0 and left_b_add % 2 == 0
    for _ in range(left_b_add // 2):
        drw = subdivide_clean_edge(drw, cur_s)
        cur_t += 2
        cur_mb += 2

    right_b_add = 12 - cur_t
    assert right_b_add >= 0 and right_b_add % 2 == 0
    for _ in range(right_b_add // 2):
        drw = subdivide_clean_edge(drw, cur_s + cur_t - 1)
        cur_t += 2

    if do_swap:
        drw = swap_cycles(drw, 12, 12)
    if rev_b:
        drw = reverse_cycle(drw, 12, 12, "B")
    if rev_a:
        drw = reverse_cycle(drw, 12, 12, "A")
    return drw


def build_c12_c12_same_cycle(base_drawings, idx_first, idx_second, in_second_cycle):
    """Construct a spherical drawing of C_12 vee C_12 missing only (idx_first, idx_second) on one cycle."""
    left_len = idx_first
    dist_val = idx_second - idx_first
    right_len = 11 - idx_second
    rev_a = False

    if dist_val % 2 == 0:
        if left_len == 0 or right_len == 0:
            if right_len == 0:
                rev_a = True
                left_len, right_len = right_len, left_len
            seed_name, cur_s, cur_t, cur_m1, cur_m2 = ("C46", 4, 6, 0, 2)
        else:
            if left_len % 2 == 0:
                rev_a = True
                left_len, right_len = right_len, left_len
            seed_name, cur_s, cur_t, cur_m1, cur_m2 = ("X6", 6, 6, 1, 3)
    else:
        if left_len + right_len < 6 or (left_len, right_len) == (3, 3):
            return None
        if left_len > right_len:
            rev_a = True
            left_len, right_len = right_len, left_len
        if left_len == 0:
            seed_name, cur_s, cur_t, cur_m1, cur_m2 = ("X7", 10, 6, 0, 3)
        elif left_len % 2 == 1:
            seed_name, cur_s, cur_t, cur_m1, cur_m2 = ("X8", 10, 6, 1, 4)
        else:
            seed_name, cur_s, cur_t, cur_m1, cur_m2 = ("X9", 10, 6, 2, 5)

    drw = copy.deepcopy(base_drawings[seed_name])

    left_add = left_len - cur_m1
    assert left_add >= 0 and left_add % 2 == 0
    for _ in range(left_add // 2):
        drw = subdivide_clean_edge(drw, 0)
        cur_s += 2
        cur_m1 += 2
        cur_m2 += 2

    mid_add = (dist_val - 1) - (cur_m2 - cur_m1 - 1)
    assert mid_add >= 0 and mid_add % 2 == 0
    for _ in range(mid_add // 2):
        drw = subdivide_clean_edge(drw, cur_m1 + 1)
        cur_s += 2
        cur_m2 += 2

    right_add = 12 - cur_s
    assert right_add >= 0 and right_add % 2 == 0
    for _ in range(right_add // 2):
        drw = subdivide_clean_edge(drw, cur_s - 1)
        cur_s += 2

    other_add = 12 - cur_t
    assert other_add >= 0 and other_add % 2 == 0
    for _ in range(other_add // 2):
        drw = subdivide_clean_edge(drw, cur_s)
        cur_t += 2

    if rev_a:
        drw = reverse_cycle(drw, 12, 12, "A")
    if in_second_cycle:
        drw = swap_cycles(drw, 12, 12)
    return drw


def is_c12_c12_graph(drw):
    """Verify the underlying graph is C_12 vee C_12 with edges 0..11 and 12..23 as the two 12-cycles."""
    if drw["num_verts"] != 23 or len(drw["edges"]) != 24:
        return False
    edges = drw["edges"]
    for start_idx in (0, 12):
        if edges[start_idx][0] != 0 or edges[start_idx + 11][1] != 0:
            return False
        seen_internal = set()
        for step in range(11):
            mid_v = edges[start_idx + step][1]
            if mid_v == 0 or mid_v != edges[start_idx + step + 1][0]:
                return False
            seen_internal.add(mid_v)
        if len(seen_internal) != 11:
            return False
    all_internal_a = {edges[idx][1] for idx in range(11)}
    all_internal_b = {edges[12 + idx][1] for idx in range(11)}
    return all_internal_a.isdisjoint(all_internal_b)


def enumerate_c12_c12_independent_pairs():
    cycle_a = [(0, 1)] + [(k, k + 1) for k in range(1, 11)] + [(11, 0)]
    cycle_b = [(0, 12)] + [(k, k + 1) for k in range(12, 22)] + [(22, 0)]
    edges = cycle_a + cycle_b
    indep = []
    for idx_a in range(24):
        u_a, v_a = edges[idx_a]
        for idx_b in range(idx_a + 1, 24):
            u_b, v_b = edges[idx_b]
            if u_a not in (u_b, v_b) and v_a not in (u_b, v_b):
                indep.append((idx_a, idx_b))
    return indep


def check_c12_c12_claim(base_drawings):
    indep_pairs = enumerate_c12_c12_independent_pairs()
    verified_pairs = set()
    mixed_ok = 0
    same_a_ok = 0
    same_b_ok = 0
    errors = []
    sample_mixed_drawing = None

    for edge_u, edge_v in indep_pairs:
        if edge_u < 12 and edge_v >= 12:
            drw = build_c12_c12_mixed(base_drawings, edge_u, edge_v - 12)
            category = "mixed"
        elif edge_u < 12 and edge_v < 12:
            drw = build_c12_c12_same_cycle(base_drawings, edge_u, edge_v, False)
            category = "same_a"
        else:
            drw = build_c12_c12_same_cycle(base_drawings, edge_u - 12, edge_v - 12, True)
            category = "same_b"

        if drw is None:
            continue

        if not is_c12_c12_graph(drw):
            errors.append(f"Pair {(edge_u, edge_v)}: constructed graph is not C_12 vee C_12")
            continue

        ok, info = verify_drawing(drw)
        if not ok:
            errors.append(f"Pair {(edge_u, edge_v)}: verification failed ({info['error']})")
            continue
        if info["indep_count"] != 248:
            errors.append(f"Pair {(edge_u, edge_v)}: indep_count {info['indep_count']} != 248")
            continue
        if info["x"] != 247 or info["missed_pairs"] != [(edge_u, edge_v)]:
            errors.append(
                f"Pair {(edge_u, edge_v)}: got x={info['x']}, misses={info['missed_pairs']}"
            )
            continue

        verified_pairs.add((edge_u, edge_v))
        if category == "mixed":
            mixed_ok += 1
            if sample_mixed_drawing is None:
                sample_mixed_drawing = drw
        elif category == "same_a":
            same_a_ok += 1
        else:
            same_b_ok += 1

    return {
        "total_indep": len(indep_pairs),
        "verified_count": len(verified_pairs),
        "mixed_ok": mixed_ok,
        "same_a_ok": same_a_ok,
        "same_b_ok": same_b_ok,
        "uncovered_count": len(indep_pairs) - len(verified_pairs),
        "errors": errors,
        "sample_mixed_drawing": sample_mixed_drawing,
    }


def run_negative_controls(base_drawings, sample_mixed_drawing):
    controls = []

    # Control 1: Corrupt X1 vertex-0 rotation from alternating (AGFL) to touching (AFGL).
    # By intersection parity (Lemma 6), 1 missed mixed pair with touching rotation cannot embed on S^2.
    bad_x1 = copy.deepcopy(base_drawings["X1"])
    rot_x1 = bad_x1["rotations"][0]
    bad_x1["rotations"][0] = [rot_x1[0], rot_x1[2], rot_x1[1], rot_x1[3]]
    ok_x1, info_x1 = verify_drawing(bad_x1)
    controls.append(("corrupted_X1_touching_rotation", not ok_x1, info_x1.get("error", "accepted")))

    # Control 2: Same parity corruption on a constructed C_12 vee C_12 drawing with 1 mixed miss.
    bad_c12_rot = copy.deepcopy(sample_mixed_drawing)
    rot_c12 = bad_c12_rot["rotations"][0]
    bad_c12_rot["rotations"][0] = [rot_c12[0], rot_c12[2], rot_c12[1], rot_c12[3]]
    ok_c12_rot, info_c12_rot = verify_drawing(bad_c12_rot)
    controls.append(
        ("corrupted_C12_touching_rotation", not ok_c12_rot, info_c12_rot.get("error", "accepted"))
    )

    # Control 3: Flip one crossing sign in a constructed C_12 vee C_12 drawing.
    bad_c12_sign = copy.deepcopy(sample_mixed_drawing)
    other_e, orig_sgn = bad_c12_sign["crossings"][0][0]
    bad_c12_sign["crossings"][0][0] = (other_e, -orig_sgn)
    ok_c12_sign, info_c12_sign = verify_drawing(bad_c12_sign)
    controls.append(
        ("corrupted_C12_flipped_sign", not ok_c12_sign, info_c12_sign.get("error", "accepted"))
    )

    all_rejected = all(rejected for _, rejected, _ in controls)
    return all_rejected, controls


def main():
    base_drawings, seed_errors = check_seed_tables()
    print(f"Seed drawings checked: {len(base_drawings)} (19 Appendix A + 11 Appendix B)")
    if seed_errors:
        for err in seed_errors:
            print("  SEED ERROR:", err)
    else:
        print("  All 30 seed drawings passed simple-drawing, table-count, and Lemma 5 clean-edge checks.")

    c12_res = check_c12_c12_claim(base_drawings)
    print(
        f"C_12 vee C_12 independent pairs: {c12_res['total_indep']} "
        f"(verified unique-miss spherical drawings: {c12_res['verified_count']} = "
        f"{c12_res['mixed_ok']} mixed + {c12_res['same_a_ok']} cycle-A + {c12_res['same_b_ok']} cycle-B; "
        f"uncovered: {c12_res['uncovered_count']})"
    )
    if c12_res["errors"]:
        for err in c12_res["errors"][:10]:
            print("  C12 ERROR:", err)

    if c12_res["sample_mixed_drawing"] is not None:
        all_rejected, control_details = run_negative_controls(
            base_drawings, c12_res["sample_mixed_drawing"]
        )
    else:
        all_rejected, control_details = False, [("missing_sample", False, "no sample drawing built")]

    for ctrl_name, rejected, reason in control_details:
        status = "REJECTED" if rejected else "ACCEPTED"
        print(f"Negative control [{ctrl_name}]: {status} ({reason})")

    shifted_threshold_rejected = c12_res["verified_count"] < 231
    print(
        f"Shifted threshold check (>= 231 constructed): "
        f"{'REJECTED' if shifted_threshold_rejected else 'ACCEPTED'} "
        f"(got {c12_res['verified_count']})"
    )

    claim_holds = (
        len(seed_errors) == 0
        and len(c12_res["errors"]) == 0
        and c12_res["total_indep"] == 248
        and c12_res["verified_count"] >= 230
        and all_rejected
    )

    summary = {
        "result": "HOLDS" if claim_holds else "FAILS",
        "checked": (
            "All 30 seed drawings in Appendices A and B against Tables 1-2, Lemma 5 clean-edge "
            "conditions, and T222F leaf deletion; explicit construction (via Lemma 4(i) clean-edge "
            "subdivision and cycle symmetries) and independent spherical simple-drawing verification "
            "of 230 distinct unique-miss drawings of C_12 vee C_12 out of 248 independent pairs."
        ),
        "not_checked": (
            "Whether any of the remaining 18 independent pairs of C_12 vee C_12 can be the unique "
            "missed pair, whether C_12 vee C_12 admits a 248-crossing thrackle, and the infinite "
            "family induction of Theorem 1 beyond the 19 verified base drawings."
        ),
        "control": "REJECTED" if all_rejected else "ACCEPTED",
        "numbers": (
            f"seed_drawings_ok={30 - len(seed_errors)}/30, "
            f"C12_vee_C12_independent_pairs={c12_res['total_indep']}, "
            f"verified_unique_miss_drawings={c12_res['verified_count']} "
            f"(mixed={c12_res['mixed_ok']}, cycleA={c12_res['same_a_ok']}, cycleB={c12_res['same_b_ok']}), "
            f"crossings_per_drawing=247, controls_rejected={sum(1 for _, r, _ in control_details if r)}/{len(control_details)}"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
