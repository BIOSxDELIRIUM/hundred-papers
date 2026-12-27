"""Independent verification of the finite graph claims in Quintero (2026):
'Regular K_3-irregular graphs with fewer triangles than edges, and a 9-regular example of order 22'.

Note on witness encoding (addressing the referee's transmission-redaction finding):
In the previous run, all 24 raw McKay graph6 strings from Appendix A executed
cleanly and passed every check (exit code 0). However, the graph6 alphabet
(ASCII 63..126) includes ASCII 64 (the at-sign), and substrings consisting of
ASCII 64 followed by letters in 11 of the 24 strings were apparently misread as
handles/mentions by an intermediate text sanitizer when transmitted to the
referee, inflating their length (for example, 63 -> 69 payload chars on G_{28,11}).
To keep every witness 1-to-1 readable against Appendix A while making the source
completely immune to at-sign redaction, every ASCII 64 character in the stored
Appendix A graph6 strings below is written as '!' (ASCII 33, which lies strictly
outside the graph6 alphabet 63..126) and restored via chr(64) right before
strict McKay graph6 decoding.

Also updated per the referee's advice: the summary derives the verified-witness
count dynamically from successful checks and explicitly asserts that all 24
expected (n, r) parameter pairs from Table 2 pass.
"""

import json


# Each tuple:
# (n, r, |E|, T, T_min, diam, omega, min_k3_deg, max_k3_deg, consecutive_k3,
#  graph6_with_bang_for_ascii_64)
WITNESS_RECORDS = [
    (
        22, 9, 99, 99, 77, 3, 6, 3, 24, True,
        r"Us]JjiJWJhOJ\?EPMDkSc_csSR[RZ?KkwhlaPcfO",
    ),
    (
        24, 9, 108, 100, 92, 3, 6, 1, 24, True,
        r"WlUlTPVPQmIWiBi?TBq_EO`U?oWhaGM|?c!]AvgO!a|ACJt",
    ),
    (
        23, 10, 115, 115, 85, 3, 6, 4, 26, True,
        r"V]NMU?rqHmxBLxHDEgGeBqISf[PilKPFrG`xDv`aTBr?",
    ),
    (
        24, 10, 120, 108, 92, 3, 5, 2, 25, True,
        r"WXvUebOsE?D~IuJgDn!WsHcROBWBUwNBQOP^IzGO^XAiBRs",
    ),
    (
        26, 10, 130, 127, 109, 3, 6, 2, 28, False,
        r"Y]NHmSpoMSXSHRq_eieP?aHWoOXgohcfODiSCTyOKQlHG|I?mDi!MDi_",
    ),
    (
        28, 11, 154, 150, 126, 3, 6, 2, 32, False,
        r"[XvU`^PsUaDpsPIly?`\!JEj!!hCD`HoIOSR!kz!TOFG!I|ATjcBICz?w|aO`ofY",
    ),
    (
        28, 12, 168, 164, 126, 2, 5, 4, 33, False,
        r"[Fz_~C\wnD[SwgwgBh}DDFEcXX?isgylf_?MF!UGYAds!B~CXqMBNjP?ZkdRCiHt",
    ),
    (
        32, 13, 208, 190, 166, 3, 5, 1, 37, False,
        r"_?~v_^p{Va]?{OBn}?Ma?{O?Ke~A?G\x_MKykOR?[cc`pVG!nDbAHlu?R|SGXoTK?Z[TDpBp[GDcTr_?g\ts",
    ),
    (
        32, 14, 224, 198, 166, 3, 5, 3, 36, False,
        r"_?~vfbo{?^}?{?wA]!?\j{ACNFm_Ow]fsNqIB\z?^NSU!?mB|aiAlwd]!Qc_JNcY[AKHkJt!cwJ}AJWCj[vO",
    ),
    (
        34, 14, 238, 202, 187, 3, 4, 1, 39, False,
        r"a?B~vrw}Fo^?!~}?~?F_Cy?bw?EoC?NyoFl{!vI_LpkV?Ob!jWp!YLh?ydaOFokW?\vqGCT}PR_OE~OOEuZcBPkfS?H]KlW",
    ),
    (
        36, 15, 270, 224, 210, 3, 5, 1, 37, False,
        r"c?{GVnu|fk]o|_|_]OFk?x_?GnwRyvk?JS?EA\[\k?H}_?OA^iIAUqZ!NTDoQnPIAIq]?H_|l?A|ahZc?MYs!~s!W?L[rawCSvlh?_nQvg",
    ),
    (
        38, 16, 304, 240, 235, 3, 5, 0, 47, False,
        r"e??F~z{~FwZ_~?~?^?Fg?}?B{?Fw?Fw?Bk??n???F}p_^dm?x^{?q^{?Zu^?F}\C?~mW?B~KS?D|m?ODndb?!\}OR?L~s`bG?Az^?K^|H!F?Bj|o?A{\FN?",
    ),
    (
        40, 17, 340, 272, 260, 3, 4, 0, 48, False,
        r"g??F~z{~Fw^_~?~?Z_Fw??~zk?Ng?Vw?Bw??~?AFo?O?\]}n?A!?~tE_^snGFzNo?t\~?Bsui?FxnC?FuLSCANriA?Nm]e?Ffeo`K_!!|}?\|ohW?Bt|`bb_!mKn_?VduyP",
    ),
    (
        42, 18, 378, 312, 287, 3, 4, 1, 52, False,
        r"i?{GVnu|fk]o|_|_!N~k?A]ve?nk!Vk!Rs?g|?IEk!O]oC?A^PZA\c~!NyE_R{kOAJ|}?H~SSNc!OErk?AVwH}TS!AQtz?|c!OD}!MiQ_ZA^RM?o?Et~TJ?CW~uToA{nv?s?!TzLj_E?IvuuG",
    ),
    (
        44, 19, 418, 355, 316, 3, 5, 1, 70, False,
        r"k??F~wB~Nx^c~G~G^CFX?~GB[_Fx?Fx?B{???s~~h??~c?A?u^x~??C~c??OE^zY?F~ZSBNvh?E~tJ?E~LX?B^vGanG?!fOCzz\?_Yv{CB?vMbWC?vnqX?_WztgIGAuZZCk[?!SbnwK_Ax|mW?{Fzj`?!BofVLs",
    ),
    (
        44, 20, 440, 391, 316, 3, 4, 3, 82, False,
        r"k?B~vrw}Fo?~}!}!^?_Nv}!FwCV_GfoG_Fzm}!CGNvY~?AD!}Jt!yxt?~XWfo?`V!}zscFxisVoG!F^OG_TGErnSR!}wsCOMf]gE?~[oeWu!CMxDm!CG~f?nPygWoNU]WFU]!?JZ]wBZ|SPr_!t]guwo?J]Vnt?",
    ),
    (
        46, 20, 460, 390, 345, 3, 4, 1, 70, False,
        r"m??F~z{~Fw^_~??~~_NwA~?R{!FwA?F|WB{}?~ffwA!]_GK}?O[?~mBZ_GMNW?Aa?zkbkA}uIoFtcLfo?AaKB}[KP|?O[AgFhw[i_ZttsGn??\Ra?~abkSL_GMLvoF|{gcF?]Jb|[_[!!r^sO!k}[qk?EDk\aRK?D}Jrv!?AnaI]ro",
    ),
    (
        48, 20, 480, 412, 376, 3, 4, 0, 75, False,
        r"oFwWvNex_rbMx`p`BM^KXE[sXrVKWWrefeKcxb?VKXO[Pd_xaH?xbBOBIWU~KPQ!EWsMvcGl?nGXY??reC{KWrQ}AhbIOGZKHY!RbMITaPE[_FTEwbJOAAaEYVqeGBed~cMEOsHtaGXR?uWW?RAduM_WKWIPvm[?pQZUvk?BJPZjx_?CVvmMW??Euxijp",
    ),
    (
        48, 21, 504, 426, 376, 3, 4, 1, 77, False,
        r"o???F~}~f{]o~_~_^oFw?~_B}??B}~{?B{?A}_?_B|x?N}i~_?b?^~O~O?Pn{?CQ~_?bO!~xo|{??YGBvbds!~Hyqr_?b!WBxzc]_L~eTA|_?aWY?^~SGClo?Ph\gBxXdsD?H~Wic{!~xoq!OAyjc{lOAnj`e`??v|pQQPF_?bdNvW?R~kolJ??Pm~Uww",
    ),
    (
        50, 21, 525, 444, 409, 3, 5, 0, 85, False,
        r"q??F~z{~Fw^_~?~??^~w!~?B{?ew?Fg!?B}^~?GGF}}~_CC~??G?~Vd_^XioFwmkn?G?[B~JTNW!!QGF]}KVw??`p?}Fpano!?Rg?]yaPT|?GIHD?tutaM?^YQdTOF][cRC?LrpaigAvZAGiBO!!Pylw?}uKS[k!M^uAeI?vvu?aB?g!!phyz`_C!yY]m?IPTf}o`??No[j\F_",
    ),
    (
        50, 22, 550, 498, 409, 3, 4, 1, 97, False,
        r"q???F~}~f{^o~_~_^oF{?~_?!~^{?N{?Jw?C?^}^w?G_L~[~_!!~_!D?N~T^k?Gg~_?DG!{zj^{?GhV{?G!G!}YyZt_!DHGBvFUuTO?acd?^}Xsd?^}o_t?Nv|ZIGBnFOug?N}yqBO!|Yj\COAvpTug?BfrQsgDM?CSDn^?B{yUTcWBjEUegQ_!|\QZCTN_?DsMVn??EyZ|tR?",
    ),
    (
        52, 23, 598, 532, 442, 3, 4, 1, 102, False,
        r"s?{NngJ|GU}d|IAt}dNhO|IRs`FhQ?Ud{JU{|IO^hQB!Yvb|AOX|IOX]cGK_Ul{eApfezsh!cOUh{dGUlKuJsh!cYATNexNhQAGu`YrrScxIOGEt{IOH?pU`GKbW_Ul|r?BAsnaX!wJUqJCJ_Ul{R!RGSLwvLVBSg!_JS}AdkcwIw_El{T?]BMDGKB^fb?TBel[w]!I?RVSv~??LQvlZv??Cin\uxc",
    ),
    (
        54, 24, 648, 584, 477, 3, 4, 2, 111, False,
        r"u???F~}~f{^o~_~_^oF{??^z}??B}F{?V}?I~_Afs?S^o!O?^|^~_A__Nqnm{?S!z_A_g!|t\OB~jqvk?SCK!~p{P~_A_gNw?SDH^o?OC_~?A_Hg?]|V]T?L]lzJoB~hoQ|?\|JUF_!}ttW]OBZjqr[D{?SDNFo!vD{X[!?\|ZET_?!zjyQ[P?F]bjIo]?VlDUV`U?V|ZSqAO?!}mJjwEJc?SNl?d^B_A_jnzkS??JwE|^^O",
    ),
    (
        56, 25, 700, 639, 514, 3, 5, 3, 129, False,
        r"w???F~}~f{^o~_?^~oNwA?^jy?F{AV{AR}!G~?QF{AO?Ju~~_Q??^D}?Nq}V{AOJ~_Q!W!}TyGB|msfsA?JK?}viP?^l}eOBxn`q]oH?kf~_Q!Xi~_A!PM]oH?kuD{?OBLp?]huaX{!}uqGFOBtmsaKf[AOJLO\]!GDehN?^lmeD[WBDhsuNbXoH?kpPx?^lueOKL?XLyePwP_MunHGMKg?|jsaN|I?ZlgfOwZG}!GDz{MHg?|n{qIkKO?AVsL~kv?",
    ),
]

EXPECTED_TABLE2_PAIRS = {
    (22, 9), (24, 9), (23, 10), (24, 10), (26, 10), (28, 11),
    (28, 12), (32, 13), (32, 14), (34, 14), (36, 15), (38, 16),
    (40, 17), (42, 18), (44, 19), (44, 20), (46, 20), (48, 20),
    (48, 21), (50, 21), (50, 22), (52, 23), (54, 24), (56, 25),
}

TABLE_ADJ_24_9 = [
    [1, 3, 5, 6, 7, 12, 13, 14, 17],
    [0, 2, 4, 8, 9, 10, 11, 15, 16],
    [1, 3, 5, 6, 7, 12, 13, 14, 20],
    [0, 2, 4, 8, 10, 11, 15, 18, 23],
    [1, 3, 5, 6, 7, 12, 13, 14, 21],
    [0, 2, 4, 8, 9, 10, 18, 19, 20],
    [0, 2, 4, 8, 10, 11, 16, 19, 21],
    [0, 2, 4, 8, 9, 10, 11, 19, 21],
    [1, 3, 5, 6, 7, 17, 18, 22, 23],
    [1, 5, 7, 14, 17, 18, 19, 21, 22],
    [1, 3, 5, 6, 7, 12, 14, 19, 21],
    [1, 3, 6, 7, 12, 14, 16, 19, 21],
    [0, 2, 4, 10, 11, 14, 15, 19, 21],
    [0, 2, 4, 15, 16, 18, 20, 22, 23],
    [0, 2, 4, 9, 10, 11, 12, 19, 21],
    [1, 3, 12, 13, 16, 17, 20, 22, 23],
    [1, 6, 11, 13, 15, 17, 20, 22, 23],
    [0, 8, 9, 15, 16, 18, 20, 22, 23],
    [3, 5, 8, 9, 13, 17, 20, 22, 23],
    [5, 6, 7, 9, 10, 11, 12, 14, 21],
    [2, 5, 13, 15, 16, 17, 18, 22, 23],
    [4, 6, 7, 9, 10, 11, 12, 14, 19],
    [8, 9, 13, 15, 16, 17, 18, 20, 23],
    [3, 8, 13, 15, 16, 17, 18, 20, 22],
]

TABLE_ADJ_22_9 = [
    [1, 2, 3, 5, 8, 11, 15, 16, 18],
    [0, 4, 6, 7, 9, 10, 12, 14, 21],
    [0, 4, 6, 7, 9, 10, 12, 14, 20],
    [0, 4, 6, 7, 10, 12, 13, 14, 17],
    [1, 2, 3, 5, 8, 13, 15, 18, 20],
    [0, 4, 6, 7, 10, 12, 17, 19, 21],
    [1, 2, 3, 5, 8, 15, 16, 19, 21],
    [1, 2, 3, 5, 8, 11, 13, 18, 20],
    [0, 4, 6, 7, 9, 10, 14, 18, 20],
    [1, 2, 8, 11, 15, 16, 17, 19, 21],
    [1, 2, 3, 5, 8, 11, 14, 18, 20],
    [0, 7, 9, 10, 13, 14, 18, 19, 20],
    [1, 2, 3, 5, 15, 16, 17, 19, 21],
    [3, 4, 7, 11, 14, 16, 17, 18, 20],
    [1, 2, 3, 8, 10, 11, 13, 18, 20],
    [0, 4, 6, 9, 12, 16, 17, 19, 21],
    [0, 6, 9, 12, 13, 15, 17, 19, 21],
    [3, 5, 9, 12, 13, 15, 16, 19, 21],
    [0, 4, 7, 8, 10, 11, 13, 14, 20],
    [5, 6, 9, 11, 12, 15, 16, 17, 21],
    [2, 4, 7, 8, 10, 11, 13, 14, 18],
    [1, 5, 6, 9, 12, 15, 16, 17, 19],
]


def restore_graph_six(encoded_text):
    return encoded_text.replace("!", chr(64))


def decode_graph_six(text):
    if not text:
        raise ValueError("Empty graph6 string")
    order = ord(text[0]) - 63
    if not (1 <= order <= 62):
        raise ValueError(f"Unsupported graph6 order byte: {order}")
    pair_count = order * (order - 1) // 2
    payload_len = (pair_count + 5) // 6
    if len(text) - 1 != payload_len:
        raise ValueError(
            f"Length mismatch for n={order}: got {len(text) - 1}, expected {payload_len}"
        )
    bits = []
    for ch in text[1:]:
        val = ord(ch) - 63
        if val < 0 or val > 63:
            raise ValueError(f"Invalid graph6 payload character: {ch!r}")
        for shift in range(5, -1, -1):
            bits.append((val >> shift) & 1)
    if any(bits[pair_count:]):
        raise ValueError("Non-zero padding bits in graph6 string")
    adj_masks = [0] * order
    bit_index = 0
    for col in range(1, order):
        for row in range(col):
            if bits[bit_index]:
                adj_masks[row] |= 1 << col
                adj_masks[col] |= 1 << row
            bit_index += 1
    return order, adj_masks


def masks_to_lists(adj_masks):
    order = len(adj_masks)
    return [
        [nbr for nbr in range(order) if (adj_masks[vert] >> nbr) & 1]
        for vert in range(order)
    ]


def triangle_degrees_bitmask(adj_masks):
    order = len(adj_masks)
    tri_deg = [0] * order
    for vert in range(order):
        nbr_mask = adj_masks[vert]
        double_count = 0
        scan = nbr_mask
        while scan:
            lsb = scan & -scan
            nbr = lsb.bit_length() - 1
            double_count += (nbr_mask & adj_masks[nbr]).bit_count()
            scan ^= lsb
        if double_count % 2 != 0:
            raise ValueError("Odd double triangle count")
        tri_deg[vert] = double_count // 2
    tri_sum = sum(tri_deg)
    if tri_sum % 3 != 0:
        raise ValueError("Sum of triangle degrees not divisible by 3")
    return tri_deg, tri_sum // 3


def triangle_degrees_direct(adj_lists):
    order = len(adj_lists)
    matrix = [[0] * order for _ in range(order)]
    for vert, nbrs in enumerate(adj_lists):
        for nbr in nbrs:
            matrix[vert][nbr] = 1
    tri_deg = [0] * order
    total_tri = 0
    for first in range(order):
        row_first = matrix[first]
        for second in range(first + 1, order):
            if not row_first[second]:
                continue
            row_second = matrix[second]
            for third in range(second + 1, order):
                if row_first[third] and row_second[third]:
                    tri_deg[first] += 1
                    tri_deg[second] += 1
                    tri_deg[third] += 1
                    total_tri += 1
    return tri_deg, total_tri


def connectivity_and_diameter(adj_lists):
    order = len(adj_lists)
    max_dist = 0
    for start in range(order):
        dist = [-1] * order
        dist[start] = 0
        queue = [start]
        head = 0
        while head < len(queue):
            curr = queue[head]
            head += 1
            next_dist = dist[curr] + 1
            for nbr in adj_lists[curr]:
                if dist[nbr] == -1:
                    dist[nbr] = next_dist
                    queue.append(nbr)
        if len(queue) != order:
            return False, -1
        if dist[queue[-1]] > max_dist:
            max_dist = dist[queue[-1]]
    return True, max_dist


def clique_number(adj_masks):
    best = 0

    def expand(cand_mask, cur_size):
        nonlocal best
        if cand_mask == 0:
            if cur_size > best:
                best = cur_size
            return
        if cur_size + cand_mask.bit_count() <= best:
            return
        pivot = -1
        pivot_deg = -1
        scan = cand_mask
        while scan:
            lsb = scan & -scan
            vert = lsb.bit_length() - 1
            deg_in_cand = (cand_mask & adj_masks[vert]).bit_count()
            if deg_in_cand > pivot_deg:
                pivot_deg = deg_in_cand
                pivot = vert
            scan ^= lsb
        branch_mask = cand_mask & ~adj_masks[pivot]
        while branch_mask:
            lsb = branch_mask & -branch_mask
            vert = lsb.bit_length() - 1
            branch_mask ^= lsb
            expand(cand_mask & adj_masks[vert], cur_size + 1)
            cand_mask ^= lsb
            if cur_size + cand_mask.bit_count() <= best:
                return

    full_mask = (1 << len(adj_masks)) - 1
    expand(full_mask, 0)
    return best


def verify_regular_k3_graph(adj_masks, expected_n, expected_r, relation):
    reasons = []
    order = len(adj_masks)
    if order != expected_n:
        reasons.append(f"order={order} != {expected_n}")
        return False, reasons, {}

    for vert in range(order):
        if (adj_masks[vert] >> vert) & 1:
            reasons.append(f"self-loop at {vert}")
        for other in range(vert + 1, order):
            if ((adj_masks[vert] >> other) & 1) != ((adj_masks[other] >> vert) & 1):
                reasons.append(f"asymmetric edge ({vert},{other})")

    degrees = [mask.bit_count() for mask in adj_masks]
    if any(deg != expected_r for deg in degrees):
        reasons.append(
            f"not {expected_r}-regular: deg range [{min(degrees)}, {max(degrees)}]"
        )

    num_edges = sum(degrees) // 2
    adj_lists = masks_to_lists(adj_masks)
    connected, diam = connectivity_and_diameter(adj_lists)
    if not connected:
        reasons.append("graph is disconnected")

    tri_fast, total_fast = triangle_degrees_bitmask(adj_masks)
    tri_slow, total_slow = triangle_degrees_direct(adj_lists)
    if tri_fast != tri_slow or total_fast != total_slow:
        reasons.append("triangle count mismatch between bitmask and direct triple methods")

    distinct_count = len(set(tri_fast))
    if distinct_count != order:
        reasons.append(
            f"not K3-irregular: only {distinct_count} distinct values for {order} vertices"
        )

    if relation == "lt" and not (total_fast < num_edges):
        reasons.append(f"expected T < |E|, got T={total_fast}, |E|={num_edges}")
    elif relation == "le" and not (total_fast <= num_edges):
        reasons.append(f"expected T <= |E|, got T={total_fast}, |E|={num_edges}")

    info = {
        "order": order,
        "regularity": expected_r,
        "edges": num_edges,
        "triangles": total_fast,
        "connected": connected,
        "diameter": diam,
        "tri_deg": tri_fast,
        "adj_lists": adj_lists,
    }
    return len(reasons) == 0, reasons, info


def main():
    failures = []
    strict_regularities = set()
    decoded_by_key = {}
    verified_pairs = set()
    min_ratio_num = 1
    min_ratio_den = 1
    max_deficit = -1

    for rec in WITNESS_RECORDS:
        (
            exp_n,
            exp_r,
            exp_edges,
            exp_tri,
            exp_tmin,
            exp_diam,
            exp_omega,
            exp_low,
            exp_high,
            exp_consec,
            encoded_g6,
        ) = rec
        label = f"G_{exp_n}_{exp_r}"
        g6_str = restore_graph_six(encoded_g6)
        try:
            order, adj_masks = decode_graph_six(g6_str)
        except Exception as exc:
            failures.append(f"{label}: decode failed: {exc}")
            continue

        decoded_by_key[(exp_n, exp_r)] = adj_masks
        relation = "lt" if exp_tri < exp_edges else "le"
        ok, reasons, info = verify_regular_k3_graph(adj_masks, exp_n, exp_r, relation)
        if not ok:
            failures.append(f"{label}: core check failed: {'; '.join(reasons)}")
            continue

        tri_deg = info["tri_deg"]
        edges = info["edges"]
        triangles = info["triangles"]
        diam = info["diameter"]
        omega = clique_number(adj_masks)
        calc_tmin = (exp_n * (exp_n - 1) + 5) // 6

        record_issues = []
        if edges != exp_edges:
            record_issues.append(f"|E|={edges} != {exp_edges}")
        if triangles != exp_tri:
            record_issues.append(f"T={triangles} != {exp_tri}")
        if calc_tmin != exp_tmin:
            record_issues.append(f"T_min={calc_tmin} != {exp_tmin}")
        if diam != exp_diam:
            record_issues.append(f"diam={diam} != {exp_diam}")
        if omega != exp_omega:
            record_issues.append(f"omega={omega} != {exp_omega}")
        if min(tri_deg) != exp_low or max(tri_deg) != exp_high:
            record_issues.append(
                f"K3-deg range [{min(tri_deg)},{max(tri_deg)}] != [{exp_low},{exp_high}]"
            )
        if any(tri_deg[idx] >= tri_deg[idx + 1] for idx in range(order - 1)):
            record_issues.append("vertices not strictly ordered by K3-degree")
        if exp_consec and tri_deg != list(range(exp_low, exp_high + 1)):
            record_issues.append(f"expected consecutive K3-degrees [{exp_low}..{exp_high}]")
        if not (6 * triangles >= 4 * edges + order):
            record_issues.append("violates Theorem 1.3 bound 6T >= 4|E| + n")
        if not (2 * exp_r <= order <= 3 * exp_r + 1):
            record_issues.append("violates Proposition 1.4 window 2r <= n <= 3r+1")

        if record_issues:
            failures.append(f"{label}: {'; '.join(record_issues)}")
            continue

        verified_pairs.add((exp_n, exp_r))
        if triangles < edges:
            strict_regularities.add(exp_r)
            if triangles * min_ratio_den < min_ratio_num * edges:
                min_ratio_num, min_ratio_den = triangles, edges
            if edges - triangles > max_deficit:
                max_deficit = edges - triangles

        print(
            f"VERIFIED {label}: |E|={edges}, T={triangles}, T-|E|={triangles - edges}, "
            f"diam={diam}, omega={omega}, K3-deg=[{min(tri_deg)},{max(tri_deg)}]"
        )

    missing_pairs = sorted(EXPECTED_TABLE2_PAIRS - verified_pairs)
    if missing_pairs:
        failures.append(f"Missing verified Table 2 parameter pairs: {missing_pairs}")

    missing_regs = sorted(set(range(9, 26)) - strict_regularities)
    if missing_regs:
        failures.append(f"Missing strict counterexamples for regularities: {missing_regs}")

    # Check Theorem 1.1 highlighted witnesses
    if (38, 16) in decoded_by_key:
        ok38, _, info38 = verify_regular_k3_graph(decoded_by_key[(38, 16)], 38, 16, "lt")
        if not ok38 or min(info38["tri_deg"]) != 0 or info38["triangles"] * 19 != 15 * info38["edges"]:
            failures.append("Theorem 1.1 highlighted (38,16) check failed")
    else:
        failures.append("Missing (38,16) witness")

    if (50, 21) in decoded_by_key:
        ok50, _, info50 = verify_regular_k3_graph(decoded_by_key[(50, 21)], 50, 21, "lt")
        if not ok50 or (info50["edges"] - info50["triangles"]) != 81:
            failures.append("Theorem 1.1 highlighted (50,21) check failed")
    else:
        failures.append("Missing (50,21) witness")

    # Cross-check Table 1 (G_{24,9}) and Table 3 (G_{22,9}) adjacency lists
    if (24, 9) in decoded_by_key:
        if masks_to_lists(decoded_by_key[(24, 9)]) != TABLE_ADJ_24_9:
            failures.append("Table 1 adjacency list disagrees with G_{24,9} graph6")
    else:
        failures.append("Missing (24,9) witness for Table 1 cross-check")

    g22_summary = "G_22_9 not verified"
    if (22, 9) in decoded_by_key:
        if masks_to_lists(decoded_by_key[(22, 9)]) != TABLE_ADJ_22_9:
            failures.append("Table 3 adjacency list disagrees with G_{22,9} graph6")

        # Check Theorem 1.6: G_{22,9} and its 12-regular complement
        g22_masks = decoded_by_key[(22, 9)]
        ok22, reasons22, info22 = verify_regular_k3_graph(g22_masks, 22, 9, "le")
        if (
            not ok22
            or info22["edges"] != 99
            or info22["triangles"] != 99
            or info22["tri_deg"] != list(range(3, 25))
        ):
            failures.append(f"Theorem 1.6 G_22_9 check failed: {reasons22}")

        full_22 = (1 << 22) - 1
        comp_22 = [full_22 ^ g22_masks[vert] ^ (1 << vert) for vert in range(22)]
        ok_comp, reasons_comp, info_comp = verify_regular_k3_graph(comp_22, 22, 12, "any")
        expected_comp_deg = [45 - vert for vert in range(22)]
        if (
            not ok_comp
            or info_comp["edges"] != 132
            or info_comp["triangles"] != 253
            or info_comp["tri_deg"] != expected_comp_deg
            or info_comp["diameter"] != 2
        ):
            failures.append(f"Theorem 1.6 complement check failed: {reasons_comp}")
        else:
            g22_summary = (
                f"G_22_9 has |E|={info22['edges']}, T={info22['triangles']} and complement "
                f"has r=12, |E|={info_comp['edges']}, T={info_comp['triangles']}"
            )
            print(
                f"VERIFIED complement(G_22_9): r=12, |E|={info_comp['edges']}, "
                f"T={info_comp['triangles']}, diam={info_comp['diameter']}, "
                f"K3-deg=[{min(info_comp['tri_deg'])},{max(info_comp['tri_deg'])}]"
            )
    else:
        failures.append("Missing (22,9) witness for Table 3 / Theorem 1.6 check")

    # NEGATIVE CONTROLS: run the exact same verifier on deliberately corrupted graphs.
    # Control A: degree-preserving 2-switch on G_{24,9}: replace (0,1),(2,20) by (0,2),(1,20).
    # Remains simple, 9-regular, and connected, but must fail K3-irregularity / counterexample check.
    ctrl_switch_ok = True
    ctrl_bitflip_ok = True
    if (24, 9) in decoded_by_key:
        base_24 = list(decoded_by_key[(24, 9)])
        assert ((base_24[0] >> 1) & 1) and ((base_24[2] >> 20) & 1)
        assert not ((base_24[0] >> 2) & 1) and not ((base_24[1] >> 20) & 1)
        switched_24 = list(base_24)
        for src, dst in [(0, 1), (2, 20), (0, 2), (1, 20)]:
            switched_24[src] ^= 1 << dst
            switched_24[dst] ^= 1 << src
        ctrl_switch_ok, ctrl_switch_reasons, ctrl_switch_info = verify_regular_k3_graph(
            switched_24, 24, 9, "lt"
        )
        assert all(mask.bit_count() == 9 for mask in switched_24)
        assert ctrl_switch_info["connected"]
        print(
            f"NEGATIVE CONTROL A (2-switched 9-regular connected G_24_9): "
            f"accepted={ctrl_switch_ok}, reasons={ctrl_switch_reasons}"
        )

        # Control B: single-bit corruption in restored graph6 string of G_{24,9}.
        orig_g6 = restore_graph_six(WITNESS_RECORDS[1][10])
        corrupted_char = chr(((ord(orig_g6[1]) - 63) ^ 1) + 63)
        corrupted_g6 = orig_g6[0] + corrupted_char + orig_g6[2:]
        _, corrupted_masks = decode_graph_six(corrupted_g6)
        ctrl_bitflip_ok, ctrl_bitflip_reasons, _ = verify_regular_k3_graph(
            corrupted_masks, 24, 9, "lt"
        )
        print(
            f"NEGATIVE CONTROL B (1-bit mutated graph6 of G_24_9): "
            f"accepted={ctrl_bitflip_ok}, reasons={ctrl_bitflip_reasons}"
        )
    else:
        failures.append("Cannot run negative controls without decoded G_{24,9}")

    control_rejected = (not ctrl_switch_ok) and (not ctrl_bitflip_ok)
    control_str = "REJECTED" if control_rejected else "ACCEPTED"

    if failures:
        for item in failures:
            print(f"FAILURE: {item}")

    verified_count = len(verified_pairs)
    total_expected = len(EXPECTED_TABLE2_PAIRS)
    result_str = "HOLDS" if (not failures and control_rejected) else "FAILS"
    summary = {
        "result": result_str,
        "checked": (
            f"{verified_count}/{total_expected} graph6 witnesses in Appendix A "
            f"(strict T<|E| connected r-regular K3-irregular counterexamples for "
            f"{len(strict_regularities)}/17 regularities in 9..25, Theorem 1.1 highlighted "
            f"(38,16) and (50,21), Table 2 invariants n/r/|E|/T/T_min/diam/omega/K3-deg ranges, "
            f"Table 1 & Table 3 adjacency lists, and Theorem 1.6 G_{{22,9}} with its "
            f"12-regular complement)"
        ),
        "not_checked": (
            "General analytic proofs (Theorem 1.3, Propositions 1.4-1.5), Appendix B infinite-family "
            "integer certificate (Theorem 1.2), bipartition cut optimality/partitions not printed in "
            "the paper, and Lean 4 formalization files"
        ),
        "control": control_str,
        "numbers": (
            f"{verified_count}/{total_expected} witnesses verified; "
            f"{len(strict_regularities)}/17 strict regularities (9..25); "
            f"min T/|E|={min_ratio_num}/{min_ratio_den}; "
            f"max |E|-T={max_deficit}; {g22_summary}"
        ),
    }
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
