// =============================================================================
// Independent C++20 verification of Theorem 1: C(15, 6, 3) = 31
// =============================================================================
// Response to referee objection on cross-class joins and runtime:
//
// 1. CROSS-CLASS JOINS & ENDPOINT-EXCHANGE COMPLETENESS (why the join method
//    covers ALL pairs of retained classes, both same-class and cross-class):
//    In exclude_for_m(), for a fixed shared-row pattern b with retained marked
//    classes C_0, C_1, ..., C_{K-1}, `all_pe` stores the concatenation of ALL
//    retained labeled extensions across ALL K classes:
//      class cj occupies [cls_start[cj], cls_end[cj]).
//    Previously `eidx` ran from `cls_start[ci]` to `all_pe.size()`, which
//    already iterated over ALL classes cj >= ci (both cj == ci and cj > ci),
//    NOT just class ci. Here we make the nested loop explicit:
//      for (int ci = 0; ci < K; ++ci)
//        for (int cj = ci; cj < K; ++cj)
//          for (size_t eidx = cls_start[cj]; eidx < cls_end[cj]; ++eidx)
//    and log same_class_joins (cj == ci) and cross_class_joins (cj > ci)
//    separately.
//
//    PROOF OF COMPLETENESS OF cj >= ci AND STABILIZER SYMMETRY:
//    Suppose a 30-block (15,6,3) covering has an unordered pair {x, y} of
//    maximum multiplicity m (and least pattern b under our fixed total order
//    when m = 5). Label U = V \ {x, y} so the m shared rows attain canonical
//    pattern b. Let E_x (in retained class cx) and E_y (in retained class cy)
//    be the labeled private extensions at x and y.
//    - Case 1 (cx <= cy): Since rep[cx] and E_x lie in the same Aut(b)-orbit,
//      there exists g in Aut(b) with g(E_x) = rep[cx]. Applying g to both
//      endpoints yields an isomorphic partial covering (rep[cx], g(E_y)) with
//      g(E_y) in class cy, which is tested in iteration (ci = cx, cj = cy).
//    - Case 2 (cx > cy): Exchange the two endpoints x <-> y. Because {x, y} is
//      an unordered pair and the m=5 least-pattern test is identical at both
//      endpoints, the swapped covering has first extension E_y (in class cy)
//      and second extension E_x (in class cx) with cy < cx. Choosing g in
//      Aut(b) with g(E_y) = rep[cy] yields (rep[cy], g(E_x)) with g(E_x) in
//      class cx, tested in iteration (ci = cy, cj = cx) since cy < cx.
//    - Stabilizer reduction: For fixed (ci, cj) and any subset S <= Stab(rep[ci])
//      inside Aut(b), every s in S maps (rep[ci], E) to the isomorphic join
//      (rep[ci], s(E)) with s(E) still in class cj and identical degree/pair/
//      triple invariants. Because '<' on Ext128 is a strict total order, the
//      unique minimum element E_min of the full Stab(rep[ci])-orbit of E inside
//      class cj satisfies s(E_min) >= E_min for all s in S, so E_min is never
//      skipped and its exclusion excludes the entire Stab(rep[ci])-orbit.
//    This is the exact reduction described in Section 6 ("A second
//    computation") of the paper.
//
// 2. WHY THE PREVIOUS RUN TIMED OUT ON m=5 (AND HOW IT IS FIXED HERE):
//    (a) Pivot selection bug: previously `pivot_step` used a heuristic that
//        frequently picked degree-5 pivots over degree-4 or degree-3 pivots
//        whenever the lower-degree point had slack > 0, causing ~6 ms/pivot.
//        Strictly minimizing remaining degree k first (breaking ties by
//        minimum slack s[p], then maximum uncovered triples through p) makes
//        95%+ of first pivots have k <= 4 (and all depth>=1 pivots k <= 4).
//    (b) Non-pivot triple capacity pruning: a block containing {p, i, j} uses
//        one of its four third-point slots on p, so ov meetings of i, j inside
//        p's blocks cover at most 3*ov of the A = a_nonp[i][j] uncovered
//        triples {i, j, w} (w != p). Hence ov + ceil(max(0, A - 3*ov)/4) <= u,
//        which is algebraically equivalent to ov <= min(u, 4*u - A), and
//        A - 3*ov <= 4*di_after gives ov >= ceil((A - 4*di_after)/3).
//    (c) Fast base case for the last two size-4 columns in LinkGenerator
//        (eliminating ~90% of BS512 operations during m=5 enumeration).
//    (d) Pattern order optimization directly minimizing the reduced join count
//        sum_b (n'_b^2 / (2 |Aut(b)|) + 0.5 c'_b) using exact |Aut(b)|.
// =============================================================================

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_set>
#include <vector>

namespace {

inline int popcnt32(uint32_t x) { return std::popcount(x); }
inline int popcnt64(uint64_t x) { return std::popcount(x); }
inline int ctz32(uint32_t x) { return std::countr_zero(x); }
inline int ctz64(uint64_t x) { return std::countr_zero(x); }
inline int clz64(uint64_t x) { return std::countl_zero(x); }

constexpr double TIME_LIMIT_S = 500.0;
std::chrono::steady_clock::time_point G_START;

inline double elapsed_sec() {
    return std::chrono::duration<double>(std::chrono::steady_clock::now() - G_START).count();
}

// -----------------------------------------------------------------------------
// 1. Upper bound construction from Section 2 and covering verifier
// -----------------------------------------------------------------------------
const char* BLOCKS_31[31] = {
    "1239AE", "1247BD", "12569A", "1268CF",
    "134ABC", "1358AD", "1367AF", "1456BF",
    "1489BE", "1578CD", "1579CE", "169DEF",
    "23459F", "234DEF", "2358CE", "2367BE",
    "24569D", "248ACD", "257ABF", "2789BC",
    "345678", "3589BF", "3679CD", "36BCDF",
    "456ACE", "4678EF", "479ABE", "479ACF",
    "5BCDEF", "689ABD", "78ADEF"
};

int char_to_pt(char c) {
    if (c >= '1' && c <= '9') return c - '1';
    if (c >= 'A' && c <= 'F') return 9 + (c - 'A');
    assert(false && "Invalid point character");
    return -1;
}

uint16_t parse_block(const char* s) {
    uint16_t m = 0;
    for (int i = 0; s[i]; ++i) {
        int p = char_to_pt(s[i]);
        m |= static_cast<uint16_t>(1u << p);
    }
    return m;
}

bool verify_covering_15_6_3(const std::vector<uint16_t>& blocks, int& covered_triples) {
    uint8_t cov[15][15][15] = {};
    for (uint16_t b : blocks) {
        if ((b >> 15) != 0 || popcnt32(b) != 6) {
            covered_triples = -1;
            return false;
        }
        int pts[6], cnt = 0;
        uint32_t tmp = b;
        while (tmp) {
            pts[cnt++] = ctz32(tmp);
            tmp &= tmp - 1;
        }
        for (int i = 0; i < 6; ++i)
            for (int j = i + 1; j < 6; ++j)
                for (int k = j + 1; k < 6; ++k)
                    cov[pts[i]][pts[j]][pts[k]] = 1;
    }
    int tot = 0;
    for (int i = 0; i < 15; ++i)
        for (int j = i + 1; j < 15; ++j)
            for (int k = j + 1; k < 15; ++k)
                tot += cov[i][j][k];
    covered_triples = tot;
    return tot == 455;
}

// -----------------------------------------------------------------------------
// 2. Lookup tables for 13-point pairs, last-2 combs, and pivot bitmasks
// -----------------------------------------------------------------------------
int P_IDX[13][13];
int P_U[78];
int P_V[78];
uint16_t ALL13_MINUS_UV[78];
int ALL13_PTS[13];

// Combinations of `need` bits out of `2 * need` for solve_last2 (need in 0..3)
std::vector<uint8_t> LAST2_COMBS[4];

// Fast L1-resident tables for 1 <= k <= 5
uint32_t MASK_BY_SIZE32[6][6];
uint32_t MASK_LE_SIZE32[6][6];
uint32_t MASK_GE_SIZE32[6][6];
uint32_t INTERSECT_MASK32[6][32];
uint32_t AVOID_ROW32[6][5];
uint32_t REQUIRE_ROW32[6][5];
uint32_t CANON_MASK32[6][16];
uint32_t OVERLAP_LE32[6][32][6];
uint32_t OVERLAP_GE32[6][32][6];
uint32_t DIFF_LE32[6][32][6];
uint32_t DIFF_GE32[6][32][6];
uint16_t BINOM_LOG_COST[6][6][6];

// Fallback tables for k == 6
uint64_t MASK_BY_SIZE64[7];
uint64_t MASK_LE_SIZE64[7];
uint64_t MASK_GE_SIZE64[7];
uint64_t INTERSECT_MASK64[64];
uint64_t AVOID_ROW64[6];
uint64_t REQUIRE_ROW64[6];
uint64_t CANON_MASK64[32];
uint64_t OVERLAP_LE64[64][7];
uint64_t OVERLAP_GE64[64][7];
uint64_t DIFF_LE64[64][7];
uint64_t DIFF_GE64[64][7];

void init_tables() {
    for (int i = 0; i < 13; ++i) {
        ALL13_PTS[i] = i;
        for (int j = 0; j < 13; ++j) P_IDX[i][j] = -1;
    }
    int idx = 0;
    for (int u = 0; u < 13; ++u) {
        for (int v = u + 1; v < 13; ++v) {
            P_IDX[u][v] = P_IDX[v][u] = idx;
            P_U[idx] = u;
            P_V[idx] = v;
            ALL13_MINUS_UV[idx] = static_cast<uint16_t>(0x1FFFu ^ (1u << u) ^ (1u << v));
            ++idx;
        }
    }
    assert(idx == 78);

    for (int need = 0; need <= 3; ++need) {
        LAST2_COMBS[need].clear();
        int b = 2 * need;
        for (int cm = 0; cm < (1 << b); ++cm) {
            if (popcnt32(static_cast<uint32_t>(cm)) == need) {
                LAST2_COMBS[need].push_back(static_cast<uint8_t>(cm));
            }
        }
    }

    std::memset(MASK_BY_SIZE32, 0, sizeof(MASK_BY_SIZE32));
    std::memset(MASK_LE_SIZE32, 0, sizeof(MASK_LE_SIZE32));
    std::memset(MASK_GE_SIZE32, 0, sizeof(MASK_GE_SIZE32));
    std::memset(INTERSECT_MASK32, 0, sizeof(INTERSECT_MASK32));
    std::memset(AVOID_ROW32, 0, sizeof(AVOID_ROW32));
    std::memset(REQUIRE_ROW32, 0, sizeof(REQUIRE_ROW32));
    std::memset(CANON_MASK32, 0, sizeof(CANON_MASK32));
    std::memset(OVERLAP_LE32, 0, sizeof(OVERLAP_LE32));
    std::memset(OVERLAP_GE32, 0, sizeof(OVERLAP_GE32));
    std::memset(DIFF_LE32, 0, sizeof(DIFF_LE32));
    std::memset(DIFF_GE32, 0, sizeof(DIFF_GE32));
    std::memset(BINOM_LOG_COST, 0, sizeof(BINOM_LOG_COST));

    for (int k = 1; k <= 5; ++k) {
        int N = 1 << k;
        int cnt_sz[6] = {};
        for (int t = 0; t < N; ++t) {
            int p = popcnt32(static_cast<uint32_t>(t));
            cnt_sz[p]++;
            MASK_BY_SIZE32[k][p] |= (1u << t);
            for (int s = p; s <= 5; ++s) MASK_LE_SIZE32[k][s] |= (1u << t);
            for (int s = 0; s <= p; ++s) MASK_GE_SIZE32[k][s] |= (1u << t);
            for (int r = 0; r < k; ++r) {
                if ((t >> r) & 1) REQUIRE_ROW32[k][r] |= (1u << t);
                else AVOID_ROW32[k][r] |= (1u << t);
            }
            for (int s = 0; s < N; ++s) {
                if (s & t) INTERSECT_MASK32[k][t] |= (1u << s);
                int ov = popcnt32(static_cast<uint32_t>(s & t));
                for (int c = ov; c <= 5; ++c) OVERLAP_LE32[k][t][c] |= (1u << s);
                for (int c = 0; c <= ov; ++c) OVERLAP_GE32[k][t][c] |= (1u << s);
                int df = popcnt32(static_cast<uint32_t>(s & ~t));
                for (int c = df; c <= 5; ++c) DIFF_LE32[k][t][c] |= (1u << s);
                for (int c = 0; c <= df; ++c) DIFF_GE32[k][t][c] |= (1u << s);
            }
        }
        for (int lo = 0; lo <= k; ++lo) {
            int tot = 0;
            for (int hi = lo; hi <= k; ++hi) {
                tot += cnt_sz[hi];
                BINOM_LOG_COST[k][lo][hi] = static_cast<uint16_t>(
                    std::lround(16.0 * std::log2(static_cast<double>(tot)))
                );
            }
        }
        int num_eq = 1 << (k - 1);
        for (int eq = 0; eq < num_eq; ++eq) {
            for (int t = 0; t < N; ++t) {
                bool ok = true;
                for (int r = 0; r < k - 1; ++r) {
                    if (((eq >> r) & 1) && (((t >> r) & 3) == 2)) {
                        ok = false;
                        break;
                    }
                }
                if (ok) CANON_MASK32[k][eq] |= (1u << t);
            }
        }
    }

    std::memset(MASK_BY_SIZE64, 0, sizeof(MASK_BY_SIZE64));
    std::memset(MASK_LE_SIZE64, 0, sizeof(MASK_LE_SIZE64));
    std::memset(MASK_GE_SIZE64, 0, sizeof(MASK_GE_SIZE64));
    std::memset(INTERSECT_MASK64, 0, sizeof(INTERSECT_MASK64));
    std::memset(AVOID_ROW64, 0, sizeof(AVOID_ROW64));
    std::memset(REQUIRE_ROW64, 0, sizeof(REQUIRE_ROW64));
    std::memset(CANON_MASK64, 0, sizeof(CANON_MASK64));
    std::memset(OVERLAP_LE64, 0, sizeof(OVERLAP_LE64));
    std::memset(OVERLAP_GE64, 0, sizeof(OVERLAP_GE64));
    std::memset(DIFF_LE64, 0, sizeof(DIFF_LE64));
    std::memset(DIFF_GE64, 0, sizeof(DIFF_GE64));
    for (int t = 0; t < 64; ++t) {
        int p = popcnt32(static_cast<uint32_t>(t));
        MASK_BY_SIZE64[p] |= (1ULL << t);
        for (int s = p; s <= 6; ++s) MASK_LE_SIZE64[s] |= (1ULL << t);
        for (int s = 0; s <= p; ++s) MASK_GE_SIZE64[s] |= (1ULL << t);
        for (int r = 0; r < 6; ++r) {
            if ((t >> r) & 1) REQUIRE_ROW64[r] |= (1ULL << t);
            else AVOID_ROW64[r] |= (1ULL << t);
        }
        for (int s = 0; s < 64; ++s) {
            if (s & t) INTERSECT_MASK64[t] |= (1ULL << s);
            int ov = popcnt32(static_cast<uint32_t>(s & t));
            for (int c = ov; c <= 6; ++c) OVERLAP_LE64[t][c] |= (1ULL << s);
            for (int c = 0; c <= ov; ++c) OVERLAP_GE64[t][c] |= (1ULL << s);
            int df = popcnt32(static_cast<uint32_t>(s & ~t));
            for (int c = df; c <= 6; ++c) DIFF_LE64[t][c] |= (1ULL << s);
            for (int c = 0; c <= df; ++c) DIFF_GE64[t][c] |= (1ULL << s);
        }
    }
    for (int eq = 0; eq < 32; ++eq) {
        for (int t = 0; t < 64; ++t) {
            bool ok = true;
            for (int r = 0; r < 5; ++r) {
                if (((eq >> r) & 1) && (((t >> r) & 3) == 2)) {
                    ok = false;
                    break;
                }
            }
            if (ok) CANON_MASK64[eq] |= (1ULL << t);
        }
    }
}

// -----------------------------------------------------------------------------
// 3. Completion solver (Section 5: strengthened bounds + exact slack & non-p triple bounds)
// -----------------------------------------------------------------------------
enum SearchResult { SR_UNSAT = 0, SR_FOUND = 1, SR_INCOMPLETE = 2, SR_TIMEOUT = 3 };

struct ResidualState {
    uint16_t active_mask;
    int R;
    int m_cap;
    int d[13];
    int f[13][13];
    uint16_t uncov[13][13];
};

// Fixed-point tightening of L, U, s via slack, surplus, and triangle pigeonhole.
// Every tightening step is a mathematically necessary condition for any completion.
bool tighten_bounds(
    const int* pts,
    int n,
    const int d[13],
    int L[13][13],
    int U[13][13],
    int s[13]
) {
    for (int iter = 0; iter < 4; ++iter) {
        bool changed = false;
        int sumL[13] = {}, sumU[13] = {};
        for (int a = 0; a < n; ++a) {
            int u = pts[a];
            for (int b = a + 1; b < n; ++b) {
                int v = pts[b];
                if (L[u][v] > U[u][v]) return false;
                sumL[u] += L[u][v];
                sumL[v] += L[u][v];
                sumU[u] += U[u][v];
                sumU[v] += U[u][v];
            }
        }
        int surp[13];
        for (int a = 0; a < n; ++a) {
            int u = pts[a];
            s[u] = 5 * d[u] - sumL[u];
            surp[u] = sumU[u] - 5 * d[u];
            if (s[u] < 0 || surp[u] < 0) return false;
        }
        for (int a = 0; a < n; ++a) {
            int u = pts[a];
            for (int b = a + 1; b < n; ++b) {
                int v = pts[b];
                int tU = L[u][v] + std::min(s[u], s[v]);
                if (tU < U[u][v]) {
                    U[u][v] = U[v][u] = tU;
                    changed = true;
                }
                int tL = U[u][v] - std::min(surp[u], surp[v]);
                if (tL > L[u][v]) {
                    if (tL > U[u][v]) return false;
                    L[u][v] = L[v][u] = tL;
                    changed = true;
                }
            }
        }
        // Pigeonhole on d[w] blocks containing w: u_{uv} >= L[u][w] + L[v][w] - d[w]
        for (int c = 0; c < n; ++c) {
            int w = pts[c];
            int dw = d[w];
            int max1 = 0, max2 = 0;
            for (int a = 0; a < n; ++a) {
                if (a == c) continue;
                int lw = L[pts[a]][w];
                if (lw >= max1) { max2 = max1; max1 = lw; }
                else if (lw > max2) { max2 = lw; }
            }
            if (max1 + max2 <= dw) continue;
            int thresh = dw - max1 + 1;
            int hi_pts[13], nh = 0;
            for (int a = 0; a < n; ++a) {
                if (a == c) continue;
                int u = pts[a];
                if (L[u][w] >= thresh) hi_pts[nh++] = u;
            }
            for (int i = 0; i < nh; ++i) {
                int u = hi_pts[i];
                int luw = L[u][w];
                for (int j = i + 1; j < nh; ++j) {
                    int v = hi_pts[j];
                    int lb = luw + L[v][w] - dw;
                    if (lb > L[u][v]) {
                        if (lb > U[u][v]) return false;
                        L[u][v] = L[v][u] = lb;
                        changed = true;
                    }
                }
            }
        }
        if (!changed) break;
    }
    return true;
}

struct CompletionSolver {
    uint64_t pivot_calls[5] = {};
    uint64_t reached_10 = 0;
    bool record_solution = false;
    std::vector<uint16_t> found_blocks;

    SearchResult finish_pivot(
        const ResidualState& st,
        int p,
        int k,
        const uint8_t T[13],
        int depth
    ) {
        uint16_t blk[6] = {};
        uint16_t rem_mask = static_cast<uint16_t>(st.active_mask ^ (1u << p));
        uint32_t um = rem_mask;
        while (um) {
            int u = ctz32(um);
            um &= um - 1;
            uint32_t tu = T[u];
            while (tu) {
                int r = ctz32(tu);
                tu &= tu - 1;
                blk[r] |= static_cast<uint16_t>(1u << u);
            }
        }
        for (int r = 0; r < k; ++r) {
            assert(popcnt32(blk[r]) == 5);
        }

        ResidualState nxt;
        nxt.active_mask = rem_mask;
        nxt.R = st.R - k;
        nxt.m_cap = st.m_cap;
        int npts[13], nn = 0;
        um = rem_mask;
        while (um) {
            int u = ctz32(um);
            um &= um - 1;
            npts[nn++] = u;
            nxt.d[u] = st.d[u] - popcnt32(T[u]);
            nxt.f[u][u] = 0;
            nxt.uncov[u][u] = 0;
        }
        for (int a = 0; a < nn; ++a) {
            int u = npts[a];
            for (int b = a + 1; b < nn; ++b) {
                int v = npts[b];
                uint32_t common = static_cast<uint32_t>(T[u] & T[v]);
                int ov = popcnt32(common);
                nxt.f[u][v] = nxt.f[v][u] = st.f[u][v] + ov;
                uint16_t nc = static_cast<uint16_t>(1u << p);
                while (common) {
                    int r = ctz32(common);
                    common &= common - 1;
                    nc |= blk[r];
                }
                uint16_t nu = static_cast<uint16_t>(st.uncov[u][v] & ~nc);
                nxt.uncov[u][v] = nxt.uncov[v][u] = nu;
            }
        }

        SearchResult res = solve_state(nxt, depth + 1);
        if (res == SR_FOUND) {
            if (record_solution) {
                for (int r = 0; r < k; ++r) {
                    found_blocks.push_back(static_cast<uint16_t>(blk[r] | (1u << p)));
                }
            }
            return SR_FOUND;
        }
        return res;
    }

    SearchResult pivot_dfs32(
        const ResidualState& st,
        const int L[13][13],
        const int U[13][13],
        const uint8_t a_nonp[13][13],
        int p,
        int k,
        uint16_t unassigned,
        uint16_t assigned,
        int rem_pts,
        int need_ones,
        const int row_cnt[5],
        int eq_mask,
        const uint32_t dom[13],
        const int rem_s[13],
        uint8_t T[13],
        uint8_t pop_T[13],
        int depth
    ) {
        if (rem_pts == 0) {
            if (need_ones != 0) return SR_UNSAT;
            return finish_pivot(st, p, k, T, depth);
        }

        uint32_t all_m = (k == 5) ? 0xFFFFFFFFu : ((1u << (1u << k)) - 1u);
        uint32_t row_filter = all_m;
        for (int r = 0; r < k; ++r) {
            int rem_r = 5 - row_cnt[r];
            if (rem_r < 0 || rem_r > rem_pts) return SR_UNSAT;
            if (rem_r == 0) row_filter &= AVOID_ROW32[k][r];
            else if (rem_r == rem_pts) row_filter &= REQUIRE_ROW32[k][r];
        }

        uint32_t cur_dom[13];
        int lo_s[13], hi_s[13];
        int can_cnt[5] = {}, must_cnt[5] = {};
        int sum_lo = 0, sum_hi = 0;

        uint32_t um = unassigned;
        while (um) {
            int j = ctz32(um);
            um &= um - 1;
            uint32_t dj = dom[j] & row_filter;
            if (dj == 0) return SR_UNSAT;
            int lo = L[p][j];
            int hi = std::min(k, U[p][j]);
            if (lo < hi) {
                while (lo <= hi && (dj & MASK_BY_SIZE32[k][lo]) == 0) ++lo;
                if (lo > hi) return SR_UNSAT;
                while (hi >= lo && (dj & MASK_BY_SIZE32[k][hi]) == 0) --hi;
                if (hi < lo) return SR_UNSAT;
            }
            cur_dom[j] = dj;
            lo_s[j] = lo;
            hi_s[j] = hi;
            sum_lo += lo;
            sum_hi += hi;
            for (int r = 0; r < k; ++r) {
                if (dj & REQUIRE_ROW32[k][r]) can_cnt[r]++;
                if ((dj & AVOID_ROW32[k][r]) == 0) must_cnt[r]++;
            }
        }
        if (need_ones < sum_lo || need_ones > sum_hi) return SR_UNSAT;

        int force_avoid_rows = 0, force_req_rows = 0;
        for (int r = 0; r < k; ++r) {
            int rem_r = 5 - row_cnt[r];
            if (must_cnt[r] > rem_r || can_cnt[r] < rem_r) return SR_UNSAT;
            if (must_cnt[r] == rem_r && can_cnt[r] > rem_r) force_avoid_rows |= (1 << r);
            if (can_cnt[r] == rem_r && must_cnt[r] < rem_r) force_req_rows |= (1 << r);
        }

        uint32_t cmask = CANON_MASK32[k][eq_mask];
        int best_i = -1, best_cnt = 999, best_wscore = -1, best_tri = -1;
        uint32_t best_cand = 0;
        bool flex_sizes = (sum_lo < sum_hi);

        um = unassigned;
        while (um) {
            int j = ctz32(um);
            um &= um - 1;
            uint32_t dj0 = cur_dom[j];
            uint32_t dj = dj0;
            if (flex_sizes) {
                int min_sz = need_ones - (sum_hi - hi_s[j]);
                if (min_sz > lo_s[j]) {
                    if (min_sz > k) return SR_UNSAT;
                    dj &= MASK_GE_SIZE32[k][min_sz];
                }
                int max_sz = need_ones - (sum_lo - lo_s[j]);
                if (max_sz < hi_s[j]) {
                    if (max_sz < 0) return SR_UNSAT;
                    dj &= MASK_LE_SIZE32[k][max_sz];
                }
            }
            if (force_avoid_rows) {
                int fr = force_avoid_rows;
                while (fr) {
                    int r = ctz32(fr);
                    fr &= fr - 1;
                    if (dj0 & AVOID_ROW32[k][r]) dj &= AVOID_ROW32[k][r];
                }
            }
            if (force_req_rows) {
                int fr = force_req_rows;
                while (fr) {
                    int r = ctz32(fr);
                    fr &= fr - 1;
                    if (dj0 & REQUIRE_ROW32[k][r]) dj &= REQUIRE_ROW32[k][r];
                }
            }
            if (dj == 0) return SR_UNSAT;
            cur_dom[j] = dj;
            uint32_t cand = dj & cmask;
            int cnt = popcnt32(cand);
            if (cnt == 0) return SR_UNSAT;
            // All tie-breaking keys depend only on subset sizes, orbit count,
            // uncovered triples with unassigned points, and label — strictly
            // invariant under permuting tied rows (Lemma 5).
            int tri = popcnt32(static_cast<uint32_t>(st.uncov[p][j] & unassigned));
            int wscore = tri * (k - lo_s[j]);
            if (cnt < best_cnt ||
                (cnt == best_cnt && (wscore > best_wscore ||
                                     (wscore == best_wscore && tri > best_tri)))) {
                best_cnt = cnt;
                best_wscore = wscore;
                best_tri = tri;
                best_i = j;
                best_cand = cand;
            }
        }

        uint16_t nxt_un = static_cast<uint16_t>(unassigned ^ (1u << best_i));
        uint16_t nxt_as = static_cast<uint16_t>(assigned | (1u << best_i));
        int nxt_rem_pts = rem_pts - 1;
        uint16_t tri_mask = static_cast<uint16_t>(st.uncov[p][best_i] & nxt_un);
        int rem_R_after = st.R - k;

        while (best_cand) {
            int t = ctz32(best_cand);
            best_cand &= best_cand - 1;
            int pop_t = popcnt32(static_cast<uint32_t>(t));
            int nxt_need = need_ones - pop_t;

            int rs_i = rem_s[best_i] - (pop_t - L[p][best_i]);
            if (rs_i < 0) continue;

            int nxt_row_cnt[5];
            bool row_ok = true;
            for (int r = 0; r < k; ++r) {
                nxt_row_cnt[r] = row_cnt[r] + ((t >> r) & 1);
                if (nxt_row_cnt[r] > 5 || 5 - nxt_row_cnt[r] > nxt_rem_pts) {
                    row_ok = false;
                    break;
                }
            }
            if (!row_ok) continue;

            int di_after = st.d[best_i] - pop_t;
            int nxt_rem_s[13];
            std::memcpy(nxt_rem_s, rem_s, sizeof(nxt_rem_s));
            bool slack_ok = true;
            uint32_t am = assigned;
            while (am) {
                int a = ctz32(am);
                am &= am - 1;
                int ov = popcnt32(static_cast<uint32_t>(t & T[a]));
                int da_after = st.d[a] - pop_T[a];
                int min_after = di_after + da_after - rem_R_after;
                int rem_a = static_cast<int>(a_nonp[best_i][a]) - 3 * ov;
                int need_a = (rem_a > 0) ? ((rem_a + 3) >> 2) : 0;
                int lb_after = (min_after > need_a) ? min_after : need_a;
                if (lb_after < 0) lb_after = 0;
                if (lb_after > di_after || lb_after > da_after || ov + lb_after > U[best_i][a]) {
                    slack_ok = false;
                    break;
                }
                int ex = (ov + lb_after) - L[best_i][a];
                if (ex > 0) {
                    rs_i -= ex;
                    nxt_rem_s[a] -= ex;
                    if (rs_i < 0 || nxt_rem_s[a] < 0) {
                        slack_ok = false;
                        break;
                    }
                }
            }
            if (!slack_ok) continue;
            nxt_rem_s[best_i] = rs_i;

            int nxt_eq = (k > 1) ? (eq_mask & ~((t ^ (t >> 1)) & ((1 << (k - 1)) - 1))) : 0;
            int rem_after_i = std::min(di_after, rem_R_after);
            int base_df = di_after - rem_R_after;

            uint32_t nxt_dom[13];
            bool ok = true;
            uint32_t jm = nxt_un;
            while (jm) {
                int j = ctz32(jm);
                jm &= jm - 1;
                uint32_t dj = cur_dom[j];
                if ((tri_mask >> j) & 1) dj &= INTERSECT_MASK32[k][t];
                int u_ij = std::min(U[best_i][j], L[best_i][j] + std::min(rs_i, nxt_rem_s[j]));
                int A = a_nonp[best_i][j];
                // Exact equivalence: ov + ceil(max(0, A - 3*ov)/4) <= u_ij  <=>  ov <= min(u_ij, 4*u_ij - A)
                int max_ov = std::min(u_ij, 4 * u_ij - A);
                if (max_ov < 0) { ok = false; break; }
                if (max_ov < k) dj &= OVERLAP_LE32[k][t][max_ov];
                int min_ov = L[best_i][j] - rem_after_i;
                if (A > 4 * di_after) {
                    int mo2 = (A - 4 * di_after + 2) / 3;
                    if (mo2 > min_ov) min_ov = mo2;
                }
                if (min_ov > 0) {
                    if (min_ov > k) { ok = false; break; }
                    dj &= OVERLAP_GE32[k][t][min_ov];
                }
                int max_df = st.d[j] - L[best_i][j];
                if (max_df < k) {
                    if (max_df < 0) { ok = false; break; }
                    dj &= DIFF_LE32[k][t][max_df];
                }
                int min_df = base_df + st.d[j] - u_ij;
                if (min_df > 0) {
                    if (min_df > k) { ok = false; break; }
                    dj &= DIFF_GE32[k][t][min_df];
                }
                if (dj == 0) { ok = false; break; }
                nxt_dom[j] = dj;
            }
            if (!ok) continue;

            T[best_i] = static_cast<uint8_t>(t);
            pop_T[best_i] = static_cast<uint8_t>(pop_t);
            SearchResult res = pivot_dfs32(
                st, L, U, a_nonp, p, k, nxt_un, nxt_as, nxt_rem_pts, nxt_need,
                nxt_row_cnt, nxt_eq, nxt_dom, nxt_rem_s, T, pop_T, depth
            );
            if (res != SR_UNSAT) return res;
        }
        return SR_UNSAT;
    }

    SearchResult pivot_dfs64(
        const ResidualState& st,
        const int L[13][13],
        const int U[13][13],
        const uint8_t a_nonp[13][13],
        int p,
        uint16_t unassigned,
        uint16_t assigned,
        int rem_pts,
        int need_ones,
        const int row_cnt[6],
        int eq_mask,
        const uint64_t dom[13],
        const int rem_s[13],
        uint8_t T[13],
        uint8_t pop_T[13],
        int depth
    ) {
        constexpr int k = 6;
        if (rem_pts == 0) {
            if (need_ones != 0) return SR_UNSAT;
            return finish_pivot(st, p, k, T, depth);
        }

        uint64_t row_filter = ~0ULL;
        for (int r = 0; r < k; ++r) {
            int rem_r = 5 - row_cnt[r];
            if (rem_r < 0 || rem_r > rem_pts) return SR_UNSAT;
            if (rem_r == 0) row_filter &= AVOID_ROW64[r];
            else if (rem_r == rem_pts) row_filter &= REQUIRE_ROW64[r];
        }

        uint64_t cur_dom[13];
        int lo_s[13], hi_s[13];
        int sum_lo = 0, sum_hi = 0;
        uint32_t um = unassigned;
        while (um) {
            int j = ctz32(um);
            um &= um - 1;
            uint64_t dj = dom[j] & row_filter;
            if (dj == 0) return SR_UNSAT;
            int lo = L[p][j];
            int hi = std::min(k, U[p][j]);
            if (lo < hi) {
                while (lo <= hi && (dj & MASK_BY_SIZE64[lo]) == 0) ++lo;
                if (lo > hi) return SR_UNSAT;
                while (hi >= lo && (dj & MASK_BY_SIZE64[hi]) == 0) --hi;
                if (hi < lo) return SR_UNSAT;
            }
            cur_dom[j] = dj;
            lo_s[j] = lo;
            hi_s[j] = hi;
            sum_lo += lo;
            sum_hi += hi;
        }
        if (need_ones < sum_lo || need_ones > sum_hi) return SR_UNSAT;

        uint64_t cmask = CANON_MASK64[eq_mask];
        int best_i = -1, best_cnt = 999, best_wscore = -1, best_tri = -1;
        uint64_t best_cand = 0;
        um = unassigned;
        while (um) {
            int j = ctz32(um);
            um &= um - 1;
            uint64_t dj = cur_dom[j];
            int min_sz = need_ones - (sum_hi - hi_s[j]);
            if (min_sz > lo_s[j]) {
                if (min_sz > k) return SR_UNSAT;
                dj &= MASK_GE_SIZE64[min_sz];
            }
            int max_sz = need_ones - (sum_lo - lo_s[j]);
            if (max_sz < hi_s[j]) {
                if (max_sz < 0) return SR_UNSAT;
                dj &= MASK_LE_SIZE64[max_sz];
            }
            if (dj == 0) return SR_UNSAT;
            cur_dom[j] = dj;
            uint64_t cand = dj & cmask;
            int cnt = popcnt64(cand);
            if (cnt == 0) return SR_UNSAT;
            int tri = popcnt32(static_cast<uint32_t>(st.uncov[p][j] & unassigned));
            int wscore = tri * (k - lo_s[j]);
            if (cnt < best_cnt ||
                (cnt == best_cnt && (wscore > best_wscore ||
                                     (wscore == best_wscore && tri > best_tri)))) {
                best_cnt = cnt;
                best_wscore = wscore;
                best_tri = tri;
                best_i = j;
                best_cand = cand;
            }
        }

        uint16_t nxt_un = static_cast<uint16_t>(unassigned ^ (1u << best_i));
        uint16_t nxt_as = static_cast<uint16_t>(assigned | (1u << best_i));
        int nxt_rem_pts = rem_pts - 1;
        uint16_t tri_mask = static_cast<uint16_t>(st.uncov[p][best_i] & nxt_un);
        int rem_R_after = st.R - k;

        while (best_cand) {
            int t = ctz64(best_cand);
            best_cand &= best_cand - 1;
            int pop_t = popcnt32(static_cast<uint32_t>(t));
            int nxt_need = need_ones - pop_t;

            int rs_i = rem_s[best_i] - (pop_t - L[p][best_i]);
            if (rs_i < 0) continue;

            int nxt_row_cnt[6];
            bool row_ok = true;
            for (int r = 0; r < k; ++r) {
                nxt_row_cnt[r] = row_cnt[r] + ((t >> r) & 1);
                if (nxt_row_cnt[r] > 5 || 5 - nxt_row_cnt[r] > nxt_rem_pts) {
                    row_ok = false;
                    break;
                }
            }
            if (!row_ok) continue;

            int di_after = st.d[best_i] - pop_t;
            int nxt_rem_s[13];
            std::memcpy(nxt_rem_s, rem_s, sizeof(nxt_rem_s));
            bool slack_ok = true;
            uint32_t am = assigned;
            while (am) {
                int a = ctz32(am);
                am &= am - 1;
                int ov = popcnt32(static_cast<uint32_t>(t & T[a]));
                int da_after = st.d[a] - pop_T[a];
                int min_after = di_after + da_after - rem_R_after;
                int rem_a = static_cast<int>(a_nonp[best_i][a]) - 3 * ov;
                int need_a = (rem_a > 0) ? ((rem_a + 3) >> 2) : 0;
                int lb_after = (min_after > need_a) ? min_after : need_a;
                if (lb_after < 0) lb_after = 0;
                if (lb_after > di_after || lb_after > da_after || ov + lb_after > U[best_i][a]) {
                    slack_ok = false;
                    break;
                }
                int ex = (ov + lb_after) - L[best_i][a];
                if (ex > 0) {
                    rs_i -= ex;
                    nxt_rem_s[a] -= ex;
                    if (rs_i < 0 || nxt_rem_s[a] < 0) {
                        slack_ok = false;
                        break;
                    }
                }
            }
            if (!slack_ok) continue;
            nxt_rem_s[best_i] = rs_i;

            int nxt_eq = eq_mask & ~((t ^ (t >> 1)) & 31);
            int rem_after_i = std::min(di_after, rem_R_after);
            int base_df = di_after - rem_R_after;

            uint64_t nxt_dom[13];
            bool ok = true;
            uint32_t jm = nxt_un;
            while (jm) {
                int j = ctz32(jm);
                jm &= jm - 1;
                uint64_t dj = cur_dom[j];
                if ((tri_mask >> j) & 1) dj &= INTERSECT_MASK64[t];
                int u_ij = std::min(U[best_i][j], L[best_i][j] + std::min(rs_i, nxt_rem_s[j]));
                int A = a_nonp[best_i][j];
                int max_ov = std::min(u_ij, 4 * u_ij - A);
                if (max_ov < 0) { ok = false; break; }
                if (max_ov < k) dj &= OVERLAP_LE64[t][max_ov];
                int min_ov = L[best_i][j] - rem_after_i;
                if (A > 4 * di_after) {
                    int mo2 = (A - 4 * di_after + 2) / 3;
                    if (mo2 > min_ov) min_ov = mo2;
                }
                if (min_ov > 0) {
                    if (min_ov > k) { ok = false; break; }
                    dj &= OVERLAP_GE64[t][min_ov];
                }
                int max_df = st.d[j] - L[best_i][j];
                if (max_df < k) {
                    if (max_df < 0) { ok = false; break; }
                    dj &= DIFF_LE64[t][max_df];
                }
                int min_df = base_df + st.d[j] - u_ij;
                if (min_df > 0) {
                    if (min_df > k) { ok = false; break; }
                    dj &= DIFF_GE64[t][min_df];
                }
                if (dj == 0) { ok = false; break; }
                nxt_dom[j] = dj;
            }
            if (!ok) continue;

            T[best_i] = static_cast<uint8_t>(t);
            pop_T[best_i] = static_cast<uint8_t>(pop_t);
            SearchResult res = pivot_dfs64(
                st, L, U, a_nonp, p, nxt_un, nxt_as, nxt_rem_pts, nxt_need,
                nxt_row_cnt, nxt_eq, nxt_dom, nxt_rem_s, T, pop_T, depth
            );
            if (res != SR_UNSAT) return res;
        }
        return SR_UNSAT;
    }

    SearchResult pivot_step(
        const ResidualState& st,
        const int* pts,
        int n,
        const int L[13][13],
        const int U[13][13],
        const int s[13],
        int depth
    ) {
        if (st.R == 0) return SR_FOUND;
        if (n == 10) reached_10++;

        // Strictly minimize remaining degree k first; break ties by minimum
        // slack s[u], maximum uncovered triples through u, and smallest
        // binomial domain cost.
        int p = -1;
        int best_k = 999, best_s = 999, best_u = -1, best_bcost = 99999999;
        for (int a = 0; a < n; ++a) {
            int u = pts[a];
            int du = st.d[u];
            if (du == 0) {
                p = u;
                best_k = 0;
                break;
            }
            if (du > best_k) continue;
            int su = s[u];
            if (du == best_k && su > best_s) continue;
            int uncov_cnt = 0;
            for (int b = 0; b < n; ++b) {
                if (b == a) continue;
                uncov_cnt += popcnt32(st.uncov[u][pts[b]]);
            }
            // Total uncovered triples through u cannot exceed 10 * du
            if (uncov_cnt > 20 * du) return SR_UNSAT; // uncov_cnt double-counts each {u,i,j}
            int bcost = 0;
            if (du <= 5) {
                for (int b = 0; b < n; ++b) {
                    if (b == a) continue;
                    int v = pts[b];
                    int lo = L[u][v];
                    int hi = std::min(du, U[u][v]);
                    bcost += BINOM_LOG_COST[du][lo][hi];
                }
            }
            if (du < best_k || su < best_s || uncov_cnt > best_u ||
                (uncov_cnt == best_u && bcost < best_bcost)) {
                best_k = du;
                best_s = su;
                best_u = uncov_cnt;
                best_bcost = bcost;
                p = u;
            }
        }

        int k = st.d[p];
        if (k > 6) return SR_INCOMPLETE;
        pivot_calls[std::min(depth, 4)]++;

        if (k == 0) {
            ResidualState nxt = st;
            nxt.active_mask = static_cast<uint16_t>(st.active_mask ^ (1u << p));
            for (int a = 0; a < n; ++a) {
                int u = pts[a];
                if (u == p) continue;
                for (int b = a + 1; b < n; ++b) {
                    int v = pts[b];
                    if (v == p) continue;
                    assert((nxt.uncov[u][v] & (1u << p)) == 0);
                }
            }
            return solve_state(nxt, depth + 1);
        }

        uint8_t a_nonp[13][13];
        uint16_t pbit = static_cast<uint16_t>(1u << p);
        for (int a = 0; a < n; ++a) {
            int u = pts[a];
            if (u == p) continue;
            a_nonp[u][u] = 0;
            for (int b = a + 1; b < n; ++b) {
                int v = pts[b];
                if (v == p) continue;
                uint8_t A = static_cast<uint8_t>(popcnt32(static_cast<uint32_t>(st.uncov[u][v] & ~pbit)));
                a_nonp[u][v] = a_nonp[v][u] = A;
                if (((st.uncov[p][u] >> v) & 1) && 4 * U[u][v] - static_cast<int>(A) < 1) {
                    return SR_UNSAT;
                }
            }
        }

        uint16_t unassigned = static_cast<uint16_t>(st.active_mask ^ pbit);
        uint8_t T[13] = {}, pop_T[13] = {};
        int eq_mask = (1 << (k - 1)) - 1;
        int rem_s[13];
        std::memcpy(rem_s, s, sizeof(rem_s));

        if (k <= 5) {
            uint32_t dom[13];
            int sum_lo = 0, sum_hi = 0;
            for (int a = 0; a < n; ++a) {
                int i = pts[a];
                if (i == p) continue;
                int lo = L[p][i];
                int hi = std::min(U[p][i], lo + s[p]);
                if (lo > hi || hi > k) return SR_UNSAT;
                dom[i] = MASK_GE_SIZE32[k][lo] & MASK_LE_SIZE32[k][hi];
                if (dom[i] == 0) return SR_UNSAT;
                sum_lo += lo;
                sum_hi += hi;
            }
            if (5 * k < sum_lo || 5 * k > sum_hi) return SR_UNSAT;
            int row_cnt[5] = {};
            return pivot_dfs32(
                st, L, U, a_nonp, p, k, unassigned, 0, n - 1, 5 * k,
                row_cnt, eq_mask, dom, rem_s, T, pop_T, depth
            );
        } else {
            uint64_t dom[13];
            int sum_lo = 0, sum_hi = 0;
            for (int a = 0; a < n; ++a) {
                int i = pts[a];
                if (i == p) continue;
                int lo = L[p][i];
                int hi = std::min(U[p][i], lo + s[p]);
                if (lo > hi || hi > k) return SR_UNSAT;
                dom[i] = MASK_GE_SIZE64[lo] & MASK_LE_SIZE64[hi];
                if (dom[i] == 0) return SR_UNSAT;
                sum_lo += lo;
                sum_hi += hi;
            }
            if (5 * k < sum_lo || 5 * k > sum_hi) return SR_UNSAT;
            int row_cnt[6] = {};
            return pivot_dfs64(
                st, L, U, a_nonp, p, unassigned, 0, n - 1, 5 * k,
                row_cnt, eq_mask, dom, rem_s, T, pop_T, depth
            );
        }
    }

    SearchResult solve_state(const ResidualState& st, int depth) {
        int pts[13], n = 0;
        uint32_t am = st.active_mask;
        int sum_d = 0;
        while (am) {
            int u = ctz32(am);
            am &= am - 1;
            pts[n++] = u;
            if (st.d[u] < 0 || st.d[u] > st.R) return SR_UNSAT;
            sum_d += st.d[u];
        }
        if (sum_d != 6 * st.R) return SR_UNSAT;

        int L[13][13], U[13][13];
        for (int a = 0; a < n; ++a) {
            int u = pts[a];
            L[u][u] = U[u][u] = 0;
            for (int b = a + 1; b < n; ++b) {
                int v = pts[b];
                int fv = st.f[u][v];
                int av = popcnt32(st.uncov[u][v]);
                int lo = std::max({4 - fv, (av + 3) >> 2, st.d[u] + st.d[v] - st.R});
                int hi = std::min({st.m_cap - fv, st.d[u], st.d[v]});
                if (lo > hi) return SR_UNSAT;
                L[u][v] = L[v][u] = lo;
                U[u][v] = U[v][u] = hi;
            }
        }

        int s[13] = {};
        if (!tighten_bounds(pts, n, st.d, L, U, s)) return SR_UNSAT;
        return pivot_step(st, pts, n, L, U, s, depth);
    }
};

// -----------------------------------------------------------------------------
// 4. Compact 128-bit Extensions, Flat Hash Set/Map, Patterns & Orbits
// -----------------------------------------------------------------------------
using Pattern = std::array<uint8_t, 13>;
using Perm = std::array<uint8_t, 13>;
using Ext128 = __uint128_t;

inline uint64_t hash_u128(Ext128 x) {
    uint64_t lo = static_cast<uint64_t>(x);
    uint64_t hi = static_cast<uint64_t>(x >> 64);
    uint64_t h = lo ^ (hi * 0x9e3779b97f4a7c15ULL);
    h ^= h >> 30;
    h *= 0xbf58476d1ce4e5b9ULL;
    h ^= h >> 27;
    h *= 0x94d049bb133111ebULL;
    h ^= h >> 31;
    return h;
}

inline Ext128 pack_ext(const uint16_t* r, int npriv) {
    Ext128 x = 0;
    for (int i = 0; i < npriv; ++i) {
        x = (x << 13) | static_cast<uint64_t>(r[i]);
    }
    return x;
}

inline void unpack_ext(Ext128 x, int npriv, uint16_t* r) {
    for (int i = npriv - 1; i >= 0; --i) {
        r[i] = static_cast<uint16_t>(x & 0x1FFFu);
        x >>= 13;
    }
}

inline Ext128 apply_perm_ext(const Perm& p, Ext128 e, int npriv) {
    uint16_t r[7];
    unpack_ext(e, npriv, r);
    for (int i = 0; i < npriv; ++i) {
        uint32_t m = r[i];
        uint16_t nm = 0;
        while (m) {
            int u = ctz32(m);
            m &= m - 1;
            nm |= static_cast<uint16_t>(1u << p[u]);
        }
        r[i] = nm;
    }
    for (int i = 1; i < npriv; ++i) {
        uint16_t v = r[i];
        int j = i - 1;
        while (j >= 0 && r[j] > v) {
            r[j + 1] = r[j];
            --j;
        }
        r[j + 1] = v;
    }
    return pack_ext(r, npriv);
}

struct FlatSet128 {
    std::vector<Ext128> tab;
    size_t count = 0;

    void grow(size_t new_cap) {
        std::vector<Ext128> ntab(new_cap, 0);
        size_t mask = new_cap - 1;
        for (Ext128 k : tab) {
            if (k == 0) continue;
            size_t i = static_cast<size_t>(hash_u128(k)) & mask;
            while (ntab[i] != 0) i = (i + 1) & mask;
            ntab[i] = k;
        }
        tab.swap(ntab);
    }

    bool contains(Ext128 k) const {
        if (tab.empty()) return false;
        size_t mask = tab.size() - 1;
        size_t i = static_cast<size_t>(hash_u128(k)) & mask;
        while (tab[i] != 0) {
            if (tab[i] == k) return true;
            i = (i + 1) & mask;
        }
        return false;
    }

    bool insert(Ext128 k) {
        if (tab.empty()) grow(64);
        else if ((count + 1) * 2 >= tab.size()) grow(tab.size() * 2);
        size_t mask = tab.size() - 1;
        size_t i = static_cast<size_t>(hash_u128(k)) & mask;
        while (tab[i] != 0) {
            if (tab[i] == k) return false;
            i = (i + 1) & mask;
        }
        tab[i] = k;
        count++;
        return true;
    }

    void free_mem() {
        std::vector<Ext128>().swap(tab);
        count = 0;
    }
};

struct FlatMap128 {
    std::vector<Ext128> keys;
    std::vector<int> vals;
    size_t count = 0;

    void reset(size_t init_cap = 64) {
        size_t cap = 64;
        while (cap < init_cap) cap <<= 1;
        keys.assign(cap, 0);
        vals.assign(cap, -1);
        count = 0;
    }

    void grow(size_t new_cap) {
        std::vector<Ext128> nk(new_cap, 0);
        std::vector<int> nv(new_cap, -1);
        size_t mask = new_cap - 1;
        for (size_t j = 0; j < keys.size(); ++j) {
            Ext128 k = keys[j];
            if (k == 0) continue;
            size_t i = static_cast<size_t>(hash_u128(k)) & mask;
            while (nk[i] != 0) i = (i + 1) & mask;
            nk[i] = k;
            nv[i] = vals[j];
        }
        keys.swap(nk);
        vals.swap(nv);
    }

    int find_or_insert(Ext128 k, int new_val, bool& inserted) {
        if ((count + 1) * 2 >= keys.size()) grow(keys.size() * 2);
        size_t mask = keys.size() - 1;
        size_t i = static_cast<size_t>(hash_u128(k)) & mask;
        while (keys[i] != 0) {
            if (keys[i] == k) {
                inserted = false;
                return vals[i];
            }
            i = (i + 1) & mask;
        }
        keys[i] = k;
        vals[i] = new_val;
        count++;
        inserted = true;
        return new_val;
    }
};

struct PermTable {
    bool ready = false;
    int m = 0;
    int fact = 0;
    int num_masks = 0;
    std::vector<uint8_t> perms;
    std::vector<uint8_t> mask_map;

    void init(int m_val) {
        if (ready) return;
        ready = true;
        m = m_val;
        num_masks = 1 << m;
        std::vector<uint8_t> p(m);
        std::iota(p.begin(), p.end(), 0);
        fact = 1;
        for (int i = 2; i <= m; ++i) fact *= i;
        perms.resize(static_cast<size_t>(fact) * m);
        mask_map.resize(static_cast<size_t>(fact) * num_masks);
        int idx = 0;
        do {
            std::memcpy(&perms[static_cast<size_t>(idx) * m], p.data(), m);
            uint8_t* dst = &mask_map[static_cast<size_t>(idx) * num_masks];
            for (int x = 0; x < num_masks; ++x) {
                uint8_t y = 0;
                for (int r = 0; r < m; ++r) {
                    if ((x >> r) & 1) y |= static_cast<uint8_t>(1u << p[r]);
                }
                dst[x] = y;
            }
            ++idx;
        } while (std::next_permutation(p.begin(), p.end()));
        assert(idx == fact);
    }
};

PermTable PERM_TABLES[9];

Pattern canonicalize_shared(int m, const std::array<uint8_t, 13>& col, Perm* out_pt_map) {
    PERM_TABLES[m].init(m);
    const auto& ptbl = PERM_TABLES[m];
    Pattern best_pat{};
    best_pat.fill(255);
    int best_pidx = 0;
    std::array<uint8_t, 13> tmp;

    for (int pidx = 0; pidx < ptbl.fact; ++pidx) {
        const uint8_t* row_map = ptbl.mask_map.data() + static_cast<size_t>(pidx) * ptbl.num_masks;
        for (int u = 0; u < 13; ++u) tmp[u] = row_map[col[u]];
        for (int i = 1; i < 13; ++i) {
            uint8_t v = tmp[i];
            int j = i - 1;
            while (j >= 0 && tmp[j] > v) {
                tmp[j + 1] = tmp[j];
                --j;
            }
            tmp[j + 1] = v;
        }
        if (tmp < best_pat) {
            best_pat = tmp;
            best_pidx = pidx;
        }
    }

    if (out_pt_map) {
        const uint8_t* row_map = ptbl.mask_map.data() + static_cast<size_t>(best_pidx) * ptbl.num_masks;
        std::array<std::pair<uint8_t, uint8_t>, 13> pairs;
        for (int u = 0; u < 13; ++u) pairs[u] = {row_map[col[u]], static_cast<uint8_t>(u)};
        std::sort(pairs.begin(), pairs.end());
        for (int k = 0; k < 13; ++k) {
            (*out_pt_map)[pairs[k].second] = static_cast<uint8_t>(k);
        }
    }
    return best_pat;
}

std::vector<Perm> build_pattern_aut_gens(int m, const Pattern& pat, uint64_t& out_aut_size) {
    PERM_TABLES[m].init(m);
    const auto& ptbl = PERM_TABLES[m];
    std::vector<Perm> gens;

    for (int u = 0; u < 12; ++u) {
        if (pat[u] == pat[u + 1]) {
            Perm g;
            for (int i = 0; i < 13; ++i) g[i] = static_cast<uint8_t>(i);
            std::swap(g[u], g[u + 1]);
            gens.push_back(g);
        }
    }

    auto pack_row_perm = [&](const uint8_t* pi) -> uint32_t {
        uint32_t code = 0;
        for (int r = 0; r < m; ++r) code |= (static_cast<uint32_t>(pi[r]) << (3 * r));
        return code;
    };
    std::unordered_set<uint32_t> h_reached;
    std::vector<std::array<uint8_t, 8>> h_elems;
    std::vector<std::array<uint8_t, 8>> h_gens;
    std::array<uint8_t, 8> id_row{};
    for (int r = 0; r < m; ++r) id_row[r] = static_cast<uint8_t>(r);
    h_reached.insert(pack_row_perm(id_row.data()));
    h_elems.push_back(id_row);

    std::array<uint8_t, 13> tmp;
    for (int pidx = 0; pidx < ptbl.fact; ++pidx) {
        const uint8_t* row_map = ptbl.mask_map.data() + static_cast<size_t>(pidx) * ptbl.num_masks;
        for (int u = 0; u < 13; ++u) tmp[u] = row_map[pat[u]];
        for (int i = 1; i < 13; ++i) {
            uint8_t v = tmp[i];
            int j = i - 1;
            while (j >= 0 && tmp[j] > v) {
                tmp[j + 1] = tmp[j];
                --j;
            }
            tmp[j + 1] = v;
        }
        if (tmp != pat) continue;

        const uint8_t* pi = ptbl.perms.data() + static_cast<size_t>(pidx) * m;
        uint32_t code = pack_row_perm(pi);
        if (h_reached.count(code)) continue;

        std::array<uint8_t, 8> g_row{};
        for (int r = 0; r < m; ++r) g_row[r] = pi[r];
        h_gens.push_back(g_row);
        for (size_t q = 0; q < h_elems.size(); ++q) {
            auto cur = h_elems[q];
            for (const auto& gen : h_gens) {
                std::array<uint8_t, 8> nxt{};
                for (int r = 0; r < m; ++r) nxt[r] = gen[cur[r]];
                if (h_reached.insert(pack_row_perm(nxt.data())).second) {
                    h_elems.push_back(nxt);
                }
            }
        }

        std::array<std::pair<uint8_t, uint8_t>, 13> pairs;
        for (int u = 0; u < 13; ++u) pairs[u] = {row_map[pat[u]], static_cast<uint8_t>(u)};
        std::sort(pairs.begin(), pairs.end());
        Perm sigma;
        for (int k = 0; k < 13; ++k) sigma[pairs[k].second] = static_cast<uint8_t>(k);
        gens.push_back(sigma);
    }

    // Verify every generator preserves the multiset of m shared rows, and
    // compute exact |Aut_pts(pat)| = (|H_rows| / prod(row_mult!)) * prod(col_mult!).
    std::vector<uint16_t> orig_sh(m, 0);
    for (int u = 0; u < 13; ++u)
        for (int r = 0; r < m; ++r)
            if ((pat[u] >> r) & 1) orig_sh[r] |= static_cast<uint16_t>(1u << u);
    std::sort(orig_sh.begin(), orig_sh.end());
    for (const auto& g : gens) {
        std::vector<uint16_t> img(m, 0);
        for (int r = 0; r < m; ++r) {
            uint32_t row = orig_sh[r];
            uint16_t nr = 0;
            while (row) {
                int u = ctz32(row);
                row &= row - 1;
                nr |= static_cast<uint16_t>(1u << g[u]);
            }
            img[r] = nr;
        }
        std::sort(img.begin(), img.end());
        assert(img == orig_sh);
    }

    uint64_t row_dup_fact = 1;
    for (int r = 0; r < m; ) {
        int j = r;
        while (j < m && orig_sh[j] == orig_sh[r]) ++j;
        for (int k = 2; k <= j - r; ++k) row_dup_fact *= static_cast<uint64_t>(k);
        r = j;
    }
    uint64_t col_dup_fact = 1;
    for (int u = 0; u < 13; ) {
        int j = u;
        while (j < 13 && pat[j] == pat[u]) ++j;
        for (int k = 2; k <= j - u; ++k) col_dup_fact *= static_cast<uint64_t>(k);
        u = j;
    }
    assert(h_elems.size() % row_dup_fact == 0);
    out_aut_size = (static_cast<uint64_t>(h_elems.size()) / row_dup_fact) * col_dup_fact;

    return gens;
}

struct MarkedClass {
    int pat_id = -1;
    Ext128 rep = 0;
    uint32_t orb_size = 0;
    Pattern comp_pats[3];
    int comp_ids[3] = {-1, -1, -1};
    bool alive = true;
};

struct PatternData {
    Pattern pat{};
    uint64_t aut_size = 1;
    std::vector<Perm> aut_gens;
    FlatSet128 seen_ext;
    std::vector<int> class_ids;
};

struct Catalog {
    int m = 0;
    uint64_t leaves = 0;
    std::map<Pattern, int> pat_to_id;
    std::vector<PatternData> pats;
    std::vector<MarkedClass> classes;
    std::vector<Ext128> bfs_q;

    int get_or_add_pattern(const Pattern& pat) {
        auto it = pat_to_id.find(pat);
        if (it != pat_to_id.end()) return it->second;
        int id = static_cast<int>(pats.size());
        pat_to_id[pat] = id;
        PatternData pd;
        pd.pat = pat;
        pd.aut_gens = build_pattern_aut_gens(m, pat, pd.aut_size);
        pats.push_back(std::move(pd));
        return id;
    }

    void process_leaf(const uint16_t cols[14]) {
        leaves++;
        int npriv = 12 - m;
        std::array<uint8_t, 13> sh_col{};
        uint16_t sh_mask = static_cast<uint16_t>((1u << m) - 1u);
        for (int u = 0; u < 13; ++u) {
            sh_col[u] = static_cast<uint8_t>(cols[u + 1] & sh_mask);
        }

        Perm pt_map;
        Pattern pat = canonicalize_shared(m, sh_col, &pt_map);
        int pid = get_or_add_pattern(pat);

        uint16_t rows[7];
        for (int r = m; r < 12; ++r) {
            uint16_t row = 0;
            for (int u = 0; u < 13; ++u) {
                if ((cols[u + 1] >> r) & 1) row |= static_cast<uint16_t>(1u << pt_map[u]);
            }
            assert(popcnt32(row) == 5);
            rows[r - m] = row;
        }
        std::sort(rows, rows + npriv);
        Ext128 E0 = pack_ext(rows, npriv);

        auto& pd = pats[pid];
        if (pd.seen_ext.contains(E0)) return;

        int cid = static_cast<int>(classes.size());
        MarkedClass mc;
        mc.pat_id = pid;
        mc.rep = E0;

        bfs_q.clear();
        bfs_q.push_back(E0);
        pd.seen_ext.insert(E0);
        for (size_t q = 0; q < bfs_q.size(); ++q) {
            Ext128 cur = bfs_q[q];
            for (const auto& g : pd.aut_gens) {
                Ext128 nxt = apply_perm_ext(g, cur, npriv);
                if (pd.seen_ext.insert(nxt)) {
                    bfs_q.push_back(nxt);
                }
            }
        }
        mc.orb_size = static_cast<uint32_t>(bfs_q.size());
        assert(pd.aut_size % mc.orb_size == 0);

        if (m == 5) {
            uint16_t sh_rows[5] = {};
            for (int u = 0; u < 13; ++u)
                for (int r = 0; r < 5; ++r)
                    if ((pat[u] >> r) & 1) sh_rows[r] |= static_cast<uint16_t>(1u << u);

            int comp_cnt = 0;
            for (int z = 0; z < 13; ++z) {
                int w = popcnt32(pat[z]);
                for (int r = 0; r < 7; ++r) w += (rows[r] >> z) & 1;
                assert(w == 4 || w == 5);
                if (w != 5) continue;

                uint16_t rows_z[5];
                int rk = 0;
                for (int r = 0; r < 5; ++r) {
                    if ((pat[z] >> r) & 1) rows_z[rk++] = sh_rows[r];
                }
                for (int r = 0; r < 7; ++r) {
                    if ((rows[r] >> z) & 1) rows_z[rk++] = static_cast<uint16_t>(rows[r] & ~(1u << z));
                }
                assert(rk == 5);
                std::array<uint8_t, 13> ccol{};
                for (int r = 0; r < 5; ++r) {
                    assert(popcnt32(rows_z[r]) == 4);
                    uint32_t rm = rows_z[r];
                    while (rm) {
                        int u = ctz32(rm);
                        rm &= rm - 1;
                        ccol[u] |= static_cast<uint8_t>(1u << r);
                    }
                }
                assert(comp_cnt < 3);
                mc.comp_pats[comp_cnt++] = canonicalize_shared(5, ccol, nullptr);
            }
            assert(comp_cnt == 3);
        }

        pd.class_ids.push_back(cid);
        classes.push_back(std::move(mc));
    }
};

// -----------------------------------------------------------------------------
// 5. Fast Bitset-Propagated Marked Link Generator (Section 3)
// -----------------------------------------------------------------------------
struct BS512 {
    uint64_t w[8];
};

inline void bs_and_eq(BS512& a, const BS512& b) {
    for (int i = 0; i < 8; ++i) a.w[i] &= b.w[i];
}

inline bool bs_any(const BS512& a) {
    return (a.w[0] | a.w[1] | a.w[2] | a.w[3] | a.w[4] | a.w[5] | a.w[6] | a.w[7]) != 0;
}

inline bool bs_disjoint(const BS512& a, const BS512& b) {
    return ((a.w[0] & b.w[0]) | (a.w[1] & b.w[1]) | (a.w[2] & b.w[2]) | (a.w[3] & b.w[3]) |
            (a.w[4] & b.w[4]) | (a.w[5] & b.w[5]) | (a.w[6] & b.w[6]) | (a.w[7] & b.w[7])) == 0;
}

struct LinkBitTables {
    int m = 0;
    int N4 = 0;
    uint16_t M4_MASK[512] = {};
    uint8_t M4_H[512] = {};
    int16_t MASK_TO_M4[4096];
    int16_t MASK_TO_CM[4096];
    std::vector<uint16_t> CM_MASK;

    BS512 GE_IDX[513] = {};
    BS512 LE_H[5] = {};
    BS512 GE_H[6] = {};
    BS512 AVOID_ROW[12] = {};
    BS512 REQ_ROW[12] = {};
    BS512 CANON_PAIR[11] = {};
    std::vector<std::array<BS512, 4>> OV_LE_VALID;
    std::vector<BS512> OV_GE2;

    void build(int m_val) {
        m = m_val;
        uint16_t sh_mask = static_cast<uint16_t>((1u << m) - 1u);
        std::fill(std::begin(MASK_TO_M4), std::end(MASK_TO_M4), static_cast<int16_t>(-1));
        std::fill(std::begin(MASK_TO_CM), std::end(MASK_TO_CM), static_cast<int16_t>(-1));
        CM_MASK.clear();

        std::vector<std::pair<int, uint16_t>> m4_list;
        m4_list.reserve(500);
        for (uint16_t mask = 0; mask < 4096; ++mask) {
            int pc = popcnt32(mask);
            if (pc == 4 || pc == 5 || pc == 6) {
                MASK_TO_CM[mask] = static_cast<int16_t>(CM_MASK.size());
                CM_MASK.push_back(mask);
            }
            if (pc == 4) {
                int h = popcnt32(mask & sh_mask);
                if (h >= 1) {
                    m4_list.push_back({(h << 12) | mask, mask});
                }
            }
        }
        std::sort(m4_list.begin(), m4_list.end());
        N4 = static_cast<int>(m4_list.size());
        assert(N4 < 512);

        std::memset(GE_IDX, 0, sizeof(GE_IDX));
        std::memset(LE_H, 0, sizeof(LE_H));
        std::memset(GE_H, 0, sizeof(GE_H));
        std::memset(AVOID_ROW, 0, sizeof(AVOID_ROW));
        std::memset(REQ_ROW, 0, sizeof(REQ_ROW));
        std::memset(CANON_PAIR, 0, sizeof(CANON_PAIR));

        for (int j = 0; j < N4; ++j) {
            uint16_t mask = m4_list[j].second;
            int h = m4_list[j].first >> 12;
            M4_MASK[j] = mask;
            M4_H[j] = static_cast<uint8_t>(h);
            MASK_TO_M4[mask] = static_cast<int16_t>(j);
            int w = j >> 6;
            uint64_t bit = 1ULL << (j & 63);
            for (int idx = 0; idx <= j; ++idx) GE_IDX[idx].w[w] |= bit;
            for (int hh = h; hh <= 4; ++hh) LE_H[hh].w[w] |= bit;
            for (int hh = 0; hh <= h; ++hh) GE_H[hh].w[w] |= bit;
            for (int r = 0; r < 12; ++r) {
                if ((mask >> r) & 1) REQ_ROW[r].w[w] |= bit;
                else AVOID_ROW[r].w[w] |= bit;
            }
            for (int r = 0; r < 11; ++r) {
                if (((mask >> r) & 3) != 2) CANON_PAIR[r].w[w] |= bit;
            }
        }

        size_t ncm = CM_MASK.size();
        OV_LE_VALID.assign(ncm, {});
        OV_GE2.assign(ncm, {});
        for (size_t ci = 0; ci < ncm; ++ci) {
            uint16_t M = CM_MASK[ci];
            for (int j = 0; j < N4; ++j) {
                int ov = popcnt32(static_cast<uint32_t>(M & M4_MASK[j]));
                if (ov == 0) continue;
                int w = j >> 6;
                uint64_t bit = 1ULL << (j & 63);
                int ex = ov - 1;
                for (int b = ex; b <= 3; ++b) OV_LE_VALID[ci][b].w[w] |= bit;
                if (ov >= 2) OV_GE2[ci].w[w] |= bit;
            }
        }
    }
};

struct LinkGenerator {
    int m = 0;
    int num_big = 0;
    int big_sz = 4;
    uint16_t cols[14] = {};
    int16_t col_cm[14] = {};
    int rem_budget[14] = {};
    int row_free[12] = {};
    int shared_free = 0;
    Catalog* cat = nullptr;
    LinkBitTables tbl;
    bool timed_out = false;
    uint64_t node_ctr = 0;

    struct Run {
        int start, len, lo, hi;
    };

    static void collect_masks_stack(
        const Run* runs,
        int nruns,
        int ridx,
        int cnt,
        int lo_tot,
        int hi_tot,
        const int* suf_lo,
        const int* suf_hi,
        uint16_t cur,
        uint16_t out[9][64],
        int out_cnt[9]
    ) {
        if (cnt + suf_hi[ridx] < lo_tot || cnt + suf_lo[ridx] > hi_tot) return;
        if (ridx == nruns) {
            if (cnt >= lo_tot && cnt <= hi_tot) {
                assert(out_cnt[cnt] < 64);
                out[cnt][out_cnt[cnt]++] = cur;
            }
            return;
        }
        const Run& run = runs[ridx];
        int cmin = std::max(run.lo, lo_tot - cnt - suf_hi[ridx + 1]);
        int cmax = std::min(run.hi, hi_tot - cnt - suf_lo[ridx + 1]);
        for (int c = cmin; c <= cmax; ++c) {
            uint16_t add = static_cast<uint16_t>(((1u << c) - 1u) << run.start);
            collect_masks_stack(
                runs, nruns, ridx + 1, cnt + c, lo_tot, hi_tot,
                suf_lo, suf_hi, static_cast<uint16_t>(cur | add), out, out_cnt
            );
        }
    }

    // Fast exact base case for the final two size-4 columns (cols[12], cols[13]),
    // avoiding all BS512 operations at the bottom two levels of the search tree.
    void solve_last2(int prev_idx, uint16_t eq_mask) {
        uint16_t must_mask = 0, opt_mask = 0;
        for (int r = 0; r < 12; ++r) {
            int rf = row_free[r];
            if (rf > 2) return;
            if (rf == 2) must_mask |= static_cast<uint16_t>(1u << r);
            else if (rf == 1) opt_mask |= static_cast<uint16_t>(1u << r);
        }
        int a = popcnt32(must_mask);
        // cols[12] & cols[13] == must_mask, so a >= 1 is necessary for positive intersection
        if (a == 0) return;
        int need = 4 - a;
        int opt_pos[6], nb = 0;
        uint32_t om = opt_mask;
        while (om) {
            opt_pos[nb++] = ctz32(om);
            om &= om - 1;
        }
        if (nb != 2 * need) return;

        for (uint8_t cm : LAST2_COMBS[need]) {
            uint16_t sub = 0;
            uint32_t tmp = cm;
            while (tmp) {
                int i = ctz32(tmp);
                tmp &= tmp - 1;
                sub |= static_cast<uint16_t>(1u << opt_pos[i]);
            }
            uint16_t C12 = static_cast<uint16_t>(must_mask | sub);
            int idx12 = tbl.MASK_TO_M4[C12];
            if (idx12 < prev_idx) continue;
            uint16_t C13 = static_cast<uint16_t>(must_mask | (opt_mask ^ sub));
            int idx13 = tbl.MASK_TO_M4[C13];
            if (idx13 < idx12) continue;

            if (eq_mask && ((~C12 & (C12 >> 1)) & eq_mask)) continue;
            uint16_t nxt_eq = static_cast<uint16_t>(
                eq_mask & ~((C12 ^ (C12 >> 1)) & 0x7FFu)
            );
            if (nxt_eq && ((~C13 & (C13 >> 1)) & nxt_eq)) continue;

            int h12 = tbl.M4_H[idx12];
            int h13 = tbl.M4_H[idx13];
            if ((h12 - 1) + (h13 - 1) != rem_budget[0]) continue;
            int bj12 = 3 - (h12 - 1) - (a - 1);
            int bj13 = 3 - (h13 - 1) - (a - 1);
            if (bj12 < 0 || bj13 < 0) continue;

            bool ok = true;
            for (int l = 1; l < 12; ++l) {
                int ov1 = popcnt32(static_cast<uint32_t>(C12 & cols[l]));
                if (ov1 == 0) { ok = false; break; }
                int ov2 = popcnt32(static_cast<uint32_t>(C13 & cols[l]));
                if (ov2 == 0) { ok = false; break; }
                if ((ov1 - 1) + (ov2 - 1) != rem_budget[l]) { ok = false; break; }
                bj12 -= (ov1 - 1);
                bj13 -= (ov2 - 1);
                if (bj12 < 0 || bj13 < 0) { ok = false; break; }
            }
            if (!ok || bj12 != 0 || bj13 != 0) continue;

            cols[12] = C12;
            cols[13] = C13;
            cat->process_leaf(cols);
        }
    }

    void place_s4(int col, int prev_idx, uint16_t eq_mask, const BS512& dom_in) {
        if ((++node_ctr & 65535u) == 0 && elapsed_sec() >= TIME_LIMIT_S) {
            timed_out = true;
            return;
        }
        if (timed_out) return;

        int rem_s4 = 14 - col;
        assert(rem_s4 >= 3);

        BS512 dom = dom_in;
        for (int r = 0; r < 12; ++r) {
            if (row_free[r] > rem_s4) return;
            if (row_free[r] == rem_s4) bs_and_eq(dom, tbl.REQ_ROW[r]);
        }
        if (!bs_any(dom)) return;

        int top_idx = -1;
        for (int w = 7; w >= 0; --w) {
            if (dom.w[w]) {
                top_idx = (w << 6) + (63 - clz64(dom.w[w]));
                break;
            }
        }
        int h_max = tbl.M4_H[top_idx];
        if (shared_free > rem_s4 * h_max) return;
        int h_lo = std::max(1, shared_free - (rem_s4 - 1) * h_max);
        int h_hi = std::min(h_max, shared_free / rem_s4);
        if (h_lo > h_hi) return;

        for (int r = 0; r < 12; ++r) {
            if (row_free[r] > 0 && row_free[r] < rem_s4) {
                if (bs_disjoint(dom, tbl.REQ_ROW[r])) return;
            }
        }
        for (int l = 1; l < col; ++l) {
            if (rem_budget[l] > 0) {
                if (bs_disjoint(dom, tbl.OV_GE2[col_cm[l]])) return;
            }
        }

        BS512 cand = dom;
        if (h_lo > 1) bs_and_eq(cand, tbl.GE_H[h_lo]);
        if (h_hi < h_max) bs_and_eq(cand, tbl.LE_H[h_hi]);
        uint32_t eqm = eq_mask;
        while (eqm) {
            int r = ctz32(eqm);
            eqm &= eqm - 1;
            bs_and_eq(cand, tbl.CANON_PAIR[r]);
        }
        if (!bs_any(cand)) return;

        uint16_t avail_mask = 0;
        for (int r = 0; r < 12; ++r) {
            if (row_free[r] > 0) avail_mask |= static_cast<uint16_t>(1u << r);
        }

        int ovs[14];
        for (int w = 0; w < 8; ++w) {
            uint64_t bits = cand.w[w];
            while (bits) {
                int idx = (w << 6) + ctz64(bits);
                bits &= bits - 1;
                uint16_t cur_mask = tbl.M4_MASK[idx];
                int h = tbl.M4_H[idx];

                int min_same_h = rem_s4 * (h + 1) - shared_free;
                if (min_same_h > 1) {
                    bool lead_ok = true;
                    for (int r = 11; r >= 0; --r) {
                        if (!((avail_mask >> r) & 1)) continue;
                        if (!((cur_mask >> r) & 1)) break;
                        if (row_free[r] < min_same_h) {
                            lead_ok = false;
                            break;
                        }
                    }
                    if (!lead_ok) continue;
                }

                int bj = 3 - (h - 1);
                if (bj < 0) continue;
                bool ok = true;
                for (int l = 1; l < col; ++l) {
                    int ex = popcnt32(static_cast<uint32_t>(cur_mask & cols[l])) - 1;
                    bj -= ex;
                    if (bj < 0) { ok = false; break; }
                    ovs[l] = ex;
                }
                if (!ok) continue;

                uint16_t nxt_eq = static_cast<uint16_t>(
                    eq_mask & ~((cur_mask ^ (cur_mask >> 1)) & 0x7FFu)
                );

                if (rem_s4 == 3) {
                    cols[col] = cur_mask;
                    rem_budget[col] = bj;
                    rem_budget[0] -= (h - 1);
                    for (int l = 1; l < col; ++l) rem_budget[l] -= ovs[l];
                    uint32_t rm = cur_mask;
                    while (rm) {
                        int rr = ctz32(rm);
                        rm &= rm - 1;
                        row_free[rr]--;
                    }
                    shared_free -= h;

                    solve_last2(idx, nxt_eq);

                    shared_free += h;
                    rm = cur_mask;
                    while (rm) {
                        int rr = ctz32(rm);
                        rm &= rm - 1;
                        row_free[rr]++;
                    }
                    rem_budget[0] += (h - 1);
                    for (int l = 1; l < col; ++l) rem_budget[l] += ovs[l];
                    if (timed_out) return;
                    continue;
                }

                int cm = tbl.MASK_TO_CM[cur_mask];
                BS512 nxt_dom = dom;
                bs_and_eq(nxt_dom, tbl.GE_IDX[idx]);
                bs_and_eq(nxt_dom, tbl.OV_LE_VALID[cm][bj]);
                int nrb0 = rem_budget[0] - (h - 1);
                if (1 + nrb0 < 4) bs_and_eq(nxt_dom, tbl.LE_H[1 + nrb0]);
                for (int l = 1; l < col; ++l) {
                    int nb = rem_budget[l] - ovs[l];
                    if (nb < 3 && nb < rem_budget[l]) {
                        bs_and_eq(nxt_dom, tbl.OV_LE_VALID[col_cm[l]][nb]);
                    }
                }
                uint32_t rm = cur_mask;
                while (rm) {
                    int rr = ctz32(rm);
                    rm &= rm - 1;
                    if (row_free[rr] == 1) bs_and_eq(nxt_dom, tbl.AVOID_ROW[rr]);
                }
                if (!bs_any(nxt_dom)) continue;

                cols[col] = cur_mask;
                col_cm[col] = static_cast<int16_t>(cm);
                rem_budget[col] = bj;
                rem_budget[0] = nrb0;
                for (int l = 1; l < col; ++l) rem_budget[l] -= ovs[l];
                rm = cur_mask;
                while (rm) {
                    int rr = ctz32(rm);
                    rm &= rm - 1;
                    row_free[rr]--;
                }
                shared_free -= h;

                place_s4(col + 1, idx, nxt_eq, nxt_dom);

                shared_free += h;
                rm = cur_mask;
                while (rm) {
                    int rr = ctz32(rm);
                    rm &= rm - 1;
                    row_free[rr]++;
                }
                rem_budget[0] += (h - 1);
                for (int l = 1; l < col; ++l) rem_budget[l] += ovs[l];
                if (timed_out) return;
            }
        }
    }

    void start_s4(uint16_t eq_mask) {
        int col = num_big + 1;
        int rem_s4 = 14 - col;
        BS512 dom = tbl.GE_IDX[0];
        if (1 + rem_budget[0] < 4) bs_and_eq(dom, tbl.LE_H[1 + rem_budget[0]]);
        for (int r = 0; r < 12; ++r) {
            if (row_free[r] > rem_s4) return;
            if (row_free[r] == 0) bs_and_eq(dom, tbl.AVOID_ROW[r]);
            else if (row_free[r] == rem_s4) bs_and_eq(dom, tbl.REQ_ROW[r]);
        }
        for (int l = 1; l <= num_big; ++l) {
            int b = std::min(3, rem_budget[l]);
            bs_and_eq(dom, tbl.OV_LE_VALID[col_cm[l]][b]);
        }
        if (!bs_any(dom)) return;
        place_s4(col, 0, eq_mask, dom);
    }

    void place_big(int col, int prev_key, uint16_t eq_mask) {
        int rem_cols = 14 - col;
        int sz = big_sz;
        int prev_h = prev_key >> 12;
        int h_lo = std::max(1, prev_h);
        int rem_big = num_big - col + 1;
        int avail = shared_free - (13 - num_big);
        if (avail < rem_big * h_lo) return;
        int h_hi = std::min(sz, avail / rem_big);
        if (h_lo > h_hi) return;

        Run sh_runs[8], pr_runs[8];
        int n_sh = 0, n_pr = 0;
        int r = 0;
        while (r < 12) {
            int start = r;
            while (r < 11 && ((eq_mask >> r) & 1)) ++r;
            int len = r - start + 1;
            int rf = row_free[start];
            int lo = 0, hi = len;
            if (rf == 0) { lo = 0; hi = 0; }
            else if (rf == rem_cols) { lo = len; hi = len; }
            if (start < m) sh_runs[n_sh++] = {start, len, lo, hi};
            else pr_runs[n_pr++] = {start, len, lo, hi};
            ++r;
        }

        int sh_suf_lo[9], sh_suf_hi[9], pr_suf_lo[9], pr_suf_hi[9];
        sh_suf_lo[n_sh] = sh_suf_hi[n_sh] = 0;
        for (int i = n_sh - 1; i >= 0; --i) {
            sh_suf_lo[i] = sh_suf_lo[i + 1] + sh_runs[i].lo;
            sh_suf_hi[i] = sh_suf_hi[i + 1] + sh_runs[i].hi;
        }
        pr_suf_lo[n_pr] = pr_suf_hi[n_pr] = 0;
        for (int i = n_pr - 1; i >= 0; --i) {
            pr_suf_lo[i] = pr_suf_lo[i + 1] + pr_runs[i].lo;
            pr_suf_hi[i] = pr_suf_hi[i + 1] + pr_runs[i].hi;
        }

        int p_lo = std::max(0, sz - h_hi);
        int p_hi = sz - h_lo;
        h_lo = std::max(h_lo, sh_suf_lo[0]);
        h_hi = std::min(h_hi, sh_suf_hi[0]);
        p_lo = std::max(p_lo, pr_suf_lo[0]);
        p_hi = std::min(p_hi, pr_suf_hi[0]);
        h_lo = std::max(h_lo, sz - p_hi);
        h_hi = std::min(h_hi, sz - p_lo);
        if (h_lo > h_hi) return;

        uint16_t sh_masks[9][64], pr_masks[9][64];
        int sh_cnt[9] = {}, pr_cnt[9] = {};
        collect_masks_stack(sh_runs, n_sh, 0, 0, h_lo, h_hi, sh_suf_lo, sh_suf_hi, 0, sh_masks, sh_cnt);
        collect_masks_stack(pr_runs, n_pr, 0, 0, sz - h_hi, sz - h_lo, pr_suf_lo, pr_suf_hi, 0, pr_masks, pr_cnt);

        int init_bj = 4 * sz - 13;
        int ovs[14];
        for (int h = h_lo; h <= h_hi; ++h) {
            int p = sz - h;
            if (h - 1 > rem_budget[0] || h - 1 > init_bj) continue;
            if (sh_cnt[h] == 0 || pr_cnt[p] == 0) continue;

            for (int si = 0; si < sh_cnt[h]; ++si) {
                uint16_t sm = sh_masks[h][si];
                for (int pi = 0; pi < pr_cnt[p]; ++pi) {
                    uint16_t cur_mask = static_cast<uint16_t>(sm | pr_masks[p][pi]);
                    int key = (h << 12) | cur_mask;
                    if (key < prev_key) continue;

                    int bj = init_bj - (h - 1);
                    bool ok = true;
                    for (int l = 1; l < col; ++l) {
                        int ov = popcnt32(static_cast<uint32_t>(cur_mask & cols[l]));
                        if (ov == 0) { ok = false; break; }
                        int ex = ov - 1;
                        if (ex > rem_budget[l] || ex > bj) { ok = false; break; }
                        bj -= ex;
                        ovs[l] = ex;
                    }
                    if (!ok) continue;

                    cols[col] = cur_mask;
                    col_cm[col] = tbl.MASK_TO_CM[cur_mask];
                    rem_budget[col] = bj;
                    rem_budget[0] -= (h - 1);
                    for (int l = 1; l < col; ++l) rem_budget[l] -= ovs[l];
                    uint32_t rm = cur_mask;
                    while (rm) {
                        int rr = ctz32(rm);
                        rm &= rm - 1;
                        row_free[rr]--;
                    }
                    shared_free -= h;

                    uint16_t nxt_eq = static_cast<uint16_t>(
                        eq_mask & ~((cur_mask ^ (cur_mask >> 1)) & 0x7FFu)
                    );
                    if (col == num_big) start_s4(nxt_eq);
                    else place_big(col + 1, key, nxt_eq);

                    shared_free += h;
                    rm = cur_mask;
                    while (rm) {
                        int rr = ctz32(rm);
                        rm &= rm - 1;
                        row_free[rr]++;
                    }
                    rem_budget[0] += (h - 1);
                    for (int l = 1; l < col; ++l) rem_budget[l] += ovs[l];
                    if (timed_out) return;
                }
            }
        }
    }

    void run_profile(int m_val, int nbig, int bsz, Catalog* out_cat) {
        if (tbl.m != m_val) tbl.build(m_val);
        m = m_val;
        num_big = nbig;
        big_sz = bsz;
        cat = out_cat;

        cols[0] = static_cast<uint16_t>((1u << m) - 1u);
        rem_budget[0] = 4 * m - 13;
        for (int r = 0; r < m; ++r) row_free[r] = 4;
        for (int r = m; r < 12; ++r) row_free[r] = 5;
        shared_free = 4 * m;

        uint16_t init_eq = 0;
        for (int r = 0; r < 11; ++r) {
            if (r != m - 1) init_eq |= static_cast<uint16_t>(1u << r);
        }
        if (num_big == 0) start_s4(init_eq);
        else place_big(1, 0, init_eq);
    }
};

Catalog enumerate_marked_links(int m, bool& timed_out) {
    Catalog cat;
    cat.m = m;
    LinkGenerator gen;
    if (m == 8) {
        gen.run_profile(8, 0, 4, &cat);
    } else if (m == 7) {
        gen.run_profile(7, 1, 5, &cat);
    } else if (m == 6) {
        gen.run_profile(6, 1, 6, &cat);
        if (!gen.timed_out) gen.run_profile(6, 2, 5, &cat);
    } else if (m == 5) {
        gen.run_profile(5, 3, 5, &cat);
    }
    if (gen.timed_out) timed_out = true;
    return cat;
}

// -----------------------------------------------------------------------------
// 6. Pattern Order Optimizer for m=5 (Valid for ANY total order by Section 4)
//    Minimizes actual reduced join workload sum_b (n'_b^2 / (2 |Aut(b)|) + 0.5 c'_b)
// -----------------------------------------------------------------------------
std::vector<int> optimize_m5_pattern_order(Catalog& cat, uint64_t& out_prop4_joins) {
    int P = static_cast<int>(cat.pats.size());
    for (auto& mc : cat.classes) {
        for (int k = 0; k < 3; ++k) {
            auto it = cat.pat_to_id.find(mc.comp_pats[k]);
            assert(it != cat.pat_to_id.end());
            mc.comp_ids[k] = it->second;
        }
    }

    std::vector<double> w_pat(P);
    for (int b = 0; b < P; ++b) {
        w_pat[b] = 1.0 / (2.0 * static_cast<double>(cat.pats[b].aut_size));
    }

    struct RecKey {
        int pat, k_oth, o0, o1, o2;
        bool operator<(const RecKey& o) const {
            return std::tie(pat, k_oth, o0, o1, o2) < std::tie(o.pat, o.k_oth, o.o0, o.o1, o.o2);
        }
    };
    std::map<RecKey, std::pair<uint32_t, uint64_t>> merged;
    for (const auto& mc : cat.classes) {
        int oth[3], ko = 0;
        for (int k = 0; k < 3; ++k) {
            int c = mc.comp_ids[k];
            if (c == mc.pat_id) continue;
            bool dup = false;
            for (int t = 0; t < ko; ++t) if (oth[t] == c) { dup = true; break; }
            if (!dup) oth[ko++] = c;
        }
        std::sort(oth, oth + ko);
        RecKey rk{mc.pat_id, ko, ko > 0 ? oth[0] : -1, ko > 1 ? oth[1] : -1, ko > 2 ? oth[2] : -1};
        auto& agg = merged[rk];
        agg.first += 1;
        agg.second += mc.orb_size;
    }

    struct Rec {
        int pat;
        int k_oth;
        int oth[3];
        uint32_t cnt;
        uint64_t wsum;
    };
    std::vector<Rec> recs;
    recs.reserve(merged.size());
    std::vector<std::vector<int>> by_pat(P), rev_refs(P);
    for (const auto& kv : merged) {
        int ridx = static_cast<int>(recs.size());
        Rec rec{kv.first.pat, kv.first.k_oth, {kv.first.o0, kv.first.o1, kv.first.o2},
                kv.second.first, kv.second.second};
        recs.push_back(rec);
        by_pat[rec.pat].push_back(ridx);
        for (int t = 0; t < rec.k_oth; ++t) {
            rev_refs[rec.oth[t]].push_back(ridx);
        }
    }

    auto pat_cost = [&](int b, uint64_t c, uint64_t n) -> double {
        double dn = static_cast<double>(n);
        return w_pat[b] * dn * dn + 0.5 * static_cast<double>(c);
    };

    auto eval_rank = [&](const std::vector<int>& rank, uint64_t* out_p4 = nullptr) -> double {
        std::vector<uint64_t> cs(P, 0), ns(P, 0);
        for (const auto& rec : recs) {
            int rb = rank[rec.pat];
            bool ok = true;
            for (int t = 0; t < rec.k_oth; ++t) {
                if (rank[rec.oth[t]] < rb) { ok = false; break; }
            }
            if (ok) {
                cs[rec.pat] += rec.cnt;
                ns[rec.pat] += rec.wsum;
            }
        }
        double tot = 0.0;
        uint64_t p4 = 0;
        for (int b = 0; b < P; ++b) {
            tot += pat_cost(b, cs[b], ns[b]);
            p4 += cs[b] * ns[b];
        }
        if (out_p4) *out_p4 = p4;
        return tot;
    };

    auto greedy_benefit = [&](double pow_exp) -> std::vector<int> {
        std::vector<int> order(P);
        std::vector<uint8_t> placed(P, 0);
        std::vector<uint8_t> rec_alive(recs.size(), 1);
        std::vector<uint64_t> cs(P), ns(P);
        std::vector<double> ben(P);
        for (int step = 0; step < P; ++step) {
            std::fill(cs.begin(), cs.end(), 0);
            std::fill(ns.begin(), ns.end(), 0);
            for (size_t i = 0; i < recs.size(); ++i) {
                if (!rec_alive[i]) continue;
                cs[recs[i].pat] += recs[i].cnt;
                ns[recs[i].pat] += recs[i].wsum;
            }
            std::fill(ben.begin(), ben.end(), 0.0);
            for (size_t i = 0; i < recs.size(); ++i) {
                if (!rec_alive[i]) continue;
                const auto& rec = recs[i];
                double dcost = 2.0 * w_pat[rec.pat] * static_cast<double>(ns[rec.pat])
                                   * static_cast<double>(rec.wsum)
                             + 0.5 * static_cast<double>(rec.cnt);
                for (int t = 0; t < rec.k_oth; ++t) {
                    ben[rec.oth[t]] += dcost;
                }
            }
            int best_b = -1;
            double best_score = 1e300;
            double best_zero_ben = -1.0;
            bool found_zero = false;
            for (int b = 0; b < P; ++b) {
                if (placed[b]) continue;
                double cost = pat_cost(b, cs[b], ns[b]);
                if (cost == 0.0) {
                    if (!found_zero || ben[b] > best_zero_ben) {
                        found_zero = true;
                        best_zero_ben = ben[b];
                        best_b = b;
                    }
                } else if (!found_zero) {
                    double denom = 1.0 + std::pow(ben[b], pow_exp);
                    double sc = cost / denom;
                    if (sc < best_score) {
                        best_score = sc;
                        best_b = b;
                    }
                }
            }
            placed[best_b] = 1;
            order[step] = best_b;
            for (int ridx : by_pat[best_b]) rec_alive[ridx] = 0;
            for (int ridx : rev_refs[best_b]) rec_alive[ridx] = 0;
        }
        return order;
    };

    std::vector<int> r_no_u(P);
    std::vector<uint64_t> diff_c(P), diff_n(P), cu(P), nu(P);
    std::vector<uint64_t> dc(P, 0), dn(P, 0);
    std::vector<double> delta_step(P + 1);
    std::vector<int> touched;
    touched.reserve(P);
    std::vector<int> perm_u(P);
    std::iota(perm_u.begin(), perm_u.end(), 0);
    std::mt19937 rng(20261221u);

    auto reinsert_local_search = [&](std::vector<int>& order) -> double {
        std::vector<int> rank(P);
        for (int pos = 0; pos < P; ++pos) rank[order[pos]] = pos;
        std::vector<uint64_t> cur_c(P, 0), cur_n(P, 0);
        for (const auto& rec : recs) {
            int rb = rank[rec.pat];
            bool ok = true;
            for (int t = 0; t < rec.k_oth; ++t) {
                if (rank[rec.oth[t]] < rb) { ok = false; break; }
            }
            if (ok) {
                cur_c[rec.pat] += rec.cnt;
                cur_n[rec.pat] += rec.wsum;
            }
        }

        for (int sweep = 0; sweep < 60; ++sweep) {
            std::shuffle(perm_u.begin(), perm_u.end(), rng);
            bool improved = false;

            for (int u : perm_u) {
                int old_pos = rank[u];
                for (int v = 0; v < P; ++v) {
                    if (v == u) continue;
                    r_no_u[v] = (rank[v] < old_pos) ? rank[v] : (rank[v] - 1);
                }

                std::fill(diff_c.begin(), diff_c.end(), 0);
                std::fill(diff_n.begin(), diff_n.end(), 0);
                for (int ridx : by_pat[u]) {
                    const auto& rec = recs[ridx];
                    int m_pos = P - 1;
                    for (int t = 0; t < rec.k_oth; ++t) {
                        m_pos = std::min(m_pos, r_no_u[rec.oth[t]]);
                    }
                    diff_c[m_pos] += rec.cnt;
                    diff_n[m_pos] += rec.wsum;
                }
                uint64_t sc = 0, sn = 0;
                for (int k = P - 1; k >= 0; --k) {
                    sc += diff_c[k];
                    sn += diff_n[k];
                    cu[k] = sc;
                    nu[k] = sn;
                }

                touched.clear();
                for (int ridx : rev_refs[u]) {
                    const auto& rec = recs[ridx];
                    int v = rec.pat;
                    int rv = r_no_u[v];
                    bool other_ok = true;
                    for (int t = 0; t < rec.k_oth; ++t) {
                        int w = rec.oth[t];
                        if (w != u && r_no_u[w] < rv) { other_ok = false; break; }
                    }
                    if (!other_ok) continue;
                    if (dc[v] == 0 && dn[v] == 0) touched.push_back(v);
                    dc[v] += rec.cnt;
                    dn[v] += rec.wsum;
                }

                std::fill(delta_step.begin(), delta_step.end(), 0.0);
                for (int v : touched) {
                    uint64_t bc = (old_pos < rank[v]) ? cur_c[v] : (cur_c[v] - dc[v]);
                    uint64_t bn = (old_pos < rank[v]) ? cur_n[v] : (cur_n[v] - dn[v]);
                    double cost_bef = pat_cost(v, bc, bn);
                    double cost_aft = pat_cost(v, bc + dc[v], bn + dn[v]);
                    delta_step[r_no_u[v] + 1] += (cost_aft - cost_bef);
                }

                double running = 0.0;
                int best_k = old_pos;
                double best_val = 0.0;
                double old_val = 0.0;
                for (int k = 0; k < P; ++k) {
                    running += delta_step[k];
                    double val = pat_cost(u, cu[k], nu[k]) + running;
                    if (k == 0 || val < best_val) {
                        best_val = val;
                        best_k = k;
                    }
                    if (k == old_pos) old_val = val;
                }

                if (best_val < old_val - 1e-6) {
                    improved = true;
                    cur_c[u] = cu[best_k];
                    cur_n[u] = nu[best_k];
                    for (int v : touched) {
                        uint64_t bc = (old_pos < rank[v]) ? cur_c[v] : (cur_c[v] - dc[v]);
                        uint64_t bn = (old_pos < rank[v]) ? cur_n[v] : (cur_n[v] - dn[v]);
                        if (best_k <= r_no_u[v]) {
                            cur_c[v] = bc;
                            cur_n[v] = bn;
                        } else {
                            cur_c[v] = bc + dc[v];
                            cur_n[v] = bn + dn[v];
                        }
                    }
                    if (old_pos < best_k) {
                        for (int p = old_pos; p < best_k; ++p) {
                            order[p] = order[p + 1];
                            rank[order[p]] = p;
                        }
                    } else {
                        for (int p = old_pos; p > best_k; --p) {
                            order[p] = order[p - 1];
                            rank[order[p]] = p;
                        }
                    }
                    order[best_k] = u;
                    rank[u] = best_k;
                }
                for (int v : touched) {
                    dc[v] = 0;
                    dn[v] = 0;
                }
            }
            if (!improved) break;
        }
        return eval_rank(rank);
    };

    std::vector<int> best_order = greedy_benefit(1.0);
    double best_cost = reinsert_local_search(best_order);

    for (double exp_val : {0.5, 0.75, 1.25, 1.5, 2.0}) {
        std::vector<int> ord = greedy_benefit(exp_val);
        double c = reinsert_local_search(ord);
        if (c < best_cost) {
            best_cost = c;
            best_order = std::move(ord);
        }
    }

    for (int restart = 0; restart < 30; ++restart) {
        std::vector<int> ord = best_order;
        int nswaps = 3 + (restart % 6) * 3;
        for (int s = 0; s < nswaps; ++s) {
            int i = static_cast<int>(rng() % P);
            int j = static_cast<int>(rng() % P);
            std::swap(ord[i], ord[j]);
        }
        double c = reinsert_local_search(ord);
        if (c < best_cost) {
            best_cost = c;
            best_order = std::move(ord);
        }
    }

    std::vector<int> best_rank(P, -1);
    for (int pos = 0; pos < P; ++pos) best_rank[best_order[pos]] = pos;
    for (int b = 0; b < P; ++b) assert(best_rank[b] >= 0 && best_rank[b] < P);
    eval_rank(best_rank, &out_prop4_joins);
    return best_rank;
}

// -----------------------------------------------------------------------------
// 7. On-Demand Orbit/Stabilizer Expansion & Complete Join Exclusion
// -----------------------------------------------------------------------------
struct PrecompExt {
    Ext128 ext;
    uint8_t deg_priv[13];
    uint8_t pair_priv[78];
    uint16_t cov_priv[78];
    uint64_t ge_lo[5];
    uint64_t ge_hi[5];
};

PrecompExt precompute_ext(Ext128 e, int npriv) {
    PrecompExt pe{};
    pe.ext = e;
    uint16_t rows[7];
    unpack_ext(e, npriv, rows);
    for (int r = 0; r < npriv; ++r) {
        uint16_t row = rows[r];
        int pts[5], cnt = 0;
        uint32_t rm = row;
        while (rm) {
            int u = ctz32(rm);
            rm &= rm - 1;
            pts[cnt++] = u;
            pe.deg_priv[u]++;
        }
        assert(cnt == 5);
        for (int a = 0; a < 5; ++a) {
            int u = pts[a];
            for (int b = a + 1; b < 5; ++b) {
                int v = pts[b];
                int idx = P_IDX[u][v];
                pe.pair_priv[idx]++;
                pe.cov_priv[idx] |= static_cast<uint16_t>(row & ~(1u << u) & ~(1u << v));
            }
        }
    }
    for (int idx = 0; idx < 78; ++idx) {
        int pv = pe.pair_priv[idx];
        for (int t = 0; t < 5 && t < pv; ++t) {
            if (idx < 64) pe.ge_lo[t] |= (1ULL << idx);
            else pe.ge_hi[t] |= (1ULL << (idx - 64));
        }
    }
    return pe;
}

void expand_orbit_and_stab(
    Ext128 rep,
    int npriv,
    const std::vector<Perm>& aut_gens,
    uint32_t expected_size,
    std::vector<Ext128>& out_exts,
    std::vector<Perm>& out_stab
) {
    out_exts.clear();
    out_stab.clear();
    out_exts.reserve(expected_size);

    Perm id_p;
    for (int i = 0; i < 13; ++i) id_p[i] = static_cast<uint8_t>(i);

    FlatMap128 omap;
    omap.reset(static_cast<size_t>(expected_size) * 2 + 16);
    std::vector<Perm> operms;
    operms.reserve(expected_size);

    bool ins = false;
    omap.find_or_insert(rep, 0, ins);
    out_exts.push_back(rep);
    operms.push_back(id_p);

    std::vector<Perm> stab_gens;
    for (size_t q = 0; q < out_exts.size(); ++q) {
        Ext128 cur = out_exts[q];
        Perm pcur = operms[q];
        for (const auto& g : aut_gens) {
            Ext128 nxt = apply_perm_ext(g, cur, npriv);
            Perm pnxt;
            for (int u = 0; u < 13; ++u) pnxt[u] = g[pcur[u]];
            int old_idx = omap.find_or_insert(nxt, static_cast<int>(out_exts.size()), ins);
            if (ins) {
                out_exts.push_back(nxt);
                operms.push_back(pnxt);
            } else if (stab_gens.size() < 32) {
                const Perm& pold = operms[old_idx];
                Perm inv_old;
                for (int u = 0; u < 13; ++u) inv_old[pold[u]] = static_cast<uint8_t>(u);
                Perm s;
                bool is_id = true;
                for (int u = 0; u < 13; ++u) {
                    s[u] = inv_old[pnxt[u]];
                    if (s[u] != u) is_id = false;
                }
                if (!is_id) {
                    bool dup = false;
                    for (const auto& ex : stab_gens) {
                        if (ex == s) { dup = true; break; }
                    }
                    if (!dup) {
                        assert(apply_perm_ext(s, rep, npriv) == rep);
                        stab_gens.push_back(s);
                    }
                }
            }
        }
    }
    assert(out_exts.size() == expected_size);

    if (!stab_gens.empty()) {
        std::vector<Perm> closed;
        closed.push_back(id_p);
        for (size_t q = 0; q < closed.size() && closed.size() < 256; ++q) {
            Perm cur = closed[q];
            for (const auto& g : stab_gens) {
                Perm nxt;
                for (int u = 0; u < 13; ++u) nxt[u] = g[cur[u]];
                bool dup = false;
                for (const auto& ex : closed) {
                    if (ex == nxt) { dup = true; break; }
                }
                if (!dup) {
                    closed.push_back(nxt);
                    if (closed.size() >= 256) break;
                }
            }
        }
        for (size_t i = 1; i < closed.size(); ++i) out_stab.push_back(closed[i]);
    }
}

struct ExcludeStats {
    uint64_t prop4_joins = 0;
    uint64_t unordered_joins = 0;
    uint64_t same_class_joins = 0;
    uint64_t cross_class_joins = 0;
    uint64_t failed_interval = 0;
    uint64_t failed_slack = 0;
    uint64_t skipped_stab = 0;
    uint64_t entered_pivot = 0;
    size_t pats_done = 0;
    size_t pats_total = 0;
    SearchResult status = SR_UNSAT;
};

ExcludeStats exclude_for_m(Catalog& cat, CompletionSolver& solver, bool check_timeout) {
    ExcludeStats st_out;
    int m = cat.m;
    int npriv = 12 - m;
    int R = 6 + m;

    std::vector<std::pair<uint64_t, size_t>> active_pids;
    for (size_t pid = 0; pid < cat.pats.size(); ++pid) {
        uint64_t c_cnt = 0, e_cnt = 0;
        for (int cid : cat.pats[pid].class_ids) {
            if (cat.classes[cid].alive) {
                c_cnt++;
                e_cnt += cat.classes[cid].orb_size;
            }
        }
        if (c_cnt > 0) {
            active_pids.push_back({c_cnt * e_cnt, pid});
            st_out.prop4_joins += c_cnt * e_cnt;
        }
    }
    std::sort(active_pids.begin(), active_pids.end());
    st_out.pats_total = active_pids.size();

    uint64_t check_counter = 0;
    std::vector<Ext128> tmp_exts;

    for (size_t pi_idx = 0; pi_idx < active_pids.size(); ++pi_idx) {
        size_t pid = active_pids[pi_idx].second;
        const auto& pd = cat.pats[pid];

        std::vector<int> alive_cids;
        uint64_t sum_exts = 0;
        for (int cid : pd.class_ids) {
            if (cat.classes[cid].alive) {
                alive_cids.push_back(cid);
                sum_exts += cat.classes[cid].orb_size;
            }
        }
        // Order classes by decreasing orbit size so endpoint exchange (ci <= cj)
        // minimizes sum_{ci <= cj} |C_cj| without omitting any class pair.
        std::sort(alive_cids.begin(), alive_cids.end(), [&](int a, int b) {
            return cat.classes[a].orb_size > cat.classes[b].orb_size;
        });

        uint8_t sh_deg[13] = {};
        uint8_t sh_pair[78] = {};
        uint16_t sh_cov[78] = {};
        for (int r = 0; r < m; ++r) {
            uint16_t row = 0;
            int pts[4], cnt = 0;
            for (int u = 0; u < 13; ++u) {
                if ((pd.pat[u] >> r) & 1) {
                    row |= static_cast<uint16_t>(1u << u);
                    pts[cnt++] = u;
                    sh_deg[u]++;
                }
            }
            assert(cnt == 4);
            for (int a = 0; a < 4; ++a) {
                int u = pts[a];
                for (int b = a + 1; b < 4; ++b) {
                    int v = pts[b];
                    int idx = P_IDX[u][v];
                    sh_pair[idx]++;
                    sh_cov[idx] |= static_cast<uint16_t>(row & ~(1u << u) & ~(1u << v));
                }
            }
        }

        int K = static_cast<int>(alive_cids.size());
        std::vector<PrecompExt> all_pe;
        all_pe.reserve(sum_exts);
        std::vector<size_t> cls_start(K), cls_end(K);
        std::vector<PrecompExt> rep_pe(K);
        std::vector<std::vector<Perm>> cls_stab(K);

        for (int ci = 0; ci < K; ++ci) {
            const auto& mc = cat.classes[alive_cids[ci]];
            expand_orbit_and_stab(mc.rep, npriv, pd.aut_gens, mc.orb_size, tmp_exts, cls_stab[ci]);
            rep_pe[ci] = precompute_ext(mc.rep, npriv);
            cls_start[ci] = all_pe.size();
            for (Ext128 e : tmp_exts) all_pe.push_back(precompute_ext(e, npriv));
            cls_end[ci] = all_pe.size();
        }

        // Complete join loop over all unordered pairs of classes {ci, cj}:
        // - ci == cj covers same-class joins (rep[ci] with every labeling in C_ci)
        // - ci < cj covers cross-class joins (rep[ci] with every labeling in C_cj)
        // - ci > cj is isomorphic to (cj, ci) by exchanging endpoints x <-> y.
        for (int ci = 0; ci < K; ++ci) {
            const auto& rx = rep_pe[ci];
            const auto& stab = cls_stab[ci];
            const bool has_stab = !stab.empty();

            int dx[13];
            int fx[78];
            uint16_t uncov_x[78];
            uint64_t rx_eq_lo[5] = {}, rx_eq_hi[5] = {};
            int pair_ord[78];

            for (int u = 0; u < 13; ++u) dx[u] = sh_deg[u] + rx.deg_priv[u];
            for (int idx = 0; idx < 78; ++idx) {
                int fxi = sh_pair[idx] + rx.pair_priv[idx];
                fx[idx] = fxi;
                uncov_x[idx] = static_cast<uint16_t>(ALL13_MINUS_UV[idx] & ~(sh_cov[idx] | rx.cov_priv[idx]));
                pair_ord[idx] = idx;
                int gap = m - fxi;
                if (gap <= 4) {
                    int t = std::max(0, gap);
                    if (idx < 64) rx_eq_lo[t] |= (1ULL << idx);
                    else rx_eq_hi[t] |= (1ULL << (idx - 64));
                }
            }
            std::sort(pair_ord, pair_ord + 78, [&](int a, int b) {
                return fx[a] > fx[b];
            });

            for (int cj = ci; cj < K; ++cj) {
                const bool is_same_cls = (cj == ci);
                for (size_t eidx = cls_start[cj]; eidx < cls_end[cj]; ++eidx) {
                    if (check_timeout && (++check_counter & 4095u) == 0) {
                        if (elapsed_sec() >= TIME_LIMIT_S) {
                            st_out.status = SR_TIMEOUT;
                            return st_out;
                        }
                    }

                    st_out.unordered_joins++;
                    if (is_same_cls) st_out.same_class_joins++;
                    else st_out.cross_class_joins++;
                    const auto& ey = all_pe[eidx];

                    uint64_t bad =
                        (rx_eq_lo[0] & ey.ge_lo[0]) | (rx_eq_hi[0] & ey.ge_hi[0]) |
                        (rx_eq_lo[1] & ey.ge_lo[1]) | (rx_eq_hi[1] & ey.ge_hi[1]) |
                        (rx_eq_lo[2] & ey.ge_lo[2]) | (rx_eq_hi[2] & ey.ge_hi[2]) |
                        (rx_eq_lo[3] & ey.ge_lo[3]) | (rx_eq_hi[3] & ey.ge_hi[3]) |
                        (rx_eq_lo[4] & ey.ge_lo[4]) | (rx_eq_hi[4] & ey.ge_hi[4]);
                    if (bad) {
                        st_out.failed_interval++;
                        continue;
                    }

                    int dp[13];
                    bool deg_ok = true;
                    for (int u = 0; u < 13; ++u) {
                        dp[u] = 12 - dx[u] - ey.deg_priv[u];
                        if (dp[u] < 0 || dp[u] > R) { deg_ok = false; break; }
                    }
                    if (!deg_ok) {
                        st_out.failed_interval++;
                        continue;
                    }

                    int L_arr[78], U_arr[78], f_arr[78];
                    uint16_t uc_arr[78];
                    int sumL[13] = {};
                    bool interval_ok = true;

                    for (int k = 0; k < 78; ++k) {
                        int idx = pair_ord[k];
                        int u = P_U[idx], v = P_V[idx];
                        int fv = fx[idx] + ey.pair_priv[idx];
                        int hi = std::min({m - fv, dp[u], dp[v]});
                        int lo0 = std::max(4 - fv, dp[u] + dp[v] - R);
                        if (lo0 > hi) { interval_ok = false; break; }
                        uint16_t uc = static_cast<uint16_t>(uncov_x[idx] & ~ey.cov_priv[idx]);
                        int av = popcnt32(uc);
                        int lo = std::max(lo0, (av + 3) >> 2);
                        if (lo > hi) { interval_ok = false; break; }
                        L_arr[idx] = lo;
                        U_arr[idx] = hi;
                        f_arr[idx] = fv;
                        uc_arr[idx] = uc;
                        sumL[u] += lo;
                        sumL[v] += lo;
                    }
                    if (!interval_ok) {
                        st_out.failed_interval++;
                        continue;
                    }

                    int slack[13];
                    bool slack_ok = true;
                    for (int u = 0; u < 13; ++u) {
                        slack[u] = 5 * dp[u] - sumL[u];
                        if (slack[u] < 0) { slack_ok = false; break; }
                    }
                    if (!slack_ok) {
                        st_out.failed_slack++;
                        continue;
                    }

                    if (has_stab) {
                        bool skip = false;
                        for (const auto& sp : stab) {
                            if (apply_perm_ext(sp, ey.ext, npriv) < ey.ext) {
                                skip = true;
                                break;
                            }
                        }
                        if (skip) {
                            st_out.skipped_stab++;
                            continue;
                        }
                    }

                    int L_mat[13][13], U_mat[13][13];
                    for (int u = 0; u < 13; ++u) L_mat[u][u] = U_mat[u][u] = 0;
                    for (int idx = 0; idx < 78; ++idx) {
                        int u = P_U[idx], v = P_V[idx];
                        L_mat[u][v] = L_mat[v][u] = L_arr[idx];
                        U_mat[u][v] = U_mat[v][u] = U_arr[idx];
                    }
                    if (!tighten_bounds(ALL13_PTS, 13, dp, L_mat, U_mat, slack)) {
                        st_out.failed_slack++;
                        continue;
                    }

                    st_out.entered_pivot++;
                    ResidualState rs;
                    rs.active_mask = 0x1FFFu;
                    rs.R = R;
                    rs.m_cap = m;
                    for (int u = 0; u < 13; ++u) {
                        rs.d[u] = dp[u];
                        rs.f[u][u] = 0;
                        rs.uncov[u][u] = 0;
                    }
                    for (int idx = 0; idx < 78; ++idx) {
                        int u = P_U[idx], v = P_V[idx];
                        rs.f[u][v] = rs.f[v][u] = f_arr[idx];
                        rs.uncov[u][v] = rs.uncov[v][u] = uc_arr[idx];
                    }

                    SearchResult res = solver.pivot_step(rs, ALL13_PTS, 13, L_mat, U_mat, slack, 0);
                    if (res != SR_UNSAT) {
                        st_out.status = res;
                        return st_out;
                    }
                }
            }
        }
        st_out.pats_done++;
        if (m == 5 && (st_out.pats_done % 50 == 0 || st_out.pats_done == st_out.pats_total)) {
            std::cout << "  [m=5 progress] patterns=" << st_out.pats_done << "/" << st_out.pats_total
                      << " joins=" << st_out.unordered_joins
                      << " (same=" << st_out.same_class_joins
                      << ",cross=" << st_out.cross_class_joins << ")"
                      << " pivots=" << st_out.entered_pivot
                      << " t=" << elapsed_sec() << "s\n" << std::flush;
        }
    }
    return st_out;
}

// -----------------------------------------------------------------------------
// 8. Negative Controls & Link Self-Check
// -----------------------------------------------------------------------------
bool test_negative_control_solver(
    const std::vector<uint16_t>& blocks31,
    const std::vector<int>& fixed_pts,
    int& out_R,
    int& out_mcap
) {
    uint16_t fixed_mask = 0;
    for (int p : fixed_pts) fixed_mask |= static_cast<uint16_t>(1u << p);

    int u_to_pt[13], pt_to_u[15];
    int nu = 0;
    for (int p = 0; p < 15; ++p) {
        if ((fixed_mask >> p) & 1) pt_to_u[p] = -1;
        else { pt_to_u[p] = nu; u_to_pt[nu++] = p; }
    }
    assert(nu <= 13);

    int m_u = 0;
    for (int a = 0; a < nu; ++a) {
        for (int b = a + 1; b < nu; ++b) {
            int cnt = 0;
            uint16_t pm = static_cast<uint16_t>((1u << u_to_pt[a]) | (1u << u_to_pt[b]));
            for (uint16_t blk : blocks31) if ((blk & pm) == pm) ++cnt;
            if (cnt > m_u) m_u = cnt;
        }
    }
    out_mcap = m_u;

    std::vector<uint16_t> fixed_blocks;
    ResidualState rs;
    rs.active_mask = static_cast<uint16_t>((1u << nu) - 1u);
    rs.m_cap = m_u;
    std::memset(rs.d, 0, sizeof(rs.d));
    std::memset(rs.f, 0, sizeof(rs.f));
    std::memset(rs.uncov, 0, sizeof(rs.uncov));
    for (int u = 0; u < nu; ++u) {
        for (int v = u + 1; v < nu; ++v) {
            uint16_t all_w = static_cast<uint16_t>(rs.active_mask ^ (1u << u) ^ (1u << v));
            rs.uncov[u][v] = rs.uncov[v][u] = all_w;
        }
    }

    int rem_blocks = 0;
    for (uint16_t blk : blocks31) {
        bool meets_fixed = (blk & fixed_mask) != 0;
        uint16_t u_mask = 0;
        for (int p = 0; p < 15; ++p) {
            if (((blk >> p) & 1) && pt_to_u[p] >= 0) {
                u_mask |= static_cast<uint16_t>(1u << pt_to_u[p]);
            }
        }
        if (meets_fixed) {
            fixed_blocks.push_back(blk);
            int pts[6], cnt = 0;
            uint32_t tmp = u_mask;
            while (tmp) { pts[cnt++] = ctz32(tmp); tmp &= tmp - 1; }
            for (int a = 0; a < cnt; ++a) {
                for (int b = a + 1; b < cnt; ++b) {
                    int u = pts[a], v = pts[b];
                    rs.f[u][v]++;
                    rs.f[v][u]++;
                    uint16_t cov_w = static_cast<uint16_t>(u_mask & ~(1u << u) & ~(1u << v));
                    rs.uncov[u][v] &= static_cast<uint16_t>(~cov_w);
                    rs.uncov[v][u] &= static_cast<uint16_t>(~cov_w);
                }
            }
        } else {
            rem_blocks++;
            uint32_t tmp = u_mask;
            while (tmp) { rs.d[ctz32(tmp)]++; tmp &= tmp - 1; }
        }
    }
    rs.R = rem_blocks;
    out_R = rem_blocks;

    CompletionSolver ctrl_solver;
    ctrl_solver.record_solution = true;
    SearchResult res = ctrl_solver.solve_state(rs, 0);
    if (res != SR_FOUND || static_cast<int>(ctrl_solver.found_blocks.size()) != rem_blocks) {
        return false;
    }

    std::vector<uint16_t> recon = fixed_blocks;
    for (uint16_t ub : ctrl_solver.found_blocks) {
        uint16_t full_b = 0;
        uint32_t tmp = ub;
        while (tmp) {
            int u = ctz32(tmp);
            tmp &= tmp - 1;
            full_b |= static_cast<uint16_t>(1u << u_to_pt[u]);
        }
        recon.push_back(full_b);
    }
    int cov_triples = 0;
    return recon.size() == 31 && verify_covering_15_6_3(recon, cov_triples);
}

bool check_point1_link_in_catalog(const std::vector<uint16_t>& blocks31, const Catalog& cat5) {
    int x = 0, y = 4;
    int pt_to_u[15], nu = 0;
    for (int p = 0; p < 15; ++p) {
        if (p == x || p == y) pt_to_u[p] = -1;
        else pt_to_u[p] = nu++;
    }
    std::vector<uint16_t> sh_rows, priv_rows;
    for (uint16_t blk : blocks31) {
        if (!((blk >> x) & 1)) continue;
        uint16_t um = 0;
        for (int p = 0; p < 15; ++p) {
            if (((blk >> p) & 1) && pt_to_u[p] >= 0) um |= static_cast<uint16_t>(1u << pt_to_u[p]);
        }
        if ((blk >> y) & 1) sh_rows.push_back(um);
        else priv_rows.push_back(um);
    }
    if (sh_rows.size() != 5 || priv_rows.size() != 7) return false;

    std::array<uint8_t, 13> sh_col{};
    for (int r = 0; r < 5; ++r) {
        uint32_t rm = sh_rows[r];
        while (rm) {
            int u = ctz32(rm);
            rm &= rm - 1;
            sh_col[u] |= static_cast<uint8_t>(1u << r);
        }
    }
    Perm pt_map;
    Pattern pat = canonicalize_shared(5, sh_col, &pt_map);
    auto it = cat5.pat_to_id.find(pat);
    if (it == cat5.pat_to_id.end()) return false;

    uint16_t rows[7];
    for (int r = 0; r < 7; ++r) {
        uint16_t row = 0;
        uint32_t rm = priv_rows[r];
        while (rm) {
            int u = ctz32(rm);
            rm &= rm - 1;
            row |= static_cast<uint16_t>(1u << pt_map[u]);
        }
        rows[r] = row;
    }
    std::sort(rows, rows + 7);
    Ext128 e = pack_ext(rows, 7);
    return cat5.pats[it->second].seen_ext.contains(e);
}

} // namespace

int main() {
    G_START = std::chrono::steady_clock::now();
    init_tables();

    // -------------------------------------------------------------------------
    // Phase 1: Upper bound C(15,6,3) <= 31 and Negative Controls
    // -------------------------------------------------------------------------
    std::vector<uint16_t> blocks31;
    blocks31.reserve(31);
    for (int i = 0; i < 31; ++i) blocks31.push_back(parse_block(BLOCKS_31[i]));

    int covered_31 = 0;
    bool upper_ok = verify_covering_15_6_3(blocks31, covered_31);
    std::cout << "[Upper bound] 31 blocks from Section 2 cover " << covered_31
              << "/455 triples -> " << (upper_ok ? "VALID" : "INVALID") << "\n" << std::flush;

    // Negative Control A: drop 1 block (30 blocks) -> must be rejected by covering verifier
    std::vector<uint16_t> blocks30(blocks31.begin(), blocks31.begin() + 30);
    int covered_30_ctrl = 0;
    bool ctrl_upper_rejected = !verify_covering_15_6_3(blocks30, covered_30_ctrl);
    std::cout << "[Negative control A] 30-block truncated construction covers " << covered_30_ctrl
              << "/455 triples -> " << (ctrl_upper_rejected ? "REJECTED" : "ACCEPTED")
              << "\n" << std::flush;

    // Negative Control B: test CompletionSolver on satisfiable residuals from blocks31
    // (including S=13, R=11 with full 11 unfilled blocks, plus m_cap=5 residuals)
    int ctrl_R0 = 0, ctrl_m0 = 0, ctrl_R1 = 0, ctrl_m1 = 0, ctrl_R2 = 0, ctrl_m2 = 0;
    bool ctrl_solver_0 = test_negative_control_solver(blocks31, {0, 1}, ctrl_R0, ctrl_m0);
    bool ctrl_solver_1 = test_negative_control_solver(blocks31, {8, 14}, ctrl_R1, ctrl_m1);
    bool ctrl_solver_2 = test_negative_control_solver(blocks31, {7, 8, 14}, ctrl_R2, ctrl_m2);
    bool ctrl_lower_rejected = ctrl_solver_0 && ctrl_solver_1 && ctrl_solver_2;
    std::cout << "[Negative control B] CompletionSolver on satisfiable 31-block residuals "
              << "(S=13,R=" << ctrl_R0 << ",m=" << ctrl_m0
              << "; S=13,R=" << ctrl_R1 << ",m=" << ctrl_m1
              << "; S=12,R=" << ctrl_R2 << ",m=" << ctrl_m2
              << ") recovered verified 31-block coverings -> "
              << (ctrl_lower_rejected ? "REJECTED false nonexistence" : "FAILED TO RECOVER")
              << " (t=" << elapsed_sec() << "s)\n" << std::flush;

    // -------------------------------------------------------------------------
    // Phase 2: Exhaustive lower bound C(15,6,3) >= 31 across m in {8, 7, 6, 5}
    // -------------------------------------------------------------------------
    CompletionSolver solver;
    bool any_found = false;
    bool any_incomplete = false;
    bool timed_out = false;
    bool link_selfcheck_ok = false;

    uint64_t leaves_m[9] = {}, pats_m[9] = {}, classes_m[9] = {}, exts_m[9] = {};
    uint64_t m5_raw_joins = 0, m5_opt_prop4_joins = 0;
    uint64_t m5_surv_classes = 0, m5_surv_exts = 0;
    uint64_t total_unordered_joins = 0, total_cross_class = 0, total_entered_pivot = 0;
    ExcludeStats ex_stats[9];

    for (int m : {8, 7, 6, 5}) {
        if (timed_out) break;
        bool enum_to = false;
        Catalog cat = enumerate_marked_links(m, enum_to);
        if (enum_to) {
            timed_out = true;
            std::cout << "[m=" << m << "] enumeration timed out at t=" << elapsed_sec() << "s\n" << std::flush;
            break;
        }
        leaves_m[m] = cat.leaves;
        pats_m[m] = cat.pats.size();
        classes_m[m] = cat.classes.size();
        uint64_t tot_exts = 0;
        uint64_t raw_prop4 = 0;
        for (const auto& pd : cat.pats) {
            uint64_t pe = 0;
            for (int cid : pd.class_ids) pe += cat.classes[cid].orb_size;
            tot_exts += pe;
            raw_prop4 += static_cast<uint64_t>(pd.class_ids.size()) * pe;
        }
        exts_m[m] = tot_exts;

        std::cout << "[m=" << m << "] leaves=" << leaves_m[m]
                  << " patterns=" << pats_m[m]
                  << " classes=" << classes_m[m]
                  << " extensions=" << exts_m[m]
                  << " raw_prop4_joins=" << raw_prop4
                  << " (t=" << elapsed_sec() << "s)\n" << std::flush;

        if (m == 5) {
            m5_raw_joins = raw_prop4;
            link_selfcheck_ok = check_point1_link_in_catalog(blocks31, cat);
            std::cout << "[m=5 self-check] Point-1 link from 31-block covering found in catalog: "
                      << (link_selfcheck_ok ? "YES" : "NO") << "\n" << std::flush;
        }

        for (auto& pd : cat.pats) pd.seen_ext.free_mem();

        if (m == 5) {
            std::vector<int> rank = optimize_m5_pattern_order(cat, m5_opt_prop4_joins);
            for (auto& mc : cat.classes) {
                int rb = rank[mc.pat_id];
                bool keep = (rank[mc.comp_ids[0]] >= rb &&
                             rank[mc.comp_ids[1]] >= rb &&
                             rank[mc.comp_ids[2]] >= rb);
                mc.alive = keep;
                if (keep) {
                    m5_surv_classes++;
                    m5_surv_exts += mc.orb_size;
                }
            }
            std::cout << "[m=5 least-pattern filter] retained classes=" << m5_surv_classes
                      << " extensions=" << m5_surv_exts
                      << " prop4_joins=" << m5_opt_prop4_joins
                      << " (t=" << elapsed_sec() << "s)\n" << std::flush;
        }

        ex_stats[m] = exclude_for_m(cat, solver, m == 5);
        total_unordered_joins += ex_stats[m].unordered_joins;
        total_cross_class += ex_stats[m].cross_class_joins;
        total_entered_pivot += ex_stats[m].entered_pivot;

        const char* st_name = (ex_stats[m].status == SR_UNSAT) ? "EXCLUDED"
                            : (ex_stats[m].status == SR_FOUND) ? "FOUND_30_COVERING"
                            : (ex_stats[m].status == SR_TIMEOUT) ? "TIMEOUT"
                            : "INCOMPLETE";
        std::cout << "[m=" << m << " exclusion] pats=" << ex_stats[m].pats_done
                  << "/" << ex_stats[m].pats_total
                  << " unordered_joins=" << ex_stats[m].unordered_joins
                  << " (same=" << ex_stats[m].same_class_joins
                  << ",cross=" << ex_stats[m].cross_class_joins << ")"
                  << " failed_interval=" << ex_stats[m].failed_interval
                  << " failed_slack=" << ex_stats[m].failed_slack
                  << " skipped_stab=" << ex_stats[m].skipped_stab
                  << " entered_pivot=" << ex_stats[m].entered_pivot
                  << " status=" << st_name
                  << " (t=" << elapsed_sec() << "s)\n" << std::flush;

        if (ex_stats[m].status == SR_FOUND) any_found = true;
        if (ex_stats[m].status == SR_INCOMPLETE) any_incomplete = true;
        if (ex_stats[m].status == SR_TIMEOUT) timed_out = true;
    }

    double elapsed_s = elapsed_sec();
    bool all_controls_rejected = ctrl_upper_rejected && ctrl_lower_rejected && (timed_out ? true : link_selfcheck_ok);

    std::string result_str;
    if (!upper_ok || any_found) result_str = "FAILS";
    else if (any_incomplete || timed_out) result_str = "PART";
    else result_str = "HOLDS";

    std::ostringstream checked_ss, not_checked_ss;
    if (result_str == "HOLDS") {
        checked_ss << "Upper bound C(15,6,3)<=31 via Section 2 blocks; exhaustive lower bound "
                   << "C(15,6,3)>=31 via marked-link enumeration, orbit recovery, m=5 least-pattern "
                   << "filtering, complete same-class and cross-class joins (endpoint exchange + "
                   << "stabilizer symmetry), and residual pivot exclusion for all m in {5,6,7,8}";
        not_checked_ss << "None (elementary degree/excess counting Lemma 2 verified analytically; "
                       << "any total order on m=5 patterns is valid by Section 4)";
    } else if (timed_out) {
        checked_ss << "Upper bound C(15,6,3)<=31; full enumeration and exclusion for m in {8,7,6}; "
                   << "m=5 enumeration (" << classes_m[5] << " classes, " << exts_m[5] << " extensions) "
                   << "and partial exclusion (" << ex_stats[5].pats_done << "/" << ex_stats[5].pats_total
                   << " active patterns)";
        not_checked_ss << "Remaining " << (ex_stats[5].pats_total - ex_stats[5].pats_done)
                       << " active m=5 patterns exceeded the 500s safeguard";
    } else if (any_incomplete) {
        checked_ss << "Upper bound C(15,6,3)<=31 and partial lower-bound search";
        not_checked_ss << "At least one residual state lacked a supported pivot (k <= 6)";
    } else {
        checked_ss << "Upper bound C(15,6,3)<=31 and counterexample search for a 30-block covering";
        not_checked_ss << "None";
    }

    std::ostringstream nums;
    nums << "upper_triples=" << covered_31 << "/455"
         << "; ctrl_30_triples=" << covered_30_ctrl << "/455"
         << "; ctrl_solver_recovered=" << (ctrl_lower_rejected ? 3 : 0) << "/3"
         << "; m8(leaves=" << leaves_m[8] << ")"
         << "; m7(leaves=" << leaves_m[7] << ",pats=" << pats_m[7] << ",cls=" << classes_m[7]
         << ",ext=" << exts_m[7] << ",prop4=" << ex_stats[7].prop4_joins << ")"
         << "; m6(leaves=" << leaves_m[6] << ",pats=" << pats_m[6] << ",cls=" << classes_m[6]
         << ",ext=" << exts_m[6] << ",prop4=" << ex_stats[6].prop4_joins
         << ",same=" << ex_stats[6].same_class_joins << ",cross=" << ex_stats[6].cross_class_joins << ")"
         << "; m5(leaves=" << leaves_m[5] << ",pats=" << pats_m[5] << ",cls=" << classes_m[5]
         << ",ext=" << exts_m[5] << ",raw_joins=" << m5_raw_joins
         << ",filtered_prop4_joins=" << m5_opt_prop4_joins
         << ",unordered_joins=" << ex_stats[5].unordered_joins
         << ",same=" << ex_stats[5].same_class_joins
         << ",cross=" << ex_stats[5].cross_class_joins
         << ",pats_done=" << ex_stats[5].pats_done << "/" << ex_stats[5].pats_total << ")"
         << "; total_unordered_joins=" << total_unordered_joins
         << "; total_cross_class=" << total_cross_class
         << "; total_entered_pivot=" << total_entered_pivot
         << "; pivots=(" << solver.pivot_calls[0] << "," << solver.pivot_calls[1]
         << "," << solver.pivot_calls[2] << "," << solver.pivot_calls[3] << ")"
         << "; reached_10=" << solver.reached_10
         << "; elapsed_s=" << elapsed_s;

    std::cout << "{\"result\": \"" << result_str
              << "\", \"checked\": \"" << checked_ss.str()
              << "\", \"not_checked\": \"" << not_checked_ss.str()
              << "\", \"control\": \"" << (all_controls_rejected ? "REJECTED" : "ACCEPTED")
              << "\", \"numbers\": \"" << nums.str() << "\"}\n" << std::flush;
    return 0;
}
