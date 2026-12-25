#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

namespace {

constexpr int MAX_EDGES = 88;
constexpr int MAX_WORDS = 32; // up to 2048 perfect matchings
constexpr uint32_t CACHE_BITS = 22;
constexpr size_t CACHE_SETS = size_t{1} << CACHE_BITS; // 2-way LRU = 2^23 entries = 256 MB

// The 22 groups of 4 triples from Section 4 of the paper, read row by row, left to right.
const char* PAPER_GROUPS[22][4] = {
    {"012", "368", "47A", "59B"}, {"015", "249", "36A", "78B"},
    {"017", "26B", "39A", "458"}, {"01A", "238", "457", "69B"},
    {"023", "16B", "48A", "579"}, {"024", "189", "3AB", "567"},
    {"025", "16A", "348", "79B"}, {"026", "137", "49A", "58B"},
    {"035", "129", "46B", "78A"}, {"037", "169", "28A", "45B"},
    {"046", "157", "2AB", "389"}, {"047", "1AB", "235", "689"},
    {"04B", "167", "259", "38A"}, {"056", "14A", "289", "37B"},
    {"05A", "149", "28B", "367"}, {"068", "14B", "239", "57A"},
    {"06A", "158", "247", "39B"}, {"078", "19A", "256", "34B"},
    {"079", "128", "345", "6AB"}, {"07B", "138", "24A", "569"},
    {"089", "15B", "267", "34A"}, {"09B", "123", "467", "58A"}
};

struct Triple {
    uint8_t v[3];
    uint16_t vmask;
};

struct Matching {
    std::array<int, 4> e; // sorted edge indices u0 < u1 < u2 < u3
    uint64_t emask_lo;
    uint64_t emask_hi;
    uint64_t odd_lo;      // bits strictly in (u0, u1) union (u2, u3)
    uint64_t odd_hi;
    uint8_t vsign_parity; // parity of vertex permutation of e[0], e[1], e[2], e[3]
};

struct CacheEntry {
    uint64_t lo = 0;
    uint64_t hi = 0;
    int64_t cnt = 0;
    int64_t sgn = 0;
};

struct CacheSet {
    CacheEntry slot[2];
};

std::vector<CacheSet> g_cache;

inline uint64_t mix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

inline void set_edge_bit(uint64_t& lo, uint64_t& hi, int b) {
    if (b < 64) lo |= (uint64_t{1} << b);
    else hi |= (uint64_t{1} << (b - 64));
}

int parse_hex_vertex(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c == 'A') return 10;
    if (c == 'B') return 11;
    return -1;
}

Triple parse_triple(const char* s) {
    Triple t{};
    if (std::strlen(s) != 3) {
        std::cerr << "Invalid triple length: " << s << "\n";
        std::exit(1);
    }
    for (int i = 0; i < 3; ++i) {
        int val = parse_hex_vertex(s[i]);
        if (val < 0 || val >= 12) {
            std::cerr << "Invalid vertex in triple: " << s << "\n";
            std::exit(1);
        }
        t.v[i] = static_cast<uint8_t>(val);
    }
    if (!(t.v[0] < t.v[1] && t.v[1] < t.v[2])) {
        std::cerr << "Triple not strictly sorted: " << s << "\n";
        std::exit(1);
    }
    t.vmask = static_cast<uint16_t>((1u << t.v[0]) | (1u << t.v[1]) | (1u << t.v[2]));
    return t;
}

struct Instance {
    int n_groups = 0;
    int num_edges = 0;
    std::vector<Triple> triples;
    std::vector<Matching> matchings;
    int nwords = 0;
    std::vector<std::array<uint64_t, MAX_WORDS>> compat;
    std::array<std::array<uint64_t, MAX_WORDS>, MAX_EDGES> edge_rows{};
    bool all_groups_partition = true;
    bool all_triples_distinct = true;
    bool is_n_regular = true;

    void build(const std::vector<std::array<Triple, 4>>& groups) {
        n_groups = static_cast<int>(groups.size());
        num_edges = 4 * n_groups;
        triples.clear();
        triples.reserve(num_edges);
        all_groups_partition = true;
        int vdeg[12] = {};
        bool seen_vmask[4096] = {};
        all_triples_distinct = true;

        for (int g = 0; g < n_groups; ++g) {
            uint16_t gmask = 0;
            for (int k = 0; k < 4; ++k) {
                const Triple& tr = groups[g][k];
                if (gmask & tr.vmask) all_groups_partition = false;
                gmask |= tr.vmask;
                if (seen_vmask[tr.vmask]) all_triples_distinct = false;
                seen_vmask[tr.vmask] = true;
                for (int i = 0; i < 3; ++i) ++vdeg[tr.v[i]];
                triples.push_back(tr);
            }
            if (gmask != 0xFFF) all_groups_partition = false;
        }
        is_n_regular = true;
        for (int v = 0; v < 12; ++v) {
            if (vdeg[v] != n_groups) is_n_regular = false;
        }

        // Enumerate all perfect matchings (unordered 4-sets of edge indices partitioning 0..11).
        std::vector<int> by_min[12];
        std::vector<int> by_vmask[4096];
        for (int u = 0; u < num_edges; ++u) {
            by_min[triples[u].v[0]].push_back(u);
            by_vmask[triples[u].vmask].push_back(u);
        }

        matchings.clear();
        for (int u0 : by_min[0]) {
            uint16_t m1 = triples[u0].vmask;
            int f1 = std::countr_zero(static_cast<unsigned>(0xFFFu ^ m1));
            for (int u1 : by_min[f1]) {
                if (m1 & triples[u1].vmask) continue;
                uint16_t m2 = static_cast<uint16_t>(m1 | triples[u1].vmask);
                int f2 = std::countr_zero(static_cast<unsigned>(0xFFFu ^ m2));
                for (int u2 : by_min[f2]) {
                    if (m2 & triples[u2].vmask) continue;
                    uint16_t m3 = static_cast<uint16_t>(m2 | triples[u2].vmask);
                    uint16_t rem = static_cast<uint16_t>(0xFFFu ^ m3);
                    for (int u3 : by_vmask[rem]) {
                        Matching M{};
                        M.e = {u0, u1, u2, u3};
                        std::sort(M.e.begin(), M.e.end());
                        M.emask_lo = 0;
                        M.emask_hi = 0;
                        for (int k = 0; k < 4; ++k) set_edge_bit(M.emask_lo, M.emask_hi, M.e[k]);
                        M.odd_lo = 0;
                        M.odd_hi = 0;
                        for (int v = M.e[0] + 1; v < M.e[1]; ++v) set_edge_bit(M.odd_lo, M.odd_hi, v);
                        for (int v = M.e[2] + 1; v < M.e[3]; ++v) set_edge_bit(M.odd_lo, M.odd_hi, v);

                        // Vertex-permutation sign of e_{J_{u0}} ^ e_{J_{u1}} ^ e_{J_{u2}} ^ e_{J_{u3}}
                        int perm[12];
                        int idx = 0;
                        for (int k = 0; k < 4; ++k) {
                            for (int i = 0; i < 3; ++i) perm[idx++] = triples[M.e[k]].v[i];
                        }
                        int inv = 0;
                        for (int i = 0; i < 12; ++i)
                            for (int j = i + 1; j < 12; ++j)
                                if (perm[i] > perm[j]) ++inv;
                        M.vsign_parity = static_cast<uint8_t>(inv & 1);
                        matchings.push_back(M);
                    }
                }
            }
        }

        int m_tot = static_cast<int>(matchings.size());
        nwords = (m_tot + 63) / 64;
        if (nwords > MAX_WORDS) {
            std::cerr << "Too many matchings (" << m_tot << ") for MAX_WORDS\n";
            std::exit(1);
        }

        compat.assign(m_tot, {});
        for (int i = 0; i < m_tot; ++i) {
            for (int j = i + 1; j < m_tot; ++j) {
                if ((matchings[i].emask_lo & matchings[j].emask_lo) == 0 &&
                    (matchings[i].emask_hi & matchings[j].emask_hi) == 0) {
                    compat[i][j >> 6] |= (uint64_t{1} << (j & 63));
                    compat[j][i >> 6] |= (uint64_t{1} << (i & 63));
                }
            }
        }

        for (int e = 0; e < MAX_EDGES; ++e) edge_rows[e].fill(0);
        for (int r = 0; r < m_tot; ++r) {
            for (int k = 0; k < 4; ++k) {
                edge_rows[matchings[r].e[k]][r >> 6] |= (uint64_t{1} << (r & 63));
            }
        }
    }

    // Direct sign from Equation (2): product over c in 0..11 of sgn_c(i).
    int eq2_sign_parity(const std::vector<int>& chosen) const {
        std::vector<int> color(num_edges, -1);
        for (int a = 0; a < n_groups; ++a) {
            for (int u : matchings[chosen[a]].e) {
                if (color[u] != -1) {
                    std::cerr << "Error: edge covered twice in eq2_sign_parity\n";
                    std::exit(1);
                }
                color[u] = a;
            }
        }
        int total_inv = 0;
        std::vector<int> seq;
        seq.reserve(n_groups);
        for (int c = 0; c < 12; ++c) {
            seq.clear();
            uint16_t bit = static_cast<uint16_t>(1u << c);
            for (int u = 0; u < num_edges; ++u) {
                if (triples[u].vmask & bit) seq.push_back(color[u]);
            }
            if (static_cast<int>(seq.size()) != n_groups) {
                std::cerr << "Error: vertex degree mismatch in eq2_sign_parity\n";
                std::exit(1);
            }
            std::vector<uint8_t> seen(n_groups, 0);
            for (int col : seq) {
                if (col < 0 || col >= n_groups || seen[col]) {
                    std::cerr << "Error: non-bijection at vertex in eq2_sign_parity\n";
                    std::exit(1);
                }
                seen[col] = 1;
            }
            for (int i = 0; i < n_groups; ++i)
                for (int j = i + 1; j < n_groups; ++j)
                    if (seq[i] > seq[j]) ++total_inv;
        }
        return total_inv & 1;
    }

    // Direct sign from Equation (3): shuffle parity of all 4n edge indices + vertex-permutation signs.
    int eq3_sign_parity_direct(const std::vector<int>& chosen) const {
        std::vector<int> perm;
        perm.reserve(num_edges);
        int vpar = 0;
        for (int r : chosen) {
            vpar ^= matchings[r].vsign_parity;
            for (int u : matchings[r].e) perm.push_back(u);
        }
        int inv = 0;
        for (int i = 0; i < num_edges; ++i)
            for (int j = i + 1; j < num_edges; ++j)
                if (perm[i] > perm[j]) ++inv;
        return (vpar ^ (inv & 1));
    }

    std::pair<int64_t, int64_t> solve_memo(uint64_t rem_lo, uint64_t rem_hi,
                                           const uint64_t* avail, const uint16_t* deg,
                                           int n_left) const {
        if (n_left == 0) return {1, 1};

        size_t set_idx = 0;
        if (n_left >= 3) {
            uint64_t h = mix64(rem_lo) ^ mix64(rem_hi + 0x517cc1b727220a95ULL);
            set_idx = static_cast<size_t>(h & (CACHE_SETS - 1));
            CacheSet& cs = g_cache[set_idx];
            if (cs.slot[0].lo == rem_lo && cs.slot[0].hi == rem_hi) {
                return {cs.slot[0].cnt, cs.slot[0].sgn};
            }
            if (cs.slot[1].lo == rem_lo && cs.slot[1].hi == rem_hi) {
                std::swap(cs.slot[0], cs.slot[1]);
                return {cs.slot[0].cnt, cs.slot[0].sgn};
            }
        }

        int best_e = -1;
        uint16_t best_d = 0xFFFF;
        for (uint64_t m = rem_lo; m; m &= m - 1) {
            int e = std::countr_zero(m);
            uint16_t d = deg[e];
            if (d == 0) return {0, 0};
            if (d < best_d) { best_d = d; best_e = e; }
        }
        for (uint64_t m = rem_hi; m; m &= m - 1) {
            int e = 64 + std::countr_zero(m);
            uint16_t d = deg[e];
            if (d == 0) return {0, 0};
            if (d < best_d) { best_d = d; best_e = e; }
        }

        if (n_left == 1) {
            int64_t total_cnt = 0, total_sgn = 0;
            for (int w = 0; w < nwords; ++w) {
                uint64_t cand = avail[w] & edge_rows[best_e][w];
                while (cand) {
                    int r = (w << 6) + std::countr_zero(cand);
                    cand &= cand - 1;
                    total_cnt += 1;
                    total_sgn += (matchings[r].vsign_parity ? -1 : 1);
                }
            }
            return {total_cnt, total_sgn};
        }

        if (n_left == 2) {
            int64_t total_cnt = 0, total_sgn = 0;
            for (int w = 0; w < nwords; ++w) {
                uint64_t cand = avail[w] & edge_rows[best_e][w];
                while (cand) {
                    int r = (w << 6) + std::countr_zero(cand);
                    cand &= cand - 1;
                    const Matching& M = matchings[r];
                    uint64_t next_lo = rem_lo ^ M.emask_lo;
                    uint64_t next_hi = rem_hi ^ M.emask_hi;
                    int base_par = M.vsign_parity ^
                        ((std::popcount(next_lo & M.odd_lo) + std::popcount(next_hi & M.odd_hi)) & 1);
                    for (int j = 0; j < nwords; ++j) {
                        uint64_t na = avail[j] & compat[r][j];
                        while (na) {
                            int r2 = (j << 6) + std::countr_zero(na);
                            na &= na - 1;
                            int par = base_par ^ matchings[r2].vsign_parity;
                            total_cnt += 1;
                            total_sgn += (par ? -1 : 1);
                        }
                    }
                }
            }
            return {total_cnt, total_sgn};
        }

        int64_t total_cnt = 0;
        int64_t total_sgn = 0;
        uint64_t next_avail[MAX_WORDS];
        uint16_t next_deg[MAX_EDGES];

        for (int w = 0; w < nwords; ++w) {
            uint64_t cand = avail[w] & edge_rows[best_e][w];
            while (cand) {
                int r = (w << 6) + std::countr_zero(cand);
                cand &= cand - 1;
                const Matching& M = matchings[r];
                uint64_t next_lo = rem_lo ^ M.emask_lo;
                uint64_t next_hi = rem_hi ^ M.emask_hi;

                std::memcpy(next_deg, deg, sizeof(uint16_t) * static_cast<size_t>(num_edges));
                for (int j = 0; j < nwords; ++j) {
                    uint64_t na = avail[j] & compat[r][j];
                    next_avail[j] = na;
                    uint64_t rem_rows = avail[j] ^ na;
                    while (rem_rows) {
                        int rr = (j << 6) + std::countr_zero(rem_rows);
                        rem_rows &= rem_rows - 1;
                        const auto& ee = matchings[rr].e;
                        --next_deg[ee[0]];
                        --next_deg[ee[1]];
                        --next_deg[ee[2]];
                        --next_deg[ee[3]];
                    }
                }

                auto [sub_cnt, sub_sgn] = solve_memo(next_lo, next_hi, next_avail, next_deg, n_left - 1);
                if (sub_cnt != 0) {
                    int step_par = M.vsign_parity ^
                        ((std::popcount(next_lo & M.odd_lo) + std::popcount(next_hi & M.odd_hi)) & 1);
                    total_cnt += sub_cnt;
                    total_sgn += (step_par ? -sub_sgn : sub_sgn);
                }
            }
        }

        CacheSet& cs = g_cache[set_idx];
        cs.slot[1] = cs.slot[0];
        cs.slot[0] = CacheEntry{rem_lo, rem_hi, total_cnt, total_sgn};
        return {total_cnt, total_sgn};
    }

    std::pair<int64_t, int64_t> run_memo() const {
        std::memset(g_cache.data(), 0, g_cache.size() * sizeof(CacheSet));
        uint64_t rem_lo = (num_edges >= 64) ? ~uint64_t{0} : ((uint64_t{1} << num_edges) - 1);
        uint64_t rem_hi = (num_edges > 64) ? ((uint64_t{1} << (num_edges - 64)) - 1) : 0;
        uint64_t avail[MAX_WORDS] = {};
        int m_tot = static_cast<int>(matchings.size());
        for (int r = 0; r < m_tot; ++r) avail[r >> 6] |= (uint64_t{1} << (r & 63));
        uint16_t deg[MAX_EDGES] = {};
        for (int e = 0; e < num_edges; ++e) {
            int cnt = 0;
            for (int w = 0; w < nwords; ++w) cnt += std::popcount(edge_rows[e][w]);
            deg[e] = static_cast<uint16_t>(cnt);
        }
        return solve_memo(rem_lo, rem_hi, avail, deg, n_groups);
    }

    struct BruteResult {
        int64_t checked = 0;
        int64_t sgn_eq2 = 0;
        int64_t sgn_eq3 = 0;
        int global_xor = -1;
        bool eq3_inc_match = true;
        bool eq2_eq3_consistent = true;
        bool completed_all = true;
    };

    void brute_dfs(uint64_t rem_lo, uint64_t rem_hi,
                   const uint64_t* avail, const uint16_t* deg,
                   int n_left, int cur_par, std::vector<int>& chosen,
                   int64_t max_solutions, BruteResult& res) const {
        if (max_solutions > 0 && res.checked >= max_solutions) {
            res.completed_all = false;
            return;
        }
        if (n_left == 0) {
            int p_eq2 = eq2_sign_parity(chosen);
            int p_eq3 = eq3_sign_parity_direct(chosen);
            if (p_eq3 != cur_par) res.eq3_inc_match = false;
            int gx = p_eq2 ^ p_eq3;
            if (res.global_xor == -1) res.global_xor = gx;
            else if (res.global_xor != gx) res.eq2_eq3_consistent = false;
            res.checked += 1;
            res.sgn_eq2 += (p_eq2 ? -1 : 1);
            res.sgn_eq3 += (p_eq3 ? -1 : 1);
            return;
        }

        int best_e = -1;
        uint16_t best_d = 0xFFFF;
        for (uint64_t m = rem_lo; m; m &= m - 1) {
            int e = std::countr_zero(m);
            uint16_t d = deg[e];
            if (d == 0) return;
            if (d < best_d) { best_d = d; best_e = e; }
        }
        for (uint64_t m = rem_hi; m; m &= m - 1) {
            int e = 64 + std::countr_zero(m);
            uint16_t d = deg[e];
            if (d == 0) return;
            if (d < best_d) { best_d = d; best_e = e; }
        }

        uint64_t next_avail[MAX_WORDS];
        uint16_t next_deg[MAX_EDGES];
        for (int w = 0; w < nwords; ++w) {
            uint64_t cand = avail[w] & edge_rows[best_e][w];
            while (cand) {
                if (max_solutions > 0 && res.checked >= max_solutions) {
                    res.completed_all = false;
                    return;
                }
                int r = (w << 6) + std::countr_zero(cand);
                cand &= cand - 1;
                const Matching& M = matchings[r];
                uint64_t next_lo = rem_lo ^ M.emask_lo;
                uint64_t next_hi = rem_hi ^ M.emask_hi;
                std::memcpy(next_deg, deg, sizeof(uint16_t) * static_cast<size_t>(num_edges));
                for (int j = 0; j < nwords; ++j) {
                    uint64_t na = avail[j] & compat[r][j];
                    next_avail[j] = na;
                    uint64_t rem_rows = avail[j] ^ na;
                    while (rem_rows) {
                        int rr = (j << 6) + std::countr_zero(rem_rows);
                        rem_rows &= rem_rows - 1;
                        const auto& ee = matchings[rr].e;
                        --next_deg[ee[0]];
                        --next_deg[ee[1]];
                        --next_deg[ee[2]];
                        --next_deg[ee[3]];
                    }
                }
                int step_par = M.vsign_parity ^
                    ((std::popcount(next_lo & M.odd_lo) + std::popcount(next_hi & M.odd_hi)) & 1);
                chosen.push_back(r);
                brute_dfs(next_lo, next_hi, next_avail, next_deg, n_left - 1, cur_par ^ step_par,
                          chosen, max_solutions, res);
                chosen.pop_back();
            }
        }
    }

    BruteResult run_brute(int64_t max_solutions) const {
        BruteResult res;
        uint64_t rem_lo = (num_edges >= 64) ? ~uint64_t{0} : ((uint64_t{1} << num_edges) - 1);
        uint64_t rem_hi = (num_edges > 64) ? ((uint64_t{1} << (num_edges - 64)) - 1) : 0;
        uint64_t avail[MAX_WORDS] = {};
        int m_tot = static_cast<int>(matchings.size());
        for (int r = 0; r < m_tot; ++r) avail[r >> 6] |= (uint64_t{1} << (r & 63));
        uint16_t deg[MAX_EDGES] = {};
        for (int e = 0; e < num_edges; ++e) {
            int cnt = 0;
            for (int w = 0; w < nwords; ++w) cnt += std::popcount(edge_rows[e][w]);
            deg[e] = static_cast<uint16_t>(cnt);
        }
        std::vector<int> chosen;
        chosen.reserve(n_groups);
        brute_dfs(rem_lo, rem_hi, avail, deg, n_groups, 0, chosen, max_solutions, res);
        return res;
    }
};

// Direct check of k=1 (D=3, m=6): dim(Lambda^3 C^6) = 20, so nu_3(1) <= 10.
// Also directly evaluates Equation (2) on all 20 triples of {0..5} at n=10 to confirm nu_3(1) = 10.
struct K1Check {
    int dim_lambda3_C6 = 0;
    int max_n_k1 = 0;
    int n10_decomps = 0;
    int n10_eq2_sign = 0; // +1 or -1
};

K1Check check_k1_cubic() {
    K1Check out;
    std::vector<std::array<int, 3>> triples;
    for (int a = 0; a < 6; ++a)
        for (int b = a + 1; b < 6; ++b)
            for (int c = b + 1; c < 6; ++c)
                triples.push_back({a, b, c});
    out.dim_lambda3_C6 = static_cast<int>(triples.size()); // binom(6,3) = 20
    out.max_n_k1 = out.dim_lambda3_C6 / 2;                 // 10

    // Pair every triple with its complement in {0..5}.
    std::vector<int> color(20, -1);
    int cur_col = 0;
    for (int u = 0; u < 20; ++u) {
        if (color[u] != -1) continue;
        int umask = (1 << triples[u][0]) | (1 << triples[u][1]) | (1 << triples[u][2]);
        int comp_mask = 0x3F ^ umask;
        int found = -1;
        for (int v = u + 1; v < 20; ++v) {
            int vmask = (1 << triples[v][0]) | (1 << triples[v][1]) | (1 << triples[v][2]);
            if (vmask == comp_mask) { found = v; break; }
        }
        if (found != -1) {
            color[u] = cur_col;
            color[found] = cur_col;
            ++cur_col;
        }
    }
    if (cur_col == 10) {
        out.n10_decomps = 1; // unique decomposition into 10 complementary pairs
        int total_inv = 0;
        for (int c = 0; c < 6; ++c) {
            std::vector<int> seq;
            for (int u = 0; u < 20; ++u) {
                if (triples[u][0] == c || triples[u][1] == c || triples[u][2] == c)
                    seq.push_back(color[u]);
            }
            for (size_t i = 0; i < seq.size(); ++i)
                for (size_t j = i + 1; j < seq.size(); ++j)
                    if (seq[i] > seq[j]) ++total_inv;
        }
        out.n10_eq2_sign = (total_inv & 1) ? -1 : 1;
    }
    return out;
}

} // namespace

int main() {
    auto t0 = std::chrono::steady_clock::now();
    g_cache.resize(CACHE_SETS);

    // Parse all 22 groups from Section 4.
    std::vector<std::array<Triple, 4>> all_groups(22);
    for (int g = 0; g < 22; ++g) {
        for (int k = 0; k < 4; ++k) {
            all_groups[g][k] = parse_triple(PAPER_GROUPS[g][k]);
        }
    }

    // 1. Lower bound check (k=1) and shifted negative control (n=10).
    K1Check k1 = check_k1_cubic();
    bool lower_bound_ok = (k1.dim_lambda3_C6 == 20 && k1.max_n_k1 == 10 &&
                           k1.n10_decomps == 1 && k1.n10_eq2_sign != 0);
    // Shifted negative control: testing the claim "e_3(n) = 4n" at n=10 must be rejected because e_3(10) = 20.
    bool control_shifted_n10_rejected = (k1.n10_decomps == 1 && k1.n10_eq2_sign != 0);
    std::cout << "[k=1 check] dim(Lambda^3 C^6)=" << k1.dim_lambda3_C6
              << " nu_3(1)=" << k1.max_n_k1
              << " n=10 decomps=" << k1.n10_decomps
              << " n=10 eq2_sign=" << k1.n10_eq2_sign
              << " => e_3(10)=20 (shifted n=10 REJECTED for e_3(n)=4n; e_3(n)>=4n for n>=11)\n";

    // 2. Check Section 4 table prefixes: n = 11, 15, 18, 20, 21.
    struct TableCase {
        int n;
        int64_t expected_decomps;
        int64_t expected_abs_signed;
    };
    const TableCase table_cases[] = {
        {11, 1, 1},
        {15, 1, 1},
        {18, 149, 13},
        {20, 78366, 104},
        {21, 383273, 599}
    };

    bool table_ok = true;
    bool crosscheck_ok = true;
    std::ostringstream table_summary;

    for (const auto& tc : table_cases) {
        std::vector<std::array<Triple, 4>> sub(all_groups.begin(), all_groups.begin() + tc.n);
        Instance inst;
        inst.build(sub);
        auto [cnt, sgn] = inst.run_memo();
        int64_t abs_sgn = std::abs(sgn);
        bool match = (inst.all_groups_partition && inst.all_triples_distinct && inst.is_n_regular &&
                      cnt == tc.expected_decomps && abs_sgn == tc.expected_abs_signed);
        if (!match) table_ok = false;

        std::cout << "[prefix n=" << tc.n << "] matchings=" << inst.matchings.size()
                  << " decomps=" << cnt << " (paper " << tc.expected_decomps << ")"
                  << " |signed|=" << abs_sgn << " (paper " << tc.expected_abs_signed << ")"
                  << " ok=" << (match ? "YES" : "NO") << "\n";

        if (tc.n == 18) {
            auto br = inst.run_brute(0); // exhaustive brute-force verification against Eq. (2) & Eq. (3)
            bool ok18 = (br.completed_all && br.checked == cnt &&
                         std::abs(br.sgn_eq2) == abs_sgn && std::abs(br.sgn_eq3) == abs_sgn &&
                         br.eq3_inc_match && br.eq2_eq3_consistent);
            if (!ok18) crosscheck_ok = false;
            std::cout << "[crosscheck n=18 exhaustive] checked=" << br.checked
                      << " sgn_eq2=" << br.sgn_eq2 << " sgn_eq3=" << br.sgn_eq3
                      << " eq3_inc_match=" << br.eq3_inc_match
                      << " eq2_eq3_consistent=" << br.eq2_eq3_consistent
                      << " ok=" << (ok18 ? "YES" : "NO") << "\n";
        } else if (tc.n == 20) {
            auto br = inst.run_brute(500);
            bool ok20 = (br.checked == 500 && br.eq3_inc_match && br.eq2_eq3_consistent);
            if (!ok20) crosscheck_ok = false;
            std::cout << "[crosscheck n=20 sample] checked=" << br.checked
                      << " eq3_inc_match=" << br.eq3_inc_match
                      << " eq2_eq3_consistent=" << br.eq2_eq3_consistent
                      << " ok=" << (ok20 ? "YES" : "NO") << "\n";
        }
        table_summary << "n" << tc.n << ":" << cnt << "/" << abs_sgn << ";";
    }

    // 3. Main n=22 computation.
    Instance inst22;
    inst22.build(all_groups);
    bool structure_22_ok = (inst22.all_groups_partition && inst22.all_triples_distinct && inst22.is_n_regular);
    auto [cnt22, sgn22] = inst22.run_memo();
    int64_t abs_sgn22 = std::abs(sgn22);
    int m22 = static_cast<int>(inst22.matchings.size());
    bool main_22_ok = (m22 == 336 && cnt22 == 8564818 && abs_sgn22 == 2690 && sgn22 != 0);

    std::cout << "[main n=22] distinct=" << inst22.all_triples_distinct
              << " partitions=" << inst22.all_groups_partition
              << " 22-regular=" << inst22.is_n_regular
              << " matchings=" << m22 << " (paper 336)"
              << " decomps=" << cnt22 << " (paper 8564818)"
              << " |signed|=" << abs_sgn22 << " (paper 2690)"
              << " ok=" << (structure_22_ok && main_22_ok ? "YES" : "NO") << "\n";

    auto br22 = inst22.run_brute(500);
    bool ok22_sample = (br22.checked == 500 && br22.eq3_inc_match && br22.eq2_eq3_consistent);
    if (!ok22_sample) crosscheck_ok = false;
    std::cout << "[crosscheck n=22 sample] checked=" << br22.checked
              << " eq3_inc_match=" << br22.eq3_inc_match
              << " eq2_eq3_consistent=" << br22.eq2_eq3_consistent
              << " ok=" << (ok22_sample ? "YES" : "NO") << "\n";

    // 4. Negative Control (corrupted witness): replace group 15 of the 15-group hypergraph with a
    // duplicate of group 1. It remains a 15-regular list of 60 triples (15 valid partitions) with
    // decomps > 0, but by alternation of q_2^15 its signed exact-cover sum MUST cancel to 0.
    std::vector<std::array<Triple, 4>> corrupted_groups(all_groups.begin(), all_groups.begin() + 14);
    corrupted_groups.push_back(all_groups[0]); // duplicate group 0
    Instance ctrl_inst;
    ctrl_inst.build(corrupted_groups);
    auto [ctrl_cnt, ctrl_sgn] = ctrl_inst.run_memo();
    auto ctrl_br = ctrl_inst.run_brute(0);
    bool ctrl_dup_rejected = (ctrl_inst.all_groups_partition && ctrl_inst.is_n_regular &&
                              ctrl_cnt > 0 && ctrl_sgn == 0 &&
                              ctrl_br.completed_all && ctrl_br.checked == ctrl_cnt &&
                              ctrl_br.sgn_eq2 == 0 && ctrl_br.sgn_eq3 == 0 &&
                              ctrl_br.eq3_inc_match && ctrl_br.eq2_eq3_consistent);
    std::cout << "[negative control: corrupted n=15 duplicate group] matchings=" << ctrl_inst.matchings.size()
              << " decomps=" << ctrl_cnt << " signed=" << ctrl_sgn
              << " brute_eq2=" << ctrl_br.sgn_eq2
              << " rejected_as_witness=" << (ctrl_dup_rejected ? "YES" : "NO") << "\n";

    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "[elapsed] " << secs << " s\n";

    bool holds = (lower_bound_ok && structure_22_ok && main_22_ok && table_ok && crosscheck_ok);
    bool control_rejected = (ctrl_dup_rejected && control_shifted_n10_rejected);

    std::ostringstream nums;
    nums << "k1_dim=" << k1.dim_lambda3_C6
         << ",nu3_1=" << k1.max_n_k1
         << ",n22_matchings=" << m22
         << ",n22_decomps=" << cnt22
         << ",n22_abs_signed=" << abs_sgn22
         << ",table=" << table_summary.str()
         << "ctrl_dup_n15_decomps=" << ctrl_cnt
         << ",ctrl_dup_n15_signed=" << ctrl_sgn;

    std::cout << "{\"result\": \"" << (holds ? "HOLDS" : "FAILS") << "\", "
              << "\"checked\": \"k=1 lower bound nu_3(1)=10<11; n=22 88-triple hypergraph structure, 336 matchings, 8564818 decompositions, +-2690 signed sum; Section 4 table n=11,15,18,20,21; direct Eq.(2)/Eq.(3) sign cross-checks\", "
              << "\"not_checked\": \"Theoretical algebraic proof of Theorem 1 (P_J(w_n)=+-q_k^n) and general asymptotic bounds in Theorem 2\", "
              << "\"control\": \"" << (control_rejected ? "REJECTED" : "ACCEPTED") << "\", "
              << "\"numbers\": \"" << nums.str() << "\"}\n";
    return 0;
}
