// Independent verification of "Fences do not maximise orbits of linear extensions"
// Compile: g++ -O2 -std=c++20 verify.cpp -o verify
//
// Independently enumerates all unlabeled posets for 1 <= n <= 11 by canonical
// augmentation (adding one maximal element at a time using isomorphism-invariant
// selection + equitable partition refinement + orbit-stabilizer automorphism groups).
// Computes e(P) via down-set / filter DP, #Aut(P) via orbit-stabilizer backtracking,
// verifies integrality of e(P)/#Aut(P), verifies g(n), best fence unions, and all
// maximisers up to isomorphism for n <= 11, verifies Theorem 2's finite ranges
// (n = 12, 14 <= n <= 199), and runs negative controls on corrupted claims/posets.

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace {

static constexpr int MAX_N = 11;

static inline int popc(uint16_t x) { return std::popcount(x); }
static inline int ctz(uint16_t x) { return std::countr_zero(x); }

using Perm = std::array<uint8_t, 12>;
using CanonMat = std::array<uint16_t, 12>;

struct Poset {
    int n = 0;
    std::array<uint16_t, 12> down{}; // strict predecessors of u
    std::array<uint16_t, 12> up{};   // strict successors of u
};

static void transitive_close(Poset& p) {
    for (int k = 0; k < p.n; ++k) {
        for (int i = 0; i < p.n; ++i) {
            if (p.down[i] & (1u << k)) {
                p.down[i] |= p.down[k];
            }
        }
    }
    for (int i = 0; i < p.n; ++i) p.up[i] = 0;
    for (int i = 0; i < p.n; ++i) {
        uint16_t m = p.down[i];
        while (m) {
            int j = ctz(m);
            m &= static_cast<uint16_t>(m - 1);
            p.up[j] |= static_cast<uint16_t>(1u << i);
        }
    }
}

static Poset dual_poset(const Poset& p) {
    Poset d = p;
    d.down = p.up;
    d.up = p.down;
    return d;
}

static Poset disjoint_union(const Poset& a, const Poset& b) {
    Poset r;
    r.n = a.n + b.n;
    for (int i = 0; i < a.n; ++i) {
        r.down[i] = a.down[i];
        r.up[i] = a.up[i];
    }
    for (int i = 0; i < b.n; ++i) {
        r.down[a.n + i] = static_cast<uint16_t>(b.down[i] << a.n);
        r.up[a.n + i] = static_cast<uint16_t>(b.up[i] << a.n);
    }
    return r;
}

static Poset make_point() {
    Poset p;
    p.n = 1;
    return p;
}

static Poset make_fence(int m) {
    // Z_m: x_0 < x_1 > x_2 < x_3 > ...
    Poset p;
    p.n = m;
    for (int i = 0; i + 1 < m; ++i) {
        if (i % 2 == 0) {
            p.down[i + 1] |= static_cast<uint16_t>(1u << i);
        } else {
            p.down[i] |= static_cast<uint16_t>(1u << (i + 1));
        }
    }
    transitive_close(p);
    return p;
}

static Poset make_Q() {
    // Figure 1: a=0, b=1, c=2, d=3, e=4, f=5, g=6
    // Relations: a<b, c<b, c<d, e<d, e<f, g<d
    Poset p;
    p.n = 7;
    auto rel = [&](int u, int v) { p.down[v] |= static_cast<uint16_t>(1u << u); };
    rel(0, 1);
    rel(2, 1);
    rel(2, 3);
    rel(4, 3);
    rel(4, 5);
    rel(6, 3);
    transitive_close(p);
    return p;
}

static Poset make_R() {
    // Theorem 1: R is Q with one more element h=7 above c=2
    Poset p = make_Q();
    p.n = 8;
    p.down[7] |= static_cast<uint16_t>(1u << 2);
    transitive_close(p);
    return p;
}

static bool is_fence_union(const Poset& p) {
    // Height <= 1 (no chain x < y < z)
    for (int u = 0; u < p.n; ++u) {
        if (p.down[u] != 0 && p.up[u] != 0) return false;
    }
    // Comparability graph equals Hasse diagram; max degree <= 2
    for (int u = 0; u < p.n; ++u) {
        uint16_t adj = static_cast<uint16_t>(p.down[u] | p.up[u]);
        if (popc(adj) > 2) return false;
    }
    // Every connected component must be a path (no cycles / crowns)
    uint16_t visited = 0;
    for (int start = 0; start < p.n; ++start) {
        if (visited & (1u << start)) continue;
        uint8_t q[12];
        int head = 0, tail = 0;
        q[tail++] = static_cast<uint8_t>(start);
        visited |= static_cast<uint16_t>(1u << start);
        int verts = 0, deg_sum = 0;
        while (head < tail) {
            int u = q[head++];
            ++verts;
            uint16_t adj = static_cast<uint16_t>(p.down[u] | p.up[u]);
            deg_sum += popc(adj);
            while (adj) {
                int w = ctz(adj);
                adj &= static_cast<uint16_t>(adj - 1);
                if (!(visited & (1u << w))) {
                    visited |= static_cast<uint16_t>(1u << w);
                    q[tail++] = static_cast<uint8_t>(w);
                }
            }
        }
        if (deg_sum / 2 != verts - 1) return false;
    }
    return true;
}

// Standalone direct DP for e(P) over all down-sets (used for independent spot checks)
static uint64_t compute_e_direct(const Poset& p) {
    int total = 1 << p.n;
    std::vector<uint64_t> dp(total, 0);
    dp[0] = 1;
    for (int mask = 1; mask < total; ++mask) {
        bool is_ideal = true;
        uint16_t m = static_cast<uint16_t>(mask);
        while (m) {
            int u = ctz(m);
            m &= static_cast<uint16_t>(m - 1);
            if ((p.down[u] & mask) != p.down[u]) {
                is_ideal = false;
                break;
            }
        }
        if (!is_ideal) continue;
        uint64_t ways = 0;
        m = static_cast<uint16_t>(mask);
        while (m) {
            int u = ctz(m);
            m &= static_cast<uint16_t>(m - 1);
            if ((p.up[u] & mask) == 0) {
                ways += dp[mask ^ (1 << u)];
            }
        }
        dp[mask] = ways;
    }
    return dp[total - 1];
}

// Equitable partition refinement, isomorphism test, and orbit-stabilizer Aut(P)
struct Partition {
    int num_cells = 0;
    std::array<uint16_t, 12> cm{};
    std::array<uint8_t, 12> col{};
};

struct VtxSig {
    uint64_t hi;
    uint64_t lo;
    uint8_t v;
};

static inline void refine(const Poset& p, Partition& pi) {
    while (true) {
        int nc = pi.num_cells;
        int new_nc = 0;
        std::array<uint16_t, 12> new_cm{};
        for (int c = 0; c < nc; ++c) {
            uint16_t mask = pi.cm[c];
            if ((mask & (mask - 1)) == 0) {
                new_cm[new_nc++] = mask;
                continue;
            }
            VtxSig sigs[12];
            int k = 0;
            uint16_t m = mask;
            while (m) {
                int u = ctz(m);
                m &= static_cast<uint16_t>(m - 1);
                uint64_t hi = 0, lo = 0;
                uint16_t du = p.down[u], uu = p.up[u];
                for (int j = 0; j < nc; ++j) {
                    uint16_t cj = pi.cm[j];
                    uint64_t b = static_cast<uint64_t>(
                        (popc(static_cast<uint16_t>(du & cj)) << 4) |
                         popc(static_cast<uint16_t>(uu & cj)));
                    if (j < 8) hi = (hi << 8) | b;
                    else       lo = (lo << 8) | b;
                }
                sigs[k++] = {hi, lo, static_cast<uint8_t>(u)};
            }
            for (int i = 1; i < k; ++i) {
                VtxSig key = sigs[i];
                int j = i - 1;
                while (j >= 0 && (sigs[j].hi > key.hi ||
                                  (sigs[j].hi == key.hi && sigs[j].lo > key.lo))) {
                    sigs[j + 1] = sigs[j];
                    --j;
                }
                sigs[j + 1] = key;
            }
            int start = 0;
            while (start < k) {
                uint16_t sub = static_cast<uint16_t>(1u << sigs[start].v);
                int end = start + 1;
                while (end < k && sigs[end].hi == sigs[start].hi &&
                                  sigs[end].lo == sigs[start].lo) {
                    sub |= static_cast<uint16_t>(1u << sigs[end].v);
                    ++end;
                }
                new_cm[new_nc++] = sub;
                start = end;
            }
        }
        if (new_nc == nc) break;
        pi.num_cells = new_nc;
        for (int c = 0; c < new_nc; ++c) {
            pi.cm[c] = new_cm[c];
            uint16_t m = new_cm[c];
            while (m) {
                int u = ctz(m);
                m &= static_cast<uint16_t>(m - 1);
                pi.col[u] = static_cast<uint8_t>(c);
            }
        }
        if (new_nc == p.n) break;
    }
}

static inline Partition make_unit_partition(const Poset& p) {
    Partition pi;
    pi.num_cells = 1;
    pi.cm[0] = static_cast<uint16_t>((1u << p.n) - 1);
    for (int u = 0; u < p.n; ++u) pi.col[u] = 0;
    refine(p, pi);
    return pi;
}

static inline Partition individualize(const Poset& p, const Partition& pi, int c_idx, int v) {
    Partition out;
    out.num_cells = pi.num_cells + 1;
    for (int i = 0; i < c_idx; ++i) out.cm[i] = pi.cm[i];
    out.cm[c_idx] = static_cast<uint16_t>(1u << v);
    out.cm[c_idx + 1] = static_cast<uint16_t>(pi.cm[c_idx] ^ (1u << v));
    for (int i = c_idx + 1; i < pi.num_cells; ++i) out.cm[i + 1] = pi.cm[i];
    for (int c = 0; c < out.num_cells; ++c) {
        uint16_t m = out.cm[c];
        while (m) {
            int u = ctz(m);
            m &= static_cast<uint16_t>(m - 1);
            out.col[u] = static_cast<uint8_t>(c);
        }
    }
    refine(p, out);
    return out;
}

static bool quotient_match(const Poset& p1, const Partition& pi1,
                           const Poset& p2, const Partition& pi2) {
    if (pi1.num_cells != pi2.num_cells) return false;
    int nc = pi1.num_cells;
    for (int i = 0; i < nc; ++i) {
        if (popc(pi1.cm[i]) != popc(pi2.cm[i])) return false;
    }
    for (int i = 0; i < nc; ++i) {
        int u1 = ctz(pi1.cm[i]);
        int u2 = ctz(pi2.cm[i]);
        uint16_t d1 = p1.down[u1], up1 = p1.up[u1];
        uint16_t d2 = p2.down[u2], up2 = p2.up[u2];
        for (int j = 0; j < nc; ++j) {
            if (popc(static_cast<uint16_t>(d1 & pi1.cm[j])) !=
                popc(static_cast<uint16_t>(d2 & pi2.cm[j]))) return false;
            if (popc(static_cast<uint16_t>(up1 & pi1.cm[j])) !=
                popc(static_cast<uint16_t>(up2 & pi2.cm[j]))) return false;
        }
    }
    return true;
}

static bool find_iso_rec(const Poset& p1, const Partition& pi1,
                         const Poset& p2, const Partition& pi2,
                         const std::array<uint8_t, 12>* req_col1,
                         const std::array<uint8_t, 12>* req_col2,
                         Perm& sigma) {
    if (!quotient_match(p1, pi1, p2, pi2)) return false;
    int c_idx = -1;
    for (int i = 0; i < pi1.num_cells; ++i) {
        if (popc(pi1.cm[i]) >= 2) { c_idx = i; break; }
    }
    if (c_idx == -1) {
        for (int i = 0; i < pi1.num_cells; ++i) {
            int u = ctz(pi1.cm[i]);
            int w = ctz(pi2.cm[i]);
            sigma[u] = static_cast<uint8_t>(w);
            if (req_col1 && (*req_col1)[u] != (*req_col2)[w]) return false;
        }
        for (int u = 0; u < p1.n; ++u) {
            uint16_t mapped = 0;
            uint16_t m = p1.down[u];
            while (m) {
                int x = ctz(m);
                m &= static_cast<uint16_t>(m - 1);
                mapped |= static_cast<uint16_t>(1u << sigma[x]);
            }
            if (mapped != p2.down[sigma[u]]) return false;
        }
        return true;
    }
    int u = ctz(pi1.cm[c_idx]);
    Partition next1 = individualize(p1, pi1, c_idx, u);
    uint16_t m = pi2.cm[c_idx];
    while (m) {
        int w = ctz(m);
        m &= static_cast<uint16_t>(m - 1);
        Partition next2 = individualize(p2, pi2, c_idx, w);
        if (find_iso_rec(p1, next1, p2, next2, req_col1, req_col2, sigma)) {
            return true;
        }
    }
    return false;
}

static bool are_isomorphic(const Poset& p1, const Poset& p2) {
    if (p1.n != p2.n) return false;
    if (p1.n == 0) return true;
    Partition pi1 = make_unit_partition(p1);
    Partition pi2 = make_unit_partition(p2);
    Perm sigma{};
    return find_iso_rec(p1, pi1, p2, pi2, nullptr, nullptr, sigma);
}

static uint64_t find_aut(const Poset& p, const Partition& pi, std::vector<Perm>& gens) {
    int c_idx = -1;
    for (int i = 0; i < pi.num_cells; ++i) {
        if (popc(pi.cm[i]) >= 2) { c_idx = i; break; }
    }
    if (c_idx == -1) return 1;

    uint16_t cell = pi.cm[c_idx];
    int b = ctz(cell);
    Partition pi_b = individualize(p, pi, c_idx, b);

    size_t gen_start = gens.size();
    uint64_t sub_order = find_aut(p, pi_b, gens);

    uint16_t orb = static_cast<uint16_t>(1u << b);
    auto expand_orb = [&]() {
        uint8_t q[12];
        int head = 0, tail = 0;
        uint16_t m = orb;
        while (m) {
            int x = ctz(m);
            m &= static_cast<uint16_t>(m - 1);
            q[tail++] = static_cast<uint8_t>(x);
        }
        while (head < tail) {
            int u = q[head++];
            for (size_t gi = gen_start; gi < gens.size(); ++gi) {
                int w = gens[gi][u];
                if (!(orb & (1u << w))) {
                    orb |= static_cast<uint16_t>(1u << w);
                    q[tail++] = static_cast<uint8_t>(w);
                }
            }
        }
    };
    expand_orb();

    uint16_t rem = static_cast<uint16_t>(cell ^ (1u << b));
    while (rem) {
        int y = ctz(rem);
        rem &= static_cast<uint16_t>(rem - 1);
        if (orb & (1u << y)) continue;
        Partition pi_y = individualize(p, pi, c_idx, y);
        Perm sigma{};
        if (find_iso_rec(p, pi_b, p, pi_y, &pi.col, &pi.col, sigma)) {
            gens.push_back(sigma);
            expand_orb();
        }
    }
    return static_cast<uint64_t>(popc(orb)) * sub_order;
}

static uint64_t compute_aut_order_direct(const Poset& p) {
    Partition pi = make_unit_partition(p);
    std::vector<Perm> gens;
    return find_aut(p, pi, gens);
}

static CanonMat min_canon_matrix(const Poset& p, const Partition& pi) {
    int c_idx = -1;
    for (int i = 0; i < pi.num_cells; ++i) {
        if (popc(pi.cm[i]) >= 2) { c_idx = i; break; }
    }
    if (c_idx == -1) {
        uint8_t pos[12];
        for (int i = 0; i < p.n; ++i) {
            pos[ctz(pi.cm[i])] = static_cast<uint8_t>(i);
        }
        CanonMat mat{};
        for (int i = 0; i < p.n; ++i) {
            int u = ctz(pi.cm[i]);
            uint16_t row = 0;
            uint16_t m = p.down[u];
            while (m) {
                int x = ctz(m);
                m &= static_cast<uint16_t>(m - 1);
                row |= static_cast<uint16_t>(1u << pos[x]);
            }
            mat[i] = row;
        }
        return mat;
    }
    std::vector<Perm> local_gens;
    find_aut(p, pi, local_gens);
    uint16_t cell = pi.cm[c_idx];
    uint16_t seen = 0;
    bool has_best = false;
    CanonMat best{};
    uint16_t rem = cell;
    while (rem) {
        int x = ctz(rem);
        rem &= static_cast<uint16_t>(rem - 1);
        if (seen & (1u << x)) continue;
        uint8_t q[12];
        int head = 0, tail = 0;
        q[tail++] = static_cast<uint8_t>(x);
        seen |= static_cast<uint16_t>(1u << x);
        while (head < tail) {
            int u = q[head++];
            for (const auto& g : local_gens) {
                int w = g[u];
                if (!(seen & (1u << w))) {
                    seen |= static_cast<uint16_t>(1u << w);
                    q[tail++] = static_cast<uint8_t>(w);
                }
            }
        }
        Partition next_pi = individualize(p, pi, c_idx, x);
        CanonMat cand = min_canon_matrix(p, next_pi);
        if (!has_best || cand < best) {
            best = cand;
            has_best = true;
        }
    }
    return best;
}

static inline uint16_t apply_perm_mask(const Perm& g, uint16_t mask) {
    uint16_t out = 0;
    while (mask) {
        int u = ctz(mask);
        mask &= static_cast<uint16_t>(mask - 1);
        out |= static_cast<uint16_t>(1u << g[u]);
    }
    return out;
}

// Primary isomorphism-invariant key on (Q, x) depending ONLY on Q_{<=x}
static inline uint64_t compute_phi1(const Poset& p, uint16_t D,
                                    uint64_t lin_ext,
                                    const uint8_t* d_sz,
                                    const uint16_t* d_sq) {
    uint64_t sz = static_cast<uint64_t>(popc(D));
    uint64_t cov_cnt = 0;
    uint64_t pair_sum = 0;
    uint64_t sq_sum = 0;
    uint16_t m = D;
    while (m) {
        int u = ctz(m);
        m &= static_cast<uint16_t>(m - 1);
        if ((p.up[u] & D) == 0) ++cov_cnt;
        pair_sum += d_sz[u];
        sq_sum += d_sq[u];
    }
    return (sz << 56) | (cov_cnt << 48) | (pair_sum << 40) | (sq_sum << 24) | (lin_ext & 0xFFFFFFULL);
}

// Fast secondary invariant on (Q, x) using up-degrees in Q
static inline uint64_t compute_phi1b(const Poset& q, int x) {
    uint16_t D = q.down[x];
    uint64_t up_sum = 0, up_sq = 0, lc_up_sum = 0, cross_sum = 0;
    uint16_t m = D;
    while (m) {
        int u = ctz(m);
        m &= static_cast<uint16_t>(m - 1);
        uint64_t ud = static_cast<uint64_t>(popc(q.up[u]));
        uint64_t dd = static_cast<uint64_t>(popc(q.down[u]));
        up_sum += ud;
        up_sq += ud * ud;
        if ((q.up[u] & D) == 0) lc_up_sum += ud;
        cross_sum += ud * (dd + 1);
    }
    return (up_sum << 48) | (up_sq << 32) | (lc_up_sum << 16) | cross_sum;
}

struct SearchResults {
    std::array<uint64_t, MAX_N + 1> poset_count{};
    std::array<uint64_t, MAX_N + 1> best_f{};
    std::array<uint64_t, MAX_N + 1> best_fence_f{};
    std::array<std::vector<Poset>, MAX_N + 1> maximisers{};
    uint64_t non_integral_count = 0;
    bool internal_consistency_ok = true;
};

struct SearchEngine {
    std::array<std::vector<uint16_t>, MAX_N + 1> ideals_buf{};
    std::array<std::array<uint64_t, 1024>, MAX_N + 1> dp_down_buf{};
    std::array<uint64_t, 1024> dp_up{};
    std::array<uint64_t, 1024> prod_arr{};
    std::array<uint64_t, 1024> sos{};
    SearchResults res;

    struct CandOrbit {
        uint16_t D;
        uint16_t d_idx;
        uint16_t orb_size;
    };

    void record_poset(int n, const Poset* q_ptr, const Poset& p, uint16_t D,
                      uint64_t e_q, uint64_t aut_q) {
        res.poset_count[n]++;
        if (aut_q == 0 || (e_q % aut_q) != 0) {
            res.non_integral_count++;
            return;
        }
        uint64_t f_val = e_q / aut_q;
        bool need_q = (f_val >= res.best_f[n]) || (f_val > res.best_fence_f[n]);
        Poset local_q;
        if (need_q && q_ptr == nullptr) {
            local_q = p;
            local_q.n = n;
            local_q.down[n - 1] = D;
            local_q.up[n - 1] = 0;
            uint16_t m = D;
            while (m) {
                int u = ctz(m);
                m &= static_cast<uint16_t>(m - 1);
                local_q.up[u] |= static_cast<uint16_t>(1u << (n - 1));
            }
            q_ptr = &local_q;
        }
        if (f_val > res.best_f[n]) {
            res.best_f[n] = f_val;
            res.maximisers[n].clear();
            res.maximisers[n].push_back(*q_ptr);
        } else if (f_val == res.best_f[n]) {
            res.maximisers[n].push_back(*q_ptr);
        }
        if (f_val > res.best_fence_f[n]) {
            if (is_fence_union(*q_ptr)) {
                res.best_fence_f[n] = f_val;
            }
        }
    }

    void dfs(int k, const Poset& p, uint64_t aut_order, const std::vector<Perm>& gens) {
        const auto& ideals = ideals_buf[k];
        const auto& dp_down = dp_down_buf[k];
        const size_t num_ideals = ideals.size();

        uint8_t d_sz[12];
        uint16_t d_sq[12];
        for (int u = 0; u < k; ++u) {
            d_sz[u] = static_cast<uint8_t>(popc(p.down[u]));
            d_sq[u] = static_cast<uint16_t>(d_sz[u] * d_sz[u]);
        }

        // Precompute maximal elements of P sorted in DESCENDING order of phi1(P, x)
        int max_v[12];
        uint64_t max_phi[12];
        int num_max = 0;
        for (int u = 0; u < k; ++u) {
            if (p.up[u] == 0) {
                max_v[num_max] = u;
                max_phi[num_max] = compute_phi1(p, p.down[u], dp_down[p.down[u]], d_sz, d_sq);
                ++num_max;
            }
        }
        for (int i = 1; i < num_max; ++i) {
            int kv = max_v[i];
            uint64_t kp = max_phi[i];
            int j = i - 1;
            while (j >= 0 && max_phi[j] < kp) {
                max_v[j + 1] = max_v[j];
                max_phi[j + 1] = max_phi[j];
                --j;
            }
            max_v[j + 1] = kv;
            max_phi[j + 1] = kp;
        }

        // At leaf expansion k == MAX_N - 1, precompute dp_up and prod_arr / sos for O(1)/fast e(Q)
        bool is_leaf_step = (k + 1 == MAX_N);
        bool use_sos = false;
        if (is_leaf_step) {
            uint16_t all_p = static_cast<uint16_t>((1u << k) - 1);
            dp_up[all_p] = 1;
            for (int idx = static_cast<int>(num_ideals) - 2; idx >= 0; --idx) {
                uint16_t s = ideals[idx];
                uint64_t ways = 0;
                uint16_t rem = static_cast<uint16_t>(all_p ^ s);
                while (rem) {
                    int u = ctz(rem);
                    rem &= static_cast<uint16_t>(rem - 1);
                    if ((p.down[u] & s) == p.down[u]) {
                        ways += dp_up[s | (1u << u)];
                    }
                }
                dp_up[s] = ways;
            }
            if (dp_up[0] != dp_down[all_p]) res.internal_consistency_ok = false;

            use_sos = (num_ideals > 128);
            if (use_sos) {
                std::memset(sos.data(), 0, sizeof(uint64_t) * (1u << k));
                for (size_t i = 0; i < num_ideals; ++i) {
                    uint16_t s = ideals[i];
                    sos[s] = dp_down[s] * dp_up[s];
                }
                for (int bit = 0; bit < k; ++bit) {
                    int step = 1 << bit;
                    for (int mask = 0; mask < (1 << k); ++mask) {
                        if (!(mask & step)) {
                            sos[mask] += sos[mask | step];
                        }
                    }
                }
            } else {
                for (size_t i = 0; i < num_ideals; ++i) {
                    uint16_t s = ideals[i];
                    prod_arr[i] = dp_down[s] * dp_up[s];
                }
            }
        }

        // Group ideals into Aut(P)-orbits
        std::vector<CandOrbit> orbits;
        if (aut_order == 1) {
            orbits.reserve(num_ideals);
            for (size_t idx = 0; idx < num_ideals; ++idx) {
                orbits.push_back({ideals[idx], static_cast<uint16_t>(idx), 1});
            }
        } else {
            uint8_t visited[1024];
            for (size_t idx = 0; idx < num_ideals; ++idx) visited[ideals[idx]] = 0;
            uint16_t bfs_q[1024];
            orbits.reserve(num_ideals);
            size_t total_seen = 0;
            for (size_t idx = 0; idx < num_ideals; ++idx) {
                uint16_t s = ideals[idx];
                if (visited[s]) continue;
                int bh = 0, bt = 0;
                bfs_q[bt++] = s;
                visited[s] = 1;
                while (bh < bt) {
                    uint16_t cur = bfs_q[bh++];
                    for (const auto& g : gens) {
                        uint16_t nxt = apply_perm_mask(g, cur);
                        if (!visited[nxt]) {
                            visited[nxt] = 1;
                            bfs_q[bt++] = nxt;
                        }
                    }
                }
                total_seen += static_cast<size_t>(bt);
                orbits.push_back({s, static_cast<uint16_t>(idx), static_cast<uint16_t>(bt)});
            }
            if (total_seen != num_ideals) res.internal_consistency_ok = false;
        }

        std::vector<Perm> q_gens;
        q_gens.reserve(16);

        for (const auto& cand : orbits) {
            uint16_t D = cand.D;
            uint16_t d_idx = cand.d_idx;
            uint16_t orb_size = cand.orb_size;

            // Find best remaining maximal element x in max(P) \ D
            int first_other = 0;
            while (first_other < num_max && (D & (1u << max_v[first_other]))) {
                ++first_other;
            }

            bool q_built = false;
            Poset q;
            auto ensure_q = [&]() {
                if (q_built) return;
                q = p;
                q.n = k + 1;
                q.down[k] = D;
                q.up[k] = 0;
                uint16_t m = D;
                while (m) {
                    int u = ctz(m);
                    m &= static_cast<uint16_t>(m - 1);
                    q.up[u] |= static_cast<uint16_t>(1u << k);
                }
                q_built = true;
            };

            bool have_aut = false;
            uint64_t q_aut_order = 0;

            if (first_other < num_max) {
                uint64_t best_other = max_phi[first_other];
                uint64_t best_other_sz = best_other >> 56;
                uint64_t sz = static_cast<uint64_t>(popc(D));
                if (sz < best_other_sz) continue;
                if (sz == best_other_sz) {
                    uint64_t phi_v = compute_phi1(p, D, dp_down[D], d_sz, d_sq);
                    if (phi_v < best_other) continue;
                    if (phi_v == best_other) {
                        // Tie on phi1: collect M1(Q)
                        uint16_t m1_mask = static_cast<uint16_t>(1u << k);
                        for (int j = first_other; j < num_max && max_phi[j] == best_other; ++j) {
                            if (!(D & (1u << max_v[j]))) {
                                m1_mask |= static_cast<uint16_t>(1u << max_v[j]);
                            }
                        }
                        ensure_q();

                        // Secondary invariant phi1b on M1(Q)
                        uint64_t phi1b_v = compute_phi1b(q, k);
                        uint16_t m1b_mask = static_cast<uint16_t>(1u << k);
                        bool rejected = false;
                        uint16_t mm = static_cast<uint16_t>(m1_mask ^ (1u << k));
                        while (mm) {
                            int x = ctz(mm);
                            mm &= static_cast<uint16_t>(mm - 1);
                            uint64_t px = compute_phi1b(q, x);
                            if (px > phi1b_v) { rejected = true; break; }
                            if (px == phi1b_v) m1b_mask |= static_cast<uint16_t>(1u << x);
                        }
                        if (rejected) continue;

                        if (m1b_mask != static_cast<uint16_t>(1u << k)) {
                            // Refine Pi_0 on Q
                            Partition pi0 = make_unit_partition(q);
                            uint8_t col_v = pi0.col[k];
                            uint16_t m2_mask = static_cast<uint16_t>(1u << k);
                            uint16_t m2_rem = static_cast<uint16_t>(m1b_mask ^ (1u << k));
                            while (m2_rem) {
                                int x = ctz(m2_rem);
                                m2_rem &= static_cast<uint16_t>(m2_rem - 1);
                                if (pi0.col[x] > col_v) { rejected = true; break; }
                                if (pi0.col[x] == col_v) m2_mask |= static_cast<uint16_t>(1u << x);
                            }
                            if (rejected) continue;

                            if (m2_mask != static_cast<uint16_t>(1u << k)) {
                                // Build Pi_1 with M2(Q) in cell 0 and refine
                                Partition pi1;
                                pi1.num_cells = 0;
                                pi1.cm[pi1.num_cells++] = m2_mask;
                                for (int c = 0; c < pi0.num_cells; ++c) {
                                    uint16_t rest = static_cast<uint16_t>(pi0.cm[c] & ~m2_mask);
                                    if (rest) pi1.cm[pi1.num_cells++] = rest;
                                }
                                for (int c = 0; c < pi1.num_cells; ++c) {
                                    uint16_t cmc = pi1.cm[c];
                                    while (cmc) {
                                        int u = ctz(cmc);
                                        cmc &= static_cast<uint16_t>(cmc - 1);
                                        pi1.col[u] = static_cast<uint8_t>(c);
                                    }
                                }
                                refine(q, pi1);
                                uint16_t c0 = pi1.cm[0];
                                if (!(c0 & (1u << k))) continue;
                                if (c0 != static_cast<uint16_t>(1u << k)) {
                                    q_gens.clear();
                                    q_aut_order = find_aut(q, pi1, q_gens);
                                    have_aut = true;

                                    // Compute Aut(Q)-orbit of k
                                    uint16_t orb_k = static_cast<uint16_t>(1u << k);
                                    uint8_t bq[12];
                                    int bh = 0, bt = 0;
                                    bq[bt++] = static_cast<uint8_t>(k);
                                    while (bh < bt) {
                                        int u = bq[bh++];
                                        for (const auto& g : q_gens) {
                                            int w = g[u];
                                            if (!(orb_k & (1u << w))) {
                                                orb_k |= static_cast<uint16_t>(1u << w);
                                                bq[bt++] = static_cast<uint8_t>(w);
                                            }
                                        }
                                    }
                                    if (orb_k != c0) {
                                        // Rare case: C0 splits into >= 2 Aut(Q)-orbits
                                        CanonMat mat_k = min_canon_matrix(q, individualize(q, pi1, 0, k));
                                        uint16_t seen = orb_k;
                                        uint16_t others = static_cast<uint16_t>(c0 & ~seen);
                                        while (others) {
                                            int r = ctz(others);
                                            others &= static_cast<uint16_t>(others - 1);
                                            if (seen & (1u << r)) continue;
                                            int oh = 0, ot = 0;
                                            bq[ot++] = static_cast<uint8_t>(r);
                                            seen |= static_cast<uint16_t>(1u << r);
                                            while (oh < ot) {
                                                int u = bq[oh++];
                                                for (const auto& g : q_gens) {
                                                    int w = g[u];
                                                    if (!(seen & (1u << w))) {
                                                        seen |= static_cast<uint16_t>(1u << w);
                                                        bq[ot++] = static_cast<uint8_t>(w);
                                                    }
                                                }
                                            }
                                            CanonMat mat_r = min_canon_matrix(q, individualize(q, pi1, 0, r));
                                            if (mat_r < mat_k) {
                                                rejected = true;
                                                break;
                                            }
                                        }
                                        if (rejected) continue;
                                    }
                                }
                            }
                        }
                    }
                }
            }

            // Accepted canonical child Q of size k + 1
            if (!have_aut) {
                if (aut_order % orb_size != 0) res.internal_consistency_ok = false;
                q_aut_order = aut_order / orb_size;
                if (!is_leaf_step) {
                    q_gens.clear();
                    if (q_aut_order > 1) {
                        ensure_q();
                        Partition pi_init = make_unit_partition(q);
                        uint64_t check_ord = find_aut(q, pi_init, q_gens);
                        if (check_ord != q_aut_order) res.internal_consistency_ok = false;
                    }
                }
            }

            if (is_leaf_step) {
                uint64_t e_q = 0;
                if (use_sos) {
                    e_q = sos[D];
                } else {
                    for (size_t j = d_idx; j < num_ideals; ++j) {
                        if ((ideals[j] & D) == D) e_q += prod_arr[j];
                    }
                }
                record_poset(k + 1, q_built ? &q : nullptr, p, D, e_q, q_aut_order);
            } else {
                ensure_q();
                auto& next_ideals = ideals_buf[k + 1];
                auto& next_dp = dp_down_buf[k + 1];
                next_ideals.clear();
                next_ideals.reserve(num_ideals * 2);
                for (size_t i = 0; i < num_ideals; ++i) {
                    uint16_t s = ideals[i];
                    next_ideals.push_back(s);
                    next_dp[s] = dp_down[s];
                }
                uint16_t bit_k = static_cast<uint16_t>(1u << k);
                for (size_t j = d_idx; j < num_ideals; ++j) {
                    uint16_t s = ideals[j];
                    if ((s & D) != D) continue;
                    uint16_t ns = static_cast<uint16_t>(s | bit_k);
                    next_ideals.push_back(ns);
                    uint64_t ways = dp_down[s];
                    uint16_t rem = static_cast<uint16_t>(s & ~D);
                    while (rem) {
                        int u = ctz(rem);
                        rem &= static_cast<uint16_t>(rem - 1);
                        if ((p.up[u] & s) == 0) {
                            ways += next_dp[ns ^ (1u << u)];
                        }
                    }
                    next_dp[ns] = ways;
                }
                uint64_t e_q = next_dp[(1u << (k + 1)) - 1];
                record_poset(k + 1, &q, p, D, e_q, q_aut_order);
                dfs(k + 1, q, q_aut_order, q_gens);
            }
        }
    }

    void run() {
        Poset p1 = make_point();
        ideals_buf[1] = {0, 1};
        dp_down_buf[1][0] = 1;
        dp_down_buf[1][1] = 1;
        record_poset(1, &p1, p1, 0, 1, 1);
        std::vector<Perm> empty_gens;
        dfs(1, p1, 1, empty_gens);
    }
};

// Exact arbitrary-precision non-negative integer for Theorem 2 finite checks (n <= 200)
struct BigInt {
    static constexpr uint32_t BASE = 1000000000u;
    std::vector<uint32_t> d;

    BigInt(uint64_t v = 0) {
        while (v > 0) {
            d.push_back(static_cast<uint32_t>(v % BASE));
            v /= BASE;
        }
    }
    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
    }
    bool is_zero() const { return d.empty(); }

    static int cmp(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (int i = static_cast<int>(a.d.size()) - 1; i >= 0; --i) {
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        }
        return 0;
    }
    bool operator<(const BigInt& o) const { return cmp(*this, o) < 0; }
    bool operator>(const BigInt& o) const { return cmp(*this, o) > 0; }
    bool operator==(const BigInt& o) const { return cmp(*this, o) == 0; }
    bool operator!=(const BigInt& o) const { return cmp(*this, o) != 0; }

    BigInt operator+(const BigInt& o) const {
        BigInt r;
        size_t n = std::max(d.size(), o.d.size());
        r.d.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t cur = carry;
            if (i < d.size()) cur += d[i];
            if (i < o.d.size()) cur += o.d[i];
            r.d[i] = static_cast<uint32_t>(cur % BASE);
            carry = cur / BASE;
        }
        if (carry) r.d.push_back(static_cast<uint32_t>(carry));
        return r;
    }

    BigInt operator*(const BigInt& o) const {
        if (is_zero() || o.is_zero()) return BigInt(0);
        BigInt r;
        r.d.assign(d.size() + o.d.size(), 0);
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t carry = 0;
            uint64_t ai = d[i];
            for (size_t j = 0; j < o.d.size(); ++j) {
                uint64_t cur = r.d[i + j] + ai * o.d[j] + carry;
                r.d[i + j] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
            }
            size_t pos = i + o.d.size();
            while (carry > 0) {
                uint64_t cur = r.d[pos] + carry;
                r.d[pos] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
                ++pos;
            }
        }
        r.trim();
        return r;
    }

    BigInt div_exact_small(uint32_t k, bool& exact) const {
        BigInt r;
        r.d.resize(d.size(), 0);
        uint64_t rem = 0;
        for (int i = static_cast<int>(d.size()) - 1; i >= 0; --i) {
            uint64_t cur = rem * BASE + d[i];
            r.d[i] = static_cast<uint32_t>(cur / k);
            rem = cur % k;
        }
        exact = (rem == 0);
        r.trim();
        return r;
    }

    std::string to_string() const {
        if (d.empty()) return "0";
        std::string s = std::to_string(d.back());
        for (int i = static_cast<int>(d.size()) - 2; i >= 0; --i) {
            std::string part = std::to_string(d[i]);
            if (part.size() < 9) s.append(9 - part.size(), '0');
            s += part;
        }
        return s;
    }
};

static bool match_poset_multiset_up_to_iso(const std::vector<Poset>& found,
                                           const std::vector<Poset>& expected) {
    if (found.size() != expected.size()) return false;
    std::vector<bool> used(expected.size(), false);
    for (const auto& f : found) {
        bool matched = false;
        for (size_t j = 0; j < expected.size(); ++j) {
            if (!used[j] && are_isomorphic(f, expected[j])) {
                used[j] = true;
                matched = true;
                break;
            }
        }
        if (!matched) return false;
    }
    return true;
}

struct ClaimSpec {
    std::array<uint64_t, MAX_N + 1> expected_counts{};
    std::array<uint64_t, MAX_N + 1> expected_g{};
    std::array<uint64_t, MAX_N + 1> expected_fence_max{};
    std::array<bool, MAX_N + 1> expected_fence_attains{};
    std::vector<Poset> expected_max_8;
    std::vector<Poset> expected_max_10;
    std::vector<Poset> expected_max_11;
};

static bool verify_theorem1_claim(const SearchResults& res,
                                  const ClaimSpec& spec,
                                  std::string& detail_out) {
    std::ostringstream oss;
    bool ok = true;
    if (!res.internal_consistency_ok) {
        ok = false;
        oss << "internal_consistency_failed; ";
    }
    if (res.non_integral_count != 0) {
        ok = false;
        oss << "non_integral=" << res.non_integral_count << "; ";
    }
    for (int n = 1; n <= MAX_N; ++n) {
        if (res.poset_count[n] != spec.expected_counts[n]) {
            ok = false;
            oss << "count(" << n << ")=" << res.poset_count[n]
                << "!=expected(" << spec.expected_counts[n] << "); ";
        }
        if (res.best_f[n] != spec.expected_g[n]) {
            ok = false;
            oss << "g(" << n << ")=" << res.best_f[n]
                << "!=expected(" << spec.expected_g[n] << "); ";
        }
        if (res.best_fence_f[n] != spec.expected_fence_max[n]) {
            ok = false;
            oss << "F(" << n << ")=" << res.best_fence_f[n]
                << "!=expected(" << spec.expected_fence_max[n] << "); ";
        }
        bool attains = (res.best_fence_f[n] == res.best_f[n]);
        if (attains != spec.expected_fence_attains[n]) {
            ok = false;
            oss << "fence_attains(" << n << ")=" << attains
                << "!=expected(" << spec.expected_fence_attains[n] << "); ";
        }
    }
    if (!match_poset_multiset_up_to_iso(res.maximisers[8], spec.expected_max_8)) {
        ok = false;
        oss << "maximisers(8)_mismatch(found=" << res.maximisers[8].size() << "); ";
    }
    if (!match_poset_multiset_up_to_iso(res.maximisers[10], spec.expected_max_10)) {
        ok = false;
        oss << "maximisers(10)_mismatch(found=" << res.maximisers[10].size() << "); ";
    }
    if (!match_poset_multiset_up_to_iso(res.maximisers[11], spec.expected_max_11)) {
        ok = false;
        oss << "maximisers(11)_mismatch(found=" << res.maximisers[11].size() << "); ";
    }
    detail_out = oss.str();
    return ok;
}

static int compute_J(int n) {
    int j = 1;
    while ((1 << j) + j - 1 < n) ++j;
    return j;
}

} // namespace

int main() {
    auto t0 = std::chrono::steady_clock::now();

    // 1. Independently check Q, R, and fences Z_m (m <= 11) directly from definitions
    Poset pt = make_point();
    Poset Z2 = make_fence(2);
    Poset Q = make_Q();
    Poset Qstar = dual_poset(Q);
    Poset R = make_R();

    uint64_t eQ = compute_e_direct(Q);
    uint64_t autQ = compute_aut_order_direct(Q);
    uint64_t eR = compute_e_direct(R);
    uint64_t autR = compute_aut_order_direct(R);
    bool qr_counts_ok = (eQ == 298 && autQ == 1 && eR == 1613 && autR == 1 &&
                         !is_fence_union(Q) && !is_fence_union(R) &&
                         !are_isomorphic(Q, Qstar) && are_isomorphic(R, dual_poset(R)));

    // 2. Exhaustive enumeration of all unlabeled posets for 1 <= n <= 11
    SearchEngine engine;
    engine.run();

    auto t1 = std::chrono::steady_clock::now();
    double search_sec = std::chrono::duration<double>(t1 - t0).count();

    std::cout << "Exhaustive search n<=11 finished in " << search_sec << " s\n";
    for (int n = 1; n <= MAX_N; ++n) {
        std::cout << "n=" << n
                  << " count=" << engine.res.poset_count[n]
                  << " g(n)=" << engine.res.best_f[n]
                  << " best_fence=" << engine.res.best_fence_f[n]
                  << " num_max=" << engine.res.maximisers[n].size() << "\n";
    }

    // 3. Build Theorem 1 specification directly from the paper
    ClaimSpec thm1_spec;
    thm1_spec.expected_counts = {0, 1, 2, 5, 16, 63, 318, 2045, 16999, 183231, 2567284, 46749427};
    thm1_spec.expected_g      = {0, 1, 1, 3, 6, 25, 75, 525, 2384, 15372, 107280, 798435};
    thm1_spec.expected_fence_max = {0, 1, 1, 3, 6, 25, 75, 525, 2100, 15372, 76860, 704550};
    thm1_spec.expected_fence_attains = {false, true, true, true, true, true, true, true, false, true, false, false};

    thm1_spec.expected_max_8 = {disjoint_union(Q, pt), disjoint_union(Qstar, pt)};
    thm1_spec.expected_max_10 = {
        disjoint_union(disjoint_union(Q, Z2), pt),
        disjoint_union(disjoint_union(Qstar, Z2), pt)
    };
    thm1_spec.expected_max_11 = {disjoint_union(disjoint_union(R, Z2), pt)};

    std::string thm1_detail;
    bool thm1_ok = qr_counts_ok && verify_theorem1_claim(engine.res, thm1_spec, thm1_detail);

    // 4. Independent exact verification of Theorem 2's finite computational ranges
    //    (Euler zigzag numbers E_m, exact F(n) for n <= 180 via eq. (1),
    //     Q/R beating F(n) for n = 12 and 14 <= n <= 57,
    //     Graham bound (n-J(n))! > F(n) for 58 <= n <= 180,
    //     and eq. (3) for 181 <= n <= 199, failing at n = 180)
    constexpr int MAX_F = 180;
    constexpr int MAX_EQ3 = 199;

    // Entringer / Boustrophedon triangle for Euler zigzag numbers E_0 .. E_180
    std::vector<BigInt> E(MAX_F + 1);
    {
        std::vector<BigInt> prev = {BigInt(1)};
        E[0] = BigInt(1);
        for (int m = 1; m <= MAX_F; ++m) {
            std::vector<BigInt> cur(m + 1);
            cur[0] = BigInt(0);
            for (int k = 1; k <= m; ++k) {
                cur[k] = cur[k - 1] + prev[m - k];
            }
            E[m] = cur[m];
            prev.swap(cur);
        }
    }

    // Verify e(Z_m) == E_m and #Aut(Z_m) directly for 1 <= m <= 11
    bool fence_formula_ok = true;
    for (int m = 1; m <= MAX_N; ++m) {
        Poset zm = make_fence(m);
        uint64_t e_zm = compute_e_direct(zm);
        uint64_t aut_zm = compute_aut_order_direct(zm);
        uint64_t exp_aut = (m >= 3 && (m % 2 == 1)) ? 2 : 1;
        if (BigInt(e_zm) != E[m] || aut_zm != exp_aut || !is_fence_union(zm)) {
            fence_formula_ok = false;
        }
    }

    // Pascal's triangle for binomial coefficients up to MAX_F
    std::vector<std::vector<BigInt>> binom(MAX_F + 1);
    for (int n = 0; n <= MAX_F; ++n) {
        binom[n].resize(n + 1);
        binom[n][0] = BigInt(1);
        binom[n][n] = BigInt(1);
        for (int k = 1; k < n; ++k) {
            binom[n][k] = binom[n - 1][k - 1] + binom[n - 1][k];
        }
    }

    // Exact knapsack DP for F(0..MAX_F) with zero divisions
    std::vector<BigInt> F(MAX_F + 1, BigInt(0));
    F[0] = BigInt(1);
    bool exact_div_ok = true;

    struct CompType {
        int m;
        BigInt w; // E_m / #Aut(C)
    };
    std::vector<CompType> types;
    types.push_back({1, E[1]});
    for (int m = 2; m <= MAX_F; ++m) {
        if (m % 2 == 0) {
            types.push_back({m, E[m]});
        } else {
            bool ex = false;
            BigInt half = E[m].div_exact_small(2, ex);
            if (!ex) exact_div_ok = false;
            types.push_back({m, half}); // Z_m
            types.push_back({m, half}); // Z_m*
        }
    }

    for (const auto& ct : types) {
        int m = ct.m;
        int max_c = MAX_F / m;
        std::vector<BigInt> factor(max_c + 1);
        factor[1] = ct.w;
        for (int c = 2; c <= max_c; ++c) {
            factor[c] = factor[c - 1] * binom[c * m - 1][m - 1] * ct.w;
        }
        std::vector<BigInt> next_F = F;
        for (int s = m; s <= MAX_F; ++s) {
            for (int c = 1; c * m <= s; ++c) {
                if (F[s - c * m].is_zero()) continue;
                BigInt cand = F[s - c * m] * binom[s][c * m] * factor[c];
                if (cand > next_F[s]) {
                    next_F[s] = std::move(cand);
                }
            }
        }
        F.swap(next_F);
    }

    bool thm2_ok = fence_formula_ok && exact_div_ok;
    for (int n = 1; n <= MAX_N; ++n) {
        if (F[n] != BigInt(engine.res.best_fence_f[n])) thm2_ok = false;
    }
    if (F[12] != BigInt(4227300ULL)) thm2_ok = false;
    if (F[13] != BigInt(54954900ULL)) thm2_ok = false;

    // Small range: n = 12 and 14 <= n <= 57
    for (int n = 12; n <= 57; ++n) {
        BigInt q_beat = binom[n][7] * BigInt(eQ) * F[n - 7];
        BigInt r_beat = binom[n][8] * BigInt(eR) * F[n - 8];
        BigInt best_qr = (q_beat > r_beat) ? q_beat : r_beat;
        if (n == 13) {
            if (!(best_qr < F[13])) thm2_ok = false;
        } else {
            if (!(best_qr > F[n])) thm2_ok = false;
        }
    }

    // Factorials up to MAX_F
    std::vector<BigInt> fact(MAX_F + 1, BigInt(1));
    for (int n = 1; n <= MAX_F; ++n) fact[n] = fact[n - 1] * BigInt(static_cast<uint64_t>(n));

    // Middle range: 58 <= n <= 180
    for (int n = 58; n <= 180; ++n) {
        int j = compute_J(n);
        if (!(fact[n - j] > F[n])) thm2_ok = false;
    }

    // Eq. (3) check: (n! / (n - J(n))!)^3 < 2^(n-1) for 181 <= n <= 199, and fails at 180
    BigInt pow2(1);
    for (int k = 1; k < 180; ++k) pow2 = pow2 + pow2; // pow2 = 2^179
    for (int n = 180; n <= MAX_EQ3; ++n) {
        int j = compute_J(n);
        BigInt ratio(1);
        for (int t = n - j + 1; t <= n; ++t) {
            ratio = ratio * BigInt(static_cast<uint64_t>(t));
        }
        BigInt lhs = ratio * ratio * ratio;
        if (n == 180) {
            if (lhs < pow2) thm2_ok = false; // Paper asserts eq. (3) fails at n = 180
        } else {
            if (!(lhs < pow2)) thm2_ok = false;
        }
        pow2 = pow2 + pow2;
    }

    // 5. NEGATIVE CONTROLS (run the EXACT same verify_theorem1_claim checker on corrupted inputs)
    // Control A: shifted claim asserting fence unions win at n = 8 (g(8) = 2100)
    ClaimSpec ctrl_shifted = thm1_spec;
    ctrl_shifted.expected_g[8] = 2100;
    ctrl_shifted.expected_fence_attains[8] = true;
    std::string ctrl_a_detail;
    bool ctrl_a_accepted = verify_theorem1_claim(engine.res, ctrl_shifted, ctrl_a_detail);

    // Control B: corrupted poset Q_bad (adding extra relation a < d to Q) as claimed n = 8 maximiser
    Poset Q_bad = Q;
    Q_bad.down[3] |= static_cast<uint16_t>(1u << 0);
    transitive_close(Q_bad);
    ClaimSpec ctrl_corrupt = thm1_spec;
    ctrl_corrupt.expected_max_8 = {disjoint_union(Q_bad, pt), disjoint_union(dual_poset(Q_bad), pt)};
    std::string ctrl_b_detail;
    bool ctrl_b_accepted = verify_theorem1_claim(engine.res, ctrl_corrupt, ctrl_b_detail);

    bool controls_rejected = (!ctrl_a_accepted && !ctrl_b_accepted);

    auto t2 = std::chrono::steady_clock::now();
    double total_sec = std::chrono::duration<double>(t2 - t0).count();

    std::cout << "Q: e=" << eQ << " aut=" << autQ
              << "; R: e=" << eR << " aut=" << autR
              << "; F(12)=" << F[12].to_string()
              << "; F(13)=" << F[13].to_string()
              << "; thm1_ok=" << thm1_ok
              << "; thm2_finite_ok=" << thm2_ok
              << "; controls_rejected=" << controls_rejected
              << "; total_sec=" << total_sec << "\n";
    if (!thm1_detail.empty()) std::cout << "thm1_mismatches: " << thm1_detail << "\n";
    std::cout << "ctrl_a_rejection: " << ctrl_a_detail << "\n";
    std::cout << "ctrl_b_rejection: " << ctrl_b_detail << "\n";

    std::string result_str = (thm1_ok && thm2_ok && controls_rejected) ? "HOLDS" : "FAILS";
    std::string control_str = controls_rejected ? "REJECTED" : "ACCEPTED";

    std::ostringstream nums;
    nums << "g(1..11)=[";
    for (int n = 1; n <= MAX_N; ++n) {
        if (n > 1) nums << ",";
        nums << engine.res.best_f[n];
    }
    nums << "], best_fence(8,10,11)=["
         << engine.res.best_fence_f[8] << ","
         << engine.res.best_fence_f[10] << ","
         << engine.res.best_fence_f[11] << "], count(11)="
         << engine.res.poset_count[11] << ", e(Q)=" << eQ
         << ", e(R)=" << eR << ", F(12)=" << F[12].to_string()
         << ", F(13)=" << F[13].to_string()
         << ", non_integral=" << engine.res.non_integral_count;

    std::cout << "{\"result\": \"" << result_str << "\", "
              << "\"checked\": \"Exhaustive unlabeled poset enumeration 1<=n<=11 (49,519,491 posets), integrality of e(P)/#Aut(P), g(n), best fence unions, and all maximisers up to isomorphism for n<=11; plus exact e(Z_m)=E_m (m<=11), exact F(n) (n<=180), Q/R bounds (n=12, 14<=n<=57), Graham bound (58<=n<=180), and eq. (3) (180<=n<=199)\", "
              << "\"not_checked\": \"Analytic asymptotic proof of eq. (3) for n>=200 and Remark 1 partial search at n=13\", "
              << "\"control\": \"" << control_str << "\", "
              << "\"numbers\": \"" << nums.str() << "\"}\n";

    return (result_str == "HOLDS") ? 0 : 1;
}
