// Independent C++20 verification of the finite computational and algebraic core of
// Theorem 2 (local product symmetry classification for genuine ((7,25,2))_2 codes)
// from the definitions in Xiang (v2.0.0), Sections 5-7.
// Uses exact integer and exact (1/2)*Z[sqrt(2)] arithmetic throughout.
//
// Scope & referee notes:
// - Verifies all finite integer sieves (Table 1 / Cert. 5.4, Section 6.2 order-6,
//   Table 2 order-8, Lemma 7.2 diagonal involutions) and all finite algebraic/matrix
//   identities (Lemmas 5.3-5.4, F_3^7 Sylow-3 bound, finite steps of Lemma 6.1,
//   Propositions 6.2-6.3, finite steps of Proposition 7.1, and exact SO(3)->Clifford
//   subgroup embeddings in Q(sqrt(2))).
// - Because the continuous operator-algebraic derivations in Lemma 6.1 (13+12 split),
//   Proposition 7.1 (operator-norm purity forcing), and the classification of finite
//   subgroups of SO(3) are analytical, post-parity filtering in order-6/8 is explicitly
//   marked conditional on Lemma 6.1, and the program outputs result="PART" when all
//   finite checks succeed (or "FAILS" if any finite check fails).
// - Reconciles the q=16 Table 1 Stage-(i) pre-filter discrepancy (our sound pointwise
//   real-s Stage-(i) gives 713 tuples / 401 classes vs Table 1's 717 / 404 due to
//   non-unimodal sparse high-gap tuples such as 0168888 where f(s)<25 on [-R,R] while
//   f(+-5)=26>=25 just outside [-R,R]) by additionally running Stage (ii) and Stage (iii)
//   on ALL q=16 canonical classes passing the weaker superset check max_s f(s) >= 25,
//   confirming 0 final survivors unconditionally for q=16.
//
// Compile: g++ -O2 -std=c++20 -o verify_thm2 verify_thm2.cpp

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using Tuple7 = std::array<int, 7>;
using Profile = std::vector<int>;

static inline int popcnt64(uint64_t x) { return std::popcount(x); }

// Precomputed closed halfspaces {x in {0,1}^7 : H_b(x) <= 0} and {H_b(x) >= 0}
// for all b in [-2,2]^7 with 1 <= ||b||^2 <= 11 and first nonzero entry > 0.
struct HalfspaceMask {
    uint64_t le_lo, le_hi;
    uint64_t ge_lo, ge_hi;
    uint8_t norm2;
};

static std::vector<HalfspaceMask> g_halfspaces;

static void init_halfspaces() {
    g_halfspaces.clear();
    g_halfspaces.reserve(12000);
    int b[7];
    auto rec = [&](auto&& self, int pos, int n2, int first_nz) -> void {
        if (pos == 7) {
            if (n2 == 0 || first_nz < 0) return;
            int hb[128];
            hb[0] = -(b[0] + b[1] + b[2] + b[3] + b[4] + b[5] + b[6]);
            for (int bit = 0; bit < 7; ++bit) {
                int step = 1 << bit;
                int delta = 2 * b[bit];
                for (int m = 0; m < step; ++m) hb[m + step] = hb[m] + delta;
            }
            uint64_t le_lo = 0, le_hi = 0, ge_lo = 0, ge_hi = 0;
            for (int x = 0; x < 64; ++x) {
                if (hb[x] <= 0) le_lo |= (1ULL << x);
                if (hb[x] >= 0) ge_lo |= (1ULL << x);
            }
            for (int x = 64; x < 128; ++x) {
                if (hb[x] <= 0) le_hi |= (1ULL << (x - 64));
                if (hb[x] >= 0) ge_hi |= (1ULL << (x - 64));
            }
            g_halfspaces.push_back({le_lo, le_hi, ge_lo, ge_hi, (uint8_t)n2});
            return;
        }
        for (int v = -2; v <= 2; ++v) {
            int nn2 = n2 + v * v;
            if (nn2 > 11) continue;
            int fnz = (first_nz != 0) ? first_nz : v;
            if (fnz < 0) continue;
            b[pos] = v;
            self(self, pos + 1, nn2, fnz);
        }
    };
    rec(rec, 0, 0, 0);
}

static std::string tuple_str(const Tuple7& a) {
    std::string s;
    for (int x : a) s += std::to_string(x);
    return s;
}

static Tuple7 canonicalize_tuple(int q, const Tuple7& a) {
    Tuple7 best = a;
    std::sort(best.begin(), best.end());
    for (int u = 1; u <= q / 2; ++u) {
        if (std::gcd(u, q) != 1) continue;
        Tuple7 cur;
        for (int i = 0; i < 7; ++i) {
            int r = (u * a[i]) % q;
            cur[i] = std::min(r, q - r);
        }
        std::sort(cur.begin(), cur.end());
        if (cur < best) best = cur;
    }
    return best;
}

// Exact sound pointwise Stage (i) check for a single nonnegative vector b (folded into
// [0, q/2] from u*a mod q). Returns true iff there exists ANY real s in
// [-sqrt(A1_num/A1_den * B2), +sqrt(A1_num/A1_den * B2)] with total capacity >= K.
// If ignore_radius == true, tests the strictly weaker condition max_{s in R} f(s) >= K
// (used as a superset check for q=16 reconciliation).
static bool pass_stage1_from_cnt(int q, int B0, int B2, int div_shift,
                                 const uint8_t* cnt, int K,
                                 int64_t A1_num, int64_t A1_den,
                                 bool ignore_radius = false) {
    uint8_t tot[80];
    uint8_t cap_lim[80];
    uint8_t le[80];
    uint8_t ge[80];
    std::memset(tot, 0, q);
    for (int k = 0, t = 0; k <= B0; ++k) {
        uint8_t c = cnt[k];
        if (c) tot[t] += c;
        if (++t == q) t = 0;
    }
    int max_possible = 0;
    for (int t = 0; t < q; ++t) {
        cap_lim[t] = (uint8_t)(tot[t] >> div_shift);
        max_possible += cap_lim[t];
        le[t] = 0;
        ge[t] = tot[t];
    }
    if (max_possible < K) return false;

    const int64_t rhs = A1_num * (int64_t)B2;
    int cur_open = 0;
    for (int k = 0, t = 0; k <= B0; ++k) {
        uint8_t c = cnt[k];
        int64_t s_int = 2 * k - B0;
        // 1) Integer point s = 2k - B0
        if (ignore_radius || (A1_den * s_int * s_int <= rhs)) {
            int sum_at = cur_open;
            if (c) {
                int old_v = std::min({cap_lim[t], le[t], ge[t]});
                int new_v = std::min({(int)cap_lim[t], (int)le[t] + (int)c, (int)ge[t]});
                sum_at = cur_open - old_v + new_v;
            }
            if (sum_at >= K) return true;
        }
        // 2) Advance across k to open interval (2k - B0, 2k + 2 - B0)
        if (c) {
            int old_v = std::min({cap_lim[t], le[t], ge[t]});
            le[t] = (uint8_t)(le[t] + c);
            ge[t] = (uint8_t)(ge[t] - c);
            int new_v = std::min({cap_lim[t], le[t], ge[t]});
            cur_open += (new_v - old_v);
        }
        if (k < B0 && cur_open >= K) {
            if (ignore_radius) return true;
            int64_t lo_e = s_int;
            int64_t hi_e = s_int + 2;
            bool lo_ok = (lo_e <= 0) || (A1_den * lo_e * lo_e < rhs);
            bool hi_ok = (hi_e >= 0) || (A1_den * hi_e * hi_e < rhs);
            if (lo_ok && hi_ok) return true;
        }
        if (++t == q) t = 0;
    }
    return false;
}

static bool pass_stage1_single_u(int q, const Tuple7& a, int u, int K,
                                 int64_t A1_num, int64_t A1_den,
                                 bool ignore_radius = false) {
    int b[7];
    int B0 = 0, B2 = 0;
    int div_shift = 1;
    for (int i = 0; i < 7; ++i) {
        int r = (u * a[i]) % q;
        b[i] = std::min(r, q - r);
        if (b[i] == 0) div_shift = 2;
        B0 += b[i];
        B2 += b[i] * b[i];
    }
    uint16_t sums[128];
    sums[0] = 0;
    for (int bit = 0; bit < 7; ++bit) {
        int step = 1 << bit;
        uint16_t bi = (uint16_t)b[bit];
        for (int m = 0; m < step; ++m) sums[m + step] = (uint16_t)(sums[m] + bi);
    }
    uint8_t cnt[260];
    std::memset(cnt, 0, B0 + 1);
    for (int x = 0; x < 128; ++x) cnt[sums[x]]++;
    return pass_stage1_from_cnt(q, B0, B2, div_shift, cnt, K, A1_num, A1_den, ignore_radius);
}

static bool pass_stage1_all_units(int q, const Tuple7& a, int K,
                                  int64_t A1_num, int64_t A1_den,
                                  bool skip_u1 = false,
                                  bool ignore_radius = false) {
    for (int u = (skip_u1 ? 2 : 1); u <= q / 2; ++u) {
        if (std::gcd(u, q) != 1) continue;
        if (!pass_stage1_single_u(q, a, u, K, A1_num, A1_den, ignore_radius)) return false;
    }
    return true;
}

// Stage (ii): exact rank-profile enumeration subject to capacity (Lemma 5.1),
// closed halfspace counts for ||b||^2 < A1_den/A1_num, and edge bounds (5.3).
static std::vector<Profile> enumerate_stage2(int q, const Tuple7& a, int K,
                                             int64_t A1_num, int64_t A1_den) {
    std::vector<Profile> result;
    uint64_t f_lo[80] = {0}, f_hi[80] = {0};
    int f_sz[80] = {0};
    int div_shift = 1;
    for (int i = 0; i < 7; ++i)
        if (a[i] == 0) div_shift = 2;

    for (int x = 0; x < 128; ++x) {
        int ch = 0;
        for (int i = 0; i < 7; ++i)
            if ((x >> i) & 1) ch += a[i];
        int t = ch % q;
        f_sz[t]++;
        if (x < 64) f_lo[t] |= (1ULL << x);
        else f_hi[t] |= (1ULL << (x - 64));
    }

    int max_norm2 = (int)((A1_den - 1) / A1_num);
    int ub[80];
    for (int t = 0; t < q; ++t) {
        int best = f_sz[t] >> div_shift;
        if (best > 0) {
            uint64_t flo = f_lo[t], fhi = f_hi[t];
            for (const auto& hm : g_halfspaces) {
                if (hm.norm2 > max_norm2) continue;
                int c1 = popcnt64(flo & hm.le_lo) + popcnt64(fhi & hm.le_hi);
                if (c1 < best) {
                    best = c1;
                    if (best == 0) break;
                }
                int c2 = popcnt64(flo & hm.ge_lo) + popcnt64(fhi & hm.ge_hi);
                if (c2 < best) {
                    best = c2;
                    if (best == 0) break;
                }
            }
        }
        ub[t] = best;
    }

    // Edge bounds (5.3): d_t + d_{(t + a_i) % q} <= #{x in F_t : x_i = 0}
    int edge_cap[80][80];
    for (int u = 0; u < q; ++u)
        for (int v = 0; v < q; ++v) edge_cap[u][v] = 1000;

    for (int i = 0; i < 7; ++i) {
        if (a[i] == 0) continue;
        int cnt0[80] = {0};
        for (int x = 0; x < 128; ++x) {
            if ((x >> i) & 1) continue;
            int ch = 0;
            for (int j = 0; j < 7; ++j)
                if ((x >> j) & 1) ch += a[j];
            cnt0[ch % q]++;
        }
        for (int t = 0; t < q; ++t) {
            int u = t;
            int v = (t + a[i]) % q;
            int ec = cnt0[t];
            if (ec < edge_cap[u][v]) {
                edge_cap[u][v] = ec;
                edge_cap[v][u] = ec;
            }
            if (ec < ub[u]) ub[u] = ec;
            if (ec < ub[v]) ub[v] = ec;
        }
    }

    int init_sum = 0;
    for (int t = 0; t < q; ++t) init_sum += ub[t];
    if (init_sum < K) return result;

    struct Edge { int u, v, cap; };
    std::vector<Edge> pair_list;
    std::vector<std::vector<std::pair<int, int>>> adj(q);
    for (int u = 0; u < q; ++u) {
        for (int v = u + 1; v < q; ++v) {
            if (edge_cap[u][v] < ub[u] + ub[v]) {
                pair_list.push_back({u, v, edge_cap[u][v]});
                adj[u].push_back({v, edge_cap[u][v]});
                adj[v].push_back({u, edge_cap[u][v]});
            }
        }
    }

    std::vector<int> order(q);
    std::iota(order.begin(), order.end(), 0);
    std::sort(order.begin(), order.end(), [&](int u, int v) {
        if (ub[u] != ub[v]) return ub[u] < ub[v];
        if (adj[u].size() != adj[v].size()) return adj[u].size() > adj[v].size();
        return u < v;
    });

    int cur_ub[80];
    bool assigned[80] = {false};
    int d[80] = {0};
    for (int t = 0; t < q; ++t) cur_ub[t] = ub[t];

    auto dfs = [&](auto&& self, int idx, int rem_K) -> void {
        if (idx == q) {
            if (rem_K == 0) result.emplace_back(d, d + q);
            return;
        }
        int sum_ub = 0;
        for (int j = idx; j < q; ++j) sum_ub += cur_ub[order[j]];
        if (sum_ub < rem_K) return;

        if (idx < q - 2 && !pair_list.empty()) {
            bool used[80] = {false};
            int tight_sum = sum_ub;
            for (const auto& e : pair_list) {
                if (!assigned[e.u] && !assigned[e.v] && !used[e.u] && !used[e.v]) {
                    int excess = cur_ub[e.u] + cur_ub[e.v] - e.cap;
                    if (excess > 0) {
                        tight_sum -= excess;
                        used[e.u] = used[e.v] = true;
                        if (tight_sum < rem_K) return;
                    }
                }
            }
        }

        int u = order[idx];
        int rem_without_u = sum_ub - cur_ub[u];
        int lo = std::max(0, rem_K - rem_without_u);
        int hi = std::min(cur_ub[u], rem_K);

        int saved_ub[80];
        std::memcpy(saved_ub, cur_ub, sizeof(int) * q);
        assigned[u] = true;

        for (int val = lo; val <= hi; ++val) {
            d[u] = val;
            bool ok = true;
            for (const auto& [v, cap] : adj[u]) {
                if (!assigned[v]) {
                    int n_ub = std::min(saved_ub[v], cap - val);
                    if (n_ub < 0) { ok = false; break; }
                    cur_ub[v] = n_ub;
                }
            }
            if (ok) self(self, idx + 1, rem_K - val);
            for (const auto& [v, cap] : adj[u])
                if (!assigned[v]) cur_ub[v] = saved_ub[v];
        }
        assigned[u] = false;
    };

    dfs(dfs, 0, K);
    return result;
}

static bool is_canon_b(const int b[7], const int cls_start[7],
                       const int cls_len[7], int G) {
    for (int g = 0; g < G; ++g) {
        int s = cls_start[g], len = cls_len[g];
        for (int j = 0; j < len; ++j) {
            int x = b[s + j];
            int y = -b[s + len - 1 - j];
            if (x < y) return true;
            if (x > y) return false;
        }
    }
    return true;
}

// Stage (iii): common-mean intersection over b in [-3,3]^7 averaged across
// equal-exponent classes g of size m_g with class sums s_g, enforcing
// A1_den * max(0, l, -u)^2 <= A1_num * sum_g (s_g^2 / m_g).
static std::vector<Profile> filter_stage3(int q, const Tuple7& a,
                                          std::vector<Profile> profiles,
                                          int64_t A1_num, int64_t A1_den) {
    if (profiles.empty()) return profiles;

    int cls_start[7], cls_len[7], G = 0;
    for (int i = 0; i < 7; ) {
        int j = i;
        while (j < 7 && a[j] == a[i]) ++j;
        cls_start[G] = i;
        cls_len[G] = j - i;
        ++G;
        i = j;
    }
    int64_t L = 1;
    for (int g = 0; g < G; ++g) L = std::lcm(L, (int64_t)cls_len[g]);
    int64_t w_g[7];
    for (int g = 0; g < G; ++g) w_g[g] = L / cls_len[g];

    std::vector<std::vector<uint8_t>> fibers(q);
    for (int x = 0; x < 128; ++x) {
        int ch = 0;
        for (int i = 0; i < 7; ++i)
            if ((x >> i) & 1) ch += a[i];
        fibers[ch % q].push_back((uint8_t)x);
    }

    int b[7];
    int8_t hb[128];
    int8_t sv[80][128];
    int sz[80];
    for (int t = 0; t < q; ++t) sz[t] = (int)fibers[t].size();

    for (int max_amp = 1; max_amp <= 3 && !profiles.empty(); ++max_amp) {
        auto gen_b = [&](auto&& self, int pos, int g_idx, int g_off, int cur_max) -> void {
            if (profiles.empty()) return;
            if (pos == 7) {
                if (cur_max != max_amp) return;
                if (!is_canon_b(b, cls_start, cls_len, G)) return;

                hb[0] = (int8_t)(-(b[0] + b[1] + b[2] + b[3] + b[4] + b[5] + b[6]));
                for (int bit = 0; bit < 7; ++bit) {
                    int step = 1 << bit;
                    int8_t delta = (int8_t)(2 * b[bit]);
                    for (int m = 0; m < step; ++m)
                        hb[m + step] = (int8_t)(hb[m] + delta);
                }

                for (int t = 0; t < q; ++t) {
                    int n = sz[t];
                    const auto& fib = fibers[t];
                    for (int i = 0; i < n; ++i) sv[t][i] = hb[fib[i]];
                    std::sort(sv[t], sv[t] + n);
                }

                int64_t rhs_sum = 0;
                for (int g = 0; g < G; ++g) {
                    int64_t sg = 0;
                    for (int j = 0; j < cls_len[g]; ++j) sg += b[cls_start[g] + j];
                    rhs_sum += sg * sg * w_g[g];
                }
                const int64_t rhs_bound = A1_num * rhs_sum;

                size_t keep = 0;
                for (size_t idx = 0; idx < profiles.size(); ++idx) {
                    const auto& p = profiles[idx];
                    int l = -100, u = 100;
                    for (int t = 0; t < q; ++t) {
                        int dt = p[t];
                        if (dt > 0) {
                            int lt = sv[t][dt - 1];
                            int ut = sv[t][sz[t] - dt];
                            if (lt > l) l = lt;
                            if (ut < u) u = ut;
                        }
                    }
                    bool ok = (l <= u);
                    if (ok) {
                        int64_t m = 0;
                        if (l > m) m = l;
                        if (-u > m) m = -u;
                        if (A1_den * L * m * m > rhs_bound) ok = false;
                    }
                    if (ok) {
                        if (keep != idx) profiles[keep] = std::move(profiles[idx]);
                        ++keep;
                    }
                }
                profiles.resize(keep);
                return;
            }
            int lo = (g_off == 0) ? -max_amp : b[pos - 1];
            int ng = g_idx, noff = g_off + 1;
            if (noff == cls_len[g_idx]) { ng = g_idx + 1; noff = 0; }
            for (int v = lo; v <= max_amp; ++v) {
                b[pos] = v;
                self(self, pos + 1, ng, noff, std::max(cur_max, std::abs(v)));
                if (profiles.empty()) return;
            }
        };
        gen_b(gen_b, 0, 0, 0, 0);
    }
    return profiles;
}

static int lemma_5_3_hmin(int q) {
    int64_t q2 = (int64_t)q * q;
    for (int h = 1; h <= 7; ++h) {
        int64_t lhs = q2 << (2 * (h + 1));
        int64_t rhs = 1;
        for (int k = 0; k < h + 2; ++k) rhs *= (h + 2);
        if (lhs <= rhs) return h;
    }
    return 8;
}

struct SieveStats {
    int64_t tuples = 0;
    int64_t interval_pass = 0;
    int64_t classes = 0;
    int64_t profiles = 0;
    int64_t final_count = 0;
    // Superset diagnostics for q=16 reconciliation:
    int64_t hull_pass = 0;
    int64_t hull_extra_classes = 0;
    int64_t hull_extra_profiles = 0;
    int64_t hull_extra_final = 0;
    std::map<int, int> support_counts;
};

static SieveStats run_prime_power_order(int q, int K, int64_t A1_num, int64_t A1_den,
                                        bool conditional_12 = false,
                                        bool verify_superset = false) {
    SieveStats st;
    int m = q / 2;
    int h_min = conditional_12 ? 6 : lemma_5_3_hmin(q);
    int max_zeros = 7 - h_min;

    Tuple7 a;
    uint16_t sbuf[7][64];
    sbuf[0][0] = 0;
    uint8_t cnt[260];
    std::set<Tuple7> canon_classes;
    std::set<Tuple7> hull_classes;

    auto rec = [&](auto&& self, int pos, int min_v, int zeros_left,
                   bool has_one, int B0, int B2) -> void {
        if (pos == 6) {
            int start_v = (zeros_left > 0) ? min_v : std::max(min_v, 1);
            int end_v = has_one ? m : 1;
            if (start_v > end_v) return;
            for (int v = start_v; v <= end_v; ++v) {
                a[6] = v;
                if (conditional_12) {
                    int not_div3 = 0, odd_cnt = 0;
                    for (int i = 0; i < 7; ++i) {
                        if (a[i] % 3 != 0) ++not_div3;
                        if (a[i] & 1) ++odd_cnt;
                    }
                    if (not_div3 < 6 || odd_cnt < 2) continue;
                }
                st.tuples++;
                int tot_B0 = B0 + v;
                int tot_B2 = B2 + v * v;
                int div_shift = (a[0] == 0) ? 2 : 1;
                std::memset(cnt, 0, tot_B0 + 1);
                for (int j = 0; j < 64; ++j) {
                    uint16_t sv = sbuf[6][j];
                    cnt[sv]++;
                    cnt[sv + v]++;
                }
                bool ok_pt = pass_stage1_from_cnt(q, tot_B0, tot_B2, div_shift, cnt, K,
                                                  A1_num, A1_den, false) &&
                             pass_stage1_all_units(q, a, K, A1_num, A1_den, true, false);
                if (ok_pt) {
                    st.interval_pass++;
                    canon_classes.insert(canonicalize_tuple(q, a));
                } else if (verify_superset) {
                    // Check strictly weaker superset (max_{s in R} f(s) >= K across all units)
                    bool ok_hull = pass_stage1_from_cnt(q, tot_B0, tot_B2, div_shift, cnt, K,
                                                        A1_num, A1_den, true) &&
                                   pass_stage1_all_units(q, a, K, A1_num, A1_den, true, true);
                    if (ok_hull) {
                        st.hull_pass++;
                        hull_classes.insert(canonicalize_tuple(q, a));
                    }
                }
            }
            return;
        }
        int start_v = (zeros_left > 0) ? min_v : std::max(min_v, 1);
        int step = 1 << pos;
        for (int v = start_v; v <= m; ++v) {
            if (!has_one && v > 1) break;
            a[pos] = v;
            for (int j = 0; j < step; ++j) {
                sbuf[pos + 1][j] = sbuf[pos][j];
                sbuf[pos + 1][j + step] = (uint16_t)(sbuf[pos][j] + v);
            }
            self(self, pos + 1, v, zeros_left - (v == 0), has_one || (v == 1),
                 B0 + v, B2 + v * v);
        }
    };
    rec(rec, 0, 0, max_zeros, false, 0, 0);

    st.classes = (int64_t)canon_classes.size();
    for (const auto& cls : canon_classes) {
        auto profs = enumerate_stage2(q, cls, K, A1_num, A1_den);
        st.profiles += (int64_t)profs.size();
        auto fin = filter_stage3(q, cls, std::move(profs), A1_num, A1_den);
        st.final_count += (int64_t)fin.size();
        if (!fin.empty()) {
            int supp = 0;
            for (int x : cls) if (x > 0) ++supp;
            st.support_counts[supp] += (int)fin.size();
        }
    }

    if (verify_superset) {
        for (const auto& cls : hull_classes) {
            if (canon_classes.count(cls)) continue;
            st.hull_extra_classes++;
            auto profs = enumerate_stage2(q, cls, K, A1_num, A1_den);
            st.hull_extra_profiles += (int64_t)profs.size();
            auto fin = filter_stage3(q, cls, std::move(profs), A1_num, A1_den);
            st.hull_extra_final += (int64_t)fin.size();
        }
    }
    return st;
}

struct SigResult {
    Tuple7 sig;
    std::vector<Profile> refined;
    std::vector<Profile> post_parity;
};

static std::vector<SigResult> run_order6_sieve(int K, int64_t A1_num, int64_t A1_den,
                                               int& total_sigs) {
    std::vector<Tuple7> sigs;
    Tuple7 a;
    auto rec = [&](auto&& self, int pos, int min_v) -> void {
        if (pos == 7) {
            int g = 6, odd = 0, nd3 = 0;
            for (int x : a) {
                g = std::gcd(g, x);
                if (x & 1) ++odd;
                if (x % 3 != 0) ++nd3;
            }
            if (g == 1 && odd >= 2 && nd3 >= 6) sigs.push_back(a);
            return;
        }
        for (int v = min_v; v <= 3; ++v) {
            a[pos] = v;
            self(self, pos + 1, v);
        }
    };
    rec(rec, 0, 0);
    total_sigs = (int)sigs.size();

    std::vector<SigResult> out;
    for (const auto& s : sigs) {
        if (!pass_stage1_all_units(6, s, K, A1_num, A1_den)) continue;
        auto profs = enumerate_stage2(6, s, K, A1_num, A1_den);
        auto ref = filter_stage3(6, s, std::move(profs), A1_num, A1_den);
        if (ref.empty()) continue;
        int odd_cnt = 0;
        for (int x : s) if (x & 1) ++odd_cnt;
        std::vector<Profile> pp;
        for (const auto& p : ref) {
            if (odd_cnt == 2) {
                int ev = p[0] + p[2] + p[4];
                // Conditional on Lemma 6.1 (13+12 two-site parity split at K=25)
                if (ev == K / 2 || ev == (K + 1) / 2) pp.push_back(p);
            } else {
                pp.push_back(p);
            }
        }
        out.push_back({s, std::move(ref), std::move(pp)});
    }
    return out;
}

static std::vector<SigResult> run_order8_sieve(int K, int64_t A1_num, int64_t A1_den,
                                               int& total_sigs) {
    std::set<Tuple7> sig_set;
    Tuple7 a;
    auto rec = [&](auto&& self, int pos, int min_v) -> void {
        if (pos == 7) {
            int odd = 0;
            for (int x : a) if (x & 1) ++odd;
            if (odd >= 2) sig_set.insert(canonicalize_tuple(8, a));
            return;
        }
        for (int v = min_v; v <= 4; ++v) {
            a[pos] = v;
            self(self, pos + 1, v);
        }
    };
    rec(rec, 0, 0);
    total_sigs = (int)sig_set.size();

    std::vector<SigResult> out;
    for (const auto& s : sig_set) {
        if (!pass_stage1_all_units(8, s, K, A1_num, A1_den)) continue;
        auto profs = enumerate_stage2(8, s, K, A1_num, A1_den);
        auto ref = filter_stage3(8, s, std::move(profs), A1_num, A1_den);
        if (ref.empty()) continue;
        int odd_cnt = 0;
        for (int x : s) if (x & 1) ++odd_cnt;
        std::vector<Profile> pp;
        for (const auto& p : ref) {
            if (odd_cnt == 2) {
                int ev = p[0] + p[2] + p[4] + p[6];
                // Conditional on Lemma 6.1 (13+12 two-site parity split at K=25)
                if (ev == K / 2 || ev == (K + 1) / 2) pp.push_back(p);
            } else {
                pp.push_back(p);
            }
        }
        out.push_back({s, std::move(ref), std::move(pp)});
    }
    return out;
}

// =========================================================================
// Exact finite/algebraic verification of Lemma 6.1 (13+12 parity split):
// 1. All 4^5 = 1024 five-qubit Paulis satisfy conjugation eigenvalue 15-4w,
//    spin-transpose sign (-1)^w, and 15-4w = -3 + 2(-1)^w + (16,16,8,8,0,0)_w.
// 2. At K=25, Eq. (6.1) + Cauchy-Schwarz + d >= r - 7 contradicts all
//    r in {15..24}, forces R=E_*=||N_0||=0, d=7 at r=14, and all 4^6=4096
//    six-qubit Paulis verify Tr_{jk}(Omega) = (14/16) I_16, contradicting
//    rank(Tr_k Q_j) <= 2*rank(Q_j) = 8 < 16.
// 3. Control check: at K=24, r=14 gives rhs_lb = -4 < 0 (not excluded).
// Note: The continuous operator Cauchy-Schwarz steps deriving Eq. (6.1)
// remain analytical.
// =========================================================================
static bool check_lemma_6_1_finite(int K, bool corrupt_shell = false) {
    // Verify all 1024 five-qubit Pauli strings
    int c_shell[6] = {16, 16, 8, 8, 0, 0};
    if (corrupt_shell) c_shell[2] = 10;

    for (int mask = 0; mask < 1024; ++mask) {
        int p[5], w = 0, tmp = mask;
        for (int i = 0; i < 5; ++i) {
            p[i] = tmp & 3;
            tmp >>= 2;
            if (p[i] != 0) ++w;
        }
        int conj_sum = 0;
        for (int i = 0; i < 5; ++i) {
            for (int e = 1; e <= 3; ++e) {
                conj_sum += (p[i] == 0 || p[i] == e) ? +1 : -1;
            }
        }
        if (conj_sum != 15 - 4 * w) return false;
        int theta_sign = 1;
        for (int i = 0; i < 5; ++i) theta_sign *= (p[i] == 0 ? +1 : -1);
        if (theta_sign != ((w & 1) ? -1 : +1)) return false;
        if (conj_sum != -3 + 2 * theta_sign + c_shell[w]) return false;
    }

    // Verify (Y^{otimes 5})^* = (-1)^5 Y^{otimes 5} = -Y^{otimes 5}
    int y_conj_sign = 1;
    for (int i = 0; i < 5; ++i) y_conj_sign *= -1;
    if (y_conj_sign != -1) return false;

    // Check r = K (single sector): 2*K > 32
    if (!(2 * K > 32)) return false;

    // For each r in [14, K-1]:
    // d >= 2r - (32 - (K - r)) = r + K - 32.
    // Scaled by 2: (4r - r^2) R >= r^2 - 16r + 4(r + K - 32) = r^2 - 12r + 4K - 128.
    for (int r = 15; r <= K - 1; ++r) {
        int64_t lhs_c = 4LL * r - (int64_t)r * r;
        int64_t rhs_lb = (int64_t)r * r - 12LL * r + 4LL * K - 128LL;
        if (!(lhs_c < 0 && rhs_lb > 0)) return false;
    }

    // Check r = 14 boundary
    int r14 = 14;
    int64_t lhs_14 = 4LL * r14 - (int64_t)r14 * r14;
    int64_t rhs_14 = (int64_t)r14 * r14 - 12LL * r14 + 4LL * K - 128LL;
    if (!(lhs_14 < 0 && rhs_14 >= 0)) return false;

    // At r = 14 with R = E_* = ||N_0|| = 0: check all 4^6 = 4096 six-qubit Paulis
    // for all 10 unordered pairs (j, k) of traced-out rest sites
    for (int j = 0; j < 5; ++j) {
        for (int k = j + 1; k < 5; ++k) {
            int surviving_non_id = 0;
            for (int mask = 0; mask < 4096; ++mask) {
                int aux = mask & 3;
                int p[5], rest_wt = 0, tmp = mask >> 2;
                for (int i = 0; i < 5; ++i) {
                    p[i] = tmp & 3;
                    tmp >>= 2;
                    if (p[i] != 0) ++rest_wt;
                }
                if (p[j] != 0 || p[k] != 0) continue; // traced out by Tr_{jk}
                if (aux == 0 && rest_wt == 0) continue; // identity
                bool killed = (rest_wt >= 1 && rest_wt <= 3) || (rest_wt == 0 && aux != 0);
                if (!killed) ++surviving_non_id;
            }
            if (surviving_non_id != 0) return false;
        }
    }
    // Rank contradiction at r = 14: rank(Q_j) = 32 - 2*14 = 4, 2*rank(Q_j) = 8 < 16
    int rank_Qj = 32 - 2 * r14;
    if (!(2 * rank_Qj < 16)) return false;

    return true;
}

// =========================================================================
// Exact finite/combinatorial verification of Proposition 7.1 (order-8 purity)
// =========================================================================
static bool check_prop_7_1_finite(const std::vector<SigResult>& ord8_res) {
    if (ord8_res.size() != 3) return false;
    // ||c_A||_1^2 <= 3 * (5/59) = 15/59 < 1 and dim(3D cap 3D in C^4) >= 2 >= 1
    if (!(3 * 5 < 59 && 3 + 3 - 4 >= 1)) return false;

    // Verify the 4 positive-product sign triples span R^3 and satisfy the exact
    // indicator identity s.z = 4*delta_{z,s} - 1 (prod z=+1) and 1 - 4*delta_{z,-s} (prod z=-1)
    const int S4[4][3] = {{1, 1, 1}, {1, -1, -1}, {-1, 1, -1}, {-1, -1, 1}};
    int det3 = S4[0][0] * (S4[1][1] * S4[2][2] - S4[1][2] * S4[2][1])
             - S4[0][1] * (S4[1][0] * S4[2][2] - S4[1][2] * S4[2][0])
             + S4[0][2] * (S4[1][0] * S4[2][1] - S4[1][1] * S4[2][0]);
    if (det3 == 0) return false;
    for (int s_idx = 0; s_idx < 4; ++s_idx) {
        if (S4[s_idx][0] * S4[s_idx][1] * S4[s_idx][2] != 1) return false;
        for (int x = 0; x < 8; ++x) {
            int z[3] = {(x & 1) ? -1 : 1, (x & 2) ? -1 : 1, (x & 4) ? -1 : 1};
            int prod = z[0] * z[1] * z[2];
            int dot = S4[s_idx][0] * z[0] + S4[s_idx][1] * z[1] + S4[s_idx][2] * z[2];
            bool eq_s = (z[0] == S4[s_idx][0] && z[1] == S4[s_idx][1] && z[2] == S4[s_idx][2]);
            bool eq_ns = (z[0] == -S4[s_idx][0] && z[1] == -S4[s_idx][1] && z[2] == -S4[s_idx][2]);
            if (prod == 1 && dot != (eq_s ? 3 : -1)) return false;
            if (prod == -1 && dot != (eq_ns ? -3 : 1)) return false;
        }
    }

    const std::array<int, 6> target_r12 = {1, 1, 1, 2, 2, 2};
    for (const auto& sr : ord8_res) {
        std::string s = tuple_str(sr.sig);
        std::vector<int> odd_exp, even_half;
        for (int x : sr.sig) {
            if (x & 1) odd_exp.push_back(x);
            else even_half.push_back(x / 2);
        }
        if (odd_exp.size() != 2 || even_half.size() != 5) return false;
        int aux_even = (odd_exp[0] + odd_exp[1]) / 2;
        int aux_odd = (odd_exp[1] - odd_exp[0]) / 2;

        bool even_is_12 = (s == "1122444" || s == "1222344");
        int aux_12 = even_is_12 ? aux_even : aux_odd;
        int aux_13 = even_is_12 ? aux_odd : aux_even;

        std::array<int, 6> mult_12;
        mult_12[0] = aux_12;
        int phys_ones_12 = 0;
        for (int i = 0; i < 5; ++i) {
            mult_12[i + 1] = even_half[i];
            if (even_half[i] == 1) ++phys_ones_12;
        }
        std::sort(mult_12.begin(), mult_12.end());
        if (mult_12 != target_r12 || phys_ones_12 < 2) return false;

        // Verify rank-13 effective order-4 parity-pair sums and Eq. (7.1)
        for (const auto& p : sr.post_parity) {
            if (s == "1122444") {
                if (aux_13 != 0) return false;
                if (p[1] + p[5] < 5 || std::max(p[1], p[5]) < 3) return false;
            } else if (s == "1223444") {
                if (aux_13 != 2) return false;
                if (p[2] + p[6] < 5 || std::max(p[2], p[6]) < 3) return false;
            } else if (s == "1222344") {
                if (aux_13 != 1) return false;
                int d1 = p[3], d3 = p[7];
                if (!(d1 >= 1 && d1 <= 4 && d3 >= 1 && d3 <= 4 && d1 + d3 >= 5))
                    return false;
            } else {
                return false;
            }
        }
    }
    return true;
}

// =========================================================================
// Exact (1/2)*Z[sqrt(2)] matrix verification of Clifford-hierarchy embeddings
// for Theorem 2(d):
// - O = <R_H, R_S> = pi(C_2^(1)) has order 24, orders in {1,2,3,4}, and contains
//   explicit subgroups isomorphic to {C1,C2,C3,C4,D2,D3,D4,A4,S4}.
// - D_8 = <R_T, R_X> has order 16, orders in {1,2,4,8}, contains all finite
//   2-subgroups of SO(3) of exponent dividing 8 ({C1,C2,C4,C8,D2,D4,D8}), and
//   satisfies g * P * g^T in O for all g in D_8 and all P in {I, R_X, R_Y, R_Z},
//   proving D_8 <= pi(C_3^(1)).
// =========================================================================
struct Qs2 {
    int64_t a, b; // represents (a + b * sqrt(2)) / 2
    bool operator==(const Qs2& o) const { return a == o.a && b == o.b; }
    bool operator<(const Qs2& o) const { return (a != o.a) ? (a < o.a) : (b < o.b); }
};

using Mat3 = std::array<std::array<Qs2, 3>, 3>;

static Qs2 qs2_add(Qs2 x, Qs2 y) { return {x.a + y.a, x.b + y.b}; }
static Qs2 qs2_sub(Qs2 x, Qs2 y) { return {x.a - y.a, x.b - y.b}; }
static Qs2 qs2_mul(Qs2 x, Qs2 y, bool& ok) {
    int64_t na = x.a * y.a + 2 * x.b * y.b;
    int64_t nb = x.a * y.b + x.b * y.a;
    if ((na % 2 != 0) || (nb % 2 != 0)) ok = false;
    return {na / 2, nb / 2};
}

static Mat3 mat_id() {
    Qs2 Z{0, 0}, P1{2, 0};
    return {{{P1, Z, Z}, {Z, P1, Z}, {Z, Z, P1}}};
}

static Mat3 mat_transpose(const Mat3& A) {
    Mat3 T;
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j) T[i][j] = A[j][i];
    return T;
}

static Mat3 mat_mul(const Mat3& A, const Mat3& B, bool& ok) {
    Mat3 C;
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            Qs2 s{0, 0};
            for (int k = 0; k < 3; ++k) s = qs2_add(s, qs2_mul(A[i][k], B[k][j], ok));
            C[i][j] = s;
        }
    }
    return C;
}

static Qs2 mat_det(const Mat3& A, bool& ok) {
    Qs2 t0 = qs2_mul(A[0][0], qs2_sub(qs2_mul(A[1][1], A[2][2], ok), qs2_mul(A[1][2], A[2][1], ok)), ok);
    Qs2 t1 = qs2_mul(A[0][1], qs2_sub(qs2_mul(A[1][0], A[2][2], ok), qs2_mul(A[1][2], A[2][0], ok)), ok);
    Qs2 t2 = qs2_mul(A[0][2], qs2_sub(qs2_mul(A[1][0], A[2][1], ok), qs2_mul(A[1][1], A[2][0], ok)), ok);
    return qs2_add(qs2_sub(t0, t1), t2);
}

static int mat_order(const Mat3& M, bool& ok) {
    Mat3 I = mat_id(), cur = I;
    for (int k = 1; k <= 16; ++k) {
        cur = mat_mul(cur, M, ok);
        if (!ok) return -1;
        if (cur == I) return k;
    }
    return -1;
}

static std::set<Mat3> gen_group(const std::vector<Mat3>& gens, bool& ok) {
    std::set<Mat3> G;
    std::queue<Mat3> q;
    Mat3 I = mat_id();
    G.insert(I);
    q.push(I);
    while (!q.empty()) {
        Mat3 cur = q.front();
        q.pop();
        for (const auto& g : gens) {
            Mat3 nxt = mat_mul(cur, g, ok);
            if (!ok || G.size() > 100) { ok = false; return G; }
            if (G.insert(nxt).second) q.push(nxt);
        }
    }
    return G;
}

static std::map<int, int> order_hist(const std::set<Mat3>& G, bool& ok) {
    std::map<int, int> h;
    for (const auto& M : G) {
        int ord = mat_order(M, ok);
        if (!ok || ord <= 0) { ok = false; return h; }
        h[ord]++;
    }
    return h;
}

static bool is_subset(const std::set<Mat3>& sub, const std::set<Mat3>& sup) {
    for (const auto& x : sub) if (!sup.count(x)) return false;
    return true;
}

static bool check_clifford_embeddings(bool corrupt_embed_d8_in_c2 = false) {
    bool ok = true;
    const Qs2 Z{0, 0}, P1{2, 0}, M1{-2, 0}, PS{0, 1}, MS{0, -1};
    const Mat3 I = mat_id();
    const Mat3 R_H = {{{Z, Z, P1}, {Z, M1, Z}, {P1, Z, Z}}};
    const Mat3 R_S = {{{Z, M1, Z}, {P1, Z, Z}, {Z, Z, P1}}};
    const Mat3 R_X = {{{P1, Z, Z}, {Z, M1, Z}, {Z, Z, M1}}};
    const Mat3 R_Y = {{{M1, Z, Z}, {Z, P1, Z}, {Z, Z, M1}}};
    const Mat3 R_Z = {{{M1, Z, Z}, {Z, M1, Z}, {Z, Z, P1}}};
    const Mat3 R_T = {{{PS, MS, Z}, {PS, PS, Z}, {Z, Z, P1}}};

    // Octahedral group O = pi(C_2^(1)) = <R_H, R_S>
    auto O = gen_group({R_H, R_S}, ok);
    if (!ok || O.size() != 24) return false;
    for (const auto& M : O) {
        if (!(mat_mul(M, mat_transpose(M), ok) == I) || !(mat_det(M, ok) == P1) || !ok)
            return false;
    }
    if (order_hist(O, ok) != std::map<int, int>{{1, 1}, {2, 9}, {3, 8}, {4, 6}})
        return false;

    // Explicit subgroups of O for all allowed non-order-8 finite subgroups of SO(3)
    Mat3 g3 = mat_mul(R_S, R_H, ok);                      // 120-deg rotation
    Mat3 r_inv = mat_mul(mat_mul(R_Z, R_S, ok), R_X, ok); // 180-deg inverting g3
    struct SubSpec { std::vector<Mat3> gens; std::map<int, int> hist; };
    std::vector<SubSpec> o_subs = {
        {{I}, {{1, 1}}},                                          // C1
        {{R_Z}, {{1, 1}, {2, 1}}},                                // C2
        {{g3}, {{1, 1}, {3, 2}}},                                 // C3
        {{R_S}, {{1, 1}, {2, 1}, {4, 2}}},                        // C4
        {{R_X, R_Z}, {{1, 1}, {2, 3}}},                           // D2
        {{g3, r_inv}, {{1, 1}, {2, 3}, {3, 2}}},                  // D3
        {{R_S, R_X}, {{1, 1}, {2, 5}, {4, 2}}},                   // D4
        {{g3, R_X}, {{1, 1}, {2, 3}, {3, 8}}},                    // A4
        {{R_H, R_S}, {{1, 1}, {2, 9}, {3, 8}, {4, 6}}}            // S4
    };
    for (const auto& sp : o_subs) {
        auto H = gen_group(sp.gens, ok);
        if (!ok || !is_subset(H, O) || order_hist(H, ok) != sp.hist) return false;
    }

    // Dihedral group D_8 = pi(<T, X>)
    auto D8 = gen_group({R_T, R_X}, ok);
    if (!ok || D8.size() != 16) return false;
    for (const auto& M : D8) {
        if (!(mat_mul(M, mat_transpose(M), ok) == I) || !(mat_det(M, ok) == P1) || !ok)
            return false;
    }
    if (order_hist(D8, ok) != std::map<int, int>{{1, 1}, {2, 9}, {4, 2}, {8, 4}})
        return false;

    // Verify all 2-subgroups of SO(3) of exponent dividing 8 embed in D_8
    Mat3 RT2 = mat_mul(R_T, R_T, ok);
    std::vector<SubSpec> d8_subs = {
        {{I}, {{1, 1}}},                                          // C1
        {{R_Z}, {{1, 1}, {2, 1}}},                                // C2
        {{RT2}, {{1, 1}, {2, 1}, {4, 2}}},                        // C4
        {{R_T}, {{1, 1}, {2, 1}, {4, 2}, {8, 4}}},                // C8
        {{R_X, R_Z}, {{1, 1}, {2, 3}}},                           // D2
        {{RT2, R_X}, {{1, 1}, {2, 5}, {4, 2}}},                   // D4
        {{R_T, R_X}, {{1, 1}, {2, 9}, {4, 2}, {8, 4}}}            // D8
    };
    for (const auto& sp : d8_subs) {
        auto H = gen_group(sp.gens, ok);
        if (!ok || !is_subset(H, D8) || order_hist(H, ok) != sp.hist) return false;
    }

    // Prove D_8 <= pi(C_3^(1)): every g in D_8 conjugates every Pauli rotation into O = pi(C_2^(1))
    std::vector<Mat3> paulis = {I, R_X, R_Y, R_Z};
    for (const auto& g : D8) {
        Mat3 gT = mat_transpose(g);
        for (const auto& p : paulis) {
            Mat3 conj = mat_mul(mat_mul(g, p, ok), gT, ok);
            if (!ok || !O.count(conj)) return false;
        }
    }

    if (corrupt_embed_d8_in_c2) {
        // Deliberately false claim: D_8 <= pi(C_2^(1)) = O
        if (!is_subset(D8, O)) return false;
    }
    return ok;
}

// Lemma 7.2: unique diagonal involution for order-8 signatures (conditional on Lemma 6.1)
struct DiagInvResult {
    int total_classes = 0;
    int surviving_joint = 0;
    std::vector<int> classes_per_sig;
};

static DiagInvResult check_lemma_7_2(const std::vector<SigResult>& ord8_surv,
                                     int K, int64_t A1_num, int64_t A1_den) {
    DiagInvResult res;
    int max_norm2 = (int)((A1_den - 1) / A1_num);

    for (const auto& sr : ord8_surv) {
        const Tuple7& a = sr.sig;
        int p_mask = 0;
        for (int i = 0; i < 7; ++i) if (a[i] & 1) p_mask |= (1 << i);

        std::vector<std::array<int, 7>> perms;
        std::array<int, 7> perm = {0, 1, 2, 3, 4, 5, 6};
        do {
            bool ok = true;
            for (int i = 0; i < 7; ++i)
                if (a[perm[i]] != a[i]) { ok = false; break; }
            if (ok) perms.push_back(perm);
        } while (std::next_permutation(perm.begin(), perm.end()));

        auto perm_mask = [&](const std::array<int, 7>& pr, int m) {
            int r = 0;
            for (int i = 0; i < 7; ++i)
                if ((m >> i) & 1) r |= (1 << pr[i]);
            return r;
        };

        std::set<int> b_classes;
        for (int b = 0; b < 128; ++b) {
            bool has4 = false;
            for (int i = 0; i < 7; ++i)
                if (((b >> i) & 1) && a[i] == 4) has4 = true;
            if (has4) continue;
            int bp = b ^ p_mask;
            if (popcnt64((uint64_t)b) < 2 || popcnt64((uint64_t)bp) < 2) continue;
            int canon = b;
            for (const auto& pr : perms) {
                canon = std::min(canon, perm_mask(pr, b));
                canon = std::min(canon, perm_mask(pr, bp));
            }
            b_classes.insert(canon);
        }
        res.classes_per_sig.push_back((int)b_classes.size());
        res.total_classes += (int)b_classes.size();

        for (int b : b_classes) {
            uint64_t flo[8][2] = {{0}}, fhi[8][2] = {{0}};
            int fsz[8][2] = {{0}};
            for (int x = 0; x < 128; ++x) {
                int ch = 0, par = 0;
                for (int i = 0; i < 7; ++i) {
                    if ((x >> i) & 1) {
                        ch += a[i];
                        if ((b >> i) & 1) par ^= 1;
                    }
                }
                int t = ch & 7;
                fsz[t][par]++;
                if (x < 64) flo[t][par] |= (1ULL << x);
                else fhi[t][par] |= (1ULL << (x - 64));
            }

            int jub[8][2];
            for (int t = 0; t < 8; ++t) {
                for (int s = 0; s < 2; ++s) {
                    int best = fsz[t][s] / 2;
                    if (best > 0) {
                        for (const auto& hm : g_halfspaces) {
                            if (hm.norm2 > max_norm2) continue;
                            int c1 = popcnt64(flo[t][s] & hm.le_lo) + popcnt64(fhi[t][s] & hm.le_hi);
                            if (c1 < best) { best = c1; if (best == 0) break; }
                            int c2 = popcnt64(flo[t][s] & hm.ge_lo) + popcnt64(fhi[t][s] & hm.ge_hi);
                            if (c2 < best) { best = c2; if (best == 0) break; }
                        }
                    }
                    jub[t][s] = best;
                }
            }

            int jedge[7][8][2] = {{{0}}};
            for (int i = 0; i < 7; ++i) {
                for (int x = 0; x < 128; ++x) {
                    if ((x >> i) & 1) continue;
                    int ch = 0, par = 0;
                    for (int j = 0; j < 7; ++j) {
                        if ((x >> j) & 1) {
                            ch += a[j];
                            if ((b >> j) & 1) par ^= 1;
                        }
                    }
                    jedge[i][ch & 7][par]++;
                }
            }

            bool b_wt2 = (popcnt64((uint64_t)b) == 2);
            bool bp_wt2 = (popcnt64((uint64_t)(b ^ p_mask)) == 2);

            for (const auto& prof : sr.post_parity) {
                int d[8][2];
                auto bt = [&](auto&& self, int t) -> void {
                    if (t == 8) {
                        for (int i = 0; i < 7; ++i) {
                            int bi = (b >> i) & 1;
                            for (int r = 0; r < 8; ++r) {
                                int nr = (r + a[i]) & 7;
                                for (int s = 0; s < 2; ++s) {
                                    if (d[r][s] + d[nr][s ^ bi] > jedge[i][r][s]) return;
                                }
                            }
                        }
                        if (b_wt2) {
                            int s0 = 0;
                            for (int r = 0; r < 8; ++r) s0 += d[r][0];
                            if (s0 != K / 2 && s0 != (K + 1) / 2) return;
                        }
                        if (bp_wt2) {
                            int e0 = 0;
                            for (int r = 0; r < 8; ++r) e0 += d[r][r & 1];
                            if (e0 != K / 2 && e0 != (K + 1) / 2) return;
                        }
                        res.surviving_joint++;
                        return;
                    }
                    int dt = prof[t];
                    int lo = std::max(0, dt - jub[t][1]);
                    int hi = std::min(dt, jub[t][0]);
                    for (int x0 = lo; x0 <= hi; ++x0) {
                        d[t][0] = x0;
                        d[t][1] = dt - x0;
                        bool ok = true;
                        for (int i = 0; i < 7 && ok; ++i) {
                            int bi = (b >> i) & 1;
                            int prev = (t - a[i] + 8) & 7;
                            if (prev < t) {
                                if (d[prev][0] + d[t][bi] > jedge[i][prev][0] ||
                                    d[prev][1] + d[t][1 ^ bi] > jedge[i][prev][1]) ok = false;
                            }
                            int next = (t + a[i]) & 7;
                            if (next < t) {
                                if (d[t][0] + d[next][bi] > jedge[i][t][0] ||
                                    d[t][1] + d[next][1 ^ bi] > jedge[i][t][1]) ok = false;
                            }
                        }
                        if (ok) self(self, t + 1);
                    }
                };
                bt(bt, 0);
            }
        }
    }
    return res;
}

// Exact algebraic verification of Lemma 5.3, Lemma 5.4, Sylow-3 F_3^7 bound,
// Proposition 6.2 (1122222 5-qubit weight sum 46 != 30), and Proposition 6.3
// (1222223 Krawtchouk transform and sum-of-squares bounds).
static bool check_algebraic_lemmas(bool corrupt_prop63 = false) {
    // 1. Lemma 5.3: q^2 * 4^(h+1) <= (h+2)^(h+2) => max q = 76, max odd prime = 73
    int max_q = 0;
    for (int q = 1; q <= 200; ++q)
        if (lemma_5_3_hmin(q) <= 7) max_q = q;
    if (max_q != 76) return false;

    // 2. Lemma 5.4 exact integer bounds for support-4 order-3 exclusion
    bool lem54_ok = (300 > 289) && (50 > 49) &&
                    (3LL * (400LL * 289 + 100LL * 1369) < 2LL * 1369 * 289) &&
                    (39 < 40);
    if (!lem54_ok) return false;

    // 3. Sylow-3 bound: no 2D subspace of F_3^7 has all nonzero vectors of weight >= 6
    std::vector<std::array<int, 7>> lines;
    for (int idx = 1; idx < 2187; ++idx) {
        std::array<int, 7> v;
        int tmp = idx, wt = 0, first_nz = 0;
        for (int i = 0; i < 7; ++i) {
            v[i] = tmp % 3;
            tmp /= 3;
            if (v[i] != 0) {
                ++wt;
                if (first_nz == 0) first_nz = v[i];
            }
        }
        if (wt >= 6 && first_nz == 1) lines.push_back(v);
    }
    if (lines.size() != 288) return false;
    for (size_t i = 0; i < lines.size(); ++i) {
        for (size_t j = i + 1; j < lines.size(); ++j) {
            int wt_p = 0, wt_m = 0;
            for (int k = 0; k < 7; ++k) {
                if ((lines[i][k] + lines[j][k]) % 3 != 0) ++wt_p;
                if ((lines[i][k] - lines[j][k] + 3) % 3 != 0) ++wt_m;
            }
            if (wt_p >= 6 && wt_m >= 6) return false;
        }
    }

    // 4. Proposition 6.2: unique (1,4,1) rank tuple for pure R_3-invariant ((5,6,2))_2
    //    gives Tr(Q (sum Z_j)^2) = 46 != 30; Eq. (6.2) excludes k >= 7.
    for (int k5 = 7; k5 <= 32; ++k5) {
        if (!(3 * 32 - 16 * k5 < 0 && 16 * k5 - 32 > 0)) return false;
    }
    int count_r5 = 0;
    for (int r0 = 0; r0 <= 1; ++r0)
        for (int r2 = 0; r2 <= 1; ++r2) {
            int r1 = 6 - r0 - r2;
            if (r1 >= 0 && r0 + r1 <= 5 && r1 + r2 <= 5 && r2 + r0 <= 6) {
                ++count_r5;
                if (!(r0 == 1 && r1 == 4 && r2 == 1)) return false;
            }
        }
    if (count_r5 != 1) return false;
    int m6[6] = {1, 12, 5, 5, 12, 1};
    int tr6 = 0;
    for (int i = 0; i <= 5; ++i) tr6 += m6[i] * (5 - 2 * i) * (5 - 2 * i);
    if (tr6 != 46 * 6) return false;

    // 5. Proposition 6.3: exact Krawtchouk transforms on M_L, M_M
    using Lin6 = std::array<int64_t, 6>;
    auto addL = [](const Lin6& x, const Lin6& y, int64_t c) {
        Lin6 r = x;
        for (int i = 0; i < 6; ++i) r[i] += c * y[i];
        return r;
    };
    Lin6 A6 = {78, -6, -6, 0, 0, 0};
    Lin6 B6 = {0, 6, 0, 0, 0, 0};
    Lin6 C6 = {0, 0, 6, 0, 0, 0};
    Lin6 U6 = {0, 0, 0, 6, 0, 6};
    Lin6 V6 = {0, 0, 0, 6, 0, -6};
    Lin6 T6 = {0, 0, 0, 3, 3, 0};

    Lin6 ML[6] = {
        U6,
        addL(V6, {0, 2, 0, 0, 0, 0}, 1),
        addL(C6, T6, -1),
        addL(A6, U6, -1),
        addL({0, 4, 0, 0, 0, 0}, V6, -1),
        T6
    };
    Lin6 MM[6] = {
        T6,
        addL({52, -4, -4, 0, 0, 0}, U6, -1),
        addL(B6, V6, -1),
        addL(C6, T6, -1),
        addL({26, -2, -2, 0, 0, 0}, U6, 1),
        V6
    };

    int K1[6] = {5, 3, 1, -1, -3, -5};
    int K2[6] = {10, 2, -2, -2, 2, 10};
    int K3[6] = {10, -2, -2, 2, 2, -10};

    Lin6 f1{}, g1{}, f2{}, g2{}, f3{}, g3{};
    for (int i = 0; i < 6; ++i) {
        f1 = addL(f1, ML[i], K1[i]);
        g1 = addL(g1, MM[i], K1[i]);
        f2 = addL(f2, ML[i], K2[i]);
        g2 = addL(g2, MM[i], K2[i]);
        f3 = addL(f3, ML[i], K3[i]);
        g3 = addL(g3, MM[i], K3[i]);
    }
    Lin6 h1_12 = addL(f1, g1, -1);
    Lin6 h2_12 = addL(f2, g2, 1);
    Lin6 h3_12 = addL(f3, g3, -1);

    Lin6 exp_h1_12 = {-156, 0, 24, 108, -36, 0};
    if (corrupt_prop63) exp_h1_12[4] = +36;
    Lin6 exp_h2_12 = {0, 0, -24, 216, 72, 0};
    Lin6 exp_h3_12 = {208, 0, -40, 0, -48, 0};

    if (h1_12 != exp_h1_12 || h2_12 != exp_h2_12 || h3_12 != exp_h3_12)
        return false;

    const int64_t S8 = 43560;
    int64_t lhs8[6] = {
        9 * (S8 / 10) + 256 * (S8 / 40) + 784 * (S8 / 360) - 11 * (S8 / 2),
        54 * (S8 / 10) - 576 * (S8 / 40),
        -18 * (S8 / 10) - 192 * (S8 / 40) + 672 * (S8 / 360),
        81 * (S8 / 10) + 324 * (S8 / 40),
        -54 * (S8 / 10) + 216 * (S8 / 40),
        9 * (S8 / 10) + 36 * (S8 / 40) + 144 * (S8 / 360)
    };
    int64_t rhs8[6] = {
        51 * (S8 / 220) - 3 * (S8 / 5) + 9 * (S8 / 5) + 11 * 71 * 71 * (S8 / (5 * 66 * 66)),
        9 * (S8 / 5) - 54 * (S8 / 5),
        -22 * 71 * (S8 / (5 * 66)),
        81 * (S8 / 5),
        0,
        11 * (S8 / 5)
    };
    for (int i = 0; i < 6; ++i) if (lhs8[i] != rhs8[i]) return false;

    const int64_t S7 = 2700;
    int64_t lhs7[3] = {
        -S7 + 36 * (S7 / 60) + 160 * (S7 / 300),
        48 * (S7 / 60) - 480 * (S7 / 300),
        16 * (S7 / 60) + 360 * (S7 / 300)
    };
    int64_t rhs7[3] = {
        4 * (S7 / 135) - 8 * (S7 / 135) + 22 * (S7 / 135),
        8 * (S7 / 45) - 44 * (S7 / 45),
        22 * (S7 / 15)
    };
    for (int i = 0; i < 3; ++i) if (lhs7[i] != rhs7[i]) return false;

    if (!(79 * 2 > 15 * 10)) return false;
    if (!(3 < 5)) return false;

    return true;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    init_halfspaces();
    std::cout << "Initialized " << g_halfspaces.size() << " short-normal halfspace masks.\n";

    // =========================================================================
    // PART 1: Prime-power & conditional order-12 sieve (Table 1 / Cert. 5.4)
    // =========================================================================
    const int K = 25;
    const int64_t A1_NUM = 5, A1_DEN = 59;

    struct ExpectedRow { int q; int64_t tuples; int64_t profs; int64_t fin; };
    std::vector<ExpectedRow> main_rows = {
        {3, 5, 54, 54},
        {5, 22, 302, 0},
        {7, 64, 1, 0},
        {9, 175, 9, 0},
        {11, 406, 0, 0},
        {13, 840, 0, 0},
        {16, 2508, 0, 0},
        {17, 2508, 0, 0}
    };
    std::vector<int> primes_19_73 = {19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73};

    bool table1_holds = true;
    int64_t tot_tuples = 0, tot_int = 0, tot_cls = 0, tot_prof = 0, tot_fin = 0;
    int64_t q16_hull_extra_cls = 0, q16_hull_extra_profs = 0, q16_hull_extra_fin = 0;
    std::map<int, int> ord3_supports;

    std::cout << "\n=== Table 1: Prime-power & conditional order-12 sieve (K=25, A1<=5/59) ===\n";
    for (const auto& row : main_rows) {
        bool do_superset = (row.q == 16);
        auto st = run_prime_power_order(row.q, K, A1_NUM, A1_DEN, false, do_superset);
        std::cout << "q=" << row.q << ": tuples=" << st.tuples
                  << " int_pass=" << st.interval_pass
                  << " classes=" << st.classes
                  << " profiles=" << st.profiles
                  << " final=" << st.final_count << "\n";
        if (do_superset) {
            q16_hull_extra_cls = st.hull_extra_classes;
            q16_hull_extra_profs = st.hull_extra_profiles;
            q16_hull_extra_fin = st.hull_extra_final;
            std::cout << "  q=16 superset reconciliation (max_s f(s)>=25): extra_tuples="
                      << st.hull_pass << " extra_classes=" << st.hull_extra_classes
                      << " extra_profiles=" << st.hull_extra_profiles
                      << " extra_final=" << st.hull_extra_final << "\n";
            if (st.hull_extra_final != 0) table1_holds = false;
        }
        if (st.tuples != row.tuples || st.profiles != row.profs || st.final_count != row.fin)
            table1_holds = false;
        if (row.q == 3) ord3_supports = st.support_counts;
        tot_tuples += st.tuples; tot_int += st.interval_pass;
        tot_cls += st.classes; tot_prof += st.profiles; tot_fin += st.final_count;
    }

    SieveStats p19_73;
    for (int p : primes_19_73) {
        auto st = run_prime_power_order(p, K, A1_NUM, A1_DEN, false, false);
        p19_73.tuples += st.tuples;
        p19_73.interval_pass += st.interval_pass;
        p19_73.classes += st.classes;
        p19_73.profiles += st.profiles;
        p19_73.final_count += st.final_count;
    }
    std::cout << "Primes 19-73: tuples=" << p19_73.tuples
              << " int_pass=" << p19_73.interval_pass
              << " classes=" << p19_73.classes
              << " profiles=" << p19_73.profiles
              << " final=" << p19_73.final_count << "\n";
    if (p19_73.tuples != 15786200 || p19_73.profiles != 0 || p19_73.final_count != 0)
        table1_holds = false;
    tot_tuples += p19_73.tuples; tot_int += p19_73.interval_pass;
    tot_cls += p19_73.classes; tot_prof += p19_73.profiles; tot_fin += p19_73.final_count;

    auto st12 = run_prime_power_order(12, K, A1_NUM, A1_DEN, true, false);
    std::cout << "q=12 (cond): tuples=" << st12.tuples
              << " int_pass=" << st12.interval_pass
              << " classes=" << st12.classes
              << " profiles=" << st12.profiles
              << " final=" << st12.final_count << "\n";
    if (st12.tuples != 233 || st12.profiles != 0 || st12.final_count != 0)
        table1_holds = false;
    tot_tuples += st12.tuples; tot_int += st12.interval_pass;
    tot_cls += st12.classes; tot_prof += st12.profiles; tot_fin += st12.final_count;

    std::cout << "TOTAL: tuples=" << tot_tuples << " int_pass=" << tot_int
              << " classes=" << tot_cls << " profiles=" << tot_prof
              << " final=" << tot_fin << "\n";
    if (tot_tuples != 15792961 || tot_prof != 366 || tot_fin != 54) table1_holds = false;
    if (ord3_supports.size() != 3 || ord3_supports[4] != 10 ||
        ord3_supports[6] != 28 || ord3_supports[7] != 16) {
        table1_holds = false;
    }

    // =========================================================================
    // PART 2: Finite/algebraic checks of Lemma 6.1 (13+12 parity split)
    // =========================================================================
    bool lem61_holds = check_lemma_6_1_finite(K, /*corrupt_shell=*/false);
    std::cout << "\n=== Lemma 6.1 finite algebraic checks (1024+4096 Paulis, r=14..25) ===\n";
    std::cout << "lem61_finite_ok=" << lem61_holds << "\n";

    // =========================================================================
    // PART 3: Order-6 finite sieve (Section 6.2, post-parity conditional on Lemma 6.1)
    // =========================================================================
    int ord6_total_sigs = 0;
    auto ord6_res = run_order6_sieve(K, A1_NUM, A1_DEN, ord6_total_sigs);
    std::cout << "\n=== Section 6.2: Order-6 sieve (" << ord6_total_sigs << " canonical signatures) ===\n";
    bool ord6_holds = (ord6_total_sigs == 17 && ord6_res.size() == 2);
    for (const auto& sr : ord6_res) {
        std::string s = tuple_str(sr.sig);
        std::cout << "sig=" << s << ": refined=" << sr.refined.size()
                  << " post_parity=" << sr.post_parity.size() << "\n";
        if (s == "1122222") {
            Profile exp_p = {9, 2, 2, 8, 2, 2};
            if (sr.refined.size() != 4 || sr.post_parity.size() != 1 || sr.post_parity[0] != exp_p)
                ord6_holds = false;
        } else if (s == "1222223") {
            if (sr.refined.size() != 692 || sr.post_parity.size() != 266)
                ord6_holds = false;
        } else {
            ord6_holds = false;
        }
    }

    // =========================================================================
    // PART 4: Order-8 finite sieve (Table 2), Prop 7.1 finite steps, Lemma 7.2
    // =========================================================================
    int ord8_total_sigs = 0;
    auto ord8_res = run_order8_sieve(K, A1_NUM, A1_DEN, ord8_total_sigs);
    std::cout << "\n=== Section 7.1 / Table 2: Order-8 sieve (" << ord8_total_sigs << " canonical signatures) ===\n";
    bool ord8_holds = (ord8_total_sigs == 136 && ord8_res.size() == 3);
    int ord8_ref_tot = 0, ord8_pp_tot = 0;
    bool all_3333 = true;
    for (const auto& sr : ord8_res) {
        std::string s = tuple_str(sr.sig);
        ord8_ref_tot += (int)sr.refined.size();
        ord8_pp_tot += (int)sr.post_parity.size();
        std::cout << "sig=" << s << ": refined=" << sr.refined.size()
                  << " post_parity=" << sr.post_parity.size() << "\n";
        bool expect_even12 = (s == "1122444" || s == "1222344");
        if (s == "1122444") {
            if (sr.refined.size() != 134 || sr.post_parity.size() != 26) ord8_holds = false;
        } else if (s == "1222344") {
            if (sr.refined.size() != 134 || sr.post_parity.size() != 26) ord8_holds = false;
        } else if (s == "1223444") {
            if (sr.refined.size() != 148 || sr.post_parity.size() != 32) ord8_holds = false;
        } else {
            ord8_holds = false;
        }
        for (const auto& p : sr.post_parity) {
            if (expect_even12) {
                if (!(p[0] == 3 && p[2] == 3 && p[4] == 3 && p[6] == 3)) all_3333 = false;
            } else {
                if (!(p[1] == 3 && p[3] == 3 && p[5] == 3 && p[7] == 3)) all_3333 = false;
            }
        }
    }
    if (!all_3333 || ord8_ref_tot != 416 || ord8_pp_tot != 84) ord8_holds = false;
    bool prop71_holds = check_prop_7_1_finite(ord8_res);
    std::cout << "Order-8 totals: refined=" << ord8_ref_tot << " post_parity=" << ord8_pp_tot
              << " all_3333=" << all_3333 << " prop71_finite_ok=" << prop71_holds << "\n";

    auto diag_res = check_lemma_7_2(ord8_res, K, A1_NUM, A1_DEN);
    bool lem72_holds = (diag_res.total_classes == 11 && diag_res.surviving_joint == 0);
    std::cout << "\n=== Lemma 7.2: Diagonal involutions for order 8 ===\n";
    std::cout << "classes=" << diag_res.total_classes
              << " surviving_joint=" << diag_res.surviving_joint << "\n";

    // =========================================================================
    // PART 5: Algebraic checks (Lemmas 5.3-5.4, Sylow-3, Props 6.2-6.3) &
    //         Exact Q(sqrt(2)) Clifford-hierarchy embeddings (Theorem 2(d))
    // =========================================================================
    bool alg_holds = check_algebraic_lemmas(/*corrupt_prop63=*/false);
    bool clifford_holds = check_clifford_embeddings(/*corrupt_embed_d8_in_c2=*/false);
    std::cout << "\n=== Algebraic & Clifford-hierarchy checks ===\n";
    std::cout << "algebraic_ok=" << alg_holds
              << " clifford_embeddings_ok=" << clifford_holds << "\n";

    // =========================================================================
    // NEGATIVE CONTROLS:
    // Run the exact same checking procedures on:
    //   (A) Shifted dimension K=24 (Rains dimension, exact shadow-slack A1 <= 1/7)
    //       in the prime-power/order-6 sieves AND in Lemma 6.1 (r=14 not excluded)
    //   (B) Deliberately corrupted Lemma 6.1 Pauli-shell coefficient
    //   (C) Deliberately corrupted Proposition 6.3 binomial-transform sign
    //   (D) Deliberately false Clifford claim D_8 <= pi(C_2^(1)) = O
    // Every negative control MUST be rejected.
    // =========================================================================
    std::cout << "\n=== Negative controls ===\n";
    const int K_CTRL = 24;
    const int64_t A1_CTRL_NUM = 1, A1_CTRL_DEN = 7;
    auto ctrl_q3 = run_prime_power_order(3, K_CTRL, A1_CTRL_NUM, A1_CTRL_DEN, false, false);
    auto ctrl_q5 = run_prime_power_order(5, K_CTRL, A1_CTRL_NUM, A1_CTRL_DEN, false, false);
    int ctrl_ord6_sigs = 0;
    auto ctrl_ord6 = run_order6_sieve(K_CTRL, A1_CTRL_NUM, A1_CTRL_DEN, ctrl_ord6_sigs);
    bool ctrl_lem61_k24 = check_lemma_6_1_finite(K_CTRL, false);
    bool ctrl_lem61_corrupt = check_lemma_6_1_finite(K, true);
    bool ctrl_alg_corrupt = check_algebraic_lemmas(true);
    bool ctrl_clifford_corrupt = check_clifford_embeddings(true);

    int64_t ctrl_ord6_1122222_ref = 0;
    for (const auto& sr : ctrl_ord6)
        if (tuple_str(sr.sig) == "1122222") ctrl_ord6_1122222_ref = (int64_t)sr.refined.size();

    bool ctrl_sieve_rejected =
        (ctrl_q3.final_count != 54) ||
        (ctrl_q5.final_count != 0) ||
        (ctrl_ord6.size() != 2) ||
        (ctrl_ord6_1122222_ref != 4);
    bool control_rejected = ctrl_sieve_rejected &&
                            (!ctrl_lem61_k24) &&
                            (!ctrl_lem61_corrupt) &&
                            (!ctrl_alg_corrupt) &&
                            (!ctrl_clifford_corrupt);

    std::cout << "K=24 control: q3_final=" << ctrl_q3.final_count
              << " q5_final=" << ctrl_q5.final_count
              << " ord6_surv_sigs=" << ctrl_ord6.size()
              << " ord6_1122222_ref=" << ctrl_ord6_1122222_ref
              << " lem61_K24=" << ctrl_lem61_k24
              << " lem61_corrupt=" << ctrl_lem61_corrupt
              << " prop63_corrupt=" << ctrl_alg_corrupt
              << " clifford_corrupt=" << ctrl_clifford_corrupt
              << " => control=" << (control_rejected ? "REJECTED" : "ACCEPTED") << "\n";

    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "Elapsed: " << secs << " s\n";

    bool all_finite_holds = table1_holds && lem61_holds && ord6_holds &&
                            ord8_holds && prop71_holds && lem72_holds &&
                            alg_holds && clifford_holds;

    std::ostringstream nums;
    nums << "table1_tuples=" << tot_tuples
         << ", pointwise_int_pass=" << tot_int << " (paper 953; q16 713 vs 717)"
         << ", pointwise_classes=" << tot_cls << " (paper 519; q16 401 vs 404)"
         << ", q16_superset_extra(cls=" << q16_hull_extra_cls
         << ", prof=" << q16_hull_extra_profs << ", fin=" << q16_hull_extra_fin << ")"
         << ", table1_profiles=" << tot_prof
         << ", table1_final=" << tot_fin
         << " (ord3 supp 4/6/7=" << ord3_supports[4] << "/" << ord3_supports[6] << "/" << ord3_supports[7] << ")"
         << "; lem61_finite=" << lem61_holds
         << "; ord6_sigs=" << ord6_total_sigs << "->2 (1122222:4/1, 1222223:692/266)"
         << "; ord8_sigs=" << ord8_total_sigs << "->3 (ref=" << ord8_ref_tot << ", pp=" << ord8_pp_tot
         << ", all_3333=" << all_3333 << ", prop71_finite=" << prop71_holds << ")"
         << "; lem72_classes=" << diag_res.total_classes << "->0"
         << "; clifford_O=24_D8=16_ok=" << clifford_holds
         << "; ctrl_K24(q3=" << ctrl_q3.final_count << ", q5=" << ctrl_q5.final_count
         << ", lem61_K24=" << ctrl_lem61_k24 << ")";

    // Report PART (not HOLDS) when all finite checks pass because Theorem 2 relies on
    // continuous operator-algebraic derivations (Lemma 6.1, Prop 7.1, SO(3) classification)
    // that cannot be exhaustively decided by finite computation.
    std::cout << "{\"result\": \"" << (all_finite_holds ? "PART" : "FAILS") << "\", "
              << "\"checked\": \"All finite computational and algebraic components of Theorem 2: 15,792,961-tuple prime-power & conditional order-12 sieve (Table 1/Cert 5.4, plus unconditional q=16 superset check), finite algebraic steps of Lemma 6.1 (1024 five-qubit & 4096 six-qubit Paulis, r=14..25 bounds), 17-signature order-6 sieve (post-parity conditional on Lemma 6.1) + Props 6.2-6.3, 136-signature order-8 sieve (Table 2, post-parity conditional on Lemma 6.1) + finite steps of Prop 7.1 + 11-class Lemma 7.2 exclusion, Lemmas 5.3-5.4 & F_3^7 Sylow-3 bound, and exact Q(sqrt(2)) Clifford-hierarchy embeddings of SO(3) subgroups into O=pi(C_2^(1)) and D_8<=pi(C_3^(1))\", "
              << "\"not_checked\": \"Continuous operator-algebraic steps of Lemma 6.1 (Cauchy-Schwarz derivation of Eq. 6.1), Proposition 7.1 (operator-norm purity forcing), classical classification of finite subgroups of SO(3), and Theorems 1 & 3 (unattached SDP certificate archives)\", "
              << "\"control\": \"" << (control_rejected ? "REJECTED" : "ACCEPTED") << "\", "
              << "\"numbers\": \"" << nums.str() << "\"}\n";
    return 0;
}
