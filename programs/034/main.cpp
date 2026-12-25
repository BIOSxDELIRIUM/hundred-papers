// Independent verification of:
// "A sharp bound for the largest of four to eight normalized sign tests"
// Compile with: g++ -O2 -std=c++20 verify.cpp -o verify
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

namespace {

constexpr int M_MAX = 47;

// Exact sign of a + b*sqrt(3) for 64-bit integers a, b (assuming a^2 and 3*b^2 fit in int64_t).
int sign_zsqrt3(int64_t a, int64_t b) {
    if (a == 0 && b == 0) return 0;
    if (a >= 0 && b >= 0) return 1;
    if (a <= 0 && b <= 0) return -1;
    int64_t a2 = a * a;
    int64_t b2_3 = 3 * b * b;
    if (a > 0) {
        return (a2 > b2_3) ? 1 : -1;
    } else {
        return (b2_3 > a2) ? 1 : -1;
    }
}

// ============================================================================
// Method 1: Coordinate-slice profile-dominance DP + witness reconstruction
// ============================================================================
struct Profile {
    std::array<int, 8> p{};
    std::array<int, 8> pref{};
    int a = 0;
    int b = 0;
    int idx_u = -1;
    int idx_v = -1;
};

struct Best8 {
    int sq = -1;
    int a = 0;
    int b = 0;
    int iu = -1;
    int iv = -1;
};

using DPTable = std::vector<std::vector<std::vector<Profile>>>;

void align_subset(std::vector<uint8_t>& S, int dim) {
    if (dim == 0) return;
    std::array<int, 8> sum{};
    for (uint8_t x : S) {
        for (int r = 0; r < dim; ++r) {
            sum[r] += ((x >> r) & 1u) ? 1 : -1;
        }
    }
    uint8_t flip_mask = 0;
    for (int r = 0; r < dim; ++r) {
        if (sum[r] < 0) {
            flip_mask |= static_cast<uint8_t>(1u << r);
            sum[r] = -sum[r];
        }
    }
    if (flip_mask != 0) {
        for (uint8_t& x : S) x ^= flip_mask;
    }
    std::array<int, 8> order{};
    for (int r = 0; r < dim; ++r) order[r] = r;
    std::sort(order.begin(), order.begin() + dim, [&](int i, int k) {
        return sum[i] > sum[k];
    });
    for (uint8_t& x : S) {
        uint8_t nx = 0;
        for (int r = 0; r < dim; ++r) {
            if ((x >> order[r]) & 1u) nx |= static_cast<uint8_t>(1u << r);
        }
        x = nx;
    }
}

std::vector<uint8_t> reconstruct_subset(const DPTable& dp, int j, int m, int idx) {
    if (j == 0) {
        if (m == 0) return {};
        return {0};
    }
    const Profile& pr = dp[j][m][idx];
    std::vector<uint8_t> Sa = reconstruct_subset(dp, j - 1, pr.a, pr.idx_u);
    std::vector<uint8_t> Sb = reconstruct_subset(dp, j - 1, pr.b, pr.idx_v);
    align_subset(Sa, j - 1);
    align_subset(Sb, j - 1);
    std::vector<uint8_t> res;
    res.reserve(Sa.size() + Sb.size());
    for (uint8_t x : Sa) res.push_back(x);
    uint8_t hi = static_cast<uint8_t>(1u << (j - 1));
    for (uint8_t x : Sb) res.push_back(static_cast<uint8_t>(x | hi));
    return res;
}

// ============================================================================
// Method 2: Order-ideal enumeration on the shifted 8-cube poset
// ============================================================================
struct Bitset256 {
    std::array<uint64_t, 4> w{};
    void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    void clear(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    void or_with(const Bitset256& o) {
        for (int k = 0; k < 4; ++k) w[k] |= o.w[k];
    }
    int count() const {
        int c = 0;
        for (int k = 0; k < 4; ++k) c += std::popcount(w[k]);
        return c;
    }
};

struct IdealResult {
    std::array<int, M_MAX + 1> F{};
    uint64_t ideals_visited = 0;
    int active_masks = 0;
};

IdealResult compute_by_order_ideals() {
    std::array<std::vector<int>, 256> preds, succs;
    for (int b = 0; b < 256; ++b) {
        if (b & 1) {
            int p = b ^ 1;
            preds[b].push_back(p);
            succs[p].push_back(b);
        }
        for (int j = 1; j < 8; ++j) {
            if (((b >> j) & 1) && !((b >> (j - 1)) & 1)) {
                int p = b ^ (1 << j) ^ (1 << (j - 1));
                preds[b].push_back(p);
                succs[p].push_back(b);
            }
        }
    }

    std::array<Bitset256, 256> princ;
    std::array<int, 256> princ_size{};
    int active_count = 0;
    for (int b = 0; b < 256; ++b) {
        princ[b].set(b);
        for (int p : preds[b]) princ[b].or_with(princ[p]);
        princ_size[b] = princ[b].count();
        if (princ_size[b] <= M_MAX) ++active_count;
    }

    std::array<std::vector<int>, 256> active_succs;
    for (int b = 0; b < 256; ++b) {
        if (princ_size[b] > M_MAX) continue;
        for (int s : succs[b]) {
            if (princ_size[s] <= M_MAX) active_succs[b].push_back(s);
        }
    }

    std::array<std::array<int, 8>, 256> vx{};
    for (int b = 0; b < 256; ++b) {
        for (int j = 0; j < 8; ++j) {
            vx[b][j] = ((b >> j) & 1) ? -1 : 1;
        }
    }

    std::array<int, 256> pred_missing{};
    for (int b = 0; b < 256; ++b) pred_missing[b] = static_cast<int>(preds[b].size());
    Bitset256 avail{};
    avail.set(0);

    IdealResult res;
    res.F.fill(-1);
    res.active_masks = active_count;
    std::array<int, 8> cur_sum{};

    auto dfs = [&](auto& self, int sz, int next_min, int cur_sq) -> void {
        ++res.ideals_visited;
        if (cur_sq > res.F[sz]) res.F[sz] = cur_sq;
        if (sz == M_MAX) return;

        int start_word = next_min >> 6;
        int start_bit = next_min & 63;
        for (int wi = start_word; wi < 4; ++wi) {
            uint64_t bits = avail.w[wi];
            if (wi == start_word && start_bit > 0) {
                bits &= (~0ULL << start_bit);
            }
            while (bits != 0) {
                int bit = std::countr_zero(bits);
                bits &= (bits - 1);
                int b = (wi << 6) | bit;

                int nsq = 0;
                for (int j = 0; j < 8; ++j) {
                    cur_sum[j] += vx[b][j];
                    nsq += cur_sum[j] * cur_sum[j];
                }
                for (int s : active_succs[b]) {
                    if (--pred_missing[s] == 0) avail.set(s);
                }

                self(self, sz + 1, b + 1, nsq);

                for (int s : active_succs[b]) {
                    if (pred_missing[s] == 0) avail.clear(s);
                    ++pred_missing[s];
                }
                for (int j = 0; j < 8; ++j) {
                    cur_sum[j] -= vx[b][j];
                }
            }
        }
    };

    dfs(dfs, 0, 0, 0);
    return res;
}

// ============================================================================
// Exact one-row certificate checker in Q(sqrt(3))
// Tests ||v(S)||_2 <= L(m) = t*m + B for 0 <= m <= 128, where
//   t = (ta + tb*sqrt(3)) / d,   B = (Ba + Bb*sqrt(3)) / d   (d > 0).
// ============================================================================
struct OneRowCheck {
    bool ok = true;
    int first_fail_m = -1;
    std::string fail_reason;
    std::vector<int> contacts;
};

OneRowCheck check_one_row_bound(const std::array<int, M_MAX + 1>& F,
                                int64_t ta, int64_t tb,
                                int64_t Ba, int64_t Bb,
                                int64_t d) {
    OneRowCheck out;
    if (d <= 0 || sign_zsqrt3(ta, tb) <= 0) {
        out.ok = false;
        out.fail_reason = "t <= 0 (antipodal-free condition fails)";
        return out;
    }

    int64_t d2 = d * d;
    for (int m = 0; m <= M_MAX; ++m) {
        int64_t La = ta * m + Ba;
        int64_t Lb = tb * m + Bb;
        if (sign_zsqrt3(La, Lb) < 0) {
            out.ok = false;
            out.first_fail_m = m;
            out.fail_reason = "L(m) < 0";
            return out;
        }
        int64_t diff_a = La * La + 3 * Lb * Lb - d2 * F[m];
        int64_t diff_b = 2 * La * Lb;
        int sgn = sign_zsqrt3(diff_a, diff_b);
        if (sgn < 0) {
            out.ok = false;
            out.first_fail_m = m;
            out.fail_reason = "L(m)^2 < F(m)";
            return out;
        }
        if (sgn == 0) out.contacts.push_back(m);
    }

    for (int m = M_MAX + 1; m <= 128; ++m) {
        int64_t La = ta * m + Ba;
        int64_t Lb = tb * m + Bb;
        if (sign_zsqrt3(La, Lb) < 0) {
            out.ok = false;
            out.first_fail_m = m;
            out.fail_reason = "L(m) < 0 for m >= 48";
            return out;
        }
        int64_t diff_a = La * La + 3 * Lb * Lb - d2 * 128LL * m;
        int64_t diff_b = 2 * La * Lb;
        if (sign_zsqrt3(diff_a, diff_b) < 0) {
            out.ok = false;
            out.first_fail_m = m;
            out.fail_reason = "L(m)^2 < 128*m";
            return out;
        }
    }

    // Continuous check for m >= 48: g(m) = L(m)^2 - 128*m has g(48) > 0, g'(48) > 0, g'' = 2*t^2 > 0
    int64_t L48a = ta * 48 + Ba;
    int64_t L48b = tb * 48 + Bb;
    int64_t g48a = L48a * L48a + 3 * L48b * L48b - d2 * 128LL * 48LL;
    int64_t g48b = 2 * L48a * L48b;
    int64_t gp48a = 2 * (ta * L48a + 3 * tb * L48b) - 128LL * d2;
    int64_t gp48b = 2 * (ta * L48b + tb * L48a);
    if (sign_zsqrt3(g48a, g48b) <= 0 || sign_zsqrt3(gp48a, gp48b) <= 0) {
        out.ok = false;
        out.first_fail_m = 48;
        out.fail_reason = "convexity/slope check failed at m=48";
        return out;
    }

    return out;
}

// ============================================================================
// Exact attainment checker in Q(sqrt(3))
// Each row is r / sqrt(denom_sq) where r in {-1,0,1}^d and denom_sq in {3,4}.
// ============================================================================
struct ExactRow {
    std::array<int, 8> r{};
    int denom_sq = 0; // 3 or 4
};

struct AttainmentCheck {
    bool ok = false;
    bool unit_norms_ok = false;
    int64_t sum_a = 0; // exact sum over all 2^d signs of 6 * max_i |<a_i, x>| = sum_a + sum_b*sqrt(3)
    int64_t sum_b = 0;
};

std::vector<ExactRow> build_attainment_matrix(int k, int d) {
    const int triples[4][3] = {
        {1,  1,  1},
        {1,  1, -1},
        {1, -1,  1},
        {1, -1, -1}
    };
    int num_split = k - 4;
    std::vector<ExactRow> rows;
    rows.reserve(k);
    for (int i = 0; i < 4; ++i) {
        if (i < num_split) {
            for (int s4 : {1, -1}) {
                ExactRow row;
                row.r[0] = triples[i][0];
                row.r[1] = triples[i][1];
                row.r[2] = triples[i][2];
                row.r[3] = s4;
                row.denom_sq = 4;
                rows.push_back(row);
            }
        } else {
            ExactRow row;
            row.r[0] = triples[i][0];
            row.r[1] = triples[i][1];
            row.r[2] = triples[i][2];
            row.denom_sq = 3;
            rows.push_back(row);
        }
    }
    (void)d; // coordinates >= 4 are zero-padded
    return rows;
}

AttainmentCheck check_attainment(const std::vector<ExactRow>& rows, int k, int d,
                                 int64_t target_a, int64_t target_b, int64_t target_den) {
    AttainmentCheck res;
    if (static_cast<int>(rows.size()) != k) return res;

    res.unit_norms_ok = true;
    for (const auto& row : rows) {
        if (row.denom_sq != 3 && row.denom_sq != 4) {
            res.unit_norms_ok = false;
            return res;
        }
        int sq = 0;
        for (int j = 0; j < d; ++j) sq += row.r[j] * row.r[j];
        if (sq != row.denom_sq) {
            res.unit_norms_ok = false;
            return res;
        }
    }

    int total_x = 1 << d;
    int64_t sum_a = 0;
    int64_t sum_b = 0;
    for (int mask = 0; mask < total_x; ++mask) {
        int best_scaled_sq = -1; // 12 * <a_i, x>^2
        int64_t best_val_a = 0;
        int64_t best_val_b = 0;
        for (const auto& row : rows) {
            int dot = 0;
            for (int j = 0; j < d; ++j) {
                int xj = ((mask >> j) & 1) ? -1 : 1;
                dot += row.r[j] * xj;
            }
            int abs_dot = (dot < 0) ? -dot : dot;
            int scaled_sq = (row.denom_sq == 3) ? (4 * abs_dot * abs_dot) : (3 * abs_dot * abs_dot);
            if (scaled_sq > best_scaled_sq) {
                best_scaled_sq = scaled_sq;
                if (row.denom_sq == 3) {
                    best_val_a = 0;
                    best_val_b = 2 * abs_dot;
                } else {
                    best_val_a = 3 * abs_dot;
                    best_val_b = 0;
                }
            }
        }
        sum_a += best_val_a;
        sum_b += best_val_b;
    }

    res.sum_a = sum_a;
    res.sum_b = sum_b;
    int64_t lhs_den = 6LL * total_x;
    res.ok = (sum_a * target_den == target_a * lhs_den) &&
             (sum_b * target_den == target_b * lhs_den);
    return res;
}

} // namespace

int main() {
    // Printed table of F(0..47) from the paper
    const std::array<int, M_MAX + 1> F_paper = {
           0,    8,   28,   56,   96,  136,  188,  248,
         320,  392,  456,  528,  608,  696,  796,  904,
        1024, 1096, 1180, 1272, 1376, 1488, 1608, 1720,
        1856, 1976, 2108, 2248, 2400, 2552, 2716, 2888,
        3072, 3144, 3228, 3320, 3424, 3528, 3644, 3768,
        3904, 4024, 4156, 4296, 4448, 4600, 4764, 4936
    };

    // ------------------------------------------------------------------------
    // Step 1: Coordinate-slice profile-dominance DP (j = 0..8, m = 0..47)
    // ------------------------------------------------------------------------
    DPTable dp(8);
    dp[0].resize(2);
    dp[0][0].push_back(Profile{});
    dp[0][1].push_back(Profile{});

    size_t max_profiles_j7 = 0;
    for (int j = 1; j <= 7; ++j) {
        int max_m = std::min(M_MAX, 1 << j);
        int max_prev = std::min(M_MAX, 1 << (j - 1));
        dp[j].resize(max_m + 1);
        for (int m = 0; m <= max_m; ++m) {
            int a_min = std::max(0, m - max_prev);
            int a_max = m / 2;
            std::vector<Profile> cands;
            for (int a = a_min; a <= a_max; ++a) {
                int b = m - a;
                int c = b - a;
                const auto& U = dp[j - 1][a];
                const auto& V = dp[j - 1][b];
                for (int iu = 0; iu < static_cast<int>(U.size()); ++iu) {
                    int iv_start = (a == b) ? iu : 0;
                    for (int iv = iv_start; iv < static_cast<int>(V.size()); ++iv) {
                        Profile pr;
                        pr.a = a;
                        pr.b = b;
                        pr.idx_u = iu;
                        pr.idx_v = iv;
                        int pos = 0;
                        while (pos < j - 1 && (U[iu].p[pos] + V[iv].p[pos]) > c) {
                            pr.p[pos] = U[iu].p[pos] + V[iv].p[pos];
                            ++pos;
                        }
                        pr.p[pos] = c;
                        for (int r = pos; r < j - 1; ++r) {
                            pr.p[r + 1] = U[iu].p[r] + V[iv].p[r];
                        }
                        int running = 0;
                        for (int h = 0; h < j; ++h) {
                            running += pr.p[h];
                            pr.pref[h] = running;
                        }
                        cands.push_back(pr);
                    }
                }
            }
            std::sort(cands.begin(), cands.end(), [j](const Profile& x, const Profile& y) {
                for (int h = 0; h < j; ++h) {
                    if (x.pref[h] != y.pref[h]) return x.pref[h] > y.pref[h];
                }
                return false;
            });
            cands.erase(std::unique(cands.begin(), cands.end(), [j](const Profile& x, const Profile& y) {
                for (int h = 0; h < j; ++h) {
                    if (x.pref[h] != y.pref[h]) return false;
                }
                return true;
            }), cands.end());

            std::vector<Profile> kept;
            kept.reserve(cands.size());
            for (const auto& c : cands) {
                bool dom = false;
                for (const auto& k : kept) {
                    bool k_dom_c = true;
                    for (int h = 0; h < j; ++h) {
                        if (k.pref[h] < c.pref[h]) {
                            k_dom_c = false;
                            break;
                        }
                    }
                    if (k_dom_c) {
                        dom = true;
                        break;
                    }
                }
                if (!dom) kept.push_back(c);
            }
            if (j == 7 && kept.size() > max_profiles_j7) max_profiles_j7 = kept.size();
            dp[j][m] = std::move(kept);
        }
    }

    // 4-cube brute-force cross-check over all 2^16 = 65,536 subsets
    std::array<int, 17> F4_brute{};
    F4_brute.fill(-1);
    for (uint32_t subset = 0; subset < 65536u; ++subset) {
        int m = std::popcount(subset);
        int s0 = 0, s1 = 0, s2 = 0, s3 = 0;
        for (int v = 0; v < 16; ++v) {
            if ((subset >> v) & 1u) {
                s0 += (v & 1) ? 1 : -1;
                s1 += (v & 2) ? 1 : -1;
                s2 += (v & 4) ? 1 : -1;
                s3 += (v & 8) ? 1 : -1;
            }
        }
        int sq = s0 * s0 + s1 * s1 + s2 * s2 + s3 * s3;
        if (sq > F4_brute[m]) F4_brute[m] = sq;
    }
    bool cube4_ok = true;
    for (int m = 0; m <= 16; ++m) {
        int best4 = -1;
        for (const auto& pr : dp[4][m]) {
            int sq = pr.p[0]*pr.p[0] + pr.p[1]*pr.p[1] + pr.p[2]*pr.p[2] + pr.p[3]*pr.p[3];
            if (sq > best4) best4 = sq;
        }
        if (best4 != F4_brute[m]) cube4_ok = false;
    }

    // Final level j = 8
    std::array<Best8, M_MAX + 1> best8;
    std::array<int, M_MAX + 1> F_slices{};
    for (int m = 0; m <= M_MAX; ++m) {
        for (int a = 0; a <= m / 2; ++a) {
            int b = m - a;
            int c = b - a;
            int c2 = c * c;
            const auto& U = dp[7][a];
            const auto& V = dp[7][b];
            for (int iu = 0; iu < static_cast<int>(U.size()); ++iu) {
                int iv_start = (a == b) ? iu : 0;
                for (int iv = iv_start; iv < static_cast<int>(V.size()); ++iv) {
                    int sq = c2;
                    for (int r = 0; r < 7; ++r) {
                        int s = U[iu].p[r] + V[iv].p[r];
                        sq += s * s;
                    }
                    if (sq > best8[m].sq) {
                        best8[m] = Best8{sq, a, b, iu, iv};
                    }
                }
            }
        }
        F_slices[m] = best8[m].sq;
    }

    // Reconstruct an explicit subset S_m of {-1,1}^8 for each m=0..47 and verify directly
    bool witnesses_ok = true;
    for (int m = 0; m <= M_MAX; ++m) {
        std::vector<uint8_t> Sa = reconstruct_subset(dp, 7, best8[m].a, best8[m].iu);
        std::vector<uint8_t> Sb = reconstruct_subset(dp, 7, best8[m].b, best8[m].iv);
        align_subset(Sa, 7);
        align_subset(Sb, 7);
        std::vector<uint8_t> S;
        S.reserve(m);
        for (uint8_t x : Sa) S.push_back(x);
        for (uint8_t x : Sb) S.push_back(static_cast<uint8_t>(x | 128u));
        if (static_cast<int>(S.size()) != m) {
            witnesses_ok = false;
            continue;
        }
        std::array<bool, 256> seen{};
        std::array<int, 8> sum{};
        for (uint8_t x : S) {
            if (seen[x]) witnesses_ok = false;
            seen[x] = true;
            for (int r = 0; r < 8; ++r) sum[r] += ((x >> r) & 1u) ? 1 : -1;
        }
        int sq = 0;
        for (int r = 0; r < 8; ++r) sq += sum[r] * sum[r];
        if (sq != F_slices[m]) witnesses_ok = false;
    }

    // ------------------------------------------------------------------------
    // Step 2: Independent Method 2 (order-ideal enumeration on 8-cube poset)
    // ------------------------------------------------------------------------
    IdealResult ideals = compute_by_order_ideals();

    bool methods_agree = true;
    bool paper_table_matches = true;
    int table_mismatches = 0;
    for (int m = 0; m <= M_MAX; ++m) {
        if (F_slices[m] != ideals.F[m]) methods_agree = false;
        if (F_slices[m] != F_paper[m]) {
            paper_table_matches = false;
            ++table_mismatches;
            std::cout << "Table mismatch at m=" << m
                      << ": paper=" << F_paper[m]
                      << " slices=" << F_slices[m]
                      << " ideals=" << ideals.F[m] << "\n";
        }
    }

    // ------------------------------------------------------------------------
    // Step 3: Verify 8-cube orthogonality identity and exact one-row bound
    // ------------------------------------------------------------------------
    bool ortho_ok = true;
    int antipodal_pairs = 0;
    for (int i = 0; i < 8; ++i) {
        for (int j = 0; j < 8; ++j) {
            int dot = 0;
            for (int x = 0; x < 256; ++x) {
                int xi = ((x >> i) & 1) ? -1 : 1;
                int xj = ((x >> j) & 1) ? -1 : 1;
                dot += xi * xj;
            }
            if (dot != (i == j ? 256 : 0)) ortho_ok = false;
        }
    }
    for (int x = 0; x < 256; ++x) {
        int ax = x ^ 255;
        if (x < ax) ++antipodal_pairs;
    }
    if (antipodal_pairs != 128) ortho_ok = false;

    // t = 2*sqrt(3) - 2 = (-2, 2), B = 32*(2 - sqrt(3)) = (64, -32), denom = 1
    OneRowCheck one_row = check_one_row_bound(F_slices, -2, 2, 64, -32, 1);

    // Check algebraic assembly t + k * (2*B/256) == ((8-k)*sqrt(3) + 2*(k-4)) / 4
    bool algebra_ok = true;
    for (int k = 4; k <= 8; ++k) {
        int64_t num_a = 128LL * (-2) + k * 64LL; // over 128
        int64_t num_b = 128LL * 2 + k * (-32LL); // over 128
        if (num_a != 32LL * (2 * (k - 4)) || num_b != 32LL * (8 - k)) algebra_ok = false;
    }

    // ------------------------------------------------------------------------
    // Step 4: Exact attainment check for all 25 pairs (k, d) in {4..8}^2
    // ------------------------------------------------------------------------
    bool attainment_ok = true;
    int attainment_passed = 0;
    for (int k = 4; k <= 8; ++k) {
        int64_t target_a = 2 * (k - 4);
        int64_t target_b = 8 - k;
        int64_t target_den = 4;
        for (int d = 4; d <= 8; ++d) {
            auto rows = build_attainment_matrix(k, d);
            auto chk = check_attainment(rows, k, d, target_a, target_b, target_den);
            if (!chk.unit_norms_ok || !chk.ok) {
                attainment_ok = false;
                std::cout << "Attainment FAILED at k=" << k << " d=" << d << "\n";
            } else {
                ++attainment_passed;
            }
        }
    }

    // Check named square values for k = 6, 7, 8
    // k=6: 1 + sqrt(3)/2 = (2 + sqrt(3))/2; k=7: (6 + sqrt(3))/4; k=8: 2
    bool square_names_ok = true;
    square_names_ok &= check_attainment(build_attainment_matrix(6, 6), 6, 6, 2, 1, 2).ok;
    square_names_ok &= check_attainment(build_attainment_matrix(7, 7), 7, 7, 6, 1, 4).ok;
    square_names_ok &= check_attainment(build_attainment_matrix(8, 8), 8, 8, 2, 0, 1).ok;

    // ------------------------------------------------------------------------
    // Step 5: NEGATIVE CONTROLS (all must be REJECTED by the exact same checkers)
    // ------------------------------------------------------------------------
    // Control 1: Shift B downward by 1/64 -> must fail at contacts m=16, 32
    OneRowCheck neg_shift_B = check_one_row_bound(F_slices, -2 * 64, 2 * 64, 64 * 64 - 1, -32 * 64, 64);

    // Control 2: Corrupt F[32] by +1 (3072 -> 3073) -> must fail at m=32
    auto F_corrupt = F_slices;
    F_corrupt[32] += 1;
    OneRowCheck neg_corrupt_F = check_one_row_bound(F_corrupt, -2, 2, 64, -32, 1);

    // Control 3: Shift attainment target at (k=6, d=6) upward by +1/64 -> must fail
    auto neg_shift_target = check_attainment(build_attainment_matrix(6, 6), 6, 6, 65, 32, 64);

    // Control 4: Corrupt attainment matrix at (k=6, d=6) by duplicating a unit row -> must fail
    auto bad_rows = build_attainment_matrix(6, 6);
    bad_rows[1] = bad_rows[0];
    auto neg_corrupt_matrix = check_attainment(bad_rows, 6, 6, 2, 1, 2);

    bool all_controls_rejected = (!neg_shift_B.ok) &&
                                 (!neg_corrupt_F.ok) &&
                                 (!neg_shift_target.ok) &&
                                 (neg_corrupt_matrix.unit_norms_ok && !neg_corrupt_matrix.ok);

    // Print diagnostic log
    std::cout << "4-cube brute-force control (65536 subsets): " << (cube4_ok ? "OK" : "FAIL") << "\n";
    std::cout << "8-cube slice DP max profiles at j=7: " << max_profiles_j7 << "\n";
    std::cout << "8-cube witness subsets verified (m=0..47): " << (witnesses_ok ? "OK" : "FAIL") << "\n";
    std::cout << "Order-ideal enumeration: active_masks=" << ideals.active_masks
              << " ideals_visited=" << ideals.ideals_visited
              << " agrees_with_slices=" << (methods_agree ? "YES" : "NO") << "\n";
    std::cout << "Paper table matches computed F(0..47): " << (paper_table_matches ? "YES" : "NO")
              << " (mismatches=" << table_mismatches << ")\n";
    std::cout << "8-cube orthogonality (sum x x^T = 256 I): " << (ortho_ok ? "OK" : "FAIL") << "\n";
    std::cout << "One-row Z[sqrt(3)] bound (m=0..128): " << (one_row.ok ? "OK" : "FAIL") << "; contacts at m=";
    for (size_t i = 0; i < one_row.contacts.size(); ++i) {
        if (i) std::cout << ",";
        std::cout << one_row.contacts[i];
    }
    std::cout << "\n";
    std::cout << "Upper-bound formula assembly (k=4..8): " << (algebra_ok ? "OK" : "FAIL") << "\n";
    std::cout << "Attainment exact Q(sqrt(3)) check: " << attainment_passed << "/25 pairs; named squares 6,7,8: "
              << (square_names_ok ? "OK" : "FAIL") << "\n";
    std::cout << "Negative controls: shift_B=" << (!neg_shift_B.ok ? "REJECTED" : "ACCEPTED")
              << " (fail_m=" << neg_shift_B.first_fail_m << ")"
              << ", corrupt_F=" << (!neg_corrupt_F.ok ? "REJECTED" : "ACCEPTED")
              << " (fail_m=" << neg_corrupt_F.first_fail_m << ")"
              << ", shift_target=" << (!neg_shift_target.ok ? "REJECTED" : "ACCEPTED")
              << ", corrupt_matrix=" << (!neg_corrupt_matrix.ok ? "REJECTED" : "ACCEPTED") << "\n";

    bool claim_holds = cube4_ok && witnesses_ok && methods_agree && paper_table_matches &&
                       ortho_ok && one_row.ok && algebra_ok && attainment_ok && square_names_ok;
    std::string result_str = (claim_holds && all_controls_rejected) ? "HOLDS" : "FAILS";
    std::string control_str = all_controls_rejected ? "REJECTED" : "ACCEPTED";

    std::string contacts_str;
    for (size_t i = 0; i < one_row.contacts.size(); ++i) {
        if (i) contacts_str += ",";
        contacts_str += std::to_string(one_row.contacts[i]);
    }

    // Final JSON line
    std::cout << "{"
              << "\"result\": \"" << result_str << "\", "
              << "\"checked\": \"F(0..47) on {-1,1}^8 via coordinate-slice DP (with 65536-subset 4-cube control and 48 explicit 8-cube witnesses) and independent order-ideal enumeration; exact match with paper table; 8-cube orthogonality and exact Z[sqrt(3)] proof of ||v(S)||_2 <= L(m) for all 0<=m<=128; exact Q(sqrt(3)) attainment for all 25 pairs (k,d) in {4..8}^2\", "
              << "\"not_checked\": \"Lean 4 proof BadScience.lean and external cone-subdivision script (not attached/no network)\", "
              << "\"control\": \"" << control_str << "\", "
              << "\"numbers\": \"F(16)=" << F_slices[16]
              << ", F(32)=" << F_slices[32]
              << ", F(47)=" << F_slices[47]
              << ", contacts=[" << contacts_str << "]"
              << ", ideals_visited=" << ideals.ideals_visited
              << ", max_j7_profiles=" << max_profiles_j7
              << ", attainment=" << attainment_passed << "/25"
              << ", neg_shift_B_fail_m=" << neg_shift_B.first_fail_m
              << ", neg_corrupt_F_fail_m=" << neg_corrupt_F.first_fail_m << "\""
              << "}\n";

    return 0;
}
