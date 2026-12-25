#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

namespace {

constexpr int64_t PRIME1 = 2147483647LL; // 2^31 - 1 (prime used in paper)
constexpr int64_t PRIME2 = 1000000007LL; // independent second prime

int64_t factorial(int n) {
    int64_t r = 1;
    for (int i = 2; i <= n; ++i) r *= i;
    return r;
}

int64_t binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    int64_t r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
    return r;
}

int64_t period_P(int n) {
    int64_t p = 1;
    for (int i = 1; i <= n; ++i) p = std::lcm(p, static_cast<int64_t>(i));
    return p;
}

int64_t lehmer_to_id(const std::array<int, 10>& L, int n) {
    int64_t id = 0;
    for (int p = 0; p < n; ++p) id = id * (n - p) + L[p];
    return id;
}

void id_to_lehmer(int64_t id, int n, std::array<int, 10>& L) {
    for (int p = n - 1; p >= 0; --p) {
        int base = n - p;
        L[p] = static_cast<int>(id % base);
        id /= base;
    }
}

void lehmer_to_perm(const std::array<int, 10>& L, int n, std::array<int, 10>& perm) {
    std::array<int, 10> avail{};
    for (int i = 0; i < n; ++i) avail[i] = i;
    int rem = n;
    for (int p = 0; p < n; ++p) {
        int idx = L[p];
        perm[p] = avail[idx];
        for (int j = idx; j + 1 < rem; ++j) avail[j] = avail[j + 1];
        --rem;
    }
}

void perm_to_lehmer(const std::array<int, 10>& perm, int n, std::array<int, 10>& L) {
    for (int p = 0; p < n; ++p) {
        int cnt = 0;
        for (int q = p + 1; q < n; ++q) {
            if (perm[q] < perm[p]) ++cnt;
        }
        L[p] = cnt;
    }
}

inline void add_patterns_k3(const std::array<int, 10>& p, int n, int64_t* cnt) {
    for (int i0 = 0; i0 < n - 2; ++i0) {
        int v0 = p[i0];
        for (int i1 = i0 + 1; i1 < n - 1; ++i1) {
            int v1 = p[i1];
            int b1 = (v1 < v0) ? 2 : 0;
            for (int i2 = i1 + 1; i2 < n; ++i2) {
                int v2 = p[i2];
                int idx = b1 + ((v2 < v0) ? 2 : 0) + ((v2 < v1) ? 1 : 0);
                ++cnt[idx];
            }
        }
    }
}

inline void add_patterns_k4(const std::array<int, 10>& p, int n, int64_t* cnt) {
    for (int i0 = 0; i0 < n - 3; ++i0) {
        int v0 = p[i0];
        for (int i1 = i0 + 1; i1 < n - 2; ++i1) {
            int v1 = p[i1];
            int b1 = (v1 < v0) ? 6 : 0;
            for (int i2 = i1 + 1; i2 < n - 1; ++i2) {
                int v2 = p[i2];
                int b2 = b1 + ((v2 < v0) ? 6 : 0) + ((v2 < v1) ? 2 : 0);
                for (int i3 = i2 + 1; i3 < n; ++i3) {
                    int v3 = p[i3];
                    int idx = b2 + ((v3 < v0) ? 6 : 0) + ((v3 < v1) ? 2 : 0) + ((v3 < v2) ? 1 : 0);
                    ++cnt[idx];
                }
            }
        }
    }
}

inline void add_patterns_k5(const std::array<int, 10>& p, int n, int64_t* cnt) {
    for (int i0 = 0; i0 < n - 4; ++i0) {
        int v0 = p[i0];
        for (int i1 = i0 + 1; i1 < n - 3; ++i1) {
            int v1 = p[i1];
            int b1 = (v1 < v0) ? 24 : 0;
            for (int i2 = i1 + 1; i2 < n - 2; ++i2) {
                int v2 = p[i2];
                int b2 = b1 + ((v2 < v0) ? 24 : 0) + ((v2 < v1) ? 6 : 0);
                for (int i3 = i2 + 1; i3 < n - 1; ++i3) {
                    int v3 = p[i3];
                    int b3 = b2 + ((v3 < v0) ? 24 : 0) + ((v3 < v1) ? 6 : 0) + ((v3 < v2) ? 2 : 0);
                    for (int i4 = i3 + 1; i4 < n; ++i4) {
                        int v4 = p[i4];
                        int idx = b3 + ((v4 < v0) ? 24 : 0) + ((v4 < v1) ? 6 : 0)
                                     + ((v4 < v2) ? 2 : 0) + ((v4 < v3) ? 1 : 0);
                        ++cnt[idx];
                    }
                }
            }
        }
    }
}

int64_t calc_inv(const std::array<int, 10>& p, int n) {
    int64_t inv = 0;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if (p[j] < p[i]) ++inv;
        }
    }
    return inv;
}

int64_t calc_mid(const std::array<int, 10>& p, int n) {
    int64_t mid = 0;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            for (int l = j + 1; l < n; ++l) {
                int smaller = (p[j] < p[i]) + (p[l] < p[i]);
                if (smaller == 1) ++mid;
            }
        }
    }
    return mid;
}

int64_t mod_pow(int64_t a, int64_t e, int64_t mod) {
    int64_t r = 1;
    a %= mod;
    if (a < 0) a += mod;
    while (e > 0) {
        if (e & 1) r = (r * a) % mod;
        a = (a * a) % mod;
        e >>= 1;
    }
    return r;
}

int rank_mod_p(const std::vector<std::vector<int64_t>>& mat, int64_t mod) {
    if (mat.empty()) return 0;
    int R = static_cast<int>(mat.size());
    int C = static_cast<int>(mat[0].size());
    std::vector<std::vector<int64_t>> A(R, std::vector<int64_t>(C));
    for (int i = 0; i < R; ++i) {
        for (int j = 0; j < C; ++j) {
            int64_t x = mat[i][j] % mod;
            if (x < 0) x += mod;
            A[i][j] = x;
        }
    }
    int rank = 0;
    for (int col = 0; col < C && rank < R; ++col) {
        int piv = -1;
        for (int row = rank; row < R; ++row) {
            if (A[row][col] != 0) {
                piv = row;
                break;
            }
        }
        if (piv == -1) continue;
        if (piv != rank) std::swap(A[piv], A[rank]);
        int64_t inv_piv = mod_pow(A[rank][col], mod - 2, mod);
        for (int j = col; j < C; ++j) A[rank][j] = (A[rank][j] * inv_piv) % mod;
        for (int row = rank + 1; row < R; ++row) {
            int64_t factor = A[row][col];
            if (factor == 0) continue;
            A[row][col] = 0;
            for (int j = col + 1; j < C; ++j) {
                int64_t v = A[row][j] - (factor * A[rank][j]) % mod;
                if (v < 0) v += mod;
                A[row][j] = v;
            }
        }
        ++rank;
    }
    return rank;
}

std::vector<std::vector<int64_t>> build_digit_sum_basis(int k) {
    int kf = static_cast<int>(factorial(k));
    std::vector<std::vector<int64_t>> basis;
    basis.push_back(std::vector<int64_t>(kf, 1));
    std::array<int, 10> L{};
    for (int j = 0; j < k - 1; ++j) {
        for (int v = 1; v < k - j; ++v) {
            std::vector<int64_t> vec(kf, 0);
            for (int id = 0; id < kf; ++id) {
                id_to_lehmer(id, k, L);
                if (L[j] == v) vec[id] = 1;
            }
            basis.push_back(std::move(vec));
        }
    }
    return basis;
}

std::vector<int64_t> build_c_star_k5(int n, int64_t& scale_out) {
    int64_t d3 = binom(n - 3, 2);
    int64_t d4 = binom(n - 4, 1);
    int64_t d5 = binom(n - 5, 0);
    int64_t scale = std::lcm(d3, std::lcm(d4, d5));
    scale_out = scale;
    int64_t w[6] = {0, 0, 0, scale / d3, scale / d4, scale / d5};

    std::vector<int64_t> c(120, 0);
    std::array<int, 10> L{}, alpha{};
    for (int id = 0; id < 120; ++id) {
        id_to_lehmer(id, 5, L);
        lehmer_to_perm(L, 5, alpha);
        int64_t val = 0;
        for (int p1 = 0; p1 < 5; ++p1) {
            for (int p2 = p1 + 1; p2 < 5; ++p2) {
                if (alpha[p1] <= alpha[p2]) continue;
                unsigned maskS = (1u << p1) | (1u << p2);
                for (int q1 = 0; q1 < 5; ++q1) {
                    for (int q2 = q1 + 1; q2 < 5; ++q2) {
                        for (int q3 = q2 + 1; q3 < 5; ++q3) {
                            int smaller = (alpha[q2] < alpha[q1]) + (alpha[q3] < alpha[q1]);
                            if (smaller != 1) continue;
                            unsigned maskT = (1u << q1) | (1u << q2) | (1u << q3);
                            int u = std::popcount(maskS | maskT);
                            val += w[u];
                        }
                    }
                }
            }
        }
        c[id] = val;
    }
    return c;
}

struct OrbitData {
    int k = 0;
    int n = 0;
    int64_t P_n = 0;
    int64_t N_expected = 0;
    int64_t total_perms_visited = 0;
    bool all_lengths_ok = true;
    bool all_pattern_totals_ok = true;
    bool pointwise_c_star_ok = true;
    std::vector<std::vector<int64_t>> orbit_sums;
    std::vector<int64_t> inv_mid_sums;
};

OrbitData compute_all_orbits(int k, int n, bool track_inv_mid = false,
                             const std::vector<int64_t>* c_star_scaled = nullptr,
                             int64_t c_star_scale = 1) {
    OrbitData res;
    res.k = k;
    res.n = n;
    int64_t fact_n = factorial(n);
    int64_t kf = factorial(k);
    res.P_n = period_P(n);
    res.N_expected = fact_n / res.P_n;
    int64_t expected_orbit_pat_total = res.P_n * binom(n, k);

    std::vector<uint8_t> visited(static_cast<size_t>(fact_n), 0);
    std::array<int, 10> L{}, perm{};

    for (int64_t start_id = 0; start_id < fact_n; ++start_id) {
        if (visited[static_cast<size_t>(start_id)]) continue;
        id_to_lehmer(start_id, n, L);

        std::vector<int64_t> sums(static_cast<size_t>(kf), 0);
        int64_t im_sum = 0;
        int64_t len = 0;
        bool is_first_orbit = res.orbit_sums.empty();

        while (true) {
            int64_t cur_id = lehmer_to_id(L, n);
            if (visited[static_cast<size_t>(cur_id)]) {
                if (cur_id != start_id) res.all_lengths_ok = false;
                break;
            }
            visited[static_cast<size_t>(cur_id)] = 1;
            ++len;
            ++res.total_perms_visited;

            lehmer_to_perm(L, n, perm);
            if (is_first_orbit && k == 5 && c_star_scaled != nullptr) {
                std::array<int64_t, 120> single_cnt{};
                add_patterns_k5(perm, n, single_cnt.data());
                int64_t lhs = 0;
                for (int idx = 0; idx < 120; ++idx) {
                    sums[idx] += single_cnt[idx];
                    lhs += single_cnt[idx] * (*c_star_scaled)[idx];
                }
                int64_t im = calc_inv(perm, n) * calc_mid(perm, n);
                im_sum += im;
                if (lhs != c_star_scale * im) res.pointwise_c_star_ok = false;
            } else {
                if (k == 3) add_patterns_k3(perm, n, sums.data());
                else if (k == 4) add_patterns_k4(perm, n, sums.data());
                else if (k == 5) add_patterns_k5(perm, n, sums.data());
                if (track_inv_mid) im_sum += calc_inv(perm, n) * calc_mid(perm, n);
            }

            for (int p = 0; p < n; ++p) {
                ++L[p];
                if (L[p] == n - p) L[p] = 0;
            }
        }

        if (len != res.P_n) res.all_lengths_ok = false;
        int64_t tot = 0;
        for (int64_t x : sums) tot += x;
        if (tot != expected_orbit_pat_total) res.all_pattern_totals_ok = false;

        res.orbit_sums.push_back(std::move(sums));
        if (track_inv_mid) res.inv_mid_sums.push_back(im_sum);
    }
    return res;
}

struct CheckReport {
    bool accepted = false;
    int num_orbits = 0;
    int rank_p1 = -1;
    int rank_p2 = -1;
    int basis_rank_p1 = -1;
    int dim_upper = -1;
    int dim_lower = -1;
    bool basis_exact_homomesic = false;
    int basis_fail_count = 0;
};

CheckReport verify_homomesic_space(
    const std::vector<std::vector<int64_t>>& orbit_sums,
    int k_fact,
    int expected_dim,
    const std::vector<std::vector<int64_t>>& basis,
    bool check_exact_basis)
{
    CheckReport rep;
    rep.num_orbits = static_cast<int>(orbit_sums.size());
    if (rep.num_orbits == 0) return rep;

    std::vector<std::vector<int64_t>> delta(rep.num_orbits - 1, std::vector<int64_t>(k_fact));
    for (int o = 1; o < rep.num_orbits; ++o) {
        for (int j = 0; j < k_fact; ++j) {
            delta[o - 1][j] = orbit_sums[o][j] - orbit_sums[0][j];
        }
    }

    rep.rank_p1 = rank_mod_p(delta, PRIME1);
    rep.rank_p2 = rank_mod_p(delta, PRIME2);
    int best_rank = std::max(rep.rank_p1, rep.rank_p2);
    rep.dim_upper = k_fact - best_rank;

    if (check_exact_basis) {
        rep.basis_rank_p1 = rank_mod_p(basis, PRIME1);
        rep.basis_exact_homomesic = true;
        rep.basis_fail_count = 0;
        for (const auto& v : basis) {
            int64_t ref = 0;
            for (int j = 0; j < k_fact; ++j) ref += orbit_sums[0][j] * v[j];
            bool ok = true;
            for (int o = 1; o < rep.num_orbits; ++o) {
                int64_t s = 0;
                for (int j = 0; j < k_fact; ++j) s += orbit_sums[o][j] * v[j];
                if (s != ref) {
                    ok = false;
                    break;
                }
            }
            if (!ok) {
                rep.basis_exact_homomesic = false;
                ++rep.basis_fail_count;
            }
        }
        rep.dim_lower = rep.basis_exact_homomesic ? rep.basis_rank_p1 : -1;
        rep.accepted = (rep.rank_p1 == rep.rank_p2)
                    && (static_cast<int>(basis.size()) == expected_dim)
                    && rep.basis_exact_homomesic
                    && (rep.basis_rank_p1 == expected_dim)
                    && (rep.dim_upper == expected_dim);
    } else {
        rep.dim_lower = k_fact - (rep.num_orbits - 1);
        rep.accepted = (rep.rank_p1 == rep.rank_p2)
                    && (rep.dim_upper == expected_dim)
                    && (rep.dim_lower == expected_dim);
    }
    return rep;
}

bool check_s8_18_orbits_certificate(int& rank_p1_out, int& rank_p2_out) {
    const int64_t P8 = period_P(8);
    std::vector<std::vector<int64_t>> sums18;
    std::array<int, 10> perm{};
    bool all_closed = true;

    for (int a = 0; a <= 2; ++a) {
        for (int b = 0; b <= 2; ++b) {
            for (int e = 0; e <= 1; ++e) {
                std::array<int, 10> L = {0, 0, 0, 0, a, b, e, 0, 0, 0};
                std::array<int, 10> startL = L;
                std::vector<int64_t> sums(24, 0);
                for (int64_t step = 0; step < P8; ++step) {
                    lehmer_to_perm(L, 8, perm);
                    add_patterns_k4(perm, 8, sums.data());
                    for (int p = 0; p < 8; ++p) {
                        ++L[p];
                        if (L[p] == 8 - p) L[p] = 0;
                    }
                }
                if (L != startL) all_closed = false;
                sums18.push_back(std::move(sums));
            }
        }
    }

    std::vector<std::vector<int64_t>> delta(17, std::vector<int64_t>(24));
    for (int i = 1; i < 18; ++i) {
        for (int j = 0; j < 24; ++j) delta[i - 1][j] = sums18[i][j] - sums18[0][j];
    }
    rank_p1_out = rank_mod_p(delta, PRIME1);
    rank_p2_out = rank_mod_p(delta, PRIME2);
    return all_closed && rank_p1_out == 17 && rank_p2_out == 17;
}

bool check_24_digit_subsets_k4_s8(const std::vector<std::vector<int64_t>>& s8_orbits, int& count_out) {
    std::vector<uint32_t> masks;
    std::array<int, 10> L{};
    for (int j = 0; j < 4; ++j) {
        int vals = 4 - j;
        for (int vmask = 0; vmask < (1 << vals); ++vmask) {
            uint32_t pat_mask = 0;
            for (int id = 0; id < 24; ++id) {
                id_to_lehmer(id, 4, L);
                if ((vmask >> L[j]) & 1) pat_mask |= (1u << id);
            }
            masks.push_back(pat_mask);
        }
    }
    std::sort(masks.begin(), masks.end());
    masks.erase(std::unique(masks.begin(), masks.end()), masks.end());
    count_out = static_cast<int>(masks.size());

    bool all_hom = true;
    for (uint32_t m : masks) {
        int64_t ref = 0;
        for (int id = 0; id < 24; ++id) {
            if ((m >> id) & 1u) ref += s8_orbits[0][id];
        }
        for (size_t o = 1; o < s8_orbits.size(); ++o) {
            int64_t s = 0;
            for (int id = 0; id < 24; ++id) {
                if ((m >> id) & 1u) s += s8_orbits[o][id];
            }
            if (s != ref) all_hom = false;
        }
    }
    return (count_out == 24) && all_hom;
}

bool check_theta_k5_n9(int& rank_p1_out, int& rank_p2_out, bool& strict_dd_out) {
    // 5 * Theta_9 = 50 * I + 5 * B + L on Q^{S_5}
    constexpr int k = 5;
    constexpr int n = 9;
    constexpr int kf = 120;
    constexpr int denom = n - k + 1; // 5

    // Precompute m(beta, gamma) for beta in S_4 (24) and gamma in S_5 (120)
    std::vector<std::vector<int64_t>> m_table(24, std::vector<int64_t>(kf, 0));
    std::array<int, 10> Lg{}, gamma{}, sub{}, Lb{};
    for (int gid = 0; gid < kf; ++gid) {
        id_to_lehmer(gid, k, Lg);
        lehmer_to_perm(Lg, k, gamma);
        for (int rem = 0; rem < k; ++rem) {
            int idx = 0;
            for (int t = 0; t < k; ++t) {
                if (t != rem) sub[idx++] = gamma[t];
            }
            perm_to_lehmer(sub, k - 1, Lb);
            int64_t bid = lehmer_to_id(Lb, k - 1);
            ++m_table[static_cast<size_t>(bid)][static_cast<size_t>(gid)];
        }
    }

    std::vector<std::vector<int64_t>> M(kf, std::vector<int64_t>(kf, 0));
    std::array<int, 10> La{}, alpha{}, ai{}, Lai{}, tail{};
    for (int col = 0; col < kf; ++col) {
        id_to_lehmer(col, k, La);
        lehmer_to_perm(La, k, alpha);

        // (n-k+1)*(n+1)*I
        M[col][col] += static_cast<int64_t>(denom) * (n + 1);

        // (n-k+1)*B
        for (int i = 0; i < k; ++i) {
            for (int t = 0; t < i; ++t) ai[t] = alpha[t + 1];
            ai[i] = alpha[0];
            for (int t = i + 1; t < k; ++t) ai[t] = alpha[t];
            perm_to_lehmer(ai, k, Lai);
            int row = static_cast<int>(lehmer_to_id(Lai, k));
            M[row][col] += denom;
        }

        // L
        for (int t = 0; t < k - 1; ++t) tail[t] = alpha[t + 1];
        perm_to_lehmer(tail, k - 1, Lb);
        int64_t beta_id = lehmer_to_id(Lb, k - 1);
        for (int row = 0; row < kf; ++row) {
            M[row][col] += m_table[static_cast<size_t>(beta_id)][static_cast<size_t>(row)];
        }
    }

    strict_dd_out = true;
    for (int col = 0; col < kf; ++col) {
        int64_t off_sum = 0;
        for (int row = 0; row < kf; ++row) {
            if (M[row][col] < 0) strict_dd_out = false;
            if (row != col) off_sum += M[row][col];
        }
        if (M[col][col] <= off_sum) strict_dd_out = false;
    }

    rank_p1_out = rank_mod_p(M, PRIME1);
    rank_p2_out = rank_mod_p(M, PRIME2);
    return strict_dd_out && rank_p1_out == kf && rank_p2_out == kf;
}

} // namespace

int main() {
    // 0. Sanity check: Lehmer code <-> permutation bijection on S_5
    bool bijection_ok = true;
    {
        std::array<int, 10> L{}, perm{}, L2{};
        for (int id = 0; id < 120; ++id) {
            id_to_lehmer(id, 5, L);
            lehmer_to_perm(L, 5, perm);
            perm_to_lehmer(perm, 5, L2);
            if (lehmer_to_id(L2, 5) != id) bijection_ok = false;
        }
    }

    // 1. MAIN FINITE CLAIM: k = 5, n = 9 (all 144 orbits of S_9)
    int64_t c_star_scale = 1;
    std::vector<int64_t> c_star_5_9 = build_c_star_k5(9, c_star_scale);
    std::vector<std::vector<int64_t>> d5_basis = build_digit_sum_basis(5);
    std::vector<std::vector<int64_t>> full_basis_5_9 = d5_basis;
    full_basis_5_9.push_back(c_star_5_9);

    OrbitData orb_5_9 = compute_all_orbits(5, 9, true, &c_star_5_9, c_star_scale);
    CheckReport rep_5_9 = verify_homomesic_space(orb_5_9.orbit_sums, 120, 12, full_basis_5_9, true);

    // Check Theorem 4 (exact orbit sum of inv*mid on all 144 orbits of S_9) and match with c*_{5,9}
    int64_t expected_im_orbit_sum_s9 = (orb_5_9.P_n * 9LL * 8LL * binom(9, 3)) / 12LL; // 2520 * 504 = 1270080
    bool inv_mid_s9_ok = (static_cast<int>(orb_5_9.inv_mid_sums.size()) == 144);
    for (int o = 0; o < static_cast<int>(orb_5_9.orbit_sums.size()); ++o) {
        if (orb_5_9.inv_mid_sums[o] != expected_im_orbit_sum_s9) inv_mid_s9_ok = false;
        int64_t dot = 0;
        for (int j = 0; j < 120; ++j) dot += orb_5_9.orbit_sums[o][j] * c_star_5_9[j];
        if (dot != c_star_scale * expected_im_orbit_sum_s9) inv_mid_s9_ok = false;
    }

    int theta9_r1 = -1, theta9_r2 = -1;
    bool theta9_dd = false;
    bool theta9_ok = check_theta_k5_n9(theta9_r1, theta9_r2, theta9_dd);

    bool main_ok = bijection_ok
                && (orb_5_9.total_perms_visited == 362880)
                && (static_cast<int>(orb_5_9.orbit_sums.size()) == 144)
                && orb_5_9.all_lengths_ok
                && orb_5_9.all_pattern_totals_ok
                && orb_5_9.pointwise_c_star_ok
                && inv_mid_s9_ok
                && rep_5_9.accepted
                && theta9_ok;

    std::cout << "[MAIN k=5, n=9] orbits=" << orb_5_9.orbit_sums.size()
              << " perms=" << orb_5_9.total_perms_visited
              << " rank_p1=" << rep_5_9.rank_p1
              << " rank_p2=" << rep_5_9.rank_p2
              << " basis_rank=" << rep_5_9.basis_rank_p1
              << " basis_exact_homomesic=" << (rep_5_9.basis_exact_homomesic ? "true" : "false")
              << " dim_H(5,9)=[" << rep_5_9.dim_lower << "," << rep_5_9.dim_upper << "]"
              << " inv_mid_orbit_sum=" << expected_im_orbit_sum_s9
              << " inv_mid_ok=" << (inv_mid_s9_ok ? "true" : "false")
              << " pointwise_c_star_ok=" << (orb_5_9.pointwise_c_star_ok ? "true" : "false")
              << " theta9_dd=" << (theta9_dd ? "true" : "false")
              << " theta9_rank=" << theta9_r1
              << " main_ok=" << (main_ok ? "true" : "false") << "\n";

    // 2. COMPANION FINITE TABLE & ABSTRACT CLAIMS (Section 4 and Section 6, n <= 9)
    bool companion_ok = true;
    std::ostringstream table_log;

    // k = 3: n = 3..8, expected dims: 6, 5, 5, 4, 4, 4
    std::vector<std::vector<int64_t>> d3_basis = build_digit_sum_basis(3);
    const int exp_k3[6] = {6, 5, 5, 4, 4, 4};
    for (int n = 3; n <= 8; ++n) {
        OrbitData od = compute_all_orbits(3, n);
        bool use_basis = (n >= 6);
        CheckReport r = verify_homomesic_space(od.orbit_sums, 6, exp_k3[n - 3], d3_basis, use_basis);
        bool ok = (od.total_perms_visited == factorial(n)) && od.all_lengths_ok && od.all_pattern_totals_ok && r.accepted;
        if (!ok) companion_ok = false;
        std::cout << "[TABLE k=3, n=" << n << "] orbits=" << od.orbit_sums.size()
                  << " rank=" << r.rank_p1 << " dim=" << r.dim_upper
                  << " expected=" << exp_k3[n - 3] << " ok=" << (ok ? "true" : "false") << "\n";
    }

    // k = 4: n = 4..8, expected dims: 23, 23, 13, 13, 7
    std::vector<std::vector<int64_t>> d4_basis = build_digit_sum_basis(4);
    const int exp_k4[5] = {23, 23, 13, 13, 7};
    int dim_4_7 = -1, dim_4_8 = -1;
    int subsets_count = 0;
    bool subsets_ok = false;
    for (int n = 4; n <= 8; ++n) {
        OrbitData od = compute_all_orbits(4, n);
        bool use_basis = (n >= 8);
        CheckReport r = verify_homomesic_space(od.orbit_sums, 24, exp_k4[n - 4], d4_basis, use_basis);
        bool ok = (od.total_perms_visited == factorial(n)) && od.all_lengths_ok && od.all_pattern_totals_ok && r.accepted;
        if (!ok) companion_ok = false;
        if (n == 7) dim_4_7 = r.dim_upper;
        if (n == 8) {
            dim_4_8 = r.dim_upper;
            subsets_ok = check_24_digit_subsets_k4_s8(od.orbit_sums, subsets_count);
            if (!subsets_ok) companion_ok = false;
        }
        std::cout << "[TABLE k=4, n=" << n << "] orbits=" << od.orbit_sums.size()
                  << " rank=" << r.rank_p1 << " dim=" << r.dim_upper
                  << " expected=" << exp_k4[n - 4] << " ok=" << (ok ? "true" : "false") << "\n";
    }

    int s8_18_r1 = -1, s8_18_r2 = -1;
    bool s8_18_ok = check_s8_18_orbits_certificate(s8_18_r1, s8_18_r2);
    if (!s8_18_ok) companion_ok = false;
    std::cout << "[CERT k=4, n=8, 18 orbits] rank_p1=" << s8_18_r1
              << " rank_p2=" << s8_18_r2 << " ok=" << (s8_18_ok ? "true" : "false")
              << " digit_subsets=" << subsets_count << " subsets_ok=" << (subsets_ok ? "true" : "false") << "\n";

    // k = 5: n = 5..8, expected dims: 119, 109, 109, 73
    const int exp_k5[4] = {119, 109, 109, 73};
    int dim_5_8 = -1;
    for (int n = 5; n <= 8; ++n) {
        OrbitData od = compute_all_orbits(5, n);
        CheckReport r = verify_homomesic_space(od.orbit_sums, 120, exp_k5[n - 5], d5_basis, false);
        bool ok = (od.total_perms_visited == factorial(n)) && od.all_lengths_ok && od.all_pattern_totals_ok && r.accepted;
        if (!ok) companion_ok = false;
        if (n == 8) dim_5_8 = r.dim_upper;
        std::cout << "[TABLE k=5, n=" << n << "] orbits=" << od.orbit_sums.size()
                  << " rank=" << r.rank_p1 << " dim=" << r.dim_upper
                  << " expected=" << exp_k5[n - 5] << " ok=" << (ok ? "true" : "false") << "\n";
    }

    // 3. NEGATIVE CONTROLS (exact same verify_homomesic_space procedure)
    // Control 1: Corrupted basis vector (perturb 15*c*_{5,9}[0] by +1)
    auto corrupted_basis = full_basis_5_9;
    corrupted_basis.back()[0] += 1;
    CheckReport ctrl1 = verify_homomesic_space(orb_5_9.orbit_sums, 120, 12, corrupted_basis, true);

    // Control 2: Shifted claimed dimension (claim dim H(5,9) = 11 with D_5 alone)
    CheckReport ctrl2 = verify_homomesic_space(orb_5_9.orbit_sums, 120, 11, d5_basis, true);

    // Control 3: Corrupted orbit-sum matrix (perturb orbit_sums[1][0] by +1)
    auto corrupted_sums = orb_5_9.orbit_sums;
    corrupted_sums[1][0] += 1;
    CheckReport ctrl3 = verify_homomesic_space(corrupted_sums, 120, 12, full_basis_5_9, true);

    bool controls_rejected = (!ctrl1.accepted) && (!ctrl2.accepted) && (!ctrl3.accepted);
    std::cout << "[CONTROL 1 corrupted c*] accepted=" << (ctrl1.accepted ? "true" : "false")
              << " basis_fail_count=" << ctrl1.basis_fail_count << "\n";
    std::cout << "[CONTROL 2 shifted dim=11] accepted=" << (ctrl2.accepted ? "true" : "false")
              << " dim_upper=" << ctrl2.dim_upper << "\n";
    std::cout << "[CONTROL 3 corrupted orbit_sums] accepted=" << (ctrl3.accepted ? "true" : "false")
              << " rank_p1=" << ctrl3.rank_p1 << " basis_fail_count=" << ctrl3.basis_fail_count << "\n";

    std::string result_str = (main_ok && companion_ok) ? "HOLDS" : "FAILS";
    std::string control_str = controls_rejected ? "REJECTED" : "ACCEPTED";

    std::ostringstream numbers;
    numbers << "S9_orbits=" << orb_5_9.orbit_sums.size()
            << ", S9_perms=" << orb_5_9.total_perms_visited
            << ", rank_k5_n9_p1=" << rep_5_9.rank_p1
            << ", rank_k5_n9_p2=" << rep_5_9.rank_p2
            << ", basis_rank_k5_n9=" << rep_5_9.basis_rank_p1
            << ", dim_H(5,9)=" << rep_5_9.dim_upper
            << ", inv_mid_S9_orbit_sum=" << expected_im_orbit_sum_s9
            << ", Theta9_rank=" << theta9_r1
            << ", dim_H(4,7)=" << dim_4_7
            << ", dim_H(4,8)=" << dim_4_8
            << ", S8_18orb_rank=" << s8_18_r1
            << ", dim_H(5,8)=" << dim_5_8
            << ", ctrl_accepted=(" << ctrl1.accepted << "," << ctrl2.accepted << "," << ctrl3.accepted << ")";

    std::cout << "{\"result\": \"" << result_str << "\", "
              << "\"checked\": \"Exact orbit sums on all 144 orbits of S_9 for k=5 (362880 perms), exact homomesy and linear independence of D_5 + Q*c*_{5,9}, rank mod 2^31-1 and 10^9+7, exact orbit average of inv*mid on S_9, Theta_9 invertibility/diagonal dominance, plus all Section 6 dimensions for k=3 (n=3..8), k=4 (n=4..8, 18-orbit certificate, 24 digit subsets), and k=5 (n=5..8)\", "
              << "\"not_checked\": \"Analytic induction over infinitely many n >= 10 (Theorem 6) and the optional redundant n=10 column of Section 6\", "
              << "\"control\": \"" << control_str << "\", "
              << "\"numbers\": \"" << numbers.str() << "\"}\n";
    return 0;
}
