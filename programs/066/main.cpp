// Independent verification of Foulkes' conjecture ([s_lambda] h_a[h_b] <= [s_lambda] h_b[h_a])
// for pairs (a, b) with ab < 168, including the newly claimed orders a = 7, 8, 9, 10.
// Built strictly from the mathematical definitions: Newton's identity for plethysms
//   j * h_j[h_d] = sum_{i=1}^j h_d(x_1^i, ..., x_r^i) * h_{j-i}[h_d]
// evaluated in the Schur basis via residue-grouped interlacing signed strips modulo P = 2^107 - 1,
// paired with an exact big-integer double-coset upper bound proving F_b(lambda) < P.
//
// Compile: g++ -O2 -std=c++20 -o check_foulkes check_foulkes.cpp
// Run:     ./check_foulkes

#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

static constexpr u128 MOD = (u128(1) << 107) - 1; // Mersenne prime 2^107 - 1
static constexpr int MAX_R = 12;
static constexpr int MAX_W = 180;
static constexpr int MAX_D = 180;

static u64 P_part[MAX_R + 1][MAX_W + 1];

static inline u128 addmod(u128 a, u128 b) {
    u128 s = a + b;
    if (s >= MOD) s -= MOD;
    return s;
}

static inline u128 submod(u128 a, u128 b) {
    return (a >= b) ? (a - b) : (a + MOD - b);
}

static inline u128 negmod(u128 a) {
    return a ? (MOD - a) : 0;
}

static std::string u128_to_str(u128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back(char('0' + (int)(v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

static void init_partitions() {
    std::memset(P_part, 0, sizeof(P_part));
    P_part[0][0] = 1;
    for (int m = 1; m <= MAX_R; ++m) {
        for (int s = 0; s <= MAX_W; ++s) {
            P_part[m][s] = P_part[m - 1][s] + (s >= m ? P_part[m][s - m] : 0);
        }
    }
}

// Canonical rank of a partition lam[0] >= lam[1] >= ... >= lam[r-1] >= 0 of sum N
// into at most r parts (0 <= rank < P_part[r][N]).
static inline size_t rank_partition(const int* lam, int r, int N) {
    size_t idx = 0;
    int prev = 0;
    int rem = N;
    for (int m = r; m >= 2; --m) {
        int diff = lam[m - 1] - prev;
        if (diff > 0) {
            idx += (size_t)(P_part[m][rem] - P_part[m][rem - m * diff]);
            rem -= m * diff;
            prev = lam[m - 1];
        }
    }
    return idx;
}

// Rigorous double-coset bound:
//   F_b(lambda)^2 <= sum_mu F_b(mu)^2 <= binom(M + a - 2, a - 1),
// where M = binom(a + b - 1, a - 1).
// Returns true iff this exact upper bound on F_b(lambda)^2 is strictly less than 2^212 < MOD^2,
// proving F_b(lambda) < MOD so least nonnegative residues mod MOD are exact on the source side.
static bool check_double_coset_bound(int a, int b, int& out_bits_sq) {
    u128 M = 1;
    for (int k = 1; k <= a - 1; ++k) {
        M = M * (u128)(b + k) / (u128)k;
    }
    std::vector<u64> limbs = {1};
    for (int k = 1; k <= a - 1; ++k) {
        u64 mult = (u64)(M - 1 + (u128)k);
        u128 carry = 0;
        for (u64& limb : limbs) {
            u128 cur = (u128)limb * mult + carry;
            limb = (u64)cur;
            carry = cur >> 64;
        }
        if (carry) limbs.push_back((u64)carry);
        u128 rem = 0;
        for (int i = (int)limbs.size() - 1; i >= 0; --i) {
            u128 cur = (rem << 64) | limbs[i];
            limbs[i] = (u64)(cur / (u64)k);
            rem = cur % (u64)k;
        }
        assert(rem == 0);
        while (limbs.size() > 1 && limbs.back() == 0) limbs.pop_back();
    }
    int bits = 0;
    if (!(limbs.size() == 1 && limbs[0] == 0)) {
        bits = (int)(limbs.size() - 1) * 64 + (64 - __builtin_clzll(limbs.back()));
    }
    out_bits_sq = bits;
    // MOD = 2^107 - 1 => MOD^2 > 2^213 > 2^212.
    return bits <= 212;
}

class PlethysmEngine {
public:
    int r;
    int max_d;
    int cur_j = 0, cur_i = 0, cur_d = 0, cur_jd = 0;
    int ng = 0;
    int comp_res[MAX_R]{};
    int comp_sz[MAX_R]{};
    int pos[MAX_R]{};
    int base[MAX_R]{};
    int cur_tuple[MAX_R]{};
    u64 N[MAX_R + 1][MAX_W + 1]{};

    std::vector<u128> in_root;
    std::vector<std::vector<std::vector<u128>>> buf;

    PlethysmEngine(int r_, int max_d_) : r(r_), max_d(max_d_) {
        assert(r >= 2 && r <= MAX_R);
        assert(max_d >= 1 && max_d <= MAX_D);
        buf.resize(r - 1);
        for (int lvl = 0; lvl < r - 1; ++lvl) {
            buf[lvl].resize(max_d + 1);
        }
    }

    // Gather T_{j-i} into canonical input tuple order with sorting sign epsilon(U).
    void gather_dfs(int m, int s, int v_min, const u128* T_prev, size_t& out_pos) {
        if (m == 1) {
            cur_tuple[0] = s;
            int U[MAX_R];
            for (int k = 0; k < r; ++k) U[k] = base[k] + cur_i * cur_tuple[k];
            int swaps = 0;
            for (int a = 1; a < r; ++a) {
                int val = U[a];
                int b = a - 1;
                while (b >= 0 && U[b] < val) {
                    U[b + 1] = U[b];
                    --b;
                    ++swaps;
                }
                U[b + 1] = val;
            }
            int mu[MAX_R];
            for (int k = 0; k < r; ++k) mu[k] = U[k] - (r - 1 - k);
            size_t idx = rank_partition(mu, r, (cur_j - cur_i) * cur_d);
            u128 v = T_prev[idx];
            in_root[out_pos++] = (swaps & 1) ? negmod(v) : v;
            return;
        }
        int h = pos[m - 1];
        int v_max = s / h;
        bool next_is_v = (h > 1);
        for (int v = v_min; v <= v_max; ++v) {
            cur_tuple[m - 1] = v;
            gather_dfs(m - 1, s - v, next_is_v ? v : 0, T_prev, out_pos);
        }
    }

    // Recursive slice-batched interlacing sum over all tuples alpha <= eta (interlacing per residue group).
    void dp_dfs(int m, int s, int v_min, int q_max,
                const u128* const* in_ptr, const size_t* in_len,
                bool is_i1, u128* T_cur, size_t& out_i1_idx) {
        if (m == 1) {
            u128 sum = 0;
            int qlim = std::min(q_max, s - v_min);
            for (int q = 0; q <= qlim; ++q) {
                if (in_ptr[q] != nullptr) {
                    sum = addmod(sum, in_ptr[q][0]);
                }
            }
            if (is_i1) {
                T_cur[out_i1_idx] = addmod(T_cur[out_i1_idx], sum);
                ++out_i1_idx;
                return;
            }
            if (sum == 0) return;
            cur_tuple[0] = s;
            int L[MAX_R];
            for (int k = 0; k < r; ++k) L[k] = base[k] + cur_i * cur_tuple[k];
            int swaps = 0;
            for (int a = 1; a < r; ++a) {
                int val = L[a];
                int b = a - 1;
                while (b >= 0 && L[b] < val) {
                    L[b + 1] = L[b];
                    --b;
                    ++swaps;
                }
                L[b + 1] = val;
            }
            int lam[MAX_R];
            for (int k = 0; k < r; ++k) lam[k] = L[k] - (r - 1 - k);
            size_t idx = rank_partition(lam, r, cur_jd);
            if (swaps & 1) {
                T_cur[idx] = submod(T_cur[idx], sum);
            } else {
                T_cur[idx] = addmod(T_cur[idx], sum);
            }
            return;
        }

        int h = pos[m - 1];
        int v_max = s / h;
        if (v_max < v_min) return;

        auto& my_buf = buf[m - 2];
        size_t in_off[MAX_D + 1];
        const u128* c_ptr[MAX_D + 1];
        size_t c_len[MAX_D + 1];
        for (int q = 0; q <= q_max; ++q) {
            in_off[q] = 0;
            c_ptr[q] = nullptr;
            c_len[q] = 0;
        }

        bool next_is_v = (h > 1);
        for (int v = v_min; v <= v_max; ++v) {
            int hv = h * v;
            int new_q_max = -1;
            for (int qp = 0; qp <= q_max; ++qp) {
                int rem_w = s - qp - hv;
                if (rem_w < 0) {
                    c_ptr[qp] = nullptr;
                    c_len[qp] = 0;
                    continue;
                }
                size_t len = (size_t)N[m - 1][rem_w];
                bool has_prev = (v > v_min && qp + 1 <= q_max && c_ptr[qp + 1] != nullptr);
                bool has_in = (in_ptr[qp] != nullptr);

                if (!has_prev && !has_in) {
                    c_ptr[qp] = nullptr;
                    c_len[qp] = 0;
                    continue;
                }

                auto& dst = my_buf[qp];
                if (dst.size() < len) dst.resize(len);
                u128* dp = dst.data();

                if (has_prev && has_in) {
                    const u128* pp = c_ptr[qp + 1] + (c_len[qp + 1] - len);
                    const u128* ip = in_ptr[qp] + in_off[qp];
                    for (size_t t = 0; t < len; ++t) {
                        dp[t] = addmod(pp[t], ip[t]);
                    }
                    in_off[qp] += len;
                } else if (has_prev) {
                    const u128* pp = c_ptr[qp + 1] + (c_len[qp + 1] - len);
                    std::memcpy(dp, pp, len * sizeof(u128));
                } else {
                    const u128* ip = in_ptr[qp] + in_off[qp];
                    std::memcpy(dp, ip, len * sizeof(u128));
                    in_off[qp] += len;
                }
                c_ptr[qp] = dp;
                c_len[qp] = len;
                new_q_max = qp;
            }

            if (new_q_max >= 0) {
                cur_tuple[m - 1] = v;
                dp_dfs(m - 1, s - v, next_is_v ? v : 0, new_q_max,
                       c_ptr, c_len, is_i1, T_cur, out_i1_idx);
            } else if (is_i1) {
                out_i1_idx += (size_t)N[m - 1][s - hv];
            }
        }
    }

    void process_composition(int w, const u128* T_prev, u128* T_cur) {
        int idx = 0;
        for (int g = 0; g < ng; ++g) {
            int c = comp_res[g];
            int h = comp_sz[g];
            for (int u = 0; u < h; ++u) {
                pos[idx] = u + 1;
                base[idx] = c + cur_i * (h - 1 - u);
                ++idx;
            }
        }
        assert(idx == r);

        for (int s = 0; s <= w; ++s) N[0][s] = 0;
        N[0][0] = 1;
        for (int m = 1; m <= r; ++m) {
            int step = pos[m - 1];
            for (int s = 0; s <= w; ++s) {
                N[m][s] = N[m - 1][s] + (s >= step ? N[m][s - step] : 0);
            }
        }

        const u128* root_ptr[MAX_D + 1];
        size_t root_len[MAX_D + 1];
        for (int q = 0; q <= cur_d; ++q) {
            root_ptr[q] = nullptr;
            root_len[q] = 0;
        }

        size_t in_sz = (size_t)N[r][w - cur_d];
        if (cur_i == 1) {
            root_ptr[cur_d] = T_prev;
            root_len[cur_d] = in_sz;
            size_t out_i1_idx = 0;
            dp_dfs(r, w, 0, cur_d, root_ptr, root_len, true, T_cur, out_i1_idx);
            assert(out_i1_idx == (size_t)N[r][w]);
        } else {
            if (in_root.size() < in_sz) in_root.resize(in_sz);
            size_t out_pos = 0;
            gather_dfs(r, w - cur_d, 0, T_prev, out_pos);
            assert(out_pos == in_sz);
            root_ptr[cur_d] = in_root.data();
            root_len[cur_d] = in_sz;
            size_t dummy = 0;
            dp_dfs(r, w, 0, cur_d, root_ptr, root_len, false, T_cur, dummy);
        }
    }

    // Enumerate weak compositions of r into cur_i residue classes with zero-tuple sum Z <= Z_max
    // and Z == target_sum (mod cur_i).
    void comp_dfs(int c, int rem, int Z_cur, int target_sum, int Z_max,
                  const u128* T_prev, u128* T_cur) {
        if (rem == 0) {
            if ((target_sum - Z_cur) % cur_i == 0) {
                int w = (target_sum - Z_cur) / cur_i;
                process_composition(w, T_prev, T_cur);
            }
            return;
        }
        if (c == cur_i) return;
        int slots = cur_i - c;
        int min_add = (rem <= slots) ? (rem * c + rem * (rem - 1) / 2) : (rem * c);
        if (Z_cur + min_add > Z_max) return;

        for (int m = 0; m <= rem; ++m) {
            int add = c * m + cur_i * (m * (m - 1) / 2);
            if (Z_cur + add > Z_max) break;
            if (m > 0) {
                comp_res[ng] = c;
                comp_sz[ng] = m;
                ++ng;
            }
            comp_dfs(c + 1, rem - m, Z_cur + add, target_sum, Z_max, T_prev, T_cur);
            if (m > 0) --ng;
        }
    }

    // Compute layer T[j] = h_j[h_d] in r variables, given T[0..j-1].
    void compute_next_layer(int j, int d, std::vector<std::vector<u128>>& T) {
        cur_j = j;
        cur_d = d;
        cur_jd = j * d;
        assert(cur_jd <= MAX_W && d <= max_d);
        size_t out_sz = (size_t)P_part[r][cur_jd];
        T[j].assign(out_sz, 0);
        u128* T_cur = T[j].data();

        // i = 1
        cur_i = 1;
        ng = 1;
        comp_res[0] = 0;
        comp_sz[0] = r;
        process_composition(cur_jd, T[j - 1].data(), T_cur);

        // i = 2 .. j
        int target_sum = cur_jd + r * (r - 1) / 2;
        for (int i = 2; i <= j; ++i) {
            cur_i = i;
            int Z_max = target_sum - i * d;
            if (Z_max < 0) continue;
            ng = 0;
            comp_dfs(0, r, 0, target_sum, Z_max, T[j - i].data(), T_cur);
        }

        // Exact division by j modulo MOD
        if (j > 1) {
            u64 uj = (u64)j;
            u64 pm = (u64)(MOD % uj);
            u64 inv_pm = 0;
            for (u64 t = 1; t < uj; ++t) {
                if ((pm * t) % uj == 1) {
                    inv_pm = t;
                    break;
                }
            }
            assert(inv_pm != 0);
            for (size_t k = 0; k < out_sz; ++k) {
                u128 x = T_cur[k];
                u64 rem = (u64)(x % uj);
                if (rem != 0) {
                    u64 mult = ((uj - rem) * inv_pm) % uj;
                    x += (u128)mult * MOD;
                }
                T_cur[k] = x / uj;
            }
        }
    }
};

// Compute only the final table h_n[h_d] in r variables.
static std::vector<u128> compute_plethysm_final(int r, int n, int d) {
    PlethysmEngine eng(r, d);
    std::vector<std::vector<u128>> T(n + 1);
    T[0] = {1};
    for (int j = 1; j <= n; ++j) {
        eng.compute_next_layer(j, d, T);
    }
    return std::move(T[n]);
}

// Independent Weyl-dimension sum check for small (a, b):
//   sum_{lambda} ([s_lambda] h_a[h_b]) * dim S_lambda(C^a) == binom(binom(a+b-1, b) + a - 1, a)
//   sum_{lambda} ([s_lambda] h_b[h_a]) * dim S_lambda(C^a) == binom(binom(2a-1, a) + b - 1, b)
static void enum_partitions_dim_sum(int idx, int r, int rem, int prev_max, int* lam, int N,
                                    u64 denom, const std::vector<u128>& tbl, u128& sum_out) {
    if (idx == r - 1) {
        if (rem <= prev_max) {
            lam[idx] = rem;
            u128 num = 1;
            for (int i = 0; i < r; ++i) {
                for (int j = i + 1; j < r; ++j) {
                    num *= (u128)(lam[i] - lam[j] + j - i);
                }
            }
            assert(num % denom == 0);
            u128 dim = num / denom;
            size_t rk = rank_partition(lam, r, N);
            sum_out = (sum_out + (tbl[rk] % MOD) * (dim % MOD)) % MOD;
        }
        return;
    }
    int left = r - idx;
    int lo = (rem + left - 1) / left;
    int hi = std::min(prev_max, rem);
    for (int v = hi; v >= lo; --v) {
        lam[idx] = v;
        enum_partitions_dim_sum(idx + 1, r, rem - v, v, lam, N, denom, tbl, sum_out);
    }
}

static u128 binom_u128(u64 n, u64 k) {
    if (k > n) return 0;
    if (k > n - k) k = n - k;
    u128 res = 1;
    for (u64 i = 1; i <= k; ++i) {
        res = res * (u128)(n - k + i) / (u128)i;
    }
    return res;
}

static bool run_self_tests() {
    // 1. Exact check of h_2[h_3] = s_(6) + s_(4,2) and h_3[h_2] = s_(6) + s_(4,2) + s_(2,2,2) in 3 vars
    auto h2h3 = compute_plethysm_final(3, 2, 3);
    auto h3h2 = compute_plethysm_final(3, 3, 2);
    int p6[3] = {6, 0, 0}, p42[3] = {4, 2, 0}, p222[3] = {2, 2, 2};
    size_t r6 = rank_partition(p6, 3, 6);
    size_t r42 = rank_partition(p42, 3, 6);
    size_t r222 = rank_partition(p222, 3, 6);
    for (size_t k = 0; k < h2h3.size(); ++k) {
        u128 exp_f = (k == r6 || k == r42) ? 1 : 0;
        u128 exp_q = (k == r6 || k == r42 || k == r222) ? 1 : 0;
        if (h2h3[k] != exp_f || h3h2[k] != exp_q) return false;
    }

    // 2. Weyl dimension identity on (a, b) = (3, 4) and (4, 5)
    int test_pairs[2][2] = {{3, 4}, {4, 5}};
    for (auto& tp : test_pairs) {
        int a = tp[0], b = tp[1];
        auto F = compute_plethysm_final(a, a, b);
        auto Q = compute_plethysm_final(a, b, a);
        u64 denom = 1;
        for (int i = 0; i < a; ++i)
            for (int j = i + 1; j < a; ++j)
                denom *= (u64)(j - i);
        int lam[MAX_R]{};
        u128 sumF = 0, sumQ = 0;
        enum_partitions_dim_sum(0, a, a * b, a * b, lam, a * b, denom, F, sumF);
        enum_partitions_dim_sum(0, a, a * b, a * b, lam, a * b, denom, Q, sumQ);

        u64 dim_Symb = (u64)binom_u128(a + b - 1, b);
        u64 dim_Syma = (u64)binom_u128(2 * a - 1, a);
        u128 expF = binom_u128(dim_Symb + a - 1, a) % MOD;
        u128 expQ = binom_u128(dim_Syma + b - 1, b) % MOD;
        if (sumF != expF || sumQ != expQ) return false;
    }
    return true;
}

struct CompareResult {
    u64 shapes = 0;
    u64 violations = 0;
    u64 equal_cnt = 0;
    u128 max_F = 0;
    u128 max_Q = 0;
};

static CompareResult compare_tables(const std::vector<u128>& F, const std::vector<u128>& Q) {
    assert(F.size() == Q.size());
    CompareResult res;
    res.shapes = F.size();
    for (size_t k = 0; k < F.size(); ++k) {
        if (F[k] > Q[k]) ++res.violations;
        else if (F[k] == Q[k]) ++res.equal_cnt;
        if (F[k] > res.max_F) res.max_F = F[k];
        if (Q[k] > res.max_Q) res.max_Q = Q[k];
    }
    return res;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    auto elapsed = [&]() -> double {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    };

    init_partitions();

    // Step 1: Independent mathematical self-tests
    bool self_ok = run_self_tests();
    std::cout << "[SELF-TEST] exact h_2[h_3], h_3[h_2] and Weyl dimension sums on (3,4),(4,5): "
              << (self_ok ? "PASS" : "FAIL") << "\n";
    if (!self_ok) {
        std::cout << "{\"result\": \"FAILS\", \"checked\": \"self-test failed\", "
                  << "\"not_checked\": \"all\", \"control\": \"ACCEPTED\", "
                  << "\"numbers\": \"self_test=FAIL\"}\n";
        return 1;
    }

    // Step 2: NEGATIVE CONTROLS using the exact same plethysm & comparison procedure
    // Control A: shifted/swapped parameters (a, b) = (8, 7) (violates a <= b)
    u64 ctrl_swapped_violations = 0;
    u64 ctrl_swapped_shapes = 0;
    {
        int bits_sq = 0;
        assert(check_double_coset_bound(8, 7, bits_sq));
        auto F_bad = compute_plethysm_final(8, 8, 7); // h_8[h_7] in 8 vars
        auto Q_bad = compute_plethysm_final(8, 7, 8); // h_7[h_8] in 8 vars
        auto cr = compare_tables(F_bad, Q_bad);
        ctrl_swapped_violations = cr.violations;
        ctrl_swapped_shapes = cr.shapes;
        std::cout << "[NEGATIVE CONTROL A] swapped (a,b)=(8,7): shapes=" << cr.shapes
                  << " violations=" << cr.violations
                  << " -> " << (cr.violations > 0 ? "REJECTED" : "ACCEPTED") << "\n";
    }

    // Control B: corrupted source table at (7, 8) (increment F[(56)] by 1 where F = Q = 1)
    u64 ctrl_corrupt_violations = 0;
    {
        auto F78 = compute_plethysm_final(7, 7, 8);
        auto Q78 = compute_plethysm_final(7, 8, 7);
        F78[0] = addmod(F78[0], 1); // corrupt single-row shape (56)
        auto cr = compare_tables(F78, Q78);
        ctrl_corrupt_violations = cr.violations;
        std::cout << "[NEGATIVE CONTROL B] corrupted (7,8) F[(56)]+=1: shapes=" << cr.shapes
                  << " violations=" << cr.violations
                  << " -> " << (cr.violations > 0 ? "REJECTED" : "ACCEPTED") << "\n";
    }

    bool control_rejected = (ctrl_swapped_violations > 0 && ctrl_corrupt_violations > 0);

    // Step 3: Main verification across orders a = 1..10 (ab < 168)
    // Order targets and cumulative wall-clock guards (seconds) well inside the 540s limit.
    struct OrderPlan {
        int a;
        int b_target;
        double time_limit_sec;
    };
    std::vector<OrderPlan> plans = {
        {2, 83,  30.0}, // all 2*b < 168
        {3, 55,  45.0}, // all 3*b < 168
        {4, 41,  60.0}, // all 4*b < 168
        {5, 33,  80.0}, // all 5*b < 168
        {6, 27, 130.0}, // all 6*b < 168
        {7, 20, 220.0}, // new order 7 (paper full-table range 7..20; 14..20 are new a+b>20)
        {8, 15, 300.0}, // new order 8 (13..15 are new a+b>20)
        {9, 12, 370.0}, // new order 9 (paper full-table range 9..12; 12 is new a+b>20)
        {10, 11, 430.0} // new order 10 (11 is new a+b=21, 12,541,802 shapes)
    };

    bool any_failure = false;
    u64 total_pairs_checked = 0;
    u64 total_nontrivial_pairs = 0;
    u64 total_shapes_checked = 0;

    // Order a = 1: for all 1 <= b <= 167, unique partition (b) has F_b = Q_b = 1
    total_pairs_checked += 167;
    total_nontrivial_pairs += 166;
    total_shapes_checked += 167;

    // Specific paper spot-checks
    u64 p7_56 = 0;
    u64 p10_110 = 0;
    u128 q9_sharp = MOD; // paper Sec 6.3: Q_9((11, 10^7, 0)) == 0
    u128 q9_43 = MOD;    // paper Sec 6.6: Q_9((25^3, 1^6)) == 43
    bool spot_checks_ok = true;

    std::vector<std::pair<int, int>> done_max_b;
    done_max_b.push_back({1, 167});

    for (const auto& plan : plans) {
        int a = plan.a;
        int b_target = plan.b_target;
        double limit = plan.time_limit_sec;
        int max_b_done = a - 1;

        if (elapsed() >= limit) {
            done_max_b.push_back({a, max_b_done});
            continue;
        }

        PlethysmEngine q_eng(a, a);
        std::vector<std::vector<u128>> Q(b_target + 1);
        Q[0] = {1};

        for (int b = 1; b <= b_target; ++b) {
            if (b > a && elapsed() >= limit) {
                std::cout << "[TIME GUARD] stopping order a=" << a << " before b=" << b
                          << " at t=" << elapsed() << "s\n";
                break;
            }
            q_eng.compute_next_layer(b, a, Q);

            if (b < a) continue;

            if (b == a) {
                // Diagonal case: F_a = Q_a identically
                u64 shapes = Q[a].size();
                total_pairs_checked += 1;
                total_shapes_checked += shapes;
                max_b_done = a;

                if (a == 9) {
                    int lam_sharp[9] = {11, 10, 10, 10, 10, 10, 10, 10, 0};
                    int lam_43[9]    = {25, 25, 25, 1, 1, 1, 1, 1, 1};
                    q9_sharp = Q[9][rank_partition(lam_sharp, 9, 81)];
                    q9_43    = Q[9][rank_partition(lam_43, 9, 81)];
                    if (q9_sharp != 0 || q9_43 != 43) spot_checks_ok = false;
                    std::cout << "[SPOT-CHECK a=9,b=9] Q_9(11,10^7,0)=" << u128_to_str(q9_sharp)
                              << " (paper: 0), Q_9(25^3,1^6)=" << u128_to_str(q9_43)
                              << " (paper: 43)\n";
                }
                continue;
            }

            // b > a: verify rigorous double-coset bound and compute F_b = h_a[h_b]
            if (elapsed() >= limit) {
                std::cout << "[TIME GUARD] stopping order a=" << a << " before F at b=" << b
                          << " at t=" << elapsed() << "s\n";
                break;
            }
            int bits_sq = 0;
            bool bound_ok = check_double_coset_bound(a, b, bits_sq);
            if (!bound_ok) {
                std::cout << "[ERROR] double-coset bound exceeded MOD at (" << a << "," << b
                          << ") bits_sq=" << bits_sq << "\n";
                any_failure = true;
                break;
            }

            std::vector<u128> F = compute_plethysm_final(a, a, b);
            auto cr = compare_tables(F, Q[b]);

            total_pairs_checked += 1;
            total_nontrivial_pairs += 1;
            total_shapes_checked += cr.shapes;
            max_b_done = b;

            if (a == 7 && b == 8) {
                p7_56 = cr.shapes;
                if (p7_56 != 31275) spot_checks_ok = false;
            }
            if (a == 10 && b == 11) {
                p10_110 = cr.shapes;
                if (p10_110 != 12541802) spot_checks_ok = false;
            }

            if (cr.violations > 0) {
                any_failure = true;
                std::cout << "[VIOLATION] (" << a << "," << b << "): shapes=" << cr.shapes
                          << " violations=" << cr.violations << "\n";
            } else if (a >= 7 || b == b_target) {
                std::cout << "[OK] (" << a << "," << b << "): shapes=" << cr.shapes
                          << " equal=" << cr.equal_cnt
                          << " bound(F^2)<2^" << bits_sq
                          << " maxF=" << u128_to_str(cr.max_F)
                          << " t=" << elapsed() << "s\n";
            }
        }
        done_max_b.push_back({a, max_b_done});
    }

    // Build summary strings
    std::ostringstream checked_ss, not_checked_ss;
    bool first_c = true, first_nc = true;
    for (auto [a, bmax] : done_max_b) {
        int b_168 = 167 / a;
        if (bmax >= a) {
            if (!first_c) checked_ss << ", ";
            checked_ss << "a=" << a << ":b=" << a << ".." << bmax;
            first_c = false;
        }
        if (bmax < b_168) {
            if (!first_nc) not_checked_ss << ", ";
            not_checked_ss << "a=" << a << ":b=" << std::max(a, bmax + 1) << ".." << b_168;
            first_nc = false;
        }
    }
    if (!first_nc) not_checked_ss << ", ";
    not_checked_ss << "a=11:b=11..15, a=12:b=12..13, a=10:b=17..18, and infinite ranges b>=23,31,40,50";

    std::string result_str = (any_failure || !spot_checks_ok) ? "FAILS" : "PART";
    std::string control_str = control_rejected ? "REJECTED" : "ACCEPTED";

    std::ostringstream nums_ss;
    nums_ss << "pairs=" << total_pairs_checked
            << ", nontrivial_pairs=" << total_nontrivial_pairs
            << ", shapes=" << total_shapes_checked
            << ", p7(56)=" << p7_56
            << ", Q9(11,10^7,0)=" << (q9_sharp == MOD ? std::string("NA") : u128_to_str(q9_sharp))
            << ", Q9(25^3,1^6)=" << (q9_43 == MOD ? std::string("NA") : u128_to_str(q9_43))
            << ", p10(110)=" << p10_110
            << ", ctrl_swapped_8_7_violations=" << ctrl_swapped_violations << "/" << ctrl_swapped_shapes
            << ", ctrl_corrupt_7_8_violations=" << ctrl_corrupt_violations
            << ", elapsed_s=" << (int)elapsed();

    std::cout << "{\"result\": \"" << result_str
              << "\", \"checked\": \"Exact Foulkes inequality F_b(lambda)<=Q_b(lambda) for all partitions with <=a parts on "
              << checked_ss.str()
              << "\", \"not_checked\": \"" << not_checked_ss.str()
              << "\", \"control\": \"" << control_str
              << "\", \"numbers\": \"" << nums_ss.str() << "\"}\n";
    return 0;
}
