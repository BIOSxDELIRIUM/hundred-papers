// Independent C++20 verification of the main finite claims of:
// "Arithmetic Whitney Numbers of the Resonance Arrangement via Primitive
// Plucker Heights and Root-Lattice Bounds"
// Compile: g++ -std=c++20 -O2 verify_main_claim.cpp -o verify_main_claim

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

// Arbitrary-precision non-negative integer (base 10^9) for exact rational sums.
struct BigInt {
    static constexpr uint32_t BASE = 1000000000U;
    std::vector<uint32_t> limbs;

    explicit BigInt(uint64_t val = 0) {
        while (val > 0) {
            limbs.push_back(static_cast<uint32_t>(val % BASE));
            val /= BASE;
        }
    }

    bool is_zero() const { return limbs.empty(); }

    void trim() {
        while (!limbs.empty() && limbs.back() == 0) limbs.pop_back();
    }

    void add_inplace(const BigInt& other) {
        size_t max_len = std::max(limbs.size(), other.limbs.size());
        limbs.resize(max_len, 0);
        uint64_t carry = 0;
        for (size_t idx = 0; idx < max_len; ++idx) {
            uint64_t rhs = (idx < other.limbs.size()) ? other.limbs[idx] : 0ULL;
            uint64_t sum = carry + limbs[idx] + rhs;
            if (sum >= BASE) {
                limbs[idx] = static_cast<uint32_t>(sum - BASE);
                carry = 1;
            } else {
                limbs[idx] = static_cast<uint32_t>(sum);
                carry = 0;
            }
        }
        if (carry > 0) limbs.push_back(static_cast<uint32_t>(carry));
    }

    void mul_u64(uint64_t factor) {
        if (is_zero() || factor == 0) {
            limbs.clear();
            return;
        }
        if (factor == 1) return;
        uint64_t carry = 0;
        for (uint32_t& limb : limbs) {
            unsigned __int128 cur =
                static_cast<unsigned __int128>(limb) * factor + carry;
            limb = static_cast<uint32_t>(cur % BASE);
            carry = static_cast<uint64_t>(cur / BASE);
        }
        while (carry > 0) {
            limbs.push_back(static_cast<uint32_t>(carry % BASE));
            carry /= BASE;
        }
    }

    uint64_t mod_u64(uint64_t modulus) const {
        uint64_t rem = 0;
        for (size_t idx = limbs.size(); idx > 0; --idx) {
            unsigned __int128 cur =
                static_cast<unsigned __int128>(rem) * BASE + limbs[idx - 1];
            rem = static_cast<uint64_t>(cur % modulus);
        }
        return rem;
    }

    uint64_t divmod_u64(uint64_t divisor) {
        uint64_t rem = 0;
        for (size_t idx = limbs.size(); idx > 0; --idx) {
            unsigned __int128 cur =
                static_cast<unsigned __int128>(rem) * BASE + limbs[idx - 1];
            limbs[idx - 1] = static_cast<uint32_t>(cur / divisor);
            rem = static_cast<uint64_t>(cur % divisor);
        }
        trim();
        return rem;
    }

    bool fits_u64() const {
        if (limbs.size() > 3) return false;
        unsigned __int128 acc = 0;
        for (size_t idx = limbs.size(); idx > 0; --idx) {
            acc = acc * BASE + limbs[idx - 1];
        }
        return acc <= std::numeric_limits<uint64_t>::max();
    }

    uint64_t to_u64() const {
        uint64_t acc = 0;
        for (size_t idx = limbs.size(); idx > 0; --idx) {
            acc = acc * BASE + limbs[idx - 1];
        }
        return acc;
    }
};

struct ExactFracSum {
    BigInt num{0};
    BigInt den{1};
    std::vector<uint64_t> den_factors;

    void add_term(uint64_t term_num, uint64_t term_den) {
        if (term_num == 0) return;
        uint64_t common_t = std::gcd(term_num, term_den);
        term_num /= common_t;
        term_den /= common_t;
        uint64_t common_d = std::gcd(den.mod_u64(term_den), term_den);
        uint64_t scale_old = term_den / common_d;
        BigInt term_contrib = den;
        uint64_t rem = term_contrib.divmod_u64(common_d);
        assert(rem == 0);
        term_contrib.mul_u64(term_num);
        num.mul_u64(scale_old);
        num.add_inplace(term_contrib);
        if (scale_old > 1) {
            den.mul_u64(scale_old);
            den_factors.push_back(scale_old);
        }
    }

    void add_scaled_term(uint64_t weight, uint64_t k_fact, uint64_t b_val) {
        uint64_t g_kf = std::gcd(k_fact, b_val);
        k_fact /= g_kf;
        b_val /= g_kf;
        uint64_t g_wt = std::gcd(weight, b_val);
        weight /= g_wt;
        b_val /= g_wt;
        unsigned __int128 prod = static_cast<unsigned __int128>(weight) * k_fact;
        assert(prod <= std::numeric_limits<uint64_t>::max());
        add_term(static_cast<uint64_t>(prod), b_val);
    }

    std::pair<bool, uint64_t> finalize_u64() const {
        BigInt cur_num = num;
        bool exact_int = true;
        for (uint64_t fac : den_factors) {
            uint64_t rem_fac = fac;
            uint64_t g = std::gcd(cur_num.mod_u64(rem_fac), rem_fac);
            if (g > 1) {
                uint64_t r = cur_num.divmod_u64(g);
                assert(r == 0);
                rem_fac /= g;
            }
            if (rem_fac != 1) exact_int = false;
        }
        if (!exact_int || !cur_num.fits_u64()) return {false, 0};
        return {true, cur_num.to_u64()};
    }
};

// Exact integer determinants for dimensions 1..5.
int det3(const int mat[3][3]) {
    return mat[0][0] * (mat[1][1] * mat[2][2] - mat[1][2] * mat[2][1])
         - mat[0][1] * (mat[1][0] * mat[2][2] - mat[1][2] * mat[2][0])
         + mat[0][2] * (mat[1][0] * mat[2][1] - mat[1][1] * mat[2][0]);
}

int det4(const int mat[4][4]) {
    int total = 0;
    for (int skip_col = 0; skip_col < 4; ++skip_col) {
        int val = mat[0][skip_col];
        if (val == 0) continue;
        int sub[3][3];
        for (int r = 1; r < 4; ++r) {
            int dst_c = 0;
            for (int c = 0; c < 4; ++c) {
                if (c == skip_col) continue;
                sub[r - 1][dst_c++] = mat[r][c];
            }
        }
        int minor_val = det3(sub);
        total += ((skip_col & 1) ? -val : val) * minor_val;
    }
    return total;
}

int det5(const int mat[5][5]) {
    int total = 0;
    for (int skip_col = 0; skip_col < 5; ++skip_col) {
        int val = mat[0][skip_col];
        if (val == 0) continue;
        int sub[4][4];
        for (int r = 1; r < 5; ++r) {
            int dst_c = 0;
            for (int c = 0; c < 5; ++c) {
                if (c == skip_col) continue;
                sub[r - 1][dst_c++] = mat[r][c];
            }
        }
        int minor_val = det4(sub);
        total += ((skip_col & 1) ? -val : val) * minor_val;
    }
    return total;
}

int det_small(const int mat[5][5], int dim) {
    if (dim == 1) return mat[0][0];
    if (dim == 2) return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0];
    if (dim == 3) {
        int sub[3][3];
        for (int r = 0; r < 3; ++r)
            for (int c = 0; c < 3; ++c) sub[r][c] = mat[r][c];
        return det3(sub);
    }
    if (dim == 4) {
        int sub[4][4];
        for (int r = 0; r < 4; ++r)
            for (int c = 0; c < 4; ++c) sub[r][c] = mat[r][c];
        return det4(sub);
    }
    return det5(mat);
}

// Computes adj such that mat * adj = D * I_dim with D = |det(mat)| > 0.
int compute_positive_adjugate(const int mat[5][5], int dim, int adj[5][5]) {
    for (int r = 0; r < dim; ++r) {
        for (int c = 0; c < dim; ++c) {
            int sub[5][5] = {};
            int sr = 0;
            for (int rr = 0; rr < dim; ++rr) {
                if (rr == r) continue;
                int sc = 0;
                for (int cc = 0; cc < dim; ++cc) {
                    if (cc == c) continue;
                    sub[sr][sc++] = mat[rr][cc];
                }
                ++sr;
            }
            int cof = det_small(sub, dim - 1);
            if ((r + c) & 1) cof = -cof;
            adj[c][r] = cof;
        }
    }
    int det_val = 0;
    for (int c = 0; c < dim; ++c) det_val += mat[0][c] * adj[c][0];
    assert(det_val != 0);
    if (det_val < 0) {
        det_val = -det_val;
        for (int r = 0; r < dim; ++r)
            for (int c = 0; c < dim; ++c) adj[r][c] = -adj[r][c];
    }
    for (int r = 0; r < dim; ++r) {
        for (int c = 0; c < dim; ++c) {
            int prod = 0;
            for (int k = 0; k < dim; ++k) prod += mat[r][k] * adj[k][c];
            assert(prod == (r == c ? det_val : 0));
        }
    }
    return det_val;
}

std::array<uint64_t, 20> build_factorials() {
    std::array<uint64_t, 20> fact{};
    fact[0] = 1;
    for (size_t i = 1; i < fact.size(); ++i) fact[i] = fact[i - 1] * i;
    return fact;
}

std::array<std::array<uint64_t, 20>, 20> build_stirling_table() {
    std::array<std::array<uint64_t, 20>, 20> st{};
    st[0][0] = 1;
    for (int n = 1; n < 20; ++n) {
        for (int k = 1; k <= n; ++k) {
            st[n][k] = static_cast<uint64_t>(k) * st[n - 1][k] + st[n - 1][k - 1];
        }
    }
    return st;
}

struct TupleRec {
    uint32_t qmask;
    int abs_det;
    std::array<int, 4> chosen;
};

struct RankData {
    bool all_integral = true;
    int max_height = 0;
    uint64_t total_spanning_supports = 0;
    // coeffs[h][j] = a^{(m)}_{h, j} where j = |S| + 1
    std::map<int, std::map<int, uint64_t>> coeffs;
    // Rank-4 structural data
    std::vector<uint32_t> det3_quads;
    std::vector<std::pair<uint32_t, uint64_t>> size12_h2_supports;
};

uint64_t count_bases_cached(uint32_t ymask,
                            const std::vector<uint32_t>& full_e_bases,
                            std::vector<int64_t>& cache) {
    if (cache[ymask] >= 0) return static_cast<uint64_t>(cache[ymask]);
    uint64_t cnt = 0;
    for (uint32_t bmask : full_e_bases) {
        if ((bmask & ymask) == bmask) ++cnt;
    }
    cache[ymask] = static_cast<int64_t>(cnt);
    return cnt;
}

// Exhaustive support-enumeration computation for rank dim in {2, 3, 4}.
RankData compute_full_rank_data(int dim, const std::vector<int>& ground_vecs) {
    const auto fact = build_factorials();
    const int num_vecs = static_cast<int>(ground_vecs.size());
    const uint32_t total_masks = 1U << num_vecs;
    const uint32_t full_mask = total_masks - 1U;
    const int e_dim_size = (1 << dim) - 1;

    // Precompute all m-element bases in the full binary ground set E_dim.
    std::vector<uint32_t> full_e_bases;
    {
        std::array<int, 4> cur{};
        auto gen_e = [&](auto& self, int start, int depth) -> void {
            if (depth == dim) {
                int mat[5][5] = {};
                uint32_t bmask = 0;
                for (int r = 0; r < dim; ++r) {
                    int vec = cur[r] + 1;
                    bmask |= (1U << cur[r]);
                    for (int c = 0; c < dim; ++c) mat[r][c] = (vec >> c) & 1;
                }
                if (det_small(mat, dim) != 0) full_e_bases.push_back(bmask);
                return;
            }
            for (int idx = start; idx <= e_dim_size - (dim - depth); ++idx) {
                cur[depth] = idx;
                self(self, idx + 1, depth + 1);
            }
        };
        gen_e(gen_e, 0, 0);
    }

    // Enumerate all nonzero m-tuples in ground_vecs.
    std::vector<TupleRec> tuples;
    RankData out;
    {
        std::array<int, 4> cur{};
        auto gen_t = [&](auto& self, int start, int depth) -> void {
            if (depth == dim) {
                int mat[5][5] = {};
                uint32_t qmask = 0;
                for (int r = 0; r < dim; ++r) {
                    int vec = ground_vecs[cur[r]];
                    qmask |= (1U << cur[r]);
                    for (int c = 0; c < dim; ++c) mat[r][c] = (vec >> c) & 1;
                }
                int abs_d = std::abs(det_small(mat, dim));
                if (abs_d > 0) {
                    tuples.push_back(TupleRec{qmask, abs_d, cur});
                    if (dim == 4 && abs_d == 3) out.det3_quads.push_back(qmask);
                }
                return;
            }
            for (int idx = start; idx <= num_vecs - (dim - depth); ++idx) {
                cur[depth] = idx;
                self(self, idx + 1, depth + 1);
            }
        };
        gen_t(gen_t, 0, 0);
    }

    // Propagate max_det, gcd_det, and one basis across all supersets.
    std::vector<int> max_det(total_masks, 0);
    std::vector<int> gcd_det(total_masks, 0);
    std::vector<int> first_basis(total_masks, -1);

    for (int tidx = 0; tidx < static_cast<int>(tuples.size()); ++tidx) {
        const uint32_t qmask = tuples[tidx].qmask;
        const int d = tuples[tidx].abs_det;
        const uint32_t rem = full_mask ^ qmask;
        for (uint32_t sub = rem;; sub = (sub - 1U) & rem) {
            uint32_t smask = qmask | sub;
            if (d > max_det[smask]) max_det[smask] = d;
            gcd_det[smask] = (gcd_det[smask] == 0) ? d : std::gcd(gcd_det[smask], d);
            if (first_basis[smask] < 0) first_basis[smask] = tidx;
            if (sub == 0) break;
        }
    }

    std::vector<int64_t> ymask_cache(1U << e_dim_size, -1);
    std::map<int, std::map<int, std::unordered_map<uint64_t, uint64_t>>> grouped;

    for (uint32_t smask = 1; smask < total_masks; ++smask) {
        if (max_det[smask] == 0) continue;
        out.total_spanning_supports += 1;
        assert(max_det[smask] % gcd_det[smask] == 0);
        int height = max_det[smask] / gcd_det[smask];
        if (height > out.max_height) out.max_height = height;
        int k_size = std::popcount(smask);

        const TupleRec& brec = tuples[first_basis[smask]];
        int basis_mat[5][5] = {};
        for (int r = 0; r < dim; ++r) {
            int vec = ground_vecs[brec.chosen[r]];
            for (int c = 0; c < dim; ++c) basis_mat[r][c] = (vec >> c) & 1;
        }
        int adj[5][5] = {};
        int det_pos = compute_positive_adjugate(basis_mat, dim, adj);

        // Precompute transformed constraint vectors w_s = adj^T * s for s in S \ B_0.
        std::vector<std::array<int, 4>> w_vecs;
        uint32_t extra_mask = smask ^ brec.qmask;
        while (extra_mask != 0) {
            int bit_idx = std::countr_zero(extra_mask);
            extra_mask &= extra_mask - 1U;
            int sv = ground_vecs[bit_idx];
            std::array<int, 4> w_row{};
            for (int j = 0; j < dim; ++j) {
                int acc = 0;
                for (int i = 0; i < dim; ++i) {
                    if ((sv >> i) & 1) acc += adj[i][j];
                }
                w_row[j] = acc;
            }
            w_vecs.push_back(w_row);
        }

        // Determine Y(S) = {y in E_dim : w_s . y in {0, det_pos} for all s in S \ B_0}.
        uint32_t ymask = 0;
        for (int y = 1; y <= e_dim_size; ++y) {
            bool valid = true;
            for (const auto& w_row : w_vecs) {
                int dot = 0;
                for (int j = 0; j < dim; ++j) {
                    if ((y >> j) & 1) dot += w_row[j];
                }
                if (dot != 0 && dot != det_pos) {
                    valid = false;
                    break;
                }
            }
            if (valid) ymask |= (1U << (y - 1));
        }

        uint64_t bases = count_bases_cached(ymask, full_e_bases, ymask_cache);
        uint64_t b_val = fact[dim] * bases;
        assert(b_val >= fact[dim]);
        grouped[height][k_size][b_val] += 1;
        if (dim == 4 && k_size == 12 && height == 2) {
            out.size12_h2_supports.push_back({smask, b_val});
        }
    }

    for (const auto& [height, k_map] : grouped) {
        for (const auto& [k_size, b_map] : k_map) {
            ExactFracSum frac_sum;
            for (const auto& [b_val, cnt] : b_map) {
                frac_sum.add_scaled_term(cnt, fact[k_size], b_val);
            }
            auto [is_int, coeff] = frac_sum.finalize_u64();
            if (!is_int) {
                out.all_integral = false;
            } else {
                out.coeffs[height][k_size + 1] = coeff;
            }
        }
    }
    return out;
}

struct Rank5Data {
    bool all_integral = true;
    bool orbit_sum_ok = true;
    bool hmask_self_test_ok = true;
    int max_height = 0;
    std::array<uint64_t, 8> cand_orbits{};
    std::array<uint64_t, 8> span_orbits{};
    // coeffs[h][j] for j in {6, 7, 8}
    std::map<int, std::map<int, uint64_t>> coeffs;
};

// Exhaustive Sym_5-orbit enumeration of initial rank-5 supports |S| in {5, 6, 7}.
Rank5Data compute_rank5_initial() {
    const auto fact = build_factorials();
    Rank5Data out;

    // Precompute binomial lookup tables for combinatorial indexing of 4-subsets of 0..30.
    std::array<int, 31> comb2{};
    std::array<int, 31> comb3{};
    std::array<int, 31> comb4{};
    for (int i = 0; i < 31; ++i) {
        comb2[i] = i * (i - 1) / 2;
        comb3[i] = i * (i - 1) * (i - 2) / 6;
        comb4[i] = i * (i - 1) * (i - 2) * (i - 3) / 24;
    }

    // Precompute hyperplane masks hmask5 for all C(31,4) = 31,465 4-subsets of E_5.
    std::vector<uint32_t> hmask5(31465, 0xFFFFFFFFU);
    for (int idx_d = 3; idx_d < 31; ++idx_d) {
        for (int idx_c = 2; idx_c < idx_d; ++idx_c) {
            for (int idx_b = 1; idx_b < idx_c; ++idx_b) {
                for (int idx_a = 0; idx_a < idx_b; ++idx_a) {
                    int flat_idx = comb4[idx_d] + comb3[idx_c] + comb2[idx_b] + idx_a;
                    int vecs[4] = {idx_a + 1, idx_b + 1, idx_c + 1, idx_d + 1};
                    int mat[4][5];
                    for (int r = 0; r < 4; ++r)
                        for (int c = 0; c < 5; ++c) mat[r][c] = (vecs[r] >> c) & 1;

                    int cof_vec[5];
                    bool nonzero = false;
                    for (int skip_col = 0; skip_col < 5; ++skip_col) {
                        int sub[4][4];
                        for (int r = 0; r < 4; ++r) {
                            int dst_c = 0;
                            for (int c = 0; c < 5; ++c) {
                                if (c == skip_col) continue;
                                sub[r][dst_c++] = mat[r][c];
                            }
                        }
                        int val = det4(sub);
                        cof_vec[skip_col] = (skip_col & 1) ? -val : val;
                        if (cof_vec[skip_col] != 0) nonzero = true;
                    }
                    if (!nonzero) {
                        hmask5[flat_idx] = 0xFFFFFFFFU;
                    } else {
                        uint32_t mask = 0;
                        for (int j = 0; j < 31; ++j) {
                            int cand_v = j + 1;
                            int dot_val = 0;
                            for (int c = 0; c < 5; ++c) {
                                if ((cand_v >> c) & 1) dot_val += cof_vec[c];
                            }
                            if (dot_val == 0) mask |= (1U << j);
                        }
                        assert(((mask >> idx_a) & 1U) && ((mask >> idx_b) & 1U) &&
                               ((mask >> idx_c) & 1U) && ((mask >> idx_d) & 1U));
                        hmask5[flat_idx] = mask;
                    }
                }
            }
        }
    }

    std::unordered_map<uint32_t, uint64_t> ymask_cache;
    ymask_cache.reserve(8192);

    auto count_bases_rank5 = [&](uint32_t ymask) -> uint64_t {
        auto it = ymask_cache.find(ymask);
        if (it != ymask_cache.end()) return it->second;
        int ybits[31];
        int ycnt = 0;
        uint32_t tmp = ymask;
        while (tmp != 0) {
            int bit = std::countr_zero(tmp);
            ybits[ycnt++] = bit;
            tmp &= tmp - 1U;
        }
        if (ycnt < 5) {
            ymask_cache.emplace(ymask, 0ULL);
            return 0ULL;
        }
        uint64_t sum_fifth = 0;
        for (int idx_d = 3; idx_d < ycnt; ++idx_d) {
            int off_d = comb4[ybits[idx_d]];
            for (int idx_c = 2; idx_c < idx_d; ++idx_c) {
                int off_c = off_d + comb3[ybits[idx_c]];
                for (int idx_b = 1; idx_b < idx_c; ++idx_b) {
                    int off_b = off_c + comb2[ybits[idx_b]];
                    for (int idx_a = 0; idx_a < idx_b; ++idx_a) {
                        uint32_t hm = hmask5[off_b + ybits[idx_a]];
                        sum_fifth +=
                            static_cast<uint64_t>(std::popcount(ymask & ~hm));
                    }
                }
            }
        }
        assert(sum_fifth % 5 == 0);
        uint64_t res = sum_fifth / 5;
        ymask_cache.emplace(ymask, res);
        return res;
    };

    // Self-test count_bases_rank5 against brute-force det5 on 25 deterministic subsets.
    {
        uint64_t rng = 0x123456789ABCDEF0ULL;
        for (int trial = 0; trial < 25; ++trial) {
            int target_sz = 5 + (trial % 7);
            uint32_t ymask = 0;
            int ybits[12];
            int ycnt = 0;
            while (ycnt < target_sz) {
                rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
                int bit = static_cast<int>((rng >> 33) % 31);
                if (!((ymask >> bit) & 1U)) {
                    ymask |= (1U << bit);
                    ybits[ycnt++] = bit;
                }
            }
            std::sort(ybits, ybits + ycnt);
            uint64_t brute = 0;
            for (int a = 0; a < ycnt; ++a)
                for (int b = a + 1; b < ycnt; ++b)
                    for (int c = b + 1; c < ycnt; ++c)
                        for (int d = c + 1; d < ycnt; ++d)
                            for (int e = d + 1; e < ycnt; ++e) {
                                int mat[5][5];
                                int vs[5] = {ybits[a] + 1, ybits[b] + 1,
                                             ybits[c] + 1, ybits[d] + 1,
                                             ybits[e] + 1};
                                for (int r = 0; r < 5; ++r)
                                    for (int col = 0; col < 5; ++col)
                                        mat[r][col] = (vs[r] >> col) & 1;
                                if (det5(mat) != 0) ++brute;
                            }
            if (brute != count_bases_rank5(ymask)) {
                out.hmask_self_test_ok = false;
            }
        }
    }

    // Build the 120 coordinate permutations of Sym_5 on bit indices 0..30 (vectors 1..31).
    int perm_bit[120][31];
    {
        std::array<int, 5> perm = {0, 1, 2, 3, 4};
        int perm_idx = 0;
        do {
            for (int b = 0; b < 31; ++b) {
                int vec = b + 1;
                int mapped = 0;
                for (int bit = 0; bit < 5; ++bit) {
                    if ((vec >> bit) & 1) mapped |= (1 << perm[bit]);
                }
                perm_bit[perm_idx][b] = mapped - 1;
            }
            ++perm_idx;
        } while (std::next_permutation(perm.begin(), perm.end()));
        assert(perm_idx == 120);
    }

    auto canon_mask = [&](uint32_t smask) -> uint32_t {
        int bits[7];
        int k_cnt = 0;
        uint32_t tmp = smask;
        while (tmp != 0) {
            bits[k_cnt++] = std::countr_zero(tmp);
            tmp &= tmp - 1U;
        }
        uint32_t min_mask = smask;
        for (int pidx = 0; pidx < 120; ++pidx) {
            uint32_t img = 0;
            for (int t = 0; t < k_cnt; ++t) {
                img |= (1U << perm_bit[pidx][bits[t]]);
            }
            if (img < min_mask) min_mask = img;
        }
        return min_mask;
    };

    auto orbit_size_of = [&](uint32_t smask) -> uint64_t {
        int bits[7];
        int k_cnt = 0;
        uint32_t tmp = smask;
        while (tmp != 0) {
            bits[k_cnt++] = std::countr_zero(tmp);
            tmp &= tmp - 1U;
        }
        int stab = 0;
        for (int pidx = 0; pidx < 120; ++pidx) {
            uint32_t img = 0;
            for (int t = 0; t < k_cnt; ++t) {
                img |= (1U << perm_bit[pidx][bits[t]]);
            }
            if (img == smask) ++stab;
        }
        assert(stab > 0 && 120 % stab == 0);
        return static_cast<uint64_t>(120 / stab);
    };

    // BFS generation of all Sym_5-orbits of subsets of E_5 of size 0..7.
    std::vector<uint32_t> orbits = {0U};
    std::array<std::vector<uint32_t>, 8> saved_orbits;
    for (int k_size = 1; k_size <= 7; ++k_size) {
        std::vector<uint32_t> next_orbits;
        next_orbits.reserve(orbits.size() * (32 - k_size));
        for (uint32_t rep : orbits) {
            for (int b = 0; b < 31; ++b) {
                if ((rep >> b) & 1U) continue;
                uint32_t cand = rep | (1U << b);
                next_orbits.push_back(canon_mask(cand));
            }
        }
        std::sort(next_orbits.begin(), next_orbits.end());
        next_orbits.erase(std::unique(next_orbits.begin(), next_orbits.end()),
                          next_orbits.end());
        orbits.swap(next_orbits);
        if (k_size >= 5) saved_orbits[k_size] = orbits;
    }

    const std::array<uint64_t, 8> binom_31 = {
        1, 31, 465, 4495, 31465, 169911, 736281, 2629575
    };

    for (int k_size = 5; k_size <= 7; ++k_size) {
        out.cand_orbits[k_size] = saved_orbits[k_size].size();
        uint64_t total_subsets_covered = 0;
        std::map<int, std::unordered_map<uint64_t, uint64_t>> grouped;

        for (uint32_t smask : saved_orbits[k_size]) {
            uint64_t osize = orbit_size_of(smask);
            total_subsets_covered += osize;

            int vecs[7];
            int vcnt = 0;
            uint32_t tmp = smask;
            while (tmp != 0) {
                int bit = std::countr_zero(tmp);
                vecs[vcnt++] = bit + 1;
                tmp &= tmp - 1U;
            }
            assert(vcnt == k_size);

            int max_det = 0;
            int gcd_det = 0;
            int basis_pos[5] = {};
            bool found_basis = false;

            for (int a = 0; a < k_size; ++a)
                for (int b = a + 1; b < k_size; ++b)
                    for (int c = b + 1; c < k_size; ++c)
                        for (int d = c + 1; d < k_size; ++d)
                            for (int e = d + 1; e < k_size; ++e) {
                                int mat[5][5];
                                int sel[5] = {vecs[a], vecs[b], vecs[c],
                                              vecs[d], vecs[e]};
                                for (int r = 0; r < 5; ++r)
                                    for (int col = 0; col < 5; ++col)
                                        mat[r][col] = (sel[r] >> col) & 1;
                                int abs_d = std::abs(det5(mat));
                                if (abs_d > 0) {
                                    if (abs_d > max_det) max_det = abs_d;
                                    gcd_det = (gcd_det == 0)
                                                  ? abs_d
                                                  : std::gcd(gcd_det, abs_d);
                                    if (!found_basis) {
                                        basis_pos[0] = a;
                                        basis_pos[1] = b;
                                        basis_pos[2] = c;
                                        basis_pos[3] = d;
                                        basis_pos[4] = e;
                                        found_basis = true;
                                    }
                                }
                            }

            if (!found_basis) continue;
            out.span_orbits[k_size] += 1;
            assert(max_det % gcd_det == 0);
            int height = max_det / gcd_det;
            if (height > out.max_height) out.max_height = height;

            int basis_mat[5][5];
            bool in_basis[7] = {};
            for (int r = 0; r < 5; ++r) {
                in_basis[basis_pos[r]] = true;
                int bv = vecs[basis_pos[r]];
                for (int col = 0; col < 5; ++col) basis_mat[r][col] = (bv >> col) & 1;
            }
            int adj[5][5] = {};
            int det_pos = compute_positive_adjugate(basis_mat, 5, adj);

            std::array<std::array<int, 5>, 2> w_vecs{};
            int extra_cnt = 0;
            for (int idx = 0; idx < k_size; ++idx) {
                if (in_basis[idx]) continue;
                int sv = vecs[idx];
                for (int j = 0; j < 5; ++j) {
                    int acc = 0;
                    for (int i = 0; i < 5; ++i) {
                        if ((sv >> i) & 1) acc += adj[i][j];
                    }
                    w_vecs[extra_cnt][j] = acc;
                }
                ++extra_cnt;
            }

            uint32_t ymask = 0;
            if (extra_cnt == 0) {
                ymask = 0x7FFFFFFFU;
            } else {
                for (int y = 1; y <= 31; ++y) {
                    bool valid = true;
                    for (int ex = 0; ex < extra_cnt; ++ex) {
                        int dot = 0;
                        for (int j = 0; j < 5; ++j) {
                            if ((y >> j) & 1) dot += w_vecs[ex][j];
                        }
                        if (dot != 0 && dot != det_pos) {
                            valid = false;
                            break;
                        }
                    }
                    if (valid) ymask |= (1U << (y - 1));
                }
            }

            uint64_t bases = count_bases_rank5(ymask);
            uint64_t b_val = 120ULL * bases;
            assert(b_val >= 120ULL);
            grouped[height][b_val] += osize;
        }

        if (total_subsets_covered != binom_31[k_size]) out.orbit_sum_ok = false;

        for (const auto& [height, b_map] : grouped) {
            ExactFracSum frac_sum;
            for (const auto& [b_val, weight] : b_map) {
                frac_sum.add_scaled_term(weight, fact[k_size], b_val);
            }
            auto [is_int, coeff] = frac_sum.finalize_u64();
            if (!is_int) {
                out.all_integral = false;
            } else {
                out.coeffs[height][k_size + 1] = coeff;
            }
        }
    }
    return out;
}

// Exact rational rank check for binary vectors in Q^ambient_n.
bool has_rank_dim(const int* vecs, int cnt, int ambient_n, int target_rank) {
    int64_t basis[6][6] = {};
    bool has_piv[6] = {};
    int rank = 0;
    for (int idx = 0; idx < cnt; ++idx) {
        int64_t row[6];
        int mask = vecs[idx];
        for (int c = 0; c < ambient_n; ++c) row[c] = (mask >> c) & 1;
        for (int c = 0; c < ambient_n; ++c) {
            if (row[c] == 0) continue;
            if (has_piv[c]) {
                int64_t a = basis[c][c];
                int64_t b = row[c];
                int64_t g = std::gcd(std::llabs(a), std::llabs(b));
                int64_t ma = a / g;
                int64_t mb = b / g;
                int64_t row_g = 0;
                for (int j = c; j < ambient_n; ++j) {
                    row[j] = row[j] * ma - basis[c][j] * mb;
                    if (row[j] != 0) {
                        int64_t av = std::llabs(row[j]);
                        row_g = (row_g == 0) ? av : std::gcd(row_g, av);
                    }
                }
                if (row_g > 1) {
                    for (int j = c; j < ambient_n; ++j) row[j] /= row_g;
                }
            } else {
                if (row[c] < 0) {
                    for (int j = c; j < ambient_n; ++j) row[j] = -row[j];
                }
                for (int j = 0; j < ambient_n; ++j) basis[c][j] = row[j];
                has_piv[c] = true;
                ++rank;
                if (rank == target_rank) return true;
                break;
            }
        }
    }
    return false;
}

struct DirectCheckResult {
    uint64_t total_flats = 0;
    std::map<int, uint64_t> hist;
};

// Direct ambient hyperplane enumeration of L_{n-1}(M(R_n)) via primitive normals.
// By Hadamard's bound on {0,1} (n-1)x(n-1) minors, every primitive normal has
// ||nu||_inf <= max_entry (1 for n=3, 2 for n=4, 3 for n=5, 6 for n=6).
DirectCheckResult direct_hyperplane_enum(int ambient_n, int max_entry) {
    DirectCheckResult out;
    int nu[6] = {};
    int sub_sum[64] = {};
    int orth_vecs[64] = {};
    const int total_mask = 1 << ambient_n;
    const int target_rank = ambient_n - 1;

    auto dfs = [&](auto& self, int pos, bool has_nz, int cur_g, int max_abs) -> void {
        if (pos == ambient_n) {
            if (!has_nz || cur_g != 1) return;
            int orth_cnt = 0;
            sub_sum[0] = 0;
            for (int mask = 1; mask < total_mask; ++mask) {
                int lsb = std::countr_zero(static_cast<unsigned>(mask));
                int val = sub_sum[mask ^ (1 << lsb)] + nu[lsb];
                sub_sum[mask] = val;
                if (val == 0) orth_vecs[orth_cnt++] = mask;
            }
            if (orth_cnt < target_rank) return;
            if (has_rank_dim(orth_vecs, orth_cnt, ambient_n, target_rank)) {
                out.total_flats += 1;
                out.hist[max_abs] += 1;
            }
            return;
        }
        if (!has_nz) {
            nu[pos] = 0;
            self(self, pos + 1, false, 0, 0);
            for (int v = 1; v <= max_entry; ++v) {
                nu[pos] = v;
                self(self, pos + 1, true, v, v);
            }
        } else {
            for (int v = -max_entry; v <= max_entry; ++v) {
                nu[pos] = v;
                int av = (v < 0) ? -v : v;
                int ng = (av == 0) ? cur_g : std::gcd(cur_g, av);
                int nm = (av > max_abs) ? av : max_abs;
                self(self, pos + 1, true, ng, nm);
            }
        }
    };
    dfs(dfs, 0, false, 0, 0);
    return out;
}

// Direct ambient Plucker enumeration of L_3(M(R_5)) from all C(31,3) triples.
DirectCheckResult direct_plucker_rank3_n5() {
    std::set<std::array<int, 10>> seen_flats;
    for (int va = 1; va <= 31; ++va) {
        for (int vb = va + 1; vb <= 31; ++vb) {
            for (int vc = vb + 1; vc <= 31; ++vc) {
                int rows[3][5];
                int vs[3] = {va, vb, vc};
                for (int r = 0; r < 3; ++r)
                    for (int c = 0; c < 5; ++c) rows[r][c] = (vs[r] >> c) & 1;

                std::array<int, 10> pl_vec{};
                int idx = 0;
                int g = 0;
                for (int ca = 0; ca < 5; ++ca) {
                    for (int cb = ca + 1; cb < 5; ++cb) {
                        for (int cc = cb + 1; cc < 5; ++cc) {
                            int sub[3][3];
                            for (int r = 0; r < 3; ++r) {
                                sub[r][0] = rows[r][ca];
                                sub[r][1] = rows[r][cb];
                                sub[r][2] = rows[r][cc];
                            }
                            int d = det3(sub);
                            pl_vec[idx++] = d;
                            if (d != 0) {
                                int ad = std::abs(d);
                                g = (g == 0) ? ad : std::gcd(g, ad);
                            }
                        }
                    }
                }
                if (g == 0) continue;
                int sign = 0;
                for (int& val : pl_vec) {
                    val /= g;
                    if (sign == 0 && val != 0) sign = (val > 0) ? 1 : -1;
                }
                if (sign < 0) {
                    for (int& val : pl_vec) val = -val;
                }
                seen_flats.insert(pl_vec);
            }
        }
    }
    DirectCheckResult out;
    out.total_flats = seen_flats.size();
    for (const auto& pl_vec : seen_flats) {
        int max_abs = 0;
        for (int val : pl_vec) {
            int av = std::abs(val);
            if (av > max_abs) max_abs = av;
        }
        out.hist[max_abs] += 1;
    }
    return out;
}

uint64_t eval_whitney(const std::map<int, uint64_t>& coeff_map,
                      int ambient_n,
                      const std::array<std::array<uint64_t, 20>, 20>& stirling) {
    unsigned __int128 acc = 0;
    for (const auto& [j, coeff] : coeff_map) {
        if (j <= ambient_n + 1) {
            acc += static_cast<unsigned __int128>(coeff) * stirling[ambient_n + 1][j];
        }
    }
    assert(acc <= std::numeric_limits<uint64_t>::max());
    return static_cast<uint64_t>(acc);
}

struct ComputedAll {
    RankData rank_two;
    RankData rank_three;
    RankData rank_four;
    Rank5Data rank_five;
    DirectCheckResult dir_m2_n3;
    DirectCheckResult dir_m3_n4;
    DirectCheckResult dir_m3_n5;
    DirectCheckResult dir_m4_n5;
    DirectCheckResult dir_m5_n6;
};

struct ClaimSpec {
    std::map<int, std::map<int, uint64_t>> m2_coeffs;
    std::map<int, std::map<int, uint64_t>> m3_coeffs;
    std::map<int, std::map<int, uint64_t>> m4_coeffs;
    std::map<int, std::map<int, uint64_t>> m5_coeffs;
    int dom_start = 8;
    std::array<int64_t, 8> dom_basis{};
    std::array<int, 4> r4_asymp_j{};
    std::array<uint64_t, 4> r4_asymp_num{};
    std::array<uint64_t, 4> r4_asymp_den{};
    uint64_t w5_at_6 = 0;
    uint64_t w5_at_7 = 0;
    std::map<int, uint64_t> w5_dist_6;
    std::map<int, uint64_t> w5_dist_7;
    size_t k5_quad_count = 5;
    size_t k5_cover_count = 30;
    std::array<uint64_t, 8> r5_cand_orbits{};
    std::array<uint64_t, 8> r5_span_orbits{};
};

ClaimSpec make_paper_spec() {
    ClaimSpec spec;
    // Theorem 3.1(1): W_{2,1}(n) = S_3 + 3 S_4
    spec.m2_coeffs[1] = {{3, 1}, {4, 3}};

    // Theorem 3.1(2): W_{3,1}(n) and W_{3,2}(n)
    spec.m3_coeffs[1] = {{4, 1}, {5, 19}, {6, 135}, {7, 360}};
    spec.m3_coeffs[2] = {{5, 16}, {6, 120}, {7, 480}, {8, 840}};
    spec.dom_start = 8;
    spec.dom_basis = {
        17367LL, 814148LL, 11619584LL, 108831812LL,
        725609940LL, 3374464560LL, 9942204720LL, 14092861440LL
    };

    // Theorem 3.1(3) & Table 1: all 36 rank-4 Stirling coefficients
    spec.m4_coeffs[1] = {
        {5, 1}, {6, 80}, {7, 2505}, {8, 41265},
        {9, 378000}, {10, 1708560}, {11, 1814400}
    };
    spec.m4_coeffs[2] = {
        {6, 255}, {7, 11820}, {8, 248850}, {9, 3165960},
        {10, 26709480}, {11, 144244800}, {12, 439084800}, {13, 598752000}
    };
    spec.m4_coeffs[3] = {
        {6, 275}, {7, 8250}, {8, 171150}, {9, 2637600},
        {10, 30844800}, {11, 273067200}, {12, 1796256000},
        {13, 8482320000ULL}, {14, 27243216000ULL},
        {15, 54486432000ULL}, {16, 54486432000ULL}
    };
    spec.r4_asymp_j = {0, 11, 13, 16};
    spec.r4_asymp_num = {0, 1, 5, 1};
    spec.r4_asymp_den = {1, 22, 52, 384};

    // Proposition 3.2: initial rank-5 coefficients j = 6, 7, 8
    spec.m5_coeffs[1] = {{6, 1}, {7, 286}, {8, 28945}};
    spec.m5_coeffs[2] = {{7, 2411}, {8, 420840}};
    spec.m5_coeffs[3] = {{7, 7761}, {8, 1098510}};
    spec.m5_coeffs[4] = {{7, 9036}, {8, 1568070}};
    spec.m5_coeffs[5] = {{7, 9360}, {8, 811440}};

    spec.w5_at_6 = 28875;
    spec.w5_at_7 = 4735983;
    spec.w5_dist_6 = {{1, 307}, {2, 2411}, {3, 7761}, {4, 9036}, {5, 9360}};
    spec.w5_dist_7 = {
        {1, 37219}, {2, 488348}, {3, 1315818}, {4, 1821078}, {5, 1073520}
    };
    spec.k5_quad_count = 5;
    spec.k5_cover_count = 30;
    spec.r5_cand_orbits = {0, 0, 0, 0, 0, 2160, 8035, 26195};
    spec.r5_span_orbits = {0, 0, 0, 0, 0, 1153, 6532, 24417};
    return spec;
}

bool maps_equal_nonzero(const std::map<int, std::map<int, uint64_t>>& lhs,
                        const std::map<int, std::map<int, uint64_t>>& rhs) {
    auto strip_zeros = [](const std::map<int, std::map<int, uint64_t>>& src) {
        std::map<int, std::map<int, uint64_t>> dst;
        for (const auto& [h, jm] : src) {
            for (const auto& [j, val] : jm) {
                if (val != 0) dst[h][j] = val;
            }
        }
        return dst;
    };
    return strip_zeros(lhs) == strip_zeros(rhs);
}

bool verify_k5_structure(const RankData& rank_four, const ClaimSpec& spec,
                         std::string& reason) {
    if (rank_four.det3_quads.size() != spec.k5_quad_count) {
        reason = "det=3 quadruple count mismatch";
        return false;
    }
    // Check that the 5 quadruples are the vertex stars of K_5 on the 10 vectors
    // of Hamming weight 2 or 3 (vectors 1..15 correspond to bit indices 0..14).
    std::array<std::pair<int, int>, 15> edge_of_bit;
    edge_of_bit.fill({-1, -1});
    std::set<std::pair<int, int>> distinct_edges;
    for (int bit = 0; bit < 15; ++bit) {
        int vec = bit + 1;
        int wt = std::popcount(static_cast<unsigned>(vec));
        std::vector<int> inc;
        for (int qidx = 0; qidx < static_cast<int>(rank_four.det3_quads.size()); ++qidx) {
            if ((rank_four.det3_quads[qidx] >> bit) & 1U) inc.push_back(qidx);
        }
        if (wt == 1 || wt == 4) {
            if (!inc.empty()) {
                reason = "weight 1 or 4 vector appeared in det=3 quad";
                return false;
            }
        } else {
            if (inc.size() != 2) {
                reason = "weight 2 or 3 vector did not appear in exactly 2 det=3 quads";
                return false;
            }
            edge_of_bit[bit] = {inc[0], inc[1]};
            distinct_edges.insert(edge_of_bit[bit]);
        }
    }
    if (distinct_edges.size() != 10) {
        reason = "K_5 edge bijection failed";
        return false;
    }
    if (rank_four.size12_h2_supports.size() != spec.k5_cover_count) {
        reason = "size-12 height-2 support count mismatch";
        return false;
    }
    // Verify each of the 30 supports deletes 3 K_5 edges forming a minimum cover
    // with degree sequence (1, 1, 1, 1, 2) (isomorphic to P_3 + K_2) and b(S) = 24.
    const uint32_t full_e4 = (1U << 15) - 1U;
    for (const auto& [smask, b_val] : rank_four.size12_h2_supports) {
        if (b_val != 24ULL) {
            reason = "size-12 height-2 support does not have b(S) = 24";
            return false;
        }
        uint32_t del_mask = full_e4 ^ smask;
        if (std::popcount(del_mask) != 3) {
            reason = "deleted edge count != 3";
            return false;
        }
        std::array<int, 5> deg{};
        for (int bit = 0; bit < 15; ++bit) {
            if ((del_mask >> bit) & 1U) {
                auto [u, v] = edge_of_bit[bit];
                if (u < 0 || v < 0) {
                    reason = "deleted non-edge vector in size-12 height-2 support";
                    return false;
                }
                deg[u] += 1;
                deg[v] += 1;
            }
        }
        std::sort(deg.begin(), deg.end());
        if (deg != std::array<int, 5>{1, 1, 1, 1, 2}) {
            reason = "deleted 3 edges do not have P_3 + K_2 degree sequence";
            return false;
        }
    }
    return true;
}

// Single unified checking procedure applied to both the paper's claim and negative controls.
bool check_claim(const ComputedAll& comp, const ClaimSpec& spec,
                 std::string& failure_reason) {
    const auto fact = build_factorials();
    const auto stirling = build_stirling_table();

    if (!comp.rank_two.all_integral || !comp.rank_three.all_integral ||
        !comp.rank_four.all_integral || !comp.rank_five.all_integral) {
        failure_reason = "non-integral Stirling coefficient sum";
        return false;
    }
    if (!comp.rank_five.orbit_sum_ok || !comp.rank_five.hmask_self_test_ok) {
        failure_reason = "rank-5 orbit or hyperplane-mask self-test failed";
        return false;
    }
    if (!maps_equal_nonzero(comp.rank_two.coeffs, spec.m2_coeffs)) {
        failure_reason = "rank-2 Stirling coefficients mismatch";
        return false;
    }
    if (!maps_equal_nonzero(comp.rank_three.coeffs, spec.m3_coeffs)) {
        failure_reason = "rank-3 Stirling coefficients mismatch";
        return false;
    }
    if (!maps_equal_nonzero(comp.rank_four.coeffs, spec.m4_coeffs)) {
        failure_reason = "rank-4 Stirling coefficients mismatch";
        return false;
    }
    if (!maps_equal_nonzero(comp.rank_five.coeffs, spec.m5_coeffs)) {
        failure_reason = "rank-5 initial Stirling coefficients mismatch";
        return false;
    }
    if (comp.rank_five.cand_orbits != spec.r5_cand_orbits ||
        comp.rank_five.span_orbits != spec.r5_span_orbits) {
        failure_reason = "rank-5 Sym_5 orbit counts mismatch";
        return false;
    }

    // Check closed-form exponential identity for m = 2: 2 W_{2,1}(n) + 2*3^n = 4^n + 2^n.
    for (int n = 1; n <= 12; ++n) {
        uint64_t lhs = 2ULL * eval_whitney(comp.rank_two.coeffs.at(1), n, stirling);
        uint64_t pow2 = 1ULL << n;
        uint64_t pow3 = 1ULL;
        uint64_t pow4 = 1ULL << (2 * n);
        for (int i = 0; i < n; ++i) pow3 *= 3ULL;
        if (lhs + 2ULL * pow3 != pow4 + pow2) {
            failure_reason = "rank-2 exponential identity failed";
            return false;
        }
    }

    // Check permanent rank-3 dominance W_{3,2}(n) > W_{3,1}(n) for all n >= dom_start,
    // and W_{3,1}(n) > W_{3,2}(n) for 3 <= n < dom_start.
    for (int n = 3; n < spec.dom_start; ++n) {
        uint64_t w1 = eval_whitney(comp.rank_three.coeffs.at(1), n, stirling);
        uint64_t w2 = eval_whitney(comp.rank_three.coeffs.at(2), n, stirling);
        if (!(w1 > w2)) {
            failure_reason = "rank-3 pre-crossover inequality failed";
            return false;
        }
    }
    std::array<int64_t, 9> diff_c{};
    for (int j = 1; j <= 8; ++j) {
        int64_t c1 = comp.rank_three.coeffs.at(1).count(j)
                         ? static_cast<int64_t>(comp.rank_three.coeffs.at(1).at(j))
                         : 0LL;
        int64_t c2 = comp.rank_three.coeffs.at(2).count(j)
                         ? static_cast<int64_t>(comp.rank_three.coeffs.at(2).at(j))
                         : 0LL;
        diff_c[j] = c2 - c1;
    }
    for (int shift = 0; shift < spec.dom_start; ++shift) {
        std::array<int64_t, 9> next_c{};
        for (int j = 1; j <= 8; ++j) {
            next_c[j] = static_cast<int64_t>(j) * diff_c[j] +
                        (j < 8 ? diff_c[j + 1] : 0LL);
        }
        diff_c = next_c;
    }
    for (int j = 1; j <= 8; ++j) {
        if (diff_c[j] <= 0) {
            failure_reason = "rank-3 shifted dominance basis not strictly positive";
            return false;
        }
        if (spec.dom_start == 8 && diff_c[j] != spec.dom_basis[j - 1]) {
            failure_reason = "rank-3 shifted dominance basis vector mismatch";
            return false;
        }
    }

    // Check rank-4 exact leading asymptotics W_{4,h}(n) ~ (num/den) * j_max^{n+1}.
    for (int h = 1; h <= 3; ++h) {
        const auto& cmap = comp.rank_four.coeffs.at(h);
        int j_max = 0;
        for (const auto& [j, val] : cmap) {
            if (val > 0 && j > j_max) j_max = j;
        }
        if (j_max != spec.r4_asymp_j[h]) {
            failure_reason = "rank-4 j_max cutoff mismatch";
            return false;
        }
        uint64_t lead = cmap.at(j_max);
        unsigned __int128 lhs =
            static_cast<unsigned __int128>(lead) * spec.r4_asymp_den[h];
        unsigned __int128 rhs =
            static_cast<unsigned __int128>(spec.r4_asymp_num[h]) * fact[j_max];
        if (lhs != rhs) {
            failure_reason = "rank-4 asymptotic constant mismatch";
            return false;
        }
    }

    // Check rank-4 K_5-star structure and 30 minimum edge covers.
    if (!verify_k5_structure(comp.rank_four, spec, failure_reason)) {
        return false;
    }

    // Check rank-5 finite evaluations W_5(6) and W_5(7) and distributions.
    std::map<int, uint64_t> calc_dist_6;
    std::map<int, uint64_t> calc_dist_7;
    uint64_t calc_w5_6 = 0;
    uint64_t calc_w5_7 = 0;
    for (int h = 1; h <= 5; ++h) {
        uint64_t v6 = eval_whitney(comp.rank_five.coeffs.at(h), 6, stirling);
        uint64_t v7 = eval_whitney(comp.rank_five.coeffs.at(h), 7, stirling);
        calc_dist_6[h] = v6;
        calc_dist_7[h] = v7;
        calc_w5_6 += v6;
        calc_w5_7 += v7;
    }
    if (calc_w5_6 != spec.w5_at_6 || calc_dist_6 != spec.w5_dist_6) {
        failure_reason = "W_5(6) value or distribution mismatch";
        return false;
    }
    if (calc_w5_7 != spec.w5_at_7 || calc_dist_7 != spec.w5_dist_7) {
        failure_reason = "W_5(7) value or distribution mismatch";
        return false;
    }

    // Cross-check Stirling evaluations against independent direct ambient enumerations.
    auto check_direct = [&](const DirectCheckResult& dir,
                            const std::map<int, std::map<int, uint64_t>>& cmap,
                            int ambient_n, const char* label) -> bool {
        std::map<int, uint64_t> expected_hist;
        uint64_t expected_total = 0;
        for (const auto& [h, jm] : cmap) {
            uint64_t v = eval_whitney(jm, ambient_n, stirling);
            if (v > 0) {
                expected_hist[h] = v;
                expected_total += v;
            }
        }
        if (dir.total_flats != expected_total || dir.hist != expected_hist) {
            failure_reason = std::string("direct ambient enumeration mismatch at ") + label;
            return false;
        }
        return true;
    };

    if (!check_direct(comp.dir_m2_n3, comp.rank_two.coeffs, 3, "(m=2,n=3)")) return false;
    if (!check_direct(comp.dir_m3_n4, comp.rank_three.coeffs, 4, "(m=3,n=4)")) return false;
    if (!check_direct(comp.dir_m3_n5, comp.rank_three.coeffs, 5, "(m=3,n=5)")) return false;
    if (!check_direct(comp.dir_m4_n5, comp.rank_four.coeffs, 5, "(m=4,n=5)")) return false;
    if (!check_direct(comp.dir_m5_n6, comp.rank_five.coeffs, 6, "(m=5,n=6)")) return false;

    return true;
}

}  // namespace

int main() {
    auto make_e = [](int dim) {
        std::vector<int> vecs;
        for (int v = 1; v < (1 << dim); ++v) vecs.push_back(v);
        return vecs;
    };

    ComputedAll comp;
    comp.rank_two = compute_full_rank_data(2, make_e(2));
    comp.rank_three = compute_full_rank_data(3, make_e(3));
    comp.rank_four = compute_full_rank_data(4, make_e(4));
    comp.rank_five = compute_rank5_initial();

    // Independent direct ambient enumerations from raw definitions (no Stirling formula).
    comp.dir_m2_n3 = direct_hyperplane_enum(3, 1);
    comp.dir_m3_n4 = direct_hyperplane_enum(4, 2);
    comp.dir_m3_n5 = direct_plucker_rank3_n5();
    comp.dir_m4_n5 = direct_hyperplane_enum(5, 3);
    comp.dir_m5_n6 = direct_hyperplane_enum(6, 6);  // Hadamard bound floor(6^3/2^5) = 6

    const ClaimSpec paper_spec = make_paper_spec();
    std::string main_diag;
    bool main_holds = check_claim(comp, paper_spec, main_diag);

    // Negative controls using the exact same check_claim procedure:
    // 1. Shifted dominance threshold (dom_start = 7 instead of 8).
    ClaimSpec ctrl_dom_spec = paper_spec;
    ctrl_dom_spec.dom_start = 7;
    std::string ctrl_dom_diag;
    bool ctrl_dom_rejected = !check_claim(comp, ctrl_dom_spec, ctrl_dom_diag);

    // 2. Corrupted rank-4 leading height-2 coefficient (+1).
    ClaimSpec ctrl_coeff_spec = paper_spec;
    ctrl_coeff_spec.m4_coeffs[2][13] += 1;
    std::string ctrl_coeff_diag;
    bool ctrl_coeff_rejected = !check_claim(comp, ctrl_coeff_spec, ctrl_coeff_diag);

    // 3. Corrupted W_5(7) value (+1).
    ClaimSpec ctrl_w5_spec = paper_spec;
    ctrl_w5_spec.w5_at_7 += 1;
    std::string ctrl_w5_diag;
    bool ctrl_w5_rejected = !check_claim(comp, ctrl_w5_spec, ctrl_w5_diag);

    // 4. Corrupted mathematical object: E_3 with one vector (1,1,1) removed.
    std::vector<int> corrupted_e3 = {1, 2, 3, 4, 5, 6};
    ComputedAll corrupted_comp = comp;
    corrupted_comp.rank_three = compute_full_rank_data(3, corrupted_e3);
    std::string ctrl_ground_diag;
    bool ctrl_ground_rejected = !check_claim(corrupted_comp, paper_spec, ctrl_ground_diag);

    bool all_controls_rejected = ctrl_dom_rejected && ctrl_coeff_rejected &&
                                 ctrl_w5_rejected && ctrl_ground_rejected;

    // Evaluate key numbers from the actual computed data for reporting.
    const auto stirling = build_stirling_table();
    uint64_t w3_1_7 = eval_whitney(comp.rank_three.coeffs[1], 7, stirling);
    uint64_t w3_2_7 = eval_whitney(comp.rank_three.coeffs[2], 7, stirling);
    uint64_t w3_1_8 = eval_whitney(comp.rank_three.coeffs[1], 8, stirling);
    uint64_t w3_2_8 = eval_whitney(comp.rank_three.coeffs[2], 8, stirling);
    uint64_t w5_6_calc = 0;
    uint64_t w5_7_calc = 0;
    for (int h = 1; h <= 5; ++h) {
        w5_6_calc += eval_whitney(comp.rank_five.coeffs[h], 6, stirling);
        w5_7_calc += eval_whitney(comp.rank_five.coeffs[h], 7, stirling);
    }

    std::cout << "Main claim check: " << (main_holds ? "PASS" : "FAIL")
              << (main_holds ? "" : (" (" + main_diag + ")")) << "\n";
    std::cout << "Controls rejected: dom=" << ctrl_dom_rejected
              << " (" << ctrl_dom_diag << "), coeff=" << ctrl_coeff_rejected
              << " (" << ctrl_coeff_diag << "), w5=" << ctrl_w5_rejected
              << " (" << ctrl_w5_diag << "), ground=" << ctrl_ground_rejected
              << " (" << ctrl_ground_diag << ")\n";
    std::cout << "Direct ambient totals: W2(3)=" << comp.dir_m2_n3.total_flats
              << ", W3(4)=" << comp.dir_m3_n4.total_flats
              << ", W3(5)=" << comp.dir_m3_n5.total_flats
              << ", W4(5)=" << comp.dir_m4_n5.total_flats
              << ", W5(6)=" << comp.dir_m5_n6.total_flats << "\n";

    std::ostringstream nums;
    nums << "a4_lead=(" << comp.rank_four.coeffs[1][11] << ","
         << comp.rank_four.coeffs[2][13] << ","
         << comp.rank_four.coeffs[3][16] << "); "
         << "W3_7=(" << w3_1_7 << "," << w3_2_7 << "), "
         << "W3_8=(" << w3_1_8 << "," << w3_2_8 << "); "
         << "W5(6)=" << w5_6_calc << " (direct=" << comp.dir_m5_n6.total_flats
         << "), W5(7)=" << w5_7_calc << "; "
         << "det3_quads=" << comp.rank_four.det3_quads.size()
         << ", size12_h2_covers=" << comp.rank_four.size12_h2_supports.size();

    std::cout << "{\"result\": \"" << (main_holds ? "HOLDS" : "FAILS")
              << "\", \"checked\": \"All Stirling coefficients for m=2,3,4 (7+127+32767 supports), initial m=5 coefficients for k=5,6,7 (36390 Sym_5 orbits covering 3535767 supports) giving W_5(6) and W_5(7), universal 8-step Stirling shift proof of W_{3,2}(n)>W_{3,1}(n) for all n>=8, rank-4 leading asymptotics and K_5-star/30 minimum edge covers, plus direct raw-definition ambient enumerations for (m,n) in {(2,3),(3,4),(3,5),(4,5),(5,6)}\""
              << ", \"not_checked\": \"General all-rank m>=5 theorems (Theorems 3.3, 3.4(2)) and companion Theorems 4.1, 5.1, 5.3\""
              << ", \"control\": \"" << (all_controls_rejected ? "REJECTED" : "ACCEPTED")
              << "\", \"numbers\": \"" << nums.str() << "\"}\n";
    return 0;
}
