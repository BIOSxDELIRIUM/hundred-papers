// Independent C++20 verification of NPO(6) = 22:
// "Every graph on 22 vertices has at least six nonpositive eigenvalues"
// Uses exact fraction-free Bareiss inertia, exact integer adjugate screening
// at depth 0, and exact arithmetic modulo 2^32 - 5.

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {

constexpr uint64_t MOD_PRIME = 4294967291ULL; // 2^32 - 5 (prime)
constexpr uint64_t HALF_PRIME = MOD_PRIME / 2ULL; // 2147483645

inline uint32_t mod_reduce(uint64_t val) {
    val = (val & 0xFFFFFFFFULL) + 5ULL * (val >> 32);
    val = (val & 0xFFFFFFFFULL) + 5ULL * (val >> 32);
    if (val >= MOD_PRIME) val -= MOD_PRIME;
    return static_cast<uint32_t>(val);
}

inline uint32_t mod_mul(uint64_t lhs, uint64_t rhs) {
    return mod_reduce(lhs * rhs);
}

inline uint32_t mod_add(uint32_t lhs, uint32_t rhs) {
    uint64_t sum = static_cast<uint64_t>(lhs) + static_cast<uint64_t>(rhs);
    if (sum >= MOD_PRIME) sum -= MOD_PRIME;
    return static_cast<uint32_t>(sum);
}

inline uint32_t mod_sub(uint32_t lhs, uint32_t rhs) {
    return (lhs >= rhs) ? (lhs - rhs) : static_cast<uint32_t>(MOD_PRIME - rhs + lhs);
}

inline uint32_t mod_neg(uint32_t val) {
    return (val == 0u) ? 0u : static_cast<uint32_t>(MOD_PRIME - val);
}

uint32_t mod_inv(uint32_t base) {
    uint64_t res = 1ULL;
    uint64_t cur = base;
    uint64_t expo = MOD_PRIME - 2ULL;
    while (expo > 0ULL) {
        if (expo & 1ULL) res = mod_reduce(res * cur);
        cur = mod_reduce(cur * cur);
        expo >>= 1;
    }
    return static_cast<uint32_t>(res);
}

inline uint32_t signed_to_mod(int64_t val) {
    int64_t rem = val % static_cast<int64_t>(MOD_PRIME);
    if (rem < 0) rem += static_cast<int64_t>(MOD_PRIME);
    return static_cast<uint32_t>(rem);
}

// Exact fraction-free symmetric inertia via 1x1 and 2x2 Bareiss pivots.
// For 0-1 symmetric matrices of order <= 22, all principal minors satisfy |det| < 1.1e9.
struct InertiaResult {
    int n_pos = 0;
    int n_zero = 0;
    int n_neg = 0;
    int64_t det_basis = 1;
    int basis_size = 0;
    std::array<int, 22> basis_idx{};
    std::array<int, 22> null_idx{};
    bool exact_div_ok = true;
};

InertiaResult exact_inertia(int n, const uint32_t* adj) {
    InertiaResult res;
    int64_t mat[22][22];
    for (int i = 0; i < n; ++i) {
        uint32_t row = adj[i];
        for (int j = 0; j < n; ++j) {
            mat[i][j] = ((row >> j) & 1u) ? 1 : 0;
        }
    }
    int active[22];
    for (int i = 0; i < n; ++i) active[i] = i;
    int rem = n;
    int64_t cur_det = 1;

    while (rem > 0) {
        int diag_pos = -1;
        for (int idx = 0; idx < rem; ++idx) {
            int r = active[idx];
            if (mat[r][r] != 0) {
                diag_pos = idx;
                break;
            }
        }
        if (diag_pos >= 0) {
            int row = active[diag_pos];
            int64_t piv = mat[row][row];
            __int128 sign_prod = static_cast<__int128>(piv) * cur_det;
            if (sign_prod > 0) res.n_pos++;
            else res.n_neg++;
            res.basis_idx[res.basis_size++] = row;

            active[diag_pos] = active[rem - 1];
            rem--;

            for (int ia = 0; ia < rem; ++ia) {
                int u = active[ia];
                int64_t m_ur = mat[u][row];
                for (int ib = ia; ib < rem; ++ib) {
                    int v = active[ib];
                    __int128 num = static_cast<__int128>(piv) * mat[u][v]
                                 - static_cast<__int128>(m_ur) * mat[row][v];
                    if (num % cur_det != 0) res.exact_div_ok = false;
                    int64_t next_val = static_cast<int64_t>(num / cur_det);
                    mat[u][v] = next_val;
                    mat[v][u] = next_val;
                }
            }
            cur_det = piv;
            continue;
        }

        // All remaining diagonal entries are 0: look for a 2x2 off-diagonal pivot.
        int pos_a = -1;
        int pos_b = -1;
        for (int ia = 0; ia < rem && pos_a < 0; ++ia) {
            int ra = active[ia];
            for (int ib = ia + 1; ib < rem; ++ib) {
                if (mat[ra][active[ib]] != 0) {
                    pos_a = ia;
                    pos_b = ib;
                    break;
                }
            }
        }
        if (pos_a < 0) {
            res.n_zero = rem;
            for (int idx = 0; idx < rem; ++idx) res.null_idx[idx] = active[idx];
            break;
        }

        int ra = active[pos_a];
        int rb = active[pos_b];
        int64_t off = mat[ra][rb];
        res.n_pos++;
        res.n_neg++;
        res.basis_idx[res.basis_size++] = ra;
        res.basis_idx[res.basis_size++] = rb;

        // Remove pos_b first (pos_b > pos_a), then pos_a.
        active[pos_b] = active[rem - 1];
        rem--;
        active[pos_a] = active[rem - 1];
        rem--;

        __int128 neg_off_sq = -(static_cast<__int128>(off) * off);
        if (neg_off_sq % cur_det != 0) res.exact_div_ok = false;
        int64_t next_det = static_cast<int64_t>(neg_off_sq / cur_det);
        __int128 det_sq = static_cast<__int128>(cur_det) * cur_det;

        for (int ia = 0; ia < rem; ++ia) {
            int u = active[ia];
            int64_t m_ura = mat[u][ra];
            int64_t m_urb = mat[u][rb];
            for (int ib = ia; ib < rem; ++ib) {
                int v = active[ib];
                __int128 cross = static_cast<__int128>(m_ura) * mat[rb][v]
                               + static_cast<__int128>(m_urb) * mat[ra][v];
                __int128 num = neg_off_sq * mat[u][v] + static_cast<__int128>(off) * cross;
                if (num % det_sq != 0) res.exact_div_ok = false;
                int64_t next_val = static_cast<int64_t>(num / det_sq);
                mat[u][v] = next_val;
                mat[v][u] = next_val;
            }
        }
        cur_det = next_det;
    }

    res.det_basis = cur_det;
    return res;
}

bool invert_mod_prime(int dim, const uint32_t mat_in[22][22], uint32_t inv_out[22][22]) {
    uint32_t aug[22][44];
    for (int i = 0; i < dim; ++i) {
        for (int j = 0; j < dim; ++j) {
            aug[i][j] = mat_in[i][j];
            aug[i][dim + j] = (i == j) ? 1u : 0u;
        }
    }
    for (int col = 0; col < dim; ++col) {
        int piv = -1;
        for (int row = col; row < dim; ++row) {
            if (aug[row][col] != 0u) {
                piv = row;
                break;
            }
        }
        if (piv < 0) return false;
        if (piv != col) {
            for (int j = col; j < 2 * dim; ++j) {
                std::swap(aug[col][j], aug[piv][j]);
            }
        }
        uint32_t inv_piv = mod_inv(aug[col][col]);
        for (int j = col; j < 2 * dim; ++j) {
            aug[col][j] = mod_mul(aug[col][j], inv_piv);
        }
        for (int row = 0; row < dim; ++row) {
            if (row == col || aug[row][col] == 0u) continue;
            uint32_t fac = aug[row][col];
            for (int j = col; j < 2 * dim; ++j) {
                aug[row][j] = mod_sub(aug[row][j], mod_mul(fac, aug[col][j]));
            }
        }
    }
    for (int i = 0; i < dim; ++i) {
        for (int j = 0; j < dim; ++j) {
            inv_out[i][j] = aug[i][dim + j];
        }
    }
    return true;
}

// Canonical form + automorphism group via individualization-refinement.
using CanonCode = std::array<uint64_t, 4>;

struct CanonHash {
    size_t operator()(const CanonCode& c) const noexcept {
        uint64_t h = c[0] ^ (c[1] * 0x9E3779B97F4A7C15ULL);
        h ^= (c[2] * 0xBF58476D1CE4E5B9ULL) ^ (c[3] * 0x94D049BB133111EBULL);
        h ^= (h >> 30);
        h *= 0xBF58476D1CE4E5B9ULL;
        h ^= (h >> 27);
        h *= 0x94D049BB133111EBULL;
        h ^= (h >> 31);
        return static_cast<size_t>(h);
    }
};

struct Partition {
    int num_cells = 0;
    uint32_t cells[22]{};
};

void refine_partition(int n, const uint32_t* adj, Partition& part) {
    bool changed = true;
    while (changed && part.num_cells < n) {
        changed = false;
        for (int s_idx = 0; s_idx < part.num_cells && part.num_cells < n; ++s_idx) {
            uint32_t splitter = part.cells[s_idx];
            for (int i = 0; i < part.num_cells; ++i) {
                uint32_t cell = part.cells[i];
                if ((cell & (cell - 1u)) == 0u) continue;
                uint32_t buckets[22] = {};
                int min_deg = 22;
                int max_deg = -1;
                for (uint32_t m = cell; m; m &= m - 1u) {
                    int v = std::countr_zero(m);
                    int deg = std::popcount(adj[v] & splitter);
                    buckets[deg] |= (1u << v);
                    if (deg < min_deg) min_deg = deg;
                    if (deg > max_deg) max_deg = deg;
                }
                if (min_deg == max_deg) continue;
                changed = true;
                uint32_t sub[22];
                int k_new = 0;
                for (int d = min_deg; d <= max_deg; ++d) {
                    if (buckets[d] != 0u) sub[k_new++] = buckets[d];
                }
                for (int j = part.num_cells - 1; j > i; --j) {
                    part.cells[j + k_new - 1] = part.cells[j];
                }
                for (int j = 0; j < k_new; ++j) {
                    part.cells[i + j] = sub[j];
                }
                part.num_cells += (k_new - 1);
                if (i < s_idx) s_idx += (k_new - 1);
                i += (k_new - 1);
            }
        }
    }
}

CanonCode encode_perm(int n, const uint32_t* adj, const int* perm) {
    CanonCode code = {0ULL, 0ULL, 0ULL, 0ULL};
    int bit_idx = 0;
    for (int i = 0; i < n; ++i) {
        uint32_t row = adj[perm[i]];
        for (int j = i + 1; j < n; ++j) {
            if ((row >> perm[j]) & 1u) {
                code[bit_idx >> 6] |= (1ULL << (bit_idx & 63));
            }
            bit_idx++;
        }
    }
    return code;
}

struct CanonResult {
    CanonCode code{};
    uint64_t aut_size = 1ULL;
    std::vector<std::array<int, 22>> gens;
};

struct Canonicalizer {
    int n = 0;
    const uint32_t* adj = nullptr;
    bool has_first = false;
    CanonCode first_code{};
    CanonCode best_code{};
    int first_perm[22]{};
    int best_perm[22]{};
    int cur_path[22]{};
    uint32_t finished_mask[22]{};
    uint64_t aut_size = 1ULL;
    std::vector<std::array<int, 22>> gens;

    uint32_t orbit_closure(uint32_t seed, int depth) const {
        uint32_t orb = seed;
        bool changed = true;
        while (changed) {
            changed = false;
            for (const auto& g : gens) {
                bool fixes = true;
                for (int j = 0; j < depth; ++j) {
                    if (g[cur_path[j]] != cur_path[j]) {
                        fixes = false;
                        break;
                    }
                }
                if (!fixes) continue;
                for (uint32_t mm = orb; mm; mm &= mm - 1u) {
                    int u = std::countr_zero(mm);
                    int img = g[u];
                    if (!((orb >> img) & 1u)) {
                        orb |= (1u << img);
                        changed = true;
                    }
                }
            }
        }
        return orb;
    }

    int register_aut(const int* ref_perm, const int* cur_perm, int depth) {
        std::array<int, 22> g{};
        std::array<int, 22> inv_g{};
        bool is_id = true;
        for (int i = 0; i < n; ++i) {
            g[ref_perm[i]] = cur_perm[i];
            inv_g[cur_perm[i]] = ref_perm[i];
            if (ref_perm[i] != cur_perm[i]) is_id = false;
        }
        if (is_id) return 999;

        bool already = false;
        for (const auto& old_g : gens) {
            bool same = true;
            for (int i = 0; i < n; ++i) {
                if (old_g[i] != g[i]) {
                    same = false;
                    break;
                }
            }
            if (same) {
                already = true;
                break;
            }
        }
        if (!already) gens.push_back(g);

        for (int j = 0; j < depth; ++j) {
            int cv = cur_path[j];
            if (g[cv] == cv) continue;
            if (((finished_mask[j] >> inv_g[cv]) & 1u) || ((finished_mask[j] >> g[cv]) & 1u)) {
                return j;
            }
            break;
        }
        return 999;
    }

    int dfs(int depth, const Partition& part, bool is_first_prefix) {
        if (part.num_cells == n) {
            int cur_perm[22];
            for (int i = 0; i < n; ++i) {
                cur_perm[i] = std::countr_zero(part.cells[i]);
            }
            CanonCode code = encode_perm(n, adj, cur_perm);
            if (!has_first) {
                has_first = true;
                first_code = code;
                best_code = code;
                for (int i = 0; i < n; ++i) {
                    first_perm[i] = cur_perm[i];
                    best_perm[i] = cur_perm[i];
                }
                return 999;
            }
            if (code == first_code) {
                return register_aut(first_perm, cur_perm, depth);
            }
            if (code == best_code) {
                return register_aut(best_perm, cur_perm, depth);
            }
            if (code > best_code) {
                best_code = code;
                for (int i = 0; i < n; ++i) best_perm[i] = cur_perm[i];
            }
            return 999;
        }

        // Choose first cell of minimum size > 1.
        int target_idx = -1;
        int target_sz = 100;
        for (int i = 0; i < part.num_cells; ++i) {
            int sz = std::popcount(part.cells[i]);
            if (sz > 1 && sz < target_sz) {
                target_sz = sz;
                target_idx = i;
            }
        }

        uint32_t cell = part.cells[target_idx];
        finished_mask[depth] = 0u;
        int first_v = -1;
        uint32_t pruned = 0u;
        size_t pruned_gen_count = 0;

        for (uint32_t mm = cell; mm; mm &= mm - 1u) {
            int v = std::countr_zero(mm);
            if (first_v >= 0) {
                if (pruned_gen_count != gens.size() || (finished_mask[depth] & ~pruned)) {
                    pruned = orbit_closure(finished_mask[depth], depth);
                    pruned_gen_count = gens.size();
                }
                if ((pruned >> v) & 1u) continue;
            }
            bool child_first = (first_v < 0) && is_first_prefix;
            if (first_v < 0) first_v = v;

            cur_path[depth] = v;
            Partition next_part;
            next_part.num_cells = part.num_cells + 1;
            for (int i = 0; i < target_idx; ++i) next_part.cells[i] = part.cells[i];
            next_part.cells[target_idx] = (1u << v);
            next_part.cells[target_idx + 1] = cell ^ (1u << v);
            for (int i = target_idx + 1; i < part.num_cells; ++i) {
                next_part.cells[i + 1] = part.cells[i];
            }
            refine_partition(n, adj, next_part);

            int bj = dfs(depth + 1, next_part, child_first);
            if (bj < depth) return bj;
            if (bj == 999) {
                finished_mask[depth] |= (1u << v);
            }
        }

        if (is_first_prefix && first_v >= 0) {
            uint32_t orb = orbit_closure(1u << first_v, depth);
            aut_size *= static_cast<uint64_t>(std::popcount(orb));
        }
        return 999;
    }
};

CanonResult canonicalize(int n, const uint32_t* adj, int fixed_vertex = -1) {
    Canonicalizer canon;
    canon.n = n;
    canon.adj = adj;
    Partition init_part;
    uint32_t all_mask = (n == 32) ? ~0u : ((1u << n) - 1u);
    if (fixed_vertex >= 0 && n > 1) {
        init_part.num_cells = 2;
        init_part.cells[0] = (1u << fixed_vertex);
        init_part.cells[1] = all_mask ^ (1u << fixed_vertex);
    } else {
        init_part.num_cells = 1;
        init_part.cells[0] = all_mask;
    }
    refine_partition(n, adj, init_part);
    canon.dfs(0, init_part, true);
    return {canon.best_code, canon.aut_size, std::move(canon.gens)};
}

// Compute q_val[c] = c^T * mat * c mod MOD_PRIME for all c in [0, 2^h).
void compute_all_quad_forms_mod(int h, const uint32_t mat[22][22], std::vector<uint32_t>& q_val) {
    int m_lo = h / 2;
    int m_hi = h - m_lo;
    uint32_t lo_sz = 1u << m_lo;
    uint32_t hi_sz = 1u << m_hi;
    q_val.assign(1u << h, 0u);

    uint32_t q_lo[256];
    uint32_t q_hi[256];

    for (uint32_t mlo = 0; mlo < lo_sz; ++mlo) {
        uint64_t acc = 0ULL;
        for (uint32_t ma = mlo; ma; ma &= ma - 1u) {
            int i = std::countr_zero(ma);
            acc += mat[i][i];
            for (uint32_t mb = ma & (ma - 1u); mb; mb &= mb - 1u) {
                int j = std::countr_zero(mb);
                acc += 2ULL * mat[i][j];
            }
        }
        q_lo[mlo] = mod_reduce(acc);
    }

    for (uint32_t mhi = 0; mhi < hi_sz; ++mhi) {
        uint64_t acc = 0ULL;
        for (uint32_t ma = mhi; ma; ma &= ma - 1u) {
            int i = m_lo + std::countr_zero(ma);
            acc += mat[i][i];
            for (uint32_t mb = ma & (ma - 1u); mb; mb &= mb - 1u) {
                int j = m_lo + std::countr_zero(mb);
                acc += 2ULL * mat[i][j];
            }
        }
        q_hi[mhi] = mod_reduce(acc);
    }

    uint64_t cross[256];
    uint32_t w_vec[16];
    for (uint32_t mhi = 0; mhi < hi_sz; ++mhi) {
        for (int i = 0; i < m_lo; ++i) {
            uint64_t acc = 0ULL;
            for (uint32_t mb = mhi; mb; mb &= mb - 1u) {
                int j = m_lo + std::countr_zero(mb);
                acc += mat[i][j];
            }
            w_vec[i] = mod_reduce(2ULL * acc);
        }
        cross[0] = 0ULL;
        for (int bit = 0; bit < m_lo; ++bit) {
            uint64_t wv = w_vec[bit];
            uint32_t half = 1u << bit;
            for (uint32_t s = 0; s < half; ++s) {
                cross[s | half] = cross[s] + wv;
            }
        }
        uint64_t qh = static_cast<uint64_t>(q_hi[mhi]);
        uint32_t base = mhi << m_lo;
        for (uint32_t mlo = 0; mlo < lo_sz; ++mlo) {
            q_val[base | mlo] = mod_reduce(qh + static_cast<uint64_t>(q_lo[mlo]) + cross[mlo]);
        }
    }
}

// Compute exact integer q_val[c] = c^T * mat * c for all c in [0, 2^h), h <= 15.
// For adjugates of 0-1 matrices of order <= 15, |mat[i][j]| <= 40090 so |q_val[c]| < 1e7.
void compute_all_quad_forms_int(int h, const int32_t mat[16][16], std::vector<int32_t>& q_val) {
    int m_lo = h / 2;
    int m_hi = h - m_lo;
    uint32_t lo_sz = 1u << m_lo;
    uint32_t hi_sz = 1u << m_hi;
    q_val.assign(1u << h, 0);

    int32_t q_lo[256];
    int32_t q_hi[256];

    for (uint32_t mlo = 0; mlo < lo_sz; ++mlo) {
        int32_t acc = 0;
        for (uint32_t ma = mlo; ma; ma &= ma - 1u) {
            int i = std::countr_zero(ma);
            acc += mat[i][i];
            for (uint32_t mb = ma & (ma - 1u); mb; mb &= mb - 1u) {
                acc += 2 * mat[i][std::countr_zero(mb)];
            }
        }
        q_lo[mlo] = acc;
    }

    for (uint32_t mhi = 0; mhi < hi_sz; ++mhi) {
        int32_t acc = 0;
        for (uint32_t ma = mhi; ma; ma &= ma - 1u) {
            int i = m_lo + std::countr_zero(ma);
            acc += mat[i][i];
            for (uint32_t mb = ma & (ma - 1u); mb; mb &= mb - 1u) {
                acc += 2 * mat[i][m_lo + std::countr_zero(mb)];
            }
        }
        q_hi[mhi] = acc;
    }

    int32_t cross[256];
    int32_t w_vec[16];
    for (uint32_t mhi = 0; mhi < hi_sz; ++mhi) {
        for (int i = 0; i < m_lo; ++i) {
            int32_t acc = 0;
            for (uint32_t mb = mhi; mb; mb &= mb - 1u) {
                acc += mat[i][m_lo + std::countr_zero(mb)];
            }
            w_vec[i] = 2 * acc;
        }
        cross[0] = 0;
        for (int bit = 0; bit < m_lo; ++bit) {
            int32_t wv = w_vec[bit];
            uint32_t half = 1u << bit;
            for (uint32_t s = 0; s < half; ++s) {
                cross[s | half] = cross[s] + wv;
            }
        }
        int32_t qh = q_hi[mhi];
        uint32_t base = mhi << m_lo;
        for (uint32_t mlo = 0; mlo < lo_sz; ++mlo) {
            q_val[base | mlo] = qh + q_lo[mlo] + cross[mlo];
        }
    }
}

struct SmallGraph {
    int n = 0;
    std::array<uint32_t, 22> adj{};
    int n_neg = 0;
    int n_zero = 0;
    int64_t det_basis = 1;
    uint64_t aut_size = 1ULL;
    std::vector<std::array<int, 22>> aut_gens;
};

// Build W(6) from its definition in Section 1.1:
// 6 points (0..5, clique K_6) and 15 pairs (6..20, disjoint pairs adjacent,
// point adjacent to pairs containing it).
std::array<uint32_t, 22> build_graph_w_six() {
    std::array<uint32_t, 22> adj{};
    for (int i = 0; i < 6; ++i) {
        for (int j = i + 1; j < 6; ++j) {
            adj[i] |= (1u << j);
            adj[j] |= (1u << i);
        }
    }
    std::array<std::pair<int, int>, 15> pairs{};
    int idx = 0;
    for (int i = 0; i < 6; ++i) {
        for (int j = i + 1; j < 6; ++j) {
            pairs[idx++] = {i, j};
        }
    }
    for (int a = 0; a < 15; ++a) {
        int va = 6 + a;
        int ia = pairs[a].first;
        int ja = pairs[a].second;
        adj[va] |= (1u << ia) | (1u << ja);
        adj[ia] |= (1u << va);
        adj[ja] |= (1u << va);
        for (int b = a + 1; b < 15; ++b) {
            int ib = pairs[b].first;
            int jb = pairs[b].second;
            if (ia != ib && ia != jb && ja != ib && ja != jb) {
                int vb = 6 + b;
                adj[va] |= (1u << vb);
                adj[vb] |= (1u << va);
            }
        }
    }
    return adj;
}

// Verify Proposition 3.1 degree-bound inequalities (Section 3).
bool verify_degree_bounds() {
    auto check_case = [](int n, long double lo_val, long double hi_val, long double bound_sum,
                         long double max_prod) -> bool {
        long double c_ratio = 5.0L / static_cast<long double>(n - 6);
        long double s_val = lo_val + bound_sum;
        if (!(10.0L * lo_val > 5.0L * n + 2.0L * c_ratio * bound_sum + 1e-6L)) return false;
        long double lhs = s_val * s_val + c_ratio * bound_sum * bound_sum;
        long double rhs = 5.0L * lo_val * (static_cast<long double>(n) - lo_val);
        if (!(lhs > rhs + 1e-6L)) return false;
        long double prod = hi_val * std::pow(bound_sum / static_cast<long double>(n - 6), n - 6)
                         * std::pow(s_val / 5.0L, 5);
        if (!(prod < max_prod && max_prod < 1.0L)) return false;
        return true;
    };

    bool ok_twentytwo = check_case(22, 15.0L, 21.0L, 7.53L, 0.23L);
    bool ok_twentyone_a = check_case(21, 14.5L, 20.0L, 6.85L, 0.23L);
    bool ok_twentyone_b = check_case(21, 14.0L, 14.5L, 7.69L, 0.99L);
    return ok_twentytwo && ok_twentyone_a && ok_twentyone_b;
}

// Candidate stores neighbor bitmask, group id, and dsig = det(S + b) mod MOD_PRIME (< 0).
struct Cand {
    uint32_t mask = 0u;
    uint32_t grp = 0u;
    uint32_t dsig = 0u;
};

struct SearchEngine {
    int h = 0;
    int v_idx = 0;
    int k_h = 4;
    int target_n = 22;
    int target_d = 0;
    bool collect_classes = false;
    bool stop_on_first = false;

    uint64_t nodes_visited = 0ULL;
    uint64_t raw_solutions = 0ULL;
    uint64_t verified_solutions = 0ULL;
    bool internal_error = false;
    std::set<CanonCode> found_classes;

    std::chrono::steady_clock::time_point start_time;
    double time_limit_sec = 470.0;
    bool timed_out = false;

    std::vector<Cand> pool[22];

    inline bool check_timeout() {
        if ((++nodes_visited & 65535ULL) == 0ULL) {
            double sec = std::chrono::duration<double>(
                std::chrono::steady_clock::now() - start_time).count();
            if (sec >= time_limit_sec) {
                timed_out = true;
                return true;
            }
        }
        return timed_out;
    }

    void record_solution(const std::array<uint32_t, 22>& adj_sol) {
        raw_solutions++;
        InertiaResult in = exact_inertia(target_n, adj_sol.data());
        int k_sol = in.n_neg + in.n_zero;
        bool deg_ok = true;
        for (int i = 0; i < target_n; ++i) {
            int deg = std::popcount(adj_sol[i]);
            if (deg < target_d) deg_ok = false;
        }
        if (std::popcount(adj_sol[v_idx]) != target_d) deg_ok = false;
        if (!in.exact_div_ok || k_sol > 5 || !deg_ok) {
            internal_error = true;
            return;
        }
        verified_solutions++;
        if (collect_classes) {
            CanonResult cr = canonicalize(target_n, adj_sol.data());
            found_classes.insert(cr.code);
        }
    }

    void dfs_nonsing(int depth, int m, int r, const uint32_t invA[22][22], uint32_t det_s,
                     const std::array<int, 22>& need, const std::array<uint32_t, 22>& adj_s) {
        if (check_timeout()) return;
        if (stop_on_first && verified_solutions > 0ULL) return;

        auto& cands = pool[depth];
        int len = static_cast<int>(cands.size());

        if (r == 0) {
            for (int i = 0; i < m; ++i) {
                if (i != v_idx && need[i] > 0) return;
            }
            record_solution(adj_s);
            return;
        }

        if (r == 1) {
            uint32_t must_s = 0u;
            for (int i = 0; i < m; ++i) {
                if (i == v_idx) continue;
                if (need[i] > 1) return;
                if (need[i] == 1) must_s |= (1u << i);
            }
            for (int i = 0; i < len; ++i) {
                uint32_t bm = cands[i].mask;
                if (bm == 0u) continue;
                if ((bm & must_s) == must_s && std::popcount(bm) >= target_d) {
                    std::array<uint32_t, 22> adj_sol = adj_s;
                    adj_sol[m] = bm;
                    for (uint32_t mm = bm; mm; mm &= mm - 1u) {
                        adj_sol[std::countr_zero(mm)] |= (1u << m);
                    }
                    record_solution(adj_sol);
                    if (stop_on_first && verified_solutions > 0ULL) return;
                }
            }
            return;
        }

        // Single pass: count groups, group coverage, and smallest group.
        int total_groups = 0;
        int grp_cnt[22] = {};
        int cand_cnt[22] = {};
        int min_grp_sz = 1000000;
        int min_grp_s = 0;
        int min_grp_e = 0;

        int pos = 0;
        while (pos < len) {
            uint32_t g = cands[pos].grp;
            int gs = pos;
            uint32_t g_union = 0u;
            while (pos < len && cands[pos].grp == g) {
                uint32_t bm = cands[pos].mask;
                g_union |= bm;
                for (uint32_t mm = bm; mm; mm &= mm - 1u) {
                    cand_cnt[std::countr_zero(mm)]++;
                }
                pos++;
            }
            int sz = pos - gs;
            if (sz < min_grp_sz) {
                min_grp_sz = sz;
                min_grp_s = gs;
                min_grp_e = pos;
            }
            total_groups++;
            for (uint32_t mm = g_union; mm; mm &= mm - 1u) {
                grp_cnt[std::countr_zero(mm)]++;
            }
        }

        if (total_groups < r) return;

        int forced_x = -1;
        int best_x = -1;
        int best_slack = 1000000;
        int best_cc = 1000000;
        for (int i = 0; i < m; ++i) {
            if (i == v_idx) continue;
            if (need[i] > r) return;
            if (need[i] > 0) {
                if (grp_cnt[i] < need[i]) return;
                int slack = grp_cnt[i] - need[i];
                if (slack == 0) {
                    if (forced_x < 0 || cand_cnt[i] < cand_cnt[forced_x]) {
                        forced_x = i;
                    }
                }
                if (slack < best_slack || (slack == best_slack && cand_cnt[i] < best_cc)) {
                    best_slack = slack;
                    best_cc = cand_cnt[i];
                    best_x = i;
                }
            }
        }

        const uint32_t inv_det_s = mod_inv(det_s);

        auto try_candidate = [&](int idx) {
            const uint32_t b = cands[idx].mask;
            const uint32_t b_grp = cands[idx].grp;
            const uint32_t det_new = cands[idx].dsig;
            const int r_child = r - 1;

            std::array<int, 22> need_child{};
            uint32_t must_s = 0u;
            for (int i = 0; i < m; ++i) {
                int ni = need[i] - static_cast<int>((b >> i) & 1u);
                need_child[i] = ni;
                if (i != v_idx) {
                    if (ni > r_child) return;
                    if (ni == r_child) must_s |= (1u << i);
                }
            }
            int deg_w = std::popcount(b);
            int need_w = target_d - deg_w;
            if (need_w > r_child) return;
            need_child[m] = need_w;
            bool must_eps_one = (need_w == r_child);

            // u = invA * b mod MOD_PRIME
            uint32_t u_vec[22];
            for (int i = 0; i < m; ++i) {
                uint64_t sum = 0ULL;
                for (uint32_t mm = b; mm; mm &= mm - 1u) {
                    sum += invA[i][std::countr_zero(mm)];
                }
                u_vec[i] = mod_reduce(sum);
            }

            const uint32_t alpha = mod_mul(det_new, inv_det_s);
            const int min_deg_child = target_d - (r_child - 1);

            bool use_tbl = (len >= 24);
            uint64_t tbl_a[64], tbl_b[64], tbl_c[64], tbl_d[16];
            if (use_tbl) {
                tbl_a[0] = tbl_b[0] = tbl_c[0] = tbl_d[0] = 0ULL;
                for (int bit = 0; bit < 6; ++bit) {
                    uint64_t val = (bit < m) ? u_vec[bit] : 0ULL;
                    int half = 1 << bit;
                    for (int s = 0; s < half; ++s) tbl_a[s | half] = tbl_a[s] + val;
                }
                for (int bit = 0; bit < 6; ++bit) {
                    uint64_t val = (6 + bit < m) ? u_vec[6 + bit] : 0ULL;
                    int half = 1 << bit;
                    for (int s = 0; s < half; ++s) tbl_b[s | half] = tbl_b[s] + val;
                }
                for (int bit = 0; bit < 6; ++bit) {
                    uint64_t val = (12 + bit < m) ? u_vec[12 + bit] : 0ULL;
                    int half = 1 << bit;
                    for (int s = 0; s < half; ++s) tbl_c[s | half] = tbl_c[s] + val;
                }
                for (int bit = 0; bit < 4; ++bit) {
                    uint64_t val = (18 + bit < m) ? u_vec[18 + bit] : 0ULL;
                    int half = 1 << bit;
                    for (int s = 0; s < half; ++s) tbl_d[s | half] = tbl_d[s] + val;
                }
            }

            auto dot_u = [&](uint32_t bm) -> uint32_t {
                if (use_tbl) {
                    uint64_t acc = tbl_a[bm & 63u] + tbl_b[(bm >> 6) & 63u]
                                 + tbl_c[(bm >> 12) & 63u] + tbl_d[bm >> 18];
                    return mod_reduce(acc);
                }
                uint64_t acc = 0ULL;
                for (uint32_t mm = bm; mm; mm &= mm - 1u) {
                    acc += u_vec[std::countr_zero(mm)];
                }
                return mod_reduce(acc);
            };

            if (r_child == 1) {
                for (int j = 0; j < len; ++j) {
                    uint32_t bm = cands[j].mask;
                    if (bm == 0u || cands[j].grp == b_grp) continue;
                    if ((bm & must_s) != must_s) continue;
                    int pc = std::popcount(bm);
                    if (pc + 1 < target_d) continue;

                    uint32_t d_zero = dot_u(bm);
                    uint32_t base_term = mod_mul(alpha, cands[j].dsig);
                    if (!must_eps_one && pc >= target_d) {
                        uint32_t sq = mod_mul(d_zero, d_zero);
                        uint32_t dsig_zero = mod_sub(base_term, mod_mul(det_s, sq));
                        if (dsig_zero > HALF_PRIME) {
                            std::array<uint32_t, 22> adj_sol = adj_s;
                            adj_sol[m] = b;
                            for (uint32_t mm = b; mm; mm &= mm - 1u) {
                                adj_sol[std::countr_zero(mm)] |= (1u << m);
                            }
                            adj_sol[m + 1] = bm;
                            for (uint32_t mm = bm; mm; mm &= mm - 1u) {
                                adj_sol[std::countr_zero(mm)] |= (1u << (m + 1));
                            }
                            record_solution(adj_sol);
                            if (stop_on_first && verified_solutions > 0ULL) return;
                        }
                        uint32_t two_d_minus = mod_sub(mod_add(d_zero, d_zero), 1u);
                        uint32_t dsig_one = mod_add(dsig_zero, mod_mul(det_s, two_d_minus));
                        if (dsig_one > HALF_PRIME) {
                            uint32_t bm_one = bm | (1u << m);
                            std::array<uint32_t, 22> adj_sol = adj_s;
                            adj_sol[m] = b;
                            for (uint32_t mm = b; mm; mm &= mm - 1u) {
                                adj_sol[std::countr_zero(mm)] |= (1u << m);
                            }
                            adj_sol[m + 1] = bm_one;
                            for (uint32_t mm = bm_one; mm; mm &= mm - 1u) {
                                adj_sol[std::countr_zero(mm)] |= (1u << (m + 1));
                            }
                            record_solution(adj_sol);
                            if (stop_on_first && verified_solutions > 0ULL) return;
                        }
                    } else {
                        uint32_t d_one = (d_zero == 0u)
                            ? static_cast<uint32_t>(MOD_PRIME - 1ULL) : (d_zero - 1u);
                        uint32_t sq_one = mod_mul(d_one, d_one);
                        uint32_t dsig_one = mod_sub(base_term, mod_mul(det_s, sq_one));
                        if (dsig_one > HALF_PRIME) {
                            uint32_t bm_one = bm | (1u << m);
                            std::array<uint32_t, 22> adj_sol = adj_s;
                            adj_sol[m] = b;
                            for (uint32_t mm = b; mm; mm &= mm - 1u) {
                                adj_sol[std::countr_zero(mm)] |= (1u << m);
                            }
                            adj_sol[m + 1] = bm_one;
                            for (uint32_t mm = bm_one; mm; mm &= mm - 1u) {
                                adj_sol[std::countr_zero(mm)] |= (1u << (m + 1));
                            }
                            record_solution(adj_sol);
                            if (stop_on_first && verified_solutions > 0ULL) return;
                        }
                    }
                }
                return;
            }

            // r_child >= 2: build child candidate list and check feasibility BEFORE updating invA.
            auto& next_cands = pool[depth + 1];
            next_cands.clear();
            int next_groups = 0;
            uint32_t prev_g = ~0u;
            uint32_t cur_g_union = 0u;
            int child_gcnt[22] = {};

            for (int j = 0; j < len; ++j) {
                uint32_t bm = cands[j].mask;
                if (bm == 0u || cands[j].grp == b_grp) continue;
                if ((bm & must_s) != must_s) continue;
                int pc = std::popcount(bm);
                if (pc + 1 < min_deg_child) continue;

                uint32_t d_zero = dot_u(bm);
                uint32_t base_term = mod_mul(alpha, cands[j].dsig);
                uint32_t cg = cands[j].grp;
                uint32_t added_union = 0u;

                if (!must_eps_one && pc >= min_deg_child) {
                    uint32_t sq = mod_mul(d_zero, d_zero);
                    uint32_t dsig_zero = mod_sub(base_term, mod_mul(det_s, sq));
                    if (dsig_zero > HALF_PRIME) {
                        next_cands.push_back({bm, cg, dsig_zero});
                        added_union |= bm;
                    }
                    uint32_t two_d_minus = mod_sub(mod_add(d_zero, d_zero), 1u);
                    uint32_t dsig_one = mod_add(dsig_zero, mod_mul(det_s, two_d_minus));
                    if (dsig_one > HALF_PRIME) {
                        uint32_t bm_one = bm | (1u << m);
                        next_cands.push_back({bm_one, cg, dsig_one});
                        added_union |= bm_one;
                    }
                } else {
                    uint32_t d_one = (d_zero == 0u)
                        ? static_cast<uint32_t>(MOD_PRIME - 1ULL) : (d_zero - 1u);
                    uint32_t sq_one = mod_mul(d_one, d_one);
                    uint32_t dsig_one = mod_sub(base_term, mod_mul(det_s, sq_one));
                    if (dsig_one > HALF_PRIME) {
                        uint32_t bm_one = bm | (1u << m);
                        next_cands.push_back({bm_one, cg, dsig_one});
                        added_union |= bm_one;
                    }
                }

                if (added_union != 0u) {
                    if (cg != prev_g) {
                        if (prev_g != ~0u) {
                            for (uint32_t mm = cur_g_union; mm; mm &= mm - 1u) {
                                child_gcnt[std::countr_zero(mm)]++;
                            }
                        }
                        prev_g = cg;
                        cur_g_union = added_union;
                        next_groups++;
                    } else {
                        cur_g_union |= added_union;
                    }
                }
            }
            if (prev_g != ~0u) {
                for (uint32_t mm = cur_g_union; mm; mm &= mm - 1u) {
                    child_gcnt[std::countr_zero(mm)]++;
                }
            }

            if (next_groups < r_child) return;
            for (int i = 0; i <= m; ++i) {
                if (i != v_idx && need_child[i] > 0 && child_gcnt[i] < need_child[i]) return;
            }

            // Update inverse matrix via Sherman-Morrison border formula.
            uint32_t inv_alpha = mod_mul(det_s, mod_inv(det_new));
            uint32_t inv_child[22][22];
            uint32_t scaled_u[22];
            for (int i = 0; i < m; ++i) scaled_u[i] = mod_mul(inv_alpha, u_vec[i]);
            for (int i = 0; i < m; ++i) {
                uint32_t si = scaled_u[i];
                for (int j = i; j < m; ++j) {
                    uint32_t val = mod_add(invA[i][j], mod_mul(si, u_vec[j]));
                    inv_child[i][j] = val;
                    inv_child[j][i] = val;
                }
                uint32_t neg_si = mod_neg(si);
                inv_child[i][m] = neg_si;
                inv_child[m][i] = neg_si;
            }
            inv_child[m][m] = inv_alpha;

            std::array<uint32_t, 22> adj_child = adj_s;
            adj_child[m] = b;
            for (uint32_t mm = b; mm; mm &= mm - 1u) {
                adj_child[std::countr_zero(mm)] |= (1u << m);
            }

            dfs_nonsing(depth + 1, m + 1, r_child, inv_child, det_new, need_child, adj_child);
        };

        // Check forced-group branching first.
        int fx_s = 0, fx_e = 0, fx_cnt = 1000000;
        if (forced_x >= 0) {
            int scan_idx = 0;
            while (scan_idx < len) {
                uint32_t g = cands[scan_idx].grp;
                int gs = scan_idx;
                int cnt_in = 0;
                while (scan_idx < len && cands[scan_idx].grp == g) {
                    if ((cands[scan_idx].mask >> forced_x) & 1u) cnt_in++;
                    scan_idx++;
                }
                if (cnt_in > 0 && cnt_in < fx_cnt) {
                    fx_cnt = cnt_in;
                    fx_s = gs;
                    fx_e = scan_idx;
                }
            }
        }

        if (total_groups == r && (forced_x < 0 || min_grp_sz <= fx_cnt)) {
            for (int i = min_grp_s; i < min_grp_e; ++i) {
                try_candidate(i);
                if (timed_out || (stop_on_first && verified_solutions > 0ULL)) return;
            }
            return;
        }

        if (forced_x >= 0) {
            for (int i = fx_s; i < fx_e; ++i) {
                if ((cands[i].mask >> forced_x) & 1u) {
                    try_candidate(i);
                    if (timed_out || (stop_on_first && verified_solutions > 0ULL)) return;
                }
            }
            return;
        }

        if (best_x >= 0) {
            int rem_gx = grp_cnt[best_x];
            int scan_idx = 0;
            while (scan_idx < len && rem_gx >= need[best_x]) {
                uint32_t g = cands[scan_idx].grp;
                int gs = scan_idx;
                bool has_x = false;
                while (scan_idx < len && cands[scan_idx].grp == g) {
                    if ((cands[scan_idx].mask >> best_x) & 1u) has_x = true;
                    scan_idx++;
                }
                if (!has_x) continue;
                for (int i = gs; i < scan_idx; ++i) {
                    if ((cands[i].mask >> best_x) & 1u) {
                        try_candidate(i);
                        cands[i].mask = 0u;
                        if (timed_out || (stop_on_first && verified_solutions > 0ULL)) return;
                    }
                }
                rem_gx--;
            }
        } else {
            int rem_g = total_groups;
            int scan_idx = 0;
            while (scan_idx < len && rem_g >= r) {
                uint32_t g = cands[scan_idx].grp;
                int gs = scan_idx;
                while (scan_idx < len && cands[scan_idx].grp == g) scan_idx++;
                for (int i = gs; i < scan_idx; ++i) {
                    try_candidate(i);
                    cands[i].mask = 0u;
                    if (timed_out || (stop_on_first && verified_solutions > 0ULL)) return;
                }
                rem_g--;
            }
        }
    }

    // General recursive search for the 613 special graphs (k(H) = 3 or n_zero(H) > 0).
    // Transitions into dfs_nonsing as soon as k(S) == 5 and n_zero(S) == 0.
    void dfs_general(int depth, int m, int r, const std::array<uint32_t, 22>& adj_s,
                     const std::array<int, 22>& need, bool has_s_zero) {
        if (check_timeout()) return;
        if (stop_on_first && verified_solutions > 0ULL) return;

        InertiaResult in = exact_inertia(m, adj_s.data());
        if (!in.exact_div_ok) {
            internal_error = true;
            return;
        }
        int k_s = in.n_neg + in.n_zero;
        if (k_s > 5) return;

        if (r == 0) {
            for (int i = 0; i < m; ++i) {
                if (i != v_idx && need[i] > 0) return;
            }
            record_solution(adj_s);
            return;
        }

        uint32_t must_s = 0u;
        for (int i = 0; i < m; ++i) {
            if (i == v_idx) continue;
            if (need[i] > r) return;
            if (need[i] == r) must_s |= (1u << i);
        }
        int min_deg_cand = target_d - (r - 1);

        auto& cands = pool[depth];

        // Transition to fast nonsingular search if k(S) == 5 and n_zero(S) == 0.
        if (k_s == 5 && in.n_zero == 0) {
            uint32_t mat_m[22][22];
            for (int i = 0; i < m; ++i) {
                for (int j = 0; j < m; ++j) {
                    mat_m[i][j] = ((adj_s[i] >> j) & 1u) ? 1u : 0u;
                }
            }
            uint32_t inv_m[22][22];
            if (!invert_mod_prime(m, mat_m, inv_m)) {
                internal_error = true;
                return;
            }
            uint32_t det_s = signed_to_mod(in.det_basis);

            int write_idx = 0;
            uint32_t next_gid = 0u;
            for (size_t i = 0; i < cands.size(); ++i) {
                uint32_t bm = cands[i].mask;
                if (bm == 0u) continue;
                if ((bm & must_s) != must_s) continue;
                if (std::popcount(bm) < min_deg_cand) continue;
                uint64_t quad = 0ULL;
                for (uint32_t ma = bm; ma; ma &= ma - 1u) {
                    int a = std::countr_zero(ma);
                    quad += inv_m[a][a];
                    for (uint32_t mb = ma & (ma - 1u); mb; mb &= mb - 1u) {
                        int b = std::countr_zero(mb);
                        quad += 2ULL * inv_m[a][b];
                    }
                }
                uint32_t sig = mod_neg(mod_reduce(quad));
                uint32_t dsig = mod_mul(det_s, sig);
                if (dsig > HALF_PRIME) {
                    uint32_t gid = has_s_zero ? cands[i].grp : (next_gid++);
                    cands[write_idx++] = {bm, gid, dsig};
                }
            }
            cands.resize(static_cast<size_t>(write_idx));
            dfs_nonsing(depth, m, r, inv_m, det_s, need, adj_s);
            return;
        }

        // Filter candidates by Signs (when k_s == 5 and n_zero > 0) and Degrees.
        bool now_s_zero = has_s_zero || (k_s == 5);
        if (k_s == 5 && in.n_zero > 0) {
            int rb = in.basis_size;
            int nz = in.n_zero;
            uint32_t mat_b[22][22];
            uint32_t inv_b[22][22];
            for (int i = 0; i < rb; ++i) {
                int ri = in.basis_idx[i];
                for (int j = 0; j < rb; ++j) {
                    mat_b[i][j] = ((adj_s[ri] >> in.basis_idx[j]) & 1u) ? 1u : 0u;
                }
            }
            if (rb > 0 && !invert_mod_prime(rb, mat_b, inv_b)) {
                internal_error = true;
                return;
            }
            uint32_t mat_cb[22][22];
            for (int t = 0; t < nz; ++t) {
                int nt = in.null_idx[t];
                for (int j = 0; j < rb; ++j) {
                    uint64_t acc = 0ULL;
                    for (int l = 0; l < rb; ++l) {
                        if ((adj_s[nt] >> in.basis_idx[l]) & 1u) {
                            acc += inv_b[l][j];
                        }
                    }
                    mat_cb[t][j] = mod_reduce(acc);
                }
            }
            uint32_t det_b = signed_to_mod(in.det_basis);
            bool det_b_pos = ((in.n_neg & 1) == 0);

            int write_idx = 0;
            uint32_t next_gid = 0u;
            for (size_t i = 0; i < cands.size(); ++i) {
                uint32_t bm = cands[i].mask;
                if (bm == 0u) continue;
                if ((bm & must_s) != must_s) continue;
                if (std::popcount(bm) < min_deg_cand) continue;

                bool w_nonzero = false;
                for (int t = 0; t < nz; ++t) {
                    uint64_t acc = 0ULL;
                    for (int j = 0; j < rb; ++j) {
                        if ((bm >> in.basis_idx[j]) & 1u) acc += mat_cb[t][j];
                    }
                    uint32_t proj = mod_reduce(acc);
                    uint32_t b_null = (bm >> in.null_idx[t]) & 1u;
                    if (b_null != proj) {
                        w_nonzero = true;
                        break;
                    }
                }
                bool keep = w_nonzero;
                if (!keep) {
                    uint64_t quad = 0ULL;
                    for (int a = 0; a < rb; ++a) {
                        if (!((bm >> in.basis_idx[a]) & 1u)) continue;
                        quad += inv_b[a][a];
                        for (int b = a + 1; b < rb; ++b) {
                            if ((bm >> in.basis_idx[b]) & 1u) {
                                quad += 2ULL * inv_b[a][b];
                            }
                        }
                    }
                    uint32_t sig = mod_neg(mod_reduce(quad));
                    uint32_t prod = mod_mul(det_b, sig);
                    if (det_b_pos) keep = (prod > 0u && prod <= HALF_PRIME);
                    else keep = (prod > HALF_PRIME);
                }
                if (keep) {
                    uint32_t gid = has_s_zero ? cands[i].grp : (next_gid++);
                    cands[write_idx++] = {bm, gid, 0u};
                }
            }
            cands.resize(static_cast<size_t>(write_idx));
        } else {
            int write_idx = 0;
            for (size_t i = 0; i < cands.size(); ++i) {
                uint32_t bm = cands[i].mask;
                if (bm == 0u) continue;
                if ((bm & must_s) != must_s) continue;
                if (std::popcount(bm) < min_deg_cand) continue;
                cands[write_idx++] = cands[i];
            }
            cands.resize(static_cast<size_t>(write_idx));
        }

        int len = static_cast<int>(cands.size());
        if (len == 0) return;

        if (r == 1) {
            for (int i = 0; i < len; ++i) {
                uint32_t bm = cands[i].mask;
                std::array<uint32_t, 22> adj_sol = adj_s;
                adj_sol[m] = bm;
                for (uint32_t mm = bm; mm; mm &= mm - 1u) {
                    adj_sol[std::countr_zero(mm)] |= (1u << m);
                }
                record_solution(adj_sol);
                if (stop_on_first && verified_solutions > 0ULL) return;
            }
            return;
        }

        // Room rule (Section 4.2) for special H (all have 7 <= h <= 10).
        if (h <= 10) {
            int room_avail = 0;
            for (int i = 0; i < h; ++i) {
                int nd = (need[i] > 0) ? need[i] : 0;
                room_avail += (r - nd);
            }
            int room_cap = (k_h == 4) ? 1 : 4;
            uint32_t h_mask = (1u << h) - 1u;
            uint16_t c_mult[1024] = {};
            uint32_t last_g_seen[1024];
            if (now_s_zero) {
                std::fill(last_g_seen, last_g_seen + (1u << h), ~0u);
            }
            for (int i = 0; i < len; ++i) {
                uint32_t ch = cands[i].mask & h_mask;
                if (now_s_zero) {
                    if (last_g_seen[ch] != cands[i].grp) {
                        last_g_seen[ch] = cands[i].grp;
                        if (c_mult[ch] < room_cap) c_mult[ch]++;
                    }
                } else {
                    c_mult[ch] = static_cast<uint16_t>(room_cap);
                }
            }
            int hist[16] = {};
            for (uint32_t ch = 0; ch < (1u << h); ++ch) {
                if (c_mult[ch] > 0) {
                    int non_nb = h - std::popcount(ch);
                    hist[non_nb] += c_mult[ch];
                }
            }
            int rem_need = r;
            int min_non_nb_sum = 0;
            for (int non_nb = 0; non_nb <= h && rem_need > 0; ++non_nb) {
                int take = std::min(rem_need, hist[non_nb]);
                min_non_nb_sum += take * non_nb;
                rem_need -= take;
            }
            if (rem_need > 0 || min_non_nb_sum > room_avail) return;
        }

        auto try_general_cand = [&](int idx, bool include_self_group) {
            const uint32_t b = cands[idx].mask;
            const uint32_t b_grp = cands[idx].grp;
            const int r_child = r - 1;

            std::array<int, 22> need_child{};
            uint32_t must_child = 0u;
            for (int i = 0; i < m; ++i) {
                int ni = need[i] - static_cast<int>((b >> i) & 1u);
                need_child[i] = ni;
                if (i != v_idx) {
                    if (ni > r_child) return;
                    if (ni == r_child) must_child |= (1u << i);
                }
            }
            int need_w = target_d - std::popcount(b);
            if (need_w > r_child) return;
            need_child[m] = need_w;
            bool must_eps_one = (need_w == r_child);
            int min_deg_child = target_d - (r_child - 1);

            auto& next_cands = pool[depth + 1];
            next_cands.clear();
            for (int j = 0; j < len; ++j) {
                uint32_t bm = cands[j].mask;
                if (bm == 0u) continue;
                if (!include_self_group && cands[j].grp == b_grp) continue;
                if ((bm & must_child) != must_child) continue;
                int pc = std::popcount(bm);
                if (pc + 1 < min_deg_child) continue;
                if (!must_eps_one && pc >= min_deg_child) {
                    next_cands.push_back({bm, cands[j].grp, 0u});
                }
                next_cands.push_back({bm | (1u << m), cands[j].grp, 0u});
            }

            std::array<uint32_t, 22> adj_child = adj_s;
            adj_child[m] = b;
            for (uint32_t mm = b; mm; mm &= mm - 1u) {
                adj_child[std::countr_zero(mm)] |= (1u << m);
            }
            dfs_general(depth + 1, m + 1, r_child, adj_child, need_child, now_s_zero);
        };

        if (now_s_zero) {
            int total_groups = 0;
            int grp_cnt[22] = {};
            int cand_cnt[22] = {};
            int pos = 0;
            while (pos < len) {
                uint32_t g = cands[pos].grp;
                uint32_t g_union = 0u;
                while (pos < len && cands[pos].grp == g) {
                    uint32_t bm = cands[pos].mask;
                    g_union |= bm;
                    for (uint32_t mm = bm; mm; mm &= mm - 1u) {
                        cand_cnt[std::countr_zero(mm)]++;
                    }
                    pos++;
                }
                total_groups++;
                for (uint32_t mm = g_union; mm; mm &= mm - 1u) {
                    grp_cnt[std::countr_zero(mm)]++;
                }
            }
            if (total_groups < r) return;

            int best_x = -1;
            int best_slack = 1000000;
            int best_cc = 1000000;
            for (int i = 0; i < m; ++i) {
                if (i == v_idx) continue;
                if (need[i] > 0) {
                    if (grp_cnt[i] < need[i]) return;
                    int slack = grp_cnt[i] - need[i];
                    if (slack < best_slack || (slack == best_slack && cand_cnt[i] < best_cc)) {
                        best_slack = slack;
                        best_cc = cand_cnt[i];
                        best_x = i;
                    }
                }
            }

            if (best_x >= 0) {
                int rem_gx = grp_cnt[best_x];
                int scan_idx = 0;
                while (scan_idx < len && rem_gx >= need[best_x]) {
                    uint32_t g = cands[scan_idx].grp;
                    int gs = scan_idx;
                    bool has_x = false;
                    while (scan_idx < len && cands[scan_idx].grp == g) {
                        if ((cands[scan_idx].mask >> best_x) & 1u) has_x = true;
                        scan_idx++;
                    }
                    if (!has_x) continue;
                    for (int i = gs; i < scan_idx; ++i) {
                        if ((cands[i].mask >> best_x) & 1u) {
                            try_general_cand(i, false);
                            cands[i].mask = 0u;
                            if (timed_out || (stop_on_first && verified_solutions > 0ULL)) return;
                        }
                    }
                    rem_gx--;
                }
            } else {
                int rem_g = total_groups;
                int scan_idx = 0;
                while (scan_idx < len && rem_g >= r) {
                    uint32_t g = cands[scan_idx].grp;
                    int gs = scan_idx;
                    while (scan_idx < len && cands[scan_idx].grp == g) scan_idx++;
                    for (int i = gs; i < scan_idx; ++i) {
                        try_general_cand(i, false);
                        cands[i].mask = 0u;
                        if (timed_out || (stop_on_first && verified_solutions > 0ULL)) return;
                    }
                    rem_g--;
                }
            }
        } else {
            int cand_cnt[22] = {};
            for (int i = 0; i < len; ++i) {
                for (uint32_t mm = cands[i].mask; mm; mm &= mm - 1u) {
                    cand_cnt[std::countr_zero(mm)]++;
                }
            }
            int best_x = -1;
            int best_cc = 1000000;
            for (int i = 0; i < m; ++i) {
                if (i == v_idx) continue;
                if (need[i] > 0) {
                    if (cand_cnt[i] == 0) return;
                    if (cand_cnt[i] < best_cc) {
                        best_cc = cand_cnt[i];
                        best_x = i;
                    }
                }
            }
            for (int i = 0; i < len; ++i) {
                if (best_x >= 0 && !((cands[i].mask >> best_x) & 1u)) continue;
                try_general_cand(i, true);
                cands[i].mask = 0u;
                if (timed_out || (stop_on_first && verified_solutions > 0ULL)) return;
            }
        }
    }

    // Entry point: search completions of a single graph H to target_n vertices.
    void search_one_graph(const SmallGraph& graph_h) {
        h = graph_h.n;
        v_idx = h;
        k_h = graph_h.n_neg + graph_h.n_zero;
        target_d = target_n - 1 - h;

        std::array<int, 22> need_init{};
        uint32_t must_h = 0u;
        int total_need = 0;
        for (int i = 0; i < h; ++i) {
            int deg_i = std::popcount(graph_h.adj[i]);
            need_init[i] = target_d - deg_i;
            if (need_init[i] > target_d) return;
            if (need_init[i] == target_d) must_h |= (1u << i);
            if (need_init[i] > 0) total_need += need_init[i];
        }
        need_init[v_idx] = 0;

        // Special graphs (k(H) < 4 or n_zero(H) > 0): use general search.
        if (k_h < 4 || graph_h.n_zero > 0) {
            pool[0].clear();
            uint32_t total_sub = 1u << h;
            for (uint32_t c = 0; c < total_sub; ++c) {
                if ((c & must_h) == must_h) {
                    pool[0].push_back({c | (1u << h), c, 0u});
                }
            }
            std::array<uint32_t, 22> adj_s = graph_h.adj;
            adj_s[h] = 0u;
            dfs_general(0, h + 1, target_d, adj_s, need_init, false);
            return;
        }

        // Regular graph H (n_neg == 4, n_zero == 0): exact integer adjugate at depth 0
        // + Aut(H) orbit breaking + exact modular Sherman-Morrison recursion.
        uint32_t mat_h[22][22];
        uint32_t inv_h[22][22];
        for (int i = 0; i < h; ++i) {
            for (int j = 0; j < h; ++j) {
                mat_h[i][j] = ((graph_h.adj[i] >> j) & 1u) ? 1u : 0u;
            }
        }
        if (!invert_mod_prime(h, mat_h, inv_h)) {
            internal_error = true;
            return;
        }

        const int64_t det_h_signed = graph_h.det_basis;
        if (det_h_signed <= 0) {
            internal_error = true;
            return;
        }
        const uint32_t det_h_mod = signed_to_mod(det_h_signed);
        const uint32_t inv_det_h_mod = mod_inv(det_h_mod);
        const uint32_t det_next = mod_neg(det_h_mod); // det(H + v + w) = -det(H) < 0
        const int32_t two_det_h = static_cast<int32_t>(2LL * det_h_signed);

        // Lift exact integer adjugate adj_mat = det(A_H) * A_H^{-1} and verify adj_mat * A_H == det(A_H) * I.
        int32_t adj_mat[16][16];
        for (int i = 0; i < h; ++i) {
            for (int j = 0; j < h; ++j) {
                uint32_t val = mod_mul(det_h_mod, inv_h[i][j]);
                adj_mat[i][j] = (val > HALF_PRIME)
                    ? static_cast<int32_t>(static_cast<int64_t>(val) - static_cast<int64_t>(MOD_PRIME))
                    : static_cast<int32_t>(val);
            }
        }
        for (int i = 0; i < h; ++i) {
            for (int j = 0; j < h; ++j) {
                int64_t sum = 0;
                for (uint32_t mm = graph_h.adj[j]; mm; mm &= mm - 1u) {
                    sum += adj_mat[i][std::countr_zero(mm)];
                }
                if (sum != ((i == j) ? det_h_signed : 0)) {
                    internal_error = true;
                    return;
                }
            }
        }

        std::vector<int32_t> q_adj;
        compute_all_quad_forms_int(h, adj_mat, q_adj);

        // Choose between vertex branching (Method 1) and max-popcount branching (Method 2).
        int min_w_global = (total_need > 0) ? ((total_need + target_d - 1) / target_d) : 0;

        int x_zero = -1;
        int best_orb_sz = 1000;
        int best_need_val = -1;
        for (int i = 0; i < h; ++i) {
            if (need_init[i] <= 0 || need_init[i] >= target_d) continue;
            int orb_sz = 1;
            if (!graph_h.aut_gens.empty()) {
                uint32_t orb = (1u << i);
                bool changed = true;
                while (changed) {
                    changed = false;
                    for (const auto& g : graph_h.aut_gens) {
                        for (uint32_t mm = orb; mm; mm &= mm - 1u) {
                            int img = g[std::countr_zero(mm)];
                            if (!((orb >> img) & 1u)) {
                                orb |= (1u << img);
                                changed = true;
                            }
                        }
                    }
                }
                orb_sz = std::popcount(orb);
            }
            if (orb_sz < best_orb_sz || (orb_sz == best_orb_sz && need_init[i] > best_need_val)) {
                best_orb_sz = orb_sz;
                best_need_val = need_init[i];
                x_zero = i;
            }
        }

        const uint32_t total_sub = 1u << h;
        uint64_t cnt_method_one = 0ULL;
        uint64_t cnt_method_two = 0ULL;
        for (uint32_t c = 0; c < total_sub; ++c) {
            if ((c & must_h) != must_h) continue;
            if (x_zero >= 0 && ((c >> x_zero) & 1u)) cnt_method_one++;
            if (std::popcount(c) >= min_w_global) cnt_method_two++;
        }

        uint64_t aut_full = graph_h.aut_size;
        uint64_t stab_sz = (x_zero >= 0) ? (aut_full / static_cast<uint64_t>(best_orb_sz)) : 1ULL;
        bool use_max_pop = (x_zero < 0) || (cnt_method_two * stab_sz < cnt_method_one * aut_full);

        std::vector<std::array<int, 22>> sym_gens;
        if (graph_h.aut_size > 1ULL) {
            if (use_max_pop) {
                sym_gens = graph_h.aut_gens;
            } else {
                CanonResult stab = canonicalize(h, graph_h.adj.data(), x_zero);
                sym_gens = std::move(stab.gens);
            }
        }

        std::vector<uint8_t> alive(total_sub, 0);
        std::vector<uint32_t> branch_order;
        int rem_branch = 0;
        if (use_max_pop) {
            std::vector<uint32_t> buckets[16];
            for (uint32_t c = 0; c < total_sub; ++c) {
                if ((c & must_h) == must_h) {
                    alive[c] = 1;
                    int wc = std::popcount(c);
                    if (wc >= min_w_global) buckets[wc].push_back(c);
                }
            }
            branch_order.reserve(static_cast<size_t>(cnt_method_two));
            for (int wc = h; wc >= min_w_global; --wc) {
                branch_order.insert(branch_order.end(), buckets[wc].begin(), buckets[wc].end());
            }
        } else {
            branch_order.reserve(static_cast<size_t>(cnt_method_one));
            for (uint32_t c = 0; c < total_sub; ++c) {
                if ((c & must_h) == must_h) {
                    alive[c] = 1;
                    if ((c >> x_zero) & 1u) {
                        branch_order.push_back(c);
                        rem_branch++;
                    }
                }
            }
        }

        std::vector<uint8_t> visited(total_sub, 0);
        std::vector<uint32_t> orbit_buf;
        orbit_buf.reserve(256);

        const int r_child = target_d - 1;
        const int min_deg_child = target_d - (r_child - 1);
        const uint32_t v_bit = 1u << h;
        const uint32_t w_bit = 1u << (h + 1);
        const uint32_t n_hi = total_sub >> 6;

        auto apply_perm = [&](const std::array<int, 22>& g, uint32_t mask) -> uint32_t {
            uint32_t out = 0u;
            for (uint32_t mm = mask; mm; mm &= mm - 1u) {
                out |= (1u << g[std::countr_zero(mm)]);
            }
            return out;
        };

        for (uint32_t c_rep : branch_order) {
            if (timed_out || (stop_on_first && verified_solutions > 0ULL)) return;
            if (!alive[c_rep] || visited[c_rep]) continue;
            if (!use_max_pop && rem_branch < need_init[x_zero]) break;

            // Collect orbit of c_rep under sym_gens.
            orbit_buf.clear();
            orbit_buf.push_back(c_rep);
            visited[c_rep] = 1;
            if (!sym_gens.empty()) {
                for (size_t qi = 0; qi < orbit_buf.size(); ++qi) {
                    uint32_t cur = orbit_buf[qi];
                    for (const auto& g : sym_gens) {
                        uint32_t nxt = apply_perm(g, cur);
                        if (!visited[nxt] && alive[nxt]) {
                            visited[nxt] = 1;
                            orbit_buf.push_back(nxt);
                        }
                    }
                }
            }

            // Try c_rep as the first neighbor w of v (vertex index h + 1).
            bool feasible = true;
            std::array<int, 22> need_next{};
            uint32_t must_next = 0u;
            int rem_total_need = 0;
            for (int i = 0; i < h; ++i) {
                int ni = need_init[i] - static_cast<int>((c_rep >> i) & 1u);
                need_next[i] = ni;
                if (ni > r_child) {
                    feasible = false;
                    break;
                }
                if (ni == r_child) must_next |= (1u << i);
                if (ni > 0) rem_total_need += ni;
            }
            const int w_rep = std::popcount(c_rep);
            const int need_w = target_d - (w_rep + 1);
            if (need_w > r_child) feasible = false;
            if (use_max_pop && rem_total_need > r_child * w_rep) feasible = false;
            need_next[h] = 0;
            need_next[h + 1] = need_w;
            const bool must_eps_one = (need_w == r_child);

            if (feasible) {
                int32_t two_u_adj[16];
                for (int i = 0; i < h; ++i) {
                    int32_t acc = 0;
                    for (uint32_t mm = c_rep; mm; mm &= mm - 1u) {
                        acc += adj_mat[i][std::countr_zero(mm)];
                    }
                    two_u_adj[i] = 2 * acc;
                }

                int32_t tb_a[64], tb_b[64], tb_c[16];
                tb_a[0] = tb_b[0] = tb_c[0] = 0;
                for (int bit = 0; bit < 6; ++bit) {
                    int32_t val = (bit < h) ? two_u_adj[bit] : 0;
                    int half = 1 << bit;
                    for (int s = 0; s < half; ++s) tb_a[s | half] = tb_a[s] + val;
                }
                for (int bit = 0; bit < 6; ++bit) {
                    int32_t val = (6 + bit < h) ? two_u_adj[6 + bit] : 0;
                    int half = 1 << bit;
                    for (int s = 0; s < half; ++s) tb_b[s | half] = tb_b[s] + val;
                }
                for (int bit = 0; bit < 4; ++bit) {
                    int32_t val = (12 + bit < h) ? two_u_adj[12 + bit] : 0;
                    int half = 1 << bit;
                    for (int s = 0; s < half; ++s) tb_c[s | half] = tb_c[s] + val;
                }

                const int32_t q_rep_adj = q_adj[c_rep];
                const int32_t min_delta = must_eps_one ? two_det_h : 0;
                const uint32_t hi_must = must_next >> 6;

                auto& next_cands = pool[1];
                next_cands.clear();
                int next_groups = 0;
                int child_gcnt[22] = {};

                for (uint32_t hi = 0; hi < n_hi; ++hi) {
                    if ((hi & hi_must) != hi_must) continue;
                    const uint32_t base = hi << 6;
                    const int32_t hi_val = tb_b[hi & 63u] + tb_c[hi >> 6] - q_rep_adj;
                    const int32_t* q_ptr = q_adj.data() + base;
                    const uint8_t* al_ptr = alive.data() + base;

                    for (uint32_t lo = 0; lo < 64u; ++lo) {
                        int32_t delta = hi_val + tb_a[lo] - q_ptr[lo];
                        if (delta <= min_delta || !al_ptr[lo]) continue;

                        uint32_t c_other = base | lo;
                        if (c_other == c_rep || (c_other & must_next) != must_next) continue;
                        int pc = std::popcount(c_other);
                        if (pc + 2 < min_deg_child) continue;

                        uint32_t added_union = 0u;
                        if (!must_eps_one && pc + 1 >= min_deg_child) {
                            uint32_t dsig_zero = static_cast<uint32_t>(
                                MOD_PRIME - static_cast<uint64_t>(delta));
                            uint32_t bm = c_other | v_bit;
                            next_cands.push_back({bm, c_other, dsig_zero});
                            added_union |= bm;
                        }
                        if (delta > two_det_h) {
                            int32_t delta_one = delta - two_det_h;
                            uint32_t dsig_one = static_cast<uint32_t>(
                                MOD_PRIME - static_cast<uint64_t>(delta_one));
                            uint32_t bm_one = c_other | v_bit | w_bit;
                            next_cands.push_back({bm_one, c_other, dsig_one});
                            added_union |= bm_one;
                        }
                        if (added_union != 0u) {
                            next_groups++;
                            for (uint32_t mm = added_union; mm; mm &= mm - 1u) {
                                child_gcnt[std::countr_zero(mm)]++;
                            }
                        }
                    }
                }

                bool child_ok = (next_groups >= r_child);
                if (child_ok) {
                    for (int i = 0; i <= h + 1; ++i) {
                        if (i != h && need_next[i] > 0 && child_gcnt[i] < need_next[i]) {
                            child_ok = false;
                            break;
                        }
                    }
                }

                if (child_ok) {
                    uint32_t inv_next[22][22];
                    for (int i = 0; i < h; ++i) {
                        for (int j = 0; j < h; ++j) inv_next[i][j] = inv_h[i][j];
                        uint32_t u_mod = mod_mul(inv_det_h_mod, signed_to_mod(two_u_adj[i] / 2));
                        uint32_t neg_ui = mod_neg(u_mod);
                        inv_next[i][h] = neg_ui;
                        inv_next[h][i] = neg_ui;
                        inv_next[i][h + 1] = 0u;
                        inv_next[h + 1][i] = 0u;
                    }
                    inv_next[h][h] = mod_mul(inv_det_h_mod, signed_to_mod(q_rep_adj));
                    inv_next[h][h + 1] = 1u;
                    inv_next[h + 1][h] = 1u;
                    inv_next[h + 1][h + 1] = 0u;

                    std::array<uint32_t, 22> adj_next = graph_h.adj;
                    adj_next[h] = w_bit;
                    adj_next[h + 1] = c_rep | v_bit;
                    for (uint32_t mm = c_rep; mm; mm &= mm - 1u) {
                        adj_next[std::countr_zero(mm)] |= w_bit;
                    }

                    dfs_nonsing(1, h + 2, r_child, inv_next, det_next, need_next, adj_next);
                }
            }

            // Drop the entire orbit of c_rep after trying its representative.
            for (uint32_t oc : orbit_buf) {
                alive[oc] = 0;
            }
            if (!use_max_pop) {
                rem_branch -= static_cast<int>(orbit_buf.size());
            }
        }
    }
};

std::string json_escape(const std::string& raw) {
    std::string out;
    out.reserve(raw.size() + 8);
    for (char ch : raw) {
        if (ch == '"' || ch == '\\') out.push_back('\\');
        if (ch == '\n') out += "\\n";
        else out.push_back(ch);
    }
    return out;
}

} // namespace

int main() {
    auto wall_start = std::chrono::steady_clock::now();

    // -------------------------------------------------------------------------
    // Phase 1: Build all graphs with k(H) <= 4 up to 16 vertices (Table 1)
    //          and check the Section 4.1 double-counting completeness identity.
    // -------------------------------------------------------------------------
    std::vector<std::vector<SmallGraph>> lists(17);
    {
        SmallGraph k_one;
        k_one.n = 1;
        k_one.adj.fill(0u);
        k_one.n_neg = 0;
        k_one.n_zero = 1;
        k_one.det_basis = 1;
        k_one.aut_size = 1ULL;
        lists[1].push_back(std::move(k_one));
    }

    std::array<uint64_t, 17> fact{};
    fact[0] = 1ULL;
    for (int i = 1; i <= 16; ++i) fact[i] = fact[i - 1] * static_cast<uint64_t>(i);

    bool table_counts_match = true;
    bool double_count_ok = true;
    bool inertia_exact_ok = true;

    std::array<int, 17> expected_total = {
        0, 1, 2, 4, 11, 33, 132, 659, 3845, 10429, 14429, 10810, 4473, 993, 110, 2, 0
    };
    std::array<int, 17> expected_nonsing_four = {
        0, 0, 0, 0, 0, 1, 17, 295, 3648, 10384, 14422, 10810, 4473, 993, 110, 2, 0
    };

    for (int m = 1; m <= 15; ++m) {
        std::unordered_set<CanonCode, CanonHash> seen_next;
        seen_next.reserve(lists[m].size() * 4 + 64);

        __int128 lhs_labeled = 0;

        for (const auto& graph_h : lists[m]) {
            int k_h = graph_h.n_neg + graph_h.n_zero;
            int min_deg_h = 100;
            int deg_h[22];
            for (int i = 0; i < m; ++i) {
                deg_h[i] = std::popcount(graph_h.adj[i]);
                if (deg_h[i] < min_deg_h) min_deg_h = deg_h[i];
            }
            uint32_t min_deg_mask = 0u;
            for (int i = 0; i < m; ++i) {
                if (deg_h[i] == min_deg_h) min_deg_mask |= (1u << i);
            }

            uint64_t ext_count = 0ULL;
            uint32_t total_sub = 1u << m;

            auto consider_subset = [&](uint32_t c) {
                ext_count++;
                int dc = std::popcount(c);
                if (dc > min_deg_h + 1) return;
                if (dc == min_deg_h + 1 && (c & min_deg_mask) != min_deg_mask) return;

                std::array<uint32_t, 22> adj_new = graph_h.adj;
                adj_new[m] = c;
                for (uint32_t mm = c; mm; mm &= mm - 1u) {
                    adj_new[std::countr_zero(mm)] |= (1u << m);
                }
                CanonResult cr = canonicalize(m + 1, adj_new.data());
                if (seen_next.insert(cr.code).second) {
                    InertiaResult in = exact_inertia(m + 1, adj_new.data());
                    if (!in.exact_div_ok || in.n_neg + in.n_zero > 4) {
                        inertia_exact_ok = false;
                        return;
                    }
                    SmallGraph sg;
                    sg.n = m + 1;
                    sg.adj = adj_new;
                    sg.n_neg = in.n_neg;
                    sg.n_zero = in.n_zero;
                    sg.det_basis = in.det_basis;
                    sg.aut_size = cr.aut_size;
                    sg.aut_gens = std::move(cr.gens);
                    lists[m + 1].push_back(std::move(sg));
                }
            };

            if (k_h <= 3) {
                for (uint32_t c = 0; c < total_sub; ++c) {
                    consider_subset(c);
                }
            } else if (graph_h.n_zero == 0) {
                uint32_t mat_h[22][22];
                uint32_t inv_h[22][22];
                for (int i = 0; i < m; ++i) {
                    for (int j = 0; j < m; ++j) {
                        mat_h[i][j] = ((graph_h.adj[i] >> j) & 1u) ? 1u : 0u;
                    }
                }
                if (!invert_mod_prime(m, mat_h, inv_h)) inertia_exact_ok = false;
                uint32_t det_h = signed_to_mod(graph_h.det_basis);
                std::vector<uint32_t> q_val;
                compute_all_quad_forms_mod(m, inv_h, q_val);
                for (uint32_t c = 0; c < total_sub; ++c) {
                    uint32_t sig = mod_neg(q_val[c]);
                    uint32_t det_new = mod_mul(det_h, sig);
                    if (det_new > 0u && det_new <= HALF_PRIME) {
                        consider_subset(c);
                    }
                }
            } else {
                InertiaResult in_h = exact_inertia(m, graph_h.adj.data());
                if (!in_h.exact_div_ok) inertia_exact_ok = false;
                int rb = in_h.basis_size;
                int nz = in_h.n_zero;
                uint32_t mat_b[22][22];
                uint32_t inv_b[22][22];
                for (int i = 0; i < rb; ++i) {
                    int ri = in_h.basis_idx[i];
                    for (int j = 0; j < rb; ++j) {
                        mat_b[i][j] = ((graph_h.adj[ri] >> in_h.basis_idx[j]) & 1u) ? 1u : 0u;
                    }
                }
                if (rb > 0 && !invert_mod_prime(rb, mat_b, inv_b)) inertia_exact_ok = false;
                uint32_t mat_cb[22][22];
                for (int t = 0; t < nz; ++t) {
                    int nt = in_h.null_idx[t];
                    for (int j = 0; j < rb; ++j) {
                        uint64_t acc = 0ULL;
                        for (int l = 0; l < rb; ++l) {
                            if ((graph_h.adj[nt] >> in_h.basis_idx[l]) & 1u) acc += inv_b[l][j];
                        }
                        mat_cb[t][j] = mod_reduce(acc);
                    }
                }
                uint32_t det_b = signed_to_mod(in_h.det_basis);
                bool det_b_pos = ((in_h.n_neg & 1) == 0);

                for (uint32_t c = 0; c < total_sub; ++c) {
                    bool w_nz = false;
                    for (int t = 0; t < nz; ++t) {
                        uint64_t acc = 0ULL;
                        for (int j = 0; j < rb; ++j) {
                            if ((c >> in_h.basis_idx[j]) & 1u) acc += mat_cb[t][j];
                        }
                        uint32_t proj = mod_reduce(acc);
                        if (((c >> in_h.null_idx[t]) & 1u) != proj) {
                            w_nz = true;
                            break;
                        }
                    }
                    bool keep = w_nz;
                    if (!keep) {
                        uint64_t quad = 0ULL;
                        for (int a = 0; a < rb; ++a) {
                            if (!((c >> in_h.basis_idx[a]) & 1u)) continue;
                            quad += inv_b[a][a];
                            for (int b = a + 1; b < rb; ++b) {
                                if ((c >> in_h.basis_idx[b]) & 1u) quad += 2ULL * inv_b[a][b];
                            }
                        }
                        uint32_t sig = mod_neg(mod_reduce(quad));
                        uint32_t prod = mod_mul(det_b, sig);
                        if (det_b_pos) keep = (prod > 0u && prod <= HALF_PRIME);
                        else keep = (prod > HALF_PRIME);
                    }
                    if (keep) consider_subset(c);
                }
            }

            if (fact[m] % graph_h.aut_size != 0ULL) double_count_ok = false;
            lhs_labeled += static_cast<__int128>(ext_count) * static_cast<__int128>(fact[m] / graph_h.aut_size);
        }

        __int128 rhs_labeled = 0;
        int nonsing_four = 0;
        for (const auto& graph_next : lists[m + 1]) {
            if (fact[m + 1] % graph_next.aut_size != 0ULL) double_count_ok = false;
            rhs_labeled += static_cast<__int128>(fact[m + 1] / graph_next.aut_size);
            if (graph_next.n_zero == 0 && graph_next.n_neg == 4) nonsing_four++;
        }
        if (lhs_labeled != rhs_labeled) double_count_ok = false;
        if (static_cast<int>(lists[m + 1].size()) != expected_total[m + 1]) table_counts_match = false;
        if (nonsing_four != expected_nonsing_four[m + 1]) table_counts_match = false;
    }

    int total_h_range = 0;
    for (int h = 7; h <= 15; ++h) total_h_range += static_cast<int>(lists[h].size());

    double sec_lists = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - wall_start).count();
    std::cout << "[Phase 1] Table 1 built in " << sec_lists << "s: total(7..15)="
              << total_h_range << ", count(16)=" << lists[16].size()
              << ", counts_match=" << table_counts_match
              << ", double_count_ok=" << double_count_ok
              << ", inertia_exact_ok=" << inertia_exact_ok << "\n" << std::flush;

    // -------------------------------------------------------------------------
    // Phase 2: Degree-bound inequalities (Prop. 3.1), W(6) lower bound,
    //          and NEGATIVE CONTROLS (corrupted W(6) + shifted n = 21 search).
    // -------------------------------------------------------------------------
    bool degree_bounds_ok = verify_degree_bounds();

    std::array<uint32_t, 22> adj_w_six = build_graph_w_six();
    InertiaResult in_w_six = exact_inertia(21, adj_w_six.data());
    CanonResult cr_w_six = canonicalize(21, adj_w_six.data());
    int edges_w_six = 0;
    for (int i = 0; i < 21; ++i) edges_w_six += std::popcount(adj_w_six[i]);
    edges_w_six /= 2;
    bool lower_bound_ok = in_w_six.exact_div_ok
                       && in_w_six.n_neg == 5 && in_w_six.n_zero == 0 && in_w_six.n_pos == 16
                       && in_w_six.det_basis == -20
                       && edges_w_six == 90 && cr_w_six.aut_size == 720ULL;

    // Negative control A: Corrupted W(6) extended to 22 vertices (vertex 21 adjacent to the 6 points).
    std::array<uint32_t, 22> adj_corrupt = adj_w_six;
    uint32_t six_points_mask = (1u << 6) - 1u;
    adj_corrupt[21] = six_points_mask;
    for (int i = 0; i < 6; ++i) adj_corrupt[i] |= (1u << 21);
    InertiaResult in_corrupt = exact_inertia(22, adj_corrupt.data());
    bool corrupt_rejected = in_corrupt.exact_div_ok && (in_corrupt.n_neg + in_corrupt.n_zero >= 6);

    // Negative control B: Shifted claim "NPO(6) <= 21" tested on lists[15] (h=15) in the same engine.
    SearchEngine ctrl_engine;
    ctrl_engine.target_n = 21;
    ctrl_engine.collect_classes = true;
    ctrl_engine.stop_on_first = false;
    ctrl_engine.start_time = wall_start;
    ctrl_engine.time_limit_sec = 470.0;
    for (const auto& graph_h : lists[15]) {
        ctrl_engine.search_one_graph(graph_h);
    }
    bool shifted_rejected = (!ctrl_engine.internal_error && !ctrl_engine.timed_out
                             && ctrl_engine.verified_solutions > 0ULL
                             && ctrl_engine.found_classes.size() == 8);
    bool control_rejected = corrupt_rejected && shifted_rejected;

    std::cout << "[Phase 2] degree_bounds_ok=" << degree_bounds_ok
              << ", W(6)_ok=" << lower_bound_ok
              << " (k=" << (in_w_six.n_neg + in_w_six.n_zero) << ", det=" << in_w_six.det_basis
              << ", |Aut|=" << cr_w_six.aut_size << ")"
              << ", ctrl_corrupt_k=" << (in_corrupt.n_neg + in_corrupt.n_zero)
              << ", ctrl_n21_h15_classes=" << ctrl_engine.found_classes.size()
              << ", control_rejected=" << control_rejected << "\n" << std::flush;

    // -------------------------------------------------------------------------
    // Phase 3: Full exact exhaustive search for n = 22 across all 45,750 graphs H.
    // -------------------------------------------------------------------------
    SearchEngine engine_twentytwo;
    engine_twentytwo.target_n = 22;
    engine_twentytwo.collect_classes = false;
    engine_twentytwo.stop_on_first = true;
    engine_twentytwo.start_time = wall_start;
    engine_twentytwo.time_limit_sec = 470.0;

    int done_h_graphs = 0;
    for (int h = 15; h >= 7; --h) {
        uint64_t nodes_before = engine_twentytwo.nodes_visited;
        bool h_done = true;
        for (const auto& graph_h : lists[h]) {
            engine_twentytwo.search_one_graph(graph_h);
            if (engine_twentytwo.timed_out || engine_twentytwo.verified_solutions > 0ULL
                || engine_twentytwo.internal_error) {
                h_done = false;
                break;
            }
            done_h_graphs++;
        }
        double elapsed = std::chrono::duration<double>(
            std::chrono::steady_clock::now() - wall_start).count();
        std::cout << "[Phase 3 n=22] h=" << h << " (" << lists[h].size() << " graphs): "
                  << (h_done ? "done" : "stopped")
                  << ", nodes=" << (engine_twentytwo.nodes_visited - nodes_before)
                  << ", found=" << engine_twentytwo.verified_solutions
                  << ", elapsed=" << elapsed << "s\n" << std::flush;
        if (engine_twentytwo.timed_out || engine_twentytwo.verified_solutions > 0ULL
            || engine_twentytwo.internal_error) {
            break;
        }
    }

    bool search_twentytwo_complete = (!engine_twentytwo.timed_out
                                      && done_h_graphs == total_h_range
                                      && engine_twentytwo.verified_solutions == 0ULL
                                      && !engine_twentytwo.internal_error);

    // -------------------------------------------------------------------------
    // Phase 4 (bonus if time permits): Enumerate n = 21 classes for h = 14..7.
    // -------------------------------------------------------------------------
    bool search_twentyone_complete = false;
    int done_twentyone_graphs = static_cast<int>(lists[15].size());
    std::set<CanonCode> classes_twentyone = ctrl_engine.found_classes;

    double elapsed_after_twentytwo = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - wall_start).count();
    if (search_twentytwo_complete && elapsed_after_twentytwo < 440.0) {
        SearchEngine engine_twentyone;
        engine_twentyone.target_n = 21;
        engine_twentyone.collect_classes = true;
        engine_twentyone.stop_on_first = false;
        engine_twentyone.start_time = wall_start;
        engine_twentyone.time_limit_sec = 500.0;
        engine_twentyone.found_classes = classes_twentyone;

        for (int h = 14; h >= 7; --h) {
            bool h_done = true;
            for (const auto& graph_h : lists[h]) {
                engine_twentyone.search_one_graph(graph_h);
                if (engine_twentyone.timed_out || engine_twentyone.internal_error) {
                    h_done = false;
                    break;
                }
                done_twentyone_graphs++;
            }
            double elapsed = std::chrono::duration<double>(
                std::chrono::steady_clock::now() - wall_start).count();
            std::cout << "[Phase 4 n=21] h=" << h << ": " << (h_done ? "done" : "stopped")
                      << ", classes_so_far=" << engine_twentyone.found_classes.size()
                      << ", elapsed=" << elapsed << "s\n" << std::flush;
            if (engine_twentyone.timed_out || engine_twentyone.internal_error) break;
        }
        classes_twentyone = engine_twentyone.found_classes;
        search_twentyone_complete = (!engine_twentyone.timed_out
                                     && !engine_twentyone.internal_error
                                     && done_twentyone_graphs == total_h_range);
    }

    double total_sec = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - wall_start).count();

    std::string result_str;
    if (!inertia_exact_ok || !table_counts_match || !double_count_ok || !degree_bounds_ok
        || !lower_bound_ok || engine_twentytwo.internal_error
        || engine_twentytwo.verified_solutions > 0ULL) {
        result_str = "FAILS";
    } else if (!search_twentytwo_complete) {
        result_str = "PART";
    } else {
        result_str = "HOLDS";
    }

    std::ostringstream checked_ss;
    checked_ss << "Generated all graphs with k<=4 up to order 16 (Table 1 counts and Section 4.1 double-counting completeness check), "
               << "verified Proposition 3.1 degree-bound inequalities, built W(6) (21 vertices, k=5, det=-20, |Aut|=720), "
               << "and ran exact exhaustive search for n=22 over " << done_h_graphs << "/" << total_h_range << " graphs H";
    if (search_twentyone_complete) {
        checked_ss << " plus full n=21 enumeration over all " << total_h_range << " graphs H";
    } else if (done_twentyone_graphs > 0) {
        checked_ss << " plus partial n=21 search over " << done_twentyone_graphs << "/" << total_h_range << " graphs H";
    }

    std::ostringstream not_checked_ss;
    if (search_twentytwo_complete && search_twentyone_complete) {
        not_checked_ss << "Consequences deduced by hand (Theorem 1.3 NPO(7)<=63 / Elphick-Wocjan and Theorem 1.4 Laplacian bound) not separately searched";
    } else if (search_twentytwo_complete) {
        not_checked_ss << "Remaining " << (total_h_range - done_twentyone_graphs) << " graphs H for the secondary n=21 enumeration (time guard)";
    } else {
        not_checked_ss << "Remaining " << (total_h_range - done_h_graphs) << " graphs H for n=22 (time guard reached at 470s)";
    }

    std::ostringstream numbers_ss;
    numbers_ss << "graphs_H_7_to_15=" << total_h_range
               << ", count_order16_k4=" << lists[16].size()
               << ", W6_k=" << (in_w_six.n_neg + in_w_six.n_zero)
               << ", W6_det=" << in_w_six.det_basis
               << ", n22_graphs_done=" << done_h_graphs
               << ", n22_nodes=" << engine_twentytwo.nodes_visited
               << ", n22_found=" << engine_twentytwo.verified_solutions
               << ", ctrl_n21_h15_classes=" << ctrl_engine.found_classes.size()
               << ", ctrl_corrupt_W6_k=" << (in_corrupt.n_neg + in_corrupt.n_zero)
               << ", n21_classes_found=" << classes_twentyone.size()
               << ", n21_complete=" << (search_twentyone_complete ? "true" : "false")
               << ", wall_sec=" << total_sec;

    std::cout << "{\"result\": \"" << result_str
              << "\", \"checked\": \"" << json_escape(checked_ss.str())
              << "\", \"not_checked\": \"" << json_escape(not_checked_ss.str())
              << "\", \"control\": \"" << (control_rejected ? "REJECTED" : "ACCEPTED")
              << "\", \"numbers\": \"" << json_escape(numbers_ss.str())
              << "\"}\n";
    return 0;
}
