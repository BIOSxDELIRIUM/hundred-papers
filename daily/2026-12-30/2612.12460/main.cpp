// Independent replication of the main finite claim of
// "A counterexample to the Fomin--Kirillov nonnegativity conjecture" (n = 8, w = 16723458).
// Compile with: g++ -O2 -std=c++20 verify_fk.cpp -o verify_fk

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

constexpr int NUM_N = 8;
constexpr int NUM_PERMS = 40320;
constexpr int NUM_GENS = 28; // C(8, 2)

using Perm = std::array<uint8_t, NUM_N>;
using ExpVec = std::array<int, NUM_N>;
using Poly = std::map<ExpVec, int64_t>;

static const int FACT_TABLE[NUM_N + 1] = {1, 1, 2, 6, 24, 120, 720, 5040, 40320};

static std::array<int, NUM_GENS> gen_lo{};
static std::array<int, NUM_GENS> gen_hi{};
static int gen_id_mat[NUM_N][NUM_N];
static std::vector<Perm> id_to_perm(NUM_PERMS);
static std::vector<std::array<int32_t, NUM_GENS>> act_table(NUM_PERMS);

int perm_to_id(const Perm& perm) {
    int id = 0;
    for (int pos = 0; pos < NUM_N; ++pos) {
        int smaller = 0;
        for (int q = pos + 1; q < NUM_N; ++q) {
            if (perm[q] < perm[pos]) ++smaller;
        }
        id += smaller * FACT_TABLE[NUM_N - 1 - pos];
    }
    return id;
}

Perm compose_perm(const Perm& lhs, const Perm& rhs) {
    Perm res{};
    for (int i = 0; i < NUM_N; ++i) {
        res[i] = lhs[rhs[i]];
    }
    return res;
}

Perm invert_perm(const Perm& perm) {
    Perm inv{};
    for (int i = 0; i < NUM_N; ++i) {
        inv[perm[i]] = static_cast<uint8_t>(i);
    }
    return inv;
}

Perm parse_perm(const std::string& text) {
    if (text.size() != NUM_N) {
        std::cerr << "Invalid permutation string: " << text << "\n";
        std::exit(1);
    }
    Perm perm{};
    for (int i = 0; i < NUM_N; ++i) {
        perm[i] = static_cast<uint8_t>(text[i] - '1');
    }
    return perm;
}

std::string format_word(const std::vector<int>& word) {
    std::ostringstream oss;
    for (int e : word) {
        oss << "[" << (gen_lo[e] + 1) << (gen_hi[e] + 1) << "]";
    }
    return oss.str();
}

void init_tables() {
    for (int i = 0; i < NUM_N; ++i) {
        for (int j = 0; j < NUM_N; ++j) {
            gen_id_mat[i][j] = -1;
        }
    }
    int gidx = 0;
    for (int i = 0; i < NUM_N; ++i) {
        for (int j = i + 1; j < NUM_N; ++j) {
            gen_lo[gidx] = i;
            gen_hi[gidx] = j;
            gen_id_mat[i][j] = gidx;
            ++gidx;
        }
    }

    Perm cur = {0, 1, 2, 3, 4, 5, 6, 7};
    int idx = 0;
    do {
        if (perm_to_id(cur) != idx) {
            std::cerr << "Lehmer indexing mismatch\n";
            std::exit(1);
        }
        id_to_perm[idx] = cur;
        ++idx;
    } while (std::next_permutation(cur.begin(), cur.end()));

    if (idx != NUM_PERMS) {
        std::cerr << "Unexpected permutation count\n";
        std::exit(1);
    }

    // Build right action table directly from eq. (2.3):
    // u . [ij] = u * t_{ij} if u(i) < u(j), else 0 (encoded as -1).
    for (int uid = 0; uid < NUM_PERMS; ++uid) {
        const Perm& base = id_to_perm[uid];
        for (int e = 0; e < NUM_GENS; ++e) {
            int i = gen_lo[e];
            int j = gen_hi[e];
            if (base[i] < base[j]) {
                Perm nxt = base;
                std::swap(nxt[i], nxt[j]);
                act_table[uid][e] = perm_to_id(nxt);
            } else {
                act_table[uid][e] = -1;
            }
        }
    }
}

// Verify Lemma 2.3: all defining relations of E_8 hold on every basis vector of Q[S_8].
bool verify_fk_relations_on_s8(int64_t& relations_checked) {
    relations_checked = 0;

    // 1. Squares: [ij]^2 = 0
    for (int e = 0; e < NUM_GENS; ++e) {
        ++relations_checked;
        for (int uid = 0; uid < NUM_PERMS; ++uid) {
            int mid = act_table[uid][e];
            if (mid != -1 && act_table[mid][e] != -1) return false;
        }
    }

    // 2. Disjoint commutativity: [ij][kl] = [kl][ij]
    for (int ea = 0; ea < NUM_GENS; ++ea) {
        for (int eb = ea + 1; eb < NUM_GENS; ++eb) {
            if (gen_lo[ea] == gen_lo[eb] || gen_lo[ea] == gen_hi[eb] ||
                gen_hi[ea] == gen_lo[eb] || gen_hi[ea] == gen_hi[eb]) {
                continue;
            }
            ++relations_checked;
            for (int uid = 0; uid < NUM_PERMS; ++uid) {
                int ma = act_table[uid][ea];
                int lhs = (ma == -1) ? -1 : act_table[ma][eb];
                int mb = act_table[uid][eb];
                int rhs = (mb == -1) ? -1 : act_table[mb][ea];
                if (lhs != rhs) return false;
            }
        }
    }

    // 3. Triangle relations (2.1) for i < j < k:
    //    [ij][jk] = [jk][ik] + [ik][ij]
    //    [jk][ij] = [ik][jk] + [ij][ik]
    auto check_three_term = [](int lhs, int ra, int rb) -> bool {
        std::array<std::pair<int, int>, 3> terms = {{{lhs, 1}, {ra, -1}, {rb, -1}}};
        for (int a = 0; a < 3; ++a) {
            if (terms[a].first == -1) continue;
            int coeff_sum = 0;
            for (int b = 0; b < 3; ++b) {
                if (terms[b].first == terms[a].first) coeff_sum += terms[b].second;
            }
            if (coeff_sum != 0) return false;
        }
        return true;
    };

    for (int i = 0; i < NUM_N; ++i) {
        for (int j = i + 1; j < NUM_N; ++j) {
            for (int k = j + 1; k < NUM_N; ++k) {
                int e_ij = gen_id_mat[i][j];
                int e_jk = gen_id_mat[j][k];
                int e_ik = gen_id_mat[i][k];

                ++relations_checked;
                for (int uid = 0; uid < NUM_PERMS; ++uid) {
                    int m_lhs = act_table[uid][e_ij];
                    int t_lhs = (m_lhs == -1) ? -1 : act_table[m_lhs][e_jk];
                    int m_ra = act_table[uid][e_jk];
                    int t_ra = (m_ra == -1) ? -1 : act_table[m_ra][e_ik];
                    int m_rb = act_table[uid][e_ik];
                    int t_rb = (m_rb == -1) ? -1 : act_table[m_rb][e_ij];
                    if (!check_three_term(t_lhs, t_ra, t_rb)) return false;
                }

                ++relations_checked;
                for (int uid = 0; uid < NUM_PERMS; ++uid) {
                    int m_lhs = act_table[uid][e_jk];
                    int t_lhs = (m_lhs == -1) ? -1 : act_table[m_lhs][e_ij];
                    int m_ra = act_table[uid][e_ik];
                    int t_ra = (m_ra == -1) ? -1 : act_table[m_ra][e_jk];
                    int m_rb = act_table[uid][e_ij];
                    int t_rb = (m_rb == -1) ? -1 : act_table[m_rb][e_ik];
                    if (!check_three_term(t_lhs, t_ra, t_rb)) return false;
                }
            }
        }
    }
    return true;
}

// Verify all 28 pairs of Dunkl elements commute on all 40,320 basis elements of Q[S_8].
bool verify_dunkl_commute_on_s8() {
    std::vector<int> scratch(NUM_PERMS, 0);
    std::vector<int> touched;
    touched.reserve(128);

    auto apply_pair = [&](int uid, int first_var, int second_var, int sign_mult) {
        for (int j = 0; j < NUM_N; ++j) {
            if (j == first_var) continue;
            int s_first = (first_var < j) ? 1 : -1;
            int e_first = (first_var < j) ? gen_id_mat[first_var][j] : gen_id_mat[j][first_var];
            int mid = act_table[uid][e_first];
            if (mid == -1) continue;
            for (int k = 0; k < NUM_N; ++k) {
                if (k == second_var) continue;
                int s_second = (second_var < k) ? 1 : -1;
                int e_second = (second_var < k) ? gen_id_mat[second_var][k] : gen_id_mat[k][second_var];
                int dst = act_table[mid][e_second];
                if (dst == -1) continue;
                if (scratch[dst] == 0) touched.push_back(dst);
                scratch[dst] += sign_mult * s_first * s_second;
            }
        }
    };

    for (int a = 0; a < NUM_N; ++a) {
        for (int b = a + 1; b < NUM_N; ++b) {
            for (int uid = 0; uid < NUM_PERMS; ++uid) {
                touched.clear();
                apply_pair(uid, a, b, 1);
                apply_pair(uid, b, a, -1);
                bool ok = true;
                for (int dst : touched) {
                    if (scratch[dst] != 0) ok = false;
                    scratch[dst] = 0;
                }
                if (!ok) return false;
            }
        }
    }
    return true;
}

// Verify degree-1 base identity of Lemma 5.2 (used in Proposition 5.3 for B_8):
// (s_r u) . [ij] = s_r(u . [ij]) - eps_{ab}([ij]) u, where a = u^{-1}(r), b = u^{-1}(r+1).
bool verify_lemma_commute_base_on_s8() {
    for (int uid = 0; uid < NUM_PERMS; ++uid) {
        const Perm& cur_u = id_to_perm[uid];
        Perm inv_u = invert_perm(cur_u);
        for (int r = 0; r < NUM_N - 1; ++r) {
            int pos_a = inv_u[r];
            int pos_b = inv_u[r + 1];
            Perm sru = cur_u;
            std::swap(sru[pos_a], sru[pos_b]);
            int sru_id = perm_to_id(sru);

            for (int e = 0; e < NUM_GENS; ++e) {
                int i = gen_lo[e];
                int j = gen_hi[e];
                int lhs = act_table[sru_id][e];
                int u_act = act_table[uid][e];
                int rhs_first = -1;
                if (u_act != -1) {
                    Perm v = id_to_perm[u_act];
                    for (int q = 0; q < NUM_N; ++q) {
                        if (v[q] == r) v[q] = static_cast<uint8_t>(r + 1);
                        else if (v[q] == r + 1) v[q] = static_cast<uint8_t>(r);
                    }
                    rhs_first = perm_to_id(v);
                }
                int eps = 0;
                if (i == pos_a && j == pos_b) eps = 1;
                else if (i == pos_b && j == pos_a) eps = -1;

                // Check lhs == rhs_first - eps * uid in Q[S_8]
                std::array<std::pair<int, int>, 3> terms = {{{lhs, 1}, {rhs_first, -1}, {uid, eps}}};
                for (int ta = 0; ta < 3; ++ta) {
                    if (terms[ta].first == -1 || terms[ta].second == 0) continue;
                    int sum_c = 0;
                    for (int tb = 0; tb < 3; ++tb) {
                        if (terms[tb].first == terms[ta].first) sum_c += terms[tb].second;
                    }
                    if (sum_c != 0) return false;
                }
            }
        }
    }
    return true;
}

Poly apply_divided_diff(const Poly& poly, int idx) {
    Poly out;
    for (const auto& [expon, coeff] : poly) {
        int ea = expon[idx];
        int eb = expon[idx + 1];
        if (ea > eb) {
            ExpVec cur = expon;
            for (int t = 0; t < ea - eb; ++t) {
                cur[idx] = ea - 1 - t;
                cur[idx + 1] = eb + t;
                out[cur] += coeff;
            }
        } else if (ea < eb) {
            ExpVec cur = expon;
            for (int t = 0; t < eb - ea; ++t) {
                cur[idx] = eb - 1 - t;
                cur[idx + 1] = ea + t;
                out[cur] -= coeff;
            }
        }
    }
    for (auto it = out.begin(); it != out.end(); ) {
        if (it->second == 0) it = out.erase(it);
        else ++it;
    }
    return out;
}

Poly compute_schubert_poly(const Perm& target_w) {
    Perm cur = target_w;
    std::vector<int> swaps_up;
    for (int target_pos = 0; target_pos < NUM_N; ++target_pos) {
        uint8_t wanted_val = static_cast<uint8_t>(NUM_N - 1 - target_pos);
        int pos = target_pos;
        while (cur[pos] != wanted_val) ++pos;
        while (pos > target_pos) {
            if (!(cur[pos - 1] < cur[pos])) {
                std::cerr << "Ascending swap invariant failed\n";
                std::exit(1);
            }
            std::swap(cur[pos - 1], cur[pos]);
            swaps_up.push_back(pos - 1);
            --pos;
        }
    }

    Perm w_walk = {7, 6, 5, 4, 3, 2, 1, 0};
    if (cur != w_walk) {
        std::cerr << "Failed to reach longest permutation w_0\n";
        std::exit(1);
    }

    Poly poly;
    poly[{7, 6, 5, 4, 3, 2, 1, 0}] = 1;
    for (auto it = swaps_up.rbegin(); it != swaps_up.rend(); ++it) {
        int idx = *it;
        if (!(w_walk[idx] > w_walk[idx + 1])) {
            std::cerr << "Descent invariant failed\n";
            std::exit(1);
        }
        std::swap(w_walk[idx], w_walk[idx + 1]);
        poly = apply_divided_diff(poly, idx);
    }
    if (w_walk != target_w) {
        std::cerr << "Did not arrive at target permutation\n";
        std::exit(1);
    }
    return poly;
}

Poly poly_h3(int deg) {
    Poly out;
    if (deg < 0) return out;
    for (int a = 0; a <= deg; ++a) {
        for (int b = 0; a + b <= deg; ++b) {
            int c = deg - a - b;
            ExpVec ev{};
            ev[0] = a;
            ev[1] = b;
            ev[2] = c;
            out[ev] = 1;
        }
    }
    return out;
}

Poly poly_mul(const Poly& lhs, const Poly& rhs) {
    Poly out;
    for (const auto& [ea, ca] : lhs) {
        for (const auto& [eb, cb] : rhs) {
            ExpVec ev{};
            for (int i = 0; i < NUM_N; ++i) ev[i] = ea[i] + eb[i];
            out[ev] += ca * cb;
        }
    }
    for (auto it = out.begin(); it != out.end(); ) {
        if (it->second == 0) it = out.erase(it);
        else ++it;
    }
    return out;
}

Poly poly_sub(const Poly& lhs, const Poly& rhs) {
    Poly out = lhs;
    for (const auto& [eb, cb] : rhs) {
        out[eb] -= cb;
        if (out[eb] == 0) out.erase(eb);
    }
    return out;
}

Poly schur_two_row_ssyt(int row_top, int row_bot) {
    Poly out;
    std::vector<int> top_row(row_top, 0);
    std::vector<int> bot_row(row_bot, 0);

    auto dfs_bot = [&](auto&& self, int col, int min_val) -> void {
        if (col == row_bot) {
            ExpVec ev{};
            for (int v : top_row) ev[v]++;
            for (int v : bot_row) ev[v]++;
            out[ev] += 1;
            return;
        }
        int start_val = std::max(min_val, top_row[col] + 1);
        for (int v = start_val; v < 3; ++v) {
            bot_row[col] = v;
            self(self, col + 1, v);
        }
    };

    auto dfs_top = [&](auto&& self, int col, int min_val) -> void {
        if (col == row_top) {
            dfs_bot(dfs_bot, 0, 0);
            return;
        }
        for (int v = min_val; v < 3; ++v) {
            top_row[col] = v;
            self(self, col + 1, v);
        }
    };

    dfs_top(dfs_top, 0, 0);
    return out;
}

void apply_dunkl_vec(const std::vector<int64_t>& src, int var_idx, std::vector<int64_t>& dst) {
    dst.assign(NUM_PERMS, 0);
    for (int uid = 0; uid < NUM_PERMS; ++uid) {
        int64_t val = src[uid];
        if (val == 0) continue;
        for (int j = 0; j < NUM_N; ++j) {
            if (j == var_idx) continue;
            int sgn = (var_idx < j) ? 1 : -1;
            int e = (var_idx < j) ? gen_id_mat[var_idx][j] : gen_id_mat[j][var_idx];
            int nxt = act_table[uid][e];
            if (nxt != -1) {
                dst[nxt] += sgn * val;
            }
        }
    }
}

struct MonomTable3 {
    int64_t val[9][9][9]{};
};

MonomTable3 compute_dunkl_monom_table(int start_id, int target_id) {
    MonomTable3 tbl{};
    std::vector<int64_t> vec_a(NUM_PERMS, 0);
    std::vector<int64_t> vec_ab(NUM_PERMS, 0);
    std::vector<int64_t> vec_abc(NUM_PERMS, 0);
    std::vector<int64_t> scratch(NUM_PERMS, 0);
    vec_a[start_id] = 1;

    for (int a = 0; a <= 8; ++a) {
        if (a > 0) {
            apply_dunkl_vec(vec_a, 0, scratch);
            vec_a.swap(scratch);
        }
        vec_ab = vec_a;
        for (int b = 0; a + b <= 8; ++b) {
            if (b > 0) {
                apply_dunkl_vec(vec_ab, 1, scratch);
                vec_ab.swap(scratch);
            }
            vec_abc = vec_ab;
            int need_c = 8 - a - b;
            for (int c = 0; c < need_c; ++c) {
                apply_dunkl_vec(vec_abc, 2, scratch);
                vec_abc.swap(scratch);
            }
            tbl.val[a][b][need_c] = vec_abc[target_id];
        }
    }
    return tbl;
}

int64_t eval_poly_from_table(const Poly& poly, const MonomTable3& tbl) {
    int64_t total = 0;
    for (const auto& [ev, coeff] : poly) {
        if (ev[3] != 0 || ev[4] != 0 || ev[5] != 0 || ev[6] != 0 || ev[7] != 0 ||
            ev[0] + ev[1] + ev[2] != 8) {
            std::cerr << "Polynomial is not homogeneous degree 8 in x_1, x_2, x_3\n";
            std::exit(1);
        }
        total += coeff * tbl.val[ev[0]][ev[1]][ev[2]];
    }
    return total;
}

void gen_pieri_words_dfs(int deg_r, int depth, int min_low, int used_high_mask,
                         std::vector<int>& cur_word,
                         std::vector<std::vector<int>>& out_words) {
    if (depth == deg_r) {
        out_words.push_back(cur_word);
        return;
    }
    for (int low = min_low; low < 3; ++low) {
        for (int high = 3; high < NUM_N; ++high) {
            int bit = 1 << (high - 3);
            if (used_high_mask & bit) continue;
            cur_word.push_back(gen_id_mat[low][high]);
            gen_pieri_words_dfs(deg_r, depth + 1, low, used_high_mask | bit, cur_word, out_words);
            cur_word.pop_back();
        }
    }
}

std::vector<std::vector<int>> build_pieri_words(int deg_r) {
    std::vector<std::vector<int>> words;
    std::vector<int> cur_word;
    gen_pieri_words_dfs(deg_r, 0, 0, 0, cur_word, words);
    return words;
}

int64_t eval_pieri_product(int start_id, int target_id,
                           const std::vector<std::vector<int>>& words_first,
                           const std::vector<std::vector<int>>& words_second) {
    std::vector<int64_t> mid_vec(NUM_PERMS, 0);
    for (const auto& word : words_first) {
        int cur = start_id;
        for (int e : word) {
            cur = act_table[cur][e];
            if (cur == -1) break;
        }
        if (cur != -1) mid_vec[cur] += 1;
    }
    int64_t ans = 0;
    for (int mid = 0; mid < NUM_PERMS; ++mid) {
        int64_t mult = mid_vec[mid];
        if (mult == 0) continue;
        for (const auto& word : words_second) {
            int cur = mid;
            for (int e : word) {
                cur = act_table[cur][e];
                if (cur == -1) break;
            }
            if (cur == target_id) ans += mult;
        }
    }
    return ans;
}

// Self-test the DP transition logic against brute force over all 28^3 = 21,952 degree-3 words.
bool verify_dp_against_bruteforce_deg3(const std::vector<Perm>& u_list) {
    const int num_other = static_cast<int>(u_list.size()) - 1;
    const int num_masks = 1 << num_other;
    const int full_mask = num_masks - 1;

    Perm u0_inv = invert_perm(u_list[0]);
    std::vector<Perm> sigmas(num_other);
    for (int k = 0; k < num_other; ++k) {
        sigmas[k] = compose_perm(u_list[k + 1], u0_inv);
    }

    int keep_mask_val[NUM_N][NUM_N]{};
    for (int a = 0; a < NUM_N; ++a) {
        for (int b = a + 1; b < NUM_N; ++b) {
            int km = 0;
            for (int k = 0; k < num_other; ++k) {
                if (sigmas[k][a] < sigmas[k][b]) km |= (1 << k);
            }
            keep_mask_val[a][b] = km;
        }
    }

    std::vector<std::array<uint64_t, 16>> cur_dp(NUM_PERMS), next_dp(NUM_PERMS);
    for (auto& arr : cur_dp) arr.fill(0);
    int start_id = perm_to_id(u_list[0]);
    cur_dp[start_id][full_mask] = 1;

    for (int step = 0; step < 3; ++step) {
        for (auto& arr : next_dp) arr.fill(0);
        for (int uid = 0; uid < NUM_PERMS; ++uid) {
            const Perm& cur_u = id_to_perm[uid];
            for (int e = 0; e < NUM_GENS; ++e) {
                int nxt = act_table[uid][e];
                if (nxt == -1) continue;
                int km = keep_mask_val[cur_u[gen_lo[e]]][cur_u[gen_hi[e]]];
                for (int mask = 0; mask < num_masks; ++mask) {
                    if (cur_dp[uid][mask]) {
                        next_dp[nxt][mask & km] += cur_dp[uid][mask];
                    }
                }
            }
        }
        cur_dp.swap(next_dp);
    }

    std::vector<std::array<uint64_t, 16>> bf_dp(NUM_PERMS);
    for (auto& arr : bf_dp) arr.fill(0);
    std::vector<int> start_ids(u_list.size());
    for (size_t i = 0; i < u_list.size(); ++i) start_ids[i] = perm_to_id(u_list[i]);

    for (int ea = 0; ea < NUM_GENS; ++ea) {
        int u0a = act_table[start_ids[0]][ea];
        if (u0a == -1) continue;
        for (int eb = 0; eb < NUM_GENS; ++eb) {
            int u0b = act_table[u0a][eb];
            if (u0b == -1) continue;
            for (int ec = 0; ec < NUM_GENS; ++ec) {
                int u0c = act_table[u0b][ec];
                if (u0c == -1) continue;
                int mask = 0;
                for (int k = 0; k < num_other; ++k) {
                    int st = start_ids[k + 1];
                    st = act_table[st][ea];
                    if (st != -1) st = act_table[st][eb];
                    if (st != -1) st = act_table[st][ec];
                    if (st != -1) mask |= (1 << k);
                }
                bf_dp[u0c][mask] += 1;
            }
        }
    }
    return cur_dp == bf_dp;
}

struct MonomCheckResult {
    uint64_t total_reaching_u0g = 0;
    uint64_t violating_count = 0;
    std::array<uint64_t, 16> mask_counts{};
    std::vector<int> witness_word;
    bool witness_verified = false;
};

// Exhaustively check all 28^8 degree-8 monomials m in E_8 for
// phi_0(m) <= phi_1(m) + ... + phi_K(m) via exact DP on S_8 x {0,1}^K.
MonomCheckResult check_monomial_inequality(const std::vector<Perm>& u_list, const Perm& g_perm) {
    const int num_other = static_cast<int>(u_list.size()) - 1;
    const int num_masks = 1 << num_other;
    const int full_mask = num_masks - 1;

    Perm u0_inv = invert_perm(u_list[0]);
    std::vector<Perm> sigmas(num_other);
    for (int k = 0; k < num_other; ++k) {
        sigmas[k] = compose_perm(u_list[k + 1], u0_inv);
    }

    int keep_mask_val[NUM_N][NUM_N]{};
    for (int a = 0; a < NUM_N; ++a) {
        for (int b = a + 1; b < NUM_N; ++b) {
            int km = 0;
            for (int k = 0; k < num_other; ++k) {
                if (sigmas[k][a] < sigmas[k][b]) {
                    km |= (1 << k);
                }
            }
            keep_mask_val[a][b] = km;
        }
    }

    int start_id = perm_to_id(u_list[0]);
    int target_id = perm_to_id(compose_perm(u_list[0], g_perm));

    std::vector<std::vector<uint16_t>> reach(9, std::vector<uint16_t>(NUM_PERMS, 0));
    std::vector<std::array<uint64_t, 16>> cur_dp(NUM_PERMS);
    std::vector<std::array<uint64_t, 16>> next_dp(NUM_PERMS);
    for (auto& arr : cur_dp) arr.fill(0);

    cur_dp[start_id][full_mask] = 1;
    reach[0][start_id] = static_cast<uint16_t>(1u << full_mask);

    for (int step = 0; step < 8; ++step) {
        for (auto& arr : next_dp) arr.fill(0);
        for (int uid = 0; uid < NUM_PERMS; ++uid) {
            if (reach[step][uid] == 0) continue;
            const Perm& cur_u = id_to_perm[uid];
            const auto& row = cur_dp[uid];
            for (int e = 0; e < NUM_GENS; ++e) {
                int nxt = act_table[uid][e];
                if (nxt == -1) continue;
                int km = keep_mask_val[cur_u[gen_lo[e]]][cur_u[gen_hi[e]]];
                auto& dst_row = next_dp[nxt];
                uint16_t dst_bits = reach[step + 1][nxt];
                for (int mask = 0; mask < num_masks; ++mask) {
                    uint64_t cnt = row[mask];
                    if (cnt != 0) {
                        int nmask = mask & km;
                        dst_row[nmask] += cnt;
                        dst_bits |= static_cast<uint16_t>(1u << nmask);
                    }
                }
                reach[step + 1][nxt] = dst_bits;
            }
        }
        cur_dp.swap(next_dp);
    }

    MonomCheckResult res;
    for (int mask = 0; mask < num_masks; ++mask) {
        res.mask_counts[mask] = cur_dp[target_id][mask];
        res.total_reaching_u0g += cur_dp[target_id][mask];
    }
    res.violating_count = cur_dp[target_id][0];

    if (res.violating_count > 0) {
        int cur_uid = target_id;
        int cur_mask = 0;
        std::vector<int> rev_word;
        for (int step = 8; step >= 1; --step) {
            const Perm& cur_v = id_to_perm[cur_uid];
            bool found = false;
            for (int e = 0; e < NUM_GENS && !found; ++e) {
                int i = gen_lo[e];
                int j = gen_hi[e];
                if (cur_v[i] <= cur_v[j]) continue;
                Perm prev_u = cur_v;
                std::swap(prev_u[i], prev_u[j]);
                int prev_uid = perm_to_id(prev_u);
                uint16_t prev_bits = reach[step - 1][prev_uid];
                if (prev_bits == 0) continue;
                int km = keep_mask_val[prev_u[i]][prev_u[j]];
                for (int pm = 0; pm < num_masks; ++pm) {
                    if ((prev_bits & (1u << pm)) && ((pm & km) == cur_mask)) {
                        rev_word.push_back(e);
                        cur_uid = prev_uid;
                        cur_mask = pm;
                        found = true;
                        break;
                    }
                }
            }
            if (!found) {
                std::cerr << "Witness reconstruction failed\n";
                std::exit(1);
            }
        }
        std::reverse(rev_word.begin(), rev_word.end());
        res.witness_word = std::move(rev_word);

        // Independently verify witness directly on u_0, ..., u_K using raw act_table
        bool ok = true;
        for (size_t i = 0; i < u_list.size(); ++i) {
            int cur_state = perm_to_id(u_list[i]);
            for (int e : res.witness_word) {
                cur_state = act_table[cur_state][e];
                if (cur_state == -1) break;
            }
            int expected_dst = perm_to_id(compose_perm(u_list[i], g_perm));
            if (i == 0) {
                if (cur_state != expected_dst) ok = false;
            } else {
                if (cur_state == expected_dst) ok = false;
            }
        }
        res.witness_verified = ok;
    }

    return res;
}

struct CertReport {
    bool inequality_holds = false;
    bool violated_by_target = false;
    bool accepted = false;
    MonomCheckResult monom_res;
    std::vector<int64_t> phi_vals;
    std::vector<MonomTable3> dunkl_tables;
    int64_t psi_val = 0;
};

CertReport verify_certificate(const std::vector<Perm>& u_list,
                              const Perm& g_perm,
                              const Poly& target_poly) {
    CertReport rep;
    rep.monom_res = check_monomial_inequality(u_list, g_perm);
    rep.inequality_holds = (rep.monom_res.violating_count == 0);

    rep.phi_vals.resize(u_list.size(), 0);
    rep.dunkl_tables.resize(u_list.size());
    for (size_t i = 0; i < u_list.size(); ++i) {
        int s_id = perm_to_id(u_list[i]);
        int t_id = perm_to_id(compose_perm(u_list[i], g_perm));
        rep.dunkl_tables[i] = compute_dunkl_monom_table(s_id, t_id);
        rep.phi_vals[i] = eval_poly_from_table(target_poly, rep.dunkl_tables[i]);
    }

    rep.psi_val = -rep.phi_vals[0];
    for (size_t i = 1; i < u_list.size(); ++i) {
        rep.psi_val += rep.phi_vals[i];
    }
    rep.violated_by_target = (rep.psi_val < 0);
    rep.accepted = rep.inequality_holds && rep.violated_by_target;
    return rep;
}

int main() {
    init_tables();

    // Step 1: Verify E_8 module structure, Dunkl commutativity, and Lemma 5.2 degree-1 base identity
    int64_t relations_checked = 0;
    bool relations_ok = verify_fk_relations_on_s8(relations_checked);
    bool dunkl_commute_ok = verify_dunkl_commute_on_s8();
    bool lemma_commute_base_ok = verify_lemma_commute_base_on_s8();

    std::cout << "E_8 relations on Q[S_8]: " << (relations_ok ? "OK" : "FAIL")
              << " (" << relations_checked << " relations x " << NUM_PERMS << " perms)\n";
    std::cout << "Dunkl commutativity on Q[S_8]: " << (dunkl_commute_ok ? "OK" : "FAIL") << "\n";
    std::cout << "Lemma 5.2 degree-1 base identity on Q[S_8]: "
              << (lemma_commute_base_ok ? "OK" : "FAIL") << "\n";

    // Step 2: Copy Table 1 data from the paper and verify internal consistency
    Perm g_perm = parse_perm("65423817");
    std::vector<Perm> u_paper = {
        parse_perm("15276834"),
        parse_perm("15286734"),
        parse_perm("25176834"),
        parse_perm("15267834"),
        parse_perm("12374856")
    };
    std::vector<Perm> expected_ug = {
        parse_perm("86752413"),
        parse_perm("76852413"),
        parse_perm("86751423"),
        parse_perm("87652413"),
        parse_perm("84723615")
    };
    std::vector<Perm> expected_sigma = {
        parse_perm("12345678"),
        parse_perm("12345687"),
        parse_perm("21345678"),
        parse_perm("12345768"),
        parse_perm("13562478")
    };

    bool table_ok = true;
    Perm u0_inv = invert_perm(u_paper[0]);
    for (size_t i = 0; i < u_paper.size(); ++i) {
        if (compose_perm(u_paper[i], g_perm) != expected_ug[i]) table_ok = false;
        if (compose_perm(u_paper[i], u0_inv) != expected_sigma[i]) table_ok = false;
    }
    std::cout << "Table 1 consistency: " << (table_ok ? "OK" : "FAIL") << "\n";

    // Step 3: Self-test DP against brute force for degree 3
    bool dp_selftest_ok = verify_dp_against_bruteforce_deg3(u_paper);
    std::cout << "DP vs brute-force (degree 3, 21952 words): "
              << (dp_selftest_ok ? "OK" : "FAIL") << "\n";

    // Step 4: Compute S_w for w = 16723458 from divided differences and compare to s_{(4,4)}(x_1,x_2,x_3)
    Perm w_main = parse_perm("16723458");
    Poly schub_main = compute_schubert_poly(w_main);
    Poly poly_h4_sq = poly_mul(poly_h3(4), poly_h3(4));
    Poly poly_h3_h5 = poly_mul(poly_h3(3), poly_h3(5));
    Poly jt_44 = poly_sub(poly_h4_sq, poly_h3_h5);
    Poly ssyt_44 = schur_two_row_ssyt(4, 4);

    bool schubert_matches_jt = (schub_main == jt_44);
    bool schubert_matches_ssyt = (schub_main == ssyt_44);
    std::cout << "S_{16723458} terms=" << schub_main.size()
              << ", matches JT h_4^2-h_3h_5: " << (schubert_matches_jt ? "OK" : "FAIL")
              << ", matches SSYT s_{(4,4)}: " << (schubert_matches_ssyt ? "OK" : "FAIL") << "\n";

    // Step 5: Run full certificate verification on the main claim
    CertReport main_rep = verify_certificate(u_paper, g_perm, schub_main);

    // Cross-check Proposition 4.2 (h_4^2 and h_3 h_5) both via direct Dunkl and via Postnikov Pieri
    auto pieri_h3 = build_pieri_words(3);
    auto pieri_h4 = build_pieri_words(4);
    auto pieri_h5 = build_pieri_words(5);
    const std::array<int64_t, 5> expected_h44 = {2, 1, 1, 0, 0};
    const std::array<int64_t, 5> expected_h35 = {1, 1, 1, 0, 0};
    bool pieri_matches_dunkl = true;
    for (size_t i = 0; i < u_paper.size(); ++i) {
        int s_id = perm_to_id(u_paper[i]);
        int t_id = perm_to_id(compose_perm(u_paper[i], g_perm));
        int64_t d_h44 = eval_poly_from_table(poly_h4_sq, main_rep.dunkl_tables[i]);
        int64_t d_h35 = eval_poly_from_table(poly_h3_h5, main_rep.dunkl_tables[i]);
        int64_t pi_h44 = eval_pieri_product(s_id, t_id, pieri_h4, pieri_h4);
        int64_t pi_h35 = eval_pieri_product(s_id, t_id, pieri_h3, pieri_h5);
        if (d_h44 != pi_h44 || d_h35 != pi_h35 ||
            d_h44 != expected_h44[i] || d_h35 != expected_h35[i]) {
            pieri_matches_dunkl = false;
        }
    }

    std::cout << "Main claim: degree-8 monomials with u_0.m = u_0 g: "
              << main_rep.monom_res.total_reaching_u0g
              << ", violating phi_0 <= phi_1+...+phi_4: "
              << main_rep.monom_res.violating_count << "\n";
    std::cout << "Main claim: phi(S_w(theta)) = ("
              << main_rep.phi_vals[0] << "," << main_rep.phi_vals[1] << ","
              << main_rep.phi_vals[2] << "," << main_rep.phi_vals[3] << ","
              << main_rep.phi_vals[4] << "), psi = " << main_rep.psi_val << "\n";
    std::cout << "Prop 4.2 Dunkl vs Pieri cross-check: "
              << (pieri_matches_dunkl ? "OK" : "FAIL") << "\n";

    // Step 6: Negative Controls (running the exact same verify_certificate procedure)
    // Control A: Corrupt u_4 by swapping its last two entries (12374856 -> 12374865)
    std::vector<Perm> u_corrupt = u_paper;
    u_corrupt[4] = parse_perm("12374865");
    CertReport ctrl_corrupt = verify_certificate(u_corrupt, g_perm, schub_main);
    std::cout << "Negative Control A (corrupted u_4=12374865): accepted="
              << (ctrl_corrupt.accepted ? "true" : "false")
              << ", violating_monomials=" << ctrl_corrupt.monom_res.violating_count
              << ", witness=" << format_word(ctrl_corrupt.monom_res.witness_word)
              << ", witness_verified=" << (ctrl_corrupt.monom_res.witness_verified ? "true" : "false")
              << "\n";

    // Control B: Shifted Grassmannian permutation w' = 15823467 (shape (5,3), known positive by Thm A.1)
    Perm w_shifted = parse_perm("15823467");
    Poly schub_shifted = compute_schubert_poly(w_shifted);
    Poly ssyt_53 = schur_two_row_ssyt(5, 3);
    bool shifted_poly_ok = (schub_shifted == ssyt_53);
    CertReport ctrl_shifted = verify_certificate(u_paper, g_perm, schub_shifted);
    std::cout << "Negative Control B (shifted w'=15823467, s_{(5,3)}): poly_ok="
              << (shifted_poly_ok ? "true" : "false")
              << ", accepted=" << (ctrl_shifted.accepted ? "true" : "false")
              << ", psi=" << ctrl_shifted.psi_val << "\n";

    bool main_ok = relations_ok && dunkl_commute_ok && dp_selftest_ok && table_ok &&
                   schubert_matches_jt && schubert_matches_ssyt && pieri_matches_dunkl &&
                   main_rep.accepted;
    bool control_rejected = (!ctrl_corrupt.accepted) && ctrl_corrupt.monom_res.witness_verified &&
                            shifted_poly_ok && (!ctrl_shifted.accepted);

    std::ostringstream nums;
    nums << "relations=" << relations_checked
         << "; S_w_terms=" << schub_main.size()
         << "; deg8_monomials_to_u0g=" << main_rep.monom_res.total_reaching_u0g
         << "; deg8_violating=" << main_rep.monom_res.violating_count
         << "; phi=(" << main_rep.phi_vals[0] << "," << main_rep.phi_vals[1] << ","
         << main_rep.phi_vals[2] << "," << main_rep.phi_vals[3] << ","
         << main_rep.phi_vals[4] << ")"
         << "; psi=" << main_rep.psi_val
         << "; ctrlA_violating=" << ctrl_corrupt.monom_res.violating_count
         << "; ctrlA_witness=" << format_word(ctrl_corrupt.monom_res.witness_word)
         << "; ctrlB_psi=" << ctrl_shifted.psi_val;

    std::cout << "{\"result\": \"" << (main_ok ? "HOLDS" : "FAILS") << "\", "
              << "\"checked\": \"All 350 E_8 defining relations and 28 Dunkl commutativity relations on all 40320 perms of Q[S_8]; S_{16723458} via divided differences equals s_{(4,4)}(x_1,x_2,x_3) (JT and SSYT); direct Dunkl and Pieri evaluations of phi_0..phi_4 and psi; exhaustive DP over all 28^8 degree-8 monomials confirming phi_0(m)<=phi_1(m)+...+phi_4(m); Lemma 5.2 degree-1 base identity on Q[S_8]\", "
              << "\"not_checked\": \"None for the quoted E_8 claim (the secondary Nichols-Woronowicz B_8 quotient extension relies on inductive Proposition 5.3 rather than enumerating ker Sigma_8 of dim 28^8)\", "
              << "\"control\": \"" << (control_rejected ? "REJECTED" : "ACCEPTED") << "\", "
              << "\"numbers\": \"" << nums.str() << "\"}\n";

    return 0;
}
