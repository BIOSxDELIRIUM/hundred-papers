// Independent verification of the g=5, q=8 completing-family claim
// from "Completing the hyperplane covering on several groups of points".
// Standard C++20 only; compile with: g++ -std=c++20 -O2 check.cpp -o check

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

inline int dot_f2(int a, int b) {
    int x = a & b;
    return ((x >> 2) ^ (x >> 1) ^ x) & 1;
}

struct Mask1024 {
    uint64_t limbs[16]{};

    bool operator==(const Mask1024& other) const {
        for (int i = 0; i < 16; ++i) {
            if (limbs[i] != other.limbs[i]) return false;
        }
        return true;
    }
};

inline bool bit_get(const Mask1024& m, int idx) {
    return ((m.limbs[idx >> 6] >> (idx & 63)) & uint64_t(1)) != 0;
}

inline void bit_set(Mask1024& m, int idx) {
    m.limbs[idx >> 6] |= (uint64_t(1) << (idx & 63));
}

inline Mask1024 mask_or(const Mask1024& a, const Mask1024& b) {
    Mask1024 res;
    for (int i = 0; i < 16; ++i) {
        res.limbs[i] = a.limbs[i] | b.limbs[i];
    }
    return res;
}

inline bool mask_or_equals(const Mask1024& a, const Mask1024& b, const Mask1024& target) {
    for (int i = 0; i < 16; ++i) {
        if ((a.limbs[i] | b.limbs[i]) != target.limbs[i]) return false;
    }
    return true;
}

struct Word {
    uint8_t entry[4]; // 0 = full group, 1..7 = nonzero normal in F_2^3
    uint8_t full_pos;
};

struct Target {
    uint32_t key;
    uint8_t norm_mask[4]; // 8-bit mask of N_j <= F_2^3
    uint32_t witness_mask; // concrete 7-point subset in the 32 points of groups 0..3
};

using Family = std::array<uint16_t, 8>;

std::array<uint32_t, 8> build_word_blocks(const Word& wd) {
    std::array<uint32_t, 8> blks{};
    int other[3];
    int oidx = 0;
    for (int j = 0; j < 4; ++j) {
        if (j != wd.full_pos) other[oidx++] = j;
    }
    uint32_t full_bits = uint32_t(0xFFu) << (8 * wd.full_pos);
    for (int eps_mask = 0; eps_mask < 8; ++eps_mask) {
        uint32_t blk = full_bits;
        for (int k = 0; k < 3; ++k) {
            int j = other[k];
            int eps = (eps_mask >> k) & 1;
            int norm = wd.entry[j];
            for (int v = 0; v < 8; ++v) {
                if (dot_f2(norm, v) == eps) {
                    blk |= (uint32_t(1u) << (8 * j + v));
                }
            }
        }
        blks[eps_mask] = blk;
    }
    return blks;
}

uint64_t count_missed_7sets(const std::vector<uint32_t>& uncov_7sets,
                            const std::vector<uint32_t>& family_blocks) {
    uint64_t missed = 0;
    const uint32_t* bdata = family_blocks.data();
    const size_t bcount = family_blocks.size();
    for (uint32_t t_mask : uncov_7sets) {
        bool cov = false;
        for (size_t b = 0; b < bcount; ++b) {
            if ((t_mask & bdata[b]) == t_mask) {
                cov = true;
                break;
            }
        }
        if (!cov) ++missed;
    }
    return missed;
}

} // namespace

int main() {
    // -------------------------------------------------------------------------
    // Step 1: Build D restricted to groups 0..3 (112 blocks of 16 points each;
    //         each extends by 4 points in the omitted group 4 to size k=20).
    // -------------------------------------------------------------------------
    std::vector<uint32_t> d_blocks;
    d_blocks.reserve(112);
    for (int x = 1; x <= 7; ++x) {
        for (int eps_mask = 0; eps_mask < 16; ++eps_mask) {
            uint32_t blk = 0;
            for (int j = 0; j < 4; ++j) {
                int eps = (eps_mask >> j) & 1;
                for (int v = 0; v < 8; ++v) {
                    if (dot_f2(x, v) == eps) {
                        blk |= (uint32_t(1u) << (8 * j + v));
                    }
                }
            }
            d_blocks.push_back(blk);
        }
    }

    // Precompute normal space N(S) for every nonempty subset S of F_2^3.
    uint8_t subset_norm[256]{};
    std::vector<uint8_t> subs_of_size[5];
    for (int sub = 1; sub < 256; ++sub) {
        int pop = 0;
        int first_v = -1;
        for (int v = 0; v < 8; ++v) {
            if ((sub >> v) & 1) {
                ++pop;
                if (first_v < 0) first_v = v;
            }
        }
        if (pop >= 1 && pop <= 4) {
            subs_of_size[pop].push_back(static_cast<uint8_t>(sub));
        }
        uint8_t nmask = 0;
        for (int x = 0; x < 8; ++x) {
            int val = dot_f2(x, first_v);
            bool ok = true;
            for (int v = first_v + 1; v < 8; ++v) {
                if (((sub >> v) & 1) && dot_f2(x, v) != val) {
                    ok = false;
                    break;
                }
            }
            if (ok) nmask |= static_cast<uint8_t>(1u << x);
        }
        subset_norm[sub] = nmask;
    }

    // -------------------------------------------------------------------------
    // Step 2: Enumerate ALL 2,050,048 actual 7-subsets meeting groups 0..3.
    //         Verify D-coverage matches (N_0 & N_1 & N_2 & N_3) != {0}, and
    //         collect all realized uncovered normal-space tuples with witnesses.
    // -------------------------------------------------------------------------
    uint64_t total_7sets = 0;
    uint64_t d_mismatch_count = 0;
    std::vector<uint32_t> uncovered_7sets;
    uncovered_7sets.reserve(1200000);
    std::unordered_map<uint32_t, uint32_t> tuple_to_witness;
    tuple_to_witness.reserve(2048);

    const uint32_t* db_ptr = d_blocks.data();
    for (int s0 = 1; s0 <= 4; ++s0) {
        for (int s1 = 1; s1 <= 4; ++s1) {
            for (int s2 = 1; s2 <= 4; ++s2) {
                int s3 = 7 - s0 - s1 - s2;
                if (s3 < 1 || s3 > 4) continue;
                for (uint8_t a0 : subs_of_size[s0]) {
                    uint8_t n0 = subset_norm[a0];
                    uint32_t b0 = static_cast<uint32_t>(a0);
                    for (uint8_t a1 : subs_of_size[s1]) {
                        uint8_t n1 = subset_norm[a1];
                        uint8_t n01 = static_cast<uint8_t>(n0 & n1);
                        uint32_t b01 = b0 | (static_cast<uint32_t>(a1) << 8);
                        for (uint8_t a2 : subs_of_size[s2]) {
                            uint8_t n2 = subset_norm[a2];
                            uint8_t n012 = static_cast<uint8_t>(n01 & n2);
                            uint32_t b012 = b01 | (static_cast<uint32_t>(a2) << 16);
                            for (uint8_t a3 : subs_of_size[s3]) {
                                ++total_7sets;
                                uint8_t n3 = subset_norm[a3];
                                uint8_t inter = static_cast<uint8_t>(n012 & n3);
                                uint32_t t_mask = b012 | (static_cast<uint32_t>(a3) << 24);

                                bool cov_d = false;
                                for (int b = 0; b < 112; ++b) {
                                    if ((t_mask & db_ptr[b]) == t_mask) {
                                        cov_d = true;
                                        break;
                                    }
                                }
                                if (cov_d != (inter != 1)) {
                                    ++d_mismatch_count;
                                }
                                if (!cov_d) {
                                    uncovered_7sets.push_back(t_mask);
                                    uint32_t key = static_cast<uint32_t>(n0) |
                                                   (static_cast<uint32_t>(n1) << 8) |
                                                   (static_cast<uint32_t>(n2) << 16) |
                                                   (static_cast<uint32_t>(n3) << 24);
                                    tuple_to_witness.emplace(key, t_mask);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    std::vector<Target> targets;
    targets.reserve(tuple_to_witness.size());
    for (const auto& kv : tuple_to_witness) {
        Target tg{};
        tg.key = kv.first;
        tg.norm_mask[0] = static_cast<uint8_t>(kv.first & 0xFFu);
        tg.norm_mask[1] = static_cast<uint8_t>((kv.first >> 8) & 0xFFu);
        tg.norm_mask[2] = static_cast<uint8_t>((kv.first >> 16) & 0xFFu);
        tg.norm_mask[3] = static_cast<uint8_t>((kv.first >> 24) & 0xFFu);
        tg.witness_mask = kv.second;
        targets.push_back(tg);
    }
    std::sort(targets.begin(), targets.end(),
              [](const Target& lhs, const Target& rhs) { return lhs.key < rhs.key; });

    bool target_count_fits = (targets.size() <= 1024);
    Mask1024 full_target_mask{};
    if (target_count_fits) {
        for (size_t i = 0; i < targets.size(); ++i) {
            bit_set(full_target_mask, static_cast<int>(i));
        }
    }

    // -------------------------------------------------------------------------
    // Step 3: Build all 1,372 words and verify exact equivalence between
    //         actual 20-point block coverage and normal-space coverage on all
    //         realized uncovered target witnesses.
    // -------------------------------------------------------------------------
    std::vector<Word> all_words;
    all_words.reserve(1372);
    int word_id_table[8][8][8][8];
    for (int a = 0; a < 8; ++a)
        for (int b = 0; b < 8; ++b)
            for (int c = 0; c < 8; ++c)
                for (int d = 0; d < 8; ++d)
                    word_id_table[a][b][c][d] = -1;

    std::vector<int> words_full_at[4];
    std::vector<int> words_with_entry[4][8];

    for (int fp = 0; fp < 4; ++fp) {
        int other[3];
        int oidx = 0;
        for (int j = 0; j < 4; ++j) {
            if (j != fp) other[oidx++] = j;
        }
        for (int na = 1; na <= 7; ++na) {
            for (int nb = 1; nb <= 7; ++nb) {
                for (int nc = 1; nc <= 7; ++nc) {
                    Word wd{};
                    wd.full_pos = static_cast<uint8_t>(fp);
                    wd.entry[fp] = 0;
                    wd.entry[other[0]] = static_cast<uint8_t>(na);
                    wd.entry[other[1]] = static_cast<uint8_t>(nb);
                    wd.entry[other[2]] = static_cast<uint8_t>(nc);
                    int wid = static_cast<int>(all_words.size());
                    all_words.push_back(wd);
                    word_id_table[wd.entry[0]][wd.entry[1]][wd.entry[2]][wd.entry[3]] = wid;
                    words_full_at[fp].push_back(wid);
                    for (int j = 0; j < 4; ++j) {
                        if (j != fp) {
                            words_with_entry[j][wd.entry[j]].push_back(wid);
                        }
                    }
                }
            }
        }
    }

    std::vector<Mask1024> word_cov(all_words.size());
    uint64_t word_equiv_mismatches = 0;
    if (target_count_fits) {
        for (size_t wid = 0; wid < all_words.size(); ++wid) {
            const Word& wd = all_words[wid];
            auto blks = build_word_blocks(wd);
            for (size_t tid = 0; tid < targets.size(); ++tid) {
                const Target& tg = targets[tid];
                bool cov_norm = true;
                for (int j = 0; j < 4; ++j) {
                    if (wd.entry[j] != 0 && (((tg.norm_mask[j] >> wd.entry[j]) & 1) == 0)) {
                        cov_norm = false;
                        break;
                    }
                }
                bool cov_pts = false;
                for (int b = 0; b < 8; ++b) {
                    if ((tg.witness_mask & blks[b]) == tg.witness_mask) {
                        cov_pts = true;
                        break;
                    }
                }
                if (cov_norm != cov_pts) {
                    ++word_equiv_mismatches;
                }
                if (cov_pts) {
                    bit_set(word_cov[wid], static_cast<int>(tid));
                }
            }
        }
    }

    // Verify directly from targets that every position needs k_pos >= 1.
    bool all_pos_need_full = true;
    for (int pos = 0; pos < 4; ++pos) {
        bool has_singleton_target = false;
        for (size_t tid = 0; tid < targets.size(); ++tid) {
            if (targets[tid].norm_mask[pos] == uint8_t(1)) {
                has_singleton_target = true;
                break;
            }
        }
        if (!has_singleton_target) all_pos_need_full = false;
    }

    // Index targets with N_pos = {0, c} and targets with a given 2-dim plane at pos 0.
    std::vector<int> type21_targets[4][8];
    std::vector<int> plane_targets_pos0[256];
    for (size_t tid = 0; tid < targets.size(); ++tid) {
        for (int pos = 0; pos < 4; ++pos) {
            uint8_t nm = targets[tid].norm_mask[pos];
            for (int c = 1; c <= 7; ++c) {
                if (nm == static_cast<uint8_t>(1u | (1u << c))) {
                    type21_targets[pos][c].push_back(static_cast<int>(tid));
                }
            }
        }
        plane_targets_pos0[targets[tid].norm_mask[0]].push_back(static_cast<int>(tid));
    }

    // -------------------------------------------------------------------------
    // Step 4: Exhaustive search for completing families of size 7 and size 8.
    //         Since k_0 + k_1 + k_2 + k_3 = w and k_i >= 1:
    //           - for w = 7, min_i k_i must be 1 (Case A only);
    //           - for w = 8, either min_i k_i = 1 (Case A) or k_0=k_1=k_2=k_3=2 (Case B).
    // -------------------------------------------------------------------------
    bool search_complete = target_count_fits && all_pos_need_full;

    auto run_case_a = [&](int w_size, std::vector<Family>& out_fams) -> uint64_t {
        uint64_t found_cnt = 0;
        for (int pos = 0; pos < 4; ++pos) {
            for (int w0 : words_full_at[pos]) {
                int forced_c[7];
                int n_forced = 0;
                std::vector<int> uncov_t21[8];
                for (int c = 1; c <= 7; ++c) {
                    for (int tid : type21_targets[pos][c]) {
                        if (!bit_get(word_cov[w0], tid)) {
                            uncov_t21[c].push_back(tid);
                        }
                    }
                    if (!uncov_t21[c].empty()) {
                        forced_c[n_forced++] = c;
                    }
                }
                int rem = w_size - 1;
                if (n_forced > rem) continue;
                if (n_forced < rem) {
                    search_complete = false;
                    continue;
                }
                std::vector<int> cand[7];
                bool any_empty = false;
                for (int idx = 0; idx < n_forced; ++idx) {
                    int c = forced_c[idx];
                    for (int wid : words_with_entry[pos][c]) {
                        bool ok = true;
                        for (int tid : uncov_t21[c]) {
                            if (!bit_get(word_cov[wid], tid)) {
                                ok = false;
                                break;
                            }
                        }
                        if (ok) cand[idx].push_back(wid);
                    }
                    if (cand[idx].empty()) {
                        any_empty = true;
                        break;
                    }
                }
                if (any_empty) continue;

                int chosen[8]{};
                chosen[0] = w0;
                int full_cnt[4] = {0, 0, 0, 0};
                full_cnt[pos] = 1;

                auto dfs = [&](auto& self, int idx, const Mask1024& cur_mask) -> void {
                    if (idx == n_forced) {
                        for (int r = 0; r < pos; ++r) {
                            if (full_cnt[r] < 2) return;
                        }
                        if (cur_mask == full_target_mask) {
                            ++found_cnt;
                            if (w_size == 8) {
                                Family fam{};
                                for (int k = 0; k < 8; ++k) {
                                    fam[k] = static_cast<uint16_t>(chosen[k]);
                                }
                                std::sort(fam.begin(), fam.end());
                                out_fams.push_back(fam);
                            }
                        }
                        return;
                    }
                    for (int wid : cand[idx]) {
                        int fp = all_words[wid].full_pos;
                        chosen[idx + 1] = wid;
                        full_cnt[fp]++;
                        Mask1024 nxt = mask_or(cur_mask, word_cov[wid]);
                        self(self, idx + 1, nxt);
                        full_cnt[fp]--;
                    }
                };
                dfs(dfs, 0, word_cov[w0]);
            }
        }
        return found_cnt;
    };

    std::vector<Family> dummy_size7;
    uint64_t found_size7 = run_case_a(7, dummy_size7);

    std::vector<Family> found_families;
    found_families.reserve(60000);
    uint64_t found_case_a = run_case_a(8, found_families);

    // Case B for w = 8: k_0 = k_1 = k_2 = k_3 = 2.
    uint64_t found_case_b = 0;
    {
        const auto& full0 = words_full_at[0];
        const int nf0 = static_cast<int>(full0.size());
        for (int ia = 0; ia < nf0; ++ia) {
            int wa = full0[ia];
            for (int ib = ia + 1; ib < nf0; ++ib) {
                int wb = full0[ib];
                Mask1024 m_ab = mask_or(word_cov[wa], word_cov[wb]);

                int forced_c[7];
                int n_forced = 0;
                bool is_forced[8] = {false};
                std::vector<int> uncov_t21[8];
                for (int c = 1; c <= 7; ++c) {
                    for (int tid : type21_targets[0][c]) {
                        if (!bit_get(m_ab, tid)) {
                            uncov_t21[c].push_back(tid);
                        }
                    }
                    if (!uncov_t21[c].empty()) {
                        forced_c[n_forced++] = c;
                        is_forced[c] = true;
                    }
                }
                if (n_forced > 6) continue;
                if (n_forced < 6) {
                    search_complete = false;
                    continue;
                }
                int u_vec = 0;
                for (int c = 1; c <= 7; ++c) {
                    if (!is_forced[c]) {
                        u_vec = c;
                        break;
                    }
                }

                std::vector<int> cand[8];
                bool any_empty = false;
                for (int idx = 0; idx < 6; ++idx) {
                    int c = forced_c[idx];
                    for (int wid : words_with_entry[0][c]) {
                        bool ok = true;
                        for (int tid : uncov_t21[c]) {
                            if (!bit_get(word_cov[wid], tid)) {
                                ok = false;
                                break;
                            }
                        }
                        if (ok) cand[c].push_back(wid);
                    }
                    if (cand[c].empty()) {
                        any_empty = true;
                        break;
                    }
                }
                if (any_empty) continue;

                int coset_a[3], coset_b[3];
                int nc = 0;
                for (int c = 1; c <= 7; ++c) {
                    if (c != u_vec && c < (c ^ u_vec)) {
                        coset_a[nc] = c;
                        coset_b[nc] = c ^ u_vec;
                        ++nc;
                    }
                }
                if (nc != 3) {
                    search_complete = false;
                    continue;
                }

                struct PairCand {
                    int w_first;
                    int w_second;
                    uint8_t add_cnt[4];
                    Mask1024 cov;
                };
                std::vector<PairCand> valid_pairs[3];
                for (int t = 0; t < 3; ++t) {
                    int ca = coset_a[t];
                    int cb = coset_b[t];
                    uint8_t plane_mask = static_cast<uint8_t>(
                        1u | (1u << u_vec) | (1u << ca) | (1u << cb));
                    std::vector<int> rem_plane;
                    for (int tid : plane_targets_pos0[plane_mask]) {
                        if (!bit_get(m_ab, tid)) {
                            rem_plane.push_back(tid);
                        }
                    }
                    int nr = static_cast<int>(rem_plane.size());
                    if (nr > 128) {
                        search_complete = false;
                        any_empty = true;
                        break;
                    }
                    uint64_t req_lo = (nr >= 64) ? ~uint64_t(0)
                                                 : ((nr == 0) ? uint64_t(0)
                                                              : ((uint64_t(1) << nr) - 1));
                    uint64_t req_hi = (nr > 64) ? ((uint64_t(1) << (nr - 64)) - 1)
                                                : uint64_t(0);

                    std::vector<std::pair<uint64_t, uint64_t>> ma(cand[ca].size());
                    for (size_t i = 0; i < cand[ca].size(); ++i) {
                        uint64_t lo = 0, hi = 0;
                        int wid = cand[ca][i];
                        for (int r = 0; r < nr; ++r) {
                            if (bit_get(word_cov[wid], rem_plane[r])) {
                                if (r < 64) lo |= (uint64_t(1) << r);
                                else hi |= (uint64_t(1) << (r - 64));
                            }
                        }
                        ma[i] = {lo, hi};
                    }
                    std::vector<std::pair<uint64_t, uint64_t>> mb(cand[cb].size());
                    for (size_t i = 0; i < cand[cb].size(); ++i) {
                        uint64_t lo = 0, hi = 0;
                        int wid = cand[cb][i];
                        for (int r = 0; r < nr; ++r) {
                            if (bit_get(word_cov[wid], rem_plane[r])) {
                                if (r < 64) lo |= (uint64_t(1) << r);
                                else hi |= (uint64_t(1) << (r - 64));
                            }
                        }
                        mb[i] = {lo, hi};
                    }

                    for (size_t i = 0; i < cand[ca].size(); ++i) {
                        for (size_t j = 0; j < cand[cb].size(); ++j) {
                            if (((ma[i].first | mb[j].first) == req_lo) &&
                                ((ma[i].second | mb[j].second) == req_hi)) {
                                PairCand item{};
                                item.w_first = cand[ca][i];
                                item.w_second = cand[cb][j];
                                item.add_cnt[all_words[item.w_first].full_pos]++;
                                item.add_cnt[all_words[item.w_second].full_pos]++;
                                item.cov = mask_or(word_cov[item.w_first], word_cov[item.w_second]);
                                valid_pairs[t].push_back(item);
                            }
                        }
                    }
                    if (valid_pairs[t].empty()) {
                        any_empty = true;
                        break;
                    }
                }
                if (any_empty) continue;

                for (const auto& pa : valid_pairs[0]) {
                    Mask1024 m0 = mask_or(m_ab, pa.cov);
                    for (const auto& pb : valid_pairs[1]) {
                        int c_one = pa.add_cnt[1] + pb.add_cnt[1];
                        int c_two = pa.add_cnt[2] + pb.add_cnt[2];
                        int c_three = pa.add_cnt[3] + pb.add_cnt[3];
                        if (c_one > 2 || c_two > 2 || c_three > 2) continue;
                        Mask1024 m01 = mask_or(m0, pb.cov);
                        for (const auto& pc : valid_pairs[2]) {
                            if (c_one + pc.add_cnt[1] != 2 ||
                                c_two + pc.add_cnt[2] != 2 ||
                                c_three + pc.add_cnt[3] != 2) {
                                continue;
                            }
                            if (mask_or_equals(m01, pc.cov, full_target_mask)) {
                                ++found_case_b;
                                Family fam = {
                                    static_cast<uint16_t>(wa),
                                    static_cast<uint16_t>(wb),
                                    static_cast<uint16_t>(pa.w_first),
                                    static_cast<uint16_t>(pa.w_second),
                                    static_cast<uint16_t>(pb.w_first),
                                    static_cast<uint16_t>(pb.w_second),
                                    static_cast<uint16_t>(pc.w_first),
                                    static_cast<uint16_t>(pc.w_second)
                                };
                                std::sort(fam.begin(), fam.end());
                                found_families.push_back(fam);
                            }
                        }
                    }
                }
            }
        }
    }

    std::sort(found_families.begin(), found_families.end());
    bool no_dup_found =
        (std::adjacent_find(found_families.begin(), found_families.end()) == found_families.end());

    // -------------------------------------------------------------------------
    // Step 5: Generate ALL shift families from Theorem 2 (all 430,080 (a, f)
    //         pairs without assuming a_0 = 0), deduplicate, and compare sets.
    // -------------------------------------------------------------------------
    std::vector<Family> shift_families;
    shift_families.reserve(430080);
    bool shift_all_valid_words = true;

    for (int a0 = 0; a0 < 8; ++a0) {
        for (int a1 = 0; a1 < 8; ++a1) {
            if (a1 == a0) continue;
            for (int a2 = 0; a2 < 8; ++a2) {
                if (a2 == a0 || a2 == a1) continue;
                for (int a3 = 0; a3 < 8; ++a3) {
                    if (a3 == a0 || a3 == a1 || a3 == a2) continue;
                    int a_vec[4] = {a0, a1, a2, a3};
                    int free_z[4];
                    int nf = 0;
                    for (int z = 0; z < 8; ++z) {
                        if (z != a0 && z != a1 && z != a2 && z != a3) {
                            free_z[nf++] = z;
                        }
                    }
                    int f_map[8];
                    f_map[a0] = 0;
                    f_map[a1] = 1;
                    f_map[a2] = 2;
                    f_map[a3] = 3;
                    for (int code = 0; code < 256; ++code) {
                        f_map[free_z[0]] = (code >> 0) & 3;
                        f_map[free_z[1]] = (code >> 2) & 3;
                        f_map[free_z[2]] = (code >> 4) & 3;
                        f_map[free_z[3]] = (code >> 6) & 3;
                        Family fam{};
                        for (int z = 0; z < 8; ++z) {
                            int fp = f_map[z];
                            int e[4];
                            for (int j = 0; j < 4; ++j) {
                                e[j] = (j == fp) ? 0 : (z ^ a_vec[j]);
                            }
                            int wid = word_id_table[e[0]][e[1]][e[2]][e[3]];
                            if (wid < 0) {
                                shift_all_valid_words = false;
                            }
                            fam[z] = static_cast<uint16_t>(wid);
                        }
                        std::sort(fam.begin(), fam.end());
                        for (int k = 1; k < 8; ++k) {
                            if (fam[k] == fam[k - 1]) shift_all_valid_words = false;
                        }
                        shift_families.push_back(fam);
                    }
                }
            }
        }
    }
    std::sort(shift_families.begin(), shift_families.end());
    shift_families.erase(std::unique(shift_families.begin(), shift_families.end()),
                         shift_families.end());

    bool exact_set_match = (found_families == shift_families);

    // Direct point-level verification of two concrete shift families (one Case A,
    // one Case B) against ALL 1,146,880 actual 7-subsets missed by D.
    auto check_family_on_points = [&](const Family& fam) -> uint64_t {
        std::vector<uint32_t> blks;
        blks.reserve(64);
        for (uint16_t wid : fam) {
            auto wb = build_word_blocks(all_words[wid]);
            for (uint32_t b : wb) blks.push_back(b);
        }
        return count_missed_7sets(uncovered_7sets, blks);
    };

    uint64_t sample_a_pts_missed = ~uint64_t(0);
    uint64_t sample_b_pts_missed = ~uint64_t(0);
    if (!shift_families.empty()) {
        sample_a_pts_missed = check_family_on_points(shift_families[0]);
        for (const auto& fam : shift_families) {
            int fc[4] = {0, 0, 0, 0};
            for (uint16_t wid : fam) fc[all_words[wid].full_pos]++;
            if (fc[0] == 2 && fc[1] == 2 && fc[2] == 2 && fc[3] == 2) {
                sample_b_pts_missed = check_family_on_points(fam);
                break;
            }
        }
    }

    // -------------------------------------------------------------------------
    // Step 6: NEGATIVE CONTROLS
    //   Control 1: Corrupt a single nonzero normal entry in one word of a valid
    //              8-word shift family; verify rejection on both normal-space
    //              targets and all 1,146,880 uncovered 7-subsets.
    //   Control 2: Drop one word from a valid 8-word shift family (7 words);
    //              verify rejection on both normal-space targets and 7-subsets.
    //   Control 3: Shifted parameter g=3, q=4 (outside g>=4); run exhaustive
    //              point-level check on all 68 actual 4-subsets and verify the
    //              Theorem 4 count formula (12) is rejected (actual count is 9).
    // -------------------------------------------------------------------------
    bool ctrl_corrupt_rejected = false;
    uint64_t corrupt_norm_missed = 0;
    uint64_t corrupt_pts_missed = 0;
    if (!shift_families.empty()) {
        Family corrupt_fam = shift_families[0];
        bool built_corrupt = false;
        for (int slot = 0; slot < 8 && !built_corrupt; ++slot) {
            Word wd = all_words[corrupt_fam[slot]];
            for (int j = 0; j < 4 && !built_corrupt; ++j) {
                if (wd.entry[j] == 0) continue;
                uint8_t orig = wd.entry[j];
                for (int alt = 1; alt <= 7; ++alt) {
                    if (alt == orig) continue;
                    wd.entry[j] = static_cast<uint8_t>(alt);
                    int new_wid = word_id_table[wd.entry[0]][wd.entry[1]][wd.entry[2]][wd.entry[3]];
                    bool dup = false;
                    for (int k = 0; k < 8; ++k) {
                        if (k != slot && corrupt_fam[k] == new_wid) {
                            dup = true;
                            break;
                        }
                    }
                    if (new_wid >= 0 && !dup) {
                        corrupt_fam[slot] = static_cast<uint16_t>(new_wid);
                        built_corrupt = true;
                        break;
                    }
                }
                wd.entry[j] = orig;
            }
        }
        if (built_corrupt) {
            Mask1024 cm{};
            for (uint16_t wid : corrupt_fam) cm = mask_or(cm, word_cov[wid]);
            for (size_t tid = 0; tid < targets.size(); ++tid) {
                if (!bit_get(cm, static_cast<int>(tid))) ++corrupt_norm_missed;
            }
            corrupt_pts_missed = check_family_on_points(corrupt_fam);
            ctrl_corrupt_rejected = (corrupt_norm_missed > 0 && corrupt_pts_missed > 0);
        }
    }

    bool ctrl_drop_rejected = false;
    uint64_t drop_norm_missed = 0;
    uint64_t drop_pts_missed = 0;
    if (!shift_families.empty()) {
        Mask1024 dm{};
        std::vector<uint32_t> drop_blks;
        drop_blks.reserve(56);
        for (int k = 0; k < 7; ++k) {
            uint16_t wid = shift_families[0][k];
            dm = mask_or(dm, word_cov[wid]);
            auto wb = build_word_blocks(all_words[wid]);
            for (uint32_t b : wb) drop_blks.push_back(b);
        }
        for (size_t tid = 0; tid < targets.size(); ++tid) {
            if (!bit_get(dm, static_cast<int>(tid))) ++drop_norm_missed;
        }
        drop_pts_missed = count_missed_7sets(uncovered_7sets, drop_blks);
        ctrl_drop_rejected = (drop_norm_missed > 0 && drop_pts_missed > 0);
    }

    // Control 3: g=3, q=4 (h=2, m=2, t=4).
    int g3_d_blocks[12];
    int g3_db_cnt = 0;
    for (int x = 1; x <= 3; ++x) {
        for (int em = 0; em < 4; ++em) {
            int blk = 0;
            for (int j = 0; j < 2; ++j) {
                int eps = (em >> j) & 1;
                for (int v = 0; v < 4; ++v) {
                    if (dot_f2(x, v) == eps) blk |= (1 << (4 * j + v));
                }
            }
            g3_d_blocks[g3_db_cnt++] = blk;
        }
    }
    std::vector<int> g3_uncov_4sets;
    int g3_total_4sets = 0;
    for (int mask = 0; mask < 256; ++mask) {
        int low = mask & 0xF;
        int high = (mask >> 4) & 0xF;
        if (low == 0 || high == 0) continue;
        int pop = 0;
        for (int b = 0; b < 8; ++b) pop += (mask >> b) & 1;
        if (pop != 4) continue;
        ++g3_total_4sets;
        bool cov = false;
        for (int b = 0; b < 12; ++b) {
            if ((mask & g3_d_blocks[b]) == mask) {
                cov = true;
                break;
            }
        }
        if (!cov) g3_uncov_4sets.push_back(mask);
    }
    int g3_word_blks[6][2];
    int g3_wc = 0;
    for (int fp = 0; fp < 2; ++fp) {
        int oth = 1 - fp;
        for (int x = 1; x <= 3; ++x) {
            for (int eps = 0; eps < 2; ++eps) {
                int blk = (0xF << (4 * fp));
                for (int v = 0; v < 4; ++v) {
                    if (dot_f2(x, v) == eps) blk |= (1 << (4 * oth + v));
                }
                g3_word_blks[g3_wc][eps] = blk;
            }
            ++g3_wc;
        }
    }
    uint64_t g3_wcov[6] = {0};
    uint64_t g3_full = (uint64_t(1) << g3_uncov_4sets.size()) - 1;
    for (int w = 0; w < 6; ++w) {
        for (size_t i = 0; i < g3_uncov_4sets.size(); ++i) {
            int m = g3_uncov_4sets[i];
            if (((m & g3_word_blks[w][0]) == m) || ((m & g3_word_blks[w][1]) == m)) {
                g3_wcov[w] |= (uint64_t(1) << i);
            }
        }
    }
    int g3_size3_sols = 0;
    int g3_size4_sols = 0;
    for (int sm = 0; sm < 64; ++sm) {
        int bits = 0;
        uint64_t cov = 0;
        for (int w = 0; w < 6; ++w) {
            if ((sm >> w) & 1) {
                ++bits;
                cov |= g3_wcov[w];
            }
        }
        if (cov == g3_full) {
            if (bits == 3) ++g3_size3_sols;
            if (bits == 4) ++g3_size4_sols;
        }
    }
    const int g3_formula = 12; // (4-1)! / (4-2)! * 2^(4-2)
    bool ctrl_g3_rejected =
        (g3_total_4sets == 68 && g3_uncov_4sets.size() == 56 &&
         g3_size3_sols == 0 && g3_size4_sols != g3_formula);

    bool controls_rejected = ctrl_corrupt_rejected && ctrl_drop_rejected && ctrl_g3_rejected;

    bool claim_holds =
        (total_7sets == 2050048) &&
        (d_mismatch_count == 0) &&
        (word_equiv_mismatches == 0) &&
        (targets.size() == 1012) &&
        search_complete &&
        (found_size7 == 0) &&
        no_dup_found &&
        shift_all_valid_words &&
        (found_families.size() == 53760) &&
        (shift_families.size() == 53760) &&
        exact_set_match &&
        (sample_a_pts_missed == 0) &&
        (sample_b_pts_missed == 0);

    std::cout << "Point-level check (g=5, q=8): total_7sets=" << total_7sets
              << " uncovered_by_D=" << uncovered_7sets.size()
              << " D_mismatches=" << d_mismatch_count
              << " distinct_uncovered_normal_tuples=" << targets.size()
              << " word_equiv_mismatches=" << word_equiv_mismatches << "\n";
    std::cout << "Exhaustive search (g=5, q=8): size7_families=" << found_size7
              << " size8_caseA=" << found_case_a
              << " size8_caseB=" << found_case_b
              << " total_size8=" << found_families.size()
              << " distinct_shift_families=" << shift_families.size()
              << " exact_set_match=" << (exact_set_match ? "true" : "false") << "\n";
    std::cout << "Direct 7-subset check on sample shift families: caseA_missed="
              << sample_a_pts_missed << " caseB_missed=" << sample_b_pts_missed << "\n";
    std::cout << "Negative controls: corrupt_8word=(norm_missed=" << corrupt_norm_missed
              << ", pts_missed=" << corrupt_pts_missed << ")"
              << " drop_to_7word=(norm_missed=" << drop_norm_missed
              << ", pts_missed=" << drop_pts_missed << ")"
              << " shifted_g3_q4=(found=" << g3_size4_sols
              << ", formula=" << g3_formula << ")\n";

    std::string res_str = claim_holds ? "HOLDS" : "FAILS";
    std::string ctrl_str = controls_rejected ? "REJECTED" : "ACCEPTED";

    std::cout << "{\"result\": \"" << res_str
              << "\", \"checked\": \"g=5 q=8: all 2,050,048 7-subsets vs D, equivalence of 1,012 normal-space targets on all 1,372 words, nonexistence of <=7-word completing families, exhaustive enumeration of all 8-word completing families, exact set equality with all shift families, and direct 7-subset check on concrete shift families\""
              << ", \"not_checked\": \"general infinite parameters g>=4, g-1<=q<=3(g-1) beyond the named finite instance g=5 q=8\""
              << ", \"control\": \"" << ctrl_str
              << "\", \"numbers\": \"total_7sets=" << total_7sets
              << ", uncovered_by_D=" << uncovered_7sets.size()
              << ", normal_targets=" << targets.size()
              << ", size7_families=" << found_size7
              << ", size8_families=" << found_families.size()
              << " (caseA=" << found_case_a << ", caseB=" << found_case_b << ")"
              << ", shift_families=" << shift_families.size()
              << ", exact_set_match=" << (exact_set_match ? "true" : "false")
              << ", ctrl_corrupt_missed_pts=" << corrupt_pts_missed
              << ", ctrl_drop_missed_pts=" << drop_pts_missed
              << ", ctrl_g3_q4_families=" << g3_size4_sols << " vs formula=" << g3_formula
              << "\"}\n";
    return 0;
}
