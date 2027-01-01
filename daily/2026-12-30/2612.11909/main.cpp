// Independent exhaustive verification of the main finite claim in
// "Packing 15432 against deletions" (n = 11, pattern 15432).
// Compile with: g++ -O2 -std=c++20 verify.cpp -o verify

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

namespace {

static constexpr std::array<uint32_t, 12> FACT = {
    1u, 1u, 2u, 6u, 24u, 120u, 720u, 5040u, 40320u, 362880u, 3628800u, 39916800u
};

uint64_t binom_five(int n) {
    if (n < 5) return 0;
    uint64_t num = 1;
    for (int k = 0; k < 5; ++k) {
        num *= static_cast<uint64_t>(n - k);
    }
    return num / 120ULL;
}

std::array<uint8_t, 5> invert_pattern(const std::array<uint8_t, 5>& target) {
    std::array<uint8_t, 5> inv{};
    for (uint8_t pos = 0; pos < 5; ++pos) {
        inv[target[pos]] = pos;
    }
    return inv;
}

std::string perm_to_str(const std::vector<uint8_t>& perm) {
    static constexpr char DIGITS[] = "123456789AB";
    std::string out;
    out.reserve(perm.size());
    for (uint8_t val : perm) {
        out.push_back(DIGITS[val]);
    }
    return out;
}

std::vector<uint8_t> parse_perm(const std::string& text) {
    std::vector<uint8_t> out;
    out.reserve(text.size());
    for (char ch : text) {
        if (ch >= '1' && ch <= '9') {
            out.push_back(static_cast<uint8_t>(ch - '1'));
        } else if (ch == 'A') {
            out.push_back(9);
        } else if (ch == 'B') {
            out.push_back(10);
        } else {
            return {};
        }
    }
    return out;
}

bool is_valid_perm(const std::vector<uint8_t>& perm, size_t expected_len) {
    if (perm.size() != expected_len) return false;
    uint32_t seen_mask = 0;
    for (uint8_t val : perm) {
        if (val >= expected_len) return false;
        seen_mask |= (1u << val);
    }
    return seen_mask == ((1u << expected_len) - 1u);
}

struct DirectScores {
    int32_t c0;
    int32_t r1;
    int32_t r2;
};

int32_t count_occ_direct(const std::vector<uint8_t>& perm,
                         const std::array<uint8_t, 5>& inv_target,
                         int skipFirst,
                         int skipSecond) {
    int len = static_cast<int>(perm.size());
    int32_t total = 0;
    uint8_t picked[5];
    for (int ia = 0; ia < len; ++ia) {
        if (ia == skipFirst || ia == skipSecond) continue;
        picked[0] = perm[ia];
        for (int ib = ia + 1; ib < len; ++ib) {
            if (ib == skipFirst || ib == skipSecond) continue;
            picked[1] = perm[ib];
            for (int ic = ib + 1; ic < len; ++ic) {
                if (ic == skipFirst || ic == skipSecond) continue;
                picked[2] = perm[ic];
                for (int id = ic + 1; id < len; ++id) {
                    if (id == skipFirst || id == skipSecond) continue;
                    picked[3] = perm[id];
                    for (int ie = id + 1; ie < len; ++ie) {
                        if (ie == skipFirst || ie == skipSecond) continue;
                        picked[4] = perm[ie];
                        if (picked[inv_target[0]] < picked[inv_target[1]] &&
                            picked[inv_target[1]] < picked[inv_target[2]] &&
                            picked[inv_target[2]] < picked[inv_target[3]] &&
                            picked[inv_target[3]] < picked[inv_target[4]]) {
                            total++;
                        }
                    }
                }
            }
        }
    }
    return total;
}

DirectScores direct_eval(const std::vector<uint8_t>& perm,
                         const std::array<uint8_t, 5>& inv_target) {
    int len = static_cast<int>(perm.size());
    int32_t c0 = count_occ_direct(perm, inv_target, -1, -1);

    int32_t r1 = 0;
    if (len - 1 >= 5) {
        r1 = c0;
        for (int firstIdx = 0; firstIdx < len; ++firstIdx) {
            int32_t cur = count_occ_direct(perm, inv_target, firstIdx, -1);
            if (cur < r1) r1 = cur;
        }
    }

    int32_t r2 = 0;
    if (len - 2 >= 5) {
        r2 = c0;
        for (int firstIdx = 0; firstIdx < len; ++firstIdx) {
            for (int secondIdx = firstIdx + 1; secondIdx < len; ++secondIdx) {
                int32_t cur = count_occ_direct(perm, inv_target, firstIdx, secondIdx);
                if (cur < r2) r2 = cur;
            }
        }
    }
    return {c0, r1, r2};
}

struct LevelStats {
    int n = 0;
    int32_t best_m0 = -1;
    int32_t best_m1 = -1;
    int32_t best_m2 = -1;
    uint64_t count_m0 = 0;
    uint64_t count_m1 = 0;
    uint64_t count_m2 = 0;
    int32_t best_init_for_m2 = -1;
    uint64_t total_perms = 0;
    uint64_t total_occ = 0;
    uint64_t div_errors = 0;
    std::vector<std::vector<uint8_t>> witnesses_m0;
    std::vector<std::vector<uint8_t>> witnesses_m1;
    std::vector<std::vector<uint8_t>> witnesses_m2;
};

template <int N>
struct LevelRunner {
    const uint32_t* prev_arr;
    uint32_t* next_arr;
    LevelStats* stats;
    uint64_t out_idx;
    std::array<uint8_t, N> cur_perm;

    inline void record_perm(uint32_t sum_c,
                            uint32_t min_c,
                            uint32_t min_r,
                            uint8_t second_last,
                            uint8_t last_val) {
        constexpr uint32_t divisor = static_cast<uint32_t>(N - 5);
        if (sum_c % divisor != 0) {
            stats->div_errors++;
        }
        int32_t c0 = static_cast<int32_t>(sum_c / divisor);
        int32_t r1 = static_cast<int32_t>(min_c);
        int32_t r2 = static_cast<int32_t>(min_r);

        if (next_arr != nullptr) {
            next_arr[out_idx] =
                (static_cast<uint32_t>(c0) << 16) | static_cast<uint32_t>(r1);
        }
        out_idx++;

        stats->total_perms++;
        stats->total_occ += static_cast<uint64_t>(c0);

        if (c0 >= stats->best_m0) {
            cur_perm[N - 2] = second_last;
            cur_perm[N - 1] = last_val;
            if (c0 > stats->best_m0) {
                stats->best_m0 = c0;
                stats->count_m0 = 1;
                stats->witnesses_m0.clear();
                stats->witnesses_m0.emplace_back(cur_perm.begin(), cur_perm.end());
            } else {
                stats->count_m0++;
                if (stats->witnesses_m0.size() < 64) {
                    stats->witnesses_m0.emplace_back(cur_perm.begin(), cur_perm.end());
                }
            }
        }

        if (r1 >= stats->best_m1) {
            cur_perm[N - 2] = second_last;
            cur_perm[N - 1] = last_val;
            if (r1 > stats->best_m1) {
                stats->best_m1 = r1;
                stats->count_m1 = 1;
                stats->witnesses_m1.clear();
                stats->witnesses_m1.emplace_back(cur_perm.begin(), cur_perm.end());
            } else {
                stats->count_m1++;
                if (stats->witnesses_m1.size() < 64) {
                    stats->witnesses_m1.emplace_back(cur_perm.begin(), cur_perm.end());
                }
            }
        }

        if (r2 >= stats->best_m2) {
            cur_perm[N - 2] = second_last;
            cur_perm[N - 1] = last_val;
            if (r2 > stats->best_m2) {
                stats->best_m2 = r2;
                stats->count_m2 = 1;
                stats->best_init_for_m2 = c0;
                stats->witnesses_m2.clear();
                stats->witnesses_m2.emplace_back(cur_perm.begin(), cur_perm.end());
            } else {
                stats->count_m2++;
                if (c0 > stats->best_init_for_m2) {
                    stats->best_init_for_m2 = c0;
                }
                if (stats->witnesses_m2.size() < 64) {
                    stats->witnesses_m2.emplace_back(cur_perm.begin(), cur_perm.end());
                }
            }
        }
    }

    // DFS in exact lexicographic order maintaining val_card[u] = lexicographic
    // index in S_{N-1} of the standardized permutation obtained by deleting value u.
    void dfs(int depth, uint32_t avail_mask, const std::array<uint32_t, N>& val_card) {
        if (depth == N - 2) {
            uint32_t low = static_cast<uint32_t>(std::countr_zero(avail_mask));
            uint32_t high = static_cast<uint32_t>(std::countr_zero(avail_mask ^ (1u << low)));

            uint32_t sumA = 0, minCA = 0xFFFFu, minRA = 0xFFFFu;
            uint32_t sumB = 0, minCB = 0xFFFFu, minRB = 0xFFFFu;

            for (uint32_t u = 0; u < static_cast<uint32_t>(N); ++u) {
                uint32_t idxA = val_card[u];
                uint32_t entryA = prev_arr[idxA];
                uint32_t cA = entryA >> 16;
                uint32_t rA = entryA & 0xFFFFu;
                sumA += cA;
                if (cA < minCA) minCA = cA;
                if (rA < minRA) minRA = rA;

                uint32_t entryB = (u == low || u == high) ? entryA : prev_arr[idxA + 1];
                uint32_t cB = entryB >> 16;
                uint32_t rB = entryB & 0xFFFFu;
                sumB += cB;
                if (cB < minCB) minCB = cB;
                if (rB < minRB) minRB = rB;
            }

            record_perm(sumA, minCA, minRA, static_cast<uint8_t>(low), static_cast<uint8_t>(high));
            record_perm(sumB, minCB, minRB, static_cast<uint8_t>(high), static_cast<uint8_t>(low));
            return;
        }

        uint32_t weight_seen = FACT[N - 1 - depth];
        uint32_t weight_unseen = FACT[N - 2 - depth];
        uint32_t rem = avail_mask;
        uint32_t digit = 0;

        while (rem != 0) {
            uint32_t val = static_cast<uint32_t>(std::countr_zero(rem));
            rem &= (rem - 1);
            cur_perm[depth] = static_cast<uint8_t>(val);

            uint32_t add_seen = digit * weight_seen;
            uint32_t add_unseen_gt = digit * weight_unseen;
            uint32_t add_unseen_lt = (digit > 0) ? (digit - 1) * weight_unseen : 0;

            std::array<uint32_t, N> next_card;
            for (uint32_t u = 0; u < static_cast<uint32_t>(N); ++u) {
                if (u == val) {
                    next_card[u] = val_card[u];
                } else if ((avail_mask & (1u << u)) != 0) {
                    next_card[u] = val_card[u] + (u < val ? add_unseen_lt : add_unseen_gt);
                } else {
                    next_card[u] = val_card[u] + add_seen;
                }
            }

            dfs(depth + 1, avail_mask ^ (1u << val), next_card);
            digit++;
        }
    }
};

bool verify_small_level_direct(int n,
                               const std::vector<uint32_t>& encoded_arr,
                               const LevelStats& stats,
                               const std::array<uint8_t, 5>& inv_target) {
    if (encoded_arr.size() != FACT[n]) return false;
    std::vector<uint8_t> perm(static_cast<size_t>(n));
    for (int idx = 0; idx < n; ++idx) {
        perm[static_cast<size_t>(idx)] = static_cast<uint8_t>(idx);
    }

    int32_t dm0 = -1, dm1 = -1, dm2 = -1;
    uint64_t dc0 = 0, dc1 = 0, dc2 = 0;
    size_t lex_idx = 0;

    do {
        DirectScores ds = direct_eval(perm, inv_target);
        int32_t enc_c0 = static_cast<int32_t>(encoded_arr[lex_idx] >> 16);
        int32_t enc_r1 = static_cast<int32_t>(encoded_arr[lex_idx] & 0xFFFFu);
        if (ds.c0 != enc_c0 || ds.r1 != enc_r1) {
            return false;
        }
        if (ds.c0 > dm0) {
            dm0 = ds.c0;
            dc0 = 1;
        } else if (ds.c0 == dm0) {
            dc0++;
        }
        if (ds.r1 > dm1) {
            dm1 = ds.r1;
            dc1 = 1;
        } else if (ds.r1 == dm1) {
            dc1++;
        }
        if (ds.r2 > dm2) {
            dm2 = ds.r2;
            dc2 = 1;
        } else if (ds.r2 == dm2) {
            dc2++;
        }
        lex_idx++;
    } while (std::next_permutation(perm.begin(), perm.end()));

    return lex_idx == FACT[n] &&
           dm0 == stats.best_m0 && dc0 == stats.count_m0 &&
           dm1 == stats.best_m1 && dc1 == stats.count_m1 &&
           dm2 == stats.best_m2 && dc2 == stats.count_m2;
}

bool check_level_identities(const LevelStats& stats) {
    uint64_t expected_perms = FACT[stats.n];
    uint64_t expected_occ = (static_cast<uint64_t>(FACT[stats.n]) / 120ULL) * binom_five(stats.n);
    return stats.div_errors == 0 &&
           stats.total_perms == expected_perms &&
           stats.total_occ == expected_occ;
}

struct CensusResult {
    std::array<LevelStats, 12> levels;
    bool integrity_ok = true;
    bool direct_small_ok = true;
    bool direct_top_ok = true;
};

template <int N>
void execute_level(const std::vector<uint32_t>& prev_buf,
                   std::vector<uint32_t>* next_buf,
                   LevelStats& out_stats) {
    out_stats = LevelStats{};
    out_stats.n = N;
    if (next_buf != nullptr) {
        next_buf->assign(FACT[N], 0u);
    }
    LevelRunner<N> runner{};
    runner.prev_arr = prev_buf.data();
    runner.next_arr = (next_buf != nullptr) ? next_buf->data() : nullptr;
    runner.stats = &out_stats;
    runner.out_idx = 0;

    std::array<uint32_t, N> init_card{};
    runner.dfs(0, (1u << N) - 1u, init_card);
}

CensusResult run_census(const std::array<uint8_t, 5>& target, bool verbose) {
    CensusResult res{};
    auto inv_target = invert_pattern(target);

    // Base level n = 5 directly from definition
    std::vector<uint32_t> buf_prev(FACT[5], 0u);
    LevelStats& s5 = res.levels[5];
    s5.n = 5;
    std::vector<uint8_t> perm5 = {0, 1, 2, 3, 4};
    size_t idx5 = 0;
    do {
        int32_t c0 = (perm5[0] == target[0] && perm5[1] == target[1] &&
                      perm5[2] == target[2] && perm5[3] == target[3] &&
                      perm5[4] == target[4]) ? 1 : 0;
        buf_prev[idx5++] = static_cast<uint32_t>(c0) << 16;
        s5.total_perms++;
        s5.total_occ += static_cast<uint64_t>(c0);
        if (c0 > s5.best_m0) {
            s5.best_m0 = c0;
            s5.count_m0 = 1;
            s5.witnesses_m0.assign(1, perm5);
        } else if (c0 == s5.best_m0) {
            s5.count_m0++;
            if (s5.witnesses_m0.size() < 64) s5.witnesses_m0.push_back(perm5);
        }
        if (0 > s5.best_m1) {
            s5.best_m1 = 0;
            s5.count_m1 = 1;
            s5.witnesses_m1.assign(1, perm5);
        } else {
            s5.count_m1++;
            if (s5.witnesses_m1.size() < 64) s5.witnesses_m1.push_back(perm5);
        }
        if (0 > s5.best_m2) {
            s5.best_m2 = 0;
            s5.count_m2 = 1;
            s5.best_init_for_m2 = c0;
            s5.witnesses_m2.assign(1, perm5);
        } else {
            s5.count_m2++;
            if (c0 > s5.best_init_for_m2) s5.best_init_for_m2 = c0;
            if (s5.witnesses_m2.size() < 64) s5.witnesses_m2.push_back(perm5);
        }
    } while (std::next_permutation(perm5.begin(), perm5.end()));

    if (!check_level_identities(s5)) res.integrity_ok = false;
    if (!verify_small_level_direct(5, buf_prev, s5, inv_target)) res.direct_small_ok = false;

    std::vector<uint32_t> buf_next;

    execute_level<6>(buf_prev, &buf_next, res.levels[6]);
    if (!check_level_identities(res.levels[6])) res.integrity_ok = false;
    if (!verify_small_level_direct(6, buf_next, res.levels[6], inv_target)) res.direct_small_ok = false;
    buf_prev.swap(buf_next);

    execute_level<7>(buf_prev, &buf_next, res.levels[7]);
    if (!check_level_identities(res.levels[7])) res.integrity_ok = false;
    if (!verify_small_level_direct(7, buf_next, res.levels[7], inv_target)) res.direct_small_ok = false;
    buf_prev.swap(buf_next);

    execute_level<8>(buf_prev, &buf_next, res.levels[8]);
    if (!check_level_identities(res.levels[8])) res.integrity_ok = false;
    buf_prev.swap(buf_next);

    execute_level<9>(buf_prev, &buf_next, res.levels[9]);
    if (!check_level_identities(res.levels[9])) res.integrity_ok = false;
    buf_prev.swap(buf_next);

    execute_level<10>(buf_prev, &buf_next, res.levels[10]);
    if (!check_level_identities(res.levels[10])) res.integrity_ok = false;
    buf_prev.swap(buf_next);

    execute_level<11>(buf_prev, nullptr, res.levels[11]);
    if (!check_level_identities(res.levels[11])) res.integrity_ok = false;

    // Cross-check every recorded optimal witness at n = 11 directly from the 5-tuple definition.
    const LevelStats& top = res.levels[11];
    for (const auto& w : top.witnesses_m0) {
        DirectScores ds = direct_eval(w, inv_target);
        if (ds.c0 != top.best_m0) res.direct_top_ok = false;
    }
    for (const auto& w : top.witnesses_m1) {
        DirectScores ds = direct_eval(w, inv_target);
        if (ds.r1 != top.best_m1) res.direct_top_ok = false;
    }
    for (const auto& w : top.witnesses_m2) {
        DirectScores ds = direct_eval(w, inv_target);
        if (ds.r2 != top.best_m2) res.direct_top_ok = false;
    }

    if (!res.direct_small_ok || !res.direct_top_ok) {
        res.integrity_ok = false;
    }

    if (verbose) {
        for (int n = 5; n <= 11; ++n) {
            const LevelStats& st = res.levels[n];
            std::cout << "n=" << n
                      << " M0=" << st.best_m0 << " (cnt=" << st.count_m0 << ")"
                      << " M1=" << st.best_m1 << " (cnt=" << st.count_m1 << ")"
                      << " M2=" << st.best_m2 << " (cnt=" << st.count_m2 << ")"
                      << " total_occ=" << st.total_occ << "\n";
        }
    }

    return res;
}

struct ClaimSpec {
    int32_t m0;
    int32_t m1;
    int32_t m2;
    uint64_t count_m2;
    int32_t best_init_for_m2;
    std::string witness;
};

bool verify_claim(const CensusResult& census,
                  const ClaimSpec& claim,
                  const std::array<uint8_t, 5>& inv_target) {
    if (!census.integrity_ok) return false;
    const LevelStats& top = census.levels[11];

    if (top.best_m0 != claim.m0) return false;
    if (top.best_m1 != claim.m1) return false;
    if (top.best_m2 != claim.m2) return false;
    if (top.count_m2 != claim.count_m2) return false;
    if (top.best_init_for_m2 != claim.best_init_for_m2) return false;

    std::vector<uint8_t> witness_perm = parse_perm(claim.witness);
    if (!is_valid_perm(witness_perm, 11)) return false;

    DirectScores ds = direct_eval(witness_perm, inv_target);
    if (ds.c0 != claim.best_init_for_m2 || ds.r2 != claim.m2) return false;

    if (top.witnesses_m2.size() == top.count_m2) {
        if (std::find(top.witnesses_m2.begin(), top.witnesses_m2.end(), witness_perm) ==
            top.witnesses_m2.end()) {
            return false;
        }
    }
    return true;
}

}  // namespace

int main() {
    // Pattern 15432 in 0-based ranks: {0, 4, 3, 2, 1}
    const std::array<uint8_t, 5> target_main = {0, 4, 3, 2, 1};
    const std::array<uint8_t, 5> inv_main = invert_pattern(target_main);

    std::cout << "Running exhaustive census for pattern 15432 (n=5..11)...\n";
    CensusResult census_main = run_census(target_main, true);

    const ClaimSpec claim_main{252, 126, 45, 6, 210, "123BA987654"};
    bool main_ok = verify_claim(census_main, claim_main, inv_main);

    std::vector<uint8_t> main_witness_perm = parse_perm(claim_main.witness);
    DirectScores main_witness_scores = direct_eval(main_witness_perm, inv_main);

    // Negative Control A: shifted M_2 bound (45 -> 46) checked with the exact same verifier.
    const ClaimSpec claim_shifted{252, 126, 46, 6, 210, "123BA987654"};
    bool ctrl_shifted_accepted = verify_claim(census_main, claim_shifted, inv_main);

    // Negative Control B: corrupted witness (swap last two entries: 123BA987645).
    const ClaimSpec claim_corrupt_witness{252, 126, 45, 6, 210, "123BA987645"};
    bool ctrl_witness_accepted = verify_claim(census_main, claim_corrupt_witness, inv_main);
    DirectScores corrupt_witness_scores =
        direct_eval(parse_perm(claim_corrupt_witness.witness), inv_main);

    // Negative Control C: corrupted target pattern 12345 run through the full n=5..11 census
    // and checked against the paper's claim (also verifies exact theoretical values 462,252,126).
    const std::array<uint8_t, 5> target_ctrl = {0, 1, 2, 3, 4};
    const std::array<uint8_t, 5> inv_ctrl = invert_pattern(target_ctrl);
    std::cout << "Running negative-control exhaustive census for pattern 12345 (n=5..11)...\n";
    CensusResult census_ctrl = run_census(target_ctrl, false);
    bool ctrl_pattern_accepted = verify_claim(census_ctrl, claim_main, inv_ctrl);

    const LevelStats& ctrl_top = census_ctrl.levels[11];
    bool ctrl_engine_analytic_ok =
        census_ctrl.integrity_ok &&
        ctrl_top.best_m0 == 462 && ctrl_top.count_m0 == 1 &&
        ctrl_top.best_m1 == 252 && ctrl_top.count_m1 == 1 &&
        ctrl_top.best_m2 == 126 && ctrl_top.count_m2 == 1;

    bool controls_rejected =
        (!ctrl_shifted_accepted) && (!ctrl_witness_accepted) && (!ctrl_pattern_accepted);

    const LevelStats& top = census_main.levels[11];
    std::cout << "Direct check on witness 123BA987654: C=" << main_witness_scores.c0
              << " R1=" << main_witness_scores.r1 << " R2=" << main_witness_scores.r2 << "\n";
    std::cout << "Direct check on corrupted witness 123BA987645: C=" << corrupt_witness_scores.c0
              << " R1=" << corrupt_witness_scores.r1 << " R2=" << corrupt_witness_scores.r2 << "\n";
    std::cout << "Control 12345 census at n=11: M0=" << ctrl_top.best_m0
              << " M1=" << ctrl_top.best_m1 << " M2=" << ctrl_top.best_m2
              << " analytic_ok=" << (ctrl_engine_analytic_ok ? "true" : "false") << "\n";

    std::string result_str = (main_ok && ctrl_engine_analytic_ok) ? "HOLDS" : "FAILS";
    std::string control_str = controls_rejected ? "REJECTED" : "ACCEPTED";

    std::string numbers =
        "n11(15432): M0=" + std::to_string(top.best_m0) +
        " (cnt=" + std::to_string(top.count_m0) + "), M1=" + std::to_string(top.best_m1) +
        " (cnt=" + std::to_string(top.count_m1) + "), M2=" + std::to_string(top.best_m2) +
        " (cnt=" + std::to_string(top.count_m2) + "), best_init_for_M2=" +
        std::to_string(top.best_init_for_m2) + ", total_occ=" + std::to_string(top.total_occ) +
        ", witness_123BA987654=(" + std::to_string(main_witness_scores.c0) + "," +
        std::to_string(main_witness_scores.r1) + "," + std::to_string(main_witness_scores.r2) +
        "), corrupt_123BA987645=(" + std::to_string(corrupt_witness_scores.c0) + "," +
        std::to_string(corrupt_witness_scores.r1) + "," + std::to_string(corrupt_witness_scores.r2) +
        "), ctrl_12345=(" + std::to_string(ctrl_top.best_m0) + "," +
        std::to_string(ctrl_top.best_m1) + "," + std::to_string(ctrl_top.best_m2) + ")";

    std::cout << "{\"result\": \"" << result_str
              << "\", \"checked\": \"Exhaustive enumeration of all 11! = 39916800 permutations (via n=5..11) for pattern 15432 computing exact (M0, M1, M2), multiplicities, best initial count among M2-optima, witness 123BA987654 by direct 5-tuple evaluation, global occurrence identities, and exhaustive direct cross-checks for n=5..7\", "
              << "\"not_checked\": \"Constrained tradeoff tables by initial count, max position, and descent count; block-scale polynomials for arbitrary block size m; asymptotic density bounds\", "
              << "\"control\": \"" << control_str
              << "\", \"numbers\": \"" << numbers << "\"}\n";
    return 0;
}
