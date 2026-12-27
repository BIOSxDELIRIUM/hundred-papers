#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>

namespace {

enum class PatternKind {
    PatTwoOneThree,
    PatTwoThreeOne,
    PatOneTwoThree
};

std::uint8_t popcnt_table[2048];

void init_popcnt_table() {
    popcnt_table[0] = 0;
    for (int mask = 1; mask < 2048; ++mask) {
        popcnt_table[mask] = static_cast<std::uint8_t>(
            popcnt_table[mask >> 1] + (mask & 1)
        );
    }
}

std::size_t factorial_u(int len) {
    std::size_t res = 1;
    for (int mult = 2; mult <= len; ++mult) {
        res *= static_cast<std::size_t>(mult);
    }
    return res;
}

std::size_t lehmer_rank(const int* perm, int len) {
    std::size_t rank = 0;
    std::uint32_t used_mask = 0;
    for (int pos = 0; pos < len; ++pos) {
        int val = perm[pos];
        int smaller_used = static_cast<int>(
            popcnt_table[used_mask & ((1u << val) - 1u)]
        );
        int digit = val - smaller_used;
        rank = rank * static_cast<std::size_t>(len - pos) + static_cast<std::size_t>(digit);
        used_mask |= (1u << val);
    }
    return rank;
}

// Raw consecutive-pattern-avoiding stack-sorting machine directly from Section 1.
void apply_stack_sort(const int* input_arr, int len, PatternKind pat,
                      int* output_arr, int& max_pops_seen) {
    int stk[16];
    int stk_sz = 0;
    int out_sz = 0;
    for (int idx = 0; idx < len; ++idx) {
        int incoming = input_arr[idx];
        int pops_here = 0;
        while (stk_sz >= 2) {
            int top_val = stk[stk_sz - 1];
            int below_val = stk[stk_sz - 2];
            bool triggers = false;
            if (pat == PatternKind::PatTwoOneThree) {
                // Top-to-bottom (incoming, top_val, below_val) has pattern 213: top_val < incoming < below_val.
                triggers = (top_val < incoming && incoming < below_val);
            } else if (pat == PatternKind::PatTwoThreeOne) {
                // Top-to-bottom (incoming, top_val, below_val) has pattern 231: below_val < incoming < top_val.
                triggers = (below_val < incoming && incoming < top_val);
            } else {
                // Corrupted control pattern 123: incoming < top_val < below_val.
                triggers = (incoming < top_val && top_val < below_val);
            }
            if (triggers) {
                output_arr[out_sz++] = stk[--stk_sz];
                ++pops_here;
            } else {
                break;
            }
        }
        if (pops_here > max_pops_seen) {
            max_pops_seen = pops_here;
        }
        stk[stk_sz++] = incoming;
    }
    while (stk_sz > 0) {
        output_arr[out_sz++] = stk[--stk_sz];
    }
}

std::vector<std::uint32_t> compute_fertility_table_u32(int len, PatternKind pat, int& max_pops_seen) {
    std::size_t total_perms = factorial_u(len);
    std::vector<std::uint32_t> counts(total_perms, 0);
    int cur_perm[16];
    int out_perm[16];
    std::iota(cur_perm, cur_perm + len, 0);
    max_pops_seen = 0;
    do {
        apply_stack_sort(cur_perm, len, pat, out_perm, max_pops_seen);
        std::size_t rk = lehmer_rank(out_perm, len);
        ++counts[rk];
    } while (std::next_permutation(cur_perm, cur_perm + len));
    return counts;
}

// Two-term recursion from Proposition 2 (evaluated by O(len^2) subarray DP).
std::uint64_t dp_fertility_word(const int* arr, int len) {
    if (len <= 2) {
        return 1ULL;
    }
    std::uint64_t dp_a[16][16] = {};
    std::uint64_t dp_b[16][16] = {};
    for (int left = 0; left + 1 < len; ++left) {
        dp_a[left][left + 1] = 0ULL;
        dp_b[left][left + 1] = 1ULL;
    }
    for (int sub_len = 3; sub_len <= len; ++sub_len) {
        for (int left = 0; left + sub_len <= len; ++left) {
            int right = left + sub_len - 1;
            int first_el = arr[left];
            int second_el = arr[left + 1];
            int q_el = arr[right - 2];
            int s_el = arr[right - 1];
            int r_el = arr[right];

            std::uint64_t cur_a = 0ULL;
            if (first_el < second_el && second_el < r_el) {
                cur_a += dp_a[left + 1][right];
            }
            if (first_el < s_el && s_el < r_el) {
                cur_a += dp_b[left + 1][right];
            }

            std::uint64_t cur_b = 0ULL;
            if (!(s_el < first_el && first_el < r_el)) {
                cur_b += dp_a[left][right - 1];
            }
            if (!(s_el < q_el && q_el < r_el)) {
                cur_b += dp_b[left][right - 1];
            }

            dp_a[left][right] = cur_a;
            dp_b[left][right] = cur_b;
        }
    }
    return dp_a[0][len - 1] + dp_b[0][len - 1];
}

bool is_increasing_slice(const int* arr, int len) {
    for (int idx = 0; idx + 1 < len; ++idx) {
        if (!(arr[idx] < arr[idx + 1])) {
            return false;
        }
    }
    return true;
}

bool is_inc_until_last_descent(const int* arr, int len) {
    if (len < 2) {
        return false;
    }
    for (int idx = 0; idx + 2 < len; ++idx) {
        if (!(arr[idx] < arr[idx + 1])) {
            return false;
        }
    }
    return arr[len - 2] > arr[len - 1];
}

bool is_in_class_X(const int* arr, int len) {
    if (len < 4) {
        return false;
    }
    for (int idx = 0; idx + 3 < len; ++idx) {
        if (!(arr[idx] < arr[idx + 1])) {
            return false;
        }
    }
    return arr[len - 4] < arr[len - 2] &&
           arr[len - 2] < arr[len - 1] &&
           arr[len - 1] < arr[len - 3];
}

bool is_in_class_Q(const int* arr, int len) {
    if (len < 5) {
        return false;
    }
    if (!(arr[0] < arr[1])) return false;
    if (!(arr[0] < arr[len - 2])) return false;
    if (!(arr[1] < arr[len - 1])) return false;
    if (!(arr[len - 2] < arr[len - 1])) return false;
    if (arr[len - 2] < arr[len - 3] && arr[len - 3] < arr[len - 1]) return false;
    return is_inc_until_last_descent(arr, len - 1) || is_in_class_X(arr, len - 1);
}

struct ClaimSpec {
    PatternKind first_pattern;
    PatternKind second_pattern;
    int threshold_n;
    std::uint32_t missing_val_at_nine;
    std::uint32_t missing_deficit_from_ten;
};

struct EvalSummary {
    bool all_ok = true;
    bool interval_ok = true;
    bool upper_bound_ok = true;
    bool symmetry_ok = true;
    bool nine_missing_ok = true;
    bool ten_greatest_missing_ok = true;
    bool one_pop_ok = true;
    std::vector<std::uint32_t> missing_at_nine;
    std::uint32_t largest_missing_at_ten = 0;
    std::vector<std::uint32_t> max_fert_by_len;
    std::string fail_reason;
    std::vector<std::uint32_t> saved_nine_counts;
    std::vector<std::uint32_t> saved_ten_counts;
    std::uint64_t recursion_mismatches = 0;
    std::uint64_t recursion_checked = 0;
};

EvalSummary evaluate_claim(const ClaimSpec& spec, bool run_deep_checks) {
    EvalSummary summary;
    for (int n_val = 3; n_val <= 10; ++n_val) {
        int max_pops_first = 0;
        int max_pops_second = 0;
        std::vector<std::uint32_t> counts_first =
            compute_fertility_table_u32(n_val, spec.first_pattern, max_pops_first);
        std::vector<std::uint32_t> counts_second =
            compute_fertility_table_u32(n_val, spec.second_pattern, max_pops_second);

        if (max_pops_first > 1 || max_pops_second > 1) {
            summary.one_pop_ok = false;
            if (summary.fail_reason.empty()) {
                summary.fail_reason = "more_than_one_pop_at_n=" + std::to_string(n_val);
            }
        }

        std::set<std::uint32_t> fert_set_first(counts_first.begin(), counts_first.end());
        std::set<std::uint32_t> fert_set_second(counts_second.begin(), counts_second.end());

        std::uint32_t max_f = *fert_set_first.rbegin();
        summary.max_fert_by_len.push_back(max_f);

        if (fert_set_first != fert_set_second) {
            summary.symmetry_ok = false;
            if (summary.fail_reason.empty()) {
                summary.fail_reason = "pattern_symmetry_mismatch_at_n=" + std::to_string(n_val);
            }
        }

        std::uint32_t limit_low = 1u << (n_val - 3);
        std::uint32_t limit_high = 1u << (n_val - 2);
        for (std::uint32_t fv : fert_set_first) {
            if (fv > limit_low && fv != limit_high) {
                summary.upper_bound_ok = false;
                if (summary.fail_reason.empty()) {
                    summary.fail_reason = "upper_bound_violated_at_n=" + std::to_string(n_val) +
                                          "_fert=" + std::to_string(fv);
                }
            }
        }
        for (std::uint32_t fv : fert_set_second) {
            if (fv > limit_low && fv != limit_high) {
                summary.upper_bound_ok = false;
                if (summary.fail_reason.empty()) {
                    summary.fail_reason = "upper_bound_violated_second_at_n=" + std::to_string(n_val) +
                                          "_fert=" + std::to_string(fv);
                }
            }
        }

        if (n_val <= spec.threshold_n) {
            for (std::uint32_t fv = 1; fv <= limit_low; ++fv) {
                if (fert_set_first.count(fv) == 0 || fert_set_second.count(fv) == 0) {
                    summary.interval_ok = false;
                    if (summary.fail_reason.empty()) {
                        summary.fail_reason = "missing_in_interval_at_n=" + std::to_string(n_val) +
                                              "_val=" + std::to_string(fv);
                    }
                    break;
                }
            }
        }

        if (n_val == 9) {
            for (std::uint32_t fv = 1; fv <= limit_low; ++fv) {
                if (fert_set_first.count(fv) == 0) {
                    summary.missing_at_nine.push_back(fv);
                }
            }
            if (fert_set_first.count(spec.missing_val_at_nine) != 0 ||
                fert_set_second.count(spec.missing_val_at_nine) != 0) {
                summary.nine_missing_ok = false;
                if (summary.fail_reason.empty()) {
                    summary.fail_reason = "expected_missing_present_at_n=9_val=" +
                                          std::to_string(spec.missing_val_at_nine);
                }
            }
        }

        if (n_val == 10) {
            std::uint32_t actual_largest_missing = 0;
            for (std::uint32_t fv = limit_low; fv >= 1; --fv) {
                if (fert_set_first.count(fv) == 0) {
                    actual_largest_missing = fv;
                    break;
                }
            }
            summary.largest_missing_at_ten = actual_largest_missing;

            std::uint32_t expected_miss_ten = limit_low - spec.missing_deficit_from_ten;
            bool ok_ten = (fert_set_first.count(expected_miss_ten) == 0 &&
                           fert_set_second.count(expected_miss_ten) == 0);
            for (std::uint32_t fv = expected_miss_ten + 1; fv <= limit_low; ++fv) {
                if (fert_set_first.count(fv) == 0 || fert_set_second.count(fv) == 0) {
                    ok_ten = false;
                }
            }
            if (!ok_ten) {
                summary.ten_greatest_missing_ok = false;
                if (summary.fail_reason.empty()) {
                    summary.fail_reason = "greatest_missing_mismatch_at_n=10_actual=" +
                                          std::to_string(actual_largest_missing);
                }
            }
        }

        if (run_deep_checks) {
            // Independently verify Proposition 2 recursion against raw stack-sorting counts on all of S_n.
            int perm_arr[16];
            std::iota(perm_arr, perm_arr + n_val, 0);
            std::size_t rk = 0;
            do {
                std::uint64_t rec_val = dp_fertility_word(perm_arr, n_val);
                if (rec_val != static_cast<std::uint64_t>(counts_first[rk])) {
                    ++summary.recursion_mismatches;
                }
                ++summary.recursion_checked;
                ++rk;
            } while (std::next_permutation(perm_arr, perm_arr + n_val));

            if (n_val == 9) {
                summary.saved_nine_counts = std::move(counts_first);
            } else if (n_val == 10) {
                summary.saved_ten_counts = std::move(counts_first);
            }
        }
    }

    summary.all_ok = summary.interval_ok && summary.upper_bound_ok &&
                     summary.symmetry_ok && summary.nine_missing_ok &&
                     summary.ten_greatest_missing_ok && summary.one_pop_ok &&
                     (summary.recursion_mismatches == 0);
    return summary;
}

struct PrunedReport {
    std::vector<std::size_t> sizes;
    std::vector<std::vector<int>> final_words;
};

PrunedReport build_pruned_sets(int deficit_d, int max_len) {
    PrunedReport rep;
    std::vector<std::vector<int>> cur_words = {{}};
    rep.sizes.push_back(cur_words.size());
    for (int next_len = 1; next_len <= max_len; ++next_len) {
        std::vector<std::vector<int>> next_words;
        std::uint64_t lhs = (1ULL << next_len);
        for (const auto& prev_word : cur_words) {
            for (int lead_val = 0; lead_val < next_len; ++lead_val) {
                std::vector<int> cand(next_len);
                cand[0] = lead_val;
                for (int idx = 0; idx < next_len - 1; ++idx) {
                    cand[idx + 1] = prev_word[idx] + (prev_word[idx] >= lead_val ? 1 : 0);
                }
                std::uint64_t fert = dp_fertility_word(cand.data(), next_len);
                if (lhs <= 8ULL * (fert + static_cast<std::uint64_t>(deficit_d))) {
                    next_words.push_back(std::move(cand));
                }
            }
        }
        cur_words = std::move(next_words);
        rep.sizes.push_back(cur_words.size());
    }
    rep.final_words = std::move(cur_words);
    return rep;
}

struct BaseCaseReport {
    bool ok = true;
    std::vector<std::size_t> sizes_d_nine;
    std::vector<std::size_t> sizes_d_five;
    std::array<std::uint32_t, 5> witness_ferts = {};
    bool witnesses_ok = true;
};

BaseCaseReport check_base_cases_and_witnesses(
    const std::vector<std::uint32_t>& counts_nine,
    const std::vector<std::uint32_t>& counts_ten
) {
    BaseCaseReport rep;

    PrunedReport pruned_nine = build_pruned_sets(9, 9);
    PrunedReport pruned_ten = build_pruned_sets(5, 10);
    rep.sizes_d_nine = pruned_nine.sizes;
    rep.sizes_d_five = pruned_ten.sizes;

    // Proposition 5(a): |S_9(5..9)| = 120, 720, 141, 48, 43 and none has fertility 55.
    const std::array<std::size_t, 5> expected_nine = {120, 720, 141, 48, 43};
    for (std::size_t offset = 0; offset < 5; ++offset) {
        if (pruned_nine.sizes[5 + offset] != expected_nine[offset]) {
            rep.ok = false;
        }
    }
    std::size_t exhaustive_nine_high = 0;
    for (std::uint32_t fv : counts_nine) {
        if (512ULL <= 8ULL * (static_cast<std::uint64_t>(fv) + 9ULL)) {
            ++exhaustive_nine_high;
        }
    }
    if (exhaustive_nine_high != pruned_nine.final_words.size()) {
        rep.ok = false;
    }
    for (const auto& word : pruned_nine.final_words) {
        std::uint32_t exact_f = counts_nine[lehmer_rank(word.data(), 9)];
        if (exact_f == 55u) {
            rep.ok = false;
        }
    }

    // Proposition 5(b): |S_5(5..10)| = 120, 96, 35, 28, 26, 25 and structural classification.
    const std::array<std::size_t, 6> expected_ten = {120, 96, 35, 28, 26, 25};
    for (std::size_t offset = 0; offset < 6; ++offset) {
        if (pruned_ten.sizes[5 + offset] != expected_ten[offset]) {
            rep.ok = false;
        }
    }
    std::size_t exhaustive_ten_high = 0;
    for (std::uint32_t fv : counts_ten) {
        if (1024ULL <= 8ULL * (static_cast<std::uint64_t>(fv) + 5ULL)) {
            ++exhaustive_ten_high;
        }
    }
    if (exhaustive_ten_high != pruned_ten.final_words.size()) {
        rep.ok = false;
    }
    for (const auto& word : pruned_ten.final_words) {
        std::uint32_t exact_f = counts_ten[lehmer_rank(word.data(), 10)];
        if (!is_increasing_slice(word.data(), 10)) {
            if (exact_f == 123u) {
                rep.ok = false;
            }
            bool classified = is_increasing_slice(word.data() + 1, 9) ||
                              is_increasing_slice(word.data(), 9) ||
                              is_in_class_Q(word.data(), 10);
            if (!classified) {
                rep.ok = false;
            }
        }
    }

    // Explicit Section 4 witnesses at n = 10 (converted from 1-based to 0-based).
    const std::array<std::array<int, 10>, 5> witnesses = {{
        {0, 1, 2, 3, 4, 5, 6, 9, 7, 8}, // w^(0), expected fertility 128, in Q
        {0, 1, 2, 3, 4, 5, 9, 6, 7, 8}, // w^(1), expected fertility 127, in Q
        {0, 1, 2, 3, 4, 6, 7, 9, 5, 8}, // w^(2), expected fertility 126, in Q
        {3, 0, 1, 2, 4, 5, 6, 7, 8, 9}, // h^(10), expected fertility 125, drop-first increasing
        {0, 1, 2, 3, 5, 6, 7, 9, 4, 8}  // w^(4), expected fertility 124, in Q
    }};
    const std::array<std::uint32_t, 5> expected_ferts = {128, 127, 126, 125, 124};
    for (std::size_t idx = 0; idx < 5; ++idx) {
        std::uint32_t exact_f = counts_ten[lehmer_rank(witnesses[idx].data(), 10)];
        rep.witness_ferts[idx] = exact_f;
        if (exact_f != expected_ferts[idx]) {
            rep.witnesses_ok = false;
        }
        if (idx != 3) {
            if (!is_in_class_Q(witnesses[idx].data(), 10)) {
                rep.witnesses_ok = false;
            }
        } else {
            if (!is_increasing_slice(witnesses[idx].data() + 1, 9)) {
                rep.witnesses_ok = false;
            }
        }
    }
    if (!rep.witnesses_ok) {
        rep.ok = false;
    }
    return rep;
}

struct ElevenReport {
    bool ok = true;
    std::uint32_t largest_missing = 0;
    std::uint32_t max_fert = 0;
    bool minus_six_absent = false;
};

ElevenReport check_length_eleven_exhaustive() {
    ElevenReport rep;
    const int len = 11;
    std::size_t total_perms = factorial_u(len);
    std::vector<std::uint16_t> counts(total_perms, 0);
    int cur_perm[16];
    int out_perm[16];
    std::iota(cur_perm, cur_perm + len, 0);
    int max_pops = 0;
    bool saturated = false;
    do {
        apply_stack_sort(cur_perm, len, PatternKind::PatTwoOneThree, out_perm, max_pops);
        std::size_t rk = lehmer_rank(out_perm, len);
        if (counts[rk] < 65535u) {
            ++counts[rk];
        } else {
            saturated = true;
        }
    } while (std::next_permutation(cur_perm, cur_perm + len));

    if (saturated || max_pops > 1) {
        rep.ok = false;
    }
    std::array<bool, 513> present = {};
    for (std::uint16_t fv : counts) {
        if (fv > rep.max_fert) {
            rep.max_fert = fv;
        }
        if (fv > 256u && fv != 512u) {
            rep.ok = false;
        }
        if (fv <= 512u) {
            present[fv] = true;
        }
    }
    for (std::uint32_t fv = 256u; fv >= 1u; --fv) {
        if (!present[fv]) {
            rep.largest_missing = fv;
            break;
        }
    }
    if (rep.largest_missing != 251u) {
        rep.ok = false;
    }
    for (std::uint32_t fv = 252u; fv <= 256u; ++fv) {
        if (!present[fv]) {
            rep.ok = false;
        }
    }
    rep.minus_six_absent = !present[250u];
    return rep;
}

template <typename Vec>
std::string join_vec(const Vec& vec, std::size_t start_idx = 0) {
    std::ostringstream oss;
    for (std::size_t idx = start_idx; idx < vec.size(); ++idx) {
        if (idx > start_idx) {
            oss << ",";
        }
        oss << vec[idx];
    }
    return oss.str();
}

} // namespace

int main() {
    init_popcnt_table();

    // 1. Primary claim verification from raw stack-sorting definitions on S_3..S_10.
    ClaimSpec true_spec{
        PatternKind::PatTwoOneThree,
        PatternKind::PatTwoThreeOne,
        8,
        55u,
        5u
    };
    EvalSummary main_summary = evaluate_claim(true_spec, true);

    // 2. Finite base-case checks (Proposition 5(a)-(b) and Section 4 witnesses).
    BaseCaseReport base_rep = check_base_cases_and_witnesses(
        main_summary.saved_nine_counts,
        main_summary.saved_ten_counts
    );

    // 3. Direct exhaustive check at n = 11 for sigma = 213.
    ElevenReport eleven_rep = check_length_eleven_exhaustive();

    // 4. Negative controls using the exact same evaluate_claim procedure.
    ClaimSpec ctrl_corrupt_pat{
        PatternKind::PatOneTwoThree,
        PatternKind::PatTwoThreeOne,
        8,
        55u,
        5u
    };
    EvalSummary ctrl_pat_summary = evaluate_claim(ctrl_corrupt_pat, false);

    ClaimSpec ctrl_shifted_thresh{
        PatternKind::PatTwoOneThree,
        PatternKind::PatTwoThreeOne,
        9,
        55u,
        5u
    };
    EvalSummary ctrl_thresh_summary = evaluate_claim(ctrl_shifted_thresh, false);

    ClaimSpec ctrl_shifted_vals{
        PatternKind::PatTwoOneThree,
        PatternKind::PatTwoThreeOne,
        8,
        54u,
        4u
    };
    EvalSummary ctrl_vals_summary = evaluate_claim(ctrl_shifted_vals, false);

    bool all_claims_hold = main_summary.all_ok && base_rep.ok && eleven_rep.ok;
    bool all_controls_rejected = (!ctrl_pat_summary.all_ok) &&
                                 (!ctrl_thresh_summary.all_ok) &&
                                 (!ctrl_vals_summary.all_ok);

    std::cout << "Main S_3..S_10 check ok=" << (main_summary.all_ok ? "true" : "false")
              << " recursion_checked=" << main_summary.recursion_checked
              << " recursion_mismatches=" << main_summary.recursion_mismatches << "\n";
    std::cout << "Base cases & witnesses ok=" << (base_rep.ok ? "true" : "false")
              << " S9(5..9)=[" << join_vec(base_rep.sizes_d_nine, 5) << "]"
              << " S5(5..10)=[" << join_vec(base_rep.sizes_d_five, 5) << "]\n";
    std::cout << "Exhaustive S_11 (213) ok=" << (eleven_rep.ok ? "true" : "false")
              << " largest_missing=" << eleven_rep.largest_missing
              << " max_fert=" << eleven_rep.max_fert
              << " 250_absent=" << (eleven_rep.minus_six_absent ? "true" : "false") << "\n";
    std::cout << "Negative controls: corrupt_pat_123="
              << (ctrl_pat_summary.all_ok ? "ACCEPTED" : "REJECTED")
              << " (" << ctrl_pat_summary.fail_reason << ")"
              << ", shifted_threshold_9="
              << (ctrl_thresh_summary.all_ok ? "ACCEPTED" : "REJECTED")
              << " (" << ctrl_thresh_summary.fail_reason << ")"
              << ", shifted_vals_54_and_4="
              << (ctrl_vals_summary.all_ok ? "ACCEPTED" : "REJECTED")
              << " (" << ctrl_vals_summary.fail_reason << ")\n";

    std::ostringstream nums_ss;
    nums_ss << "max_fert_3_to_10=[" << join_vec(main_summary.max_fert_by_len) << "]"
            << "; missing_in_1_to_64_at_n9=[" << join_vec(main_summary.missing_at_nine) << "]"
            << "; largest_missing_le_128_at_n10=" << main_summary.largest_missing_at_ten
            << "; largest_missing_le_256_at_n11=" << eleven_rep.largest_missing
            << "; n11_250_absent=" << (eleven_rep.minus_six_absent ? "true" : "false")
            << "; S9_sizes_5_to_9=[" << join_vec(base_rep.sizes_d_nine, 5) << "]"
            << "; S5_sizes_5_to_10=[" << join_vec(base_rep.sizes_d_five, 5) << "]"
            << "; witness_ferts_n10=[" << join_vec(base_rep.witness_ferts) << "]"
            << "; rec_mismatches=" << main_summary.recursion_mismatches
            << "/" << main_summary.recursion_checked;

    std::cout << "{\"result\": \"" << (all_claims_hold ? "HOLDS" : "FAILS")
              << "\", \"checked\": \"Exhaustive raw stack-sorting for SC_213 and SC_231 on S_3..S_10 (and SC_213 on S_11), full interval 1..2^(n-3) for 3<=n<=8, absence of 55 at n=9, upper bound <=2^(n-3) or =2^(n-2), greatest missing 2^(n-3)-5 at n=10,11, Proposition 2 recursion on all S_3..S_10, Proposition 5(a)-(b) pruned sets S_9(9) and S_5(10), and Section 4 witnesses\""
              << ", \"not_checked\": \"Analytical inductive step for all n >= 12 (and SC_231 at n=11, equal to SC_213 by complement symmetry)\""
              << ", \"control\": \"" << (all_controls_rejected ? "REJECTED" : "ACCEPTED")
              << "\", \"numbers\": \"" << nums_ss.str() << "\"}\n";

    return 0;
}
