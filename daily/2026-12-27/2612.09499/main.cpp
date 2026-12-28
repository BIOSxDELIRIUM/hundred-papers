#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

struct FiniteField {
    int order = 0;
    std::vector<std::vector<int>> add;
    std::vector<std::vector<int>> sub;
    std::vector<std::vector<int>> mul;
};

FiniteField make_gf8() {
    FiniteField field;
    field.order = 8;
    field.add.assign(8, std::vector<int>(8, 0));
    field.sub.assign(8, std::vector<int>(8, 0));
    field.mul.assign(8, std::vector<int>(8, 0));
    for (int lhs = 0; lhs < 8; ++lhs) {
        for (int rhs = 0; rhs < 8; ++rhs) {
            field.add[lhs][rhs] = lhs ^ rhs;
            field.sub[lhs][rhs] = lhs ^ rhs;
            int prod = 0;
            for (int bit = 0; bit < 3; ++bit) {
                if (rhs & (1 << bit)) prod ^= (lhs << bit);
            }
            // Reduce modulo t^3 + t + 1 (binary 1011 = 11)
            if (prod & 16) prod ^= 22;
            if (prod & 8)  prod ^= 11;
            field.mul[lhs][rhs] = prod;
        }
    }
    return field;
}

FiniteField make_gf9() {
    FiniteField field;
    field.order = 9;
    field.add.assign(9, std::vector<int>(9, 0));
    field.sub.assign(9, std::vector<int>(9, 0));
    field.mul.assign(9, std::vector<int>(9, 0));
    // Elements represented as high * t + low in F_3[t]/(t^2 + 1), id = 3*high + low
    for (int lhs = 0; lhs < 9; ++lhs) {
        int lh = lhs / 3, ll = lhs % 3;
        for (int rhs = 0; rhs < 9; ++rhs) {
            int rh = rhs / 3, rl = rhs % 3;
            field.add[lhs][rhs] = ((lh + rh) % 3) * 3 + ((ll + rl) % 3);
            field.sub[lhs][rhs] = ((lh - rh + 3) % 3) * 3 + ((ll - rl + 3) % 3);
            int ph = (lh * rl + ll * rh) % 3;
            int pl = (ll * rl - lh * rh + 9) % 3;
            field.mul[lhs][rhs] = ph * 3 + pl;
        }
    }
    return field;
}

bool verify_field_axioms(const FiniteField& field) {
    int ord = field.order;
    if (ord < 2) return false;
    for (int a = 0; a < ord; ++a) {
        if (field.add[a][0] != a || field.mul[a][1] != a || field.mul[a][0] != 0) return false;
        int inv_count = 0;
        for (int b = 0; b < ord; ++b) {
            if (field.add[a][b] < 0 || field.add[a][b] >= ord) return false;
            if (field.sub[a][b] < 0 || field.sub[a][b] >= ord) return false;
            if (field.mul[a][b] < 0 || field.mul[a][b] >= ord) return false;
            if (field.add[a][b] != field.add[b][a]) return false;
            if (field.mul[a][b] != field.mul[b][a]) return false;
            if (field.add[b][field.sub[a][b]] != a) return false;
            if (a != 0 && field.mul[a][b] == 1) ++inv_count;
            for (int c = 0; c < ord; ++c) {
                if (field.add[field.add[a][b]][c] != field.add[a][field.add[b][c]]) return false;
                if (field.mul[field.mul[a][b]][c] != field.mul[a][field.mul[b][c]]) return false;
                if (field.mul[a][field.add[b][c]] != field.add[field.mul[a][b]][field.mul[a][c]]) return false;
            }
        }
        if (a != 0 && inv_count != 1) return false;
    }
    return true;
}

std::vector<std::vector<std::vector<int>>> build_affine_page_strategy(
    const FiniteField& field, const std::vector<int>& multipliers) {
    int num_pages = static_cast<int>(multipliers.size());
    int ord = field.order;
    std::vector<std::vector<std::vector<int>>> table(
        num_pages, std::vector<std::vector<int>>(ord, std::vector<int>(ord, 0)));
    for (int idx = 0; idx < num_pages; ++idx) {
        int lam = multipliers[idx];
        for (int sx = 0; sx < ord; ++sx) {
            for (int sy = 0; sy < ord; ++sy) {
                int diff = field.sub[sy][sx];
                table[idx][sx][sy] = field.add[sx][field.mul[lam][diff]];
            }
        }
    }
    return table;
}

long long int_pow(long long base, int exp) {
    long long res = 1;
    for (int i = 0; i < exp; ++i) res *= base;
    return res;
}

struct StrategyCheckResult {
    bool wins_all = false;
    bool methods_agree = true;
    bool count_exact = false;
    long long total_vectors = 0;
    long long total_proper_colorings = 0;
    long long failing_vectors = 0;
    int max_surviving = 0;
    int first_fail_surviving = 0;
};

StrategyCheckResult check_book_two_strategy(
    int num_pages, int palette_size,
    const std::vector<std::vector<std::vector<int>>>& page_guess) {
    StrategyCheckResult res;
    std::vector<int> colors(num_pages, 0);
    int surv_x[100];
    int surv_y[100];
    int match_slot[32];
    int spine_one[16];
    int spine_two[16];
    int adj[32][16];
    int deg[32];
    int bfs_queue[32];

    while (true) {
        ++res.total_vectors;
        unsigned int used_mask = 0;
        for (int idx = 0; idx < num_pages; ++idx) {
            used_mask |= (1u << colors[idx]);
        }

        int num_surv = 0;
        for (int sx = 0; sx < palette_size; ++sx) {
            if (used_mask & (1u << sx)) continue;
            for (int sy = 0; sy < palette_size; ++sy) {
                if (sy == sx || (used_mask & (1u << sy))) continue;
                ++res.total_proper_colorings;
                bool page_hit = false;
                for (int idx = 0; idx < num_pages; ++idx) {
                    if (page_guess[idx][sx][sy] == colors[idx]) {
                        page_hit = true;
                        break;
                    }
                }
                if (!page_hit) {
                    surv_x[num_surv] = sx;
                    surv_y[num_surv] = sy;
                    ++num_surv;
                }
            }
        }
        if (num_surv > res.max_surviving) res.max_surviving = num_surv;

        // Method 1: Augmenting-path matching into 2*palette_size visible slots
        int total_slots = 2 * palette_size;
        for (int s = 0; s < total_slots; ++s) match_slot[s] = -1;

        auto dfs_match = [&](auto&& self, int edge_idx, unsigned int& visited_slots) -> bool {
            int slot_choices[2] = { surv_y[edge_idx], palette_size + surv_x[edge_idx] };
            for (int side = 0; side < 2; ++side) {
                int slot = slot_choices[side];
                if (visited_slots & (1u << slot)) continue;
                visited_slots |= (1u << slot);
                if (match_slot[slot] == -1 || self(self, match_slot[slot], visited_slots)) {
                    match_slot[slot] = edge_idx;
                    return true;
                }
            }
            return false;
        };

        bool matched_all = true;
        for (int e = 0; e < num_surv; ++e) {
            unsigned int visited_slots = 0;
            if (!dfs_match(dfs_match, e, visited_slots)) {
                matched_all = false;
                break;
            }
        }

        // Direct game-definition check using explicit spine guess functions
        if (matched_all) {
            for (int c = 0; c < palette_size; ++c) {
                spine_one[c] = 0;
                spine_two[c] = 0;
            }
            for (int sy = 0; sy < palette_size; ++sy) {
                if (match_slot[sy] != -1) {
                    spine_one[sy] = surv_x[match_slot[sy]];
                }
            }
            for (int sx = 0; sx < palette_size; ++sx) {
                if (match_slot[palette_size + sx] != -1) {
                    spine_two[sx] = surv_y[match_slot[palette_size + sx]];
                }
            }
            for (int sx = 0; sx < palette_size; ++sx) {
                if (used_mask & (1u << sx)) continue;
                for (int sy = 0; sy < palette_size; ++sy) {
                    if (sy == sx || (used_mask & (1u << sy))) continue;
                    bool won = (spine_one[sy] == sx) || (spine_two[sx] == sy);
                    if (!won) {
                        for (int idx = 0; idx < num_pages; ++idx) {
                            if (page_guess[idx][sx][sy] == colors[idx]) {
                                won = true;
                                break;
                            }
                        }
                    }
                    if (!won) {
                        matched_all = false;
                        res.methods_agree = false;
                    }
                }
            }
        }

        // Method 2: Independent bipartite connected-component edge/vertex check
        for (int v = 0; v < total_slots; ++v) deg[v] = 0;
        for (int e = 0; e < num_surv; ++e) {
            int left_v = surv_y[e];
            int right_v = palette_size + surv_x[e];
            adj[left_v][deg[left_v]++] = right_v;
            adj[right_v][deg[right_v]++] = left_v;
        }
        unsigned int visited_v = 0;
        bool comp_ok = true;
        for (int start = 0; start < total_slots; ++start) {
            if (deg[start] == 0 || (visited_v & (1u << start))) continue;
            int head = 0, tail = 0;
            bfs_queue[tail++] = start;
            visited_v |= (1u << start);
            int comp_verts = 0;
            int comp_deg_sum = 0;
            while (head < tail) {
                int cur = bfs_queue[head++];
                ++comp_verts;
                comp_deg_sum += deg[cur];
                for (int k = 0; k < deg[cur]; ++k) {
                    int nxt = adj[cur][k];
                    if (!(visited_v & (1u << nxt))) {
                        visited_v |= (1u << nxt);
                        bfs_queue[tail++] = nxt;
                    }
                }
            }
            if (comp_deg_sum / 2 > comp_verts) {
                comp_ok = false;
                break;
            }
        }

        if (matched_all != comp_ok) res.methods_agree = false;
        if (!matched_all) {
            if (res.failing_vectors == 0) res.first_fail_surviving = num_surv;
            ++res.failing_vectors;
        }

        // Advance odometer
        int pos = num_pages - 1;
        while (pos >= 0) {
            ++colors[pos];
            if (colors[pos] < palette_size) break;
            colors[pos] = 0;
            --pos;
        }
        if (pos < 0) break;
    }

    long long expected_vectors = int_pow(palette_size, num_pages);
    long long expected_proper =
        static_cast<long long>(palette_size) * (palette_size - 1) * int_pow(palette_size - 2, num_pages);
    res.count_exact = (res.total_vectors == expected_vectors) &&
                      (res.total_proper_colorings == expected_proper);
    res.wins_all = (res.failing_vectors == 0) && res.methods_agree && res.count_exact;
    return res;
}

void gen_partitions(int rem, int max_part, int max_len,
                    std::vector<int>& cur,
                    std::vector<std::vector<int>>& out) {
    if (rem == 0) {
        out.push_back(cur);
        return;
    }
    if (static_cast<int>(cur.size()) == max_len) return;
    int limit = std::min(rem, max_part);
    for (int part = limit; part >= 1; --part) {
        cur.push_back(part);
        gen_partitions(rem - part, part, max_len, cur, out);
        cur.pop_back();
    }
}

struct UpperBoundResult {
    bool refuted = false;
    bool formula_matched = true;
    int best_block_a = 0;
    int best_block_b = 0;
    long long best_min_total = 0;
    long long best_num_splits = 1;
    long long threshold_rhs = 0;
    int num_profiles = 0;
};

UpperBoundResult check_upper_bound_refutation(int num_pages, int palette_size) {
    UpperBoundResult res;
    int avail = palette_size - 2;

    // Enumerate all canonical page-guess profiles (invalid_count, color_partition)
    std::vector<std::vector<int>> profiles;
    for (int num_invalid = 0; num_invalid <= num_pages; ++num_invalid) {
        std::vector<std::vector<int>> parts_list;
        std::vector<int> cur;
        gen_partitions(num_pages - num_invalid, num_pages - num_invalid, avail, cur, parts_list);
        for (const auto& parts : parts_list) {
            std::vector<int> guess_vec;
            guess_vec.reserve(num_pages);
            for (int i = 0; i < num_invalid; ++i) guess_vec.push_back(-1);
            for (int c = 0; c < static_cast<int>(parts.size()); ++c) {
                for (int rep = 0; rep < parts[c]; ++rep) guess_vec.push_back(c);
            }
            profiles.push_back(std::move(guess_vec));
        }
    }
    res.num_profiles = static_cast<int>(profiles.size());

    bool has_best = false;
    unsigned int total_masks = 1u << num_pages;
    for (int block_a = 1; block_a <= num_pages / 2; ++block_a) {
        int block_b = num_pages - block_a;
        std::vector<unsigned int> splits;
        for (unsigned int mask = 0; mask < total_masks; ++mask) {
            if (std::popcount(mask) == block_a) splits.push_back(mask);
        }
        long long num_splits = static_cast<long long>(splits.size());
        long long min_total = -1;

        for (const auto& guess_vec : profiles) {
            long long total_missed = 0;
            for (unsigned int mask : splits) {
                unsigned int hit_a = 0;
                unsigned int hit_b = 0;
                for (int idx = 0; idx < num_pages; ++idx) {
                    int gcol = guess_vec[idx];
                    if (gcol < 0) continue;
                    if (mask & (1u << idx)) hit_a |= (1u << gcol);
                    else hit_b |= (1u << gcol);
                }
                int missed_pairs = 0;
                for (int ca = 0; ca < avail; ++ca) {
                    if (hit_a & (1u << ca)) continue;
                    for (int cb = 0; cb < avail; ++cb) {
                        if (cb == ca) continue;
                        if (hit_b & (1u << cb)) continue;
                        ++missed_pairs;
                    }
                }
                int miss_a = avail - std::popcount(hit_a);
                int miss_b = avail - std::popcount(hit_b);
                int miss_both = avail - std::popcount(hit_a | hit_b);
                if (missed_pairs != miss_a * miss_b - miss_both) {
                    res.formula_matched = false;
                }
                total_missed += missed_pairs;
            }
            if (min_total < 0 || total_missed < min_total) {
                min_total = total_missed;
            }
        }

        if (!has_best || min_total * res.best_num_splits > res.best_min_total * num_splits) {
            has_best = true;
            res.best_block_a = block_a;
            res.best_block_b = block_b;
            res.best_min_total = min_total;
            res.best_num_splits = num_splits;
            res.threshold_rhs = 2LL * avail * num_splits;
        }
    }

    res.refuted = res.formula_matched && has_best && (res.best_min_total > res.threshold_rhs);
    return res;
}

std::string format_ratio(long long num, long long den) {
    long long div = std::gcd(num < 0 ? -num : num, den < 0 ? -den : den);
    num /= div;
    den /= div;
    std::ostringstream oss;
    if (den == 1) oss << num;
    else oss << num << "/" << den;
    return oss.str();
}

int main() {
    FiniteField gf8 = make_gf8();
    FiniteField gf9 = make_gf9();
    bool fields_ok = verify_field_axioms(gf8) && verify_field_axioms(gf9);
    std::cout << "Field axioms (GF(8) and GF(9)): " << (fields_ok ? "OK" : "FAIL") << "\n";

    // Part 1: Verify the four upper bounds disproving Zhai's conjecture for n = 6, 7, 8, 9
    struct UpperCase {
        int num_pages;
        int palette_size;
        int paper_u;
        int paper_v;
        long long paper_margin_num;
        long long paper_margin_den;
        long long paper_d;
        long long paper_two_m;
    };
    const std::array<UpperCase, 4> upper_cases = {{
        {6,  9, 3, 3, 3, 5, 15, 14},
        {7, 10, 3, 4, 5, 7, 19, 16},
        {8, 11, 4, 4, 8, 7, 24, 18},
        {9, 11, 4, 5, 7, 9, 20, 18},
    }};

    bool all_upper_ok = true;
    std::ostringstream num_summary;
    for (const auto& uc : upper_cases) {
        UpperBoundResult ub = check_upper_bound_refutation(uc.num_pages, uc.palette_size);
        long long avail = uc.palette_size - 2;
        long long rho_num = uc.paper_u * (uc.paper_u - 1) + uc.paper_v * (uc.paper_v - 1);
        long long rho_den = uc.num_pages * (uc.num_pages - 1);
        long long margin_num = (avail - uc.paper_v) * rho_num - rho_den;
        long long div = std::gcd(margin_num < 0 ? -margin_num : margin_num, rho_den);
        margin_num /= div;
        long long margin_den = rho_den / div;
        long long calc_d = (avail - uc.paper_u) * (avail - uc.paper_v) - (avail - uc.num_pages);
        long long calc_two_m = 2 * avail;

        bool table_match = (ub.best_block_a == uc.paper_u) &&
                           (ub.best_block_b == uc.paper_v) &&
                           (margin_num == uc.paper_margin_num) &&
                           (margin_den == uc.paper_margin_den) &&
                           (calc_d == uc.paper_d) &&
                           (calc_two_m == uc.paper_two_m) &&
                           (ub.best_min_total == uc.paper_d * ub.best_num_splits);

        bool case_ok = ub.refuted && table_match;
        if (!case_ok) all_upper_ok = false;

        std::string min_ef_str = format_ratio(ub.best_min_total, ub.best_num_splits);
        std::cout << "Upper bound B_{2," << uc.num_pages << "} q=" << uc.palette_size
                  << ": profiles=" << ub.num_profiles
                  << ", best split=(" << ub.best_block_a << "," << ub.best_block_b << ")"
                  << ", min E[F]=" << min_ef_str << " vs 2m=" << calc_two_m
                  << ", lemma_margin=" << margin_num << "/" << margin_den
                  << ", refuted=" << (ub.refuted ? "YES" : "NO")
                  << ", table_match=" << (table_match ? "YES" : "NO") << "\n";

        num_summary << "n=" << uc.num_pages << ",q=" << uc.palette_size
                    << ":minE=" << min_ef_str << ">" << calc_two_m << "; ";
    }

    // Part 2: Verify the exact lower bound HGP(B_{2,6}) >= 8 via GF(8) strategy
    std::vector<int> gf8_mults = {2, 3, 4, 5, 6, 7};
    auto gf8_strategy = build_affine_page_strategy(gf8, gf8_mults);
    StrategyCheckResult lb_res = check_book_two_strategy(6, 8, gf8_strategy);
    std::cout << "Lower bound B_{2,6} q=8 (GF(8)): vectors=" << lb_res.total_vectors
              << ", proper_colorings=" << lb_res.total_proper_colorings
              << ", max_surviving=" << lb_res.max_surviving
              << ", failing_vectors=" << lb_res.failing_vectors
              << ", methods_agree=" << (lb_res.methods_agree ? "YES" : "NO")
              << ", wins_all=" << (lb_res.wins_all ? "YES" : "NO") << "\n";

    num_summary << "B26_q8:vectors=" << lb_res.total_vectors
                << ",proper=" << lb_res.total_proper_colorings
                << ",max_surv=" << lb_res.max_surviving
                << ",fails=" << lb_res.failing_vectors << "; ";

    // Part 3: Negative controls
    // Control A: Shifted palette q=8 for upper-bound refutation on B_{2,6} (must NOT refute)
    UpperBoundResult ctrl_upper = check_upper_bound_refutation(6, 8);
    bool ctrl_upper_rejected = ctrl_upper.formula_matched && (!ctrl_upper.refuted);
    std::string ctrl_ef_str = format_ratio(ctrl_upper.best_min_total, ctrl_upper.best_num_splits);
    std::cout << "Control A (upper bound on B_{2,6} q=8): min E[F]=" << ctrl_ef_str
              << " vs 2m=12, refuted=" << (ctrl_upper.refuted ? "YES" : "NO")
              << " -> " << (ctrl_upper_rejected ? "REJECTED" : "ACCEPTED") << "\n";

    // Control B: Shifted palette q=9 for lower-bound verifier on B_{2,6} using GF(9)
    std::vector<int> gf9_mults = {2, 3, 4, 5, 6, 7};
    auto gf9_strategy = build_affine_page_strategy(gf9, gf9_mults);
    StrategyCheckResult ctrl_lower_q9 = check_book_two_strategy(6, 9, gf9_strategy);
    bool ctrl_lower_q9_rejected =
        ctrl_lower_q9.methods_agree && ctrl_lower_q9.count_exact && (!ctrl_lower_q9.wins_all);
    std::cout << "Control B (lower bound on B_{2,6} q=9 GF(9)): vectors=" << ctrl_lower_q9.total_vectors
              << ", failing_vectors=" << ctrl_lower_q9.failing_vectors
              << ", max_surviving=" << ctrl_lower_q9.max_surviving
              << ", methods_agree=" << (ctrl_lower_q9.methods_agree ? "YES" : "NO")
              << " -> " << (ctrl_lower_q9_rejected ? "REJECTED" : "ACCEPTED") << "\n";

    // Control C: Corrupted strategy at q=8 on B_{2,6} (duplicated multipliers)
    std::vector<int> corrupt_mults = {2, 3, 4, 5, 2, 3};
    auto corrupt_strategy = build_affine_page_strategy(gf8, corrupt_mults);
    StrategyCheckResult ctrl_lower_corrupt = check_book_two_strategy(6, 8, corrupt_strategy);
    bool ctrl_lower_corrupt_rejected =
        ctrl_lower_corrupt.methods_agree && ctrl_lower_corrupt.count_exact && (!ctrl_lower_corrupt.wins_all);
    std::cout << "Control C (corrupted B_{2,6} q=8 strategy): vectors=" << ctrl_lower_corrupt.total_vectors
              << ", failing_vectors=" << ctrl_lower_corrupt.failing_vectors
              << ", max_surviving=" << ctrl_lower_corrupt.max_surviving
              << ", methods_agree=" << (ctrl_lower_corrupt.methods_agree ? "YES" : "NO")
              << " -> " << (ctrl_lower_corrupt_rejected ? "REJECTED" : "ACCEPTED") << "\n";

    num_summary << "ctrl_upper_q8:minE=" << ctrl_ef_str << "<=12; "
                << "ctrl_q9_fails=" << ctrl_lower_q9.failing_vectors
                << "(max_surv=" << ctrl_lower_q9.max_surviving << "); "
                << "ctrl_corrupt_q8_fails=" << ctrl_lower_corrupt.failing_vectors
                << "(max_surv=" << ctrl_lower_corrupt.max_surviving << ")";

    bool all_holds = fields_ok && all_upper_ok && lb_res.wins_all;
    bool all_controls_rejected =
        ctrl_upper_rejected && ctrl_lower_q9_rejected && ctrl_lower_corrupt_rejected;

    std::cout << "{\"result\": \"" << (all_holds ? "HOLDS" : "FAILS")
              << "\", \"checked\": \"Exhaustive profile-and-split upper bounds HGP(B_{2,6})<=8, HGP(B_{2,7})<=9, HGP(B_{2,8})<=10, HGP(B_{2,9})<=10 with Lemma 7.1 table cross-check, plus complete lower-bound verification of HGP(B_{2,6})>=8 over all 8^6 page vectors and 2612736 proper colorings via augmenting paths and bipartite component checks\""
              << ", \"not_checked\": \"Exact values of HGP(B_{2,n}) for n=7,8,9 (paper only claims upper bounds) and general k>=3 theorems\""
              << ", \"control\": \"" << (all_controls_rejected ? "REJECTED" : "ACCEPTED")
              << "\", \"numbers\": \"" << num_summary.str() << "\"}\n";
    return 0;
}
