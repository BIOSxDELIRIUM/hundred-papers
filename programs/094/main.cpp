#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

using namespace std;

// Fibonacci convention of the paper:
// f[0] = 1, f[1] = 1, f[2] = 2, f[i+1] = f[i] + f[i-1].
static constexpr int MAX_POS = 20; // f[21] = 17711, so MAX_POS=20 covers 0..17710 exactly.
static int64_t fib[32];
static vector<uint32_t> zmask;   // bit (i-1) is d_i(x) in {0,1}
static vector<uint64_t> zspread; // 2-bit slot [2(i-1)..2(i-1)+1] is d_i(x) in {0,1}

static void init_fib_and_zeckendorf(int max_n) {
    fib[0] = 1;
    fib[1] = 1;
    for (int i = 2; i < 32; ++i) fib[i] = fib[i - 1] + fib[i - 2];

    zmask.assign(max_n + 1, 0);
    zspread.assign(max_n + 1, 0);

    for (int x = 0; x <= max_n; ++x) {
        int rem = x;
        uint32_t m = 0;
        uint64_t sp = 0;
        for (int i = MAX_POS; i >= 1; --i) {
            if (fib[i] <= rem) {
                rem -= static_cast<int>(fib[i]);
                m |= (1u << (i - 1));
                sp |= (1ULL << (2 * (i - 1)));
            }
        }
        // Self-verify Zeckendorf representation properties directly from definition.
        if (rem != 0 || (m & (m << 1)) != 0) {
            cerr << "Internal error: invalid Zeckendorf representation for " << x << "\n";
            exit(2);
        }
        int64_t check_val = 0;
        for (int i = 1; i <= MAX_POS; ++i) {
            if ((m >> (i - 1)) & 1u) check_val += fib[i];
        }
        if (check_val != x) {
            cerr << "Internal error: Zeckendorf sum mismatch for " << x << "\n";
            exit(2);
        }
        zmask[x] = m;
        zspread[x] = sp;
    }
}

static inline bool dom(int x, int y) {
    return (zmask[x] & zmask[y]) == zmask[x];
}

// Open-addressing hash set with O(1) stamp clearing.
struct FastSet {
    vector<uint64_t> keys;
    vector<uint32_t> stamps;
    uint32_t cur_stamp = 1;
    size_t mask = 0;
    size_t count = 0;

    explicit FastSet(size_t cap_pow2 = 16384)
        : keys(cap_pow2, 0), stamps(cap_pow2, 0), mask(cap_pow2 - 1) {}

    void clear() {
        ++cur_stamp;
        if (cur_stamp == 0) {
            fill(stamps.begin(), stamps.end(), 0);
            cur_stamp = 1;
        }
        count = 0;
    }

    static inline size_t hash64(uint64_t x) {
        x ^= x >> 30;
        x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27;
        x *= 0x94d049bb133111ebULL;
        x ^= x >> 31;
        return static_cast<size_t>(x);
    }

    void rehash() {
        size_t new_cap = keys.size() * 2;
        vector<uint64_t> new_keys(new_cap, 0);
        vector<uint32_t> new_stamps(new_cap, 0);
        size_t new_mask = new_cap - 1;
        for (size_t i = 0; i < keys.size(); ++i) {
            if (stamps[i] == cur_stamp) {
                size_t idx = hash64(keys[i]) & new_mask;
                while (new_stamps[idx] == cur_stamp) idx = (idx + 1) & new_mask;
                new_keys[idx] = keys[i];
                new_stamps[idx] = cur_stamp;
            }
        }
        keys.swap(new_keys);
        stamps.swap(new_stamps);
        mask = new_mask;
    }

    bool insert(uint64_t k) {
        if ((count + 1) * 2 >= keys.size()) rehash();
        size_t idx = hash64(k) & mask;
        while (stamps[idx] == cur_stamp) {
            if (keys[idx] == k) return false;
            idx = (idx + 1) & mask;
        }
        keys[idx] = k;
        stamps[idx] = cur_stamp;
        ++count;
        return true;
    }
};

// Build all fibers (L, S(L)) for a given n directly from the definition
// S(L) = { l in {0,...,n} : l odot (n - l) = L }.
static vector<pair<uint64_t, vector<int>>> build_fibers(int n) {
    vector<pair<uint64_t, int>> pairs;
    pairs.reserve(n + 1);
    for (int l = 0; l <= n; ++l) {
        uint64_t vec = zspread[l] + zspread[n - l];
        pairs.push_back({vec, l});
    }
    sort(pairs.begin(), pairs.end());
    vector<pair<uint64_t, vector<int>>> res;
    for (size_t i = 0; i < pairs.size();) {
        uint64_t L = pairs[i].first;
        vector<int> S;
        while (i < pairs.size() && pairs[i].first == L) {
            S.push_back(pairs[i].second);
            ++i;
        }
        res.push_back({L, std::move(S)});
    }
    return res;
}

// Exact-cover helper for testing whether S can be written as a disjoint union
// of proper dominance intervals [a, b]_z (a != b) contained in S.
static bool exact_cover_dfs(uint64_t covered, uint64_t target,
                            const vector<uint64_t>& masks) {
    if (covered == target) return true;
    uint64_t missing = target ^ covered;
    int first_bit = countr_zero(missing);
    uint64_t need = 1ULL << first_bit;
    for (uint64_t m : masks) {
        if ((m & need) && ((m & covered) == 0)) {
            if (exact_cover_dfs(covered | m, target, masks)) return true;
        }
    }
    return false;
}

// Directly from definitions, check whether S admits a disjoint union of
// dominance intervals [a, b]_z with two distinct endpoints (a != b).
static bool can_partition_proper_intervals(int n, const vector<int>& S,
                                           int& out_proper_count) {
    out_proper_count = 0;
    if (S.size() > 60) {
        cerr << "Internal error: S too large for bitmask exact cover\n";
        exit(2);
    }
    vector<int> pos_in_S(n + 1, -1);
    for (size_t i = 0; i < S.size(); ++i) pos_in_S[S[i]] = static_cast<int>(i);

    vector<uint64_t> proper_masks;
    for (size_t i = 0; i < S.size(); ++i) {
        int a = S[i];
        for (size_t j = 0; j < S.size(); ++j) {
            int b = S[j];
            if (a == b || !dom(a, b)) continue;
            // Construct [a, b]_z directly by scanning all x in {0,...,n}.
            uint64_t interval_mask = 0;
            bool inside_S = true;
            for (int x = 0; x <= n; ++x) {
                if (dom(a, x) && dom(x, b)) {
                    if (pos_in_S[x] < 0) {
                        inside_S = false;
                        break;
                    }
                    interval_mask |= (1ULL << pos_in_S[x]);
                }
            }
            if (inside_S) {
                proper_masks.push_back(interval_mask);
            }
        }
    }
    sort(proper_masks.begin(), proper_masks.end());
    proper_masks.erase(unique(proper_masks.begin(), proper_masks.end()), proper_masks.end());
    out_proper_count = static_cast<int>(proper_masks.size());

    uint64_t target = (S.size() == 64) ? ~0ULL : ((1ULL << S.size()) - 1ULL);
    return exact_cover_dfs(0ULL, target, proper_masks);
}

// Checking procedure for the main finite claim: returns true iff there exists
// some L in fibers whose S(L) CANNOT be partitioned into proper dominance intervals.
static bool check_proper_conj44_fails(int n,
                                      const vector<pair<uint64_t, vector<int>>>& fibers,
                                      uint64_t* witness_L = nullptr,
                                      vector<int>* witness_S = nullptr,
                                      int* witness_proper_cnt = nullptr) {
    for (const auto& [L, S] : fibers) {
        int pcnt = 0;
        if (!can_partition_proper_intervals(n, S, pcnt)) {
            if (witness_L) *witness_L = L;
            if (witness_S) *witness_S = S;
            if (witness_proper_cnt) *witness_proper_cnt = pcnt;
            return true;
        }
    }
    return false;
}

// Independent DFS generating all admissible digit vectors of value <= max_val.
// When allow_2_adj_1 == false, enforces exact admissibility (2 adjacent only to 0).
// When allow_2_adj_1 == true (negative control), allows 2 adjacent to 1.
static void gen_admissible_dfs(int pos, int prev_d, int val, uint64_t vec,
                               int max_val, bool allow_2_adj_1,
                               vector<vector<uint64_t>>& by_val) {
    if (pos == 0) {
        by_val[val].push_back(vec);
        return;
    }
    // digit 0
    gen_admissible_dfs(pos - 1, 0, val, vec, max_val, allow_2_adj_1, by_val);

    // digit 1
    bool ok1 = allow_2_adj_1 ? true : (prev_d != 2);
    if (ok1 && val + static_cast<int>(fib[pos]) <= max_val) {
        gen_admissible_dfs(pos - 1, 1, val + static_cast<int>(fib[pos]),
                           vec | (1ULL << (2 * (pos - 1))), max_val,
                           allow_2_adj_1, by_val);
    }

    // digit 2
    bool ok2 = allow_2_adj_1 ? (prev_d != 2) : (prev_d == 0);
    if (ok2 && val + 2 * static_cast<int>(fib[pos]) <= max_val) {
        gen_admissible_dfs(pos - 1, 2, val + 2 * static_cast<int>(fib[pos]),
                           vec | (2ULL << (2 * (pos - 1))), max_val,
                           allow_2_adj_1, by_val);
    }
}

// Verify Theorem 1 on [0, max_n] against precomputed Hz sets or recomputed directly.
static bool check_theorem1(int max_n, bool allow_2_adj_1,
                           vector<int>* out_hz, int* first_fail_n,
                           size_t* total_vecs_checked) {
    vector<vector<uint64_t>> adm(max_n + 1);
    gen_admissible_dfs(MAX_POS, 0, 0, 0ULL, max_n, allow_2_adj_1, adm);

    FastSet fset(16384);
    vector<uint64_t> hz_vecs;
    hz_vecs.reserve(1024);
    if (out_hz) out_hz->assign(max_n + 1, 0);

    size_t total_vecs = 0;
    for (int n = 0; n <= max_n; ++n) {
        fset.clear();
        hz_vecs.clear();
        for (int l = 0; l <= n; ++l) {
            uint64_t v = zspread[l] + zspread[n - l];
            if (fset.insert(v)) hz_vecs.push_back(v);
        }
        sort(hz_vecs.begin(), hz_vecs.end());
        sort(adm[n].begin(), adm[n].end());
        if (out_hz) (*out_hz)[n] = static_cast<int>(hz_vecs.size());
        total_vecs += hz_vecs.size();

        if (hz_vecs != adm[n]) {
            if (first_fail_n) *first_fail_n = n;
            return false;
        }
    }
    if (total_vecs_checked) *total_vecs_checked = total_vecs;
    return true;
}

// Verify Conjecture 4.3(2): T(y, ell) + T(y+1, ell) == T(y+shift, ell)
// for all 0 <= y <= max_row - shift and 1 <= ell <= f[y].
static bool check_conj43_part2(const vector<int>& hz, int max_row, int shift,
                               int* checked_count, int* fail_y, int* fail_ell) {
    int cnt = 0;
    for (int y = 0; y + shift <= max_row; ++y) {
        for (int ell = 1; ell <= fib[y]; ++ell) {
            int t0 = hz[fib[y + 1] + ell - 1];
            int t1 = hz[fib[y + 2] + ell - 1];
            int ts = hz[fib[y + shift + 1] + ell - 1];
            ++cnt;
            if (t0 + t1 != ts) {
                if (fail_y) *fail_y = y;
                if (fail_ell) *fail_ell = ell;
                if (checked_count) *checked_count = cnt;
                return false;
            }
        }
    }
    if (checked_count) *checked_count = cnt;
    return true;
}

// Verify Theorem 9 & Corollary 10 (maximal dominance intervals of S(L)) for 0 <= n <= max_n.
// Also cross-checks submask interval enumeration against brute-force x in [0, n] for n <= 150.
static bool check_theorem9(int max_n, int endpoint_corrupt_offset,
                           size_t* total_L_checked, size_t* total_max_intervals,
                           bool* n9_remark_ok, int* fail_n) {
    vector<uint32_t> in_S(max_n + 1, 0);
    vector<uint32_t> covered(max_n + 1, 0);
    uint32_t s_stamp = 1;
    uint32_t c_stamp = 1;

    size_t L_cnt = 0;
    size_t box_cnt = 0;
    bool remark9_passed = false;

    struct IntervalRec {
        int u;
        int v;
        uint32_t sz;
    };

    for (int n = 0; n <= max_n; ++n) {
        auto fibers = build_fibers(n);

        // Track the n=9 remark explicitly.
        int n9_matches = 0;
        const uint64_t L9_1 = (1ULL << 0) | (1ULL << 8);                 // [1,0,0,0,1]
        const uint64_t L9_2 = (1ULL << 0) | (1ULL << 4) | (1ULL << 6);   // [1,0,1,1,0]
        const uint64_t L9_3 = (2ULL << 2) | (1ULL << 6);                 // [0,2,0,1,0]

        for (const auto& [L, S] : fibers) {
            ++L_cnt;

            // Parse runs of 1's and positions of 2's in L.
            vector<int> two_pos;
            vector<int> short_pos;
            vector<pair<int, int>> long_runs;
            int pos = 1;
            while (pos <= MAX_POS) {
                int d = static_cast<int>((L >> (2 * (pos - 1))) & 3ULL);
                if (d == 2) {
                    two_pos.push_back(pos);
                    ++pos;
                } else if (d == 1) {
                    int p = pos;
                    while (pos <= MAX_POS &&
                           ((L >> (2 * (pos - 1))) & 3ULL) == 1ULL) {
                        ++pos;
                    }
                    int q = pos - 1;
                    if (p == q) short_pos.push_back(p);
                    else long_runs.push_back({p, q});
                } else {
                    ++pos;
                }
            }
            int e = static_cast<int>(long_runs.size());
            int s = static_cast<int>(short_pos.size());

            // Lemma 8: |S(L)| = 2^(e+s).
            if (S.size() != (1ULL << (e + s))) {
                if (fail_n) *fail_n = n;
                return false;
            }

            ++s_stamp;
            for (int x : S) in_S[x] = s_stamp;

            // Enumerate all valid dominance intervals [u, v]_z <= S directly from definitions.
            vector<IntervalRec> valid;
            for (size_t i = 0; i < S.size(); ++i) {
                int u = S[i];
                uint32_t zu = zmask[u];
                for (size_t j = 0; j < S.size(); ++j) {
                    int v = S[j];
                    uint32_t zv = zmask[v];
                    if ((zu & zv) != zu) continue;
                    uint32_t diff = zv ^ zu;
                    uint32_t sz = 1u << popcount(diff);
                    if (sz > S.size()) continue;

                    bool ok = true;
                    for (uint32_t sub = diff;; sub = (sub - 1) & diff) {
                        int x = u;
                        uint32_t t = sub;
                        while (t) {
                            int b = countr_zero(t);
                            x += static_cast<int>(fib[b + 1]);
                            t &= (t - 1);
                        }
                        if (x > n || in_S[x] != s_stamp) {
                            ok = false;
                            break;
                        }
                        if (sub == 0) break;
                    }

                    // For n <= 150, cross-check against raw brute-force scan x in [0, n].
                    if (n <= 150) {
                        uint32_t bf_sz = 0;
                        bool bf_ok = true;
                        for (int x = 0; x <= n; ++x) {
                            if (dom(u, x) && dom(x, v)) {
                                ++bf_sz;
                                if (in_S[x] != s_stamp) bf_ok = false;
                            }
                        }
                        if (bf_sz != sz || bf_ok != ok) {
                            if (fail_n) *fail_n = n;
                            return false;
                        }
                    }

                    if (ok) valid.push_back({u, v, sz});
                }
            }

            // Inclusion-maximal dominance intervals in S(L):
            // Sort by cardinality descending; I1 <= I2 iff u2 <=_z u1 and v1 <=_z v2.
            sort(valid.begin(), valid.end(), [](const IntervalRec& a, const IntervalRec& b) {
                if (a.sz != b.sz) return a.sz > b.sz;
                if (a.u != b.u) return a.u < b.u;
                return a.v < b.v;
            });
            vector<IntervalRec> max_ints;
            for (const auto& rec : valid) {
                bool dominated = false;
                for (const auto& m : max_ints) {
                    if (dom(m.u, rec.u) && dom(rec.v, m.v)) {
                        dominated = true;
                        break;
                    }
                }
                if (!dominated) max_ints.push_back(rec);
            }

            // Verify count = 2^e(L), each size = 2^s(L), disjoint union = S(L).
            if (max_ints.size() != (1ULL << e)) {
                if (fail_n) *fail_n = n;
                return false;
            }
            box_cnt += max_ints.size();

            ++c_stamp;
            size_t total_cov = 0;
            vector<pair<int, int>> actual_endpoints;
            actual_endpoints.reserve(max_ints.size());
            for (const auto& m : max_ints) {
                if (m.sz != (1u << s)) {
                    if (fail_n) *fail_n = n;
                    return false;
                }
                actual_endpoints.push_back({m.u, m.v});
                uint32_t diff = zmask[m.v] ^ zmask[m.u];
                for (uint32_t sub = diff;; sub = (sub - 1) & diff) {
                    int x = m.u;
                    uint32_t t = sub;
                    while (t) {
                        int b = countr_zero(t);
                        x += static_cast<int>(fib[b + 1]);
                        t &= (t - 1);
                    }
                    if (in_S[x] != s_stamp || covered[x] == c_stamp) {
                        if (fail_n) *fail_n = n;
                        return false;
                    }
                    covered[x] = c_stamp;
                    ++total_cov;
                    if (sub == 0) break;
                }
            }
            if (total_cov != S.size()) {
                if (fail_n) *fail_n = n;
                return false;
            }

            // Verify explicit endpoint formula (Theorem 9 & Corollary 10).
            int base_twos = 0;
            for (int p : two_pos) base_twos += static_cast<int>(fib[p]);
            int short_sum = 0;
            for (int p : short_pos) short_sum += static_cast<int>(fib[p]);

            vector<pair<int, int>> expected_endpoints;
            expected_endpoints.reserve(1u << e);
            for (uint32_t pmask = 0; pmask < (1u << e); ++pmask) {
                int a_sig = base_twos;
                for (int r = 0; r < e; ++r) {
                    int c = (pmask >> r) & 1u;
                    auto [p, q] = long_runs[r];
                    for (int j = 0; j <= q - p; ++j) {
                        int bit = (j % 2 == 0) ? c : (1 - c);
                        if (bit) a_sig += static_cast<int>(fib[p + j]);
                    }
                }
                int b_sig = a_sig + short_sum + endpoint_corrupt_offset;
                expected_endpoints.push_back({a_sig, b_sig});
            }
            sort(actual_endpoints.begin(), actual_endpoints.end());
            sort(expected_endpoints.begin(), expected_endpoints.end());
            if (actual_endpoints != expected_endpoints) {
                if (fail_n) *fail_n = n;
                return false;
            }

            // Corollary 10 equivalence: single dominance interval iff e(L) == 0.
            if ((max_ints.size() == 1) != (e == 0)) {
                if (fail_n) *fail_n = n;
                return false;
            }

            if (n == 9) {
                if (L == L9_1 && actual_endpoints == vector<pair<int, int>>{{0, 9}}) ++n9_matches;
                if (L == L9_2 && actual_endpoints == vector<pair<int, int>>{{3, 4}, {5, 6}}) ++n9_matches;
                if (L == L9_3 && actual_endpoints == vector<pair<int, int>>{{2, 7}}) ++n9_matches;
            }
        }
        if (n == 9 && fibers.size() == 3 && n9_matches == 3) {
            remark9_passed = true;
        }
    }

    if (total_L_checked) *total_L_checked = L_cnt;
    if (total_max_intervals) *total_max_intervals = box_cnt;
    if (n9_remark_ok) *n9_remark_ok = remark9_passed;
    return true;
}

int main() {
    const int N1 = 17710; // f[21] - 1: covers rows y = 0..19 completely
    const int N2 = 1596;  // f[16] - 1: covers rows y = 0..14 completely
    init_fib_and_zeckendorf(N1);

    bool all_ok = true;
    bool all_controls_rejected = true;
    ostringstream log;

    // -------------------------------------------------------------------------
    // 1. MAIN FINITE CLAIM: Proper-interval Conjecture 4.4 fails at n = 3.
    // -------------------------------------------------------------------------
    auto fibers_n3 = build_fibers(3);
    uint64_t wit_L = 0;
    vector<int> wit_S;
    int wit_pcnt = -1;
    bool n3_fails = check_proper_conj44_fails(3, fibers_n3, &wit_L, &wit_S, &wit_pcnt);
    const uint64_t expected_L3 = (1ULL << 0) | (1ULL << 2); // (1, 1)
    bool n3_exact_witness = n3_fails && (wit_L == expected_L3) &&
                            (wit_S == vector<int>{1, 2}) && (wit_pcnt == 0);
    if (!n3_exact_witness) all_ok = false;

    // Also inspect n = 0, 1, 2 for complete context.
    bool n0_fails = check_proper_conj44_fails(0, build_fibers(0));
    bool n1_fails = check_proper_conj44_fails(1, build_fibers(1));
    bool n2_fails = check_proper_conj44_fails(2, build_fibers(2));

    // Negative Control 1a (shifted n = 1): at n=1, S((1))={0,1}=[0,1]_z IS a proper interval,
    // so asserting failure at n=1 must be REJECTED (check_proper_conj44_fails returns false).
    bool ctrl_1a_rejected = !n1_fails;
    if (!ctrl_1a_rejected) all_controls_rejected = false;

    // Negative Control 1b (corrupted object at n = 3): replace S((1,1))={1,2} by {0,1}=[0,1]_z.
    // The exact same checker must now REJECT the claim that n=3 fails.
    auto corrupted_fibers_n3 = fibers_n3;
    for (auto& [L, S] : corrupted_fibers_n3) {
        if (L == expected_L3) S = {0, 1};
    }
    bool ctrl_1b_rejected = !check_proper_conj44_fails(3, corrupted_fibers_n3);
    if (!ctrl_1b_rejected) all_controls_rejected = false;

    cout << "[Main Finite Claim] Proper-interval Conjecture 4.4 fails at n=3: "
         << (n3_exact_witness ? "PASS" : "FAIL")
         << " (witness L=(1,1), S(L)={1,2}, proper_intervals=" << wit_pcnt
         << "; n=0 fails=" << n0_fails << ", n=1 fails=" << n1_fails
         << ", n=2 fails=" << n2_fails << ")\n";
    cout << "[Negative Control 1a] Shifted n=1 check: "
         << (ctrl_1a_rejected ? "REJECTED" : "ACCEPTED") << "\n";
    cout << "[Negative Control 1b] Corrupted n=3 S((1,1))={0,1} check: "
         << (ctrl_1b_rejected ? "REJECTED" : "ACCEPTED") << "\n";

    // -------------------------------------------------------------------------
    // 2. ADDITIONAL CHECK: Theorem 1 (Hz(n) == admissible digit vectors) up to N1.
    // -------------------------------------------------------------------------
    vector<int> hz;
    int thm1_fail_n = -1;
    size_t thm1_total_vecs = 0;
    bool thm1_ok = check_theorem1(N1, false, &hz, &thm1_fail_n, &thm1_total_vecs);
    if (!thm1_ok) all_ok = false;

    // Negative Control 2: corrupted admissibility (allow 2 adjacent to 1) on n <= 20.
    int ctrl2_fail_n = -1;
    bool ctrl2_rejected = !check_theorem1(20, true, nullptr, &ctrl2_fail_n, nullptr);
    if (!ctrl2_rejected) all_controls_rejected = false;

    cout << "[Additional: Theorem 1] Hz(n)==Adm(n) for 0<=n<=" << N1 << ": "
         << (thm1_ok ? "PASS" : "FAIL") << " (total vectors=" << thm1_total_vecs << ")\n";
    cout << "[Negative Control 2] Corrupted admissibility rule: "
         << (ctrl2_rejected ? "REJECTED" : "ACCEPTED")
         << " (first mismatch at n=" << ctrl2_fail_n << ")\n";

    // -------------------------------------------------------------------------
    // 3. ADDITIONAL CHECK: Conjecture 4.3, Padovan A000931, Table m=2..6,
    //    Theorem 6 (Window identity), and Sharpness Remark (k=2..17).
    // -------------------------------------------------------------------------
    const int MAX_ROW = 19; // row 19 spans [f[20], f[21]-1] = [10946, 17710]

    // Conjecture 4.3(1): T(y, 1) == T(y, f[y]) for y = 1..19 (and y=0).
    bool conj43_1_ok = true;
    for (int y = 0; y <= MAX_ROW; ++y) {
        int first_e = hz[fib[y + 1]];
        int last_e = hz[fib[y + 1] + fib[y] - 1]; // = hz[fib[y+2] - 1]
        if (first_e != last_e) conj43_1_ok = false;
    }
    if (!conj43_1_ok) all_ok = false;

    // Initial table in proof of Theorem 2 (m = 2..6): a_m = hz(f_m - 1), b_m = hz(f_{m-1}).
    const int expected_init[5] = {1, 2, 2, 3, 4};
    bool init_table_ok = true;
    for (int m = 2; m <= 6; ++m) {
        if (hz[fib[m] - 1] != expected_init[m - 2] || hz[fib[m - 1]] != expected_init[m - 2]) {
            init_table_ok = false;
        }
    }
    if (!init_table_ok) all_ok = false;

    // Conjecture 4.3(2): T(y, ell) + T(y+1, ell) == T(y+3, ell).
    int conj43_2_cnt = 0, c43_fy = -1, c43_fl = -1;
    bool conj43_2_ok = check_conj43_part2(hz, MAX_ROW, 3, &conj43_2_cnt, &c43_fy, &c43_fl);
    if (!conj43_2_ok) all_ok = false;

    // Negative Control 3: shifted recursion T(y,ell)+T(y+1,ell) == T(y+2,ell).
    int ctrl3_fy = -1, ctrl3_fl = -1;
    bool ctrl3_rejected = !check_conj43_part2(hz, MAX_ROW, 2, nullptr, &ctrl3_fy, &ctrl3_fl);
    if (!ctrl3_rejected) all_controls_rejected = false;

    // Column 1 vs OEIS A000931 Padovan sequence: P(0)=1, P(1)=0, P(2)=0, P(k)=P(k-2)+P(k-3).
    vector<int> padovan(MAX_ROW + 8, 0);
    padovan[0] = 1;
    padovan[1] = 0;
    padovan[2] = 0;
    for (int k = 3; k < static_cast<int>(padovan.size()); ++k) {
        padovan[k] = padovan[k - 2] + padovan[k - 3];
    }
    bool padovan_ok = true;
    for (int y = 0; y <= MAX_ROW; ++y) {
        if (hz[fib[y + 1]] != padovan[y + 7]) padovan_ok = false;
    }
    if (!padovan_ok) all_ok = false;

    // Theorem 6 (Window identity): hz(f_k + r) + hz(f_{k+1} + r) == hz(f_{k+3} + r)
    // for 1 <= k <= 17 and 0 <= r < f_{k-1}.
    bool window_ok = true;
    int window_cnt = 0;
    for (int k = 1; k <= 17; ++k) {
        for (int r = 0; r < fib[k - 1]; ++r) {
            ++window_cnt;
            if (hz[fib[k] + r] + hz[fib[k + 1] + r] != hz[fib[k + 3] + r]) {
                window_ok = false;
            }
        }
    }
    if (!window_ok) all_ok = false;

    // Sharpness remark after Theorem 6: at r = f_{k-1}, LHS - RHS == 1 for 2 <= k <= 17
    // (covers paper's 2 <= k <= 8 and k=3: hz(5)+hz(7)=3+3=6 vs hz(15)=5).
    bool sharpness_ok = (hz[5] == 3 && hz[7] == 3 && hz[15] == 5);
    for (int k = 2; k <= 17; ++k) {
        int r = static_cast<int>(fib[k - 1]);
        int diff = hz[fib[k] + r] + hz[fib[k + 1] + r] - hz[fib[k + 3] + r];
        if (diff != 1) sharpness_ok = false;
    }
    if (!sharpness_ok) all_ok = false;

    cout << "[Additional: Conjecture 4.3] part1(y=0..19)=" << (conj43_1_ok ? "PASS" : "FAIL")
         << " init_table(m=2..6)=" << (init_table_ok ? "PASS" : "FAIL")
         << " part2(" << conj43_2_cnt << " eqs)=" << (conj43_2_ok ? "PASS" : "FAIL")
         << " padovan_A000931=" << (padovan_ok ? "PASS" : "FAIL")
         << " window(" << window_cnt << " eqs)=" << (window_ok ? "PASS" : "FAIL")
         << " sharpness(k=2..17)=" << (sharpness_ok ? "PASS" : "FAIL") << "\n";
    cout << "[Negative Control 3] Shifted Conjecture 4.3(2) (y+2 instead of y+3): "
         << (ctrl3_rejected ? "REJECTED" : "ACCEPTED")
         << " (first mismatch at y=" << ctrl3_fy << ", ell=" << ctrl3_fl << ")\n";

    // -------------------------------------------------------------------------
    // 4. ADDITIONAL CHECK: Theorem 9 & Corollary 10 (maximal dominance intervals)
    //    for all 0 <= n <= N2 (including n=9 remark).
    // -------------------------------------------------------------------------
    size_t thm9_L_cnt = 0, thm9_box_cnt = 0;
    bool n9_remark_ok = false;
    int thm9_fail_n = -1;
    bool thm9_ok = check_theorem9(N2, 0, &thm9_L_cnt, &thm9_box_cnt, &n9_remark_ok, &thm9_fail_n);
    if (!thm9_ok || !n9_remark_ok) all_ok = false;

    // Negative Control 4: corrupt endpoint formula b_sigma by +1 on 0 <= n <= 20.
    int ctrl4_fail_n = -1;
    bool ctrl4_rejected = !check_theorem9(20, 1, nullptr, nullptr, nullptr, &ctrl4_fail_n);
    if (!ctrl4_rejected) all_controls_rejected = false;

    cout << "[Additional: Theorem 9 & Cor 10] 0<=n<=" << N2 << ": "
         << (thm9_ok ? "PASS" : "FAIL")
         << " (L_checked=" << thm9_L_cnt << ", max_intervals=" << thm9_box_cnt
         << ", n=9_remark=" << (n9_remark_ok ? "PASS" : "FAIL") << ")\n";
    cout << "[Negative Control 4] Corrupted endpoint formula (b_sigma+1): "
         << (ctrl4_rejected ? "REJECTED" : "ACCEPTED")
         << " (first mismatch at n=" << ctrl4_fail_n << ")\n";

    // Build key numbers string (column 1 prefix + key counts).
    ostringstream col1;
    for (int y = 0; y <= 7; ++y) {
        if (y) col1 << ",";
        col1 << hz[fib[y + 1]];
    }

    string result = all_ok ? "HOLDS" : "FAILS";
    string control = all_controls_rejected ? "REJECTED" : "ACCEPTED";

    cout << "{\"result\": \"" << result << "\", "
         << "\"checked\": \"Exact finite claim at n=3 (witness L=(1,1), S(L)={1,2}, 0 proper dominance intervals); "
         << "plus n=0..2 proper-interval check; Theorem 1 Hz(n)==Adm(n) for 0<=n<=17710; "
         << "Conjecture 4.3(1) for rows y=0..19, Conjecture 4.3(2) for 4180 pairs (y=0..16, 1<=ell<=f_y), "
         << "Padovan A000931 match for y=0..19, initial table m=2..6, Theorem 6 window identity for 1<=k<=17 "
         << "and sharpness remark at r=f_{k-1} for 2<=k<=17; Theorem 9 & Corollary 10 maximal dominance intervals "
         << "for 0<=n<=1596 and n=9 remark\", "
         << "\"not_checked\": \"Universal quantification over all n in N for Theorems 1, 2, 6, 9 beyond tested finite bounds, "
         << "and the external Lean 4 formalization files (not attached, no network)\", "
         << "\"control\": \"" << control << "\", "
         << "\"numbers\": \"n=3 witness S((1,1))={1,2} proper_intervals=0; "
         << "Thm1 vectors(n<=17710)=" << thm1_total_vecs
         << "; Conj4.3 col1(y=0..7)=" << col1.str()
         << "; Conj4.3(2) checked=" << conj43_2_cnt
         << "; Thm9(n<=1596) L_count=" << thm9_L_cnt
         << " max_intervals=" << thm9_box_cnt << "\"}"
         << "\n";

    return 0;
}
