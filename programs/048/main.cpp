#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace {

using Mat8 = std::array<uint8_t, 8>; // bit c of row[r] is 0 for +1, 1 for -1
using Order = std::array<std::pair<int, int>, 64>;

struct Frac {
    uint64_t num;
    uint64_t den;
    bool operator==(const Frac& other) const {
        return num == other.num && den == other.den;
    }
    std::string str() const {
        return std::to_string(num) + "/" + std::to_string(den);
    }
};

// Direct definition check: H in {-1,+1}^{8x8}, H H^t = 8 I_8, row 0 and col 0 all +1.
bool verify_dephased_hadamard_8(const Mat8& H) {
    if (H[0] != 0u) return false;
    int s[8][8];
    for (int r = 0; r < 8; ++r) {
        if ((H[r] & 1u) != 0u) return false;
        for (int c = 0; c < 8; ++c) {
            s[r][c] = ((H[r] >> c) & 1u) ? -1 : 1;
        }
    }
    for (int i = 0; i < 8; ++i) {
        for (int j = 0; j < 8; ++j) {
            int dot = 0;
            for (int k = 0; k < 8; ++k) dot += s[i][k] * s[j][k];
            if (dot != (i == j ? 8 : 0)) return false;
        }
    }
    return true;
}

// Level-1 (pair) test for two partially filled lines of length 8.
// Passes iff both agreements and disagreements are at most 4.
inline bool pair_ok_8(uint8_t m1, uint8_t v1, uint8_t m2, uint8_t v2) {
    uint8_t common = static_cast<uint8_t>(m1 & m2);
    uint8_t diff = static_cast<uint8_t>(common & (v1 ^ v2));
    int d = std::popcount(diff);
    int a = std::popcount(common) - d;
    return a <= 4 && d <= 4;
}

// Level-2 (triple) test for three partially filled lines of length 8,
// assuming all three pairwise tests already pass.
// Checks #requiring(type) <= 2 and #allowing(type) >= 2 (i.e. #excluding(type) <= 6)
// for all four column types up to column sign flip.
inline bool triple_ok_8(uint8_t m0, uint8_t v0,
                        uint8_t m1, uint8_t v1,
                        uint8_t m2, uint8_t v2) {
    uint8_t m01 = static_cast<uint8_t>(m0 & m1);
    uint8_t m02 = static_cast<uint8_t>(m0 & m2);
    uint8_t m12 = static_cast<uint8_t>(m1 & m2);
    uint8_t m012 = static_cast<uint8_t>(m01 & m2);

    uint8_t d01 = static_cast<uint8_t>(v0 ^ v1);
    uint8_t d02 = static_cast<uint8_t>(v0 ^ v2);
    uint8_t d12 = static_cast<uint8_t>(v1 ^ v2);

    uint8_t a01 = static_cast<uint8_t>(m01 & ~d01);
    uint8_t b01 = static_cast<uint8_t>(m01 & d01);
    uint8_t a02 = static_cast<uint8_t>(m02 & ~d02);
    uint8_t b02 = static_cast<uint8_t>(m02 & d02);
    uint8_t a12 = static_cast<uint8_t>(m12 & ~d12);
    uint8_t b12 = static_cast<uint8_t>(m12 & d12);

    uint8_t exA = static_cast<uint8_t>(b01 | b02 | b12); // (0,1)=+ (0,2)=+ (1,2)=+
    uint8_t exB = static_cast<uint8_t>(b01 | a02 | a12); // (0,1)=+ (0,2)=- (1,2)=-
    uint8_t exC = static_cast<uint8_t>(a01 | b02 | a12); // (0,1)=- (0,2)=+ (1,2)=-
    uint8_t exD = static_cast<uint8_t>(a01 | a02 | b12); // (0,1)=- (0,2)=- (1,2)=+

    if (std::popcount(static_cast<uint8_t>(m012 & ~exA)) > 2 || std::popcount(exA) > 6) return false;
    if (std::popcount(static_cast<uint8_t>(m012 & ~exB)) > 2 || std::popcount(exB) > 6) return false;
    if (std::popcount(static_cast<uint8_t>(m012 & ~exC)) > 2 || std::popcount(exC) > 6) return false;
    if (std::popcount(static_cast<uint8_t>(m012 & ~exD)) > 2 || std::popcount(exD) > 6) return false;
    return true;
}

// Independent brute-force DP from the raw definition of orthogonal completion
// of three partially filled sign rows of length 8 (no Hall's theorem used).
bool dp_triple_completable_8(uint8_t m0, uint8_t v0,
                             uint8_t m1, uint8_t v1,
                             uint8_t m2, uint8_t v2) {
    constexpr int S = 17; // sums in [-8, 8] shifted by +8
    constexpr int TOT = S * S * S;
    auto idx = [](int a, int b, int c) {
        return (a + 8) * S * S + (b + 8) * S + (c + 8);
    };
    std::array<uint8_t, TOT> cur{};
    cur[idx(0, 0, 0)] = 1;

    for (int col = 0; col < 8; ++col) {
        std::vector<std::array<int, 3>> choices;
        int lo0 = ((m0 >> col) & 1u) ? (((v0 >> col) & 1u) ? -1 : 1) : -1;
        int hi0 = ((m0 >> col) & 1u) ? lo0 : 1;
        int lo1 = ((m1 >> col) & 1u) ? (((v1 >> col) & 1u) ? -1 : 1) : -1;
        int hi1 = ((m1 >> col) & 1u) ? lo1 : 1;
        int lo2 = ((m2 >> col) & 1u) ? (((v2 >> col) & 1u) ? -1 : 1) : -1;
        int hi2 = ((m2 >> col) & 1u) ? lo2 : 1;
        for (int s0 = lo0; s0 <= hi0; s0 += 2) {
            for (int s1 = lo1; s1 <= hi1; s1 += 2) {
                for (int s2 = lo2; s2 <= hi2; s2 += 2) {
                    choices.push_back({s0 * s1, s0 * s2, s1 * s2});
                }
            }
        }
        std::array<uint8_t, TOT> nxt{};
        for (int a = -col; a <= col; ++a) {
            for (int b = -col; b <= col; ++b) {
                for (int c = -col; c <= col; ++c) {
                    if (!cur[idx(a, b, c)]) continue;
                    for (const auto& d : choices) {
                        nxt[idx(a + d[0], b + d[1], c + d[2])] = 1;
                    }
                }
            }
        }
        cur = nxt;
    }
    return cur[idx(0, 0, 0)] != 0;
}

bool self_test_triple_criterion() {
    uint64_t rng = 0x9e3779b97f4a7c15ULL;
    auto next_u64 = [&]() {
        rng ^= rng >> 12;
        rng ^= rng << 25;
        rng ^= rng >> 27;
        return rng * 0x2545f4914f6cdd1dULL;
    };
    for (int t = 0; t < 500; ++t) {
        uint8_t m0 = 0, m1 = 0, m2 = 0, v0 = 0, v1 = 0, v2 = 0;
        // Vary fill density across trials to hit all regimes
        int thresh = static_cast<int>((t % 10) + 1); // out of 10
        for (int c = 0; c < 8; ++c) {
            if (static_cast<int>(next_u64() % 10) < thresh) {
                m0 |= static_cast<uint8_t>(1u << c);
                if (next_u64() & 1u) v0 |= static_cast<uint8_t>(1u << c);
            }
            if (static_cast<int>(next_u64() % 10) < thresh) {
                m1 |= static_cast<uint8_t>(1u << c);
                if (next_u64() & 1u) v1 |= static_cast<uint8_t>(1u << c);
            }
            if (static_cast<int>(next_u64() % 10) < thresh) {
                m2 |= static_cast<uint8_t>(1u << c);
                if (next_u64() & 1u) v2 |= static_cast<uint8_t>(1u << c);
            }
        }
        bool fast_ok = pair_ok_8(m0, v0, m1, v1) &&
                       pair_ok_8(m0, v0, m2, v2) &&
                       pair_ok_8(m1, v1, m2, v2) &&
                       triple_ok_8(m0, v0, m1, v1, m2, v2);
        bool dp_ok = dp_triple_completable_8(m0, v0, m1, v1, m2, v2);
        if (fast_ok != dp_ok) return false;
    }
    return true;
}

// Exhaustive backtracking enumeration of all dephased order-8 Hadamard matrices.
struct Enumerator {
    std::vector<uint8_t> cands;
    std::array<uint64_t, 35> compat{};
    std::vector<Mat8> mats;
    Mat8 cur{};

    void dfs(int r, uint64_t avail) {
        if (r == 8) {
            mats.push_back(cur);
            return;
        }
        uint64_t m = avail;
        while (m) {
            int idx = std::countr_zero(m);
            m &= (m - 1);
            cur[r] = cands[idx];
            dfs(r + 1, avail & compat[idx]);
        }
    }

    std::vector<Mat8> run() {
        cands.clear();
        for (unsigned x = 0; x < 256; ++x) {
            if ((x & 1u) == 0u && std::popcount(x) == 4) {
                cands.push_back(static_cast<uint8_t>(x));
            }
        }
        if (cands.size() != 35) return {};
        for (size_t i = 0; i < 35; ++i) {
            uint64_t mask = 0;
            for (size_t j = 0; j < 35; ++j) {
                if (std::popcount(static_cast<uint8_t>(cands[i] ^ cands[j])) == 4) {
                    mask |= (uint64_t(1) << j);
                }
            }
            compat[i] = mask;
        }
        mats.clear();
        mats.reserve(151200);
        cur[0] = 0;
        uint64_t all_cands = (uint64_t(1) << 35) - 1;
        dfs(1, all_cands);
        return mats;
    }
};

// Visiting orders as defined in Figure 3 and Section 4.
Order make_rows() {
    Order ord{};
    int k = 0;
    for (int r = 0; r < 8; ++r)
        for (int c = 0; c < 8; ++c)
            ord[k++] = {r, c};
    return ord;
}

Order make_columns() {
    Order ord{};
    int k = 0;
    for (int c = 0; c < 8; ++c)
        for (int r = 0; r < 8; ++r)
            ord[k++] = {r, c};
    return ord;
}

Order make_squares() {
    Order ord = make_rows();
    std::sort(ord.begin(), ord.end(), [](const auto& a, const auto& b) {
        int ma = std::max(a.first, a.second);
        int mb = std::max(b.first, b.second);
        if (ma != mb) return ma < mb;
        if (a.first != b.first) return a.first < b.first;
        return a.second < b.second;
    });
    return ord;
}

Order make_triangles() {
    Order ord = make_rows();
    std::sort(ord.begin(), ord.end(), [](const auto& a, const auto& b) {
        int ka = 8 - a.first + a.second;
        int kb = 8 - b.first + b.second;
        if (ka != kb) return ka < kb;
        if (a.first != b.first) return a.first < b.first;
        return a.second < b.second;
    });
    return ord;
}

Order make_triangles_row_reversed() {
    Order ord = make_triangles();
    for (auto& cell : ord) cell.first = 7 - cell.first;
    return ord;
}

// Non-increasing order (Snake) for negative control.
Order make_snake() {
    Order ord{};
    int k = 0;
    for (int r = 0; r < 8; ++r) {
        for (int j = 0; j < 8; ++j) {
            int c = (r % 2 == 0) ? j : (7 - j);
            ord[k++] = {r, c};
        }
    }
    return ord;
}

bool is_valid_order(const Order& ord) {
    bool seen[8][8] = {};
    for (const auto& [r, c] : ord) {
        if (r < 0 || r >= 8 || c < 0 || c >= 8) return false;
        if (seen[r][c]) return false;
        seen[r][c] = true;
    }
    return true;
}

bool is_increasing_order(const Order& ord) {
    if (!is_valid_order(ord)) return false;
    int pos[8][8];
    for (int k = 0; k < 64; ++k) pos[ord[k].first][ord[k].second] = k;
    for (int r = 0; r < 8; ++r)
        for (int c = 0; c < 7; ++c)
            if (pos[r][c] >= pos[r][c + 1]) return false;
    for (int c = 0; c < 8; ++c)
        for (int r = 0; r < 7; ++r)
            if (pos[r][c] >= pos[r + 1][c]) return false;
    return true;
}

struct EvalResult {
    int f1;
    int f2;
    uint64_t mask1;
    uint64_t mask2;
    bool true_always_passed;
};

// Check whether candidate bit (0 for +1, 1 for -1) at (r, c) passes level 1 and level 2.
inline std::pair<bool, bool> test_candidate(
    int r, int c, uint8_t bit,
    const uint8_t rmask[8], const uint8_t rval[8],
    const uint8_t cmask[8], const uint8_t cval[8]) {
    uint8_t new_rm = static_cast<uint8_t>(rmask[r] | (1u << c));
    uint8_t new_rv = static_cast<uint8_t>((rval[r] & ~(1u << c)) | (bit << c));
    uint8_t new_cm = static_cast<uint8_t>(cmask[c] | (1u << r));
    uint8_t new_cv = static_cast<uint8_t>((cval[c] & ~(1u << r)) | (bit << r));

    bool ok1 = true;
    for (int r2 = 0; r2 < 8; ++r2) {
        if (r2 == r) continue;
        if (!pair_ok_8(new_rm, new_rv, rmask[r2], rval[r2])) {
            ok1 = false;
            break;
        }
    }
    if (ok1) {
        for (int c2 = 0; c2 < 8; ++c2) {
            if (c2 == c) continue;
            if (!pair_ok_8(new_cm, new_cv, cmask[c2], cval[c2])) {
                ok1 = false;
                break;
            }
        }
    }
    bool ok2 = ok1;
    if (ok2) {
        for (int r1 = 0; r1 < 8 && ok2; ++r1) {
            if (r1 == r) continue;
            for (int r2 = r1 + 1; r2 < 8; ++r2) {
                if (r2 == r) continue;
                if (!triple_ok_8(new_rm, new_rv, rmask[r1], rval[r1], rmask[r2], rval[r2])) {
                    ok2 = false;
                    break;
                }
            }
        }
        for (int c1 = 0; c1 < 8 && ok2; ++c1) {
            if (c1 == c) continue;
            for (int c2 = c1 + 1; c2 < 8; ++c2) {
                if (c2 == c) continue;
                if (!triple_ok_8(new_cm, new_cv, cmask[c1], cval[c1], cmask[c2], cval[c2])) {
                    ok2 = false;
                    break;
                }
            }
        }
    }
    return {ok1, ok2};
}

EvalResult eval_matrix(const Mat8& H, const Order& ord, bool check_true_sign = false) {
    uint8_t rmask[8] = {}, rval[8] = {};
    uint8_t cmask[8] = {}, cval[8] = {};
    int f1 = 0, f2 = 0;
    uint64_t mask1 = 0, mask2 = 0;
    bool true_ok = true;

    for (int step = 0; step < 64; ++step) {
        int r = ord[step].first;
        int c = ord[step].second;
        uint8_t true_bit = static_cast<uint8_t>((H[r] >> c) & 1u);
        uint8_t wrong_bit = static_cast<uint8_t>(true_bit ^ 1u);

        if (check_true_sign) {
            auto [tok1, tok2] = test_candidate(r, c, true_bit, rmask, rval, cmask, cval);
            if (!tok1 || !tok2) true_ok = false;
        }
        auto [ok1, ok2] = test_candidate(r, c, wrong_bit, rmask, rval, cmask, cval);
        if (!ok1) {
            ++f1;
            mask1 |= (uint64_t(1) << (r * 8 + c));
        }
        if (!ok2) {
            ++f2;
            mask2 |= (uint64_t(1) << (r * 8 + c));
        }

        rmask[r] = static_cast<uint8_t>(rmask[r] | (1u << c));
        rval[r] = static_cast<uint8_t>((rval[r] & ~(1u << c)) | (true_bit << c));
        cmask[c] = static_cast<uint8_t>(cmask[c] | (1u << r));
        cval[c] = static_cast<uint8_t>((cval[c] & ~(1u << r)) | (true_bit << r));
    }
    return {f1, f2, mask1, mask2, true_ok};
}

Frac make_prob_8(__uint128_t sum_pow2) {
    const __uint128_t DEN = (__uint128_t(1) << 49);
    __uint128_t a = sum_pow2, b = DEN;
    while (b != 0) {
        __uint128_t t = a % b;
        a = b;
        b = t;
    }
    uint64_t num = static_cast<uint64_t>(sum_pow2 / a);
    uint64_t den = static_cast<uint64_t>(DEN / a);
    return {num, den};
}

bool self_test_sign_flip_invariance(const std::vector<Mat8>& mats,
                                    const std::vector<Order>& orders) {
    if (mats.empty()) return false;
    uint64_t rng = 0x123456789abcdef1ULL;
    auto next_u64 = [&]() {
        rng ^= rng >> 12;
        rng ^= rng << 25;
        rng ^= rng >> 27;
        return rng * 0x2545f4914f6cdd1dULL;
    };
    for (int t = 0; t < 200; ++t) {
        const Mat8& H = mats[next_u64() % mats.size()];
        uint8_t rflip = static_cast<uint8_t>(next_u64() & 0xFFu);
        uint8_t cflip = static_cast<uint8_t>(next_u64() & 0xFFu);
        Mat8 Hf{};
        for (int r = 0; r < 8; ++r) {
            uint8_t rf = ((rflip >> r) & 1u) ? 0xFFu : 0x00u;
            Hf[r] = static_cast<uint8_t>(H[r] ^ cflip ^ rf);
        }
        const Order& ord = orders[t % orders.size()];
        EvalResult e1 = eval_matrix(H, ord, true);
        EvalResult e2 = eval_matrix(Hf, ord, true);
        if (!e1.true_always_passed || !e2.true_always_passed) return false;
        if (e1.f1 != e2.f1 || e1.f2 != e2.f2 || e1.mask1 != e2.mask1 || e1.mask2 != e2.mask2) {
            return false;
        }
    }
    return true;
}

struct CheckReport {
    bool passed = false;
    std::string reason;
    std::vector<Frac> p1s;
    std::vector<Frac> p2s;
    bool per_matrix_match = true;
};

// Unified checking procedure used for both the real claim and all negative controls.
CheckReport check_claim(
    const std::vector<Mat8>& mats,
    const std::vector<std::pair<std::string, Order>>& orders,
    Frac expected_p1,
    Frac expected_p2,
    bool verify_per_matrix_vs_first) {
    CheckReport rep;
    if (mats.empty()) {
        rep.reason = "empty_matrix_list";
        return rep;
    }

    // Validate every matrix directly from H H^t = 8 I_8 and check uniqueness.
    std::vector<uint64_t> packed;
    packed.reserve(mats.size());
    for (size_t i = 0; i < mats.size(); ++i) {
        if (!verify_dephased_hadamard_8(mats[i])) {
            rep.reason = "invalid_hadamard_matrix_at_" + std::to_string(i);
            return rep;
        }
        uint64_t x = 0;
        for (int r = 0; r < 8; ++r) {
            x |= (static_cast<uint64_t>(mats[i][r]) << (8 * r));
        }
        packed.push_back(x);
    }
    std::sort(packed.begin(), packed.end());
    if (std::adjacent_find(packed.begin(), packed.end()) != packed.end()) {
        rep.reason = "duplicate_hadamard_matrix";
        return rep;
    }

    std::vector<std::pair<uint64_t, uint64_t>> ref_masks;
    if (verify_per_matrix_vs_first) ref_masks.resize(mats.size());

    bool all_prob_match = true;
    for (size_t oi = 0; oi < orders.size(); ++oi) {
        const auto& [name, ord] = orders[oi];
        if (!is_valid_order(ord)) {
            rep.reason = "invalid_order_" + name;
            return rep;
        }
        __uint128_t sum1 = 0;
        __uint128_t sum2 = 0;
        for (size_t i = 0; i < mats.size(); ++i) {
            EvalResult res = eval_matrix(mats[i], ord, i < 50);
            if (!res.true_always_passed) {
                rep.reason = "true_sign_rejected";
                return rep;
            }
            sum1 += (__uint128_t(1) << res.f1);
            sum2 += (__uint128_t(1) << res.f2);
            if (verify_per_matrix_vs_first) {
                if (oi == 0) {
                    ref_masks[i] = {res.mask1, res.mask2};
                } else if (ref_masks[i].first != res.mask1 || ref_masks[i].second != res.mask2) {
                    rep.per_matrix_match = false;
                }
            }
        }
        const __uint128_t DEN = (__uint128_t(1) << 49);
        if (sum1 > DEN || sum2 > DEN) {
            rep.reason = "probability_exceeds_1";
            return rep;
        }
        Frac p1 = make_prob_8(sum1);
        Frac p2 = make_prob_8(sum2);
        rep.p1s.push_back(p1);
        rep.p2s.push_back(p2);
        if (!(p1 == expected_p1) || !(p2 == expected_p2)) {
            all_prob_match = false;
        }
    }

    if (!all_prob_match) {
        rep.reason = "probability_mismatch";
        return rep;
    }
    if (verify_per_matrix_vs_first && !rep.per_matrix_match) {
        rep.reason = "per_matrix_forced_set_mismatch";
        return rep;
    }
    rep.passed = true;
    rep.reason = "ok";
    return rep;
}

} // namespace

int main() {
    // 1. Independent self-test of bitmask triple criterion against raw orthogonality DP.
    bool dp_ok = self_test_triple_criterion();
    std::cout << "DP self-test (500 random 3x8 boards): " << (dp_ok ? "PASS" : "FAIL") << "\n";

    // 2. Exhaustively enumerate all dephased order-8 Hadamard matrices.
    Enumerator enumerator;
    std::vector<Mat8> mats = enumerator.run();
    std::cout << "Enumerated dephased H_8 matrices: " << mats.size() << "\n";

    // 3. Build visiting orders and verify increasingness properties.
    Order rows = make_rows();
    Order squares = make_squares();
    Order triangles = make_triangles();
    Order triangles_rev = make_triangles_row_reversed();
    Order cols = make_columns();
    Order snake = make_snake();

    bool order_props_ok =
        is_increasing_order(rows) &&
        is_increasing_order(squares) &&
        !is_increasing_order(triangles) &&
        is_increasing_order(triangles_rev) &&
        is_increasing_order(cols) &&
        !is_increasing_order(snake);
    std::cout << "Order property check: " << (order_props_ok ? "PASS" : "FAIL") << "\n";

    // 4. Verify line-sign-flip invariance on 200 random signed matrices.
    bool flip_ok = self_test_sign_flip_invariance(mats, {rows, squares, triangles, snake});
    std::cout << "Line sign-flip invariance (200 trials): " << (flip_ok ? "PASS" : "FAIL") << "\n";

    const Frac claimed_p1{3411, 65536};
    const Frac claimed_p2{2033, 2048};

    // 5. Main check: exact probabilities for Rows, Squares, Triangles (Figure 3).
    std::vector<std::pair<std::string, Order>> fig3_orders = {
        {"Rows", rows},
        {"Squares", squares},
        {"Triangles", triangles},
    };
    CheckReport main_rep = check_claim(mats, fig3_orders, claimed_p1, claimed_p2, false);
    for (size_t i = 0; i < fig3_orders.size() && i < main_rep.p1s.size(); ++i) {
        std::cout << "Order " << fig3_orders[i].first
                  << ": p1=" << main_rep.p1s[i].str()
                  << ", p2=" << main_rep.p2s[i].str() << "\n";
    }
    std::cout << "Main claim check: " << (main_rep.passed ? "PASS" : "FAIL")
              << " (" << main_rep.reason << ")\n";

    // 6. Per-matrix forced-cell equality across increasing orders at order 8.
    std::vector<std::pair<std::string, Order>> inc_orders = {
        {"Rows", rows},
        {"Squares", squares},
        {"Triangles_rev", triangles_rev},
        {"Columns", cols},
    };
    CheckReport inc_rep = check_claim(mats, inc_orders, claimed_p1, claimed_p2, true);
    std::cout << "Per-matrix invariance across 4 increasing orders: "
              << (inc_rep.passed ? "PASS" : "FAIL")
              << " (" << inc_rep.reason << ")\n";

    // 7. Negative controls using the exact same check_claim procedure.
    // Control 1: Corrupted (non-increasing) visiting order (Snake).
    CheckReport ctrl_snake = check_claim(mats, {{"Snake", snake}}, claimed_p1, claimed_p2, false);
    std::cout << "Negative control 1 (Snake order): "
              << (ctrl_snake.passed ? "ACCEPTED" : "REJECTED")
              << " (" << ctrl_snake.reason << ")";
    if (!ctrl_snake.p1s.empty()) {
        std::cout << " p1=" << ctrl_snake.p1s[0].str()
                  << ", p2=" << ctrl_snake.p2s[0].str();
    }
    std::cout << "\n";

    // Control 2: Shifted claimed target probabilities.
    const Frac shifted_p1{3413, 65536};
    const Frac shifted_p2{2031, 2048};
    CheckReport ctrl_shift = check_claim(mats, {{"Rows", rows}}, shifted_p1, shifted_p2, false);
    std::cout << "Negative control 2 (shifted target 3413/65536, 2031/2048): "
              << (ctrl_shift.passed ? "ACCEPTED" : "REJECTED")
              << " (" << ctrl_shift.reason << ")\n";

    // Control 3: Corrupted Hadamard matrix (one entry flipped).
    std::vector<Mat8> bad_mats = mats;
    if (!bad_mats.empty()) bad_mats[0][7] ^= static_cast<uint8_t>(1u << 7);
    CheckReport ctrl_bad_mat = check_claim(bad_mats, {{"Rows", rows}}, claimed_p1, claimed_p2, false);
    std::cout << "Negative control 3 (corrupted matrix): "
              << (ctrl_bad_mat.passed ? "ACCEPTED" : "REJECTED")
              << " (" << ctrl_bad_mat.reason << ")\n";

    bool self_tests_ok = dp_ok && order_props_ok && flip_ok && (mats.size() == 151200);
    bool holds = self_tests_ok && main_rep.passed && inc_rep.passed;
    bool control_rejected = !ctrl_snake.passed && !ctrl_shift.passed && !ctrl_bad_mat.passed;

    std::ostringstream nums;
    nums << "dephased_H8=" << mats.size();
    if (main_rep.p1s.size() == 3) {
        nums << ", Rows=(" << main_rep.p1s[0].str() << "," << main_rep.p2s[0].str() << ")"
             << ", Squares=(" << main_rep.p1s[1].str() << "," << main_rep.p2s[1].str() << ")"
             << ", Triangles=(" << main_rep.p1s[2].str() << "," << main_rep.p2s[2].str() << ")";
    }
    if (!ctrl_snake.p1s.empty()) {
        nums << ", Snake_ctrl=(" << ctrl_snake.p1s[0].str() << "," << ctrl_snake.p2s[0].str() << ")";
    }
    nums << ", per_matrix_increasing_eq=" << (inc_rep.per_matrix_match ? "true" : "false");

    std::cout << "{\"result\": \"" << (holds ? "HOLDS" : "FAILS")
              << "\", \"checked\": \"Exact enumeration of all 151200 dephased (all 4954521600 labelled) order-8 Hadamard matrices; exact pair-test and triple-test success probabilities for Rows, Squares, Triangles; per-matrix forced-cell equality across Rows, Squares, row-reversed Triangles, Columns; DP self-test and sign-flip invariance\""
              << ", \"not_checked\": \"Increasing-order invariance for general orders N > 8 or all ~10^22 increasing orders at N=8\""
              << ", \"control\": \"" << (control_rejected ? "REJECTED" : "ACCEPTED")
              << "\", \"numbers\": \"" << nums.str() << "\"}\n";

    return 0;
}
