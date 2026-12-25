#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

namespace {

// ============================================================================
// Common GF(2) and bit-parallel utilities
// ============================================================================

inline uint64_t xor_shift_mask(uint64_t m, uint8_t s) {
    if (s & 1)  m = ((m & 0x5555555555555555ULL) << 1)  | ((m & 0xAAAAAAAAAAAAAAAAULL) >> 1);
    if (s & 2)  m = ((m & 0x3333333333333333ULL) << 2)  | ((m & 0xCCCCCCCCCCCCCCCCULL) >> 2);
    if (s & 4)  m = ((m & 0x0F0F0F0F0F0F0F0FULL) << 4)  | ((m & 0xF0F0F0F0F0F0F0F0ULL) >> 4);
    if (s & 8)  m = ((m & 0x00FF00FF00FF00FFULL) << 8)  | ((m & 0xFF00FF00FF00FF00ULL) >> 8);
    if (s & 16) m = ((m & 0x0000FFFF0000FFFFULL) << 16) | ((m & 0xFFFF0000FFFF0000ULL) >> 16);
    if (s & 32) m = (m << 32) | (m >> 32);
    return m;
}

int rank_gf2(std::vector<uint32_t> rows, int cols) {
    int r = 0;
    const int n = static_cast<int>(rows.size());
    for (int col = 0; col < cols && r < n; ++col) {
        int piv = -1;
        for (int i = r; i < n; ++i) {
            if ((rows[i] >> col) & 1u) {
                piv = i;
                break;
            }
        }
        if (piv == -1) continue;
        std::swap(rows[r], rows[piv]);
        for (int i = r + 1; i < n; ++i) {
            if ((rows[i] >> col) & 1u) rows[i] ^= rows[r];
        }
        ++r;
    }
    return r;
}

bool invert_bin6(std::array<uint8_t, 6> a, std::array<uint8_t, 6>& inv) {
    for (int i = 0; i < 6; ++i) inv[i] = static_cast<uint8_t>(1u << i);
    for (int col = 0; col < 6; ++col) {
        int piv = -1;
        for (int i = col; i < 6; ++i) {
            if ((a[i] >> col) & 1u) {
                piv = i;
                break;
            }
        }
        if (piv == -1) return false;
        std::swap(a[col], a[piv]);
        std::swap(inv[col], inv[piv]);
        for (int i = 0; i < 6; ++i) {
            if (i != col && ((a[i] >> col) & 1u)) {
                a[i] ^= a[col];
                inv[i] ^= inv[col];
            }
        }
    }
    return true;
}

std::array<uint8_t, 6> matmul_bin6(const std::array<uint8_t, 6>& A,
                                   const std::array<uint8_t, 6>& B) {
    std::array<uint8_t, 6> C = {};
    for (int i = 0; i < 6; ++i) {
        uint8_t row = 0;
        for (int k = 0; k < 6; ++k) {
            if ((A[i] >> k) & 1u) row ^= B[k];
        }
        C[i] = row;
    }
    return C;
}

std::vector<uint16_t> build_subsets_up_to_3(int n, bool include_empty) {
    std::vector<uint16_t> subs;
    if (include_empty) subs.push_back(0);
    for (int i = 0; i < n; ++i) subs.push_back(static_cast<uint16_t>(1u << i));
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            subs.push_back(static_cast<uint16_t>((1u << i) | (1u << j)));
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            for (int k = j + 1; k < n; ++k)
                subs.push_back(static_cast<uint16_t>((1u << i) | (1u << j) | (1u << k)));
    return subs;
}

// ============================================================================
// Part 1: Explicit 10-qubit witness S_* (Theorem thm:witness10 / app:witness10)
// ============================================================================

struct F8 {
    // F_8 = F_2[a] / (a^3 + a + 1), bit 0 = 1, bit 1 = a, bit 2 = a^2.
    static uint8_t mul(uint8_t u, uint8_t v) {
        uint8_t r = 0;
        for (int i = 0; i < 3; ++i) {
            if ((v >> i) & 1u) r ^= static_cast<uint8_t>(u << i);
        }
        if (r & 16u) r ^= static_cast<uint8_t>(0b10110u);
        if (r & 8u)  r ^= static_cast<uint8_t>(0b01011u);
        return r;
    }

    static uint8_t tr(uint8_t u) {
        uint8_t u2 = mul(u, u);
        uint8_t u4 = mul(u2, u2);
        return static_cast<uint8_t>(u ^ u2 ^ u4);
    }
};

struct F64 {
    // F_64 = F_8(w), w^2 + w + 1 = 0, element x + w*y.
    uint8_t x = 0;
    uint8_t y = 0;

    bool operator==(const F64& o) const { return x == o.x && y == o.y; }

    static F64 mul(F64 a, F64 b) {
        uint8_t xx = F8::mul(a.x, b.x);
        uint8_t xy = F8::mul(a.x, b.y);
        uint8_t yx = F8::mul(a.y, b.x);
        uint8_t yy = F8::mul(a.y, b.y);
        return {static_cast<uint8_t>(xx ^ yy),
                static_cast<uint8_t>(xy ^ yx ^ yy)};
    }

    static F64 pow3(F64 a) { return mul(mul(a, a), a); }
};

struct Witness10Report {
    bool printed_matches_S_star = false;
    bool algebraic_matches_printed = false;
    bool algebraic_matches_S_star = false;
    bool trace_det_matches_11_triples = false;
    bool proj30_pure_syndrome_ok = false;
    bool omega_identities_ok = false;
    bool quad6_weight_ok = false;
    bool lemma_detsections_ok = false;
    int sum_Df = 0;
    int pair_line_directions = 0;
    int collinear_zero_sum_quads = 0;
    int min_nonzero_quad6_weight = 64;
    int weight16_quad6_count = 0;
    bool ctrl_corrupt_bit_rejected = false;
    bool ctrl_drop_one_rejected = false;
    bool ctrl_corrupt_target_rejected = false;
    bool ctrl_quad6_shifted_rejected = false;
};

Witness10Report check_witness10() {
    Witness10Report rep;
    const auto subsets = build_subsets_up_to_3(10, false); // 175 coordinates

    // 12 triples of S_* from eq. (eq:witness10), 1-indexed -> 0-indexed:
    // 147, 158, 169, 248, 257, 259, 267, 349, 357, 368, 369, {8,9,10}
    const std::array<std::array<int, 3>, 12> star_triples = {{
        {0, 3, 6}, {0, 4, 7}, {0, 5, 8},
        {1, 3, 7}, {1, 4, 6}, {1, 4, 8}, {1, 5, 6},
        {2, 3, 8}, {2, 4, 6}, {2, 5, 7}, {2, 5, 8},
        {7, 8, 9}
    }};

    std::vector<uint8_t> target(subsets.size(), 0);
    for (const auto& t : star_triples) {
        uint16_t m = static_cast<uint16_t>((1u << t[0]) | (1u << t[1]) | (1u << t[2]));
        auto it = std::find(subsets.begin(), subsets.end(), m);
        target[static_cast<size_t>(it - subsets.begin())] = 1;
    }

    auto verify_decomposition = [&](const std::vector<uint16_t>& vecs,
                                    const std::vector<uint8_t>& expected_tensor) -> bool {
        std::vector<uint8_t> out(subsets.size(), 0);
        for (uint16_t v : vecs) {
            if (v == 0 || v >= 1024) return false;
            for (size_t idx = 0; idx < subsets.size(); ++idx) {
                if ((v & subsets[idx]) == subsets[idx]) out[idx] ^= 1;
            }
        }
        return out == expected_tensor;
    };

    // 31 cube vectors printed at the end of Appendix app:witness10
    const std::vector<uint16_t> printed_31 = {
        65, 66, 88, 90, 120, 121, 158, 172, 178, 201, 211,
        228, 245, 247, 252, 284, 298, 310, 330, 341, 345, 351,
        354, 379, 389, 392, 397, 512, 640, 768, 896
    };

    std::vector<uint16_t> sorted_printed = printed_31;
    std::sort(sorted_printed.begin(), sorted_printed.end());
    bool all_distinct =
        (std::adjacent_find(sorted_printed.begin(), sorted_printed.end()) == sorted_printed.end());
    rep.printed_matches_S_star =
        all_distinct && (printed_31.size() == 31) && verify_decomposition(printed_31, target);

    // Negative controls on the exact same tensor decomposition verifier
    auto corrupt_bit = printed_31;
    corrupt_bit[0] ^= 1u;
    rep.ctrl_corrupt_bit_rejected = !verify_decomposition(corrupt_bit, target);

    auto drop_one = printed_31;
    drop_one.pop_back();
    rep.ctrl_drop_one_rejected = !verify_decomposition(drop_one, target);

    auto corrupt_target = target;
    corrupt_target[0] ^= 1u;
    rep.ctrl_corrupt_target_rejected = !verify_decomposition(printed_31, corrupt_target);

    // Independent F_8 / F_64 algebraic construction from Appendix app:witness10
    const std::array<uint8_t, 3> A = {1, 2, 5}; // 1, a, a^{-1}
    const std::array<uint8_t, 3> B = {
        F8::mul(3, A[0]), F8::mul(3, A[1]), F8::mul(3, A[2])
    };
    std::array<uint8_t, 3> C = {0, 0, 0};
    for (int k = 0; k < 3; ++k) {
        for (uint8_t cand = 0; cand < 8; ++cand) {
            bool ok = true;
            for (int j = 0; j < 3; ++j) {
                if (F8::tr(F8::mul(B[j], cand)) != (j == k ? 1 : 0)) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                C[k] = cand;
                break;
            }
        }
    }

    // Verify Tr(A_i B_j C_k) yields the exact first 11 triples of S_*
    std::vector<uint16_t> alg_triples;
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            for (int k = 0; k < 3; ++k)
                if (F8::tr(F8::mul(F8::mul(A[i], B[j]), C[k])))
                    alg_triples.push_back(static_cast<uint16_t>(
                        (1u << i) | (1u << (3 + j)) | (1u << (6 + k))));
    std::vector<uint16_t> expected_11;
    for (int t = 0; t < 11; ++t)
        expected_11.push_back(static_cast<uint16_t>(
            (1u << star_triples[t][0]) | (1u << star_triples[t][1]) |
            (1u << star_triples[t][2])));
    std::sort(alg_triples.begin(), alg_triples.end());
    std::sort(expected_11.begin(), expected_11.end());
    rep.trace_det_matches_11_triples = (alg_triples == expected_11);

    // Construct H, G, r_h, c, and the 31 points from eq. (eq:detpoints)
    std::vector<uint8_t> H, G;
    for (uint8_t h = 1; h < 8; ++h) {
        if (F8::tr(h) == 0) {
            H.push_back(h);
            G.push_back(static_cast<uint8_t>(1u ^ h));
        }
    }
    const F64 r_a = {F8::mul(2, 2), 1};
    const F64 c = F64::mul({4, 0}, r_a);

    auto encode_pt = [&](uint8_t x, uint8_t y, uint8_t z, uint8_t tau) -> uint16_t {
        uint16_t bits = 0;
        for (int i = 0; i < 3; ++i) {
            if (F8::tr(F8::mul(A[i], x))) bits |= static_cast<uint16_t>(1u << i);
            if (F8::tr(F8::mul(B[i], y))) bits |= static_cast<uint16_t>(1u << (3 + i));
            if (F8::tr(F8::mul(C[i], z))) bits |= static_cast<uint16_t>(1u << (6 + i));
        }
        if (tau) bits |= static_cast<uint16_t>(1u << 9);
        return bits;
    };

    std::vector<uint16_t> alg_31;
    std::vector<std::array<uint8_t, 3>> proj30;
    for (uint8_t h : H) {
        F64 r_h = {F8::mul(h, h), 1};
        for (uint8_t sx = 0; sx < 8; ++sx) {
            for (uint8_t sy = 0; sy < 8; ++sy) {
                if (sx == 0 && sy == 0) continue;
                F64 s = {sx, sy};
                if (F64::mul(c, F64::pow3(s)) == r_h) {
                    for (uint8_t d : G) {
                        F64 w = F64::mul({d, 0}, s);
                        uint8_t z = static_cast<uint8_t>(
                            (1u ^ h) ^ (d == static_cast<uint8_t>(1u ^ h) ? 1u : 0u));
                        alg_31.push_back(encode_pt(w.x, w.y, z, 0));
                        proj30.push_back({w.x, w.y, z});
                    }
                }
            }
        }
    }
    alg_31.push_back(encode_pt(0, 0, 0, 1));
    for (uint8_t h : H) {
        alg_31.push_back(encode_pt(0, 0, h, 1));
        proj30.push_back({0, 0, h});
    }

    std::sort(alg_31.begin(), alg_31.end());
    rep.algebraic_matches_printed = (alg_31 == sorted_printed);
    rep.algebraic_matches_S_star = verify_decomposition(alg_31, target);

    // Check that proj30 is a 30-point pure 9-variable support for Tr det
    {
        std::vector<uint16_t> p9;
        for (const auto& p : proj30) p9.push_back(encode_pt(p[0], p[1], p[2], 0));
        auto p9_sorted = p9;
        std::sort(p9_sorted.begin(), p9_sorted.end());
        bool p9_distinct = (p9.size() == 30) &&
                           (std::adjacent_find(p9_sorted.begin(), p9_sorted.end()) == p9_sorted.end());
        const auto subs9 = build_subsets_up_to_3(9, true); // 130 subsets including empty
        std::vector<uint8_t> got9(subs9.size(), 0), exp9(subs9.size(), 0);
        for (uint16_t v : p9) {
            for (size_t idx = 0; idx < subs9.size(); ++idx) {
                if ((v & subs9[idx]) == subs9[idx]) got9[idx] ^= 1;
            }
        }
        for (uint16_t m : expected_11) {
            auto it = std::find(subs9.begin(), subs9.end(), m);
            exp9[static_cast<size_t>(it - subs9.begin())] = 1;
        }
        rep.proj30_pure_syndrome_ok = p9_distinct && (got9 == exp9);
    }

    // Check finite algebraic facts used in the lower-bound proof of Theorem thm:witness10
    bool om_ok = true;
    for (uint8_t x = 0; x < 8; ++x) {
        if ((F8::mul(x, x) ^ x ^ 1u) == 0) om_ok = false; // X^2 + X + 1 irreducible in F_8
    }
    const std::array<std::array<uint8_t, 2>, 6> basis_k2 = {{
        {1, 0}, {2, 0}, {4, 0}, {0, 1}, {0, 2}, {0, 4}
    }};
    std::vector<std::array<uint8_t, 2>> k_lines;
    k_lines.push_back({0, 1});
    for (uint8_t y0 = 0; y0 < 8; ++y0) k_lines.push_back({1, y0});

    for (uint8_t lam = 1; lam < 8; ++lam) {
        std::array<uint8_t, 6> Om = {};
        for (int r = 0; r < 6; ++r) {
            for (int s = 0; s < 6; ++s) {
                uint8_t det = static_cast<uint8_t>(
                    F8::mul(basis_k2[r][0], basis_k2[s][1]) ^
                    F8::mul(basis_k2[r][1], basis_k2[s][0]));
                if (F8::tr(F8::mul(lam, det))) Om[r] |= static_cast<uint8_t>(1u << s);
            }
        }
        std::array<uint8_t, 6> Om_inv = {};
        if (!invert_bin6(Om, Om_inv)) om_ok = false;
        for (const auto& dir : k_lines) {
            uint8_t px = F8::mul(B[1], dir[0]), py = F8::mul(B[1], dir[1]);
            uint8_t qx = F8::mul(B[2], dir[0]), qy = F8::mul(B[2], dir[1]);
            std::array<uint8_t, 6> M = {};
            for (int r = 0; r < 6; ++r) {
                uint8_t pr = F8::tr(static_cast<uint8_t>(
                    F8::mul(basis_k2[r][0], px) ^ F8::mul(basis_k2[r][1], py)));
                uint8_t qr = F8::tr(static_cast<uint8_t>(
                    F8::mul(basis_k2[r][0], qx) ^ F8::mul(basis_k2[r][1], qy)));
                for (int s = 0; s < 6; ++s) {
                    uint8_t ps = F8::tr(static_cast<uint8_t>(
                        F8::mul(basis_k2[s][0], px) ^ F8::mul(basis_k2[s][1], py)));
                    uint8_t qs = F8::tr(static_cast<uint8_t>(
                        F8::mul(basis_k2[s][0], qx) ^ F8::mul(basis_k2[s][1], qy)));
                    if ((pr & qs) ^ (qr & ps)) M[r] |= static_cast<uint8_t>(1u << s);
                }
            }
            auto prod = matmul_bin6(matmul_bin6(M, Om_inv), M);
            for (int r = 0; r < 6; ++r)
                if (prod[r] != 0) om_ok = false;
            std::vector<uint32_t> sum_rows(6);
            for (int r = 0; r < 6; ++r) sum_rows[r] = static_cast<uint32_t>(Om[r] ^ M[r]);
            if (rank_gf2(sum_rows, 6) != 6) om_ok = false;
        }
    }
    rep.omega_identities_ok = om_ok;

    // Exhaustive check of all 2^22 quadratic Boolean functions on F_2^6:
    // nonzero => weight >= 16, and weight == 16 <=> affine 4-space (2604 of them).
    std::array<uint64_t, 6> lin_basis = {};
    for (int i = 0; i < 6; ++i) {
        uint64_t tt = 0;
        for (int x = 0; x < 64; ++x)
            if ((x >> i) & 1) tt |= (1ULL << x);
        lin_basis[i] = tt;
    }
    std::array<uint64_t, 64> lin_tt = {};
    for (int m = 0; m < 64; ++m) {
        uint64_t tt = 0;
        for (int i = 0; i < 6; ++i)
            if ((m >> i) & 1) tt ^= lin_basis[i];
        lin_tt[m] = tt;
    }
    std::array<uint64_t, 15> quad_basis = {};
    int qb = 0;
    for (int i = 0; i < 6; ++i)
        for (int j = i + 1; j < 6; ++j)
            quad_basis[qb++] = lin_basis[i] & lin_basis[j];

    bool q6_ok = true;
    int min_w = 64;
    int w16_cnt = 0;
    for (int qm = 0; qm < (1 << 15); ++qm) {
        uint64_t qtt = 0;
        for (int i = 0; i < 15; ++i)
            if ((qm >> i) & 1) qtt ^= quad_basis[i];
        for (int lm = 0; lm < 64; ++lm) {
            uint64_t base = qtt ^ lin_tt[lm];
            for (int c0 = 0; c0 < 2; ++c0) {
                uint64_t tt = c0 ? ~base : base;
                if (tt == 0) continue;
                int w = std::popcount(tt);
                if (w < min_w) min_w = w;
                if (w < 16) {
                    q6_ok = false;
                } else if (w == 16) {
                    ++w16_cnt;
                    int p0 = std::countr_zero(tt);
                    uint64_t shifted = xor_shift_mask(tt, static_cast<uint8_t>(p0));
                    int pts[16], cnt = 0;
                    uint64_t tmp = shifted;
                    while (tmp) {
                        pts[cnt++] = std::countr_zero(tmp);
                        tmp &= tmp - 1;
                    }
                    for (int a = 0; a < 16; ++a)
                        for (int b = a + 1; b < 16; ++b)
                            if (!((shifted >> (pts[a] ^ pts[b])) & 1ULL)) q6_ok = false;
                }
            }
        }
    }
    rep.min_nonzero_quad6_weight = min_w;
    rep.weight16_quad6_count = w16_cnt;
    rep.quad6_weight_ok = q6_ok && (min_w == 16) && (w16_cnt == 2604);
    rep.ctrl_quad6_shifted_rejected = !(min_w >= 17);

    // Check Lemma lem:detsections plane-section & line-projection properties on proj30
    std::vector<std::array<uint8_t, 3>> dirs;
    dirs.push_back({0, 0, 1});
    for (uint8_t v2 = 0; v2 < 8; ++v2) dirs.push_back({0, 1, v2});
    for (uint8_t v1 = 0; v1 < 8; ++v1)
        for (uint8_t v2 = 0; v2 < 8; ++v2) dirs.push_back({1, v1, v2});

    bool planes_ok = (proj30.size() == 30 && dirs.size() == 73);
    int sum_Df = 0;
    const std::array<int, 8> type1 = {0, 4, 4, 4, 4, 4, 4, 6};
    const std::array<int, 8> typeB = {0, 0, 4, 4, 4, 6, 6, 6};
    const std::array<int, 8> typeC = {0, 0, 0, 4, 6, 6, 6, 8};

    for (const auto& f : dirs) {
        std::array<int, 8> cnt = {};
        std::array<std::array<uint8_t, 3>, 8> vec_sum = {};
        for (const auto& p : proj30) {
            uint8_t t = static_cast<uint8_t>(
                F8::mul(f[0], p[0]) ^ F8::mul(f[1], p[1]) ^ F8::mul(f[2], p[2]));
            ++cnt[t];
            vec_sum[t][0] ^= p[0];
            vec_sum[t][1] ^= p[1];
            vec_sum[t][2] ^= p[2];
        }
        int Df = 0;
        for (int t = 0; t < 8; ++t) {
            if (cnt[t] & 1) planes_ok = false;
            if (vec_sum[t] != vec_sum[0]) planes_ok = false;
            int d = cnt[t] / 2 - 2;
            Df += d * d;
        }
        sum_Df += Df;
        bool b_zero = (vec_sum[0][0] == 0 && vec_sum[0][1] == 0 && vec_sum[0][2] == 0);
        auto sorted_cnt = cnt;
        std::sort(sorted_cnt.begin(), sorted_cnt.end());
        if (b_zero) {
            if (sorted_cnt != type1 && sorted_cnt != typeB && sorted_cnt != typeC)
                planes_ok = false;
        } else {
            for (int cval : cnt)
                if (cval != 2 && cval != 4 && cval != 6) planes_ok = false;
            if (Df > 5) planes_ok = false;
        }
    }
    rep.sum_Df = sum_Df;
    if (sum_Df != 461) planes_ok = false;

    for (const auto& d : dirs) {
        std::array<int, 64> cnt = {};
        for (const auto& p : proj30) {
            uint8_t q0 = 0, q1 = 0;
            if (d[0] == 1) {
                q0 = static_cast<uint8_t>(p[1] ^ F8::mul(d[1], p[0]));
                q1 = static_cast<uint8_t>(p[2] ^ F8::mul(d[2], p[0]));
            } else if (d[1] == 1) {
                q0 = p[0];
                q1 = static_cast<uint8_t>(p[2] ^ F8::mul(d[2], p[1]));
            } else {
                q0 = p[0];
                q1 = p[1];
            }
            ++cnt[q0 | (q1 << 3)];
        }
        bool all_pairs = true;
        std::vector<uint8_t> Y;
        for (int idx = 0; idx < 64; ++idx) {
            if (cnt[idx] == 2) Y.push_back(static_cast<uint8_t>(idx));
            else if (cnt[idx] != 0) all_pairs = false;
        }
        if (all_pairs && Y.size() == 15) {
            ++rep.pair_line_directions;
            for (size_t i0 = 0; i0 < 15; ++i0)
                for (size_t i1 = i0 + 1; i1 < 15; ++i1)
                    for (size_t i2 = i1 + 1; i2 < 15; ++i2)
                        for (size_t i3 = i2 + 1; i3 < 15; ++i3) {
                            if ((Y[i0] ^ Y[i1] ^ Y[i2] ^ Y[i3]) == 0) {
                                uint8_t x0 = Y[i0] & 7u, y0 = Y[i0] >> 3;
                                uint8_t dx1 = (Y[i1] & 7u) ^ x0, dy1 = (Y[i1] >> 3) ^ y0;
                                uint8_t dx2 = (Y[i2] & 7u) ^ x0, dy2 = (Y[i2] >> 3) ^ y0;
                                uint8_t det = static_cast<uint8_t>(
                                    F8::mul(dx1, dy2) ^ F8::mul(dy1, dx2));
                                if (det == 0) ++rep.collinear_zero_sum_quads;
                            }
                        }
        }
    }
    rep.lemma_detsections_ok =
        planes_ok && (rep.pair_line_directions >= 2) && (rep.collinear_zero_sum_quads == 0);

    return rep;
}

// ============================================================================
// Part 2: Exact Cayley-graph diameters D(1..5), RM(n-4,n) kernel & radii (n=4,5)
// ============================================================================

struct BFSResult {
    int diameter = -1;
    uint64_t visited = 0;
};

BFSResult exact_bfs_small(int dim, const std::vector<uint32_t>& gens) {
    const uint32_t N = 1u << dim;
    std::vector<int8_t> dist(N, -1);
    std::vector<uint32_t> q;
    q.reserve(N);
    dist[0] = 0;
    q.push_back(0);
    int max_d = 0;
    for (size_t head = 0; head < q.size(); ++head) {
        uint32_t u = q[head];
        int8_t nd = static_cast<int8_t>(dist[u] + 1);
        for (uint32_t g : gens) {
            uint32_t v = u ^ g;
            if (dist[v] == -1) {
                dist[v] = nd;
                if (nd > max_d) max_d = nd;
                q.push_back(v);
            }
        }
    }
    return {max_d, static_cast<uint64_t>(q.size())};
}

BFSResult exact_bfs_bitparallel(int dim, const std::vector<uint32_t>& gens) {
    const size_t words = static_cast<size_t>(1ULL << (dim - 6));
    std::vector<uint64_t> visited(words, 0);
    std::vector<uint64_t> frontier(words, 0);
    std::vector<uint64_t> next_frontier(words, 0);
    std::vector<uint32_t> active;
    active.reserve(words);

    visited[0] = 1ULL;
    frontier[0] = 1ULL;
    uint64_t total_visited = 1;
    int max_d = 0;

    while (true) {
        active.clear();
        for (uint32_t w = 0; w < words; ++w) {
            if (frontier[w]) active.push_back(w);
        }
        if (active.empty()) break;

        std::fill(next_frontier.begin(), next_frontier.end(), 0ULL);
        for (uint32_t g : gens) {
            const uint32_t g_hi = g >> 6;
            const uint8_t g_lo = static_cast<uint8_t>(g & 63u);
            for (uint32_t w : active) {
                next_frontier[w ^ g_hi] |= xor_shift_mask(frontier[w], g_lo);
            }
        }

        uint64_t newly = 0;
        for (uint32_t w = 0; w < words; ++w) {
            uint64_t nf = next_frontier[w] & ~visited[w];
            frontier[w] = nf;
            if (nf) {
                visited[w] |= nf;
                newly += static_cast<uint64_t>(std::popcount(nf));
            }
        }
        if (newly == 0) break;
        ++max_d;
        total_visited += newly;
    }
    return {max_d, total_visited};
}

struct DiameterReport {
    std::array<int, 5> D = {};
    int rho4 = -1;
    int rho5 = -1;
    bool all_connected = true;
    bool D_matches_paper = false;
    bool rm_kernel_ok = true;
    bool rho_matches_paper = false;
    bool ctrl_D5_shifted_rejected = false;
    bool ctrl_rho5_shifted_rejected = false;
};

DiameterReport check_diameters_and_rm() {
    DiameterReport rep;
    const std::array<int, 5> expected_D = {1, 3, 7, 7, 11};

    for (int n = 1; n <= 5; ++n) {
        const auto subs = build_subsets_up_to_3(n, false);
        const int dim = static_cast<int>(subs.size());
        std::vector<uint32_t> gens;
        gens.reserve((1u << n) - 1);
        for (uint16_t v = 1; v < (1u << n); ++v) {
            uint32_t syn = 0;
            for (int idx = 0; idx < dim; ++idx) {
                if ((v & subs[idx]) == subs[idx]) syn |= (1u << idx);
            }
            gens.push_back(syn);
        }
        BFSResult r = (dim >= 16) ? exact_bfs_bitparallel(dim, gens)
                                  : exact_bfs_small(dim, gens);
        rep.D[n - 1] = r.diameter;
        if (r.visited != (1ULL << dim)) rep.all_connected = false;

        // Check Proposition prop:RM (ker Phi = RM(n-4,n)^*) and Proposition prop:punct (rho_n = D(n)+1)
        if (n == 4 || n == 5) {
            if (rank_gf2(gens, dim) != dim) rep.rm_kernel_ok = false;

            // Basis of RM(n-4, n)^*: constant 1 for n=4; constant 1 and x_0..x_4 for n=5
            std::vector<uint32_t> rm_basis;
            uint32_t all_ones = (1u << ((1u << n) - 1)) - 1u;
            rm_basis.push_back(all_ones);
            if (n == 5) {
                for (int bit = 0; bit < 5; ++bit) {
                    uint32_t cw = 0;
                    for (uint16_t v = 1; v < 32; ++v) {
                        if ((v >> bit) & 1u) cw |= (1u << (v - 1));
                    }
                    rm_basis.push_back(cw);
                }
            }
            for (uint32_t cw : rm_basis) {
                uint32_t img = 0;
                for (uint16_t v = 1; v < (1u << n); ++v) {
                    if ((cw >> (v - 1)) & 1u) img ^= gens[v - 1];
                }
                if (img != 0) rep.rm_kernel_ok = false;
            }
            if (rank_gf2(rm_basis, (1 << n) - 1) != ((1 << n) - 1 - dim))
                rep.rm_kernel_ok = false;

            // Full syndrome BFS (includes constant moment at bit dim and origin v = 0)
            std::vector<uint32_t> full_gens;
            full_gens.reserve(1u << n);
            full_gens.push_back(1u << dim); // origin
            for (uint32_t g : gens) full_gens.push_back(g | (1u << dim));
            BFSResult rf = (dim + 1 >= 16) ? exact_bfs_bitparallel(dim + 1, full_gens)
                                           : exact_bfs_small(dim + 1, full_gens);
            if (rf.visited != (1ULL << (dim + 1))) rep.all_connected = false;
            if (n == 4) rep.rho4 = rf.diameter;
            if (n == 5) rep.rho5 = rf.diameter;
        }
    }

    rep.D_matches_paper = rep.all_connected && (rep.D == expected_D);
    rep.rho_matches_paper = (rep.rho4 == 8) && (rep.rho5 == 12) &&
                            (rep.rho4 == rep.D[3] + 1) && (rep.rho5 == rep.D[4] + 1);
    rep.ctrl_D5_shifted_rejected = !(rep.D[4] <= 10);
    rep.ctrl_rho5_shifted_rejected = !(rep.rho5 <= 11);
    return rep;
}

// ============================================================================
// Part 3: Exhaustive Splitting Lemma check for m = 1..5 (Lemma lem:pair / Sec 7)
// ============================================================================

int alt_matrix_rank(int m, uint16_t mask) {
    std::vector<uint32_t> rows(m, 0);
    int bit = 0;
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if ((mask >> bit) & 1u) {
                rows[i] |= (1u << j);
                rows[j] |= (1u << i);
            }
            ++bit;
        }
    }
    return rank_gf2(rows, m);
}

bool verify_congruence_classes_m5(const std::array<uint16_t, 3>& canon_masks) {
    // Verify every alternating 5x5 matrix A is congruent (C^t A C) to canon_masks[rk/2]
    // with an explicitly constructed invertible C in GL(5, 2).
    auto mask_to_mat = [](uint16_t mask) {
        std::array<std::array<uint8_t, 5>, 5> M = {};
        int bit = 0;
        for (int i = 0; i < 5; ++i) {
            for (int j = i + 1; j < 5; ++j) {
                uint8_t v = static_cast<uint8_t>((mask >> bit) & 1u);
                M[i][j] = v;
                M[j][i] = v;
                ++bit;
            }
        }
        return M;
    };

    for (uint16_t mask = 0; mask < 1024; ++mask) {
        auto A = mask_to_mat(mask);
        auto M = A;
        std::array<uint8_t, 5> col = {1, 2, 4, 8, 16}; // columns of C

        auto swap_idx = [&](int a, int b) {
            if (a == b) return;
            std::swap(col[a], col[b]);
            for (int t = 0; t < 5; ++t) std::swap(M[a][t], M[b][t]);
            for (int t = 0; t < 5; ++t) std::swap(M[t][a], M[t][b]);
        };
        auto add_idx = [&](int src, int dst) {
            col[dst] ^= col[src];
            for (int t = 0; t < 5; ++t) M[dst][t] ^= M[src][t];
            for (int t = 0; t < 5; ++t) M[t][dst] ^= M[t][src];
        };

        int k = 0;
        while (k < 5) {
            int p = -1, q = -1;
            for (int i = k; i < 5 && p == -1; ++i) {
                for (int j = i + 1; j < 5; ++j) {
                    if (M[i][j]) {
                        p = i;
                        q = j;
                        break;
                    }
                }
            }
            if (p == -1) break;
            swap_idx(k, p);
            swap_idx(k + 1, q);
            for (int r = k + 2; r < 5; ++r) {
                if (M[k][r]) add_idx(k + 1, r);
                if (M[k + 1][r]) add_idx(k, r);
            }
            k += 2;
        }

        // Independently verify C is invertible and C^t * A * C == canon_masks[k/2]
        std::vector<uint32_t> c_cols(5);
        for (int j = 0; j < 5; ++j) c_cols[j] = col[j];
        if (rank_gf2(c_cols, 5) != 5) return false;

        auto expected = mask_to_mat(canon_masks[k / 2]);
        for (int i = 0; i < 5; ++i) {
            for (int j = 0; j < 5; ++j) {
                uint8_t entry = 0;
                for (int r = 0; r < 5; ++r) {
                    if (!((col[i] >> r) & 1u)) continue;
                    for (int s = 0; s < 5; ++s) {
                        if (((col[j] >> s) & 1u) && A[r][s]) entry ^= 1u;
                    }
                }
                if (entry != expected[i][j]) return false;
            }
        }
    }
    return true;
}

struct SplittingReport {
    std::array<int, 5> max_lambda = {};
    bool m5_congruence_certified = false;
    bool matches_paper_table = false;
    bool satisfies_lemma_bound = true;
    bool ctrl_m4_shifted_rejected = false;
};

SplittingReport check_splitting_lemma() {
    SplittingReport rep;
    const std::array<int, 5> expected = {0, 2, 4, 6, 6};

    for (int m = 1; m <= 5; ++m) {
        const int pairs = m * (m - 1) / 2;
        const int num_mats = 1 << pairs;
        std::vector<uint8_t> rk(num_mats);
        for (int x = 0; x < num_mats; ++x)
            rk[x] = static_cast<uint8_t>(alt_matrix_rank(m, static_cast<uint16_t>(x)));

        std::vector<uint16_t> A_list;
        if (m <= 4) {
            A_list.resize(num_mats);
            for (int a = 0; a < num_mats; ++a) A_list[a] = static_cast<uint16_t>(a);
        } else {
            // Canonical alternating 5x5 matrices of ranks 0, 2, 4:
            // bit 0 is (0,1); bit 7 is (2,3) since pairs are (0,1..4)=0..3, (1,2..4)=4..6, (2,3)=7
            const std::array<uint16_t, 3> canon5 = {
                0u, static_cast<uint16_t>(1u << 0),
                static_cast<uint16_t>((1u << 0) | (1u << 7))
            };
            rep.m5_congruence_certified = verify_congruence_classes_m5(canon5);
            A_list.assign(canon5.begin(), canon5.end());
        }

        int worst = 0;
        for (uint16_t A : A_list) {
            for (int B = 0; B < num_mats; ++B) {
                int best = 3 * m;
                for (int G = 0; G < num_mats; ++G) {
                    int cost = static_cast<int>(rk[A ^ G]) +
                               static_cast<int>(rk[B ^ G]) +
                               static_cast<int>(rk[G]);
                    if (cost < best) best = cost;
                }
                if (best > worst) worst = best;
            }
        }
        rep.max_lambda[m - 1] = worst;
        if (2 * worst > 3 * m + 2) rep.satisfies_lemma_bound = false;
    }

    rep.matches_paper_table =
        rep.m5_congruence_certified && rep.satisfies_lemma_bound &&
        (rep.max_lambda == expected);
    rep.ctrl_m4_shifted_rejected = !(rep.max_lambda[3] <= 5);
    return rep;
}

} // namespace

int main() {
    const auto w10 = check_witness10();
    const auto diam = check_diameters_and_rm();
    const auto split = check_splitting_lemma();

    const bool witness_ok =
        w10.printed_matches_S_star &&
        w10.algebraic_matches_printed &&
        w10.algebraic_matches_S_star &&
        w10.trace_det_matches_11_triples &&
        w10.proj30_pure_syndrome_ok &&
        w10.omega_identities_ok &&
        w10.quad6_weight_ok &&
        w10.lemma_detsections_ok;

    const bool diam_ok =
        diam.D_matches_paper &&
        diam.rm_kernel_ok &&
        diam.rho_matches_paper;

    const bool split_ok = split.matches_paper_table;

    const bool all_checks_pass = witness_ok && diam_ok && split_ok;

    const bool all_controls_rejected =
        w10.ctrl_corrupt_bit_rejected &&
        w10.ctrl_drop_one_rejected &&
        w10.ctrl_corrupt_target_rejected &&
        w10.ctrl_quad6_shifted_rejected &&
        diam.ctrl_D5_shifted_rejected &&
        diam.ctrl_rho5_shifted_rejected &&
        split.ctrl_m4_shifted_rejected;

    std::cout << "[Part 1] Witness S_* (10 qubits): printed_31=" << w10.printed_matches_S_star
              << " alg_eq_printed=" << w10.algebraic_matches_printed
              << " alg_S_star=" << w10.algebraic_matches_S_star
              << " tr_det_11=" << w10.trace_det_matches_11_triples
              << " proj30_pure=" << w10.proj30_pure_syndrome_ok
              << " omega_id=" << w10.omega_identities_ok
              << " quad6_ok=" << w10.quad6_weight_ok
              << " detsections_ok=" << w10.lemma_detsections_ok
              << " sum_Df=" << w10.sum_Df
              << " pair_dirs=" << w10.pair_line_directions
              << " collinear_quads=" << w10.collinear_zero_sum_quads << "\n";

    std::cout << "[Part 2] Exact diameters D(1..5)="
              << diam.D[0] << "," << diam.D[1] << "," << diam.D[2] << ","
              << diam.D[3] << "," << diam.D[4]
              << " rho(RM(0,4))=" << diam.rho4
              << " rho(RM(1,5))=" << diam.rho5
              << " rm_kernel_ok=" << diam.rm_kernel_ok << "\n";

    std::cout << "[Part 3] Splitting Lemma max_lambda(1..5)="
              << split.max_lambda[0] << "," << split.max_lambda[1] << ","
              << split.max_lambda[2] << "," << split.max_lambda[3] << ","
              << split.max_lambda[4]
              << " m5_cong_ok=" << split.m5_congruence_certified << "\n";

    std::cout << "[Controls] corrupt_bit=" << w10.ctrl_corrupt_bit_rejected
              << " drop_one=" << w10.ctrl_drop_one_rejected
              << " corrupt_target=" << w10.ctrl_corrupt_target_rejected
              << " quad6_ge17=" << w10.ctrl_quad6_shifted_rejected
              << " D5_le10=" << diam.ctrl_D5_shifted_rejected
              << " rho5_le11=" << diam.ctrl_rho5_shifted_rejected
              << " split4_le5=" << split.ctrl_m4_shifted_rejected << "\n";

    std::ostringstream nums;
    nums << "witness_S_star_cubes=31; sum_Df=" << w10.sum_Df
         << "; pair_line_dirs=" << w10.pair_line_directions
         << "; quad6_min_wt=" << w10.min_nonzero_quad6_weight
         << "; quad6_wt16_count=" << w10.weight16_quad6_count
         << "; D(1..5)=" << diam.D[0] << "," << diam.D[1] << "," << diam.D[2]
         << "," << diam.D[3] << "," << diam.D[4]
         << "; rho(RM(0,4))=" << diam.rho4
         << "; rho(RM(1,5))=" << diam.rho5
         << "; max_lambda(1..5)=" << split.max_lambda[0] << "," << split.max_lambda[1]
         << "," << split.max_lambda[2] << "," << split.max_lambda[3]
         << "," << split.max_lambda[4];

    const std::string result = all_checks_pass ? "PART" : "FAILS";
    const std::string control = all_controls_rejected ? "REJECTED" : "ACCEPTED";

    std::cout << "{\"result\": \"" << result << "\", "
              << "\"checked\": \"Explicit 10-qubit witness S_* 31-cube decomposition (printed and F_8/F_64 algebraic reconstruction, ell(S_*)<=31) and finite lemmas for ell(S_*)>=31 (Tr det 11-triple identity, Omega_lambda/M rank-6 identities, exhaustive 2^22 6-variable quadratic weight>=16 and affine-4-space classification, Lemma detsections plane/line properties on 30-point projection); exact Cayley-graph diameters D(1..5), RM(n-4,n) kernel/radii for n=4,5; exhaustive Splitting Lemma max lambda for m=1..5\", "
              << "\"not_checked\": \"Full computer-assisted upper bound D(10)<=32 (relies on external covering radii for RM(4,8), RM(5,9), RM(6,10) in RM(7,10), unprinted 348-orbit 9-variable catalogue, omitted appendices, and large 8/10-variable searches) and direct brute-force nonexistence of a <=30-cube decomposition of S_*\", "
              << "\"control\": \"" << control << "\", "
              << "\"numbers\": \"" << nums.str() << "\"}" << std::endl;

    return 0;
}
