#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace {

constexpr uint64_t ALL40 = (uint64_t(1) << 40) - 1;

struct Vec4 {
    std::array<uint8_t, 4> c;
    bool operator<(const Vec4& o) const { return c < o.c; }
    bool operator==(const Vec4& o) const { return c == o.c; }
};

using Basis = std::array<uint8_t, 4>;

std::vector<Vec4> pts;
int vec_to_id[3][3][3][3];
uint64_t zmask[40];
uint64_t nzmask[40];
uint64_t negmask[40];
uint8_t stab_action[192][40];

inline void sort4(Basis& b) {
    if (b[0] > b[1]) std::swap(b[0], b[1]);
    if (b[2] > b[3]) std::swap(b[2], b[3]);
    if (b[0] > b[2]) std::swap(b[0], b[2]);
    if (b[1] > b[3]) std::swap(b[1], b[3]);
    if (b[1] > b[2]) std::swap(b[1], b[2]);
}

std::string vec_str(uint8_t id) {
    std::string s(4, '0');
    for (int i = 0; i < 4; ++i) s[i] = static_cast<char>('0' + pts[id].c[i]);
    return s;
}

std::string basis_str(const Basis& b) {
    return "(" + vec_str(b[0]) + "," + vec_str(b[1]) + "," + vec_str(b[2]) + "," + vec_str(b[3]) + ")";
}

uint8_t parse_vec(const char* s) {
    int a = s[0] - '0', b = s[1] - '0', c = s[2] - '0', d = s[3] - '0';
    int id = vec_to_id[a][b][c][d];
    if (id < 0) {
        std::cerr << "Invalid vector string: " << s << "\n";
        std::exit(1);
    }
    return static_cast<uint8_t>(id);
}

Basis parse_basis(const char* s0, const char* s1, const char* s2, const char* s3) {
    return {parse_vec(s0), parse_vec(s1), parse_vec(s2), parse_vec(s3)};
}

// Direct 4x4 determinant over F_3 by Gaussian elimination (returns 0, 1, or 2).
int det4_mod3(const std::array<Vec4, 4>& v) {
    int a[4][4];
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            a[i][j] = v[i].c[j];
    int det = 1;
    for (int col = 0; col < 4; ++col) {
        int piv = -1;
        for (int row = col; row < 4; ++row) {
            if (a[row][col] != 0) {
                piv = row;
                break;
            }
        }
        if (piv == -1) return 0;
        if (piv != col) {
            for (int j = col; j < 4; ++j) std::swap(a[col][j], a[piv][j]);
            det = (3 - det) % 3;
        }
        int val = a[col][col]; // in F_3*, inv(val) == val
        det = (det * val) % 3;
        for (int row = col + 1; row < 4; ++row) {
            if (a[row][col] != 0) {
                int factor = (a[row][col] * val) % 3;
                for (int j = col; j < 4; ++j) {
                    a[row][j] = (a[row][j] + 3 - (factor * a[col][j]) % 3) % 3;
                }
            }
        }
    }
    return det;
}

// Direct 4x4 matrix inverse over F_3 (columns given by cols).
std::array<std::array<int, 4>, 4> inv4_mod3(const std::array<Vec4, 4>& cols) {
    int aug[4][8] = {};
    for (int r = 0; r < 4; ++r) {
        for (int c = 0; c < 4; ++c) aug[r][c] = cols[c].c[r];
        aug[r][4 + r] = 1;
    }
    for (int col = 0; col < 4; ++col) {
        int piv = -1;
        for (int row = col; row < 4; ++row) {
            if (aug[row][col] != 0) {
                piv = row;
                break;
            }
        }
        if (piv == -1) {
            std::cerr << "Singular matrix in inv4_mod3\n";
            std::exit(1);
        }
        if (piv != col) {
            for (int j = 0; j < 8; ++j) std::swap(aug[col][j], aug[piv][j]);
        }
        int inv_p = aug[col][col];
        for (int j = 0; j < 8; ++j) aug[col][j] = (aug[col][j] * inv_p) % 3;
        for (int row = 0; row < 4; ++row) {
            if (row == col || aug[row][col] == 0) continue;
            int f = aug[row][col];
            for (int j = 0; j < 8; ++j) {
                aug[row][j] = (aug[row][j] + 3 - (f * aug[col][j]) % 3) % 3;
            }
        }
    }
    std::array<std::array<int, 4>, 4> inv{};
    for (int r = 0; r < 4; ++r)
        for (int c = 0; c < 4; ++c)
            inv[r][c] = aug[r][4 + c];
    for (int r = 0; r < 4; ++r) {
        for (int c = 0; c < 4; ++c) {
            int s = 0;
            for (int k = 0; k < 4; ++k) s += inv[r][k] * cols[c].c[k];
            if (s % 3 != (r == c ? 1 : 0)) {
                std::cerr << "inv4_mod3 self-check failed\n";
                std::exit(1);
            }
        }
    }
    return inv;
}

// Direct polynomial multiplication of 8 linear forms in F_3[x_0,x_1,x_2,x_3]/(x_0^3,x_1^3,x_2^3,x_3^3),
// returning the exact coefficient of (x_0 x_1 x_2 x_3)^2 in {0, 1, 2}.
int direct_poly_tau(const std::array<uint8_t, 8>& form_ids) {
    uint8_t poly[81] = {};
    uint8_t next_poly[81];
    poly[0] = 1;
    for (int f = 0; f < 8; ++f) {
        const auto& c = pts[form_ids[f]].c;
        std::fill(std::begin(next_poly), std::end(next_poly), 0);
        for (int e0 = 0; e0 < 3; ++e0) {
            for (int e1 = 0; e1 < 3; ++e1) {
                for (int e2 = 0; e2 < 3; ++e2) {
                    for (int e3 = 0; e3 < 3; ++e3) {
                        uint8_t val = poly[e0 * 27 + e1 * 9 + e2 * 3 + e3];
                        if (!val) continue;
                        if (c[0] && e0 < 2) {
                            int ni = (e0 + 1) * 27 + e1 * 9 + e2 * 3 + e3;
                            next_poly[ni] = (next_poly[ni] + val * c[0]) % 3;
                        }
                        if (c[1] && e1 < 2) {
                            int ni = e0 * 27 + (e1 + 1) * 9 + e2 * 3 + e3;
                            next_poly[ni] = (next_poly[ni] + val * c[1]) % 3;
                        }
                        if (c[2] && e2 < 2) {
                            int ni = e0 * 27 + e1 * 9 + (e2 + 1) * 3 + e3;
                            next_poly[ni] = (next_poly[ni] + val * c[2]) % 3;
                        }
                        if (c[3] && e3 < 2) {
                            int ni = e0 * 27 + e1 * 9 + e2 * 3 + (e3 + 1);
                            next_poly[ni] = (next_poly[ni] + val * c[3]) % 3;
                        }
                    }
                }
            }
        }
        std::copy(std::begin(next_poly), std::end(next_poly), std::begin(poly));
    }
    return poly[80];
}

// Fast evaluation of tau(P) = 2 * sum_{[x] in P^3(F_3)} P(x) mod 3 via 40-bit masks.
inline int mask_tau_val(uint64_t nz, uint64_t neg) {
    int total = __builtin_popcountll(nz);
    int negs = __builtin_popcountll(nz & neg);
    return (2 * (total + negs)) % 3;
}

inline bool tau_nonzero(uint64_t nz, uint64_t neg) {
    return (__builtin_popcountll(nz) + __builtin_popcountll(nz & neg)) % 3 != 0;
}

struct BasisMasks {
    uint64_t sub_z[16];
    uint64_t comp_nz[16];
    uint64_t comp_neg[16];
};

inline BasisMasks build_masks(const Basis& B) {
    BasisMasks bm;
    uint64_t z[4] = {zmask[B[0]], zmask[B[1]], zmask[B[2]], zmask[B[3]]};
    uint64_t nz[4] = {nzmask[B[0]], nzmask[B[1]], nzmask[B[2]], nzmask[B[3]]};
    uint64_t ng[4] = {negmask[B[0]], negmask[B[1]], negmask[B[2]], negmask[B[3]]};
    bm.sub_z[0] = ALL40;
    bm.comp_nz[15] = ALL40;
    bm.comp_neg[15] = 0;
    for (int m = 1; m < 16; ++m) {
        int bit = __builtin_ctz(m);
        int prev = m & (m - 1);
        bm.sub_z[m] = bm.sub_z[prev] & z[bit];
    }
    for (int m = 14; m >= 0; --m) {
        int inv = 15 ^ m;
        int bit = __builtin_ctz(inv);
        int prev = m | (1 << bit);
        bm.comp_nz[m] = bm.comp_nz[prev] & nz[bit];
        bm.comp_neg[m] = bm.comp_neg[prev] ^ ng[bit];
    }
    return bm;
}

static constexpr int M1[4] = {1, 2, 4, 8};
static constexpr int M2[6] = {3, 5, 6, 9, 10, 12};
static constexpr int M3[4] = {7, 11, 13, 14};

inline bool check_two_pair(const BasisMasks& a, const BasisMasks& b, const BasisMasks& c) {
    uint64_t cnz = c.comp_nz[0];
    uint64_t cng = c.comp_neg[0];
    for (int ma : M1) {
        uint64_t za = a.sub_z[ma];
        uint64_t nz_ac = a.comp_nz[ma] & cnz;
        if (!nz_ac) continue;
        uint64_t ng_ac = a.comp_neg[ma] ^ cng;
        for (int mb : M3) {
            if (za & b.sub_z[mb]) continue;
            uint64_t nz = nz_ac & b.comp_nz[mb];
            if (nz && tau_nonzero(nz, ng_ac ^ b.comp_neg[mb])) return true;
        }
    }
    for (int ma : M2) {
        uint64_t za = a.sub_z[ma];
        uint64_t nz_ac = a.comp_nz[ma] & cnz;
        if (!nz_ac) continue;
        uint64_t ng_ac = a.comp_neg[ma] ^ cng;
        for (int mb : M2) {
            if (za & b.sub_z[mb]) continue;
            uint64_t nz = nz_ac & b.comp_nz[mb];
            if (nz && tau_nonzero(nz, ng_ac ^ b.comp_neg[mb])) return true;
        }
    }
    for (int ma : M3) {
        uint64_t za = a.sub_z[ma];
        uint64_t nz_ac = a.comp_nz[ma] & cnz;
        if (!nz_ac) continue;
        uint64_t ng_ac = a.comp_neg[ma] ^ cng;
        for (int mb : M1) {
            if (za & b.sub_z[mb]) continue;
            uint64_t nz = nz_ac & b.comp_nz[mb];
            if (nz && tau_nonzero(nz, ng_ac ^ b.comp_neg[mb])) return true;
        }
    }
    return false;
}

inline bool check_three_pattern(const BasisMasks& a, const BasisMasks& b, const BasisMasks& c) {
    for (int ma : M2) {
        uint64_t za = a.sub_z[ma];
        uint64_t nza = a.comp_nz[ma];
        if (!nza) continue;
        uint64_t nga = a.comp_neg[ma];
        for (int mb : M1) {
            uint64_t zab = za & b.sub_z[mb];
            uint64_t nzab = nza & b.comp_nz[mb];
            if (!nzab) continue;
            uint64_t ngab = nga ^ b.comp_neg[mb];
            for (int mc : M1) {
                if (zab & c.sub_z[mc]) continue;
                uint64_t nz = nzab & c.comp_nz[mc];
                if (nz && tau_nonzero(nz, ngab ^ c.comp_neg[mc])) return true;
            }
        }
    }
    return false;
}

// Returns minimum number of input bases met by a successful deletion (1, 2, or 3),
// or 0 if no successful deletion exists among all 495 4-position deletions.
int classify_triple(const BasisMasks& m0, const BasisMasks& m1, const BasisMasks& m2) {
    // Group 1 (3 deletions)
    if (m0.sub_z[15] == 0 && tau_nonzero(m1.comp_nz[0] & m2.comp_nz[0], m1.comp_neg[0] ^ m2.comp_neg[0]))
        return 1;
    if (m1.sub_z[15] == 0 && tau_nonzero(m0.comp_nz[0] & m2.comp_nz[0], m0.comp_neg[0] ^ m2.comp_neg[0]))
        return 1;
    if (m2.sub_z[15] == 0 && tau_nonzero(m0.comp_nz[0] & m1.comp_nz[0], m0.comp_neg[0] ^ m1.comp_neg[0]))
        return 1;
    // Group 2 (204 deletions)
    if (check_two_pair(m0, m1, m2) || check_two_pair(m0, m2, m1) || check_two_pair(m1, m2, m0))
        return 2;
    // Group 3 (288 deletions)
    if (check_three_pattern(m0, m1, m2) || check_three_pattern(m1, m0, m2) || check_three_pattern(m2, m0, m1))
        return 3;
    return 0;
}

struct DirectAudit {
    int total_success = 0;
    int group1 = 0;
    int group2 = 0;
    int group3 = 0;
    int p211 = 0;
    int p121 = 0;
    int p112 = 0;
    bool mask_matches_direct = true;
};

// Independent check of all C(12,4)=495 deletions using direct Gaussian elimination
// and direct polynomial multiplication modulo (x_0^3, x_1^3, x_2^3, x_3^3).
DirectAudit direct_audit_triple(const Basis& T0, const Basis& T1, const Basis& T2) {
    std::array<uint8_t, 12> list = {
        T0[0], T0[1], T0[2], T0[3],
        T1[0], T1[1], T1[2], T1[3],
        T2[0], T2[1], T2[2], T2[3]
    };
    DirectAudit res;
    for (int i = 0; i < 12; ++i) {
        for (int j = i + 1; j < 12; ++j) {
            for (int k = j + 1; k < 12; ++k) {
                for (int l = k + 1; l < 12; ++l) {
                    int del[4] = {i, j, k, l};
                    std::array<Vec4, 4> dv = {pts[list[i]], pts[list[j]], pts[list[k]], pts[list[l]]};
                    bool indep_direct = (det4_mod3(dv) != 0);
                    uint64_t z_all = zmask[list[i]] & zmask[list[j]] & zmask[list[k]] & zmask[list[l]];
                    bool indep_mask = (z_all == 0);
                    if (indep_direct != indep_mask) res.mask_matches_direct = false;

                    std::array<uint8_t, 8> rem;
                    int ridx = 0;
                    uint64_t nz = ALL40, neg = 0;
                    for (int p = 0; p < 12; ++p) {
                        if (p == i || p == j || p == k || p == l) continue;
                        rem[ridx++] = list[p];
                        nz &= nzmask[list[p]];
                        neg ^= negmask[list[p]];
                    }
                    int t_dir = direct_poly_tau(rem);
                    int t_msk = mask_tau_val(nz, neg);
                    if (t_dir != t_msk) res.mask_matches_direct = false;

                    if (indep_direct && t_dir != 0) {
                        ++res.total_success;
                        int cnt[3] = {0, 0, 0};
                        for (int idx : del) ++cnt[idx / 4];
                        int met = (cnt[0] > 0) + (cnt[1] > 0) + (cnt[2] > 0);
                        if (met == 1) ++res.group1;
                        else if (met == 2) ++res.group2;
                        else if (met == 3) {
                            ++res.group3;
                            if (cnt[0] == 2) ++res.p211;
                            else if (cnt[1] == 2) ++res.p121;
                            else if (cnt[2] == 2) ++res.p112;
                        }
                    }
                }
            }
        }
    }
    return res;
}

// Complete invariant of a triple of unordered bases under PGL_4(F_3) x S_3.
std::pair<Basis, Basis> canonical_triple(const Basis& T0, const Basis& T1, const Basis& T2) {
    Basis T[3] = {T0, T1, T2};
    bool has_best = false;
    std::pair<Basis, Basis> best;
    for (int k = 0; k < 3; ++k) {
        std::array<Vec4, 4> cols = {pts[T[k][0]], pts[T[k][1]], pts[T[k][2]], pts[T[k][3]]};
        auto inv = inv4_mod3(cols);
        int a = (k == 0) ? 1 : 0;
        int b = (k == 2) ? 1 : 2;
        auto apply_inv = [&](const Basis& B) {
            Basis out;
            for (int i = 0; i < 4; ++i) {
                const auto& v = pts[B[i]].c;
                int w[4];
                for (int r = 0; r < 4; ++r) {
                    w[r] = (inv[r][0] * v[0] + inv[r][1] * v[1] + inv[r][2] * v[2] + inv[r][3] * v[3]) % 3;
                }
                out[i] = static_cast<uint8_t>(vec_to_id[w[0]][w[1]][w[2]][w[3]]);
            }
            return out;
        };
        Basis Ba0 = apply_inv(T[a]);
        Basis Bb0 = apply_inv(T[b]);
        for (int s = 0; s < 192; ++s) {
            Basis Ba = {stab_action[s][Ba0[0]], stab_action[s][Ba0[1]], stab_action[s][Ba0[2]], stab_action[s][Ba0[3]]};
            Basis Bb = {stab_action[s][Bb0[0]], stab_action[s][Bb0[1]], stab_action[s][Bb0[2]], stab_action[s][Bb0[3]]};
            sort4(Ba);
            sort4(Bb);
            if (Bb < Ba) std::swap(Ba, Bb);
            std::pair<Basis, Basis> cand = {Ba, Bb};
            if (!has_best || cand < best) {
                best = cand;
                has_best = true;
            }
        }
    }
    return best;
}

std::array<int, 3> intersection_sizes(const Basis& A, const Basis& B, const Basis& C) {
    auto inter = [](const Basis& X, const Basis& Y) {
        int cnt = 0;
        for (uint8_t x : X)
            for (uint8_t y : Y)
                if (x == y) ++cnt;
        return cnt;
    };
    std::array<int, 3> s = {inter(A, B), inter(A, C), inter(B, C)};
    std::sort(s.begin(), s.end());
    return s;
}

} // namespace

int main() {
    auto t_start = std::chrono::steady_clock::now();

    // 1. Build P^3(F_3): 40 normalized projective points.
    for (int a = 0; a < 3; ++a)
        for (int b = 0; b < 3; ++b)
            for (int c = 0; c < 3; ++c)
                for (int d = 0; d < 3; ++d)
                    vec_to_id[a][b][c][d] = -1;

    for (int a = 0; a < 3; ++a) {
        for (int b = 0; b < 3; ++b) {
            for (int c = 0; c < 3; ++c) {
                for (int d = 0; d < 3; ++d) {
                    if (a == 0 && b == 0 && c == 0 && d == 0) continue;
                    int lead = a ? a : (b ? b : (c ? c : d));
                    if (lead == 1) {
                        int id = static_cast<int>(pts.size());
                        pts.push_back(Vec4{{static_cast<uint8_t>(a), static_cast<uint8_t>(b),
                                            static_cast<uint8_t>(c), static_cast<uint8_t>(d)}});
                        vec_to_id[a][b][c][d] = id;
                    }
                }
            }
        }
    }
    for (int a = 0; a < 3; ++a) {
        for (int b = 0; b < 3; ++b) {
            for (int c = 0; c < 3; ++c) {
                for (int d = 0; d < 3; ++d) {
                    if (a == 0 && b == 0 && c == 0 && d == 0) continue;
                    int lead = a ? a : (b ? b : (c ? c : d));
                    if (lead == 2) {
                        vec_to_id[a][b][c][d] = vec_to_id[(2 * a) % 3][(2 * b) % 3][(2 * c) % 3][(2 * d) % 3];
                    }
                }
            }
        }
    }

    // 2. Build zero, nonzero, and negative masks over the 40 projective points.
    bool mask_counts_ok = (pts.size() == 40);
    for (int u = 0; u < 40; ++u) {
        uint64_t zm = 0, nzm = 0, ngm = 0;
        for (int x = 0; x < 40; ++x) {
            int dot = (pts[u].c[0] * pts[x].c[0] + pts[u].c[1] * pts[x].c[1] +
                       pts[u].c[2] * pts[x].c[2] + pts[u].c[3] * pts[x].c[3]) % 3;
            uint64_t bit = uint64_t(1) << x;
            if (dot == 0) zm |= bit;
            else {
                nzm |= bit;
                if (dot == 2) ngm |= bit;
            }
        }
        zmask[u] = zm;
        nzmask[u] = nzm;
        negmask[u] = ngm;
        if (__builtin_popcountll(zm) != 13 || __builtin_popcountll(nzm) != 27) mask_counts_ok = false;
    }

    // 3. Enumerate all unordered bases of P^3(F_3), cross-checking bitmask independence against det4_mod3.
    std::vector<Basis> bases;
    std::vector<uint64_t> basis_nz;
    std::vector<uint64_t> basis_neg;
    bases.reserve(63180);
    basis_nz.reserve(63180);
    basis_neg.reserve(63180);

    bool indep_equiv_all_91390 = true;
    for (uint8_t i = 0; i < 40; ++i) {
        for (uint8_t j = i + 1; j < 40; ++j) {
            uint64_t zij = zmask[i] & zmask[j];
            for (uint8_t k = j + 1; k < 40; ++k) {
                uint64_t zijk = zij & zmask[k];
                for (uint8_t l = k + 1; l < 40; ++l) {
                    bool mask_ind = ((zijk & zmask[l]) == 0);
                    bool det_ind = (det4_mod3({pts[i], pts[j], pts[k], pts[l]}) != 0);
                    if (mask_ind != det_ind) indep_equiv_all_91390 = false;
                    if (mask_ind) {
                        bases.push_back({i, j, k, l});
                        basis_nz.push_back(nzmask[i] & nzmask[j] & nzmask[k] & nzmask[l]);
                        basis_neg.push_back(negmask[i] ^ negmask[j] ^ negmask[k] ^ negmask[l]);
                    }
                }
            }
        }
    }

    // 4. Coordinate basis I and its 192-element projective stabilizer Stab(I).
    Basis I_sorted = parse_basis("0001", "0010", "0100", "1000");
    sort4(I_sorted);

    std::array<int, 4> perm = {0, 1, 2, 3};
    int sidx = 0;
    std::set<std::array<uint8_t, 40>> unique_stab;
    bool stab_preserves_I = true;
    do {
        for (int sm = 0; sm < 8; ++sm) {
            int sg[4] = {1, (sm & 1) ? 2 : 1, (sm & 2) ? 2 : 1, (sm & 4) ? 2 : 1};
            std::array<uint8_t, 40> row{};
            for (int p = 0; p < 40; ++p) {
                int y0 = (sg[0] * pts[p].c[perm[0]]) % 3;
                int y1 = (sg[1] * pts[p].c[perm[1]]) % 3;
                int y2 = (sg[2] * pts[p].c[perm[2]]) % 3;
                int y3 = (sg[3] * pts[p].c[perm[3]]) % 3;
                uint8_t img = static_cast<uint8_t>(vec_to_id[y0][y1][y2][y3]);
                stab_action[sidx][p] = img;
                row[p] = img;
            }
            unique_stab.insert(row);
            Basis imgI = {row[I_sorted[0]], row[I_sorted[1]], row[I_sorted[2]], row[I_sorted[3]]};
            sort4(imgI);
            if (imgI != I_sorted) stab_preserves_I = false;
            ++sidx;
        }
    } while (std::next_permutation(perm.begin(), perm.end()));
    bool stab_ok = (sidx == 192 && unique_stab.size() == 192 && stab_preserves_I);

    // 5. Find all Stab(I)-orbit representatives of the second basis B_2.
    std::vector<size_t> rep_indices;
    size_t orbit_sum = 0;
    bool orbit_div_ok = true;
    for (size_t b = 0; b < bases.size(); ++b) {
        const Basis& cur = bases[b];
        bool is_min = true;
        int stab_sz = 0;
        for (int s = 0; s < 192; ++s) {
            Basis img = {stab_action[s][cur[0]], stab_action[s][cur[1]],
                         stab_action[s][cur[2]], stab_action[s][cur[3]]};
            sort4(img);
            if (img < cur) {
                is_min = false;
                break;
            }
            if (img == cur) ++stab_sz;
        }
        if (is_min) {
            if (stab_sz == 0 || 192 % stab_sz != 0) orbit_div_ok = false;
            else orbit_sum += static_cast<size_t>(192 / stab_sz);
            rep_indices.push_back(b);
        }
    }

    // 6. Cross-check mask_tau against direct_poly_tau and shortcut against direct classify_triple.
    BasisMasks m0 = build_masks(I_sorted);
    std::vector<uint8_t> tau_with_I(bases.size(), 0);
    std::vector<size_t> zero_I_indices;
    zero_I_indices.reserve(bases.size() / 2);
    for (size_t b = 0; b < bases.size(); ++b) {
        bool nz = tau_nonzero(m0.comp_nz[0] & basis_nz[b], m0.comp_neg[0] ^ basis_neg[b]);
        tau_with_I[b] = nz ? 1 : 0;
        if (!nz) zero_I_indices.push_back(b);
    }

    bool spot_check_ok = true;
    int spot_checked_deletions = 0;
    for (size_t i = 0; i < bases.size(); i += 13) {
        std::array<uint8_t, 8> forms = {
            I_sorted[0], I_sorted[1], I_sorted[2], I_sorted[3],
            bases[i][0], bases[i][1], bases[i][2], bases[i][3]
        };
        int t_dir = direct_poly_tau(forms);
        int t_msk = mask_tau_val(m0.comp_nz[0] & basis_nz[i], m0.comp_neg[0] ^ basis_neg[i]);
        if (t_dir != t_msk) spot_check_ok = false;
        ++spot_checked_deletions;
    }

    // 7. Exhaustive enumeration over all rep_indices.size() * bases.size() normalized triples.
    uint64_t cnt_one = 0;
    uint64_t cnt_two = 0;
    uint64_t cnt_three = 0;
    uint64_t cnt_fail = 0;
    std::vector<std::pair<size_t, size_t>> exceptional;
    std::vector<std::pair<size_t, size_t>> failed;

    for (size_t b2_idx : rep_indices) {
        if (tau_with_I[b2_idx]) {
            // Deleting B_3 leaves I U B_2, which has nonzero tau.
            cnt_one += bases.size();
            continue;
        }
        // Every B_3 with tau(I U B_3) != 0 succeeds by deleting B_2.
        cnt_one += (bases.size() - zero_I_indices.size());

        BasisMasks m1 = build_masks(bases[b2_idx]);
        uint64_t nz1 = m1.comp_nz[0];
        uint64_t ng1 = m1.comp_neg[0];

        for (size_t b3_idx : zero_I_indices) {
            if (tau_nonzero(nz1 & basis_nz[b3_idx], ng1 ^ basis_neg[b3_idx])) {
                ++cnt_one;
                continue;
            }
            BasisMasks m2 = build_masks(bases[b3_idx]);
            int res = classify_triple(m0, m1, m2);
            if (res == 1) ++cnt_one;
            else if (res == 2) ++cnt_two;
            else if (res == 3) {
                ++cnt_three;
                exceptional.push_back({b2_idx, b3_idx});
            } else {
                ++cnt_fail;
                failed.push_back({b2_idx, b3_idx});
            }
        }
    }

    uint64_t total_triples = cnt_one + cnt_two + cnt_three + cnt_fail;

    // 8. Independent direct verification & PGL_4(F_3) x S_3 classification of all exceptional triples.
    std::map<std::pair<Basis, Basis>, int> class_counts;
    bool all_exc_direct_ok = true;
    for (const auto& pr : exceptional) {
        const Basis& B2 = bases[pr.first];
        const Basis& B3 = bases[pr.second];
        auto can = canonical_triple(I_sorted, B2, B3);
        ++class_counts[can];
        DirectAudit aud = direct_audit_triple(I_sorted, B2, B3);
        if (!aud.mask_matches_direct || aud.group1 != 0 || aud.group2 != 0 || aud.group3 != 60 ||
            aud.p211 != 20 || aud.p121 != 20 || aud.p112 != 20) {
            all_exc_direct_ok = false;
        }
    }

    // Compare against the two explicit triples in Proposition 9.1.
    Basis paper_B2_1 = parse_basis("0001", "0110", "1120", "1210");
    Basis paper_B3_1 = parse_basis("0110", "0120", "1001", "1002");
    Basis paper_B2_2 = parse_basis("0001", "0110", "1120", "1210");
    Basis paper_B3_2 = parse_basis("0110", "0121", "0122", "1000");

    auto can_p1 = canonical_triple(I_sorted, paper_B2_1, paper_B3_1);
    auto can_p2 = canonical_triple(I_sorted, paper_B2_2, paper_B3_2);
    DirectAudit aud_p1 = direct_audit_triple(I_sorted, paper_B2_1, paper_B3_1);
    DirectAudit aud_p2 = direct_audit_triple(I_sorted, paper_B2_2, paper_B3_2);
    auto inter_p1 = intersection_sizes(I_sorted, paper_B2_1, paper_B3_1);
    auto inter_p2 = intersection_sizes(I_sorted, paper_B2_2, paper_B3_2);

    int mult_p1 = class_counts.count(can_p1) ? class_counts[can_p1] : 0;
    int mult_p2 = class_counts.count(can_p2) ? class_counts[can_p2] : 0;
    bool classes_match_paper = (class_counts.size() == 2 && can_p1 != can_p2 &&
                                mult_p1 == 10 && mult_p2 == 1 &&
                                aud_p1.mask_matches_direct && aud_p2.mask_matches_direct &&
                                aud_p1.group1 == 0 && aud_p1.group2 == 0 && aud_p1.group3 == 60 &&
                                aud_p1.p211 == 20 && aud_p1.p121 == 20 && aud_p1.p112 == 20 &&
                                aud_p2.group1 == 0 && aud_p2.group2 == 0 && aud_p2.group3 == 60 &&
                                aud_p2.p211 == 20 && aud_p2.p121 == 20 && aud_p2.p112 == 20 &&
                                inter_p1 == std::array<int, 3>{0, 1, 1} &&
                                inter_p2 == std::array<int, 3>{1, 1, 1});

    // Verify concrete witnesses stated in Section 9 (1-based positions 1,2,7,11 and 1,2,7,10).
    Basis I_ordered = parse_basis("1000", "0100", "0010", "0001");
    auto check_witness = [&](const Basis& B2, const Basis& B3, std::array<int, 4> del1based) -> std::pair<bool, int> {
        std::array<uint8_t, 12> arr = {
            I_ordered[0], I_ordered[1], I_ordered[2], I_ordered[3],
            B2[0], B2[1], B2[2], B2[3],
            B3[0], B3[1], B3[2], B3[3]
        };
        std::array<Vec4, 4> dv = {
            pts[arr[del1based[0] - 1]], pts[arr[del1based[1] - 1]],
            pts[arr[del1based[2] - 1]], pts[arr[del1based[3] - 1]]
        };
        bool indep = (det4_mod3(dv) != 0);
        std::array<uint8_t, 8> rem;
        int ri = 0;
        for (int p = 1; p <= 12; ++p) {
            if (p == del1based[0] || p == del1based[1] || p == del1based[2] || p == del1based[3]) continue;
            rem[ri++] = arr[p - 1];
        }
        return {indep, direct_poly_tau(rem)};
    };
    auto wit1 = check_witness(paper_B2_1, paper_B3_1, {1, 2, 7, 11});
    auto wit2 = check_witness(paper_B2_2, paper_B3_2, {1, 2, 7, 10});
    bool witnesses_ok = (wit1.first && wit1.second == 1 && wit2.first && wit2.second == 1);

    // 9. NEGATIVE CONTROLS using the exact same checking procedure.
    // Control A: Corrupted triple violating plane density (7 vectors in <x_1, x_2>, max vector multiplicity 2).
    Basis ctrlA_1 = parse_basis("1000", "0100", "0010", "0001");
    Basis ctrlA_2 = parse_basis("1000", "0100", "1100", "0001"); // dependent (corrupted)
    Basis ctrlA_3 = parse_basis("1100", "1200", "0010", "0001"); // valid basis
    int ctrlA_res = classify_triple(build_masks(ctrlA_1), build_masks(ctrlA_2), build_masks(ctrlA_3));
    DirectAudit ctrlA_aud = direct_audit_triple(ctrlA_1, ctrlA_2, ctrlA_3);

    // Control B: Corrupted triple violating line multiplicity (4 copies of 1000).
    Basis ctrlB_3 = parse_basis("0001", "0010", "1000", "1000"); // dependent (corrupted)
    int ctrlB_res = classify_triple(m0, m0, build_masks(ctrlB_3));
    DirectAudit ctrlB_aud = direct_audit_triple(I_sorted, I_sorted, ctrlB_3);

    // Control C: Perturb one vector of Class 1 (1002 -> 1012, remaining a valid basis)
    // and check that it is rejected as a 3-basis-required exceptional triple.
    Basis ctrlC_3 = parse_basis("0110", "0120", "1001", "1012");
    bool ctrlC_valid_basis = (det4_mod3({pts[ctrlC_3[0]], pts[ctrlC_3[1]], pts[ctrlC_3[2]], pts[ctrlC_3[3]]}) != 0);
    int ctrlC_res = classify_triple(m0, build_masks(paper_B2_1), build_masks(ctrlC_3));

    bool controls_rejected = (ctrlA_res == 0 && ctrlA_aud.total_success == 0 && ctrlA_aud.mask_matches_direct &&
                              ctrlB_res == 0 && ctrlB_aud.total_success == 0 && ctrlB_aud.mask_matches_direct &&
                              ctrlC_valid_basis && ctrlC_res != 3);

    auto t_end = std::chrono::steady_clock::now();
    double elapsed_sec = std::chrono::duration<double>(t_end - t_start).count();

    bool holds = (mask_counts_ok && indep_equiv_all_91390 && stab_ok && orbit_div_ok &&
                  bases.size() == 63180 && rep_indices.size() == 449 && orbit_sum == 63180 &&
                  spot_check_ok && total_triples == 28367820ULL &&
                  cnt_fail == 0 && cnt_one == 27070596ULL && cnt_two == 1297213ULL && cnt_three == 11ULL &&
                  all_exc_direct_ok && classes_match_paper && witnesses_ok);

    std::cout << "Points in P^3(F_3): " << pts.size() << "\n";
    std::cout << "Unordered bases: " << bases.size() << " (det vs mask exact on all 91390 4-tuples: "
              << (indep_equiv_all_91390 ? "yes" : "NO") << ")\n";
    std::cout << "Stab(I) order: " << unique_stab.size() << ", B_2 orbits: " << rep_indices.size()
              << ", sum of orbit sizes: " << orbit_sum << "\n";
    std::cout << "Spot-checked mask_tau vs direct_poly_tau on " << spot_checked_deletions
              << " deletions: " << (spot_check_ok ? "exact match" : "MISMATCH") << "\n";
    std::cout << "Exhaustive normalized triples: " << total_triples << "\n";
    std::cout << "  min 1 basis met: " << cnt_one << "\n";
    std::cout << "  min 2 bases met: " << cnt_two << "\n";
    std::cout << "  min 3 bases met: " << cnt_three << "\n";
    std::cout << "  failures (no successful deletion): " << cnt_fail << "\n";
    std::cout << "Equivalence classes among min-3-bases triples: " << class_counts.size() << "\n";
    for (const auto& kv : class_counts) {
        std::cout << "  class B2=" << basis_str(kv.first.first)
                  << " B3=" << basis_str(kv.first.second)
                  << " count=" << kv.second << "\n";
    }
    std::cout << "Paper Prop 9.1 class multiplicities: class1=" << mult_p1 << ", class2=" << mult_p2
              << ", exact match=" << (classes_match_paper ? "yes" : "NO") << "\n";
    std::cout << "Concrete witnesses: w1=(indep=" << wit1.first << ",tau=" << wit1.second
              << "), w2=(indep=" << wit2.first << ",tau=" << wit2.second << ")\n";
    std::cout << "Negative controls: ctrlA=" << ctrlA_res << " (direct=" << ctrlA_aud.total_success
              << "), ctrlB=" << ctrlB_res << " (direct=" << ctrlB_aud.total_success
              << "), ctrlC_valid=" << ctrlC_valid_basis << ", ctrlC_res=" << ctrlC_res << "\n";
    std::cout << "Elapsed seconds: " << elapsed_sec << "\n";

    std::ostringstream nums;
    nums << "bases=" << bases.size()
         << ", B2_orbits=" << rep_indices.size()
         << ", total_triples=" << total_triples
         << ", min1=" << cnt_one
         << ", min2=" << cnt_two
         << ", min3=" << cnt_three
         << ", failures=" << cnt_fail
         << ", equiv_classes=" << class_counts.size()
         << ", class_mults=(" << mult_p1 << "," << mult_p2 << ")"
         << ", exc_deletions=(" << aud_p1.group3 << "," << aud_p2.group3 << ")"
         << ", ctrlA=" << ctrlA_res << ", ctrlB=" << ctrlB_res << ", ctrlC=" << ctrlC_res;

    std::cout << "{\"result\": \"" << (holds ? "HOLDS" : "FAILS") << "\", "
              << "\"checked\": \"Exhaustive verification of the strong Alon-Tarsi basis conjecture in F_3^4 across all "
              << total_triples << " normalized triples (449 Stab(I)-orbits x 63180 bases), exact 1/2/3-basis-met counts, "
              << "full PGL_4(F_3) x S_3 classification of all min-3-bases triples, direct Gaussian elimination and polynomial multiplication modulo cubes on all 495 deletions of every exceptional triple, and both Prop 9.1 representatives and concrete witnesses\", "
              << "\"not_checked\": \"Non-finite theorems (n<=3 over all fields of characteristic p>0, Theorems B and C for sufficiently large p, and Theorem 7.1)\", "
              << "\"control\": \"" << (controls_rejected ? "REJECTED" : "ACCEPTED") << "\", "
              << "\"numbers\": \"" << nums.str() << "\"}\n";
    return 0;
}
