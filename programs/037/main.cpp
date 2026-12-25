// Independent verification of the m = 3 finite claim in
// "A modular criterion for the Alon-Tarsi conjecture at orders p + m".
// Build: g++ -O2 -std=c++20 verify_m3.cpp -o verify_m3

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

using i128 = __int128_t;

static std::string i128_to_str(i128 x) {
    if (x == 0) return "0";
    bool neg = x < 0;
    unsigned __int128 v = neg ? -static_cast<unsigned __int128>(x)
                              : static_cast<unsigned __int128>(x);
    std::string s;
    while (v > 0) {
        s.push_back(static_cast<char>('0' + (v % 10)));
        v /= 10;
    }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

static i128 fact(int n) {
    i128 r = 1;
    for (int i = 2; i <= n; ++i) r *= i;
    return r;
}

static int64_t mod_norm(i128 x, int64_t p) {
    int64_t r = static_cast<int64_t>(x % p);
    return r < 0 ? r + p : r;
}

static int64_t mod_pow(int64_t a, int64_t e, int64_t p) {
    int64_t res = 1;
    a = mod_norm(a, p);
    while (e > 0) {
        if (e & 1) res = (res * a) % p;
        a = (a * a) % p;
        e >>= 1;
    }
    return res;
}

static int64_t mod_inv(int64_t a, int64_t p) {
    return mod_pow(a, p - 2, p);
}

// ============================================================================
// Part 1: 4-index superalgebra pairing (Sections 2.2 - 2.3)
// ============================================================================

struct Monomial {
    std::array<uint8_t, 7> y{};  // exponents of the 7 even subsets of {0,1,2,3}
    uint8_t theta = 0;           // bitmask of the 8 odd subsets of {0,1,2,3}
    bool operator<(const Monomial& o) const {
        return std::tie(y, theta) < std::tie(o.y, o.theta);
    }
};

using SuperPoly = std::map<Monomial, i128>;

static int grassmann_sign(uint8_t j, uint8_t k) {
    int swaps = 0;
    for (int b = 0; b < 8; ++b) {
        if ((k >> b) & 1) {
            uint8_t hi = static_cast<uint8_t>(j >> (b + 1));
            swaps += __builtin_popcount(hi);
        }
    }
    return (swaps & 1) ? -1 : 1;
}

static SuperPoly mul_super(const SuperPoly& A, const SuperPoly& B) {
    SuperPoly C;
    for (const auto& [ma, ca] : A) {
        if (ca == 0) continue;
        for (const auto& [mb, cb] : B) {
            if (cb == 0) continue;
            if (ma.theta & mb.theta) continue;
            Monomial mc;
            for (int e = 0; e < 7; ++e) mc.y[e] = static_cast<uint8_t>(ma.y[e] + mb.y[e]);
            mc.theta = static_cast<uint8_t>(ma.theta | mb.theta);
            int sgn = grassmann_sign(ma.theta, mb.theta);
            C[mc] += sgn * ca * cb;
        }
    }
    for (auto it = C.begin(); it != C.end();) {
        if (it->second == 0) it = C.erase(it);
        else ++it;
    }
    return C;
}

static i128 pair_super(const SuperPoly& A, const SuperPoly& B) {
    i128 total = 0;
    for (const auto& [ma, ca] : A) {
        auto it = B.find(ma);
        if (it == B.end()) continue;
        i128 w = 1;
        for (int e = 0; e < 7; ++e) w *= fact(ma.y[e]);
        total += ca * it->second * w;
    }
    return total;
}

static void gen_set_partitions(int rem, std::vector<int>& cur,
                               std::vector<std::vector<int>>& out) {
    if (rem == 0) {
        out.push_back(cur);
        return;
    }
    int low = rem & -rem;
    int rest = rem ^ low;
    for (int sub = rest; ; sub = (sub - 1) & rest) {
        int block = low | sub;
        cur.push_back(block);
        gen_set_partitions(rem ^ block, cur, out);
        cur.pop_back();
        if (sub == 0) break;
    }
}

static int perm_sign_from_blocks(const std::vector<int>& blocks, int n) {
    std::vector<int> word;
    word.reserve(n);
    for (int b : blocks) {
        for (int i = 0; i < n; ++i) {
            if ((b >> i) & 1) word.push_back(i);
        }
    }
    int inv = 0;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (word[i] > word[j]) ++inv;
    return (inv & 1) ? -1 : 1;
}

// ============================================================================
// Part 2: Canonical-layer source C_3 and radial reduction (Sections 4 - 7)
// ============================================================================

struct CanonMon {
    uint8_t r1 = 0;
    uint8_t r2 = 0;
    uint8_t theta = 0;
    bool operator<(const CanonMon& o) const {
        return std::tie(r1, r2, theta) < std::tie(o.r1, o.r2, o.theta);
    }
};

using CanonPoly = std::map<CanonMon, i128>;

static CanonPoly mul_canon(const CanonPoly& A, const CanonPoly& B) {
    CanonPoly C;
    for (const auto& [ma, ca] : A) {
        if (ca == 0) continue;
        for (const auto& [mb, cb] : B) {
            if (cb == 0) continue;
            if (ma.theta & mb.theta) continue;
            CanonMon mc;
            mc.r1 = static_cast<uint8_t>(ma.r1 + mb.r1);
            mc.r2 = static_cast<uint8_t>(ma.r2 + mb.r2);
            mc.theta = static_cast<uint8_t>(ma.theta | mb.theta);
            int sgn = grassmann_sign(ma.theta, mb.theta);
            C[mc] += sgn * ca * cb;
        }
    }
    for (auto it = C.begin(); it != C.end();) {
        if (it->second == 0) it = C.erase(it);
        else ++it;
    }
    return C;
}

struct SourceMon {
    int a = 0;
    int b = 0;
    int a1 = 0;  // exponent of lambda_1 = r_1^2 after factoring out T^|a-b|
    int a2 = 0;  // exponent of lambda_2 = r_2^2 after factoring out T^|a-b|
    i128 coeff = 0;
};

// ============================================================================
// Part 3: Combinatorial computation of A_2(N, 1) (Section 2.1) and D_4
// ============================================================================

constexpr int DET_P = 2003;  // prime > 2 * 3^5 = 486 (Hadamard bound for N <= 10)
static int INV_DET_P[DET_P];

static void init_det_inv() {
    INV_DET_P[0] = 0;
    for (int a = 1; a < DET_P; ++a) {
        INV_DET_P[a] = static_cast<int>(mod_inv(a, DET_P));
    }
}

static int det_mod_signed(int A[10][10], int n) {
    int det = 1;
    for (int col = 0; col < n; ++col) {
        int piv = -1;
        for (int r = col; r < n; ++r) {
            if (A[r][col] != 0) {
                piv = r;
                break;
            }
        }
        if (piv == -1) return 0;
        if (piv != col) {
            for (int j = col; j < n; ++j) std::swap(A[col][j], A[piv][j]);
            det = DET_P - det;
        }
        int pv = A[col][col];
        det = (det * pv) % DET_P;
        int inv_pv = INV_DET_P[pv];
        for (int r = col + 1; r < n; ++r) {
            int v = A[r][col];
            if (v == 0) continue;
            int fac = (v * inv_pv) % DET_P;
            int mfac = DET_P - fac;
            for (int j = col + 1; j < n; ++j) {
                int c = A[col][j];
                if (c != 0) {
                    A[r][j] = (A[r][j] + mfac * c) % DET_P;
                }
            }
        }
    }
    return (det > DET_P / 2) ? (det - DET_P) : det;
}

static int64_t det_bareiss(const int M_in[10][10], int n) {
    if (n == 0) return 1;
    int64_t A[10][10];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            A[i][j] = M_in[i][j];
    int64_t prev_piv = 1;
    int sign = 1;
    for (int k = 0; k < n; ++k) {
        int piv = -1;
        for (int r = k; r < n; ++r) {
            if (A[r][k] != 0) {
                piv = r;
                break;
            }
        }
        if (piv == -1) return 0;
        if (piv != k) {
            for (int j = k; j < n; ++j) std::swap(A[k][j], A[piv][j]);
            sign = -sign;
        }
        for (int i = k + 1; i < n; ++i) {
            for (int j = k + 1; j < n; ++j) {
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) / prev_piv;
            }
        }
        prev_piv = A[k][k];
    }
    return sign * A[n - 1][n - 1];
}

static int count_cycles(const int p[10], int n) {
    int vis = 0;
    int cyc = 0;
    for (int i = 0; i < n; ++i) {
        if (!(vis & (1 << i))) {
            ++cyc;
            int cur = i;
            while (!(vis & (1 << cur))) {
                vis |= (1 << cur);
                cur = p[cur];
            }
        }
    }
    return cyc;
}

static void gen_derangement_partitions(int rem, int max_part,
                                       std::vector<int>& cur,
                                       std::vector<std::vector<int>>& out) {
    if (rem == 0) {
        out.push_back(cur);
        return;
    }
    for (int p = std::min(rem, max_part); p >= 2; --p) {
        cur.push_back(p);
        gen_derangement_partitions(rem - p, p, cur, out);
        cur.pop_back();
    }
}

static i128 subfactorial(int n) {
    if (n == 0) return 1;
    if (n == 1) return 0;
    i128 a = 1, b = 0;
    for (int k = 2; k <= n; ++k) {
        i128 c = (k - 1) * (a + b);
        a = b;
        b = c;
    }
    return b;
}

static i128 compute_A2_combinatorial(int N, bool& sanity_ok) {
    if (N == 0) return 1;
    if (N <= 2) return 0;

    std::vector<std::vector<int>> parts_list;
    std::vector<int> cur;
    gen_derangement_partitions(N, N, cur, parts_list);

    i128 total_class_sizes = 0;
    i128 total = 0;

    for (const auto& parts : parts_list) {
        int s1[10]{};
        int pos = 0;
        for (int len : parts) {
            for (int k = 0; k < len - 1; ++k) s1[pos + k] = pos + k + 1;
            s1[pos + len - 1] = pos;
            pos += len;
        }
        int c1 = static_cast<int>(parts.size());

        i128 denom = 1;
        for (int len : parts) denom *= len;
        for (size_t i = 0; i < parts.size();) {
            size_t j = i;
            while (j < parts.size() && parts[j] == parts[i]) ++j;
            denom *= fact(static_cast<int>(j - i));
            i = j;
        }
        if (fact(N) % denom != 0) sanity_ok = false;
        i128 class_size = fact(N) / denom;
        total_class_sizes += class_size;

        int s2[10]{};
        i128 local_sum = 0;
        auto dfs = [&](auto&& self, int row, int used_mask) -> void {
            if (row == N) {
                int c2 = count_cycles(s2, N);
                int M[10][10];
                for (int i = 0; i < N; ++i) {
                    for (int j = 0; j < N; ++j) M[i][j] = 0;
                    M[i][i] = 1;
                    M[i][s1[i]] = 1;
                    M[i][s2[i]] = 1;
                }
                int M_copy[10][10];
                if (N <= 6) {
                    for (int i = 0; i < N; ++i)
                        for (int j = 0; j < N; ++j)
                            M_copy[i][j] = M[i][j];
                }
                int d = det_mod_signed(M, N);
                if (N <= 6 && det_bareiss(M_copy, N) != d) {
                    sanity_ok = false;
                }
                if ((c1 + c2) & 1) local_sum -= d;
                else local_sum += d;
                return;
            }
            int forbid = used_mask | (1 << row) | (1 << s1[row]);
            int avail = ((1 << N) - 1) & ~forbid;
            while (avail) {
                int j = __builtin_ctz(avail);
                avail &= avail - 1;
                s2[row] = j;
                self(self, row + 1, used_mask | (1 << j));
            }
        };
        dfs(dfs, 0, 0);
        total += class_size * local_sum;
    }

    if (total_class_sizes != subfactorial(N)) sanity_ok = false;
    return total;
}

static i128 compute_A2_bruteforce(int N) {
    std::vector<std::array<int, 10>> derangs;
    std::vector<int> p(N);
    std::iota(p.begin(), p.end(), 0);
    do {
        bool ok = true;
        for (int i = 0; i < N; ++i) {
            if (p[i] == i) { ok = false; break; }
        }
        if (ok) {
            std::array<int, 10> a{};
            for (int i = 0; i < N; ++i) a[i] = p[i];
            derangs.push_back(a);
        }
    } while (std::next_permutation(p.begin(), p.end()));

    i128 total = 0;
    for (const auto& s1 : derangs) {
        int c1 = count_cycles(s1.data(), N);
        for (const auto& s2 : derangs) {
            bool disj = true;
            for (int i = 0; i < N; ++i) {
                if (s1[i] == s2[i]) { disj = false; break; }
            }
            if (!disj) continue;
            int c2 = count_cycles(s2.data(), N);
            int M[10][10]{};
            for (int i = 0; i < N; ++i) {
                M[i][i] = 1;
                M[i][s1[i]] = 1;
                M[i][s2[i]] = 1;
            }
            int64_t d = det_bareiss(M, N);
            if ((c1 + c2) & 1) total -= d;
            else total += d;
        }
    }
    return total;
}

static int64_t compute_D4_from_latin_squares() {
    int grid[4][4]{};
    for (int i = 0; i < 4; ++i) {
        grid[0][i] = i;
        grid[i][0] = i;
    }
    int64_t diff = 0;
    auto perm_sgn4 = [](const int a[4]) -> int {
        int inv = 0;
        for (int i = 0; i < 4; ++i)
            for (int j = i + 1; j < 4; ++j)
                if (a[i] > a[j]) ++inv;
        return (inv & 1) ? -1 : 1;
    };
    auto bt = [&](auto&& self, int r, int c) -> void {
        if (r == 4) {
            int sgn = 1;
            for (int i = 0; i < 4; ++i) {
                sgn *= perm_sgn4(grid[i]);
                int col[4] = {grid[0][i], grid[1][i], grid[2][i], grid[3][i]};
                sgn *= perm_sgn4(col);
            }
            diff += sgn;
            return;
        }
        int nr = (c == 3) ? r + 1 : r;
        int nc = (c == 3) ? 1 : c + 1;
        for (int v = 0; v < 4; ++v) {
            bool used = false;
            for (int k = 0; k < c; ++k) if (grid[r][k] == v) used = true;
            for (int k = 0; k < r; ++k) if (grid[k][c] == v) used = true;
            if (used) continue;
            grid[r][c] = v;
            self(self, nr, nc);
        }
    };
    bt(bt, 1, 1);
    // D_4 = (-1)^C(4,2) * 4! * 3! * (R_4^e - R_4^o)
    return 24LL * 6LL * diff;
}

// ============================================================================
// Part 4: Polynomial helpers & verification procedure + negative controls
// ============================================================================

static std::vector<i128> poly_mul(const std::vector<i128>& a,
                                  const std::vector<i128>& b) {
    if (a.empty() || b.empty()) return {};
    std::vector<i128> c(a.size() + b.size() - 1, 0);
    for (size_t i = 0; i < a.size(); ++i)
        for (size_t j = 0; j < b.size(); ++j)
            c[i + j] += a[i] * b[j];
    return c;
}

static bool poly_eq(const std::vector<i128>& a, const std::vector<i128>& b) {
    size_t n = std::max(a.size(), b.size());
    for (size_t i = 0; i < n; ++i) {
        i128 va = (i < a.size()) ? a[i] : 0;
        i128 vb = (i < b.size()) ? b[i] : 0;
        if (va != vb) return false;
    }
    return true;
}

static std::vector<i128> expand_rational(const std::vector<i128>& num,
                                         const std::vector<i128>& den,
                                         int max_deg,
                                         bool& ok) {
    ok = (!den.empty() && den[0] == 1);
    std::vector<i128> res(max_deg + 1, 0);
    if (!ok) return res;
    for (int k = 0; k <= max_deg; ++k) {
        i128 val = (k < static_cast<int>(num.size())) ? num[k] : 0;
        for (int j = 1; j < static_cast<int>(den.size()) && j <= k; ++j) {
            val -= den[j] * res[k - j];
        }
        res[k] = val;
    }
    return res;
}

struct TableRow {
    int p;
    int n;
    i128 A2;
    int64_t Tp_mod_p;
    int64_t res_mod_p;
};

struct ClaimCandidate {
    std::vector<i128> phi_num;
    std::vector<i128> phi_den;
    std::vector<i128> C3_A;  // coefficient of 1 in C_3(z, lambda_1)
    std::vector<i128> C3_B;  // coefficient of lambda_1 in C_3(z, lambda_1)
    std::vector<TableRow> rows;
};

struct GroundTruth {
    int max_phi_k = 16;
    int max_pairing_N = 14;
    int max_comb_N = 10;
    std::vector<i128> phi_from_pairing;      // 0..16
    std::vector<i128> A2_from_pairing;       // 0..14
    std::vector<i128> A2_from_derangements;  // 0..10
    std::vector<i128> C3_A;
    std::vector<i128> C3_B;
    bool C3_diagonal_and_lambda1_only = false;
    i128 Z2 = 0;
    bool radial_closed_form_identities_ok = false;
    std::vector<i128> H_C3;                  // 0..16
    bool H_C3_integral = false;
    bool internal_sanity_ok = true;
};

static bool verify_candidate(const ClaimCandidate& cand,
                             const GroundTruth& gt,
                             std::string& reason) {
    if (!gt.internal_sanity_ok || !gt.C3_diagonal_and_lambda1_only ||
        !gt.radial_closed_form_identities_ok || !gt.H_C3_integral) {
        reason = "ground truth internal sanity check failed";
        return false;
    }

    // 1. Expand candidate Phi_3(z) and compare against direct 4-index pairing.
    bool rat_ok = false;
    auto cand_phi = expand_rational(cand.phi_num, cand.phi_den, gt.max_phi_k, rat_ok);
    if (!rat_ok) {
        reason = "candidate Phi_3 denominator does not have constant term 1";
        return false;
    }
    for (int k = 0; k <= gt.max_phi_k; ++k) {
        if (cand_phi[k] != gt.phi_from_pairing[k]) {
            reason = "Phi_3 coefficient mismatch at z^" + std::to_string(k);
            return false;
        }
    }
    // Check Lemma 2.5 initial coefficients phi_{3,k} = (-6)^k / k! for 0 <= k <= 3.
    i128 pow_m6 = 1;
    for (int k = 0; k <= 3; ++k) {
        if (pow_m6 % fact(k) != 0 || cand_phi[k] != pow_m6 / fact(k)) {
            reason = "Lemma 2.5 initial coefficient mismatch at k=" + std::to_string(k);
            return false;
        }
        pow_m6 *= -6;
    }

    // 2. Check canonical-layer source C_3 and all-orders rational identity.
    if (!poly_eq(cand.C3_A, gt.C3_A) || !poly_eq(cand.C3_B, gt.C3_B)) {
        reason = "canonical-layer source C_3 mismatch";
        return false;
    }
    // From R_2(e_2^j)/(j!)^2 = C(j+2,2) and R_2(lambda_1 e_2^j)/(j!)^2 = 3 C(j+3,3)
    // proved for all j >= 0 via polynomial degree bounds:
    // Phi_3(z) = (C3_A(z)*(1+z) + 3*C3_B(z)) / (1+z)^4.
    auto term1 = poly_mul(cand.C3_A, {1, 1});
    std::vector<i128> lhs_num(std::max(term1.size(), cand.C3_B.size()), 0);
    for (size_t i = 0; i < term1.size(); ++i) lhs_num[i] += term1[i];
    for (size_t i = 0; i < cand.C3_B.size(); ++i) lhs_num[i] += 3 * cand.C3_B[i];
    std::vector<i128> lhs_den = {1, 4, 6, 4, 1};
    if (!poly_eq(poly_mul(lhs_num, cand.phi_den), poly_mul(cand.phi_num, lhs_den))) {
        reason = "all-orders radial rational identity failed";
        return false;
    }

    // 3. Check Lemma 6.2: H_{C_3} = Z_2 * Phi_3.
    for (int k = 0; k <= gt.max_phi_k; ++k) {
        if (gt.H_C3[k] != gt.Z2 * cand_phi[k]) {
            reason = "H_{C_3} != Z_2 * Phi_3 at z^" + std::to_string(k);
            return false;
        }
    }

    // 4. Check A_2(N, 1) = N! [z^N] e^{6z} Phi_3(z) against pairing and derangements.
    std::vector<i128> A2_series(gt.max_pairing_N + 1, 0);
    for (int N = 0; N <= gt.max_pairing_N; ++N) {
        i128 sum = 0;
        for (int k = 0; k <= N; ++k) {
            i128 falling = fact(N) / fact(N - k);
            i128 cpow = 1;
            for (int e = 0; e < N - k; ++e) cpow *= 6;
            sum += falling * cpow * cand_phi[k];
        }
        A2_series[N] = sum;
        if (sum != gt.A2_from_pairing[N]) {
            reason = "A_2(" + std::to_string(N) + ",1) series vs pairing mismatch";
            return false;
        }
        if (N <= gt.max_comb_N && sum != gt.A2_from_derangements[N]) {
            reason = "A_2(" + std::to_string(N) + ",1) series vs derangement mismatch";
            return false;
        }
    }

    // 5. Check Section 7 table rows via Theorems 2.6, 6.3 and Proposition 2.1.
    for (const auto& row : cand.rows) {
        int p = row.p;
        int n = row.n;
        if (n != p + 3 || n > gt.max_pairing_N) {
            reason = "invalid (p,n) row";
            return false;
        }
        if (row.A2 != gt.A2_from_pairing[n] || row.A2 != A2_series[n]) {
            reason = "table A_2(" + std::to_string(n) + ",1) mismatch";
            return false;
        }
        if (n <= gt.max_comb_N && row.A2 != gt.A2_from_derangements[n]) {
            reason = "table A_2(" + std::to_string(n) + ",1) combinatorial mismatch";
            return false;
        }
        // Theorem 2.6 (scalar criterion)
        int64_t inv6 = mod_inv(6, p);
        int64_t Tp = 0;
        int64_t inv6_j = 1;
        int64_t jfact = 1;
        for (int j = 0; j < p; ++j) {
            if (j > 0) {
                jfact = (jfact * j) % p;
                inv6_j = (inv6_j * inv6) % p;
            }
            int64_t sgn = (j & 1) ? (p - 1) : 1;
            int64_t coeff = mod_norm(cand_phi[4 + j], p);
            int64_t term = (((sgn * jfact) % p) * inv6_j) % p;
            term = (term * coeff) % p;
            Tp = (Tp + term) % p;
        }
        if (Tp != row.Tp_mod_p) {
            reason = "T_" + std::to_string(p) + " mod p mismatch";
            return false;
        }
        int64_t res_scalar = mod_norm(4 * (Tp - 72), p);
        if (res_scalar != row.res_mod_p) {
            reason = "scalar criterion residue mismatch for p=" + std::to_string(p);
            return false;
        }

        // Theorem 6.3 (source criterion)
        int64_t W3p = 0;
        jfact = 1;
        for (int j = 0; j < p; ++j) {
            if (j > 0) jfact = (jfact * j) % p;
            int64_t sgn = (j & 1) ? (p - 1) : 1;
            int64_t cpow = mod_pow(6, p - 1 - j, p);
            int64_t hcoeff = mod_norm(gt.H_C3[4 + j], p);
            int64_t term = (((sgn * jfact) % p) * cpow) % p;
            term = (term * hcoeff) % p;
            W3p = (W3p + term) % p;
        }
        W3p = mod_norm(W3p - 72 * mod_norm(gt.H_C3[0], p), p);
        int64_t res_source = mod_norm(4 * mod_inv(mod_norm(gt.Z2, p), p) * W3p, p);
        if (res_source != row.res_mod_p) {
            reason = "source criterion residue mismatch for p=" + std::to_string(p);
            return false;
        }

        // Proposition 2.1 (ladder congruence)
        if (row.A2 % p != 0) {
            reason = "p does not divide A_2(p+3,1)";
            return false;
        }
        int64_t res_ladder = mod_norm(2 * mod_inv(3, p) * mod_norm(row.A2 / p, p), p);
        if (res_ladder != row.res_mod_p) {
            reason = "ladder congruence residue mismatch for p=" + std::to_string(p);
            return false;
        }
    }

    reason = "all checks passed";
    return true;
}

int main() {
    init_det_inv();
    GroundTruth gt;

    // ------------------------------------------------------------------------
    // Step A: Build 4-index superalgebra polynomials P, Q, Pbar, Qbar
    // ------------------------------------------------------------------------
    int even_idx[16];
    int odd_idx[16];
    std::fill(std::begin(even_idx), std::end(even_idx), -1);
    std::fill(std::begin(odd_idx), std::end(odd_idx), -1);
    int ne = 0, no = 0;
    for (int mask = 1; mask < 16; ++mask) {
        if (__builtin_popcount(mask) % 2 == 0) even_idx[mask] = ne++;
        else odd_idx[mask] = no++;
    }
    if (ne != 7 || no != 8) gt.internal_sanity_ok = false;

    std::vector<std::vector<int>> partitions;
    std::vector<int> cur_part;
    gen_set_partitions(15, cur_part, partitions);
    if (partitions.size() != 15) gt.internal_sanity_ok = false;  // Bell(4) = 15

    SuperPoly P, Q, Pbar, Qbar;
    for (auto blocks : partitions) {
        std::sort(blocks.begin(), blocks.end());  // fixed subset order = bitmask order
        int s = perm_sign_from_blocks(blocks, 4);
        i128 wt = 1;
        bool has_singleton_0 = false;
        bool is_whole_set = (blocks.size() == 1 && blocks[0] == 15);
        Monomial mon;
        for (int b : blocks) {
            int sz = __builtin_popcount(b);
            i128 mk = ((sz - 1) % 2 ? -1 : 1) * fact(sz - 1);
            wt *= mk;
            if (b == 1) has_singleton_0 = true;
            if (sz % 2 == 0) mon.y[even_idx[b]] = 1;
            else mon.theta = static_cast<uint8_t>(mon.theta | (1u << odd_idx[b]));
        }
        Q[mon] += s;
        if (!is_whole_set) Qbar[mon] += s;
        if (!has_singleton_0) {
            P[mon] += -wt * s;
            if (!is_whole_set) Pbar[mon] += -wt * s;
        }
    }

    // Compute phi_{3,k} = <Pbar^k, Qbar^k> / (k!)^2 directly for k = 0..16.
    gt.phi_from_pairing.resize(gt.max_phi_k + 1, 0);
    SuperPoly Pbar_pow, Qbar_pow;
    Pbar_pow[Monomial{}] = 1;
    Qbar_pow[Monomial{}] = 1;
    for (int k = 0; k <= gt.max_phi_k; ++k) {
        i128 val = pair_super(Pbar_pow, Qbar_pow);
        i128 fk2 = fact(k) * fact(k);
        if (val % fk2 != 0) gt.internal_sanity_ok = false;
        gt.phi_from_pairing[k] = val / fk2;
        if (k < gt.max_phi_k) {
            Pbar_pow = mul_super(Pbar_pow, Pbar);
            Qbar_pow = mul_super(Qbar_pow, Qbar);
        }
    }

    // Compute A_2(N, 1) = <P^N, Q^N> / N! directly for N = 0..14.
    gt.A2_from_pairing.resize(gt.max_pairing_N + 1, 0);
    SuperPoly P_pow, Q_pow;
    P_pow[Monomial{}] = 1;
    Q_pow[Monomial{}] = 1;
    for (int N = 0; N <= gt.max_pairing_N; ++N) {
        i128 val = pair_super(P_pow, Q_pow);
        i128 fN = fact(N);
        if (val % fN != 0) gt.internal_sanity_ok = false;
        gt.A2_from_pairing[N] = val / fN;
        if (N < gt.max_pairing_N) {
            P_pow = mul_super(P_pow, P);
            Q_pow = mul_super(Q_pow, Q);
        }
    }

    // ------------------------------------------------------------------------
    // Step B: Canonical-layer source C_3 and radial reduction R_2
    // ------------------------------------------------------------------------
    int idx_01 = even_idx[3];
    int idx_23 = even_idx[12];
    int idx_I = even_idx[15];

    auto specialize_prime = [&](const SuperPoly& poly, i128 expected_whole,
                                i128 expected_pair_only) -> CanonPoly {
        CanonPoly out;
        i128 got_whole = 0, got_pair_only = 0;
        for (const auto& [m, c] : poly) {
            bool vanishes = false;
            for (int e = 0; e < 7; ++e) {
                if (e != idx_01 && e != idx_23 && e != idx_I && m.y[e] > 0) {
                    vanishes = true;
                    break;
                }
            }
            if (vanishes) continue;
            if (m.y[idx_I] > 0) {
                got_whole += c;
                continue;
            }
            if (m.theta == 0) {
                if (m.y[idx_01] == 1 && m.y[idx_23] == 1) got_pair_only += c;
                else gt.internal_sanity_ok = false;
                continue;
            }
            CanonMon cm;
            cm.r1 = m.y[idx_01];
            cm.r2 = m.y[idx_23];
            cm.theta = m.theta;
            out[cm] += c;
        }
        if (got_whole != expected_whole || got_pair_only != expected_pair_only) {
            gt.internal_sanity_ok = false;
        }
        return out;
    };

    CanonPoly P_prime = specialize_prime(P, 6, -1);  // m! = 6, sigma_2 = -1
    CanonPoly Q_prime = specialize_prime(Q, 1, 1);

    std::vector<CanonPoly> Pp_pows(6), Qp_pows(6);
    Pp_pows[0][CanonMon{}] = 1;
    Qp_pows[0][CanonMon{}] = 1;
    for (int k = 1; k <= 5; ++k) {
        Pp_pows[k] = mul_canon(Pp_pows[k - 1], P_prime);
        Qp_pows[k] = mul_canon(Qp_pows[k - 1], Q_prime);
    }
    // Verify nilpotency: (P')^5 = (Q')^5 = 0 so C_3 is an exact finite polynomial.
    if (!Pp_pows[5].empty() || !Qp_pows[5].empty()) gt.internal_sanity_ok = false;

    std::vector<SourceMon> C3_mons;
    gt.C3_diagonal_and_lambda1_only = true;
    gt.C3_A.assign(5, 0);
    gt.C3_B.assign(5, 0);

    for (int a = 0; a <= 4; ++a) {
        for (int b = 0; b <= 4; ++b) {
            std::map<std::pair<int, int>, i128> rad_poly;
            for (const auto& [ml, cl] : Pp_pows[a]) {
                for (const auto& [mr, cr] : Qp_pows[b]) {
                    if (ml.theta == mr.theta) {
                        rad_poly[{ml.r1 + mr.r1, ml.r2 + mr.r2}] += cl * cr;
                    }
                }
            }
            i128 denom = fact(a) * fact(b);
            int d = std::abs(a - b);
            for (const auto& [exps, val] : rad_poly) {
                if (val == 0) continue;
                if (val % denom != 0) gt.internal_sanity_ok = false;
                i128 c = val / denom;
                int e1 = exps.first, e2 = exps.second;
                if (e1 < d || e2 < d || ((e1 - d) % 2 != 0) || ((e2 - d) % 2 != 0)) {
                    gt.internal_sanity_ok = false;
                }
                int a1 = (e1 - d) / 2;
                int a2 = (e2 - d) / 2;
                C3_mons.push_back({a, b, a1, a2, c});
                if (a != b || a2 != 0 || a1 > 1) {
                    gt.C3_diagonal_and_lambda1_only = false;
                } else if (a1 == 0) {
                    gt.C3_A[a] += c;
                } else {
                    gt.C3_B[a] += c;
                }
            }
        }
    }

    // Expand Delta_2(lambda)^4 = (lambda_1 - lambda_2)^4 directly.
    std::array<i128, 5> delta4 = {1, 0, 0, 0, 0};  // coeff of l1^k * l2^(deg-k)
    for (int step = 0; step < 4; ++step) {
        std::array<i128, 5> nxt{};
        for (int k = 0; k <= step; ++k) {
            nxt[k + 1] += delta4[k];   // * lambda_1
            nxt[k] -= delta4[k];       // * (-lambda_2)
        }
        delta4 = nxt;
    }

    auto M2 = [&](int b1, int b2) -> i128 {
        i128 s = 0;
        for (int nu1 = 0; nu1 <= 4; ++nu1) {
            int nu2 = 4 - nu1;
            s += delta4[nu1] * fact(b1 + nu1) * fact(b2 + nu2);
        }
        return s;
    };

    gt.Z2 = M2(0, 0);
    // Check Lemma 4.3: Z_2 = prod_{j=1}^2 (2j)!(2j-2)!/2 = 1 * 24 = 24.
    i128 Z2_selberg = (fact(2) * fact(0) / 2) * (fact(4) * fact(2) / 2);
    if (gt.Z2 != 24 || gt.Z2 != Z2_selberg) gt.internal_sanity_ok = false;

    // Verify all-orders radial identities for R_2(e_2^j)/(j!)^2 and R_2(lambda_1 e_2^j)/(j!)^2:
    // M2(j, j) / (j!)^2 has degree <= 4 in j -> 5 points (j=0..4) prove it for all j >= 0.
    // M2(j+1, j) / (j!)^2 has degree <= 5 in j -> 6 points (j=0..5) prove it for all j >= 0.
    gt.radial_closed_form_identities_ok = true;
    for (int j = 0; j <= 4; ++j) {
        i128 lhs = M2(j, j);
        i128 rhs = gt.Z2 * fact(j) * fact(j) * ((j + 2) * (j + 1) / 2);
        if (lhs != rhs) gt.radial_closed_form_identities_ok = false;
    }
    for (int j = 0; j <= 5; ++j) {
        i128 lhs = M2(j + 1, j);
        i128 rhs = gt.Z2 * fact(j) * fact(j) * (3 * (j + 3) * (j + 2) * (j + 1) / 6);
        if (lhs != rhs) gt.radial_closed_form_identities_ok = false;
    }

    // Compute H_{C_3}[k] for k = 0..16 directly from Section 6 definition.
    gt.H_C3.assign(gt.max_phi_k + 1, 0);
    gt.H_C3_integral = true;
    for (const auto& mu : C3_mons) {
        int d = std::abs(mu.a - mu.b);
        int M = std::max(mu.a, mu.b);
        int extra_sign_exp = (mu.b > mu.a) ? (mu.b - mu.a) : 0;
        for (int k = M; k <= gt.max_phi_k; ++k) {
            int j = k - M;
            i128 num = M2(mu.a1 + d + j, mu.a2 + d + j);
            i128 den = fact(j) * fact(j + d);
            if (num % den != 0) gt.H_C3_integral = false;
            i128 sgn = ((extra_sign_exp + j) & 1) ? -1 : 1;
            gt.H_C3[k] += mu.coeff * sgn * (num / den);
        }
    }

    // ------------------------------------------------------------------------
    // Step C: Direct combinatorial computation of A_2(N, 1) for 0 <= N <= 10
    //         and cross-check with brute force (N=4,5) and Latin squares (D_4)
    // ------------------------------------------------------------------------
    gt.A2_from_derangements.resize(gt.max_comb_N + 1, 0);
    for (int N = 0; N <= gt.max_comb_N; ++N) {
        gt.A2_from_derangements[N] = compute_A2_combinatorial(N, gt.internal_sanity_ok);
    }
    if (compute_A2_bruteforce(4) != gt.A2_from_derangements[4]) gt.internal_sanity_ok = false;
    if (compute_A2_bruteforce(5) != gt.A2_from_derangements[5]) gt.internal_sanity_ok = false;

    int64_t D4 = compute_D4_from_latin_squares();
    if (D4 != 576 || gt.A2_from_derangements[4] != -3 * D4 / 24) {
        gt.internal_sanity_ok = false;
    }

    // ------------------------------------------------------------------------
    // Step D: Check the paper's actual claim + negative controls
    // ------------------------------------------------------------------------
    ClaimCandidate paper_claim;
    paper_claim.phi_num = {1, -2, 0, 4, -8};  // (1 - 2z)(1 + 4z^3)
    paper_claim.phi_den = {1, 4, 6, 4, 1};    // (1 + z)^4
    paper_claim.C3_A = {1, -6, 12, -8};       // (1 - 2z)^3
    paper_claim.C3_B = {0, 1, -2};            // z(1 - 2z)
    paper_claim.rows = {
        {5,  8,  static_cast<i128>(-1088640LL),        4, 3},
        {7,  10, static_cast<i128>(-80123904LL),       0, 6},
        {11, 14, static_cast<i128>(-1635820572672LL),  5, 7},
    };

    std::string paper_reason;
    bool paper_ok = verify_candidate(paper_claim, gt, paper_reason);

    // Negative controls: deliberately corrupted copies run through the SAME verifier.
    ClaimCandidate ctrl_bad_phi = paper_claim;
    ctrl_bad_phi.phi_num[3] += 1;  // (1 - 2z)(1 + 4z^3) -> +z^3 perturbation
    std::string ctrl1_reason;
    bool ctrl1_ok = verify_candidate(ctrl_bad_phi, gt, ctrl1_reason);

    ClaimCandidate ctrl_bad_res = paper_claim;
    ctrl_bad_res.rows[0].res_mod_p = (ctrl_bad_res.rows[0].res_mod_p + 1) % 5;
    std::string ctrl2_reason;
    bool ctrl2_ok = verify_candidate(ctrl_bad_res, gt, ctrl2_reason);

    ClaimCandidate ctrl_bad_c3 = paper_claim;
    ctrl_bad_c3.C3_B[1] += 1;  // corrupt lambda_1*tu coefficient in C_3
    std::string ctrl3_reason;
    bool ctrl3_ok = verify_candidate(ctrl_bad_c3, gt, ctrl3_reason);

    bool all_controls_rejected = (!ctrl1_ok && !ctrl2_ok && !ctrl3_ok);

    // Human-readable diagnostic log
    std::cout << "Phi_3 pairing check (k=0..8): ";
    for (int k = 0; k <= 8; ++k) {
        if (k) std::cout << ", ";
        std::cout << i128_to_str(gt.phi_from_pairing[k]);
    }
    std::cout << "\n";
    std::cout << "Z_2 = " << i128_to_str(gt.Z2)
              << ", D_4(Latin squares) = " << D4
              << ", A_2(4,1) = " << i128_to_str(gt.A2_from_derangements[4]) << "\n";
    std::cout << "A_2(8,1): comb=" << i128_to_str(gt.A2_from_derangements[8])
              << " pairing=" << i128_to_str(gt.A2_from_pairing[8]) << "\n";
    std::cout << "A_2(10,1): comb=" << i128_to_str(gt.A2_from_derangements[10])
              << " pairing=" << i128_to_str(gt.A2_from_pairing[10]) << "\n";
    std::cout << "A_2(14,1): pairing=" << i128_to_str(gt.A2_from_pairing[14]) << "\n";
    std::cout << "Paper check: " << (paper_ok ? "PASS" : "FAIL")
              << " (" << paper_reason << ")\n";
    std::cout << "Negative controls: bad_phi=" << (ctrl1_ok ? "ACCEPTED" : "REJECTED")
              << " (" << ctrl1_reason << "); "
              << "bad_res=" << (ctrl2_ok ? "ACCEPTED" : "REJECTED")
              << " (" << ctrl2_reason << "); "
              << "bad_C3=" << (ctrl3_ok ? "ACCEPTED" : "REJECTED")
              << " (" << ctrl3_reason << ")\n";

    std::string result_str = paper_ok ? "PART" : "FAILS";
    std::string control_str = all_controls_rejected ? "REJECTED" : "ACCEPTED";

    std::ostringstream nums;
    nums << "Z_2=" << i128_to_str(gt.Z2)
         << "; phi_3[0..8]=[";
    for (int k = 0; k <= 8; ++k) {
        if (k) nums << ",";
        nums << i128_to_str(gt.phi_from_pairing[k]);
    }
    nums << "]; D_4=" << D4
         << "; A_2(8,1)=" << i128_to_str(gt.A2_from_derangements[8])
         << "; A_2(10,1)=" << i128_to_str(gt.A2_from_derangements[10])
         << "; A_2(14,1)=" << i128_to_str(gt.A2_from_pairing[14])
         << "; (p=5,n=8: T_5=4, res=3); (p=7,n=10: T_7=0, res=6); (p=11,n=14: T_11=5, res=7)";

    std::cout << "{\"result\": \"" << result_str
              << "\", \"checked\": \"Phi_3=(1-2z)(1+4z^3)/(1+z)^4 from 4-index superalgebra pairing (k=0..16) and all-orders canonical-layer source C_3 and radial reduction R_2 (Z_2=24); A_2(N,1) from pairing (N=0..14) and directly from arc-disjoint derangements and determinants (N=0..10, including N=8,10); D_4=576 from Latin squares; Section 7 table and agreement of Theorems 2.6, 6.3 and Proposition 2.1 for (p,n)=(5,8),(7,10),(11,14)\""
              << ", \"not_checked\": \"direct computation of D_8, D_10, D_14 from [prod x_ij] det(X)^n or Latin squares of orders 8, 10, 14 (cited from external preprint [AT1116]) and direct derangement enumeration for A_2(14,1)\""
              << ", \"control\": \"" << control_str
              << "\", \"numbers\": \"" << nums.str() << "\"}\n";
    return 0;
}
