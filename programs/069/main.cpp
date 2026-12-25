// Independent verification of Theorem 1 (main finite claim) of:
// "Additive colourings of localized heptagon unit-distance graphs"
// Compile: g++ -O2 -std=c++20 verify.cpp -o verify

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <vector>

namespace {

constexpr int DEG = 12;
// Phi_42(X) = X^12 + X^11 - X^9 - X^8 + X^6 - X^4 - X^3 + X + 1
constexpr std::array<int64_t, 13> PHI42 = {
    1, 1, 0, -1, -1, 0, 1, 0, -1, -1, 0, 1, 1
};

using Elem = std::array<int64_t, DEG>;

Elem zero_elem() {
    Elem e{};
    e.fill(0);
    return e;
}

Elem one_elem() {
    Elem e = zero_elem();
    e[0] = 1;
    return e;
}

Elem add(const Elem& a, const Elem& b) {
    Elem r{};
    for (int i = 0; i < DEG; ++i) r[i] = a[i] + b[i];
    return r;
}

Elem sub(const Elem& a, const Elem& b) {
    Elem r{};
    for (int i = 0; i < DEG; ++i) r[i] = a[i] - b[i];
    return r;
}

Elem neg(const Elem& a) {
    Elem r{};
    for (int i = 0; i < DEG; ++i) r[i] = -a[i];
    return r;
}

Elem scale(const Elem& a, int64_t s) {
    Elem r{};
    for (int i = 0; i < DEG; ++i) r[i] = a[i] * s;
    return r;
}

bool div_exact(const Elem& a, int64_t d, Elem& out) {
    for (int i = 0; i < DEG; ++i) {
        if (a[i] % d != 0) return false;
        out[i] = a[i] / d;
    }
    return true;
}

Elem mul(const Elem& a, const Elem& b) {
    std::array<int64_t, 2 * DEG - 1> p{};
    p.fill(0);
    for (int i = 0; i < DEG; ++i) {
        if (a[i] == 0) continue;
        for (int j = 0; j < DEG; ++j) {
            p[i + j] += a[i] * b[j];
        }
    }
    for (int i = 2 * DEG - 2; i >= DEG; --i) {
        int64_t c = p[i];
        if (c == 0) continue;
        for (int j = 0; j <= DEG; ++j) {
            p[i - DEG + j] -= c * PHI42[j];
        }
    }
    Elem r{};
    for (int i = 0; i < DEG; ++i) r[i] = p[i];
    return r;
}

int mod_pos(int64_t x, int m) {
    int64_t r = x % m;
    if (r < 0) r += m;
    return static_cast<int>(r);
}

Elem mod_elem(const Elem& a, int m) {
    Elem r{};
    for (int i = 0; i < DEG; ++i) r[i] = mod_pos(a[i], m);
    return r;
}

Elem mul_mod(const Elem& a, const Elem& b, int m) {
    return mod_elem(mul(a, b), m);
}

Elem scale_mod(const Elem& a, int s, int m) {
    Elem r{};
    for (int i = 0; i < DEG; ++i) r[i] = mod_pos(a[i] * s, m);
    return r;
}

uint16_t elem_to_bits2(const Elem& e) {
    uint16_t mask = 0;
    for (int i = 0; i < DEG; ++i) {
        if (mod_pos(e[i], 2) != 0) mask |= static_cast<uint16_t>(1u << i);
    }
    return mask;
}

// Verify polynomial identity: (X^7 + 1)(X^3 + 1) * Phi_42(X) == (X^21 + 1)(X + 1)
bool verify_phi42_identity() {
    auto poly_mul = [](const std::vector<int64_t>& a, const std::vector<int64_t>& b) {
        std::vector<int64_t> r(a.size() + b.size() - 1, 0);
        for (size_t i = 0; i < a.size(); ++i)
            for (size_t j = 0; j < b.size(); ++j)
                r[i + j] += a[i] * b[j];
        return r;
    };
    std::vector<int64_t> x7p1(8, 0); x7p1[0] = 1; x7p1[7] = 1;
    std::vector<int64_t> x3p1(4, 0); x3p1[0] = 1; x3p1[3] = 1;
    std::vector<int64_t> phi(PHI42.begin(), PHI42.end());
    std::vector<int64_t> lhs = poly_mul(poly_mul(x7p1, x3p1), phi);

    std::vector<int64_t> x21p1(22, 0); x21p1[0] = 1; x21p1[21] = 1;
    std::vector<int64_t> xp1 = {1, 1};
    std::vector<int64_t> rhs = poly_mul(x21p1, xp1);
    return lhs == rhs;
}

// Jet algebra F_7[y]/(y^6)
using Jet6 = std::array<int, 6>;

Jet6 jet_mul(const Jet6& a, const Jet6& b) {
    Jet6 r{};
    r.fill(0);
    for (int i = 0; i < 6; ++i) {
        for (int j = 0; i + j < 6; ++j) {
            r[i + j] = (r[i + j] + a[i] * b[j]) % 7;
        }
    }
    return r;
}

Jet6 eval_poly_jet7(const int64_t* coeffs, int len, int root) {
    Jet6 res{};
    res.fill(0);
    Jet6 lin = {mod_pos(root, 7), 1, 0, 0, 0, 0}; // root + y
    for (int i = len - 1; i >= 0; --i) {
        res = jet_mul(res, lin);
        res[0] = (res[0] + mod_pos(coeffs[i], 7)) % 7;
    }
    return res;
}

Jet6 eval_elem_jet7(const Elem& e, int root) {
    return eval_poly_jet7(e.data(), DEG, root);
}

int ord_y(const Jet6& j) {
    for (int i = 0; i < 6; ++i) {
        if (j[i] != 0) return i;
    }
    return 6;
}

int rank_mod_p(std::vector<std::vector<int>> mat, int p) {
    int rows = static_cast<int>(mat.size());
    if (rows == 0) return 0;
    int cols = static_cast<int>(mat[0].size());
    auto inv_mod = [p](int a) {
        a %= p; if (a < 0) a += p;
        for (int x = 1; x < p; ++x) if ((a * x) % p == 1) return x;
        return 0;
    };
    int r = 0;
    for (int c = 0; c < cols && r < rows; ++c) {
        int piv = -1;
        for (int i = r; i < rows; ++i) {
            if (mat[i][c] % p != 0) { piv = i; break; }
        }
        if (piv == -1) continue;
        std::swap(mat[r], mat[piv]);
        int inv = inv_mod(mat[r][c]);
        for (int j = c; j < cols; ++j) mat[r][j] = (mat[r][j] * inv) % p;
        for (int i = 0; i < rows; ++i) {
            if (i == r || mat[i][c] == 0) continue;
            int f = mat[i][c];
            for (int j = c; j < cols; ++j) {
                mat[i][j] = (mat[i][j] - f * mat[r][j]) % p;
                if (mat[i][j] < 0) mat[i][j] += p;
            }
        }
        ++r;
    }
    return r;
}

// Solve A x = b mod p for square invertible matrix A
bool solve_linear_mod_p(std::vector<std::vector<int>> A, std::vector<int> b, int p, std::vector<int>& x) {
    int n = static_cast<int>(A.size());
    auto inv_mod = [p](int a) {
        a %= p; if (a < 0) a += p;
        for (int t = 1; t < p; ++t) if ((a * t) % p == 1) return t;
        return 0;
    };
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) A[i][j] = mod_pos(A[i][j], p);
        b[i] = mod_pos(b[i], p);
    }
    for (int c = 0; c < n; ++c) {
        int piv = -1;
        for (int i = c; i < n; ++i) {
            if (A[i][c] != 0) { piv = i; break; }
        }
        if (piv == -1) return false;
        std::swap(A[c], A[piv]);
        std::swap(b[c], b[piv]);
        int inv = inv_mod(A[c][c]);
        for (int j = c; j < n; ++j) A[c][j] = (A[c][j] * inv) % p;
        b[c] = (b[c] * inv) % p;
        for (int i = 0; i < n; ++i) {
            if (i == c || A[i][c] == 0) continue;
            int f = A[i][c];
            for (int j = c; j < n; ++j) {
                A[i][j] = (A[i][j] - f * A[c][j]) % p;
                if (A[i][j] < 0) A[i][j] += p;
            }
            b[i] = (b[i] - f * b[c]) % p;
            if (b[i] < 0) b[i] += p;
        }
    }
    x = b;
    return true;
}

// Exact 3-colouring solver via backtracking with unit propagation & MRV
struct ThreeColSolver {
    int n = 0;
    const std::vector<std::vector<int>>* adj = nullptr;
    std::vector<int8_t> solution;
    int64_t nodes = 0;

    bool assign_and_propagate(std::vector<uint8_t>& dom, std::vector<int8_t>& col,
                              int start_v, int c) const {
        if (!(dom[start_v] & (1u << c))) return false;
        dom[start_v] = static_cast<uint8_t>(1u << c);
        std::vector<int> q;
        q.push_back(start_v);
        size_t head = 0;
        while (head < q.size()) {
            int u = q[head++];
            int cu = std::countr_zero(static_cast<unsigned>(dom[u]));
            if (col[u] != -1) {
                if (col[u] != cu) return false;
                continue;
            }
            col[u] = static_cast<int8_t>(cu);
            uint8_t mask = static_cast<uint8_t>((~(1u << cu)) & 7u);
            for (int w : (*adj)[u]) {
                if (col[w] == cu) return false;
                uint8_t nd = dom[w] & mask;
                if (nd == 0) return false;
                if (nd != dom[w]) {
                    dom[w] = nd;
                    if ((nd & (nd - 1)) == 0) {
                        q.push_back(w);
                    }
                }
            }
        }
        return true;
    }

    bool dfs(const std::vector<uint8_t>& dom, const std::vector<int8_t>& col) {
        ++nodes;
        int best = -1;
        int best_size = 4;
        int best_assigned_nb = -1;
        int best_deg = -1;
        for (int v = 0; v < n; ++v) {
            if (col[v] != -1) continue;
            int sz = std::popcount(static_cast<unsigned>(dom[v]));
            if (sz < best_size) {
                int anb = 0;
                for (int w : (*adj)[v]) if (col[w] != -1) ++anb;
                best = v;
                best_size = sz;
                best_assigned_nb = anb;
                best_deg = static_cast<int>((*adj)[v].size());
            } else if (sz == best_size) {
                int anb = 0;
                for (int w : (*adj)[v]) if (col[w] != -1) ++anb;
                int dg = static_cast<int>((*adj)[v].size());
                if (anb > best_assigned_nb ||
                    (anb == best_assigned_nb && dg > best_deg)) {
                    best = v;
                    best_assigned_nb = anb;
                    best_deg = dg;
                }
            }
        }
        if (best == -1) {
            solution = col;
            return true;
        }
        for (int c = 0; c < 3; ++c) {
            if (dom[best] & (1u << c)) {
                auto dom2 = dom;
                auto col2 = col;
                if (assign_and_propagate(dom2, col2, best, c)) {
                    if (dfs(dom2, col2)) return true;
                }
            }
        }
        return false;
    }

    bool solve(int num_v, const std::vector<std::vector<int>>& g) {
        n = num_v;
        adj = &g;
        nodes = 0;
        solution.clear();
        if (n == 0) return true;

        std::vector<uint8_t> dom(n, 7u);
        std::vector<int8_t> col(n, -1);

        // Symmetry break: find a triangle if one exists and fix it to (0, 1, 2)
        int t0 = -1, t1 = -1, t2 = -1;
        for (int u = 0; u < n && t0 == -1; ++u) {
            for (int v : g[u]) {
                if (v <= u) continue;
                for (int w : g[v]) {
                    if (w <= v) continue;
                    if (std::find(g[u].begin(), g[u].end(), w) != g[u].end()) {
                        t0 = u; t1 = v; t2 = w;
                        break;
                    }
                }
                if (t0 != -1) break;
            }
        }

        if (t0 != -1) {
            if (!assign_and_propagate(dom, col, t0, 0)) return false;
            if (!assign_and_propagate(dom, col, t1, 1)) return false;
            if (!assign_and_propagate(dom, col, t2, 2)) return false;
        } else {
            if (!assign_and_propagate(dom, col, 0, 0)) return false;
        }
        return dfs(dom, col);
    }
};

// Verify a matrix over F_2 with R rows is nonzero on all given bitmasks
bool verify_binary_matrix(const std::vector<uint16_t>& rows, const std::vector<uint16_t>& dirs) {
    for (uint16_t d : dirs) {
        bool nz = false;
        for (uint16_t r : rows) {
            if (std::popcount(static_cast<unsigned>(r & d)) & 1) {
                nz = true;
                break;
            }
        }
        if (!nz) return false;
    }
    return true;
}

uint16_t row_to_mask(const std::array<int, DEG>& row) {
    uint16_t m = 0;
    for (int i = 0; i < DEG; ++i) {
        if (row[i] & 1) m |= static_cast<uint16_t>(1u << i);
    }
    return m;
}

// Exhaustive count of homomorphisms O -> Z/2Z nonzero on dirs (mod 2)
int64_t count_mod2(const std::vector<uint16_t>& dirs) {
    int64_t cnt = 0;
    for (uint16_t b = 0; b < 4096; ++b) {
        bool ok = true;
        for (uint16_t d : dirs) {
            if ((std::popcount(static_cast<unsigned>(b & d)) & 1) == 0) {
                ok = false;
                break;
            }
        }
        if (ok) ++cnt;
    }
    return cnt;
}

// Exhaustive count of homomorphisms O -> Z/3Z nonzero on all 3^12 maps
int64_t count_mod3(const std::vector<Elem>& dirs3) {
    std::array<std::vector<std::array<uint8_t, DEG>>, DEG> buckets;
    for (const auto& d : dirs3) {
        std::array<uint8_t, DEG> v{};
        int max_idx = -1;
        for (int i = 0; i < DEG; ++i) {
            v[i] = static_cast<uint8_t>(mod_pos(d[i], 3));
            if (v[i] != 0) max_idx = i;
        }
        if (max_idx == -1) return 0; // zero direction
        buckets[max_idx].push_back(v);
    }
    int64_t cnt = 0;
    std::array<uint8_t, DEG> a{};
    auto dfs = [&](auto&& self, int idx) -> void {
        if (idx == DEG) {
            ++cnt;
            return;
        }
        for (uint8_t val = 0; val < 3; ++val) {
            a[idx] = val;
            bool ok = true;
            for (const auto& v : buckets[idx]) {
                int s = 0;
                for (int i = 0; i <= idx; ++i) s += v[i] * a[i];
                if (s % 3 == 0) { ok = false; break; }
            }
            if (ok) self(self, idx + 1);
        }
    };
    dfs(dfs, 0);
    return cnt;
}

// Exhaustive count of homomorphisms O -> (Z/2Z)^2 nonzero on dirs (requires dirs.size() <= 64)
int64_t count_Z2xZ2(const std::vector<uint16_t>& dirs) {
    if (dirs.size() > 64) return -1;
    std::array<uint64_t, 4096> zmask{};
    for (int b = 0; b < 4096; ++b) {
        uint64_t m = 0;
        for (size_t i = 0; i < dirs.size(); ++i) {
            if ((std::popcount(static_cast<unsigned>(b & dirs[i])) & 1) == 0) {
                m |= (1ULL << i);
            }
        }
        zmask[b] = m;
    }
    int64_t cnt = 0;
    for (int b1 = 0; b1 < 4096; ++b1) {
        uint64_t m1 = zmask[b1];
        for (int b2 = b1; b2 < 4096; ++b2) {
            if ((m1 & zmask[b2]) == 0ULL) {
                cnt += (b1 == b2) ? 1 : 2;
            }
        }
    }
    return cnt;
}

// Exhaustive count of homomorphisms O -> Z/4Z nonzero on dirs4
// Checks all 4^12 maps using bucketed DFS (unit basis vectors e_0..e_11 immediately prune 0)
int64_t count_Z4(const std::vector<Elem>& dirs4) {
    std::array<std::vector<std::array<uint8_t, DEG>>, DEG> buckets;
    for (const auto& d : dirs4) {
        std::array<uint8_t, DEG> v{};
        int max_idx = -1;
        for (int i = 0; i < DEG; ++i) {
            v[i] = static_cast<uint8_t>(mod_pos(d[i], 4));
            if (v[i] != 0) max_idx = i;
        }
        if (max_idx == -1) return 0;
        buckets[max_idx].push_back(v);
    }
    int64_t cnt = 0;
    std::array<uint8_t, DEG> a{};
    auto dfs = [&](auto&& self, int idx) -> void {
        if (idx == DEG) {
            ++cnt;
            return;
        }
        for (uint8_t val = 0; val < 4; ++val) {
            a[idx] = val;
            bool ok = true;
            for (const auto& v : buckets[idx]) {
                int s = 0;
                for (int i = 0; i <= idx; ++i) s += v[i] * a[i];
                if ((s & 3) == 0) { ok = false; break; }
            }
            if (ok) self(self, idx + 1);
        }
    };
    dfs(dfs, 0);
    return cnt;
}

// Exhaustive count of homomorphisms O -> Z/5Z nonzero on dirs5
// Normalizes a[0] = 1 (valid because e_0 is verified to be in dirs5) and multiplies by 4
int64_t count_Z5(const std::vector<Elem>& dirs5) {
    bool has_e0 = false;
    std::array<std::vector<std::array<uint8_t, DEG>>, DEG> buckets;
    for (const auto& d : dirs5) {
        std::array<uint8_t, DEG> v{};
        int max_idx = -1;
        int nnz = 0;
        for (int i = 0; i < DEG; ++i) {
            v[i] = static_cast<uint8_t>(mod_pos(d[i], 5));
            if (v[i] != 0) { max_idx = i; ++nnz; }
        }
        if (max_idx == -1) return 0;
        if (nnz == 1 && max_idx == 0) has_e0 = true;
        buckets[max_idx].push_back(v);
    }
    if (!has_e0) return -1;

    int64_t cnt_norm = 0;
    std::array<uint8_t, DEG> a{};
    a[0] = 1;
    // Check bucket 0
    for (const auto& v : buckets[0]) {
        if ((v[0] * a[0]) % 5 == 0) return 0;
    }
    auto dfs = [&](auto&& self, int idx) -> void {
        if (idx == DEG) {
            ++cnt_norm;
            return;
        }
        for (uint8_t val = 0; val < 5; ++val) {
            a[idx] = val;
            bool ok = true;
            for (const auto& v : buckets[idx]) {
                int s = 0;
                for (int i = 0; i <= idx; ++i) s += v[i] * a[i];
                if (s % 5 == 0) { ok = false; break; }
            }
            if (ok) self(self, idx + 1);
        }
    };
    dfs(dfs, 1);
    return cnt_norm * 4;
}

// Exhaustive count of homomorphisms O -> Z/6Z = Z/2Z x Z/3Z across ALL 4096 binary chars
int64_t count_Z6(const std::vector<Elem>& dirs6, bool& la_self_check_ok) {
    la_self_check_ok = true;
    struct Dir23 {
        uint16_t m2;
        std::array<uint8_t, DEG> v3;
    };
    std::vector<Dir23> dirs;
    dirs.reserve(dirs6.size());
    for (const auto& d : dirs6) {
        Dir23 x{};
        x.m2 = elem_to_bits2(d);
        for (int i = 0; i < DEG; ++i) x.v3[i] = static_cast<uint8_t>(mod_pos(d[i], 3));
        dirs.push_back(x);
    }

    std::array<int64_t, DEG + 1> pow3{};
    pow3[0] = 1;
    for (int i = 1; i <= DEG; ++i) pow3[i] = pow3[i - 1] * 3;

    int64_t total = 0;
    for (uint16_t b = 0; b < 4096; ++b) {
        bool zero_vec = false;
        std::vector<std::array<uint8_t, DEG>> Z;
        for (const auto& d : dirs) {
            if ((std::popcount(static_cast<unsigned>(b & d.m2)) & 1) == 0) {
                // Normalize first nonzero mod 3 to 1
                int first = -1;
                for (int i = 0; i < DEG; ++i) {
                    if (d.v3[i] != 0) { first = i; break; }
                }
                if (first == -1) { zero_vec = true; break; }
                auto norm = d.v3;
                if (norm[first] == 2) {
                    for (int i = first; i < DEG; ++i) norm[i] = (norm[i] * 2) % 3;
                }
                Z.push_back(norm);
            }
        }
        if (zero_vec) continue;
        std::sort(Z.begin(), Z.end());
        Z.erase(std::unique(Z.begin(), Z.end()), Z.end());

        if (Z.empty()) {
            total += pow3[DEG];
            continue;
        }

        // Choose basis of actual directions in span(Z) over F_3
        int r = 0;
        std::array<std::array<uint8_t, DEG>, DEG> basis_orig{};
        std::array<std::array<uint8_t, DEG>, DEG> echelon{};
        std::array<std::array<uint8_t, DEG>, DEG> comb{};
        std::array<int, DEG> pivot_col{};
        std::vector<std::array<uint8_t, DEG>> extras;

        for (const auto& z : Z) {
            auto cur = z;
            std::array<uint8_t, DEG> coeff{};
            coeff.fill(0);
            for (int i = 0; i < r; ++i) {
                int p = pivot_col[i];
                if (cur[p] != 0) {
                    int f = cur[p]; // echelon[i][p] == 1
                    for (int j = 0; j < DEG; ++j) {
                        cur[j] = static_cast<uint8_t>((cur[j] + 3 - (f * echelon[i][j]) % 3) % 3);
                        coeff[j] = static_cast<uint8_t>((coeff[j] + f * comb[i][j]) % 3);
                    }
                }
            }
            int p = -1;
            for (int j = 0; j < DEG; ++j) {
                if (cur[j] != 0) { p = j; break; }
            }
            if (p == -1) {
                // Verify z == sum_{t<r} coeff[t] * basis_orig[t] (mod 3)
                for (int j = 0; j < DEG; ++j) {
                    int s = 0;
                    for (int t = 0; t < r; ++t) s += coeff[t] * basis_orig[t][j];
                    if (s % 3 != z[j]) la_self_check_ok = false;
                }
                extras.push_back(coeff);
            } else {
                int inv = cur[p]; // in F_3, inv(1)=1, inv(2)=2
                basis_orig[r] = z;
                pivot_col[r] = p;
                for (int j = 0; j < DEG; ++j) {
                    echelon[r][j] = static_cast<uint8_t>((cur[j] * inv) % 3);
                    comb[r][j] = static_cast<uint8_t>((3 - (coeff[j] * inv) % 3) % 3);
                }
                comb[r][r] = static_cast<uint8_t>(inv);
                // Verify echelon[r] == sum_{t<=r} comb[r][t] * basis_orig[t] (mod 3)
                for (int j = 0; j < DEG; ++j) {
                    int s = 0;
                    for (int t = 0; t <= r; ++t) s += comb[r][t] * basis_orig[t][j];
                    if (s % 3 != echelon[r][j]) la_self_check_ok = false;
                }
                ++r;
            }
        }

        // Enumerate assignments in {1, 2}^r with val[0] = 1 (negation symmetry -> x2)
        int64_t good = 0;
        int nmask = 1 << (r - 1);
        std::array<uint8_t, DEG> val{};
        val[0] = 1;
        for (int mask = 0; mask < nmask; ++mask) {
            for (int t = 1; t < r; ++t) {
                val[t] = ((mask >> (t - 1)) & 1) ? 2 : 1;
            }
            bool ok = true;
            for (const auto& c : extras) {
                int s = 0;
                for (int t = 0; t < r; ++t) s += c[t] * val[t];
                if (s % 3 == 0) { ok = false; break; }
            }
            if (ok) ++good;
        }
        total += 2 * good * pow3[DEG - r];
    }
    return total;
}

int state_mod7(int x) {
    x = mod_pos(x, 7);
    if (x == 0) return 0;
    if (x == 1 || x == 2 || x == 4) return 1; // quadratic residue
    return 2;                                  // quadratic non-residue
}

std::string json_escape(const std::string& s) {
    std::string out;
    out.reserve(s.size() + 8);
    for (char c : s) {
        if (c == '\\') out += "\\\\";
        else if (c == '"') out += "\\\"";
        else if (c == '\n') out += "\\n";
        else out += c;
    }
    return out;
}

} // namespace

int main() {
    // =========================================================================
    // 1. Algebraic foundations in O = Z[xi] / (Phi_42(xi))
    // =========================================================================
    bool phi42_ok = verify_phi42_identity();

    std::array<Elem, 42> pow_xi{};
    pow_xi[0] = one_elem();
    Elem xi = zero_elem();
    xi[1] = 1;
    for (int i = 1; i < 42; ++i) {
        pow_xi[i] = mul(pow_xi[i - 1], xi);
    }
    bool roots_ok = (mul(pow_xi[41], xi) == pow_xi[0]) && (pow_xi[21] == neg(pow_xi[0]));

    auto conj_elem = [&](const Elem& a) {
        Elem r = zero_elem();
        for (int k = 0; k < DEG; ++k) {
            if (a[k] != 0) r = add(r, scale(pow_xi[(42 - k) % 42], a[k]));
        }
        return r;
    };

    Elem zeta = pow_xi[6];
    Elem omega = pow_xi[14];
    Elem rho = pow_xi[7];
    Elem pi7 = sub(pow_xi[0], zeta);

    // Check 1 + zeta + ... + zeta^6 == 0 and 1 + omega + omega^2 == 0
    Elem sum_zeta = zero_elem();
    for (int k = 0; k < 7; ++k) sum_zeta = add(sum_zeta, pow_xi[(6 * k) % 42]);
    Elem sum_omega = add(add(pow_xi[0], omega), pow_xi[28]);
    roots_ok = roots_ok && (sum_zeta == zero_elem()) && (sum_omega == zero_elem());

    // Check 7 = pi_7^6 * unit in O (proves O[1/7] = union_h M_h)
    Elem pi7_pow6 = one_elem();
    for (int i = 0; i < 6; ++i) pi7_pow6 = mul(pi7_pow6, pi7);
    const std::array<int, 7> inv7 = {0, 1, 4, 5, 2, 3, 6};
    Elem unit_u = one_elem();
    Elem unit_u_inv = one_elem();
    for (int k = 1; k <= 6; ++k) {
        Elem fac = zero_elem();
        for (int t = 0; t < k; ++t) fac = add(fac, pow_xi[(6 * t) % 42]);
        unit_u = mul(unit_u, fac);

        Elem fac_inv = zero_elem();
        for (int t = 0; t < inv7[k]; ++t) fac_inv = add(fac_inv, pow_xi[(6 * ((t * k) % 7)) % 42]);
        unit_u_inv = mul(unit_u_inv, fac_inv);
    }
    bool seven_assoc_ok = (mul(pi7_pow6, unit_u) == scale(one_elem(), 7)) &&
                          (mul(unit_u, unit_u_inv) == one_elem());

    // Paper's 7*delta
    Elem seven_delta = {-1, 3, 2, 0, 1, -4, 1, 3, 3, -4, -5, -2};
    Elem seven_delta_bar = conj_elem(seven_delta);
    bool delta_unit_norm_ok = (mul(seven_delta, seven_delta_bar) == scale(one_elem(), 49));

    // Paper's identity: (1 - zeta)*delta = zeta^4 - omega*(1 + zeta + zeta^3 + zeta^5)
    Elem rhs_alpha = sub(
        pow_xi[24],
        mul(omega, add(add(pow_xi[0], pow_xi[6]), add(pow_xi[18], pow_xi[30])))
    );
    bool delta_identity_ok = (mul(pi7, seven_delta) == scale(rhs_alpha, 7));

    // Compute alpha = pi_7 * delta and beta = pi_7 * delta^{-1} in O
    Elem alpha{}, beta{};
    bool alpha_beta_ok = div_exact(mul(pi7, seven_delta), 7, alpha) &&
                         div_exact(mul(pi7, seven_delta_bar), 7, beta) &&
                         (alpha == rhs_alpha) &&
                         (beta == neg(mul(zeta, conj_elem(alpha))));

    // Characteristic-7 factorization and valuations at p_3 = (7, xi-3), p_5 = (7, xi-5)
    Jet6 phi_at3 = eval_poly_jet7(PHI42.data(), 13, 3);
    Jet6 phi_at5 = eval_poly_jet7(PHI42.data(), 13, 5);
    Jet6 zero_jet{}; zero_jet.fill(0);
    bool char7_fact_ok = (phi_at3 == zero_jet) && (phi_at5 == zero_jet);

    std::vector<std::vector<int>> crt_mat(DEG, std::vector<int>(DEG, 0));
    for (int i = 0; i < DEG; ++i) {
        Jet6 j3 = eval_elem_jet7(pow_xi[i], 3);
        Jet6 j5 = eval_elem_jet7(pow_xi[i], 5);
        for (int t = 0; t < 6; ++t) {
            crt_mat[i][t] = j3[t];
            crt_mat[i][6 + t] = j5[t];
        }
    }
    bool crt_iso_ok = (rank_mod_p(crt_mat, 7) == DEG);

    int vp3_pi7 = ord_y(eval_elem_jet7(pi7, 3));
    int vp5_pi7 = ord_y(eval_elem_jet7(pi7, 5));
    int vp3_alpha = ord_y(eval_elem_jet7(alpha, 3));
    int vp5_alpha = ord_y(eval_elem_jet7(alpha, 5));
    // v_p3(delta) = vp3_alpha - vp3_pi7 = +1; v_p5(delta) = vp5_alpha - vp5_pi7 = -1
    bool valuations_ok = (vp3_pi7 == 1) && (vp5_pi7 == 1) &&
                         (vp3_alpha == 2) && (vp5_alpha == 0);

    bool algebra_ok = phi42_ok && roots_ok && seven_assoc_ok && delta_unit_norm_ok &&
                      delta_identity_ok && alpha_beta_ok && char7_fact_ok &&
                      crt_iso_ok && valuations_ok;

    std::cout << "[1] Algebra & valuations: " << (algebra_ok ? "OK" : "FAIL")
              << " (v_p3(delta)=" << (vp3_alpha - vp3_pi7)
              << ", v_p5(delta)=" << (vp5_alpha - vp5_pi7) << ")\n";

    // Helper: directions of specified layers reduced mod m (coprime to 7)
    auto get_layer_dirs_mod = [&](const std::vector<int>& ks, int m, bool half) {
        int inv7_m = 0;
        for (int x = 1; x < m; ++x) if ((7 * x) % m == 1) inv7_m = x;
        Elem dpos = scale_mod(seven_delta, inv7_m, m);
        Elem dneg = scale_mod(seven_delta_bar, inv7_m, m);
        std::vector<Elem> out;
        int lim = half ? 21 : 42;
        for (int k : ks) {
            Elem dk = one_elem();
            if (k > 0) for (int t = 0; t < k; ++t) dk = mul_mod(dk, dpos, m);
            if (k < 0) for (int t = 0; t < -k; ++t) dk = mul_mod(dk, dneg, m);
            for (int j = 0; j < lim; ++j) {
                out.push_back(mul_mod(dk, pow_xi[j], m));
            }
        }
        return out;
    };

    auto dirs_to_bits2 = [](const std::vector<Elem>& v) {
        std::vector<uint16_t> out;
        out.reserve(v.size());
        for (const auto& e : v) out.push_back(elem_to_bits2(e));
        return out;
    };

    // =========================================================================
    // 2. Upper-bound colourings from the paper
    // =========================================================================
    // 2a. l=1 ternary character: (1,1,-1,-1,-1,-1,-1) on zeta^a and omega*zeta^a
    std::vector<std::vector<int>> A_l1(DEG, std::vector<int>(DEG, 0));
    std::vector<int> b_l1(DEG, 0);
    const std::array<int, 7> paper_l1_vals = {1, 1, 2, 2, 2, 2, 2};
    for (int a_idx = 0; a_idx < 6; ++a_idx) {
        for (int b_idx = 0; b_idx < 2; ++b_idx) {
            int row = a_idx * 2 + b_idx;
            Elem e = pow_xi[(6 * a_idx + 14 * b_idx) % 42];
            for (int c = 0; c < DEG; ++c) A_l1[row][c] = mod_pos(e[c], 3);
            b_l1[row] = paper_l1_vals[a_idx];
        }
    }
    std::vector<int> f_l1;
    bool l1_upper_ok = solve_linear_mod_p(A_l1, b_l1, 3, f_l1);
    if (l1_upper_ok) {
        // Check paper's values on all zeta^a * omega^b and nonvanishing on all 42 elements of U
        for (int a_idx = 0; a_idx < 7; ++a_idx) {
            for (int b_idx = 0; b_idx < 3; ++b_idx) {
                Elem e = pow_xi[(6 * a_idx + 14 * b_idx) % 42];
                int s = 0;
                for (int c = 0; c < DEG; ++c) s += mod_pos(e[c], 3) * f_l1[c];
                if (s % 3 != paper_l1_vals[a_idx]) l1_upper_ok = false;
            }
        }
        for (int j = 0; j < 42; ++j) {
            int s = 0;
            for (int c = 0; c < DEG; ++c) s += mod_pos(pow_xi[j][c], 3) * f_l1[c];
            if (s % 3 == 0) l1_upper_ok = false;
        }
    }

    // 2b. l=2 binary matrix C_4 on [0, 1]
    const std::vector<uint16_t> C4_rows = {
        row_to_mask({0,0,0,0,1,1,1,1,1,1,1,1}),
        row_to_mask({1,1,1,1,0,0,1,0,0,0,0,1})
    };
    auto dirs_L2_mod2_full = dirs_to_bits2(get_layer_dirs_mod({0, 1}, 2, false));
    bool l2_upper_ok = verify_binary_matrix(C4_rows, dirs_L2_mod2_full);

    // 2c. l=4 mod-6 vector on [-1, 2]
    const std::array<int, DEG> v6_paper = {1, 1, 1, 1, 5, 4, 5, 4, 5, 5, 2, 2};
    auto dirs_L4_mod6_full = get_layer_dirs_mod({-1, 0, 1, 2}, 6, false);
    bool l4_upper_ok = true;
    for (const auto& d : dirs_L4_mod6_full) {
        int s = 0;
        for (int c = 0; c < DEG; ++c) s += static_cast<int>(d[c]) * v6_paper[c];
        if (s % 6 == 0) { l4_upper_ok = false; break; }
    }

    // 2d. O[1/7] binary matrix C_8 via delta^3 == xi^7 in O/2O
    Elem delta_mod2 = mod_elem(seven_delta, 2);
    Elem delta3_mod2 = mul_mod(mul_mod(delta_mod2, delta_mod2, 2), delta_mod2, 2);
    bool delta3_eq_xi7_mod2 = (delta3_mod2 == mod_elem(pow_xi[7], 2));

    auto dirs_M1_mod2_full = dirs_to_bits2(get_layer_dirs_mod({-1, 0, 1}, 2, false));
    std::set<uint16_t> unique_M1_mod2(dirs_M1_mod2_full.begin(), dirs_M1_mod2_full.end());
    int n_unique_M1_mod2 = static_cast<int>(unique_M1_mod2.size());

    const std::vector<uint16_t> C8_rows = {
        row_to_mask({0,0,0,0,0,0,0,0,0,1,1,0}),
        row_to_mask({0,0,0,0,1,0,1,1,1,0,1,0}),
        row_to_mask({1,1,1,1,0,1,0,1,0,0,1,1})
    };
    bool c8_upper_ok = delta3_eq_xi7_mod2 && (n_unique_M1_mod2 == 63) &&
                       verify_binary_matrix(C8_rows, dirs_M1_mod2_full);

    std::cout << "[2] Upper colourings: l1(3)=" << l1_upper_ok
              << ", l2(C4)=" << l2_upper_ok
              << ", l4(v6)=" << l4_upper_ok
              << ", O[1/7](C8)=" << c8_upper_ok
              << " (delta^3=xi^7 mod 2: " << delta3_eq_xi7_mod2
              << ", residues=" << n_unique_M1_mod2 << ")\n";

    // =========================================================================
    // 3. Lower bounds for l=1, l=2, l=3 (orders 2, 3, 4 [Z2^2 & Z4], 5)
    // =========================================================================
    auto dirs_L1_mod2 = dirs_to_bits2(get_layer_dirs_mod({0}, 2, true));
    int64_t l1_ord2 = count_mod2(dirs_L1_mod2);

    auto dirs_L1_mod3 = get_layer_dirs_mod({0}, 3, true);
    int64_t l1_ord3 = count_mod3(dirs_L1_mod3);

    auto dirs_L2_mod3 = get_layer_dirs_mod({0, 1}, 3, true);
    int64_t l2_ord3 = count_mod3(dirs_L2_mod3);

    auto dirs_L2_mod2_half = dirs_to_bits2(get_layer_dirs_mod({0, 1}, 2, true));
    int64_t l2_Z2xZ2 = count_Z2xZ2(dirs_L2_mod2_half);

    auto dirs_M1_mod2_half = dirs_to_bits2(get_layer_dirs_mod({-1, 0, 1}, 2, true));
    int64_t m1_Z2xZ2 = count_Z2xZ2(dirs_M1_mod2_half);

    auto dirs_M1_mod4 = get_layer_dirs_mod({-1, 0, 1}, 4, true);
    int64_t m1_Z4 = count_Z4(dirs_M1_mod4);

    auto dirs_M1_mod5 = get_layer_dirs_mod({-1, 0, 1}, 5, true);
    int64_t m1_Z5 = count_Z5(dirs_M1_mod5);

    std::cout << "[3] Exhaustive small-order counts: "
              << "L1(Z2)=" << l1_ord2
              << ", L1(Z3)=" << l1_ord3
              << ", L2(Z3)=" << l2_ord3
              << ", L2(Z2^2)=" << l2_Z2xZ2
              << ", M1(Z2^2)=" << m1_Z2xZ2
              << ", M1(Z4)=" << m1_Z4
              << ", M1(Z5)=" << m1_Z5 << "\n";

    // =========================================================================
    // 4. Exhaustive order-6 checks on M_1 (l=3), L_4 (l=4), M_2 (l=5)
    //    + independent count of F_2^12 orbits under rotation & Galois group
    // =========================================================================
    // Count orbits on F_2^12 under <xi> and Gal(Q(xi)/Q)
    std::vector<std::array<uint16_t, DEG>> sym_mats;
    // Generator 1: multiplication by xi on O/2O -> pullback on dual F_2^12
    {
        std::array<uint16_t, DEG> mat{};
        for (int i = 0; i < DEG; ++i) mat[i] = elem_to_bits2(pow_xi[i + 1]);
        sym_mats.push_back(mat);
    }
    // Galois automorphisms xi -> xi^k for gcd(k, 42) = 1
    for (int k : {5, 11, 13, 17, 19, 23, 25, 29, 31, 37, 41}) {
        std::array<uint16_t, DEG> mat{};
        for (int i = 0; i < DEG; ++i) mat[i] = elem_to_bits2(pow_xi[(i * k) % 42]);
        sym_mats.push_back(mat);
    }
    auto apply_dual = [](uint16_t b, const std::array<uint16_t, DEG>& mat) {
        uint16_t out = 0;
        for (int i = 0; i < DEG; ++i) {
            if (std::popcount(static_cast<unsigned>(b & mat[i])) & 1) {
                out |= static_cast<uint16_t>(1u << i);
            }
        }
        return out;
    };
    std::vector<bool> vis(4096, false);
    int n_orbits_F2 = 0;
    for (int start = 0; start < 4096; ++start) {
        if (vis[start]) continue;
        ++n_orbits_F2;
        std::queue<uint16_t> q;
        vis[start] = true;
        q.push(static_cast<uint16_t>(start));
        while (!q.empty()) {
            uint16_t u = q.front();
            q.pop();
            for (const auto& m : sym_mats) {
                uint16_t v = apply_dual(u, m);
                if (!vis[v]) {
                    vis[v] = true;
                    q.push(v);
                }
            }
        }
    }

    bool la_m1_ok = true, la_l4_ok = true, la_m2_ok = true;
    int64_t m1_Z6 = count_Z6(get_layer_dirs_mod({-1, 0, 1}, 6, true), la_m1_ok);
    int64_t l4_Z6 = count_Z6(get_layer_dirs_mod({-1, 0, 1, 2}, 6, true), la_l4_ok);
    int64_t m2_Z6 = count_Z6(get_layer_dirs_mod({-2, -1, 0, 1, 2}, 6, true), la_m2_ok);

    std::cout << "[4] Exhaustive Z/6Z counts: "
              << "F2_orbits=" << n_orbits_F2 << " (paper: 29)"
              << ", M1(Z6)=" << m1_Z6 << " (paper: 8568)"
              << ", L4(Z6)=" << l4_Z6
              << ", M2(Z6)=" << m2_Z6 << " (paper: 0)\n";

    // =========================================================================
    // 5. Exhaustive order-7 check on M_2 (l=5) via CRT jet bitsets
    // =========================================================================
    std::array<Elem, 5> q_elem{};
    q_elem[0] = mul(beta, beta);   // k = -2: pi_7^2 * delta^{-2}
    q_elem[1] = mul(pi7, beta);    // k = -1: pi_7^2 * delta^{-1}
    q_elem[2] = mul(pi7, pi7);     // k =  0: pi_7^2
    q_elem[3] = mul(pi7, alpha);   // k = +1: pi_7^2 * delta
    q_elem[4] = mul(alpha, alpha); // k = +2: pi_7^2 * delta^2

    Elem pi7_4 = mul(q_elem[2], q_elem[2]);
    bool q_identities_ok =
        (mul(q_elem[0], q_elem[4]) == pi7_4) &&
        (mul(q_elem[1], q_elem[3]) == pi7_4) &&
        (scale(q_elem[3], 7) == mul(q_elem[2], seven_delta)) &&
        (scale(q_elem[4], 49) == mul(q_elem[2], mul(seven_delta, seven_delta))) &&
        (scale(q_elem[1], 7) == mul(q_elem[2], seven_delta_bar)) &&
        (scale(q_elem[0], 49) == mul(q_elem[2], mul(seven_delta_bar, seven_delta_bar)));

    // Precompute powers (1 + y/3)^b = (1 + 5y)^b and (1 + y/5)^b = (1 + 3y)^b in F_7[y]/(y^6)
    std::array<Jet6, 7> pow_1p5y{}, pow_1p3y{};
    pow_1p5y[0] = {1, 0, 0, 0, 0, 0};
    pow_1p3y[0] = {1, 0, 0, 0, 0, 0};
    Jet6 g3 = {1, 5, 0, 0, 0, 0};
    Jet6 g5 = {1, 3, 0, 0, 0, 0};
    for (int b = 1; b < 7; ++b) {
        pow_1p5y[b] = jet_mul(pow_1p5y[b - 1], g3);
        pow_1p3y[b] = jet_mul(pow_1p3y[b - 1], g5);
    }

    // Flat index p = b * 5 + ki (0 <= p < 35)
    std::array<Jet6, 35> u3{}, u5{};
    for (int ki = 0; ki < 5; ++ki) {
        Jet6 q3 = eval_elem_jet7(q_elem[ki], 3);
        Jet6 q5 = eval_elem_jet7(q_elem[ki], 5);
        for (int b = 0; b < 7; ++b) {
            int p = b * 5 + ki;
            u3[p] = jet_mul(q3, pow_1p5y[b]);
            u5[p] = jet_mul(q5, pow_1p3y[b]);
        }
    }

    // Self-check jet reduction on all 5 * 42 = 210 directions of M_2
    const std::array<int, 6> pow3_7 = {1, 3, 2, 6, 4, 5};
    const std::array<int, 6> pow5_7 = {1, 5, 4, 6, 2, 3};
    bool jet_formula_ok = true;
    for (int ki = 0; ki < 5; ++ki) {
        for (int j = 0; j < 42; ++j) {
            Elem w = mul(q_elem[ki], pow_xi[j]);
            Jet6 j3 = eval_elem_jet7(w, 3);
            Jet6 j5 = eval_elem_jet7(w, 5);
            int p = (j % 7) * 5 + ki;
            for (int t = 0; t < 6; ++t) {
                if (j3[t] != (u3[p][t] * pow3_7[j % 6]) % 7) jet_formula_ok = false;
                if (j5[t] != (u5[p][t] * pow5_7[j % 6]) % 7) jet_formula_ok = false;
            }
        }
    }

    // Self-check 3-state quadratic-sign rule on all 49 pairs (F, G) in F_7 x F_7
    bool qr_rule_ok = true;
    for (int F = 0; F < 7; ++F) {
        for (int G = 0; G < 7; ++G) {
            bool ok_dir = true;
            for (int j = 0; j < 6; ++j) {
                if ((pow3_7[j] * F + pow5_7[j] * G) % 7 == 0) { ok_dir = false; break; }
            }
            int sf = state_mod7(F);
            int sg = state_mod7(G);
            bool ok_tbl = (sf == 0) ? (sg != 0) : ((sf == 1) ? (sg != 2) : (sg != 1));
            if (ok_dir != ok_tbl) qr_rule_ok = false;
        }
    }

    // Build bitsets of allowed L_5 in F_7^6 (7^6 = 117649 bits = 1839 uint64_t words)
    constexpr int N_L5 = 117649;
    constexpr int NWORDS = (N_L5 + 63) / 64;
    std::vector<uint64_t> allowed(35 * 3 * NWORDS, 0ULL);
    auto bitset_ptr = [&](int p, int st) -> uint64_t* {
        return &allowed[(p * 3 + st) * NWORDS];
    };

    for (int p = 0; p < 35; ++p) {
        const Jet6& u = u5[p];
        uint64_t* b0 = bitset_ptr(p, 0);
        uint64_t* b1 = bitset_ptr(p, 1);
        uint64_t* b2 = bitset_ptr(p, 2);
        int idx = 0;
        for (int c5 = 0; c5 < 7; ++c5) {
            int s5 = (c5 * u[5]) % 7;
            for (int c4 = 0; c4 < 7; ++c4) {
                int s4 = (s5 + c4 * u[4]) % 7;
                for (int c3 = 0; c3 < 7; ++c3) {
                    int s3 = (s4 + c3 * u[3]) % 7;
                    for (int c2 = 0; c2 < 7; ++c2) {
                        int s2 = (s3 + c2 * u[2]) % 7;
                        for (int c1 = 0; c1 < 7; ++c1) {
                            int s1 = (s2 + c1 * u[1]) % 7;
                            for (int c0 = 0; c0 < 7; ++c0) {
                                int val = (s1 + c0 * u[0]) % 7;
                                int w = idx >> 6;
                                uint64_t bit = 1ULL << (idx & 63);
                                if (val != 0) b0[w] |= bit;
                                if (val == 0 || val == 1 || val == 2 || val == 4) b1[w] |= bit;
                                if (val == 0 || val == 3 || val == 5 || val == 6) b2[w] |= bit;
                                ++idx;
                            }
                        }
                    }
                }
            }
        }
    }

    struct Order7Result {
        int64_t total_solutions = 0;
        int l3_cases = 0;
        bool has_witness = false;
        Jet6 w_L3{};
        Jet6 w_L5{};
    };

    auto count_order7_layers = [&](const std::vector<int>& layer_indices) -> Order7Result {
        std::vector<int> active_p;
        for (int b = 0; b < 7; ++b) {
            for (int ki : layer_indices) active_p.push_back(b * 5 + ki);
        }
        int M = static_cast<int>(active_p.size());

        Order7Result res{};
        std::array<const uint64_t*, 35> ptrs{};

        auto process_L3 = [&](const Jet6& L3, int64_t weight) {
            ++res.l3_cases;
            for (int m = 0; m < M; ++m) {
                int p = active_p[m];
                int dot = 0;
                for (int t = 0; t < 6; ++t) dot += L3[t] * u3[p][t];
                ptrs[m] = bitset_ptr(p, state_mod7(dot));
            }
            for (int w = 0; w < NWORDS; ++w) {
                uint64_t mask = ptrs[0][w];
                for (int m = 1; m < M && mask; ++m) {
                    mask &= ptrs[m][w];
                }
                if (mask) {
                    res.total_solutions += weight * static_cast<int64_t>(std::popcount(mask));
                    if (!res.has_witness) {
                        int bit_pos = std::countr_zero(mask);
                        int idx = (w << 6) + bit_pos;
                        res.w_L3 = L3;
                        for (int t = 0; t < 6; ++t) {
                            res.w_L5[t] = idx % 7;
                            idx /= 7;
                        }
                        res.has_witness = true;
                    }
                }
            }
        };

        // Case L3 = 0 (weight 1)
        Jet6 zero_L3{}; zero_L3.fill(0);
        process_L3(zero_L3, 1);

        // Normalized L3: first nonzero entry equals 1 (weight 6)
        for (int first = 0; first < 6; ++first) {
            Jet6 L3{}; L3.fill(0);
            L3[first] = 1;
            int tail = 5 - first;
            int n_tail = 1;
            for (int t = 0; t < tail; ++t) n_tail *= 7;
            for (int code = 0; code < n_tail; ++code) {
                int tmp = code;
                for (int t = first + 1; t < 6; ++t) {
                    L3[t] = tmp % 7;
                    tmp /= 7;
                }
                process_L3(L3, 6);
            }
        }
        return res;
    };

    Order7Result m2_Z7_res = count_order7_layers({0, 1, 2, 3, 4});
    std::cout << "[5] Exhaustive Z/7Z on M_2: solutions=" << m2_Z7_res.total_solutions
              << " (L3 cases=" << m2_Z7_res.l3_cases
              << ", jet_ok=" << jet_formula_ok
              << ", qr_ok=" << qr_rule_ok << ")\n";

    // =========================================================================
    // 6. Ordinary chromatic number of two layers L_2 = [0, 1] is 4
    //    Build the exact finite unit-distance subgraph from Section 3
    // =========================================================================
    std::vector<Elem> unit7;
    unit7.reserve(84);
    for (int j = 0; j < 42; ++j) unit7.push_back(scale(pow_xi[j], 7));
    for (int j = 0; j < 42; ++j) unit7.push_back(mul(seven_delta, pow_xi[j]));
    bool unit7_ok = true;
    {
        std::set<Elem> u_set(unit7.begin(), unit7.end());
        if (u_set.size() != 84) unit7_ok = false;
        for (const auto& u : unit7) {
            if (mul(u, conj_elem(u)) != scale(one_elem(), 49)) unit7_ok = false;
        }
    }

    std::array<Elem, 7> s_zeta{}, s_ozeta{}, s_o2zeta{}, s_dzeta{};
    for (int j = 0; j < 7; ++j) {
        s_zeta[j] = scale(pow_xi[(6 * j) % 42], 7);
        s_ozeta[j] = scale(pow_xi[(14 + 6 * j) % 42], 7);
        s_o2zeta[j] = scale(pow_xi[(28 + 6 * j) % 42], 7);
        s_dzeta[j] = mul(seven_delta, pow_xi[(6 * j) % 42]);
    }

    std::map<Elem, int> pt_id;
    std::vector<Elem> verts;
    auto add_pt = [&](const Elem& p) {
        auto it = pt_id.find(p);
        if (it == pt_id.end()) {
            int id = static_cast<int>(verts.size());
            pt_id[p] = id;
            verts.push_back(p);
        }
    };
    auto add_tri = [&](const Elem& base, const Elem& step) {
        add_pt(base);
        add_pt(add(base, step));
        add_pt(add(base, mul(rho, step)));
    };

    bool words_closed_ok = true;
    auto add_closed_word = [&](const std::vector<Elem>& steps) {
        Elem p = zero_elem();
        std::vector<Elem> prefixes;
        prefixes.push_back(p);
        for (const auto& s : steps) {
            for (const auto& pref : prefixes) {
                add_tri(pref, s);
            }
            p = add(p, s);
            prefixes.push_back(p);
        }
        if (p != zero_elem()) words_closed_ok = false;
    };

    // Seed origin and star directions first for clean ordering
    add_pt(zero_elem());
    for (int j = 0; j < 7; ++j) add_pt(s_zeta[j]);
    for (int j = 0; j < 7; ++j) add_pt(s_dzeta[j]);

    // Word 1: seven zeta directions
    add_closed_word({s_zeta[0], s_zeta[1], s_zeta[2], s_zeta[3], s_zeta[4], s_zeta[5], s_zeta[6]});
    // Word 2: seven delta*zeta directions
    add_closed_word({s_dzeta[0], s_dzeta[1], s_dzeta[2], s_dzeta[3], s_dzeta[4], s_dzeta[5], s_dzeta[6]});
    // Word 3: seven 3-step triangular words
    for (int j = 0; j < 7; ++j) {
        add_closed_word({s_zeta[j], s_ozeta[j], s_o2zeta[j]});
    }
    // Word 4: seven 7-step mixed words
    for (int j = 0; j < 7; ++j) {
        add_closed_word({
            s_dzeta[j],
            neg(s_dzeta[(j + 1) % 7]),
            neg(s_zeta[(j + 4) % 7]),
            s_ozeta[(j + 1) % 7],
            s_ozeta[(j + 3) % 7],
            s_ozeta[(j + 5) % 7],
            s_ozeta[j]
        });
    }
    // Negation triangles at -s and 0
    for (int j = 0; j < 7; ++j) {
        add_tri(neg(s_zeta[j]), s_zeta[j]);
        add_tri(zero_elem(), s_zeta[j]);
        add_tri(neg(s_dzeta[j]), s_dzeta[j]);
        add_tri(zero_elem(), s_dzeta[j]);
    }

    int V_L2 = static_cast<int>(verts.size());
    std::vector<std::vector<int>> adj_L2(V_L2);
    int E_L2 = 0;
    for (int i = 0; i < V_L2; ++i) {
        for (const auto& d : unit7) {
            auto it = pt_id.find(add(verts[i], d));
            if (it != pt_id.end() && it->second > i) {
                adj_L2[i].push_back(it->second);
                adj_L2[it->second].push_back(i);
                ++E_L2;
            }
        }
    }

    // Verify C_4 properly 4-colours this induced subgraph
    bool g_L2_4col_ok = true;
    std::vector<int> c4_vert(V_L2, 0);
    for (int i = 0; i < V_L2; ++i) {
        uint16_t m = elem_to_bits2(verts[i]); // 7 == 1 (mod 2)
        int b0 = std::popcount(static_cast<unsigned>(C4_rows[0] & m)) & 1;
        int b1 = std::popcount(static_cast<unsigned>(C4_rows[1] & m)) & 1;
        c4_vert[i] = (b0 << 1) | b1;
    }
    for (int u = 0; u < V_L2; ++u) {
        for (int w : adj_L2[u]) {
            if (c4_vert[u] == c4_vert[w]) g_L2_4col_ok = false;
        }
    }

    ThreeColSolver solver_L2;
    bool g_L2_is_3col = solver_L2.solve(V_L2, adj_L2);
    bool l2_ordinary_chi4_ok = unit7_ok && words_closed_ok && g_L2_4col_ok && (!g_L2_is_3col);

    std::cout << "[6] L_2 finite ordinary 4-chromatic subgraph: V=" << V_L2
              << ", E=" << E_L2
              << ", C4_valid=" << g_L2_4col_ok
              << ", 3-colourable=" << g_L2_is_3col
              << " (search nodes=" << solver_L2.nodes << ")\n";

    // =========================================================================
    // 7. NEGATIVE CONTROLS (all must be REJECTED by the same checking functions)
    // =========================================================================
    // Control 1: Corrupted C_8 (flip entry (2, 0) from 1 to 0 -> vanishes on xi^0)
    auto C8_corrupted = C8_rows;
    C8_corrupted[2] ^= static_cast<uint16_t>(1u << 0);
    bool ctrl1_rejected = !verify_binary_matrix(C8_corrupted, dirs_M1_mod2_full);

    // Control 2: Shifted lower bound — falsely assert "no Z/6Z colouring on M_1 (l=3)"
    bool ctrl2_rejected = (m1_Z6 != 0);

    // Control 3: Shifted lower bound — falsely assert "no Z/7Z colouring on layers {-2, +2} of M_2"
    Order7Result ctrl3_res = count_order7_layers({0, 4});
    bool ctrl3_witness_valid = false;
    if (ctrl3_res.has_witness) {
        ctrl3_witness_valid = true;
        for (int ki : {0, 4}) {
            for (int j = 0; j < 42; ++j) {
                Elem w = mul(q_elem[ki], pow_xi[j]);
                Jet6 j3 = eval_elem_jet7(w, 3);
                Jet6 j5 = eval_elem_jet7(w, 5);
                int val = 0;
                for (int t = 0; t < 6; ++t) {
                    val += ctrl3_res.w_L3[t] * j3[t] + ctrl3_res.w_L5[t] * j5[t];
                }
                if (val % 7 == 0) { ctrl3_witness_valid = false; break; }
            }
        }
    }
    bool ctrl3_rejected = (ctrl3_res.total_solutions > 0) && ctrl3_witness_valid;

    // Control 4: Shifted lower bound on l=1 ("no Z/3Z colouring") and 3-colourability solver
    //            on a 3-colourable triangular prism K_3 x K_2
    bool ctrl4a_rejected = (l1_ord3 > 0);
    std::vector<std::vector<int>> prism = {
        {1, 2, 3}, {0, 2, 4}, {0, 1, 5},
        {0, 4, 5}, {1, 3, 5}, {2, 3, 4}
    };
    ThreeColSolver solver_prism;
    bool prism_3col = solver_prism.solve(6, prism);
    bool prism_valid = prism_3col;
    if (prism_3col) {
        for (int u = 0; u < 6; ++u) {
            if (solver_prism.solution[u] < 0 || solver_prism.solution[u] > 2) prism_valid = false;
            for (int w : prism[u]) {
                if (solver_prism.solution[u] == solver_prism.solution[w]) prism_valid = false;
            }
        }
    }
    bool ctrl4b_rejected = prism_valid;

    bool all_controls_rejected = ctrl1_rejected && ctrl2_rejected && ctrl3_rejected &&
                                 ctrl4a_rejected && ctrl4b_rejected;

    std::cout << "[7] Negative controls rejected: "
              << "corrupt_C8=" << ctrl1_rejected
              << ", M1_no_Z6=" << ctrl2_rejected
              << ", M2_subset_no_Z7=" << ctrl3_rejected
              << " (sols=" << ctrl3_res.total_solutions << ", witness_ok=" << ctrl3_witness_valid << ")"
              << ", L1_no_Z3=" << ctrl4a_rejected
              << ", prism_no_3col=" << ctrl4b_rejected << "\n";

    // =========================================================================
    // 8. Final verdict
    // =========================================================================
    bool l1_holds = (l1_ord2 == 0) && l1_upper_ok && (l1_ord3 > 0);
    bool l2_holds = (l2_ord3 == 0) && l2_upper_ok && (l2_Z2xZ2 > 0) && l2_ordinary_chi4_ok;
    bool l3_holds = (m1_Z2xZ2 == 0) && (m1_Z4 == 0) && (m1_Z5 == 0) && (m1_Z6 > 0) && la_m1_ok;
    bool l4_holds = l4_upper_ok && (l4_Z6 > 0) && la_l4_ok;
    bool l5_and_loc_holds = (m2_Z6 == 0) && la_m2_ok &&
                            q_identities_ok && jet_formula_ok && qr_rule_ok &&
                            (m2_Z7_res.l3_cases == 19609) && (m2_Z7_res.total_solutions == 0) &&
                            c8_upper_ok;
    bool aux_counts_match = (n_orbits_F2 == 29) && (m1_Z6 == 8568);

    bool holds = algebra_ok && l1_holds && l2_holds && l3_holds && l4_holds &&
                 l5_and_loc_holds && aux_counts_match;

    std::ostringstream nums;
    nums << "L1(Z2)=" << l1_ord2 << ", L1(Z3)=" << l1_ord3
         << "; L2(Z3)=" << l2_ord3 << ", L2(Z2^2)=" << l2_Z2xZ2
         << ", L2_subgraph(V=" << V_L2 << ",E=" << E_L2 << ",3col=" << (g_L2_is_3col ? "yes" : "no") << ")"
         << "; M1(Z2^2)=" << m1_Z2xZ2 << ", M1(Z4)=" << m1_Z4 << ", M1(Z5)=" << m1_Z5
         << ", M1(Z6)=" << m1_Z6 << " (paper 8568), F2_orbits=" << n_orbits_F2 << " (paper 29)"
         << "; L4(Z6)=" << l4_Z6
         << "; M2(Z6)=" << m2_Z6 << ", M2(Z7)=" << m2_Z7_res.total_solutions
         << " (L3_cases=" << m2_Z7_res.l3_cases << ")"
         << "; C8_residues_mod2=" << n_unique_M1_mod2
         << "; ctrl_M2_subset_Z7=" << ctrl3_res.total_solutions;

    std::string result_str = holds ? "HOLDS" : "FAILS";
    std::string ctrl_str = all_controls_rejected ? "REJECTED" : "ACCEPTED";

    std::string checked_str =
        "Cyclotomic ring Phi_42 and delta unit-norm/valuation identities; "
        "upper-bound colourings for l=1 (Z/3Z), l=2 (C_4), l=4 (mod-6 vector), and O[1/7] (C_8 via delta^3=xi^7 mod 2); "
        "exhaustive lower bounds for l=1 (Z/2Z), l=2 (Z/3Z and ordinary 3-colourability on explicit finite subgraph), "
        "l=3/M_1 (Z_2^2, Z/4Z, Z/5Z, plus exact Z/6Z count and F_2^12 orbits), and l=5/M_2 (Z/6Z and Z/7Z via CRT jet bitsets)";
    std::string not_checked_str =
        "Theorem 2 (643-vertex 5-chromatic graph combining deNeve's G_440, whose coordinates are not attached) "
        "and Section 4 (strict vector 19/5-colouring on M_1)";

    std::cout << "{\"result\": \"" << result_str
              << "\", \"checked\": \"" << json_escape(checked_str)
              << "\", \"not_checked\": \"" << json_escape(not_checked_str)
              << "\", \"control\": \"" << ctrl_str
              << "\", \"numbers\": \"" << json_escape(nums.str()) << "\"}\n";
    return 0;
}
