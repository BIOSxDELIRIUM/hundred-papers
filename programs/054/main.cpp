// Independent C++20 verification of the finite computational claims in:
// "Maximum likelihood degrees of discrete graphical models: slicing at vertices of higher degree"
//
// Verifies from definitions:
//   0) Engine self-test against brute-force inclusion-exclusion on small toric & affine arrangements.
//   1) Section 5 (Table 1): K_{2,N}(2, d; X_1, ..., X_N) for (2,2), (2,3), (2,2,2), (2,2,3), (2,2,2,2).
//   2) Section 8 (Table 2 & Theorem 8.1): K_{2,3}(3, d; 2, 2, 2), all 9 orbit rows & total.
//   3) Section 9 (Theorems 9.3 & 9.4, Lemmas 9.5 & 9.6): K_4(X; 2,2,2) and K_4(X; 3,2,2), via:
//      - exact Z[u] Sylvester-resultant singular-fiber elimination in all 4 affine charts of P^1 x P^1,
//      - exact algebraic checks of clearing denominators, all 12 removed points, u=2 and u=1/2
//        factorizations, and involution kappa,
//      - direct brute-force F_p enumeration of all 12 conic-translate strata for p in {7,11,13,17,19,23}
//        with exact rational Lagrange interpolation at p=1 recovering every polynomial stratum's chi,
//      - F_p check of the CM curve y^2 = x^3 + 1 formula for TTT_0 across 17 <= p <= 73.
//   4) Negative controls across all three parts.

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;

// ============================================================================
// 1. Exact modular arithmetic over F_MOD (MOD = 65521, prime >> Hadamard bound 625)
// ============================================================================

static constexpr int32_t MOD = 65521;
static array<uint16_t, MOD> INV{};

void init_mod_inv() {
    INV[0] = 0;
    INV[1] = 1;
    for (int32_t i = 2; i < MOD; ++i) {
        INV[i] = static_cast<uint16_t>(MOD - (static_cast<int64_t>(MOD / i) * INV[MOD % i]) % MOD);
    }
    for (int32_t i = 1; i < MOD; ++i) {
        assert((static_cast<int64_t>(i) * INV[i]) % MOD == 1);
    }
}

inline int32_t norm_mod(int64_t x) {
    x %= MOD;
    return static_cast<int32_t>(x < 0 ? x + MOD : x);
}
inline int32_t add_mod(int32_t a, int32_t b) {
    a += b;
    return a >= MOD ? a - MOD : a;
}
inline int32_t sub_mod(int32_t a, int32_t b) {
    a -= b;
    return a < 0 ? a + MOD : a;
}
inline int32_t mul_mod(int32_t a, int32_t b) {
    return static_cast<int32_t>((static_cast<int64_t>(a) * b) % MOD);
}
inline int32_t inv_mod(int32_t a) {
    return static_cast<int32_t>(INV[a]);
}

using Law = map<int, int64_t>;

void clean_law(Law& L) {
    for (auto it = L.begin(); it != L.end(); ) {
        if (it->second == 0) it = L.erase(it);
        else ++it;
    }
}

void add_law(Law& dst, const Law& src, int64_t mult = 1) {
    for (auto [k, v] : src) dst[k] += v * mult;
    clean_law(dst);
}

int64_t eval_exp_poly(const Law& L, int d) {
    int64_t ans = 0;
    for (auto [s, c] : L) {
        if (s == 0 && d > 0) continue;
        int64_t p = 1;
        for (int i = 0; i < d; ++i) p *= s;
        ans += c * p;
    }
    return ans;
}

string law_to_string(const Law& L) {
    ostringstream oss;
    oss << "{";
    bool first = true;
    for (auto [k, v] : L) {
        if (v == 0) continue;
        if (!first) oss << ", ";
        first = false;
        oss << k << ":" << v;
    }
    oss << "}";
    return oss.str();
}

// ============================================================================
// 2. Exact integer diagonalization for torus torsion points (zero-alloc core)
// ============================================================================

struct Frac {
    int32_t num = 0;
    int32_t den = 1;
    bool operator==(const Frac& o) const { return num == o.num && den == o.den; }
    bool operator<(const Frac& o) const {
        return num != o.num ? num < o.num : den < o.den;
    }
};

struct TorusPoint {
    uint8_t n = 0;
    array<Frac, 8> a{};
    bool operator==(const TorusPoint& o) const {
        if (n != o.n) return false;
        for (int i = 0; i < n; ++i) if (!(a[i] == o.a[i])) return false;
        return true;
    }
    bool operator<(const TorusPoint& o) const {
        if (n != o.n) return n < o.n;
        for (int i = 0; i < n; ++i) {
            if (!(a[i] == o.a[i])) return a[i] < o.a[i];
        }
        return false;
    }
};

inline __int128 i128_abs(__int128 x) { return x < 0 ? -x : x; }

// Solve M * theta == 0 (mod Z^k) for k x k integer matrix M (k <= 5).
// Emits all |det(M)| solutions in [0,1)^k via emit(const array<Frac, 5>&).
template <typename EmitFn>
void solve_torus_system_cb(int k, const int M_in[5][5], EmitFn&& emit) {
    if (k == 0) {
        array<Frac, 5> z{};
        emit(z);
        return;
    }
    __int128 M[5][5];
    __int128 V[5][5];
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < k; ++j) {
            M[i][j] = M_in[i][j];
            V[i][j] = (i == j ? 1 : 0);
        }
    }

    for (int p = 0; p < k; ++p) {
        while (true) {
            int br = -1, bc = -1;
            __int128 best = 0;
            for (int r = p; r < k; ++r) {
                for (int c = p; c < k; ++c) {
                    __int128 av = i128_abs(M[r][c]);
                    if (av > 0 && (br == -1 || av < best)) {
                        best = av;
                        br = r;
                        bc = c;
                    }
                }
            }
            if (br == -1) return;
            if (br != p) {
                for (int j = 0; j < k; ++j) swap(M[p][j], M[br][j]);
            }
            if (bc != p) {
                for (int i = 0; i < k; ++i) {
                    swap(M[i][p], M[i][bc]);
                    swap(V[i][p], V[i][bc]);
                }
            }
            if (M[p][p] < 0) {
                for (int j = p; j < k; ++j) M[p][j] = -M[p][j];
            }
            bool changed = false;
            for (int i = p + 1; i < k; ++i) {
                if (M[i][p] != 0) {
                    __int128 q = M[i][p] / M[p][p];
                    for (int j = p; j < k; ++j) M[i][j] -= q * M[p][j];
                    if (M[i][p] != 0) changed = true;
                }
            }
            if (changed) continue;
            for (int j = p + 1; j < k; ++j) {
                if (M[p][j] != 0) {
                    __int128 q = M[p][j] / M[p][p];
                    for (int i = p; i < k; ++i) M[i][j] -= q * M[i][p];
                    for (int i = 0; i < k; ++i) V[i][j] -= q * V[i][p];
                    if (M[p][j] != 0) changed = true;
                }
            }
            if (!changed) break;
        }
    }

    int64_t d[5] = {1, 1, 1, 1, 1};
    int64_t L = 1;
    for (int i = 0; i < k; ++i) {
        d[i] = static_cast<int64_t>(M[i][i]);
        L = std::lcm(L, d[i]);
    }

    int64_t c[5] = {0, 0, 0, 0, 0};
    auto rec = [&](auto&& self, int idx) -> void {
        if (idx == k) {
            array<Frac, 5> theta{};
            for (int i = 0; i < k; ++i) {
                __int128 s = 0;
                for (int j = 0; j < k; ++j) {
                    s += V[i][j] * (static_cast<__int128>(c[j]) * (L / d[j]));
                }
                int64_t rem = static_cast<int64_t>(s % L);
                if (rem < 0) rem += L;
                int64_t g = std::gcd(rem, L);
                theta[i] = Frac{static_cast<int32_t>(rem / g), static_cast<int32_t>(L / g)};
            }
            emit(theta);
            return;
        }
        for (int64_t v = 0; v < d[idx]; ++v) {
            c[idx] = v;
            self(self, idx + 1);
        }
    };
    rec(rec, 0);
}

bool char_vanishes_at(const vector<int>& a, const TorusPoint& p, int64_t L_p) {
    int64_t s = 0;
    for (int i = 0; i < static_cast<int>(p.n); ++i) {
        if (a[i] != 0) {
            s += static_cast<int64_t>(a[i]) * p.a[i].num * (L_p / p.a[i].den);
        }
    }
    return (s % L_p) == 0;
}

int64_t point_lcm(const TorusPoint& p) {
    int64_t L = 1;
    for (int i = 0; i < static_cast<int>(p.n); ++i) {
        L = std::lcm(L, static_cast<int64_t>(p.a[i].den));
    }
    return L;
}

// ============================================================================
// 3. Linear algebra over F_MOD, graphic fast-paths, & Matroid Mobius function
// ============================================================================

using Vec8 = array<int32_t, 8>;

struct RREF {
    int n = 0;
    int rank = 0;
    array<Vec8, 8> rows{};
    array<int, 8> piv{};

    explicit RREF(int dim = 0) : n(dim), rank(0) {}

    bool in_span(const Vec8& v_in) const {
        Vec8 v = v_in;
        for (int r = 0; r < rank; ++r) {
            int32_t f = v[piv[r]];
            if (f != 0) {
                for (int c = 0; c < n; ++c)
                    v[c] = sub_mod(v[c], mul_mod(f, rows[r][c]));
            }
        }
        for (int c = 0; c < n; ++c) if (v[c] != 0) return false;
        return true;
    }

    bool add(const Vec8& v_in) {
        Vec8 v = v_in;
        for (int r = 0; r < rank; ++r) {
            int32_t f = v[piv[r]];
            if (f != 0) {
                for (int c = 0; c < n; ++c)
                    v[c] = sub_mod(v[c], mul_mod(f, rows[r][c]));
            }
        }
        int p = -1;
        for (int c = 0; c < n; ++c) {
            if (v[c] != 0) { p = c; break; }
        }
        if (p == -1) return false;
        int32_t invp = inv_mod(v[p]);
        for (int c = 0; c < n; ++c) v[c] = mul_mod(v[c], invp);
        for (int r = 0; r < rank; ++r) {
            int32_t f = rows[r][p];
            if (f != 0) {
                for (int c = 0; c < n; ++c)
                    rows[r][c] = sub_mod(rows[r][c], mul_mod(f, v[c]));
            }
        }
        rows[rank] = v;
        piv[rank] = p;
        ++rank;
        return true;
    }
};

bool normalize_vec(Vec8& v, int d) {
    int p = -1;
    for (int i = 0; i < d; ++i) {
        if (v[i] != 0) { p = i; break; }
    }
    if (p == -1) return false;
    int32_t invp = inv_mod(v[p]);
    if (invp != 1) {
        for (int i = p; i < d; ++i) v[i] = mul_mod(v[i], invp);
    }
    for (int i = d; i < 8; ++i) v[i] = 0;
    return true;
}

int rank_of_vecs(int d, const vector<Vec8>& vecs, int skip_idx = -1) {
    RREF basis(d);
    for (int i = 0; i < static_cast<int>(vecs.size()); ++i) {
        if (i == skip_idx) continue;
        basis.add(vecs[i]);
        if (basis.rank == d) return d;
    }
    return basis.rank;
}

int rank_of_two(int d, const vector<Vec8>& A, const vector<Vec8>& B) {
    RREF basis(d);
    for (const auto& v : A) {
        basis.add(v);
        if (basis.rank == d) return d;
    }
    for (const auto& v : B) {
        basis.add(v);
        if (basis.rank == d) return d;
    }
    return basis.rank;
}

// Compute mu(M(G)) = P_G'(0) for a graph G on active vertices (V = popcount(active)).
int64_t compute_graph_mu(int V, const array<uint16_t, 16>& adj, uint16_t active) {
    if (V == 1) return 1;
    uint16_t start = static_cast<uint16_t>(active & (~active + 1u));
    uint16_t vis = start, front = start;
    while (front) {
        int u = __builtin_ctz(front);
        front &= static_cast<uint16_t>(front - 1u);
        uint16_t nxt = static_cast<uint16_t>((adj[u] & active) & ~vis);
        vis |= nxt;
        front |= nxt;
    }
    if (vis != active) return 0;
    if (V == 2) return -1;

    for (uint16_t m = active; m; m &= static_cast<uint16_t>(m - 1u)) {
        int v = __builtin_ctz(m);
        uint16_t nb = static_cast<uint16_t>(adj[v] & active);
        bool is_clique = true;
        for (uint16_t nm = nb; nm; nm &= static_cast<uint16_t>(nm - 1u)) {
            int u = __builtin_ctz(nm);
            if (((adj[u] & nb) | (1u << u)) != nb) {
                is_clique = false;
                break;
            }
        }
        if (is_clique) {
            int deg = __builtin_popcount(nb);
            return -static_cast<int64_t>(deg)
                 * compute_graph_mu(V - 1, adj, static_cast<uint16_t>(active ^ (1u << v)));
        }
    }

    int u = __builtin_ctz(active);
    int w = __builtin_ctz(adj[u] & active);

    array<uint16_t, 16> adj_d = adj;
    adj_d[u] &= static_cast<uint16_t>(~(1u << w));
    adj_d[w] &= static_cast<uint16_t>(~(1u << u));
    int64_t mu_d = compute_graph_mu(V, adj_d, active);

    uint16_t active_c = static_cast<uint16_t>(active ^ (1u << w));
    array<uint16_t, 16> adj_c = adj;
    uint16_t nb_w = static_cast<uint16_t>(adj[w] & active_c);
    adj_c[u] = static_cast<uint16_t>((adj[u] | nb_w) & ~(1u << u) & active_c);
    for (uint16_t nm = nb_w; nm; nm &= static_cast<uint16_t>(nm - 1u)) {
        int x = __builtin_ctz(nm);
        if (x != u) {
            adj_c[x] = static_cast<uint16_t>((adj_c[x] | (1u << u)) & ~(1u << w));
        }
    }
    int64_t mu_c = compute_graph_mu(V - 1, adj_c, active_c);
    return mu_d - mu_c;
}

// Compute P_G'(1) for a graph G containing edge (0, 1) on active vertices.
int64_t compute_graph_chi_prime_1(int V, const array<uint16_t, 16>& adj, uint16_t active) {
    for (uint16_t m = static_cast<uint16_t>(active & ~3u); m; m &= static_cast<uint16_t>(m - 1u)) {
        int v = __builtin_ctz(m);
        if ((adj[v] & active) == 0) {
            return compute_graph_chi_prime_1(V - 1, adj, static_cast<uint16_t>(active ^ (1u << v)));
        }
    }
    uint16_t vis = 1u, front = 1u;
    while (front) {
        int u = __builtin_ctz(front);
        front &= static_cast<uint16_t>(front - 1u);
        uint16_t nxt = static_cast<uint16_t>((adj[u] & active) & ~vis);
        vis |= nxt;
        front |= nxt;
    }
    if (vis != active) return 0;
    if (V == 2) return 1;

    for (uint16_t m = static_cast<uint16_t>(active & ~3u); m; m &= static_cast<uint16_t>(m - 1u)) {
        int v = __builtin_ctz(m);
        uint16_t nb = static_cast<uint16_t>(adj[v] & active);
        bool is_clique = true;
        for (uint16_t nm = nb; nm; nm &= static_cast<uint16_t>(nm - 1u)) {
            int u = __builtin_ctz(nm);
            if (((adj[u] & nb) | (1u << u)) != nb) {
                is_clique = false;
                break;
            }
        }
        if (is_clique) {
            int deg = __builtin_popcount(nb);
            if (deg == 1) return 0;
            return (1 - static_cast<int64_t>(deg))
                 * compute_graph_chi_prime_1(V - 1, adj, static_cast<uint16_t>(active ^ (1u << v)));
        }
    }

    int v = __builtin_ctz(static_cast<uint16_t>(active & ~3u));
    int w = __builtin_ctz(adj[v] & active);

    array<uint16_t, 16> adj_d = adj;
    adj_d[v] &= static_cast<uint16_t>(~(1u << w));
    adj_d[w] &= static_cast<uint16_t>(~(1u << v));
    int64_t val_d = compute_graph_chi_prime_1(V, adj_d, active);

    uint16_t active_c = static_cast<uint16_t>(active ^ (1u << v));
    array<uint16_t, 16> adj_c = adj;
    uint16_t nb_v = static_cast<uint16_t>(adj[v] & active_c);
    adj_c[w] = static_cast<uint16_t>((adj[w] | nb_v) & ~(1u << w) & active_c);
    for (uint16_t nm = nb_v; nm; nm &= static_cast<uint16_t>(nm - 1u)) {
        int x = __builtin_ctz(nm);
        if (x != w) {
            adj_c[x] = static_cast<uint16_t>((adj_c[x] | (1u << w)) & ~(1u << v));
        }
    }
    int64_t val_c = compute_graph_chi_prime_1(V - 1, adj_c, active_c);
    return val_d - val_c;
}

static map<pair<int, vector<Vec8>>, int64_t> g_mu_cache;

// Compute mu(0, 1) of a simple rank-r matroid given by sorted deduplicated normalized vectors spanning F_MOD^r.
int64_t compute_matroid_mu(int r, const vector<Vec8>& vecs) {
    int k = static_cast<int>(vecs.size());
    if (r == 0) return 1;
    if (r == 1) return -1;
    if (r == 2) return static_cast<int64_t>(k) - 1;
    if (r == 3) {
        int64_t sum_L = 0;
        for (int i = 0; i < k; ++i) {
            for (int j = i + 1; j < k; ++j) {
                const auto& a = vecs[i];
                const auto& b = vecs[j];
                int32_t nx = sub_mod(mul_mod(a[1], b[2]), mul_mod(a[2], b[1]));
                int32_t ny = sub_mod(mul_mod(a[2], b[0]), mul_mod(a[0], b[2]));
                int32_t nz = sub_mod(mul_mod(a[0], b[1]), mul_mod(a[1], b[0]));
                bool seen = false;
                for (int t = 0; t < j; ++t) {
                    if (t == i) continue;
                    const auto& c = vecs[t];
                    int64_t dp = (static_cast<int64_t>(nx) * c[0]
                                + static_cast<int64_t>(ny) * c[1]
                                + static_cast<int64_t>(nz) * c[2]) % MOD;
                    if (dp == 0) { seen = true; break; }
                }
                if (seen) continue;
                int sz = 2;
                for (int t = j + 1; t < k; ++t) {
                    const auto& c = vecs[t];
                    int64_t dp = (static_cast<int64_t>(nx) * c[0]
                                + static_cast<int64_t>(ny) * c[1]
                                + static_cast<int64_t>(nz) * c[2]) % MOD;
                    if (dp == 0) ++sz;
                }
                sum_L += (sz - 1);
            }
        }
        return static_cast<int64_t>(k) - 1 - sum_L;
    }
    if (k == r) return (r & 1) ? -1 : 1;

    // Step 1: Coordinate appearing in exactly one vector -> coloop
    for (int c = 0; c < r; ++c) {
        int cnt = 0, last = -1;
        for (int i = 0; i < k; ++i) {
            if (vecs[i][c] != 0) { ++cnt; last = i; if (cnt > 1) break; }
        }
        if (cnt == 1) {
            vector<Vec8> sub;
            sub.reserve(k - 1);
            for (int i = 0; i < k; ++i) {
                if (i == last) continue;
                Vec8 w{};
                int dst = 0;
                for (int j = 0; j < r; ++j) if (j != c) w[dst++] = vecs[i][j];
                sub.push_back(w);
            }
            sort(sub.begin(), sub.end());
            return -compute_matroid_mu(r - 1, sub);
        }
    }

    // Step 2: Direct-sum decomposition across connected components of coordinates
    array<int, 8> par{};
    iota(par.begin(), par.begin() + r, 0);
    auto find_p = [&](int x) {
        while (par[x] != x) x = par[x] = par[par[x]];
        return x;
    };
    for (int i = 0; i < k; ++i) {
        int first = -1;
        for (int c = 0; c < r; ++c) {
            if (vecs[i][c] != 0) {
                if (first == -1) first = c;
                else {
                    int r1 = find_p(first), r2 = find_p(c);
                    if (r1 != r2) par[r1] = r2;
                }
            }
        }
    }
    map<int, vector<int>> comps;
    for (int c = 0; c < r; ++c) comps[find_p(c)].push_back(c);
    if (comps.size() > 1) {
        int64_t prod = 1;
        for (const auto& [root, cols] : comps) {
            int rc = static_cast<int>(cols.size());
            vector<Vec8> sub;
            for (int i = 0; i < k; ++i) {
                int first = -1;
                for (int c = 0; c < r; ++c) if (vecs[i][c] != 0) { first = c; break; }
                if (find_p(first) == root) {
                    Vec8 w{};
                    for (int j = 0; j < rc; ++j) w[j] = vecs[i][cols[j]];
                    sub.push_back(w);
                }
            }
            sort(sub.begin(), sub.end());
            prod *= compute_matroid_mu(rc, sub);
            if (prod == 0) return 0;
        }
        return prod;
    }

    // Step 3: Graphic matroid fast-path (each vector is e_u or e_u - e_w)
    bool is_graphic = true;
    int first_nongraphic = -1;
    int best_ng_nz = r + 1;
    array<uint16_t, 16> adj{};
    for (int i = 0; i < k; ++i) {
        int nz_cnt = 0, c1 = -1, c2 = -1;
        for (int c = 0; c < r; ++c) {
            if (vecs[i][c] != 0) {
                ++nz_cnt;
                if (nz_cnt == 1) c1 = c;
                else if (nz_cnt == 2) c2 = c;
            }
        }
        if (nz_cnt == 1 && vecs[i][c1] == 1) {
            adj[0] |= static_cast<uint16_t>(1u << (c1 + 1));
            adj[c1 + 1] |= 1u;
        } else if (nz_cnt == 2 && vecs[i][c1] == 1 && vecs[i][c2] == MOD - 1) {
            adj[c1 + 1] |= static_cast<uint16_t>(1u << (c2 + 1));
            adj[c2 + 1] |= static_cast<uint16_t>(1u << (c1 + 1));
        } else {
            is_graphic = false;
            if (nz_cnt < best_ng_nz) {
                best_ng_nz = nz_cnt;
                first_nongraphic = i;
            }
        }
    }
    if (is_graphic) {
        return compute_graph_mu(r + 1, adj, static_cast<uint16_t>((1u << (r + 1)) - 1u));
    }

    auto key = make_pair(r, vecs);
    if (auto it = g_mu_cache.find(key); it != g_mu_cache.end()) {
        return it->second;
    }

    // Step 4: Branch on a non-graphic vector
    int pick = first_nongraphic;
    bool is_coloop = (rank_of_vecs(r, vecs, pick) < r);

    const auto& e = vecs[pick];
    int piv = -1, best_deg = k + 1;
    for (int c = 0; c < r; ++c) {
        if (e[c] == 0) continue;
        int deg = 0;
        for (int i = 0; i < k; ++i) if (i != pick && vecs[i][c] != 0) ++deg;
        if (deg < best_deg) { best_deg = deg; piv = c; }
    }
    int32_t inv_epiv = inv_mod(e[piv]);

    vector<Vec8> contracted;
    contracted.reserve(k - 1);
    for (int i = 0; i < k; ++i) {
        if (i == pick) continue;
        Vec8 w{};
        int32_t factor = mul_mod(vecs[i][piv], inv_epiv);
        int dst = 0;
        for (int c = 0; c < r; ++c) {
            if (c == piv) continue;
            int32_t val = vecs[i][c];
            if (factor != 0 && e[c] != 0) val = sub_mod(val, mul_mod(factor, e[c]));
            w[dst++] = val;
        }
        bool ok = normalize_vec(w, r - 1);
        assert(ok);
        contracted.push_back(w);
    }
    sort(contracted.begin(), contracted.end());
    contracted.erase(unique(contracted.begin(), contracted.end()), contracted.end());

    int64_t ans = 0;
    int64_t mu_c = compute_matroid_mu(r - 1, contracted);
    if (is_coloop) {
        ans = -mu_c;
    } else {
        vector<Vec8> deleted;
        deleted.reserve(k - 1);
        for (int i = 0; i < k; ++i) if (i != pick) deleted.push_back(vecs[i]);
        ans = compute_matroid_mu(r, deleted) - mu_c;
    }

    if (g_mu_cache.size() < 200000) g_mu_cache.emplace(std::move(key), ans);
    return ans;
}

// ============================================================================
// 4. Section 5 Engine (Proposition 7.3): K_{2,N}(2, d; X_1, ..., X_N)
// ============================================================================

struct Hub2Char {
    vector<int> vec;
    bool is_ident = false;
    int fac = -1, k1 = -1, k2 = -1;
    vector<int> tau;
};

Law compute_hub2_law(const vector<int>& X, int drop_prod_idx = -1) {
    int N = static_cast<int>(X.size());
    vector<vector<int>> var_idx(N);
    int n = 1; // var 0 is c
    for (int i = 0; i < N; ++i) {
        var_idx[i].assign(X[i], -1);
        for (int k = 1; k < X[i]; ++k) var_idx[i][k] = n++;
    }
    assert(n <= 5);

    vector<Hub2Char> chars;
    for (int i = 0; i < N; ++i) {
        for (int k1 = 0; k1 < X[i]; ++k1) {
            for (int k2 = k1 + 1; k2 < X[i]; ++k2) {
                Hub2Char ch;
                ch.vec.assign(n, 0);
                ch.vec[var_idx[i][k2]] = 1;
                if (k1 > 0) ch.vec[var_idx[i][k1]] = -1;
                ch.is_ident = true;
                ch.fac = i; ch.k1 = k1; ch.k2 = k2;
                chars.push_back(ch);
            }
        }
    }
    int prod_counter = 0;
    vector<int> tau(N, 0);
    auto gen_tau = [&](auto&& self, int idx) -> void {
        if (idx == N) {
            if (prod_counter++ == drop_prod_idx) return;
            Hub2Char ch;
            ch.vec.assign(n, 0);
            ch.vec[0] = -1;
            for (int i = 0; i < N; ++i) {
                if (tau[i] > 0) ch.vec[var_idx[i][tau[i]]] = 1;
            }
            ch.is_ident = false;
            ch.tau = tau;
            chars.push_back(ch);
            return;
        }
        for (int v = 0; v < X[idx]; ++v) {
            tau[idx] = v;
            self(self, idx + 1);
        }
    };
    gen_tau(gen_tau, 0);

    int E = static_cast<int>(chars.size());
    assert(E <= 30);

    vector<TorusPoint> T_raw;
    int subset[5];
    int Mbuf[5][5];
    auto gen_bases = [&](auto&& self, int start, int depth) -> void {
        if (depth == n) {
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j)
                    Mbuf[i][j] = chars[subset[i]].vec[j];
            solve_torus_system_cb(n, Mbuf, [&](const array<Frac, 5>& th) {
                TorusPoint pt;
                pt.n = static_cast<uint8_t>(n);
                for (int i = 0; i < n; ++i) pt.a[i] = th[i];
                T_raw.push_back(pt);
            });
            return;
        }
        for (int i = start; i <= E - (n - depth); ++i) {
            subset[depth] = i;
            self(self, i + 1, depth + 1);
        }
    };
    gen_bases(gen_bases, 0, 0);

    sort(T_raw.begin(), T_raw.end());
    T_raw.erase(unique(T_raw.begin(), T_raw.end()), T_raw.end());

    unordered_map<uint64_t, int64_t> mask_counts;
    for (const auto& p : T_raw) {
        int64_t Lp = point_lcm(p);
        uint64_t mask = 0;
        for (int j = 0; j < E; ++j) {
            if (char_vanishes_at(chars[j].vec, p, Lp)) mask |= (1ULL << j);
        }
        mask_counts[mask]++;
    }

    vector<Vec8> mod_vecs(E);
    for (int j = 0; j < E; ++j) {
        for (int i = 0; i < n; ++i) mod_vecs[j][i] = norm_mod(chars[j].vec[i]);
    }

    Law omega;
    for (const auto& [S_mask, mult] : mask_counts) {
        vector<int> S_idx;
        for (int j = 0; j < E; ++j) if ((S_mask >> j) & 1ULL) S_idx.push_back(j);
        int m = static_cast<int>(S_idx.size());

        vector<vector<uint32_t>> flats_by_rank(n + 1);
        flats_by_rank[0].push_back(0u);
        for (int r = 0; r < n; ++r) {
            auto& cur = flats_by_rank[r];
            auto& nxt = flats_by_rank[r + 1];
            for (uint32_t fmask : cur) {
                RREF basis(n);
                for (int b = 0; b < m; ++b) {
                    if ((fmask >> b) & 1u) basis.add(mod_vecs[S_idx[b]]);
                }
                uint32_t covered = fmask;
                for (int b = 0; b < m; ++b) {
                    if ((covered >> b) & 1u) continue;
                    RREF nb = basis;
                    bool added = nb.add(mod_vecs[S_idx[b]]);
                    assert(added);
                    uint32_t nmask = fmask;
                    for (int j = 0; j < m; ++j) {
                        if (!((nmask >> j) & 1u) && nb.in_span(mod_vecs[S_idx[j]])) {
                            nmask |= (1u << j);
                        }
                    }
                    covered |= nmask;
                    nxt.push_back(nmask);
                }
            }
            sort(nxt.begin(), nxt.end());
            nxt.erase(unique(nxt.begin(), nxt.end()), nxt.end());
        }

        vector<uint32_t> flats;
        for (int r = n; r >= 0; --r) {
            for (uint32_t fm : flats_by_rank[r]) flats.push_back(fm);
        }
        int nf = static_cast<int>(flats.size());
        vector<int64_t> mu(nf, 0);
        mu[0] = 1;
        for (int i = 1; i < nf; ++i) {
            int64_t s = 0;
            uint32_t fi = flats[i];
            for (int j = 0; j < i; ++j) {
                if ((fi & flats[j]) == fi) s += mu[j];
            }
            mu[i] = -s;
        }

        for (int i = 0; i < nf; ++i) {
            if (mu[i] == 0) continue;
            uint32_t fm = flats[i];
            vector<vector<int>> par(N);
            for (int f = 0; f < N; ++f) {
                par[f].resize(X[f]);
                iota(par[f].begin(), par[f].end(), 0);
            }
            auto find_p = [&](int f, int x) {
                while (par[f][x] != x) x = par[f][x] = par[f][par[f][x]];
                return x;
            };
            for (int b = 0; b < m; ++b) {
                if (!((fm >> b) & 1u)) continue;
                const auto& ch = chars[S_idx[b]];
                if (ch.is_ident) {
                    int r1 = find_p(ch.fac, ch.k1);
                    int r2 = find_p(ch.fac, ch.k2);
                    if (r1 != r2) par[ch.fac][r1] = r2;
                }
            }
            vector<int> m_fac(N, 0);
            vector<vector<int>> cls(N);
            for (int f = 0; f < N; ++f) {
                cls[f].assign(X[f], -1);
                map<int, int> rid;
                for (int k = 0; k < X[f]; ++k) {
                    int r = find_p(f, k);
                    if (!rid.count(r)) rid[r] = m_fac[f]++;
                    cls[f][k] = rid[r];
                }
            }
            int eN = 1;
            for (int f = 0; f < N; ++f) eN *= m_fac[f];
            int eNm1 = 0;
            for (int f = 0; f < N; ++f) {
                int p = 1;
                for (int g = 0; g < N; ++g) if (g != f) p *= m_fac[g];
                eNm1 += p;
            }
            vector<int> seen_tuples;
            for (int b = 0; b < m; ++b) {
                if (!((fm >> b) & 1u)) continue;
                const auto& ch = chars[S_idx[b]];
                if (!ch.is_ident) {
                    int code = 0;
                    for (int f = 0; f < N; ++f) code = code * 4 + cls[f][ch.tau[f]];
                    seen_tuples.push_back(code);
                }
            }
            sort(seen_tuples.begin(), seen_tuples.end());
            seen_tuples.erase(unique(seen_tuples.begin(), seen_tuples.end()), seen_tuples.end());
            int Pi = static_cast<int>(seen_tuples.size());
            int F_val = (N - 1) * eN - eNm1 + 2 - Pi;
            omega[F_val] += mult * mu[i];
        }
    }

    int64_t sign = (n % 2 == 0) ? 1 : -1;
    Law res;
    for (auto [s, w] : omega) {
        if (w != 0) res[s] = sign * w;
    }
    clean_law(res);
    return res;
}

// ============================================================================
// 5. Section 7 Toric Engine (Proposition 7.2) for graphic exclusions + <=8 counted
// ============================================================================

using Poly9 = array<int64_t, 9>;

// Compute sum_{K subset S1 U S2, rk(K) = d} (-1)^{|K cap S1|} (z^{-1} - 1)^{|K cap S2|}
// returning poly[k] = coeff of z^{-k} (0 <= k <= 8).
Poly9 eval_toric_span(int d, vector<Vec8> S1, vector<Vec8> S2) {
    Poly9 zero{};
    for (auto& v : S1) {
        if (!normalize_vec(v, d)) return zero; // exclusion loop => (1 + (-1)) = 0
    }
    sort(S1.begin(), S1.end());
    S1.erase(unique(S1.begin(), S1.end()), S1.end());

    // Any counted vector parallel to an exclusion vector can be dropped without changing the sum:
    // if span(K0) misses v, {-1 + w - w = -1}; if span(K0) contains v, {(1-1)(1+w) = 0}.
    if (!S1.empty() && !S2.empty()) {
        int loop_cnt = 0;
        vector<Vec8> S2_keep;
        S2_keep.reserve(S2.size());
        for (auto v : S2) {
            if (!normalize_vec(v, d)) {
                ++loop_cnt;
            } else if (!binary_search(S1.begin(), S1.end(), v)) {
                S2_keep.push_back(v);
            }
        }
        if (loop_cnt > 0) {
            Poly9 sub = eval_toric_span(d, std::move(S1), std::move(S2_keep));
            Poly9 res{};
            for (int k = 0; k + loop_cnt <= 8; ++k) res[k + loop_cnt] = sub[k];
            return res;
        }
        S2 = std::move(S2_keep);
    }

    if (static_cast<int>(S1.size() + S2.size()) < d) return zero;

    if (d == 0) {
        Poly9 res{};
        res[S2.size()] = 1;
        return res;
    }

    if (S2.empty()) {
        if (rank_of_vecs(d, S1) < d) return zero;
        Poly9 res{};
        res[0] = compute_matroid_mu(d, S1);
        return res;
    }

    if (rank_of_two(d, S1, S2) < d) return zero;

    Vec8 e = S2.back();
    S2.pop_back();
    if (!normalize_vec(e, d)) {
        Poly9 sub = eval_toric_span(d, std::move(S1), std::move(S2));
        Poly9 res{};
        for (int k = 0; k < 8; ++k) res[k + 1] = sub[k];
        return res;
    }

    // Branch 1: delete e
    Poly9 res = eval_toric_span(d, S1, S2);

    // Branch 2: contract e (choose pivot appearing in fewest vectors of S1)
    int piv = -1, best_deg = static_cast<int>(S1.size()) + 1;
    for (int c = 0; c < d; ++c) {
        if (e[c] == 0) continue;
        int deg = 0;
        for (const auto& v : S1) if (v[c] != 0) ++deg;
        if (deg < best_deg) { best_deg = deg; piv = c; }
    }
    int32_t inv_epiv = inv_mod(e[piv]);

    auto contract_list = [&](const vector<Vec8>& lst) {
        vector<Vec8> out;
        out.reserve(lst.size());
        for (const auto& v : lst) {
            Vec8 w{};
            int32_t f = mul_mod(v[piv], inv_epiv);
            int dst = 0;
            for (int c = 0; c < d; ++c) {
                if (c == piv) continue;
                int32_t val = v[c];
                if (f != 0 && e[c] != 0) val = sub_mod(val, mul_mod(f, e[c]));
                w[dst++] = val;
            }
            out.push_back(w);
        }
        return out;
    };
    vector<Vec8> S1_c = contract_list(S1);
    vector<Vec8> S2_c = contract_list(S2);
    Poly9 sub_c = eval_toric_span(d - 1, std::move(S1_c), std::move(S2_c));
    for (int k = 0; k < 8; ++k) {
        res[k + 1] += sub_c[k];
        res[k] -= sub_c[k];
    }
    res[8] -= sub_c[8];
    return res;
}

Law eval_toric_arrangement(int n,
                           vector<vector<int>> excl_in,
                           vector<vector<int>> cnt_in,
                           int s0) {
    vector<vector<int>> excl, cnt;
    for (const auto& v : excl_in) {
        bool all0 = true;
        for (int x : v) if (x != 0) { all0 = false; break; }
        if (all0) return {};
        excl.push_back(v);
    }
    for (const auto& v : cnt_in) {
        bool all0 = true;
        for (int x : v) if (x != 0) { all0 = false; break; }
        if (all0) --s0;
        else cnt.push_back(v);
    }

    if (n == 0) return {{s0, 1}};

    array<uint32_t, 16> adj{};
    for (const auto& v : excl) {
        vector<pair<int, int>> nz;
        for (int i = 0; i < n; ++i) if (v[i] != 0) nz.push_back({i, v[i]});
        if (nz.size() == 1) {
            assert(nz[0].second == 1 || nz[0].second == -1);
            int u = nz[0].first + 1;
            adj[0] |= (1u << u);
            adj[u] |= 1u;
        } else {
            assert(nz.size() == 2 && nz[0].second + nz[1].second == 0 && (nz[0].second == 1 || nz[0].second == -1));
            int u = nz[0].first + 1, w = nz[1].first + 1;
            adj[u] |= (1u << w);
            adj[w] |= (1u << u);
        }
    }

    RREF cnt_basis(n);
    for (const auto& v : cnt) {
        Vec8 mv{};
        for (int i = 0; i < n; ++i) mv[i] = norm_mod(v[i]);
        cnt_basis.add(mv);
    }
    int d2 = cnt_basis.rank;
    assert(d2 <= 5);

    vector<TorusPoint> T_raw;
    array<int, 16> blk{};
    blk[0] = 0;
    int Mbuf[5][5];

    auto dedup_T = [&]() {
        sort(T_raw.begin(), T_raw.end());
        T_raw.erase(unique(T_raw.begin(), T_raw.end()), T_raw.end());
    };

    auto gen_flats = [&](auto&& self, int u, int nb) -> void {
        if (u == n + 1) {
            for (int b = 0; b < nb; ++b) {
                uint32_t bm = 0;
                for (int v = 0; v <= n; ++v) if (blk[v] == b) bm |= (1u << v);
                uint32_t start = bm & (~bm + 1u);
                uint32_t vis = start, front = start;
                while (front) {
                    int cur = __builtin_ctz(front);
                    front &= (front - 1u);
                    uint32_t nxt = (adj[cur] & bm) & ~vis;
                    vis |= nxt;
                    front |= nxt;
                }
                if (vis != bm) return;
            }
            int k = nb - 1;
            if (k == 0) {
                TorusPoint pt;
                pt.n = static_cast<uint8_t>(n);
                for (int i = 0; i < n; ++i) pt.a[i] = Frac{0, 1};
                T_raw.push_back(pt);
                return;
            }
            array<array<int, 5>, 8> uw{};
            int m2 = 0;
            for (const auto& v : cnt) {
                array<int, 5> w{};
                for (int i = 0; i < n; ++i) {
                    int b = blk[i + 1];
                    if (b > 0) w[b - 1] += v[i];
                }
                int f = -1;
                for (int j = 0; j < k; ++j) if (w[j] != 0) { f = j; break; }
                if (f == -1) continue;
                if (w[f] < 0) for (int j = 0; j < k; ++j) w[j] = -w[j];
                bool dup = false;
                for (int t = 0; t < m2; ++t) {
                    bool eq = true;
                    for (int j = 0; j < k; ++j) if (uw[t][j] != w[j]) { eq = false; break; }
                    if (eq) { dup = true; break; }
                }
                if (!dup) uw[m2++] = w;
            }
            if (m2 < k) return;

            int pick[5];
            auto gen_k = [&](auto&& rec_k, int st, int dep) -> void {
                if (dep == k) {
                    for (int i = 0; i < k; ++i)
                        for (int j = 0; j < k; ++j)
                            Mbuf[i][j] = uw[pick[i]][j];
                    solve_torus_system_cb(k, Mbuf, [&](const array<Frac, 5>& th) {
                        TorusPoint pt;
                        pt.n = static_cast<uint8_t>(n);
                        for (int i = 0; i < n; ++i) {
                            int b = blk[i + 1];
                            pt.a[i] = (b == 0) ? Frac{0, 1} : th[b - 1];
                        }
                        T_raw.push_back(pt);
                    });
                    if (T_raw.size() > 250000) dedup_T();
                    return;
                }
                for (int i = st; i <= m2 - (k - dep); ++i) {
                    pick[dep] = i;
                    rec_k(rec_k, i + 1, dep + 1);
                }
            };
            gen_k(gen_k, 0, 0);
            return;
        }
        for (int b = 0; b < nb; ++b) {
            blk[u] = b;
            self(self, u + 1, nb);
        }
        if (nb < d2 + 1) {
            blk[u] = nb;
            self(self, u + 1, nb + 1);
        }
    };
    gen_flats(gen_flats, 1, 1);
    dedup_T();

    int n_excl = static_cast<int>(excl.size());
    int n_cnt = static_cast<int>(cnt.size());
    assert(n_excl + n_cnt <= 64);
    assert(n_cnt <= 8);

    unordered_map<uint64_t, int64_t> mask_counts;
    for (const auto& p : T_raw) {
        int64_t Lp = point_lcm(p);
        uint64_t mask = 0;
        for (int j = 0; j < n_excl; ++j) {
            if (char_vanishes_at(excl[j], p, Lp)) mask |= (1ULL << j);
        }
        for (int j = 0; j < n_cnt; ++j) {
            if (char_vanishes_at(cnt[j], p, Lp)) mask |= (1ULL << (n_excl + j));
        }
        mask_counts[mask]++;
    }

    vector<Vec8> excl_mod(n_excl), cnt_mod(n_cnt);
    for (int j = 0; j < n_excl; ++j)
        for (int i = 0; i < n; ++i) excl_mod[j][i] = norm_mod(excl[j][i]);
    for (int j = 0; j < n_cnt; ++j)
        for (int i = 0; i < n; ++i) cnt_mod[j][i] = norm_mod(cnt[j][i]);

    Law result;
    for (const auto& [S_mask, mult] : mask_counts) {
        vector<Vec8> S1, S2;
        for (int j = 0; j < n_excl; ++j)
            if ((S_mask >> j) & 1ULL) S1.push_back(excl_mod[j]);
        for (int j = 0; j < n_cnt; ++j)
            if ((S_mask >> (n_excl + j)) & 1ULL) S2.push_back(cnt_mod[j]);

        Poly9 poly = eval_toric_span(n, std::move(S1), std::move(S2));
        for (int k = 0; k <= 8; ++k) {
            if (poly[k] != 0) result[s0 - k] += mult * poly[k];
        }
    }

    clean_law(result);
    return result;
}

// ============================================================================
// 6. Section 7 Affine Engine (Proposition 7.4) over F_MOD
// ============================================================================

struct AffEq {
    array<int32_t, 8> a{}; // a[0..d-1] coeffs, a[d] rhs b (a.x = b)
    int d = 0;
    bool operator==(const AffEq& o) const {
        if (d != o.d) return false;
        for (int i = 0; i <= d; ++i) if (a[i] != o.a[i]) return false;
        return true;
    }
    bool operator<(const AffEq& o) const {
        if (d != o.d) return d < o.d;
        for (int i = 0; i <= d; ++i) if (a[i] != o.a[i]) return a[i] < o.a[i];
        return false;
    }
};

// Returns: 1 = normal hyperplane (normalized), 0 = ALWAYS (0=0), -1 = NEVER (0=nonzero)
int normalize_aff(AffEq& eq) {
    int p = -1;
    for (int i = 0; i < eq.d; ++i) {
        if (eq.a[i] != 0) { p = i; break; }
    }
    if (p == -1) return (eq.a[eq.d] == 0) ? 0 : -1;
    int32_t invp = inv_mod(eq.a[p]);
    if (invp != 1) {
        for (int i = p; i <= eq.d; ++i) eq.a[i] = mul_mod(eq.a[i], invp);
    }
    for (int i = eq.d + 1; i < 8; ++i) eq.a[i] = 0;
    return 1;
}

AffEq restrict_aff(const AffEq& eq, const AffEq& piv_eq, int piv) {
    int d = eq.d;
    AffEq res;
    res.d = d - 1;
    int32_t f = mul_mod(eq.a[piv], inv_mod(piv_eq.a[piv]));
    int dst = 0;
    for (int i = 0; i < d; ++i) {
        if (i == piv) continue;
        int32_t v = eq.a[i];
        if (f != 0 && piv_eq.a[i] != 0) v = sub_mod(v, mul_mod(f, piv_eq.a[i]));
        res.a[dst++] = v;
    }
    int32_t rhs = eq.a[d];
    if (f != 0 && piv_eq.a[d] != 0) rhs = sub_mod(rhs, mul_mod(f, piv_eq.a[d]));
    res.a[d - 1] = rhs;
    return res;
}

bool aff_system_consistent(int d, const vector<AffEq>& eqs) {
    array<array<int32_t, 8>, 8> rows{};
    array<int, 8> piv{};
    int rk = 0;
    for (const auto& e : eqs) {
        auto v = e.a;
        for (int r = 0; r < rk; ++r) {
            int32_t f = v[piv[r]];
            if (f != 0) {
                for (int c = 0; c <= d; ++c)
                    v[c] = sub_mod(v[c], mul_mod(f, rows[r][c]));
            }
        }
        int p = -1;
        for (int c = 0; c < d; ++c) if (v[c] != 0) { p = c; break; }
        if (p == -1) {
            if (v[d] != 0) return false;
            continue;
        }
        int32_t invp = inv_mod(v[p]);
        for (int c = p; c <= d; ++c) v[c] = mul_mod(v[c], invp);
        rows[rk] = v;
        piv[rk] = p;
        ++rk;
    }
    return true;
}

static map<pair<int, vector<AffEq>>, int64_t> g_aff_cache;

// Compute chi(C^d \ union_{H in excl} H)
int64_t eval_aff_excl(int d, vector<AffEq> excl) {
    vector<AffEq> clean;
    clean.reserve(excl.size());
    for (auto eq : excl) {
        int st = normalize_aff(eq);
        if (st == 0) return 0;
        if (st == 1) clean.push_back(eq);
    }
    sort(clean.begin(), clean.end());
    clean.erase(unique(clean.begin(), clean.end()), clean.end());

    if (clean.empty()) return 1;
    if (d == 0) return 0;
    if (d == 1) return 1 - static_cast<int64_t>(clean.size());

    array<int, 8> par{};
    iota(par.begin(), par.begin() + d, 0);
    auto find_p = [&](int x) {
        while (par[x] != x) x = par[x] = par[par[x]];
        return x;
    };
    array<bool, 8> used{};
    for (const auto& eq : clean) {
        int first = -1;
        for (int i = 0; i < d; ++i) {
            if (eq.a[i] != 0) {
                used[i] = true;
                if (first == -1) first = i;
                else {
                    int r1 = find_p(first), r2 = find_p(i);
                    if (r1 != r2) par[r1] = r2;
                }
            }
        }
    }
    map<int, vector<int>> comp_vars;
    for (int i = 0; i < d; ++i) if (used[i]) comp_vars[find_p(i)].push_back(i);
    if (comp_vars.size() > 1 || static_cast<int>(comp_vars.begin()->second.size()) < d) {
        int64_t prod = 1;
        for (const auto& [root, vars] : comp_vars) {
            int dg = static_cast<int>(vars.size());
            vector<AffEq> sub_eqs;
            for (const auto& eq : clean) {
                int first = -1;
                for (int i = 0; i < d; ++i) if (eq.a[i] != 0) { first = i; break; }
                if (find_p(first) == root) {
                    AffEq ne;
                    ne.d = dg;
                    for (int j = 0; j < dg; ++j) ne.a[j] = eq.a[vars[j]];
                    ne.a[dg] = eq.a[d];
                    sub_eqs.push_back(ne);
                }
            }
            prod *= eval_aff_excl(dg, sub_eqs);
            if (prod == 0) return 0;
        }
        return prod;
    }

    if (d == 2) {
        int k = static_cast<int>(clean.size());
        int64_t sum_p = 0;
        for (int i = 0; i < k; ++i) {
            for (int j = i + 1; j < k; ++j) {
                int32_t a1 = clean[i].a[0], b1 = clean[i].a[1], c1 = clean[i].a[2];
                int32_t a2 = clean[j].a[0], b2 = clean[j].a[1], c2 = clean[j].a[2];
                int32_t det = sub_mod(mul_mod(a1, b2), mul_mod(a2, b1));
                if (det == 0) continue;
                int32_t idet = inv_mod(det);
                int32_t x0 = mul_mod(sub_mod(mul_mod(c1, b2), mul_mod(c2, b1)), idet);
                int32_t y0 = mul_mod(sub_mod(mul_mod(a1, c2), mul_mod(a2, c1)), idet);
                bool seen = false;
                for (int t = 0; t < j; ++t) {
                    if (t == i) continue;
                    int32_t lhs = add_mod(mul_mod(clean[t].a[0], x0), mul_mod(clean[t].a[1], y0));
                    if (lhs == clean[t].a[2]) { seen = true; break; }
                }
                if (seen) continue;
                int mult = 2;
                for (int t = j + 1; t < k; ++t) {
                    int32_t lhs = add_mod(mul_mod(clean[t].a[0], x0), mul_mod(clean[t].a[1], y0));
                    if (lhs == clean[t].a[2]) ++mult;
                }
                sum_p += (mult - 1);
            }
        }
        return 1 - static_cast<int64_t>(k) + sum_p;
    }

    if (aff_system_consistent(d, clean)) return 0;

    int k = static_cast<int>(clean.size());
    vector<bool> is_cg(k, false);
    bool all_cg = true;
    array<uint16_t, 16> adj{};
    adj[0] |= 2u;
    adj[1] |= 1u;
    for (int idx = 0; idx < k; ++idx) {
        const auto& eq = clean[idx];
        int nz = 0, c1 = -1, c2 = -1;
        for (int i = 0; i < d; ++i) {
            if (eq.a[i] != 0) {
                ++nz;
                if (nz == 1) c1 = i;
                else if (nz == 2) c2 = i;
            }
        }
        if (nz == 1 && eq.a[c1] == 1 && (eq.a[d] == 0 || eq.a[d] == 1)) {
            is_cg[idx] = true;
            int u = (eq.a[d] == 0) ? 0 : 1;
            int v = c1 + 2;
            adj[u] |= static_cast<uint16_t>(1u << v);
            adj[v] |= static_cast<uint16_t>(1u << u);
        } else if (nz == 2 && eq.a[c1] == 1 && eq.a[c2] == MOD - 1 && eq.a[d] == 0) {
            is_cg[idx] = true;
            int u = c1 + 2, v = c2 + 2;
            adj[u] |= static_cast<uint16_t>(1u << v);
            adj[v] |= static_cast<uint16_t>(1u << u);
        } else {
            all_cg = false;
        }
    }
    if (all_cg) {
        return compute_graph_chi_prime_1(d + 2, adj, static_cast<uint16_t>((1u << (d + 2)) - 1u));
    }

    auto key = make_pair(d, clean);
    if (auto it = g_aff_cache.find(key); it != g_aff_cache.end()) {
        return it->second;
    }

    vector<Vec8> normals(k);
    for (int i = 0; i < k; ++i)
        for (int c = 0; c < d; ++c) normals[i][c] = clean[i].a[c];
    int full_rk = rank_of_vecs(d, normals);
    RREF bchk(d);
    vector<int> basis_idx;
    for (int i = 0; i < k; ++i) {
        if (bchk.add(normals[i])) basis_idx.push_back(i);
    }
    for (int idx : basis_idx) {
        if (rank_of_vecs(d, normals, idx) < full_rk) {
            if (g_aff_cache.size() < 200000) g_aff_cache.emplace(std::move(key), 0);
            return 0;
        }
    }

    int pick = -1, best_score = 1000000;
    for (int i = 0; i < k; ++i) {
        if (is_cg[i]) continue;
        int nz = 0;
        for (int c = 0; c < d; ++c) if (clean[i].a[c] != 0) ++nz;
        int par_cnt = 0;
        for (int j = 0; j < k; ++j) if (j != i && normals[j] == normals[i]) ++par_cnt;
        int score = nz * 10 - par_cnt * 5;
        if (score < best_score) { best_score = score; pick = i; }
    }
    assert(pick >= 0);

    vector<int> fam;
    vector<AffEq> del_eqs;
    del_eqs.reserve(k);
    for (int i = 0; i < k; ++i) {
        if (normals[i] == normals[pick]) fam.push_back(i);
        else del_eqs.push_back(clean[i]);
    }
    int64_t ans = eval_aff_excl(d, del_eqs);

    int piv = -1, best_deg = static_cast<int>(del_eqs.size()) + 1;
    for (int c = 0; c < d; ++c) {
        if (clean[pick].a[c] == 0) continue;
        int deg = 0;
        for (const auto& eq : del_eqs) if (eq.a[c] != 0) ++deg;
        if (deg < best_deg) { best_deg = deg; piv = c; }
    }
    for (int idx : fam) {
        vector<AffEq> res_eqs;
        res_eqs.reserve(del_eqs.size());
        for (const auto& eq : del_eqs) res_eqs.push_back(restrict_aff(eq, clean[idx], piv));
        ans -= eval_aff_excl(d - 1, std::move(res_eqs));
    }

    if (g_aff_cache.size() < 200000) g_aff_cache.emplace(std::move(key), ans);
    return ans;
}

Law eval_affine_arrangement(int d, vector<AffEq> excl, vector<AffEq> cnt, int s0) {
    vector<AffEq> excl_c;
    for (auto eq : excl) {
        int st = normalize_aff(eq);
        if (st == 0) return {};
        if (st == 1) excl_c.push_back(eq);
    }
    sort(excl_c.begin(), excl_c.end());
    excl_c.erase(unique(excl_c.begin(), excl_c.end()), excl_c.end());

    vector<AffEq> cnt_c;
    for (auto eq : cnt) {
        int st = normalize_aff(eq);
        if (st == 0) { --s0; continue; }
        if (st == -1) continue;
        if (binary_search(excl_c.begin(), excl_c.end(), eq)) continue;
        cnt_c.push_back(eq);
    }

    if (cnt_c.empty()) {
        int64_t chi = eval_aff_excl(d, excl_c);
        if (chi == 0) return {};
        return {{s0, chi}};
    }

    AffEq H = cnt_c.back();
    cnt_c.pop_back();

    int piv = -1, best_deg = static_cast<int>(excl_c.size()) + 1;
    for (int c = 0; c < d; ++c) {
        if (H.a[c] == 0) continue;
        int deg = 0;
        for (const auto& eq : excl_c) if (eq.a[c] != 0) ++deg;
        if (deg < best_deg) { best_deg = deg; piv = c; }
    }

    Law res = eval_affine_arrangement(d, excl_c, cnt_c, s0);

    vector<AffEq> excl_r, cnt_r;
    excl_r.reserve(excl_c.size());
    cnt_r.reserve(cnt_c.size());
    for (const auto& eq : excl_c) excl_r.push_back(restrict_aff(eq, H, piv));
    for (const auto& eq : cnt_c) cnt_r.push_back(restrict_aff(eq, H, piv));

    Law res_r = eval_affine_arrangement(d - 1, std::move(excl_r), std::move(cnt_r), s0);
    for (auto [s, c] : res_r) {
        res[s - 1] += c;
        res[s] -= c;
    }
    clean_law(res);
    return res;
}

AffEq make_aff(int d, const vector<pair<int, int64_t>>& terms, int64_t rhs) {
    AffEq eq;
    eq.d = d;
    for (auto [i, c] : terms) eq.a[i] = add_mod(eq.a[i], norm_mod(c));
    eq.a[d] = norm_mod(rhs);
    return eq;
}

// Direct brute-force Lemma 7.1 self-check of both engines on small arrangements
bool verify_engines_against_bruteforce() {
    // 1. Toric test (n=3): excl = {x0=1, x1=x2}, cnt = {x1=1, x2=1, x0*x1=1, x0*x2=1}, s0=2
    //    (Proposition 8.5(2) biseparable integral)
    {
        vector<vector<int>> ex = {{1, 0, 0}, {0, 1, -1}};
        vector<vector<int>> cn = {{0, 1, 0}, {0, 0, 1}, {1, 1, 0}, {1, 0, 1}};
        Law fast = eval_toric_arrangement(3, ex, cn, 2);
        // Direct Lemma 7.1 sum over all 2^6 subsets K
        vector<vector<int>> all = ex;
        all.insert(all.end(), cn.begin(), cn.end());
        Law brute;
        for (int mask = 0; mask < (1 << 6); ++mask) {
            vector<vector<int>> rows;
            int n_ex = 0, n_cn = 0;
            for (int j = 0; j < 6; ++j) {
                if ((mask >> j) & 1) {
                    rows.push_back(all[j]);
                    if (j < 2) ++n_ex; else ++n_cn;
                }
            }
            // Compute chi(V(K)) = |Hom(Z^3 / rowspace, C*)| if rank=3 else 0
            // Using Hermite/SNF over Z on 3 columns via brute force over (Z/12Z)^3 (det <= 4)
            // First check rank mod MOD
            RREF rk(3);
            for (const auto& r : rows) {
                Vec8 v{};
                for (int i = 0; i < 3; ++i) v[i] = norm_mod(r[i]);
                rk.add(v);
            }
            if (rk.rank < 3) continue;
            int64_t pts = 0;
            for (int a = 0; a < 12; ++a)
                for (int b = 0; b < 12; ++b)
                    for (int c = 0; c < 12; ++c) {
                        bool ok = true;
                        for (const auto& r : rows) {
                            if ((r[0] * a + r[1] * b + r[2] * c) % 12 != 0) { ok = false; break; }
                        }
                        if (ok) ++pts;
                    }
            int64_t sign_ex = (n_ex & 1) ? -1 : 1;
            // Multiply by (z^{-1} - 1)^{n_cn}
            for (int k = 0; k <= n_cn; ++k) {
                int64_t binom = 1;
                for (int t = 0; t < k; ++t) binom = binom * (n_cn - t) / (t + 1);
                int64_t sgn = ((n_cn - k) & 1) ? -1 : 1;
                brute[2 - k] += pts * sign_ex * sgn * binom;
            }
        }
        clean_law(brute);
        if (!(fast == brute)) return false;
    }

    // 2. Affine test (d=3): excl = {x=0, x=1, y=0, z=0, y=z}, cnt = {x+y+z=1, x+2y-z=0}, s0=5
    {
        vector<AffEq> ex = {
            make_aff(3, {{0, 1}}, 0), make_aff(3, {{0, 1}}, 1),
            make_aff(3, {{1, 1}}, 0), make_aff(3, {{2, 1}}, 0),
            make_aff(3, {{1, 1}, {2, -1}}, 0)
        };
        vector<AffEq> cn = {
            make_aff(3, {{0, 1}, {1, 1}, {2, 1}}, 1),
            make_aff(3, {{0, 1}, {1, 2}, {2, -1}}, 0)
        };
        Law fast = eval_affine_arrangement(3, ex, cn, 5);
        vector<AffEq> all = ex;
        all.insert(all.end(), cn.begin(), cn.end());
        Law brute;
        for (int mask = 0; mask < (1 << 7); ++mask) {
            vector<AffEq> sub;
            int n_ex = 0, n_cn = 0;
            for (int j = 0; j < 7; ++j) {
                if ((mask >> j) & 1) {
                    sub.push_back(all[j]);
                    if (j < 5) ++n_ex; else ++n_cn;
                }
            }
            if (!aff_system_consistent(3, sub)) continue;
            int64_t sign_ex = (n_ex & 1) ? -1 : 1;
            for (int k = 0; k <= n_cn; ++k) {
                int64_t binom = 1;
                for (int t = 0; t < k; ++t) binom = binom * (n_cn - t) / (t + 1);
                int64_t sgn = ((n_cn - k) & 1) ? -1 : 1;
                brute[5 - k] += sign_ex * sgn * binom;
            }
        }
        clean_law(brute);
        if (!(fast == brute)) return false;
    }
    return true;
}

// ============================================================================
// 7. Section 8 Models (Table 2 & Theorem 8.1): K_{2,3}(3, d; 2, 2, 2)
// ============================================================================

enum BState { B_CS = 0, B_ONE = 1, B_ZERO = 2, B_INF = 3 };

struct GHZModelSpec {
    int n_params = 0;
    vector<pair<int, int>> param_excl; // (-1, p) for p=1; (p1, p2) for p1=p2
    array<bool, 3> allow_0{{false, false, false}};
    array<bool, 3> allow_inf{{false, false, false}};
    array<bool, 3> fixed_b0_one{{false, false, false}};
    vector<vector<int>> cs_zeros = {{}, {}, {}}; // -1 means 1; >=0 means param index
    array<int, 3> corner_b_sign{{1, 1, 1}};
    vector<pair<int, int>> corner_param_exp;
    bool symmetric_factors = false;
    int s0_shift = 0;
};

Law eval_ghz_model(const GHZModelSpec& spec) {
    struct FChoice { BState s0, s1; int mult; };
    array<vector<FChoice>, 3> choices;
    for (int i = 0; i < 3; ++i) {
        if (spec.fixed_b0_one[i]) {
            choices[i].push_back({B_ONE, B_CS, 1});
        } else {
            choices[i].push_back({B_CS, B_CS, 1});
            if (spec.allow_0[i]) choices[i].push_back({B_ZERO, B_CS, 2});
            if (spec.allow_inf[i]) choices[i].push_back({B_INF, B_CS, 2});
            if (spec.allow_0[i] && spec.allow_inf[i]) choices[i].push_back({B_ZERO, B_INF, 2});
        }
    }

    Law total;
    for (int i0 = 0; i0 < static_cast<int>(choices[0].size()); ++i0) {
        for (int i1 = (spec.symmetric_factors ? i0 : 0); i1 < static_cast<int>(choices[1].size()); ++i1) {
            for (int i2 = (spec.symmetric_factors ? i1 : 0); i2 < static_cast<int>(choices[2].size()); ++i2) {
                int perm_mult = 1;
                if (spec.symmetric_factors) {
                    if (i0 == i1 && i1 == i2) perm_mult = 1;
                    else if (i0 == i1 || i1 == i2) perm_mult = 3;
                    else perm_mult = 6;
                }
                array<FChoice, 3> ch{{choices[0][i0], choices[1][i1], choices[2][i2]}};
                int mult = perm_mult * ch[0].mult * ch[1].mult * ch[2].mult;

                array<array<BState, 2>, 3> st{};
                array<array<int, 2>, 3> vid{};
                int n = spec.n_params;
                for (int f = 0; f < 3; ++f) {
                    st[f][0] = ch[f].s0;
                    st[f][1] = ch[f].s1;
                    for (int a = 0; a < 2; ++a) {
                        vid[f][a] = (st[f][a] == B_CS) ? n++ : -1;
                    }
                }

                // Lemma 6.2: gamma = 6 - P + L - C
                int P = 0, L = 0, C_spec = 0;
                for (int f = 0; f < 3; ++f)
                    for (int a = 0; a < 2; ++a)
                        if (st[f][a] == B_ZERO || st[f][a] == B_INF) ++P;
                for (int f = 0; f < 3; ++f)
                    for (int g = f + 1; g < 3; ++g)
                        for (int a = 0; a < 2; ++a)
                            for (int b = 0; b < 2; ++b)
                                if ((st[f][a] == B_ZERO && st[g][b] == B_INF) ||
                                    (st[f][a] == B_INF && st[g][b] == B_ZERO)) ++L;

                vector<vector<int>> cnt;
                for (int a0 = 0; a0 < 2; ++a0) {
                    for (int a1 = 0; a1 < 2; ++a1) {
                        for (int a2 = 0; a2 < 2; ++a2) {
                            array<BState, 3> c{{st[0][a0], st[1][a1], st[2][a2]}};
                            bool has0 = false, hasI = false;
                            for (auto s : c) {
                                if (s == B_ZERO) has0 = true;
                                if (s == B_INF) hasI = true;
                            }
                            if (has0 && hasI) { ++C_spec; continue; }
                            if (has0 || hasI) continue;
                            vector<int> vec(n, 0);
                            array<int, 3> idxs{{vid[0][a0], vid[1][a1], vid[2][a2]}};
                            for (int f = 0; f < 3; ++f) {
                                if (idxs[f] >= 0) vec[idxs[f]] += spec.corner_b_sign[f];
                            }
                            for (auto [p, e] : spec.corner_param_exp) vec[p] += e;
                            cnt.push_back(vec);
                        }
                    }
                }

                vector<vector<int>> excl;
                for (auto [p1, p2] : spec.param_excl) {
                    vector<int> vec(n, 0);
                    if (p1 == -1) {
                        vec[p2] = 1;
                    } else {
                        vec[p1] = 1;
                        vec[p2] = -1;
                    }
                    excl.push_back(vec);
                }
                for (int f = 0; f < 3; ++f) {
                    for (int a = 0; a < 2; ++a) {
                        if (st[f][a] == B_CS) {
                            for (int z : spec.cs_zeros[f]) {
                                vector<int> vec(n, 0);
                                vec[vid[f][a]] = 1;
                                if (z >= 0) vec[z] = -1;
                                excl.push_back(vec);
                            }
                        }
                    }
                    if (st[f][0] == B_CS && st[f][1] == B_CS) {
                        vector<int> vec(n, 0);
                        vec[vid[f][0]] = 1;
                        vec[vid[f][1]] = -1;
                        excl.push_back(vec);
                    } else if (st[f][0] == B_ONE && st[f][1] == B_CS) {
                        vector<int> vec(n, 0);
                        vec[vid[f][1]] = 1;
                        excl.push_back(vec);
                    }
                }

                int s0 = 6 - P + L - C_spec + spec.s0_shift;
                Law sub = eval_toric_arrangement(n, excl, cnt, s0);
                add_law(total, sub, mult);
            }
        }
    }
    return total;
}

Law eval_ddd_W() {
    // Proposition 8.3(2): omega != 0, 1; zeros {0, 1, omega} in all 3 factors;
    // finite corner on Z_W iff c1 + c2 + c3 = 1 + omega.
    Law total;
    for (int i0 = 0; i0 <= 1; ++i0) {
        for (int i1 = i0; i1 <= 1; ++i1) {
            for (int i2 = i1; i2 <= 1; ++i2) {
                int perm_mult = (i0 == i1 && i1 == i2) ? 1 : 3;
                array<int, 3> ch{{i0, i1, i2}};
                int mult = perm_mult * (ch[0] ? 2 : 1) * (ch[1] ? 2 : 1) * (ch[2] ? 2 : 1);

                int n = 1; // var 0 is omega
                array<array<bool, 2>, 3> is_inf{};
                array<array<int, 2>, 3> vid{};
                for (int f = 0; f < 3; ++f) {
                    is_inf[f][0] = (ch[f] == 1);
                    is_inf[f][1] = false;
                    for (int a = 0; a < 2; ++a) vid[f][a] = is_inf[f][a] ? -1 : n++;
                }

                int P = ch[0] + ch[1] + ch[2];
                int L = P * (P - 1) / 2;
                int C_spec = 0;
                vector<AffEq> cnt;
                for (int a0 = 0; a0 < 2; ++a0) {
                    for (int a1 = 0; a1 < 2; ++a1) {
                        for (int a2 = 0; a2 < 2; ++a2) {
                            int infs = static_cast<int>(is_inf[0][a0])
                                     + static_cast<int>(is_inf[1][a1])
                                     + static_cast<int>(is_inf[2][a2]);
                            if (infs >= 2) { ++C_spec; continue; }
                            if (infs == 1) continue;
                            cnt.push_back(make_aff(n, {
                                {vid[0][a0], 1}, {vid[1][a1], 1}, {vid[2][a2], 1}, {0, -1}
                            }, 1));
                        }
                    }
                }

                vector<AffEq> excl;
                excl.push_back(make_aff(n, {{0, 1}}, 0));
                excl.push_back(make_aff(n, {{0, 1}}, 1));
                for (int f = 0; f < 3; ++f) {
                    for (int a = 0; a < 2; ++a) {
                        if (!is_inf[f][a]) {
                            int v = vid[f][a];
                            excl.push_back(make_aff(n, {{v, 1}}, 0));
                            excl.push_back(make_aff(n, {{v, 1}}, 1));
                            excl.push_back(make_aff(n, {{v, 1}, {0, -1}}, 0));
                        }
                    }
                    if (!is_inf[f][0] && !is_inf[f][1]) {
                        excl.push_back(make_aff(n, {{vid[f][0], 1}, {vid[f][1], -1}}, 0));
                    }
                }
                int s0 = 5 - P + L - C_spec;
                Law sub = eval_affine_arrangement(n, excl, cnt, s0);
                add_law(total, sub, mult);
            }
        }
    }
    return total;
}

Law eval_p12dd_W() {
    // Proposition 8.4(2): zeros {inf, 1} in factor 1, {0, -1, inf} in factors 2 and 3.
    int n = 6;
    vector<AffEq> excl;
    excl.push_back(make_aff(n, {{0, 1}}, 1));
    excl.push_back(make_aff(n, {{1, 1}}, 1));
    excl.push_back(make_aff(n, {{0, 1}, {1, -1}}, 0));
    for (int f = 1; f <= 2; ++f) {
        int u = 2 * f, v = 2 * f + 1;
        excl.push_back(make_aff(n, {{u, 1}}, 0));
        excl.push_back(make_aff(n, {{u, 1}}, -1));
        excl.push_back(make_aff(n, {{v, 1}}, 0));
        excl.push_back(make_aff(n, {{v, 1}}, -1));
        excl.push_back(make_aff(n, {{u, 1}, {v, -1}}, 0));
    }
    vector<AffEq> cnt;
    for (int a0 = 0; a0 < 2; ++a0)
        for (int a1 = 0; a1 < 2; ++a1)
            for (int a2 = 0; a2 < 2; ++a2)
                cnt.push_back(make_aff(n, {{a0, 1}, {2 + a1, 1}, {4 + a2, 1}}, 0));
    return eval_affine_arrangement(n, excl, cnt, 5);
}

Law eval_p12p13p23_W() {
    // Proposition 8.5(5): zeros {inf, 0} in every factor; gauge b1 = 1; P = L = 0, s0 = 5.
    int n = 5;
    vector<AffEq> excl;
    excl.push_back(make_aff(n, {{0, 1}}, 0));
    excl.push_back(make_aff(n, {{0, 1}}, 1));
    excl.push_back(make_aff(n, {{1, 1}}, 0));
    excl.push_back(make_aff(n, {{2, 1}}, 0));
    excl.push_back(make_aff(n, {{1, 1}, {2, -1}}, 0));
    excl.push_back(make_aff(n, {{3, 1}}, 0));
    excl.push_back(make_aff(n, {{4, 1}}, 0));
    excl.push_back(make_aff(n, {{3, 1}, {4, -1}}, 0));
    vector<AffEq> cnt;
    for (int a0 = 0; a0 < 2; ++a0) {
        for (int a1 = 0; a1 < 2; ++a1) {
            for (int a2 = 0; a2 < 2; ++a2) {
                if (a0 == 0) {
                    cnt.push_back(make_aff(n, {{1 + a1, 1}, {3 + a2, 1}}, -1));
                } else {
                    cnt.push_back(make_aff(n, {{0, 1}, {1 + a1, 1}, {3 + a2, 1}}, 0));
                }
            }
        }
    }
    return eval_affine_arrangement(n, excl, cnt, 5);
}

// ============================================================================
// 8. Section 9: Exact Z[u] polynomials, resultants, Lagrange interpolation, & K_4
// ============================================================================

struct Poly {
    vector<__int128> c; // c[i] is coeff of u^i
    void trim() {
        while (!c.empty() && c.back() == 0) c.pop_back();
    }
    bool is_zero() const { return c.empty(); }
    int deg() const { return static_cast<int>(c.size()) - 1; }
    static Poly constant(__int128 v) {
        Poly p;
        if (v != 0) p.c = {v};
        return p;
    }
    static Poly monomial(int d, __int128 v = 1) {
        Poly p;
        if (v != 0) { p.c.assign(d + 1, 0); p.c[d] = v; }
        return p;
    }
    Poly& operator+=(const Poly& o) {
        if (o.c.size() > c.size()) c.resize(o.c.size(), 0);
        for (size_t i = 0; i < o.c.size(); ++i) c[i] += o.c[i];
        trim();
        return *this;
    }
    Poly& operator-=(const Poly& o) {
        if (o.c.size() > c.size()) c.resize(o.c.size(), 0);
        for (size_t i = 0; i < o.c.size(); ++i) c[i] -= o.c[i];
        trim();
        return *this;
    }
    Poly operator+(const Poly& o) const { Poly r = *this; r += o; return r; }
    Poly operator-(const Poly& o) const { Poly r = *this; r -= o; return r; }
    Poly operator*(const Poly& o) const {
        if (is_zero() || o.is_zero()) return {};
        Poly r;
        r.c.assign(c.size() + o.c.size() - 1, 0);
        for (size_t i = 0; i < c.size(); ++i)
            for (size_t j = 0; j < o.c.size(); ++j)
                r.c[i + j] += c[i] * o.c[j];
        r.trim();
        return r;
    }
    bool operator==(const Poly& o) const { return c == o.c; }
};

bool try_div_linear(Poly& P, __int128 a, __int128 b) {
    int d = P.deg();
    if (d < 1) return false;
    vector<__int128> q(d, 0), rem = P.c;
    for (int i = d; i >= 1; --i) {
        if (rem[i] % a != 0) return false;
        __int128 qi = rem[i] / a;
        q[i - 1] = qi;
        rem[i] = 0;
        rem[i - 1] -= qi * b;
    }
    if (rem[0] != 0) return false;
    P.c = q;
    P.trim();
    return true;
}

bool only_allowed_u_roots(Poly P, array<int, 5>& mults) {
    if (P.is_zero()) return false;
    const vector<pair<__int128, __int128>> factors = {{1, 0}, {1, -1}, {1, 1}, {1, -2}, {2, -1}};
    mults = {{0, 0, 0, 0, 0}};
    for (int i = 0; i < 5; ++i) {
        while (try_div_linear(P, factors[i].first, factors[i].second)) {
            ++mults[i];
        }
    }
    return P.deg() == 0 && !P.is_zero();
}

using PolyEta = vector<Poly>;

void trim_eta(PolyEta& P) {
    while (!P.empty() && P.back().is_zero()) P.pop_back();
}
PolyEta sub_eta(const PolyEta& A, const PolyEta& B) {
    PolyEta R(max(A.size(), B.size()));
    for (size_t i = 0; i < A.size(); ++i) R[i] += A[i];
    for (size_t i = 0; i < B.size(); ++i) R[i] -= B[i];
    trim_eta(R);
    return R;
}
PolyEta mul_eta(const PolyEta& A, const PolyEta& B) {
    if (A.empty() || B.empty()) return {};
    PolyEta R(A.size() + B.size() - 1);
    for (size_t i = 0; i < A.size(); ++i)
        for (size_t j = 0; j < B.size(); ++j)
            R[i + j] += A[i] * B[j];
    trim_eta(R);
    return R;
}
PolyEta deriv_eta(const PolyEta& A) {
    if (A.size() <= 1) return {};
    PolyEta R(A.size() - 1);
    for (size_t i = 1; i < A.size(); ++i) R[i - 1] = A[i] * Poly::constant(static_cast<__int128>(i));
    trim_eta(R);
    return R;
}

Poly det_poly_matrix(const vector<vector<Poly>>& M) {
    int m = static_cast<int>(M.size());
    assert(m <= 8);
    vector<Poly> dp(1 << m);
    dp[0] = Poly::constant(1);
    for (int mask = 0; mask < (1 << m); ++mask) {
        if (dp[mask].is_zero()) continue;
        int row = __builtin_popcount(mask);
        if (row == m) continue;
        for (int col = 0; col < m; ++col) {
            if ((mask >> col) & 1) continue;
            if (M[row][col].is_zero()) continue;
            int inv = __builtin_popcount(mask >> (col + 1));
            Poly term = dp[mask] * M[row][col];
            if (inv & 1) dp[mask | (1 << col)] -= term;
            else         dp[mask | (1 << col)] += term;
        }
    }
    return dp[(1 << m) - 1];
}

Poly sylvester_resultant(const PolyEta& P, const PolyEta& Q) {
    int dP = static_cast<int>(P.size()) - 1;
    int dQ = static_cast<int>(Q.size()) - 1;
    assert(dP >= 0 && dQ >= 0);
    if (dP == 0 && dQ == 0) return Poly::constant(1);
    int m = dP + dQ;
    vector<vector<Poly>> M(m, vector<Poly>(m));
    for (int i = 0; i < dQ; ++i)
        for (int j = 0; j <= dP; ++j) M[i][i + j] = P[dP - j];
    for (int i = 0; i < dP; ++i)
        for (int j = 0; j <= dQ; ++j) M[dQ + i][i + j] = Q[dQ - j];
    return det_poly_matrix(M);
}

struct Poly3 {
    map<tuple<int, int, int>, __int128> t;
    void trim() {
        for (auto it = t.begin(); it != t.end(); )
            if (it->second == 0) it = t.erase(it); else ++it;
    }
    Poly3 operator+(const Poly3& o) const {
        Poly3 r = *this;
        for (const auto& [k, v] : o.t) r.t[k] += v;
        r.trim();
        return r;
    }
    Poly3 operator-(const Poly3& o) const {
        Poly3 r = *this;
        for (const auto& [k, v] : o.t) r.t[k] -= v;
        r.trim();
        return r;
    }
    Poly3 operator*(const Poly3& o) const {
        Poly3 r;
        for (const auto& [k1, v1] : t) {
            auto [a1, b1, c1] = k1;
            for (const auto& [k2, v2] : o.t) {
                auto [a2, b2, c2] = k2;
                r.t[{a1 + a2, b1 + b2, c1 + c2}] += v1 * v2;
            }
        }
        r.trim();
        return r;
    }
    bool operator==(const Poly3& o) const { return t == o.t; }
};

Poly3 mono3(int du, int dx, int dz, __int128 coeff = 1) {
    Poly3 p;
    if (coeff != 0) p.t[{du, dx, dz}] = coeff;
    return p;
}

bool check_singular_fibers_all_charts(const array<array<Poly, 3>, 3>& F_coeff, string& diag) {
    ostringstream oss;
    for (int chart = 0; chart < 4; ++chart) {
        bool flip_x = (chart & 2) != 0;
        bool flip_z = (chart & 1) != 0;
        PolyEta A(3), B(3), C(3);
        for (int i = 0; i <= 2; ++i) {
            for (int j = 0; j <= 2; ++j) {
                int ii = flip_x ? (2 - i) : i;
                int jj = flip_z ? (2 - j) : j;
                if (ii == 2) A[jj] += F_coeff[i][j];
                else if (ii == 1) B[jj] += F_coeff[i][j];
                else C[jj] += F_coeff[i][j];
            }
        }
        trim_eta(A); trim_eta(B); trim_eta(C);
        if (A.empty()) return false;

        array<int, 5> mults{};
        if (!only_allowed_u_roots(A.back(), mults)) return false;
        Poly R_AB = sylvester_resultant(A, B);
        if (!only_allowed_u_roots(R_AB, mults)) return false;

        PolyEta B2 = mul_eta(B, B);
        PolyEta AC = mul_eta(A, C);
        for (auto& p : AC) p = p * Poly::constant(4);
        PolyEta Delta = sub_eta(B2, AC);
        if (Delta.size() < 2) return false;
        if (!only_allowed_u_roots(Delta.back(), mults)) return false;
        PolyEta dDelta = deriv_eta(Delta);
        Poly R_sing = sylvester_resultant(Delta, dDelta);
        if (!only_allowed_u_roots(R_sing, mults)) return false;
        if (chart == 0) {
            oss << "chart0_Res_mults(u,u-1,u+1,u-2,2u-1)=("
                << mults[0] << "," << mults[1] << "," << mults[2] << ","
                << mults[3] << "," << mults[4] << ")";
        }
    }
    diag = oss.str();
    return true;
}

inline int64_t mod_p(int64_t x, int64_t p) { x %= p; return x < 0 ? x + p : x; }
int64_t pow_p(int64_t a, int64_t e, int64_t p) {
    int64_t r = 1; a = mod_p(a, p);
    while (e > 0) { if (e & 1) r = (r * a) % p; a = (a * a) % p; e >>= 1; }
    return r;
}
int legendre(int64_t a, int64_t p) {
    a = mod_p(a, p);
    if (a == 0) return 0;
    int64_t r = pow_p(a, (p - 1) / 2, p);
    return (r == 1) ? 1 : -1;
}

// Exact rational Lagrange interpolation at x = 1 from (xs, ys), also verifying deg <= max_deg
bool lagrange_at_one(const vector<int64_t>& xs, const vector<int64_t>& ys,
                     int max_deg, int64_t& val_out) {
    int m = static_cast<int>(xs.size());
    assert(m == static_cast<int>(ys.size()) && m >= 2);
    vector<__int128> dens(m, 1);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) {
            if (i != j) dens[i] *= (xs[i] - xs[j]);
        }
    }
    auto gcd128 = [](__int128 a, __int128 b) {
        a = i128_abs(a); b = i128_abs(b);
        while (b != 0) { __int128 t = a % b; a = b; b = t; }
        return a;
    };
    __int128 L = 1;
    for (int i = 0; i < m; ++i) {
        __int128 ad = i128_abs(dens[i]);
        L = (L / gcd128(L, ad)) * ad;
    }
    // Check leading (m-1)-th degree coefficient vanishes if max_deg < m - 1
    if (max_deg < m - 1) {
        __int128 lead_num = 0;
        for (int i = 0; i < m; ++i) {
            lead_num += static_cast<__int128>(ys[i]) * (L / dens[i]);
        }
        if (lead_num != 0) return false;
    }
    __int128 num = 0;
    for (int i = 0; i < m; ++i) {
        __int128 prod_num = 1;
        for (int j = 0; j < m; ++j) {
            if (i != j) prod_num *= (1 - xs[j]);
        }
        num += static_cast<__int128>(ys[i]) * prod_num * (L / dens[i]);
    }
    if (num % L != 0) return false;
    val_out = static_cast<int64_t>(num / L);
    return true;
}

struct K4DerivedChi {
    int64_t e2_B = 0, e2_T = 0, e2_G = 0;
    int64_t BBB = 0, BBT = 0, BTT = 0, BBG = 0, BTG = 0, BGG = 0;
    int64_t TGG1 = 0, GGG1 = 0;
    int64_t TTT0 = 0, TTG0 = 0, TGG0 = 0, GGG0 = 0;
};

bool verify_k4_and_derive_chi(K4DerivedChi& out, string& k4_summary, bool& k4_neg_ctrl_rejected) {
    // 1. Symbolic clearing-denominator identities in Lemma 9.6
    Poly3 one = mono3(0, 0, 0, 1);
    Poly3 P1 = one + mono3(2, 1, 0, 1);
    Poly3 P2 = one + mono3(2, 0, 1, 1);
    Poly3 P3 = one + mono3(1, 1, 1, 1);
    Poly3 Q1 = one + mono3(0, 1, 0, 1);
    Poly3 Q2 = one + mono3(0, 0, 1, 1);
    Poly3 Q3 = one + mono3(3, 1, 1, 1);
    Poly3 U = mono3(1, 0, 0, 1);

    Poly3 LHS_minus = P1 * P2 * P3 - U * Q1 * Q2 * Q3;
    Poly3 RHS_minus = (U - one) * (mono3(1, 1, 0, 1) - one) * (mono3(1, 0, 1, 1) - one) * (mono3(2, 1, 1, 1) - one);
    if (!(LHS_minus == RHS_minus)) return false;

    Poly3 F_u = mono3(4, 2, 2, 1) + mono3(3, 2, 1, 1) + mono3(3, 1, 2, 1)
              + mono3(3, 1, 1, 2) + mono3(2, 1, 1, -2) + mono3(1, 1, 1, 2)
              + mono3(1, 1, 0, 1) + mono3(1, 0, 1, 1) + one;
    Poly3 LHS_plus = P1 * P2 * P3 + U * Q1 * Q2 * Q3;
    if (!(LHS_plus == (U + one) * F_u)) return false;

    Poly3 F_swap;
    for (const auto& [k, v] : F_u.t) {
        auto [du, dx, dz] = k;
        F_swap.t[{du, dz, dx}] = v;
    }
    if (!(F_u == F_swap)) return false;

    // 2. Verify all 12 removed points on bar(E)_u via exact bihomogeneous restrictions
    array<array<Poly, 3>, 3> F_coeff{};
    for (const auto& [k, v] : F_u.t) {
        auto [du, dx, dz] = k;
        F_coeff[dx][dz] += Poly::monomial(du, v);
    }
    auto eval_at_x = [&](Poly x0, Poly x1) -> PolyEta {
        PolyEta res(3);
        array<Poly, 3> xp{{x0 * x0, x0 * x1, x1 * x1}};
        for (int i = 0; i <= 2; ++i)
            for (int j = 0; j <= 2; ++j)
                res[j] += F_coeff[i][j] * xp[i];
        return res;
    };
    auto lin_z = [&](Poly c0, Poly c1) -> PolyEta { return {c0, c1}; };
    Poly Pu = Poly::monomial(1, 1), P1u = Poly::constant(1), Pu2 = Poly::monomial(2, 1);
    Poly m1 = Poly::constant(-1);

    auto check_eq_upto_unit = [&](PolyEta got, PolyEta expected) -> bool {
        trim_eta(got); trim_eta(expected);
        if (got.size() != expected.size() || got.empty()) return false;
        for (size_t i = 0; i < got.size(); ++i) {
            if (!(got[i] * expected.back() == expected[i] * got.back())) return false;
        }
        array<int, 5> mults{};
        if (!only_allowed_u_roots(got.back(), mults) || mults[3] || mults[4]) return false;
        if (!only_allowed_u_roots(expected.back(), mults) || mults[3] || mults[4]) return false;
        return true;
    };
    if (!check_eq_upto_unit(eval_at_x(P1u, m1), mul_eta(lin_z(m1, Pu), lin_z(P1u, Pu2)))) return false;
    if (!check_eq_upto_unit(eval_at_x(Pu2, m1), mul_eta(lin_z(P1u, P1u), lin_z(m1, Pu)))) return false;
    if (!check_eq_upto_unit(eval_at_x(Pu, P1u), mul_eta(lin_z(P1u, P1u), lin_z(P1u, Pu2)))) return false;
    if (!check_eq_upto_unit(eval_at_x(Pu, m1), mul_eta(lin_z(Poly(), P1u), lin_z(P1u, Poly())))) return false;
    if (!check_eq_upto_unit(eval_at_x(P1u, Poly()), mul_eta(lin_z(P1u, Poly()), lin_z(P1u, Pu)))) return false;
    if (!check_eq_upto_unit(eval_at_x(Poly(), P1u), mul_eta(lin_z(Poly(), P1u), lin_z(P1u, Pu)))) return false;

    auto eval_at_xz = [&](Poly r_num, Poly r_den) -> PolyEta {
        PolyEta res(5);
        for (int i = 0; i <= 2; ++i) {
            for (int j = 0; j <= 2; ++j) {
                Poly p = F_coeff[i][j];
                for (int t = 0; t < j; ++t) p = p * r_num;
                for (int t = 0; t < 2 - j; ++t) p = p * r_den;
                res[i + 2 - j] += p;
            }
        }
        return res;
    };
    PolyEta x0x1 = {Poly(), P1u, Poly()};
    if (!check_eq_upto_unit(eval_at_xz(m1, Pu), mul_eta(x0x1, mul_eta(lin_z(m1, Pu), lin_z(P1u, P1u))))) return false;
    if (!check_eq_upto_unit(eval_at_xz(m1, Poly::monomial(3, 1)), mul_eta(x0x1, mul_eta(lin_z(P1u, Pu2), lin_z(m1, Pu))))) return false;
    if (!check_eq_upto_unit(eval_at_xz(P1u, Pu2), mul_eta(x0x1, mul_eta(lin_z(P1u, Pu2), lin_z(P1u, P1u))))) return false;
    if (!check_eq_upto_unit(eval_at_xz(m1, Pu2), mul_eta(x0x1, x0x1))) return false;

    // 3. Exact singular-fiber elimination in all 4 affine charts of P^1 x P^1
    string sing_diag;
    if (!check_singular_fibers_all_charts(F_coeff, sing_diag)) return false;

    // Negative control on Lemma 9.6: perturb coeff of u*x*z in F_u from 2 to 3
    auto F_corrupt = F_coeff;
    F_corrupt[1][1] += Poly::monomial(1, 1);
    string dummy_diag;
    k4_neg_ctrl_rejected = !check_singular_fibers_all_charts(F_corrupt, dummy_diag);

    // 4. Verify special-fiber factorizations at u=2 and u=1/2 (each yields chi(bar E_u) = 2+2-2 = 2)
    auto eval_Fu_at_rat = [&](__int128 num, __int128 den) -> Poly3 {
        Poly3 R;
        for (const auto& [k, v] : F_u.t) {
            auto [du, dx, dz] = k;
            __int128 c = v;
            for (int t = 0; t < du; ++t) c *= num;
            for (int t = 0; t < 4 - du; ++t) c *= den;
            R.t[{0, dx, dz}] += c;
        }
        R.trim();
        return R;
    };
    Poly3 F2_got = eval_Fu_at_rat(2, 1);
    Poly3 F2_exp = (mono3(0, 1, 1, 4) + mono3(0, 1, 0, 2) + one)
                 * (mono3(0, 1, 1, 4) + mono3(0, 0, 1, 2) + one);
    if (!(F2_got == F2_exp)) return false;

    Poly3 Fhalf_got = eval_Fu_at_rat(1, 2);
    Poly3 Fhalf_exp = (mono3(0, 1, 1, 1) + mono3(0, 1, 0, 2) + mono3(0, 0, 0, 4))
                    * (mono3(0, 1, 1, 1) + mono3(0, 0, 1, 2) + mono3(0, 0, 0, 4));
    if (!(Fhalf_got == Fhalf_exp)) return false;

    // Exact chi(TTT_0) from the proved fibration: base C*\{+-1} has chi = -2,
    // smooth fibers have chi(bar E_u) - 12 = -12, two singular fibers u=2,1/2 jump by +2 each.
    out.TTT0 = (-12) * (-2) + 2 + 2;

    // 5. Verify involution kappa(x) = -((c+1)x + 2) / (2cx + c + 1) satisfies y(kappa(x)) = -y(x)
    Poly3 c_var = mono3(1, 0, 0, 1);
    Poly3 x_var = mono3(0, 1, 0, 1);
    Poly3 num_k = mono3(0, 0, 0, -1) * ((c_var + one) * x_var + mono3(0, 0, 0, 2));
    Poly3 den_k = mono3(1, 1, 0, 2) + c_var + one;
    Poly3 kappa_chk = (num_k + den_k) * (one + c_var * x_var) + (one + x_var) * (den_k + c_var * num_k);
    if (!kappa_chk.t.empty()) return false;

    // 6. Direct brute-force F_p enumeration of all conic translates for p in {7,11,13,17,19,23}
    auto compute_ap_E = [&](int64_t p) -> int64_t {
        int64_t pts = 0;
        for (int64_t x = 0; x < p; ++x) {
            int64_t rhs = (x * x % p * x + 1) % p;
            pts += 1 + legendre(rhs, p);
        }
        return p - pts;
    };

    const vector<int64_t> small_primes = {7, 11, 13, 17, 19, 23};
    int np = static_cast<int>(small_primes.size());
    vector<int64_t> y_e2B(np), y_e2T(np), y_e2G(np);
    vector<int64_t> y_BBB(np), y_BBT(np), y_BTT(np), y_BBG(np), y_BTG(np), y_BGG(np);
    vector<int64_t> y_TGG1(np), y_GGG1(np), y_M(np), y_Tinc(np), y_tot(np);

    for (int pi = 0; pi < np; ++pi) {
        int64_t p = small_primes[pi];
        int64_t m = p - 1;
        vector<int64_t> inv(p, 0);
        for (int64_t a = 1; a < p; ++a) inv[a] = pow_p(a, p - 2, p);

        array<int64_t, 14> cnt{};
        int64_t e2_B = 0, e2_T = 0, e2_G = 0;
        int64_t cnt_M = 0, cnt_Tinc = 0, cnt_tot = 0;

        for (int64_t c = 2; c < p; ++c) {
            int sz = static_cast<int>(m * m);
            vector<uint8_t> htype(sz, 0);
            vector<int64_t> QA(sz, 0), QB(sz, 0), QC(sz, 0);
            for (int64_t a = 1; a < p; ++a) {
                for (int64_t b = 1; b < p; ++b) {
                    int id = static_cast<int>((a - 1) * m + (b - 1));
                    if (a == 1 && b == 1) { htype[id] = 0; continue; }
                    if (a == 1 || b == 1) { htype[id] = 1; ++e2_B; continue; }
                    int64_t A = mod_p(c * (1 - b), p);
                    int64_t B = mod_p(c + a - b * (a * c + 1), p);
                    int64_t C = mod_p(a * (1 - b), p);
                    QA[id] = A; QB[id] = B; QC[id] = C;
                    int64_t disc = mod_p(B * B - 4 * A * C, p);
                    if (disc == 0) { htype[id] = 2; ++e2_T; }
                    else           { htype[id] = 3; ++e2_G; }
                }
            }

            for (int64_t a1 = 1; a1 < p; ++a1) {
                for (int64_t b1 = 1; b1 < p; ++b1) {
                    int id1 = static_cast<int>((a1 - 1) * m + (b1 - 1));
                    uint8_t t1 = htype[id1];
                    if (t1 == 0) continue;
                    int64_t ia1 = inv[a1], ib1 = inv[b1];
                    int64_t A1 = QA[id1], B1 = QB[id1], C1 = QC[id1];
                    for (int64_t a2 = 1; a2 < p; ++a2) {
                        int64_t a12 = (a2 * ia1) % p;
                        for (int64_t b2 = 1; b2 < p; ++b2) {
                            int id2 = static_cast<int>((a2 - 1) * m + (b2 - 1));
                            if (id2 == 0 || id2 == id1) continue;
                            ++cnt_tot;
                            uint8_t t2 = htype[id2];
                            int64_t b12 = (b2 * ib1) % p;
                            int id12 = static_cast<int>((a12 - 1) * m + (b12 - 1));
                            uint8_t t3 = htype[id12];

                            if (t1 == 2 && t2 == 2) ++cnt_M;
                            int nT = (t1 == 2) + (t2 == 2) + (t3 == 2);
                            cnt_Tinc += nT;
                            int nB = (t1 == 1) + (t2 == 1) + (t3 == 1);
                            if (nB == 3) { ++cnt[0]; continue; }
                            if (nB == 2) { ++cnt[nT == 1 ? 1 : 3]; continue; }
                            if (nB == 1) { ++cnt[nT == 2 ? 2 : (nT == 1 ? 4 : 5)]; continue; }

                            int64_t A2 = QA[id2], B2 = QB[id2], C2 = QC[id2];
                            int64_t dAC = mod_p(A1 * C2 - A2 * C1, p);
                            int64_t dAB = mod_p(A1 * B2 - A2 * B1, p);
                            int64_t dBC = mod_p(B1 * C2 - B2 * C1, p);
                            bool triple = (mod_p(dAC * dAC - dAB * dBC, p) == 0);
                            if (nT == 3) ++cnt[triple ? 12 : 6];
                            else if (nT == 2) ++cnt[triple ? 13 : 7];
                            else if (nT == 1) ++cnt[triple ? 8 : 9];
                            else ++cnt[triple ? 10 : 11];
                        }
                    }
                }
            }
        }

        // TTT_1 and TTG_1 must be empty
        if (cnt[12] != 0 || cnt[13] != 0) return false;

        // Cross-check TTT_0 against CM-curve formula on brute-force counts
        int64_t ap = compute_ap_E(p);
        int64_t chi3 = legendre(-3, p);
        int64_t exp_TTT0 = p * p - 12 * p + 36 + chi3 + ap * ap - (1 + chi3) * p;
        if (cnt[6] != exp_TTT0) return false;

        y_e2B[pi] = e2_B; y_e2T[pi] = e2_T; y_e2G[pi] = e2_G;
        y_BBB[pi] = cnt[0]; y_BBT[pi] = cnt[1]; y_BTT[pi] = cnt[2];
        y_BBG[pi] = cnt[3]; y_BTG[pi] = cnt[4]; y_BGG[pi] = cnt[5];
        y_TGG1[pi] = cnt[8]; y_GGG1[pi] = cnt[10];
        y_M[pi] = cnt_M; y_Tinc[pi] = cnt_Tinc; y_tot[pi] = cnt_tot;
    }

    // Recover Euler characteristics of all polynomial strata directly by exact Lagrange interpolation at p=1
    int64_t chi_M = 0, chi_Tinc = 0, chi_tot = 0;
    if (!lagrange_at_one(small_primes, y_e2B, 4, out.e2_B)) return false;
    if (!lagrange_at_one(small_primes, y_e2T, 4, out.e2_T)) return false;
    if (!lagrange_at_one(small_primes, y_e2G, 4, out.e2_G)) return false;
    if (!lagrange_at_one(small_primes, y_BBB, 4, out.BBB)) return false;
    if (!lagrange_at_one(small_primes, y_BBT, 4, out.BBT)) return false;
    if (!lagrange_at_one(small_primes, y_BTT, 4, out.BTT)) return false;
    if (!lagrange_at_one(small_primes, y_BBG, 4, out.BBG)) return false;
    if (!lagrange_at_one(small_primes, y_BTG, 4, out.BTG)) return false;
    if (!lagrange_at_one(small_primes, y_BGG, 4, out.BGG)) return false;
    if (!lagrange_at_one(small_primes, y_TGG1, 4, out.TGG1)) return false;
    if (!lagrange_at_one(small_primes, y_GGG1, 4, out.GGG1)) return false;
    if (!lagrange_at_one(small_primes, y_M, 4, chi_M)) return false;
    if (!lagrange_at_one(small_primes, y_Tinc, 4, chi_Tinc)) return false;
    if (!lagrange_at_one(small_primes, y_tot, 5, chi_tot)) return false;

    // Derive TTG_0, TGG_0, GGG_0 from the interpolated totals and exact chi(TTT_0)
    if (out.BTT % 3 != 0) return false;
    out.TTG0 = 3 * (chi_M - out.BTT / 3 - out.TTT0);
    out.TGG0 = chi_Tinc - (out.BBT + 2 * out.BTT + 3 * out.TTT0 + out.BTG + 2 * out.TTG0 + out.TGG1);
    out.GGG0 = chi_tot - (out.BBB + out.BBT + out.BTT + out.BBG + out.BTG + out.BGG
                        + out.TTT0 + out.TTG0 + out.TGG1 + out.TGG0 + out.GGG1);

    // 7. Verify CM-curve formula for TTT_0 across 17 <= p <= 73 (Remark 9.7)
    const vector<int64_t> cm_primes = {17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73};
    for (int64_t p : cm_primes) {
        vector<int64_t> inv(p, 0);
        for (int64_t a = 1; a < p; ++a) inv[a] = pow_p(a, p - 2, p);
        int64_t got_ttt0 = 0;
        for (int64_t u = 2; u < p - 1; ++u) {
            int64_t u2 = (u * u) % p;
            int64_t u3 = (u2 * u) % p;
            int64_t u4 = (u2 * u2) % p;
            int64_t iu = inv[u], iu2 = inv[u2];
            int64_t m1p = p - 1, miu = p - iu, miu2 = p - iu2;
            auto allowed_x = [&](int64_t x) {
                return x != 0 && x != m1p && x != miu2 && x != iu && x != miu;
            };
            int64_t mid = mod_p(2 * u3 - 2 * u2 + 2 * u, p);
            for (int64_t x = 1; x < p; ++x) {
                if (!allowed_x(x)) continue;
                int64_t x2 = (x * x) % p;
                for (int64_t z = 1; z < p; ++z) {
                    if (!allowed_x(z)) continue;
                    int64_t xz = (x * z) % p;
                    int64_t uxz = (u * xz) % p;
                    if (!allowed_x(uxz)) continue;
                    int64_t z2 = (z * z) % p;
                    int64_t val = (u4 * x2 % p * z2 + u3 * x2 % p * z + u3 * x % p * z2
                                 + mid * xz + u * x + u * z + 1) % p;
                    if (val == 0) ++got_ttt0;
                }
            }
        }
        int64_t ap = compute_ap_E(p);
        int64_t chi3 = legendre(-3, p);
        int64_t exp_ttt0 = p * p - 12 * p + 36 + chi3 + ap * ap - (1 + chi3) * p;
        if (got_ttt0 != exp_ttt0) return false;
    }

    k4_summary = sing_diag + "; F_p 12-strata+Lagrange ok for p in {7..23} & CM-curve ok for 17<=p<=73";
    return true;
}

// ============================================================================
// 9. Main verification driver
// ============================================================================

int main() {
    init_mod_inv();

    bool all_ok = true;
    bool all_neg_rejected = true;

    // ------------------------------------------------------------------------
    // PART 0: Direct brute-force cross-check of toric and affine engines
    // ------------------------------------------------------------------------
    bool engines_ok = verify_engines_against_bruteforce();
    cout << "=== PART 0: Engine Self-Check vs Brute-Force Lemma 7.1 ===\n";
    cout << "  Toric & Affine engines vs brute-force: " << (engines_ok ? "PASS" : "FAIL") << "\n";
    if (!engines_ok) all_ok = false;

    // ------------------------------------------------------------------------
    // PART 1: Section 5 (Table 1) - K_{2,N}(2, d; X_1, ..., X_N)
    // ------------------------------------------------------------------------
    struct Hub2Expected {
        vector<int> X;
        string name;
        Law coeff_ge1;
        array<int64_t, 3> vals_234;
    };
    const vector<Hub2Expected> tab1 = {
        {{2, 2}, "(2,2)", {{1, -11}, {2, 6}}, {{13, 37, 85}}},
        {{2, 3}, "(2,3)", {{1, 37}, {2, -54}, {3, 24}}, {{37, 253, 1117}}},
        {{2, 2, 2}, "(2,2,2)", {{1, 29}, {2, -16}, {3, -16}, {4, 56}, {5, -80}, {6, 38}}, {{85, 1261, 12061}}},
        {{2, 2, 3}, "(2,2,3)", {
            {1, -83}, {2, 108}, {4, -168}, {5, 240}, {6, -78},
            {7, -240}, {8, 612}, {9, -672}, {10, 264}
        }, {{229, 8317, 169069}}},
        {{2, 2, 2, 2}, "(2,2,2,2)", {
            {1, -55}, {2, 28}, {3, 64}, {4, -224}, {5, 320}, {6, -152},
            {10, -2}, {12, 16}, {13, -32}, {14, 352}, {15, -1600},
            {16, 2960}, {17, -2464}, {18, 770}
        }, {{409, 25129, 893833}}}
    };

    int64_t val_C2232 = 0;
    int64_t val_K23_2_3 = 0;
    int64_t val_K24_2_4 = 0;

    cout << "=== PART 1: Table 1 (K_{2,N} with hubs 2 and d) ===\n";
    for (const auto& row : tab1) {
        Law got_full = compute_hub2_law(row.X);
        int64_t sum_w = 0;
        Law got_ge1;
        for (auto [s, c] : got_full) {
            sum_w += c;
            if (s >= 1) got_ge1[s] = c;
        }
        bool ok = (sum_w == 0) && (got_ge1 == row.coeff_ge1);
        for (int d = 2; d <= 4; ++d) {
            if (eval_exp_poly(got_ge1, d) != row.vals_234[d - 2]) ok = false;
        }
        if (eval_exp_poly(got_ge1, 1) != 1) ok = false;
        cout << "  " << row.name << ": " << (ok ? "PASS" : "FAIL")
             << " | sum_w=" << sum_w << " | d=2,3,4: "
             << eval_exp_poly(got_ge1, 2) << "," << eval_exp_poly(got_ge1, 3) << "," << eval_exp_poly(got_ge1, 4) << "\n";
        if (!ok) {
            cout << "    GOT: " << law_to_string(got_ge1) << "\n";
            cout << "    EXP: " << law_to_string(row.coeff_ge1) << "\n";
            all_ok = false;
        }
        if (row.name == "(2,3)") val_C2232 = eval_exp_poly(got_ge1, 2);
        if (row.name == "(2,2,2)") val_K23_2_3 = eval_exp_poly(got_ge1, 3);
        if (row.name == "(2,2,2,2)") val_K24_2_4 = eval_exp_poly(got_ge1, 4);
    }

    // Negative control 1: shifted claim coeff AND corrupted arrangement (dropped product character)
    {
        Law got_222 = compute_hub2_law({2, 2, 2});
        Law got_222_ge1;
        for (auto [s, c] : got_222) if (s >= 1) got_222_ge1[s] = c;
        Law corrupted_claim = tab1[2].coeff_ge1;
        corrupted_claim[2] += 1;
        bool rej1 = !(got_222_ge1 == corrupted_claim);

        Law got_corrupt_arr = compute_hub2_law({2, 2, 2}, 0);
        Law got_corrupt_ge1;
        for (auto [s, c] : got_corrupt_arr) if (s >= 1) got_corrupt_ge1[s] = c;
        bool rej2 = !(got_corrupt_ge1 == tab1[2].coeff_ge1);
        cout << "  NegCtrl1 (Table 1 shifted claim & corrupted arrangement): "
             << ((rej1 && rej2) ? "REJECTED" : "ACCEPTED") << "\n";
        if (!(rej1 && rej2)) all_neg_rejected = false;
    }

    // ------------------------------------------------------------------------
    // PART 2: Section 8 (Table 2 & Theorem 8.1) - K_{2,3}(3, d; 2, 2, 2)
    // ------------------------------------------------------------------------
    cout << "=== PART 2: Table 2 & Theorem 8.1 (K_{2,3}(3, d; 2, 2, 2)) ===\n";

    // Row 1: (D,D,D), GHZ (orbit 1, divided by 2 for Z/2 inversion)
    Law row_ddd_ghz;
    {
        GHZModelSpec sp;
        sp.n_params = 2;
        sp.param_excl = {{-1, 0}, {-1, 1}, {0, 1}};
        sp.allow_0 = {{true, true, true}};
        sp.allow_inf = {{true, true, true}};
        sp.cs_zeros = {{-1, 0, 1}, {-1, 0, 1}, {-1, 0, 1}};
        sp.corner_param_exp = {{0, -1}, {1, -1}};
        sp.symmetric_factors = true;
        Law raw = eval_ghz_model(sp);
        for (auto [s, w] : raw) {
            if (w % 2 != 0) all_ok = false;
            row_ddd_ghz[s] = w / 2;
        }
        clean_law(row_ddd_ghz);
    }

    // Row 2: (D,D,D), W (orbit 1)
    Law row_ddd_w = eval_ddd_W();

    // Row 3: (D,D,P_12) = (P_12,D,D) GHZ + W (orbit 9)
    Law row_ddp12;
    {
        GHZModelSpec sp;
        sp.n_params = 1;
        sp.param_excl = {{-1, 0}};
        sp.allow_0 = {{true, false, false}};
        sp.allow_inf = {{false, true, true}};
        sp.cs_zeros = {{-1}, {-1, 0}, {-1, 0}};
        sp.corner_b_sign = {{1, -1, 1}};
        Law ghz_part = eval_ghz_model(sp);
        Law w_part = eval_p12dd_W();
        add_law(row_ddp12, ghz_part, 1);
        add_law(row_ddp12, w_part, 1);
    }

    // Row 4: (D,P_12,P_12) = GHZ + biseparable (orbit 9)
    Law row_dp12p12;
    {
        GHZModelSpec sp;
        sp.n_params = 1;
        sp.param_excl = {{-1, 0}};
        sp.allow_0 = {{true, false, false}};
        sp.allow_inf = {{false, false, false}};
        sp.fixed_b0_one = {{false, true, false}};
        sp.cs_zeros = {{-1, 0}, {}, {}};
        Law ghz_part = eval_ghz_model(sp);
        vector<vector<int>> excl_b = {{1, 0, 0}, {0, 1, -1}};
        vector<vector<int>> cnt_b = {{0, 1, 0}, {0, 0, 1}, {1, 1, 0}, {1, 0, 1}};
        Law bisep_part = eval_toric_arrangement(3, excl_b, cnt_b, 2);
        add_law(row_dp12p12, ghz_part, 1);
        add_law(row_dp12p12, bisep_part, 2);
    }

    // Row 5: (P_12,P_12,P_13), GHZ (orbit 18)
    Law row_p12p12p13;
    {
        GHZModelSpec sp;
        sp.allow_0 = {{false, false, true}};
        sp.allow_inf = {{false, false, false}};
        sp.fixed_b0_one = {{true, false, false}};
        sp.cs_zeros = {{}, {}, {-1}};
        row_p12p12p13 = eval_ghz_model(sp);
    }

    // Row 6: (D,P_12,P_13), GHZ (orbit 18)
    Law row_dp12p13;
    {
        GHZModelSpec sp;
        sp.allow_0 = {{false, true, false}};
        sp.allow_inf = {{false, false, true}};
        sp.cs_zeros = {{-1}, {-1}, {-1}};
        row_dp12p13 = eval_ghz_model(sp);
    }

    // Row 7: (P_12,P_13,P_23), W (orbit 6)
    Law row_p12p13p23 = eval_p12p13p23_W();

    // Row 8: (P_12,P_12,P_12) = -Lambda_2 (orbit 3)
    Law row_p12p12p12;
    {
        GHZModelSpec sp;
        sp.allow_0 = {{false, false, false}};
        sp.allow_inf = {{false, false, false}};
        sp.fixed_b0_one = {{true, true, false}};
        Law lam2 = eval_ghz_model(sp);
        add_law(row_p12p12p12, lam2, -1);
    }

    // Row 9: Type A in some factor (Proposition 8.6, 61 patterns total)
    Law row_typeA;
    {
        int64_t w2 = (val_C2232 - 1) / 2;
        int64_t w1 = 1 - 2 * w2;
        int64_t w0 = -(w1 + w2);
        Law u1 = {{0, w0}, {1, w1}, {2, w2}};
        int64_t chi_pair = eval_aff_excl(2, {
            make_aff(2, {{0, 1}}, 0),
            make_aff(2, {{1, 1}}, 0),
            make_aff(2, {{0, 1}, {1, 1}}, -1)
        });
        int64_t chi_u12_1 = chi_pair * chi_pair;
        Law u12 = {{0, -chi_u12_1}, {1, chi_u12_1}};
        Law u123 = {{0, -chi_pair}, {1, chi_pair}};
        add_law(row_typeA, u1, 3);
        add_law(row_typeA, u12, -3);
        add_law(row_typeA, u123, 1);
    }

    struct Tab2Row {
        string name;
        int64_t orbit;
        Law got;
        Law exp;
    };
    const vector<Tab2Row> tab2 = {
        {"(D,D,D), GHZ", 1, row_ddd_ghz, {{0, 8}, {1, 2016}, {2, -7872}, {3, -9216}, {4, 65832}, {5, -83712}, {6, 32952}}},
        {"(D,D,D), W", 1, row_ddd_w, {{0, -128}, {1, 1344}, {2, 2400}, {3, -20208}, {4, 29328}, {5, -12744}}},
        {"(D,D,P_12)", 9, row_ddp12, {{1, -48}, {2, 144}, {3, 1504}, {4, -5984}, {5, 7192}, {6, -2808}}},
        {"(D,P_12,P_12)", 9, row_dp12p12, {{0, -4}, {1, 16}, {3, -104}, {4, 368}, {5, -504}, {6, 228}}},
        {"(P_12,P_12,P_13)", 18, row_p12p12p13, {{2, -4}, {3, 36}, {4, -128}, {5, 172}, {6, -76}}},
        {"(D,P_12,P_13)", 18, row_dp12p13, {{2, -16}, {3, -152}, {4, 784}, {5, -1072}, {6, 456}}},
        {"(P_12,P_13,P_23)", 6, row_p12p13p23, {{2, 32}, {3, -140}, {4, 192}, {5, -84}}},
        {"(P_12,P_12,P_12)", 3, row_p12p12p12, {{2, -2}, {3, 16}, {4, -56}, {5, 80}, {6, -38}}},
        {"type A (61)", 1, row_typeA, {{0, 53}, {1, -107}, {2, 54}}}
    };

    Law hub3_total;
    for (const auto& r : tab2) {
        bool ok = (r.got == r.exp);
        cout << "  " << r.name << " (orbit " << r.orbit << "): " << (ok ? "PASS" : "FAIL") << "\n";
        if (!ok) {
            cout << "    GOT: " << law_to_string(r.got) << "\n";
            cout << "    EXP: " << law_to_string(r.exp) << "\n";
            all_ok = false;
        }
        add_law(hub3_total, r.got, r.orbit);
    }

    const Law exp_hub3 = {{0, -103}, {1, 2965}, {2, -4296}, {3, -19704}, {4, 57408}, {5, -52728}, {6, 16458}};
    int64_t h3_d1 = eval_exp_poly(hub3_total, 1);
    int64_t h3_d2 = eval_exp_poly(hub3_total, 2);
    int64_t h3_d3 = eval_exp_poly(hub3_total, 3);
    int64_t h3_sum = 0;
    for (auto [s, w] : hub3_total) h3_sum += w;
    bool hub3_ok = (hub3_total == exp_hub3) && (h3_sum == 0) && (h3_d1 == 1)
                 && (h3_d2 == 1261) && (h3_d2 == val_K23_2_3) && (h3_d3 == 74629);
    cout << "  Theorem 8.1 Total: " << (hub3_ok ? "PASS" : "FAIL")
         << " | sum=" << h3_sum << " | d=1,2,3: " << h3_d1 << "," << h3_d2 << "," << h3_d3 << "\n";
    if (!hub3_ok) all_ok = false;

    // Negative control 2: shifted constant term of Theorem 8.1 AND shifted s0 in (P_12,P_12,P_12)
    {
        Law bad_hub3 = exp_hub3;
        bad_hub3[1] += 1;
        bool rej1 = !(hub3_total == bad_hub3);

        GHZModelSpec sp_bad;
        sp_bad.fixed_b0_one = {{true, true, false}};
        sp_bad.s0_shift = 1;
        Law bad_lam2 = eval_ghz_model(sp_bad);
        Law bad_p12;
        add_law(bad_p12, bad_lam2, -1);
        bool rej2 = !(bad_p12 == tab2[7].exp);
        cout << "  NegCtrl2 (Theorem 8.1 shifted claim & shifted s0): "
             << ((rej1 && rej2) ? "REJECTED" : "ACCEPTED") << "\n";
        if (!(rej1 && rej2)) all_neg_rejected = false;
    }

    // ------------------------------------------------------------------------
    // PART 3: Section 9 (Theorems 9.3 & 9.4, Lemmas 9.5 & 9.6) - K_4
    // ------------------------------------------------------------------------
    cout << "=== PART 3: Section 9 (K_4(X; 2,2,2) and K_4(X; 3,2,2)) ===\n";

    K4DerivedChi k4c;
    string k4_summary;
    bool k4_neg_ctrl_rejected = false;
    bool k4_sym_fp_ok = verify_k4_and_derive_chi(k4c, k4_summary, k4_neg_ctrl_rejected);
    cout << "  Lemma 9.6 exact Z[u] elimination & F_p 12-stratum Lagrange checks: "
         << (k4_sym_fp_ok ? "PASS" : "FAIL") << " (" << k4_summary << ")\n";
    if (!k4_sym_fp_ok) all_ok = false;

    // Compute c = 1 laws directly from 1D partition Euler characteristics
    auto compute_c1_law = [&](int e) -> Law {
        // 1D law of number of distinct coordinates among (1, a_1, ..., a_{e-1}) in C*
        Law d1;
        if (e == 2) {
            d1[1] = 1;
            d1[2] = eval_aff_excl(1, {make_aff(1, {{0, 1}}, 0), make_aff(1, {{0, 1}}, 1)});
        } else {
            d1[1] = 1;
            int64_t chi_cstar_m1 = eval_aff_excl(1, {make_aff(1, {{0, 1}}, 0), make_aff(1, {{0, 1}}, 1)});
            d1[2] = 3 * chi_cstar_m1;
            d1[3] = eval_aff_excl(2, {
                make_aff(2, {{0, 1}}, 0), make_aff(2, {{0, 1}}, 1),
                make_aff(2, {{1, 1}}, 0), make_aff(2, {{1, 1}}, 1),
                make_aff(2, {{0, 1}, {1, -1}}, 0)
            });
        }
        Law res;
        for (auto [ka, wa] : d1)
            for (auto [kb, wb] : d1)
                res[ka * kb] += wa * wb;
        clean_law(res);
        return res;
    };

    int64_t chi_c_ne_01 = eval_aff_excl(1, {make_aff(1, {{0, 1}}, 0), make_aff(1, {{0, 1}}, 1)});

    // Assemble Theorem 9.3: K_4(X; 2, 2, 2) from computed c=1 and interpolated F_p strata
    Law omega2 = compute_c1_law(2);
    omega2[2] += chi_c_ne_01;
    omega2[4] += k4c.e2_B;
    omega2[5] += k4c.e2_T;
    omega2[6] += k4c.e2_G;
    clean_law(omega2);

    Law k4_e2;
    add_law(k4_e2, omega2, -1);
    const Law exp_k4_e2 = {{1, -1}, {2, 3}, {4, -3}, {5, -4}, {6, 5}};
    int64_t k4e2_sum = 0;
    for (auto [s, w] : omega2) k4e2_sum += w;
    bool k4_e2_ok = (k4_e2 == exp_k4_e2) && (k4e2_sum == 0)
                  && (eval_exp_poly(k4_e2, 1) == 3)
                  && (eval_exp_poly(k4_e2, 2) == 43)
                  && (eval_exp_poly(k4_e2, 3) == 411)
                  && (eval_exp_poly(k4_e2, 4) == 3259);
    cout << "  Theorem 9.3 K_4(X;2,2,2): " << (k4_e2_ok ? "PASS" : "FAIL")
         << " | X=1..4: " << eval_exp_poly(k4_e2, 1) << "," << eval_exp_poly(k4_e2, 2)
         << "," << eval_exp_poly(k4_e2, 3) << "," << eval_exp_poly(k4_e2, 4) << "\n";
    if (!k4_e2_ok) all_ok = false;

    // Verify Lemma 9.5 all 12 strata match paper table
    bool strata_ok = (k4c.BBB == -4 && k4c.BBT == 24 && k4c.BTT == 48 && k4c.BBG == -30
                   && k4c.BTG == -192 && k4c.BGG == 156 && k4c.TTT0 == 28 && k4c.TTG0 == -192
                   && k4c.TGG1 == -48 && k4c.TGG0 == 396 && k4c.GGG1 == 72 && k4c.GGG0 == -260);
    cout << "  Lemma 9.5 12 strata (Lagrange + exact TTT_0): " << (strata_ok ? "PASS" : "FAIL") << "\n";
    if (!strata_ok) all_ok = false;

    // Assemble Theorem 9.4: K_4(X; 3, 2, 2)
    Law omega3 = compute_c1_law(3);
    omega3[2] += chi_c_ne_01;
    omega3[4] += 3 * k4c.e2_B;
    omega3[5] += 3 * k4c.e2_T;
    omega3[6] += 3 * k4c.e2_G;
    omega3[6] += k4c.BBB;
    omega3[7] += k4c.BBT;
    omega3[8] += k4c.BTT + k4c.BBG;
    omega3[9] += k4c.BTG + k4c.TTT0;
    omega3[10] += k4c.BGG + k4c.TTG0 + k4c.TGG1;
    omega3[11] += k4c.TGG0 + k4c.GGG1;
    omega3[12] += k4c.GGG0;
    clean_law(omega3);

    Law k4_e3;
    add_law(k4_e3, omega3, -1);
    const Law exp_k4_e3 = {
        {1, -1}, {2, 7}, {3, -4}, {4, -15}, {5, -12}, {6, 31},
        {7, -24}, {8, -18}, {9, 160}, {10, 84}, {11, -468}, {12, 260}
    };
    int64_t k4e3_sum = 0;
    for (auto [s, w] : omega3) k4e3_sum += w;
    int64_t k4e3_x1 = eval_exp_poly(k4_e3, 1);
    int64_t k4e3_x2 = eval_exp_poly(k4_e3, 2);
    int64_t k4e3_x3 = eval_exp_poly(k4_e3, 3);
    int64_t k4e3_x4 = eval_exp_poly(k4_e3, 4);
    int64_t k4e3_x5 = eval_exp_poly(k4_e3, 5);
    bool k4_e3_ok = (k4_e3 == exp_k4_e3) && (k4e3_sum == 0)
                  && (k4e3_x1 == 7) && (k4e3_x2 == 411)
                  && (k4e3_x2 == eval_exp_poly(k4_e2, 3))
                  && (k4e3_x3 == 13747) && (k4e3_x4 == 326403) && (k4e3_x5 == 6366547);
    cout << "  Theorem 9.4 K_4(X;3,2,2): " << (k4_e3_ok ? "PASS" : "FAIL")
         << " | sum=" << k4e3_sum << " | X=1..5: "
         << k4e3_x1 << "," << k4e3_x2 << "," << k4e3_x3 << "," << k4e3_x4 << "," << k4e3_x5 << "\n";
    if (!k4_e3_ok) {
        cout << "    GOT: " << law_to_string(k4_e3) << "\n";
        cout << "    EXP: " << law_to_string(exp_k4_e3) << "\n";
        all_ok = false;
    }

    // Negative control 3: perturbed F_u in Lemma 9.6 AND shifted coeff in Theorem 9.4
    {
        Law bad_k4_e3 = exp_k4_e3;
        bad_k4_e3[12] += 1;
        bool rej_shift = !(k4_e3 == bad_k4_e3);
        bool rej_all = k4_neg_ctrl_rejected && rej_shift;
        cout << "  NegCtrl3 (Lemma 9.6 perturbed F_u & Theorem 9.4 shifted claim): "
             << (rej_all ? "REJECTED" : "ACCEPTED") << "\n";
        if (!rej_all) all_neg_rejected = false;
    }

    string result_str = all_ok ? "HOLDS" : "FAILS";
    string control_str = all_neg_rejected ? "REJECTED" : "ACCEPTED";

    ostringstream numbers_oss;
    numbers_oss << "K23(2,3;2,2,2)=" << val_K23_2_3
                << "; K24(2,4;2,2,2,2)=" << val_K24_2_4
                << "; K23(3,d) d=1,2,3: " << h3_d1 << "," << h3_d2 << "," << h3_d3
                << "; K4(X;2,2,2) X=1..4: 3,43,411,3259"
                << "; K4(X;3,2,2) X=1..5: " << k4e3_x1 << "," << k4e3_x2 << ","
                << k4e3_x3 << "," << k4e3_x4 << "," << k4e3_x5
                << "; chi(TTT_0)=" << k4c.TTT0 << ", chi(TTG_0)=" << k4c.TTG0
                << ", chi(TGG_0)=" << k4c.TGG0 << ", chi(GGG_0)=" << k4c.GGG0;

    cout << "{\"result\": \"" << result_str << "\", "
         << "\"checked\": \"Table 1 all 5 K_{2,N}(2,d) rows via Prop 5.1 & 7.3; Table 2 all 9 orbits and Theorem 8.1 K_{2,3}(3,d;2,2,2) via Props 7.2, 7.4, 8.3-8.6; Theorems 9.3 & 9.4 and Lemmas 9.5 & 9.6 K_4(X;2,2,2) and K_4(X;3,2,2) via exact Z[u] 4-chart singular-fiber elimination, exact removed-point/factorization/involution algebra, brute-force F_p 12-stratum counts (p=7..23) with exact Lagrange interpolation at p=1, and CM-curve F_p check (17<=p<=73); engine self-check vs brute-force Lemma 7.1\", "
         << "\"not_checked\": \"general abstract proofs of Theorem 3.2 and Lemma 4.1; numerical monodromy lower bounds\", "
         << "\"control\": \"" << control_str << "\", "
         << "\"numbers\": \"" << numbers_oss.str() << "\"}" << endl;

    return 0;
}
