// Independent verification of Theorem 1.1 ("Hadamard sections of Paley matrices"):
//   1. Self-contained verification that real H_12 is unique up to signed equivalence.
//   2. Exhaustive order-12 exclusion for all odd prime powers q < 47 and q = 49
//      (q in {25, 27, 29, 31, 37, 41, 43, 49}; q < 24 cannot hold disjoint 12-sets).
//   3. Verification of all 31 printed order-12 certificates (primes 47..197) and
//      exact verification of the lifted BH(564, 47) matrix at p = 47.
//   4. Independent construction and exact Gram verification of affine order-12
//      sections for all remaining odd prime powers q in [47, 22539] \ {49}
//      (covering the full finite range below Theorem 3.1's threshold 22539).
//   5. Exhaustive order-16 exclusion for all odd prime powers q < 127
//      (19 primes 37..113 and 4 proper prime powers 49, 81, 121, 125; q <= 31 trivial),
//      using Hall's structural property (an 8-row double-Walsh half), plus verification
//      of the printed p = 127 order-16 certificate.
//   6. Negative controls on corrupted certificates and shifted positive field sizes.

#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

// ---------------------------------------------------------------------------
// 128-bit bitset for fields with q <= 128
// ---------------------------------------------------------------------------
struct Bits128 {
    uint64_t lo = 0, hi = 0;

    inline void set(int i) {
        if (i < 64) lo |= (1ULL << i);
        else hi |= (1ULL << (i - 64));
    }
    inline void clear(int i) {
        if (i < 64) lo &= ~(1ULL << i);
        else hi &= ~(1ULL << (i - 64));
    }
    inline bool test(int i) const {
        if (i < 64) return (lo >> i) & 1ULL;
        return (hi >> (i - 64)) & 1ULL;
    }
    inline Bits128 operator&(const Bits128& o) const { return {lo & o.lo, hi & o.hi}; }
    inline Bits128 operator|(const Bits128& o) const { return {lo | o.lo, hi | o.hi}; }
    inline int popcount() const { return std::popcount(lo) + std::popcount(hi); }
    inline int extract(int* out) const {
        int n = 0;
        uint64_t x = lo;
        while (x) {
            out[n++] = std::countr_zero(x);
            x &= x - 1;
        }
        x = hi;
        while (x) {
            out[n++] = 64 + std::countr_zero(x);
            x &= x - 1;
        }
        return n;
    }
};

// ---------------------------------------------------------------------------
// Basic number theory & polynomials over F_p
// ---------------------------------------------------------------------------
static int mod_pow(int a, int e, int p) {
    long long res = 1, b = a % p;
    if (b < 0) b += p;
    while (e > 0) {
        if (e & 1) res = (res * b) % p;
        b = (b * b) % p;
        e >>= 1;
    }
    return (int)res;
}

static int mod_inv(int a, int p) {
    return mod_pow(a, p - 2, p);
}

static bool is_prime_int(int n) {
    if (n < 2) return false;
    if (n % 2 == 0) return n == 2;
    for (int d = 3; d * d <= n; d += 2) {
        if (n % d == 0) return false;
    }
    return true;
}

// Returns {p, e} if q = p^e with p odd prime, e >= 1; otherwise {0, 0}.
static std::pair<int, int> odd_prime_power(int q) {
    if (q < 3 || (q % 2 == 0)) return {0, 0};
    int tmp = q;
    int p = 0;
    for (int d = 3; d * d <= tmp; d += 2) {
        if (tmp % d == 0) {
            p = d;
            break;
        }
    }
    if (p == 0) return {q, 1};
    int e = 0;
    while (tmp % p == 0) {
        tmp /= p;
        ++e;
    }
    if (tmp != 1) return {0, 0};
    return {p, e};
}

using Poly = std::vector<int>;

static void poly_trim(Poly& a) {
    while (!a.empty() && a.back() == 0) a.pop_back();
}

static Poly poly_sub(const Poly& a, const Poly& b, int p) {
    size_t n = std::max(a.size(), b.size());
    Poly r(n, 0);
    for (size_t i = 0; i < n; ++i) {
        int ai = (i < a.size()) ? a[i] : 0;
        int bi = (i < b.size()) ? b[i] : 0;
        int d = ai - bi;
        if (d < 0) d += p;
        r[i] = d;
    }
    poly_trim(r);
    return r;
}

static Poly poly_mul(const Poly& a, const Poly& b, int p) {
    if (a.empty() || b.empty()) return {};
    Poly r(a.size() + b.size() - 1, 0);
    for (size_t i = 0; i < a.size(); ++i) {
        if (a[i] == 0) continue;
        for (size_t j = 0; j < b.size(); ++j) {
            r[i + j] = (int)((r[i + j] + 1LL * a[i] * b[j]) % p);
        }
    }
    poly_trim(r);
    return r;
}

static Poly poly_mod(Poly a, const Poly& m, int p) {
    poly_trim(a);
    int dm = (int)m.size() - 1;
    int inv_lead = mod_inv(m.back(), p);
    while (!a.empty() && (int)a.size() - 1 >= dm) {
        int deg_a = (int)a.size() - 1;
        int shift = deg_a - dm;
        int coef = (int)((1LL * a.back() * inv_lead) % p);
        for (int i = 0; i <= dm; ++i) {
            long long v = a[shift + i] - 1LL * coef * m[i];
            v %= p;
            if (v < 0) v += p;
            a[shift + i] = (int)v;
        }
        poly_trim(a);
    }
    return a;
}

static Poly poly_gcd(Poly a, Poly b, int p) {
    poly_trim(a);
    poly_trim(b);
    while (!b.empty()) {
        Poly r = poly_mod(a, b, p);
        a = std::move(b);
        b = std::move(r);
    }
    return a;
}

static Poly poly_pow_mod(const Poly& base, int exp, const Poly& modp, int p) {
    Poly res = {1};
    Poly b = poly_mod(base, modp, p);
    while (exp > 0) {
        if (exp & 1) res = poly_mod(poly_mul(res, b, p), modp, p);
        b = poly_mod(poly_mul(b, b, p), modp, p);
        exp >>= 1;
    }
    return res;
}

// Rabin's exact irreducibility test for monic f in F_p[X] of degree e >= 2.
static bool is_irreducible(const Poly& f, int p) {
    int e = (int)f.size() - 1;
    if (e < 2 || f.back() != 1 || f[0] == 0) return false;
    std::vector<Poly> xp(e + 1);
    xp[0] = {0, 1};
    for (int k = 1; k <= e; ++k) {
        xp[k] = poly_pow_mod(xp[k - 1], p, f, p);
    }
    Poly X = {0, 1};
    if (xp[e] != X) return false;
    int tmp = e;
    for (int r = 2; r <= tmp; ++r) {
        if (tmp % r == 0) {
            while (tmp % r == 0) tmp /= r;
            Poly diff = poly_sub(xp[e / r], X, p);
            Poly g = poly_gcd(diff, f, p);
            if (g.size() != 1) return false;
        }
    }
    return true;
}

static Poly find_irreducible(int p, int e) {
    // Prefer the explicit polynomials mentioned in Appendix C for q=25,27,49
    if (p == 5 && e == 2) {
        Poly f = {2, 0, 1};
        if (is_irreducible(f, p)) return f;
    }
    if (p == 3 && e == 3) {
        Poly f = {1, 2, 0, 1};
        if (is_irreducible(f, p)) return f;
    }
    if (p == 7 && e == 2) {
        Poly f = {1, 0, 1};
        if (is_irreducible(f, p)) return f;
    }
    if (e == 2) {
        for (int c = 1; c < p; ++c) {
            Poly f = {c, 0, 1};
            if (is_irreducible(f, p)) return f;
        }
        for (int b = 1; b < p; ++b) {
            for (int c = 1; c < p; ++c) {
                Poly f = {c, b, 1};
                if (is_irreducible(f, p)) return f;
            }
        }
    }
    // Try sparse trinomials X^e + a*X^k + c
    for (int k = 1; k < e; ++k) {
        for (int c = 1; c < p; ++c) {
            for (int a = 0; a < p; ++a) {
                Poly f(e + 1, 0);
                f[e] = 1;
                f[k] = a;
                f[0] = c;
                if (is_irreducible(f, p)) return f;
            }
        }
    }
    // Deterministic search over general monic polynomials
    std::mt19937 rng(1234567u + (uint32_t)(p * 31 + e));
    while (true) {
        Poly f(e + 1, 0);
        f[e] = 1;
        f[0] = 1 + (int)(rng() % (p - 1));
        for (int k = 1; k < e; ++k) f[k] = (int)(rng() % p);
        if (is_irreducible(f, p)) return f;
    }
}

// ---------------------------------------------------------------------------
// Finite field GF(q) for odd prime power q = p^e
// ---------------------------------------------------------------------------
struct GF {
    int p = 0, e = 0, q = 0;
    Poly modp;
    std::vector<int> pw;
    std::vector<int> dig;       // flat q * e digits for e >= 2
    std::vector<int8_t> chi;    // quadratic character on 0..q-1
    bool has_tables = false;    // full O(1) tables for q <= 128
    std::vector<int> add_t, sub_t, mul_t, inv_t;

    void init(int p_, int e_) {
        p = p_;
        e = e_;
        q = 1;
        pw.resize(e);
        for (int i = 0; i < e; ++i) {
            pw[i] = q;
            q *= p;
        }
        chi.assign(q, -1);
        chi[0] = 0;
        has_tables = false;
        add_t.clear();
        sub_t.clear();
        mul_t.clear();
        inv_t.clear();

        if (e == 1) {
            for (int t = 1; t <= (q - 1) / 2; ++t) {
                chi[(int)((1LL * t * t) % q)] = 1;
            }
        } else {
            modp = find_irreducible(p, e);
            dig.resize((size_t)q * e);
            for (int x = 0; x < q; ++x) {
                int v = x;
                for (int k = 0; k < e; ++k) {
                    dig[(size_t)x * e + k] = v % p;
                    v /= p;
                }
            }
            for (int t = 1; t < q; ++t) {
                chi[mul_slow(t, t)] = 1;
            }
        }

        // Sanity check: exactly (q-1)/2 squares and (q-1)/2 nonsquares
        int cpos = 0, cneg = 0;
        for (int x = 1; x < q; ++x) {
            if (chi[x] == 1) ++cpos;
            else if (chi[x] == -1) ++cneg;
        }
        if (cpos != (q - 1) / 2 || cneg != (q - 1) / 2) {
            std::cerr << "FATAL: bad quadratic character counts for q=" << q << "\n";
            std::exit(2);
        }

        if (q <= 128) {
            has_tables = true;
            add_t.resize((size_t)q * q);
            sub_t.resize((size_t)q * q);
            mul_t.resize((size_t)q * q);
            inv_t.assign(q, 0);
            for (int a = 0; a < q; ++a) {
                for (int b = 0; b < q; ++b) {
                    add_t[(size_t)a * q + b] = add_slow(a, b);
                    sub_t[(size_t)a * q + b] = sub_slow(a, b);
                    mul_t[(size_t)a * q + b] = mul_slow(a, b);
                }
            }
            for (int a = 1; a < q; ++a) {
                inv_t[a] = inv_slow(a);
                if (mul_t[(size_t)a * q + inv_t[a]] != 1) {
                    std::cerr << "FATAL: bad inverse in GF(" << q << ")\n";
                    std::exit(2);
                }
            }
        }
    }

    Poly to_poly(int x) const {
        Poly r;
        r.reserve(e);
        for (int k = 0; k < e; ++k) r.push_back(dig[(size_t)x * e + k]);
        poly_trim(r);
        return r;
    }

    int from_poly(const Poly& r) const {
        int x = 0;
        for (size_t k = 0; k < r.size(); ++k) x += r[k] * pw[k];
        return x;
    }

    int add_slow(int a, int b) const {
        if (e == 1) {
            int s = a + b;
            return (s >= q) ? s - q : s;
        }
        int res = 0;
        const int* da = &dig[(size_t)a * e];
        const int* db = &dig[(size_t)b * e];
        for (int k = 0; k < e; ++k) {
            int s = da[k] + db[k];
            if (s >= p) s -= p;
            res += s * pw[k];
        }
        return res;
    }

    int sub_slow(int a, int b) const {
        if (e == 1) {
            int d = a - b;
            return (d < 0) ? d + q : d;
        }
        int res = 0;
        const int* da = &dig[(size_t)a * e];
        const int* db = &dig[(size_t)b * e];
        for (int k = 0; k < e; ++k) {
            int d = da[k] - db[k];
            if (d < 0) d += p;
            res += d * pw[k];
        }
        return res;
    }

    int mul_slow(int a, int b) const {
        if (e == 1) return (int)((1LL * a * b) % q);
        if (a == 0 || b == 0) return 0;
        return from_poly(poly_mod(poly_mul(to_poly(a), to_poly(b), p), modp, p));
    }

    int inv_slow(int a) const {
        if (e == 1) return mod_inv(a, q);
        int iv = from_poly(poly_pow_mod(to_poly(a), q - 2, modp, p));
        if (mul_slow(a, iv) != 1) {
            std::cerr << "FATAL: inv_slow failed in GF(" << q << ")\n";
            std::exit(2);
        }
        return iv;
    }

    inline int add(int a, int b) const {
        return has_tables ? add_t[(size_t)a * q + b] : add_slow(a, b);
    }
    inline int sub(int a, int b) const {
        return has_tables ? sub_t[(size_t)a * q + b] : sub_slow(a, b);
    }
    inline int mul(int a, int b) const {
        return has_tables ? mul_t[(size_t)a * q + b] : mul_slow(a, b);
    }
    inline int inv(int a) const {
        return has_tables ? inv_t[a] : inv_slow(a);
    }
    inline int8_t chi_sub(int a, int b) const {
        return chi[sub(a, b)];
    }
};

// ---------------------------------------------------------------------------
// Independent verifier for affine Hadamard sections of order h in Q_q
// ---------------------------------------------------------------------------
static bool verify_affine_section(const GF& gf, const std::vector<int>& A,
                                  const std::vector<int>& B, int h) {
    if ((int)A.size() != h || (int)B.size() != h) return false;
    std::vector<int> all;
    all.reserve(2 * h);
    for (int a : A) {
        if (a < 0 || a >= gf.q) return false;
        all.push_back(a);
    }
    for (int b : B) {
        if (b < 0 || b >= gf.q) return false;
        all.push_back(b);
    }
    std::sort(all.begin(), all.end());
    for (size_t i = 1; i < all.size(); ++i) {
        if (all[i] == all[i - 1]) return false; // must be distinct & disjoint
    }
    std::vector<int8_t> S((size_t)h * h);
    for (int i = 0; i < h; ++i) {
        for (int j = 0; j < h; ++j) {
            int8_t v = gf.chi_sub(A[i], B[j]);
            if (v != 1 && v != -1) return false;
            S[(size_t)i * h + j] = v;
        }
    }
    for (int i = 0; i < h; ++i) {
        for (int k = i; k < h; ++k) {
            int dot = 0;
            for (int j = 0; j < h; ++j) {
                dot += S[(size_t)i * h + j] * S[(size_t)k * h + j];
            }
            int want = (i == k) ? h : 0;
            if (dot != want) return false;
        }
    }
    return true;
}

// Convert a projective section with rows = {inf, fin_rows[0..h-2]} and
// cols = fin_cols[0..h-1] into an affine section via x -> (x - z)^(-1), inf -> 0.
static bool projective_to_affine(const GF& gf, const std::vector<int>& fin_rows,
                                 const std::vector<int>& fin_cols,
                                 std::vector<int>& aff_A, std::vector<int>& aff_B) {
    int h = (int)fin_cols.size();
    std::vector<uint8_t> used(gf.q, 0);
    for (int x : fin_rows) used[x] = 1;
    for (int x : fin_cols) used[x] = 1;
    int z = -1;
    for (int x = 0; x < gf.q; ++x) {
        if (!used[x]) {
            z = x;
            break;
        }
    }
    if (z == -1) return false;
    aff_A.clear();
    aff_B.clear();
    aff_A.reserve(h);
    aff_B.reserve(h);
    aff_A.push_back(0); // image of inf
    for (int a : fin_rows) aff_A.push_back(gf.inv(gf.sub(a, z)));
    for (int b : fin_cols) aff_B.push_back(gf.inv(gf.sub(b, z)));
    return true;
}

// ---------------------------------------------------------------------------
// Component 1: Self-contained proof of uniqueness of real H_12
// ---------------------------------------------------------------------------
struct H12UniquenessResult {
    bool unique = false;
    int num_candidates = 0;
    int num_cliques = 0;
    int orbit_size = 0;
    std::array<uint16_t, 12> H12{};
};

static H12UniquenessResult verify_H12_uniqueness() {
    H12UniquenessResult res;
    constexpr uint16_t R0 = 0xFFF; // all +1
    constexpr uint16_t R1 = 0x03F; // bits 0..5 = +1, 6..11 = -1
    constexpr uint16_t R2 = 0x1C7; // bits 0,1,2,6,7,8 = +1

    std::vector<uint16_t> cand;
    for (uint16_t x = 0; x < 4096; ++x) {
        if ((x & 1u) == 0) continue; // normalize column 0 to +1
        if (std::popcount(x) != 6) continue;
        if (std::popcount((uint16_t)(x ^ R1)) != 6) continue;
        if (std::popcount((uint16_t)(x ^ R2)) != 6) continue;
        cand.push_back(x);
    }
    res.num_candidates = (int)cand.size();
    int nc = res.num_candidates;
    if (nc > 128) return res;

    std::vector<Bits128> adj(nc);
    for (int i = 0; i < nc; ++i) {
        for (int j = i + 1; j < nc; ++j) {
            if (std::popcount((uint16_t)(cand[i] ^ cand[j])) == 6) {
                adj[i].set(j);
                adj[j].set(i);
            }
        }
    }

    std::vector<std::array<uint16_t, 9>> cliques;
    std::array<uint16_t, 9> cur{};
    auto dfs = [&](auto&& self, int depth, Bits128 avail) -> void {
        if (depth == 9) {
            auto sorted = cur;
            std::sort(sorted.begin(), sorted.end());
            cliques.push_back(sorted);
            return;
        }
        int need = 9 - depth;
        if (avail.popcount() < need) return;
        int verts[128];
        int nv = avail.extract(verts);
        Bits128 rem = avail;
        for (int idx = 0; idx <= nv - need; ++idx) {
            int v = verts[idx];
            rem.clear(v);
            cur[depth] = cand[v];
            self(self, depth + 1, rem & adj[v]);
        }
    };
    Bits128 all_v;
    for (int i = 0; i < nc; ++i) all_v.set(i);
    dfs(dfs, 0, all_v);
    res.num_cliques = (int)cliques.size();
    if (cliques.empty()) return res;

    // Canonical H12 from the first clique
    res.H12[0] = R0;
    res.H12[1] = R1;
    res.H12[2] = R2;
    for (int i = 0; i < 9; ++i) res.H12[3 + i] = cliques[0][i];

    // Generate full orbit of cliques[0] under all 6^4 = 1296 within-triple
    // column permutations (which fix R0, R1, R2 identically), normalizing col 0 to +1.
    std::set<std::array<uint16_t, 9>> orbit;
    int p0[3] = {0, 1, 2};
    do {
        int p1[3] = {3, 4, 5};
        do {
            int p2[3] = {6, 7, 8};
            do {
                int p3[3] = {9, 10, 11};
                do {
                    int perm[12] = {p0[0], p0[1], p0[2], p1[0], p1[1], p1[2],
                                    p2[0], p2[1], p2[2], p3[0], p3[1], p3[2]};
                    std::array<uint16_t, 9> img{};
                    for (int i = 0; i < 9; ++i) {
                        uint16_t m = cliques[0][i];
                        uint16_t pm = 0;
                        for (int c = 0; c < 12; ++c) {
                            if ((m >> c) & 1u) pm |= (uint16_t)(1u << perm[c]);
                        }
                        if ((pm & 1u) == 0) pm ^= 0xFFFu;
                        img[i] = pm;
                    }
                    std::sort(img.begin(), img.end());
                    orbit.insert(img);
                } while (std::next_permutation(p3, p3 + 3));
            } while (std::next_permutation(p2, p2 + 3));
        } while (std::next_permutation(p1, p1 + 3));
    } while (std::next_permutation(p0, p0 + 3));

    res.orbit_size = (int)orbit.size();
    bool all_in = true;
    for (const auto& cl : cliques) {
        if (orbit.find(cl) == orbit.end()) {
            all_in = false;
            break;
        }
    }
    res.unique = all_in && (res.orbit_size == res.num_cliques);
    return res;
}

// ---------------------------------------------------------------------------
// Prefix transition table for H_12 (depths d = 2..11)
// ---------------------------------------------------------------------------
struct H12Level {
    int nb = 0;
    int req[12] = {};
    int child_pos[12] = {};
    int child_neg[12] = {};
    int row1_sign[12] = {}; // used at d = 2
    int row2_sign[12] = {}; // used at d = 2
};

static std::array<H12Level, 12> build_H12_levels(const std::array<uint16_t, 12>& H12) {
    std::array<H12Level, 12> levels{};
    std::map<uint16_t, int> id_at[12];
    for (int d = 2; d <= 11; ++d) {
        for (int c = 0; c < 12; ++c) {
            uint16_t pref = 0;
            for (int r = 1; r <= d; ++r) {
                if ((H12[r] >> c) & 1u) pref |= (uint16_t)(1u << (r - 1));
            }
            auto it = id_at[d].find(pref);
            int idx;
            if (it == id_at[d].end()) {
                idx = levels[d].nb++;
                id_at[d][pref] = idx;
                levels[d].req[idx] = 0;
                levels[d].child_pos[idx] = -1;
                levels[d].child_neg[idx] = -1;
                if (d == 2) {
                    levels[d].row1_sign[idx] = ((H12[1] >> c) & 1u) ? 1 : -1;
                    levels[d].row2_sign[idx] = ((H12[2] >> c) & 1u) ? 1 : -1;
                }
            } else {
                idx = it->second;
            }
            levels[d].req[idx]++;
        }
    }
    for (int d = 2; d <= 10; ++d) {
        for (int c = 0; c < 12; ++c) {
            uint16_t pref = 0;
            for (int r = 1; r <= d; ++r) {
                if ((H12[r] >> c) & 1u) pref |= (uint16_t)(1u << (r - 1));
            }
            int pid = id_at[d][pref];
            bool next_bit = ((H12[d + 1] >> c) & 1u) != 0;
            uint16_t npref = pref | (next_bit ? (uint16_t)(1u << d) : (uint16_t)0);
            int cid = id_at[d + 1][npref];
            if (next_bit) levels[d].child_pos[pid] = cid;
            else levels[d].child_neg[pid] = cid;
        }
    }
    return levels;
}

// ---------------------------------------------------------------------------
// Component 2: Exhaustive Order-12 exclusion (for q <= 64, exact bitmasks)
// ---------------------------------------------------------------------------
struct Order12ExclusionResult {
    bool found = false;
    uint64_t states = 0;
    std::vector<int> aff_A, aff_B;
};

static Order12ExclusionResult search_order12_exact(const GF& gf,
                                                   const std::array<H12Level, 12>& levels) {
    Order12ExclusionResult res;
    int q = gf.q;
    std::vector<uint64_t> pos(q, 0), neg(q, 0);
    for (int r = 0; r < q; ++r) {
        uint64_t pm = 0, nm = 0;
        for (int c = 0; c < q; ++c) {
            int8_t v = gf.chi_sub(r, c);
            if (v == 1) pm |= (1ULL << c);
            else if (v == -1) nm |= (1ULL << c);
        }
        pos[r] = pm;
        neg[r] = nm;
    }

    int chosen_rows[12];
    chosen_rows[1] = 0;
    chosen_rows[2] = 1;
    int chosen_cols[12];

    auto dfs = [&](auto&& self, int d, const uint64_t cur_b[12], uint64_t used_rows) -> bool {
        res.states++;
        if (d == 11) {
            for (int k = 0; k < 12; ++k) {
                chosen_cols[k] = std::countr_zero(cur_b[k]);
            }
            return true;
        }
        const H12Level& L = levels[d];
        const H12Level& Lnext = levels[d + 1];
        uint64_t next_b[12];

        for (int r = 2; r < q; ++r) {
            if ((used_rows >> r) & 1ULL) continue;
            for (int s = 0; s < 2; ++s) {
                const uint64_t pmask = (s == 1) ? pos[r] : neg[r];
                const uint64_t nmask = (s == 1) ? neg[r] : pos[r];
                bool ok = true;
                for (int k = 0; k < L.nb; ++k) {
                    int cp = L.child_pos[k];
                    if (cp != -1) {
                        uint64_t m = cur_b[k] & pmask;
                        if (std::popcount(m) < Lnext.req[cp]) {
                            ok = false;
                            break;
                        }
                        next_b[cp] = m;
                    }
                    int cn = L.child_neg[k];
                    if (cn != -1) {
                        uint64_t m = cur_b[k] & nmask;
                        if (std::popcount(m) < Lnext.req[cn]) {
                            ok = false;
                            break;
                        }
                        next_b[cn] = m;
                    }
                }
                if (ok) {
                    chosen_rows[d + 1] = r;
                    if (self(self, d + 1, next_b, used_rows | (1ULL << r))) return true;
                }
            }
        }
        return false;
    };

    // Anchor rows 0 -> inf, 1 -> 0, 2 -> 1; try all 4 signs for rows 1 and 2.
    uint64_t init_used = (1ULL << 0) | (1ULL << 1);
    for (int s1 : {1, -1}) {
        for (int s2 : {1, -1}) {
            uint64_t init_b[12] = {};
            bool ok = true;
            for (int k = 0; k < levels[2].nb; ++k) {
                uint64_t m1 = (s1 * levels[2].row1_sign[k] == 1) ? pos[0] : neg[0];
                uint64_t m2 = (s2 * levels[2].row2_sign[k] == 1) ? pos[1] : neg[1];
                init_b[k] = m1 & m2;
                if (std::popcount(init_b[k]) < levels[2].req[k]) {
                    ok = false;
                    break;
                }
            }
            if (ok && dfs(dfs, 2, init_b, init_used)) {
                std::vector<int> fin_rows(chosen_rows + 1, chosen_rows + 12);
                std::vector<int> fin_cols(chosen_cols, chosen_cols + 12);
                projective_to_affine(gf, fin_rows, fin_cols, res.aff_A, res.aff_B);
                res.found = true;
                return res;
            }
        }
    }
    return res;
}

// ---------------------------------------------------------------------------
// Component 4a: Order-12 solver for small/medium fields (q <= 1500)
// Greedy-ordered backtracking DFS with restarts + exhaustive fallback.
// ---------------------------------------------------------------------------
static bool find_order12_small(const GF& gf, const std::array<H12Level, 12>& levels,
                               std::vector<int>& aff_A, std::vector<int>& aff_B) {
    int q = gf.q;
    std::vector<int8_t> Q((size_t)q * q);
    for (int r = 0; r < q; ++r) {
        int8_t* rowp = &Q[(size_t)r * q];
        for (int c = 0; c < q; ++c) rowp[c] = gf.chi_sub(r, c);
    }

    std::mt19937 rng(987654321u ^ (uint32_t)(q * 2654435761u));
    std::vector<uint8_t> used(q, 0);
    int chosen_rows[12];
    int chosen_cols[12];

    struct Cand {
        double badness;
        int r;
        int8_t s;
    };

    auto run_attempt = [&](int a1, int a2, int s1, int s2, uint64_t node_limit, bool sample_cands) -> bool {
        std::fill(used.begin(), used.end(), 0);
        used[a1] = 1;
        used[a2] = 1;
        chosen_rows[1] = a1;
        chosen_rows[2] = a2;

        std::array<std::vector<int>, 12> init_b;
        const int8_t* r1p = &Q[(size_t)a1 * q];
        const int8_t* r2p = &Q[(size_t)a2 * q];
        for (int c = 0; c < q; ++c) {
            if (c == a1 || c == a2) continue;
            int8_t v1 = (int8_t)(s1 * r1p[c]);
            int8_t v2 = (int8_t)(s2 * r2p[c]);
            for (int k = 0; k < levels[2].nb; ++k) {
                if (v1 == levels[2].row1_sign[k] && v2 == levels[2].row2_sign[k]) {
                    init_b[k].push_back(c);
                    break;
                }
            }
        }
        for (int k = 0; k < levels[2].nb; ++k) {
            if ((int)init_b[k].size() < levels[2].req[k]) return false;
        }

        uint64_t nodes = 0;
        auto dfs = [&](auto&& self, int d, const std::array<std::vector<int>, 12>& cur_b) -> bool {
            if (++nodes > node_limit) return false;
            if (d == 11) {
                for (int k = 0; k < 12; ++k) chosen_cols[k] = cur_b[k][0];
                return true;
            }
            const H12Level& L = levels[d];
            const H12Level& Lnext = levels[d + 1];
            int tot = 0;
            for (int k = 0; k < L.nb; ++k) tot += (int)cur_b[k].size();

            int rem_steps = 11 - (d + 1);
            double one_minus_p = (rem_steps == 0) ? 0.0 : (1.0 - std::ldexp(1.0, -rem_steps));

            std::vector<Cand> cands;
            cands.reserve(256);

            auto eval_row = [&](int r) -> bool {
                const int8_t* rp = &Q[(size_t)r * q];
                // Count matches for +1 and -1 in one pass per bucket
                int cnt_pos[12], cnt_neg[12];
                for (int k = 0; k < L.nb; ++k) {
                    int cp = 0, cn = 0;
                    for (int c : cur_b[k]) {
                        int8_t v = rp[c];
                        if (v == 1) ++cp;
                        else if (v == -1) ++cn;
                    }
                    cnt_pos[k] = cp;
                    cnt_neg[k] = cn;
                }
                for (int sign_idx = 0; sign_idx < 2; ++sign_idx) {
                    int8_t s = (sign_idx == 0) ? 1 : -1;
                    bool ok = true;
                    double bad = 0.0;
                    for (int k = 0; k < L.nb; ++k) {
                        int m_p = (s == 1) ? cnt_pos[k] : cnt_neg[k];
                        int m_n = (s == 1) ? cnt_neg[k] : cnt_pos[k];
                        int cp = L.child_pos[k];
                        if (cp != -1) {
                            if (m_p < Lnext.req[cp]) {
                                ok = false;
                                break;
                            }
                            if (rem_steps > 0) {
                                bad += std::pow(one_minus_p, (double)m_p / (double)Lnext.req[cp]);
                            }
                        }
                        int cn = L.child_neg[k];
                        if (cn != -1) {
                            if (m_n < Lnext.req[cn]) {
                                ok = false;
                                break;
                            }
                            if (rem_steps > 0) {
                                bad += std::pow(one_minus_p, (double)m_n / (double)Lnext.req[cn]);
                            }
                        }
                    }
                    if (ok) {
                        if (rem_steps == 0) {
                            // Immediate depth-11 solution!
                            chosen_rows[d + 1] = r;
                            for (int k = 0; k < L.nb; ++k) {
                                int cp = L.child_pos[k];
                                int cn = L.child_neg[k];
                                for (int c : cur_b[k]) {
                                    int8_t v = rp[c];
                                    if (v == s && cp != -1) chosen_cols[cp] = c;
                                    else if (v == -s && cn != -1) chosen_cols[cn] = c;
                                }
                            }
                            return true;
                        }
                        cands.push_back({bad, r, s});
                    }
                }
                return false;
            };

            int start = (int)(rng() % q);
            int limit_r = (sample_cands && tot > 200 && q > 250) ? 80 : q;
            int checked = 0;
            for (int off = 0; off < q && checked < limit_r; ++off) {
                int r = start + off;
                if (r >= q) r -= q;
                if (used[r]) continue;
                ++checked;
                if (eval_row(r)) return true;
            }
            if (cands.empty() && limit_r < q) {
                for (int off = checked; off < q; ++off) {
                    int r = start + off;
                    if (r >= q) r -= q;
                    if (used[r]) continue;
                    if (eval_row(r)) return true;
                }
            }
            if (cands.empty()) return false;

            std::sort(cands.begin(), cands.end(),
                      [](const Cand& x, const Cand& y) { return x.badness < y.badness; });

            std::array<std::vector<int>, 12> next_b;
            for (const auto& cand : cands) {
                int r = cand.r;
                int8_t s = cand.s;
                const int8_t* rp = &Q[(size_t)r * q];
                for (int j = 0; j < Lnext.nb; ++j) next_b[j].clear();
                for (int k = 0; k < L.nb; ++k) {
                    int cp = L.child_pos[k];
                    int cn = L.child_neg[k];
                    for (int c : cur_b[k]) {
                        int8_t v = rp[c];
                        if (v == s && cp != -1) next_b[cp].push_back(c);
                        else if (v == -s && cn != -1) next_b[cn].push_back(c);
                    }
                }
                used[r] = 1;
                chosen_rows[d + 1] = r;
                if (self(self, d + 1, next_b)) return true;
                used[r] = 0;
                if (nodes > node_limit) return false;
            }
            return false;
        };

        if (dfs(dfs, 2, init_b)) {
            std::vector<int> fin_rows(chosen_rows + 1, chosen_rows + 12);
            std::vector<int> fin_cols(chosen_cols, chosen_cols + 12);
            return projective_to_affine(gf, fin_rows, fin_cols, aff_A, aff_B);
        }
        return false;
    };

    // Fast guided restarts
    for (int trial = 0; trial < 40; ++trial) {
        int a1 = (trial == 0) ? 0 : (int)(rng() % q);
        int a2 = (trial == 0) ? 1 : (int)(rng() % q);
        while (a2 == a1) a2 = (int)(rng() % q);
        int s1 = (trial & 1) ? -1 : 1;
        int s2 = (trial & 2) ? -1 : 1;
        if (run_attempt(a1, a2, s1, s2, 50000ULL, true)) return true;
    }
    // Unlimited fallback
    return run_attempt(0, 1, 1, 1, 50000000ULL, false);
}

// ---------------------------------------------------------------------------
// Component 4b: Order-12 solver for large fields (q > 1500) via 11-bit
// signature lookup and all 2048 XOR translates.
// ---------------------------------------------------------------------------
static bool find_order12_large(const GF& gf, const std::array<uint16_t, 12>& target_cols,
                               std::vector<int>& aff_A, std::vector<int>& aff_B) {
    int q = gf.q;
    std::mt19937 rng(314159265u ^ (uint32_t)(q * 1000003u));
    int col_of_sig[2048];
    uint64_t occ[32];
    int rows[11];

    for (int attempt = 0; attempt < 500; ++attempt) {
        for (int i = 0; i < 11; ++i) {
            while (true) {
                int r = (int)(rng() % q);
                bool dup = false;
                for (int j = 0; j < i; ++j) {
                    if (rows[j] == r) {
                        dup = true;
                        break;
                    }
                }
                if (!dup) {
                    rows[i] = r;
                    break;
                }
            }
        }
        std::fill(std::begin(col_of_sig), std::end(col_of_sig), -1);
        std::fill(std::begin(occ), std::end(occ), 0ULL);

        int scan = (gf.e > 1 || attempt >= 5) ? q : std::min(q, 4000);
        int start = (scan == q) ? 0 : (int)(rng() % q);

        if (gf.e == 1) {
            const int8_t* chi = gf.chi.data();
            for (int t = 0; t < scan; ++t) {
                int b = start + t;
                if (b >= q) b -= q;
                bool is_row = false;
                uint16_t sig = 0;
                for (int r = 0; r < 11; ++r) {
                    int d = rows[r] - b;
                    if (d == 0) {
                        is_row = true;
                        break;
                    }
                    if (d < 0) d += q;
                    if (chi[d] == 1) sig |= (uint16_t)(1u << r);
                }
                if (is_row) continue;
                if (col_of_sig[sig] == -1) {
                    col_of_sig[sig] = b;
                    occ[sig >> 6] |= (1ULL << (sig & 63));
                }
            }
        } else {
            for (int b = 0; b < q; ++b) {
                bool is_row = false;
                uint16_t sig = 0;
                for (int r = 0; r < 11; ++r) {
                    if (rows[r] == b) {
                        is_row = true;
                        break;
                    }
                    if (gf.chi_sub(rows[r], b) == 1) sig |= (uint16_t)(1u << r);
                }
                if (is_row) continue;
                if (col_of_sig[sig] == -1) {
                    col_of_sig[sig] = b;
                    occ[sig >> 6] |= (1ULL << (sig & 63));
                }
            }
        }

        for (uint16_t w = 0; w < 2048; ++w) {
            bool ok = true;
            for (int j = 0; j < 12; ++j) {
                uint16_t s = w ^ target_cols[j];
                if (!((occ[s >> 6] >> (s & 63)) & 1ULL)) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                std::vector<int> fin_rows(rows, rows + 11);
                std::vector<int> fin_cols(12);
                for (int j = 0; j < 12; ++j) fin_cols[j] = col_of_sig[w ^ target_cols[j]];
                if (projective_to_affine(gf, fin_rows, fin_cols, aff_A, aff_B)) {
                    return true;
                }
            }
        }
    }
    return false;
}

// ---------------------------------------------------------------------------
// Component 3b: Full verification of the lifted BH(564, 47) matrix (Sec 2.2)
// ---------------------------------------------------------------------------
static bool verify_bh_564_47(const std::vector<int>& A, const std::vector<int>& B) {
    constexpr int p = 47;
    constexpr int h = 12;
    constexpr int N = h * p; // 564
    int inv_diff[h][h];
    for (int i = 0; i < h; ++i) {
        for (int j = 0; j < h; ++j) {
            int d = (A[i] - B[j]) % p;
            if (d < 0) d += p;
            if (d == 0) return false;
            inv_diff[i][j] = mod_inv(d, p);
        }
    }
    std::vector<uint8_t> E((size_t)N * N);
    for (int i = 0; i < h; ++i) {
        for (int x = 0; x < p; ++x) {
            int r = i * p + x;
            uint8_t* er = &E[(size_t)r * N];
            for (int j = 0; j < h; ++j) {
                int c_inv = inv_diff[i][j];
                for (int y = 0; y < p; ++y) {
                    int d = x - y;
                    int e = (int)((1LL * d * d * c_inv) % p);
                    er[j * p + y] = (uint8_t)e;
                }
            }
        }
    }
    int cnt[p];
    for (int r1 = 0; r1 < N; ++r1) {
        const uint8_t* e1 = &E[(size_t)r1 * N];
        for (int r2 = r1 + 1; r2 < N; ++r2) {
            const uint8_t* e2 = &E[(size_t)r2 * N];
            std::fill(cnt, cnt + p, 0);
            for (int c = 0; c < N; ++c) {
                int d = (int)e1[c] - (int)e2[c];
                if (d < 0) d += p;
                cnt[d]++;
            }
            for (int v = 0; v < p; ++v) {
                if (cnt[v] != h) return false;
            }
        }
    }
    return true;
}

// ---------------------------------------------------------------------------
// Component 5: Exhaustive Order-16 search (Section 5, for 32 <= q <= 127)
// Uses Hall's classification property: every H_16 or its transpose has 8 rows
// forming two copies of W_8 on its 16 columns.
// ---------------------------------------------------------------------------
struct Order16SearchResult {
    bool found = false;
    uint64_t eight_row_choices = 0;
    uint64_t col_choices = 0;
    uint64_t eight_more_rows_hits = 0;
    std::vector<int> aff_A, aff_B;
};

static bool find_8_clique(const std::vector<Bits128>& adj, int m, int out_clique[8]) {
    auto dfs = [&](auto&& self, int depth, Bits128 avail) -> bool {
        if (depth == 8) return true;
        int need = 8 - depth;
        if (avail.popcount() < need) return false;
        int verts[128];
        int nv = avail.extract(verts);
        Bits128 rem = avail;
        for (int idx = 0; idx <= nv - need; ++idx) {
            int v = verts[idx];
            rem.clear(v);
            out_clique[depth] = v;
            if (self(self, depth + 1, rem & adj[v])) return true;
        }
        return false;
    };
    Bits128 all_v;
    for (int i = 0; i < m; ++i) all_v.set(i);
    return dfs(dfs, 0, all_v);
}

static Order16SearchResult search_order16_exact(const GF& gf) {
    Order16SearchResult res;
    int q = gf.q;
    std::vector<Bits128> pos(q), neg(q);
    for (int r = 0; r < q; ++r) {
        for (int c = 0; c < q; ++c) {
            int8_t v = gf.chi_sub(r, c);
            if (v == 1) pos[r].set(c);
            else if (v == -1) neg[r].set(c);
        }
    }
    // Precompute opp_rows[x][y]: rows r with chi(r-x)*chi(r-y) == -1
    std::vector<Bits128> opp_rows((size_t)q * q);
    for (int x = 0; x < q; ++x) {
        for (int y = x + 1; y < q; ++y) {
            Bits128 m;
            for (int r = 0; r < q; ++r) {
                if (gf.chi_sub(r, x) * gf.chi_sub(r, y) == -1) m.set(r);
            }
            opp_rows[(size_t)x * q + y] = m;
            opp_rows[(size_t)y * q + x] = m;
        }
    }

    Bits128 all_q;
    for (int r = 0; r < q; ++r) all_q.set(r);

    // Precompute canonical cross-ratio representatives a in F_q \ {0, 1}
    std::vector<int> canon_a;
    for (int a = 2; a < q; ++a) {
        int ia = gf.inv(a);
        int oma = gf.sub(1, a);
        int ioma = gf.inv(oma);
        int cr[6] = {a, ia, oma, ioma, gf.sub(1, ia), gf.sub(1, ioma)};
        int mn = cr[0];
        for (int i = 1; i < 6; ++i) mn = std::min(mn, cr[i]);
        if (a == mn) canon_a.push_back(a);
    }

    // Bucket index k in 0..7:
    //   bit 0: Q(0,c) == +1  (s0 = (k&1) ? +1 : -1)
    //   bit 1: Q(1,c) == +1  (s1 = (k&2) ? +1 : -1)
    //   bit 2: Q(b,c) == +1  (s2 = (k&4) ? +1 : -1)
    // Desired products on bucket k:
    //   row a  (011): s0*s1
    //   row r5 (101): s0*s2
    //   row r6 (110): s1*s2
    //   row r7 (111): s0*s1*s2
    int prod01[8], prod02[8], prod12[8], prod012[8];
    for (int k = 0; k < 8; ++k) {
        int s0 = (k & 1) ? 1 : -1;
        int s1 = (k & 2) ? 1 : -1;
        int s2 = (k & 4) ? 1 : -1;
        prod01[k] = s0 * s1;
        prod02[k] = s0 * s2;
        prod12[k] = s1 * s2;
        prod012[k] = s0 * s1 * s2;
    }

    // 4 sets from rows 0 and 1
    Bits128 base4[4];
    base4[0] = neg[0] & neg[1]; // s0=-1, s1=-1 (s0*s1=+1)
    base4[1] = pos[0] & neg[1]; // s0=+1, s1=-1 (s0*s1=-1)
    base4[2] = neg[0] & pos[1]; // s0=-1, s1=+1 (s0*s1=-1)
    base4[3] = pos[0] & pos[1]; // s0=+1, s1=+1 (s0*s1=+1)

    struct Row5Cand {
        int r;
        int eps;
        Bits128 B5[8];
    };
    struct RowCand {
        int r;
        int eps;
    };

    std::vector<Row5Cand> L5;
    std::vector<RowCand> L6, L7;
    L5.reserve(256);
    L6.reserve(256);
    L7.reserve(256);

    int elems[8][128];
    int sz[8];
    int ord[8];
    int px[8], py[8];

    for (int a : canon_a) {
        for (int eps_a : {1, -1}) {
            Bits128 S[4];
            bool ok_a = true;
            for (int k2 = 0; k2 < 4; ++k2) {
                int want = eps_a * prod01[k2];
                S[k2] = base4[k2] & ((want == 1) ? pos[a] : neg[a]);
                if (S[k2].popcount() < 4) {
                    ok_a = false;
                    break;
                }
            }
            if (!ok_a) continue;

            for (int b = 2; b < q; ++b) {
                if (b == a) continue;
                Bits128 B[8];
                bool ok_b = true;
                for (int k2 = 0; k2 < 4; ++k2) {
                    B[k2] = S[k2] & neg[b];
                    B[k2 + 4] = S[k2] & pos[b];
                    if (B[k2].popcount() < 2 || B[k2 + 4].popcount() < 2) {
                        ok_b = false;
                        break;
                    }
                }
                if (!ok_b) continue;

                L5.clear();
                L6.clear();
                L7.clear();
                for (int r = b + 1; r < q; ++r) {
                    if (r == a) continue;
                    for (int eps : {1, -1}) {
                        // Test r as r5 (101)
                        {
                            Row5Cand c5;
                            c5.r = r;
                            c5.eps = eps;
                            bool ok = true;
                            for (int k = 0; k < 8; ++k) {
                                int want = eps * prod02[k];
                                c5.B5[k] = B[k] & ((want == 1) ? pos[r] : neg[r]);
                                if (c5.B5[k].popcount() < 2) {
                                    ok = false;
                                    break;
                                }
                            }
                            if (ok) L5.push_back(c5);
                        }
                        // Test r as r6 (110)
                        {
                            bool ok = true;
                            for (int k = 0; k < 8; ++k) {
                                int want = eps * prod12[k];
                                if ((B[k] & ((want == 1) ? pos[r] : neg[r])).popcount() < 2) {
                                    ok = false;
                                    break;
                                }
                            }
                            if (ok) L6.push_back({r, eps});
                        }
                        // Test r as r7 (111)
                        {
                            bool ok = true;
                            for (int k = 0; k < 8; ++k) {
                                int want = eps * prod012[k];
                                if ((B[k] & ((want == 1) ? pos[r] : neg[r])).popcount() < 2) {
                                    ok = false;
                                    break;
                                }
                            }
                            if (ok) L7.push_back({r, eps});
                        }
                    }
                }
                if (L5.empty() || L6.empty() || L7.empty()) continue;

                Bits128 B56[8], B567[8];
                for (const auto& c5 : L5) {
                    for (const auto& c6 : L6) {
                        if (c6.r == c5.r) continue;
                        bool ok6 = true;
                        for (int k = 0; k < 8; ++k) {
                            int want = c6.eps * prod12[k];
                            B56[k] = c5.B5[k] & ((want == 1) ? pos[c6.r] : neg[c6.r]);
                            if (B56[k].popcount() < 2) {
                                ok6 = false;
                                break;
                            }
                        }
                        if (!ok6) continue;

                        for (const auto& c7 : L7) {
                            if (c7.r == c5.r || c7.r == c6.r) continue;
                            bool ok7 = true;
                            for (int k = 0; k < 8; ++k) {
                                int want = c7.eps * prod012[k];
                                B567[k] = B56[k] & ((want == 1) ? pos[c7.r] : neg[c7.r]);
                                int cnt = B567[k].popcount();
                                if (cnt < 2) {
                                    ok7 = false;
                                    break;
                                }
                                sz[k] = cnt;
                            }
                            if (!ok7) continue;

                            res.eight_row_choices++;
                            uint64_t ways = 1;
                            for (int k = 0; k < 8; ++k) {
                                ways *= (uint64_t)(sz[k] * (sz[k] - 1) / 2);
                                ord[k] = k;
                                B567[k].extract(elems[k]);
                            }
                            res.col_choices += ways;

                            // Sort buckets by increasing size so small buckets prune earliest
                            std::sort(ord, ord + 8, [&](int i, int j) { return sz[i] < sz[j]; });

                            Bits128 init_elig = all_q;
                            init_elig.clear(0);
                            init_elig.clear(1);
                            init_elig.clear(a);
                            init_elig.clear(b);
                            init_elig.clear(c5.r);
                            init_elig.clear(c6.r);
                            init_elig.clear(c7.r);

                            int extra_rows[8];
                            auto search_pairs = [&](auto&& self, int depth, Bits128 elig) -> bool {
                                if (depth == 8) {
                                    res.eight_more_rows_hits++;
                                    int er[128];
                                    int m = elig.extract(er);
                                    uint8_t sig[128];
                                    for (int i = 0; i < m; ++i) {
                                        uint8_t s = 0;
                                        for (int k = 0; k < 8; ++k) {
                                            if (gf.chi_sub(er[i], px[k]) == 1) s |= (uint8_t)(1u << k);
                                        }
                                        sig[i] = s;
                                    }
                                    std::vector<Bits128> adj(m);
                                    for (int i = 0; i < m; ++i) {
                                        for (int j = i + 1; j < m; ++j) {
                                            if (std::popcount((uint8_t)(sig[i] ^ sig[j])) == 4) {
                                                adj[i].set(j);
                                                adj[j].set(i);
                                            }
                                        }
                                    }
                                    int clq[8];
                                    if (find_8_clique(adj, m, clq)) {
                                        for (int i = 0; i < 8; ++i) extra_rows[i] = er[clq[i]];
                                        return true;
                                    }
                                    return false;
                                }
                                int k = ord[depth];
                                int n = sz[k];
                                const int* el = elems[k];
                                for (int i = 0; i < n; ++i) {
                                    int x = el[i];
                                    const Bits128* orow = &opp_rows[(size_t)x * q];
                                    for (int j = i + 1; j < n; ++j) {
                                        int y = el[j];
                                        Bits128 nelig = elig & orow[y];
                                        if (nelig.popcount() < 8) continue;
                                        px[k] = x;
                                        py[k] = y;
                                        if (self(self, depth + 1, nelig)) return true;
                                    }
                                }
                                return false;
                            };

                            if (search_pairs(search_pairs, 0, init_elig)) {
                                std::vector<int> fin_rows = {0, 1, a, b, c5.r, c6.r, c7.r};
                                for (int i = 0; i < 8; ++i) fin_rows.push_back(extra_rows[i]);
                                std::vector<int> fin_cols;
                                fin_cols.reserve(16);
                                for (int k = 0; k < 8; ++k) {
                                    fin_cols.push_back(px[k]);
                                    fin_cols.push_back(py[k]);
                                }
                                projective_to_affine(gf, fin_rows, fin_cols, res.aff_A, res.aff_B);
                                res.found = true;
                                return res;
                            }
                        }
                    }
                }
            }
        }
    }
    return res;
}

// ---------------------------------------------------------------------------
// Printed certificates from Appendix A (Table 1) and Section 5
// ---------------------------------------------------------------------------
struct PrintedCert {
    int p;
    std::vector<int> A;
    std::vector<int> B;
};

static std::vector<PrintedCert> get_table1_certs() {
    return {
        {47,  {2, 3, 18, 20, 23, 28, 32, 36, 38, 41, 43, 46},
              {5, 6, 13, 14, 21, 26, 30, 34, 37, 39, 42, 44}},
        {53,  {0, 2, 10, 12, 14, 17, 26, 35, 37, 41, 51, 52},
              {5, 7, 13, 21, 22, 25, 28, 31, 32, 43, 47, 49}},
        {59,  {4, 11, 15, 18, 26, 31, 33, 35, 45, 47, 53, 58},
              {1, 5, 13, 14, 17, 21, 23, 34, 46, 49, 52, 54}},
        {61,  {1, 9, 13, 28, 31, 35, 37, 47, 54, 56, 57, 59},
              {4, 5, 7, 18, 24, 27, 30, 46, 49, 51, 52, 53}},
        {67,  {1, 4, 12, 13, 14, 29, 34, 37, 42, 48, 49, 52},
              {2, 7, 10, 17, 22, 24, 26, 32, 35, 45, 57, 58}},
        {71,  {2, 3, 4, 10, 11, 15, 41, 44, 52, 61, 62, 70},
              {0, 5, 13, 18, 23, 24, 28, 29, 35, 37, 47, 64}},
        {73,  {1, 4, 8, 21, 22, 30, 32, 37, 42, 44, 60, 64},
              {5, 6, 19, 28, 34, 35, 40, 48, 50, 53, 59, 61}},
        {79,  {1, 6, 14, 17, 23, 40, 51, 55, 59, 66, 67, 75},
              {5, 22, 25, 30, 32, 36, 37, 38, 58, 60, 61, 70}},
        {83,  {2, 24, 41, 43, 45, 56, 58, 63, 65, 69, 79, 82},
              {3, 7, 9, 14, 16, 27, 29, 31, 48, 70, 73, 76}},
        {89,  {2, 44, 55, 58, 62, 67, 68, 69, 71, 76, 78, 88},
              {9, 11, 14, 28, 30, 32, 39, 48, 60, 63, 70, 77}},
        {97,  {1, 6, 15, 16, 35, 40, 42, 46, 58, 61, 75, 90},
              {2, 11, 13, 17, 23, 25, 29, 45, 67, 70, 89, 94}},
        {101, {3, 7, 28, 46, 51, 67, 80, 88, 94, 95, 97, 100},
              {1, 5, 11, 13, 17, 20, 23, 27, 38, 45, 61, 75}},
        {103, {1, 5, 23, 24, 28, 31, 46, 52, 56, 74, 87, 88},
              {8, 30, 32, 36, 41, 59, 60, 62, 64, 71, 73, 82}},
        {107, {7, 13, 36, 43, 49, 53, 54, 58, 86, 89, 97, 106},
              {10, 12, 16, 20, 24, 31, 34, 44, 50, 67, 73, 92}},
        {109, {1, 5, 7, 11, 39, 45, 55, 59, 63, 77, 86, 97},
              {9, 12, 22, 50, 57, 58, 70, 78, 98, 102, 103, 104}},
        {113, {2, 13, 22, 28, 49, 51, 66, 68, 87, 90, 94, 112},
              {5, 23, 24, 55, 60, 69, 79, 80, 86, 89, 93, 101}},
        {127, {1, 19, 46, 51, 58, 80, 86, 96, 107, 110, 112, 123},
              {4, 47, 52, 71, 76, 78, 79, 85, 91, 99, 103, 104}},
        {131, {18, 31, 33, 34, 65, 68, 69, 70, 87, 106, 122, 124},
              {8, 29, 39, 66, 74, 78, 89, 95, 101, 107, 119, 130}},
        {137, {5, 16, 20, 27, 34, 44, 58, 61, 70, 104, 127, 136},
              {6, 14, 38, 42, 53, 79, 88, 100, 103, 121, 125, 134}},
        {139, {1, 18, 42, 60, 61, 62, 65, 89, 96, 102, 114, 124},
              {21, 24, 26, 31, 35, 48, 51, 57, 70, 80, 119, 133}},
        {149, {11, 30, 47, 48, 56, 69, 74, 94, 101, 108, 115, 148},
              {5, 32, 50, 53, 63, 78, 83, 92, 100, 113, 130, 145}},
        {151, {1, 10, 18, 32, 35, 51, 53, 63, 118, 122, 123, 129},
              {14, 26, 33, 48, 69, 77, 94, 119, 139, 142, 146, 150}},
        {157, {1, 5, 12, 19, 60, 63, 67, 71, 92, 123, 128, 144},
              {32, 37, 55, 70, 77, 87, 98, 102, 125, 130, 139, 147}},
        {163, {1, 42, 58, 64, 78, 104, 123, 125, 126, 130, 136, 154},
              {16, 26, 29, 34, 35, 41, 52, 54, 74, 82, 96, 113}},
        {167, {3, 27, 29, 46, 66, 83, 107, 123, 153, 155, 157, 166},
              {1, 58, 63, 70, 95, 98, 116, 127, 137, 142, 151, 161}},
        {173, {23, 43, 46, 87, 91, 111, 120, 135, 159, 164, 166, 172},
              {12, 56, 58, 115, 118, 141, 143, 149, 154, 155, 165, 168}},
        {179, {11, 15, 40, 47, 65, 99, 113, 119, 134, 139, 144, 178},
              {14, 71, 73, 81, 82, 89, 90, 92, 112, 162, 165, 176}},
        {181, {1, 43, 48, 65, 73, 93, 104, 105, 120, 132, 149, 153},
              {10, 14, 38, 53, 85, 98, 108, 116, 118, 129, 138, 179}},
        {191, {0, 1, 28, 32, 63, 78, 90, 106, 112, 142, 143, 190},
              {3, 25, 46, 77, 82, 108, 109, 119, 121, 122, 148, 157}},
        {193, {1, 20, 25, 37, 39, 84, 108, 136, 159, 170, 188, 191},
              {10, 26, 61, 68, 71, 98, 106, 115, 126, 141, 162, 174}},
        {197, {16, 59, 102, 121, 127, 136, 138, 144, 168, 192, 195, 196},
              {9, 27, 29, 42, 44, 58, 67, 75, 84, 112, 124, 148}}
    };
}

// ---------------------------------------------------------------------------
// Main verification driver
// ---------------------------------------------------------------------------
int main() {
    bool all_ok = true;
    std::vector<std::string> failures;

    // 1. Self-contained proof of uniqueness of real H_12
    auto uniq = verify_H12_uniqueness();
    std::cout << "[1] H_12 uniqueness: candidates=" << uniq.num_candidates
              << " cliques=" << uniq.num_cliques
              << " orbit=" << uniq.orbit_size
              << " unique=" << (uniq.unique ? "YES" : "NO") << "\n";
    if (!uniq.unique) {
        all_ok = false;
        failures.push_back("H12 uniqueness failed");
    }

    auto levels = build_H12_levels(uniq.H12);
    std::array<uint16_t, 12> target_cols{};
    for (int c = 0; c < 12; ++c) {
        uint16_t sig = 0;
        for (int r = 1; r <= 11; ++r) {
            if ((uniq.H12[r] >> c) & 1u) sig |= (uint16_t)(1u << (r - 1));
        }
        target_cols[c] = sig;
    }

    // 2. Exhaustive order-12 exclusion for q in {25, 27, 29, 31, 37, 41, 43, 49}
    const std::vector<int> o12_neg_fields = {25, 27, 29, 31, 37, 41, 43, 49};
    int o12_excl_passed = 0;
    uint64_t o12_excl_states = 0;
    for (int q : o12_neg_fields) {
        auto [p, e] = odd_prime_power(q);
        GF gf;
        gf.init(p, e);
        auto ex = search_order12_exact(gf, levels);
        o12_excl_states += ex.states;
        std::cout << "[2] Order-12 exclusion q=" << q << " (p=" << p << "^" << e
                  << "): found=" << (ex.found ? "YES" : "NO")
                  << " states=" << ex.states << "\n";
        if (ex.found) {
            all_ok = false;
            failures.push_back("Unexpected order-12 section at q=" + std::to_string(q));
        } else {
            ++o12_excl_passed;
        }
    }

    // 3. Verify all 31 printed order-12 certificates (47..197) + BH(564, 47)
    auto table1 = get_table1_certs();
    int table1_ok = 0;
    std::set<int> verified_o12_primes;
    for (const auto& cert : table1) {
        if (!is_prime_int(cert.p)) {
            all_ok = false;
            failures.push_back("Non-prime in Table 1: " + std::to_string(cert.p));
            continue;
        }
        GF gf;
        gf.init(cert.p, 1);
        bool ok = verify_affine_section(gf, cert.A, cert.B, 12);
        if (ok) {
            ++table1_ok;
            verified_o12_primes.insert(cert.p);
        } else {
            all_ok = false;
            failures.push_back("Printed Table 1 cert failed at p=" + std::to_string(cert.p));
        }
    }
    bool bh564_ok = verify_bh_564_47(table1[0].A, table1[0].B);
    std::cout << "[3] Table 1 printed order-12 certs: " << table1_ok << "/" << table1.size()
              << "; BH(564,47) exact check: " << (bh564_ok ? "OK" : "FAIL") << "\n";
    if (!bh564_ok) {
        all_ok = false;
        failures.push_back("BH(564,47) verification failed");
    }

    // 4. Construct and verify affine order-12 sections for all remaining odd
    //    prime powers q in [47, 22539] \ {49}.
    constexpr int THRESH12 = (12 - 1) * ((1 << 11) + 1); // 22539
    int o12_primes_total = 0, o12_primes_ok = 0;
    int o12_pp_total = 0, o12_pp_ok = 0;
    for (int q = 47; q <= THRESH12; q += 2) {
        if (q == 49) continue;
        auto [p, e] = odd_prime_power(q);
        if (p == 0) continue;
        if (e == 1) ++o12_primes_total;
        else ++o12_pp_total;

        if (e == 1 && verified_o12_primes.count(q)) {
            ++o12_primes_ok;
            continue;
        }

        GF gf;
        gf.init(p, e);
        std::vector<int> A, B;
        bool found = (q <= 1500) ? find_order12_small(gf, levels, A, B)
                                 : find_order12_large(gf, target_cols, A, B);
        bool ok = found && verify_affine_section(gf, A, B, 12);
        if (ok) {
            if (e == 1) ++o12_primes_ok;
            else ++o12_pp_ok;
        } else {
            all_ok = false;
            failures.push_back("Order-12 construction failed at q=" + std::to_string(q));
            std::cout << "[4] FAIL order-12 at q=" << q << "\n";
        }
    }
    std::cout << "[4] Order-12 positive range [47," << THRESH12 << "]\\{49}: "
              << "primes=" << o12_primes_ok << "/" << o12_primes_total
              << " proper_prime_powers=" << o12_pp_ok << "/" << o12_pp_total << "\n";

    // 5. Exhaustive order-16 exclusion for all odd prime powers q in [32, 126]
    int o16_excl_total = 0, o16_excl_passed = 0;
    uint64_t o16_prime_8rows = 0, o16_prime_cols = 0, o16_prime_8hits = 0;
    uint64_t o16_pp_8rows = 0, o16_pp_cols = 0;
    for (int q = 33; q < 127; q += 2) {
        auto [p, e] = odd_prime_power(q);
        if (p == 0) continue;
        ++o16_excl_total;
        GF gf;
        gf.init(p, e);
        auto r16 = search_order16_exact(gf);
        if (e == 1) {
            o16_prime_8rows += r16.eight_row_choices;
            o16_prime_cols += r16.col_choices;
            o16_prime_8hits += r16.eight_more_rows_hits;
        } else {
            o16_pp_8rows += r16.eight_row_choices;
            o16_pp_cols += r16.col_choices;
        }
        std::cout << "[5] Order-16 exclusion q=" << q << " (" << p << "^" << e
                  << "): 8rows=" << r16.eight_row_choices
                  << " cols=" << r16.col_choices
                  << " 8more=" << r16.eight_more_rows_hits
                  << " found=" << (r16.found ? "YES" : "NO") << "\n";
        if (r16.found) {
            all_ok = false;
            failures.push_back("Unexpected order-16 section at q=" + std::to_string(q));
        } else {
            ++o16_excl_passed;
        }
    }

    // Verify printed order-16 certificate at p = 127 (Section 5)
    const std::vector<int> A127 = {0, 42, 63, 32, 16, 84, 24, 26, 126, 53, 90, 70, 2, 57, 68, 23};
    const std::vector<int> B127 = {109, 17, 120, 107, 61, 92, 78, 36, 105, 79, 3, 13, 19, 112, 110, 76};
    GF gf127;
    gf127.init(127, 1);
    bool cert127_ok = verify_affine_section(gf127, A127, B127, 16);
    std::cout << "[5] Printed order-16 cert at p=127: " << (cert127_ok ? "OK" : "FAIL") << "\n";
    if (!cert127_ok) {
        all_ok = false;
        failures.push_back("Printed p=127 order-16 cert failed");
    }

    // 6. NEGATIVE CONTROLS
    // (a) Corrupted p=47 order-12 certificate (replace B[0]=5 with unused 0) -> must be rejected
    GF gf47;
    gf47.init(47, 1);
    std::vector<int> B47_corrupt = table1[0].B;
    B47_corrupt[0] = 0;
    bool ctrl_cert47_rejected = !verify_affine_section(gf47, table1[0].A, B47_corrupt, 12);

    // (b) Corrupted p=127 order-16 certificate (replace B[0]=109 with unused 1) -> must be rejected
    std::vector<int> B127_corrupt = B127;
    B127_corrupt[0] = 1;
    bool ctrl_cert127_rejected = !verify_affine_section(gf127, A127, B127_corrupt, 16);

    // (c) Shifted value for order-12 exclusion: run exact exclusion on q=47 -> must reject absence
    auto ctrl_o12_47 = search_order12_exact(gf47, levels);
    bool ctrl_o12_shift_rejected =
        ctrl_o12_47.found && verify_affine_section(gf47, ctrl_o12_47.aff_A, ctrl_o12_47.aff_B, 12);

    // (d) Shifted value for order-16 exclusion: run exact exclusion on q=127 -> must reject absence
    auto ctrl_o16_127 = search_order16_exact(gf127);
    bool ctrl_o16_shift_rejected =
        ctrl_o16_127.found && verify_affine_section(gf127, ctrl_o16_127.aff_A, ctrl_o16_127.aff_B, 16);

    bool control_rejected = ctrl_cert47_rejected && ctrl_cert127_rejected &&
                            ctrl_o12_shift_rejected && ctrl_o16_shift_rejected;
    std::cout << "[6] Negative controls: corrupt_cert47=" << (ctrl_cert47_rejected ? "REJECTED" : "ACCEPTED")
              << " corrupt_cert127=" << (ctrl_cert127_rejected ? "REJECTED" : "ACCEPTED")
              << " shift_o12_q47=" << (ctrl_o12_shift_rejected ? "REJECTED" : "ACCEPTED")
              << " shift_o16_q127=" << (ctrl_o16_shift_rejected ? "REJECTED" : "ACCEPTED") << "\n";

    // Final JSON summary (last line of stdout)
    std::ostringstream nums;
    nums << "H12_cliques=" << uniq.num_cliques
         << ", H12_orbit=" << uniq.orbit_size
         << ", o12_excl=" << o12_excl_passed << "/8"
         << ", o12_table1=" << table1_ok << "/31"
         << ", BH564_47=" << (bh564_ok ? "ok" : "fail")
         << ", o12_primes_le_22539=" << o12_primes_ok << "/" << o12_primes_total
         << ", o12_pp_le_22539=" << o12_pp_ok << "/" << o12_pp_total
         << ", o16_excl=" << o16_excl_passed << "/" << o16_excl_total
         << ", o16_prime_8rows=" << o16_prime_8rows
         << ", o16_prime_cols=" << o16_prime_cols
         << ", o16_prime_8more=" << o16_prime_8hits
         << ", o16_pp_8rows=" << o16_pp_8rows
         << ", o16_pp_cols=" << o16_pp_cols
         << ", o16_cert127=" << (cert127_ok ? "ok" : "fail");
    if (!failures.empty()) {
        nums << ", first_failure=" << failures[0];
    }

    std::cout << "{"
              << "\"result\": \"" << (all_ok ? "HOLDS" : "FAILS") << "\", "
              << "\"checked\": \"H12 uniqueness; order-12 absence for all odd prime powers q<47 and q=49; order-12 existence for all 31 printed primes 47..197, BH(564,47), and all remaining odd prime powers q<=22539 (2473 primes + 50 proper prime powers); order-16 absence for all 23 odd prime powers 37<=q<=125 (19 primes + 4 proper prime powers) and printed p=127 certificate\", "
              << "\"not_checked\": \"Analytic proof of Theorem 3.1 for q>22539 and Hall's 1961 classification theorem (used to reduce order-16 exclusion to an 8-row double-Walsh half); separate Proposition 6.1 random-rectangle median bounds\", "
              << "\"control\": \"" << (control_rejected ? "REJECTED" : "ACCEPTED") << "\", "
              << "\"numbers\": \"" << nums.str() << "\""
              << "}\n";
    return all_ok && control_rejected ? 0 : 1;
}
