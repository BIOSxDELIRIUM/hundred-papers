// Independent exact-arithmetic verifier for:
// "EFX allocations for three types of goods: exact certificates for four agents
// up to 15 goods, five agents up to 12 goods and six agents up to 10 goods"
//
// Compile: g++ -O2 -std=c++20 -o verify_efx verify_efx.cpp
// Run:     ./verify_efx

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <memory>
#include <numeric>
#include <sstream>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {

using Clock = std::chrono::steady_clock;

struct Vec3 {
    int64_t x, y, z;
    bool operator==(const Vec3& o) const { return x == o.x && y == o.y && z == o.z; }
    bool operator<(const Vec3& o) const {
        if (x != o.x) return x < o.x;
        if (y != o.y) return y < o.y;
        return z < o.z;
    }
};

inline int64_t dot(const Vec3& a, const Vec3& b) {
    return a.x * b.x + a.y * b.y + a.z * b.z;
}

inline Vec3 cross(const Vec3& a, const Vec3& b) {
    return {
        a.y * b.z - a.z * b.y,
        a.z * b.x - a.x * b.z,
        a.x * b.y - a.y * b.x
    };
}

inline __int128 abs128(__int128 v) { return v < 0 ? -v : v; }

inline __int128 gcd128(__int128 a, __int128 b) {
    a = abs128(a);
    b = abs128(b);
    while (b != 0) {
        __int128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

inline Vec3 primitive(const Vec3& v) {
    int64_t g = std::gcd(std::gcd(std::abs(v.x), std::abs(v.y)), std::abs(v.z));
    if (g == 0) return {0, 0, 0};
    return {v.x / g, v.y / g, v.z / g};
}

inline void canonicalize_rays(std::vector<Vec3>& rays) {
    if (rays.empty()) return;
    int best = 0;
    for (int i = 1; i < static_cast<int>(rays.size()); ++i) {
        if (rays[i] < rays[best]) best = i;
    }
    if (best != 0) {
        std::rotate(rays.begin(), rays.begin() + best, rays.end());
    }
}

// Exact Sutherland-Hodgman clipping of a pointed 3D polyhedral cone (given by
// its extreme rays in positively oriented cyclic order) by the closed half-space
// {v : d . v >= 0}. Uses __int128 for intermediate combinations before primitive reduction.
std::vector<Vec3> clip_cone(const std::vector<Vec3>& rays, const Vec3& d) {
    const int k = static_cast<int>(rays.size());
    std::vector<int64_t> s(k);
    bool has_pos = false, has_neg = false;
    for (int i = 0; i < k; ++i) {
        s[i] = dot(d, rays[i]);
        if (s[i] > 0) has_pos = true;
        if (s[i] < 0) has_neg = true;
    }
    if (!has_pos || !has_neg) {
        std::cerr << "INTERNAL ERROR: clip_cone called with non-cutting plane\n";
        std::exit(2);
    }
    std::vector<Vec3> out;
    out.reserve(k + 1);
    for (int i = 0; i < k; ++i) {
        int j = (i + 1 == k) ? 0 : i + 1;
        if (s[i] >= 0) {
            out.push_back(rays[i]);
        }
        if ((s[i] > 0 && s[j] < 0) || (s[i] < 0 && s[j] > 0)) {
            __int128 a = abs128(static_cast<__int128>(s[j]));
            __int128 b = abs128(static_cast<__int128>(s[i]));
            __int128 px = a * rays[i].x + b * rays[j].x;
            __int128 py = a * rays[i].y + b * rays[j].y;
            __int128 pz = a * rays[i].z + b * rays[j].z;
            __int128 g = gcd128(gcd128(px, py), pz);
            if (g == 0) {
                std::cerr << "INTERNAL ERROR: zero intersection ray in clip_cone\n";
                std::exit(2);
            }
            px /= g;
            py /= g;
            pz /= g;
            if (px < 0 || py < 0 || pz < 0 ||
                px > 100000000LL || py > 100000000LL || pz > 100000000LL) {
                std::cerr << "INTERNAL ERROR: ray coordinate out of safe int32 range\n";
                std::exit(2);
            }
            out.push_back({static_cast<int64_t>(px),
                           static_cast<int64_t>(py),
                           static_cast<int64_t>(pz)});
        }
    }
    if (out.size() < 3) {
        std::cerr << "INTERNAL ERROR: clipped cone has fewer than 3 rays\n";
        std::exit(2);
    }
    return out;
}

struct Bits256 {
    uint64_t w[4] = {0, 0, 0, 0};
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool test(int i) const { return ((w[i >> 6] >> (i & 63)) & 1ULL) != 0; }
    inline bool empty() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }
    inline int popcount() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) +
               __builtin_popcountll(w[2]) + __builtin_popcountll(w[3]);
    }
    inline Bits256 operator&(const Bits256& o) const {
        Bits256 res;
        res.w[0] = w[0] & o.w[0];
        res.w[1] = w[1] & o.w[1];
        res.w[2] = w[2] & o.w[2];
        res.w[3] = w[3] & o.w[3];
        return res;
    }
    inline void operator&=(const Bits256& o) {
        w[0] &= o.w[0];
        w[1] &= o.w[1];
        w[2] &= o.w[2];
        w[3] &= o.w[3];
    }
};

struct InstancePrecomp {
    int m[3] = {0, 0, 0};
    int B0 = 0, B1 = 0, B2 = 0, B = 0, full_id = 0;
    int bx[256], by[256], bz[256], bsum[256];
    Bits256 le_mask[256];
    Bits256 ge_id_mask[256];
    int16_t sub_id[256][256];

    void init(int m0, int m1, int m2) {
        m[0] = m0; m[1] = m1; m[2] = m2;
        B0 = m0 + 1; B1 = m1 + 1; B2 = m2 + 1;
        B = B0 * B1 * B2;
        if (B > 256) {
            std::cerr << "INTERNAL ERROR: B > 256\n";
            std::exit(2);
        }
        full_id = B - 1;
        int idx = 0;
        for (int x = 0; x <= m0; ++x) {
            for (int y = 0; y <= m1; ++y) {
                for (int z = 0; z <= m2; ++z) {
                    bx[idx] = x;
                    by[idx] = y;
                    bz[idx] = z;
                    bsum[idx] = x + y + z;
                    ++idx;
                }
            }
        }
        for (int r = 0; r < B; ++r) {
            le_mask[r] = Bits256{};
            ge_id_mask[r] = Bits256{};
            for (int b = 0; b < B; ++b) {
                if (bx[b] <= bx[r] && by[b] <= by[r] && bz[b] <= bz[r]) {
                    le_mask[r].set(b);
                    sub_id[r][b] = static_cast<int16_t>(
                        ((bx[r] - bx[b]) * B1 + (by[r] - by[b])) * B2 + (bz[r] - bz[b]));
                } else {
                    sub_id[r][b] = -1;
                }
                if (b >= r) {
                    ge_id_mask[r].set(b);
                }
            }
        }
    }
};

struct ConeData {
    std::vector<Vec3> rays;
    int num_rays = 0;
    int B = 0;
    std::vector<int32_t> val;
    std::vector<int32_t> efx;
    std::vector<int32_t> maxv;

    inline const int32_t* val_row(int r) const { return val.data() + r * B; }
    inline const int32_t* efx_row(int r) const { return efx.data() + r * B; }
    inline const int32_t* maxv_row(int r) const { return maxv.data() + r * B; }
};

std::shared_ptr<const ConeData> make_cone_data(
    std::vector<Vec3> rays, const InstancePrecomp& P, bool strict_ef)
{
    canonicalize_rays(rays);
    auto cd = std::make_shared<ConeData>();
    cd->rays = std::move(rays);
    cd->num_rays = static_cast<int>(cd->rays.size());
    cd->B = P.B;
    const int nr = cd->num_rays;
    const int B = P.B;
    cd->val.resize(static_cast<size_t>(nr) * B);
    cd->efx.resize(static_cast<size_t>(nr) * B);
    cd->maxv.resize(static_cast<size_t>(nr) * B);
    for (int r = 0; r < nr; ++r) {
        const Vec3& v = cd->rays[r];
        int32_t* vrow = cd->val.data() + r * B;
        int32_t* erow = cd->efx.data() + r * B;
        int32_t* mrow = cd->maxv.data() + r * B;
        for (int b = 0; b < B; ++b) {
            int x0 = P.bx[b], x1 = P.by[b], x2 = P.bz[b];
            int64_t vv = v.x * x0 + v.y * x1 + v.z * x2;
            vrow[b] = static_cast<int32_t>(vv);
            if (x0 == 0 && x1 == 0 && x2 == 0) {
                erow[b] = 0;
                mrow[b] = 0;
            } else {
                int64_t mn = (1LL << 60);
                int64_t mx = 0;
                if (x0 > 0) { if (v.x < mn) mn = v.x; if (v.x > mx) mx = v.x; }
                if (x1 > 0) { if (v.y < mn) mn = v.y; if (v.y > mx) mx = v.y; }
                if (x2 > 0) { if (v.z < mn) mn = v.z; if (v.z > mx) mx = v.z; }
                erow[b] = static_cast<int32_t>(strict_ef ? vv : (vv - mn));
                mrow[b] = static_cast<int32_t>(strict_ef ? 0 : mx);
            }
        }
    }
    return cd;
}

// Independent exact-integer leaf checker:
// 1. Verifies allocation completeness (nonnegative integer bundles summing to m).
// 2. Verifies cone(rays) == {v : h . v >= 0 for all h in H_i} for every agent i:
//    every ray satisfies all h in H_i, rays form a strictly convex positively-oriented
//    cone, and every facet normal r_j x r_{j+1} is a positive multiple of some h in H_i.
// 3. Verifies every EFX_0 condition (eq. 1 in the paper) directly from raw dot products.
bool verify_leaf_independent(
    int n, const InstancePrecomp& P, bool is_chores, bool strict_ef,
    const std::array<std::shared_ptr<const ConeData>, 6>& cones,
    const std::array<std::vector<Vec3>, 6>& H_stacks,
    const std::array<int, 6>& alloc)
{
    int sum0 = 0, sum1 = 0, sum2 = 0;
    for (int i = 0; i < n; ++i) {
        int b = alloc[i];
        if (b < 0 || b >= P.B) return false;
        sum0 += P.bx[b];
        sum1 += P.by[b];
        sum2 += P.bz[b];
    }
    if (sum0 != P.m[0] || sum1 != P.m[1] || sum2 != P.m[2]) return false;

    for (int i = 0; i < n; ++i) {
        const auto& rays = cones[i]->rays;
        const auto& H = H_stacks[i];
        int k = static_cast<int>(rays.size());
        if (k < 3) return false;
        for (const Vec3& r : rays) {
            if (r.x < 0 || r.y < 0 || r.z < 0 || (r.x + r.y + r.z) <= 0) return false;
            for (const Vec3& h : H) {
                if (dot(h, r) < 0) return false;
            }
        }
        for (int j = 0; j < k; ++j) {
            const Vec3& r0 = rays[j];
            const Vec3& r1 = rays[(j + 1 == k) ? 0 : (j + 1)];
            Vec3 f = cross(r0, r1);
            if (f.x == 0 && f.y == 0 && f.z == 0) return false;
            bool has_strict_pos = false;
            for (int m_idx = 0; m_idx < k; ++m_idx) {
                int64_t dv = dot(f, rays[m_idx]);
                if (dv < 0) return false;
                if (dv > 0) has_strict_pos = true;
            }
            if (!has_strict_pos) return false;
            bool matched_H = false;
            for (const Vec3& h : H) {
                Vec3 cr = cross(f, h);
                if (cr.x == 0 && cr.y == 0 && cr.z == 0 && dot(f, h) > 0) {
                    matched_H = true;
                    break;
                }
            }
            if (!matched_H) return false;
        }
    }

    for (int i = 0; i < n; ++i) {
        int bi = alloc[i];
        const auto& rays = cones[i]->rays;
        for (int j = 0; j < n; ++j) {
            if (i == j) continue;
            int bj = alloc[j];
            if (!is_chores) {
                if (strict_ef) {
                    Vec3 d{P.bx[bi] - P.bx[bj],
                           P.by[bi] - P.by[bj],
                           P.bz[bi] - P.bz[bj]};
                    for (const Vec3& r : rays) {
                        if (dot(r, d) < 0) return false;
                    }
                } else {
                    int xj[3] = {P.bx[bj], P.by[bj], P.bz[bj]};
                    for (int t = 0; t < 3; ++t) {
                        if (xj[t] > 0) {
                            Vec3 d{P.bx[bi] - P.bx[bj] + (t == 0 ? 1 : 0),
                                   P.by[bi] - P.by[bj] + (t == 1 ? 1 : 0),
                                   P.bz[bi] - P.bz[bj] + (t == 2 ? 1 : 0)};
                            for (const Vec3& r : rays) {
                                if (dot(r, d) < 0) return false;
                            }
                        }
                    }
                }
            } else {
                int xi[3] = {P.bx[bi], P.by[bi], P.bz[bi]};
                for (int t = 0; t < 3; ++t) {
                    if (xi[t] > 0) {
                        Vec3 d{P.bx[bj] - P.bx[bi] + (t == 0 ? 1 : 0),
                               P.by[bj] - P.by[bi] + (t == 1 ? 1 : 0),
                               P.bz[bj] - P.bz[bi] + (t == 2 ? 1 : 0)};
                        for (const Vec3& r : rays) {
                            if (dot(r, d) < 0) return false;
                        }
                    }
                }
            }
        }
    }
    return true;
}

// Completely independent brute-force enumerator over all type-count allocations
// to confirm any reported counterexample profile.
bool verify_no_efx_bruteforce(
    int n, const int m[3], bool is_chores, bool strict_ef,
    const std::array<Vec3, 6>& prof, uint64_t& checked_allocs)
{
    checked_allocs = 0;
    std::array<std::array<int, 3>, 6> alloc{};
    bool found_any = false;
    auto rec = [&](auto& self, int idx, int r0, int r1, int r2) -> void {
        if (found_any) return;
        if (idx == n - 1) {
            alloc[idx] = {r0, r1, r2};
            ++checked_allocs;
            bool ok = true;
            for (int i = 0; i < n && ok; ++i) {
                for (int j = 0; j < n && ok; ++j) {
                    if (i == j) continue;
                    if (!is_chores) {
                        if (strict_ef) {
                            Vec3 d{alloc[i][0] - alloc[j][0],
                                   alloc[i][1] - alloc[j][1],
                                   alloc[i][2] - alloc[j][2]};
                            if (dot(prof[i], d) < 0) ok = false;
                        } else {
                            for (int t = 0; t < 3 && ok; ++t) {
                                if (alloc[j][t] > 0) {
                                    Vec3 d{alloc[i][0] - alloc[j][0] + (t == 0 ? 1 : 0),
                                           alloc[i][1] - alloc[j][1] + (t == 1 ? 1 : 0),
                                           alloc[i][2] - alloc[j][2] + (t == 2 ? 1 : 0)};
                                    if (dot(prof[i], d) < 0) ok = false;
                                }
                            }
                        }
                    } else {
                        for (int t = 0; t < 3 && ok; ++t) {
                            if (alloc[i][t] > 0) {
                                Vec3 d{alloc[j][0] - alloc[i][0] + (t == 0 ? 1 : 0),
                                       alloc[j][1] - alloc[i][1] + (t == 1 ? 1 : 0),
                                       alloc[j][2] - alloc[i][2] + (t == 2 ? 1 : 0)};
                                if (dot(prof[i], d) < 0) ok = false;
                            }
                        }
                    }
                }
            }
            if (ok) found_any = true;
            return;
        }
        for (int x = 0; x <= r0 && !found_any; ++x) {
            for (int y = 0; y <= r1 && !found_any; ++y) {
                for (int z = 0; z <= r2 && !found_any; ++z) {
                    alloc[idx] = {x, y, z};
                    self(self, idx + 1, r0 - x, r1 - y, r2 - z);
                }
            }
        }
    };
    rec(rec, 0, m[0], m[1], m[2]);
    return !found_any;
}

template <bool CHORES>
bool certifies_box_fast(
    int n, const std::array<std::shared_ptr<const ConeData>, 6>& cones,
    const std::array<int, 6>& alloc)
{
    for (int i = 0; i < n; ++i) {
        const ConeData& cd = *cones[i];
        int bi = alloc[i];
        int nr = cd.num_rays;
        for (int r = 0; r < nr; ++r) {
            const int32_t* vrow = cd.val_row(r);
            const int32_t* erow = cd.efx_row(r);
            if constexpr (!CHORES) {
                int32_t vi = vrow[bi];
                for (int j = 0; j < n; ++j) {
                    if (j != i && vi < erow[alloc[j]]) return false;
                }
            } else {
                int32_t ei = erow[bi];
                for (int j = 0; j < n; ++j) {
                    if (j != i && ei > vrow[alloc[j]]) return false;
                }
            }
        }
    }
    return true;
}

struct Violation {
    int agent;
    Vec3 d; // primitive normal; d . c_i >= 0, d . r < 0 for some ray r
    int64_t pos_sum;
    int64_t neg_sum;
};

template <bool CHORES>
std::vector<Violation> collect_violations(
    int n, const InstancePrecomp& P, bool strict_ef,
    const std::array<std::shared_ptr<const ConeData>, 6>& box_cones,
    const std::array<int, 6>& alloc)
{
    std::vector<Violation> res;
    auto consider = [&](int i, Vec3 d) {
        const auto& rays = box_cones[i]->rays;
        int64_t psum = 0, nsum = 0;
        for (const Vec3& r : rays) {
            int64_t dv = dot(d, r);
            if (dv > 0) psum += dv;
            else if (dv < 0) nsum += -dv;
        }
        if (nsum == 0) return;
        d = primitive(d);
        for (const auto& v : res) {
            if (v.agent == i && v.d == d) return;
        }
        // Recompute pos/neg sums for primitive d
        psum = 0; nsum = 0;
        for (const Vec3& r : rays) {
            int64_t dv = dot(d, r);
            if (dv > 0) psum += dv;
            else if (dv < 0) nsum += -dv;
        }
        res.push_back({i, d, psum, nsum});
    };

    for (int i = 0; i < n; ++i) {
        int bi = alloc[i];
        for (int j = 0; j < n; ++j) {
            if (i == j) continue;
            int bj = alloc[j];
            if constexpr (!CHORES) {
                if (strict_ef) {
                    consider(i, {P.bx[bi] - P.bx[bj],
                                 P.by[bi] - P.by[bj],
                                 P.bz[bi] - P.bz[bj]});
                } else {
                    int xj[3] = {P.bx[bj], P.by[bj], P.bz[bj]};
                    for (int t = 0; t < 3; ++t) {
                        if (xj[t] > 0) {
                            consider(i, {P.bx[bi] - P.bx[bj] + (t == 0 ? 1 : 0),
                                         P.by[bi] - P.by[bj] + (t == 1 ? 1 : 0),
                                         P.bz[bi] - P.bz[bj] + (t == 2 ? 1 : 0)});
                        }
                    }
                }
            } else {
                int xi[3] = {P.bx[bi], P.by[bi], P.bz[bi]};
                for (int t = 0; t < 3; ++t) {
                    if (xi[t] > 0) {
                        consider(i, {P.bx[bj] - P.bx[bi] + (t == 0 ? 1 : 0),
                                     P.by[bj] - P.by[bi] + (t == 1 ? 1 : 0),
                                     P.bz[bj] - P.bz[bi] + (t == 2 ? 1 : 0)});
                    }
                }
            }
        }
    }
    return res;
}

template <bool CHORES>
struct DFSSolver {
    int n;
    const InstancePrecomp& P;
    const ConeData* cones[6];
    bool same_cone[6][6];
    std::array<int, 6> cur_alloc;

    // Mode configuration:
    bool centroid_mode = false;
    bool strict_ef = false;
    const std::array<std::shared_ptr<const ConeData>, 6>* box_cones = nullptr;

    bool found = false;
    std::array<int, 6> best_alloc;
    int best_viol_cnt = 1000000;
    double best_balance = -1.0;
    int cands_seen = 0;
    int calls_after_found = 0;
    bool stop_search = false;

    DFSSolver(int n_, const InstancePrecomp& P_,
              const std::array<std::shared_ptr<const ConeData>, 6>& cones_in,
              const std::array<std::shared_ptr<const ConeData>, 6>* sym_cones = nullptr)
        : n(n_), P(P_)
    {
        for (int i = 0; i < n; ++i) cones[i] = cones_in[i].get();
        const auto& sc = sym_cones ? *sym_cones : cones_in;
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                same_cone[i][j] = (sc[i]->rays == sc[j]->rays);
            }
        }
    }

    inline bool pair_ok(int a, int ba, int b, int bb) const {
        const ConeData* ca = cones[a];
        const ConeData* cb = cones[b];
        if constexpr (!CHORES) {
            for (int r = 0; r < ca->num_rays; ++r) {
                if (ca->val_row(r)[ba] < ca->efx_row(r)[bb]) return false;
            }
            for (int r = 0; r < cb->num_rays; ++r) {
                if (cb->val_row(r)[bb] < cb->efx_row(r)[ba]) return false;
            }
        } else {
            for (int r = 0; r < ca->num_rays; ++r) {
                if (ca->efx_row(r)[ba] > ca->val_row(r)[bb]) return false;
            }
            for (int r = 0; r < cb->num_rays; ++r) {
                if (cb->efx_row(r)[bb] > cb->val_row(r)[ba]) return false;
            }
        }
        return true;
    }

    void record_solution() {
        if (!centroid_mode) {
            found = true;
            best_alloc = cur_alloc;
            stop_search = true;
            return;
        }
        auto viols = collect_violations<CHORES>(n, P, strict_ef, *box_cones, cur_alloc);
        int vc = static_cast<int>(viols.size());
        if (vc == 0) {
            std::cerr << "INTERNAL ERROR: centroid allocation unexpectedly certifies box\n";
            std::exit(2);
        }
        double max_bal = 0.0;
        for (const auto& v : viols) {
            double bal = static_cast<double>(v.neg_sum) /
                         static_cast<double>(v.pos_sum + v.neg_sum);
            if (bal > max_bal) max_bal = bal;
        }
        if (!found || vc < best_viol_cnt ||
            (vc == best_viol_cnt && max_bal > best_balance)) {
            found = true;
            best_alloc = cur_alloc;
            best_viol_cnt = vc;
            best_balance = max_bal;
        }
        ++cands_seen;
        if (best_viol_cnt == 1 || cands_seen >= 12) {
            stop_search = true;
        }
    }

    void dfs(int rem_id, int unassigned_mask, int assigned_mask,
             const std::array<Bits256, 6>& avail)
    {
        if (stop_search) return;
        if (centroid_mode && found) {
            if (++calls_after_found > 400) {
                stop_search = true;
                return;
            }
        }

        const int rem_cnt = __builtin_popcount(unassigned_mask);
        // Pick unassigned agent k with smallest popcount (MRV; ties broken by smallest index,
        // which preserves strictly increasing index order within identical-cone groups).
        int k = -1;
        int best_pop = 1000;
        for (int i = 0; i < n; ++i) {
            if (unassigned_mask & (1 << i)) {
                int pc = avail[i].popcount();
                if (pc == 0) return;
                if (pc < best_pop) {
                    best_pop = pc;
                    k = i;
                }
            }
        }

        const int next_unassigned = unassigned_mask ^ (1 << k);
        const int next_assigned = assigned_mask | (1 << k);
        const int next_rem_cnt = rem_cnt - 1;

        if (next_rem_cnt == 1) {
            int last_u = __builtin_ctz(next_unassigned);
            const bool sym_kl = same_cone[k][last_u];
            const Bits256& mk = avail[k];
            const Bits256& ml = avail[last_u];
            for (int wi = 0; wi < 4; ++wi) {
                uint64_t word = mk.w[wi];
                while (word) {
                    int b = (wi << 6) | __builtin_ctzll(word);
                    word &= (word - 1);
                    int r_id = P.sub_id[rem_id][b];
                    if (r_id < 0) continue;
                    if (sym_kl && r_id < b) continue;
                    if (!ml.test(r_id)) continue;
                    if (!pair_ok(k, b, last_u, r_id)) continue;
                    cur_alloc[k] = b;
                    cur_alloc[last_u] = r_id;
                    record_solution();
                    if (stop_search) return;
                }
            }
            return;
        }

        const Bits256& mk = avail[k];
        std::array<Bits256, 6> next_avail;

        for (int wi = 0; wi < 4; ++wi) {
            uint64_t word = mk.w[wi];
            while (word) {
                int b = (wi << 6) | __builtin_ctzll(word);
                word &= (word - 1);
                int r_id = P.sub_id[rem_id][b];
                if (r_id < 0) continue;
                cur_alloc[k] = b;

                // Pigeonhole bound for agent k and all previously assigned agents
                bool ok = true;
                for (int p = 0; p < n && ok; ++p) {
                    if (!(next_assigned & (1 << p))) continue;
                    const ConeData* cp = cones[p];
                    int bp = cur_alloc[p];
                    for (int r = 0; r < cp->num_rays; ++r) {
                        int64_t vrem = cp->val_row(r)[r_id];
                        if constexpr (!CHORES) {
                            int64_t lim = static_cast<int64_t>(next_rem_cnt) *
                                (static_cast<int64_t>(cp->val_row(r)[bp]) +
                                 static_cast<int64_t>(cp->maxv_row(r)[r_id]));
                            if (vrem > lim) { ok = false; break; }
                        } else {
                            int64_t need = static_cast<int64_t>(next_rem_cnt) *
                                static_cast<int64_t>(cp->efx_row(r)[bp]);
                            if (vrem < need) { ok = false; break; }
                        }
                    }
                }
                if (!ok) continue;

                // Forward-checking on all remaining unassigned agents + sum bounds
                int tot_mn_s = 0, tot_mx_s = 0;
                int tot_mn_x = 0, tot_mx_x = 0;
                int tot_mn_y = 0, tot_mx_y = 0;
                int tot_mn_z = 0, tot_mx_z = 0;

                int cached_mn_s[6], cached_mx_s[6];
                int cached_mn_x[6], cached_mx_x[6];
                int cached_mn_y[6], cached_mx_y[6];
                int cached_mn_z[6], cached_mx_z[6];
                int computed_mask = 0;

                for (int j = 0; j < n && ok; ++j) {
                    if (!(next_unassigned & (1 << j))) continue;

                    // Reuse result if an earlier unassigned agent has the identical cone
                    int donor = -1;
                    for (int j0 = 0; j0 < j; ++j0) {
                        if ((computed_mask & (1 << j0)) && same_cone[j0][j]) {
                            donor = j0;
                            break;
                        }
                    }
                    if (donor >= 0) {
                        next_avail[j] = next_avail[donor];
                        tot_mn_s += cached_mn_s[donor]; tot_mx_s += cached_mx_s[donor];
                        tot_mn_x += cached_mn_x[donor]; tot_mx_x += cached_mx_x[donor];
                        tot_mn_y += cached_mn_y[donor]; tot_mx_y += cached_mx_y[donor];
                        tot_mn_z += cached_mn_z[donor]; tot_mx_z += cached_mx_z[donor];
                        continue;
                    }

                    Bits256 cand = avail[j] & P.le_mask[r_id];
                    if (same_cone[k][j]) {
                        cand &= P.ge_id_mask[b];
                    }
                    Bits256 kept{};
                    int mn_s = 1000, mx_s = -1;
                    int mn_x = 1000, mx_x = -1;
                    int mn_y = 1000, mx_y = -1;
                    int mn_z = 1000, mx_z = -1;

                    for (int wj = 0; wj < 4; ++wj) {
                        uint64_t cw = cand.w[wj];
                        while (cw) {
                            int y = (wj << 6) | __builtin_ctzll(cw);
                            cw &= (cw - 1);
                            if (pair_ok(k, b, j, y)) {
                                kept.set(y);
                                int bs = P.bsum[y];
                                if (bs < mn_s) mn_s = bs;
                                if (bs > mx_s) mx_s = bs;
                                int xx = P.bx[y], yy = P.by[y], zz = P.bz[y];
                                if (xx < mn_x) mn_x = xx; if (xx > mx_x) mx_x = xx;
                                if (yy < mn_y) mn_y = yy; if (yy > mx_y) mx_y = yy;
                                if (zz < mn_z) mn_z = zz; if (zz > mx_z) mx_z = zz;
                            }
                        }
                    }
                    if (kept.empty()) {
                        ok = false;
                        break;
                    }
                    next_avail[j] = kept;
                    cached_mn_s[j] = mn_s; cached_mx_s[j] = mx_s;
                    cached_mn_x[j] = mn_x; cached_mx_x[j] = mx_x;
                    cached_mn_y[j] = mn_y; cached_mx_y[j] = mx_y;
                    cached_mn_z[j] = mn_z; cached_mx_z[j] = mx_z;
                    computed_mask |= (1 << j);
                    tot_mn_s += mn_s; tot_mx_s += mx_s;
                    tot_mn_x += mn_x; tot_mx_x += mx_x;
                    tot_mn_y += mn_y; tot_mx_y += mx_y;
                    tot_mn_z += mn_z; tot_mx_z += mx_z;
                }
                if (!ok) continue;

                if (tot_mn_s > P.bsum[r_id] || tot_mx_s < P.bsum[r_id] ||
                    tot_mn_x > P.bx[r_id]   || tot_mx_x < P.bx[r_id] ||
                    tot_mn_y > P.by[r_id]   || tot_mx_y < P.by[r_id] ||
                    tot_mn_z > P.bz[r_id]   || tot_mx_z < P.bz[r_id]) {
                    continue;
                }

                dfs(r_id, next_unassigned, next_assigned, next_avail);
                if (stop_search) return;
            }
        }
    }

    bool run() {
        std::array<Bits256, 6> avail{};
        int tot_mn_s = 0, tot_mx_s = 0;
        int tot_mn_x = 0, tot_mx_x = 0;
        int tot_mn_y = 0, tot_mx_y = 0;
        int tot_mn_z = 0, tot_mx_z = 0;

        for (int i = 0; i < n; ++i) {
            int mn_s = 1000, mx_s = -1;
            int mn_x = 1000, mx_x = -1;
            int mn_y = 1000, mx_y = -1;
            int mn_z = 1000, mx_z = -1;

            const ConeData* ci = cones[i];
            for (int b = 0; b < P.B; ++b) {
                int rem = P.sub_id[P.full_id][b];
                bool ok = true;
                for (int r = 0; r < ci->num_rays; ++r) {
                    int64_t vrem = ci->val_row(r)[rem];
                    if constexpr (!CHORES) {
                        int64_t lim = static_cast<int64_t>(n - 1) *
                            (static_cast<int64_t>(ci->val_row(r)[b]) +
                             static_cast<int64_t>(ci->maxv_row(r)[rem]));
                        if (vrem > lim) { ok = false; break; }
                    } else {
                        int64_t need = static_cast<int64_t>(n - 1) *
                            static_cast<int64_t>(ci->efx_row(r)[b]);
                        if (vrem < need) { ok = false; break; }
                    }
                }
                if constexpr (!CHORES) {
                    for (int j = 0; j < n && ok; ++j) {
                        if (j == i) continue;
                        const ConeData* cj = cones[j];
                        for (int r = 0; r < cj->num_rays; ++r) {
                            if (cj->val_row(r)[rem] < cj->efx_row(r)[b]) {
                                ok = false;
                                break;
                            }
                        }
                    }
                }
                if (ok) {
                    avail[i].set(b);
                    int bs = P.bsum[b];
                    if (bs < mn_s) mn_s = bs; if (bs > mx_s) mx_s = bs;
                    int xx = P.bx[b], yy = P.by[b], zz = P.bz[b];
                    if (xx < mn_x) mn_x = xx; if (xx > mx_x) mx_x = xx;
                    if (yy < mn_y) mn_y = yy; if (yy > mx_y) mx_y = yy;
                    if (zz < mn_z) mn_z = zz; if (zz > mx_z) mx_z = zz;
                }
            }
            if (avail[i].empty()) return false;
            tot_mn_s += mn_s; tot_mx_s += mx_s;
            tot_mn_x += mn_x; tot_mx_x += mx_x;
            tot_mn_y += mn_y; tot_mx_y += mx_y;
            tot_mn_z += mn_z; tot_mx_z += mx_z;
        }

        if (tot_mn_s > P.bsum[P.full_id] || tot_mx_s < P.bsum[P.full_id] ||
            tot_mn_x > P.m[0] || tot_mx_x < P.m[0] ||
            tot_mn_y > P.m[1] || tot_mx_y < P.m[1] ||
            tot_mn_z > P.m[2] || tot_mx_z < P.m[2]) {
            return false;
        }

        dfs(P.full_id, (1 << n) - 1, 0, avail);
        return found;
    }
};

struct ChamberDef {
    std::array<int, 3> perm; // v[perm[0]] >= v[perm[1]] >= v[perm[2]] >= 0
    std::vector<Vec3> rays;
    std::vector<Vec3> halfspaces;
};

std::array<ChamberDef, 6> build_weyl_chambers() {
    std::array<ChamberDef, 6> ch;
    const std::array<std::array<int, 3>, 6> perms = {{
        {0, 1, 2}, // even
        {0, 2, 1}, // odd
        {1, 0, 2}, // odd
        {1, 2, 0}, // even
        {2, 0, 1}, // even
        {2, 1, 0}  // odd
    }};
    const std::array<bool, 6> is_even = {true, false, false, true, true, false};
    auto unit = [](int t) -> Vec3 {
        return {t == 0 ? 1 : 0, t == 1 ? 1 : 0, t == 2 ? 1 : 0};
    };
    auto sub = [](Vec3 a, Vec3 b) -> Vec3 {
        return {a.x - b.x, a.y - b.y, a.z - b.z};
    };
    auto add = [](Vec3 a, Vec3 b) -> Vec3 {
        return {a.x + b.x, a.y + b.y, a.z + b.z};
    };

    for (int k = 0; k < 6; ++k) {
        ch[k].perm = perms[k];
        int p0 = perms[k][0], p1 = perms[k][1], p2 = perms[k][2];
        Vec3 u0 = unit(p0);
        Vec3 u1 = add(unit(p0), unit(p1));
        Vec3 u2 = {1, 1, 1};
        if (is_even[k]) ch[k].rays = {u0, u1, u2};
        else            ch[k].rays = {u0, u2, u1};
        ch[k].halfspaces = {
            unit(p2),
            sub(unit(p0), unit(p1)),
            sub(unit(p1), unit(p2))
        };
    }
    return ch;
}

std::vector<std::vector<int>> generate_chamber_orbits(int n, const int m[3]) {
    // 3-type symmetry group G_m = {sigma in S_3 : m[sigma(t)] == m[t]}
    const std::array<std::array<int, 3>, 6> perms = {{
        {0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}
    }};
    auto find_perm = [&](const std::array<int, 3>& p) -> int {
        for (int k = 0; k < 6; ++k) if (perms[k] == p) return k;
        return -1;
    };
    std::vector<std::array<int, 6>> group_actions;
    for (int s = 0; s < 6; ++s) {
        const auto& sig = perms[s];
        if (m[sig[0]] == m[0] && m[sig[1]] == m[1] && m[sig[2]] == m[2]) {
            // Compute sigma^{-1}
            std::array<int, 3> inv{};
            for (int t = 0; t < 3; ++t) inv[sig[t]] = t;
            std::array<int, 6> action{};
            for (int k = 0; k < 6; ++k) {
                std::array<int, 3> mapped = {inv[perms[k][0]], inv[perms[k][1]], inv[perms[k][2]]};
                action[k] = find_perm(mapped);
            }
            group_actions.push_back(action);
        }
    }

    std::vector<std::vector<int>> orbits;
    std::vector<int> cur(n, 0);
    auto gen = [&](auto& self, int idx, int start_val) -> void {
        if (idx == n) {
            bool is_canonical = true;
            for (const auto& act : group_actions) {
                std::vector<int> img(n);
                for (int i = 0; i < n; ++i) img[i] = act[cur[i]];
                std::sort(img.begin(), img.end());
                if (img < cur) {
                    is_canonical = false;
                    break;
                }
            }
            if (is_canonical) orbits.push_back(cur);
            return;
        }
        for (int v = start_val; v < 6; ++v) {
            cur[idx] = v;
            self(self, idx + 1, v);
        }
    };
    gen(gen, 0, 0);
    return orbits;
}

enum class SolveStatus { CERTIFIED, COUNTEREXAMPLE, TIMEOUT };

struct SolveResult {
    SolveStatus status = SolveStatus::CERTIFIED;
    uint64_t leaves = 0;
    uint64_t internal_nodes = 0;
    uint64_t orbits_done = 0;
    uint64_t orbits_total = 0;
    std::array<Vec3, 6> counterexample{};
    uint64_t bf_checked = 0;
    std::array<int, 6> sample_leaf_alloc{};
    std::array<std::shared_ptr<const ConeData>, 6> sample_leaf_cones{};
    std::array<std::vector<Vec3>, 6> sample_leaf_H{};
    bool has_sample_leaf = false;
};

struct BoxNode {
    std::array<std::shared_ptr<const ConeData>, 6> cones;
    std::array<std::vector<Vec3>, 6> H;
    std::array<int, 6> hint_alloc{};
    bool has_hint = false;
};

template <bool CHORES>
SolveResult solve_instance(
    int n, int m0, int m1, int m2, bool strict_ef,
    Clock::time_point deadline)
{
    SolveResult res;
    InstancePrecomp P;
    P.init(m0, m1, m2);

    // Build initial orthant box to catch 1-leaf cases (e.g. g <= n, 1-type, (4,4,4)) immediately.
    auto orth_cone = make_cone_data({{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}, P, strict_ef);
    std::vector<Vec3> orth_H = {{1, 0, 0}, {0, 1, 0}, {0, 0, 1}};
    {
        BoxNode root;
        for (int i = 0; i < n; ++i) {
            root.cones[i] = orth_cone;
            root.H[i] = orth_H;
        }
        DFSSolver<CHORES> solver(n, P, root.cones);
        if (solver.run()) {
            if (!verify_leaf_independent(n, P, CHORES, strict_ef, root.cones, root.H, solver.best_alloc)) {
                std::cerr << "INTERNAL ERROR: root leaf failed independent verifier\n";
                std::exit(2);
            }
            res.status = SolveStatus::CERTIFIED;
            res.leaves = 1;
            res.orbits_done = 1;
            res.orbits_total = 1;
            res.sample_leaf_alloc = solver.best_alloc;
            res.sample_leaf_cones = root.cones;
            res.sample_leaf_H = root.H;
            res.has_sample_leaf = true;
            return res;
        }
    }

    // Build symmetry-reduced initial boxes.
    std::vector<BoxNode> initial_boxes;
    if (m2 == 0 && m1 > 0) {
        // 2-type case: decompose into D0 (v0 >= v1) and D1 (v1 >= v0)
        auto d0 = make_cone_data({{1, 0, 0}, {1, 1, 0}, {0, 0, 1}}, P, strict_ef);
        auto d1 = make_cone_data({{1, 1, 0}, {0, 1, 0}, {0, 0, 1}}, P, strict_ef);
        std::vector<Vec3> h0 = {{0, 0, 1}, {1, -1, 0}, {0, 1, 0}};
        std::vector<Vec3> h1 = {{0, 0, 1}, {1, 0, 0}, {-1, 1, 0}};
        int max_c0 = (m0 == m1) ? (n / 2) : n;
        for (int c0 = 0; c0 <= max_c0; ++c0) {
            BoxNode bn;
            for (int i = 0; i < n; ++i) {
                if (i < c0) { bn.cones[i] = d0; bn.H[i] = h0; }
                else        { bn.cones[i] = d1; bn.H[i] = h1; }
            }
            initial_boxes.push_back(std::move(bn));
        }
    } else if (m1 == 0) {
        // 1-type case (if not already certified, e.g. under strict_ef)
        BoxNode bn;
        for (int i = 0; i < n; ++i) { bn.cones[i] = orth_cone; bn.H[i] = orth_H; }
        initial_boxes.push_back(std::move(bn));
    } else {
        // Full 3-type case: symmetry-reduced Weyl chamber orbits
        auto ch_defs = build_weyl_chambers();
        std::array<std::shared_ptr<const ConeData>, 6> ch_cones;
        for (int k = 0; k < 6; ++k) {
            ch_cones[k] = make_cone_data(ch_defs[k].rays, P, strict_ef);
        }
        auto orbits = generate_chamber_orbits(n, P.m);
        initial_boxes.reserve(orbits.size());
        for (const auto& orb : orbits) {
            BoxNode bn;
            for (int i = 0; i < n; ++i) {
                bn.cones[i] = ch_cones[orb[i]];
                bn.H[i] = ch_defs[orb[i]].halfspaces;
            }
            initial_boxes.push_back(std::move(bn));
        }
    }

    res.orbits_total = initial_boxes.size();
    uint64_t step_counter = 0;

    for (size_t oi = 0; oi < initial_boxes.size(); ++oi) {
        std::vector<BoxNode> stack;
        stack.reserve(64);
        stack.push_back(std::move(initial_boxes[oi]));

        // Small per-orbit ring buffer of recently successful leaf allocations
        static constexpr int CACHE_CAP = 32;
        std::array<std::array<int, 6>, CACHE_CAP> cache{};
        int cache_size = 0;
        int cache_head = 0;
        auto push_cache = [&](const std::array<int, 6>& a) {
            cache[cache_head] = a;
            cache_head = (cache_head + 1) % CACHE_CAP;
            if (cache_size < CACHE_CAP) ++cache_size;
        };

        while (!stack.empty()) {
            if ((++step_counter & 511ULL) == 0) {
                if (Clock::now() >= deadline) {
                    res.status = SolveStatus::TIMEOUT;
                    return res;
                }
            }

            BoxNode cur = std::move(stack.back());
            stack.pop_back();

            // 1. Check hint allocation and recent cache before full DFS
            bool certified = false;
            std::array<int, 6> cert_alloc{};

            if (cur.has_hint && certifies_box_fast<CHORES>(n, cur.cones, cur.hint_alloc)) {
                certified = true;
                cert_alloc = cur.hint_alloc;
            } else {
                for (int c = 0; c < cache_size; ++c) {
                    int idx = (cache_head - 1 - c + CACHE_CAP) % CACHE_CAP;
                    if (certifies_box_fast<CHORES>(n, cur.cones, cache[idx])) {
                        certified = true;
                        cert_alloc = cache[idx];
                        break;
                    }
                }
            }

            // 2. Full DFS for a certifying allocation
            if (!certified) {
                DFSSolver<CHORES> solver(n, P, cur.cones);
                if (solver.run()) {
                    certified = true;
                    cert_alloc = solver.best_alloc;
                }
            }

            if (certified) {
                if (!verify_leaf_independent(n, P, CHORES, strict_ef, cur.cones, cur.H, cert_alloc)) {
                    std::cerr << "INTERNAL ERROR: leaf failed independent verifier\n";
                    std::exit(2);
                }
                ++res.leaves;
                push_cache(cert_alloc);
                if (!res.has_sample_leaf) {
                    res.sample_leaf_alloc = cert_alloc;
                    res.sample_leaf_cones = cur.cones;
                    res.sample_leaf_H = cur.H;
                    res.has_sample_leaf = true;
                }
                continue;
            }

            // 3. No certifying allocation: evaluate interior centroid (c_0, ..., c_{n-1})
            ++res.internal_nodes;
            std::array<Vec3, 6> centroid{};
            std::array<std::shared_ptr<const ConeData>, 6> c_cones;
            for (int i = 0; i < n; ++i) {
                Vec3 sum{0, 0, 0};
                for (const Vec3& r : cur.cones[i]->rays) {
                    sum.x += r.x;
                    sum.y += r.y;
                    sum.z += r.z;
                }
                centroid[i] = primitive(sum);
                c_cones[i] = make_cone_data({centroid[i]}, P, strict_ef);
            }

            DFSSolver<CHORES> c_solver(n, P, c_cones, &cur.cones);
            c_solver.centroid_mode = true;
            c_solver.strict_ef = strict_ef;
            c_solver.box_cones = &cur.cones;

            if (!c_solver.run()) {
                // Verify counterexample independently by exhaustive brute-force enumeration
                uint64_t bf_cnt = 0;
                bool confirmed = verify_no_efx_bruteforce(
                    n, P.m, CHORES, strict_ef, centroid, bf_cnt);
                if (!confirmed) {
                    std::cerr << "INTERNAL ERROR: fast DFS missed an EFX allocation at centroid\n";
                    std::exit(2);
                }
                res.status = SolveStatus::COUNTEREXAMPLE;
                res.counterexample = centroid;
                res.bf_checked = bf_cnt;
                return res;
            }

            // 4. Split on the most balanced violated condition of X^0
            auto viols = collect_violations<CHORES>(n, P, strict_ef, cur.cones, c_solver.best_alloc);
            if (viols.empty()) {
                std::cerr << "INTERNAL ERROR: centroid allocation has no violated conditions\n";
                std::exit(2);
            }
            int best_idx = 0;
            double best_bal = -1.0;
            for (int vi = 0; vi < static_cast<int>(viols.size()); ++vi) {
                double bal = static_cast<double>(viols[vi].neg_sum) /
                             static_cast<double>(viols[vi].pos_sum + viols[vi].neg_sum);
                if (bal > best_bal) {
                    best_bal = bal;
                    best_idx = vi;
                }
            }
            const int split_i = viols[best_idx].agent;
            const Vec3 d = viols[best_idx].d;
            const Vec3 neg_d = {-d.x, -d.y, -d.z};

            BoxNode neg_node;
            neg_node.cones = cur.cones;
            neg_node.H = cur.H;
            neg_node.cones[split_i] = make_cone_data(
                clip_cone(cur.cones[split_i]->rays, neg_d), P, strict_ef);
            neg_node.H[split_i].push_back(neg_d);
            neg_node.has_hint = false;

            BoxNode pos_node;
            pos_node.cones = std::move(cur.cones);
            pos_node.H = std::move(cur.H);
            pos_node.cones[split_i] = make_cone_data(
                clip_cone(pos_node.cones[split_i]->rays, d), P, strict_ef);
            pos_node.H[split_i].push_back(d);
            pos_node.hint_alloc = c_solver.best_alloc;
            pos_node.has_hint = true;

            // Push neg_node first so pos_node (with hint X^0) is explored immediately
            stack.push_back(std::move(neg_node));
            stack.push_back(std::move(pos_node));
        }

        ++res.orbits_done;
    }

    res.status = SolveStatus::CERTIFIED;
    return res;
}

struct TaskVec {
    int n;
    int m0, m1, m2;
    int goods() const { return m0 + m1 + m2; }
    int bundle_count() const { return (m0 + 1) * (m1 + 1) * (m2 + 1); }
    int difficulty_key() const {
        int g = goods();
        if (n == 6) return g + 4;
        if (n == 5) return g + 2;
        return g;
    }
};

std::string format_profile(int n, const std::array<Vec3, 6>& p) {
    std::ostringstream oss;
    for (int i = 0; i < n; ++i) {
        if (i > 0) oss << ",";
        oss << "(" << p[i].x << "," << p[i].y << "," << p[i].z << ")";
    }
    return oss.str();
}

} // namespace

int main() {
    const auto t_start = Clock::now();
    // 8-minute soft deadline (leaves 60s safety margin inside the 9-minute limit)
    const auto global_deadline = t_start + std::chrono::seconds(480);

    // =========================================================================
    // NEGATIVE CONTROLS
    // =========================================================================
    // Control 1: Chores EFX on n=4, m=(3,5,5) (He and Tao counterexample, Sec. 5).
    // Run the exact same branch-and-bound engine in chores mode; must REJECT with
    // an independently brute-force-verified counterexample.
    std::cerr << "[Control 1] Chores EFX n=4, m=(3,5,5)...\n";
    auto ctrl1_deadline = std::min(global_deadline, Clock::now() + std::chrono::seconds(60));
    SolveResult ctrl1 = solve_instance<true>(4, 3, 5, 5, false, ctrl1_deadline);
    bool ctrl1_rejected = (ctrl1.status == SolveStatus::COUNTEREXAMPLE && ctrl1.bf_checked == 62720);
    std::cerr << "[Control 1] status="
              << (ctrl1.status == SolveStatus::COUNTEREXAMPLE ? "COUNTEREXAMPLE" :
                  (ctrl1.status == SolveStatus::CERTIFIED ? "CERTIFIED" : "TIMEOUT"))
              << " bf_checked=" << ctrl1.bf_checked
              << " leaves=" << ctrl1.leaves
              << " profile=" << (ctrl1.status == SolveStatus::COUNTEREXAMPLE
                                     ? format_profile(4, ctrl1.counterexample) : "none")
              << "\n";

    // Control 2: Shifted goods condition (exact EF, removing 0 goods instead of 1)
    // on n=4, m=(3,1,1). Must REJECT with a brute-force-verified counterexample.
    std::cerr << "[Control 2] Shifted strict-EF goods n=4, m=(3,1,1)...\n";
    SolveResult ctrl2 = solve_instance<false>(4, 3, 1, 1, true, global_deadline);
    bool ctrl2_rejected = (ctrl2.status == SolveStatus::COUNTEREXAMPLE && ctrl2.bf_checked > 0);
    std::cerr << "[Control 2] status="
              << (ctrl2.status == SolveStatus::COUNTEREXAMPLE ? "COUNTEREXAMPLE" : "OTHER")
              << " bf_checked=" << ctrl2.bf_checked
              << " profile=" << (ctrl2.status == SolveStatus::COUNTEREXAMPLE
                                     ? format_profile(4, ctrl2.counterexample) : "none")
              << "\n";

    // Control 3: Corrupted leaf certificate on n=4, m=(4,3,3) (give all goods to agent 0).
    // Independent leaf verifier must REJECT it.
    std::cerr << "[Control 3] Corrupted leaf allocation n=4, m=(4,3,3)...\n";
    bool ctrl3_rejected = false;
    {
        InstancePrecomp P433;
        P433.init(4, 3, 3);
        auto orth = make_cone_data({{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}, P433, false);
        std::array<std::shared_ptr<const ConeData>, 6> cones{};
        std::array<std::vector<Vec3>, 6> Hs{};
        for (int i = 0; i < 4; ++i) {
            cones[i] = orth;
            Hs[i] = {{1, 0, 0}, {0, 1, 0}, {0, 0, 1}};
        }
        // Complete allocation giving (4,3,3) to agent 0 and (0,0,0) to agents 1,2,3
        std::array<int, 6> bad_alloc = {P433.full_id, 0, 0, 0, 0, 0};
        bool accepted = verify_leaf_independent(4, P433, false, false, cones, Hs, bad_alloc);
        ctrl3_rejected = !accepted;
        std::cerr << "[Control 3] rejected=" << (ctrl3_rejected ? "yes" : "no") << "\n";
    }

    const bool all_controls_rejected = ctrl1_rejected && ctrl2_rejected && ctrl3_rejected;

    // =========================================================================
    // MAIN CLAIM VERIFICATION
    // =========================================================================
    // Build all <=2-type vectors and all 186 3-type vectors for:
    // (n=4, g<=15), (n=5, g<=12), (n=6, g<=10).
    std::vector<TaskVec> le2_tasks;
    std::vector<TaskVec> type3_tasks;

    const std::array<std::pair<int, int>, 3> ranges = {{{4, 15}, {5, 12}, {6, 10}}};
    for (auto [n, max_g] : ranges) {
        for (int g = 0; g <= max_g; ++g) {
            for (int m0 = g; m0 >= 0; --m0) {
                for (int m1 = std::min(m0, g - m0); m1 >= 0; --m1) {
                    int m2 = g - m0 - m1;
                    if (m2 > m1 || m2 < 0) continue;
                    if (m2 >= 1) type3_tasks.push_back({n, m0, m1, m2});
                    else         le2_tasks.push_back({n, m0, m1, m2});
                }
            }
        }
    }

    // Sort 3-type tasks from easiest to hardest so maximum coverage is achieved if cutoff hits
    std::sort(type3_tasks.begin(), type3_tasks.end(), [](const TaskVec& a, const TaskVec& b) {
        if (a.difficulty_key() != b.difficulty_key()) return a.difficulty_key() < b.difficulty_key();
        if (a.bundle_count() != b.bundle_count()) return a.bundle_count() < b.bundle_count();
        if (a.n != b.n) return a.n < b.n;
        return std::tie(a.m0, a.m1, a.m2) < std::tie(b.m0, b.m1, b.m2);
    });

    uint64_t total_leaves_le2 = 0;
    uint64_t total_leaves_3 = 0;
    uint64_t total_internal_3 = 0;
    int le2_done = 0;
    int type3_done = 0;
    std::array<int, 7> type3_done_by_n{};
    std::array<int, 7> type3_total_by_n{};
    std::array<uint64_t, 7> leaves_by_n{};
    for (const auto& t : type3_tasks) ++type3_total_by_n[t.n];

    bool found_ce = false;
    bool hit_timeout = false;
    TaskVec ce_task{};
    SolveResult ce_res{};
    std::vector<TaskVec> unfinished_3;

    // Step A: Verify all <=2-type cases (0, 1, 2 types)
    for (const auto& t : le2_tasks) {
        SolveResult r = solve_instance<false>(t.n, t.m0, t.m1, t.m2, false, global_deadline);
        if (r.status == SolveStatus::COUNTEREXAMPLE) {
            found_ce = true;
            ce_task = t;
            ce_res = r;
            break;
        } else if (r.status == SolveStatus::TIMEOUT) {
            hit_timeout = true;
            break;
        }
        total_leaves_le2 += r.leaves;
        ++le2_done;
    }
    std::cerr << "[<=2 types] certified " << le2_done << "/" << le2_tasks.size()
              << " vectors, leaves=" << total_leaves_le2 << "\n";

    // Step B: Verify all 186 3-type cases
    if (!found_ce && !hit_timeout) {
        for (size_t idx = 0; idx < type3_tasks.size(); ++idx) {
            const auto& t = type3_tasks[idx];
            if (Clock::now() >= global_deadline) {
                hit_timeout = true;
                for (size_t j = idx; j < type3_tasks.size(); ++j) unfinished_3.push_back(type3_tasks[j]);
                break;
            }
            SolveResult r = solve_instance<false>(t.n, t.m0, t.m1, t.m2, false, global_deadline);
            if (r.status == SolveStatus::COUNTEREXAMPLE) {
                found_ce = true;
                ce_task = t;
                ce_res = r;
                break;
            } else if (r.status == SolveStatus::TIMEOUT) {
                hit_timeout = true;
                for (size_t j = idx; j < type3_tasks.size(); ++j) unfinished_3.push_back(type3_tasks[j]);
                break;
            }
            ++type3_done;
            ++type3_done_by_n[t.n];
            total_leaves_3 += r.leaves;
            total_internal_3 += r.internal_nodes;
            leaves_by_n[t.n] += r.leaves;

            double elapsed = std::chrono::duration<double>(Clock::now() - t_start).count();
            if ((type3_done % 15 == 0) || t.goods() >= 14 || (t.n == 5 && t.goods() == 12) || (t.n == 6 && t.goods() == 10)) {
                std::cerr << "[3-type " << type3_done << "/" << type3_tasks.size()
                          << "] n=" << t.n << " m=(" << t.m0 << "," << t.m1 << "," << t.m2
                          << ") leaves=" << r.leaves << " orbits=" << r.orbits_total
                          << " elapsed=" << std::fixed << std::setprecision(1) << elapsed << "s\n";
            }
        }
    }

    double total_sec = std::chrono::duration<double>(Clock::now() - t_start).count();

    std::string result_str;
    if (found_ce) {
        result_str = "FAILS";
    } else if (!hit_timeout && le2_done == static_cast<int>(le2_tasks.size()) &&
               type3_done == static_cast<int>(type3_tasks.size())) {
        result_str = "HOLDS";
    } else {
        result_str = "PART";
    }

    std::ostringstream checked_ss, not_checked_ss, numbers_ss;
    checked_ss << "Verified " << type3_done << "/" << type3_tasks.size()
               << " three-type vectors (n=4: " << type3_done_by_n[4] << "/" << type3_total_by_n[4]
               << ", n=5: " << type3_done_by_n[5] << "/" << type3_total_by_n[5]
               << ", n=6: " << type3_done_by_n[6] << "/" << type3_total_by_n[6]
               << ") and " << le2_done << "/" << le2_tasks.size()
               << " <=2-type vectors with exact integer cone branch-and-bound and independent per-leaf verification";

    if (result_str == "HOLDS") {
        not_checked_ss << "none (all 186 three-type vectors and all <=2-type vectors in Theorem 1 ranges certified)";
    } else if (found_ce) {
        not_checked_ss << "stopped upon verified counterexample at n=" << ce_task.n
                       << " m=(" << ce_task.m0 << "," << ce_task.m1 << "," << ce_task.m2 << ")";
    } else {
        not_checked_ss << unfinished_3.size() << " three-type vectors unfinished due to 480s time guard";
        if (!unfinished_3.empty()) {
            not_checked_ss << " (first unfinished: n=" << unfinished_3[0].n
                           << " m=(" << unfinished_3[0].m0 << "," << unfinished_3[0].m1
                           << "," << unfinished_3[0].m2 << "))";
        }
    }

    numbers_ss << "3-type_leaves_total=" << total_leaves_3
               << " (n4=" << leaves_by_n[4] << ", n5=" << leaves_by_n[5] << ", n6=" << leaves_by_n[6] << ")"
               << ", le2_leaves=" << total_leaves_le2
               << ", chores_4_(3,5,5)_ce_bf=" << ctrl1.bf_checked
               << ", chores_ce=" << (ctrl1.status == SolveStatus::COUNTEREXAMPLE
                                         ? format_profile(4, ctrl1.counterexample) : "none")
               << ", ef_shift_4_(3,1,1)_ce_bf=" << ctrl2.bf_checked
               << ", corrupted_leaf_rejected=" << (ctrl3_rejected ? 1 : 0)
               << ", elapsed_s=" << std::fixed << std::setprecision(2) << total_sec;
    if (found_ce) {
        numbers_ss << ", MAIN_CE=n" << ce_task.n << "_(" << ce_task.m0 << "," << ce_task.m1 << "," << ce_task.m2
                   << ")_prof=" << format_profile(ce_task.n, ce_res.counterexample)
                   << "_bf=" << ce_res.bf_checked;
    }

    std::cout << "{\"result\": \"" << result_str
              << "\", \"checked\": \"" << checked_ss.str()
              << "\", \"not_checked\": \"" << not_checked_ss.str()
              << "\", \"control\": \"" << (all_controls_rejected ? "REJECTED" : "ACCEPTED")
              << "\", \"numbers\": \"" << numbers_ss.str()
              << "\"}\n";
    return 0;
}
