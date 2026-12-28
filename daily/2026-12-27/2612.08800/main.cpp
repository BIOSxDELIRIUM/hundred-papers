// Independent C++20 verification of Theorem 1:
// "A corner of side nine in simple perfect squared rectangles"
// Checks:
//  1. Explicit certificates (Moron 33x32 order 9; Bouwkamp 629x407 order 44):
//     exact cover, distinct positive integer sides, corner of side 9, and
//     simplicity via both whole-tile area and unit-segment boundary checks.
//  2. Geometry of the 24-tile patch [0,150]x[0,113] \ (118,150)x(81,113).
//  3. Complete Stage 1 search (N=44, c=1..8, transposed orientation) reducing
//     all non-Moron completions of order <= 44 to the 24-tile patch.
//  4. Complete Stage 2 search (N=44, Level 3) extending the 24-tile patch to
//     prove no completion has order <= 43 and the unique order-44 completion
//     is the 629x407 certificate.
//  5. Negative controls on corrupted certificates and shifted search parameters.

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

namespace {

constexpr int INF_DIST = 1000000000;
constexpr int MAX_COORD = 200000;
constexpr int USED_WORDS = 4096; // 4096 * 64 = 262144 > MAX_COORD

struct Tile {
    int x;
    int y;
    int s;
    bool operator==(const Tile& o) const {
        return x == o.x && y == o.y && s == o.s;
    }
    bool operator<(const Tile& o) const {
        if (s != o.s) return s < o.s;
        if (x != o.x) return x < o.x;
        return y < o.y;
    }
};

struct CertReport {
    bool ok = false;
    bool exact_cover = false;
    bool distinct_sides = false;
    bool has_corner_nine = false;
    bool simple_area = false;
    bool simple_boundary = false;
    int x_levels = 0;
    int y_levels = 0;
    int area_boxes = 0;
    int area_hits = 0;
    int boundary_eligible = 0;
    int boundary_survivors = 0;
    std::array<int, 4> corners = {0, 0, 0, 0}; // SW, NW, NE, SE
};

bool decode_bouwkamp(int expected_order, int width, int height,
                     const std::vector<std::vector<int>>& groups,
                     std::vector<Tile>& out_tiles) {
    out_tiles.clear();
    std::vector<int> depth(width, 0);
    for (const auto& grp : groups) {
        int min_d = height + 1;
        for (int x = 0; x < width; ++x) {
            if (depth[x] < min_d) min_d = depth[x];
        }
        if (min_d >= height) return false;
        int x0 = 0;
        while (x0 < width && depth[x0] != min_d) ++x0;
        int x1 = x0;
        while (x1 < width && depth[x1] == min_d) ++x1;
        int cur_x = x0;
        for (int side : grp) {
            if (side <= 0) return false;
            if (cur_x + side > x1) return false;
            int y = height - min_d - side;
            if (y < 0) return false;
            out_tiles.push_back({cur_x, y, side});
            for (int x = cur_x; x < cur_x + side; ++x) {
                depth[x] += side;
            }
            cur_x += side;
        }
        if (cur_x != x1) return false;
    }
    for (int x = 0; x < width; ++x) {
        if (depth[x] != height) return false;
    }
    return static_cast<int>(out_tiles.size()) == expected_order;
}

CertReport verify_certificate(int width, int height, const std::vector<Tile>& tiles) {
    CertReport rep;
    const int count = static_cast<int>(tiles.size());
    if (count < 2 || width <= 0 || height <= 0) return rep;

    // 1. Positive integer sides, distinctness, bounds, total area, pairwise disjointness.
    std::vector<int> sides;
    sides.reserve(count);
    int64_t total_area = 0;
    bool bounds_ok = true;
    for (const auto& t : tiles) {
        if (t.s <= 0 || t.x < 0 || t.y < 0 || t.x + t.s > width || t.y + t.s > height) {
            bounds_ok = false;
            break;
        }
        sides.push_back(t.s);
        total_area += static_cast<int64_t>(t.s) * static_cast<int64_t>(t.s);
    }
    std::sort(sides.begin(), sides.end());
    rep.distinct_sides = (static_cast<int>(sides.size()) == count);
    for (int i = 1; i < static_cast<int>(sides.size()); ++i) {
        if (sides[i] == sides[i - 1]) {
            rep.distinct_sides = false;
            break;
        }
    }

    bool pairwise_disjoint = true;
    for (int i = 0; i < count && pairwise_disjoint; ++i) {
        for (int j = i + 1; j < count; ++j) {
            const auto& first_t = tiles[i];
            const auto& second_t = tiles[j];
            bool sep = (first_t.x + first_t.s <= second_t.x) ||
                       (second_t.x + second_t.s <= first_t.x) ||
                       (first_t.y + first_t.s <= second_t.y) ||
                       (second_t.y + second_t.s <= first_t.y);
            if (!sep) {
                pairwise_disjoint = false;
                break;
            }
        }
    }

    // Unit-cell ownership check.
    std::vector<int> owner(static_cast<size_t>(width) * static_cast<size_t>(height), -1);
    bool cell_ok = bounds_ok && pairwise_disjoint &&
                   (total_area == static_cast<int64_t>(width) * static_cast<int64_t>(height));
    if (cell_ok) {
        for (int idx = 0; idx < count && cell_ok; ++idx) {
            const auto& t = tiles[idx];
            for (int yy = t.y; yy < t.y + t.s; ++yy) {
                const size_t row_off = static_cast<size_t>(yy) * static_cast<size_t>(width);
                for (int xx = t.x; xx < t.x + t.s; ++xx) {
                    if (owner[row_off + static_cast<size_t>(xx)] != -1) {
                        cell_ok = false;
                        break;
                    }
                    owner[row_off + static_cast<size_t>(xx)] = idx;
                }
                if (!cell_ok) break;
            }
        }
        if (cell_ok) {
            for (int v : owner) {
                if (v == -1) {
                    cell_ok = false;
                    break;
                }
            }
        }
    }
    rep.exact_cover = cell_ok;
    if (!rep.exact_cover) return rep;

    // Corners: SW, NW, NE, SE.
    rep.corners[0] = tiles[owner[0]].s;
    rep.corners[1] = tiles[owner[static_cast<size_t>(height - 1) * static_cast<size_t>(width)]].s;
    rep.corners[2] = tiles[owner[static_cast<size_t>(height - 1) * static_cast<size_t>(width) +
                                 static_cast<size_t>(width - 1)]].s;
    rep.corners[3] = tiles[owner[static_cast<size_t>(width - 1)]].s;
    rep.has_corner_nine = (rep.corners[0] == 9 || rep.corners[1] == 9 ||
                           rep.corners[2] == 9 || rep.corners[3] == 9);

    // 2. Simplicity check A: whole-tile area over every axis-grid box.
    std::vector<int> xs, ys;
    xs.reserve(count * 2);
    ys.reserve(count * 2);
    for (const auto& t : tiles) {
        xs.push_back(t.x);
        xs.push_back(t.x + t.s);
        ys.push_back(t.y);
        ys.push_back(t.y + t.s);
    }
    std::sort(xs.begin(), xs.end());
    xs.erase(std::unique(xs.begin(), xs.end()), xs.end());
    std::sort(ys.begin(), ys.end());
    ys.erase(std::unique(ys.begin(), ys.end()), ys.end());
    rep.x_levels = static_cast<int>(xs.size());
    rep.y_levels = static_cast<int>(ys.size());

    bool area_found_proper = false;
    for (size_t xi = 0; xi < xs.size(); ++xi) {
        for (size_t xj = xi + 1; xj < xs.size(); ++xj) {
            const int x_lo = xs[xi];
            const int x_hi = xs[xj];
            const int64_t dx = x_hi - x_lo;
            for (size_t yi = 0; yi < ys.size(); ++yi) {
                for (size_t yj = yi + 1; yj < ys.size(); ++yj) {
                    const int y_lo = ys[yi];
                    const int y_hi = ys[yj];
                    const int64_t box_area = dx * static_cast<int64_t>(y_hi - y_lo);
                    ++rep.area_boxes;
                    int64_t sum_inside = 0;
                    int inside_cnt = 0;
                    for (const auto& t : tiles) {
                        if (t.x >= x_lo && t.x + t.s <= x_hi &&
                            t.y >= y_lo && t.y + t.s <= y_hi) {
                            sum_inside += static_cast<int64_t>(t.s) * static_cast<int64_t>(t.s);
                            ++inside_cnt;
                        }
                    }
                    if (sum_inside == box_area) {
                        ++rep.area_hits;
                        if (inside_cnt > 1 && inside_cnt < count) {
                            area_found_proper = true;
                        }
                    }
                }
            }
        }
    }
    rep.simple_area = !area_found_proper && (rep.area_hits == count + 1);

    // 3. Simplicity check B: independent boundary check over all eligible (SW, NE) tile pairs.
    bool boundary_found_proper = false;
    for (int i = 0; i < count; ++i) {
        const auto& sw = tiles[i];
        for (int j = 0; j < count; ++j) {
            const auto& ne = tiles[j];
            if (sw.x <= ne.x && sw.y <= ne.y &&
                sw.x + sw.s <= ne.x + ne.s && sw.y + sw.s <= ne.y + ne.s) {
                ++rep.boundary_eligible;
                const int x_lo = sw.x;
                const int x_hi = ne.x + ne.s;
                const int y_lo = sw.y;
                const int y_hi = ne.y + ne.s;
                bool cut = false;
                if (x_lo > 0) {
                    for (int yy = y_lo; yy < y_hi; ++yy) {
                        const size_t row_off = static_cast<size_t>(yy) * static_cast<size_t>(width);
                        if (owner[row_off + static_cast<size_t>(x_lo)] ==
                            owner[row_off + static_cast<size_t>(x_lo - 1)]) {
                            cut = true;
                            break;
                        }
                    }
                }
                if (!cut && x_hi < width) {
                    for (int yy = y_lo; yy < y_hi; ++yy) {
                        const size_t row_off = static_cast<size_t>(yy) * static_cast<size_t>(width);
                        if (owner[row_off + static_cast<size_t>(x_hi - 1)] ==
                            owner[row_off + static_cast<size_t>(x_hi)]) {
                            cut = true;
                            break;
                        }
                    }
                }
                if (!cut && y_lo > 0) {
                    const size_t in_row = static_cast<size_t>(y_lo) * static_cast<size_t>(width);
                    const size_t out_row = static_cast<size_t>(y_lo - 1) * static_cast<size_t>(width);
                    for (int xx = x_lo; xx < x_hi; ++xx) {
                        if (owner[in_row + static_cast<size_t>(xx)] ==
                            owner[out_row + static_cast<size_t>(xx)]) {
                            cut = true;
                            break;
                        }
                    }
                }
                if (!cut && y_hi < height) {
                    const size_t in_row = static_cast<size_t>(y_hi - 1) * static_cast<size_t>(width);
                    const size_t out_row = static_cast<size_t>(y_hi) * static_cast<size_t>(width);
                    for (int xx = x_lo; xx < x_hi; ++xx) {
                        if (owner[in_row + static_cast<size_t>(xx)] ==
                            owner[out_row + static_cast<size_t>(xx)]) {
                            cut = true;
                            break;
                        }
                    }
                }
                if (!cut) {
                    ++rep.boundary_survivors;
                    bool is_single = (i == j);
                    bool is_exterior = (x_lo == 0 && y_lo == 0 && x_hi == width && y_hi == height);
                    if (!is_single && !is_exterior) {
                        boundary_found_proper = true;
                    }
                }
            }
        }
    }
    rep.simple_boundary = !boundary_found_proper && (rep.boundary_survivors == count + 1);

    rep.ok = rep.exact_cover && rep.distinct_sides && rep.has_corner_nine &&
             rep.simple_area && rep.simple_boundary;
    return rep;
}

bool verify_patch_geometry(const std::vector<Tile>& patch) {
    if (patch.size() != 24) return false;
    constexpr int patch_w = 150;
    constexpr int patch_h = 113;
    std::vector<int> grid(patch_w * patch_h, 0);
    int64_t area = 0;
    for (const auto& t : patch) {
        if (t.s <= 0 || t.x < 0 || t.y < 0 ||
            t.x + t.s > patch_w || t.y + t.s > patch_h) {
            return false;
        }
        area += static_cast<int64_t>(t.s) * static_cast<int64_t>(t.s);
        for (int yy = t.y; yy < t.y + t.s; ++yy) {
            for (int xx = t.x; xx < t.x + t.s; ++xx) {
                grid[yy * patch_w + xx] += 1;
            }
        }
    }
    if (area != 150LL * 113LL - 32LL * 32LL) return false;
    for (int yy = 0; yy < patch_h; ++yy) {
        for (int xx = 0; xx < patch_w; ++xx) {
            bool in_notch = (xx >= 118 && yy >= 81);
            int expected = in_notch ? 0 : 1;
            if (grid[yy * patch_w + xx] != expected) return false;
        }
    }
    return true;
}

// ============================================================================
// Shared bitset and tile stack for exhaustive staircase searches
// ============================================================================

alignas(64) uint64_t g_used_bits[USED_WORDS];
Tile g_path_tiles[64];

inline void clear_all_used() {
    std::fill(std::begin(g_used_bits), std::end(g_used_bits), 0ULL);
}

inline bool is_used(int s) {
    return ((g_used_bits[static_cast<unsigned>(s) >> 6] >> (static_cast<unsigned>(s) & 63U)) & 1ULL) != 0ULL;
}

inline void set_used(int s) {
    g_used_bits[static_cast<unsigned>(s) >> 6] |= (1ULL << (static_cast<unsigned>(s) & 63U));
}

inline void clr_used(int s) {
    g_used_bits[static_cast<unsigned>(s) >> 6] &= ~(1ULL << (static_cast<unsigned>(s) & 63U));
}

inline void compute_ab_from_low_word(int& out_a, int& out_b) {
    uint64_t avail = (~g_used_bits[0]) & ~1ULL;
    out_a = std::countr_zero(avail);
    avail &= (avail - 1ULL);
    out_b = std::countr_zero(avail);
}

// ============================================================================
// Stage 1: Reduction to the 24-tile patch (Section 4)
// ============================================================================

struct StairWide {
    int32_t x[32];
    int32_t y[32];
    int32_t mn[32];
};

struct StageOneResult {
    uint64_t visits = 0;
    uint64_t target_stops = 0;
    int max_coord = 0;
    bool coord_abort = false;
    std::vector<std::vector<Tile>> off_target_closures; // transposed back to original orientation
};

class StageOneSolver {
public:
    bool has_target[65];
    int target_x[65];
    int target_y[65];
    int target_total = 0;
    StageOneResult res;

    void configure_targets(const std::vector<Tile>& original_patch, bool enable_targets) {
        std::fill(std::begin(has_target), std::end(has_target), false);
        target_total = 0;
        if (!enable_targets) return;
        for (const auto& t : original_patch) {
            if (t.s >= 1 && t.s <= 64) {
                has_target[t.s] = true;
                // Transposed target: (y, x, s)
                target_x[t.s] = t.y;
                target_y[t.s] = t.x;
                ++target_total;
            }
        }
    }

    inline bool matches_target(int px, int py, int s) const {
        return (s <= 64) && has_target[s] && (target_x[s] == px) && (target_y[s] == py);
    }

    void dfs(int n, int m, int r, int a, int b, int hits, const StairWide& st) {
        ++res.visits;
        if (target_total > 0 && hits == target_total) {
            ++res.target_stops;
            return;
        }
        if (m == 2) {
            std::vector<Tile> closed;
            closed.reserve(n);
            for (int i = 0; i < n; ++i) {
                // Transpose back to original orientation
                closed.push_back({g_path_tiles[i].y, g_path_tiles[i].x, g_path_tiles[i].s});
            }
            std::sort(closed.begin(), closed.end());
            res.off_target_closures.push_back(std::move(closed));
            return;
        }
        if (st.x[m - 1] > MAX_COORD || st.y[0] > MAX_COORD) {
            res.coord_abort = true;
            return;
        }
        if (st.x[m - 1] > res.max_coord) res.max_coord = st.x[m - 1];
        if (st.y[0] > res.max_coord) res.max_coord = st.y[0];

        const int ab = a + b;
        int w_arr[32], h_arr[32];
        h_arr[0] = INF_DIST;
        w_arr[m - 1] = INF_DIST;
        for (int j = 0; j < m - 1; ++j) {
            const int w0 = st.x[j + 1] - st.x[j];
            const int w1 = st.y[j] - st.y[j + 1];
            w_arr[j] = w0;
            h_arr[j + 1] = w1;
            if (w0 < ab && w1 < ab && is_used(w0) && is_used(w1)) {
                return;
            }
        }

        // First eligible pair minimizing W[j] + H[j+1]
        int best_j = -1;
        int best_sum = INF_DIST;
        for (int j = 0; j < m - 1; ++j) {
            if (w_arr[j] <= h_arr[j] && h_arr[j + 1] <= w_arr[j + 1]) {
                const int sum_legs = w_arr[j] + h_arr[j + 1];
                if (sum_legs < best_sum) {
                    best_sum = sum_legs;
                    best_j = j;
                }
            }
        }

        // Left start first, then right start, increasing unused sizes, no new deferred minimum.
        for (int branch = 0; branch < 2; ++branch) {
            const int idx = best_j + branch;
            const int w_cur = w_arr[idx];
            const int h_cur = h_arr[idx];
            const int d = (w_cur < h_cur) ? w_cur : h_cur;
            const int px = st.x[idx];
            const int py = st.y[idx];
            const int lo = st.mn[idx];

            for (int s = lo; s <= d; ++s) {
                if (is_used(s)) continue;
                const int add_top = (s < h_cur) ? 1 : 0;
                const int add_right = (s < w_cur) ? 1 : 0;
                const int ins = add_top + add_right;
                if (ins > r) continue;

                StairWide child;
                int out_i = 0;
                for (int i = 0; i < idx; ++i) {
                    child.x[out_i] = st.x[i];
                    child.y[out_i] = st.y[i];
                    child.mn[out_i] = st.mn[i];
                    ++out_i;
                }
                if (add_top) {
                    child.x[out_i] = px;
                    child.y[out_i] = py + s;
                    child.mn[out_i] = 1;
                    ++out_i;
                }
                if (add_right) {
                    child.x[out_i] = px + s;
                    child.y[out_i] = py;
                    child.mn[out_i] = 1;
                    ++out_i;
                }
                for (int i = idx + 1; i < m; ++i) {
                    child.x[out_i] = st.x[i];
                    child.y[out_i] = st.y[i];
                    child.mn[out_i] = st.mn[i];
                    ++out_i;
                }

                g_path_tiles[n] = {px, py, s};
                set_used(s);
                int na = a, nb = b;
                if (s == a || s == b) {
                    compute_ab_from_low_word(na, nb);
                }
                const int new_hits = hits + (matches_target(px, py, s) ? 1 : 0);
                dfs(n + 1, out_i, r - ins, na, nb, new_hits, child);
                clr_used(s);
            }
        }
    }

    StageOneResult run(int ceiling_n, const std::vector<Tile>& original_patch, bool enable_targets) {
        res = StageOneResult{};
        configure_targets(original_patch, enable_targets);
        clear_all_used();
        for (int c = 1; c <= 8; ++c) {
            g_path_tiles[0] = {0, 0, 9};
            g_path_tiles[1] = {9, 0, c};
            set_used(9);
            set_used(c);
            StairWide init_st;
            init_st.x[0] = 0;     init_st.y[0] = 9; init_st.mn[0] = c + 1;
            init_st.x[1] = 9;     init_st.y[1] = c; init_st.mn[1] = 1;
            init_st.x[2] = 9 + c; init_st.y[2] = 0; init_st.mn[2] = 1;
            int a = 0, b = 0;
            compute_ab_from_low_word(a, b);
            int init_hits = (matches_target(0, 0, 9) ? 1 : 0) +
                            (matches_target(9, 0, c) ? 1 : 0);
            int init_r = ceiling_n - 2 - (3 - 2);
            if (init_r >= 0) {
                dfs(2, 3, init_r, a, b, init_hits, init_st);
            }
            clr_used(9);
            clr_used(c);
        }
        return res;
    }
};

// ============================================================================
// Stage 2: Exhaustive Level-3 extension from a lower-set patch (Section 5)
// ============================================================================

struct StairCompact {
    int32_t x[16];
    int32_t y[16];
    int32_t mn[16];
};

struct StageTwoResult {
    uint64_t visits = 0;
    int max_coord = 0;
    bool coord_abort = false;
    std::vector<std::vector<Tile>> closures;
    std::vector<std::pair<int, int>> closure_dims;
};

class StageTwoSolver {
public:
    StageTwoResult res;

    void dfs(int n, int m, int r, int a, int b, const StairCompact& st) {
        ++res.visits;
        if (m == 2) {
            std::vector<Tile> closed(g_path_tiles, g_path_tiles + n);
            std::sort(closed.begin(), closed.end());
            res.closures.push_back(std::move(closed));
            res.closure_dims.push_back({st.x[1], st.y[0]});
            return;
        }
        if (st.x[m - 1] > MAX_COORD || st.y[0] > MAX_COORD) {
            res.coord_abort = true;
            return;
        }
        if (st.x[m - 1] > res.max_coord) res.max_coord = st.x[m - 1];
        if (st.y[0] > res.max_coord) res.max_coord = st.y[0];

        int eff[16];
        for (int i = 0; i < m; ++i) {
            const int sm = st.mn[i];
            eff[i] = (sm > a) ? sm : a;
        }

        int w_arr[16], h_arr[16];
        uint8_t chg[16];
        h_arr[0] = INF_DIST;
        w_arr[m - 1] = INF_DIST;

        int total_chg = 0;
        for (int j = 0; j < m - 1; ++j) {
            const int w0 = st.x[j + 1] - st.x[j];
            const int w1 = st.y[j] - st.y[j + 1];
            w_arr[j] = w0;
            h_arr[j + 1] = w1;
            const int f0 = eff[j];
            const int f1 = eff[j + 1];
            if (f0 > w0 && f1 > w1) return;
            if ((w0 >= f0 && !is_used(w0)) || (w1 >= f1 && !is_used(w1))) {
                chg[j] = 0;
            } else {
                const int need0 = a + (b > f0 ? b : f0);
                const int need1 = a + (b > f1 ? b : f1);
                if (w0 < need0 && w1 < need1) return;
                chg[j] = 1;
                if (++total_chg > r) return;
            }
        }

        // Last eligible pair attaining the least score
        int best_j = -1;
        int best_score = INF_DIST;
        for (int j = 0; j < m - 1; ++j) {
            if (w_arr[j] <= h_arr[j] && h_arr[j + 1] <= w_arr[j + 1]) {
                const int sc0 = w_arr[j] - eff[j] + 1;
                const int sc1 = h_arr[j + 1] - eff[j + 1] + 1;
                const int sc = (sc0 > 0 ? sc0 : 0) + (sc1 > 0 ? sc1 : 0);
                if (sc <= best_score) {
                    best_score = sc;
                    best_j = j;
                }
            }
        }

        // 1. Right branch first: idx = best_j + 1, d = H[idx] <= W[idx]
        {
            const int idx = best_j + 1;
            const int d = h_arr[idx];
            const int px = st.x[idx];
            const int py = st.y[idx];
            const int inc = static_cast<int>(chg[idx - 1]) +
                            (idx < m - 1 ? static_cast<int>(chg[idx]) : 0);
            const int t = r - total_chg + inc;
            const int f = eff[idx];

            // Trial s = d
            const int ins_eq = (w_arr[idx] != d) ? 1 : 0;
            if (ins_eq <= t && d >= f && !is_used(d)) {
                StairCompact child;
                for (int i = 0; i < idx; ++i) {
                    child.x[i] = st.x[i];
                    child.y[i] = st.y[i];
                    child.mn[i] = st.mn[i];
                }
                if (ins_eq == 1) {
                    child.x[idx] = px + d;
                    child.y[idx] = py;
                    child.mn[idx] = 1;
                    for (int i = idx + 1; i < m; ++i) {
                        child.x[i] = st.x[i];
                        child.y[i] = st.y[i];
                        child.mn[i] = st.mn[i];
                    }
                } else {
                    for (int i = idx + 1; i < m; ++i) {
                        child.x[i - 1] = st.x[i];
                        child.y[i - 1] = st.y[i];
                        child.mn[i - 1] = st.mn[i];
                    }
                }
                g_path_tiles[n] = {px, py, d};
                set_used(d);
                int na = a, nb = b;
                if (d == a || d == b) {
                    compute_ab_from_low_word(na, nb);
                }
                dfs(n + 1, m - 1 + ins_eq, r - ins_eq, na, nb, child);
                clr_used(d);
            }

            // Strict trials s < d (Lemma 5.1, Level 3)
            if (t >= 3) {
                int lo = a + b;
                if (f > lo) lo = f;
                if (t == 3) {
                    const int lb3 = (2 * d) / 3 + 1;
                    if (lb3 > lo) lo = lb3;
                } else if (t == 4) {
                    const int lb4 = (d + a + 1) / 2;
                    if (lb4 > lo) lo = lb4;
                }
                if (d - 1 >= lo) {
                    StairCompact child;
                    for (int i = 0; i < idx; ++i) {
                        child.x[i] = st.x[i];
                        child.y[i] = st.y[i];
                        child.mn[i] = st.mn[i];
                    }
                    child.x[idx] = px;
                    child.mn[idx] = 1;
                    child.y[idx + 1] = py;
                    child.mn[idx + 1] = 1;
                    for (int i = idx + 1; i < m; ++i) {
                        child.x[i + 1] = st.x[i];
                        child.y[i + 1] = st.y[i];
                        child.mn[i + 1] = st.mn[i];
                    }
                    for (int s = d - 1; s >= lo; --s) {
                        if (is_used(s)) continue;
                        child.y[idx] = py + s;
                        child.x[idx + 1] = px + s;
                        g_path_tiles[n] = {px, py, s};
                        set_used(s);
                        // s >= a + b > b > a, so a and b are unchanged
                        dfs(n + 1, m + 1, r - 2, a, b, child);
                        clr_used(s);
                    }
                }
            }
        }

        // 2. Left branch second: idx = best_j, d = W[idx] <= H[idx],
        //    raising surviving right start's minimum to max(old_min, H[idx+1] + 1).
        {
            const int idx = best_j;
            const int d = w_arr[idx];
            const int px = st.x[idx];
            const int py = st.y[idx];
            const int inc = (idx > 0 ? static_cast<int>(chg[idx - 1]) : 0) +
                            static_cast<int>(chg[idx]);
            const int t = r - total_chg + inc;
            const int f = eff[idx];
            int raised_right_min = st.mn[idx + 1];
            if (h_arr[idx + 1] + 1 > raised_right_min) {
                raised_right_min = h_arr[idx + 1] + 1;
            }

            // Trial s = d
            const int ins_eq = (h_arr[idx] != d) ? 1 : 0;
            if (ins_eq <= t && d >= f && !is_used(d)) {
                StairCompact child;
                for (int i = 0; i < idx; ++i) {
                    child.x[i] = st.x[i];
                    child.y[i] = st.y[i];
                    child.mn[i] = st.mn[i];
                }
                if (ins_eq == 1) {
                    child.x[idx] = px;
                    child.y[idx] = py + d;
                    child.mn[idx] = 1;
                    for (int i = idx + 1; i < m; ++i) {
                        child.x[i] = st.x[i];
                        child.y[i] = st.y[i];
                        child.mn[i] = st.mn[i];
                    }
                    child.mn[idx + 1] = raised_right_min;
                } else {
                    for (int i = idx + 1; i < m; ++i) {
                        child.x[i - 1] = st.x[i];
                        child.y[i - 1] = st.y[i];
                        child.mn[i - 1] = st.mn[i];
                    }
                    child.mn[idx] = raised_right_min;
                }
                g_path_tiles[n] = {px, py, d};
                set_used(d);
                int na = a, nb = b;
                if (d == a || d == b) {
                    compute_ab_from_low_word(na, nb);
                }
                dfs(n + 1, m - 1 + ins_eq, r - ins_eq, na, nb, child);
                clr_used(d);
            }

            // Strict trials s < d (Lemma 5.1, Level 3)
            if (t >= 3) {
                int lo = a + b;
                if (f > lo) lo = f;
                if (t == 3) {
                    const int lb3 = (2 * d) / 3 + 1;
                    if (lb3 > lo) lo = lb3;
                } else if (t == 4) {
                    const int lb4 = (d + a + 1) / 2;
                    if (lb4 > lo) lo = lb4;
                }
                if (d - 1 >= lo) {
                    StairCompact child;
                    for (int i = 0; i < idx; ++i) {
                        child.x[i] = st.x[i];
                        child.y[i] = st.y[i];
                        child.mn[i] = st.mn[i];
                    }
                    child.x[idx] = px;
                    child.mn[idx] = 1;
                    child.y[idx + 1] = py;
                    child.mn[idx + 1] = 1;
                    for (int i = idx + 1; i < m; ++i) {
                        child.x[i + 1] = st.x[i];
                        child.y[i + 1] = st.y[i];
                        child.mn[i + 1] = st.mn[i];
                    }
                    child.mn[idx + 2] = raised_right_min;
                    for (int s = d - 1; s >= lo; --s) {
                        if (is_used(s)) continue;
                        child.y[idx] = py + s;
                        child.x[idx + 1] = px + s;
                        g_path_tiles[n] = {px, py, s};
                        set_used(s);
                        dfs(n + 1, m + 1, r - 2, a, b, child);
                        clr_used(s);
                    }
                }
            }
        }
    }

    StageTwoResult run(int ceiling_n, const std::vector<Tile>& prefix_tiles,
                       const std::vector<std::pair<int, int>>& starts,
                       const std::vector<int>& extra_forbidden_sides = {}) {
        res = StageTwoResult{};
        clear_all_used();
        const int n0 = static_cast<int>(prefix_tiles.size());
        for (int i = 0; i < n0; ++i) {
            g_path_tiles[i] = prefix_tiles[i];
            set_used(prefix_tiles[i].s);
        }
        for (int s : extra_forbidden_sides) {
            set_used(s);
        }
        const int m0 = static_cast<int>(starts.size());
        StairCompact init_st;
        for (int i = 0; i < m0; ++i) {
            init_st.x[i] = starts[i].first;
            init_st.y[i] = starts[i].second;
            init_st.mn[i] = 1;
        }
        int a = 0, b = 0;
        compute_ab_from_low_word(a, b);
        const int init_r = ceiling_n - n0 - (m0 - 2);
        if (init_r >= 0) {
            dfs(n0, m0, init_r, a, b, init_st);
        }
        return res;
    }
};

} // namespace

int main() {
    using Clock = std::chrono::steady_clock;
    const auto t_start = Clock::now();

    // ------------------------------------------------------------------------
    // 1. Paper certificates (Section 2)
    // ------------------------------------------------------------------------
    std::vector<Tile> moron_tiles = {
        {0, 0, 9},   {0, 9, 8},   {8, 9, 1},   {9, 0, 10},  {8, 10, 7},
        {15, 10, 4}, {0, 17, 15}, {19, 0, 14}, {15, 14, 18}
    };
    std::vector<Tile> moron_sorted = moron_tiles;
    std::sort(moron_sorted.begin(), moron_sorted.end());

    const CertReport moron_rep = verify_certificate(33, 32, moron_tiles);
    std::cout << "[Cert Moron 33x32] ok=" << moron_rep.ok
              << " cover=" << moron_rep.exact_cover
              << " distinct=" << moron_rep.distinct_sides
              << " corner9=" << moron_rep.has_corner_nine
              << " simple_area=" << moron_rep.simple_area
              << " simple_boundary=" << moron_rep.simple_boundary
              << " boundary=" << moron_rep.boundary_survivors << "/" << moron_rep.boundary_eligible
              << "\n";

    const std::vector<std::vector<int>> order44_bouwkamp = {
        {176, 234, 219}, {118, 58}, {31, 188}, {92, 48, 73, 63, 16},
        {47}, {23, 25}, {54, 64}, {110}, {21, 2}, {100}, {32, 81},
        {24, 30}, {20, 27, 49}, {18, 6}, {15, 29, 12}, {5, 22},
        {8, 7, 3}, {17}, {4, 14}, {1, 10}, {9}
    };
    std::vector<Tile> order44_tiles;
    const bool decoded_44 = decode_bouwkamp(44, 629, 407, order44_bouwkamp, order44_tiles);
    std::vector<Tile> order44_sorted = order44_tiles;
    std::sort(order44_sorted.begin(), order44_sorted.end());

    const CertReport order44_rep = decoded_44
        ? verify_certificate(629, 407, order44_tiles)
        : CertReport{};
    std::cout << "[Cert Order44 629x407] decoded=" << decoded_44
              << " ok=" << order44_rep.ok
              << " corners=(" << order44_rep.corners[0] << "," << order44_rep.corners[1]
              << "," << order44_rep.corners[2] << "," << order44_rep.corners[3] << ")"
              << " area_boxes=" << order44_rep.area_boxes
              << " area_hits=" << order44_rep.area_hits
              << " boundary=" << order44_rep.boundary_survivors << "/" << order44_rep.boundary_eligible
              << "\n";

    // ------------------------------------------------------------------------
    // 2. Extract and verify the 24-tile patch (Section 4)
    // ------------------------------------------------------------------------
    std::vector<Tile> patch24;
    for (const auto& t : order44_tiles) {
        if (t.x + t.s <= 150 && t.y + t.s <= 113) {
            patch24.push_back(t);
        }
    }
    const bool patch_ok = verify_patch_geometry(patch24);
    std::cout << "[Patch24] count=" << patch24.size() << " geometry_ok=" << patch_ok << "\n";

    // ------------------------------------------------------------------------
    // 3. Negative controls & positive sanity check
    // ------------------------------------------------------------------------
    // Control 1: Compound perfect squared rectangle (Moron 33x32 + 33x33 on top -> 33x65, corner 9)
    std::vector<Tile> compound_ctrl = moron_tiles;
    compound_ctrl.push_back({0, 32, 33});
    const CertReport ctrl_compound = verify_certificate(33, 65, compound_ctrl);
    const bool ctrl1_rejected = (!ctrl_compound.ok && ctrl_compound.exact_cover &&
                                 ctrl_compound.distinct_sides && ctrl_compound.has_corner_nine &&
                                 !ctrl_compound.simple_area && !ctrl_compound.simple_boundary);

    // Control 2: Corrupted order-44 certificate (shift one tile x by +1)
    std::vector<Tile> corrupt44 = order44_tiles;
    if (!corrupt44.empty()) corrupt44[0].x += 1;
    const CertReport ctrl_corrupt44 = verify_certificate(629, 407, corrupt44);
    const bool ctrl2_rejected = !ctrl_corrupt44.ok;

    // Control 3: Stage 1 search with shifted ceiling N=8 (below Moron's order 9)
    StageOneSolver stage_one_ctrl_solver;
    const StageOneResult ctrl_stage_one_8 = stage_one_ctrl_solver.run(8, patch24, false);
    const bool ctrl3_rejected = (!ctrl_stage_one_8.coord_abort &&
                                 ctrl_stage_one_8.off_target_closures.empty());

    // Control 4: Stage 2 search on Moron's 4-tile prefix (Section 5.1 wall example)
    // Positive sanity check at N=9 (must find Moron's reoriented 9-tile closure),
    // Negative control at N=9 with side 1 corrupted/pre-used (must NOT find it).
    const std::vector<Tile> moron_prefix = {
        {0, 0, 14}, {0, 14, 10}, {10, 14, 4}, {14, 0, 18}
    };
    const std::vector<std::pair<int, int>> moron_prefix_starts = {
        {0, 24}, {10, 18}, {32, 0}
    };
    std::vector<Tile> moron_reoriented_expected = {
        {0, 0, 14}, {0, 14, 10}, {10, 14, 4}, {14, 0, 18},
        {0, 24, 9}, {9, 24, 1}, {9, 25, 8}, {10, 18, 7}, {17, 18, 15}
    };
    std::sort(moron_reoriented_expected.begin(), moron_reoriented_expected.end());

    StageTwoSolver stage_two_ctrl_solver;
    const StageTwoResult sanity_moron_9 = stage_two_ctrl_solver.run(
        9, moron_prefix, moron_prefix_starts);
    bool sanity_found_moron = false;
    for (const auto& cl : sanity_moron_9.closures) {
        if (cl == moron_reoriented_expected) sanity_found_moron = true;
    }
    const StageTwoResult ctrl_moron_corrupt = stage_two_ctrl_solver.run(
        9, moron_prefix, moron_prefix_starts, {1});
    bool ctrl4_found_moron = false;
    for (const auto& cl : ctrl_moron_corrupt.closures) {
        if (cl == moron_reoriented_expected) ctrl4_found_moron = true;
    }
    const bool ctrl4_rejected = sanity_found_moron && !ctrl4_found_moron &&
                                ctrl_moron_corrupt.closures.empty();

    // Control 5: Stage 2 search on 24-tile patch with shifted ceiling N=36 (false claim min <= 36)
    const std::vector<std::pair<int, int>> patch24_starts = {
        {0, 113}, {118, 81}, {150, 0}
    };
    const StageTwoResult ctrl_shift36 = stage_two_ctrl_solver.run(36, patch24, patch24_starts);
    const bool ctrl5_rejected = (!ctrl_shift36.coord_abort && ctrl_shift36.closures.empty());

    const bool all_controls_rejected = ctrl1_rejected && ctrl2_rejected &&
                                       ctrl3_rejected && ctrl4_rejected && ctrl5_rejected;
    std::cout << "[Controls] compound_rej=" << ctrl1_rejected
              << " corrupt44_rej=" << ctrl2_rejected
              << " stage1_N8_rej=" << ctrl3_rejected
              << " moron_wall_sanity=" << sanity_found_moron
              << " moron_corrupt_rej=" << ctrl4_rejected
              << " stage2_N36_rej=" << ctrl5_rejected
              << " (N36_visits=" << ctrl_shift36.visits << ")\n" << std::flush;

    // ------------------------------------------------------------------------
    // 4. Main Stage 1 search: Reduction to 24-tile patch (N=44, c=1..8)
    // ------------------------------------------------------------------------
    const auto t_s1_start = Clock::now();
    StageOneSolver stage_one_main;
    const StageOneResult s1_res = stage_one_main.run(44, patch24, true);
    const double t_s1_sec = std::chrono::duration<double>(Clock::now() - t_s1_start).count();

    bool s1_only_moron = (!s1_res.coord_abort && !s1_res.off_target_closures.empty());
    for (const auto& cl : s1_res.off_target_closures) {
        if (!(cl == moron_sorted)) {
            s1_only_moron = false;
        }
    }
    std::cout << "[Stage1 N=44] visits=" << s1_res.visits
              << " target_stops=" << s1_res.target_stops
              << " off_target_closures=" << s1_res.off_target_closures.size()
              << " only_moron=" << s1_only_moron
              << " max_coord=" << s1_res.max_coord
              << " abort=" << s1_res.coord_abort
              << " elapsed_s=" << t_s1_sec << "\n" << std::flush;

    // ------------------------------------------------------------------------
    // 5. Main Stage 2 search: Exhaustive Level-3 extension from 24-tile patch (N=44)
    // ------------------------------------------------------------------------
    const auto t_s2_start = Clock::now();
    StageTwoSolver stage_two_main;
    const StageTwoResult s2_res = stage_two_main.run(44, patch24, patch24_starts);
    const double t_s2_sec = std::chrono::duration<double>(Clock::now() - t_s2_start).count();

    bool s2_unique_44 = (!s2_res.coord_abort && s2_res.closures.size() == 1 &&
                         s2_res.closures[0].size() == 44 &&
                         s2_res.closure_dims[0].first == 629 &&
                         s2_res.closure_dims[0].second == 407 &&
                         s2_res.closures[0] == order44_sorted);
    std::cout << "[Stage2 N=44] visits=" << s2_res.visits
              << " closures=" << s2_res.closures.size()
              << " unique_order44_629x407=" << s2_unique_44
              << " max_coord=" << s2_res.max_coord
              << " abort=" << s2_res.coord_abort
              << " elapsed_s=" << t_s2_sec << "\n" << std::flush;

    const double total_sec = std::chrono::duration<double>(Clock::now() - t_start).count();

    // ------------------------------------------------------------------------
    // 6. Final verdict and JSON output line
    // ------------------------------------------------------------------------
    const bool claim_holds = moron_rep.ok && decoded_44 && order44_rep.ok &&
                             patch_ok && s1_only_moron && s2_unique_44;
    const std::string result_str = claim_holds ? "HOLDS" : "FAILS";
    const std::string control_str = all_controls_rejected ? "REJECTED" : "ACCEPTED";

    std::ostringstream nums;
    nums << "moron_boundary=" << moron_rep.boundary_survivors << "/" << moron_rep.boundary_eligible
         << "; order44_area_boxes=" << order44_rep.area_boxes
         << "; order44_area_hits=" << order44_rep.area_hits
         << "; order44_boundary=" << order44_rep.boundary_survivors << "/" << order44_rep.boundary_eligible
         << "; stage1_visits=" << s1_res.visits
         << "; stage1_target_stops=" << s1_res.target_stops
         << "; stage1_off_target_closures=" << s1_res.off_target_closures.size()
         << "; stage1_max_coord=" << s1_res.max_coord
         << "; stage2_visits=" << s2_res.visits
         << "; stage2_closures=" << s2_res.closures.size()
         << "; stage2_max_coord=" << s2_res.max_coord
         << "; ctrl_N36_visits=" << ctrl_shift36.visits
         << "; total_sec=" << total_sec;

    std::cout << "{\"result\": \"" << result_str
              << "\", \"checked\": \"Moron 33x32 and order-44 629x407 certificates (exact cover, distinct sides, corner 9, whole-tile area and boundary simplicity), 24-tile patch lower-set geometry, complete Stage 1 search (N=44, c=1..8) reducing non-Moron completions to the 24-tile patch, and complete Stage 2 Level-3 search (N=44) proving no completion of order <=43 and unique order-44 629x407 completion\", \"not_checked\": \"Theorem 2 infinite family 91+70k (not part of the main finite classification claim)\", \"control\": \""
              << control_str << "\", \"numbers\": \"" << nums.str() << "\"}\n";

    return 0;
}
