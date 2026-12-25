#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace {

constexpr int INF = 1000000000;

inline int popcnt(uint32_t x) {
    int c = 0;
    while (x) {
        x &= (x - 1);
        ++c;
    }
    return c;
}

inline int mod6(int x) {
    int r = x % 6;
    return r < 0 ? r + 6 : r;
}

int64_t expected_S(int m, int n) {
    int h = std::min(m, n);
    int l = std::max(m, n);
    if (h == 1) return l;
    if (h == 2) return (3 * l + 1) / 2;
    if (h == 3) return 2 * l + 1;
    if (h == 4) return (30 * l + 10) / 11;
    int64_t A = 1LL * m * n;
    int eps = (A % 3 == 1 && ((m % 2 == 1) || (n % 2 == 1))) ? 1 : 0;
    return 1 + (2 * A) / 3 + eps;
}

int e_star(int m, int n) {
    int64_t A = 1LL * m * n;
    int eps = (A % 3 == 1 && ((m % 2 == 1) || (n % 2 == 1))) ? 1 : 0;
    int64_t L = 1 + (2 * A) / 3 + eps;
    return static_cast<int>(3 * L - 2 * A);
}

// ---------- Brute-force reference on tiny boards ----------
int brute_force_S(int m, int n) {
    int num_h = m * (n + 1);
    int num_v = (m + 1) * n;
    int total_edges = num_h + num_v;
    struct RectMask { uint32_t mask; };
    std::vector<uint32_t> rects;
    for (int x1 = 0; x1 < m; ++x1) {
        for (int x2 = x1 + 1; x2 <= m; ++x2) {
            for (int y1 = 0; y1 < n; ++y1) {
                for (int y2 = y1 + 1; y2 <= n; ++y2) {
                    uint32_t mask = 0;
                    for (int x = x1; x < x2; ++x) {
                        mask |= (1u << (y1 * m + x));
                        mask |= (1u << (y2 * m + x));
                    }
                    for (int y = y1; y < y2; ++y) {
                        mask |= (1u << (num_h + y * (m + 1) + x1));
                        mask |= (1u << (num_h + y * (m + 1) + x2));
                    }
                    rects.push_back(mask);
                }
            }
        }
    }
    int best = total_edges;
    uint32_t lim = 1u << total_edges;
    for (uint32_t del = 0; del < lim; ++del) {
        int c = popcnt(del);
        if (c >= best) continue;
        bool ok = true;
        for (uint32_t rm : rects) {
            if ((del & rm) == 0) {
                ok = false;
                break;
            }
        }
        if (ok) best = c;
    }
    return best;
}

// ---------- Exact Column Transfer (Section 9) ----------
struct TransferSpec {
    int h;
    int a;
    int b;
    int g;
    int support;
    std::vector<int> ledger;
};

struct TransferResult {
    bool ok = false;
    int computed_g = -1;
    int computed_support_a = -1;
    int computed_support_b = -1;
    std::vector<int> f;
    std::string err;
};

TransferResult run_column_transfer(const TransferSpec& spec, bool corrupt_a_cost = false,
                                   int formula_shift = 0) {
    TransferResult res;
    int h = spec.h;
    int M = h * (h + 1) / 2;
    uint32_t num_states = 1u << M;

    // Pair index table in lexicographic order: (a, b) with 0 <= a < b <= h
    std::vector<std::vector<int>> pid(h + 1, std::vector<int>(h + 1, -1));
    int idx = 0;
    for (int i = 0; i <= h; ++i) {
        for (int j = i + 1; j <= h; ++j) {
            pid[i][j] = idx++;
        }
    }

    // Precompute H(u) and deduplicate identical masks keeping minimal cost
    int num_u = 1 << (h + 1);
    std::vector<std::pair<uint32_t, int>> h_trans;
    {
        std::vector<int> best_cost(num_states, INF);
        std::vector<uint32_t> seen_masks;
        for (int u = 0; u < num_u; ++u) {
            uint32_t mask = 0;
            for (int i = 0; i <= h; ++i) {
                if (!((u >> i) & 1)) continue;
                for (int j = i + 1; j <= h; ++j) {
                    if ((u >> j) & 1) mask |= (1u << pid[i][j]);
                }
            }
            int cost = (h + 1) - popcnt(static_cast<uint32_t>(u));
            if (best_cost[mask] == INF) seen_masks.push_back(mask);
            if (cost < best_cost[mask]) best_cost[mask] = cost;
        }
        for (uint32_t m : seen_masks) {
            h_trans.push_back({m, best_cost[m]});
        }
    }

    // Precompute V(v) for all v in [0, 2^h)
    int num_v = 1 << h;
    std::vector<uint32_t> v_mask(num_v, 0);
    std::vector<int> v_cost(num_v, 0);
    for (int v = 0; v < num_v; ++v) {
        uint32_t mask = 0;
        for (int i = 0; i < h; ++i) {
            for (int j = i + 1; j <= h; ++j) {
                bool all_in = true;
                for (int k = i; k < j; ++k) {
                    if (!((v >> k) & 1)) {
                        all_in = false;
                        break;
                    }
                }
                if (all_in) mask |= (1u << pid[i][j]);
            }
        }
        v_mask[v] = mask;
        v_cost[v] = h - popcnt(static_cast<uint32_t>(v));
    }

    std::vector<int> F(num_states, INF);
    std::vector<int> G(num_states, INF);
    std::vector<std::pair<uint32_t, int>> active_Q;
    std::vector<uint32_t> active_R_masks;
    std::vector<std::pair<uint32_t, int>> active_R;
    std::vector<uint32_t> next_Q_masks;

    // l = 0 initialization
    for (int v = 0; v < num_v; ++v) {
        uint32_t q = v_mask[v];
        if (F[q] == INF) next_Q_masks.push_back(q);
        if (v_cost[v] < F[q]) F[q] = v_cost[v];
    }
    int f0 = INF;
    for (uint32_t q : next_Q_masks) {
        active_Q.push_back({q, F[q]});
        if (F[q] < f0) f0 = F[q];
        F[q] = INF;
    }
    next_Q_masks.clear();

    res.f.resize(spec.b + 1, INF);
    res.f[0] = f0;

    std::vector<std::pair<uint32_t, int>> snap_a, snap_b;
    auto take_snapshot = [&](int fx) {
        std::vector<std::pair<uint32_t, int>> snap = active_Q;
        std::sort(snap.begin(), snap.end());
        for (auto& kv : snap) kv.second -= fx;
        return snap;
    };

    if (spec.a == 0) {
        snap_a = take_snapshot(f0);
        if (corrupt_a_cost && !snap_a.empty()) snap_a[0].second += 1;
    }

    for (int l = 1; l <= spec.b; ++l) {
        // Step 1: Q -> R = Q & H(u)
        active_R_masks.clear();
        for (const auto& ht : h_trans) {
            uint32_t hm = ht.first;
            int uc = ht.second;
            for (const auto& qs : active_Q) {
                uint32_t r = qs.first & hm;
                int nc = qs.second + uc;
                if (nc < G[r]) {
                    if (G[r] == INF) active_R_masks.push_back(r);
                    G[r] = nc;
                }
            }
        }
        active_R.clear();
        active_R.reserve(active_R_masks.size());
        for (uint32_t r : active_R_masks) {
            active_R.push_back({r, G[r]});
            G[r] = INF;
        }

        // Step 2: R -> Q' = R | V(v) with (R & V(v)) == 0
        next_Q_masks.clear();
        for (int v = 0; v < num_v; ++v) {
            uint32_t vm = v_mask[v];
            int vc = v_cost[v];
            for (const auto& rs : active_R) {
                if ((rs.first & vm) != 0) continue;
                uint32_t q2 = rs.first | vm;
                int nc = rs.second + vc;
                if (nc < F[q2]) {
                    if (F[q2] == INF) next_Q_masks.push_back(q2);
                    F[q2] = nc;
                }
            }
        }
        active_Q.clear();
        active_Q.reserve(next_Q_masks.size());
        int fl = INF;
        for (uint32_t q2 : next_Q_masks) {
            int c = F[q2];
            active_Q.push_back({q2, c});
            if (c < fl) fl = c;
            F[q2] = INF;
        }
        res.f[l] = fl;

        if (l == spec.a) {
            snap_a = take_snapshot(fl);
            if (corrupt_a_cost && !snap_a.empty()) snap_a[0].second += 1;
        }
        if (l == spec.b) {
            snap_b = take_snapshot(fl);
        }
    }

    res.computed_support_a = static_cast<int>(snap_a.size());
    res.computed_support_b = static_cast<int>(snap_b.size());
    res.computed_g = res.f[spec.b] - res.f[spec.a];

    std::ostringstream oss;
    bool ok = true;
    if (snap_a != snap_b) {
        ok = false;
        oss << "normalized vector mismatch between a=" << spec.a << " and b=" << spec.b << "; ";
    }
    if (res.computed_support_b != spec.support) {
        ok = false;
        oss << "support=" << res.computed_support_b << " != expected " << spec.support << "; ";
    }
    if (res.computed_g != spec.g) {
        ok = false;
        oss << "gain=" << res.computed_g << " != expected " << spec.g << "; ";
    }
    if (static_cast<int>(spec.ledger.size()) != spec.b + 1) {
        ok = false;
        oss << "ledger size mismatch; ";
    } else {
        for (int l = 0; l <= spec.b; ++l) {
            if (res.f[l] != spec.ledger[l]) {
                ok = false;
                oss << "ledger mismatch at l=" << l << " got " << res.f[l]
                    << " expected " << spec.ledger[l] << "; ";
            }
            if (l >= 1 && res.f[l] != expected_S(l, h) + formula_shift) {
                ok = false;
                oss << "formula mismatch at l=" << l << " got " << res.f[l]
                    << " expected " << (expected_S(l, h) + formula_shift) << "; ";
            }
        }
    }
    // Verify arithmetic recurrence of Theorem 1 formula from l >= max(a, 1)
    int period = spec.b - spec.a;
    int check_end = std::max(spec.b, h) + 2 * period + 12;
    for (int l = std::max(spec.a, 1); l <= check_end; ++l) {
        if (expected_S(l + period, h) != expected_S(l, h) + spec.g) {
            ok = false;
            oss << "formula recurrence fails at l=" << l << "; ";
            break;
        }
    }
    res.ok = ok;
    res.err = oss.str();
    return res;
}

// ---------- Geometric Tiling & Local Criteria ----------
struct Board {
    int w = 0;
    int h = 0;
    std::vector<std::string> rows;
};

Board parse_board(const std::vector<std::string>& raw, int expected_w, int expected_h,
                  int expected_ax, std::string& err) {
    Board B;
    B.h = static_cast<int>(raw.size());
    if (B.h != expected_h) {
        err = "row count mismatch";
        return B;
    }
    B.w = expected_w;
    B.rows.reserve(B.h);
    for (int y = 0; y < B.h; ++y) {
        const std::string& s = raw[y];
        std::string clean;
        if (expected_ax >= 0) {
            if (static_cast<int>(s.size()) != expected_w + 2 ||
                s[expected_ax] != '|' || s[expected_ax + 7] != '|') {
                err = "bar format mismatch at row " + std::to_string(y);
                return B;
            }
            clean.reserve(expected_w);
            for (int i = 0; i < static_cast<int>(s.size()); ++i) {
                if (i != expected_ax && i != expected_ax + 7) clean.push_back(s[i]);
            }
        } else {
            if (static_cast<int>(s.size()) != expected_w) {
                err = "width mismatch at row " + std::to_string(y);
                return B;
            }
            clean = s;
        }
        B.rows.push_back(std::move(clean));
    }
    return B;
}

Board expand_1d(const Board& base, int ax, int p) {
    Board out;
    out.h = base.h;
    out.w = base.w + 6 * (p - 1);
    out.rows.reserve(out.h);
    for (int y = 0; y < base.h; ++y) {
        std::string r = base.rows[y].substr(0, ax);
        std::string mid = base.rows[y].substr(ax, 6);
        for (int k = 0; k < p; ++k) r += mid;
        r += base.rows[y].substr(ax + 6);
        out.rows.push_back(std::move(r));
    }
    return out;
}

Board expand_2d(const Board& base, int ax, int ay, int px, int py) {
    Board hx = expand_1d(base, ax, px);
    Board out;
    out.w = hx.w;
    out.h = base.h + 6 * (py - 1);
    out.rows.reserve(out.h);
    for (int y = 0; y < ay; ++y) out.rows.push_back(hx.rows[y]);
    for (int k = 0; k < py; ++k) {
        for (int y = ay; y < ay + 6; ++y) out.rows.push_back(hx.rows[y]);
    }
    for (int y = ay + 6; y < base.h; ++y) out.rows.push_back(hx.rows[y]);
    return out;
}

struct ArmPair {
    int dx1, dy1, dx2, dy2;
};

bool elbow_arms(char ch, ArmPair& ap) {
    switch (ch) {
        case 'N': ap = {0, -1, 1, 0}; return true;
        case 'E': ap = {1, 0, 0, 1}; return true;
        case 'S': ap = {0, 1, -1, 0}; return true;
        case 'W': ap = {-1, 0, 0, -1}; return true;
        default: return false;
    }
}

struct DecodedBoard {
    bool valid = false;
    std::string err;
    int w = 0;
    int h = 0;
    int singletons = 0;
    int tiles = 0;
    int deletions = 0;
    std::vector<std::vector<int>> tile_id;
    std::vector<std::vector<uint8_t>> H_del; // (h+1) x w
    std::vector<std::vector<uint8_t>> V_del; // h x (w+1)
};

DecodedBoard decode_board(const Board& B) {
    DecodedBoard D;
    D.w = B.w;
    D.h = B.h;
    D.tile_id.assign(D.h, std::vector<int>(D.w, -2));
    D.H_del.assign(D.h + 1, std::vector<uint8_t>(D.w, 0));
    D.V_del.assign(D.h, std::vector<uint8_t>(D.w + 1, 0));

    auto delete_shared = [&](int x, int y, int ax, int ay) {
        if (ax == x && ay == y - 1) D.H_del[y][x] = 1;
        else if (ax == x && ay == y + 1) D.H_del[y + 1][x] = 1;
        else if (ax == x - 1 && ay == y) D.V_del[y][x] = 1;
        else if (ax == x + 1 && ay == y) D.V_del[y][x + 1] = 1;
    };

    for (int y = 0; y < D.h; ++y) {
        for (int x = 0; x < D.w; ++x) {
            char ch = B.rows[y][x];
            if (ch != 'N' && ch != 'E' && ch != 'S' && ch != 'W' && ch != '.' && ch != 'o') {
                D.err = "invalid char";
                return D;
            }
            if (ch == 'o') {
                if (D.tile_id[y][x] != -2) {
                    D.err = "overlap at singleton";
                    return D;
                }
                D.tile_id[y][x] = -1;
                ++D.singletons;
                // Priority: north, west, east, south
                if (y == 0) D.H_del[0][x] = 1;
                else if (x == 0) D.V_del[y][0] = 1;
                else if (x == D.w - 1) D.V_del[y][D.w] = 1;
                else if (y == D.h - 1) D.H_del[D.h][x] = 1;
                else {
                    D.err = "interior singleton at (" + std::to_string(x) + "," + std::to_string(y) + ")";
                    return D;
                }
            } else {
                ArmPair ap;
                if (elbow_arms(ch, ap)) {
                    int tid = D.tiles++;
                    if (D.tile_id[y][x] != -2) {
                        D.err = "overlap at elbow";
                        return D;
                    }
                    D.tile_id[y][x] = tid;
                    int coords[2][2] = {{x + ap.dx1, y + ap.dy1}, {x + ap.dx2, y + ap.dy2}};
                    for (int k = 0; k < 2; ++k) {
                        int ax = coords[k][0], ay = coords[k][1];
                        if (ax < 0 || ax >= D.w || ay < 0 || ay >= D.h) {
                            D.err = "off-board arm";
                            return D;
                        }
                        if (B.rows[ay][ax] != '.') {
                            D.err = "arm cell is not '.'";
                            return D;
                        }
                        if (D.tile_id[ay][ax] != -2) {
                            D.err = "overlap at arm";
                            return D;
                        }
                        D.tile_id[ay][ax] = tid;
                        delete_shared(x, y, ax, ay);
                    }
                }
            }
        }
    }

    for (int y = 0; y < D.h; ++y) {
        for (int x = 0; x < D.w; ++x) {
            if (D.tile_id[y][x] == -2) {
                D.err = "uncovered '.' cell at (" + std::to_string(x) + "," + std::to_string(y) + ")";
                return D;
            }
        }
    }

    int del_cnt = 0;
    for (int y = 0; y <= D.h; ++y)
        for (int x = 0; x < D.w; ++x) del_cnt += D.H_del[y][x];
    for (int y = 0; y < D.h; ++y)
        for (int x = 0; x <= D.w; ++x) del_cnt += D.V_del[y][x];
    D.deletions = del_cnt;
    if (D.deletions != 2 * D.tiles + D.singletons) {
        D.err = "deletion count mismatch";
        return D;
    }
    D.valid = true;
    return D;
}

bool check_lemma5(const DecodedBoard& D, std::string& err) {
    if (D.singletons <= 0 || D.w <= 4 || D.h <= 4) {
        err = "Lemma 5 preconditions failed";
        return false;
    }
    // Interior horizontal 5-runs
    for (int y = 1; y < D.h; ++y) {
        int run = 0;
        for (int x = 0; x < D.w; ++x) {
            if (D.H_del[y][x] == 0) {
                if (++run >= 5) {
                    err = "interior horizontal 5-run";
                    return false;
                }
            } else {
                run = 0;
            }
        }
    }
    // Interior vertical 5-runs
    for (int x = 1; x < D.w; ++x) {
        int run = 0;
        for (int y = 0; y < D.h; ++y) {
            if (D.V_del[y][x] == 0) {
                if (++run >= 5) {
                    err = "interior vertical 5-run";
                    return false;
                }
            } else {
                run = 0;
            }
        }
    }
    // No 2x3 or 3x2 complementary pair of L-trominoes
    auto has_pair = [&](int x0, int y0, int bw, int bh) {
        int t1 = -2, t2 = -2;
        for (int y = y0; y < y0 + bh; ++y) {
            for (int x = x0; x < x0 + bw; ++x) {
                int t = D.tile_id[y][x];
                if (t < 0) return false;
                if (t1 == -2 || t == t1) t1 = t;
                else if (t2 == -2 || t == t2) t2 = t;
                else return false;
            }
        }
        return (t1 >= 0 && t2 >= 0);
    };
    for (int y = 0; y <= D.h - 2; ++y)
        for (int x = 0; x <= D.w - 3; ++x)
            if (has_pair(x, y, 3, 2)) { err = "forbidden 3x2 pair"; return false; }
    for (int y = 0; y <= D.h - 3; ++y)
        for (int x = 0; x <= D.w - 2; ++x)
            if (has_pair(x, y, 2, 3)) { err = "forbidden 2x3 pair"; return false; }
    return true;
}

bool check_lemma6(const DecodedBoard& D, std::string& err) {
    if (D.singletons <= 0 || D.w <= 4 || D.h <= 4) {
        err = "Lemma 6 preconditions failed";
        return false;
    }
    // (i) interior horizontal 5-runs
    for (int y = 1; y < D.h; ++y) {
        int run = 0;
        for (int x = 0; x < D.w; ++x) {
            if (D.H_del[y][x] == 0) {
                if (++run >= 5) {
                    err = "Lemma 6(i) horizontal 5-run";
                    return false;
                }
            } else {
                run = 0;
            }
        }
    }
    // (ii) every interior vertical line has >= 1 deletion
    for (int x = 1; x < D.w; ++x) {
        bool has_del = false;
        for (int y = 0; y < D.h; ++y) {
            if (D.V_del[y][x]) { has_del = true; break; }
        }
        if (!has_del) {
            err = "Lemma 6(ii) intact interior vertical line";
            return false;
        }
    }
    // (iii) every rectangle of width <= 4 has a deleted perimeter edge
    std::vector<std::vector<int>> H_pref(D.h + 1, std::vector<int>(D.w + 1, 0));
    for (int y = 0; y <= D.h; ++y)
        for (int x = 0; x < D.w; ++x) H_pref[y][x + 1] = H_pref[y][x] + D.H_del[y][x];
    std::vector<std::vector<int>> V_pref(D.w + 1, std::vector<int>(D.h + 1, 0));
    for (int x = 0; x <= D.w; ++x)
        for (int y = 0; y < D.h; ++y) V_pref[x][y + 1] = V_pref[x][y] + D.V_del[y][x];

    for (int x1 = 0; x1 < D.w; ++x1) {
        int max_x2 = std::min(D.w, x1 + 4);
        for (int x2 = x1 + 1; x2 <= max_x2; ++x2) {
            for (int y1 = 0; y1 < D.h; ++y1) {
                for (int y2 = y1 + 1; y2 <= D.h; ++y2) {
                    int dels = (H_pref[y1][x2] - H_pref[y1][x1]) +
                               (H_pref[y2][x2] - H_pref[y2][x1]) +
                               (V_pref[x1][y2] - V_pref[x1][y1]) +
                               (V_pref[x2][y2] - V_pref[x2][y1]);
                    if (dels == 0) {
                        err = "Lemma 6(iii) surviving narrow rectangle";
                        return false;
                    }
                }
            }
        }
    }
    return true;
}

int64_t check_all_rectangles(const DecodedBoard& D, int64_t& survivors) {
    std::vector<std::vector<int>> H_pref(D.h + 1, std::vector<int>(D.w + 1, 0));
    for (int y = 0; y <= D.h; ++y)
        for (int x = 0; x < D.w; ++x) H_pref[y][x + 1] = H_pref[y][x] + D.H_del[y][x];
    std::vector<std::vector<int>> V_pref(D.w + 1, std::vector<int>(D.h + 1, 0));
    for (int x = 0; x <= D.w; ++x)
        for (int y = 0; y < D.h; ++y) V_pref[x][y + 1] = V_pref[x][y] + D.V_del[y][x];

    int64_t checked = 0;
    survivors = 0;
    for (int x1 = 0; x1 < D.w; ++x1) {
        for (int x2 = x1 + 1; x2 <= D.w; ++x2) {
            for (int y1 = 0; y1 < D.h; ++y1) {
                for (int y2 = y1 + 1; y2 <= D.h; ++y2) {
                    ++checked;
                    int dels = (H_pref[y1][x2] - H_pref[y1][x1]) +
                               (H_pref[y2][x2] - H_pref[y2][x1]) +
                               (V_pref[x1][y2] - V_pref[x1][y1]) +
                               (V_pref[x2][y2] - V_pref[x2][y1]);
                    if (dels == 0) ++survivors;
                }
            }
        }
    }
    return checked;
}

// ---------- 6x6 Periodic Bulk & Core Preservation (Section 7) ----------
const std::array<std::string, 6> BULK = {
    ".S.N..",
    "..E..W",
    "W...S.",
    ".N...E",
    "E..W..",
    "..S.N."
};

bool verify_bulk_torus(std::string& err) {
    int tid[6][6];
    for (int y = 0; y < 6; ++y)
        for (int x = 0; x < 6; ++x) tid[y][x] = -1;
    uint8_t hdel[6][6] = {};
    uint8_t vdel[6][6] = {};
    int tiles = 0;

    for (int y = 0; y < 6; ++y) {
        for (int x = 0; x < 6; ++x) {
            ArmPair ap;
            if (elbow_arms(BULK[y][x], ap)) {
                int id = tiles++;
                if (tid[y][x] != -1) { err = "bulk elbow overlap"; return false; }
                tid[y][x] = id;
                int offs[2][2] = {{ap.dx1, ap.dy1}, {ap.dx2, ap.dy2}};
                for (int k = 0; k < 2; ++k) {
                    int dx = offs[k][0], dy = offs[k][1];
                    int ax = mod6(x + dx), ay = mod6(y + dy);
                    if (BULK[ay][ax] != '.') { err = "bulk arm not dot"; return false; }
                    if (tid[ay][ax] != -1) { err = "bulk arm overlap"; return false; }
                    tid[ay][ax] = id;
                    if (dx == 0 && dy == -1) hdel[y][x] = 1;
                    else if (dx == 0 && dy == 1) hdel[mod6(y + 1)][x] = 1;
                    else if (dx == -1 && dy == 0) vdel[y][x] = 1;
                    else if (dx == 1 && dy == 0) vdel[y][mod6(x + 1)] = 1;
                }
            }
        }
    }
    for (int y = 0; y < 6; ++y)
        for (int x = 0; x < 6; ++x)
            if (tid[y][x] == -1) { err = "bulk uncovered cell"; return false; }

    // Check every line has exactly 2 deletions per period and no 5-run
    for (int y = 0; y < 6; ++y) {
        int s = 0;
        for (int x = 0; x < 6; ++x) s += hdel[y][x];
        if (s != 2) { err = "bulk h-line deletions != 2"; return false; }
        for (int start = 0; start < 6; ++start) {
            int dels = 0;
            for (int k = 0; k < 5; ++k) dels += hdel[y][mod6(start + k)];
            if (dels == 0) { err = "bulk h 5-run"; return false; }
        }
    }
    for (int x = 0; x < 6; ++x) {
        int s = 0;
        for (int y = 0; y < 6; ++y) s += vdel[y][x];
        if (s != 2) { err = "bulk v-line deletions != 2"; return false; }
        for (int start = 0; start < 6; ++start) {
            int dels = 0;
            for (int k = 0; k < 5; ++k) dels += vdel[mod6(start + k)][x];
            if (dels == 0) { err = "bulk v 5-run"; return false; }
        }
    }
    // Check no 2x3 or 3x2 complementary pair on torus
    for (int y0 = 0; y0 < 6; ++y0) {
        for (int x0 = 0; x0 < 6; ++x0) {
            int dims[2][2] = {{3, 2}, {2, 3}};
            for (int d = 0; d < 2; ++d) {
                std::set<int> ids;
                for (int dy = 0; dy < dims[d][1]; ++dy)
                    for (int dx = 0; dx < dims[d][0]; ++dx)
                        ids.insert(tid[mod6(y0 + dy)][mod6(x0 + dx)]);
                if (ids.size() <= 2) { err = "bulk complementary pair"; return false; }
            }
        }
    }
    return true;
}

bool check_core_preservation(const Board& B, int b, int px, int py,
                             int& protected_tiles, std::string& err) {
    protected_tiles = 0;
    auto in_core = [&](int x, int y) {
        return x >= b && x < B.w - b && y >= b && y < B.h - b;
    };
    for (int y0 = b - 1; y0 <= B.h - b; ++y0) {
        for (int x0 = b - 1; x0 <= B.w - b; ++x0) {
            char ch = BULK[mod6(y0 + py)][mod6(x0 + px)];
            ArmPair ap;
            if (!elbow_arms(ch, ap)) continue;
            int x1 = x0 + ap.dx1, y1 = y0 + ap.dy1;
            int x2 = x0 + ap.dx2, y2 = y0 + ap.dy2;
            if (!(in_core(x0, y0) || in_core(x1, y1) || in_core(x2, y2))) continue;
            ++protected_tiles;
            if (x0 < 0 || x0 >= B.w || y0 < 0 || y0 >= B.h ||
                x1 < 0 || x1 >= B.w || y1 < 0 || y1 >= B.h ||
                x2 < 0 || x2 >= B.w || y2 < 0 || y2 >= B.h) {
                err = "protected tile out of bounds";
                return false;
            }
            if (B.rows[y0][x0] != ch || B.rows[y1][x1] != '.' || B.rows[y2][x2] != '.') {
                err = "core bulk tile not preserved at (" + std::to_string(x0) + "," + std::to_string(y0) + ")";
                return false;
            }
        }
    }
    return true;
}

// ---------- Section 11: Height-4 Integer Potential ----------
struct PotentialResult {
    bool ok = false;
    int min_p = 0;
    int max_p = 0;
    int initial_checked = 0;
    int transitions_checked = 0;
    std::string err;
};

PotentialResult check_height4_potential(int slope_num = 30) {
    PotentialResult res;
    constexpr int h = 4;
    constexpr int M = 10;
    constexpr int N = 1 << M; // 1024
    int pid[5][5];
    int idx = 0;
    for (int i = 0; i <= h; ++i)
        for (int j = i + 1; j <= h; ++j) pid[i][j] = idx++;

    uint32_t h_mask[32], v_mask[16];
    int u_cost[32], v_cost[16];
    for (int u = 0; u < 32; ++u) {
        uint32_t m = 0;
        for (int i = 0; i <= h; ++i)
            if ((u >> i) & 1)
                for (int j = i + 1; j <= h; ++j)
                    if ((u >> j) & 1) m |= (1u << pid[i][j]);
        h_mask[u] = m;
        u_cost[u] = 5 - popcnt(static_cast<uint32_t>(u));
    }
    for (int v = 0; v < 16; ++v) {
        uint32_t m = 0;
        for (int i = 0; i < h; ++i)
            for (int j = i + 1; j <= h; ++j) {
                bool ok = true;
                for (int k = i; k < j; ++k)
                    if (!((v >> k) & 1)) { ok = false; break; }
                if (ok) m |= (1u << pid[i][j]);
            }
        v_mask[v] = m;
        v_cost[v] = 4 - popcnt(static_cast<uint32_t>(v));
    }

    std::vector<int> P(N, 0), Pnext(N, 0);
    for (int step = 0; step < 11; ++step) {
        for (int s = 0; s < N; ++s) {
            int best = 0;
            for (int u = 0; u < 32; ++u) {
                uint32_t r = static_cast<uint32_t>(s) & h_mask[u];
                for (int v = 0; v < 16; ++v) {
                    if ((r & v_mask[v]) != 0) continue;
                    uint32_t t = r | v_mask[v];
                    int c = u_cost[u] + v_cost[v];
                    int val = slope_num - 11 * c + P[t];
                    if (val > best) best = val;
                }
            }
            Pnext[s] = best;
        }
        P.swap(Pnext);
    }

    res.min_p = *std::min_element(P.begin(), P.end());
    res.max_p = *std::max_element(P.begin(), P.end());

    bool ok = true;
    std::ostringstream oss;
    if (res.min_p < 0) { ok = false; oss << "min_p < 0; "; }

    // Check all 16 initial inequalities: P(s0) <= 11 * k
    for (int v = 0; v < 16; ++v) {
        ++res.initial_checked;
        if (P[v_mask[v]] > 11 * v_cost[v]) {
            ok = false;
            oss << "initial inequality failed at v=" << v << "; ";
            break;
        }
    }
    // Check all legal labelled transitions: 11*c - slope_num >= P(t) - P(s)
    for (int s = 0; s < N; ++s) {
        for (int u = 0; u < 32; ++u) {
            uint32_t r = static_cast<uint32_t>(s) & h_mask[u];
            for (int v = 0; v < 16; ++v) {
                if ((r & v_mask[v]) != 0) continue;
                ++res.transitions_checked;
                uint32_t t = r | v_mask[v];
                int c = u_cost[u] + v_cost[v];
                if (11 * c - slope_num < P[t] - P[s]) {
                    if (ok) oss << "transition inequality failed at s=" << s << "; ";
                    ok = false;
                }
            }
        }
    }
    res.ok = ok;
    res.err = oss.str();
    return res;
}

// ---------- Certificate Data Structs ----------
struct LargeCert {
    int w, h, r, s, ax, ay, b, px, py;
    std::vector<std::string> rows;
};

struct StripCert {
    int w, h, r, ax;
    std::vector<std::string> rows;
};

struct FiniteCert {
    int w, h;
    std::vector<std::string> rows;
};

// Appendix A: 21 two-dimensional periodic matrices
std::vector<LargeCert> get_appendix_A() {
    return {
        {18, 12, 0, 0, 6, 3, 2, 3, 3, {
            "ooE..S|E.E..S|E.E..S",
            "o..E..|...E..|...E..",
            ".N...S|.N...S|.N...S",
            "N...S.|N...S.|N...S.",
            "..W..E|..W..E|..W...",
            "N..W..|.S.W..|.S.W.W",
            "E.E.N.|..E.N.|..E..S",
            "...E..|W..E..|W..E..",
            ".N...S|.N...S|.N...S",
            "N...S.|N...S.|N...S.",
            "..W...|..W...|..W...",
            "N..W.W|N..W.W|N..W.W"
        }},
        {18, 19, 0, 1, 6, 6, 5, 5, 5, {
            "o.SE.E|.E..SE|.E..So",
            "E.....|...S..|..E...",
            ".E..N.|N...E.|N....W",
            "...N.E|..W..E|..SN..",
            "N.N...|E..W..|E....W",
            "E...W.|.E..W.|.E.N..",
            "..N..N|...S.N|...S.W",
            ".N..N.|..S.N.|..S..S",
            "N..N..|W..E..|W..E..",
            "..W..S|.W...S|.W...S",
            "N..W..|E.N...|E.N...",
            "E...W.|.E..W.|.E..W.",
            "..N..N|...S.N|...S.W",
            ".N..N.|..S.N.|..S..S",
            "N..N..|W...S.|W...S.",
            "E.N..S|.W.S..|.W.S..",
            ".E.E..|..S..W|..S..W",
            "......|W.....|W....S",
            "N.N.N.|.W.WN.|.W.Wo."
        }},
        {18, 20, 0, 2, 6, 7, 3, 3, 5, {
            "E.E..S|E.E..S|E.E..S",
            "....S.|....S.|....S.",
            ".N...E|.N...E|.N....",
            "N..W..|.S.W..|.S.W.W",
            "E.E.N.|..E.N.|..E..S",
            "...E..|W..E..|W..E..",
            ".N...S|.N...S|.N...S",
            "N...S.|N...S.|N...S.",
            "..W..E|..W..E|..W...",
            "N..W..|.S.W..|.S.W.W",
            "E.E.N.|..E.N.|..E..S",
            "...E..|W..E..|W..E..",
            ".N...S|.N...S|.N...S",
            "N...S.|N...S.|N...S.",
            "..W..E|..W..E|..W...",
            "N..W..|.S.W..|.S.W.W",
            "E.E.N.|..E.N.|..E..S",
            "....S.|W...S.|W...S.",
            "oN....|.N....|.N....",
            "oo.W.W|N..W.W|N..W.W"
        }},
        {18, 15, 0, 3, 6, 4, 3, 3, 4, {
            "oo.E..|S.SE..|S.SE.o",
            "..W..S|.....S|.....S",
            "N...S.|.W..S.|.W..S.",
            "..W..E|..W..E|..W...",
            "N..W..|.S.W..|.S.W.W",
            "E.E.N.|..E.N.|..E..S",
            "...E..|W..E..|W..E..",
            ".N...S|.N...S|.N...S",
            "N...S.|N...S.|N...S.",
            "..W..E|..W..E|..W...",
            "N..W..|.S.W..|.S.W.W",
            "E.E.N.|..E.N.|..E..S",
            "....S.|W...S.|W...S.",
            ".N....|.N....|.N....",
            "N..W.W|N..W.W|N..W.W"
        }},
        {18, 16, 0, 4, 6, 5, 3, 3, 3, {
            "E.E..S|E.E..S|E.E..S",
            "...E..|...E..|...E..",
            ".N...S|.N...S|.N...S",
            "N...S.|N...S.|N...S.",
            "..W..E|..W..E|..W...",
            "N..W..|.S.W..|.S.W.W",
            "E.E.N.|..E.N.|..E..S",
            "...E..|W..E..|W..E..",
            ".N...S|.N...S|.N...S",
            "N...S.|N...S.|N...S.",
            "..W..E|..W..E|..W...",
            "N..W..|.S.W..|.S.W.W",
            "E.E.N.|..E.N.|..E..o",
            "....S.|W...S.|W...N.",
            ".N....|.N....|.W.N..",
            "N..W.W|N..W.W|o.Wo.W"
        }},
        {18, 17, 0, 5, 6, 5, 3, 3, 3, {
            "E.E..S|E.E..S|E.E..S",
            "...E..|...E..|...E..",
            ".N...S|.N...S|.N...S",
            "N...S.|N...S.|N...S.",
            "..W..E|..W..E|..W...",
            "N..W..|.S.W..|.S.W.W",
            "E.E.N.|..E.N.|..E..S",
            "...E..|W..E..|W..E..",
            ".N...S|.N...S|.N...S",
            "N...S.|N...S.|N...S.",
            "..W..E|..W..E|..W...",
            "N..W..|.S.W..|.S.W.W",
            "E.E.N.|..E.N.|..E..S",
            "...E..|W..E..|W..E..",
            ".N..E.|.N..E.|.N...S",
            "N.....|N.....|N...S.",
            "o.WN.N|..WN.N|..Wo.o"
        }},
        {19, 19, 1, 1, 6, 6, 5, 3, 4, {
            "oE..S.|S.SE..|S.SE..S",
            "..E...|.....S|....E..",
            "N....W|.W..S.|.W.S..o",
            "E..N.E|..W..E|..S..N.",
            "..N...|.S.W..|.S..N.o",
            ".N..N.|..E.N.|...N..S",
            "N..N..|W..E..|W.N.E..",
            "..W..S|.N...S|.N....S",
            "N..W..|N...S.|N..N...",
            "E...WE|..W..E|..W..W.",
            "..N...|.S.W..|.S.W..W",
            ".N..N.|..E.N.|....W.S",
            "N..N..|W..E..|W.N..S.",
            "E.N..S|.N...S|.N..S..",
            ".E..S.|N...S.|N..S..W",
            "...S..|S.W...|S.S...S",
            "N...E.|...WE.|....W..",
            "..W...|.W....|.W...W.",
            "N..WoN|..WN.N|..WN..W"
        }},
        {19, 20, 1, 2, 6, 7, 5, 3, 3, {
            "E..SE.|E..SE.|E..So.S",
            ".E....|..S...|..S.E..",
            "..E..N|...E.N|......S",
            "N...N.|.W..E.|.W.N...",
            "E..N.E|..W..E|..W..W.",
            "..N...|.S.W..|.S.W..W",
            ".N..N.|..E.N.|....W.S",
            "N..N..|W..E..|W.N.E..",
            "..W..S|.N...S|.N....S",
            "N..W..|N...S.|N..N...",
            "E...WE|..W..E|..W..W.",
            "..N...|.S.W..|.S.W..W",
            ".N..N.|..E.N.|....W.S",
            "N..N..|W..E..|W.N.E..",
            "..W..S|.N...S|.N....S",
            "N..W..|N...S.|N..N...",
            "E...WE|..W..E|..W..W.",
            "..N...|.S.W..|.S.W..W",
            ".N..N.|....N.|....N..",
            "N.oN..|W.WN..|W.WN..W"
        }},
        {19, 21, 1, 3, 6, 7, 5, 3, 2, {
            "E..S.S|E.E..S|E.E..So",
            ".E....|....S.|....S..",
            "o...W.|SN....|SN....W",
            "E.N..S|...W.S|...W..S",
            "..S.S.|.W..S.|.W..W..",
            "E....E|..W..E|..W..W.",
            "...W..|.S.W..|.S.W..W",
            ".N..N.|..E.N.|....W.S",
            "N..N..|W..E..|W.N.E..",
            "..W..S|.N...S|.N....S",
            "N..W..|N...S.|N..N...",
            "E...WE|..W..E|..W..W.",
            "..N...|.S.W..|.S.W..W",
            ".N..N.|..E.N.|....W.S",
            "N..N..|W..E..|W.N.E..",
            "E.N..S|.N...S|.N....S",
            ".E..S.|N...S.|N..N...",
            "...S.E|..W..E|..W..W.",
            "N.....|.S.W..|.S.W..W",
            "..W.N.|....N.|....N..",
            "N..Wo.|W.WN..|W.WN..W"
        }},
        {19, 22, 1, 4, 6, 8, 4, 5, 3, {
            "E..SE.|E..SE.|E.oE.E.",
            ".E....|.E....|.E....o",
            "...S.N|...S.N|...SN..",
            "N...N.|..S.N.|..S...W",
            "..WE..|W..E..|W...N..",
            "N....S|.W...S|.W.N..W",
            "E.N...|E.N...|E.N...S",
            ".E..W.|.E..W.|.E..W..",
            "...S.N|...S.N|...S.W.",
            "N...N.|..S.N.|..S...W",
            "..WE..|W..E..|W...N..",
            "N....S|.W...S|.W.N..W",
            "E.N...|E.N...|E.N...S",
            ".E..W.|.E..W.|.E..W..",
            "...S.N|...S.N|...S.W.",
            "N...N.|..S.N.|..S...W",
            "..WE..|W..E..|W...N..",
            "N....S|.W...S|.W.N..W",
            ".SN...|.SN...|.SN...S",
            "o...WE|....WE|....W..",
            "..W...|..W...|..W..W.",
            "N..WN.|N..WN.|N..Wo.W"
        }},
        {19, 23, 1, 5, 6, 8, 6, 0, 0, {
            "oE.E..|S.SE..|S.SE..S",
            ".....S|.....S|.....S.",
            "N.N...|.W..S.|.W.E...",
            "E...WE|..W..E|..W...W",
            "..N...|E..W..|E..SN..",
            ".N..N.|..S.N.|..S...W",
            "N..N..|.S.N..|.S..W.S",
            "..W..W|..E..W|..E..S.",
            "N..W..|W...S.|W..E...",
            "E...WE|.N...E|.N....W",
            "..N...|E..W..|E..SN..",
            ".N..N.|..S.N.|..S...W",
            "N..N..|.S.N..|.S..W.S",
            "..W..W|..E..W|..E..S.",
            "N..W..|W...S.|W..E...",
            "E...WE|.N...E|.N....W",
            "..N...|E..W..|E.E.N..",
            ".N..N.|.E..N.|....S.W",
            "N..N.E|...N.E|.N....S",
            "E.N...|E.N...|E..W.S.",
            ".E..N.|.E..N.|.E.E...",
            "...N..|...N..|......W",
            "N.N..W|N.N..W|N.N.N.o"
        }},
        {20, 20, 2, 2, 7, 7, 6, 5, 0, {
            ".oE.E.E|..SE.E|..SE..S",
            "N......|.S....|.S..E..",
            "E..N.N.|...SN.|...S..S",
            "..N..S.|W.S...|W.S..S.",
            ".N.E...|E...W.|E..E...",
            "N.....W|..S..W|..S...W",
            "..W.N..|.S.N..|.S..N..",
            "N..N..W|..E..W|...W..W",
            "E.N..S.|W...S.|WE..W.S",
            ".E..S.E|.N...E|..E.E..",
            "...S...|E..W..|E.....S",
            "N....N.|..S.N.|..SN...",
            "..W.N..|.S.N..|.S...W.",
            "N..N..W|..E..W|...N..W",
            "..W..S.|W..E..|W.N...S",
            "N..W...|.W..E.|.W..W..",
            "E...W.N|..W..E|..W..W.",
            "..N..W.|.S.W..|.S.W..W",
            ".N....W|....N.|....N..",
            "N..WN..|W.WN..|W.WN..W"
        }},
        {20, 21, 2, 3, 7, 7, 4, 5, 3, {
            "E..SE.E|..SE.E|..SE..S",
            ".E.....|E.....|E...E..",
            "...S.N.|..S.N.|..S...S",
            "N...N..|.S.N..|.S.N...",
            "..WE..W|..E..W|..E..W.",
            "N....S.|W...S.|W...S.W",
            "E.N...E|.N...E|.N....S",
            "..S.W..|E..W..|E..W.S.",
            "E....N.|..S.N.|..SE...",
            "...WN..|.S.N..|.S....W",
            ".N.E..W|..E..W|..E.N..",
            "N....S.|W...S.|W...S.W",
            "E.N...E|.N...E|.N....S",
            ".E..W..|E..W..|E..WE..",
            "...S.N.|..S.N.|..S...S",
            "N...N..|.S.N..|.S.N...",
            "..WE..W|..E..W|..E..Wo",
            "N...E..|W..E..|W..E..S",
            "o.N..E.|.N..E.|.N..E..",
            ".N.....|N.....|N....E.",
            "N..WN.N|..WN.N|..WN..o"
        }},
        {20, 22, 2, 4, 7, 8, 3, 5, 3, {
            "E..SE.E|..SE.E|..SE..S",
            ".E.....|E.....|E...E..",
            "...S.N.|..S.N.|..S...S",
            "N...N..|.S.N..|.S.N...",
            "..WE..W|..E..W|..E..W.",
            "N....S.|W...S.|W...S.W",
            "E.N...E|.N...E|.N....S",
            ".E..W..|E..W..|E..WE..",
            "...S.N.|..S.N.|..S...S",
            "N...N..|.S.N..|.S.N...",
            "..WE..W|..E..W|..E..W.",
            "N....S.|W...S.|W...S.W",
            "E.N...E|.N...E|.N....S",
            ".E..W..|E..W..|E..WE..",
            "...S.N.|..S.N.|..S...S",
            "N...N..|.S.N..|.S.N...",
            "..WE..W|..E..W|..E..W.",
            "N....S.|W...S.|W...S.W",
            "o.N...E|.N...E|.N....S",
            ".W..W..|.S.W..|.S.W.S.",
            "..W..N.|....N.|....S..",
            "N..WN..|W.WN..|W.Wo..W"
        }},
        {20, 17, 2, 5, 7, 5, 3, 5, 3, {
            "E..SE.E|..SE.E|..SE..S",
            ".E.....|E.....|E...E..",
            "...S.N.|..S.N.|..S...S",
            "N...N..|.S.N..|.S.N...",
            "..WE..W|..E..W|..E..W.",
            "N....S.|W...S.|W...S.W",
            "E.N...E|.N...E|.N....S",
            ".E..W..|E..W..|E..WE..",
            "...S.N.|..S.N.|..S...S",
            "N...N..|.S.N..|.S.N...",
            "..WE..W|..E..W|..E..W.",
            "N....S.|W...S.|W...S.W",
            "E.N...E|.N...E|.N....S",
            ".E..W..|E..W..|E..WE..",
            "o.E..N.|.E..N.|.E....S",
            "o...N..|...N..|...N...",
            ".WoN..W|N.N..W|N.N..Wo"
        }},
        {21, 21, 3, 3, 7, 7, 5, 1, 1, {
            "o.S.SE.|.S.SE.|.S.S.So.",
            "E.....E|.....E|.......W",
            "...WE..|..WE..|..W.W..S",
            ".N...E.|N...E.|N.E..W..",
            "N..N...|S.N...|S...S.W.",
            "E.N...S|.N...S|.N.....W",
            ".E..W..|E..W..|E..W.N..",
            "...S.W.|..S.W.|..S.W..W",
            "N...E.N|...E.N|.....W.S",
            "..W..E.|.W..E.|.W.N.E..",
            "N..N...|S.N...|S.N....S",
            "E.N...S|.N...S|.N..N...",
            ".E..W..|E..W..|E..W..W.",
            "...S.W.|..S.W.|..S.W..W",
            "N...E.N|...E.N|.....W.S",
            "..W..E.|.W..E.|.W.N..S.",
            "N..N..E|..N..E|..N..S..",
            "E.N.E..|.N.E..|.N.E...W",
            ".E....S|N....S|N....S.S",
            "...N...|..N...|..N.....",
            "N.N..W.|WN..W.|WN..W.Wo"
        }},
        {21, 22, 3, 4, 7, 8, 4, 3, 3, {
            "E.E..SE|.E..SE|.E.oo..S",
            "...E...|..E...|..E..W..",
            ".N...S.|N...S.|N...S.W.",
            "N...S.N|...S.N|...S...W",
            "..W..E.|.W..E.|.W...N..",
            "N..W...|S.W...|S.W.N..W",
            "E.E.N..|.E.N..|.E.N...S",
            "...E..W|..E..W|..E..W..",
            ".N...S.|N...S.|N...S.W.",
            "N...S.N|...S.N|...S...W",
            "..W..E.|.W..E.|.W...N..",
            "N..W...|S.W...|S.W.N..W",
            "E.E.N..|.E.N..|.E.N...S",
            "...E..W|..E..W|..E..W..",
            ".N...S.|N...S.|N...S.W.",
            "N...S.N|...S.N|...S...W",
            "..W..E.|.W..E.|.W...N..",
            "N..W...|S.W...|S.W.N..W",
            "E..SN..|.E.N..|.E.N...S",
            ".E....W|...S.W|...S.W..",
            "....W..|N.....|N.....W.",
            "N.N..WN|..W.WN|..W.Wo.W"
        }},
        {21, 23, 3, 5, 7, 8, 5, 2, 2, {
            "oE..S.S|E.E..S|E..S.S.S",
            "...S...|....S.|.E......",
            "N....W.|SN....|S...W.W.",
            "..WE..S|...W.S|..N..S.W",
            "N....S.|.W..S.|.W..S..S",
            "E.N...E|..W..E|..W..E..",
            "..S.W..|.S.W..|.S.W...S",
            "E..E.N.|..E.N.|..E.N...",
            ".E..E..|W..E..|W..E..W.",
            "...S..S|.N...S|.N...S.W",
            "N....S.|N...S.|N...S..S",
            "..W.S.E|..W..E|..W..E..",
            "N.E....|.S.W..|.S.W...S",
            "E..E.N.|..E.N.|..E.N...",
            ".E..E..|W..E..|W..E..W.",
            "...S..S|.N...S|.N...S.W",
            "N....S.|N...S.|N...S..S",
            "..WE..E|..W..E|..W..E..",
            "N....S.|.S.W..|.S.W...S",
            "E.N....|S...W.|S...W.S.",
            ".E..WE.|..N.E.|..N.E...",
            "..E....|.W....|.W.....W",
            "N..oN.N|..WN.N|..WN.N.o"
        }},
        {22, 22, 4, 4, 8, 8, 3, 3, 3, {
            "E.E..SE.|E..SE.|E..SE..S",
            "...E....|.E....|.E...E..",
            ".N...S.N|...S.N|...S...S",
            "N...S.N.|..S.N.|..S.N...",
            "..W..E..|W..E..|W..E..W.",
            "N..W...S|.W...S|.W...S.W",
            "E.E.N...|E.N...|E.N....S",
            "...E..W.|.E..W.|.E..WE..",
            ".N...S.N|...S.N|...S...S",
            "N...S.N.|..S.N.|..S.N...",
            "..W..E..|W..E..|W..E..W.",
            "N..W...S|.W...S|.W...S.W",
            "E.E.N...|E.N...|E.N....S",
            "...E..W.|.E..W.|.E..WE..",
            ".N...S.N|...S.N|...S...S",
            "N...S.N.|..S.N.|..S.N...",
            "..W..E..|W..E..|W..E..W.",
            "N..W...S|.W...S|.W...S.W",
            "E.E.N...|E.N...|E.N...E.",
            "....S.W.|..S.W.|..S.W..o",
            ".N.....N|.....N|.....N..",
            "N..W.WN.|.W.WN.|.W.WN..W"
        }},
        {22, 23, 4, 5, 8, 8, 3, 3, 3, {
            "E.E..SE.|E..SE.|E..SE..S",
            "...E....|.E....|.E...E..",
            ".N...S.N|...S.N|...S...S",
            "N...S.N.|..S.N.|..S.N...",
            "..W..E..|W..E..|W..E..W.",
            "N..W...S|.W...S|.W...S.W",
            "E.E.N...|E.N...|E.N....S",
            "...E..W.|.E..W.|.E..WE..",
            ".N...S.N|...S.N|...S...S",
            "N...S.N.|..S.N.|..S.N...",
            "..W..E..|W..E..|W..E..W.",
            "N..W...S|.W...S|.W...S.W",
            "E.E.N...|E.N...|E.N....S",
            "...E..W.|.E..W.|.E..WE..",
            ".N...S.N|...S.N|...S...S",
            "N...S.N.|..S.N.|..S.N...",
            "..W..E..|W..E..|W..E..W.",
            "N..W...S|.W...S|.W...S.W",
            "E.E.N...|E.N...|E.N....S",
            "...E..W.|.E..W.|.E..WE..",
            ".N..E..N|..E..N|..E....S",
            "N.....N.|....N.|....N...",
            "o.WN.N..|WN.N..|WN.N..Wo"
        }},
        {23, 23, 5, 5, 8, 8, 3, 3, 3, {
            "E.E..SE.|E..SE.|E..So..So",
            "...E....|.E....|.E...W...",
            ".N...S.N|...S.N|...S..W.W",
            "N...S.N.|..S.N.|..S.N...S",
            "..W..E..|W..E..|W..E..W..",
            "N..W...S|.W...S|.W...S.W.",
            "E.E.N...|E.N...|E.N.....W",
            "...E..W.|.E..W.|.E..W.N..",
            ".N...S.N|...S.N|...S.N..W",
            "N...S.N.|..S.N.|..S.N...S",
            "..W..E..|W..E..|W..E..W..",
            "N..W...S|.W...S|.W...S.W.",
            "E.E.N...|E.N...|E.N.....W",
            "...E..W.|.E..W.|.E..W.N..",
            ".N...S.N|...S.N|...S.N..W",
            "N...S.N.|..S.N.|..S.N...S",
            "..W..E..|W..E..|W..E..W..",
            "N..W...S|.W...S|.W...S.W.",
            "E.E.N...|E.N...|E.N.....W",
            "...E..W.|.E..W.|.E..W.N..",
            ".N..E..N|..E..N|..E..N..W",
            "N.....N.|....N.|....N..E.",
            "o.WN.N..|WN.N..|WN.N..W.o"
        }}
    };
}

// Appendix B: 66 fixed-height periodic matrices (heights 7..17)
std::vector<StripCert> get_appendix_B() {
    return {
        // Height 7
        {12, 7, 0, 3, {
            "E.E|..SE.E|..o",
            "...|E.....|.N.",
            ".N.|.E..N.|N..",
            "N..|S..N..|S.W",
            "oE.|..N.E.|..o",
            "...|.W....|.W.",
            "N.N|..WN.N|..W"
        }},
        {13, 7, 1, 3, {
            "o.S|E..S.S|E..S",
            "E..|..S...|..S.",
            "..S|.S..W.|E...",
            "E..|...S.W|...W",
            "...|WE....|SN.o",
            ".N.|....W.|..E.",
            "N.o|N.N..W|.W.o"
        }},
        {14, 7, 2, 4, {
            "E.E.|.SE.E.|.S.S",
            "...E|.....E|....",
            ".N..|E..N..|..Wo",
            "N.E.|..N.E.|N..S",
            "o...|SN....|S.S.",
            ".N..|...N..|....",
            "N..W|.WN..W|.W.W"
        }},
        {15, 7, 3, 4, {
            "E..S|.SE..S|.So.S",
            ".E..|...E..|...S.",
            "....|WE....|WE...",
            "N.N.|..E.N.|....W",
            "oE..|N..E..|N.N..",
            "...N|.....N|....W",
            "N.N.|.WN.N.|.WN.o"
        }},
        {16, 7, 4, 5, {
            "E..So|E..SE.|E.E.o",
            ".E...|..S...|....S",
            "...SN|....SN|.N...",
            "N....|.W.S..|.S.W.",
            "..W.W|..S..W|....W",
            "N....|W.....|W.N..",
            "o.WN.|.W.WN.|oN..W"
        }},
        {17, 7, 5, 5, {
            "o.SE.|E..SE.|E..S.S",
            "E....|.E....|.E....",
            "..S.N|...S.N|....W.",
            "E..N.|.E..N.|..N..W",
            ".E...|W.E...|WN...S",
            "...N.|....N.|...W..",
            "N.N..|WN.N..|WN..Wo"
        }},
        // Height 8
        {12, 8, 0, 3, {
            "ooE|..SE.E|..S",
            "o..|.S....|.S.",
            ".N.|...SN.|...",
            "N..|WE....|W.W",
            "E..|S...W.|S.S",
            ".E.|..N.E.|...",
            "...|.W....|.W.",
            "N.N|..WN.N|..W"
        }},
        {13, 8, 1, 3, {
            "E..|SE..S.|So.S",
            "..S|..E...|..S.",
            "E..|E....W|E...",
            "..S|.E.N..|...W",
            "E..|..E..W|.N..",
            "...|W...S.|W..W",
            ".N.|.N....|.N..",
            "N.o|N..W.W|N..W"
        }},
        {14, 8, 2, 2, {
            "E.|.S.SE.|.SE..o",
            ".E|.....E|....N.",
            "..|..WE..|E..N..",
            "N.|N....S|..N..W",
            "E.|E.N...|.N...S",
            "..|..S.W.|N..W..",
            ".N|.....N|....W.",
            "N.|.W.WN.|.WN..W"
        }},
        {15, 8, 3, 4, {
            "E.oE|.E..SE|..S.S",
            "..S.|...S..|E....",
            "o...|N....S|...W.",
            ".W.W|..WE..|.N..W",
            "E...|W.S...|WE..S",
            "..N.|E...N.|...S.",
            ".N..|...W..|N....",
            "N.oN|.N..WN|..W.W"
        }},
        {16, 8, 4, 5, {
            "o..SE|..S.SE|..S.S",
            ".W...|E.....|E....",
            "..WE.|...WE.|...W.",
            "N....|SN....|SN..W",
            ".SN..|..SN..|..S.S",
            "o...W|E....W|E....",
            "..W..|...W..|...W.",
            "N..WN|.N..WN|.N..W"
        }},
        {17, 8, 5, 5, {
            "oo.E.|E..SE.|E..S.S",
            "o.W..|..S...|.E....",
            "E..SN|....SN|....W.",
            "..S..|.W.S..|.SN..W",
            "E...W|.E...W|..E..S",
            ".E...|W.E...|W...S.",
            "...N.|....N.|.N....",
            "N.N..|WN.N..|Wo.W.W"
        }},
        // Height 9
        {12, 9, 0, 3, {
            ".S.|SE.E..|S.S",
            "o..|.....S|...",
            "..W|E.N...|.W.",
            "N..|..S.W.|..W",
            "o.W|.S...W|N..",
            "E..|S..N..|S.W",
            ".E.|..N.E.|..o",
            "...|.W....|.W.",
            "N.N|..WN.N|..W"
        }},
        {13, 9, 1, 3, {
            "o.S|E..S.S|E..S",
            "E..|..S...|.E..",
            "..S|.S..W.|...S",
            "E..|...S.W|N...",
            "...|W.S...|S.W.",
            ".N.|E...W.|...W",
            "N..|.E...W|.W.o",
            "..W|...N..|..W.",
            "N.o|N.N..W|N..W"
        }},
        {14, 9, 2, 4, {
            "E..S|.SE..S|.SE.",
            "..S.|....S.|...o",
            "E...|W..S..|W.So",
            ".E..|.W..E.|.S..",
            "o..N|..W..E|...W",
            "E.N.|.S.W..|.S.S",
            ".E.E|....WE|....",
            "....|..W...|..W.",
            "N.N.|N..WN.|N..W"
        }},
        {15, 9, 3, 4, {
            "E..S|E..S.S|oE..S",
            ".E..|..S...|..E..",
            "..E.|E...W.|N...S",
            "N...|.E...W|.S.S.",
            "oE.N|...N.E|.....",
            "...S|E.N...|..W.W",
            "N...|.E..N.|N...S",
            "..W.|...N..|..W..",
            "N..W|N.N..W|N..Wo"
        }},
        {16, 9, 4, 5, {
            "o..SE|..S.SE|..S.S",
            ".W...|.S....|.S...",
            "o.W..|S..W..|S..W.",
            "E..W.|..S.W.|..S.W",
            ".E..W|.S...W|.S..o",
            "...SE|...W.E|...W.",
            "N....|E...W.|E...W",
            "..W..|..N...|..N..",
            "N..WN|.N..WN|.N..W"
        }},
        {17, 9, 5, 5, {
            "E..SE|..S.SE|.oE..S",
            ".E...|.S....|.S.E..",
            "...S.|S..W..|S....S",
            "N....|.E..W.|..W.S.",
            "..W.W|..E..W|.S.S..",
            "N.E..|W...S.|S....W",
            "o...S|.WE...|..W..S",
            ".N...|.....W|...W..",
            "N..W.|WN.N..|WN..Wo"
        }},
        // Height 10
        {12, 10, 0, 3, {
            "E..|S.SE..|S.S",
            "..S|.....S|...",
            "E..|.W.E..|.W.",
            ".E.|..W.E.|..W",
            "...|N.E...|N.o",
            "N.N|...E.N|..S",
            "E..|.W..E.|.S.",
            "..N|..N..E|...",
            ".N.|.N....|..W",
            "N.o|N..WN.|N.o"
        }},
        {13, 10, 1, 3, {
            "E.E|..S.SE|..So",
            "...|E.....|E...",
            ".N.|...W.S|...W",
            "N..|.N.E..|.N.o",
            "..W|N...E.|N..S",
            "N.E|..N..E|.E..",
            ".S.|.N.E..|...S",
            "o..|N....S|N...",
            "..W|..N...|..W.",
            "N..|WN..W.|Wo.W"
        }},
        {14, 10, 2, 4, {
            "E..S|E..S.S|E..S",
            "..S.|..S...|..S.",
            "E...|.S..W.|E...",
            "...W|..E..W|...W",
            ".N..|W..E..|SN..",
            "N.E.|.N..E.|...W",
            "E...|N.E...|.WE.",
            ".E.N|....SN|...o",
            "..E.|.N....|.N..",
            "N..o|N..W.W|N..W"
        }},
        {15, 10, 3, 4, {
            "E..S|E.E..S|o.o.S",
            "..S.|....S.|.W.S.",
            "E..E|.N...E|..S..",
            "..S.|E..W..|E...W",
            "E...|..S.W.|..S.S",
            "...W|.S...W|.S...",
            ".N.E|...W.E|...W.",
            "N...|E...W.|E...W",
            "..W.|..N...|..N..",
            "N.oN|.N..WN|.N..W"
        }},
        {16, 10, 4, 5, {
            "E..SE|..S.SE|..S.S",
            ".E...|.S....|.S...",
            "...SE|...W.E|...W.",
            "N....|E...W.|E...W",
            "..WE.|..N.E.|..N..",
            "N....|SN....|SN..W",
            "E.N..|.E.N..|.E..S",
            "..S.W|...S.W|...S.",
            ".S...|N.....|N....",
            "o..WN|..W.WN|..W.W"
        }},
        {17, 10, 5, 5, {
            "E.oE.|E..SE.|E.E..S",
            "..S..|.E....|....S.",
            "E...N|...S.N|.N....",
            ".E.N.|..S.N.|.S.W.W",
            "..E..|W..E..|S..S.S",
            "N...S|.W...S|..S...",
            "E.E..|..W.S.|E...W.",
            "....S|N.E...|.E...W",
            ".N...|.....W|...N..",
            "N..W.|WN.N..|WoN..W"
        }},
        // Height 11
        {12, 11, 0, 3, {
            "o.E|.E..SE|..S",
            ".W.|..E...|E..",
            "oE.|N..E..|..S",
            "..E|..S..N|...",
            "N..|.S..N.|.W.",
            "E..|S..N..|S.W",
            "..S|..N..S|..o",
            "E..|.W.E..|.W.",
            ".E.|..W.E.|..W",
            "...|N.....|N..",
            "N.N|..WN.N|..W"
        }},
        {13, 11, 1, 3, {
            "E.E|..SE.E|..So",
            "...|E.....|E...",
            ".N.|.E..N.|...W",
            "N.E|...N.E|.N..",
            "E..|E.N...|.S.W",
            ".E.|.E..N.|...S",
            "...|S..N..|WE..",
            "N..|..N..S|...S",
            "..W|.W..S.|N...",
            "N..|..W...|..W.",
            "o.W|N..W.W|N..W"
        }},
        {14, 11, 2, 4, {
            "E.E.|.SE.E.|.S.o",
            "....|S.....|S.N.",
            ".N..|.E.N..|.E.o",
            "N..W|..E..W|...S",
            "E...|W..E..|W.S.",
            "..N.|.W..E.|.S..",
            ".N.E|..W..E|...W",
            "N...|.S.W..|.S.S",
            "..WE|....WE|....",
            "N...|..W...|..W.",
            "ooN.|N..WN.|N..W"
        }},
        {15, 11, 3, 4, {
            "E..S|E..S.S|o.S.S",
            ".E..|..S...|E....",
            "...S|.S..W.|...W.",
            "N...|..E..W|.N..W",
            "..W.|W..E..|WE..S",
            "N.E.|.N...S|...S.",
            "E...|N...S.|N...o",
            "..SN|..W..E|..W.S",
            "E...|.S.W..|.S.S.",
            "...W|....N.|.....",
            "oN..|W.WN..|W.W.W"
        }},
        {16, 11, 4, 5, {
            "E.E..|SE.E..|SE..S",
            "...E.|....E.|..E..",
            ".N...|S.N...|S...S",
            "N...S|.N...S|.N...",
            "o.W..|.S.W..|.S.W.",
            "E..W.|S...W.|S...W",
            "..S.S|..N..S|..N..",
            "E....|.N..S.|.N..W",
            "...W.|W..S..|W..So",
            ".N...|.W....|.W...",
            "N..WN|..W.WN|..W.W"
        }},
        {17, 11, 5, 5, {
            "E..SE|.E..SE|..SE.o",
            ".E...|..E...|E....S",
            "...S.|N..E..|.E.E..",
            "N...N|..S..N|.....S",
            "..W.S|E...N.|E.N...",
            "N.E..|...W.S|..S.W.",
            "E..E.|.N.E..|E....W",
            "..S..|N...E.|...W.S",
            "E...N|..N..E|.N..S.",
            "...W.|.N....|E..S..",
            "oN..W|N..WN.|.oo..W"
        }},
        // Height 12
        {12, 12, 0, 3, {
            "E.E|..SE.E|..S",
            "...|.S....|.S.",
            ".N.|..E.N.|...",
            "N..|W...S.|W.W",
            "E..|SN....|S.S",
            ".E.|...WE.|...",
            "...|.W.S..|.W.",
            "N.N|.E...N|..W",
            "E..|S...W.|S.S",
            ".E.|..N.E.|...",
            "...|.W....|.Wo",
            "N.N|..WN.N|.oo"
        }},
        {13, 12, 1, 3, {
            "E..|SE.E..|So.S",
            "..S|.....S|..S.",
            ".S.|.SN...|.S..",
            "o.E|....WE|...W",
            "E..|..WE..|E..S",
            ".E.|N...E.|.E..",
            "...|S.W...|S..S",
            "N..|...W.S|.E..",
            "..W|.N.E..|...S",
            "N..|N....S|N...",
            "..W|..N...|..W.",
            "N..|WN..W.|Wo.W"
        }},
        {14, 12, 2, 4, {
            "oE..|SE..S.|So.S",
            "...S|..E...|..S.",
            "N...|E....W|E...",
            "o.W.|.E.N..|...W",
            "E..W|..E..W|.N..",
            "..S.|W...S.|W..W",
            "E...|.W.S..|.W.S",
            ".E.N|..S..N|..S.",
            "...S|E...W.|E...",
            "N...|.E...W|...W",
            "..W.|...N..|.N..",
            "N..W|N.N..W|N..W"
        }},
        {15, 12, 3, 4, {
            "E..o|E.E..S|o.S.S",
            "..N.|....S.|.S...",
            ".N.E|.N...E|...W.",
            "N...|E..W..|E...W",
            "..W.|.E..W.|..N..",
            "N..W|...S.W|.N..W",
            "E...|WE....|WE..S",
            "..N.|..E.N.|..E..",
            ".N..|N...S.|N...S",
            "N..N|...S.N|...S.",
            "..W.|.W....|.W...",
            "N.oN|..W.WN|..W.W"
        }},
        {16, 12, 4, 5, {
            "E.E..|SE.E..|SE..S",
            "...E.|....E.|...S.",
            ".N...|S.N...|SE...",
            "N...S|.N...S|....W",
            "o.W..|.S.W..|.SN..",
            "o..W.|S...W.|S...W",
            ".N.E.|..N.E.|..N..",
            "N....|SN....|SN..W",
            "E.N..|..SN..|..S.S",
            "..S.W|E....W|E....",
            ".S...|...W..|...W.",
            "o..WN|.N..WN|.N..W"
        }},
        {17, 12, 5, 5, {
            "o.E..|SE.E..|SE..So",
            ".W.E.|....E.|...S..",
            "E...E|..N..E|.E...W",
            "..N..|.N.E..|..E..S",
            ".N..S|N....S|N...S.",
            "N.E..|..W.S.|.S.S..",
            "E....|W..S..|S....W",
            "..SN.|.W..E.|..W..S",
            "E...E|..W..E|...W..",
            "...W.|E..N..|.N..W.",
            ".N...|..N...|N....W",
            "N..WN|.N..WN|..WN.o"
        }},
        // Height 13
        {13, 13, 1, 3, {
            "E.o|E..SE.|E..S",
            ".E.|.E....|.E..",
            "..E|..E..N|...S",
            "N..|.S..N.|..S.",
            "E..|S..N..|W...",
            "..S|..W..S|.W.W",
            "E..|E..W..|E..S",
            "..S|..S.W.|..S.",
            "o..|.S...W|.S..",
            ".WE|...N.E|...W",
            "o..|.SN...|.S.S",
            ".N.|....N.|....",
            "N..|W.WN..|W.Wo"
        }},
        {14, 13, 2, 4, {
            "oE.E|..SE.E|..So",
            "....|.S....|E...",
            "N.N.|..E.N.|...W",
            "E...|W..E..|SN..",
            "..N.|.N..E.|...W",
            ".N..|N..S..|.W.S",
            "N..N|..S..N|..S.",
            "E.N.|.S..N.|.S..",
            "..SE|...N.E|...W",
            "E...|.SN...|.S.S",
            ".E.E|....WE|....",
            "....|..W...|..W.",
            "N.N.|N..WN.|N..W"
        }},
        {15, 13, 3, 4, {
            "E.E.|.S.SE.|.S.So",
            "...E|.....E|.....",
            ".N..|..WE..|..W.W",
            "N...|N...E.|N...S",
            "..WN|..N..E|..W..",
            "N.E.|.N..S.|E..W.",
            "E...|N.E...|..S.W",
            ".E.N|...E.N|....S",
            "..E.|.W..E.|.W.S.",
            "N...|S.N...|SE...",
            "o..S|.N...S|....W",
            ".W..|...W..|..N..",
            "o.W.|WN..W.|WN..W"
        }},
        {16, 13, 4, 5, {
            ".SE..|S.SE..|S.S.S",
            "o..E.|....E.|.....",
            "E....|.WE...|.W.W.",
            "..N.N|...E.N|..S.W",
            ".N.E.|.W..E.|.S.E.",
            "N...E|..W..E|....o",
            "..W..|.S.W..|.SN..",
            "N..WE|....WE|....W",
            "E.E..|..WE..|..W.S",
            "...E.|N...E.|N.E..",
            ".N..E|..N..E|....S",
            "N....|.N....|.N...",
            "o.WN.|N..WN.|N..Wo"
        }},
        {17, 13, 5, 5, {
            "o.S.S|E..S.S|E.E..S",
            "E....|.E....|...E..",
            "...W.|S...W.|SN...S",
            ".N..S|..N..S|.E.E..",
            "N.E..|.N..S.|.....S",
            "E..E.|N..S..|N.N...",
            ".E..E|.E...N|.E..W.",
            "..E..|..E.N.|...S.W",
            "N..E.|N..E..|N....S",
            "E...E|..S..N|..WE..",
            "..N..|E...N.|E....S",
            ".N...|...W..|..N...",
            "N..WN|.N..WN|.N..Wo"
        }},
        {18, 13, 0, 6, {
            "oE.E..|SE.E..|SoE..S",
            ".....S|.....S|...E..",
            "N.N...|.SN...|.W...S",
            "E...WE|....WE|..W.S.",
            "..N...|E.N...|E..S..",
            ".N..N.|..S.N.|..S..W",
            "N..N..|.S.N..|.S...S",
            "..W..W|..E..W|...W..",
            "N..W..|W...S.|W.S.W.",
            "E...W.|.W.S..|.S...W",
            "..N..W|..S..W|...W.o",
            ".N....|W.....|W...W.",
            "N..WN.|.W.WN.|.WN..W"
        }},
        // Height 14
        {14, 14, 2, 4, {
            "E..S|E.E..S|E..S",
            ".E..|...E..|.E..",
            "...S|.N...S|...S",
            "N...|N...S.|N...",
            "..W.|S.W...|S.W.",
            "N.E.|...WE.|...W",
            "E...|.WE...|.W.S",
            "..SN|...E.N|..S.",
            "o...|.W..E.|.S..",
            ".W.N|..W..E|...W",
            "E.N.|.S.W..|.S.S",
            ".E.E|....WE|....",
            "....|..W...|..W.",
            "N.N.|N..WN.|N..W"
        }},
        {15, 14, 3, 4, {
            "E.E.|E..SE.|E..So",
            "....|..S...|.E...",
            ".N.N|...E.N|....W",
            "N.E.|.W..E.|.SN..",
            "E..E|..W..E|....W",
            "..S.|E..W..|E.N..",
            "E...|..S.W.|..S.W",
            "...W|.S...W|.S..S",
            ".N.E|...N.E|..E..",
            "N...|.SN...|.S..S",
            ".SN.|...SN.|...S.",
            "o...|WE....|WE...",
            "..W.|....W.|....W",
            "N..W|N.N..W|N.N.o"
        }},
        {16, 14, 4, 5, {
            "E..SE|.E..SE|.E..S",
            "..S..|..E...|..E..",
            "E..E.|N..E..|N...S",
            ".E..E|.E...N|...S.",
            "..E..|...SN.|.W...",
            "N...S|N....S|..W.W",
            "E..S.|..W.S.|N...S",
            "..S..|W..S..|S.W..",
            ".S..S|.W...S|...W.",
            "o.E..|..WE..|.N..W",
            "E....|WE....|W.S.S",
            ".E.N.|...SN.|E....",
            "...S.|N.....|...W.",
            "N.o.N|..W.WN|.N..W"
        }},
        {17, 14, 5, 5, {
            "o.S.S|E.E..S|E.E..S",
            "E....|....S.|....S.",
            "...W.|SN....|SN....",
            ".N..S|...W.S|...W.W",
            "N.E..|.W.E..|.WE..S",
            "E..E.|..W.E.|E..E..",
            ".E...|N.E...|..S..S",
            "...SN|....SN|....S.",
            "N....|.W.S..|.WE...",
            "o.W.N|..S..N|.....W",
            "oE.N.|.S..N.|.W.N..",
            "...S.|S..W..|S.W..W",
            "N....|....W.|...N..",
            "o.W.W|.WN..W|.WN..W"
        }},
        {18, 14, 0, 6, {
            "E..SE.|E..SE.|E.E..S",
            ".E....|.E....|....S.",
            "...S.N|...S.N|.N....",
            "N...N.|..S.N.|.S.W.W",
            "..W.S.|W..E..|S.E..S",
            "N.E...|.W...S|...E..",
            "E....W|E.N...|.N...S",
            ".E.N..|.E..W.|N...S.",
            "...S.N|..E..N|..W..o",
            "N...N.|E...N.|E..W.S",
            "..WE..|.E.N..|.E.E..",
            "N....N|..E..N|.....S",
            "..W.N.|....N.|..N...",
            "N..Wo.|WN.N..|WN..Wo"
        }},
        {19, 14, 1, 6, {
            "o.SE..|S.SE..|S.SE..S",
            "E....S|.....S|.....S.",
            "..S.S.|.W..S.|.W.E...",
            "E....E|..W..E|..W...W",
            "...W..|E..W..|E.E.N..",
            ".N..N.|.E..N.|....S.W",
            "N..N.E|...N.E|.N....S",
            "E.N...|E.N...|E..W.S.",
            ".E..W.|.E..W.|.E..S..",
            "..E..W|...S.W|..E...W",
            "N..E..|W.S...|W..E..S",
            "E....S|.S..W.|.W...S.",
            "..N...|.....W|..N....",
            "oN..W.|W.WN..|WN..W.W"
        }},
        // Height 15
        {15, 15, 3, 4, {
            "E..S|.SE..S|.So.S",
            ".E..|...E..|...S.",
            "....|WE....|WE...",
            "N.N.|..E.N.|....W",
            "E...|W...S.|W.N..",
            "..N.|.WE...|.W..W",
            ".N.E|...E.N|..N..",
            "N...|.N..E.|.N..W",
            "..W.|N..S..|N.E.o",
            "N..N|..S..N|....S",
            "E.N.|.S..N.|.WE..",
            ".E..|S..N..|S...S",
            "...S|..W..S|.N...",
            "N...|...W..|...W.",
            "o.W.|WN..W.|WN..W"
        }},
        {16, 15, 4, 5, {
            "E.E..|SE.E..|SE..S",
            "...E.|....E.|...S.",
            ".N..E|..N..E|..S..",
            "N..S.|.N.E..|E...W",
            "o.S..|N....S|.E..S",
            "E...W|..WE..|...S.",
            ".E...|WE....|WE...",
            "...N.|..E.N.|....W",
            "N.N..|N...S.|N.N..",
            "E..SN|...S.N|..S.W",
            "..S..|.W..E.|.S..o",
            "o...N|..W..E|...W.",
            ".W.N.|E..N..|E...W",
            "..W..|..N...|..N..",
            "N..WN|.N..WN|.N..W"
        }},
        {17, 15, 5, 5, {
            "o.SE.|.S.SE.|.S.S.S",
            "E...E|.....E|......",
            ".E...|..W.S.|..W.W.",
            "...N.|N.E...|N..S.W",
            "N.N.E|...E.N|.E..E.",
            "E..S.|.N..E.|...S.o",
            "..S..|N..S..|N....S",
            "E...N|.E...N|..WE..",
            ".E.N.|..E.N.|..S..S",
            "..E..|W..E..|W...S.",
            "N..E.|.W..E.|.W.S..",
            "E...E|..W..E|.E...W",
            "..N..|E..N..|...S.S",
            ".N...|..N...|N.....",
            "N..WN|.N..WN|..W.Wo"
        }},
        {18, 15, 0, 6, {
            "E..SE.|E.E..S|E.E..S",
            ".E....|....S.|....S.",
            "...S.N|.N...E|.N....",
            "N...N.|.S.W..|.S.W.W",
            "..W.S.|S...W.|S.E..S",
            "N.E...|..W..S|....S.",
            "E....W|.S.W..|.W.S..",
            "..SN.E|....WE|.E...W",
            ".S..S.|..WE..|...S.S",
            "o.E...|N....S|N.....",
            "o....W|..W.S.|..W.W.",
            ".N.N..|N.E...|N.E..W",
            "N...SN|....SN|....So",
            "..W...|.N....|.N....",
            "N..W.W|N..W.W|N..W.W"
        }},
        {19, 15, 1, 6, {
            "E..SE.|E..SE.|E..SE.o",
            "..S...|..S...|.E....S",
            "E..E.N|...E.N|..E..S.",
            ".E..E.|.W..E.|.S.E...",
            "...S..|S.W...|S.....W",
            "N....S|...W.S|..W.N..",
            "..W.S.|.N..S.|E..W..W",
            "N.E...|N..S..|.E..W.S",
            ".S...W|..S..W|..E..S.",
            "o..N..|W..E..|W..E...",
            "E.N..S|.W...S|.W....W",
            "..S.S.|..W.S.|..W.N..",
            "E.....|W..S..|W..W..W",
            "...W..|.W....|.W..N..",
            "oN..WN|..W.WN|..WN..W"
        }},
        {20, 15, 2, 7, {
            "E..SE..|SE..S.|SE.E..S",
            "..S...S|..E...|.....S.",
            ".S...S.|E....W|E.N....",
            "o..W...|..SN..|..S.W.W",
            "E...W.N|...E.N|...E..S",
            "..N..N.|.W..E.|.W..E..",
            ".N..N..|S.N...|S.W...S",
            "N..N..S|.N...S|...W.S.",
            "E.N..S.|.S.W..|.W..S..",
            ".E..S..|S...W.|S.W...W",
            "..E..E.|..N.E.|...W..S",
            "N..E...|.W.S..|.W..W..",
            "E....SN|.E...N|..N..W.",
            "..N....|....W.|.N....W",
            "oN..W.W|N.N..W|N..WN.o"
        }},
        // Height 16
        {16, 16, 4, 5, {
            "E.E.E|..SE.E|..S.S",
            ".....|.S....|.S...",
            ".N.N.|..E.N.|...W.",
            "N.E..|W...S.|W...W",
            "E..E.|.W.S..|.WN..",
            "..S.E|..S..N|..S.W",
            "E....|.S..N.|.S..S",
            "...W.|S..N..|S.E..",
            ".N.E.|..N.E.|....S",
            "N....|.W.S..|.W.S.",
            "..W.N|..S..N|..S..",
            "N..N.|E...N.|E...W",
            "E.N..|.E.N..|.E..S",
            ".E..N|..E..N|..E..",
            "...N.|....N.|...E.",
            "N.N..|WN.N..|WN..o"
        }},
        {17, 16, 5, 5, {
            "oE..S|E..S.S|E..S.S",
            "..E..|..S...|..S...",
            "N...S|.S..W.|.S..W.",
            "E..S.|..E..W|...S.W",
            ".E...|W..E..|W.S..S",
            "..E..|.W..E.|.S..S.",
            "N...N|..W..E|..E...",
            "E..N.|.S.N..|.S...W",
            "..N..|S.N...|S..N..",
            ".N..S|.E..W.|..W..W",
            "N.E..|...S.W|...W.S",
            "E....|W.S...|WN.E..",
            ".E.N.|.S..N.|.S...S",
            "...S.|S..W..|S.N...",
            "N....|....W.|....W.",
            "o.W.W|.WN..W|.WN..W"
        }},
        {18, 16, 0, 6, {
            "E..SE.|E..SE.|E.E..S",
            ".E....|.E....|....S.",
            "...S.N|..E..N|.N....",
            "N...N.|.S..N.|.S.W.W",
            "..WE..|S..N..|S.E..S",
            "N...E.|..N.E.|....S.",
            "E.N..E|.N...E|.N....",
            "..S.S.|.S.W..|.S.W.W",
            "E....E|....WE|..E..S",
            "...W..|.SN...|.S..S.",
            ".N..N.|...SN.|...S..",
            "N..W..|WE....|WE...W",
            "E...W.|S...W.|S.E..S",
            "..N.E.|..N.E.|....S.",
            ".N....|.W....|.WE...",
            "N.oN.N|..WN.N|.o.o.W"
        }},
        {19, 16, 1, 6, {
            "E..S.S|E.E..S|E.E..So",
            ".E....|....S.|....S..",
            "....WE|.N...E|.N....W",
            "N.N...|E..W..|E..W.So",
            "E.E.N.|.E..N.|.E..S..",
            "...E..|S..N..|S.E...W",
            ".N...S|..N.E.|....S.S",
            "N...S.|.W.S..|.W.S...",
            "..W..E|..S..N|..S..W.",
            "N..W..|.S..W.|E.....W",
            "E..SN.|...S.W|...WN..",
            "..S...|W.S...|SN..S.W",
            "E...W.|E...W.|...S..S",
            ".E...W|.E...W|.W...S.",
            "...N..|...N..|..W.S..",
            "N.N..W|N.N..W|N.oo..W"
        }},
        {20, 16, 2, 7, {
            "E..SE..|SE..S.|SE.E..S",
            "..S...S|...S..|....E..",
            ".S...S.|..S..W|.SN...S",
            "o..W...|W..E..|S.E..S.",
            "E...WE.|.W..E.|....S..",
            "..N...E|..W..E|.N....W",
            ".N..N..|.S.W..|.S.W..S",
            "N..WE..|S...W.|S...W..",
            "E.E..E.|..W.E.|..W..W.",
            "...E..E|...W.E|...W..W",
            ".N...S.|.N..S.|.N..N..",
            "N...S..|N..S..|N..W..W",
            "..W...N|.E...N|.E..W.S",
            "N..W.N.|...SN.|...S.S.",
            "E...W..|N.....|N......",
            ".oN..WN|..W.WN|..W.W.W"
        }},
        {21, 16, 3, 7, {
            "oE..S.S|E.E..S|E.E.E..S",
            "...S...|....S.|......S.",
            "N....W.|SN....|SN.N....",
            "..W.S.S|...W.S|..S..W.W",
            "N.E....|.W..S.|.S.N...S",
            "E....W.|S.W...|S.E..W..",
            ".E.N..S|...W.S|...E..W.",
            "..E..S.|.N..S.|.N...S.W",
            "N...S..|N..S..|N...S..S",
            "E..S..N|.E...N|..W..E..",
            "..S..N.|..E.N.|.S.W...S",
            "o...N..|W..E..|S...W.S.",
            ".W.W.E.|.W..E.|..W.E...",
            "E...W.E|..N..E|...W...W",
            "..N....|.N....|.N...N..",
            "oN..WN.|N..WN.|N..WN..W"
        }},
        // Height 17
        {17, 17, 5, 5, {
            "o.S.S|.SE..S|E.o.E.",
            "E....|....S.|...W.o",
            "...W.|W..S..|SN...S",
            ".N..S|.W...S|...W..",
            "N.E..|..W.S.|.W..W.",
            "E....|W..S..|S.N..W",
            "..SN.|.W..E.|.N...S",
            "E...E|..W..E|...W..",
            "...W.|E..N..|.N..W.",
            ".N.E.|..N.E.|N..S.W",
            "N....|SN....|S.S..S",
            "E.N..|..SN..|....S.",
            "..S.W|.S...W|.WE...",
            "E...E|...W.E|.....W",
            "...W.|E...W.|.N.N..",
            ".N...|..N...|N....W",
            "N..WN|.N..WN|..WN.o"
        }},
        {18, 17, 0, 6, {
            "E..SE.|.S.SE.|.S.o.S",
            ".E....|S.....|S.N...",
            "..E..S|..W..S|..S.W.",
            "N...S.|.S.W..|.S...W",
            "E..S..|S...W.|S..N..",
            ".E..E.|..W.E.|..W..W",
            "o.E..E|...W.E|...W.S",
            "E..E..|.N.E..|.N..S.",
            "..S.E.|N...E.|N..S..",
            "E.....|S.W...|SE...W",
            ".E.N..|.E.N..|...S.S",
            "...S.W|...S.W|.E....",
            "N.....|W.S...|W...W.",
            "..W.N.|.S..N.|.SN..W",
            "N..N.E|...N.E|....So",
            "..W...|..W...|..W...",
            "N..WN.|N..WN.|N..W.W"
        }},
        {19, 17, 1, 6, {
            "oE.E..|S.SE..|S.SE..S",
            ".....S|.....S|....E..",
            "N.N...|.W..S.|.W.S..S",
            "E...WE|..W..E|..S..S.",
            "..N...|.S.W..|.S..S..",
            ".N..N.|..E.N.|..E...W",
            "N..N..|W...S.|W...S.S",
            "E.N..E|.N...E|.N.....",
            "..S.W.|.S.W..|.S.W.W.",
            "E..E..|S...W.|S...S.W",
            "..S.E.|..W.E.|..W...S",
            "E....E|...W.E|...W.S.",
            "...W..|.N.E..|.N..S..",
            ".N..N.|N...E.|N.E...W",
            "N..N.E|..N..E|....S.S",
            "..W...|.N....|.N.....",
            "N..WN.|N..WN.|N..W.Wo"
        }},
        {20, 17, 2, 7, {
            "E.oo.S.|SE..S.|SE.E..S",
            "..S.S..|...S..|....E..",
            "E.....W|.E...W|..N...S",
            "...WE..|W.E...|WN...S.",
            ".N...E.|.S..N.|.S.W...",
            "N..W...|S..N..|S...W.W",
            "E...W.S|..N..S|..N...S",
            "..N.E..|.N..S.|.N..W..",
            ".N...E.|N..S..|N.E..W.",
            "N..N..E|..S..N|....S.W",
            "..W..S.|.S..N.|.N....S",
            "N..W...|S..N..|W..W.S.",
            "E...WE.|..N.E.|.N..S..",
            "..N....|.W.S..|N..S..W",
            ".N..W.N|.E...N|.E....S",
            "N....W.|....W.|....W..",
            "o.WN..W|N.N..W|N.N..Wo"
        }},
        {21, 17, 3, 7, {
            "E..S.S.|SE.E..|SE..SE.o",
            ".E.....|.....S|..E....S",
            "....W.W|E.N...|E..E..S.",
            "N.N.E..|..S.W.|.E..E...",
            "E..S..N|...E.N|..E....W",
            "..S..N.|.W..E.|.S.E.N..",
            ".S..W.E|..N..E|.....S.W",
            "o.E..W.|.N.E..|..W.S..S",
            "E..E.E.|N...E.|N..S.E..",
            ".E.....|S.W...|SE.....S",
            "..E.N..|.E.N..|...SN...",
            "N...S.W|..E..W|..S...W.",
            "E..S...|W..E..|W...W..W",
            "..S..N.|.W..E.|.W.S.W.S",
            "E...N.E|..N..E|.E....S.",
            "...W...|.N....|....W...",
            "oN..WN.|N..WN.|N.N..W.W"
        }},
        {22, 17, 4, 8, {
            "E..SE..S|.SE..S|.SE.E..S",
            "..S..E..|...E..|......S.",
            "E..E....|W.S...|W.SN....",
            ".E..E.N.|.S..N.|.S...W.W",
            "..E..E.E|...N.E|...WE..S",
            "N..E....|.SN...|.S.S..S.",
            "E...E.N.|...SN.|.....S..",
            "..N...S.|WE....|W.WE...W",
            ".N...S..|S...W.|S.S..S.S",
            "N..W..E.|..N.E.|....S...",
            "E...W...|.WE...|.WE...W.",
            "..N..N.N|...E.N|...E...W",
            ".N..W.E.|.N..E.|.N...N.o",
            "N.E..W..|N..S..|N.E.N..S",
            "o...S.SN|.E...N|....S.S.",
            ".N......|....W.|.N......",
            "N..W.W.W|N.N..W|N..W.W.W"
        }}
    };
}

// Appendix C: 15 finite base matrices (7 <= h <= l <= 11)
std::vector<FiniteCert> get_appendix_C() {
    return {
        {7, 7, {
            "oE..S.S",
            "...S...",
            "N....Wo",
            "..W.S.S",
            "N.E....",
            "o....W.",
            ".WoN..W"
        }},
        {8, 7, {
            "E.E..S.S",
            "....S...",
            ".N....Wo",
            "N..WE..S",
            "oE....S.",
            "...N....",
            "N.N..W.W"
        }},
        {9, 7, {
            "E..SE..So",
            ".E....S..",
            "..E..S..W",
            "N...S...S",
            "E..S..W..",
            "..S....W.",
            "oo..WN..W"
        }},
        {10, 7, {
            "E..S.S.SE.",
            ".E.......o",
            "o...W.W..o",
            "E.N..S.WN.",
            ".E.E....So",
            "......W...",
            "N.N.N..W.W"
        }},
        {11, 7, {
            "E..SE..SE.o",
            ".E...E....S",
            "..E....SE..",
            "N...N.....S",
            "E..N..W..S.",
            "..N....W...",
            "oN..WN..W.W"
        }},
        {8, 8, {
            "E..S.o.S",
            ".E..N...",
            "..E...W.",
            "N...N..W",
            "E..N...S",
            "..N..W..",
            ".N....W.",
            "N..WN..W"
        }},
        {9, 8, {
            "E.oE.E..o",
            "..S....N.",
            "E...N.N..",
            "...W.S..W",
            ".N.E..N..",
            "N...E...W",
            "..W...N..",
            "N..WoN..W"
        }},
        {10, 8, {
            ".o.SE.E..S",
            "N.......S.",
            "..W.SN....",
            "N.E....W.W",
            "o....W.S.S",
            ".W.N.E....",
            "..W.....W.",
            "N..WN.N..W"
        }},
        {11, 8, {
            "E..SE.oE..S",
            ".E....S..S.",
            "..E..S.E...",
            "N...S.....W",
            "E..S..W.N..",
            "..S..S.W..W",
            "E..E....N..",
            ".oo.o.WN..W"
        }},
        {9, 9, {
            "E.E..SE.o",
            "...E....o",
            ".N...S.N.",
            "N..E..N..",
            "..W..S..W",
            "N..E..N..",
            "..W.E...W",
            "N.....N..",
            "o.WN.N..W"
        }},
        {10, 9, {
            "E.E..SE.o.",
            "....S....W",
            "oN...E.N.o",
            "E..W..E..S",
            ".E..W..E..",
            "...S.N...S",
            "N...N...S.",
            "..W...W...",
            "N..WN..W.W"
        }},
        {11, 9, {
            "oE..SE.E..S",
            "...S.....S.",
            "N....SN....",
            "..W.S...W.W",
            "N.E...N...S",
            "o....W..W..",
            ".W.N..N..W.",
            "..W..N....W",
            "N..WN..WN.o"
        }},
        {10, 10, {
            "E.E..SE..S",
            "...E...E..",
            ".N...S...S",
            "N...S.N...",
            "..W..E..W.",
            "N..W...S.W",
            "E..SN...E.",
            ".E....W..o",
            "....W..N..",
            "N.N..WN..W"
        }},
        {11, 10, {
            "o.S.SE..S.S",
            "E.....E....",
            "...W.S...W.",
            ".N.E...N..W",
            "N....SN...S",
            "E.N.....W..",
            ".E..W.N..W.",
            "...S.WE...W",
            "N.......N..",
            "o.W.WN.N..W"
        }},
        {11, 11, {
            "oE..oE..S.S",
            "...N..E....",
            "N.N.E....Wo",
            "E..S..SN..S",
            ".E..E...E..",
            "...S...W..S",
            "N....N..E..",
            "..W.W..W..S",
            "N...SN...S.",
            "..W....W...",
            "N..W.Wo.W.W"
        }}
    };
}

// Appendix F: 5 height-four gluing blocks
struct BlockCert {
    int w, d, e;
    bool left_intact;
    std::vector<std::string> rows;
};

std::vector<BlockCert> get_appendix_F() {
    return {
        {2, 6, 2, false, {
            "o.",
            ".W",
            ".S",
            "o."
        }},
        {3, 9, 3, false, {
            "oo.",
            "..W",
            "N..",
            "o.W"
        }},
        {4, 11, 1, true, {
            "o..S",
            ".W..",
            "..W.",
            "N..W"
        }},
        {5, 14, 2, false, {
            "o.S.S",
            "E....",
            "...W.",
            "oN..W"
        }},
        {11, 30, 2, true, {
            "E..SoE..S.S",
            ".E....E....",
            "....W....W.",
            "N.N..WoN..W"
        }}
    };
}

} // namespace

int main() {
    bool all_ok = true;
    std::vector<std::string> failures;

    // 1. Brute-force cross-check on small boards vs formula
    int brute_checked = 0;
    const std::pair<int, int> small_cases[] = {
        {1, 1}, {1, 2}, {2, 1}, {1, 3}, {3, 1}, {2, 2}, {2, 3}, {3, 2}
    };
    for (auto [m, n] : small_cases) {
        int bf = brute_force_S(m, n);
        int64_t exp = expected_S(m, n);
        ++brute_checked;
        if (bf != exp) {
            all_ok = false;
            failures.push_back("brute-force mismatch at " + std::to_string(m) + "x" +
                               std::to_string(n) + ": got " + std::to_string(bf) +
                               " expected " + std::to_string(exp));
        }
    }
    std::cout << "[1] Brute-force small boards checked: " << brute_checked << "\n";

    // 2. Exact column transfer for h = 1..6 (Section 9 & Appendix D)
    const std::vector<TransferSpec> transfer_specs = {
        {1, 0, 1, 1, 2, {0, 1}},
        {2, 1, 3, 3, 8, {0, 2, 3, 5}},
        {3, 4, 5, 2, 54, {0, 3, 5, 7, 9, 11}},
        {4, 9, 20, 30, 522, {0, 4, 6, 9, 11, 14, 17, 20, 22, 25, 28,
                             30, 33, 36, 39, 41, 44, 47, 50, 52, 55}},
        {5, 11, 14, 10, 6388, {0, 5, 8, 11, 14, 18, 21, 24, 28, 31, 34,
                               38, 41, 44, 48}},
        {6, 8, 10, 8, 90620, {0, 6, 9, 13, 17, 21, 25, 29, 33, 37, 41}}
    };
    int transfer_ok_cnt = 0;
    std::ostringstream transfer_summary;
    for (const auto& sp : transfer_specs) {
        auto tr = run_column_transfer(sp);
        std::cout << "  h=" << sp.h << " a=" << sp.a << " b=" << sp.b
                  << " g=" << tr.computed_g
                  << " support=" << tr.computed_support_b
                  << " ok=" << (tr.ok ? "YES" : "NO");
        if (!tr.ok) {
            std::cout << " err=" << tr.err;
            all_ok = false;
            failures.push_back("transfer h=" + std::to_string(sp.h) + ": " + tr.err);
        } else {
            ++transfer_ok_cnt;
        }
        std::cout << "\n";
        if (sp.h > 1) transfer_summary << ",";
        transfer_summary << "h" << sp.h << ":" << tr.computed_support_b;
    }

    // 3. Verify 6x6 periodic bulk (Section 7)
    std::string bulk_err;
    bool bulk_ok = verify_bulk_torus(bulk_err);
    std::cout << "[3] 6x6 periodic bulk ok=" << (bulk_ok ? "YES" : "NO");
    if (!bulk_ok) {
        std::cout << " err=" << bulk_err;
        all_ok = false;
        failures.push_back("6x6 bulk: " + bulk_err);
    }
    std::cout << "\n";

    // 4. Verify Appendix A (21 two-dimensional periodic families)
    auto large_certs = get_appendix_A();
    int large_ok_cnt = 0;
    int64_t total_perimeters = 0;
    int64_t total_survivors = 0;
    int protected_18x12 = -1;
    std::set<std::pair<int, int>> seen_pairs;

    for (const auto& lc : large_certs) {
        std::string err;
        bool ok = true;
        if (lc.w > 23 || lc.h > 23) {
            ok = false; err += "start dimension > 23; ";
        }
        int r1 = lc.w % 6, r2 = lc.h % 6;
        if (r1 > r2) std::swap(r1, r2);
        if (r1 != lc.r || r2 != lc.s) {
            ok = false; err += "residue label mismatch; ";
        }
        seen_pairs.insert({r1, r2});

        int bx = lc.w - lc.ax - 6;
        int by = lc.h - lc.ay - 6;
        if (lc.ax <= 0 || bx <= 0 || lc.ay <= 0 || by <= 0) {
            ok = false; err += "non-positive margin; ";
        }
        if (lc.b > 6 || std::min({lc.ax, bx, lc.ay, by}) < lc.b) {
            ok = false; err += "Lemma 8 margin/band condition failed; ";
        }

        std::string perr;
        Board base = parse_board(lc.rows, lc.w, lc.h, lc.ax, perr);
        if (!perr.empty()) {
            ok = false; err += perr + "; ";
        } else {
            // No singleton inside repeated bands
            for (int y = 0; y < base.h; ++y) {
                for (int x = 0; x < base.w; ++x) {
                    if (base.rows[y][x] == 'o' &&
                        ((x >= lc.ax && x < lc.ax + 6) || (y >= lc.ay && y < lc.ay + 6))) {
                        ok = false; err += "singleton in repeat band; ";
                    }
                }
            }
            Board proto = expand_2d(base, lc.ax, lc.ay, 2, 2);
            Board boards[2] = {base, proto};
            const char* tags[2] = {"base", "proto"};
            for (int bi = 0; bi < 2; ++bi) {
                DecodedBoard D = decode_board(boards[bi]);
                if (!D.valid) {
                    ok = false; err += std::string(tags[bi]) + ":" + D.err + "; ";
                    continue;
                }
                if (D.singletons != e_star(D.w, D.h) || D.deletions != expected_S(D.w, D.h)) {
                    ok = false; err += std::string(tags[bi]) + ":cost/singleton mismatch; ";
                }
                std::string lerr;
                if (!check_lemma5(D, lerr)) {
                    ok = false; err += std::string(tags[bi]) + ":" + lerr + "; ";
                }
                int64_t surv = 0;
                total_perimeters += check_all_rectangles(D, surv);
                total_survivors += surv;
                if (surv != 0) {
                    ok = false; err += std::string(tags[bi]) + ":surviving rect; ";
                }
                int prot = 0;
                std::string cerr;
                if (!check_core_preservation(boards[bi], lc.b, lc.px, lc.py, prot, cerr)) {
                    ok = false; err += std::string(tags[bi]) + ":" + cerr + "; ";
                }
                if (bi == 0 && lc.w == 18 && lc.h == 12) protected_18x12 = prot;
            }
        }
        if (ok) {
            ++large_ok_cnt;
        } else {
            all_ok = false;
            failures.push_back("Appendix A " + std::to_string(lc.w) + "x" +
                               std::to_string(lc.h) + ": " + err);
        }
    }
    if (seen_pairs.size() != 21) {
        all_ok = false;
        failures.push_back("Appendix A did not cover all 21 unordered residue pairs");
    }
    std::cout << "[4] Appendix A 2D families ok: " << large_ok_cnt << "/" << large_certs.size()
              << " (18x12 protected tiles=" << protected_18x12 << ")\n";

    // 5. Verify Appendix B (66 fixed-height strip families)
    auto strip_certs = get_appendix_B();
    int strip_ok_cnt = 0;
    std::set<std::pair<int, int>> seen_strips;

    for (const auto& sc : strip_certs) {
        std::string err;
        bool ok = true;
        if (sc.w % 6 != sc.r) { ok = false; err += "residue mismatch; "; }
        seen_strips.insert({sc.h, sc.w});
        int bx = sc.w - sc.ax - 6;
        if (sc.ax <= 0 || bx <= 0) { ok = false; err += "non-positive margin; "; }

        std::string perr;
        Board base = parse_board(sc.rows, sc.w, sc.h, sc.ax, perr);
        if (!perr.empty()) {
            ok = false; err += perr + "; ";
        } else {
            for (int y = 0; y < base.h; ++y) {
                for (int x = sc.ax; x < sc.ax + 6; ++x) {
                    if (base.rows[y][x] == 'o') {
                        ok = false; err += "singleton in repeat band; ";
                    }
                }
            }
            Board proto = expand_1d(base, sc.ax, 2);
            Board boards[2] = {base, proto};
            const char* tags[2] = {"base", "proto"};
            for (int bi = 0; bi < 2; ++bi) {
                DecodedBoard D = decode_board(boards[bi]);
                if (!D.valid) {
                    ok = false; err += std::string(tags[bi]) + ":" + D.err + "; ";
                    continue;
                }
                if (D.singletons != e_star(D.w, D.h) || D.deletions != expected_S(D.w, D.h)) {
                    ok = false; err += std::string(tags[bi]) + ":cost/singleton mismatch; ";
                }
                std::string lerr;
                if (!check_lemma6(D, lerr)) {
                    ok = false; err += std::string(tags[bi]) + ":" + lerr + "; ";
                }
                int64_t surv = 0;
                total_perimeters += check_all_rectangles(D, surv);
                total_survivors += surv;
                if (surv != 0) {
                    ok = false; err += std::string(tags[bi]) + ":surviving rect; ";
                }
            }
        }
        if (ok) {
            ++strip_ok_cnt;
        } else {
            all_ok = false;
            failures.push_back("Appendix B " + std::to_string(sc.w) + "x" +
                               std::to_string(sc.h) + ": " + err);
        }
    }
    // Check full coverage of h=7..17, w = max(h,12) .. max(h,12)+5
    for (int h = 7; h <= 17; ++h) {
        int start = std::max(h, 12);
        for (int k = 0; k < 6; ++k) {
            if (!seen_strips.count({h, start + k})) {
                all_ok = false;
                failures.push_back("Appendix B missing (" + std::to_string(start + k) + "," +
                                   std::to_string(h) + ")");
            }
        }
    }
    std::cout << "[5] Appendix B strip families ok: " << strip_ok_cnt << "/" << strip_certs.size() << "\n";

    // 6. Verify Appendix C (15 finite boards)
    auto finite_certs = get_appendix_C();
    int finite_ok_cnt = 0;
    std::set<std::pair<int, int>> seen_finite;

    for (const auto& fc : finite_certs) {
        std::string err;
        bool ok = true;
        seen_finite.insert({fc.h, fc.w});
        std::string perr;
        Board base = parse_board(fc.rows, fc.w, fc.h, -1, perr);
        if (!perr.empty()) {
            ok = false; err += perr + "; ";
        } else {
            DecodedBoard D = decode_board(base);
            if (!D.valid) {
                ok = false; err += D.err + "; ";
            } else {
                if (D.singletons != e_star(D.w, D.h) || D.deletions != expected_S(D.w, D.h)) {
                    ok = false; err += "cost/singleton mismatch; ";
                }
                std::string lerr;
                if (!check_lemma6(D, lerr)) {
                    ok = false; err += lerr + "; ";
                }
                int64_t surv = 0;
                total_perimeters += check_all_rectangles(D, surv);
                total_survivors += surv;
                if (surv != 0) {
                    ok = false; err += "surviving rect; ";
                }
            }
        }
        if (ok) {
            ++finite_ok_cnt;
        } else {
            all_ok = false;
            failures.push_back("Appendix C " + std::to_string(fc.w) + "x" +
                               std::to_string(fc.h) + ": " + err);
        }
    }
    for (int h = 7; h <= 11; ++h) {
        for (int l = h; l <= 11; ++l) {
            if (!seen_finite.count({h, l})) {
                all_ok = false;
                failures.push_back("Appendix C missing (" + std::to_string(l) + "," +
                                   std::to_string(h) + ")");
            }
        }
    }
    std::cout << "[6] Appendix C finite boards ok: " << finite_ok_cnt << "/" << finite_certs.size()
              << " (total perimeters checked=" << total_perimeters
              << ", survivors=" << total_survivors << ")\n";

    // 7. Verify Section 11 / Appendix F (Height-4 gluing blocks + integer potential)
    auto h4_blocks = get_appendix_F();
    int h4_blocks_ok = 0;
    int block_cost[12] = {};
    bool block_left_intact[12] = {};
    for (const auto& bc : h4_blocks) {
        std::string perr;
        Board B = parse_board(bc.rows, bc.w, 4, -1, perr);
        bool ok = perr.empty();
        if (ok) {
            DecodedBoard D = decode_board(B);
            if (!D.valid || D.deletions != bc.d || D.singletons != bc.e) ok = false;
            if (ok) {
                int64_t surv = 0;
                check_all_rectangles(D, surv);
                if (surv != 0) ok = false;
                // Right vertical boundary must be fully retained
                for (int y = 0; y < 4; ++y)
                    if (D.V_del[y][bc.w] != 0) ok = false;
                bool left_ok = true;
                for (int y = 0; y < 4; ++y)
                    if (D.V_del[y][0] != 0) left_ok = false;
                if (bc.left_intact && !left_ok) ok = false;
                block_cost[bc.w] = D.deletions;
                block_left_intact[bc.w] = left_ok;
            }
        }
        if (ok) ++h4_blocks_ok;
        else {
            all_ok = false;
            failures.push_back("Appendix F height-4 block width " + std::to_string(bc.w) + " failed");
        }
    }
    // Check 11 remainder recipes r = 2..12
    const std::vector<std::vector<int>> recipes = {
        {2}, {3}, {4}, {5}, {2, 4}, {3, 4}, {4, 4}, {5, 4}, {2, 4, 4}, {11}, {4, 4, 4}
    };
    bool recipes_ok = true;
    for (size_t i = 0; i < recipes.size(); ++i) {
        int r = static_cast<int>(i) + 2;
        int wsum = 0, csum = 0;
        for (size_t j = 0; j < recipes[i].size(); ++j) {
            int bw = recipes[i][j];
            if (j > 0 && !block_left_intact[bw]) recipes_ok = false;
            wsum += bw;
            csum += block_cost[bw];
        }
        if (wsum != r || csum != expected_S(4, r)) recipes_ok = false;
    }
    if (!recipes_ok) {
        all_ok = false;
        failures.push_back("Section 11 remainder recipes failed");
    }

    auto pot = check_height4_potential(30);
    if (!pot.ok || pot.min_p != 0 || pot.max_p != 30 ||
        pot.initial_checked != 16 || pot.transitions_checked != 379665) {
        all_ok = false;
        failures.push_back("Height-4 potential failed: " + pot.err);
    }
    std::cout << "[7] Height-4 gluing blocks ok: " << h4_blocks_ok << "/5, recipes="
              << (recipes_ok ? "YES" : "NO") << ", potential ok=" << (pot.ok ? "YES" : "NO")
              << " (min=" << pot.min_p << ", max=" << pot.max_p
              << ", init=" << pot.initial_checked
              << ", trans=" << pot.transitions_checked << ")\n";

    // 8. NEGATIVE CONTROLS (all must be REJECTED by the exact same checking procedures)
    // NC1a: Corrupt normalized state cost at a in h=4 exact column transfer
    auto nc1a = run_column_transfer(transfer_specs[3], /*corrupt_a_cost=*/true, 0);
    bool nc1a_rejected = !nc1a.ok;

    // NC1b: Shift claimed formula by -1 in h=4 exact column transfer
    auto nc1b = run_column_transfer(transfer_specs[3], false, /*formula_shift=*/-1);
    bool nc1b_rejected = !nc1b.ok;

    // NC2: Corrupt 7x7 finite board (change one cell so partition breaks) AND test a board with a 2x3 complementary pair
    bool nc2_rejected = false;
    {
        auto bad_rows = finite_certs[0].rows;
        bad_rows[0][0] = '.'; // remove boundary singleton 'o'
        std::string perr;
        Board badB = parse_board(bad_rows, 7, 7, -1, perr);
        DecodedBoard badD = decode_board(badB);
        bool bad1_rej = !badD.valid;

        // Valid L-tromino tiling of 6x6 with a forbidden 2x3 complementary pair (E at (0,0), W at (2,1))
        Board pairB;
        pairB.w = 6; pairB.h = 6;
        pairB.rows = {
            "E..E..",
            "..W..W",
            "E..E..",
            "..W..W",
            "E..E..",
            "..W..W"
        };
        // Add singletons by making it 7x6? Even simpler: check Lemma 5 on a valid 6x6 partition with a 2x3 pair + 0 singletons,
        // or 6x5 with 3 boundary singletons and a 2x3 pair:
        Board pairB2;
        pairB2.w = 6; pairB2.h = 5;
        pairB2.rows = {
            "E..E..",
            "..W..W",
            "E..E..",
            "..W..W",
            "oooE.." // row 4: 3 singletons + invalid; instead put 3 singletons cleanly on 6x5 -> 30 cells: 9 Ls + 3 'o'
        };
        pairB2.rows = {
            "E..E..",
            "..W..W",
            "E..E..",
            "..W..W",
            "ooo..." // not valid; let's build an exact valid 6x5 with a 2x3 pair:
        };
        // 6x5 = 30 cells: rows 0..1 cols 0..2 = E.. / ..W (a 3x2 complementary pair!),
        // rows 0..1 cols 3..5 = E.. / ..W, rows 2..3 cols 0..2 = E.. / ..W, rows 2..3 cols 3..5 = E.. / ..W,
        // row 4 cols 0..5 = oooooo (6 boundary singletons!). Exact partition!
        pairB2.rows = {
            "E..E..",
            "..W..W",
            "E..E..",
            "..W..W",
            "oooooo"
        };
        DecodedBoard pairD = decode_board(pairB2);
        std::string lerr;
        int64_t surv = 0;
        check_all_rectangles(pairD, surv);
        bool bad2_rej = pairD.valid && (!check_lemma5(pairD, lerr)) && (surv > 0);
        nc2_rejected = bad1_rej && bad2_rej;
    }

    // NC3: Shift bulk phase on 18x12 from (3,3) to (3,4) in core preservation checker
    bool nc3_rejected = false;
    {
        std::string perr, cerr;
        Board b18 = parse_board(large_certs[0].rows, 18, 12, 6, perr);
        int prot = 0;
        bool core_ok = check_core_preservation(b18, 2, 3, 4, prot, cerr);
        nc3_rejected = !core_ok;
    }

    // NC4: Shift height-4 potential slope numerator from 30 to 31 (claiming S(4,l) >= ceil(31*l/11))
    auto nc4 = check_height4_potential(31);
    bool nc4_rejected = !nc4.ok;

    bool all_controls_rejected = nc1a_rejected && nc1b_rejected && nc2_rejected &&
                                 nc3_rejected && nc4_rejected;

    std::cout << "[8] Negative controls rejected: "
              << "nc1a=" << nc1a_rejected
              << " nc1b=" << nc1b_rejected
              << " nc2=" << nc2_rejected
              << " nc3=" << nc3_rejected
              << " nc4=" << nc4_rejected << "\n";

    if (!failures.empty()) {
        std::cout << "FAILURES:\n";
        for (const auto& f : failures) std::cout << "  - " << f << "\n";
    }

    std::string result_str = (all_ok && all_controls_rejected) ? "HOLDS" : "FAILS";
    std::string control_str = all_controls_rejected ? "REJECTED" : "ACCEPTED";

    std::ostringstream nums;
    nums << "transfers=" << transfer_ok_cnt << "/6 (" << transfer_summary.str()
         << "), 2d_families=" << large_ok_cnt << "/21 (18x12_protected=" << protected_18x12
         << "), strip_families=" << strip_ok_cnt << "/66, finite_boards=" << finite_ok_cnt
         << "/15, perimeters=" << total_perimeters << " (survivors=" << total_survivors
         << "), h4_blocks=" << h4_blocks_ok << "/5, h4_potential_trans="
         << pot.transitions_checked << " (P_range=[" << pot.min_p << "," << pot.max_p << "])";

    std::cout << "{\"result\": \"" << result_str << "\", "
              << "\"checked\": \"brute-force small grids (8 cases); exact full-vector column transfer h=1..6 with ledger and formula recurrence; 6x6 periodic bulk; all 21 2D periodic matrices and 2x2 prototypes with Lemma 5, exhaustive rectangles, and Lemma 8 core preservation; all 66 strip matrices and 2x prototypes with Lemma 6 and exhaustive rectangles; all 15 finite boards; 5 height-4 gluing blocks, 11 recipes, and 1024-state height-4 integer potential\", "
              << "\"not_checked\": \"Section 10 restricted-tiling transfer for h=1..6 (Theorem 3); external companion files not attached\", "
              << "\"control\": \"" << control_str << "\", "
              << "\"numbers\": \"" << nums.str() << "\"}\n";
    return 0;
}
