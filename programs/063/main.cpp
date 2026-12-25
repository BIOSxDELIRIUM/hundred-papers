// Independent C++20 verification of Theorems 1 and 2 of:
// "ttsort: Constant-Time SIMD Sorting with Vertical Periodic Merging"
// Build: g++ -std=c++20 -O2 -Wall -Wextra -o verify verify.cpp && ./verify

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace {

// ============================================================================
// Part 1: Domain P, Period-Four Templates, and Exhaustive BFS (Theorem 1)
// ============================================================================

struct Profile {
    int h[4];
    bool operator==(const Profile& o) const {
        return h[0] == o.h[0] && h[1] == o.h[1] && h[2] == o.h[2] && h[3] == o.h[3];
    }
    bool operator<(const Profile& o) const {
        for (int i = 0; i < 4; ++i) {
            if (h[i] != o.h[i]) return h[i] < o.h[i];
        }
        return false;
    }
};

std::vector<Profile> build_domain_P() {
    std::vector<Profile> P;
    for (int a = 0; a <= 4; ++a) {
        for (int b = 0; b <= a; ++b) {
            for (int c = 0; c <= b; ++c) {
                P.push_back({{a, b, c, 0}});
            }
        }
    }
    return P;
}

// Bit p of w[wire] is 1 iff profile p has a ZERO on wire (0..15).
struct State {
    uint64_t w[16];
    bool operator==(const State& o) const {
        return std::memcmp(w, o.w, sizeof(w)) == 0;
    }
};

State make_init_state(const std::vector<Profile>& profs) {
    State s{};
    for (size_t p = 0; p < profs.size(); ++p) {
        uint64_t bit = 1ULL << p;
        for (int t = 0; t < 4; ++t) {
            for (int k = 0; k < profs[p].h[t]; ++k) {
                s.w[4 * k + t] |= bit;
            }
        }
    }
    return s;
}

State make_target_state(const std::vector<Profile>& profs) {
    State s{};
    for (size_t p = 0; p < profs.size(); ++p) {
        uint64_t bit = 1ULL << p;
        int total_zeros = profs[p].h[0] + profs[p].h[1] + profs[p].h[2] + profs[p].h[3];
        for (int wire = 0; wire < total_zeros; ++wire) {
            s.w[wire] |= bit;
        }
    }
    return s;
}

inline bool is_zero_prefix(const State& s) {
    for (int k = 0; k < 3; ++k) {
        for (int t = 0; t < 4; ++t) {
            if (s.w[4 * (k + 1) + t] & ~s.w[4 * k + t]) return false;
        }
    }
    return true;
}

struct Template {
    int u;
    int d;
    int npairs;
    int a[4];
    int b[4];
};

std::vector<Template> build_active_templates(int& total_in_window, int& idle_count) {
    std::vector<Template> active;
    total_in_window = 0;
    idle_count = 0;
    for (int u = 0; u < 4; ++u) {
        for (int d = 1; u + d < 16; ++d) {
            ++total_in_window;
            if (d % 4 == 0) {
                ++idle_count;
                continue;
            }
            Template t{};
            t.u = u;
            t.d = d;
            t.npairs = 0;
            for (int k = 0; 4 * k + u + d < 16; ++k) {
                t.a[t.npairs] = 4 * k + u;
                t.b[t.npairs] = 4 * k + u + d;
                ++t.npairs;
            }
            active.push_back(t);
        }
    }
    return active;
}

inline bool apply_active_template(const State& cur, const Template& t, State& nxt) {
    bool changed = false;
    for (int m = 0; m < t.npairs; ++m) {
        if (cur.w[t.b[m]] & ~cur.w[t.a[m]]) {
            changed = true;
            break;
        }
    }
    if (!changed) return false;
    nxt = cur;
    for (int m = 0; m < t.npairs; ++m) {
        uint64_t va = nxt.w[t.a[m]];
        uint64_t vb = nxt.w[t.b[m]];
        nxt.w[t.a[m]] = va | vb;
        nxt.w[t.b[m]] = va & vb;
    }
    return true;
}

State apply_template_direct(const State& cur, int u, int d) {
    State nxt = cur;
    for (int k = 0; 4 * k + u + d < 16; ++k) {
        int a = 4 * k + u;
        int b = 4 * k + u + d;
        uint64_t va = nxt.w[a];
        uint64_t vb = nxt.w[b];
        nxt.w[a] = va | vb;
        nxt.w[b] = va & vb;
    }
    return nxt;
}

inline uint64_t hash_state(const State& s) {
    uint64_t h = 0x243f6a8885a308d3ULL;
    for (int i = 0; i < 16; ++i) {
        uint64_t x = s.w[i];
        x ^= x >> 30;
        x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27;
        x *= 0x94d049bb133111ebULL;
        x ^= x >> 31;
        h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return h;
}

class StateSet {
    struct Slot {
        uint32_t idx; // 1-based into pool_, 0 = empty
        uint32_t fp;  // upper 32 bits of hash
    };
    std::vector<State> pool_;
    std::vector<Slot> table_;
    size_t mask_;

    void rehash(size_t new_cap) {
        std::vector<Slot> nt(new_cap, {0, 0});
        size_t nmask = new_cap - 1;
        for (const auto& sl : table_) {
            if (sl.idx == 0) continue;
            uint64_t h = hash_state(pool_[sl.idx - 1]);
            size_t pos = static_cast<size_t>(h) & nmask;
            while (nt[pos].idx != 0) pos = (pos + 1) & nmask;
            nt[pos] = sl;
        }
        table_.swap(nt);
        mask_ = nmask;
    }

public:
    explicit StateSet(size_t init_cap = 1U << 20)
        : table_(init_cap, {0, 0}), mask_(init_cap - 1) {
        pool_.reserve(init_cap / 2);
    }

    bool insert(const State& s) {
        if ((pool_.size() + 1) * 2 >= table_.size()) {
            rehash(table_.size() * 2);
        }
        uint64_t h = hash_state(s);
        uint32_t fp = static_cast<uint32_t>(h >> 32);
        size_t pos = static_cast<size_t>(h) & mask_;
        while (table_[pos].idx != 0) {
            if (table_[pos].fp == fp && pool_[table_[pos].idx - 1] == s) {
                return false;
            }
            pos = (pos + 1) & mask_;
        }
        pool_.push_back(s);
        table_[pos] = {static_cast<uint32_t>(pool_.size()), fp};
        return true;
    }

    const State& at(size_t i) const { return pool_[i]; }
    size_t size() const { return pool_.size(); }
};

struct Period4Result {
    bool witness_valid = false;
    bool no_shorter_solution = false;
    int shortest_found_le_minus1 = -1;
    bool zero_prefix_preserved = true;
    std::vector<size_t> frontier_sizes;
    bool accepted() const {
        return witness_valid && no_shorter_solution && zero_prefix_preserved;
    }
};

Period4Result verify_period4(
    const std::vector<Profile>& profs,
    const std::vector<std::pair<int, int>>& witness,
    const std::vector<Template>& active,
    int claimed_len,
    size_t init_hash_cap = 1U << 20
) {
    Period4Result res;
    State init = make_init_state(profs);
    State target = make_target_state(profs);

    // 1. Verify witness directly on the 16-wire bitmask representation.
    bool syntax_ok = (static_cast<int>(witness.size()) == claimed_len);
    State cur = init;
    for (const auto& td : witness) {
        if (td.first < 0 || td.first >= 4 || td.second <= 0) {
            syntax_ok = false;
            break;
        }
        cur = apply_template_direct(cur, td.first, td.second);
    }
    res.witness_valid = syntax_ok && (cur == target);

    // 2. Exhaustive BFS up to depth claimed_len - 2, plus edge check to depth claimed_len - 1.
    if (init == target) {
        res.shortest_found_le_minus1 = 0;
        res.no_shorter_solution = false;
        res.frontier_sizes.push_back(1);
        return res;
    }
    if (!is_zero_prefix(init)) {
        res.zero_prefix_preserved = false;
    }

    StateSet visited(init_hash_cap);
    visited.insert(init);
    size_t lvl_begin = 0;
    size_t lvl_end = 1;
    res.frontier_sizes.push_back(1);

    int max_stored_depth = std::max(0, claimed_len - 2);
    State nxt{};
    for (int d = 0; d < max_stored_depth; ++d) {
        for (size_t idx = lvl_begin; idx < lvl_end; ++idx) {
            State base = visited.at(idx); // copy before pool_ can reallocate
            for (const auto& t : active) {
                if (!apply_active_template(base, t, nxt)) continue;
                if (nxt == target) {
                    res.shortest_found_le_minus1 = d + 1;
                    res.no_shorter_solution = false;
                    return res;
                }
                if (visited.insert(nxt)) {
                    if (!is_zero_prefix(nxt)) res.zero_prefix_preserved = false;
                }
            }
        }
        lvl_begin = lvl_end;
        lvl_end = visited.size();
        res.frontier_sizes.push_back(lvl_end - lvl_begin);
    }

    // Check all outgoing transitions from depth (claimed_len - 2) against target
    // without inserting depth (claimed_len - 1) states into visited.
    if (claimed_len >= 2) {
        for (size_t idx = lvl_begin; idx < lvl_end; ++idx) {
            const State& base = visited.at(idx);
            for (const auto& t : active) {
                if (!apply_active_template(base, t, nxt)) continue;
                if (nxt == target) {
                    res.shortest_found_le_minus1 = claimed_len - 1;
                    res.no_shorter_solution = false;
                    return res;
                }
            }
        }
    }

    res.no_shorter_solution = true;
    return res;
}

// Independently verify reachability of P and sufficiency of the 8-template witness
// directly on full 4-way recursively merged 0-1 arrays (no window reduction assumed).
struct FullArrayCheck {
    bool reachability_exact = true;
    bool construction_exact = true;
    bool all_sorted = true;
    size_t total_cases = 0;
};

FullArrayCheck verify_full_array_merges(
    const std::vector<Profile>& P,
    const std::vector<std::pair<int, int>>& witness
) {
    FullArrayCheck out;
    std::set<Profile> P_set(P.begin(), P.end());

    // Check constructive reachability witness from Section 3.
    for (const auto& p : P) {
        int a = p.h[0], b = p.h[1], c = p.h[2];
        int cnt[4] = {4 - a, a - b, b - c, c};
        std::vector<int> z;
        for (int val = 0; val < 4; ++val) {
            for (int m = 0; m < cnt[val]; ++m) z.push_back(val);
        }
        if (z.size() != 4) {
            out.construction_exact = false;
            continue;
        }
        int h[4] = {0, 0, 0, 0};
        for (int j = 0; j < 4; ++j) {
            for (int t = 0; t < 4; ++t) {
                if (t < z[j]) ++h[t];
            }
        }
        Profile got{{h[0], h[1], h[2], h[3]}};
        if (!(got == p)) out.construction_exact = false;
    }

    // Exhaustive 0-1 check for run lengths L = 4, 8, 12 (array lengths 16, 32, 48).
    for (int L : {4, 8, 12}) {
        int N = 4 * L;
        std::set<Profile> reached;
        std::vector<int> arr(N);
        std::vector<int> col(L);

        for (int z0 = 0; z0 <= L; ++z0)
        for (int z1 = 0; z1 <= L; ++z1)
        for (int z2 = 0; z2 <= L; ++z2)
        for (int z3 = 0; z3 <= L; ++z3) {
            int zs[4] = {z0, z1, z2, z3};
            int h[4] = {0, 0, 0, 0};

            // Build each residue subsequence, recursively merge (sort), and interleave.
            for (int t = 0; t < 4; ++t) {
                int pos = 0;
                int zeros_t = 0;
                for (int j = 0; j < 4; ++j) {
                    for (int m = 0; m < L / 4; ++m) {
                        int v = (4 * m + t < zs[j]) ? 0 : 1;
                        col[pos++] = v;
                        if (v == 0) ++zeros_t;
                    }
                }
                std::sort(col.begin(), col.end());
                h[t] = zeros_t;
                for (int m = 0; m < L; ++m) {
                    arr[4 * m + t] = col[m];
                }
            }

            if (!(h[0] >= h[1] && h[1] >= h[2] && h[2] >= h[3] && h[0] - h[3] <= 4)) {
                out.reachability_exact = false;
            }
            reached.insert(Profile{{h[0] - h[3], h[1] - h[3], h[2] - h[3], 0}});

            // Apply forward period-four templates directly to the full array.
            for (const auto& [u, d] : witness) {
                for (int k = 0; 4 * k + u + d < N; ++k) {
                    int ia = 4 * k + u;
                    int ib = 4 * k + u + d;
                    if (arr[ia] > arr[ib]) std::swap(arr[ia], arr[ib]);
                }
            }

            int total_z = z0 + z1 + z2 + z3;
            int got_z = 0;
            for (int v : arr) {
                if (v == 0) ++got_z;
            }
            if (!std::is_sorted(arr.begin(), arr.end()) || got_z != total_z) {
                out.all_sorted = false;
            }
            ++out.total_cases;
        }

        if (reached != P_set) {
            out.reachability_exact = false;
        }
    }
    return out;
}

// ============================================================================
// Part 2: Retiming Optimality, Unbounded Gap Enumeration, and Register Loop
// ============================================================================

inline int mod4(int x) { return ((x % 4) + 4) % 4; }

struct WireUse {
    int tmpl;
    int x;
};

std::array<std::vector<WireUse>, 4> build_use_table(
    const std::vector<std::pair<int, int>>& seq
) {
    std::array<std::vector<WireUse>, 4> uses;
    for (int i = 0; i < static_cast<int>(seq.size()); ++i) {
        int u = seq[i].first;
        int v = seq[i].first + seq[i].second;
        uses[mod4(u)].push_back({i, u});
        uses[mod4(v)].push_back({i, v});
    }
    return uses;
}

struct DirectRetimingCheck {
    bool legal = true;
    int carry = -1;
};

// Independently checks legality on concrete wires w in [-200, 200] and directly
// counts live wires across concrete interior iteration boundaries S in {0,1,2,3}.
DirectRetimingCheck direct_check_schedule(
    const std::vector<std::pair<int, int>>& seq,
    const std::array<int, 8>& lags
) {
    DirectRetimingCheck res;
    auto uses = build_use_table(seq);
    constexpr int WMIN = -200;
    constexpr int WMAX = 200;
    std::vector<int> first_s(WMAX - WMIN + 1, 0);
    std::vector<int> last_s(WMAX - WMIN + 1, 0);

    for (int w = WMIN; w <= WMAX; ++w) {
        int r = mod4(w);
        int prev_step = -1000000000;
        bool has_any = false;
        int fs = 0, ls = 0;
        for (const auto& u : uses[r]) {
            int diff = w - u.x;
            if (diff % 4 != 0) {
                res.legal = false;
                return res;
            }
            int step = diff / 4 + lags[u.tmpl];
            if (!has_any) {
                fs = step;
                has_any = true;
            } else if (step < prev_step) {
                res.legal = false;
                return res;
            }
            prev_step = step;
            ls = step;
        }
        first_s[w - WMIN] = fs;
        last_s[w - WMIN] = ls;
    }

    int c_ref = -1;
    for (int S = 0; S < 4; ++S) {
        int live = 0;
        for (int w = WMIN; w <= WMAX; ++w) {
            if (first_s[w - WMIN] <= S && last_s[w - WMIN] >= S + 1) {
                ++live;
            }
        }
        if (c_ref == -1) c_ref = live;
        else if (live != c_ref) {
            res.legal = false;
            return res;
        }
    }
    res.carry = c_ref;
    return res;
}

bool is_binary_up_to_shift(const std::array<int, 8>& lags) {
    int mn = *std::min_element(lags.begin(), lags.end());
    int mx = *std::max_element(lags.begin(), lags.end());
    return (mx - mn) <= 1;
}

std::array<int, 8> normalize_binary(const std::array<int, 8>& lags) {
    int mn = *std::min_element(lags.begin(), lags.end());
    std::array<int, 8> out{};
    for (int i = 0; i < 8; ++i) out[i] = lags[i] - mn;
    return out;
}

struct GapEdge {
    int u;  // earlier template index
    int v;  // later template index
    int dx; // (x_u - x_v) / 4; constraint is l[v] - l[u] = g - dx
};

struct RetimingEnumResult {
    bool table_matches_paper = false;
    bool formula_matches_paper = false;
    bool graph_connected = false;
    int total_gap_tuples = 0;
    int min_carry_found = -1;
    std::vector<std::array<int, 8>> min_schedules;        // normalized with l[0] = 0
    std::vector<std::array<int, 8>> binary_min_schedules; // shifted to {0,1}
    bool all_direct_checks_agree = true;
};

RetimingEnumResult verify_retiming(
    const std::vector<std::pair<int, int>>& seq,
    int max_carry_budget
) {
    RetimingEnumResult res;
    auto uses = build_use_table(seq);

    // 1. Check use table against Section 4 of the paper.
    const std::array<std::vector<WireUse>, 4> expected_table = {{
        {{0, 8}, {2, 4}, {4, 4}, {7, 4}},
        {{1, 9}, {2, 1}, {5, 5}, {6, 1}},
        {{0, 2}, {3, 6}, {4, 2}, {6, 2}},
        {{1, 3}, {3, 3}, {5, 3}, {7, 3}}
    }};
    res.table_matches_paper = true;
    for (int r = 0; r < 4; ++r) {
        if (uses[r].size() != expected_table[r].size()) {
            res.table_matches_paper = false;
            break;
        }
        for (size_t j = 0; j < uses[r].size(); ++j) {
            if (uses[r][j].tmpl != expected_table[r][j].tmpl ||
                uses[r][j].x != expected_table[r][j].x) {
                res.table_matches_paper = false;
            }
        }
    }

    // 2. Check closed-form formula C = 3 + 2*(l6 - l0) + 2*(l7 - l1).
    int c0 = 0;
    std::array<int, 8> coeff{};
    for (int r = 0; r < 4; ++r) {
        c0 += (uses[r].front().x - uses[r].back().x) / 4;
        coeff[uses[r].front().tmpl] -= 1;
        coeff[uses[r].back().tmpl] += 1;
    }
    const std::array<int, 8> expected_coeff = {-2, -2, 0, 0, 0, 0, 2, 2};
    res.formula_matches_paper = (c0 == 3 && coeff == expected_coeff);

    // 3. Build the 12 consecutive-use gap constraints and check graph connectivity.
    std::vector<GapEdge> edges;
    std::array<std::vector<std::pair<int, int>>, 8> adj; // (neighbor, edge_idx_signed)
    for (int r = 0; r < 4; ++r) {
        for (size_t m = 0; m + 1 < uses[r].size(); ++m) {
            int dx = (uses[r][m].x - uses[r][m + 1].x) / 4;
            int eidx = static_cast<int>(edges.size());
            edges.push_back({uses[r][m].tmpl, uses[r][m + 1].tmpl, dx});
            adj[uses[r][m].tmpl].push_back({uses[r][m + 1].tmpl, eidx + 1});
            adj[uses[r][m + 1].tmpl].push_back({uses[r][m].tmpl, -(eidx + 1)});
        }
    }

    std::array<bool, 8> vis{};
    std::queue<int> q;
    vis[0] = true;
    q.push(0);
    int seen_cnt = 1;
    while (!q.empty()) {
        int u = q.front();
        q.pop();
        for (auto [v, _] : adj[u]) {
            if (!vis[v]) {
                vis[v] = true;
                ++seen_cnt;
                q.push(v);
            }
        }
    }
    res.graph_connected = (seen_cnt == 8);
    if (!res.graph_connected) return res;

    // 4. Exhaustively enumerate all nonnegative integer gap tuples with sum <= max_carry_budget.
    const int E = static_cast<int>(edges.size());
    std::vector<int> g(E, 0);
    std::set<std::pair<int, std::array<int, 8>>> found;

    auto solve_and_record = [&](int total_c) {
        std::array<int, 8> l{};
        std::array<bool, 8> known{};
        l[0] = 0;
        known[0] = true;
        std::queue<int> sq;
        sq.push(0);
        while (!sq.empty()) {
            int u = sq.front();
            sq.pop();
            for (auto [v, signed_e] : adj[u]) {
                int e = std::abs(signed_e) - 1;
                int delta = g[e] - edges[e].dx;
                int lv = (signed_e > 0) ? (l[u] + delta) : (l[u] - delta);
                if (!known[v]) {
                    known[v] = true;
                    l[v] = lv;
                    sq.push(v);
                } else if (l[v] != lv) {
                    return; // inconsistent
                }
            }
        }
        for (int e = 0; e < E; ++e) {
            if (l[edges[e].v] - l[edges[e].u] != g[e] - edges[e].dx) return;
        }
        auto dc = direct_check_schedule(seq, l);
        int formula_c = 3 + 2 * (l[6] - l[0]) + 2 * (l[7] - l[1]);
        if (!dc.legal || dc.carry != total_c || formula_c != total_c) {
            res.all_direct_checks_agree = false;
        }
        found.insert({total_c, l});
    };

    auto dfs = [&](auto&& self, int idx, int rem, int acc) -> void {
        if (idx == E) {
            ++res.total_gap_tuples;
            solve_and_record(acc);
            return;
        }
        for (int val = 0; val <= rem; ++val) {
            g[idx] = val;
            self(self, idx + 1, rem - val, acc + val);
        }
    };
    dfs(dfs, 0, max_carry_budget, 0);

    if (!found.empty()) {
        res.min_carry_found = found.begin()->first;
        for (const auto& [c, l] : found) {
            if (c == res.min_carry_found) {
                res.min_schedules.push_back(l);
                if (is_binary_up_to_shift(l)) {
                    res.binary_min_schedules.push_back(normalize_binary(l));
                }
            }
        }
    }
    return res;
}

// Independently simulate the steady-state vf4_4_reg loop from Section 4.
struct RegScheduleCheck {
    bool columns_match_paper = true;
    bool columns_disjoint = true;
    bool offsets_match_paper = true;
    bool output_matches_seq = true;
};

RegScheduleCheck verify_register_schedule(
    const std::vector<std::pair<int, int>>& seq,
    const std::array<int, 8>& lags
) {
    RegScheduleCheck out;
    const std::array<std::pair<int, int>, 8> paper_pairs = {{
        {2, 8}, {-1, 5}, {1, 4}, {-1, 2}, {2, 4}, {-1, 1}, {1, 2}, {-1, 0}
    }};

    for (int i = 0; i < 8; ++i) {
        int a = seq[i].first - 4 * lags[i];
        int b = seq[i].first + seq[i].second - 4 * lags[i];
        if (a != paper_pairs[i].first || b != paper_pairs[i].second) {
            out.columns_match_paper = false;
        }
    }
    for (int col = 0; col < 4; ++col) {
        auto [a0, b0] = paper_pairs[2 * col];
        auto [a1, b1] = paper_pairs[2 * col + 1];
        std::set<int> s{a0, b0, a1, b1};
        if (s.size() != 4) out.columns_disjoint = false;
    }

    // Verify exact live-in, loaded, stored, and live-out offsets at interior step S = 4.
    constexpr int S = 4;
    auto uses = build_use_table(seq);
    std::set<int> live_in, loaded, stored, live_out;
    for (int w = -32; w <= 64; ++w) {
        int r = mod4(w);
        int fs = 1000000, ls = -1000000;
        bool touched_at_S = false;
        for (const auto& u : uses[r]) {
            int step = (w - u.x) / 4 + lags[u.tmpl];
            fs = std::min(fs, step);
            ls = std::max(ls, step);
            if (step == S) touched_at_S = true;
        }
        int off = w - 4 * S;
        if (fs < S && ls >= S) live_in.insert(off);
        if (fs == S) loaded.insert(off);
        if (ls == S) stored.insert(off);
        if (fs <= S && ls > S) live_out.insert(off);
        if (touched_at_S && !(fs <= S && ls >= S)) out.offsets_match_paper = false;
    }
    if (live_in != std::set<int>{0, 1, 4} ||
        loaded != std::set<int>{-1, 2, 5, 8} ||
        stored != std::set<int>{-1, 0, 1, 2} ||
        live_out != std::set<int>{4, 5, 8}) {
        out.offsets_match_paper = false;
    }

    // Simulate retimed loop vs sequential sweep on all 9^4 = 6,561 4-way merges of run length 8.
    constexpr int L = 8;
    constexpr int N = 4 * L;
    std::vector<int> a_seq(N), a_ret(N), col(L);
    for (int z0 = 0; z0 <= L; ++z0)
    for (int z1 = 0; z1 <= L; ++z1)
    for (int z2 = 0; z2 <= L; ++z2)
    for (int z3 = 0; z3 <= L; ++z3) {
        int zs[4] = {z0, z1, z2, z3};
        for (int t = 0; t < 4; ++t) {
            int pos = 0;
            for (int j = 0; j < 4; ++j)
                for (int m = 0; m < L / 4; ++m)
                    col[pos++] = (4 * m + t < zs[j]) ? 0 : 1;
            std::sort(col.begin(), col.end());
            for (int m = 0; m < L; ++m) a_seq[4 * m + t] = col[m];
        }
        a_ret = a_seq;

        // Sequential sweep
        for (const auto& [u, d] : seq) {
            for (int k = 0; 4 * k + u + d < N; ++k) {
                if (a_seq[4 * k + u] > a_seq[4 * k + u + d])
                    std::swap(a_seq[4 * k + u], a_seq[4 * k + u + d]);
            }
        }

        // Retimed loop executing the 4 columns per iteration s
        for (int s = -4; s <= N / 4 + 4; ++s) {
            for (int i = 0; i < 8; ++i) {
                int ia = 4 * s + paper_pairs[i].first;
                int ib = 4 * s + paper_pairs[i].second;
                if (ia >= 0 && ib < N && a_ret[ia] > a_ret[ib]) {
                    std::swap(a_ret[ia], a_ret[ib]);
                }
            }
        }

        if (a_ret != a_seq || !std::is_sorted(a_ret.begin(), a_ret.end())) {
            out.output_matches_seq = false;
            return out;
        }
    }
    return out;
}

} // namespace

int main() {
    // Witness sequence from Theorem 1
    const std::vector<std::pair<int, int>> WITNESS8 = {
        {2, 6}, {3, 6}, {1, 3}, {3, 3}, {2, 2}, {3, 2}, {1, 1}, {3, 1}
    };
    const std::vector<size_t> PAPER_FRONTIERS = {1, 18, 195, 1684, 12108, 71279, 331243};
    const std::array<int, 8> MIN_SCHED_NEG1 = {0, 1, -1, 1, 0, 1, 0, 1};
    const std::array<int, 8> MIN_SCHED_ZERO = {0, 1, 0, 1, 0, 1, 0, 1};

    // --- Theorem 1 Checks ---
    auto P = build_domain_P();
    int total_in_window = 0, idle_count = 0;
    auto active = build_active_templates(total_in_window, idle_count);

    std::cout << "[Thm 1] |P| = " << P.size()
              << ", templates in window = " << total_in_window
              << " (idle u=v: " << idle_count
              << ", active: " << active.size() << ")\n";

    auto full_arr = verify_full_array_merges(P, WITNESS8);
    std::cout << "[Thm 1] Full-array 4-way merges (L=4,8,12): cases=" << full_arr.total_cases
              << ", reachability_exact=" << full_arr.reachability_exact
              << ", construction_exact=" << full_arr.construction_exact
              << ", all_sorted=" << full_arr.all_sorted << "\n";

    auto thm1 = verify_period4(P, WITNESS8, active, 8, 1U << 20);
    std::ostringstream fss;
    for (size_t i = 0; i < thm1.frontier_sizes.size(); ++i) {
        if (i) fss << ",";
        fss << thm1.frontier_sizes[i];
    }
    bool frontiers_match = (thm1.frontier_sizes == PAPER_FRONTIERS);
    std::cout << "[Thm 1] BFS frontiers (d=0..6): [" << fss.str() << "]"
              << " (matches paper=" << frontiers_match << ")"
              << ", no_len_le_7=" << thm1.no_shorter_solution
              << ", witness8_valid=" << thm1.witness_valid
              << ", zero_prefix_invariant=" << thm1.zero_prefix_preserved << "\n";

    bool thm1_holds = (P.size() == 35 && total_in_window == 54 && idle_count == 12 &&
                       active.size() == 42 && full_arr.reachability_exact &&
                       full_arr.construction_exact && full_arr.all_sorted &&
                       thm1.accepted() && frontiers_match);

    // --- Theorem 2 Checks ---
    auto thm2 = verify_retiming(WITNESS8, 3);
    bool minimizers_match = (thm2.min_carry_found == 3 &&
                             thm2.min_schedules.size() == 2 &&
                             thm2.min_schedules[0] == MIN_SCHED_NEG1 &&
                             thm2.min_schedules[1] == MIN_SCHED_ZERO);
    bool binary_unique_match = (thm2.binary_min_schedules.size() == 1 &&
                                thm2.binary_min_schedules[0] == MIN_SCHED_ZERO);
    auto reg = verify_register_schedule(WITNESS8, MIN_SCHED_ZERO);

    std::cout << "[Thm 2] table_matches=" << thm2.table_matches_paper
              << ", formula_matches=" << thm2.formula_matches_paper
              << ", connected=" << thm2.graph_connected
              << ", gap_tuples=" << thm2.total_gap_tuples
              << ", min_carry=" << thm2.min_carry_found
              << ", minimizers=" << thm2.min_schedules.size()
              << ", binary_minimizers=" << thm2.binary_min_schedules.size()
              << ", direct_checks_agree=" << thm2.all_direct_checks_agree << "\n";
    std::cout << "[Thm 2] vf4_4_reg: cols_match=" << reg.columns_match_paper
              << ", disjoint=" << reg.columns_disjoint
              << ", offsets_match=" << reg.offsets_match_paper
              << ", sim_matches_seq=" << reg.output_matches_seq << "\n";

    bool thm2_holds = (thm2.table_matches_paper && thm2.formula_matches_paper &&
                       thm2.graph_connected && thm2.total_gap_tuples == 455 &&
                       minimizers_match && binary_unique_match &&
                       thm2.all_direct_checks_agree && reg.columns_match_paper &&
                       reg.columns_disjoint && reg.offsets_match_paper &&
                       reg.output_matches_seq);

    // --- Negative Controls (must ALL be rejected by the same checkers) ---
    // 1a: Corrupted 8-template witness ((3,1) -> (2,1)).
    auto corrupted_w8 = WITNESS8;
    corrupted_w8[7] = {2, 1};
    auto ctrl1a = verify_period4(P, corrupted_w8, active, 8, 1U << 20);
    bool ctrl1a_rejected = !ctrl1a.accepted() && !ctrl1a.witness_valid;

    // 1b: Shifted length claim (length 7 using truncated witness).
    std::vector<std::pair<int, int>> witness7(WITNESS8.begin(), WITNESS8.begin() + 7);
    auto ctrl1b = verify_period4(P, witness7, active, 7, 1U << 18);
    bool ctrl1b_rejected = !ctrl1b.accepted() && !ctrl1b.witness_valid;

    // 1c: Corrupted domain (single profile {(4,0,0,0)}) with claimed optimal length 8;
    //     witness still sorts it, so BFS MUST reject by finding a shorter cleanup (depth 3).
    std::vector<Profile> single_prof = {{{4, 0, 0, 0}}};
    auto ctrl1c = verify_period4(single_prof, WITNESS8, active, 8, 1U << 10);
    bool ctrl1c_rejected = !ctrl1c.accepted() && ctrl1c.witness_valid &&
                           !ctrl1c.no_shorter_solution &&
                           ctrl1c.shortest_found_le_minus1 > 0 &&
                           ctrl1c.shortest_found_le_minus1 < 8;

    // 2a: Shifted carry bound (checking whether carry <= 2 is achievable).
    auto ctrl2a = verify_retiming(WITNESS8, 2);
    bool ctrl2a_rejected = (ctrl2a.min_carry_found == -1 && ctrl2a.min_schedules.empty());

    // 2b: Corrupted lag vector (e = +1 instead of {-1, 0}).
    auto ctrl2b = direct_check_schedule(WITNESS8, {0, 1, 1, 1, 0, 1, 0, 1});
    bool ctrl2b_rejected = !ctrl2b.legal;

    // 2c: Non-binary minimizer (e = -1) tested for binary-delay admissibility.
    bool ctrl2c_rejected = !is_binary_up_to_shift(MIN_SCHED_NEG1);

    std::cout << "[Controls] 1a_corrupt_w8_rejected=" << ctrl1a_rejected
              << ", 1b_len7_rejected=" << ctrl1b_rejected
              << ", 1c_subdom_bfs_found_d=" << ctrl1c.shortest_found_le_minus1
              << "_rejected=" << ctrl1c_rejected
              << ", 2a_carry_le2_rejected=" << ctrl2a_rejected
              << ", 2b_illegal_lag_rejected=" << ctrl2b_rejected
              << ", 2c_nonbinary_rejected=" << ctrl2c_rejected << "\n";

    bool all_holds = thm1_holds && thm2_holds;
    bool all_controls_rejected = ctrl1a_rejected && ctrl1b_rejected && ctrl1c_rejected &&
                                 ctrl2a_rejected && ctrl2b_rejected && ctrl2c_rejected;

    std::ostringstream nums;
    nums << "|P|=" << P.size()
         << "; active_templates=" << active.size()
         << "; bfs_frontiers=[" << fss.str() << "]"
         << "; total_states_d0_6=" << (1 + 18 + 195 + 1684 + 12108 + 71279 + 331243)
         << "; full_array_cases=" << full_arr.total_cases
         << "; gap_tuples=" << thm2.total_gap_tuples
         << "; min_carry=" << thm2.min_carry_found
         << "; minimizers=" << thm2.min_schedules.size()
         << "; binary_minimizers=" << thm2.binary_min_schedules.size()
         << "; ctrl1c_shorter_depth=" << ctrl1c.shortest_found_le_minus1;

    std::cout << "{"
              << "\"result\": \"" << (all_holds ? "HOLDS" : "FAILS") << "\", "
              << "\"checked\": \"Thm 1: exact reachability of all 35 profiles, exhaustive BFS over all 42 active period-four templates proving no length <= 7 cleanup exists and matching frontier sizes d=0..6, 8-template witness validity on P and on 35747 full-array 4-way merges (L=4,8,12); Thm 2: wire-use table, closed-form carry identity, exhaustive 455-tuple gap enumeration over all integer retimings proving C>=3, both minimizers (0,1,-1,1,0,1,0,1) and (0,1,0,1,0,1,0,1), unique binary minimizer, and vf4_4_reg simulation\", "
              << "\"not_checked\": \"Lean 4 kernel proofs, angr/Z3 binary translation validation, and empirical CPU timing benchmarks\", "
              << "\"control\": \"" << (all_controls_rejected ? "REJECTED" : "ACCEPTED") << "\", "
              << "\"numbers\": \"" << nums.str() << "\""
              << "}\n";

    return (all_holds && all_controls_rejected) ? 0 : 1;
}
