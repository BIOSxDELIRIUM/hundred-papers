// Independent exact verifier for:
// "Optimal Consistent Guessing in Bulls and Cows" (4 distinct decimal digits)
// Compile: g++ -O2 -std=c++20 verify_bulls_cows.cpp -o verify_bulls_cows
// Run:     ./verify_bulls_cows

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;

static constexpr int INF = 1'000'000'000;
static constexpr uint8_t WIN = 13; // (4 bulls, 0 cows)

static int B_tbl[14][5041];
static double xlogx[5041];

static void init_global_tables() {
    for (int d = 1; d <= 13; ++d) {
        B_tbl[d][0] = 0;
        for (int k = 1; k <= 5040; ++k) {
            long long rem = k;
            long long cap = 1;
            long long depth = 1;
            long long sum = 0;
            while (rem > 0) {
                long long take = (rem < cap) ? rem : cap;
                sum += take * depth;
                rem -= take;
                if (cap <= 5040) cap *= d;
                ++depth;
            }
            B_tbl[d][k] = static_cast<int>(sum);
        }
    }
    xlogx[0] = 0.0;
    for (int k = 1; k <= 5040; ++k) {
        xlogx[k] = static_cast<double>(k) * std::log(static_cast<double>(k));
    }
}

static inline uint64_t splitmix64(uint64_t& x) {
    uint64_t z = (x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline uint8_t compute_score_code(const array<uint8_t, 4>& a,
                                         const array<uint8_t, 4>& b) {
    int bulls = 0;
    unsigned mask_a = 0, mask_b = 0;
    for (int i = 0; i < 4; ++i) {
        if (a[i] == b[i]) ++bulls;
        mask_a |= (1u << a[i]);
        mask_b |= (1u << b[i]);
    }
    int shared = std::popcount(mask_a & mask_b);
    int cows = shared - bulls;
    static constexpr uint8_t code[5][5] = {
        {0, 1, 2, 3, 4},
        {5, 6, 7, 8, 255},
        {9, 10, 11, 255, 255},
        {12, 255, 255, 255, 255},
        {13, 255, 255, 255, 255}
    };
    uint8_t r = code[bulls][cows];
    if (r == 255) {
        fprintf(stderr, "FATAL: impossible score (%d, %d)\n", bulls, cows);
        std::exit(2);
    }
    return r;
}

struct GameData {
    int M = 10;
    bool forbid_zero = false;
    int N = 0;
    vector<array<uint8_t, 4>> dig;
    array<int16_t, 10000> pack_to_id{};
    vector<uint8_t> score_flat;
    vector<uint64_t> zobrist;

    void init(int alphabet_size, bool no_leading_zero) {
        M = alphabet_size;
        forbid_zero = no_leading_zero;
        pack_to_id.fill(-1);
        dig.clear();
        for (int a = (forbid_zero ? 1 : 0); a < M; ++a) {
            for (int b = 0; b < M; ++b) {
                if (b == a) continue;
                for (int c = 0; c < M; ++c) {
                    if (c == a || c == b) continue;
                    for (int d = 0; d < M; ++d) {
                        if (d == a || d == b || d == c) continue;
                        int id = static_cast<int>(dig.size());
                        dig.push_back({static_cast<uint8_t>(a),
                                       static_cast<uint8_t>(b),
                                       static_cast<uint8_t>(c),
                                       static_cast<uint8_t>(d)});
                        int code = a * 1000 + b * 100 + c * 10 + d;
                        pack_to_id[code] = static_cast<int16_t>(id);
                    }
                }
            }
        }
        N = static_cast<int>(dig.size());
        score_flat.assign(static_cast<size_t>(N) * N, 0);
        for (int q = 0; q < N; ++q) {
            score_flat[static_cast<size_t>(q) * N + q] = WIN;
            for (int s = q + 1; s < N; ++s) {
                uint8_t r = compute_score_code(dig[q], dig[s]);
                score_flat[static_cast<size_t>(q) * N + s] = r;
                score_flat[static_cast<size_t>(s) * N + q] = r;
            }
        }
        zobrist.resize(N);
        uint64_t seed = 0x243f6a8885a308d3ULL ^
                        (static_cast<uint64_t>(M) << 8) ^
                        (forbid_zero ? 1ULL : 0ULL);
        for (int i = 0; i < N; ++i) zobrist[i] = splitmix64(seed);
    }

    string str(uint16_t id) const {
        string s(4, '0');
        for (int i = 0; i < 4; ++i) s[i] = static_cast<char>('0' + dig[id][i]);
        return s;
    }

    int find_id(const string& s) const {
        int code = (s[0] - '0') * 1000 + (s[1] - '0') * 100 +
                   (s[2] - '0') * 10 + (s[3] - '0');
        return pack_to_id[code];
    }
};

// Exact open-addressing transposition table storing (val, is_exact)
// with exact sorted uint16_t key comparison (zero collision risk).
struct TTEntry {
    uint64_t hash;
    uint32_t offset;
    uint32_t val_flag; // (val << 1) | (exact ? 1 : 0)
    uint16_t len;      // 0 = empty
};

struct TranspositionTable {
    vector<TTEntry> table;
    vector<uint16_t> arena;
    size_t num_entries = 0;

    TranspositionTable() {
        table.assign(1u << 20, TTEntry{0, 0, 0, 0});
        arena.reserve(1u << 22);
    }

    void clear() {
        table.assign(1u << 20, TTEntry{0, 0, 0, 0});
        if (arena.capacity() > 100'000'000ULL) {
            vector<uint16_t>().swap(arena);
            arena.reserve(1u << 22);
        } else {
            arena.clear();
        }
        num_entries = 0;
    }

    void rehash(size_t new_cap) {
        vector<TTEntry> nt(new_cap, TTEntry{0, 0, 0, 0});
        size_t mask = new_cap - 1;
        for (const auto& e : table) {
            if (e.len == 0) continue;
            size_t idx = e.hash & mask;
            while (nt[idx].len != 0) idx = (idx + 1) & mask;
            nt[idx] = e;
        }
        table.swap(nt);
    }

    bool find(const uint16_t* s, int len, uint64_t h, int& val, bool& exact) const {
        size_t mask = table.size() - 1;
        size_t idx = h & mask;
        while (true) {
            const TTEntry& e = table[idx];
            if (e.len == 0) return false;
            if (e.hash == h && e.len == static_cast<uint16_t>(len) &&
                std::memcmp(&arena[e.offset], s,
                            static_cast<size_t>(len) * sizeof(uint16_t)) == 0) {
                val = static_cast<int>(e.val_flag >> 1);
                exact = (e.val_flag & 1u) != 0;
                return true;
            }
            idx = (idx + 1) & mask;
        }
    }

    void store(const uint16_t* s, int len, uint64_t h, int val, bool exact) {
        // Stay well within 6 GB RAM even on extreme branches
        if (arena.size() + static_cast<size_t>(len) > 400'000'000ULL ||
            num_entries >= (1u << 24)) {
            clear();
        }
        if ((num_entries + 1) * 2 >= table.size()) {
            rehash(table.size() * 2);
        }
        size_t mask = table.size() - 1;
        size_t idx = h & mask;
        while (true) {
            TTEntry& e = table[idx];
            if (e.len == 0) {
                e.hash = h;
                e.offset = static_cast<uint32_t>(arena.size());
                e.len = static_cast<uint16_t>(len);
                e.val_flag = (static_cast<uint32_t>(val) << 1) | (exact ? 1u : 0u);
                arena.insert(arena.end(), s, s + len);
                ++num_entries;
                return;
            }
            if (e.hash == h && e.len == static_cast<uint16_t>(len) &&
                std::memcmp(&arena[e.offset], s,
                            static_cast<size_t>(len) * sizeof(uint16_t)) == 0) {
                bool old_exact = (e.val_flag & 1u) != 0;
                int old_val = static_cast<int>(e.val_flag >> 1);
                if (exact) {
                    if (old_exact && old_val != val) {
                        fprintf(stderr, "FATAL: TT exact mismatch %d vs %d\n",
                                old_val, val);
                        std::exit(2);
                    }
                    if (!old_exact && val < old_val) {
                        fprintf(stderr, "FATAL: exact %d < stored lb %d\n",
                                val, old_val);
                        std::exit(2);
                    }
                    e.val_flag = (static_cast<uint32_t>(val) << 1) | 1u;
                } else if (!old_exact && val > old_val) {
                    e.val_flag = (static_cast<uint32_t>(val) << 1);
                }
                return;
            }
            idx = (idx + 1) & mask;
        }
    }
};

// Admissible symmetry (pi, sigma): out[pi[i]] = sigma[in[i]]
struct Sym {
    uint8_t pi[4];
    uint8_t sigma[10];
};

static inline int apply_sym(const GameData& gd, const Sym& g, uint16_t id) {
    uint8_t out[4];
    const auto& d = gd.dig[id];
    out[g.pi[0]] = g.sigma[d[0]];
    out[g.pi[1]] = g.sigma[d[1]];
    out[g.pi[2]] = g.sigma[d[2]];
    out[g.pi[3]] = g.sigma[d[3]];
    int code = out[0] * 1000 + out[1] * 100 + out[2] * 10 + out[3];
    return gd.pack_to_id[code];
}

// Build generators of the admissible stabilizer of all guesses in `hist`.
static vector<Sym> build_stabilizer(const GameData& gd,
                                    const vector<uint16_t>& hist) {
    vector<Sym> gens;
    bool used[10] = {false};
    if (gd.forbid_zero) used[0] = true;
    for (uint16_t g : hist) {
        for (int i = 0; i < 4; ++i) used[gd.dig[g][i]] = true;
    }
    vector<int> unused_digs;
    for (int d = 0; d < gd.M; ++d) {
        if (!used[d]) unused_digs.push_back(d);
    }

    // 1. Permutations of unused digits (pi = id)
    if (unused_digs.size() >= 2) {
        Sym s{};
        for (int i = 0; i < 4; ++i) s.pi[i] = static_cast<uint8_t>(i);
        for (int d = 0; d < 10; ++d) s.sigma[d] = static_cast<uint8_t>(d);
        std::swap(s.sigma[unused_digs[0]], s.sigma[unused_digs[1]]);
        gens.push_back(s);
    }
    if (unused_digs.size() >= 3) {
        Sym s{};
        for (int i = 0; i < 4; ++i) s.pi[i] = static_cast<uint8_t>(i);
        for (int d = 0; d < 10; ++d) s.sigma[d] = static_cast<uint8_t>(d);
        int m = static_cast<int>(unused_digs.size());
        for (int i = 0; i < m; ++i) {
            s.sigma[unused_digs[i]] = static_cast<uint8_t>(unused_digs[(i + 1) % m]);
        }
        gens.push_back(s);
    }

    // 2. Non-identity position permutations pi extending to a valid sigma
    uint8_t perm[4] = {0, 1, 2, 3};
    do {
        if (gd.forbid_zero && perm[0] != 0) continue;
        if (perm[0] == 0 && perm[1] == 1 && perm[2] == 2 && perm[3] == 3) continue;

        int8_t sig[10], inv[10];
        std::memset(sig, -1, sizeof(sig));
        std::memset(inv, -1, sizeof(inv));
        if (gd.forbid_zero) {
            sig[0] = 0;
            inv[0] = 0;
        }
        bool ok = true;
        for (uint16_t g : hist) {
            const auto& d = gd.dig[g];
            for (int i = 0; i < 4; ++i) {
                int a = d[i];
                int b = d[perm[i]];
                if (sig[a] != -1 && sig[a] != b) { ok = false; break; }
                if (inv[b] != -1 && inv[b] != a) { ok = false; break; }
                sig[a] = static_cast<int8_t>(b);
                inv[b] = static_cast<int8_t>(a);
            }
            if (!ok) break;
        }
        if (!ok) continue;

        Sym s{};
        for (int i = 0; i < 4; ++i) s.pi[i] = perm[i];
        for (int d = 0; d < 10; ++d) {
            if (sig[d] == -1) {
                if (inv[d] != -1) { ok = false; break; }
                s.sigma[d] = static_cast<uint8_t>(d);
            } else {
                s.sigma[d] = static_cast<uint8_t>(sig[d]);
            }
        }
        if (!ok) continue;

        for (uint16_t g : hist) {
            if (apply_sym(gd, s, g) != static_cast<int>(g)) {
                ok = false;
                break;
            }
        }
        if (ok) gens.push_back(s);
    } while (std::next_permutation(perm, perm + 4));

    return gens;
}

static inline int solve3(const GameData& gd, uint16_t a, uint16_t b, uint16_t c) {
    int N = gd.N;
    const uint8_t* sf = gd.score_flat.data();
    if (sf[static_cast<size_t>(a) * N + b] != sf[static_cast<size_t>(a) * N + c]) return 5;
    if (sf[static_cast<size_t>(b) * N + a] != sf[static_cast<size_t>(b) * N + c]) return 5;
    if (sf[static_cast<size_t>(c) * N + a] != sf[static_cast<size_t>(c) * N + b]) return 5;
    return 6;
}

static inline int solve4(const GameData& gd, const uint16_t* s) {
    int N = gd.N;
    const uint8_t* sf = gd.score_flat.data();
    int best = 10;
    for (int i = 0; i < 4; ++i) {
        uint16_t q = s[i];
        const uint8_t* row = sf + static_cast<size_t>(q) * N;
        uint16_t o[3];
        int k = 0;
        for (int j = 0; j < 4; ++j) if (j != i) o[k++] = s[j];
        uint8_t r0 = row[o[0]], r1 = row[o[1]], r2 = row[o[2]];
        if (r0 != r1 && r0 != r2 && r1 != r2) {
            return 7;
        } else if (r0 == r1 && r1 == r2) {
            int cost = 4 + solve3(gd, o[0], o[1], o[2]);
            if (cost < best) best = cost;
        } else {
            if (8 < best) best = 8;
        }
    }
    return best;
}

static inline int solve5(const GameData& gd, const uint16_t* s) {
    int N = gd.N;
    const uint8_t* sf = gd.score_flat.data();
    int best = 15;
    for (int i = 0; i < 5; ++i) {
        uint16_t q = s[i];
        const uint8_t* row = sf + static_cast<size_t>(q) * N;
        uint16_t o[4];
        uint8_t r[4];
        int k = 0;
        for (int j = 0; j < 5; ++j) {
            if (j != i) {
                o[k] = s[j];
                r[k] = row[s[j]];
                ++k;
            }
        }
        bool used[4] = {false, false, false, false};
        int cost = 5;
        for (int a = 0; a < 4; ++a) {
            if (used[a]) continue;
            uint16_t grp[4];
            int gl = 0;
            grp[gl++] = o[a];
            used[a] = true;
            for (int b = a + 1; b < 4; ++b) {
                if (!used[b] && r[b] == r[a]) {
                    used[b] = true;
                    grp[gl++] = o[b];
                }
            }
            if (gl == 1) cost += 1;
            else if (gl == 2) cost += 3;
            else if (gl == 3) cost += solve3(gd, grp[0], grp[1], grp[2]);
            else cost += solve4(gd, grp);
        }
        if (cost < best) {
            best = cost;
            if (best == 9) return 9;
        }
    }
    return best;
}

struct Solver {
    const GameData& gd;
    TranspositionTable tt;
    vector<uint32_t> seen_stamp;
    vector<uint32_t> in_s_stamp;
    uint32_t cur_stamp = 0;
    vector<uint16_t> hist;

    explicit Solver(const GameData& g)
        : gd(g), seen_stamp(g.N, 0), in_s_stamp(g.N, 0) {}

    vector<uint16_t> find_orbits(const uint16_t* S, int n,
                                 const vector<Sym>& gens,
                                 vector<int>* orbit_sizes = nullptr) {
        if (gens.empty()) {
            if (orbit_sizes) orbit_sizes->assign(n, 1);
            return vector<uint16_t>(S, S + n);
        }
        uint32_t st = ++cur_stamp;
        for (int i = 0; i < n; ++i) in_s_stamp[S[i]] = st;
        vector<uint16_t> reps;
        vector<uint16_t> bfs;
        bfs.reserve(n);
        if (orbit_sizes) orbit_sizes->clear();

        for (int i = 0; i < n; ++i) {
            uint16_t start = S[i];
            if (seen_stamp[start] == st) continue;
            reps.push_back(start);
            seen_stamp[start] = st;
            bfs.clear();
            bfs.push_back(start);
            for (size_t head = 0; head < bfs.size(); ++head) {
                uint16_t u = bfs[head];
                for (const Sym& g : gens) {
                    int v = apply_sym(gd, g, u);
                    if (v < 0 || in_s_stamp[v] != st) {
                        fprintf(stderr, "FATAL: symmetry mapped outside S!\n");
                        std::exit(2);
                    }
                    if (seen_stamp[v] != st) {
                        seen_stamp[v] = st;
                        bfs.push_back(static_cast<uint16_t>(v));
                    }
                }
            }
            if (orbit_sizes) orbit_sizes->push_back(static_cast<int>(bfs.size()));
        }
        return reps;
    }

    // Returns exact L(S) if L(S) < limit; otherwise returns a valid lower bound v
    // with limit <= v <= L(S).
    int solve(const uint16_t* S, int n, uint64_t h,
              int limit, int parent_d, int depth, bool has_sym) {
        if (n == 0) return 0;
        if (n == 1) return 1;
        if (n == 2) return 3;
        if (n == 3) return solve3(gd, S[0], S[1], S[2]);
        if (n == 4) return solve4(gd, S);
        if (n == 5) return solve5(gd, S);

        if (B_tbl[parent_d][n] >= limit) return B_tbl[parent_d][n];

        int tt_val = 0;
        bool tt_exact = false;
        if (tt.find(S, n, h, tt_val, tt_exact)) {
            if (tt_exact) return tt_val;
            if (tt_val >= limit) return tt_val;
        }

        bool next_has_sym = false;
        vector<uint16_t> cands_storage;
        const uint16_t* cands = S;
        int num_cands = n;
        if (has_sym && depth <= 3 && n >= 16) {
            vector<Sym> gens = build_stabilizer(gd, hist);
            if (!gens.empty()) {
                cands_storage = find_orbits(S, n, gens);
                cands = cands_storage.data();
                num_cands = static_cast<int>(cands_storage.size());
                next_has_sym = (depth < 3);
            }
        }

        struct Cand {
            uint16_t q;
            int lb0;
            double ent;
            uint16_t cnt[13];
        };
        vector<Cand> clist(num_cands);
        int d_S = 1;
        const uint8_t* sf = gd.score_flat.data();
        int N = gd.N;

        for (int ci = 0; ci < num_cands; ++ci) {
            uint16_t q = cands[ci];
            const uint8_t* row = sf + static_cast<size_t>(q) * N;
            uint16_t* cnt = clist[ci].cnt;
            std::memset(cnt, 0, 13 * sizeof(uint16_t));
            for (int i = 0; i < n; ++i) {
                uint8_t r = row[S[i]];
                if (r != WIN) ++cnt[r];
            }
            int dr = 0;
            double ent = 0.0;
            for (int r = 0; r < 13; ++r) {
                if (cnt[r]) {
                    ++dr;
                    ent += xlogx[cnt[r]];
                }
            }
            if (dr > d_S) d_S = dr;
            clist[ci].q = q;
            clist[ci].ent = ent;
        }
        if (d_S > parent_d) d_S = parent_d;

        if (B_tbl[d_S][n] >= limit) {
            tt.store(S, n, h, B_tbl[d_S][n], false);
            return B_tbl[d_S][n];
        }

        int min_lb0 = INF;
        for (int ci = 0; ci < num_cands; ++ci) {
            int lb0 = n;
            const uint16_t* cnt = clist[ci].cnt;
            for (int r = 0; r < 13; ++r) {
                lb0 += B_tbl[d_S][cnt[r]];
            }
            clist[ci].lb0 = lb0;
            if (lb0 < min_lb0) min_lb0 = lb0;
        }
        if (min_lb0 >= limit) {
            tt.store(S, n, h, min_lb0, false);
            return min_lb0;
        }

        std::sort(clist.begin(), clist.end(), [](const Cand& a, const Cand& b) {
            if (a.ent != b.ent) return a.ent < b.ent;
            if (a.lb0 != b.lb0) return a.lb0 < b.lb0;
            return a.q < b.q;
        });

        int best = limit;
        bool found_exact = false;
        int min_lb = INF;
        vector<uint16_t> buf(n - 1);

        for (int ci = 0; ci < num_cands; ++ci) {
            const Cand& cand = clist[ci];
            if (cand.lb0 >= best) {
                if (cand.lb0 < min_lb) min_lb = cand.lb0;
                continue;
            }
            uint16_t q = cand.q;
            const uint8_t* row = sf + static_cast<size_t>(q) * N;
            int off[13], wpos[13];
            int cur = 0;
            for (int r = 0; r < 13; ++r) {
                off[r] = cur;
                wpos[r] = cur;
                cur += cand.cnt[r];
            }
            uint64_t ch_hash[13] = {0};
            for (int i = 0; i < n; ++i) {
                uint16_t s = S[i];
                uint8_t r = row[s];
                if (r == WIN) continue;
                buf[wpos[r]++] = s;
                ch_hash[r] ^= gd.zobrist[s];
            }

            int lb_q = n;
            int grp_lb[13];
            int unsolved[13];
            int num_unsolved = 0;

            for (int r = 0; r < 13; ++r) {
                int c = cand.cnt[r];
                if (c == 0) continue;
                const uint16_t* gptr = buf.data() + off[r];
                if (c == 1) {
                    lb_q += 1;
                } else if (c == 2) {
                    lb_q += 3;
                } else if (c == 3) {
                    lb_q += solve3(gd, gptr[0], gptr[1], gptr[2]);
                } else if (c == 4) {
                    lb_q += solve4(gd, gptr);
                } else if (c == 5) {
                    lb_q += solve5(gd, gptr);
                } else {
                    int v = 0;
                    bool ex = false;
                    if (tt.find(gptr, c, ch_hash[r], v, ex)) {
                        if (ex) {
                            lb_q += v;
                        } else {
                            int b = B_tbl[d_S][c];
                            if (v > b) b = v;
                            grp_lb[r] = b;
                            lb_q += b;
                            unsolved[num_unsolved++] = r;
                        }
                    } else {
                        int b = B_tbl[d_S][c];
                        grp_lb[r] = b;
                        lb_q += b;
                        unsolved[num_unsolved++] = r;
                    }
                }
            }

            if (lb_q >= best) {
                if (lb_q < min_lb) min_lb = lb_q;
                continue;
            }

            // Solve smallest unsolved groups first for cheap cutoffs and tighter bounds
            for (int a = 1; a < num_unsolved; ++a) {
                int key = unsolved[a];
                int kc = cand.cnt[key];
                int b = a - 1;
                while (b >= 0 && cand.cnt[unsolved[b]] > kc) {
                    unsolved[b + 1] = unsolved[b];
                    --b;
                }
                unsolved[b + 1] = key;
            }

            bool pruned = false;
            for (int ui = 0; ui < num_unsolved; ++ui) {
                int r = unsolved[ui];
                int other = lb_q - grp_lb[r];
                int child_limit = best - other;
                if (next_has_sym) hist.push_back(q);
                int res = solve(buf.data() + off[r], cand.cnt[r], ch_hash[r],
                                child_limit, d_S, depth + 1, next_has_sym);
                if (next_has_sym) hist.pop_back();
                lb_q = other + res;
                if (lb_q >= best) {
                    pruned = true;
                    break;
                }
            }

            if (!pruned) {
                best = lb_q;
                found_exact = true;
                if (lb_q < min_lb) min_lb = lb_q;
                if (best == min_lb0) break;
            } else {
                if (lb_q < min_lb) min_lb = lb_q;
            }
        }

        if (found_exact) {
            tt.store(S, n, h, best, true);
            return best;
        } else {
            if (min_lb < limit) {
                fprintf(stderr, "FATAL: min_lb (%d) < limit (%d)\n", min_lb, limit);
                std::exit(2);
            }
            tt.store(S, n, h, min_lb, false);
            return min_lb;
        }
    }

    int solve_opening(uint16_t opening, array<int, 13>* branch_costs = nullptr) {
        int N = gd.N;
        const uint8_t* row = gd.score_flat.data() + static_cast<size_t>(opening) * N;
        vector<uint16_t> grp[13];
        for (int s = 0; s < N; ++s) {
            uint8_t r = row[s];
            if (r != WIN) grp[r].push_back(static_cast<uint16_t>(s));
        }
        int total = N;
        hist.clear();
        hist.push_back(opening);
        for (int r = 0; r < 13; ++r) {
            if (branch_costs) (*branch_costs)[r] = 0;
            if (grp[r].empty()) continue;
            tt.clear();
            uint64_t h = 0;
            for (uint16_t s : grp[r]) h ^= gd.zobrist[s];
            int cost = solve(grp[r].data(), static_cast<int>(grp[r].size()),
                             h, INF, 13, 1, true);
            if (branch_costs) (*branch_costs)[r] = cost;
            total += cost;
        }
        hist.clear();
        return total;
    }
};

// Direct textbook implementation of Eq. (1) without symmetry, alpha-beta, or lower bounds
struct NaiveSolver {
    const GameData& gd;
    unordered_map<string, int> memo;

    explicit NaiveSolver(const GameData& g) : gd(g) {}

    int solve(const vector<uint16_t>& S) {
        int n = static_cast<int>(S.size());
        if (n == 0) return 0;
        if (n == 1) return 1;
        string key(reinterpret_cast<const char*>(S.data()),
                   S.size() * sizeof(uint16_t));
        auto it = memo.find(key);
        if (it != memo.end()) return it->second;
        int best = INF;
        const uint8_t* sf = gd.score_flat.data();
        int N = gd.N;
        for (int i = 0; i < n; ++i) {
            uint16_t q = S[i];
            const uint8_t* row = sf + static_cast<size_t>(q) * N;
            vector<uint16_t> grp[13];
            for (int j = 0; j < n; ++j) {
                uint8_t r = row[S[j]];
                if (r != WIN) grp[r].push_back(S[j]);
            }
            int cost = n;
            for (int r = 0; r < 13; ++r) {
                if (!grp[r].empty()) cost += solve(grp[r]);
            }
            if (cost < best) best = cost;
        }
        memo[key] = best;
        return best;
    }
};

struct VariantResult {
    int N = 0;
    int optimal_total = INF;
    vector<pair<string, int>> opening_totals;
    vector<int> orbit_sizes;
    array<int, 13> first_opening_branches{};
};

static VariantResult solve_variant(int alphabet_size, bool forbid_zero, bool verbose) {
    GameData gd;
    gd.init(alphabet_size, forbid_zero);
    Solver solver(gd);

    vector<uint16_t> all_ids(gd.N);
    for (int i = 0; i < gd.N; ++i) all_ids[i] = static_cast<uint16_t>(i);
    vector<Sym> full_gens = build_stabilizer(gd, {});
    vector<int> orbit_sizes;
    vector<uint16_t> opening_reps =
        solver.find_orbits(all_ids.data(), gd.N, full_gens, &orbit_sizes);

    VariantResult vr;
    vr.N = gd.N;
    vr.orbit_sizes = orbit_sizes;

    for (size_t idx = 0; idx < opening_reps.size(); ++idx) {
        uint16_t op = opening_reps[idx];
        auto t0 = chrono::steady_clock::now();
        array<int, 13> branches{};
        int tot = solver.solve_opening(op, &branches);
        auto t1 = chrono::steady_clock::now();
        double sec = chrono::duration<double>(t1 - t0).count();
        if (idx == 0) vr.first_opening_branches = branches;
        vr.opening_totals.push_back({gd.str(op), tot});
        if (tot < vr.optimal_total) vr.optimal_total = tot;
        if (verbose) {
            printf("  [M=%d, forbid_zero=%d] opening %s (orbit=%d): total=%d / %d (%.3fs)\n",
                   alphabet_size, forbid_zero ? 1 : 0, gd.str(op).c_str(),
                   orbit_sizes[idx], tot, gd.N, sec);
            fflush(stdout);
        }
    }
    return vr;
}

struct FullClaimResult {
    VariantResult allow_zero;
    VariantResult forbid_zero;
};

static FullClaimResult run_full_check(int alphabet_size, bool verbose) {
    FullClaimResult r;
    r.allow_zero = solve_variant(alphabet_size, false, verbose);
    r.forbid_zero = solve_variant(alphabet_size, true, verbose);
    return r;
}

static bool check_claimed_totals(const FullClaimResult& res,
                                 int claimed_allow_N, int claimed_allow_total,
                                 int claimed_forbid_N, int claimed_forbid_total) {
    return res.allow_zero.N == claimed_allow_N &&
           res.allow_zero.optimal_total == claimed_allow_total &&
           res.forbid_zero.N == claimed_forbid_N &&
           res.forbid_zero.optimal_total == claimed_forbid_total;
}

// Cross-check optimized solver against naive Eq. (1) solver on small states
static bool cross_check_naive() {
    // 1. Section 1 eleven-secret position (no leading zero)
    GameData gd_nz;
    gd_nz.init(10, true);
    const vector<string> eleven_strs = {
        "2105", "2106", "2107", "2108", "2109", "3104",
        "3142", "3402", "4130", "4301", "4312"
    };
    vector<uint16_t> eleven_ids;
    for (const auto& s : eleven_strs) eleven_ids.push_back(static_cast<uint16_t>(gd_nz.find_id(s)));
    std::sort(eleven_ids.begin(), eleven_ids.end());

    // Also confirm these 11 are exactly the survivors after 1023->(0,3) and 4102->(2,1)
    int id1023 = gd_nz.find_id("1023");
    int id4102 = gd_nz.find_id("4102");
    vector<uint16_t> derived_eleven;
    for (int s = 0; s < gd_nz.N; ++s) {
        uint8_t r1 = gd_nz.score_flat[static_cast<size_t>(id1023) * gd_nz.N + s];
        uint8_t r2 = gd_nz.score_flat[static_cast<size_t>(id4102) * gd_nz.N + s];
        if (r1 == 3 && r2 == 10) derived_eleven.push_back(static_cast<uint16_t>(s)); // (0,3)=3, (2,1)=10
    }
    if (derived_eleven != eleven_ids) return false;

    NaiveSolver naive_nz(gd_nz);
    Solver fast_nz(gd_nz);
    uint64_t h11 = 0;
    for (uint16_t id : eleven_ids) h11 ^= gd_nz.zobrist[id];
    int c_naive_11 = naive_nz.solve(eleven_ids);
    int c_fast_11 = fast_nz.solve(eleven_ids.data(), static_cast<int>(eleven_ids.size()),
                                  h11, INF, 13, 2, false);
    printf("Cross-check 11-secret position: naive=%d, fast=%d (paper=30)\n",
           c_naive_11, c_fast_11);
    if (c_naive_11 != c_fast_11 || c_fast_11 != 30) return false;

    // 2. Small first-response branches of 0123 (sizes 6, 8, 9, 24)
    GameData gd_all;
    gd_all.init(10, false);
    NaiveSolver naive_all(gd_all);
    Solver fast_all(gd_all);
    uint16_t op = static_cast<uint16_t>(gd_all.find_id("0123"));
    const uint8_t* row = gd_all.score_flat.data() + static_cast<size_t>(op) * gd_all.N;
    vector<uint16_t> grp[13];
    for (int s = 0; s < gd_all.N; ++s) {
        uint8_t r = row[s];
        if (r != WIN) grp[r].push_back(static_cast<uint16_t>(s));
    }
    for (int r = 0; r < 13; ++r) {
        if (grp[r].size() > 24) continue;
        fast_all.tt.clear();
        fast_all.hist = {op};
        uint64_t h = 0;
        for (uint16_t s : grp[r]) h ^= gd_all.zobrist[s];
        int cn = naive_all.solve(grp[r]);
        int cf = fast_all.solve(grp[r].data(), static_cast<int>(grp[r].size()),
                                h, INF, 13, 1, true);
        if (cn != cf) {
            printf("MISMATCH on 0123 branch r=%d (size=%zu): naive=%d, fast=%d\n",
                   r, grp[r].size(), cn, cf);
            return false;
        }
    }
    printf("Cross-check small 0123 branches (sizes <= 24): all match naive solver.\n");
    fflush(stdout);
    return true;
}

int main() {
    init_global_tables();
    auto t_start = chrono::steady_clock::now();

    printf("=== Step 1: Cross-checking optimized solver against naive Eq. (1) solver ===\n");
    bool sanity_ok = cross_check_naive();
    if (!sanity_ok) {
        printf("{\"result\": \"FAILS\", \"checked\": \"naive cross-check failed\", \"not_checked\": \"full 4-digit search aborted\", \"control\": \"REJECTED\", \"numbers\": \"sanity_ok=false\"}\n");
        return 1;
    }

    printf("\n=== Step 2: Computing exact 4-digit optimal consistent totals (M=10) ===\n");
    FullClaimResult main_res = run_full_check(10, true);
    bool main_holds = check_claimed_totals(main_res, 5040, 26688, 4536, 23620);

    // Paper intermediate checkpoint values: 0123->(1,2)=902 (code 7), 1023->(1,2)=739, 1023->(2,0)=685 (code 9)
    int b_0123_12 = main_res.allow_zero.first_opening_branches[7];
    int b_1023_12 = main_res.forbid_zero.first_opening_branches[7];
    int b_1023_20 = main_res.forbid_zero.first_opening_branches[9];
    printf("Intermediate checkpoints: 0123->(1,2)=%d (paper 902), 1023->(1,2)=%d (paper 739), 1023->(2,0)=%d (paper 685)\n",
           b_0123_12, b_1023_12, b_1023_20);

    printf("\n=== Step 3: Negative controls ===\n");
    // Negative Control A: corrupted game object (alphabet size M=8 instead of 10)
    // run through the exact same full solver and claim checker.
    FullClaimResult ctrl_corrupted = run_full_check(8, true);
    bool ctrl_a_accepted = check_claimed_totals(ctrl_corrupted, 5040, 26688, 4536, 23620);

    // Negative Control B: shifted claimed values (+1 / -1) checked against the real M=10 solution.
    bool ctrl_b1_accepted = check_claimed_totals(main_res, 5040, 26689, 4536, 23620);
    bool ctrl_b2_accepted = check_claimed_totals(main_res, 5040, 26688, 4536, 23619);

    bool control_rejected = (!ctrl_a_accepted) && (!ctrl_b1_accepted) && (!ctrl_b2_accepted);
    printf("Negative Control A (corrupted M=8 game): allow=%d/%d, forbid=%d/%d -> %s\n",
           ctrl_corrupted.allow_zero.optimal_total, ctrl_corrupted.allow_zero.N,
           ctrl_corrupted.forbid_zero.optimal_total, ctrl_corrupted.forbid_zero.N,
           ctrl_a_accepted ? "ACCEPTED (BAD)" : "REJECTED (OK)");
    printf("Negative Control B (shifted claims 26689 and 23619): %s\n",
           (!ctrl_b1_accepted && !ctrl_b2_accepted) ? "REJECTED (OK)" : "ACCEPTED (BAD)");

    auto t_end = chrono::steady_clock::now();
    double total_sec = chrono::duration<double>(t_end - t_start).count();
    printf("Total elapsed time: %.3fs\n", total_sec);

    string op_summary;
    for (size_t i = 0; i < main_res.forbid_zero.opening_totals.size(); ++i) {
        if (i > 0) op_summary += ", ";
        op_summary += main_res.forbid_zero.opening_totals[i].first + "=" +
                      to_string(main_res.forbid_zero.opening_totals[i].second);
    }

    char numbers_buf[512];
    snprintf(numbers_buf, sizeof(numbers_buf),
             "allow_zero=%d/%d (0123->(1,2)=%d); forbid_zero=%d/%d (%s; 1023->(1,2)=%d, 1023->(2,0)=%d); ctrl_M8_allow=%d/%d, ctrl_M8_forbid=%d/%d; time=%.2fs",
             main_res.allow_zero.optimal_total, main_res.allow_zero.N, b_0123_12,
             main_res.forbid_zero.optimal_total, main_res.forbid_zero.N,
             op_summary.c_str(), b_1023_12, b_1023_20,
             ctrl_corrupted.allow_zero.optimal_total, ctrl_corrupted.allow_zero.N,
             ctrl_corrupted.forbid_zero.optimal_total, ctrl_corrupted.forbid_zero.N,
             total_sec);

    printf("{\"result\": \"%s\", \"checked\": \"exact 4-digit consistent-guessing optima over all symmetry-reduced opening classes for leading zero allowed (5,040 secrets) and forbidden (4,536 secrets), plus naive Eq. (1) cross-check\", \"not_checked\": \"bounds for lengths 5-10, unrestricted-probe 23,499 strategy, and Table 1 implementation-specific evaluation counts\", \"control\": \"%s\", \"numbers\": \"%s\"}\n",
           main_holds ? "HOLDS" : "FAILS",
           control_rejected ? "REJECTED" : "ACCEPTED",
           numbers_buf);
    return 0;
}
