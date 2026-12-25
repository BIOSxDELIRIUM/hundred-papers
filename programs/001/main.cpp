#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

using Clock = std::chrono::steady_clock;

static double elapsed_sec(Clock::time_point start) {
    return std::chrono::duration<double>(Clock::now() - start).count();
}

struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed) {}
    inline uint64_t next() {
        uint64_t z = (s += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    inline uint32_t next32() { return static_cast<uint32_t>(next() >> 32); }
    inline int next_int(int bound) {
        return static_cast<int>((static_cast<uint64_t>(next32()) * static_cast<uint32_t>(bound)) >> 32);
    }
};

struct GF {
    int q = 0;
    int add[9][9]{};
    int mul[9][9]{};
    int inv[9]{};

    explicit GF(int q_in) : q(q_in) {
        if (q == 4) {
            // F_2[x] / (x^2 + x + 1)
            for (int a = 0; a < 4; ++a) {
                for (int b = 0; b < 4; ++b) {
                    add[a][b] = a ^ b;
                    int res = 0, aa = a, bb = b;
                    for (int i = 0; i < 2; ++i) {
                        if (bb & 1) res ^= aa;
                        bb >>= 1;
                        aa <<= 1;
                        if (aa & 4) aa ^= 0b111;
                    }
                    mul[a][b] = res;
                }
            }
        } else if (q == 7) {
            for (int a = 0; a < 7; ++a) {
                for (int b = 0; b < 7; ++b) {
                    add[a][b] = (a + b) % 7;
                    mul[a][b] = (a * b) % 7;
                }
            }
        } else if (q == 8) {
            // F_2[x] / (x^3 + x + 1)
            for (int a = 0; a < 8; ++a) {
                for (int b = 0; b < 8; ++b) {
                    add[a][b] = a ^ b;
                    int res = 0, aa = a, bb = b;
                    for (int i = 0; i < 3; ++i) {
                        if (bb & 1) res ^= aa;
                        bb >>= 1;
                        aa <<= 1;
                        if (aa & 8) aa ^= 0b1011;
                    }
                    mul[a][b] = res;
                }
            }
        } else if (q == 9) {
            // F_3[i] / (i^2 + 1), element a0 + 3*a1 represents a0 + a1*i
            for (int a = 0; a < 9; ++a) {
                int a0 = a % 3, a1 = a / 3;
                for (int b = 0; b < 9; ++b) {
                    int b0 = b % 3, b1 = b / 3;
                    add[a][b] = ((a0 + b0) % 3) + 3 * ((a1 + b1) % 3);
                    int c0 = (a0 * b0 + 2 * a1 * b1) % 3;
                    int c1 = (a0 * b1 + a1 * b0) % 3;
                    mul[a][b] = c0 + 3 * c1;
                }
            }
        } else {
            std::cerr << "Unsupported field order q=" << q << "\n";
            std::exit(1);
        }

        inv[0] = -1;
        for (int a = 1; a < q; ++a) {
            inv[a] = -1;
            for (int b = 1; b < q; ++b) {
                if (mul[a][b] == 1) inv[a] = b;
            }
        }
        verify_axioms();
    }

    void verify_axioms() const {
        for (int a = 0; a < q; ++a) {
            if (add[a][0] != a || add[0][a] != a || mul[a][1] != a || mul[1][a] != a || mul[a][0] != 0) {
                std::cerr << "Field identity axiom failed for q=" << q << "\n";
                std::exit(1);
            }
            bool has_neg = false;
            for (int b = 0; b < q; ++b) {
                if (add[a][b] == 0) has_neg = true;
                if (add[a][b] != add[b][a] || mul[a][b] != mul[b][a]) {
                    std::cerr << "Field commutativity failed for q=" << q << "\n";
                    std::exit(1);
                }
                for (int c = 0; c < q; ++c) {
                    if (add[add[a][b]][c] != add[a][add[b][c]] ||
                        mul[mul[a][b]][c] != mul[a][mul[b][c]] ||
                        mul[a][add[b][c]] != add[mul[a][b]][mul[a][c]]) {
                        std::cerr << "Field assoc/distrib failed for q=" << q << "\n";
                        std::exit(1);
                    }
                }
            }
            if (!has_neg) {
                std::cerr << "Field additive inverse failed for q=" << q << "\n";
                std::exit(1);
            }
            if (a != 0 && (inv[a] <= 0 || mul[a][inv[a]] != 1)) {
                std::cerr << "Field multiplicative inverse failed for q=" << q << "\n";
                std::exit(1);
            }
        }
    }
};

struct ProjectiveSpace {
    int q = 0;
    int n = 0;
    int N = 0;
    int L = 0;
    int line_sz = 0;
    int deg = 0;
    GF F;

    std::vector<int> pow_q;       // pow_q[i] = q^(n-1-i)
    std::vector<uint8_t> pt_vec;  // N * n
    std::vector<int32_t> code_to_pt;

    // Hypergraph incidence for search
    std::vector<uint16_t> line_pts;  // L * line_sz
    std::vector<int32_t> pt_off;     // N + 1
    std::vector<int32_t> pt_lines;   // N * deg

    ProjectiveSpace(int q_in, int n_in) : q(q_in), n(n_in), line_sz(q_in + 1), F(q_in) {
        pow_q.resize(n);
        int p = 1;
        for (int i = n - 1; i >= 0; --i) {
            pow_q[i] = p;
            p *= q;
        }
        int qn = p;  // q^n
        N = (qn - 1) / (q - 1);
        deg = ((qn / q) - 1) / (q - 1);
        L = static_cast<int>((static_cast<int64_t>(N) * deg) / line_sz);

        code_to_pt.assign(qn, -1);

        // Enumerate all normalized points (first nonzero coordinate == 1), ordered by base-q code
        std::vector<std::pair<int, std::vector<uint8_t>>> pts;
        pts.reserve(N);
        for (int lead = 0; lead < n; ++lead) {
            int tail_len = n - 1 - lead;
            int count = 1;
            for (int i = 0; i < tail_len; ++i) count *= q;
            for (int mask = 0; mask < count; ++mask) {
                std::vector<uint8_t> v(n, 0);
                v[lead] = 1;
                int tmp = mask;
                for (int j = n - 1; j > lead; --j) {
                    v[j] = static_cast<uint8_t>(tmp % q);
                    tmp /= q;
                }
                int code = 0;
                for (int j = lead; j < n; ++j) code += v[j] * pow_q[j];
                pts.push_back({code, std::move(v)});
            }
        }
        if (static_cast<int>(pts.size()) != N) {
            std::cerr << "Point count mismatch\n";
            std::exit(1);
        }
        std::sort(pts.begin(), pts.end(), [](const auto& a, const auto& b) { return a.first < b.first; });

        pt_vec.resize(static_cast<size_t>(N) * n);
        for (int i = 0; i < N; ++i) {
            code_to_pt[pts[i].first] = i;
            for (int j = 0; j < n; ++j) {
                pt_vec[static_cast<size_t>(i) * n + j] = pts[i].second[j];
            }
        }

        build_hypergraph_rref();
    }

    inline int lookup_nonzero(const uint8_t* v) const {
        int k = 0;
        while (k < n && v[k] == 0) ++k;
        int inv_lead = F.inv[v[k]];
        int code = 0;
        for (int j = k; j < n; ++j) {
            code += F.mul[v[j]][inv_lead] * pow_q[j];
        }
        return code_to_pt[code];
    }

    void build_hypergraph_rref() {
        line_pts.clear();
        line_pts.reserve(static_cast<size_t>(L) * line_sz);
        std::vector<int32_t> pt_deg(N, 0);

        uint8_t r0[8], r1[8];
        int f0[8], f1[8];

        int line_count = 0;
        for (int p0 = 0; p0 < n - 1; ++p0) {
            for (int p1 = p0 + 1; p1 < n; ++p1) {
                int c0 = 0, c1 = 0;
                for (int j = p0 + 1; j < n; ++j) {
                    if (j != p1) f0[c0++] = j;
                }
                for (int j = p1 + 1; j < n; ++j) {
                    f1[c1++] = j;
                }
                int tot0 = 1, tot1 = 1;
                for (int i = 0; i < c0; ++i) tot0 *= q;
                for (int i = 0; i < c1; ++i) tot1 *= q;

                for (int m0 = 0; m0 < tot0; ++m0) {
                    for (int j = 0; j < n; ++j) r0[j] = 0;
                    r0[p0] = 1;
                    int tmp0 = m0;
                    for (int i = c0 - 1; i >= 0; --i) {
                        r0[f0[i]] = static_cast<uint8_t>(tmp0 % q);
                        tmp0 /= q;
                    }
                    for (int m1 = 0; m1 < tot1; ++m1) {
                        for (int j = 0; j < n; ++j) r1[j] = 0;
                        r1[p1] = 1;
                        int tmp1 = m1;
                        for (int i = c1 - 1; i >= 0; --i) {
                            r1[f1[i]] = static_cast<uint8_t>(tmp1 % q);
                            tmp1 /= q;
                        }

                        // Point r1
                        int code1 = 0;
                        for (int j = p1; j < n; ++j) code1 += r1[j] * pow_q[j];
                        int id1 = code_to_pt[code1];
                        line_pts.push_back(static_cast<uint16_t>(id1));
                        pt_deg[id1]++;

                        // Points r0 + t * r1 for t in F_q
                        for (int t = 0; t < q; ++t) {
                            int code = 0;
                            for (int j = p0; j < n; ++j) {
                                int val = F.add[r0[j]][F.mul[t][r1[j]]];
                                code += val * pow_q[j];
                            }
                            int id = code_to_pt[code];
                            line_pts.push_back(static_cast<uint16_t>(id));
                            pt_deg[id]++;
                        }
                        line_count++;
                    }
                }
            }
        }

        if (line_count != L) {
            std::cerr << "Line count mismatch: got " << line_count << " expected " << L << "\n";
            std::exit(1);
        }
        pt_off.assign(N + 1, 0);
        for (int v = 0; v < N; ++v) {
            if (pt_deg[v] != deg) {
                std::cerr << "Point degree mismatch at v=" << v << "\n";
                std::exit(1);
            }
            pt_off[v + 1] = pt_off[v] + pt_deg[v];
        }
        pt_lines.resize(pt_off[N]);
        std::vector<int32_t> cur = pt_off;
        for (int l = 0; l < L; ++l) {
            const uint16_t* pts = &line_pts[static_cast<size_t>(l) * line_sz];
            for (int i = 0; i < line_sz; ++i) {
                int v = pts[i];
                pt_lines[cur[v]++] = l;
            }
        }
    }
};

struct VerifyResult {
    bool valid = false;
    bool methods_agree = false;
    int64_t lines_rref = 0;
    int64_t mono_rref = -1;
    int64_t mono_pairs = -1;
};

// Independent checker: enumerates lines directly from definitions in TWO independent ways:
// (1) 2 x n RREF matrices (fresh from field arithmetic, not using solver's hypergraph arrays)
// (2) spans of all pairs of points {u, v}
static VerifyResult check_colouring(const ProjectiveSpace& ps, const std::vector<uint8_t>& col, int K) {
    VerifyResult res;
    if (static_cast<int>(col.size()) != ps.N) return res;
    for (int v = 0; v < ps.N; ++v) {
        if (col[v] >= K) return res;
    }

    const int q = ps.q;
    const int n = ps.n;
    const GF& F = ps.F;

    // Method 1: fresh RREF 2 x n enumeration
    uint8_t r0[8], r1[8];
    int f0[8], f1[8];
    int64_t lines_rref = 0;
    int64_t mono_rref = 0;

    for (int p0 = 0; p0 < n - 1; ++p0) {
        for (int p1 = p0 + 1; p1 < n; ++p1) {
            int c0 = 0, c1 = 0;
            for (int j = p0 + 1; j < n; ++j) {
                if (j != p1) f0[c0++] = j;
            }
            for (int j = p1 + 1; j < n; ++j) {
                f1[c1++] = j;
            }
            int tot0 = 1, tot1 = 1;
            for (int i = 0; i < c0; ++i) tot0 *= q;
            for (int i = 0; i < c1; ++i) tot1 *= q;

            for (int m0 = 0; m0 < tot0; ++m0) {
                for (int j = 0; j < n; ++j) r0[j] = 0;
                r0[p0] = 1;
                int tmp0 = m0;
                for (int i = c0 - 1; i >= 0; --i) {
                    r0[f0[i]] = static_cast<uint8_t>(tmp0 % q);
                    tmp0 /= q;
                }
                for (int m1 = 0; m1 < tot1; ++m1) {
                    for (int j = 0; j < n; ++j) r1[j] = 0;
                    r1[p1] = 1;
                    int tmp1 = m1;
                    for (int i = c1 - 1; i >= 0; --i) {
                        r1[f1[i]] = static_cast<uint8_t>(tmp1 % q);
                        tmp1 /= q;
                    }
                    int code1 = 0;
                    for (int j = p1; j < n; ++j) code1 += r1[j] * ps.pow_q[j];
                    uint8_t c_first = col[ps.code_to_pt[code1]];
                    bool mono = true;
                    for (int t = 0; t < q; ++t) {
                        int code = 0;
                        for (int j = p0; j < n; ++j) {
                            int val = F.add[r0[j]][F.mul[t][r1[j]]];
                            code += val * ps.pow_q[j];
                        }
                        if (col[ps.code_to_pt[code]] != c_first) {
                            mono = false;
                            break;
                        }
                    }
                    if (mono) mono_rref++;
                    lines_rref++;
                }
            }
        }
    }

    // Method 2: spans of all unordered pairs {u, v} of points
    int64_t mono_pair_hits = 0;
    uint8_t wvec[8];
    for (int u = 0; u < ps.N; ++u) {
        const uint8_t cu = col[u];
        const uint8_t* pu = &ps.pt_vec[static_cast<size_t>(u) * n];
        for (int v = u + 1; v < ps.N; ++v) {
            if (col[v] != cu) continue;
            const uint8_t* pv = &ps.pt_vec[static_cast<size_t>(v) * n];
            bool mono = true;
            for (int t = 1; t < q; ++t) {
                for (int j = 0; j < n; ++j) {
                    wvec[j] = static_cast<uint8_t>(F.add[pu[j]][F.mul[t][pv[j]]]);
                }
                int w = ps.lookup_nonzero(wvec);
                if (col[w] != cu) {
                    mono = false;
                    break;
                }
            }
            if (mono) mono_pair_hits++;
        }
    }

    int64_t pairs_per_line = static_cast<int64_t>(q + 1) * q / 2;
    bool divisible = (mono_pair_hits % pairs_per_line == 0);
    int64_t mono_pairs_lines = divisible ? (mono_pair_hits / pairs_per_line) : -1;

    res.lines_rref = lines_rref;
    res.mono_rref = mono_rref;
    res.mono_pairs = mono_pairs_lines;
    res.methods_agree = divisible && (lines_rref == ps.L) && (mono_rref == mono_pairs_lines);
    res.valid = res.methods_agree && (mono_rref == 0);
    return res;
}

class LocalSearchSolver {
public:
    const ProjectiveSpace& ps;
    const int N, L, line_sz, K;

    std::vector<uint8_t> col;
    std::vector<uint8_t> cnt;       // L * K
    std::vector<uint16_t> xor_not;  // L * K
    std::vector<int32_t> make;      // N * K
    std::vector<int32_t> viol_list; // L
    std::vector<int32_t> viol_pos;  // L
    int num_viol = 0;

    LocalSearchSolver(const ProjectiveSpace& ps_in, int K_in)
        : ps(ps_in), N(ps_in.N), L(ps_in.L), line_sz(ps_in.line_sz), K(K_in),
          col(N, 0),
          cnt(static_cast<size_t>(L) * K, 0),
          xor_not(static_cast<size_t>(L) * K, 0),
          make(static_cast<size_t>(N) * K, 0),
          viol_list(L, 0),
          viol_pos(L, -1) {}

    inline void add_viol(int l) {
        if (viol_pos[l] == -1) {
            viol_pos[l] = num_viol;
            viol_list[num_viol++] = l;
        }
    }

    inline void rem_viol(int l) {
        int p = viol_pos[l];
        if (p != -1) {
            int last = viol_list[--num_viol];
            viol_list[p] = last;
            viol_pos[last] = p;
            viol_pos[l] = -1;
        }
    }

    void init_state() {
        std::fill(cnt.begin(), cnt.end(), 0);
        std::fill(xor_not.begin(), xor_not.end(), 0);
        std::fill(make.begin(), make.end(), 0);
        std::fill(viol_pos.begin(), viol_pos.end(), -1);
        num_viol = 0;

        for (int l = 0; l < L; ++l) {
            const uint16_t* pts = &ps.line_pts[static_cast<size_t>(l) * line_sz];
            size_t base = static_cast<size_t>(l) * K;
            for (int i = 0; i < line_sz; ++i) {
                int u = pts[i];
                int cu = col[u];
                cnt[base + cu]++;
                for (int c = 0; c < K; ++c) {
                    if (c != cu) xor_not[base + c] ^= static_cast<uint16_t>(u);
                }
            }
            for (int c = 0; c < K; ++c) {
                int a = cnt[base + c];
                if (a == line_sz) {
                    add_viol(l);
                    for (int i = 0; i < line_sz; ++i) {
                        make[pts[i] * K + c]++;
                    }
                } else if (a == line_sz - 1) {
                    int w = xor_not[base + c];
                    make[w * K + c]++;
                }
            }
        }
    }

    void random_init(Rng& rng) {
        for (int v = 0; v < N; ++v) col[v] = static_cast<uint8_t>(rng.next_int(K));
        init_state();
    }

    inline void apply_flip(int v, int c_new) {
        int c_old = col[v];
        if (c_old == c_new) return;
        col[v] = static_cast<uint8_t>(c_new);

        int start = ps.pt_off[v];
        int end = ps.pt_off[v + 1];
        for (int idx = start; idx < end; ++idx) {
            int l = ps.pt_lines[idx];
            size_t base = static_cast<size_t>(l) * K;

            // Colour c_old loses v
            int a = cnt[base + c_old];
            if (a == line_sz) {
                rem_viol(l);
                const uint16_t* pts = &ps.line_pts[static_cast<size_t>(l) * line_sz];
                for (int i = 0; i < line_sz; ++i) {
                    int u = pts[i];
                    if (u != v) make[u * K + c_old]--;
                }
            } else if (a == line_sz - 1) {
                int w = xor_not[base + c_old];
                make[w * K + c_old]--;
            }
            cnt[base + c_old] = static_cast<uint8_t>(a - 1);
            xor_not[base + c_old] ^= static_cast<uint16_t>(v);

            // Colour c_new gains v
            int b = cnt[base + c_new] + 1;
            cnt[base + c_new] = static_cast<uint8_t>(b);
            xor_not[base + c_new] ^= static_cast<uint16_t>(v);
            if (b == line_sz) {
                add_viol(l);
                const uint16_t* pts = &ps.line_pts[static_cast<size_t>(l) * line_sz];
                for (int i = 0; i < line_sz; ++i) {
                    int u = pts[i];
                    if (u != v) make[u * K + c_new]++;
                }
            } else if (b == line_sz - 1) {
                int w = xor_not[base + c_new];
                make[w * K + c_new]++;
            }
        }
    }

    bool run_probsat(Rng& rng, Clock::time_point deadline, double cb, int max_flips) {
        double prob_w[64];
        for (int m = 0; m < 64; ++m) prob_w[m] = std::pow(cb, -static_cast<double>(m));

        double weights[32];
        int cand_v[32], cand_c[32];

        for (int step = 0; step < max_flips; ++step) {
            if (num_viol == 0) return true;
            if ((step & 4095) == 0 && Clock::now() >= deadline) return false;

            int l = viol_list[rng.next_int(num_viol)];
            const uint16_t* pts = &ps.line_pts[static_cast<size_t>(l) * line_sz];
            int free_cnt = 0;
            int free_v = -1, free_c = -1;
            int ncand = 0;
            double wsum = 0.0;

            for (int i = 0; i < line_sz; ++i) {
                int v = pts[i];
                int cv = col[v];
                for (int c = 0; c < K; ++c) {
                    if (c == cv) continue;
                    int m = make[v * K + c];
                    if (m == 0) {
                        free_cnt++;
                        if (rng.next_int(free_cnt) == 0) {
                            free_v = v;
                            free_c = c;
                        }
                    }
                    cand_v[ncand] = v;
                    cand_c[ncand] = c;
                    double w = (m < 64) ? prob_w[m] : prob_w[63];
                    weights[ncand] = w;
                    wsum += w;
                    ncand++;
                }
            }

            int chosen_v, chosen_c;
            if (free_cnt > 0) {
                chosen_v = free_v;
                chosen_c = free_c;
            } else {
                double r = (static_cast<double>(rng.next32()) / 4294967296.0) * wsum;
                double acc = 0.0;
                int pick = ncand - 1;
                for (int i = 0; i < ncand; ++i) {
                    acc += weights[i];
                    if (r < acc) {
                        pick = i;
                        break;
                    }
                }
                chosen_v = cand_v[pick];
                chosen_c = cand_c[pick];
            }
            apply_flip(chosen_v, chosen_c);
        }
        return num_viol == 0;
    }

    bool run_sa(Rng& rng, Clock::time_point deadline, double T_start, double T_end,
                int sweeps, int& best_viol, std::vector<uint8_t>& best_col) {
        if (num_viol < best_viol) {
            best_viol = num_viol;
            best_col = col;
        }
        if (num_viol == 0) return true;

        const double ratio = std::pow(T_end / T_start, 1.0 / std::max(1, sweeps - 1));
        double T = T_start;
        uint32_t exp_thresh[32];

        for (int sw = 0; sw < sweeps; ++sw) {
            if ((sw & 63) == 0 && Clock::now() >= deadline) return false;

            for (int d = 1; d < 32; ++d) {
                double p = std::exp(-static_cast<double>(d) / T);
                exp_thresh[d] = (p >= 1.0) ? std::numeric_limits<uint32_t>::max()
                                           : static_cast<uint32_t>(p * 4294967295.0);
            }

            for (int step = 0; step < N; ++step) {
                int v = rng.next_int(N);
                int c_old = col[v];
                int c_new = (K == 2) ? (1 - c_old) : ((c_old + 1 + static_cast<int>(rng.next32() & 1U)) % 3);
                int delta = make[v * K + c_new] - make[v * K + c_old];
                if (delta <= 0 || (delta < 32 && rng.next32() < exp_thresh[delta])) {
                    apply_flip(v, c_new);
                    if (num_viol < best_viol) {
                        best_viol = num_viol;
                        best_col = col;
                        if (num_viol == 0) return true;
                    }
                }
            }
            T *= ratio;
        }
        return num_viol == 0;
    }

    bool run_tabu(Rng& rng, Clock::time_point deadline, int max_steps,
                  int tenure_min, int tenure_max,
                  int& basin_best_viol, std::vector<uint8_t>& basin_best_col) {
        std::vector<int> tabu_until(static_cast<size_t>(N) * K, 0);
        std::vector<int> seen(N, 0);
        int seen_tag = 0;
        int steps_since_improve = 0;
        int steps_high = 0;

        for (int step = 1; step <= max_steps; ++step) {
            if (num_viol == 0) return true;
            if ((step & 4095) == 0 && Clock::now() >= deadline) return false;

            seen_tag++;
            int best_v = -1, best_c = -1, best_d = 1e9, best_cnt = 0;
            int any_v = -1, any_c = -1, any_d = 1e9, any_cnt = 0;

            int scan_count = (num_viol <= 40) ? num_viol : 20;
            bool scan_all = (num_viol <= 40);

            for (int si = 0; si < scan_count; ++si) {
                int l = scan_all ? viol_list[si] : viol_list[rng.next_int(num_viol)];
                const uint16_t* pts = &ps.line_pts[static_cast<size_t>(l) * line_sz];
                for (int i = 0; i < line_sz; ++i) {
                    int v = pts[i];
                    if (seen[v] == seen_tag) continue;
                    seen[v] = seen_tag;
                    int cv = col[v];
                    int brk = make[v * K + cv];
                    for (int c = 0; c < K; ++c) {
                        if (c == cv) continue;
                        int d = make[v * K + c] - brk;
                        if (num_viol + d == 0) {
                            apply_flip(v, c);
                            basin_best_viol = 0;
                            basin_best_col = col;
                            return true;
                        }
                        bool allowed = (tabu_until[v * K + c] <= step) || (num_viol + d < basin_best_viol);
                        if (allowed) {
                            if (d < best_d) {
                                best_d = d;
                                best_v = v;
                                best_c = c;
                                best_cnt = 1;
                            } else if (d == best_d) {
                                best_cnt++;
                                if (rng.next_int(best_cnt) == 0) {
                                    best_v = v;
                                    best_c = c;
                                }
                            }
                        }
                        if (d < any_d) {
                            any_d = d;
                            any_v = v;
                            any_c = c;
                            any_cnt = 1;
                        } else if (d == any_d) {
                            any_cnt++;
                            if (rng.next_int(any_cnt) == 0) {
                                any_v = v;
                                any_c = c;
                            }
                        }
                    }
                }
            }

            int chosen_v = (best_v != -1) ? best_v : any_v;
            int chosen_c = (best_v != -1) ? best_c : any_c;
            int old_c = col[chosen_v];
            apply_flip(chosen_v, chosen_c);

            int ten = tenure_min + rng.next_int(tenure_max - tenure_min + 1);
            tabu_until[chosen_v * K + old_c] = step + ten;

            if (num_viol < basin_best_viol) {
                basin_best_viol = num_viol;
                basin_best_col = col;
                steps_since_improve = 0;
                if (num_viol == 0) return true;
            } else {
                steps_since_improve++;
            }

            if (num_viol > basin_best_viol + 25) {
                steps_high++;
                if (steps_high >= 15000) {
                    col = basin_best_col;
                    init_state();
                    for (int k = 0; k < 2 && num_viol > 0; ++k) {
                        int l = viol_list[rng.next_int(num_viol)];
                        int v = ps.line_pts[static_cast<size_t>(l) * line_sz + rng.next_int(line_sz)];
                        int nc = (K == 2) ? (1 - col[v]) : ((col[v] + 1 + static_cast<int>(rng.next32() & 1U)) % 3);
                        apply_flip(v, nc);
                    }
                    std::fill(tabu_until.begin(), tabu_until.end(), 0);
                    steps_high = 0;
                }
            } else {
                steps_high = 0;
            }

            if (steps_since_improve >= 80000) {
                col = basin_best_col;
                init_state();
                for (int k = 0; k < 3 && num_viol > 0; ++k) {
                    int l = viol_list[rng.next_int(num_viol)];
                    int v = ps.line_pts[static_cast<size_t>(l) * line_sz + rng.next_int(line_sz)];
                    int nc = (K == 2) ? (1 - col[v]) : ((col[v] + 1 + static_cast<int>(rng.next32() & 1U)) % 3);
                    apply_flip(v, nc);
                }
                std::fill(tabu_until.begin(), tabu_until.end(), 0);
                steps_since_improve = 0;
            }
        }
        return num_viol == 0;
    }

    bool solve(Clock::time_point deadline, uint64_t seed) {
        Rng rng(seed);

        // Phase 1: fast ProbSAT warm-up (solves easy/medium cases in milliseconds to seconds)
        {
            double cb = (K == 2) ? 2.3 : 2.1;
            auto ps_deadline = std::min(deadline, Clock::now() + std::chrono::seconds(4));
            for (int restart = 0; restart < 50 && Clock::now() < ps_deadline; ++restart) {
                random_init(rng);
                if (run_probsat(rng, ps_deadline, cb, 400000)) return true;
            }
        }

        // Phase 2: Simulated Annealing + Focused Tabu Search (with reheating and varied schedules)
        const int sweep_schedule[4] = {15000, 30000, 50000, 80000};
        const int ten_min_sched[3] = {6, 10, 14};
        const int ten_max_sched[3] = {14, 22, 30};

        int restart = 0;
        while (Clock::now() < deadline) {
            random_init(rng);
            int best_viol = num_viol;
            std::vector<uint8_t> best_col = col;

            int sweeps = sweep_schedule[restart % 4];
            if (run_sa(rng, deadline, 2.0, 0.16, sweeps, best_viol, best_col)) return true;
            if (Clock::now() >= deadline) break;

            // Focused Tabu polish from best SA state
            col = best_col;
            init_state();
            int tabu_steps = (best_viol <= 10) ? 1000000 : 350000;
            if (run_tabu(rng, deadline, tabu_steps,
                         ten_min_sched[restart % 3], ten_max_sched[restart % 3],
                         best_viol, best_col)) {
                return true;
            }

            // If we reached a low-violation basin, run up to 3 reheating SA + Tabu cycles
            for (int reheat = 0; reheat < 3 && best_viol <= 15 && Clock::now() < deadline; ++reheat) {
                col = best_col;
                init_state();
                if (run_sa(rng, deadline, 0.55, 0.16, 8000, best_viol, best_col)) return true;
                if (Clock::now() >= deadline) break;
                col = best_col;
                init_state();
                if (run_tabu(rng, deadline, 600000,
                             ten_min_sched[(restart + reheat + 1) % 3],
                             ten_max_sched[(restart + reheat + 1) % 3],
                             best_viol, best_col)) {
                    return true;
                }
            }
            restart++;
        }
        return false;
    }
};

struct CaseSummary {
    std::string name;
    int q = 0, n = 0, K = 0;
    int N = 0, L = 0;
    bool found = false;
    bool verified = false;
    bool corrupted_rejected = false;
    bool one_colour_rejected = false;
    int64_t corrupted_mono = -1;
    int64_t one_colour_mono = -1;
    double solve_sec = 0.0;
};

int main() {
    auto global_start = Clock::now();
    // Reserve generous safety margin within the 9-minute (540 s) limit
    auto global_deadline = global_start + std::chrono::seconds(460);

    struct Spec {
        const char* name;
        int q, n, K;
        int max_sec;
        bool check_one_colour;
        uint64_t seed;
    };

    // Order from fastest to tightest so PG(5,4) receives the bulk of the budget
    const Spec specs[4] = {
        {"PG(4,9)", 9, 5, 2, 30,  true,  0x99450001ULL},
        {"PG(4,8)", 8, 5, 2, 45,  true,  0x88450002ULL},
        {"PG(4,7)", 7, 5, 2, 90,  true,  0x77450003ULL},
        {"PG(5,4)", 4, 6, 3, 460, false, 0x44560004ULL},
    };

    std::vector<CaseSummary> summaries;
    bool all_controls_rejected = true;
    bool any_verification_mismatch = false;

    for (const auto& sp : specs) {
        CaseSummary cs;
        cs.name = sp.name;
        cs.q = sp.q;
        cs.n = sp.n;
        cs.K = sp.K;

        std::cerr << "[*] Building " << sp.name << " (q=" << sp.q << ", n=" << sp.n << ", K=" << sp.K << ")...\n";
        ProjectiveSpace ps(sp.q, sp.n);
        cs.N = ps.N;
        cs.L = ps.L;

        // Shifted-value negative control / trivial lower bound: 1-colouring must be rejected
        if (sp.check_one_colour) {
            std::vector<uint8_t> one_col(ps.N, 0);
            auto v1 = check_colouring(ps, one_col, 1);
            cs.one_colour_rejected = (!v1.valid) && v1.methods_agree && (v1.mono_rref == ps.L);
            cs.one_colour_mono = v1.mono_rref;
            if (!cs.one_colour_rejected) all_controls_rejected = false;
            std::cerr << "    1-colour control: valid=" << v1.valid
                      << " mono_rref=" << v1.mono_rref << " mono_pairs=" << v1.mono_pairs << "\n";
        }

        // Search for a valid K-colouring
        auto t0 = Clock::now();
        auto case_deadline = std::min(global_deadline, t0 + std::chrono::seconds(sp.max_sec));
        LocalSearchSolver solver(ps, sp.K);
        cs.found = solver.solve(case_deadline, sp.seed);
        cs.solve_sec = elapsed_sec(t0);

        if (cs.found) {
            auto vr = check_colouring(ps, solver.col, sp.K);
            cs.verified = vr.valid && vr.methods_agree;
            if (!cs.verified) any_verification_mismatch = true;
            std::cerr << "    Found in " << std::fixed << std::setprecision(2) << cs.solve_sec
                      << "s; verified=" << cs.verified
                      << " (lines=" << vr.lines_rref
                      << ", mono_rref=" << vr.mono_rref
                      << ", mono_pairs=" << vr.mono_pairs << ")\n";

            // Corrupted-colouring negative control: force all points of line 0 to colour 0
            std::vector<uint8_t> bad_col = solver.col;
            for (int i = 0; i < ps.line_sz; ++i) {
                bad_col[ps.line_pts[i]] = 0;
            }
            auto vb = check_colouring(ps, bad_col, sp.K);
            cs.corrupted_rejected = (!vb.valid) && vb.methods_agree && (vb.mono_rref >= 1);
            cs.corrupted_mono = vb.mono_rref;
            if (!cs.corrupted_rejected) all_controls_rejected = false;
            std::cerr << "    Corrupted control: valid=" << vb.valid
                      << " mono_rref=" << vb.mono_rref << " mono_pairs=" << vb.mono_pairs << "\n";
        } else {
            std::cerr << "    Not found within " << std::fixed << std::setprecision(2) << cs.solve_sec
                      << "s (best remaining violations in last run=" << solver.num_viol << ")\n";
            // Still run a corrupted-colouring negative control on an all-zero colouring
            std::vector<uint8_t> bad_col(ps.N, 0);
            auto vb = check_colouring(ps, bad_col, sp.K);
            cs.corrupted_rejected = (!vb.valid) && vb.methods_agree && (vb.mono_rref == ps.L);
            cs.corrupted_mono = vb.mono_rref;
            if (!cs.corrupted_rejected) all_controls_rejected = false;
        }

        summaries.push_back(cs);
    }

    // Build checked / not_checked / numbers strings
    std::vector<std::string> checked_items;
    std::vector<std::string> not_checked_items;
    std::ostringstream nums;
    nums << std::fixed << std::setprecision(2);

    bool all_four_verified = true;
    for (size_t i = 0; i < summaries.size(); ++i) {
        const auto& cs = summaries[i];
        if (i > 0) nums << "; ";
        nums << cs.name << "(N=" << cs.N << ",L=" << cs.L << ",K=" << cs.K
             << ",found=" << (cs.found ? 1 : 0)
             << ",verified=" << (cs.verified ? 1 : 0)
             << ",ctrl_mono=" << cs.corrupted_mono
             << ",t=" << cs.solve_sec << "s)";

        if (cs.q == 4 && cs.n == 6) {
            if (cs.verified) {
                checked_items.push_back("chi_4(6)<=3");
            } else {
                all_four_verified = false;
                not_checked_items.push_back("chi_4(6)<=3 (not found within time limit)");
            }
            not_checked_items.push_back("chi_4(6)>=3 (lower bound cited from Cassetta 1998)");
        } else {
            std::string eq = "chi_" + std::to_string(cs.q) + "(5)";
            if (cs.verified && cs.one_colour_rejected) {
                checked_items.push_back(eq + "=2");
            } else if (cs.one_colour_rejected) {
                all_four_verified = false;
                checked_items.push_back(eq + ">=2");
                not_checked_items.push_back(eq + "<=2 (not found within time limit)");
            } else {
                all_four_verified = false;
                not_checked_items.push_back(eq + "=2");
            }
        }
    }
    nums << "; total_t=" << elapsed_sec(global_start) << "s";

    auto join_vec = [](const std::vector<std::string>& v) {
        std::string s;
        for (size_t i = 0; i < v.size(); ++i) {
            if (i > 0) s += ", ";
            s += v[i];
        }
        return s;
    };

    // Since chi_4(6) >= 3 is cited from Cassetta (1998) and not re-proved computationally,
    // even when all four colourings are found and verified, only the upper bound of chi_4(6)=3 is checked -> PART.
    std::string result_str = "PART";
    if (any_verification_mismatch || !all_controls_rejected) {
        result_str = "FAILS";
    }
    (void)all_four_verified;

    std::string control_str = all_controls_rejected ? "REJECTED" : "ACCEPTED";

    std::cout << "{\"result\": \"" << result_str
              << "\", \"checked\": \"" << join_vec(checked_items)
              << "\", \"not_checked\": \"" << join_vec(not_checked_items)
              << "\", \"control\": \"" << control_str
              << "\", \"numbers\": \"" << nums.str() << "\"}\n";
    return 0;
}
