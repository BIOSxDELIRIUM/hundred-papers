#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {

__extension__ using i128 = __int128;

constexpr int ALPHA = 5;
constexpr int MAX_H = 12;
constexpr int64_t M_BUDGET = 1000000000LL;
constexpr int64_t LAMBDA_NUM = 3537LL;
constexpr int64_t RHO_NUM = 707LL;
constexpr int64_t SWEEP_DIV = 35345LL;

struct BigUInt {
    static constexpr uint32_t BASE = 1000000000U;
    std::vector<uint32_t> d;

    explicit BigUInt(uint64_t v = 0) {
        while (v > 0) {
            d.push_back(static_cast<uint32_t>(v % BASE));
            v /= BASE;
        }
    }

    void mul_u64(uint64_t m) {
        if (m == 0 || d.empty()) {
            d.clear();
            return;
        }
        uint64_t carry = 0;
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t cur = static_cast<uint64_t>(d[i]) * m + carry;
            d[i] = static_cast<uint32_t>(cur % BASE);
            carry = cur / BASE;
        }
        while (carry > 0) {
            d.push_back(static_cast<uint32_t>(carry % BASE));
            carry /= BASE;
        }
    }

    static BigUInt pow_u64(uint64_t base, int exp) {
        BigUInt r(1);
        for (int i = 0; i < exp; ++i) r.mul_u64(base);
        return r;
    }

    static int cmp(const BigUInt& a, const BigUInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (size_t i = a.d.size(); i-- > 0;) {
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        }
        return 0;
    }
};

std::string normalize_word(const std::string& w) {
    int mp[ALPHA] = {-1, -1, -1, -1, -1};
    int nxt = 0;
    std::string out;
    out.reserve(w.size());
    for (char ch : w) {
        int c = ch - '0';
        assert(c >= 0 && c < ALPHA);
        if (mp[c] == -1) mp[c] = nxt++;
        out.push_back(static_cast<char>('0' + mp[c]));
    }
    return out;
}

void gen_norm_words(int len, int max_used, std::string& cur, std::vector<std::string>& out) {
    if (static_cast<int>(cur.size()) == len) {
        out.push_back(cur);
        return;
    }
    int limit = std::min(ALPHA, max_used + 1);
    for (int c = 0; c < limit; ++c) {
        cur.push_back(static_cast<char>('0' + c));
        gen_norm_words(len, std::max(max_used, c + 1), cur, out);
        cur.pop_back();
    }
}

void gen_interleavings(const std::string& u, int i, int j, std::string& cur, std::vector<std::string>& out) {
    int k = static_cast<int>(u.size());
    if (i == k && j == k) {
        out.push_back(cur);
        return;
    }
    if (i < k) {
        cur.push_back(u[i]);
        gen_interleavings(u, i + 1, j, cur, out);
        cur.pop_back();
    }
    if (j < k) {
        cur.push_back(u[j]);
        gen_interleavings(u, i, j + 1, cur, out);
        cur.pop_back();
    }
}

std::vector<std::string> generate_minimal_patterns() {
    std::vector<std::string> min_patterns;
    std::unordered_set<std::string> min_set;

    for (int k = 1; k <= 6; ++k) {
        std::vector<std::string> roots;
        std::string cur;
        gen_norm_words(k, 0, cur, roots);

        std::vector<std::string> candidates;
        for (const auto& u : roots) {
            std::string w;
            w.reserve(2 * k);
            w.push_back(u[0]);
            gen_interleavings(u, 1, 0, w, candidates);
        }
        std::sort(candidates.begin(), candidates.end());
        candidates.erase(std::unique(candidates.begin(), candidates.end()), candidates.end());

        for (const auto& w : candidates) {
            assert(w == normalize_word(w));
            bool has_shorter = false;
            int n = static_cast<int>(w.size());
            for (int len = 2; len < n && !has_shorter; len += 2) {
                for (int pos = 0; pos + len <= n; ++pos) {
                    if (min_set.count(normalize_word(w.substr(pos, len)))) {
                        has_shorter = true;
                        break;
                    }
                }
            }
            if (!has_shorter) {
                min_set.insert(w);
                min_patterns.push_back(w);
            }
        }
    }
    return min_patterns;
}

struct Automaton {
    int S = 0;       // number of nonsink states
    int SINK = 0;    // index of sink state (== S)
    int N = 0;       // total states (== S + 1)
    std::vector<std::string> state_str;
    std::unordered_map<std::string, int> state_id;
    std::vector<std::array<int, ALPHA>> next_state;
    std::vector<std::array<std::array<int, ALPHA>, ALPHA>> perm;
};

Automaton build_automaton(const std::vector<std::string>& min_patterns) {
    std::unordered_set<std::string> pat_set(min_patterns.begin(), min_patterns.end());
    std::set<std::string> pref_set;
    pref_set.insert("");
    for (const auto& p : min_patterns) {
        for (size_t len = 0; len < p.size(); ++len) {
            pref_set.insert(p.substr(0, len));
        }
    }

    Automaton aut;
    aut.state_str.assign(pref_set.begin(), pref_set.end());
    assert(!aut.state_str.empty() && aut.state_str[0].empty());
    aut.S = static_cast<int>(aut.state_str.size());
    aut.SINK = aut.S;
    aut.N = aut.S + 1;
    for (int i = 0; i < aut.S; ++i) {
        aut.state_id[aut.state_str[i]] = i;
    }

    aut.next_state.resize(aut.N);
    aut.perm.resize(aut.N);

    const std::array<int, ALPHA> id_perm = {0, 1, 2, 3, 4};

    for (int s = 0; s < aut.S; ++s) {
        for (int a = 0; a < ALPHA; ++a) {
            std::string w = aut.state_str[s] + static_cast<char>('0' + a);
            bool hit = false;
            for (size_t pos = 0; pos < w.size(); ++pos) {
                if (pat_set.count(normalize_word(w.substr(pos)))) {
                    hit = true;
                    break;
                }
            }
            if (hit) {
                aut.next_state[s][a] = aut.SINK;
                aut.perm[s][a] = id_perm;
            } else {
                bool found = false;
                for (size_t pos = 0; pos <= w.size(); ++pos) {
                    std::string u = w.substr(pos);
                    std::string nu = normalize_word(u);
                    auto it = aut.state_id.find(nu);
                    if (it != aut.state_id.end()) {
                        aut.next_state[s][a] = it->second;
                        std::array<int, ALPHA> mp = {-1, -1, -1, -1, -1};
                        int nxt = 0;
                        for (char ch : u) {
                            int c = ch - '0';
                            if (mp[c] == -1) mp[c] = nxt++;
                        }
                        for (int c = 0; c < ALPHA; ++c) {
                            if (mp[c] == -1) mp[c] = nxt++;
                        }
                        aut.perm[s][a] = mp;
                        found = true;
                        break;
                    }
                }
                assert(found);
            }
        }
    }

    for (int a = 0; a < ALPHA; ++a) {
        aut.next_state[aut.SINK][a] = aut.SINK;
        aut.perm[aut.SINK][a] = id_perm;
    }

    return aut;
}

bool verify_automaton_patterns(const Automaton& aut, const std::vector<std::string>& min_patterns) {
    for (const auto& p : min_patterns) {
        int cur_s = 0;
        std::array<int, ALPHA> name = {0, 1, 2, 3, 4};
        for (size_t i = 0; i < p.size(); ++i) {
            int orig = p[i] - '0';
            int a = name[orig];
            int ns = aut.next_state[cur_s][a];
            if (i + 1 < p.size()) {
                if (ns == aut.SINK) return false;
            } else {
                if (ns != aut.SINK) return false;
            }
            const auto& pr = aut.perm[cur_s][a];
            for (int c = 0; c < ALPHA; ++c) name[c] = pr[name[c]];
            cur_s = ns;
        }
    }
    return true;
}

struct Table {
    std::vector<int64_t> v;
    std::vector<std::array<int64_t, 5>> f1;
    std::vector<std::array<int64_t, 25>> f2;
    std::vector<std::array<int64_t, 125>> f3;
    std::vector<std::array<int64_t, 625>> f4;
    std::vector<std::array<int64_t, 3125>> f5;
    std::array<std::vector<std::array<int64_t, 625>>, MAX_H + 1> fh;

    explicit Table(int N)
        : v(N, 0),
          f1(N, std::array<int64_t, 5>{}),
          f2(N, std::array<int64_t, 25>{}),
          f3(N, std::array<int64_t, 125>{}),
          f4(N, std::array<int64_t, 625>{}),
          f5(N, std::array<int64_t, 3125>{}) {
        for (int h = 6; h <= MAX_H; ++h) {
            fh[h].assign(N, std::array<int64_t, 625>{});
        }
    }
};

inline int64_t floor_div_128(i128 num, int64_t den) {
    assert(den > 0);
    i128 q = num / den;
    if (num < 0 && num % den != 0) q -= 1;
    return static_cast<int64_t>(q);
}

inline int64_t scale_update(int64_t R) {
    if (R >= 0 && R <= (std::numeric_limits<int64_t>::max() / 50)) {
        return (50 * R) / SWEEP_DIV + 100;
    }
    return floor_div_128(static_cast<i128>(50) * R, SWEEP_DIV) + 100;
}

Table compute_table(const Automaton& aut) {
    Table tab(aut.N);
    for (int s = 0; s < aut.S; ++s) tab.v[s] = M_BUDGET;
    tab.v[aut.SINK] = 0;

    std::vector<int64_t> B(aut.S, 0);
    auto do_normalize = [&]() {
        for (int s = 0; s < aut.S; ++s) {
            int64_t sum_v = 0;
            int64_t sum_h1 = 0;
            for (int a = 0; a < ALPHA; ++a) {
                int sa = aut.next_state[s][a];
                sum_v += tab.v[sa];
                sum_h1 += tab.f1[sa][aut.perm[s][a][a]];
            }
            B[s] = 2 * sum_v - sum_h1;
        }
        int64_t B0 = B[0];
        assert(B0 > 0);
        for (int s = 0; s < aut.S; ++s) {
            tab.v[s] = floor_div_128(static_cast<i128>(M_BUDGET) * B[s], B0);
        }
        tab.v[aut.SINK] = 0;
    };

    for (int iter = 0; iter < 50; ++iter) {
        do_normalize();
    }

    std::vector<std::array<int64_t, 125>> max_prev(aut.N, std::array<int64_t, 125>{});
    std::vector<std::array<int64_t, 625>> new_f12(aut.N, std::array<int64_t, 625>{});

    for (int sweep = 0; sweep < 220; ++sweep) {
        // Height 1
        for (int s = 0; s < aut.S; ++s) {
            for (int c0 = 0; c0 < 5; ++c0) {
                int64_t R = 0;
                for (int a = 0; a < 5; ++a) {
                    int sa = aut.next_state[s][a];
                    const auto& pa = aut.perm[s][a];
                    int64_t coeff = (a == c0) ? 50 : 100;
                    R += coeff * tab.f2[sa][pa[c0] * 5 + pa[a]];
                }
                int sb = aut.next_state[s][c0];
                R += 400 * tab.v[sb];
                tab.f1[s][c0] = scale_update(R);
            }
        }

        // Height 2
        for (int s = 0; s < aut.S; ++s) {
            for (int c0 = 0; c0 < 5; ++c0) {
                int sb = aut.next_state[s][c0];
                const auto& pb = aut.perm[s][c0];
                for (int c1 = 0; c1 < 5; ++c1) {
                    int64_t R = 0;
                    for (int a = 0; a < 5; ++a) {
                        int sa = aut.next_state[s][a];
                        const auto& pa = aut.perm[s][a];
                        int64_t coeff = (a == c1) ? 50 : 100;
                        R += coeff * tab.f3[sa][(pa[c0] * 5 + pa[c1]) * 5 + pa[a]];
                    }
                    int64_t r = (c1 == c0) ? 800 : 400;
                    R += r * tab.f1[sb][pb[c1]];
                    tab.f2[s][c0 * 5 + c1] = scale_update(R);
                }
            }
        }

        // Height 3
        for (int s = 0; s < aut.S; ++s) {
            for (int c0 = 0; c0 < 5; ++c0) {
                int sb = aut.next_state[s][c0];
                const auto& pb = aut.perm[s][c0];
                for (int c1 = 0; c1 < 5; ++c1) {
                    int64_t r = (c1 == c0) ? 800 : 400;
                    int pb1 = pb[c1] * 5;
                    for (int c2 = 0; c2 < 5; ++c2) {
                        int64_t R = 0;
                        for (int a = 0; a < 5; ++a) {
                            int sa = aut.next_state[s][a];
                            const auto& pa = aut.perm[s][a];
                            int64_t coeff = (a == c2) ? 50 : 100;
                            R += coeff * tab.f4[sa][((pa[c0] * 5 + pa[c1]) * 5 + pa[c2]) * 5 + pa[a]];
                        }
                        R += r * tab.f2[sb][pb1 + pb[c2]];
                        tab.f3[s][(c0 * 5 + c1) * 5 + c2] = scale_update(R);
                    }
                }
            }
        }

        // Height 4
        for (int s = 0; s < aut.S; ++s) {
            for (int c0 = 0; c0 < 5; ++c0) {
                int sb = aut.next_state[s][c0];
                const auto& pb = aut.perm[s][c0];
                for (int c1 = 0; c1 < 5; ++c1) {
                    int64_t r = (c1 == c0) ? 800 : 400;
                    for (int c2 = 0; c2 < 5; ++c2) {
                        int pb12 = (pb[c1] * 5 + pb[c2]) * 5;
                        for (int c3 = 0; c3 < 5; ++c3) {
                            int64_t R = 0;
                            for (int a = 0; a < 5; ++a) {
                                int sa = aut.next_state[s][a];
                                const auto& pa = aut.perm[s][a];
                                int64_t coeff = (a == c3) ? 50 : 100;
                                int idx5 = (((pa[c0] * 5 + pa[c1]) * 5 + pa[c2]) * 5 + pa[c3]) * 5 + pa[a];
                                R += coeff * tab.f5[sa][idx5];
                            }
                            R += r * tab.f3[sb][pb12 + pb[c3]];
                            tab.f4[s][((c0 * 5 + c1) * 5 + c2) * 5 + c3] = scale_update(R);
                        }
                    }
                }
            }
        }

        // Height 5
        for (int s = 0; s < aut.S; ++s) {
            int64_t* dst = tab.f5[s].data();
            for (int c0 = 0; c0 < 5; ++c0) {
                int sb = aut.next_state[s][c0];
                const auto& pb = aut.perm[s][c0];
                const int64_t* f4_sb = tab.f4[sb].data();
                for (int c1 = 0; c1 < 5; ++c1) {
                    int64_t r = (c1 == c0) ? 800 : 400;
                    for (int c2 = 0; c2 < 5; ++c2) {
                        int64_t hp[5];
                        int64_t sum100 = 0;
                        for (int a = 0; a < 5; ++a) {
                            int sa = aut.next_state[s][a];
                            const auto& pa = aut.perm[s][a];
                            int idx6 = ((pa[c0] * 5 + pa[c1]) * 5 + pa[c2]) * 5 + pa[a];
                            hp[a] = tab.fh[6][sa][idx6];
                            sum100 += hp[a];
                        }
                        sum100 *= 100;
                        int64_t push_term[5];
                        for (int c4 = 0; c4 < 5; ++c4) push_term[c4] = sum100 - 50 * hp[c4];
                        int pb12_base = (pb[c1] * 5 + pb[c2]) * 25;
                        int out_base = ((c0 * 5 + c1) * 5 + c2) * 25;
                        for (int c3 = 0; c3 < 5; ++c3) {
                            const int64_t* f4_row = f4_sb + pb12_base + pb[c3] * 5;
                            int64_t* out_row = dst + out_base + c3 * 5;
                            for (int c4 = 0; c4 < 5; ++c4) {
                                int64_t R = push_term[c4] + r * f4_row[pb[c4]];
                                out_row[c4] = scale_update(R);
                            }
                        }
                    }
                }
            }
        }

        // Heights 6 .. 12
        for (int h = 6; h <= MAX_H; ++h) {
            if (h == 6) {
                for (int s = 0; s < aut.S; ++s) {
                    const int64_t* src = tab.f5[s].data();
                    int64_t* dst = max_prev[s].data();
                    for (int c01 = 0; c01 < 25; ++c01) {
                        const int64_t* base = src + c01 * 125;
                        int64_t best[5];
                        for (int cl = 0; cl < 5; ++cl) best[cl] = base[cl];
                        for (int xy = 1; xy < 25; ++xy) {
                            const int64_t* row = base + xy * 5;
                            for (int cl = 0; cl < 5; ++cl) {
                                if (row[cl] > best[cl]) best[cl] = row[cl];
                            }
                        }
                        for (int cl = 0; cl < 5; ++cl) dst[c01 * 5 + cl] = best[cl];
                    }
                }
            } else if (h < 12) {
                for (int s = 0; s < aut.S; ++s) {
                    const int64_t* src = tab.fh[h - 1][s].data();
                    int64_t* dst = max_prev[s].data();
                    for (int c01 = 0; c01 < 25; ++c01) {
                        const int64_t* base = src + c01 * 25;
                        int64_t best[5];
                        for (int cl = 0; cl < 5; ++cl) best[cl] = base[cl];
                        for (int x = 1; x < 5; ++x) {
                            const int64_t* row = base + x * 5;
                            for (int cl = 0; cl < 5; ++cl) {
                                if (row[cl] > best[cl]) best[cl] = row[cl];
                            }
                        }
                        for (int cl = 0; cl < 5; ++cl) dst[c01 * 5 + cl] = best[cl];
                    }
                }
            } else {
                for (int s = 0; s < aut.S; ++s) {
                    const int64_t* s11 = tab.fh[11][s].data();
                    const int64_t* s12 = tab.fh[12][s].data();
                    int64_t* dst = max_prev[s].data();
                    for (int c01 = 0; c01 < 25; ++c01) {
                        const int64_t* b11 = s11 + c01 * 25;
                        const int64_t* b12 = s12 + c01 * 25;
                        int64_t best[5];
                        for (int cl = 0; cl < 5; ++cl) best[cl] = std::max(b11[cl], b12[cl]);
                        for (int x = 1; x < 5; ++x) {
                            const int64_t* r11 = b11 + x * 5;
                            const int64_t* r12 = b12 + x * 5;
                            for (int cl = 0; cl < 5; ++cl) {
                                if (r11[cl] > best[cl]) best[cl] = r11[cl];
                                if (r12[cl] > best[cl]) best[cl] = r12[cl];
                            }
                        }
                        for (int cl = 0; cl < 5; ++cl) dst[c01 * 5 + cl] = best[cl];
                    }
                }
            }

            int h_push = (h < MAX_H) ? (h + 1) : MAX_H;
            auto& target = (h < MAX_H) ? tab.fh[h] : new_f12;
            for (int s = 0; s < aut.S; ++s) {
                int64_t* dst = target[s].data();
                for (int c0 = 0; c0 < 5; ++c0) {
                    int sb = aut.next_state[s][c0];
                    const auto& pb = aut.perm[s][c0];
                    const int64_t* mp_sb = max_prev[sb].data();
                    for (int c1 = 0; c1 < 5; ++c1) {
                        int64_t r = (c1 == c0) ? 800 : 400;
                        for (int c2 = 0; c2 < 5; ++c2) {
                            int64_t hp[5];
                            int64_t sum100 = 0;
                            for (int a = 0; a < 5; ++a) {
                                int sa = aut.next_state[s][a];
                                const auto& pa = aut.perm[s][a];
                                int idx = ((pa[c0] * 5 + pa[c1]) * 5 + pa[c2]) * 5 + pa[a];
                                hp[a] = tab.fh[h_push][sa][idx];
                                sum100 += hp[a];
                            }
                            sum100 *= 100;
                            int pb12 = (pb[c1] * 5 + pb[c2]) * 5;
                            int out_base = ((c0 * 5 + c1) * 5 + c2) * 5;
                            for (int cl = 0; cl < 5; ++cl) {
                                int64_t R = (sum100 - 50 * hp[cl]) + r * mp_sb[pb12 + pb[cl]];
                                dst[out_base + cl] = scale_update(R);
                            }
                        }
                    }
                }
            }
            if (h == MAX_H) {
                for (int s = 0; s < aut.S; ++s) tab.fh[12][s] = new_f12[s];
            }
        }

        do_normalize();
    }

    return tab;
}

struct VerifyResult {
    bool ok = true;
    std::string fail_reason;
    int64_t outer_checked = 0;
    int64_t inner_checked = 0;
    int64_t min_outer_slack = std::numeric_limits<int64_t>::max();
    int64_t min_inner_slack = std::numeric_limits<int64_t>::max();
    int64_t max_entry = 0;
    int tight_s = -1;
    int tight_h = -1;
    int tight_idx = -1;
};

// Independent direct verifier: enumerates every push and every u in D^-(d) directly
// with exact 128-bit integer arithmetic, using zero precomputation shortcuts.
VerifyResult verify_certificate(
    const Automaton& aut,
    const Table& tab,
    int64_t lambda_num,
    int64_t rho_num
) {
    VerifyResult res;
    auto record_fail = [&](const std::string& msg) {
        if (res.ok) res.fail_reason = msg;
        res.ok = false;
    };

    // 1. Automaton bijection & sink checks
    for (int s = 0; s < aut.N; ++s) {
        for (int a = 0; a < ALPHA; ++a) {
            if (aut.next_state[s][a] < 0 || aut.next_state[s][a] >= aut.N) {
                record_fail("invalid next_state");
            }
            int mask = 0;
            for (int c = 0; c < ALPHA; ++c) {
                int v = aut.perm[s][a][c];
                if (v < 0 || v >= ALPHA) {
                    record_fail("perm out of range");
                } else {
                    mask |= (1 << v);
                }
            }
            if (mask != 0x1F) record_fail("perm not a bijection");
        }
    }
    for (int a = 0; a < ALPHA; ++a) {
        if (aut.next_state[aut.SINK][a] != aut.SINK) record_fail("sink does not loop");
    }

    // 2. Budget bounds
    int64_t v0 = tab.v[0];
    if (v0 <= 0) record_fail("v[s_0] <= 0");
    if (tab.v[aut.SINK] != 0) record_fail("v[sink] != 0");
    for (int s = 0; s < aut.N; ++s) {
        if (tab.v[s] < 0 || tab.v[s] > v0) {
            record_fail("v[s] out of [0, v[s_0]]");
        }
        res.max_entry = std::max(res.max_entry, tab.v[s]);
    }

    // 3. Outer inequality (2) for all states including sink
    for (int s = 0; s < aut.N; ++s) {
        i128 sum_v = 0;
        i128 sum_h1 = 0;
        for (int a = 0; a < ALPHA; ++a) {
            int sa = aut.next_state[s][a];
            sum_v += tab.v[sa];
            sum_h1 += tab.f1[sa][aut.perm[s][a][a]];
        }
        i128 lhs = static_cast<i128>(lambda_num) * tab.v[s] + static_cast<i128>(500) * sum_h1;
        i128 rhs = static_cast<i128>(1000) * sum_v;
        i128 slack128 = rhs - lhs;
        if (slack128 < 0) {
            record_fail("outer inequality (2) failed at state " + std::to_string(s));
        }
        if (s == aut.SINK && slack128 != 0) {
            record_fail("outer inequality (2) not exact at sink");
        }
        if (s < aut.S) {
            res.outer_checked++;
            int64_t slack = static_cast<int64_t>(slack128);
            if (slack < res.min_outer_slack) res.min_outer_slack = slack;
        }
    }

    // 4. Inner inequality (3) for all states (including sink) and all 8,280 descriptors
    auto check_inner = [&](int s, int h, int idx, int64_t fval, i128 R) {
        if (fval < 0) record_fail("negative f_s(d)");
        if (s == aut.SINK && fval != 0) record_fail("nonzero f_sink(d)");
        if (fval > res.max_entry) res.max_entry = fval;
        i128 slack128 = static_cast<i128>(rho_num) * fval - R;
        if (slack128 < 0) {
            record_fail("inner inequality (3) failed at s=" + std::to_string(s) +
                        " h=" + std::to_string(h) + " idx=" + std::to_string(idx));
        }
        if (s == aut.SINK && slack128 != 0) {
            record_fail("inner inequality (3) not exact at sink");
        }
        if (s < aut.S) {
            res.inner_checked++;
            int64_t slack = static_cast<int64_t>(slack128);
            if (slack < res.min_inner_slack) {
                res.min_inner_slack = slack;
                res.tight_s = s;
                res.tight_h = h;
                res.tight_idx = idx;
            }
        }
    };

    for (int s = 0; s < aut.N; ++s) {
        // h = 1
        for (int c0 = 0; c0 < 5; ++c0) {
            i128 R = 0;
            for (int a = 0; a < 5; ++a) {
                int sa = aut.next_state[s][a];
                const auto& pa = aut.perm[s][a];
                int64_t p_a = (a == c0) ? 50 : 100;
                R += static_cast<i128>(p_a) * tab.f2[sa][pa[c0] * 5 + pa[a]];
            }
            int sb = aut.next_state[s][c0];
            R += static_cast<i128>(400) * tab.v[sb];
            check_inner(s, 1, c0, tab.f1[s][c0], R);
        }

        // h = 2
        for (int c0 = 0; c0 < 5; ++c0) {
            int sb = aut.next_state[s][c0];
            const auto& pb = aut.perm[s][c0];
            for (int c1 = 0; c1 < 5; ++c1) {
                i128 R = 0;
                for (int a = 0; a < 5; ++a) {
                    int sa = aut.next_state[s][a];
                    const auto& pa = aut.perm[s][a];
                    int64_t p_a = (a == c1) ? 50 : 100;
                    R += static_cast<i128>(p_a) * tab.f3[sa][(pa[c0] * 5 + pa[c1]) * 5 + pa[a]];
                }
                int64_t r = (c1 == c0) ? 800 : 400;
                R += static_cast<i128>(r) * tab.f1[sb][pb[c1]];
                int idx = c0 * 5 + c1;
                check_inner(s, 2, idx, tab.f2[s][idx], R);
            }
        }

        // h = 3
        for (int c0 = 0; c0 < 5; ++c0) {
            int sb = aut.next_state[s][c0];
            const auto& pb = aut.perm[s][c0];
            for (int c1 = 0; c1 < 5; ++c1) {
                int64_t r = (c1 == c0) ? 800 : 400;
                for (int c2 = 0; c2 < 5; ++c2) {
                    i128 R = 0;
                    for (int a = 0; a < 5; ++a) {
                        int sa = aut.next_state[s][a];
                        const auto& pa = aut.perm[s][a];
                        int64_t p_a = (a == c2) ? 50 : 100;
                        R += static_cast<i128>(p_a) *
                             tab.f4[sa][((pa[c0] * 5 + pa[c1]) * 5 + pa[c2]) * 5 + pa[a]];
                    }
                    R += static_cast<i128>(r) * tab.f2[sb][pb[c1] * 5 + pb[c2]];
                    int idx = (c0 * 5 + c1) * 5 + c2;
                    check_inner(s, 3, idx, tab.f3[s][idx], R);
                }
            }
        }

        // h = 4
        for (int c0 = 0; c0 < 5; ++c0) {
            int sb = aut.next_state[s][c0];
            const auto& pb = aut.perm[s][c0];
            for (int c1 = 0; c1 < 5; ++c1) {
                int64_t r = (c1 == c0) ? 800 : 400;
                for (int c2 = 0; c2 < 5; ++c2) {
                    for (int c3 = 0; c3 < 5; ++c3) {
                        i128 R = 0;
                        for (int a = 0; a < 5; ++a) {
                            int sa = aut.next_state[s][a];
                            const auto& pa = aut.perm[s][a];
                            int64_t p_a = (a == c3) ? 50 : 100;
                            int idx5 = (((pa[c0] * 5 + pa[c1]) * 5 + pa[c2]) * 5 + pa[c3]) * 5 + pa[a];
                            R += static_cast<i128>(p_a) * tab.f5[sa][idx5];
                        }
                        R += static_cast<i128>(r) * tab.f3[sb][(pb[c1] * 5 + pb[c2]) * 5 + pb[c3]];
                        int idx = ((c0 * 5 + c1) * 5 + c2) * 5 + c3;
                        check_inner(s, 4, idx, tab.f4[s][idx], R);
                    }
                }
            }
        }

        // h = 5
        for (int c0 = 0; c0 < 5; ++c0) {
            int sb = aut.next_state[s][c0];
            const auto& pb = aut.perm[s][c0];
            for (int c1 = 0; c1 < 5; ++c1) {
                int64_t r = (c1 == c0) ? 800 : 400;
                for (int c2 = 0; c2 < 5; ++c2) {
                    for (int c3 = 0; c3 < 5; ++c3) {
                        for (int c4 = 0; c4 < 5; ++c4) {
                            i128 R = 0;
                            for (int a = 0; a < 5; ++a) {
                                int sa = aut.next_state[s][a];
                                const auto& pa = aut.perm[s][a];
                                int64_t p_a = (a == c4) ? 50 : 100;
                                int idx6 = ((pa[c0] * 5 + pa[c1]) * 5 + pa[c2]) * 5 + pa[a];
                                R += static_cast<i128>(p_a) * tab.fh[6][sa][idx6];
                            }
                            int idx4 = ((pb[c1] * 5 + pb[c2]) * 5 + pb[c3]) * 5 + pb[c4];
                            R += static_cast<i128>(r) * tab.f4[sb][idx4];
                            int idx = (((c0 * 5 + c1) * 5 + c2) * 5 + c3) * 5 + c4;
                            check_inner(s, 5, idx, tab.f5[s][idx], R);
                        }
                    }
                }
            }
        }

        // h = 6 (direct 25-element enumeration of D^-(d))
        for (int c0 = 0; c0 < 5; ++c0) {
            int sb = aut.next_state[s][c0];
            const auto& pb = aut.perm[s][c0];
            for (int c1 = 0; c1 < 5; ++c1) {
                int64_t r = (c1 == c0) ? 800 : 400;
                for (int c2 = 0; c2 < 5; ++c2) {
                    for (int cl = 0; cl < 5; ++cl) {
                        i128 push_sum = 0;
                        for (int a = 0; a < 5; ++a) {
                            int sa = aut.next_state[s][a];
                            const auto& pa = aut.perm[s][a];
                            int64_t p_a = (a == cl) ? 50 : 100;
                            int idx7 = ((pa[c0] * 5 + pa[c1]) * 5 + pa[c2]) * 5 + pa[a];
                            push_sum += static_cast<i128>(p_a) * tab.fh[7][sa][idx7];
                        }
                        int64_t pop_max = 0;
                        bool first_u = true;
                        for (int x = 0; x < 5; ++x) {
                            for (int y = 0; y < 5; ++y) {
                                int idx5 = (((pb[c1] * 5 + pb[c2]) * 5 + pb[x]) * 5 + pb[y]) * 5 + pb[cl];
                                int64_t val = tab.f5[sb][idx5];
                                if (first_u || val > pop_max) {
                                    pop_max = val;
                                    first_u = false;
                                }
                            }
                        }
                        i128 R = push_sum + static_cast<i128>(r) * pop_max;
                        int idx = ((c0 * 5 + c1) * 5 + c2) * 5 + cl;
                        check_inner(s, 6, idx, tab.fh[6][s][idx], R);
                    }
                }
            }
        }

        // h = 7 .. 12 (direct 5- or 10-element enumeration of D^-(d))
        for (int h = 7; h <= MAX_H; ++h) {
            int h_push = (h < MAX_H) ? (h + 1) : MAX_H;
            for (int c0 = 0; c0 < 5; ++c0) {
                int sb = aut.next_state[s][c0];
                const auto& pb = aut.perm[s][c0];
                for (int c1 = 0; c1 < 5; ++c1) {
                    int64_t r = (c1 == c0) ? 800 : 400;
                    for (int c2 = 0; c2 < 5; ++c2) {
                        for (int cl = 0; cl < 5; ++cl) {
                            i128 push_sum = 0;
                            for (int a = 0; a < 5; ++a) {
                                int sa = aut.next_state[s][a];
                                const auto& pa = aut.perm[s][a];
                                int64_t p_a = (a == cl) ? 50 : 100;
                                int idx_p = ((pa[c0] * 5 + pa[c1]) * 5 + pa[c2]) * 5 + pa[a];
                                push_sum += static_cast<i128>(p_a) * tab.fh[h_push][sa][idx_p];
                            }
                            int64_t pop_max = 0;
                            bool first_u = true;
                            for (int x = 0; x < 5; ++x) {
                                int idx_m = ((pb[c1] * 5 + pb[c2]) * 5 + pb[x]) * 5 + pb[cl];
                                int64_t v1 = tab.fh[h - 1][sb][idx_m];
                                if (first_u || v1 > pop_max) {
                                    pop_max = v1;
                                    first_u = false;
                                }
                                if (h == MAX_H) {
                                    int64_t v2 = tab.fh[MAX_H][sb][idx_m];
                                    if (v2 > pop_max) pop_max = v2;
                                }
                            }
                            i128 R = push_sum + static_cast<i128>(r) * pop_max;
                            int idx = ((c0 * 5 + c1) * 5 + c2) * 5 + cl;
                            check_inner(s, h, idx, tab.fh[h][s][idx], R);
                        }
                    }
                }
            }
        }
    }

    return res;
}

int64_t& entry_ref(Table& tab, int s, int h, int idx) {
    if (h == 1) return tab.f1[s][idx];
    if (h == 2) return tab.f2[s][idx];
    if (h == 3) return tab.f3[s][idx];
    if (h == 4) return tab.f4[s][idx];
    if (h == 5) return tab.f5[s][idx];
    return tab.fh[h][s][idx];
}

}  // namespace

int main() {
    // 1. Generate minimal shuffle squares of length <= 12 over {0,1,2,3,4}
    auto min_patterns = generate_minimal_patterns();
    std::cout << "Minimal shuffle squares (len <= 12): " << min_patterns.size()
              << " (paper: 469)\n";

    // 2. Build suffix automaton and check pattern detection
    auto aut = build_automaton(min_patterns);
    bool aut_patterns_ok = verify_automaton_patterns(aut, min_patterns);
    std::cout << "Nonsink states: " << aut.S << " (paper: 1394), pattern_detection_ok="
              << (aut_patterns_ok ? "true" : "false") << "\n";

    // 3. Compute weight table via Section 4 iteration
    Table tab = compute_table(aut);

    // 4. Independent direct verification of all inequalities
    VerifyResult main_res = verify_certificate(aut, tab, LAMBDA_NUM, RHO_NUM);

    int state0_id = aut.state_id.count("0") ? aut.state_id.at("0") : -1;
    int64_t v_state0 = (state0_id >= 0) ? tab.v[state0_id] : -1;
    int64_t f1_state0_0 = (state0_id >= 0) ? tab.f1[state0_id][0] : -1;
    // 5 * (v_0 - 0.5 * f1_0_0) = 5 * (2*v_0 - f1_0_0) / 2
    int64_t score_sum_twice = (state0_id >= 0) ? (5LL * (2LL * v_state0 - f1_state0_0)) : -1;

    std::cout << "Main certificate ok: " << (main_res.ok ? "true" : "false");
    if (!main_res.ok) std::cout << " (" << main_res.fail_reason << ")";
    std::cout << "\n";
    std::cout << "Outer instances: " << main_res.outer_checked
              << ", min_outer_slack: " << main_res.min_outer_slack << " (paper: 49343297)\n";
    std::cout << "Inner instances: " << main_res.inner_checked
              << ", min_inner_slack: " << main_res.min_inner_slack << " (paper: 506542)\n";
    std::cout << "State '0': v=" << v_state0 << " (paper: 727928286), f('0')="
              << f1_state0_0 << " (paper: 40919844), 5*(v-f/2)*2=" << score_sum_twice
              << " (paper: 7074683640)\n";
    std::cout << "Max table entry: " << main_res.max_entry << "\n";

    // 5. Verify Section 5 exact rational inequality: (3537/3535)^3000 >= (747/707)^30 > 5
    BigUInt lhs1 = BigUInt::pow_u64(3537, 100);
    lhs1.mul_u64(707);
    BigUInt rhs1 = BigUInt::pow_u64(3535, 100);
    rhs1.mul_u64(747);
    bool sec5_step1 = (BigUInt::cmp(lhs1, rhs1) >= 0);

    BigUInt lhs2 = BigUInt::pow_u64(747, 30);
    BigUInt rhs2 = BigUInt::pow_u64(707, 30);
    rhs2.mul_u64(5);
    bool sec5_step2 = (BigUInt::cmp(lhs2, rhs2) > 0);
    bool sec5_ok = sec5_step1 && sec5_step2;
    std::cout << "Section 5 beta^3000 >= (747/707)^30 > 5: "
              << (sec5_ok ? "true" : "false") << "\n";

    // 6. Verify Section 6 index count at n=12: ceil(3.537^12) == 3,833,723
    BigUInt lam12 = BigUInt::pow_u64(3537, 12);
    BigUInt den12_lo = BigUInt::pow_u64(1000, 12);
    den12_lo.mul_u64(3833722ULL);
    BigUInt den12_hi = BigUInt::pow_u64(1000, 12);
    den12_hi.mul_u64(3833723ULL);
    bool sec6_ceil12_ok =
        (BigUInt::cmp(den12_lo, lam12) < 0) && (BigUInt::cmp(lam12, den12_hi) <= 0);
    std::cout << "Section 6 ceil(3.537^12) == 3833723: "
              << (sec6_ceil12_ok ? "true" : "false") << "\n";

    // 7. Negative Controls using the EXACT same verify_certificate function
    // Control 1: Shifted lambda = 3.538 (3538 instead of 3537) on the unmodified table
    VerifyResult ctrl1 = verify_certificate(aut, tab, 3538LL, RHO_NUM);
    std::cout << "Negative control 1 (lambda=3.538): "
              << (ctrl1.ok ? "ACCEPTED" : "REJECTED")
              << " [" << ctrl1.fail_reason << "]\n";

    // Control 2: Corrupted single table entry
    VerifyResult ctrl2;
    bool used_tight = false;
    if (main_res.tight_s >= 0 && main_res.tight_h < MAX_H) {
        int64_t& target = entry_ref(tab, main_res.tight_s, main_res.tight_h, main_res.tight_idx);
        int64_t orig = target;
        int64_t drop = (main_res.min_inner_slack >= 0 ? main_res.min_inner_slack / RHO_NUM : 0) + 1;
        if (drop <= orig) {
            target = orig - drop;
            ctrl2 = verify_certificate(aut, tab, LAMBDA_NUM, RHO_NUM);
            target = orig;
            used_tight = true;
        }
    }
    if (!used_tight) {
        int64_t orig = tab.f1[0][0];
        tab.f1[0][0] = 0;
        ctrl2 = verify_certificate(aut, tab, LAMBDA_NUM, RHO_NUM);
        tab.f1[0][0] = orig;
    }
    std::cout << "Negative control 2 (corrupted entry): "
              << (ctrl2.ok ? "ACCEPTED" : "REJECTED")
              << " [" << ctrl2.fail_reason << "]\n";

    bool controls_rejected = (!ctrl1.ok) && (!ctrl2.ok);

    // Check exact match with all numbers printed in Sections 4-6 of the paper
    std::vector<std::string> mismatches;
    if (min_patterns.size() != 469) mismatches.push_back("patterns!=469");
    if (aut.S != 1394) mismatches.push_back("states!=1394");
    if (main_res.outer_checked != 1394) mismatches.push_back("outer_instances!=1394");
    if (main_res.inner_checked != 11542320) mismatches.push_back("inner_instances!=11542320");
    if (tab.v[0] != M_BUDGET) mismatches.push_back("v_s0!=1e9");
    if (main_res.min_outer_slack != 49343297LL) mismatches.push_back("min_outer_slack!=49343297");
    if (main_res.min_inner_slack != 506542LL) mismatches.push_back("min_inner_slack!=506542");
    if (v_state0 != 727928286LL) mismatches.push_back("v_state0!=727928286");
    if (f1_state0_0 != 40919844LL) mismatches.push_back("f_state0_0!=40919844");
    if (!sec6_ceil12_ok) mismatches.push_back("ceil_3.537^12!=3833723");

    bool exact_paper_match = mismatches.empty();
    bool holds = aut_patterns_ok && main_res.ok && sec5_ok && exact_paper_match && controls_rejected;

    std::ostringstream nums;
    nums << "patterns=" << min_patterns.size()
         << ", nonsink_states=" << aut.S
         << ", descriptors=8280"
         << ", outer_instances=" << main_res.outer_checked
         << ", inner_instances=" << main_res.inner_checked
         << ", v_s0=" << tab.v[0]
         << ", min_outer_slack=" << main_res.min_outer_slack
         << ", min_inner_slack=" << main_res.min_inner_slack
         << ", v_state0=" << v_state0
         << ", f_state0_0=" << f1_state0_0
         << ", max_entry=" << main_res.max_entry
         << ", sec5_beta3000_gt_5=" << (sec5_ok ? "true" : "false")
         << ", sec6_ceil12_ok=" << (sec6_ceil12_ok ? "true" : "false")
         << ", ctrl1_min_outer_slack=" << ctrl1.min_outer_slack
         << ", ctrl2_min_inner_slack=" << ctrl2.min_inner_slack;
    if (!mismatches.empty()) {
        nums << ", mismatches=[";
        for (size_t i = 0; i < mismatches.size(); ++i) {
            if (i) nums << ";";
            nums << mismatches[i];
        }
        nums << "]";
    }

    std::cout << "{\"result\": \"" << (holds ? "HOLDS" : "FAILS") << "\", "
              << "\"checked\": \"All minimal shuffle squares of length <= 12 over 5 letters, renaming suffix automaton, 50-norm + 220-sweep integer table, direct verification of all 1394+1 outer inequalities (2) and all 11542320+8280 inner inequalities (3) over all 8280 nonempty descriptors, budget/nonnegativity bounds, Section 4 example values, exact BigUInt verification of (3537/3535)^3000 >= (747/707)^30 > 5, and ceil(3.537^12) == 3833723\", "
              << "\"not_checked\": \"Analytical counting proofs (Lemmas 2 and 4, Proposition 3, Corollary 5), Lean 4 kernel formalization, and polynomial-time rank/unrank implementation examples\", "
              << "\"control\": \"" << (controls_rejected ? "REJECTED" : "ACCEPTED") << "\", "
              << "\"numbers\": \"" << nums.str() << "\"}\n";

    return 0;
}
