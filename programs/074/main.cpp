#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace {

inline int w2(uint32_t n) {
    return std::popcount(n);
}

struct Bitset128 {
    uint64_t lo = 0;
    uint64_t hi = 0;

    bool empty() const { return (lo | hi) == 0; }
    void set(int i) {
        if (i < 64) lo |= (1ULL << i);
        else hi |= (1ULL << (i - 64));
    }
    void clear(int i) {
        if (i < 64) lo &= ~(1ULL << i);
        else hi &= ~(1ULL << (i - 64));
    }
    bool test(int i) const {
        return (i < 64) ? (((lo >> i) & 1ULL) != 0) : (((hi >> (i - 64)) & 1ULL) != 0);
    }
    int first() const {
        return lo ? std::countr_zero(lo) : (64 + std::countr_zero(hi));
    }
    int count() const {
        return std::popcount(lo) + std::popcount(hi);
    }
    Bitset128 operator&(const Bitset128& o) const { return {lo & o.lo, hi & o.hi}; }
    Bitset128 and_not(const Bitset128& o) const { return {lo & ~o.lo, hi & ~o.hi}; }
};

struct CliqueResult {
    int omega = 0;
    std::vector<int> clique;
    uint64_t nodes = 0;
};

// Exact maximum clique solver (Tomita's MCS branch-and-bound with bitsets and Re-NUMBER).
// Guaranteed exact: every color class is a valid independent set, so color[i] is a rigorous
// upper bound on any clique contained in the prefix up to i.
class ExactMaxClique {
public:
    ExactMaxClique(int n, const std::vector<Bitset128>& raw_adj) : n_(n), raw_adj_(raw_adj) {
        perm_.resize(n_);
        std::iota(perm_.begin(), perm_.end(), 0);
        std::sort(perm_.begin(), perm_.end(), [&](int a, int b) {
            int da = raw_adj_[a].count();
            int db = raw_adj_[b].count();
            if (da != db) return da > db;
            return a < b;
        });
        std::vector<int> inv(n_);
        for (int i = 0; i < n_; ++i) inv[perm_[i]] = i;

        adj_.assign(n_, Bitset128{});
        for (int u = 0; u < n_; ++u) {
            Bitset128 nb = raw_adj_[perm_[u]];
            while (!nb.empty()) {
                int raw_v = nb.first();
                nb.clear(raw_v);
                if (raw_v != perm_[u]) adj_[u].set(inv[raw_v]);
            }
        }
    }

    CliqueResult solve() {
        best_size_ = 0;
        best_clique_.clear();
        cur_clique_.clear();
        nodes_ = 0;
        if (n_ == 0) return {0, {}, 0};

        Bitset128 all{};
        for (int i = 0; i < n_; ++i) all.set(i);
        dfs(all, 0);

        std::vector<int> mapped;
        mapped.reserve(best_clique_.size());
        for (int v : best_clique_) mapped.push_back(perm_[v]);
        std::sort(mapped.begin(), mapped.end());

        // Self-check that returned best clique is indeed a valid clique in raw_adj_.
        for (size_t i = 0; i < mapped.size(); ++i) {
            for (size_t j = i + 1; j < mapped.size(); ++j) {
                if (!raw_adj_[mapped[i]].test(mapped[j])) {
                    std::cerr << "INTERNAL ERROR: invalid clique returned by MCS\n";
                    std::exit(2);
                }
            }
        }
        return {best_size_, mapped, nodes_};
    }

private:
    void dfs(Bitset128 P, int cur_size) {
        ++nodes_;
        if (P.empty()) {
            if (cur_size > best_size_) {
                best_size_ = cur_size;
                best_clique_ = cur_clique_;
            }
            return;
        }

        int k_min = best_size_ - cur_size + 1;
        int limit = (k_min > 1) ? (k_min - 1) : 0;

        std::array<Bitset128, 129> C;
        Bitset128 rem = P;
        int max_low = 0;
        for (int c = 1; c <= limit && !rem.empty(); ++c) {
            Bitset128 avail = rem;
            Bitset128 cls{};
            while (!avail.empty()) {
                int v = avail.first();
                cls.set(v);
                rem.clear(v);
                avail.clear(v);
                avail = avail.and_not(adj_[v]);
            }
            C[c] = cls;
            max_low = c;
        }
        if (rem.empty()) return;

        // Exact Re-NUMBER: try to fold vertices of rem into existing independent sets C[1..max_low].
        if (max_low >= 2) {
            Bitset128 to_try = rem;
            while (!to_try.empty()) {
                int p = to_try.first();
                to_try.clear(p);
                bool moved = false;
                for (int k1 = 1; k1 <= max_low; ++k1) {
                    if ((C[k1] & adj_[p]).empty()) {
                        C[k1].set(p);
                        rem.clear(p);
                        moved = true;
                        break;
                    }
                }
                if (moved) continue;
                for (int k1 = 1; k1 <= max_low && !moved; ++k1) {
                    Bitset128 inter = C[k1] & adj_[p];
                    if (inter.count() == 1) {
                        int q = inter.first();
                        for (int k2 = 1; k2 <= max_low; ++k2) {
                            if (k2 == k1) continue;
                            if ((C[k2] & adj_[q]).empty()) {
                                C[k1].clear(q);
                                C[k2].set(q);
                                C[k1].set(p);
                                rem.clear(p);
                                moved = true;
                                break;
                            }
                        }
                    }
                }
            }
        }
        if (rem.empty()) return;

        int order_v[128];
        int order_col[128];
        int m = 0;
        int col = max_low;
        while (!rem.empty()) {
            ++col;
            Bitset128 avail = rem;
            while (!avail.empty()) {
                int v = avail.first();
                order_v[m] = v;
                order_col[m] = col;
                ++m;
                rem.clear(v);
                avail.clear(v);
                avail = avail.and_not(adj_[v]);
            }
        }

        Bitset128 sub_rem = P;
        for (int i = m - 1; i >= 0; --i) {
            if (cur_size + order_col[i] <= best_size_) break;
            int v = order_v[i];
            sub_rem.clear(v);
            Bitset128 next_P = sub_rem & adj_[v];
            cur_clique_.push_back(v);
            if (next_P.empty()) {
                if (cur_size + 1 > best_size_) {
                    best_size_ = cur_size + 1;
                    best_clique_ = cur_clique_;
                }
            } else {
                dfs(next_P, cur_size + 1);
            }
            cur_clique_.pop_back();
        }
    }

    int n_;
    const std::vector<Bitset128>& raw_adj_;
    std::vector<int> perm_;
    std::vector<Bitset128> adj_;
    int best_size_ = 0;
    std::vector<int> best_clique_;
    std::vector<int> cur_clique_;
    uint64_t nodes_ = 0;
};

template <typename EdgePred>
std::vector<Bitset128> build_graph(int n, EdgePred pred) {
    std::vector<Bitset128> adj(n);
    for (int a = 0; a < n; ++a) {
        for (int b = a + 1; b < n; ++b) {
            if (pred(static_cast<uint32_t>(a), static_cast<uint32_t>(b))) {
                adj[a].set(b);
                adj[b].set(a);
            }
        }
    }
    return adj;
}

// Exact verification of a candidate witness for the extremal popcount-<=3 sum clique claim.
bool verify_extremizer_witness(int k,
                               const std::vector<int>& S,
                               int expected_max,
                               int exact_omega,
                               int required_elem_weight,
                               bool require_carry_cancel,
                               std::string& reason) {
    if (exact_omega != expected_max) {
        reason = "exact omega (" + std::to_string(exact_omega) + ") != expected_max (" +
                 std::to_string(expected_max) + ")";
        return false;
    }
    if (static_cast<int>(S.size()) != expected_max) {
        reason = "|S| (" + std::to_string(S.size()) + ") != expected_max (" +
                 std::to_string(expected_max) + ")";
        return false;
    }
    int dom = 1 << k;
    std::vector<int> sorted_S = S;
    std::sort(sorted_S.begin(), sorted_S.end());
    for (size_t i = 0; i < sorted_S.size(); ++i) {
        if (sorted_S[i] < 0 || sorted_S[i] >= dom) {
            reason = "element out of range [0, 2^k)";
            return false;
        }
        if (i > 0 && sorted_S[i] == sorted_S[i - 1]) {
            reason = "duplicate element in S";
            return false;
        }
    }
    bool has_req_weight = false;
    bool has_carry_cancel = false;
    for (int x : sorted_S) {
        if (w2(static_cast<uint32_t>(x)) == required_elem_weight) has_req_weight = true;
    }
    for (size_t i = 0; i < sorted_S.size(); ++i) {
        for (size_t j = i + 1; j < sorted_S.size(); ++j) {
            uint32_t a = static_cast<uint32_t>(sorted_S[i]);
            uint32_t b = static_cast<uint32_t>(sorted_S[j]);
            int sw = w2(a + b);
            if (sw > 3) {
                reason = "pair (" + std::to_string(a) + "," + std::to_string(b) +
                         ") has w2(a+b)=" + std::to_string(sw) + " > 3";
                return false;
            }
            if (w2(a) + w2(b) > 3 && sw <= 3) {
                has_carry_cancel = true;
            }
        }
    }
    if (required_elem_weight >= 0 && !has_req_weight) {
        reason = "no element with w2(x) == " + std::to_string(required_elem_weight);
        return false;
    }
    if (require_carry_cancel && !has_carry_cancel) {
        reason = "no carry-cancellation pair with w2(a)+w2(b) > 3 and w2(a+b) <= 3";
        return false;
    }
    reason = "ok";
    return true;
}

// Exact maximum |E| + |O| for E, O subset [0, 2^m) with |E|, |O| >= 2 and
// w2(x + y + shift_c) <= 2 for all x in E, y in O.
struct BicliqueResult {
    int max_sum = 0;
    uint64_t best_e = 0;
    uint64_t best_o = 0;
};

BicliqueResult exact_biclique_bruteforce(int m, uint32_t shift_c) {
    int n = 1 << m;
    std::vector<uint64_t> nb(n, 0);
    for (int x = 0; x < n; ++x) {
        for (int y = 0; y < n; ++y) {
            if (w2(static_cast<uint32_t>(x + y) + shift_c) <= 2) {
                nb[x] |= (1ULL << y);
            }
        }
    }
    uint64_t full = (1ULL << n) - 1ULL;
    BicliqueResult res;
    for (uint64_t e_mask = 0; e_mask <= full; ++e_mask) {
        int e_sz = std::popcount(e_mask);
        if (e_sz < 2) continue;
        uint64_t o_mask = full;
        uint64_t tmp = e_mask;
        while (tmp) {
            int x = std::countr_zero(tmp);
            tmp &= (tmp - 1);
            o_mask &= nb[x];
        }
        int o_sz = std::popcount(o_mask);
        if (o_sz >= 2 && e_sz + o_sz > res.max_sum) {
            res.max_sum = e_sz + o_sz;
            res.best_e = e_mask;
            res.best_o = o_mask;
        }
    }
    return res;
}

BicliqueResult exact_biclique_backtrack(int m, uint32_t shift_c) {
    int n = 1 << m;
    std::vector<uint64_t> nb(n, 0);
    for (int x = 0; x < n; ++x) {
        for (int y = 0; y < n; ++y) {
            if (w2(static_cast<uint32_t>(x + y) + shift_c) <= 2) {
                nb[x] |= (1ULL << y);
            }
        }
    }
    // Verify symmetry of the cross-sum relation so WLOG |E| <= |O| is exact.
    for (int x = 0; x < n; ++x) {
        for (int y = 0; y < n; ++y) {
            if (((nb[x] >> y) & 1ULL) != ((nb[y] >> x) & 1ULL)) {
                std::cerr << "INTERNAL ERROR: non-symmetric biclique relation\n";
                std::exit(2);
            }
        }
    }

    uint64_t full = (1ULL << n) - 1ULL;
    BicliqueResult res;

    auto bt = [&](auto&& self, int start_x, int e_sz, uint64_t o_mask, uint64_t e_mask) -> void {
        int o_sz = std::popcount(o_mask);
        if (o_sz < 2 || o_sz < e_sz) return;
        if (e_sz >= 2 && e_sz + o_sz > res.max_sum) {
            res.max_sum = e_sz + o_sz;
            res.best_e = e_mask;
            res.best_o = o_mask;
        }
        int need = std::max(2, e_sz + 1);
        int rem_valid = 0;
        for (int x = start_x; x < n; ++x) {
            if (std::popcount(o_mask & nb[x]) >= need) ++rem_valid;
        }
        int max_possible_e = std::min(e_sz + rem_valid, o_sz);
        if (max_possible_e + o_sz <= res.max_sum) return;

        for (int x = start_x; x < n; ++x) {
            uint64_t next_o = o_mask & nb[x];
            if (std::popcount(next_o) >= need) {
                self(self, x + 1, e_sz + 1, next_o, e_mask | (1ULL << x));
            }
        }
    };
    bt(bt, 0, 0, full, 0ULL);

    // Self-check best witness.
    int e_sz = std::popcount(res.best_e);
    int o_sz = std::popcount(res.best_o);
    if (e_sz < 2 || o_sz < 2 || e_sz + o_sz != res.max_sum) {
        std::cerr << "INTERNAL ERROR: invalid biclique witness\n";
        std::exit(2);
    }
    for (int x = 0; x < n; ++x) {
        if (!((res.best_e >> x) & 1ULL)) continue;
        for (int y = 0; y < n; ++y) {
            if (!((res.best_o >> y) & 1ULL)) continue;
            if (w2(static_cast<uint32_t>(x + y) + shift_c) > 2) {
                std::cerr << "INTERNAL ERROR: biclique witness fails popcount<=2\n";
                std::exit(2);
            }
        }
    }
    return res;
}

bool verify_sharpness_families(int max_k) {
    for (int k = 4; k <= max_k; ++k) {
        uint32_t dom = 1U << k;
        // Family 1: L union U (unbalanced parity)
        std::vector<uint32_t> f1;
        f1.push_back(0);
        for (int i = 0; i < k - 1; ++i) f1.push_back(1U << i);
        uint32_t hi = 1U << (k - 1);
        f1.push_back(hi);
        for (int i = 0; i < k - 1; ++i) f1.push_back(hi + (1U << i));

        // Family 2: {0, 1} + ({0} union {2^i : 1 <= i < k}) (balanced parity)
        std::vector<uint32_t> f2;
        f2.push_back(0);
        f2.push_back(1);
        for (int i = 1; i < k; ++i) {
            f2.push_back(1U << i);
            f2.push_back((1U << i) + 1U);
        }

        for (const auto& fam : {f1, f2}) {
            if (static_cast<int>(fam.size()) != 2 * k) return false;
            std::vector<uint32_t> s = fam;
            std::sort(s.begin(), s.end());
            for (size_t i = 0; i < s.size(); ++i) {
                if (s[i] >= dom) return false;
                if (i > 0 && s[i] == s[i - 1]) return false;
                for (size_t j = i + 1; j < s.size(); ++j) {
                    if (w2(s[i] + s[j]) > 3) return false;
                }
            }
        }
    }
    return true;
}

}  // namespace

int main() {
    std::cout << "=== 1. MAIN FINITE CLAIM CHECK (k = 4) ===\n";

    // Build additive popcount-<=3 graph on [0, 16)
    auto adj_k4 = build_graph(16, [](uint32_t a, uint32_t b) { return w2(a + b) <= 3; });
    uint16_t adj16[16] = {};
    for (int u = 0; u < 16; ++u) {
        for (int v = 0; v < 16; ++v) {
            if (adj_k4[u].test(v)) adj16[u] |= static_cast<uint16_t>(1U << v);
        }
    }

    // Method 1: Exhaustive brute-force over all 2^16 = 65536 subsets of {0, ..., 15}
    int bf_max_k4 = 0;
    std::vector<uint32_t> all_max_cliques_k4;
    for (uint32_t mask = 0; mask < (1U << 16); ++mask) {
        int sz = std::popcount(mask);
        if (sz < bf_max_k4) continue;
        bool ok = true;
        uint32_t tmp = mask;
        while (tmp) {
            int u = std::countr_zero(tmp);
            tmp &= (tmp - 1);
            if (((mask & ~(1U << u)) & ~static_cast<uint32_t>(adj16[u])) != 0) {
                ok = false;
                break;
            }
        }
        if (ok) {
            if (sz > bf_max_k4) {
                bf_max_k4 = sz;
                all_max_cliques_k4.clear();
            }
            all_max_cliques_k4.push_back(mask);
        }
    }

    // Method 2: Independent MCS branch-and-bound solver at k = 4
    auto mcs_k4 = ExactMaxClique(16, adj_k4).solve();

    int wt3_extremizers = 0;
    int wt3_carry_extremizers = 0;
    uint32_t paper_witness_mask = 0;
    const std::vector<int> paper_witness = {0, 1, 2, 3, 4, 5, 7, 9};
    for (int x : paper_witness) paper_witness_mask |= (1U << x);
    bool paper_witness_found = false;

    for (uint32_t mask : all_max_cliques_k4) {
        if (mask == paper_witness_mask) paper_witness_found = true;
        std::vector<int> elems;
        bool has_wt3 = false;
        bool has_carry_cancel = false;
        for (int x = 0; x < 16; ++x) {
            if ((mask >> x) & 1U) {
                elems.push_back(x);
                if (w2(static_cast<uint32_t>(x)) == 3) has_wt3 = true;
            }
        }
        for (size_t i = 0; i < elems.size(); ++i) {
            for (size_t j = i + 1; j < elems.size(); ++j) {
                uint32_t a = static_cast<uint32_t>(elems[i]);
                uint32_t b = static_cast<uint32_t>(elems[j]);
                if (w2(a) + w2(b) > 3 && w2(a + b) <= 3) has_carry_cancel = true;
            }
        }
        if (has_wt3) ++wt3_extremizers;
        if (has_wt3 && has_carry_cancel) ++wt3_carry_extremizers;
    }

    std::string witness_reason;
    bool paper_witness_ok = verify_extremizer_witness(
        4, paper_witness, 8, bf_max_k4, 3, true, witness_reason);

    bool main_claim_ok = (bf_max_k4 == 8) && (mcs_k4.omega == 8) &&
                         (wt3_carry_extremizers > 0) && paper_witness_found && paper_witness_ok;

    std::cout << "k=4 brute-force max clique: " << bf_max_k4
              << ", MCS max clique: " << mcs_k4.omega
              << ", total 8-extremizers: " << all_max_cliques_k4.size()
              << ", with w2(x)=3: " << wt3_extremizers
              << ", with w2(x)=3 & carry cancellation: " << wt3_carry_extremizers
              << ", paper witness {0,1,2,3,4,5,7,9} ok: " << (paper_witness_ok ? "YES" : "NO")
              << "\n";

    std::cout << "\n=== 2. EXTENDED PAPER CHECKS (Table 1, Prop 3, Box 1, Thms 2/5/6) ===\n";

    // Table 1: additive w2(a+b) <= 3 for k = 3..7
    const std::array<int, 5> expected_pop3 = {8, 8, 10, 12, 14};
    std::array<int, 5> got_pop3{};
    for (int idx = 0; idx < 5; ++idx) {
        int k = idx + 3;
        auto g = build_graph(1 << k, [](uint32_t a, uint32_t b) { return w2(a + b) <= 3; });
        auto res = ExactMaxClique(1 << k, g).solve();
        got_pop3[idx] = res.omega;
        std::cout << "w2(a+b)<=3 k=" << k << " (n=" << (1 << k) << "): max=" << res.omega
                  << " (expected " << expected_pop3[idx] << ", nodes=" << res.nodes << ")\n";
    }

    // Table 1: XOR w2(a^b) <= 3 for k = 3..7
    const std::array<int, 5> expected_xor3 = {8, 8, 10, 12, 14};
    std::array<int, 5> got_xor3{};
    bool xor_aut_ok = true;
    for (int idx = 0; idx < 5; ++idx) {
        int k = idx + 3;
        int n = 1 << k;
        auto g = build_graph(n, [](uint32_t a, uint32_t b) { return w2(a ^ b) <= 3; });
        // Verify translation automorphism x -> x ^ v for all v in [0, n)
        for (int v = 0; v < n; ++v) {
            for (int a = 0; a < n; ++a) {
                for (int b = a + 1; b < n; ++b) {
                    if (g[a].test(b) != g[a ^ v].test(b ^ v)) xor_aut_ok = false;
                }
            }
        }
        // Solve reduced neighborhood of vertex 0 (exact by verified vertex-transitivity)
        std::vector<int> nb0;
        for (int u = 1; u < n; ++u) {
            if (g[0].test(u)) nb0.push_back(u);
        }
        auto g_nb0 = build_graph(static_cast<int>(nb0.size()), [&](uint32_t i, uint32_t j) {
            return g[nb0[i]].test(nb0[j]);
        });
        auto res_nb0 = ExactMaxClique(static_cast<int>(nb0.size()), g_nb0).solve();
        int omega_via_trans = 1 + res_nb0.omega;

        if (k <= 6) {
            // Also solve the full graph directly without symmetry reduction and cross-check
            auto res_full = ExactMaxClique(n, g).solve();
            if (res_full.omega != omega_via_trans) xor_aut_ok = false;
            got_xor3[idx] = res_full.omega;
        } else {
            got_xor3[idx] = omega_via_trans;
        }
        std::cout << "XOR d<=3 k=" << k << " (n=" << n << "): max=" << got_xor3[idx]
                  << " (expected " << expected_xor3[idx] << ")\n";
    }

    // Table 1: additive w2(a+b) <= 2 for k = 3..7
    const std::array<int, 5> expected_pop2 = {4, 5, 6, 7, 8};
    std::array<int, 5> got_pop2{};
    for (int idx = 0; idx < 5; ++idx) {
        int k = idx + 3;
        auto g = build_graph(1 << k, [](uint32_t a, uint32_t b) { return w2(a + b) <= 2; });
        auto res = ExactMaxClique(1 << k, g).solve();
        got_pop2[idx] = res.omega;
        std::cout << "w2(a+b)<=2 k=" << k << ": max=" << res.omega
                  << " (expected " << expected_pop2[idx] << ")\n";
    }

    // Table 1: shifted additive w2(a+b+1) <= 3 for m = 4..6
    const std::array<int, 3> expected_spop3 = {8, 9, 10};
    std::array<int, 3> got_spop3{};
    for (int idx = 0; idx < 3; ++idx) {
        int m = idx + 4;
        auto g = build_graph(1 << m, [](uint32_t a, uint32_t b) { return w2(a + b + 1U) <= 3; });
        auto res = ExactMaxClique(1 << m, g).solve();
        got_spop3[idx] = res.omega;
        std::cout << "w2(a+b+1)<=3 m=" << m << ": max=" << res.omega
                  << " (expected " << expected_spop3[idx] << ")\n";
    }

    // Theorems 5 & 6: coupled bipartite cross-sum bounds for m = 3, 4, 5
    bool biclique_ok = true;
    std::array<int, 3> got_bip_p{}, got_bip_q{};
    for (int idx = 0; idx < 3; ++idx) {
        int m = idx + 3;
        int bound = 2 * m + 2;
        auto bp = exact_biclique_backtrack(m, 0U);
        auto bq = exact_biclique_backtrack(m, 1U);
        if (m <= 4) {
            auto bf_p = exact_biclique_bruteforce(m, 0U);
            auto bf_q = exact_biclique_bruteforce(m, 1U);
            if (bf_p.max_sum != bp.max_sum || bf_q.max_sum != bq.max_sum) biclique_ok = false;
        }
        got_bip_p[idx] = bp.max_sum;
        got_bip_q[idx] = bq.max_sum;
        if (bp.max_sum > bound || bq.max_sum > bound) biclique_ok = false;
        std::cout << "Bipartite m=" << m << " (bound " << bound << "): P_max=" << bp.max_sum
                  << ", Q_max=" << bq.max_sum << "\n";
    }

    // Box 1 incomparability examples & Theorem 2 / Remark sharpness families through k = 20
    bool box1_ok = (7 + 25 == 32) && (w2(32) == 1) && ((7 ^ 25) == 30) && (w2(30) == 4) &&
                   (15 + 31 == 46) && (w2(46) == 4) && ((15 ^ 31) == 16) && (w2(16) == 1) &&
                   (6 + 24 == 30) && (w2(30) == 4);
    bool sharp20_ok = verify_sharpness_families(20);
    bool prop_k3_ok = (got_pop3[0] == 8 && got_pop3[0] > 6);

    bool table1_ok = (got_pop3 == expected_pop3) && (got_xor3 == expected_xor3) && xor_aut_ok &&
                     (got_pop2 == expected_pop2) && (got_spop3 == expected_spop3) &&
                     biclique_ok && box1_ok && sharp20_ok && prop_k3_ok;

    std::cout << "Box 1 ok: " << (box1_ok ? "YES" : "NO")
              << ", sharpness families k=4..20 ok: " << (sharp20_ok ? "YES" : "NO") << "\n";

    std::cout << "\n=== 3. NEGATIVE CONTROLS ===\n";

    // Control 1: Corrupted k=4 witness (replace 9 -> 8, creating forbidden pair 7+8=15 with w2=4)
    std::string c1_reason;
    const std::vector<int> corrupted_witness = {0, 1, 2, 3, 4, 5, 7, 8};
    bool c1_accepted = verify_extremizer_witness(
        4, corrupted_witness, 8, bf_max_k4, 3, true, c1_reason);

    // Control 2: Shifted claimed extremal size at k=4 (claim 9 instead of 8)
    std::string c2_reason;
    bool c2_accepted = verify_extremizer_witness(
        4, paper_witness, 9, bf_max_k4, 3, true, c2_reason);

    // Control 3: Shifted parameter k=3 tested against the 2k = 6 upper bound
    bool c3_accepted = (got_pop3[0] <= 2 * 3);

    // Control 4: Valid 8-element clique at k=4 without any weight-3 element (L union U)
    std::string c4_reason;
    const std::vector<int> no_wt3_extremizer = {0, 1, 2, 4, 8, 9, 10, 12};
    bool c4_accepted = verify_extremizer_witness(
        4, no_wt3_extremizer, 8, bf_max_k4, 3, false, c4_reason);

    bool all_controls_rejected = (!c1_accepted) && (!c2_accepted) && (!c3_accepted) && (!c4_accepted);

    std::cout << "Control 1 (corrupted witness 9->8): " << (c1_accepted ? "ACCEPTED" : "REJECTED")
              << " [" << c1_reason << "]\n";
    std::cout << "Control 2 (shifted size 9 at k=4): " << (c2_accepted ? "ACCEPTED" : "REJECTED")
              << " [" << c2_reason << "]\n";
    std::cout << "Control 3 (shifted bound 2k=6 at k=3): " << (c3_accepted ? "ACCEPTED" : "REJECTED")
              << " [max_k3=" << got_pop3[0] << " > 6]\n";
    std::cout << "Control 4 (extremizer without w2=3): " << (c4_accepted ? "ACCEPTED" : "REJECTED")
              << " [" << c4_reason << "]\n";

    std::string result_str = (main_claim_ok && table1_ok) ? "HOLDS" : "FAILS";
    std::string control_str = all_controls_rejected ? "REJECTED" : "ACCEPTED";

    std::ostringstream nums;
    nums << "k4_max=" << bf_max_k4
         << ", k4_8extremizers=" << all_max_cliques_k4.size()
         << ", k4_wt3_carry_extremizers=" << wt3_carry_extremizers
         << ", pop3_k3..7=[" << got_pop3[0] << "," << got_pop3[1] << "," << got_pop3[2] << ","
         << got_pop3[3] << "," << got_pop3[4] << "]"
         << ", xor3_k3..7=[" << got_xor3[0] << "," << got_xor3[1] << "," << got_xor3[2] << ","
         << got_xor3[3] << "," << got_xor3[4] << "]"
         << ", pop2_k3..7=[" << got_pop2[0] << "," << got_pop2[1] << "," << got_pop2[2] << ","
         << got_pop2[3] << "," << got_pop2[4] << "]"
         << ", spop3_m4..6=[" << got_spop3[0] << "," << got_spop3[1] << "," << got_spop3[2] << "]"
         << ", bipP_m3..5=[" << got_bip_p[0] << "," << got_bip_p[1] << "," << got_bip_p[2] << "]"
         << ", bipQ_m3..5=[" << got_bip_q[0] << "," << got_bip_q[1] << "," << got_bip_q[2] << "]";

    std::cout << "{\"result\": \"" << result_str << "\", "
              << "\"checked\": \"exhaustive 2^16 subset check and independent MCS max-clique at k=4 confirming max=8 and carry-cancellation weight-3 extremizers (incl. {0,1,2,3,4,5,7,9}); exact Table 1 maxima for pop3/xor3/pop2 (k=3..7) and shifted pop3 (m=4..6); exact bipartite bounds P(m),Q(m) for m=3..5; Box 1 examples; sharpness families for k=4..20\", "
              << "\"not_checked\": \"none for the quoted k=4 claim; universal statements for all k>=8 and m>=6 are infinite\", "
              << "\"control\": \"" << control_str << "\", "
              << "\"numbers\": \"" << nums.str() << "\"}\n";
    return 0;
}
