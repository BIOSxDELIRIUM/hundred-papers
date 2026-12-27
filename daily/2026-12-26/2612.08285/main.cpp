#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

__extension__ using BigInt = __int128;

std::string bigint_to_string(BigInt value) {
    if (value == 0) return "0";
    bool neg = value < 0;
    unsigned __int128 mag = neg ? -static_cast<unsigned __int128>(value)
                                : static_cast<unsigned __int128>(value);
    std::string digits;
    while (mag > 0) {
        digits.push_back(static_cast<char>('0' + (mag % 10)));
        mag /= 10;
    }
    if (neg) digits.push_back('-');
    std::reverse(digits.begin(), digits.end());
    return digits;
}

struct PolyComplex {
    std::array<int64_t, 8> re{};
    std::array<int64_t, 8> im{};
};

void leibniz_dfs(int row,
                 int num_verts,
                 uint32_t used_mask,
                 int fixed_cnt,
                 int prod_val,
                 int inv_parity,
                 const int skew[7][7],
                 PolyComplex& out) {
    if (row == num_verts) {
        int nonfixed = num_verts - fixed_cnt;
        int signed_val = (inv_parity & 1) ? -prod_val : prod_val;
        switch (nonfixed & 3) {
            case 0: out.re[fixed_cnt] += signed_val; break;
            case 1: out.im[fixed_cnt] += signed_val; break;
            case 2: out.re[fixed_cnt] -= signed_val; break;
            case 3: out.im[fixed_cnt] -= signed_val; break;
        }
        return;
    }
    for (int col = 0; col < num_verts; ++col) {
        if ((used_mask >> col) & 1u) continue;
        int next_inv = inv_parity + std::popcount(used_mask >> (col + 1));
        if (col == row) {
            leibniz_dfs(row + 1, num_verts, used_mask | (1u << col),
                        fixed_cnt + 1, prod_val, next_inv, skew, out);
        } else if (skew[row][col] != 0) {
            leibniz_dfs(row + 1, num_verts, used_mask | (1u << col),
                        fixed_cnt, prod_val * skew[row][col], next_inv, skew, out);
        }
    }
}

void add_leibniz_det(int num_verts,
                     const int adj[7][7],
                     const std::array<int, 7>& rank_of,
                     PolyComplex& accum) {
    int skew[7][7] = {};
    for (int u = 0; u < num_verts; ++u) {
        for (int v = 0; v < num_verts; ++v) {
            if (adj[u][v]) {
                skew[u][v] = (rank_of[u] < rank_of[v]) ? 1 : -1;
            }
        }
    }
    leibniz_dfs(0, num_verts, 0u, 0, 1, 0, skew, accum);
}

bool check_quad_real_nonneg(int64_t denom, int64_t coef_one, int64_t coef_two) {
    if (denom <= 0 || coef_one < 0 || coef_two < 0) return false;
    BigInt disc = BigInt(coef_one) * coef_one - BigInt(4) * denom * coef_two;
    return disc >= 0;
}

BigInt cubic_discriminant(int64_t denom,
                          int64_t coef_one,
                          int64_t coef_two,
                          int64_t coef_three) {
    BigInt big_denom = denom;
    BigInt big_one = coef_one;
    BigInt big_two = coef_two;
    BigInt big_three = coef_three;
    return big_one * big_one * big_two * big_two
         - BigInt(4) * big_denom * big_two * big_two * big_two
         - BigInt(4) * big_one * big_one * big_one * big_three
         + BigInt(18) * big_denom * big_one * big_two * big_three
         - BigInt(27) * big_denom * big_denom * big_three * big_three;
}

bool check_cubic_real_nonneg(int64_t denom,
                             int64_t coef_one,
                             int64_t coef_two,
                             int64_t coef_three) {
    if (denom <= 0 || coef_one < 0 || coef_two < 0 || coef_three < 0) return false;
    return cubic_discriminant(denom, coef_one, coef_two, coef_three) >= 0;
}

uint64_t canonical_poset_code(const std::array<uint8_t, 6>& greater_mask,
                              int num_verts,
                              const std::vector<std::array<int, 6>>& perms) {
    uint64_t best = ~uint64_t(0);
    for (const auto& perm : perms) {
        uint64_t code = 0;
        for (int row = 0; row < num_verts; ++row) {
            uint8_t row_bits = greater_mask[perm[row]];
            for (int col = 0; col < num_verts; ++col) {
                code = (code << 1) | ((row_bits >> perm[col]) & 1u);
            }
        }
        if (code < best) best = code;
    }
    return best;
}

struct SmallOrderSummary {
    int num_verts = 0;
    int iso_posets = 0;
    int iso_rev_posets = 0;
    uint64_t iso_pairs = 0;
    uint64_t iso_rev_pairs = 0;
    uint64_t nonreal_pairs = 0;
    bool formula_crosscheck_ok = true;
    int64_t sample_denom = 0;
    int64_t sample_one = 0;
    int64_t sample_two = 0;
    int64_t sample_three = 0;
};

struct CycleFour {
    std::array<int, 4> verts{};
    uint32_t edge_mask = 0;
    uint32_t comp_edge_mask = 0;
};

struct CycleSix {
    std::array<int, 6> verts{};
    uint32_t edge_mask = 0;
};

SmallOrderSummary check_small_order(int num_verts) {
    SmallOrderSummary summary;
    summary.num_verts = num_verts;

    std::vector<std::array<int, 6>> perms;
    {
        std::array<int, 6> cur{};
        std::iota(cur.begin(), cur.begin() + num_verts, 0);
        do {
            perms.push_back(cur);
        } while (std::next_permutation(cur.begin(), cur.begin() + num_verts));
    }

    int edge_id[6][6] = {};
    std::vector<std::pair<int, int>> edges;
    for (int u = 0; u < num_verts; ++u) {
        for (int v = u + 1; v < num_verts; ++v) {
            int eid = static_cast<int>(edges.size());
            edge_id[u][v] = eid;
            edge_id[v][u] = eid;
            edges.emplace_back(u, v);
        }
    }
    int num_edges = static_cast<int>(edges.size());
    uint32_t num_graphs = 1u << num_edges;

    // Enumerate all partial orders on num_verts vertices up to isomorphism
    // (every finite poset has a linear extension, so it is isomorphic to an
    // upper-triangular transitive binary relation).
    std::vector<std::array<uint8_t, 6>> posets;
    std::unordered_set<uint64_t> seen_iso;
    std::unordered_set<uint64_t> seen_iso_rev;

    for (uint32_t rel_mask = 0; rel_mask < num_graphs; ++rel_mask) {
        std::array<uint8_t, 6> gt{};
        for (int eid = 0; eid < num_edges; ++eid) {
            if ((rel_mask >> eid) & 1u) {
                gt[edges[eid].first] |= static_cast<uint8_t>(1u << edges[eid].second);
            }
        }
        bool transitive = true;
        for (int u = 0; u < num_verts && transitive; ++u) {
            uint8_t gu = gt[u];
            for (int v = u + 1; v < num_verts; ++v) {
                if ((gu >> v) & 1u) {
                    if ((gt[v] & ~gu) != 0) {
                        transitive = false;
                        break;
                    }
                }
            }
        }
        if (!transitive) continue;

        uint64_t iso_key = canonical_poset_code(gt, num_verts, perms);
        if (seen_iso.insert(iso_key).second) {
            posets.push_back(gt);
            std::array<uint8_t, 6> dual_gt{};
            for (int u = 0; u < num_verts; ++u) {
                for (int v = 0; v < num_verts; ++v) {
                    if ((gt[u] >> v) & 1u) {
                        dual_gt[v] |= static_cast<uint8_t>(1u << u);
                    }
                }
            }
            uint64_t dual_key = canonical_poset_code(dual_gt, num_verts, perms);
            seen_iso_rev.insert(std::min(iso_key, dual_key));
        }
    }

    int num_posets = static_cast<int>(posets.size());
    summary.iso_posets = num_posets;
    summary.iso_rev_posets = static_cast<int>(seen_iso_rev.size());
    summary.iso_pairs = static_cast<uint64_t>(num_posets) * num_graphs;
    summary.iso_rev_pairs = static_cast<uint64_t>(summary.iso_rev_posets) * num_graphs;

    // Precompute matchings of size 2 and 3, 4-cycles, and 6-cycles.
    std::vector<uint32_t> match2_masks;
    for (int ea = 0; ea < num_edges; ++ea) {
        int ua = edges[ea].first, va = edges[ea].second;
        for (int eb = ea + 1; eb < num_edges; ++eb) {
            int ub = edges[eb].first, vb = edges[eb].second;
            if (ub != ua && ub != va && vb != ua && vb != va) {
                match2_masks.push_back((1u << ea) | (1u << eb));
            }
        }
    }

    std::vector<uint32_t> match3_masks;
    if (num_verts == 6) {
        for (int ea = 0; ea < num_edges; ++ea) {
            uint8_t ma = static_cast<uint8_t>((1u << edges[ea].first) | (1u << edges[ea].second));
            for (int eb = ea + 1; eb < num_edges; ++eb) {
                uint8_t mb = static_cast<uint8_t>((1u << edges[eb].first) | (1u << edges[eb].second));
                if (ma & mb) continue;
                uint8_t mab = static_cast<uint8_t>(ma | mb);
                for (int ec = eb + 1; ec < num_edges; ++ec) {
                    uint8_t mc = static_cast<uint8_t>((1u << edges[ec].first) | (1u << edges[ec].second));
                    if ((mab & mc) == 0) {
                        match3_masks.push_back((1u << ea) | (1u << eb) | (1u << ec));
                    }
                }
            }
        }
    }

    std::vector<CycleFour> cycles4;
    if (num_verts >= 4) {
        for (int va = 0; va < num_verts; ++va) {
            for (int vb = va + 1; vb < num_verts; ++vb) {
                for (int vc = vb + 1; vc < num_verts; ++vc) {
                    for (int vd = vc + 1; vd < num_verts; ++vd) {
                        uint32_t comp_bit = 0;
                        if (num_verts == 6) {
                            uint8_t quad_mask = static_cast<uint8_t>(
                                (1u << va) | (1u << vb) | (1u << vc) | (1u << vd));
                            int rem_first = -1, rem_second = -1;
                            for (int rv = 0; rv < 6; ++rv) {
                                if (((quad_mask >> rv) & 1u) == 0) {
                                    if (rem_first < 0) rem_first = rv;
                                    else rem_second = rv;
                                }
                            }
                            comp_bit = 1u << edge_id[rem_first][rem_second];
                        }
                        std::array<std::array<int, 4>, 3> orders = {{
                            {va, vb, vc, vd},
                            {va, vb, vd, vc},
                            {va, vc, vb, vd}
                        }};
                        for (const auto& cyc : orders) {
                            CycleFour item;
                            item.verts = cyc;
                            item.edge_mask = (1u << edge_id[cyc[0]][cyc[1]])
                                           | (1u << edge_id[cyc[1]][cyc[2]])
                                           | (1u << edge_id[cyc[2]][cyc[3]])
                                           | (1u << edge_id[cyc[3]][cyc[0]]);
                            item.comp_edge_mask = comp_bit;
                            cycles4.push_back(item);
                        }
                    }
                }
            }
        }
    }

    std::vector<CycleSix> cycles6;
    if (num_verts == 6) {
        std::array<int, 5> tail = {1, 2, 3, 4, 5};
        do {
            if (tail[0] < tail[4]) {
                CycleSix item;
                item.verts = {0, tail[0], tail[1], tail[2], tail[3], tail[4]};
                uint32_t emask = 0;
                for (int idx = 0; idx < 6; ++idx) {
                    emask |= (1u << edge_id[item.verts[idx]][item.verts[(idx + 1) % 6]]);
                }
                item.edge_mask = emask;
                cycles6.push_back(item);
            }
        } while (std::next_permutation(tail.begin(), tail.end()));
    }

    int num_c4 = static_cast<int>(cycles4.size());
    int num_c6 = static_cast<int>(cycles6.size());

    std::vector<int32_t> ext_counts(num_posets, 0);
    std::vector<std::vector<int32_t>> sum4_table(num_c4, std::vector<int32_t>(num_posets, 0));
    std::vector<std::vector<int32_t>> sum6_table(num_c6, std::vector<int32_t>(num_posets, 0));

    for (int idx = 0; idx < num_posets; ++idx) {
        const auto& gt = posets[idx];
        for (const auto& rank_perm : perms) {
            bool valid_ext = true;
            for (int u = 0; u < num_verts && valid_ext; ++u) {
                uint8_t gu = gt[u];
                while (gu) {
                    int v = std::countr_zero(gu);
                    gu &= static_cast<uint8_t>(gu - 1);
                    if (rank_perm[u] >= rank_perm[v]) {
                        valid_ext = false;
                        break;
                    }
                }
            }
            if (!valid_ext) continue;
            ++ext_counts[idx];

            for (int ci = 0; ci < num_c4; ++ci) {
                const auto& cv = cycles4[ci].verts;
                int prod = 1;
                if (rank_perm[cv[0]] > rank_perm[cv[1]]) prod = -prod;
                if (rank_perm[cv[1]] > rank_perm[cv[2]]) prod = -prod;
                if (rank_perm[cv[2]] > rank_perm[cv[3]]) prod = -prod;
                if (rank_perm[cv[3]] > rank_perm[cv[0]]) prod = -prod;
                sum4_table[ci][idx] += prod;
            }
            for (int ci = 0; ci < num_c6; ++ci) {
                const auto& cv = cycles6[ci].verts;
                int prod = 1;
                if (rank_perm[cv[0]] > rank_perm[cv[1]]) prod = -prod;
                if (rank_perm[cv[1]] > rank_perm[cv[2]]) prod = -prod;
                if (rank_perm[cv[2]] > rank_perm[cv[3]]) prod = -prod;
                if (rank_perm[cv[3]] > rank_perm[cv[4]]) prod = -prod;
                if (rank_perm[cv[4]] > rank_perm[cv[5]]) prod = -prod;
                if (rank_perm[cv[5]] > rank_perm[cv[0]]) prod = -prod;
                sum6_table[ci][idx] += prod;
            }
        }
    }

    // Independent cross-check: verify cycle expansion matches literal Leibniz determinant
    // on complete and deterministic pseudo-random graphs across multiple posets.
    {
        std::vector<std::pair<uint32_t, int>> test_cases;
        test_cases.emplace_back(num_graphs - 1, 0);
        if (num_posets > 1) {
            test_cases.emplace_back(num_graphs - 1, num_posets / 2);
            test_cases.emplace_back(num_graphs - 1, num_posets - 1);
        }
        uint64_t rng_state = 0x9e3779b97f4a7c15ULL ^ static_cast<uint64_t>(num_verts);
        for (int trial = 0; trial < 8 && num_edges > 0; ++trial) {
            rng_state = rng_state * 6364136223846793005ULL + 1442695040888963407ULL;
            uint32_t gmask = static_cast<uint32_t>((rng_state >> 17) & (num_graphs - 1));
            int poset_idx = static_cast<int>((rng_state >> 37) % static_cast<uint64_t>(num_posets));
            test_cases.emplace_back(gmask, poset_idx);
        }

        for (const auto& tc : test_cases) {
            uint32_t gmask = tc.first;
            int idx = tc.second;
            int adj[7][7] = {};
            for (int eid = 0; eid < num_edges; ++eid) {
                if ((gmask >> eid) & 1u) {
                    adj[edges[eid].first][edges[eid].second] = 1;
                    adj[edges[eid].second][edges[eid].first] = 1;
                }
            }
            PolyComplex direct{};
            const auto& gt = posets[idx];
            for (const auto& rank_perm : perms) {
                bool valid_ext = true;
                for (int u = 0; u < num_verts && valid_ext; ++u) {
                    uint8_t gu = gt[u];
                    while (gu) {
                        int v = std::countr_zero(gu);
                        gu &= static_cast<uint8_t>(gu - 1);
                        if (rank_perm[u] >= rank_perm[v]) {
                            valid_ext = false;
                            break;
                        }
                    }
                }
                if (!valid_ext) continue;
                std::array<int, 7> rank_seven{};
                for (int v = 0; v < num_verts; ++v) rank_seven[v] = rank_perm[v];
                add_leibniz_det(num_verts, adj, rank_seven, direct);
            }

            for (int deg = 0; deg <= num_verts; ++deg) {
                if (direct.im[deg] != 0) summary.formula_crosscheck_ok = false;
                if (((num_verts - deg) & 1) && direct.re[deg] != 0) {
                    summary.formula_crosscheck_ok = false;
                }
            }
            int64_t denom = ext_counts[idx];
            if (direct.re[num_verts] != denom) summary.formula_crosscheck_ok = false;
            if (num_verts >= 2) {
                int64_t coef_one = denom * static_cast<int64_t>(std::popcount(gmask));
                if (direct.re[num_verts - 2] != -coef_one) summary.formula_crosscheck_ok = false;
            }
            if (num_verts >= 4) {
                int64_t match_two = 0;
                for (uint32_t mm : match2_masks) {
                    if ((gmask & mm) == mm) ++match_two;
                }
                int64_t cyc4_sum = 0;
                for (int ci = 0; ci < num_c4; ++ci) {
                    if ((gmask & cycles4[ci].edge_mask) == cycles4[ci].edge_mask) {
                        cyc4_sum += sum4_table[ci][idx];
                    }
                }
                int64_t coef_two = denom * match_two - 2 * cyc4_sum;
                if (direct.re[num_verts - 4] != coef_two) summary.formula_crosscheck_ok = false;
            }
            if (num_verts == 6) {
                int64_t match_three = 0;
                for (uint32_t mm : match3_masks) {
                    if ((gmask & mm) == mm) ++match_three;
                }
                int64_t cyc4_comp_sum = 0;
                for (int ci = 0; ci < num_c4; ++ci) {
                    uint32_t need = cycles4[ci].edge_mask | cycles4[ci].comp_edge_mask;
                    if ((gmask & need) == need) cyc4_comp_sum += sum4_table[ci][idx];
                }
                int64_t cyc6_sum = 0;
                for (int ci = 0; ci < num_c6; ++ci) {
                    if ((gmask & cycles6[ci].edge_mask) == cycles6[ci].edge_mask) {
                        cyc6_sum += sum6_table[ci][idx];
                    }
                }
                int64_t coef_three = denom * match_three - 2 * cyc4_comp_sum - 2 * cyc6_sum;
                if (direct.re[0] != -coef_three) summary.formula_crosscheck_ok = false;
            }
        }
    }

    // Exhaustive verification over all 2^(n(n-1)/2) graphs and all posets up to isomorphism.
    std::vector<int32_t> acc_four(num_posets, 0);
    std::vector<int32_t> acc_four_comp(num_posets, 0);
    std::vector<int32_t> acc_six(num_posets, 0);
    int active4[45];
    int active4_comp[45];
    int active6[60];

    for (uint32_t gmask = 0; gmask < num_graphs; ++gmask) {
        int64_t match_one = static_cast<int64_t>(std::popcount(gmask));
        if (num_verts <= 3) {
            for (int idx = 0; idx < num_posets; ++idx) {
                int64_t denom = ext_counts[idx];
                if (denom <= 0 || denom * match_one < 0) {
                    ++summary.nonreal_pairs;
                }
            }
            continue;
        }

        int64_t match_two = 0;
        for (uint32_t mm : match2_masks) {
            if ((gmask & mm) == mm) ++match_two;
        }

        int cnt4 = 0;
        int cnt4_comp = 0;
        for (int ci = 0; ci < num_c4; ++ci) {
            if ((gmask & cycles4[ci].edge_mask) == cycles4[ci].edge_mask) {
                active4[cnt4++] = ci;
                if (num_verts == 6 && (gmask & cycles4[ci].comp_edge_mask) != 0) {
                    active4_comp[cnt4_comp++] = ci;
                }
            }
        }

        std::fill(acc_four.begin(), acc_four.end(), 0);
        for (int ak = 0; ak < cnt4; ++ak) {
            const auto& row = sum4_table[active4[ak]];
            for (int idx = 0; idx < num_posets; ++idx) {
                acc_four[idx] += row[idx];
            }
        }

        if (num_verts == 4 || num_verts == 5) {
            for (int idx = 0; idx < num_posets; ++idx) {
                int64_t denom = ext_counts[idx];
                int64_t coef_one = denom * match_one;
                int64_t coef_two = denom * match_two - 2LL * acc_four[idx];
                if (!check_quad_real_nonneg(denom, coef_one, coef_two)) {
                    ++summary.nonreal_pairs;
                }
            }
        } else {
            int64_t match_three = 0;
            for (uint32_t mm : match3_masks) {
                if ((gmask & mm) == mm) ++match_three;
            }
            int cnt6 = 0;
            for (int ci = 0; ci < num_c6; ++ci) {
                if ((gmask & cycles6[ci].edge_mask) == cycles6[ci].edge_mask) {
                    active6[cnt6++] = ci;
                }
            }

            std::fill(acc_four_comp.begin(), acc_four_comp.end(), 0);
            for (int ak = 0; ak < cnt4_comp; ++ak) {
                const auto& row = sum4_table[active4_comp[ak]];
                for (int idx = 0; idx < num_posets; ++idx) {
                    acc_four_comp[idx] += row[idx];
                }
            }

            std::fill(acc_six.begin(), acc_six.end(), 0);
            for (int ak = 0; ak < cnt6; ++ak) {
                const auto& row = sum6_table[active6[ak]];
                for (int idx = 0; idx < num_posets; ++idx) {
                    acc_six[idx] += row[idx];
                }
            }

            for (int idx = 0; idx < num_posets; ++idx) {
                int64_t denom = ext_counts[idx];
                int64_t coef_one = denom * match_one;
                int64_t coef_two = denom * match_two - 2LL * acc_four[idx];
                int64_t coef_three = denom * match_three
                                   - 2LL * acc_four_comp[idx]
                                   - 2LL * acc_six[idx];
                if (!check_cubic_real_nonneg(denom, coef_one, coef_two, coef_three)) {
                    ++summary.nonreal_pairs;
                }
                if (gmask == num_graphs - 1 && idx == 0) {
                    summary.sample_denom = denom;
                    summary.sample_one = coef_one;
                    summary.sample_two = coef_two;
                    summary.sample_three = coef_three;
                }
            }
        }
    }

    return summary;
}

struct SevenVertexResult {
    bool valid_poset = false;
    bool all_relations_are_edges = false;
    bool exact_poly_form = false;
    int64_t ext_count = 0;
    int64_t coef_one = 0;
    int64_t coef_two = 0;
    int64_t coef_three = 0;
    BigInt disc = 0;
    bool is_real_rooted = false;
};

SevenVertexResult analyze_seven_vertex_pair(
    const std::vector<std::pair<int, int>>& edge_list,
    const std::vector<std::pair<int, int>>& gen_relations) {
    SevenVertexResult res;
    int adj[7][7] = {};
    for (const auto& ed : edge_list) {
        adj[ed.first][ed.second] = 1;
        adj[ed.second][ed.first] = 1;
    }

    int tc[7][7] = {};
    for (const auto& rel : gen_relations) {
        tc[rel.first][rel.second] = 1;
    }
    for (int mid = 0; mid < 7; ++mid) {
        for (int src = 0; src < 7; ++src) {
            if (!tc[src][mid]) continue;
            for (int dst = 0; dst < 7; ++dst) {
                if (tc[mid][dst]) tc[src][dst] = 1;
            }
        }
    }

    res.valid_poset = true;
    res.all_relations_are_edges = true;
    for (int u = 0; u < 7; ++u) {
        if (tc[u][u]) res.valid_poset = false;
        for (int v = 0; v < 7; ++v) {
            if (tc[u][v] && !adj[u][v]) res.all_relations_are_edges = false;
        }
    }
    if (!res.valid_poset) return res;

    PolyComplex total{};
    std::array<int, 7> rank_of = {0, 1, 2, 3, 4, 5, 6};
    do {
        bool valid_ext = true;
        for (int u = 0; u < 7 && valid_ext; ++u) {
            for (int v = 0; v < 7; ++v) {
                if (tc[u][v] && rank_of[u] >= rank_of[v]) {
                    valid_ext = false;
                    break;
                }
            }
        }
        if (!valid_ext) continue;
        ++res.ext_count;
        add_leibniz_det(7, adj, rank_of, total);
    } while (std::next_permutation(rank_of.begin(), rank_of.end()));

    res.exact_poly_form = true;
    for (int deg = 0; deg <= 7; ++deg) {
        if (total.im[deg] != 0) res.exact_poly_form = false;
    }
    if (total.re[0] != 0 || total.re[2] != 0 || total.re[4] != 0 || total.re[6] != 0) {
        res.exact_poly_form = false;
    }
    if (total.re[7] != res.ext_count) {
        res.exact_poly_form = false;
    }

    res.coef_one = -total.re[5];
    res.coef_two = total.re[3];
    res.coef_three = -total.re[1];
    res.disc = cubic_discriminant(res.ext_count, res.coef_one, res.coef_two, res.coef_three);
    res.is_real_rooted = check_cubic_real_nonneg(
        res.ext_count, res.coef_one, res.coef_two, res.coef_three);
    return res;
}

int main() {
    std::vector<SmallOrderSummary> summaries;
    bool all_crosschecks_ok = true;
    uint64_t total_nonreal_small = 0;
    uint64_t total_iso_pairs_small = 0;

    for (int n = 1; n <= 6; ++n) {
        SmallOrderSummary sm = check_small_order(n);
        summaries.push_back(sm);
        if (!sm.formula_crosscheck_ok) all_crosschecks_ok = false;
        total_nonreal_small += sm.nonreal_pairs;
        total_iso_pairs_small += sm.iso_pairs;
        std::cout << "n=" << n
                  << " iso_posets=" << sm.iso_posets
                  << " iso_rev_posets=" << sm.iso_rev_posets
                  << " iso_pairs=" << sm.iso_pairs
                  << " iso_rev_pairs=" << sm.iso_rev_pairs
                  << " nonreal=" << sm.nonreal_pairs
                  << " crosscheck=" << (sm.formula_crosscheck_ok ? "OK" : "FAIL")
                  << "\n";
    }

    // Explicit 7-vertex counterexample from Section 2 / Proposition 3(b).
    const std::vector<std::pair<int, int>> seven_edges = {
        {0, 3}, {1, 3}, {2, 3},
        {0, 4}, {1, 4}, {2, 4}, {3, 4},
        {0, 5}, {1, 5}, {2, 5}, {4, 5},
        {0, 6}, {1, 6}, {2, 6}, {3, 6}, {5, 6}
    };
    const std::vector<std::pair<int, int>> seven_rels = {
        {1, 3}, {1, 5}, {2, 3}, {2, 5}, {0, 5}, {3, 4}, {3, 6}, {5, 6}
    };

    SevenVertexResult seven_res = analyze_seven_vertex_pair(seven_edges, seven_rels);
    int64_t gcd_seven = std::gcd(std::gcd(seven_res.ext_count, seven_res.coef_one),
                                 std::gcd(seven_res.coef_two, seven_res.coef_three));
    int64_t red_denom = gcd_seven > 0 ? seven_res.ext_count / gcd_seven : 0;
    int64_t red_one = gcd_seven > 0 ? seven_res.coef_one / gcd_seven : 0;
    int64_t red_two = gcd_seven > 0 ? seven_res.coef_two / gcd_seven : 0;
    int64_t red_three = gcd_seven > 0 ? seven_res.coef_three / gcd_seven : 0;

    std::cout << "n=7 witness: valid_poset=" << seven_res.valid_poset
              << " all_rel_edges=" << seven_res.all_relations_are_edges
              << " ext=" << seven_res.ext_count
              << " reduced=(" << red_denom << "," << red_one << "," << red_two << "," << red_three << ")"
              << " disc=" << bigint_to_string(seven_res.disc)
              << " real_rooted=" << (seven_res.is_real_rooted ? "YES" : "NO")
              << "\n";

    // Negative Control A: corrupt the 7-vertex partial order by deleting relations
    // so only the 3-element chain 1 < 3 < 4 remains (4 free vertices); it must be
    // rejected as a counterexample (i.e., found real-rooted by the same checker).
    const std::vector<std::pair<int, int>> corrupt_seven_rels = {
        {1, 3}, {3, 4}
    };
    SevenVertexResult ctrl_seven = analyze_seven_vertex_pair(seven_edges, corrupt_seven_rels);
    bool ctrl_seven_rejected = ctrl_seven.valid_poset
                            && ctrl_seven.exact_poly_form
                            && ctrl_seven.is_real_rooted;

    // Negative Control B: take the real-rooted n=6 complete-graph antichain polynomial
    // and shift its constant term upward by 1000 * denom; the cubic real-rootedness
    // checker must reject it.
    const SmallOrderSummary& sum_six = summaries.back();
    bool base_six_ok = check_cubic_real_nonneg(
        sum_six.sample_denom, sum_six.sample_one, sum_six.sample_two, sum_six.sample_three);
    bool ctrl_six_rejected = base_six_ok && !check_cubic_real_nonneg(
        sum_six.sample_denom,
        sum_six.sample_one,
        sum_six.sample_two,
        sum_six.sample_three + 1000 * sum_six.sample_denom);

    bool control_rejected = ctrl_seven_rejected && ctrl_six_rejected;

    std::cout << "control_A (corrupted n=7 poset 1<3<4): ext=" << ctrl_seven.ext_count
              << " disc=" << bigint_to_string(ctrl_seven.disc)
              << " rejected_as_counterexample=" << (ctrl_seven_rejected ? "YES" : "NO")
              << "\n";
    std::cout << "control_B (shifted n=6 K6 polynomial): base_ok=" << (base_six_ok ? "YES" : "NO")
              << " rejected_as_real_rooted=" << (ctrl_six_rejected ? "YES" : "NO")
              << "\n";

    bool seven_counterexample_ok = seven_res.valid_poset
                                && seven_res.exact_poly_form
                                && !seven_res.is_real_rooted;
    bool paper_poly_match = (seven_res.ext_count == 38
                          && red_denom == 19
                          && red_one == 304
                          && red_two == 260
                          && red_three == 64);
    bool claim_holds = all_crosschecks_ok
                    && (total_nonreal_small == 0)
                    && seven_counterexample_ok;

    std::ostringstream nums;
    nums << "n=1..6 iso_posets=[";
    for (size_t idx = 0; idx < summaries.size(); ++idx) {
        if (idx) nums << ",";
        nums << summaries[idx].iso_posets;
    }
    nums << "] iso_rev_posets=[";
    for (size_t idx = 0; idx < summaries.size(); ++idx) {
        if (idx) nums << ",";
        nums << summaries[idx].iso_rev_posets;
    }
    nums << "] iso_rev_pairs_4_5_6=["
         << summaries[3].iso_rev_pairs << ","
         << summaries[4].iso_rev_pairs << ","
         << summaries[5].iso_rev_pairs << "] "
         << "total_iso_pairs_le_6=" << total_iso_pairs_small
         << " nonreal_le_6=" << total_nonreal_small
         << " n7_ext=" << seven_res.ext_count
         << " n7_reduced_poly=" << red_denom << "y^3-" << red_one << "y^2+" << red_two << "y-" << red_three
         << " n7_disc=" << bigint_to_string(seven_res.disc)
         << " n7_matches_prop_small_b=" << (paper_poly_match ? "true" : "false")
         << " ctrl_n7_ext=" << ctrl_seven.ext_count;

    std::cout << "{\"result\": \"" << (claim_holds ? "HOLDS" : "FAILS") << "\", "
              << "\"checked\": \"Exhaustive check of all partial orders (up to isomorphism) and all labelled simple graphs for n=1..6 (exact discriminants cross-checked against direct Leibniz determinants), plus direct Leibniz determinant check over all linear extensions of the explicit n=7 counterexample from Section 2\", "
              << "\"not_checked\": \"Exhaustive census of all 2.27e9 pairs at n=7 (not required to verify that the smallest counterexample size is 7) and general infinite theorems\", "
              << "\"control\": \"" << (control_rejected ? "REJECTED" : "ACCEPTED") << "\", "
              << "\"numbers\": \"" << nums.str() << "\"}\n";

    return all_crosschecks_ok ? 0 : 1;
}
