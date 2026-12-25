// Independent verifier for:
//   "Removing pawns on three rows: the second player wins only on the 3x3 board"
//
// Verifies BOTH:
//   1. Unbounded Presburger certificate (Proposition 3 (i), (ii), (iii)) for ALL
//      (K; b, c, d) in U with b, c, d >= 0, by an exact Finite Completeness
//      reduction: after fixing residues (rb, rc, rd) mod P = lcm(periods), every
//      atomic inequality of in_Q and has_move_to_Q (using Lemma 5 / exact row-move
//      elimination) has the form L(B, C, D) <= t with |t| <= M0 - 1 for
//      L in {B, C, D, C+D, B+D, C-B, B-C, (C-B)+D, (B-C)+D}. Any (B, C, D) >= 0
//      reduces (preserving all atomic truth values identically) to the finite
//      completeness domain B(M0): min(B,C) <= M0 and either (D <= M0, |C-B| <= 2*M0)
//      or (D <= 2*M0, |C-B| <= M0). Checking every point of B(M0) therefore proves
//      Proposition 3 (i) and (ii) for ALL unbounded b, c, d >= 0 with zero gap.
//   2. Exact game solver on ALL positions of U with at most T = 320 pawns
//      (expected count 93,537,258), cross-checked against a literal brute-force
//      solver up to T = 20 pawns and compared at every single position against Q
//      from ./paper/anc/certificate/candidate.json, plus direct checks of
//      F_3 + D_{2j} (2j <= 154) and the 1-A-column Remark.
//   3. Negative controls: deliberate 1-cell corruptions of Q and a shifted target
//      F_3 + D_{2j+1} are run through the exact same checkers and must be rejected.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace {

// ------------------------ Minimal JSON Parser ------------------------

struct JsonVal {
    enum Type { Null, Bool, Int, Double, String, Array, Object } type = Null;
    bool b = false;
    int64_t i = 0;
    double d = 0.0;
    std::string s;
    std::vector<JsonVal> arr;
    std::map<std::string, JsonVal> obj;
};

struct JsonParser {
    const std::string& src;
    size_t pos = 0;
    std::string err;

    explicit JsonParser(const std::string& s) : src(s) {}

    void skip_ws() {
        while (pos < src.size() && (src[pos] == ' ' || src[pos] == '\t' ||
                                    src[pos] == '\r' || src[pos] == '\n')) {
            ++pos;
        }
    }

    bool parse(JsonVal& out) {
        skip_ws();
        if (!parse_value(out)) return false;
        skip_ws();
        if (pos != src.size()) {
            err = "trailing characters in JSON";
            return false;
        }
        return true;
    }

    bool parse_value(JsonVal& out) {
        skip_ws();
        if (pos >= src.size()) {
            err = "unexpected EOF";
            return false;
        }
        char c = src[pos];
        if (c == '{') return parse_object(out);
        if (c == '[') return parse_array(out);
        if (c == '"') {
            out = JsonVal{};
            out.type = JsonVal::String;
            return parse_string(out.s);
        }
        if (c == 't' && src.compare(pos, 4, "true") == 0) {
            pos += 4;
            out = JsonVal{};
            out.type = JsonVal::Bool;
            out.b = true;
            return true;
        }
        if (c == 'f' && src.compare(pos, 5, "false") == 0) {
            pos += 5;
            out = JsonVal{};
            out.type = JsonVal::Bool;
            out.b = false;
            return true;
        }
        if (c == 'n' && src.compare(pos, 4, "null") == 0) {
            pos += 4;
            out = JsonVal{};
            out.type = JsonVal::Null;
            return true;
        }
        if (c == '-' || (c >= '0' && c <= '9')) return parse_number(out);
        err = std::string("unexpected char '") + c + "'";
        return false;
    }

    bool parse_string(std::string& out) {
        if (pos >= src.size() || src[pos] != '"') {
            err = "expected '\"'";
            return false;
        }
        ++pos;
        out.clear();
        while (pos < src.size()) {
            char c = src[pos++];
            if (c == '"') return true;
            if (c == '\\') {
                if (pos >= src.size()) {
                    err = "unterminated escape";
                    return false;
                }
                char e = src[pos++];
                switch (e) {
                    case '"': out.push_back('"'); break;
                    case '\\': out.push_back('\\'); break;
                    case '/': out.push_back('/'); break;
                    case 'b': out.push_back('\b'); break;
                    case 'f': out.push_back('\f'); break;
                    case 'n': out.push_back('\n'); break;
                    case 'r': out.push_back('\r'); break;
                    case 't': out.push_back('\t'); break;
                    case 'u':
                        if (pos + 4 > src.size()) {
                            err = "bad \\u escape";
                            return false;
                        }
                        pos += 4;
                        out.push_back('?');
                        break;
                    default:
                        err = "unknown escape";
                        return false;
                }
            } else {
                out.push_back(c);
            }
        }
        err = "unterminated string";
        return false;
    }

    bool parse_number(JsonVal& out) {
        size_t start = pos;
        if (src[pos] == '-') ++pos;
        if (pos >= src.size() || src[pos] < '0' || src[pos] > '9') {
            err = "bad number";
            return false;
        }
        while (pos < src.size() && src[pos] >= '0' && src[pos] <= '9') ++pos;
        bool is_float = false;
        if (pos < src.size() && src[pos] == '.') {
            is_float = true;
            ++pos;
            while (pos < src.size() && src[pos] >= '0' && src[pos] <= '9') ++pos;
        }
        if (pos < src.size() && (src[pos] == 'e' || src[pos] == 'E')) {
            is_float = true;
            ++pos;
            if (pos < src.size() && (src[pos] == '+' || src[pos] == '-')) ++pos;
            while (pos < src.size() && src[pos] >= '0' && src[pos] <= '9') ++pos;
        }
        std::string tok = src.substr(start, pos - start);
        out = JsonVal{};
        if (is_float) {
            out.type = JsonVal::Double;
            out.d = std::stod(tok);
        } else {
            out.type = JsonVal::Int;
            out.i = std::stoll(tok);
        }
        return true;
    }

    bool parse_array(JsonVal& out) {
        ++pos; // '['
        out = JsonVal{};
        out.type = JsonVal::Array;
        skip_ws();
        if (pos < src.size() && src[pos] == ']') {
            ++pos;
            return true;
        }
        while (true) {
            JsonVal elem;
            if (!parse_value(elem)) return false;
            out.arr.push_back(std::move(elem));
            skip_ws();
            if (pos >= src.size()) {
                err = "unterminated array";
                return false;
            }
            if (src[pos] == ']') {
                ++pos;
                return true;
            }
            if (src[pos] != ',') {
                err = "expected ',' or ']'";
                return false;
            }
            ++pos;
        }
    }

    bool parse_object(JsonVal& out) {
        ++pos; // '{'
        out = JsonVal{};
        out.type = JsonVal::Object;
        skip_ws();
        if (pos < src.size() && src[pos] == '}') {
            ++pos;
            return true;
        }
        while (true) {
            skip_ws();
            std::string key;
            if (!parse_string(key)) return false;
            skip_ws();
            if (pos >= src.size() || src[pos] != ':') {
                err = "expected ':'";
                return false;
            }
            ++pos;
            JsonVal val;
            if (!parse_value(val)) return false;
            out.obj.emplace(std::move(key), std::move(val));
            skip_ws();
            if (pos >= src.size()) {
                err = "unterminated object";
                return false;
            }
            if (src[pos] == '}') {
                ++pos;
                return true;
            }
            if (src[pos] != ',') {
                err = "expected ',' or '}'";
                return false;
            }
            ++pos;
        }
    }
};

// ------------------------ Math Helpers ------------------------

static inline int floor_div(int a, int b) {
    int q = a / b;
    int r = a % b;
    if (r != 0 && ((r < 0) != (b < 0))) --q;
    return q;
}

static inline int ceil_div(int a, int b) {
    return -floor_div(-a, b);
}

static inline int ceil_cong(int x, int r, int p) {
    int rem = ((r - x) % p + p) % p;
    return x + rem;
}

// ------------------------ Game Structure (Cores & Moves) ------------------------

// Bitmasks for rows: A = 1, B = 2, C = 4.
// A-columns (cores): 1 (A), 3 (AB), 5 (AC), 7 (ABC).
// Non-A columns:     2 (B, count b), 4 (C, count c), 6 (BC, count d).

constexpr int NUM_CORES = 35;
constexpr int A_MASKS[4] = {1, 3, 5, 7};
constexpr int A_WEIGHTS[4] = {1, 2, 2, 3};
constexpr uint16_t INF16 = 65000;

struct Core {
    int c[4]; // counts of A, AB, AC, ABC
    int w;    // pawn weight in core
    int cnt;  // number of A-columns (0..3)
    std::string label;
};

struct PointMove {
    int k2;
    int db, dc, dd;
    bool operator<(const PointMove& o) const {
        if (k2 != o.k2) return k2 < o.k2;
        if (db != o.db) return db < o.db;
        if (dc != o.dc) return dc < o.dc;
        return dd < o.dd;
    }
    bool operator==(const PointMove& o) const {
        return k2 == o.k2 && db == o.db && dc == o.dc && dd == o.dd;
    }
};

struct GameModel {
    std::vector<Core> cores;
    int core_id[4][4][4][4];
    std::vector<PointMove> point_moves[NUM_CORES]; // core-column and row-A moves
    std::vector<int> rowB_targets[NUM_CORES];      // h > 0 row-B core targets
    std::vector<int> rowC_targets[NUM_CORES];      // h > 0 row-C core targets

    GameModel() {
        for (int a = 0; a < 4; ++a)
            for (int b = 0; b < 4; ++b)
                for (int c = 0; c < 4; ++c)
                    for (int d = 0; d < 4; ++d)
                        core_id[a][b][c][d] = -1;

        for (int c0 = 0; c0 <= 3; ++c0) {
            for (int c1 = 0; c1 <= 3 - c0; ++c1) {
                for (int c2 = 0; c2 <= 3 - c0 - c1; ++c2) {
                    for (int c3 = 0; c3 <= 3 - c0 - c1 - c2; ++c3) {
                        Core cr;
                        cr.c[0] = c0; cr.c[1] = c1; cr.c[2] = c2; cr.c[3] = c3;
                        cr.w = c0 * 1 + c1 * 2 + c2 * 2 + c3 * 3;
                        cr.cnt = c0 + c1 + c2 + c3;
                        std::string lbl;
                        for (int i = 0; i < c0; ++i) lbl.push_back('1');
                        for (int i = 0; i < c1; ++i) lbl.push_back('3');
                        for (int i = 0; i < c2; ++i) lbl.push_back('5');
                        for (int i = 0; i < c3; ++i) lbl.push_back('7');
                        cr.label = lbl;
                        cores.push_back(cr);
                    }
                }
            }
        }
        std::sort(cores.begin(), cores.end(), [](const Core& x, const Core& y) {
            if (x.w != y.w) return x.w < y.w;
            if (x.cnt != y.cnt) return x.cnt < y.cnt;
            for (int i = 0; i < 4; ++i)
                if (x.c[i] != y.c[i]) return x.c[i] < y.c[i];
            return false;
        });
        for (int i = 0; i < NUM_CORES; ++i) {
            const auto& cr = cores[i];
            core_id[cr.c[0]][cr.c[1]][cr.c[2]][cr.c[3]] = i;
        }

        // Precompute moves for each core K.
        for (int K = 0; K < NUM_CORES; ++K) {
            const auto& cr = cores[K];
            auto& pms = point_moves[K];

            // 1. Core-column moves: pick one A-column of type t, replace by proper submask sub.
            for (int t = 0; t < 4; ++t) {
                if (cr.c[t] == 0) continue;
                int m = A_MASKS[t];
                for (int sub = 0; sub < m; ++sub) {
                    if ((sub & m) != sub) continue;
                    int nc[4] = {cr.c[0], cr.c[1], cr.c[2], cr.c[3]};
                    nc[t]--;
                    int db = 0, dc = 0, dd = 0;
                    if (sub & 1) {
                        int t2 = (sub == 1) ? 0 : (sub == 3) ? 1 : (sub == 5) ? 2 : 3;
                        nc[t2]++;
                    } else if (sub == 2) {
                        db = 1;
                    } else if (sub == 4) {
                        dc = 1;
                    } else if (sub == 6) {
                        dd = 1;
                    }
                    int k2 = core_id[nc[0]][nc[1]][nc[2]][nc[3]];
                    pms.push_back({k2, db, dc, dd});
                }
            }

            // 2. Row-A moves: remove A (bit 0) from a nonempty sub-multiset of K.
            for (int r0 = 0; r0 <= cr.c[0]; ++r0)
                for (int r1 = 0; r1 <= cr.c[1]; ++r1)
                    for (int r2 = 0; r2 <= cr.c[2]; ++r2)
                        for (int r3 = 0; r3 <= cr.c[3]; ++r3) {
                            if (r0 + r1 + r2 + r3 == 0) continue;
                            int k2 = core_id[cr.c[0] - r0][cr.c[1] - r1][cr.c[2] - r2][cr.c[3] - r3];
                            // A -> empty, AB -> B (+db), AC -> C (+dc), ABC -> BC (+dd)
                            pms.push_back({k2, r1, r2, r3});
                        }

            std::sort(pms.begin(), pms.end());
            pms.erase(std::unique(pms.begin(), pms.end()), pms.end());

            // 3. Row-B core transitions (h > 0): remove B (bit 1) from AB->A and ABC->AC.
            auto& rbt = rowB_targets[K];
            for (int r1 = 0; r1 <= cr.c[1]; ++r1) {
                for (int r3 = 0; r3 <= cr.c[3]; ++r3) {
                    if (r1 + r3 == 0) continue;
                    int k2 = core_id[cr.c[0] + r1][cr.c[1] - r1][cr.c[2] + r3][cr.c[3] - r3];
                    rbt.push_back(k2);
                }
            }
            std::sort(rbt.begin(), rbt.end());
            rbt.erase(std::unique(rbt.begin(), rbt.end()), rbt.end());

            // 4. Row-C core transitions (h > 0): remove C (bit 2) from AC->A and ABC->AB.
            auto& rct = rowC_targets[K];
            for (int r2 = 0; r2 <= cr.c[2]; ++r2) {
                for (int r3 = 0; r3 <= cr.c[3]; ++r3) {
                    if (r2 + r3 == 0) continue;
                    int k2 = core_id[cr.c[0] + r2][cr.c[1] + r3][cr.c[2] - r2][cr.c[3] - r3];
                    rct.push_back(k2);
                }
            }
            std::sort(rct.begin(), rct.end());
            rct.erase(std::unique(rct.begin(), rct.end()), rct.end());
        }
    }

    int parse_core_key(const std::string& key) const {
        if (key.empty()) return core_id[0][0][0][0];
        int cnt[4] = {0, 0, 0, 0};
        bool has_digit = false, has_alpha = false;
        for (char ch : key) {
            if (ch >= '0' && ch <= '9') has_digit = true;
            if ((ch >= 'A' && ch <= 'Z') || (ch >= 'a' && ch <= 'z')) has_alpha = true;
        }
        if (has_digit && !has_alpha) {
            for (char ch : key) {
                if (ch == ',' || ch == ' ' || ch == '-' || ch == '+' || ch == '_') continue;
                if (ch == '1') cnt[0]++;
                else if (ch == '3') cnt[1]++;
                else if (ch == '5') cnt[2]++;
                else if (ch == '7') cnt[3]++;
                else return -1;
            }
        } else if (has_alpha && !has_digit) {
            std::string tok;
            auto flush = [&]() -> bool {
                if (tok.empty()) return true;
                if (tok == "A") cnt[0]++;
                else if (tok == "AB" || tok == "BA") cnt[1]++;
                else if (tok == "AC" || tok == "CA") cnt[2]++;
                else if (tok == "ABC" || tok == "ACB" || tok == "BAC" ||
                         tok == "BCA" || tok == "CAB" || tok == "CBA") cnt[3]++;
                else return false;
                tok.clear();
                return true;
            };
            for (char ch : key) {
                if (ch >= 'A' && ch <= 'Z') tok.push_back(ch);
                else if (ch >= 'a' && ch <= 'z') tok.push_back((char)(ch - 'a' + 'A'));
                else if (ch == ',' || ch == ' ' || ch == '-' || ch == '+' || ch == '_') {
                    if (!flush()) return false;
                } else return -1;
            }
            if (!flush()) return -1;
        } else {
            return -1;
        }
        if (cnt[0] + cnt[1] + cnt[2] + cnt[3] > 3) return -1;
        return core_id[cnt[0]][cnt[1]][cnt[2]][cnt[3]];
    }
};

// ------------------------ Certificate Q ------------------------

struct Diag {
    int k = 0;
    int p = 1;
    int nb = 0;
    int nd = 0;
    int d_stride = 1;
    std::vector<std::pair<int, int>> cells;
    std::vector<uint8_t> grid; // (nb + p) x (nd + p)

    inline bool contains(int b, int d) const {
        int bb = (b < nb) ? b : (nb + (b - nb) % p);
        int dd = (d < nd) ? d : (nd + (d - nd) % p);
        return grid[bb * d_stride + dd] != 0;
    }
};

struct CertQ {
    std::vector<Diag> diags[NUM_CORES];
    std::vector<int> diag_idx[NUM_CORES]; // offset by K_max
    int K_max = 0;
    int P = 1;
    int max_nb = 0;
    int max_nd = 0;
    int total_diags = 0;
    int total_cells = 0;
    bool all_periods_div_24 = true;

    void rebuild_index() {
        K_max = 0;
        P = 1;
        max_nb = 0;
        max_nd = 0;
        total_diags = 0;
        total_cells = 0;
        all_periods_div_24 = true;
        for (int K = 0; K < NUM_CORES; ++K) {
            for (const auto& dg : diags[K]) {
                K_max = std::max(K_max, std::abs(dg.k));
                P = (int)std::lcm((int64_t)P, (int64_t)dg.p);
                max_nb = std::max(max_nb, dg.nb);
                max_nd = std::max(max_nd, dg.nd);
                total_diags++;
                total_cells += (int)dg.cells.size();
                if (24 % dg.p != 0) all_periods_div_24 = false;
            }
        }
        for (int K = 0; K < NUM_CORES; ++K) {
            diag_idx[K].assign(2 * K_max + 1, -1);
            for (int i = 0; i < (int)diags[K].size(); ++i) {
                diag_idx[K][diags[K][i].k + K_max] = i;
            }
        }
    }

    inline bool in_Q(int K, int b, int c, int d) const {
        if (b < 0 || c < 0 || d < 0) return false;
        int k = c - b;
        if (k < -K_max || k > K_max) return false;
        int idx = diag_idx[K][k + K_max];
        if (idx < 0) return false;
        return diags[K][idx].contains(b, d);
    }

    bool load_from_file(const std::string& path, const GameModel& gm, std::string& err) {
        std::ifstream ifs(path);
        if (!ifs) {
            err = "cannot open " + path;
            return false;
        }
        std::ostringstream oss;
        oss << ifs.rdbuf();
        std::string text = oss.str();

        JsonVal root;
        JsonParser parser(text);
        if (!parser.parse(root)) {
            err = "JSON parse error: " + parser.err;
            return false;
        }
        if (root.type != JsonVal::Object || root.obj.find("cores") == root.obj.end()) {
            err = "JSON missing top-level 'cores' object";
            return false;
        }
        const JsonVal& jcores = root.obj.at("cores");
        if (jcores.type != JsonVal::Object) {
            err = "'cores' is not an object";
            return false;
        }

        std::array<bool, NUM_CORES> seen{};
        for (const auto& [kstr, jdiags] : jcores.obj) {
            int K = gm.parse_core_key(kstr);
            if (K < 0 || K >= NUM_CORES) {
                err = "unrecognized core key: '" + kstr + "'";
                return false;
            }
            if (seen[K]) {
                err = "duplicate core key: '" + kstr + "'";
                return false;
            }
            seen[K] = true;
            if (jdiags.type != JsonVal::Object) {
                err = "diagonals for core '" + kstr + "' not an object";
                return false;
            }
            for (const auto& [dstr, jd] : jdiags.obj) {
                int diag_k = std::stoi(dstr);
                if (jd.type != JsonVal::Object) {
                    err = "diagonal entry not an object";
                    return false;
                }
                Diag dg;
                dg.k = diag_k;
                if (jd.obj.find("p") == jd.obj.end() ||
                    jd.obj.find("nb") == jd.obj.end() ||
                    jd.obj.find("nd") == jd.obj.end() ||
                    jd.obj.find("cells") == jd.obj.end()) {
                    err = "diagonal missing p/nb/nd/cells";
                    return false;
                }
                dg.p = (int)jd.obj.at("p").i;
                dg.nb = (int)jd.obj.at("nb").i;
                dg.nd = (int)jd.obj.at("nd").i;
                if (dg.p <= 0 || dg.nb < 0 || dg.nd < 0) {
                    err = "invalid p/nb/nd";
                    return false;
                }
                dg.d_stride = dg.nd + dg.p;
                dg.grid.assign((size_t)(dg.nb + dg.p) * (size_t)dg.d_stride, 0);
                const JsonVal& jcells = jd.obj.at("cells");
                if (jcells.type != JsonVal::Array) {
                    err = "'cells' is not an array";
                    return false;
                }
                for (const auto& jc : jcells.arr) {
                    if (jc.type != JsonVal::Array || jc.arr.size() != 2) {
                        err = "cell is not a 2-element array";
                        return false;
                    }
                    int bb = (int)jc.arr[0].i;
                    int dd = (int)jc.arr[1].i;
                    if (bb < 0 || bb >= dg.nb + dg.p || dd < 0 || dd >= dg.nd + dg.p) {
                        err = "cell out of reduced range [0, N + p)";
                        return false;
                    }
                    dg.cells.emplace_back(bb, dd);
                    dg.grid[bb * dg.d_stride + dd] = 1;
                }
                diags[K].push_back(std::move(dg));
            }
        }
        for (int K = 0; K < NUM_CORES; ++K) {
            if (!seen[K]) {
                err = "missing core in candidate.json: " + gm.cores[K].label;
                return false;
            }
        }
        rebuild_index();
        return true;
    }
};

// ------------------------ Unbounded Presburger Certificate Verifier ------------------------

// Compute exact M0 = 1 + max |t| over ALL atomic inequalities L(B, C, D) <= t
// (for L in {B, C, D, C+D, B+D, C-B, B-C, (C-B)+D, (B-C)+D}) arising in
// in_Q(K; b, c, d) and has_move_to_Q(K; b, c, d) when b = P*B + rb, c = P*C + rc, d = P*D + rd.
int compute_completeness_M0(const GameModel& gm, const CertQ& Q) {
    const int P = Q.P;
    int max_abs_t = 0;
    auto rec_le = [&](int m) { max_abs_t = std::max(max_abs_t, std::abs(m)); };
    auto rec_ge = [&](int m) { max_abs_t = std::max(max_abs_t, std::abs(m - 1)); };
    auto rec_eq = [&](int m) { rec_le(m); rec_ge(m); };

    const int ext[2] = {0, P - 1};

    // 1. in_Q and point-move inequalities
    for (int K = 0; K < NUM_CORES; ++K) {
        for (const auto& dg : Q.diags[K]) {
            for (int rb : ext) {
                for (int rc : ext) {
                    int num = dg.k - (rc - rb);
                    rec_eq(floor_div(num, P));
                    rec_eq(ceil_div(num, P));
                }
                if (dg.nb > 0) rec_le(floor_div(dg.nb - 1 - rb, P));
            }
            for (int rd : ext) {
                if (dg.nd > 0) rec_le(floor_div(dg.nd - 1 - rd, P));
            }
        }
        // Point moves: non-core (0,0,-1) plus point_moves[K]
        for (int rd : ext) rec_ge(ceil_div(1 - rd, P));
        for (const auto& pm : gm.point_moves[K]) {
            for (const auto& dg : Q.diags[pm.k2]) {
                for (int rb : ext) {
                    for (int rc : ext) {
                        int num = dg.k - (pm.dc - pm.db) - (rc - rb);
                        rec_eq(floor_div(num, P));
                        rec_eq(ceil_div(num, P));
                    }
                    if (dg.nb > 0) rec_le(floor_div(dg.nb - 1 - pm.db - rb, P));
                }
                for (int rd : ext) {
                    if (dg.nd > 0) rec_le(floor_div(dg.nd - 1 - pm.dd - rd, P));
                }
            }
        }
    }

    // 2. Row-B and Row-C moves to every diagonal and cell of Q
    for (int K2 = 0; K2 < NUM_CORES; ++K2) {
        for (const auto& dg : Q.diags[K2]) {
            const int k = dg.k, p = dg.p, nb = dg.nb, nd = dg.nd;
            // Non-emptiness t + h > 0 for h in {0, 3}
            for (int h : {0, 3}) {
                for (int rb : ext) {
                    for (int rc : ext) {
                        // Row-B: c - b <= k + h - 1
                        rec_le(floor_div(k + h - 1 - rc + rb, P));
                        // Row-C: c - b >= k - h + 1
                        rec_ge(ceil_div(k - h + 1 - rc + rb, P));
                    }
                }
            }
            for (const auto& [bb, dd] : dg.cells) {
                // --- Row-B ---
                if (bb < nb && dd < nd) {
                    for (int rc : ext) {
                        rec_le(floor_div(bb + k - rc, P));
                        for (int rd : ext) {
                            int num = bb + dd + k - rc - rd;
                            rec_eq(floor_div(num, P));
                            rec_eq(ceil_div(num, P));
                        }
                    }
                    for (int rb : ext) rec_ge(ceil_div(bb - rb, P));
                } else if (bb < nb && dd >= nd) {
                    for (int rc : ext) {
                        rec_le(floor_div(bb + k - rc, P));
                        for (int rd : ext) rec_ge(ceil_div(bb + dd + k - rc - rd, P));
                    }
                    for (int rb : ext) rec_ge(ceil_div(bb - rb, P));
                } else if (bb >= nb && dd < nd) {
                    int A0 = std::max(0, std::max(-k, bb));
                    for (int rc : ext) {
                        for (int rd : ext) {
                            rec_ge(ceil_div(A0 + dd + k - rc - rd, P));
                            for (int rb : ext) {
                                rec_le(floor_div(k + dd - rc + rb - rd, P));
                            }
                        }
                    }
                    for (int rd : ext) rec_ge(ceil_div(dd - rd, P));
                } else { // 2D periodic
                    int A0p = ceil_cong(std::max(0, std::max(-k, bb)), bb, p);
                    for (int rb : ext) rec_ge(ceil_div(A0p - rb, P));
                    for (int rc : ext)
                        for (int rd : ext)
                            rec_ge(ceil_div(A0p + dd + k - rc - rd, P));
                    for (int rc = 0; rc < P; ++rc) {
                        int A1p = ceil_cong(rc - k, bb, p);
                        for (int rb : ext) rec_le(floor_div(rb - A1p, P));
                        for (int rd : ext) rec_ge(ceil_div(A1p + dd + k - rc - rd, P));
                    }
                }

                // --- Row-C ---
                if (bb < nb && dd < nd) {
                    for (int rb : ext) {
                        rec_le(floor_div(bb - rb, P));
                        for (int rd : ext) {
                            int num = bb + dd - rb - rd;
                            rec_eq(floor_div(num, P));
                            rec_eq(ceil_div(num, P));
                        }
                    }
                    for (int rc : ext) rec_ge(ceil_div(bb + k - rc, P));
                } else if (bb < nb && dd >= nd) {
                    for (int rb : ext) {
                        rec_le(floor_div(bb - rb, P));
                        for (int rd : ext) rec_ge(ceil_div(bb + dd - rb - rd, P));
                    }
                    for (int rc : ext) rec_ge(ceil_div(bb + k - rc, P));
                } else if (bb >= nb && dd < nd) {
                    int A0 = std::max(0, std::max(-k, bb));
                    for (int rb : ext) {
                        for (int rd : ext) {
                            rec_ge(ceil_div(A0 + dd - rb - rd, P));
                            for (int rc : ext) {
                                rec_le(floor_div(dd - k - rb + rc - rd, P));
                            }
                        }
                    }
                    for (int rd : ext) rec_ge(ceil_div(dd - rd, P));
                } else { // 2D periodic
                    int A0p = ceil_cong(std::max(0, std::max(-k, bb)), bb, p);
                    for (int rc : ext) rec_ge(ceil_div(A0p + k - rc, P));
                    for (int rb : ext)
                        for (int rd : ext)
                            rec_ge(ceil_div(A0p + dd - rb - rd, P));
                    for (int rb = 0; rb < P; ++rb) {
                        int A1pp = ceil_cong(rb, bb, p);
                        for (int rc : ext) rec_le(floor_div(-k - A1pp + rc, P));
                        for (int rd : ext) rec_ge(ceil_div(A1pp + dd - rb - rd, P));
                    }
                }
            }
        }
    }
    return 1 + max_abs_t;
}

struct CertReport {
    bool ok = false;
    bool prop_i_ii_ok = false;
    bool prop_iii_ok = false;
    int P = 0;
    int M0 = 0;
    int b_max = 0;
    int d_max = 0;
    uint64_t states_covered = 0;
    std::string fail_reason;
};

CertReport verify_certificate_unbounded(const GameModel& gm, const CertQ& Q) {
    CertReport rep;
    rep.P = Q.P;
    rep.M0 = compute_completeness_M0(gm, Q);
    const int P = rep.P;
    const int M0 = rep.M0;
    const int b_max = (3 * M0 + 1) * P - 1;
    const int c_max = b_max;
    const int d_max = (2 * M0 + 1) * P - 1;
    const int S_max = b_max + d_max + Q.K_max;
    rep.b_max = b_max;
    rep.d_max = d_max;

    if (b_max >= INF16 - 5 || S_max > 10000) {
        rep.fail_reason = "completeness box too large";
        return rep;
    }

    const size_t D_dim = (size_t)d_max + 1;
    const size_t S_dim = (size_t)S_max + 1;
    const size_t total_tbl = (size_t)NUM_CORES * D_dim * S_dim;
    auto idx3 = [D_dim, S_dim](int K, int d, int S) -> size_t {
        return ((size_t)K * D_dim + (size_t)d) * S_dim + (size_t)S;
    };

    std::vector<uint16_t> Bmin_eq(total_tbl, INF16);
    std::vector<uint16_t> Cmin_eq(total_tbl, INF16);
    std::vector<uint16_t> Bmin(total_tbl, INF16);
    std::vector<uint16_t> Cmin(total_tbl, INF16);

    // Populate Bmin_eq and Cmin_eq directly from Q.
    for (int K = 0; K < NUM_CORES; ++K) {
        for (const auto& dg : Q.diags[K]) {
            const int k = dg.k;
            const int b_lo = std::max(0, -k);
            const int c_lo = std::max(0, k);
            for (int d = 0; d <= d_max; ++d) {
                int dd = (d < dg.nd) ? d : (dg.nd + (d - dg.nd) % dg.p);
                uint16_t* beq_row = &Bmin_eq[idx3(K, d, 0)];
                uint16_t* ceq_row = &Cmin_eq[idx3(K, d, 0)];
                for (int b = b_lo; b <= b_max; ++b) {
                    int bb = (b < dg.nb) ? b : (dg.nb + (b - dg.nb) % dg.p);
                    if (dg.grid[bb * dg.d_stride + dd]) {
                        int S_cd = b + k + d;
                        if (b < beq_row[S_cd]) beq_row[S_cd] = (uint16_t)b;
                    }
                }
                for (int c = c_lo; c <= c_max; ++c) {
                    int b = c - k;
                    int bb = (b < dg.nb) ? b : (dg.nb + (b - dg.nb) % dg.p);
                    if (dg.grid[bb * dg.d_stride + dd]) {
                        int S_bd = b + d;
                        if (c < ceq_row[S_bd]) ceq_row[S_bd] = (uint16_t)c;
                    }
                }
            }
        }
        // Prefix minima over d.
        for (int d = 0; d <= d_max; ++d) {
            const uint16_t* beq = &Bmin_eq[idx3(K, d, 0)];
            const uint16_t* ceq = &Cmin_eq[idx3(K, d, 0)];
            uint16_t* bcur = &Bmin[idx3(K, d, 0)];
            uint16_t* ccur = &Cmin[idx3(K, d, 0)];
            if (d == 0) {
                std::copy(beq, beq + S_dim, bcur);
                std::copy(ceq, ceq + S_dim, ccur);
            } else {
                const uint16_t* bprev = &Bmin[idx3(K, d - 1, 0)];
                const uint16_t* cprev = &Cmin[idx3(K, d - 1, 0)];
                for (size_t S = 0; S < S_dim; ++S) {
                    bcur[S] = std::min(bprev[S], beq[S]);
                    ccur[S] = std::min(cprev[S], ceq[S]);
                }
            }
        }
    }

    // Verify (i) and (ii) on every (K; b, c, d) in the exact completeness domain B(M0).
    std::vector<int> Bmin_any(S_dim);
    std::vector<int> Cmin_any(S_dim);
    uint64_t checked_states = 0;
    bool ok_i_ii = true;

    for (int K = 0; K < NUM_CORES && ok_i_ii; ++K) {
        for (int d = 0; d <= d_max && ok_i_ii; ++d) {
            const int D = d / P;
            const int max_diff = (D <= M0) ? (2 * M0) : M0;
            const int B_hi = (D <= M0) ? (3 * M0) : (2 * M0);
            const int b_lim = (B_hi + 1) * P - 1;

            // Compute exact Row-B and Row-C thresholds for fixed (K, d).
            const uint16_t* beq = &Bmin_eq[idx3(K, d, 0)];
            const uint16_t* ceq = &Cmin_eq[idx3(K, d, 0)];
            const uint16_t* bprev = (d > 0) ? &Bmin[idx3(K, d - 1, 0)] : nullptr;
            const uint16_t* cprev = (d > 0) ? &Cmin[idx3(K, d - 1, 0)] : nullptr;

            for (size_t S = 0; S < S_dim; ++S) {
                int bv = (beq[S] == INF16) ? (int)INF16 : (int)beq[S] + 1;
                if (bprev && bprev[S] < bv) bv = bprev[S];
                Bmin_any[S] = bv;

                int cv = (ceq[S] == INF16) ? (int)INF16 : (int)ceq[S] + 1;
                if (cprev && cprev[S] < cv) cv = cprev[S];
                Cmin_any[S] = cv;
            }
            for (int k2 : gm.rowB_targets[K]) {
                const uint16_t* bt = &Bmin[idx3(k2, d, 0)];
                for (size_t S = 0; S < S_dim; ++S) {
                    if (bt[S] < Bmin_any[S]) Bmin_any[S] = bt[S];
                }
            }
            for (int k2 : gm.rowC_targets[K]) {
                const uint16_t* ct = &Cmin[idx3(k2, d, 0)];
                for (size_t S = 0; S < S_dim; ++S) {
                    if (ct[S] < Cmin_any[S]) Cmin_any[S] = ct[S];
                }
            }

            for (int b = 0; b <= b_lim && ok_i_ii; ++b) {
                const int B = b / P;
                int c_lo, c_hi;
                if (B <= M0) {
                    c_lo = 0;
                    c_hi = (B + max_diff + 1) * P - 1;
                } else {
                    int C_lo = std::max(0, B - max_diff);
                    c_lo = C_lo * P;
                    c_hi = (M0 + 1) * P - 1;
                }
                checked_states += (uint64_t)(c_hi - c_lo + 1);

                const int c_auto = Cmin_any[b + d];

                // Range 1: c in [max(c_lo, c_auto), c_hi] has a Row-C move into Q.
                // Must have (K; b, c, d) NOT in Q.
                int r1_lo = std::max(c_lo, c_auto);
                if (r1_lo <= c_hi) {
                    for (const auto& dg : Q.diags[K]) {
                        int c = b + dg.k;
                        if (c >= r1_lo && c <= c_hi && dg.contains(b, d)) {
                            ok_i_ii = false;
                            std::ostringstream os;
                            os << "Prop 3(i) fail (Row-C Q->Q) at core='" << gm.cores[K].label
                               << "' b=" << b << " c=" << c << " d=" << d;
                            rep.fail_reason = os.str();
                            break;
                        }
                    }
                    if (!ok_i_ii) break;
                }

                // Range 2: c in [c_lo, min(c_hi, c_auto - 1)] has NO Row-C move into Q.
                int r2_hi = std::min(c_hi, c_auto - 1);
                for (int c = c_lo; c <= r2_hi; ++c) {
                    if (b >= Bmin_any[c + d]) {
                        // Has Row-B move into Q; must NOT be in Q.
                        if (std::abs(c - b) <= Q.K_max && Q.in_Q(K, b, c, d)) {
                            ok_i_ii = false;
                            std::ostringstream os;
                            os << "Prop 3(i) fail (Row-B Q->Q) at core='" << gm.cores[K].label
                               << "' b=" << b << " c=" << c << " d=" << d;
                            rep.fail_reason = os.str();
                            break;
                        }
                    } else {
                        // Neither Row-B nor Row-C reaches Q; check point moves.
                        bool pt_win = (d > 0 && Q.in_Q(K, b, c, d - 1));
                        if (!pt_win) {
                            for (const auto& pm : gm.point_moves[K]) {
                                if (Q.in_Q(pm.k2, b + pm.db, c + pm.dc, d + pm.dd)) {
                                    pt_win = true;
                                    break;
                                }
                            }
                        }
                        bool q_here = Q.in_Q(K, b, c, d);
                        if (q_here && pt_win) {
                            ok_i_ii = false;
                            std::ostringstream os;
                            os << "Prop 3(i) fail (Point Q->Q) at core='" << gm.cores[K].label
                               << "' b=" << b << " c=" << c << " d=" << d;
                            rep.fail_reason = os.str();
                            break;
                        }
                        if (!q_here && !pt_win) {
                            ok_i_ii = false;
                            std::ostringstream os;
                            os << "Prop 3(ii) fail (U\\Q has no move to Q) at core='"
                               << gm.cores[K].label << "' b=" << b << " c=" << c << " d=" << d;
                            rep.fail_reason = os.str();
                            break;
                        }
                    }
                }
            }
        }
    }

    rep.states_covered = checked_states;
    rep.prop_i_ii_ok = ok_i_ii;

    // Verify Proposition 3(iii): F_3 + D_d in Q for ALL even d >= 0.
    // Core ABC^3 = (0,0,0,3), diagonal k = 0.
    int K_F3 = gm.core_id[0][0][0][3];
    bool ok_iii = false;
    int idx0 = (0 >= -Q.K_max && 0 <= Q.K_max) ? Q.diag_idx[K_F3][Q.K_max] : -1;
    if (idx0 >= 0) {
        const auto& dg = Q.diags[K_F3][idx0];
        ok_iii = true;
        int d_limit = dg.nd + 2 * dg.p;
        for (int d = 0; d <= d_limit; d += 2) {
            if (!dg.contains(0, d)) {
                ok_iii = false;
                if (rep.fail_reason.empty()) {
                    std::ostringstream os;
                    os << "Prop 3(iii) fail: F_3 + D_" << d << " not in Q";
                    rep.fail_reason = os.str();
                }
                break;
            }
        }
    } else if (rep.fail_reason.empty()) {
        rep.fail_reason = "Prop 3(iii) fail: core ABC^3 missing diagonal k=0";
    }
    rep.prop_iii_ok = ok_iii;
    rep.ok = rep.prop_i_ii_ok && rep.prop_iii_ok;
    return rep;
}

// ------------------------ Exact Game Solver on U (up to T pawns) ------------------------

struct ExactSolver {
    int T = 0;
    std::vector<uint8_t> isP[NUM_CORES];
    std::vector<uint32_t> slice_off[NUM_CORES];
    int M_core[NUM_CORES];
    uint64_t total_positions = 0;
    uint64_t total_P = 0;

    inline uint32_t pos_idx(int K, int b, int c, int d) const {
        int R = M_core[K] - 2 * d;
        return slice_off[K][d] + (uint32_t)(b * (R + 1) - (b * (b - 1)) / 2 + c);
    }

    inline bool get_P(int K, int b, int c, int d) const {
        return isP[K][pos_idx(K, b, c, d)] != 0;
    }

    void solve(const GameModel& gm, int T_cap) {
        T = T_cap;
        total_positions = 0;
        total_P = 0;

        const size_t D_dim = (size_t)(T / 2 + 1);
        const size_t S_dim = (size_t)(T + 1);
        auto idx3 = [D_dim, S_dim](int K, int d, int S) -> size_t {
            return ((size_t)K * D_dim + (size_t)d) * S_dim + (size_t)S;
        };
        std::vector<uint16_t> Bmin((size_t)NUM_CORES * D_dim * S_dim, INF16);
        std::vector<uint16_t> Cmin((size_t)NUM_CORES * D_dim * S_dim, INF16);

        std::vector<uint16_t> Bmin_eq(S_dim);
        std::vector<uint16_t> Cmin_eq(S_dim);
        std::vector<int> Bmin_any_h(S_dim);
        std::vector<int> Cmin_any_h(S_dim);

        for (int K = 0; K < NUM_CORES; ++K) {
            int M = T - gm.cores[K].w;
            M_core[K] = M;
            int max_d = M / 2;
            slice_off[K].resize((size_t)max_d + 2);
            uint32_t off = 0;
            for (int d = 0; d <= max_d; ++d) {
                slice_off[K][d] = off;
                int R = M - 2 * d;
                off += (uint32_t)((R + 1) * (R + 2) / 2);
            }
            slice_off[K][max_d + 1] = off;
            total_positions += off;
            isP[K].assign(off, 0);

            for (int d = 0; d <= max_d; ++d) {
                int R = M - 2 * d;
                std::fill(Bmin_eq.begin(), Bmin_eq.begin() + M + 1, INF16);
                std::fill(Cmin_eq.begin(), Cmin_eq.begin() + M + 1, INF16);

                const uint16_t* bprev = (d > 0) ? &Bmin[idx3(K, d - 1, 0)] : nullptr;
                const uint16_t* cprev = (d > 0) ? &Cmin[idx3(K, d - 1, 0)] : nullptr;
                for (int S = 0; S <= M; ++S) {
                    Bmin_any_h[S] = bprev ? (int)bprev[S] : (int)INF16;
                    Cmin_any_h[S] = cprev ? (int)cprev[S] : (int)INF16;
                }
                for (int k2 : gm.rowB_targets[K]) {
                    const uint16_t* bt = &Bmin[idx3(k2, d, 0)];
                    for (int S = 0; S <= M; ++S) {
                        if (bt[S] < Bmin_any_h[S]) Bmin_any_h[S] = bt[S];
                    }
                }
                for (int k2 : gm.rowC_targets[K]) {
                    const uint16_t* ct = &Cmin[idx3(k2, d, 0)];
                    for (int S = 0; S <= M; ++S) {
                        if (ct[S] < Cmin_any_h[S]) Cmin_any_h[S] = ct[S];
                    }
                }

                for (int b = 0; b <= R; ++b) {
                    int c_max_here = R - b;
                    int c_lim = std::min(c_max_here, Cmin_any_h[b + d] - 1);
                    uint32_t row_base = slice_off[K][d] +
                                        (uint32_t)(b * (R + 1) - (b * (b - 1)) / 2);
                    for (int c = 0; c <= c_lim; ++c) {
                        if (b >= Bmin_any_h[c + d] || b > Bmin_eq[c + d]) continue;
                        if (d > 0 && get_P(K, b, c, d - 1)) continue;
                        bool has_p = false;
                        for (const auto& pm : gm.point_moves[K]) {
                            if (get_P(pm.k2, b + pm.db, c + pm.dc, d + pm.dd)) {
                                has_p = true;
                                break;
                            }
                        }
                        if (has_p) continue;
                        // Found a P-position!
                        isP[K][row_base + (uint32_t)c] = 1;
                        total_P++;
                        if (b < Bmin_eq[c + d]) Bmin_eq[c + d] = (uint16_t)b;
                        if (c < Cmin_eq[b + d]) Cmin_eq[b + d] = (uint16_t)c;
                        break; // Any larger c has a Row-C move (x = c' - c, y = 0, h = 0) here.
                    }
                }

                uint16_t* bcur = &Bmin[idx3(K, d, 0)];
                uint16_t* ccur = &Cmin[idx3(K, d, 0)];
                if (d == 0) {
                    std::copy(Bmin_eq.begin(), Bmin_eq.begin() + M + 1, bcur);
                    std::copy(Cmin_eq.begin(), Cmin_eq.begin() + M + 1, ccur);
                } else {
                    for (int S = 0; S <= M; ++S) {
                        bcur[S] = std::min(bprev[S], Bmin_eq[S]);
                        ccur[S] = std::min(cprev[S], Cmin_eq[S]);
                    }
                }
            }
        }
    }

    uint64_t compare_with_Q(const CertQ& Q, std::string& first_mismatch) const {
        uint64_t mismatches = 0;
        for (int K = 0; K < NUM_CORES; ++K) {
            int M = M_core[K];
            int max_d = M / 2;
            for (int d = 0; d <= max_d; ++d) {
                int R = M - 2 * d;
                uint32_t idx = slice_off[K][d];
                for (int b = 0; b <= R; ++b) {
                    int c_max = R - b;
                    for (int c = 0; c <= c_max; ++c, ++idx) {
                        bool p = (isP[K][idx] != 0);
                        bool q = Q.in_Q(K, b, c, d);
                        if (p != q) {
                            if (mismatches == 0) {
                                std::ostringstream os;
                                os << "K=" << K << " b=" << b << " c=" << c << " d=" << d
                                   << " solver=" << p << " Q=" << q;
                                first_mismatch = os.str();
                            }
                            mismatches++;
                        }
                    }
                }
            }
        }
        return mismatches;
    }
};

// ------------------------ Literal Brute-Force Solver (Cross-Check on T <= 20) ------------------------

uint64_t crosscheck_bruteforce(const GameModel& gm, const ExactSolver& fast, int T_small) {
    // Store P-status in a simple dense 4D table [35][21][21][11].
    std::vector<uint8_t> bf((size_t)NUM_CORES * (T_small + 1) * (T_small + 1) * (T_small / 2 + 1), 0);
    auto bidx = [T_small](int K, int b, int c, int d) -> size_t {
        return (((size_t)K * (T_small + 1) + (size_t)b) * (T_small + 1) + (size_t)c) *
                   (size_t)(T_small / 2 + 1) + (size_t)d;
    };

    uint64_t mismatches = 0;
    uint64_t checked = 0;
    for (int pawns = 0; pawns <= T_small; ++pawns) {
        for (int K = 0; K < NUM_CORES; ++K) {
            int rem = pawns - gm.cores[K].w;
            if (rem < 0) continue;
            const auto& cr = gm.cores[K];
            for (int d = 0; 2 * d <= rem; ++d) {
                int bc = rem - 2 * d;
                for (int b = 0; b <= bc; ++b) {
                    int c = bc - b;
                    bool has_p = false;

                    // 1. Non-core column moves
                    if (b > 0 && bf[bidx(K, b - 1, c, d)]) has_p = true;
                    if (!has_p && c > 0 && bf[bidx(K, b, c - 1, d)]) has_p = true;
                    if (!has_p && d > 0) {
                        if (bf[bidx(K, b, c, d - 1)] ||
                            bf[bidx(K, b + 1, c, d - 1)] ||
                            bf[bidx(K, b, c + 1, d - 1)]) {
                            has_p = true;
                        }
                    }

                    // 2. Core-column moves
                    for (int t = 0; t < 4 && !has_p; ++t) {
                        if (cr.c[t] == 0) continue;
                        int m = A_MASKS[t];
                        for (int sub = 0; sub < m && !has_p; ++sub) {
                            if ((sub & m) != sub) continue;
                            int nc[4] = {cr.c[0], cr.c[1], cr.c[2], cr.c[3]};
                            nc[t]--;
                            int nb = b, nc_ = c, nd = d;
                            if (sub & 1) {
                                int t2 = (sub == 1) ? 0 : (sub == 3) ? 1 : (sub == 5) ? 2 : 3;
                                nc[t2]++;
                            } else if (sub == 2) nb++;
                            else if (sub == 4) nc_++;
                            else if (sub == 6) nd++;
                            int k2 = gm.core_id[nc[0]][nc[1]][nc[2]][nc[3]];
                            if (bf[bidx(k2, nb, nc_, nd)]) has_p = true;
                        }
                    }

                    // 3. Row-A moves
                    for (int r0 = 0; r0 <= cr.c[0] && !has_p; ++r0)
                        for (int r1 = 0; r1 <= cr.c[1] && !has_p; ++r1)
                            for (int r2 = 0; r2 <= cr.c[2] && !has_p; ++r2)
                                for (int r3 = 0; r3 <= cr.c[3] && !has_p; ++r3) {
                                    if (r0 + r1 + r2 + r3 == 0) continue;
                                    int k2 = gm.core_id[cr.c[0] - r0][cr.c[1] - r1]
                                                       [cr.c[2] - r2][cr.c[3] - r3];
                                    if (bf[bidx(k2, b + r1, c + r2, d + r3)]) has_p = true;
                                }

                    // 4. Row-B moves (literal x, y enumeration)
                    for (int r1 = 0; r1 <= cr.c[1] && !has_p; ++r1) {
                        for (int r3 = 0; r3 <= cr.c[3] && !has_p; ++r3) {
                            int h = r1 + r3;
                            int k2 = gm.core_id[cr.c[0] + r1][cr.c[1] - r1]
                                               [cr.c[2] + r3][cr.c[3] - r3];
                            for (int x = 0; x <= b && !has_p; ++x) {
                                for (int y = 0; y <= d && !has_p; ++y) {
                                    if (h + x + y == 0) continue;
                                    if (bf[bidx(k2, b - x, c + y, d - y)]) has_p = true;
                                }
                            }
                        }
                    }

                    // 5. Row-C moves (literal x, y enumeration)
                    for (int r2 = 0; r2 <= cr.c[2] && !has_p; ++r2) {
                        for (int r3 = 0; r3 <= cr.c[3] && !has_p; ++r3) {
                            int h = r2 + r3;
                            int k2 = gm.core_id[cr.c[0] + r2][cr.c[1] + r3]
                                               [cr.c[2] - r2][cr.c[3] - r3];
                            for (int x = 0; x <= c && !has_p; ++x) {
                                for (int y = 0; y <= d && !has_p; ++y) {
                                    if (h + x + y == 0) continue;
                                    if (bf[bidx(k2, b + y, c - x, d - y)]) has_p = true;
                                }
                            }
                        }
                    }

                    uint8_t is_p = has_p ? 0 : 1;
                    bf[bidx(K, b, c, d)] = is_p;
                    checked++;
                    if ((is_p != 0) != fast.get_P(K, b, c, d)) mismatches++;
                }
            }
        }
    }
    std::cerr << "[crosscheck] brute-force vs fast solver up to " << T_small
              << " pawns: checked=" << checked << " mismatches=" << mismatches << "\n";
    return mismatches;
}

uint64_t count_positions_upto(const GameModel& gm, int T) {
    uint64_t tot = 0;
    for (int K = 0; K < NUM_CORES; ++K) {
        int M = T - gm.cores[K].w;
        for (int d = 0; 2 * d <= M; ++d) {
            int R = M - 2 * d;
            tot += (uint64_t)(R + 1) * (uint64_t)(R + 2) / 2;
        }
    }
    return tot;
}

bool check_one_A_remark(const GameModel& gm, const ExactSolver& solver) {
    auto E = [](int b, int c) { return std::abs(b - c) == 1 && (std::min(b, c) % 2 == 0); };
    const int k_empty = gm.core_id[0][0][0][0];
    const int k_A     = gm.core_id[1][0][0][0];
    const int k_AB    = gm.core_id[0][1][0][0];
    const int k_AC    = gm.core_id[0][0][1][0];
    const int k_ABC   = gm.core_id[0][0][0][1];
    int target_cores[5] = {k_empty, k_A, k_AB, k_AC, k_ABC};

    for (int K : target_cores) {
        int M = solver.M_core[K];
        for (int d = 0; 2 * d <= M; ++d) {
            int R = M - 2 * d;
            for (int b = 0; b <= R; ++b) {
                for (int c = 0; c <= R - b; ++c) {
                    bool expected = false;
                    if (K == k_empty) expected = (b == c && d % 2 == 0);
                    else if (K == k_A) expected = (d == 0 && E(b, c)) ||
                                                  (b == c && d % 2 == 1 && (d >= 3 || b % 2 == 1));
                    else if (K == k_AB) expected = (c == b + 2 && d % 2 == 0);
                    else if (K == k_AC) expected = (b == c + 2 && d % 2 == 0);
                    else if (K == k_ABC) expected = (E(b, c) && d % 2 == 1);
                    if (solver.get_P(K, b, c, d) != expected) return false;
                }
            }
        }
    }
    return true;
}

std::string json_escape(const std::string& s) {
    std::string out;
    out.reserve(s.size() + 8);
    for (char c : s) {
        if (c == '"' || c == '\\') { out.push_back('\\'); out.push_back(c); }
        else if (c == '\n') out += "\\n";
        else if (c == '\r') out += "\\r";
        else if (c == '\t') out += "\\t";
        else out.push_back(c);
    }
    return out;
}

} // namespace

int main() {
    auto t0 = std::chrono::steady_clock::now();
    GameModel gm;

    const std::string cert_path = "./paper/anc/certificate/candidate.json";
    CertQ Q;
    std::string load_err;
    if (!Q.load_from_file(cert_path, gm, load_err)) {
        std::cerr << "[ERROR] " << load_err << "\n";
        std::cout << "{\"result\": \"FAILS\", \"checked\": \"failed to load candidate.json\", "
                  << "\"not_checked\": \"certificate and solver comparison\", "
                  << "\"control\": \"REJECTED\", \"numbers\": \"" << json_escape(load_err) << "\"}\n";
        return 0;
    }

    std::cerr << "[cert] loaded " << cert_path
              << ": cores=" << NUM_CORES
              << ", diags=" << Q.total_diags
              << ", cells=" << Q.total_cells
              << ", P=" << Q.P
              << ", K_max=" << Q.K_max
              << ", max_nb=" << Q.max_nb
              << ", max_nd=" << Q.max_nd << "\n";

    // 1. Unbounded Presburger verification of Proposition 3 (i), (ii), (iii).
    auto t1 = std::chrono::steady_clock::now();
    CertReport cert_rep = verify_certificate_unbounded(gm, Q);
    auto t2 = std::chrono::steady_clock::now();
    double cert_sec = std::chrono::duration<double>(t2 - t1).count();
    std::cerr << "[presburger] ok=" << cert_rep.ok
              << " (i&ii=" << cert_rep.prop_i_ii_ok << ", iii=" << cert_rep.prop_iii_ok << ")"
              << " P=" << cert_rep.P << " M0=" << cert_rep.M0
              << " box=(" << cert_rep.b_max << "," << cert_rep.b_max << "," << cert_rep.d_max << ")"
              << " states_covered=" << cert_rep.states_covered
              << " time=" << std::fixed << std::setprecision(2) << cert_sec << "s";
    if (!cert_rep.fail_reason.empty()) std::cerr << " reason=" << cert_rep.fail_reason;
    std::cerr << "\n";

    // 2. Exact game solver on ALL positions of U with <= 320 pawns.
    auto t3 = std::chrono::steady_clock::now();
    ExactSolver solver;
    solver.solve(gm, 320);
    auto t4 = std::chrono::steady_clock::now();
    double solve_sec = std::chrono::duration<double>(t4 - t3).count();

    uint64_t pos_30 = count_positions_upto(gm, 30);
    uint64_t bf_mismatches = crosscheck_bruteforce(gm, solver, 20);
    bool remark_ok = check_one_A_remark(gm, solver);

    std::string first_mismatch;
    uint64_t q_mismatches = solver.compare_with_Q(Q, first_mismatch);
    auto t5 = std::chrono::steady_clock::now();
    double cmp_sec = std::chrono::duration<double>(t5 - t4).count();

    // Check F_3 + D_{2j} directly on exact solver for 2j <= 154 (i.e. 3 x n for odd n <= 157).
    int K_F3 = gm.core_id[0][0][0][3];
    bool f3_even_ok = true;
    int f3_even_count = 0;
    for (int d = 0; d <= 154; d += 2) {
        if (!solver.get_P(K_F3, 0, 0, d)) f3_even_ok = false;
        f3_even_count++;
    }

    std::cerr << "[solver] T=320: positions=" << solver.total_positions
              << " (T=30: " << pos_30 << ")"
              << " P_count=" << solver.total_P
              << " mismatches_vs_Q=" << q_mismatches
              << " remark_1A_ok=" << remark_ok
              << " F3_D2j_ok=" << f3_even_ok << " (" << f3_even_count << " values)"
              << " solve_time=" << solve_sec << "s cmp_time=" << cmp_sec << "s\n";
    if (!first_mismatch.empty()) std::cerr << "[solver] first mismatch: " << first_mismatch << "\n";

    // 3. Negative Controls (run exact same checkers on deliberately corrupted objects / shifted claim).
    // Control A: corrupt 1 cell on core AB (mask '3', diagonal k=2) in Q, leaving ABC^3 intact;
    // must be rejected by BOTH unbounded Presburger checker (Prop 3(i)/(ii)) and exact solver audit.
    CertQ Q_bad_A = Q;
    int K_AB = gm.core_id[0][1][0][0];
    bool mutated_A = false;
    for (auto& dg : Q_bad_A.diags[K_AB]) {
        if (!dg.cells.empty()) {
            auto [bb, dd] = dg.cells[0];
            dg.grid[bb * dg.d_stride + dd] = 0;
            dg.cells.erase(dg.cells.begin());
            mutated_A = true;
            break;
        }
    }
    Q_bad_A.rebuild_index();
    CertReport ctrlA_cert = verify_certificate_unbounded(gm, Q_bad_A);
    std::string ctrlA_mm_str;
    uint64_t ctrlA_solver_mm = solver.compare_with_Q(Q_bad_A, ctrlA_mm_str);
    bool ctrlA_rejected = mutated_A && (!ctrlA_cert.ok) && (ctrlA_solver_mm > 0);

    // Control B: corrupt 1 cell on core ABC^3 diagonal k=0; must be rejected by Prop 3(iii) & solver.
    CertQ Q_bad_B = Q;
    bool mutated_B = false;
    for (auto& dg : Q_bad_B.diags[K_F3]) {
        if (dg.k == 0 && !dg.cells.empty()) {
            auto [bb, dd] = dg.cells[0];
            dg.grid[bb * dg.d_stride + dd] = 0;
            dg.cells.erase(dg.cells.begin());
            mutated_B = true;
            break;
        }
    }
    Q_bad_B.rebuild_index();
    CertReport ctrlB_cert = verify_certificate_unbounded(gm, Q_bad_B);
    bool ctrlB_rejected = mutated_B && (!ctrlB_cert.ok);

    // Control C: shifted claim — check F_3 + D_{2j+1} (odd d) for 0 <= 2j+1 <= 155 on exact solver.
    bool f3_odd_all_P = true;
    for (int d = 1; d <= 155; d += 2) {
        if (!solver.get_P(K_F3, 0, 0, d)) {
            f3_odd_all_P = false;
            break;
        }
    }
    bool ctrlC_rejected = !f3_odd_all_P;

    bool all_controls_rejected = ctrlA_rejected && ctrlB_rejected && ctrlC_rejected;
    auto t6 = std::chrono::steady_clock::now();
    double total_sec = std::chrono::duration<double>(t6 - t0).count();

    std::cerr << "[controls] ctrlA(1-cell AB)=" << (ctrlA_rejected ? "REJECTED" : "ACCEPTED")
              << " (cert_reason='" << ctrlA_cert.fail_reason << "', solver_mm=" << ctrlA_solver_mm << ")"
              << "; ctrlB(1-cell ABC^3)=" << (ctrlB_rejected ? "REJECTED" : "ACCEPTED")
              << " (cert_reason='" << ctrlB_cert.fail_reason << "')"
              << "; ctrlC(shifted F3+D_{2j+1})=" << (ctrlC_rejected ? "REJECTED" : "ACCEPTED")
              << "; total_time=" << total_sec << "s\n";

    // Overall verdict: check every claimed mathematical & numerical assertion strictly.
    bool struct_ok = (Q.total_diags == 144) && (Q.total_cells == 2757) &&
                     (Q.K_max <= 7) && (Q.max_nb <= 16) && (Q.max_nd <= 16) &&
                     Q.all_periods_div_24;
    bool count_ok = (solver.total_positions == 93537258ULL) && (pos_30 == 62863ULL);
    bool holds = cert_rep.ok && struct_ok && count_ok &&
                 (q_mismatches == 0) && (bf_mismatches == 0) &&
                 f3_even_ok && remark_ok;

    std::ostringstream nums;
    nums << "cores=35, diags=" << Q.total_diags
         << ", cells=" << Q.total_cells
         << ", P=" << cert_rep.P
         << ", M0=" << cert_rep.M0
         << ", presburger_states_checked=" << cert_rep.states_covered
         << ", prop3_ok=" << (cert_rep.ok ? "true" : "false")
         << ", pos_T30=" << pos_30
         << ", pos_T320=" << solver.total_positions
         << ", P_T320=" << solver.total_P
         << ", solver_vs_Q_mismatches=" << q_mismatches
         << ", bf_T20_mismatches=" << bf_mismatches
         << ", F3_D2j_ok=" << (f3_even_ok ? "true" : "false")
         << ", remark_1A_ok=" << (remark_ok ? "true" : "false")
         << ", ctrlA_solver_mm=" << ctrlA_solver_mm
         << ", time_s=" << std::fixed << std::setprecision(2) << total_sec;

    std::cout << "{\"result\": \"" << (holds ? "HOLDS" : "FAILS") << "\", "
              << "\"checked\": \"Unbounded Presburger verification of Proposition 3 (i)-(iii) for all b,c,d>=0 via exact finite completeness box B(M0) on candidate.json; exact game solver on all 93,537,258 positions of U with <=320 pawns compared against Q; literal brute-force cross-check up to 20 pawns; F_3+D_{2j} (2j<=154) and 1-A-column Remark\", "
              << "\"not_checked\": \"none\", "
              << "\"control\": \"" << (all_controls_rejected ? "REJECTED" : "ACCEPTED") << "\", "
              << "\"numbers\": \"" << json_escape(nums.str()) << "\"}\n";
    return 0;
}
