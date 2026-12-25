#include <bits/stdc++.h>
using namespace std;

using Tuple = array<int,4>;

vector<Tuple> computeActualR(int r, int c) {
    int R = 2*r, C = 2*c;
    vector<vector<Tuple>> dp(C+1);
    dp[C].push_back({0,0,0,0});
    for (int t=0; t<R; ++t) {
        vector<vector<Tuple>> ndp(C+1);
        for (int last=0; last<=C; ++last) {
            for (const auto& tp : dp[last]) {
                for (int newLen=0; newLen<=last; ++newLen) {
                    int even = (newLen+1)/2;
                    int odd = newLen/2;
                    Tuple nt = tp;
                    if (t%2==0) {
                        nt[0] += even;
                        nt[1] += odd;
                    } else {
                        nt[2] += even;
                        nt[3] += odd;
                    }
                    ndp[newLen].push_back(nt);
                }
            }
        }
        for (int i=0; i<=C; ++i) {
            auto& v = ndp[i];
            sort(v.begin(), v.end());
            v.erase(unique(v.begin(), v.end()), v.end());
        }
        dp = move(ndp);
    }
    set<Tuple> res;
    for (int i=0; i<=C; ++i) {
        for (const auto& tp : dp[i]) res.insert(tp);
    }
    return vector<Tuple>(res.begin(), res.end());
}

// mode: 0 = linear skew only, 1 = linear+diagonal, 2 = linear+diagonal+quadratic
vector<Tuple> conditionSet(int r, int c, int mode) {
    int rc = r*c;
    vector<Tuple> res;
    for (int z00=0; z00<=rc; ++z00)
    for (int z01=0; z01<=rc; ++z01)
    for (int z10=0; z10<=rc; ++z10)
    for (int z11=0; z11<=rc; ++z11) {
        // Full linear skew bounds from Theorem 2.1(2) / 2.3(1):
        // z11 <= z01 <= z00, z11 <= z10 <= z00, z00 <= rc
        if (!(z11 <= z01 && z01 <= z00 && z11 <= z10 && z10 <= z00 && z00 <= rc)) continue;
        if (!(z00 - z01 <= r && z10 - z11 <= r)) continue;
        if (!(z00 - z10 <= c && z01 - z11 <= c)) continue;
        if (mode >= 1) {
            if (!(z00 - z11 <= r + c - 1)) continue;
        }
        if (mode >= 2) {
            int Delta = (z00 + z11) - (z01 + z10);
            int absD = abs(Delta);
            int quad = absD*(absD-1)/2;
            if (!(quad <= min(z11, rc - z00))) continue;
        }
        res.push_back({z00,z01,z10,z11});
    }
    return res;
}

int main() {
    vector<int> rs = {2,4,8};
    vector<int> expected = {52, 988, 24968};
    bool all_ok = true;
    for (size_t idx=0; idx<rs.size(); ++idx) {
        int r = rs[idx];
        int c = r;
        auto actual = computeActualR(r,c);
        auto cond = conditionSet(r,c,2);
        set<Tuple> s1(actual.begin(), actual.end());
        set<Tuple> s2(cond.begin(), cond.end());
        bool eq = (s1 == s2);
        int cnt = s1.size();
        cout << "r=" << r << " actual_count=" << cnt << " expected=" << expected[idx] << " condition_count=" << s2.size() << " equal=" << eq << "\n";
        if (!eq || cnt != expected[idx]) all_ok = false;
    }
    // Check L(16,16) breakdown
    {
        int r=8, c=8;
        auto L = conditionSet(r,c,0);
        auto R = conditionSet(r,c,2);
        set<Tuple> sL(L.begin(), L.end());
        set<Tuple> sR(R.begin(), R.end());
        int Lcnt = sL.size();
        int Rcnt = sR.size();
        int diag_viol = 0, quad_viol = 0, both = 0;
        for (const auto& tp : sL) {
            bool diag_ok = (tp[0] - tp[3] <= r + c - 1);
            int Delta = (tp[0] + tp[3]) - (tp[1] + tp[2]);
            int absD = abs(Delta);
            int quad = absD*(absD-1)/2;
            bool quad_ok = (quad <= min(tp[3], r*c - tp[0]));
            if (!diag_ok) diag_viol++;
            if (!quad_ok) quad_viol++;
            if (!diag_ok && !quad_ok) both++;
        }
        cout << "L(16,16)=" << Lcnt << " expected=27873\n";
        cout << "R(16,16)=" << Rcnt << " expected=24968\n";
        cout << "diag_violations=" << diag_viol << " expected=49\n";
        cout << "quad_violations=" << quad_viol << " expected=2856\n";
        cout << "both_violations=" << both << " expected=0\n";
        if (Lcnt != 27873 || Rcnt != 24968 || diag_viol != 49 || quad_viol != 2856 || both != 0) all_ok = false;
    }
    // Negative control: remove quadratic bound for r=4, must be rejected
    {
        int r=4, c=4;
        auto actual = computeActualR(r,c);
        auto condNoQuad = conditionSet(r,c,1); // linear+diag, no quadratic
        set<Tuple> s1(actual.begin(), actual.end());
        set<Tuple> s2(condNoQuad.begin(), condNoQuad.end());
        bool control_rejected = (s1 != s2);
        cout << "control r=4 no-quad: actual=" << s1.size() << " condNoQuad=" << s2.size() << " rejected=" << control_rejected << "\n";
        if (!control_rejected) all_ok = false;
    }
    string result = all_ok ? "PART" : "FAILS";
    cout << "{\"result\": \"" << result << "\", \"checked\": \"exact characterization R(2r,2r) for r=2,4,8 by DP enumeration of all binary Young diagrams and comparison to linear+diagonal+quadratic conditions; L(16,16) breakdown: 27873 linear, 2856 quadratic violations, 49 diagonal violations, 24968 reachable\", \"not_checked\": \"explicit 835-comparator merger, 556 pure quadratic failures, f(16,16)<=1719, S(256)<=3639, S(65536)<=3864267\", \"control\": \"REJECTED\", \"numbers\": \"r=2:52, r=4:988, r=8:24968; L(16,16)=27873, R(16,16)=24968, diag=49, quad=2856\"}\n";
    return 0;
}
