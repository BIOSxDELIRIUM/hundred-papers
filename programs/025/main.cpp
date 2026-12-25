#include <iostream>
#include <vector>
#include <map>
#include <algorithm>
using namespace std;

int W = 5;
int Q = 3;
int pow3[6];

int get(int row, int col) {
    return (row / pow3[col]) % Q;
}

bool ups2x3(int r0, int r1, int j) {
    int c[6];
    c[0] = get(r0, j);
    c[1] = get(r0, j+1);
    c[2] = get(r0, j+2);
    c[3] = get(r1, j+2);
    c[4] = get(r1, j+1);
    c[5] = get(r1, j);
    int cnt = 0;
    for (int t=0; t<6; ++t) if (c[t] < c[(t+1)%6]) cnt++;
    return cnt == 1;
}

bool ups3x2(int r0, int r1, int r2, int j) {
    int c[6];
    c[0] = get(r0, j);
    c[1] = get(r0, j+1);
    c[2] = get(r1, j+1);
    c[3] = get(r2, j+1);
    c[4] = get(r2, j);
    c[5] = get(r1, j);
    int cnt = 0;
    for (int t=0; t<6; ++t) if (c[t] < c[(t+1)%6]) cnt++;
    return cnt == 1;
}

bool valid2(int r0, int r1) {
    for (int j=0; j<=W-3; ++j) if (!ups2x3(r0, r1, j)) return false;
    return true;
}

bool valid3(int r0, int r1, int r2) {
    for (int j=0; j<=W-2; ++j) if (!ups3x2(r0, r1, r2, j)) return false;
    return true;
}

int main() {
    pow3[0] = 1;
    for (int i=1; i<=W; ++i) pow3[i] = pow3[i-1] * Q;
    int N = pow3[W];

    vector<char> v2(N*N, 0);
    for (int r0=0; r0<N; ++r0)
        for (int r1=0; r1<N; ++r1)
            v2[r0*N + r1] = valid2(r0, r1) ? 1 : 0;

    vector<char> v3(N*N*N, 0);
    for (int r0=0; r0<N; ++r0)
        for (int r1=0; r1<N; ++r1)
            for (int r2=0; r2<N; ++r2)
                v3[(r0*N + r1)*N + r2] = valid3(r0, r1, r2) ? 1 : 0;

    vector<long long> dp(N*N, 0), ndp(N*N, 0);
    for (int r0=0; r0<N; ++r0)
        for (int r1=0; r1<N; ++r1)
            if (v2[r0*N + r1]) dp[r0*N + r1] = 1;

    vector<long long> T(19, 0);
    T[2] = 0;
    for (long long x : dp) T[2] += x;

    for (int C=3; C<=18; ++C) {
        fill(ndp.begin(), ndp.end(), 0);
        for (int r0=0; r0<N; ++r0) {
            for (int r1=0; r1<N; ++r1) {
                long long val = dp[r0*N + r1];
                if (val == 0) continue;
                for (int r2=0; r2<N; ++r2) {
                    if (v2[r1*N + r2] && v3[(r0*N + r1)*N + r2]) {
                        ndp[r1*N + r2] += val;
                    }
                }
            }
        }
        dp.swap(ndp);
        T[C] = 0;
        for (long long x : dp) T[C] += x;
    }

    cout << "Computed T_3(5,C) for C=2..18:\n";
    for (int C=2; C<=18; ++C) {
        cout << "C=" << C << " T=" << T[C] << "\n";
    }

    bool ok = true;
    map<int, long long> expected = {
        {2, 1416}, {3, 1182}, {4, 1272}, {5, 2244}, {6, 3408}, {7, 4836}, {8, 9144},
        {12, 55944}, {13, 79032}, {14, 147648}, {15, 223776}, {16, 316128}, {17, 590592}, {18, 895104}
    };
    for (auto &p : expected) {
        if (T[p.first] != p.second) {
            cout << "Mismatch at C=" << p.first << ": got " << T[p.first] << " expected " << p.second << "\n";
            ok = false;
        }
    }
    for (int C=14; C<=18; ++C) {
        if (T[C] != 4 * T[C-3]) {
            cout << "Recurrence fails at C=" << C << ": T=" << T[C] << " 4*T(C-3)=" << 4*T[C-3] << "\n";
            ok = false;
        }
    }
    long long diff13 = T[13] - 4 * T[10];
    cout << "diff_3(5,13) = T(13) - 4*T(10) = " << diff13 << "\n";
    if (diff13 != 24) {
        cout << "Sharp threshold mismatch: expected 24\n";
        ok = false;
    }

    bool control_rejected = (T[13] != 4 * T[10]);
    cout << "Negative control (recurrence at C=13): " << (control_rejected ? "REJECTED" : "ACCEPTED") << "\n";
    if (!control_rejected) {
        cout << "Negative control failed: recurrence unexpectedly held at C=13\n";
        ok = false;
    }

    cout << "Overall: " << (ok ? "HOLDS" : "FAILS") << "\n";
    cout << "{\"result\": \"" << (ok ? "HOLDS" : "FAILS") << "\", "
         << "\"checked\": \"T_3(5,C) for C=2..18 via independent row DP, recurrence T_3(5,C)=4*T_3(5,C-3) for C=14..18, and diff_3(5,13)=24\", "
         << "\"not_checked\": \"all C>=14, R=6,7,8, other q\", "
         << "\"control\": \"" << (control_rejected ? "REJECTED" : "ACCEPTED") << "\", "
         << "\"numbers\": \"T(13)=79032, T(14)=147648, T(15)=223776, T(16)=316128, T(17)=590592, T(18)=895104, diff13=24\"}\n";
    return 0;
}
