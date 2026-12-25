from fractions import Fraction as F
import json

def mat(rows):
    return [[F(x) for x in row] for row in rows]

def zeros(n, m):
    return [[F(0) for _ in range(m)] for _ in range(n)]

def add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]

def sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]

def scale(A, c):
    c = F(c)
    return [[c * A[i][j] for j in range(len(A[0]))] for i in range(len(A))]

def outer(u, v):
    return [[u[i] * v[j] for j in range(len(v))] for i in range(len(u))]

def eq(A, B):
    return A == B

def check_Tstar(corrupt=False):
    I = mat([[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]])
    N = mat([[0,0,1,0],[0,0,0,1],[0,0,0,0],[0,0,0,0]])
    P = mat([[0,0,0,1],[0,0,0,0],[0,0,0,0],[0,0,0,0]])
    D = mat([[0,1,0,0],[0,0,0,0],[0,0,0,-1],[0,0,0,0]])
    slices = [I, N, P, D]

    u = [
        [0,1,-1,0],
        [1,-1,1,0],
        [-1,1,0,0],
        [1,0,0,0],
        [0,0,1,0],
        [1,0,0,0],
        [0,0,0,1],
        [1,0,0,0],
    ]
    v = [
        [0,0,1,1],
        [0,0,1,0],
        [0,1,1,0],
        [0,1,0,0],
        [0,0,0,1],
        [1,0,0,0],
        [0,0,0,1],
        [0,0,0,1],
    ]
    w = [
        [0,1,0,0],
        [1,1,0,0],
        [1,0,0,0],
        [1,0,0,1],
        [0,1,0,-1],
        [1,0,0,0],
        [1,0,0,0],
        [0,0,1,0],
    ]

    if corrupt:
        u[0] = [0,1,-1,1]

    S = [zeros(4,4) for _ in range(4)]
    for j in range(8):
        uj = [F(x) for x in u[j]]
        vj = [F(x) for x in v[j]]
        wj = [F(x) for x in w[j]]
        R = outer(uj, vj)
        for k in range(4):
            S[k] = add(S[k], scale(R, wj[k]))

    return all(eq(S[k], slices[k]) for k in range(4))

def check_Tstar_cert(corrupt=False):
    a1 = [F(-10), F(0), F(-3), F(24)]
    b1 = [F(1)/24, F(0), F(0), F(3)/24]
    a2 = [F(-12), F(0), F(-9), F(0)]
    b2 = [F(-7)/36, F(0), F(-6)/36, F(-3)/36]
    a3 = [F(-6), F(0), F(9), F(0)]
    b3 = [F(-13)/72, F(0), F(12)/72, F(-3)/72]
    a4 = [F(1), F(-1), F(0), F(0)]
    b4 = [F(1), F(1), F(0), F(0)]

    if corrupt:
        a1[0] = F(-9)

    R1 = outer(a1, b1)
    R2 = outer(a2, b2)
    R3 = outer(a3, b3)
    R4 = outer(a4, b4)

    R5 = mat([[1,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]])
    R6 = mat([[0,0,0,0],[0,1,0,0],[0,0,0,0],[0,0,0,0]])
    R7 = mat([[0,0,0,0],[0,0,0,0],[0,0,1,0],[0,0,0,0]])
    R8 = mat([[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,1]])

    I = mat([[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]])
    X1 = mat([[2,1,0,0],[-1,0,0,0],[0,0,0,0],[0,0,0,0]])
    X2 = mat([[0,0,1,0],[0,0,0,0],[0,0,0,0],[1,0,0,0]])
    X3 = mat([[0,0,0,1],[0,0,0,0],[-1,0,0,0],[0,0,0,0]])

    I_calc = add(add(R5, R6), add(R7, R8))
    X1_calc = add(add(R4, R5), R6)
    X2_calc = sub(add(add(R1, R2), R3), scale(add(add(R5, R7), R8), 3))
    X3_calc = sub(scale(add(scale(R2, 2), scale(R3, 4)), F(1)/3), scale(add(R5, R7), 3))

    return eq(I, I_calc) and eq(X1, X1_calc) and eq(X2, X2_calc) and eq(X3, X3_calc)

main1 = check_Tstar(False)
main2 = check_Tstar_cert(False)
ctrl1 = not check_Tstar(True)
ctrl2 = not check_Tstar_cert(True)

print("T* 8-term decomposition:", "HOLDS" if main1 else "FAILS")
print("T_star rational certificate:", "HOLDS" if main2 else "FAILS")
print("Negative control T* corrupted:", "REJECTED" if ctrl1 else "ACCEPTED")
print("Negative control T_star corrupted:", "REJECTED" if ctrl2 else "ACCEPTED")

result = "PART" if (main1 and main2 and ctrl1 and ctrl2) else "FAILS"
out = {
    "result": result,
    "checked": "explicit 8-term decomposition for T*=(I,N,P,D) and rational 8-term certificate for T_star=(I,X1,X2,X3); upper bounds only",
    "not_checked": "lower bound rank>=8 for T*; full MaxR_K(4,4,4)=8 upper bound for all tensors",
    "control": "REJECTED" if (ctrl1 and ctrl2) else "ACCEPTED",
    "numbers": "T* sum matches 4 slices; T_star identities match; corrupted objects mismatch"
}
print(json.dumps(out))
