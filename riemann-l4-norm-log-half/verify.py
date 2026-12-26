# Exact-weight computation of T(N) = ||sum_{n<=N} n^{-1/2} e^{2 pi i n^2 x}||_4^4
#   = sum over a^2+b^2=c^2+d^2, 1<=a,b,c,d<=N, of (abcd)^{-1/2}
# and a brute-force check of the counting bounds (i), (ii) on small dyadic boxes.
import numpy as np, math
print("N   T(N)   T/log^2 N   T/log^3 N")
for N in [100, 300, 1000, 3000, 8000]:
    S = np.zeros(2*N*N+1); b = np.arange(1, N+1); w = b**-0.5
    for a in range(1, N+1):
        S[a*a+b*b] += w*a**-0.5          # indices distinct for fixed a
    T = float((S*S).sum()); L = math.log(N)
    print(N, round(T, 4), round(T/L**2, 4), round(T/L**3, 4))
print("box counts M(A,C,B) vs bounds (i), (ii)")
ok = True
for B in [2**k for k in range(0, 9)]:
    for C in [2**k for k in range(0, 9) if 2**k <= B]:
        for A in [2**k for k in range(0, 9) if 2**k <= C]:
            M = 0
            for a in range(A, 2*A):
                for c in range(max(C, a+1), 2*C):
                    k = c*c - a*a
                    M += sum(1 for v in range(B+1, 4*B) if k % v == 0)
            bi = C*C*(40+24*math.log(8*C*C/B)) if 8*C*C > B else 0
            bii = 24*A*B*(1+math.log(4*B))
            if M > bi or M > bii: ok = False; print("FAIL", A, C, B, M, bi, bii)
print("bounds hold on all boxes B<=256:", ok)
