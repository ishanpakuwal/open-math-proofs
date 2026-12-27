"""Numerical check (30 digits) of the N-body choreographies on the lemniscate.  Needs mpmath."""
from mpmath import *
mp.dps = 30
def modulus(N, m):
    g = lambda q: ellipfun('dn', (1+mpf(2*m)/N)*ellipk(q), m=q) - 1/sqrt(2)
    lo, hi = mpf('0.5')+mpf(10)**-14, 1-mpf(10)**-22
    s = g(lo) > 0
    for _ in range(95):
        c = (lo+hi)/2
        if (g(c) > 0) == s: lo = c
        else: hi = c
    return (lo+hi)/2
def z(t, q):
    s, c = ellipfun('sn', t, m=q), ellipfun('cn', t, m=q)
    return s*(1+1j*c)/(1+c*c)
def quantities(N, m, q, t):
    h = 4*ellipk(q)/N
    Z = [z(t+j*h, q) for j in range(N)]
    r2 = lambda i, j: abs(Z[i % N]-Z[j % N])**2
    v2 = [abs(diff(lambda s: z(s, q), t+j*h))**2 for j in range(N)]
    HR = fsum(r2(i, j) for i in range(N) for j in range(i))
    J0 = v2[0] + (q-0.5)/N**2*(N*fsum(r2(0, l) for l in range(N)) - HR)
    acc = diff(lambda s: z(s, q), t, 2)
    f = -(Z[0]-Z[m])/(2*r2(0, m)) - (Z[0]-Z[-m])/(2*r2(0, -m)) + (q-0.5)/N*fsum(Z[0]-w for w in Z)
    return dict(com=abs(fsum(Z)), newton=abs(acc-f), I1=fprod(r2(j, j+m) for j in range(N)),
                I2=fsum(r2(j, j+m) for j in range(N)), IHR=HR, T=fsum(v2)/2, Tt=fprod(v2), J=J0)
worst = 0
for N in (3, 5, 7, 9, 11):
    for m in range(1, (N+1)//2):
        q = modulus(N, m)
        A, B = quantities(N, m, q, mpf('0.31')), quantities(N, m, q, mpf('1.07'))
        e = max([A['com'], A['newton'], abs(A['J']-0.5)] + [abs(A[k]/B[k]-1) for k in ('I1', 'I2', 'IHR', 'T', 'Tt')])
        worst = max(worst, e)
        print(f"N={N:2d} m={m} k^2={nstr(q,12):15s} beta={nstr((q-0.5)/(2*N),10):14s} I1={nstr(A['I1'],8):15s} largest error {nstr(e,3)}")
print("largest error overall", nstr(worst, 3))
print("even N: Newton's equations hold, the product of v^2 is not constant")
for N, m in ((4, 1), (6, 1), (8, 3)):
    q = modulus(N, m); A, B = quantities(N, m, q, mpf('0.31')), quantities(N, m, q, mpf('1.07'))
    print(f"N={N} m={m} newton error {nstr(A['newton'],3)}, prod v^2 at two times {nstr(A['Tt'],8)} {nstr(B['Tt'],8)}")
print("beta/(k^2-1/2)^(3/2), m=1, against 1/(2K(1/sqrt 2)) =", nstr(1/(2*ellipk(0.5)), 8))
for N in (21, 101, 1001):
    q = modulus(N, 1); print(N, nstr((q-0.5)/(2*N)/(q-0.5)**1.5, 8))
