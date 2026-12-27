"""Checks for the mean eigenvector overlap of a product of m complex Ginibre matrices of size N.
1. Exact: E[ |Vandermonde(L_2..L_N)|^2 * |first row of prod_{k>=2}(M - L_k)|^2 ] in the triangular form, computed from
   E|f|^2 = sum |coeff|^2 * alpha! for a polynomial f in independent standard complex Gaussians, divided by N! prod (k!)^m.
2. Simulation with genuine Ginibre matrices (this also tests the reduction to triangular form)."""
import itertools, math, time
from fractions import Fraction
import numpy as np
from sympy import ring, ZZ
def exact(N,m):
    names=[f"t{i}_{r}_{c}" for i in range(m) for r in range(N) for c in range(r,N)]
    R,*g=ring(names,ZZ); g=dict(zip(names,g))
    T=[[[g[f"t{i}_{r}_{c}"] if r<=c else R(0) for c in range(N)] for r in range(N)] for i in range(m)]
    mul=lambda A,B:[[sum((A[r][k]*B[k][c] for k in range(N)),R(0)) for c in range(N)] for r in range(N)]
    M=T[0]
    for i in range(1,m): M=mul(M,T[i])
    L=[M[k][k] for k in range(N)]
    row=[R(1)]+[R(0)]*(N-1)
    for k in range(1,N):
        new=[sum((row[j]*M[j][c] for j in range(N)),R(0))-L[k]*row[c] for c in range(N)]
        row=new
    V=R(1)
    for a in range(1,N):
        for b in range(a+1,N): V*=L[b]-L[a]
    tot=0
    for f in row:
        for mon,co in (f*V).terms(): tot+=int(co)**2*math.prod(math.factorial(e) for e in mon)
    Z=math.factorial(N)*math.prod(math.factorial(k)**m for k in range(N))
    return Fraction(tot,Z)
print("exact, triangular form")
for N,m in [(1,3),(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3),(4,1),(4,2)]:
    v=exact(N,m); print(f"  N={N} m={m}: {v}  expected {1+Fraction(m,2)*(N-1)}  {v==1+Fraction(m,2)*(N-1)}",flush=True)
print("simulation, Ginibre matrices (heavy tails, so expect errors around 1%)")
rng=np.random.default_rng(1)
for N,m in [(2,2),(3,2),(3,3),(4,2),(5,4),(8,3)]:
    s=0;n=0
    for _ in range(20):
        S=10000
        X=np.eye(N)[None]
        for i in range(m): X=X@((rng.normal(size=(S,N,N))+1j*rng.normal(size=(S,N,N)))/2**.5)
        w,R=np.linalg.eig(X); Li=np.linalg.inv(R)
        O=(abs(R)**2).sum(1)*(abs(Li)**2).sum(2); s+=O.sum(); n+=O.size
    print(f"  N={N} m={m}: {s/n:.3f}  expected {1+m*(N-1)/2}",flush=True)
