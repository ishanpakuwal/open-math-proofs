# Numerical check of lim_m (mn)^{mn}/(mn)! * Perm(A (x) J_m/m) = prod_{k>=2} (1-lambda_k^2)^{-1/2}
# using the exact contingency-table formula Perm = (m!)^{2n} m^{-mn} sum_{X in T_m} prod A_ij^X_ij / X_ij!
# (computed in log space with mpmath), and a brute-force permanent for tiny cases.
from mpmath import mp, mpf, factorial, log, exp, loggamma, matrix, eig
import itertools, numpy as np
mp.dps=40
def lhs(A,m):
    n=len(A); A=[[mpf(x) for x in r] for r in A]
    tot=mpf(0)
    if n==2:
        for x in range(m+1):
            X=[[x,m-x],[m-x,x]]
            tot+=exp(sum(X[i][j]*log(A[i][j])-loggamma(X[i][j]+1) for i in range(2) for j in range(2)))
    elif n==3:
        for a in range(m+1):
          for b in range(m-a+1):
            for c in range(m+1):
              for d in range(m-c+1):
                e=m-a-b; f=m-c-d; g=m-a-c; h=m-b-d; i_=m-e-f
                if min(e,f,g,h,i_)<0 or g+h+i_!=m: continue
                X=[[a,b,e],[c,d,f],[g,h,i_]]
                tot+=exp(sum(X[i][j]*log(A[i][j])-loggamma(X[i][j]+1) for i in range(3) for j in range(3)))
    N=m*n
    return exp(N*log(N)-loggamma(N+1)+2*n*loggamma(m+1)-N*log(m))*tot
def rhs(A):
    ev=sorted(np.linalg.eigvalsh(np.array(A,dtype=float)))[::-1]
    return float(np.prod([(1-l*l)**-0.5 for l in ev[1:]]))
def brute(A,m):  # direct permanent of A (x) J_m / m for tiny sizes
    B=np.kron(np.array(A,dtype=float),np.ones((m,m))/m); N=len(B)
    from math import factorial as fa
    s=sum(np.prod([B[i,p[i]] for i in range(N)]) for p in itertools.permutations(range(N)))
    return N**N/fa(N)*s
A2=[[0.7,0.3],[0.3,0.7]]
A3=[[0.5,0.3,0.2],[0.3,0.4,0.3],[0.2,0.3,0.5]]
print('brute vs formula (n=2,m=3):',brute(A2,3),float(lhs(A2,3)))
print('brute vs formula (n=3,m=2):',brute(A3,2),float(lhs(A3,2)))
for A in (A2,A3):
    print('target',rhs(A))
    for m in ([10,100,1000,4000] if len(A)==2 else [5,10,20,40]):
        print('  m',m,float(lhs(A,m)))
