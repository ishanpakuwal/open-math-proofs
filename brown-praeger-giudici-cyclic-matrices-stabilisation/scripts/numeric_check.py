from mpmath import mp, mpf
from sympy import mobius, divisors
mp.dps=40
import numpy as np
def direct(q,R=6,D=60):
    x=mpf(1)/q
    poly=[mpf(0)]*R; poly[0]=mpf(1)
    def mul(A,B): return [sum(A[i]*B[k-i] for i in range(k+1)) for k in range(R)]
    import math
    for d in range(1,D):
        nd=sum(mobius(d//e)*q**e for e in divisors(d))//d - (1 if d==1 else 0)
        a=x**d
        # log of factor as series in y, times nd, then exp -> do via log-sum
        f=[mpf(0)]*R
        for m in range(R):
            if d*m<R: f[d*m]+=a**m/(1-a)
        f[0]-=a
        # log f = log f0 + log(1+ g)
        f0=f[0]; g=[c/f0 for c in f]; g[0]=0
        lg=[mpf(0)]*R; P=[mpf(1)]+[mpf(0)]*(R-1)
        for m in range(1,R):
            P=mul(P,g)
            for k in range(R): lg[k]+=P[k]*(-1)**(m+1)/m
        lg[0]=mp.log(f0)
        if d==1: tot=[nd*c for c in lg]
        else: tot=[tot[k]+nd*lg[k] for k in range(R)]
    tot[0]+=mp.log(1-x)
    # exp
    E=[mp.e**tot[0]]+[mpf(0)]*(R-1)
    # exp of series with constant removed
    s=[mpf(0)]+tot[1:]; T=[mpf(1)]+[mpf(0)]*(R-1); res=[mpf(1)]+[mpf(0)]*(R-1)
    for n in range(1,R):
        T=mul(T,s); T=[c/n for c in T]; res=[res[k]+T[k] for k in range(R)]
    return [E[0]*c for c in res]
def ser(coefs,q): return sum(c*mpf(q)**(-i) for i,c in enumerate(coefs))
mine={1:[1,0,-1,-2,0,1,3,1,-1,-4],2:[1,0,-1,-3,1,3,4,-2,-6,-6],3:[1,0,-1,-3,1,4,4,-5,-9,-3]}
paper={1:[1,0,-1,-3,1,3,4,-2],2:[1,0,-1,-3,1,4,4,-5],3:[1,0,-1,-3,1,4,4,-6]}
for q in (11,101):
    d=direct(q)
    for r in (1,2,3):
        print(q,r,"direct",mp.nstr(d[r],20),"mine",mp.nstr(ser(mine[r],q),20),"paper",mp.nstr(ser(paper[r],q),20))
