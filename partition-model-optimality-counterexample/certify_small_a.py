"""Closed-form rigorous certificate for small a (p ~ Dir(a,a,a) on the 2-simplex).
Upper bound: on region R_i = {p_i is the largest coordinate} use the fixed member q^(i) of E (theta = -L, 0, L).
Exchangeability gives E[1_{R_i} p_i] = mu/3, E[1_{R_i} p_j] = (1-mu)/6 (j != i), mu = E[max_j p_j].
Since -log q >= 0, replacing mu/3 by 1/3 and (1-mu)/6 by (1-mu_lo)/6, with mu_lo = E[sum p_j^2] = (a+1)/(3a+1)
(because max_j p_j >= sum_j p_j^2), gives
  E D(p||E) <= psi(a+1)-psi(3a+1) - (1/3) sum_i log q^(i)_i - ((1-mu_lo)/6) sum_{i != j} log q^(i)_j.
Partition models: E D(p||M) = (2/3)(psi(a+1) - psi(2a+1) + log 2) for each of the three.
Evaluated in interval arithmetic."""
from mpmath import iv
iv.dps=30
def cert(a,M,L):
    a=iv.mpf(a); M=iv.mpf(M); L=iv.mpf(L); mulo=(a+1)/(3*a+1)
    Q=[]
    for th in (-L,iv.mpf(0),L):
        w=[iv.mpf(1),M*iv.exp(th),iv.exp(2*th)]; s=w[0]+w[1]+w[2]; Q.append([x/s for x in w])
    ub=iv.digamma(a+1)-iv.digamma(3*a+1) if hasattr(iv,'digamma') else None
    return Q,mulo,ub
import mpmath as mp
for a,M,L in [("0.01","33","7"),("0.05","6.4","3.85")]:
    mp.mp.dps=40
    # digamma via mpmath at 40 digits (error far below the margins); logs in interval arithmetic
    A=mp.mpf(a); dg=mp.digamma(A+1)-mp.digamma(3*A+1); dg2=mp.digamma(A+1)-mp.digamma(2*A+1)
    Q,mulo,_=cert(a,M,L)
    ub=iv.mpf(str(dg))+iv.mpf('1e-35')
    for i in range(3):
        ub-= iv.log(Q[i][i])/3
        for j in range(3):
            if j!=i: ub-=(1-mulo)/6*iv.log(Q[i][j])
    pm=iv.mpf(2)/3*(iv.mpf(str(dg2))-iv.mpf('1e-35')+iv.log(2))
    print("a=%s (M=%s, L=%s): E D(p||E) <= %.6f ; partition models: %.6f ; fails: %s"%(a,M,L,float(ub.b),float(pm.a),ub.b<pm.a))
