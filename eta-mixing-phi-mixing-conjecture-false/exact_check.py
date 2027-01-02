# Exact check of the counterexample: a first-half fair bits, b second-half bits iid Bern((S+c)/D) given S.
from fractions import Fraction as Fr
from math import comb
import sys
a=b=16; D=32; c=8          # p(s)=(s+8)/32, gamma=1/2
n=a+b
def binvec(L,m):           # numerators of Bin(L, m/D) over D^L
    return [comb(L,u)*m**u*(D-m)**(L-u) for u in range(L+1)]
# eta rows (exact): entries are integers over common denominator den
rows=[]
for i in range(1,a+1):
    tot=Fr(0)
    for j in range(i+1,n+1):
        best=Fr(0)
        for s0 in range(i):
            laws=[]
            for w in (0,1):
                if j<=a:
                    mlen=j-i-1; tlen=a-j+1
                    law={}
                    for M in range(mlen+1):
                        for T in range(tlen+1):
                            wt=comb(mlen,M)*comb(tlen,T)
                            bv=binvec(b,s0+w+M+T+c)
                            for U in range(b+1):
                                law[(T,U)]=law.get((T,U),0)+wt*bv[U]
                    den=2**(mlen+tlen)*D**b
                else:
                    mlen=a-i; L=n-j+1
                    law={}
                    for M in range(mlen+1):
                        bv=binvec(L,s0+w+M+c)
                        for U in range(L+1):
                            law[U]=law.get(U,0)+comb(mlen,M)*bv[U]
                    den=2**mlen*D**L
                laws.append(law)
            keys=set(laws[0])|set(laws[1])
            tv=Fr(sum(abs(laws[0].get(k,0)-laws[1].get(k,0)) for k in keys),2*den)
            best=max(best,tv)
        tot+=best
    rows.append(tot)
    print("row",i,float(tot),flush=True)
# phi lower bounds: i=a, block X_{a+k..n}, condition on S=s (an event in F_1^a), B any event of the block
phis=[]
for k in range(1,n):
    L=n-(a+k)+1
    if L<=0: phis.append(Fr(0)); continue
    wts=[comb(a,s) for s in range(a+1)]           # over 2^a
    conds=[binvec(L,s+c) for s in range(a+1)]      # over D^L
    marg=[sum(wts[s]*conds[s][u] for s in range(a+1)) for u in range(L+1)]  # over 2^a D^L
    best=max(Fr(sum(abs(conds[s][u]*2**a-marg[u]) for u in range(L+1)),2*2**a*D**L) for s in range(a+1))
    phis.append(best)
lhs=Fr(1,2)*sum(phis); rhs=1+max(rows)
print("LHS >=",float(lhs)," RHS =",float(rhs), " counterexample:", lhs>rhs)
print("exact LHS lower bound:",lhs); print("exact RHS:",rhs)
