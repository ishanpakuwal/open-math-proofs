import numpy as np, sys
from scipy.stats import binom
def run(a,b,gam):
    n=a+b
    p=lambda s: 0.5+gam*(s-a/2)/a
    P=np.array([p(s) for s in range(a+1)])
    # phi lower bound: i=a, block j=a+k..n, length L=b-k+1
    phis=[]
    for k in range(1,n):
        L=n-(a+k)+1
        if L<=0: phis.append(0.0); continue
        u=np.arange(L+1)
        cond=np.array([binom.pmf(u,L,P[s]) for s in range(a+1)])
        w=binom.pmf(np.arange(a+1),a,0.5)
        marg=w@cond
        phis.append(max(0.5*np.abs(cond[s]-marg).sum() for s in range(a+1)))
    # eta rows
    rows=[]
    for i in range(1,a+1):
        tot=0.0
        for j in range(i+1,n+1):
            best=0
            for s0 in range(i):
                laws=[]
                for w_ in (0,1):
                    if j<=a:
                        mlen=j-i-1; tlen=a-j+1
                        law=np.zeros((tlen+1,b+1))
                        for M in range(mlen+1):
                            pm=binom.pmf(M,mlen,0.5)
                            for T in range(tlen+1):
                                pt=binom.pmf(T,tlen,0.5)
                                law[T]+=pm*pt*binom.pmf(np.arange(b+1),b,P[s0+w_+M+T])
                    else:
                        mlen=a-i; L=n-j+1
                        law=np.zeros(L+1)
                        for M in range(mlen+1):
                            law+=binom.pmf(M,mlen,0.5)*binom.pmf(np.arange(L+1),L,P[s0+w_+M])
                    laws.append(law)
                best=max(best,0.5*np.abs(laws[0]-laws[1]).sum())
            tot+=best
        rows.append(tot)
    lhs=0.5*sum(phis); rhs=1+max(rows)
    return lhs,rhs,max(rows)
if __name__=="__main__":
  for a,b,g in []:
      print(a,b,g,run(a,b,g))
