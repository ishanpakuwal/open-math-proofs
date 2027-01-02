# star around t: parent root r (z), leaves s, x1..: check leaf-leaf CI given other leaves, via indicator tables
import mpmath as mp, itertools
mp.mp.dps=25
phi=lambda x,m: mp.e**(-(x-m)**2/2)/mp.sqrt(2*mp.pi)
sig=lambda e: 1/(1+mp.e**(-e))
def table(k):  # k leaves (incl z as leaf via H-representation, all same link)
    T={}
    for ind in itertools.product([0,1],repeat=k):
        # t=0 part: each leaf nonzero w.p. 1/2; t has prob 1/2 marginally (G': mixture over root s) -> use H with root = leaf0
        # simpler: use G with root z: z ind a; t|z; other leaves via link
        a=ind[0]; rest=ind[1:]
        pz=mp.mpf(1)/2
        p0=mp.mpf(1)/2*mp.mpf(1)/2**len(rest)
        f=lambda t: phi(t,a)/2*mp.fprod([sig(t-0.5) if b else 1-sig(t-0.5) for b in rest])
        T[ind]=pz*(p0+mp.quad(f,[-mp.inf,mp.inf]))
    return T
for k in [3,4]:
    T=table(k); worst=1
    for i,j in itertools.combinations(range(k),2):
        others=[l for l in range(k) if l not in (i,j)]
        for r in range(len(others)+1):
            for C in itertools.combinations(others,r):
                for cv in itertools.product([0,1],repeat=r):
                    # marginal over remaining
                    def P(vi,vj):
                        return mp.fsum(v for ind,v in T.items() if ind[i]==vi and ind[j]==vj and all(ind[c]==x for c,x in zip(C,cv)))
                    d=P(1,1)*P(0,0)-P(1,0)*P(0,1)
                    worst=min(worst,abs(d))
    print(k,'min |indicator cross-ratio gap|',worst)
