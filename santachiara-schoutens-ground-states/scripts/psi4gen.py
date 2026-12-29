import sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lst import states, qterms, amp1, size, valid
from const import Phi
def mk(L, holes, charges_after):
    # holes: list of positions mod L (cyclic order), charges_after[k] for cluster after holes[k]
    hs=[h%L for h in holes]
    pairs=sorted(zip(hs,charges_after))
    return tuple(pairs)
def psi4(L):
    v={}
    for i in range(L):
        # type A: holes i..i+3, singlet size L-4 after hole i+3
        s=mk(L,[i,i+1,i+2,i+3],[0,0,0,0])
        r=[h for h,_ in s].index((i+3)%L)
        v[s]=v.get(s,0)+(-1)**r
        # type B: holes i,i+1,i+3,i+4; up at i+2; down doublet size L-5 after i+4
        s=mk(L,[i,i+1,i+3,i+4],[0,1,0,-1])
        r=[h for h,_ in s].index((i+4)%L)
        v[s]=v.get(s,0)+(-1)**r
    return v
for L in range(6,int(sys.argv[1])+1,2):
    v=psi4(L)
    assert all(valid(L,s) for s in v)
    out={}
    for s,c in v.items():
        for a,t in qterms(L,s,amp1): out[t]=out.get(t,0)+a*c
    print(L,'Qpsi nonzero entries',sum(1 for x in out.values() if x),'pair',sum(c*Phi(s) for s,c in v.items()),flush=True)
