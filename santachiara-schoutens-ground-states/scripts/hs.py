import sys, itertools, numpy as np
from m import Qup, nup, ndn
from x1 import X1
from coh import rankp
def configs_h(L,h):
    # configurations with exactly h holes
    out=[]
    for holes in itertools.combinations(range(L),h):
        occ=[1]*L
        for i in holes: occ[i]=0
        e=holes[0]; runs=[]; i=0
        while i<L:
            s=(e+i)%L
            if occ[s]:
                j=i
                while j<L and occ[(e+j)%L]: j+=1
                runs.append(((e+i)%L,j-i)); i=j
            else: i+=1
        odd=[r for r in runs if r[1]%2]
        for sp in itertools.product([1,-1],repeat=len(odd)):
            cl=[];k=0
            for (s,sz) in runs:
                if sz%2: cl.append((s,sz,sp[k]));k+=1
                else: cl.append((s,sz,0))
            out.append(tuple(sorted(cl)))
    return out
def H(L,h):
    n=(L-h)//2
    A=[s for s in configs_h(L,h+1) if (nup(s),ndn(s))==(n-1,n)]
    B=[s for s in configs_h(L,h) if (nup(s),ndn(s))==(n,n)]
    C=[s for s in configs_h(L,h-1) if (nup(s),ndn(s))==(n+1,n)]
    iB={s:i for i,s in enumerate(B)}; iC={s:i for i,s in enumerate(C)}
    M1=np.zeros((len(B),len(A)),dtype=np.int64); M2=np.zeros((len(C),len(B)),dtype=np.int64)
    for j,s in enumerate(A):
        for t,v in Qup(s,L,X1).items(): M1[iB[t],j]=v
    for j,s in enumerate(B):
        for t,v in Qup(s,L,X1).items(): M2[iC[t],j]=v
    assert not ((M2@M1)%1000003).any()
    return len(B)-rankp(M1)-rankp(M2), (len(A),len(B),len(C))
if __name__=="__main__":
 for L in range(4,int(sys.argv[1])+1,2):
    print(L,[ (h,H(L,h)) for h in (2,4,6) if L-h>=0 and h<L], flush=True)
