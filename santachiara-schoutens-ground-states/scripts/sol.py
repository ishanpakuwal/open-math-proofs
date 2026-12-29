import pickle,sys
import numpy as np
from m import X0
def load(L):
    S,eqs=pickle.load(open('eqs%d.pkl'%L,'rb'))
    U=sorted(S,key=lambda k:S[k]); idx={k:i for i,k in enumerate(U)}
    rows=[];rhs=[]
    for P in eqs:
        (m1,c1),(m2,c2)=P.items()
        v=[0]*len(U)
        for k,e in m1: v[idx[k]]+=e
        for k,e in m2: v[idx[k]]+=e
        rows.append(v); rhs.append(0 if (-c2*c1)>0 else 1)
    return U,np.array(rows)%2,np.array(rhs)%2
def solve2(A,b):
    A=A.copy();b=b.copy();r=0;piv=[]
    R,C=A.shape
    for c in range(C):
        p=next((i for i in range(r,R) if A[i,c]),None)
        if p is None: continue
        A[[r,p]]=A[[p,r]]; b[[r,p]]=b[[p,r]]
        for i in range(R):
            if i!=r and A[i,c]: A[i]^=A[r]; b[i]^=b[r]
        piv.append(c); r+=1
    assert not b[r:].any()
    x=np.zeros(C,dtype=int)
    for i,c in enumerate(piv): x[c]=b[i]
    free=[c for c in range(C) if c not in piv]
    kern=[]
    for f in free:
        v=np.zeros(C,dtype=int); v[f]=1
        for i,c in enumerate(piv): v[c]=A[i,f]
        kern.append(v)
    return x,kern
if __name__=='__main__':
    U,A,b=load(10)
    x,K=solve2(A,b)
    print(len(K))
