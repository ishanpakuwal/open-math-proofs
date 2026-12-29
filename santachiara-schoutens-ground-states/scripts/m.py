import itertools, sys
from math import comb
from fractions import Fraction
import numpy as np
# cluster: (start, size, spin) spin in {1,-1} odd, 0 even
def configs(L):
    out=[]
    for occ in itertools.product([0,1],repeat=L):
        if all(occ): continue
        # find runs cyclically
        # rotate start at an empty site
        e=occ.index(0)
        runs=[];i=0
        while i<L:
            s=(e+i)%L
            if occ[s]==1:
                j=i
                while j<L and occ[(e+j)%L]==1: j+=1
                runs.append(((e+i)%L, j-i)); i=j
            else: i+=1
        odd=[r for r in runs if r[1]%2]
        for sp in itertools.product([1,-1],repeat=len(odd)):
            cl=[];k=0
            for (s,sz) in runs:
                if sz%2: cl.append((s,sz,sp[k]));k+=1
                else: cl.append((s,sz,0))
            out.append(tuple(sorted(cl)))
    return out
XB=None
def amp(C1,C2,X):
    # creation of up spin between C1 and C2 (None = empty). returns (coef, spin of merged)
    a = C1[1] if C1 else 0; b= C2[1] if C2 else 0
    s1 = C1[2] if C1 else 0; s2 = C2[2] if C2 else 0
    if a%2==1 and b%2==1:
        n=(a+b+1)//2; m=(a+1)//2
        if s1==1 and s2==-1: return X['z'](n,m),1
        if s1==-1 and s2==1: return X['zp'](n,m),1
        if s1==-1 and s2==-1: return X['t'](n,m),-1
        return 0,None
    if a%2==0 and b%2==0:
        n=(a+b)//2; m=a//2
        return X['y'](n,m),1
    if a%2==0 and b%2==1:
        if s2==1: return 0,None
        n=(a+b+1)//2; m=a//2
        return X['xo'](n,m),0
    if a%2==1 and b%2==0:
        if s1==1: return 0,None
        n=(a+b+1)//2; m=(a+1)//2
        return X['xe'](n,m),0
def permsign(seq_par, perm):
    # seq_par parity list in original order; perm = new order as list of original indices
    s=1
    for x in range(len(perm)):
        for y in range(x+1,len(perm)):
            if perm[x]>perm[y] and seq_par[perm[x]]%2 and seq_par[perm[y]]%2: s=-s
    return s
def Qup(state,L,X):
    occ={}
    for c in state:
        for k in range(c[1]): occ[(c[0]+k)%L]=c
    res={}
    for i in range(L):
        if i in occ: continue
        C1=occ.get((i-1)%L); C2=occ.get((i+1)%L)
        if C1 is not None and C1==C2: raise Exception('fullring')
        co,sp=amp(C1,C2,X)
        if co==0: continue
        items=[('c',1)]+[(c,c[1]) for c in state]
        par=[it[1] for it in items]
        idx={c:j+1 for j,c in enumerate(state)}
        front=([idx[C1]] if C1 else [])+[0]+([idx[C2]] if C2 else [])
        rest=[j for j in range(len(items)) if j not in front]
        s1=permsign(par,front+rest)
        size=1+(C1[1] if C1 else 0)+(C2[1] if C2 else 0)
        start=C1[0] if C1 else i
        E=(start,size,sp if size%2 else 0)
        newl=[E]+[items[j][0] for j in rest]
        npar=[size]+[items[j][1] for j in rest]
        order=sorted(range(len(newl)),key=lambda j:newl[j][0])
        s2=permsign(npar,order)
        ns=tuple(newl[j] for j in order)
        res[ns]=res.get(ns,0)+s1*s2*co
    return res
X0={'t':lambda n,m:(-1)**(m*n+1)*comb(n+1,m),
    'y':lambda n,m:(-1)**(n*m)*comb(n,m),
    'z':lambda n,m:(-1)**((m-1)*(n-1)+1)*comb(n,m-1),
    'zp':lambda n,m:(-1)**(m*(n-1)+1)*comb(n,m),
    'xe':lambda n,m:(-1)**(m*(n-1))*comb(n,m),
    'xo':lambda n,m:(-1)**(m*n)*comb(n,m)}
def nup(st): return sum((c[1]+c[2])//2 if c[1]%2 else c[1]//2 for c in st)
def ndn(st): return sum((c[1]-c[2])//2 if c[1]%2 else c[1]//2 for c in st)
def check_nil(L,X):
    bad=0
    for st in configs(L):
        if sum(c[1] for c in st)>L-3: continue
        r=Qup(st,L,X); r2={}
        for s,v in r.items():
            for s2,v2 in Qup(s,L,X).items(): r2[s2]=r2.get(s2,0)+v*v2
        if any(v for v in r2.values()): bad+=1
    return bad
if __name__=='__main__':
    for L in range(3,8): print(L,len(configs(L)),check_nil(L,X0))
