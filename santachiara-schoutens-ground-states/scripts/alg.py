import sys, numpy as np
from math import comb, factorial as f
from m import configs, permsign, nup, ndn
from x1 import X1
def ampg(C1,C2,X,g):
    # creation of spin g (+1 up,-1 down) ; X = amplitudes for up; down via spin flip + (11)
    a=C1[1] if C1 else 0; b=C2[1] if C2 else 0
    s1=C1[2] if C1 else 0; s2=C2[2] if C2 else 0
    if g==-1: s1,s2=-s1,-s2
    if a%2 and b%2:
        n=(a+b+1)//2; m=(a+1)//2
        if s1==1 and s2==-1: co,sp=X['z'](n,m),1
        elif s1==-1 and s2==1: co,sp=X['zp'](n,m),1
        elif s1==-1 and s2==-1: co,sp=X['t'](n,m),-1
        else: return 0,None
        return co, sp*g
    if a%2==0 and b%2==0:
        n=(a+b)//2; m=a//2
        return X['y'](n,m)*((-1)**n if g==-1 else 1), g
    if a%2==0:
        if s2==1: return 0,None
        n=(a+b+1)//2; m=a//2
        return X['xo'](n,m)*((-1)**(n+m) if g==-1 else 1),0
    if s1==1: return 0,None
    n=(a+b+1)//2; m=(a+1)//2
    return X['xe'](n,m)*((-1)**m if g==-1 else 1),0
def Qg(state,L,X,g):
    occ={}
    for c in state:
        for k in range(c[1]): occ[(c[0]+k)%L]=c
    res={}
    for i in range(L):
        if i in occ: continue
        C1=occ.get((i-1)%L); C2=occ.get((i+1)%L)
        if C1 is not None and C1==C2: continue
        co,sp=ampg(C1,C2,X,g)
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
        newl=[E]+[items[j][0] for j in rest]; npar=[size]+[items[j][1] for j in rest]
        order=sorted(range(len(newl)),key=lambda j:newl[j][0])
        ns=tuple(newl[j] for j in order)
        res[ns]=res.get(ns,0)+s1*permsign(npar,order)*co
    return res
def Nn(s):
    v=1.0
    for c in s:
        k=c[1]; v*= 1/f(k//2)**2 if k%2==0 else 1/(f(k//2+1)*f(k//2))
    return v
def build(L,X,signs=(1,1)):
    cf=[s for s in configs(L)]
    ix={s:i for i,s in enumerate(cf)}; D=len(cf)
    M={}
    for g in (1,-1):
        A=np.zeros((D,D))
        for j,s in enumerate(cf):
            for t,v in Qg(s,L,X,g).items(): A[ix[t],j]=v*np.sqrt(Nn(t)/Nn(s))
        M[g]=A
    J0=np.diag([ (nup(s)-ndn(s))/2 for s in cf]); Jp=np.zeros((D,D))
    for j,s in enumerate(cf):
        for k,c in enumerate(s):
            if c[1]%2 and c[2]==-1:
                t=list(s); t[k]=(c[0],c[1],1); Jp[ix[tuple(t)],j]+=1
    F=np.array([sum(c[1] for c in s) for s in cf])
    return cf,M,J0,Jp,F
def ac(A,B): return A@B+B@A
L=int(sys.argv[1])
cf,M,J0,Jp,F=build(L,X1)
mask=F<=L-3  # domain where results are reliable
P=np.diag(mask.astype(float))
U,Dn=M[1],M[-1]; Ub,Db=U.T,Dn.T
def nrm(A): return np.abs(A@P).max()
print('Qu^2',nrm(U@U),'Qd^2',nrm(Dn@Dn),'{Qu,Qd}',nrm(ac(U,Dn)))
Hu=ac(Ub,U); Hd=ac(Db,Dn)
for c in [1,-1,2,-2,0.5,-0.5]:
    print('c=',c,' Hu-Hd - c*J0 :',nrm((Hu-Hd-c*J0)))
X=ac(Ub,Dn)  # annihilate up, create down ~ J^-
Y=ac(Db,U)
for c in [1,-1,2,-2,0.5,-0.5]:
    print('c=',c,' {Qu^dag,Qd} - c*J- :',nrm(X-c*Jp.T),'  {Qd^dag,Qu}-c*J+',nrm(Y-c*Jp))
from collections import defaultdict
vals=defaultdict(set); off=0
for j,s in enumerate(cf):
    if not mask[j]: continue
    for i in np.nonzero(np.abs(Y[:,j])>1e-9)[0]:
        t=cf[i]
        diff=[(a,b) for a,b in zip(s,t) if a!=b] if len(s)==len(t) else None
        if not diff or len(diff)!=1: off+=1; continue
        a,b=diff[0]
        vals[(a[1],a[2],b[2])].add(round(Y[i,j],6))
print('off-pattern entries',off); print(dict(vals))
