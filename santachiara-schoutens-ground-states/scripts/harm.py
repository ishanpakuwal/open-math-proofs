import sys, numpy as np
from math import factorial as f
from m import configs, Qup, nup, ndn
from coh import makeX
from sol import load, solve2
def Nn(s):
    v=1.0
    for c in s:
        k=c[1]
        v*= 1/f(k//2)**2 if k%2==0 else 1/(f(k//2+1)*f(k//2))
    return v
def harm(L,X,k,n):
    cf=configs(L); by={}
    for s in cf: by.setdefault((nup(s),ndn(s)),[]).append(s)
    ix={kk:{s:i for i,s in enumerate(v)} for kk,v in by.items()}
    def Qm(k,n):
        src=by.get((k,n),[]); tgt=ix.get((k+1,n),{})
        M=np.zeros((len(tgt),len(src)))
        for j,s in enumerate(src):
            for t,v in Qup(s,L,X).items(): M[tgt[t],j]=v*np.sqrt(Nn(t)/Nn(s))
        return M
    A=np.vstack([Qm(k,n),Qm(k-1,n).T])
    u,s,vh=np.linalg.svd(A); null=vh[(s>1e-9).sum():] if len(s)==vh.shape[0] else vh[(s>1e-9).sum():]
    return by[(k,n)],null
def pretty(s,L):
    a=['o']*L
    for c in s:
        lab = str(c[1]) if c[1]>1 else ''
        sp={1:'u',-1:'d',0:''}[c[2]]
        a[c[0]]=lab+sp
        for j in range(1,c[1]): a[(c[0]+j)%L]='-'
    return ' '.join(a)
if __name__=='__main__':
    U,A,b=load(10); x,K=solve2(A,b)
    L,k,n=map(int,sys.argv[1:4])
    for X in [makeX(x,U),makeX((x+K[0])%2,U)]:
        st,null=harm(L,X,k,n); print('dim',len(null))
        for v in null:
            v=v/np.abs(v).max()
            m=min(abs(t) for t in v if abs(t)>1e-6); v=v/m
            for s,c in zip(st,v):
                if abs(c)>1e-6: print('  %8.4f  %s'%(c,pretty(s,L)))
        break
