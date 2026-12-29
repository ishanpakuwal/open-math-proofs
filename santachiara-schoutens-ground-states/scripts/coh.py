import sys, numpy as np, random
from m import configs, Qup, nup, ndn, X0
from sol import load, solve2
P=1000003
def rankp(M):
    M=M.copy()%P; r=0; R,C=M.shape
    for c in range(C):
        p=next((i for i in range(r,R) if M[i,c]),None)
        if p is None: continue
        M[[r,p]]=M[[p,r]]
        inv=pow(int(M[r,c]),P-2,P); M[r]=(M[r]*inv)%P
        nz=np.nonzero(M[:,c])[0]
        for i in nz:
            if i!=r: M[i]=(M[i]-M[i,c]*M[r])%P
        r+=1
    return r
def makeX(signs,U):
    sg={U[i]:(-1)**int(signs[i]) for i in range(len(U))}
    X={}
    for t in X0:
        X[t]=(lambda t: lambda n,m: sg.get((t,n,m),1)*abs(X0[t](n,m)))(t)
    return X
def cohom(L,X,sectors=None):
    cf=configs(L)
    by={}
    for s in cf: by.setdefault((nup(s),ndn(s)),[]).append(s)
    ix={k:{s:i for i,s in enumerate(v)} for k,v in by.items()}
    def mat(k,n):  # (k,n)->(k+1,n)
        src=by.get((k,n),[]); tgt=ix.get((k+1,n),{})
        M=np.zeros((len(tgt),len(src)),dtype=np.int64)
        for j,s in enumerate(src):
            if k+n+1>=L: return None
            for t,v in Qup(s,L,X).items(): M[tgt[t],j]=v
        return M
    res={}
    for (k,n) in sorted(by):
        if sectors and (k,n) not in sectors: continue
        if k+n+1>=L-0: continue
        d=len(by[(k,n)])
        Mout=mat(k,n); Min=mat(k-1,n) if k>0 else None
        rout=rankp(Mout) if Mout is not None and Mout.size else 0
        rin=rankp(Min) if Min is not None and Min.size else 0
        h=d-rout-rin
        if h: res[(k,n)]=h
    return res
if __name__=='__main__':
    U,A,b=load(10); x,K=solve2(A,b)
    # find modulus vector: kernel element not in gauge -> just try x and x+each K, classify by cohomology
    for L in range(3,int(sys.argv[1])+1):
        out=[]
        for tag,sv in [('x',x)]+[('x+K%d'%j,(x+K[j])%2) for j in range(len(K))]:
            out.append((tag,cohom(L,makeX(sv,U))))
        seen={}
        for tag,r in out: seen.setdefault(str(r),[]).append(tag)
        print(L,{k:v[:3] for k,v in seen.items()})
