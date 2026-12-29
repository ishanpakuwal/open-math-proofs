import sys, numpy as np
from m import configs, Qup, nup, ndn
from coh import makeX
from sol import load, solve2
from mom import T
def run(L,X,secs):
    cf=configs(L); by={}
    for s in cf: by.setdefault((nup(s),ndn(s)),[]).append(s)
    ix={k:{s:i for i,s in enumerate(v)} for k,v in by.items()}
    def Qm(k,n):
        src=by.get((k,n),[]); tgt=ix.get((k+1,n),{})
        M=np.zeros((len(tgt),len(src)))
        for j,s in enumerate(src):
            for t,v in Qup(s,L,X).items(): M[tgt[t],j]=v
        return M
    def Tm(k,n):
        src=by.get((k,n),[]); M=np.zeros((len(src),len(src)))
        for j,s in enumerate(src):
            t,sg=T(s,L); M[ix[(k,n)][t],j]=sg
        return M
    out={}
    for (k,n) in secs:
        if (k,n) not in by: continue
        Tc=Tm(k,n); Tl=Tm(k-1,n) if (k-1,n) in by else None; Tr=Tm(k+1,n) if (k+1,n) in by else None
        Mo=Qm(k,n) if (k+1,n) in by else None; Mi=Qm(k-1,n) if (k-1,n) in by else None
        for p in range(L):
            w=np.exp(2j*np.pi*p/L)
            def proj(Tx):
                d=Tx.shape[0]; Pm=np.zeros((d,d),complex); Tp=np.eye(d)
                for j in range(L): Pm+=w**(-j)*Tp; Tp=Tx@Tp
                Pm/=L
                u,s,vh=np.linalg.svd(Pm); r=(s>1e-8).sum(); return u[:,:r]
            Bc=proj(Tc); d=Bc.shape[1]
            ro=0; ri=0
            if Mo is not None and d: ro=np.linalg.matrix_rank(Mo@Bc,1e-8)
            if Mi is not None:
                Bl=proj(Tl)
                if Bl.shape[1] and d: ri=np.linalg.matrix_rank(Bc.conj().T@Mi@Bl,1e-8)
            h=d-ro-ri
            if h: out[(k,n,p)]=h
    return out
if __name__=='__main__':
    U,A,b=load(10); x,K=solve2(A,b)
    for L in range(4,int(sys.argv[1])+1,2):
        secs=[(n,n) for n in range(1,L//2)]
        print(L,run(L,makeX(x,U),secs))
