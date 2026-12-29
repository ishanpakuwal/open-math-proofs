import sys, numpy as np
L=int(sys.argv[1])
sys.argv=[sys.argv[0],str(L)]
exec(open('spec.py').read().split("secs=sorted")[0])
secs=sorted(set((nup(s),ndn(s)) for s in cf))
for sec in secs:
    if sum(sec)>L-2: continue
    idx=[i for i,s in enumerate(cf) if (nup(s),ndn(s))==sec]
    h=H[np.ix_(idx,idx)]; t=Tm[np.ix_(idx,idx)]
    out={}
    for p in range(L):
        w=np.exp(2j*np.pi*p/L); d=len(idx)
        Pm=sum(w**(-j)*np.linalg.matrix_power(t,j) for j in range(L))/L
        u,s,vh=np.linalg.svd(Pm); r=(s>1e-8).sum()
        if r==0: continue
        B=u[:,:r]; e=np.linalg.eigvalsh(B.conj().T@h@B)
        out[p]=sorted(np.round(2*e.real,2))
    print(sec,{('t=1' if p==0 else ('t=-1' if 2*p==L else 'p=%d'%p)):v for p,v in out.items()})
