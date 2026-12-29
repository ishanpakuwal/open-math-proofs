import itertools, numpy as np
def m1(L,F):
    st=[s for s in itertools.combinations(range(L),F) if all(((b-a)%L)>1 for a,b in zip(s,s[1:]+s[:1])) or F<2]
    st=[s for s in itertools.combinations(range(L),F) if all((x+1)%L not in s for x in s)]
    up=[s for s in itertools.combinations(range(L),F+1) if all((x+1)%L not in s for x in s)]
    iu={s:i for i,s in enumerate(up)}
    Q=np.zeros((len(up),len(st)))
    for j,s in enumerate(st):
        for i in range(L):
            if i in s or (i-1)%L in s or (i+1)%L in s: continue
            t=tuple(sorted(s+(i,))); sg=(-1)**sum(1 for x in s if x<i)
            Q[iu[t],j]+=sg
    dn=[s for s in itertools.combinations(range(L),F-1) if all((x+1)%L not in s for x in s)] if F>0 else []
    idn={s:i for i,s in enumerate(dn)}
    Qd=np.zeros((len(st),len(dn)))
    for j,s in enumerate(dn):
        for i in range(L):
            if i in s or (i-1)%L in s or (i+1)%L in s: continue
            t=tuple(sorted(s+(i,))); sg=(-1)**sum(1 for x in s if x<i)
            Qd[st.index(t),j]+=sg
    H=Q.T@Q+Qd@Qd.T
    Tm=np.zeros((len(st),len(st)))
    for j,s in enumerate(st):
        t=[(x+1)%L for x in s]; sg=(-1)**(F-1) if L-1 in s else 1
        Tm[st.index(tuple(sorted(t))),j]=sg
    for p in [0]:
        Pm=sum(np.linalg.matrix_power(Tm,j) for j in range(L))/L
        u,s,vh=np.linalg.svd(Pm); B=u[:,:(s>1e-8).sum()]
        print(L,F,'t=1 H_M1:',np.round(np.linalg.eigvalsh(B.T@H@B),3),' all:',np.round(np.linalg.eigvalsh(H),3))
m1(6,2); m1(4,2); m1(6,3)
