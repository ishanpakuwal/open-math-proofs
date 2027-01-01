import itertools, sys
from collections import deque
def compose(p,q): return tuple(p[i] for i in q)  # (p∘q)(i)=p[q[i]]
def inv(p):
    r=[0]*len(p)
    for i,x in enumerate(p): r[x]=i
    return tuple(r)
def closure(gens,idn):
    G={idn}; fr=[idn]
    while fr:
        nf=[]
        for g in fr:
            for s in gens:
                h=compose(s,g)
                if h not in G: G.add(h); nf.append(h)
        fr=nf
    return frozenset(G)
def sym(n):
    idn=tuple(range(n)); T=[]
    for i,j in itertools.combinations(range(n),2):
        p=list(idn); p[i],p[j]=j,i; T.append(tuple(p))
    return idn,T
def typeB(n,D=False):
    N=2*n; idn=tuple(range(N)); T=[]   # point i and i+n = -i
    neg=lambda i:(i+n)%N
    for i,j in itertools.combinations(range(n),2):
        for jj in [j,neg(j)]:
            p=list(idn); p[i],p[jj]=jj,i; p[neg(i)],p[neg(jj)]=neg(jj),neg(i); T.append(tuple(p))
    if not D:
        for i in range(n):
            p=list(idn); p[i],p[neg(i)]=neg(i),i; T.append(tuple(p))
    return idn,T
def dihedral(m):
    idn=tuple(range(m)); T=[tuple((k-i)%m for i in range(m)) for k in range(m)]; return idn,T
def analyze(name,idn,T,maxsub=None):
    W=closure(T,idn); Wl=sorted(W)
    # absolute length
    L={idn:0}; fr=[idn]
    while fr:
        nf=[]
        for g in fr:
            for t in T:
                h=compose(t,g)
                if h not in L: L[h]=L[g]+1; nf.append(h)
        fr=nf
    Tset=set(T)
    # subgroups up to conjugacy: 1- and 2-generated from class reps
    reps=[]; seen=set()
    for g in Wl:
        if g in seen: continue
        reps.append(g); seen|={compose(compose(h,g),inv(h)) for h in Wl}
    subs={}
    def canon(H):  # conjugacy-invariant key: min over conjugates of sorted tuple is expensive; use set of conjugates lazily
        return H
    found=set()
    for g in reps:
        for h in Wl:
            H=closure([g,h],idn)
            if H in found: continue
            # add all conjugates to found
            for x in Wl:
                found.add(frozenset(compose(compose(x,k),inv(x)) for k in H))
            subs[H]=None
    print(name,'|W|',len(W),'subgroup classes (2-gen)',len(subs),flush=True)
    res={'nongraded':[], 'modular_nonrefl':[], 'almostmax':[]}
    Wrank=max(L.values())
    for H in subs:
        if len(H)==len(W): continue
        # cosets wH
        cos={}; X=[]
        for w in Wl:
            if w in cos: continue
            c=frozenset(compose(w,h) for h in H); idx=len(X); X.append(c)
            for u in c: cos[u]=idx
        # Schreier graph distances from H (index of idn)
        x0=cos[idn]; dist={x0:0}; q=deque([x0]); adj={}
        for i,c in enumerate(X):
            w=next(iter(c)); adj[i]={cos[compose(t,w)] for t in T}
        while q:
            a=q.popleft()
            for b in adj[a]:
                if b not in dist: dist[b]=dist[a]+1; q.append(b)
        md=max(dist.values())
        graded=all(any(dist[b]==dist[a]+1 for b in adj[a]) for a in dist if dist[a]<md)
        isrefl = closure([t for t in H if t in Tset] or [idn],idn)==H
        # modular: each coset has minimum in Abs(W): w0 with L(w0 h)=L(w0)+L(h) for all h
        modular=True
        for c in X:
            m=min(L[u] for u in c); cands=[u for u in c if L[u]==m]
            if not any(all(L[compose(u,h)]==L[u]+L[h] for h in H) for u in cands): modular=False; break
        if not graded: res['nongraded'].append((len(H),isrefl,modular,md))
        if modular and not isrefl: res['modular_nonrefl'].append(len(H))
        if isrefl and len(X)>1:
            if all(sum(1 for u in c if u in Tset)==1 for i,c in enumerate(X) if i!=x0):
                res['almostmax'].append((len(H),modular))
    print(name,{k:v[:12] for k,v in res.items()},flush=True)
    return res
if __name__=='__main__':
    for n in [3,4,5]: analyze(f'A{n-1}',*sym(n))
    for m in [4,5,6,8]: analyze(f'I2({m})',*dihedral(m))
    analyze('B3',*typeB(3)); analyze('D4',*typeB(4,True))
