import sys,itertools
from collections import defaultdict
def matchings(pts):
    if not pts: yield (); return
    a=pts[0]
    for i in range(1,len(pts)):
        b=pts[i]; rest=pts[1:i]+pts[i+1:]
        for m in matchings(rest): yield ((a,b),)+m
def canon_m(m): return tuple(sorted(tuple(sorted(e)) for e in m))
def act(g,m): return canon_m([(g[a],g[b]) for a,b in m])
def orbits(objs,gens,actf):
    idx={o:i for i,o in enumerate(objs)}
    orb=[-1]*len(objs); reps=[]
    for i,o in enumerate(objs):
        if orb[i]>=0: continue
        k=len(reps); reps.append(o); orb[i]=k; st=[o]
        while st:
            x=st.pop()
            for g in gens:
                y=actf(g,x); j=idx[y]
                if orb[j]<0: orb[j]=k; st.append(y)
    return orb,reps
def run(N,gens,name):
    pts=list(range(N)); n=N//2
    M=[canon_m(m) for m in matchings(pts)]
    morb,mreps=orbits(M,gens,act)
    T=set()
    for m in M:
        for t in itertools.combinations(m,3): T.add(tuple(sorted(t)))
    T=sorted(T)
    torb,treps=orbits(T,gens,lambda g,t: canon_m([(g[a],g[b]) for a,b in t]))
    msize=[0]*len(mreps)
    for o in morb: msize[o]+=1
    # incidence: for each triple-orbit rep, count matchings by orbit containing it
    Tset=set(treps); A=[[0]*len(mreps) for _ in treps]; tid={t:i for i,t in enumerate(treps)}
    for mi,m in enumerate(M):
        for t in itertools.combinations(m,3):
            if t in tid: A[tid[t]][morb[mi]]+=1
    full=[sum(r) for r in A]
    print(name,"N",N,"matching orbits",len(mreps),"triple orbits",len(treps),"full index",full[0],flush=True)
    sols=[]
    K=len(mreps)
    if K<=26:
        for mask in range(1,(1<<K)-1):
            v=[sum(A[r][j] for j in range(K) if mask>>j&1) for r in range(len(treps))]
            if len(set(v))==1: sols.append((v[0],[j for j in range(K) if mask>>j&1],sum(msize[j] for j in range(K) if mask>>j&1)))
        print(" solutions (index, orbits, size):",sols[:10],len(sols))
    return A,msize
def pgl(q):
    # points 0..q-1 field, q = infinity
    inf=q
    def mob(a,b,c,d):
        g=[]
        for x in range(q+1):
            if x==inf: y=inf if c==0 else a*pow(c,-1,q)%q
            else:
                den=(c*x+d)%q
                y=inf if den==0 else (a*x+b)*pow(den,-1,q)%q
            g.append(y)
        return g
    prim=next(r for r in range(2,q) if len({pow(r,k,q) for k in range(q-1)})==q-1)
    return [mob(1,1,0,1),mob(prim,0,0,1),mob(0,q-1,1,0)], [mob(1,1,0,1),mob(prim*prim%q,0,0,1),mob(0,q-1,1,0)]
if __name__=="__main__":
    q=int(sys.argv[1])
    G,Gpsl=pgl(q)
    run(q+1,G,"PGL(2,%d)"%q)
    run(q+1,Gpsl,"PSL(2,%d)"%q)
