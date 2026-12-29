import itertools,sys
k=4; R=3; S=int(sys.argv[1]); UNIT=int(sys.argv[2])
def idx(p): return sum(p[i]*S**i for i in range(k))+1
pts=list(itertools.product(range(S),repeat=k))
def nbrs(v):
    out=[]
    for i in range(k):
        for e in (1,-1):
            w=list(v); w[i]+=e; out.append(tuple(w))
    return out
centers=[v for v in pts if all(0<a<S-1 for a in v)]
clauses=[]; meta=[]   # meta: (center, kind, subset-index-tuple)
for c in centers:
    nb=nbrs(c); x=idx(c); nv=[idx(w) for w in nb]
    for j in range(8):
        clauses.append([-x,-nv[j]]); meta.append((c,0,(j,)))
    for sub in itertools.combinations(range(8),4):
        clauses.append([x]+[-nv[j] for j in sub]); meta.append((c,1,sub))
    for sub in itertools.combinations(range(8),6):
        clauses.append([x]+[nv[j] for j in sub]); meta.append((c,2,sub))

N=len(clauses)
occ={}
for ci,cl in enumerate(clauses):
    for l in cl: occ.setdefault(-l,[]).append(ci)   # clauses where literal l falsifies a literal
order=sorted(pts,key=lambda v: sum(abs(2*t-(S-1)) for t in v))
nvar=S**k
lrat=[]; nextid=[N+1]; used=set()
def propagate(assign,trail,start):
    # assign: dict var->bool ; trail: list of (lit, reason) ; returns conflict clause id or None
    q=list(range(start,len(trail)))
    # initial: check all clauses once if start==0
    pending=set()
    if start==0:
        pending=set(range(N))
    else:
        for t in range(start,len(trail)):
            pending.update(occ.get(trail[t][0],[]))
    while pending:
        ci=pending.pop(); cl=clauses[ci]
        unk=None; nunk=0; sat=False
        for l in cl:
            v=assign.get(abs(l))
            if v is None: nunk+=1; unk=l
            elif v==(l>0): sat=True;break
        if sat: continue
        if nunk==0: return ci
        if nunk==1:
            assign[abs(unk)]=(unk>0); trail.append((unk,ci)); pending.update(occ.get(unk,[]))
    return None
def emit(lits,hints):
    i=nextid[0]; nextid[0]+=1
    lrat.append(f"{i} {' '.join(map(str,lits))} 0 {' '.join(map(str,hints))} 0")
    return i
def solve(assign,trail,decs,start):
    conf=propagate(assign,trail,start)
    if conf is not None:
        pos={abs(l):(j,r) for j,(l,r) in enumerate(trail)}
        need=set(); stack=[conf]; seen=set()
        while stack:
            ci=stack.pop()
            for l in clauses[ci]:
                j,r=pos.get(abs(l),(None,None))
                if j is not None and r is not None and j not in need:
                    need.add(j); stack.append(r)
        hints=[trail[j][1]+1 for j in sorted(need)]+[conf+1]
        for h in hints: used.add(h-1)
        return emit([-d for d in decs],hints)
    best=next((v for v in order if idx(v) not in assign),None)
    if best is None: raise Exception("SAT?!")
    x=idx(best); ids=[]
    for lit in (x,-x):
        a=dict(assign); t=list(trail); a[x]=(lit>0); t.append((lit,None))
        ids.append(solve(a,t,decs+[lit],len(t)-1))
    return emit([-d for d in decs],ids)
sys.setrecursionlimit(100000)
final=solve({},[],[],0)
print("leaves/lines",len(lrat),"used clauses",len(used))
open("full.lrat","w").write("\n".join(lrat)+"\n")
with open("full.cnf","w") as f:
    f.write(f"p cnf {nvar} {N}\n")
    for cl in clauses: f.write(" ".join(map(str,cl))+" 0\n")
print("N",N,"lines",len(lrat))
