import sys,json
sys.setrecursionlimit(100000)
Q=json.load(open(sys.argv[1]))['9']; k=9
def plays(i,j,d): return Q[i][d]!=Q[k+j][d]
def var(i,j,d): return 81*i+9*j+d+1   # DIMACS
R=range(k)
C=[]
for i in R:
  for j in R: C.append([var(i,j,d) for d in R])
for i in R:
  for j in R:
    for d in R:
      for e in R:
        if d<e: C.append([-var(i,j,d),-var(i,j,e)])
for i in R:
  for d in R: C.append([var(i,j,d) for j in R])
for i in R:
  for d in R:
    for j in R:
      for t in R:
        if j<t: C.append([-var(i,j,d),-var(i,t,d)])
for j in R:
  for d in R: C.append([var(i,j,d) for i in R])
for j in R:
  for d in R:
    for i in R:
      for t in R:
        if i<t: C.append([-var(i,j,d),-var(t,j,d)])
for i in R:
  for j in R:
    for d in R:
      if not plays(i,j,d): C.append([-var(i,j,d)])
N=len(C); nvar=729
occ={}
for ci,cl in enumerate(C):
    for l in cl: occ.setdefault(-l,[]).append(ci)
lrat=[]; nextid=[N+1]
def propagate(assign,trail,start):
    pending=set(range(N)) if start==0 else set()
    for t in range(start,len(trail)): pending.update(occ.get(trail[t][0],[]))
    while pending:
        ci=pending.pop(); cl=C[ci]; unk=None; nunk=0; sat=False
        for l in cl:
            v=assign.get(abs(l))
            if v is None: nunk+=1; unk=l
            elif v==(l>0): sat=True; break
        if sat: continue
        if nunk==0: return ci
        if nunk==1:
            assign[abs(unk)]=(unk>0); trail.append((unk,ci)); pending.update(occ.get(unk,[]))
    return None
def emit(lits,hints):
    i=nextid[0]; nextid[0]+=1
    lrat.append(f"{i} {' '.join(map(str,lits))} 0 {' '.join(map(str,hints))} 0"); return i
def solve(assign,trail,decs,start):
    conf=propagate(assign,trail,start)
    if conf is not None:
        pos={abs(l):(j,r) for j,(l,r) in enumerate(trail)}
        need=set(); stack=[conf]
        while stack:
            ci=stack.pop()
            for l in C[ci]:
                j,r=pos.get(abs(l),(None,None))
                if j is not None and r is not None and j not in need:
                    need.add(j); stack.append(r)
        hints=[trail[j][1]+1 for j in sorted(need)]+[conf+1]
        return emit([-d for d in decs],hints)
    # branch: cell (i,j) with fewest unassigned-true-possible days
    best=None
    for i in R:
      for j in R:
        if any(assign.get(var(i,j,d))==True for d in R): continue
        opts=[d for d in R if assign.get(var(i,j,d)) is None]
        if best is None or len(opts)<len(best[2]): best=(i,j,opts)
    if best is None: raise Exception("SAT")
    x=var(best[0],best[1],best[2][0]); ids=[]
    for lit in (x,-x):
        a=dict(assign); t=list(trail); a[x]=(lit>0); t.append((lit,None))
        ids.append(solve(a,t,decs+[lit],len(t)-1))
    return emit([-d for d in decs],ids)
solve({},[],[],0)
open("hap9.lrat","w").write("\n".join(lrat)+"\n")
with open("hap9.cnf","w") as f:
    f.write(f"p cnf {nvar} {N}\n")
    for cl in C: f.write(" ".join(map(str,cl))+" 0\n")
print("N",N,"lines",len(lrat))
