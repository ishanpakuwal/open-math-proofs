import sys
from ortools.sat.python import cp_model
k=int(sys.argv[1]); n=int(sys.argv[2]); r,s=1,2*k; m=2*k+1
V=[(x,y) for x in range(n) for y in range(m)]; idx={v:i for i,v in enumerate(V)}
M=cp_model.CpModel(); arcs=[]; lits={}
for (x,y) in V:
    for dx,dy in [(r,s),(s,r)]:
        for sx in (1,-1):
            for sy in (1,-1):
                u=(x+sx*dx,y+sy*dy)
                if u in idx:
                    l=M.NewBoolVar(""); arcs.append((idx[(x,y)],idx[u],l)); lits[(idx[(x,y)],idx[u])]=l
M.AddCircuit(arcs)
S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=float(sys.argv[3]); S.parameters.num_workers=8
st=S.Solve(M); print(k,n,S.StatusName(st), S.WallTime())
if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
    succ={a:b for (a,b),l in lits.items() if S.Value(l)}
    cyc=[0]; 
    while len(cyc)<len(V): cyc.append(succ[cyc[-1]])
    open(f"cyc_{k}_{n}.txt","w").write(" ".join(f"{V[i][0]},{V[i][1]}" for i in cyc)+"\n")
