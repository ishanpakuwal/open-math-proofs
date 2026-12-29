import sys, math
from ortools.sat.python import cp_model
from sympy import isprime, n_order
def gamma(n,tl=20):
    L=int(math.floor(math.log2(n)))
    nb=[set() for _ in range(n)]
    for x in range(n):
        for t in range(1,L+1):
            y=(2**t-1-x)%n; nb[x].add(y)
    m=cp_model.CpModel(); v=[m.NewBoolVar("") for _ in range(n)]
    for x in range(n): m.AddBoolOr([v[x]]+[v[y] for y in nb[x]])
    m.Minimize(sum(v))
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=8
    st=s.Solve(m)
    return int(s.ObjectiveValue()), int(s.BestObjectiveBound()), st==cp_model.OPTIMAL
for n in range(int(sys.argv[1]),int(sys.argv[2])+1,2):
    L=math.ceil(math.log2(n))
    ps=[p for p in range(3,L+1) if isprime(p) and n_order(2,p)==p-1]
    if not ps: continue
    p=max(ps); ub=math.ceil(n/p)
    g,lb,opt=gamma(n)
    flag = "VIOLATION" if lb>ub else ("?" if g>ub else "")
    print(n,"p",p,"conj<=",ub,"gamma",g,"lb",lb,"opt",opt,flag); sys.stdout.flush()
