import sys, itertools
from ortools.sat.python import cp_model
n=int(sys.argv[1]); N=1<<n; FULL=N-1
def trees(S):
    # rooted binary trees on bitmask S: return list of frozensets of clusters (internal, incl S)
    if S&(S-1)==0: return [frozenset()]
    low=S&-S; res=[]
    rest=S^low
    sub=rest
    while True:
        A=sub|low; B=S^A
        if B:
            for ta in trees(A):
                for tb in trees(B):
                    res.append(ta|tb|{S})
        if sub==0: break
        sub=(sub-1)&rest
    return res
from functools import lru_cache
trees=lru_cache(None)(trees)
T_all=trees(FULL)
print(n,len(T_all),file=sys.stderr)
def pers(cl):
    C=set(cl)|{1<<i for i in range(n)}
    P=0
    P|=1  # empty set
    Cl=list(C)
    for A in Cl:
        P|=1<<A
        for B in Cl:
            if B!=A and B&A==B: P|=1<<(A^B)
    return P
Ps=[pers(t) for t in T_all]
def shape(cl):
    def s(S):
        if S&(S-1)==0: return 'x'
        ch=[c for c in cl if c!=S and c&S==c and not any(d!=S and d!=c and d&S==d and c&d==c for d in cl)]
        # children: maximal proper subclusters (including leaves)
        kids=[c for c in cl if c!=S and c&S==c]
        maxk=[c for c in kids if not any(d!=c and d&c==c for d in kids)]
        rem=S
        for c in maxk: rem&=~c
        parts=maxk+[1<<i for i in range(n) if rem>>i&1]
        return '('+','.join(sorted(s(p) for p in parts))+')'
    return s(FULL)
seen={}
for i,t in enumerate(T_all):
    sh=shape(t)
    if sh not in seen: seen[sh]=i
res=[]
for sh,i in seen.items():
    P=Ps[i]
    diffs=set(P^Q for j,Q in enumerate(Ps) if j!=i)
    if 0 in diffs:
        res.append((sh,None)); continue
    # keep minimal diffs
    diffs=sorted(diffs,key=lambda d:bin(d).count('1'))
    mins=[]
    for d in diffs:
        if not any(m&d==m for m in mins): mins.append(d)
    md=cp_model.CpModel(); x=[md.NewBoolVar(f"x{k}") for k in range(N)]
    for d in mins: md.AddBoolOr([x[k] for k in range(N) if d>>k&1])
    md.Minimize(sum(x)); sv=cp_model.CpSolver(); sv.parameters.max_time_in_seconds=600; sv.parameters.num_workers=4
    st=sv.Solve(md)
    res.append((sh,int(sv.ObjectiveValue()), sv.StatusName(st), len(mins)))
for r in res: print(r)
print('max', max((r[1] for r in res if r[1] is not None), default=None), '2n-3=',2*n-3)
