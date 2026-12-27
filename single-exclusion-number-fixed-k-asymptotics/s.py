import itertools,sys,time
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
def S(n,k):
    tr=[frozenset(c) for c in itertools.combinations(range(n),k+1)]
    w=WCNF()
    for u in range(k,n):
        for U in itertools.combinations(range(n),u):
            U=set(U); w.append([i+1 for i,B in enumerate(tr) if len(B&U)==k])
    for i in range(len(tr)): w.append([-(i+1)],weight=1)
    with RC2(w,solver='g4') as r: mod=r.compute(); return r.cost,[sorted(tr[v-1]) for v in mod if v>0]
for n in map(int,sys.argv[1:]):
    t=time.time(); c,f=S(n,2); print(n,c,'C(n,2)/2=',n*(n-1)/4,'HSR ub',(n+1)//2*(n//2)-1,round(time.time()-t),f,flush=True)
