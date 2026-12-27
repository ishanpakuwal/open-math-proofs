import itertools,sys,time
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
def sig(n,m,csizes):
    sets=[frozenset(c) for s in csizes for c in itertools.combinations(range(n),s)]
    w=WCNF()
    for t in range(1,m+1):
        for T in itertools.combinations(range(n),t):
            T=set(T); w.append([i+1 for i,B in enumerate(sets) if len(T-B)==1])
    for i in range(len(sets)): w.append([-(i+1)],weight=1)
    with RC2(w) as r: mod=r.compute(); return sum(v>0 for v in mod)
for a in sys.argv[1:]:
    n,m=map(int,a.split(','))
    t=time.time()
    x=sig(n,m,[m-1]); y=sig(n,m,range(0,m))
    print(n,m,'only m-1',x,'all',y,round(time.time()-t),flush=True)
