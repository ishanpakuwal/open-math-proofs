import itertools,sys
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
s=int(sys.argv[1]); k=int(sys.argv[2]); c=int(sys.argv[3])
V=list(itertools.product(range(s),repeat=k)); idx={v:i+1 for i,v in enumerate(V)}
pool=IDPool(start_from=len(V)+1); cl=[]
for v in V:
    if all(0<a<s-1 for a in v):
        nb=[]
        for i in range(k):
            for d in (1,-1):
                w=list(v); w[i]+=d; nb.append(idx[tuple(w)])
        x=idx[v]
        for y in nb: cl.append([-x,-y])          # T independent
        for e in CardEnc.equals(nb,bound=c,vpool=pool,encoding=EncType.seqcounter).clauses:
            cl.append([x]+e)                      # non-T: exactly c
S=Cadical153(bootstrap_with=cl)
print(s,k,c,S.solve(),flush=True)
