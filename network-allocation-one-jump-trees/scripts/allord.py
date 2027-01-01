import itertools,sys
from s import g6
l=sys.argv[1];k=int(sys.argv[2]); n,adj=g6(l); D=max(len(a) for a in adj)
allocs=list(itertools.combinations(range(n),k))
# needed moves per alloc
mv=[]
for occ in allocs:
    S=set(occ); m=set()
    for v in occ:
        a=len(adj[v]&S)
        for z in adj[v]-S:
            b=len((adj[z]&S)-{v})
            if b!=a: m.add((a,b))
    mv.append(m)
for p in itertools.permutations(range(D+1)):
    r={c:-i for i,c in enumerate(p)}
    if all(any(r[b]>r[a] for a,b in m) for m in mv): print("bad order",p)
for i,(occ,m) in enumerate(zip(allocs,mv)):
    pass
# minimal hitting: print distinct move sets
print(sorted(set(tuple(sorted(m)) for m in mv)))
