import itertools,sys
from s import g6
SP=sys.argv[1]=='sp'
def orders(D):
    vals=range(D+1)
    for p in itertools.permutations(vals):
        r={c:-i for i,c in enumerate(p)}
        if SP:
            ok=all(not(r[b]<r[a] and r[b]<r[c]) for a,b,c in itertools.combinations(vals,3))
            if not ok: continue
        yield r
for l in sys.stdin:
    l=l.strip(); n,adj=g6(l)
    for k in range(2,n):
        allocs=list(itertools.combinations(range(n),k))
        mvs=set()
        for occ in allocs:
            S=set(occ); m=set()
            for v in occ:
                a=len(adj[v]&S)
                for z in adj[v]-S:
                    b=len((adj[z]&S)-{v})
                    if b!=a: m.add((a,b))
            mvs.add(frozenset(m))
        if frozenset() in mvs: continue
        D=min(max(len(x) for x in adj),k-1)
        for r in orders(D):
            if all(any(r[b]>r[a] for a,b in m) for m in mvs): print("BAD",l,k,sorted(r,key=lambda c:r[c],reverse=True)); sys.stdout.flush(); break
print("done",file=sys.stderr)
