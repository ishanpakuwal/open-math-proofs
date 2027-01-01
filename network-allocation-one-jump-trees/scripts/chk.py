import sys,itertools
from s import g6
l=sys.argv[1]; k=int(sys.argv[2]); order=list(map(int,sys.argv[3].split(',')))  # best to worst
rank={c:-i for i,c in enumerate(order)}
n,adj=g6(l); print([(i,j) for i in range(n) for j in adj[i] if i<j])
stable=0
for occ in itertools.combinations(range(n),k):
    S=set(occ); ok=True
    for v in occ:
        a=len(adj[v]&S)
        for z in adj[v]-S:
            b=len((adj[z]&S)-{v})
            if rank.get(b,-99)>rank.get(a,-99): ok=False
    if ok: stable+=1; print("stable",occ)
print("stable count",stable)
