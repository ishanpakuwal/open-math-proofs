# Independent check: reads a list of perfect matchings and checks the (n-3,1,1,1) condition
# directly: every set of three pairwise disjoint edges lies in the same number c of the matchings,
# with 0 < c and the set not equal to all perfect matchings.
import json,sys,itertools
from math import prod
d=json.load(open(sys.argv[1])); N=d["points"]; D=[tuple(tuple(e) for e in m) for m in d["matchings"]]
assert all(sorted(v for e in m for v in e)==list(range(N)) for m in D), "not perfect matchings"
assert len(set(D))==len(D), "repeated matching"
cnt={}
for m in D:
    for t in itertools.combinations(sorted(tuple(sorted(e)) for e in m),3):
        cnt[t]=cnt.get(t,0)+1
# all triples of pairwise disjoint edges
edges=list(itertools.combinations(range(N),2))
alltriples=0; vals=set()
for t in itertools.combinations(edges,3):
    if len({v for e in t for v in e})==6:
        alltriples+=1; vals.add(cnt.get(t,0))
total=prod(range(N-1,0,-2))
print("points",N,"|D|",len(D),"of",total,"perfect matchings; triples",alltriples,"counts seen",sorted(vals))
print("VALID non-trivial (n-3,1,1,1)-factorisation" if len(vals)==1 and min(vals)>0 and len(D)<total else "NOT valid")
