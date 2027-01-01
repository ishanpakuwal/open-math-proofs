import sys,itertools
from collections import Counter
V=int(sys.argv[2]); N=5
X=[tuple(map(int,l.split())) for l in open(sys.argv[1]) if l.strip()]
assert len(set(X))==len(X) and all(len(set(v))==N and all(0<=a<V for a in v) for v in X)
c=Counter((p,v[:p]+v[p+1:]) for v in X for p in range(N))
nl=N*V*(V-1)*(V-2)*(V-3)
print('size',len(X),'target',V*(V-1)*(V-2)*(V-3),'max per line',max(c.values()),'lines hit',len(c),'of',nl)
assert max(c.values())==1 and len(c)==nl and len(X)==V*(V-1)*(V-2)*(V-3); print('OK')
