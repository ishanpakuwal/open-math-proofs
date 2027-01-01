import sys,itertools
X=[tuple(map(int,l.strip())) for l in open(sys.argv[1]) if l.strip()]
N=len(X[0]);V=10
assert len(set(X))==len(X)==5040
assert all(len(set(v))==N and all(0<=a<V for a in v) for v in X)
# every line (position p, other entries fixed) has exactly one
from collections import Counter
c=Counter((p,v[:p]+v[p+1:]) for v in X for p in range(N))
assert max(c.values())==1
nl=N*len(list(itertools.permutations(range(V),N-1)))
print('lines',nl,'covered',len(c)); assert len(c)==nl
print('OK perfect independent set, size',len(X),'= 10!/6! =',3628800//720)
