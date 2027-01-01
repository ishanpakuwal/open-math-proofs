# S_n, H = <n-cycle>: is Abs(X) graded? Schreier graph on cosets via canonical rep (rotate so w^{-1}... ) 
import itertools, sys
from collections import deque
def run(n):
    # coset wH, H=<c>, c: i->i+1. wH = {w∘c^k}. Represent permutation as tuple p (p[i]=w(i)); w∘c^k (i)= w(i+k). canonical: rotation of tuple with p[0]... choose min rotation
    def canon(p): return min(p[k:]+p[:k] for k in range(n))
    T=[(i,j) for i in range(n) for j in range(i+1,n)]
    def tmul(t,p):  # t∘w : apply transposition to values
        i,j=t; return tuple(j if x==i else i if x==j else x for x in p)
    start=canon(tuple(range(n))); d={start:0}; q=deque([start]); adj={}
    while q:
        a=q.popleft(); nb=set()
        for t in T:
            b=canon(tmul(t,a)); nb.add(b)
            if b not in d: d[b]=d[a]+1; q.append(b)
        adj[a]=nb
    md=max(d.values())
    bad=[a for a in d if d[a]<md and not any(d[b]==d[a]+1 for b in adj[a])]
    from collections import Counter
    return md, sorted(Counter(d.values()).items()), Counter(d[a] for a in bad), bad[:3]
for n in range(3,10):
    print(n, run(n), flush=True)
