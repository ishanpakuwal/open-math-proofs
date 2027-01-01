from ab import *
idn,T=sym(5); W=sorted(closure(T,idn))
c=(1,2,3,4,0); H=closure([c],idn)
cos={}; X=[]
for w in W:
    if w in cos: continue
    C=frozenset(compose(w,h) for h in H); X.append(C)
    for u in C: cos[u]=len(X)-1
x0=cos[idn]; adj={i:{cos[compose(t,next(iter(C)))] for t in T} for i,C in enumerate(X)}
from collections import deque
d={x0:0}; q=deque([x0])
while q:
    a=q.popleft()
    for b in adj[a]:
        if b not in d: d[b]=d[a]+1; q.append(b)
from collections import Counter
print('rank sizes',sorted(Counter(d.values()).items()))
mx=[a for a in d if not any(d[b]==d[a]+1 for b in adj[a])]
print('maximal elements ranks',Counter(d[a] for a in mx))
def cyc(p):
    s=[];seen=set()
    for i in range(len(p)):
        if i in seen: continue
        c=[i];seen.add(i);j=p[i]
        while j!=i: c.append(j);seen.add(j);j=p[j]
        if len(c)>1: s.append(tuple(x+1 for x in c))
    return s
for a in mx:
    if d[a]<max(d.values()): print('non-top maximal coset, rank',d[a],[cyc(u) for u in X[a]])
