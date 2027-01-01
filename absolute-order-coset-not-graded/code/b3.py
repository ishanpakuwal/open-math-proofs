from ab import *
from collections import deque, Counter
idn,T=typeB(3); W=sorted(closure(T,idn))
def subgroups_all():
    seen=set(); out=[]
    for g in W:
        for h in W:
            H=closure([g,h],idn)
            if H not in seen: seen.add(H); out.append(H)
    return out
def info(H):
    cos={}; X=[]
    for w in W:
        if w in cos: continue
        C=frozenset(compose(w,h) for h in H); X.append(C)
        for u in C: cos[u]=len(X)-1
    x0=cos[idn]; adj={i:{cos[compose(t,next(iter(C)))] for t in T} for i,C in enumerate(X)}
    d={x0:0}; q=deque([x0])
    while q:
        a=q.popleft()
        for b in adj[a]:
            if b not in d: d[b]=d[a]+1; q.append(b)
    md=max(d.values()); bad=[a for a in d if d[a]<md and not any(d[b]==d[a]+1 for b in adj[a])]
    return X,d,bad
def sp(p):  # signed permutation notation: points 0..2 -> +1..+3, 3..5 -> -1..-3
    f=lambda i: (i%3+1)*(1 if i<3 else -1)
    return [f(p[i]) for i in range(3)]
for H in subgroups_all():
    X,d,bad=info(H)
    if bad: print('|H|',len(H),[sp(h) for h in H],'rank sizes',sorted(Counter(d.values()).items()),'bad coset',[sp(u) for u in X[bad[0]]],'rank',d[bad[0]]); break
