import sys, networkx as nx
from collections import Counter
exec(open('search_small_graphs.py').read().split('mx=')[0])
def glex(E,names):
    n=len(names); adj={v:set() for v in range(n)}
    for u,v in E: adj[names.index(u)].add(names.index(v)); adj[names.index(v)].add(names.index(u))
    L=lexbfs_all(adj,n); f={s:lexplus(adj,n,s) for s in L}
    cyc=Counter();seen=set();reps={}
    for s in L:
        path=[];x=s;idx={}
        while x not in idx and x not in seen:
            idx[x]=len(path);path.append(x);x=f[x]
        if x in idx:
            k=len(path)-idx[x]; cyc[k]+=1; reps.setdefault(k,[]).append(path[idx[x]:])
        seen.update(path)
    return len(L),cyc,reps
E=[('a', 'c'), ('a', 'e'), ('a', 'f'), ('b', 'a'), ('b', 'c'), ('c', 'd'), ('c', 'e'), ('c', 'z'), ('d', 'z'), ('e', 'd'), ('e', 'f'), ('e', 'y'), ('f', 'y'), ('x', 'a'), ('x', 'b')]
names='xbacefdzy'
N,c,r=glex(E,names); print(N,c)
for k in r:
    print(k,[''.join(names[v] for v in s) for s in r[k][0]])
