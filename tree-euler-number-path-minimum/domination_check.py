# c_j: linear extensions of spider (X with down-up chains of lengths a,b) with X at rank j; d_j for single chain a+b
import sys
from functools import lru_cache
def counts(chains):
    # vertices: 0 = X (max type); chains list of lengths
    n=1+sum(chains); pred=[0]*n; idx=1; parent={}
    for L in chains:
        prev=0
        for i in range(L):
            v=idx; idx+=1
            # edge prev-v: types alternate: X max, first child min, ...
            # determine type of prev: depth parity
            parent[v]=prev; prev=v
    depth=[0]*n
    for v in range(1,n): depth[v]=depth[parent[v]]+1
    for v in range(1,n):
        u=parent[v]
        if depth[u]%2==0: pred[u]|=1<<v   # u max type: v below u
        else: pred[v]|=1<<u
    # count linear extensions with X at position j: DP over subsets, record when X placed
    from collections import defaultdict
    dp={0:1}; res=[0]*(n+1)
    full=(1<<n)-1
    # forward counts
    f=[0]*(1<<n); f[0]=1
    for S in range(1<<n):
        if not f[S]: continue
        for v in range(n):
            if not S>>v&1 and pred[v]&S==pred[v]: f[S|1<<v]+=f[S]
    # backward counts g[S] = number of ways to complete from S
    g=[0]*(1<<n); g[full]=1
    for S in range(full,-1,-1):
        if S==full: continue
        t=0
        for v in range(n):
            if not S>>v&1 and pred[v]&S==pred[v]: t+=g[S|1<<v]
        g[S]=t
    for S in range(1<<n):
        if S&1==0 and f[S] and pred[0]&S==pred[0]:
            j=bin(S).count('1')+1
            res[j]+=f[S]*g[S|1]
    return res[1:]
bad=0
for a in range(1,9):
    for b in range(a,9):
        if a+b>15: continue
        c=counts([a,b]); d=counts([a+b])
        tc=0; td=0; ok=True
        for j in range(len(c)-1,-1,-1):
            tc+=c[j]; td+=d[j]
            if tc<td: ok=False
        if not ok: bad+=1; print("fail",a,b,c,d)
print("bad",bad)
print(counts([2,2]),counts([4]))
