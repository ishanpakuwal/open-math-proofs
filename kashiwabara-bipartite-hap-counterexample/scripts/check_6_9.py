import json,sys
from fractions import Fraction

from frac import frac,o
for k in range(6,10):
    Q=o[str(k)]
    assert all(sum(Q[v][d] for v in range(2*k))==k for d in range(k))
    D,y,ok=frac(k)
    def okr(i,j,d): return Q[i][d]!=Q[k+j][d]
    rows=[]
    for i in range(k):
        rs=[]
        def bt(j,used,cur):
            if j==k: rs.append(tuple(cur)); return
            for d in range(k):
                if d not in used and okr(i,j,d): bt(j+1,used|{d},cur+[d])
        bt(0,frozenset(),[]); rows.append(rs)
    order=sorted(range(k),key=lambda i:len(rows[i]))
    found=[False]; nodes=[0]
    def s(idx,chosen):
        nodes[0]+=1
        if idx==k: found[0]=True; return
        for r in rows[order[idx]]:
            if all(r[j]!=c[j] for c in chosen for j in range(k)):
                s(idx+1,chosen+[r])
                if found[0]: return
    s(0,[])
    print('k',k,'balanced ok, fractional exact',ok,'denominator',D,'schedule exists',found[0],'search nodes',nodes[0])
