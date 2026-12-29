import numpy as np, itertools
from fractions import Fraction as F
from scipy.optimize import linprog
P=[[0, 1, 1, 1, 1], [0, 0, 1, 0, 0], [1, 0, 1, 1, 1], [0, 1, 0, 1, 0], [1, 1, 0, 0, 1], [1, 1, 1, 0, 0], [1, 1, 0, 1, 0], [0, 0, 0, 1, 0], [1, 0, 1, 0, 1], [0, 0, 0, 0, 1]]
k=5; n=10; r=5
E=[(i,k+j) for i in range(k) for j in range(k)]
for d in range(r): assert sum(P[v][d] for v in range(n))==5
allowed={(e,d) for e,(u,v) in enumerate(E) for d in range(r) if P[u][d]!=P[v][d]}
# exhaustive integral search: assign to each day a perfect matching of allowed edges, edges disjoint covering all
def pms(d,avail):
    # perfect matchings in bipartite K55 using allowed edges of day d among avail edges
    res=[]
    def bt(i,usedR,acc):
        if i==k: res.append(tuple(acc)); return
        for j in range(k):
            e=i*k+j
            if j not in usedR and (e,d) in allowed and e in avail:
                bt(i+1,usedR|{j},acc+[e])
    bt(0,frozenset(),[]); return res
sols=0
def go(d,avail):
    global sols
    if d==r: sols+=1; return
    for m in pms(d,avail): go(d+1,avail-set(m))
go(0,set(range(len(E))))
print("integral schedules:",sols)
# list per-day perfect matchings, then LP over convex combos to get exact solution
M=[pms(d,set(range(25))) for d in range(r)]
print("matchings per day",[len(x) for x in M])
cols=[(d,m) for d in range(r) for m in M[d]]
A=[];b=[]
for e in range(25): A.append([1 if e in m else 0 for (d,m) in cols]); b.append(1)
for d in range(r): A.append([1 if dd==d else 0 for (dd,m) in cols]); b.append(1)
res=linprog(np.zeros(len(cols)),A_eq=np.array(A),b_eq=np.array(b),bounds=(0,1),method='highs')
print(res.status)
lam=[F(x).limit_denominator(100) for x in res.x]
ok=all(sum(lam[c]*A[i][c] for c in range(len(cols)))==b[i] for i in range(len(A))) and all(l>=0 for l in lam)
print("exact rational check:",ok)
for c,l in enumerate(lam):
    if l: print(cols[c],l)
