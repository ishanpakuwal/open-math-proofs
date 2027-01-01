from fractions import Fraction as F
import itertools
from core2 import make
tot=(5,2,3)  # A-red, A-blue, B-red
A="7/8 6/7 5/6 8/9 4/5 1/1 7/9 3/4 5/7 2/3 3/5 1/2 1/3 0/1".split()
B="4/5 5/6 6/7 7/9 3/4 7/8 5/7 2/3 3/5 1/2 1/3 0/1 8/9 1/1".split()
rank=[{F(t):i for i,t in enumerate(A)},{F(t):i for i,t in enumerate(B)}]
core,coal,rat=make([(0,1,5),(0,0,2),(1,1,3)])
cat=[0,0,1]
# partitions
def parts(rem,maxv):
    if sum(rem)==0: yield []; return
    for v in coal:
        if v>maxv or any(a>b for a,b in zip(v,rem)): continue
        yield from ([v]+r for r in parts(tuple(b-a for a,b in zip(v,rem)),v))
P=list(parts(tot,tot)); print(len(P),"partitions")
def blockers(p):
    cur=[[] for _ in range(3)]
    for v in p:
        for k in range(3): cur[k]+=[rank[cat[k]][rat[v]]]*v[k]
    return [v for v in coal if all(v[k]==0 or sum(1 for x in cur[k] if rank[cat[k]][rat[v]]<x)>=v[k] for k in range(3))]
bl={tuple(map(tuple,p)):set(blockers(p)) for p in P}
assert all(bl.values())
# greedy cover
rem=set(bl); chosen=[]
while rem:
    best=max(coal,key=lambda v: sum(1 for p in rem if v in bl[p]))
    chosen.append(best); rem={p for p in rem if best not in bl[p]}
print("cover:",[(v,str(rat[v])) for v in chosen])
