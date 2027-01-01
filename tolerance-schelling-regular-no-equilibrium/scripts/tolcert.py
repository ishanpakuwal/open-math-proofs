import sys, itertools, networkx as nx
from fractions import Fraction as F
g=sys.argv[1]; G=nx.from_graph6_bytes(g.encode()); n=G.number_of_nodes(); A=[list(G[v]) for v in range(n)]
V=[(F(1,2),F(0)),(F(1),F(0)),(F(1),F(1))]
def cnts(st,v,ty,gone):
    c=[0,0,0]; occ=0
    for w in A[v]:
        if w!=gone and st[w]: occ+=1; c[abs(st[w]-ty)]+=1
    return c,occ
def f(cold,pold,cnew,pnew,t1,t2):
    if pnew==0: return None
    un=(cnew[0]+t1*cnew[1]+t2*cnew[2])
    if pold==0: return un  # improving iff >0
    uo=(cold[0]+t1*cold[1]+t2*cold[2])
    return un*pold-uo*pnew
bad=0;tot=0;single=0
for c1 in itertools.combinations(range(n),2):
  r1=[v for v in range(n) if v not in c1]
  for c2 in itertools.combinations(r1,2):
    r2=[v for v in r1 if v not in c2]
    for c3 in itertools.combinations(r2,2):
      st=[0]*n
      for v in c1: st[v]=1
      for v in c2: st[v]=2
      for v in c3: st[v]=3
      tot+=1; found=False
      for x in range(n):
        if not st[x]: continue
        ty=st[x]; co,po=cnts(st,x,ty,None)
        for w in range(n):
          if st[w] or w==x: continue
          cn,pn=cnts(st,w,ty,x)
          vals=[f(co,po,cn,pn,*v) for v in V]
          if vals[0] is None: continue
          if all(v>=0 for v in vals) and not (vals[0]==0 and vals[1]==0): found=True;break
        if found: break
      if not found: bad+=1
print('placements',tot,'without single certificate',bad)
