import sys, itertools, networkx as nx
from fractions import Fraction as F
g=sys.argv[1]; t=[F(1)]+[F(x) for x in sys.argv[2].split(',')]; s=int(sys.argv[3]); L=len(t)
G=nx.from_graph6_bytes(g.encode()); n=G.number_of_nodes(); A=[list(G[v]) for v in range(n)]
def u(st,v,ty):
    occ=[w for w in A[v] if st[w]]
    return sum(t[abs(st[w]-ty)] for w in occ)/len(occ) if occ else F(0)
ne=0; tot=0
nodes=range(n)
for c1 in itertools.combinations(nodes,s):
  r1=[v for v in nodes if v not in c1]
  for c2 in itertools.combinations(r1,s):
    r2=[v for v in r1 if v not in c2]
    for c3 in itertools.combinations(r2,s):
      st=[0]*n
      for v in c1: st[v]=1
      for v in c2: st[v]=2
      for v in c3: st[v]=3
      tot+=1; ok=True
      for x in nodes:
        if not st[x]: continue
        ty=st[x]; cur=u(st,x,ty); st[x]=0
        if any(not st[w] and w!=x and u(st,w,ty)>cur for w in nodes): ok=False
        st[x]=ty
        if not ok: break
      if ok: ne+=1
print(g,'t',[str(x) for x in t],'placements',tot,'NE',ne)
