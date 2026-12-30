import itertools, networkx as nx
from fractions import Fraction
G=nx.from_graph6_bytes(b'I?`c]`oM?')
E=sorted(tuple(sorted(e)) for e in G.edges()); V=sorted(G)
print('edges',E,'planar',nx.check_planarity(G)[0],'cubic',set(dict(G.degree()).values()))
H=[[0,5,7,8,9],[0,2,3,6,8],[0,1,2,4,8]]
cross=lambda e,h:(e[0] in h)!=(e[1] in h)
# all perfect matchings of G
PM=[M for M in itertools.combinations(E,5) if len({x for e in M for x in e})==10]
print('perfect matchings',len(PM))
# integral: 3 disjoint PMs covering E, PM d crossing H[d]
ok=[ (a,b,c) for a in PM for b in PM for c in PM if all(cross(e,H[0]) for e in a) and all(cross(e,H[1]) for e in b) and all(cross(e,H[2]) for e in c) and len(set(a)|set(b)|set(c))==15]
print('integral solutions',len(ok))
# fractional: find 2 PMs per day crossing it, double cover
C=[[M for M in PM if all(cross(e,H[d]) for e in M)] for d in range(3)]
print('compatible PMs per day',[len(c) for c in C])
from collections import Counter
found=None
for d0 in itertools.combinations_with_replacement(C[0],2):
  for d1 in itertools.combinations_with_replacement(C[1],2):
    cnt=Counter(e for M in d0+d1 for e in M)
    if max(cnt.values())>2: continue
    for d2 in itertools.combinations_with_replacement(C[2],2):
      c2=cnt+Counter(e for M in d2 for e in M)
      if all(c2[e]==2 for e in E): found=(d0,d1,d2);break
    if found:break
  if found:break
print('double cover',found)
# also LP check with scipy
for d in range(3): print('day',d,'H',H[d],'PMs',C[d])
# minimal certificate: which pairs (b,c) disjoint; complement
for b in C[1]:
  for c in C[2]:
    rest=set(E)-set(b)-set(c)
    print('b',b,'c',c,'disjoint',not(set(b)&set(c)),'rest',sorted(rest),'rest crosses H0',all(cross(e,H[0]) for e in rest) if not(set(b)&set(c)) else '')
