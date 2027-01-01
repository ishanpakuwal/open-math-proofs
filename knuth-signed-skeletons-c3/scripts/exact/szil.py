import sys; sys.path.insert(0,'.')
from exact import *
from fractions import Fraction as Fr
import networkx as nx
L=open('szilassi.obj').read().splitlines()
V=[tuple(Fr(x) for x in l.split()[1:4]) for l in L if l.startswith('v ')]
T=[tuple(int(t.split('/')[0])-1 for t in l.split()[1:]) for l in L if l.startswith('f ')]
faces=[];planes=[]
def cross(u,v): return (u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
for g in range(7):
    tr=T[4*g:4*g+4]
    # boundary of the fan: edges appearing once
    from collections import Counter
    C=Counter(frozenset(e) for t in tr for e in ((t[0],t[1]),(t[1],t[2]),(t[2],t[0])))
    bd=[tuple(e) for e,c in C.items() if c==1]
    # order cycle
    adj={}
    for a,b in bd: adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
    cyc=[bd[0][0]]; prev=None
    while len(cyc)<len(bd):
        nx_=[w for w in adj[cyc[-1]] if w!=prev][0] if prev is not None else adj[cyc[-1]][0]
        prev=cyc[-1]; cyc.append(nx_)
    n=cross(sub(V[tr[0][1]],V[tr[0][0]]),sub(V[tr[0][2]],V[tr[0][0]]))
    d=sum(n[k]*V[tr[0][0]][k] for k in range(3))
    assert all(sum(n[k]*V[v][k] for k in range(3))==d for v in cyc), "not coplanar"
    den=1
    from math import lcm,gcd
    for x in list(n)+[d]: den=lcm(den,x.denominator)
    w=[int(x*den) for x in list(n)+[d]]; gg=0
    for x in w: gg=gcd(gg,abs(x))
    w=[x//gg for x in w]
    faces.append(cyc); planes.append((tuple(w[:3]),w[3]))
print(faces)
X=realize(faces,planes)
print("vertices reproduced exactly:",all(X[i]==V[i] for i in range(14)))
print("embedded:",embedded(faces,planes))
G=nx.Graph([(c[i],c[(i+1)%6]) for c in faces for i in range(6)])
print("V,E",G.number_of_nodes(),G.number_of_edges(),"cubic",set(dict(G.degree()).values()),"planar",nx.check_planarity(G)[0])
# each edge in exactly two faces, adjacent faces not coplanar
from itertools import combinations
print("every pair of faces adjacent:",all(set(map(frozenset,zip(a,a[1:]+a[:1])))&set(map(frozenset,zip(b,b[1:]+b[:1]))) for a,b in combinations(faces,2)))
