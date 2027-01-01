import itertools, numpy as np, networkx as nx
from fractions import Fraction as F
from sa import build
from scipy.optimize import linprog
g6='FUz^o'; G=nx.from_graph6_bytes(g6.encode()); n=7; E=sorted(tuple(sorted(e)) for e in G.edges())
print('edges',E)
a=[F(x) for x in "2 1/2 -1 0 -1/2 0 -1/2 -1 -1/2 -1/2 -1/2 -1/2 -1/2 1/2 -1/2 1/2 1 1 1/2 -1/2 -1/2 1/2".split()]
an=a[:n]; ae=a[n:]
best=min(sum(an[i]*x[i] for i in range(n))+sum(ae[k]*x[i]*x[j] for k,(i,j) in enumerate(E)) for x in itertools.product([0,1],repeat=n))
print('integer min',best)
subs,idx,A=build(n,4); c=np.zeros(len(subs))
for i in range(n): c[idx[(i,)]]=float(an[i])
for k,e in enumerate(E): c[idx[e]]=float(ae[k])
beq=np.zeros((1,len(subs))); beq[0,0]=1
r=linprog(c,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=beq,b_eq=[1],bounds=[(None,None)]*len(subs),method='highs-ds')
print('LP min',r.fun)
y=r.x
print({subs[i]:round(y[i],4) for i in range(len(subs)) if len(subs[i])<=2})
np.save('y7.npy',y)
