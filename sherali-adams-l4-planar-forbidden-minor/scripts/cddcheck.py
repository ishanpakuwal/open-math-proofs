import sys, itertools, time, numpy as np, networkx as nx
from cddf import facets
from sa import build
from scipy.optimize import linprog
g6=sys.argv[1]; G=nx.from_graph6_bytes(g6.encode()); n=G.number_of_nodes(); E=sorted(tuple(sorted(e)) for e in G.edges())
t=time.time(); H=facets(n,E); rows=[[float(v) for v in r] for r in H.array]; print('ineqs',len(rows),time.time()-t,flush=True)
subs,idx,A=build(n,4); beq=np.zeros((1,len(subs))); beq[0,0]=1
cols=[idx[(i,)] for i in range(n)]+[idx[e] for e in E]
bad=0
for r in rows:
    b=r[0]; a=r[1:]
    c=np.zeros(len(subs))
    for k,col in enumerate(cols): c[col]=a[k]
    res=linprog(c,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=beq,b_eq=[1],bounds=[(None,None)]*len(subs),method='highs')
    if res.fun < -b-1e-7: bad+=1
print(g6,'violated',bad,'of',len(rows),time.time()-t)
