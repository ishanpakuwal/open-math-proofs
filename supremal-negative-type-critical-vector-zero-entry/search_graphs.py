import networkx as nx, numpy as np
from networkx.generators.atlas import graph_atlas_g
def negtype(D,p):
    n=len(D); A=D**p
    P=np.eye(n)-np.ones((n,n))/n
    M=P@A@P
    w=np.linalg.eigvalsh(M)
    return w.max()<=1e-12*max(1,abs(w).max())
res=[]
for G in graph_atlas_g()[1:]:
    n=G.number_of_nodes()
    if n<3 or not nx.is_connected(G): continue
    D=np.array(nx.floyd_warshall_numpy(G))
    if negtype(D,30): continue  # complete graph etc (inf)
    lo,hi=0.0,30.0
    for _ in range(60):
        mid=(lo+hi)/2
        if negtype(D,mid): lo=mid
        else: hi=mid
    p=lo; A=D**p
    det=np.linalg.det(A)/np.abs(A).max()**n
    try:
        a=np.linalg.solve(A,np.ones(n)); s=a.sum()/np.abs(a).max()
    except: a=None; s=None
    res.append((p,n,G.edges(),det,s,a))
for p,n,E,det,s,a in res:
    if s is not None and abs(s)<1e-6:
        an=a/np.abs(a).max()
        if np.min(np.abs(an))<1e-6:
            print("CANDIDATE",round(p,6),n,list(E),det,an)
print(len(res))
import collections
print(collections.Counter((abs(r[4])<1e-6 if r[4] is not None else None, abs(r[3])<1e-6) for r in res))
