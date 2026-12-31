import networkx as nx, numpy as np, itertools
from networkx.generators.atlas import graph_atlas_g
def refined(A):
    n=len(A); w,V=np.linalg.eigh(A); j=np.ones(n)/np.sqrt(n)
    vals=[];  # cluster eigenvalues
    i=0; out=[]
    while i<n:
        k=i
        while k+1<n and abs(w[k+1]-w[i])<1e-7: k+=1
        P=V[:,i:k+1]; proj=np.linalg.norm(P.T@j)
        m=k-i+1; main=proj>1e-7
        out.append((round(w[i],6),m-1 if main else m, main))
        i=k+1
    mains=tuple(sorted(t[0] for t in out if t[2]))
    plains=tuple(sorted((t[0],t[1]) for t in out if t[1]>0))
    return (mains,plains)
def spec(A): return tuple(np.round(np.linalg.eigvalsh(A),6))
G=graph_atlas_g()
from collections import defaultdict
D=defaultdict(list)
for g in G:
    n=g.number_of_nodes()
    if n<2: continue
    A=nx.to_numpy_array(g); D[(n,refined(A))].append(g)
cnt=0
for k,L in D.items():
    if len(L)<2: continue
    cs=defaultdict(list)
    for g in L: cs[spec(nx.to_numpy_array(nx.complement(g)))].append(g)
    if len(cs)>1:
        cnt+=1
        if cnt<=5:
            print(k)
            for s,gs in cs.items(): print('  comp spec',s, [sorted(x.edges()) for x in gs][:2])
print('count',cnt)
