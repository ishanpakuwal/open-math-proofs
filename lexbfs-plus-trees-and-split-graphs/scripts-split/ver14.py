import sys
import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','scripts-trees'))
import networkx as nx
k=7; nbs=[0x22,0x9,0x32,0xf,0x55,0x58,0x50]
n=k+len(nbs)
G=nx.Graph(); G.add_nodes_from(range(n))
for i in range(k):
    for j in range(i+1,k): G.add_edge(i,j)
for t,x in enumerate(nbs):
    for j in range(k):
        if x>>j&1: G.add_edge(k+t,j)
print('connected',nx.is_connected(G),'edges',G.number_of_edges())
# split check
I=set(range(k,n)); print('I independent',all(not G.has_edge(a,b) for a in I for b in I))
# own LexBFS+ implementation, independent of lc.py
def lexplus(sig):
    pos={v:i for i,v in enumerate(sig)}
    lab={v:() for v in G}; out=[]; rem=set(G)
    for step in range(n):
        b=max(rem,key=lambda v:(lab[v],pos[v]))
        out.append(b); rem.remove(b)
        for w in G[b]:
            if w in rem: lab[w]=lab[w]+(n-step,)
    return tuple(out)
s=(9,1,12,5,3,7,10,13,0,11,2,6,4,8)
seq=[s]
for i in range(40): seq.append(lexplus(seq[-1]))
for i,x in enumerate(seq[:16]): print(i,x)
first=None
for i in range(len(seq)):
    for j in range(i):
        if seq[j]==seq[i]: print('first repeat: sigma',i,'= sigma',j,'period',i-j); first=1; break
    if first: break
from lc import lexplus as lp2
adj={v:list(G[v]) for v in G}
print('lc.py agrees', all(lp2(adj,n,seq[i])==seq[i+1] for i in range(30)))
