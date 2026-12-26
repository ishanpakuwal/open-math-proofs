import numpy as np, sys, networkx as nx
sys.path.insert(0,'.')
from general import construct
from solver import copnum
adj=construct(2,1,2)[0]; V=list(adj); ix={v:i for i,v in enumerate(V)}
A=np.zeros((len(V),)*2,bool)
for u in V:
    for w in adj[u]: A[ix[u],ix[w]]=True
print(len(V), copnum(A,3,False), copnum(A,3,True))
