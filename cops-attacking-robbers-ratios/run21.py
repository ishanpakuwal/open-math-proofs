import numpy as np, sys, time, networkx as nx
sys.path.insert(0,'.')
from build import build; from solver import copnum
H=[(i,(i+1)%6) for i in range(6)]; col=[i%2 for i in range(6)]
TD=[((0,a),(1,b)) for a in range(2) for b in range(2)]
A,V=build(2,1,2,H,col,TD)
G=nx.from_numpy_array(A.astype(int))
print('n',len(A),'connected',nx.is_connected(G),'C4-free', not any(len(c)==4 for c in nx.simple_cycles(G,length_bound=4)))
t=time.time(); print('c =',copnum(A,3,False), time.time()-t)
t=time.time(); print('cc =',copnum(A,3,True), time.time()-t)
