import numpy as np, sys
sys.path.insert(0,'.')
from solver import copnum
def g(n,edges):
    a=np.zeros((n,n),bool)
    for u,v in edges: a[u,v]=a[v,u]=True
    return a
P4=g(4,[(0,1),(1,2),(2,3)]); C4=g(4,[(0,1),(1,2),(2,3),(3,0)])
pet=g(10,[(i,(i+1)%5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]+[(i,i+5) for i in range(5)])
for name,a in [('P4',P4),('C4',C4),('C6',g(6,[(i,(i+1)%6) for i in range(6)])),('Petersen',pet)]:
    print(name, copnum(a,4,False), copnum(a,4,True))
