import sys; sys.path.insert(0,'.')
from drive import *
tet=[[1,2,3],[0,2,3],[0,1,3],[0,1,2]]
prism=[[0,1,2],[3,4,5],[0,1,4,3],[1,2,5,4],[2,0,3,5]]
for nm,F,k in (("tetra",tet,4),("prism",prism,5)):
    n=h=0
    for ci,inf,order in cases(k):
        n+=1; h+=bool(embedded(F,planes_for(CL[ci],inf,order)))
    print(nm,n,h)
