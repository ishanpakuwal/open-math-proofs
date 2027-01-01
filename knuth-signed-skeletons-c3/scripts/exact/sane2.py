import sys; sys.path.insert(0,'.')
from drive import *
import time
# cube faces on 6 planes; use 6-plane cases
V={i:((i>>0)&1,(i>>1)&1,(i>>2)&1) for i in range(8)}
def cyc(axis,val):
    vs=[i for i in V if V[i][axis]==val]; o=[k for k in range(3) if k!=axis]
    vs.sort(key=lambda i:{(0,0):0,(1,0):1,(1,1):2,(0,1):3}[(V[i][o[0]],V[i][o[1]])]); return vs
cube=[cyc(a,v) for a in range(3) for v in (0,1)]
t=time.time(); n=0; h=0
for ci,inf,order in cases(6):
    P=planes_for(CL[ci],inf,order); n+=1
    if embedded(cube,P): h+=1
print("cube: cases",n,"embedded",h,time.time()-t)
