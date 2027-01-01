import sys,time
from construct import build
from B import allowed
def Bh(pi,hi):
    lo=1.0
    assert allowed(pi,hi)
    for _ in range(40):
        m=(lo+hi)/2
        if allowed(pi,m): hi=m
        else: lo=m
    return hi
for arg in sys.argv[1:]:
    u,p=(arg.split('|')+[''])[:2]
    x,w,n,pi,z,ok=build(u,p,L=1)
    D=int((u+p)[0])
    t=time.time(); b=Bh(tuple(v-1 for v in pi),D+0.9); print(arg,'n',n,'ok',ok,'B(pi)=',b,'%.1fs'%(time.time()-t),flush=True)
