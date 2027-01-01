import sys, math
from mpmath import mp, mpf, sqrt
mp.dps=50
r1=(48+sqrt(10))/31
def block(m): return [2,1,1]*m+[2,1,1,1]
ms=[int(x) for x in sys.argv[1:]]
a=[1]
for m in ms: a+=block(m)
q=[0,1]
for aa in a: q.append(aa*q[-1]+q[-2])   # q_k = q[k+1]
Wl={1:1}
for k in range(1,len(a)): Wl[k+1]=Wl[k]+q[k]
pos=2
for m in ms:
    L=3*m+4; best=None
    for k in range(pos,pos+L):
        qk,qkm=mpf(q[k+1]),mpf(q[k]); t=Wl[k]/qk; e=qkm/qk
        v=min(1+(1+e)/(t+1+e), 1+(t+e)/(1+e))
        if best is None or v<best[0]: best=(v,k-pos)
    print(m,'block min',mp.nstr(best[0],20),'phase',best[1],'r1-min',mp.nstr(r1-best[0],5))
    pos+=L
