from fractions import Fraction as F
import itertools as it
def dot(a,b): return a[0]*b[0]+a[1]*b[1]
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def sc(c,a): return (c*a[0],c*a[1])
def ph(x,n):  # halfspace n.x<=0
    s=dot(n,x); return x if s<=0 else sub(x,sc(s/dot(n,n),n))
def pcone(x,n1,n2):
    if dot(n1,x)<=0 and dot(n2,x)<=0: return x
    c=[]
    for n,m in [(n1,n2),(n2,n1)]:
        y=sub(x,sc(dot(n,x)/dot(n,n),n))
        if dot(m,y)<=0: c.append(y)
    c.append((F(0),F(0)))
    return min(c,key=lambda y:dot(sub(y,x),sub(y,x)))
def pl(x,u): return sc(dot(x,u)/dot(u,u),u)
def runs(n1,n2,u,z,N=40):
    PA=lambda x:pcone(x,n1,n2); PB=lambda x:pl(x,u)
    b=z; mz=None
    for n in range(N):
        b=PB(PA(b))
        if b==(0,0): mz=n;break
    b=z;p=(F(0),F(0));q=(F(0),F(0));dz=None
    for n in range(N):
        a=PA(add(b,p)); p=sub(add(b,p),a); bn=PB(add(a,q)); q=sub(add(a,q),bn); b=bn
        if b==(0,0): dz=n;break
    return mz,dz
R=[]
found=[]
for n1 in []+[(F(1),F(0)),(F(0),F(1)),(F(1),F(1)),(F(1),F(2)),(F(2),F(1)),(F(1),F(-1))]:
  for n2 in it.product(R,repeat=2):
    if n2==(0,0): continue
    for u in [(F(1),F(0)),(F(0),F(1)),(F(1),F(1)),(F(1),F(-1)),(F(1),F(2)),(F(2),F(1)),(F(1),F(-2)),(F(2),F(-1))]:
      # A∩B={0}: neither u nor -u in cone
      inc=lambda v: dot(n1,v)<=0 and dot(n2,v)<=0
      if inc(u) or inc(sc(-1,u)): continue
      for z in it.product(R,repeat=2):
        mz,dz=runs(n1,n2,u,z)
        if dz is not None and mz is None and dz>=1:
            found.append((dz,n1,n2,u,z))
found.sort(key=lambda r:r[0])
print(len(found))
for r in found[:8]: print([str(x) for x in r[1]],[str(x) for x in r[2]],[str(x) for x in r[3]],[str(x) for x in r[4]],'Dykstra exact 0 at cycle',r[0])
import numpy as np
rng=np.random.default_rng(0)
def fr(v,d=20): return tuple(F(round(x*d),d) for x in v)
out=[]
for trial in range(12):
    t1,t2=rng.uniform(0,np.pi,2)
    n1=np.array([np.cos(t1),np.sin(t1)]); n2=np.array([np.cos(t2),np.sin(t2)])
    for _ in range(100):
        tu=rng.uniform(0,np.pi); u=np.array([np.cos(tu),np.sin(tu)])
        if (n1@u>0 or n2@u>0) and (n1@-u>0 or n2@-u>0): break
    else: continue
    for z in [rng.normal(size=2)*3 for _ in range(3)]:
        N1,N2,U,Z=fr(n1),fr(n2),fr(u),fr(z)
        inc=lambda v: dot(N1,v)<=0 and dot(N2,v)<=0
        if inc(U) or inc(sc(-1,U)): continue
        mz,dz=runs(N1,N2,U,Z,60)
        if dz is not None and mz is None: out.append((dz,N1,N2,U,Z))
print('exact finds',len(out))
for r in out[:5]: print(r[0],[tuple(str(x) for x in v) for v in r[1:]])
