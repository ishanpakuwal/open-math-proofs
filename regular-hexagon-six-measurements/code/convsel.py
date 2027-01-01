import gzip, numpy as np, math, sys
def convex_margin(x):
    X=np.array(x).reshape(6,2); m=1e9; tot=0
    for k in range(6):
        u=X[(k+1)%6]-X[k]; v=X[(k+2)%6]-X[(k+1)%6]
        c=u[0]*v[1]-u[1]*v[0]; m=min(m,c); tot+=math.atan2(c,u@v)
    return m, tot
H=[(math.cos(k*math.pi/3),math.sin(k*math.pi/3)) for k in range(6)]
bad=[]
for l in gzip.open(sys.argv[1],'rt'):
    a,b,c=l.split('|'); x=list(map(float,c.split()))
    for p in map(int,b.split()): x[2*p],x[2*p+1]=H[p]
    m,tot=convex_margin(x)
    if m<1e-6 or abs(tot-2*math.pi)>1e-6: bad.append(a.strip())
open('nonconvex.txt','w').write('\n'.join(bad)+'\n'); print(len(bad))
