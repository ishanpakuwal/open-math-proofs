# measurement list (120) with analytic values & gradients at a configuration
import numpy as np, itertools
P=np.array([[np.cos(np.pi*k/3),np.sin(np.pi*k/3)] for k in range(6)]); x0=P.flatten()
M=[('d',i,j) for i,j in itertools.combinations(range(6),2)]
M+=[('a',j,i,k) for j in range(6) for i,k in itertools.combinations([t for t in range(6) if t!=j],2)]  # apex j
segs=list(itertools.combinations(range(6),2))
M+=[('g',a,b,c,d) for (a,b),(c,d) in itertools.combinations(segs,2) if len({a,b,c,d})==4]
def pt(x,i): return x[2*i:2*i+2]
def cr(u,v): return u[0]*v[1]-u[1]*v[0]
def val(m,x):
    if m[0]=='d': return np.linalg.norm(pt(x,m[1])-pt(x,m[2]))
    if m[0]=='a':
        u=pt(x,m[2])-pt(x,m[1]); v=pt(x,m[3])-pt(x,m[1]); return np.arctan2(abs(cr(u,v)),u@v)
    u=pt(x,m[2])-pt(x,m[1]); v=pt(x,m[4])-pt(x,m[3]); t=np.arctan2(cr(u,v),u@v)
    u0=pt(x0,m[2])-pt(x0,m[1]); v0=pt(x0,m[4])-pt(x0,m[3]); t0=np.arctan2(cr(u0,v0),u0@v0)
    d=(t-t0+np.pi/2)%np.pi-np.pi/2   # line angle, continuous branch near H
    return t0+d
def grad(m,x):
    g=np.zeros(12)
    if m[0]=='d':
        i,j=m[1],m[2]; e=(pt(x,i)-pt(x,j)); e=e/np.linalg.norm(e); g[2*i:2*i+2]=e; g[2*j:2*j+2]=-e; return g
    if m[0]=='a':
        O,A,B=m[1],m[2],m[3]; u=pt(x,A)-pt(x,O); v=pt(x,B)-pt(x,O)
        s=np.sign(cr(u,v))
        # d(angle of vector w) = (-w_y, w_x)/|w|^2
        du=np.array([-u[1],u[0]])/(u@u); dv=np.array([-v[1],v[0]])/(v@v)
        # angle = s*(arg v - arg u)
        g[2*B:2*B+2]+=s*dv; g[2*A:2*A+2]-=s*du; g[2*O:2*O+2]+=s*(du-dv); return g
    a,b,c,d=m[1:]; u=pt(x,b)-pt(x,a); v=pt(x,d)-pt(x,c)
    du=np.array([-u[1],u[0]])/(u@u); dv=np.array([-v[1],v[0]])/(v@v)
    g[2*d:2*d+2]+=dv; g[2*c:2*c+2]-=dv; g[2*b:2*b+2]-=du; g[2*a:2*a+2]+=du; return g
if __name__=='__main__':
    print(len(M))
    # check gradients vs finite differences
    rng=np.random.default_rng(0); x=x0+rng.normal(scale=0.05,size=12); err=0
    for m in M:
        fd=np.array([(val(m,x+h)-val(m,x-h))/2e-6 for h in np.eye(12)*1e-6]); err=max(err,abs(fd-grad(m,x)).max())
    print('grad err',err)
