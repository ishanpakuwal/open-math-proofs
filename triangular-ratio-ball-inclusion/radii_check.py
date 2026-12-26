import numpy as np
Z=np.exp(1j*np.linspace(0,2*np.pi,20001))
def s(x,y):
    d=np.abs(x-Z)+np.abs(y-Z); i=d.argmin()
    # refine
    th=np.angle(Z[i]); tt=th+np.linspace(-4e-4,4e-4,2001); zz=np.exp(1j*tt)
    return abs(x-y)/ (np.abs(x-zz)+np.abs(y-zz)).min()
def rho(x,y): return 2*np.arcsinh(abs(x-y)/np.sqrt((1-abs(x)**2)*(1-abs(y)**2)))
def L(t,a): return max((1+t)*(1+a)*(1-3*t+a*(1+t)),(1-t)*(1-a)*(1+3*t-a*(1-t)))
def boundary(x,t,ndir=180):
    # for each direction, find distance where s = t (s increasing along ray?) ; return rho values on the s-sphere
    out=[]
    for phi in np.linspace(0,np.pi,ndir):   # symmetric in conjugation
        u=np.exp(1j*phi)
        # max length so that x+l u inside disk
        b=np.real(np.conj(x)*u); lmax=-b+np.sqrt(b*b-(abs(x)**2-1))
        lo,hi=0,lmax*(1-1e-12)
        if s(x,x+hi*u)<t: continue
        for _ in range(60):
            mid=(lo+hi)/2
            if s(x,x+mid*u)<t: lo=mid
            else: hi=mid
        out.append(rho(x,x+hi*u))
    return min(out),max(out)
for a in (0.0,0.2,0.5,0.8):
  for t in (0.1,0.3,0.6,0.9):
    R0,R1=boundary(a+0j,t)
    f0=np.log(1+4*t/((1-t)*(1+a))); f1=2*np.arcsinh(2*t/np.sqrt(L(t,a)))
    print(a,t,'R0 %.6f formula %.6f | R1 %.6f formula %.6f'%(R0,f0,R1,f1))
