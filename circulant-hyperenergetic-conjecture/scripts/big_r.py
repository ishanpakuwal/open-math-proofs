# Certified bound |s_r(θ)| < 1 for all r >= 50, θ in [0,π], via F(x,ρ) with x = rθ, ρ = 1/r = θ/x.
import numpy as np
k=0.97
c0,c1,c2=-0.31*k,0.43*k,-0.20*k
E={-1:0.19*k,0:0.15*k,1:-0.46*k,2:-0.45*k}; b=1.65*k
RM=1/50; QMAX=1.66; QP=0.6; SP=0.44   # bounds: q<=1.66, |q'|<=0.6 for θ<=3.3, |sinc'|<=0.44
def q(t):
    h=t/2; out=np.ones_like(t); m=h>1e-8; out[m]=h[m]/np.sin(h[m]); return out
def sinc(y):
    out=np.ones_like(y); m=np.abs(y)>1e-12; out[m]=np.sin(y[m])/y[m]; return out
def F(x,rho):
    th=rho*x
    v=c0+c1*np.cos(th)+c2*np.cos(2*th)
    for j,ej in E.items(): v=v+ej*np.cos(x*(1+j*rho))
    v=v+b*q(th)*np.cos(x*(1+rho)/2)*(1-4*rho)*sinc(x*(1-4*rho)/2)
    return v
SE=sum(abs(v) for v in E.values()); SEj=sum(abs(v)*abs(j) for j,v in E.items())
Lx=RM*(abs(c1)+2*abs(c2))+sum(abs(v)*(1+abs(j)*RM) for j,v in E.items())+b*(QP*RM+QMAX*(1+RM)/2+QMAX*SP/2)
def Lrho(X): return X*(abs(c1)+2*abs(c2)+SEj)+b*(QP*X+QMAX*X/2+QMAX*(4+2*X*SP))
# sanity: compare with exact s_r
for r in [50,77,200]:
    th=np.linspace(0,np.pi,2001); ex=c0+c1*np.cos(th)+c2*np.cos(2*th)+sum(ej*np.cos((r+j)*th) for j,ej in E.items())+b/r*sum(np.cos(m*th) for m in range(3,r-1))
    assert np.abs(ex-F(r*th,np.full_like(th,1/r))).max()<1e-9
XMAX=200.0; tol=0.01
worst=0; cells=0
x_edges=np.concatenate([np.arange(0,100,0.5),np.arange(100,XMAX+1e-9,0.25)])
for xa,xb in zip(x_edges[:-1],x_edges[1:]):
    rho_hi=min(RM, np.pi/xa) if xa>0 else RM
    hx=2*tol/Lx; nx=int(np.ceil((xb-xa)/hx)); hx=(xb-xa)/nx
    hr=2*tol/Lrho(xb); nr=int(np.ceil(rho_hi/hr)); hr=rho_hi/nr
    xc=xa+hx*(np.arange(nx)+0.5); rc=hr*(np.arange(nr)+0.5)
    X,R=np.meshgrid(xc,rc)
    assert (R+hr/2).max()*xb<=3.3
    val=np.abs(F(X,R)).max()+Lx*hx/2+Lrho(xb)*hr/2+1e-12
    worst=max(worst,val); cells+=nx*nr
print('cells',cells,'certified max |s_r| for x<=200:',worst,'Lx',Lx)
# tail: x>=200: |s_r| <= M(θ) + bπ/x, M=|C|+|Z|, certify max M on [0,π] by 1D Lipschitz
t=np.linspace(0,np.pi,2_000_001); h=t[1]-t[0]
C=c0+c1*np.cos(t)+c2*np.cos(2*t); Z=sum(ej*np.exp(1j*j*t) for j,ej in E.items())
M=np.abs(C)+np.abs(Z); LM=(abs(c1)+2*abs(c2))+SEj
Mmax=M.max()+LM*h/2+1e-12
print('certified max M:',Mmax,' tail bound:',Mmax+b*np.pi/XMAX)
print('coefficient sum at r=50:',k*(0.43-0.20+0.19+0.15+1.65*46/50))
