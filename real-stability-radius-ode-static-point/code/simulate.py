import numpy as np, scipy.linalg as sl
from scipy.integrate import solve_ivp
A=np.array([[0,1,0],[-2,0,-1],[0,0,-1.]]); B=np.array([[0,0],[1,1],[0,1.]]); C=np.array([[1,0,1.]]); eps=1.0
def triple(E):
    M=A+eps*B@E.reshape(2,1)@C
    w,vl,vr=sl.eig(M,left=True,right=True)
    idx=[i for i in range(3) if w[i].imag>=-1e-12]; i=max(idx,key=lambda k:w[k].real)
    x=vr[:,i]/np.linalg.norm(vr[:,i]); y=vl[:,i]/np.linalg.norm(vl[:,i]); s=np.vdot(y,x); y=y*(s/abs(s))
    return w[i],x,y,w
def f(t,E):
    lam,x,y,_=triple(E); G=np.real(np.outer(B.T@y,(C@x).conj())).ravel(); return G-np.dot(E,G)*E
print(triple(np.array([1,0.]))[3], f(0,np.array([1,0.])))
for th in [0.2,-0.2,0.5,-0.5,1.0,-1.0,2.0,-2.0,3.0]:
    s=solve_ivp(f,(0,400),np.array([np.cos(th),np.sin(th)]),rtol=1e-10,atol=1e-12)
    Ef=s.y[:,-1]; print(th,np.round(Ef,6),triple(Ef)[0])
g=lambda th: triple(np.array([np.cos(th),np.sin(th)]))[0].real
print([round(g(th),6) for th in np.linspace(-1,1,11)])
