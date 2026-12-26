import numpy as np
from scipy import integrate, optimize
from scipy.special import digamma, gammaln
def Dfam(p1,p2,p3,M):
    m=p2+2*p3   # E_p T, T=(0,1,2)
    # (M t + 2 t^2) = m (1 + M t + t^2) -> (2-m) t^2 + M(1-m) t - m = 0
    A=2-m; Bc=M*(1-m); C=-m
    t=(-Bc+np.sqrt(Bc*Bc-4*A*C))/(2*A) if A>1e-15 else 1e300
    Z=1+M*t+t*t
    lq=np.log(np.array([1/Z, M*t/Z, t*t/Z]))
    p=np.array([p1,p2,p3]); s=0.0
    for pi,l in zip(p,lq):
        if pi>0: s+=pi*(np.log(pi)-l)
    return s
def ED(a,M):
    lc=gammaln(3*a)-3*gammaln(a)
    f=lambda y,x: Dfam(x,y,1-x-y,M)*np.exp(lc+(a-1)*(np.log(x)+np.log(y)+np.log(max(1-x-y,1e-300))))
    v,err=integrate.dblquad(f,0,1,lambda x:0,lambda x:1-x,epsabs=1e-9,epsrel=1e-8)
    return v,err
part=lambda a:(2/3)*(digamma(a+1)-digamma(2*a+1)+np.log(2))
if __name__=="__main__":
  for a in [1.0,1.5,2.0,3.0,5.0]:
    r=optimize.minimize_scalar(lambda M: ED(a,M)[0],bounds=(0.3,3),method='bounded',options={'xatol':1e-4})
    v,e=ED(a,r.x); print(a,"M*=%.4f  E D(p||E)=%.6f (quad err %.1e)  partition %.6f  diff %.5f"%(r.x,v,e,part(a),part(a)-v),flush=True)
