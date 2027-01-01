import numpy as np
from scipy.optimize import minimize
def vals(p,root):
    a,b,c=p; k=(1-a-b)/c; A=2+k*k
    s=(2+(1 if root else -1)*np.sqrt(4+4*A))/(2*A); t=s*k
    d1=(c*s-b*t)/np.hypot(b,c); d2=(c*s-a*t)/np.hypot(a,c)
    return s,t,d1,d2
N=400; best=[]
for th in np.linspace(1e-3,np.pi/2-1e-3,N):
  for ph in np.linspace(0,2*np.pi,2*N,endpoint=False):
    p=np.array([np.sin(th)*np.cos(ph),np.sin(th)*np.sin(ph),np.cos(th)])
    for root in (0,1):
        s,t,d1,d2=vals(p,root)
        if d1>0 and d2>0 and t>0:   # convexity signs
            best.append((max(d1,d2),th,ph,root,s,t,d1,d2))
best.sort(); 
for r in best[:8]: print(np.round(r,5))
print(len(best))
