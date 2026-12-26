import numpy as np
def lamstar(a,lv,m,th=0.0):
    # sup_th th*m - log sum nu e^{th a}; Newton on convex
    if m<=a.min()+1e-15 or m>=a.max()-1e-15:
        # boundary: -log(sum nu over argmin/argmax)
        sel=np.isclose(a,a.min() if m<=a.min()+1e-15 else a.max(),atol=1e-13)
        return -np.log(np.exp(lv[sel]).sum())
    for _ in range(200):
        L=lv+th*a; mx=L.max(); w=np.exp(L-mx); Z=w.sum(); q=w/Z
        mu=q@a; var=q@(a-mu)**2
        g=m-mu
        if abs(g)<1e-14: break
        step=g/max(var,1e-300)
        th+=np.clip(step,-5,5)
    L=lv+th*a; mx=L.max()
    return th*m-(mx+np.log(np.exp(L-mx).sum())),th
def ent(t): return np.where(t>0,t*np.log(np.where(t>0,t,1)),0.0)
def maxD(a,lv,G=401):
    N=len(a);best=-1e9;arg=None
    lams=np.linspace(0,1,G)
    for x in range(N):
      for y in range(N):
        if not a[x]<a[y]: continue
        th=0.0;vals=[]
        for l in lams:
            m=(1-l)*a[x]+l*a[y]
            r=lamstar(a,lv,m,th)
            if isinstance(r,tuple): ls,th=r
            else: ls=r
            vals.append(ent(l)+ent(1-l)-(1-l)*lv[x]-l*lv[y]-ls)
        vals=np.array(vals);i=vals.argmax()
        if vals[i]>best: best=vals[i];arg=(x,y,lams[i])
    # singletons
    for x in range(N):
        r=lamstar(a,lv,a[x]); ls=r[0] if isinstance(r,tuple) else r
        v=-lv[x]-ls
        if v>best: best=v;arg=(x,x,0)
    return best,arg
if __name__=='__main__':
    a=np.array([0,0.002,0.771,0.956,1.]);nu=np.array([0.997,0.995,1.387,1,0.939])
    print(maxD(a,np.log(nu)))
    print(maxD(np.array([0,0,0,1,1.]),np.zeros(5)),np.log(3))
