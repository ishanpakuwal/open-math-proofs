# Numeric check of the chain family: G z->t->s vs G' s->t->z, both hurdle-Gaussian with fixed node variances.
import random
import mpmath as math
math.mp.dps=60
def Rf(R,a,b): return math.mpf(R.uniform(a,b))
def phi(x,m,v): return math.exp(-(x-m)**2/(2*v))/math.sqrt(2*math.pi*v)
def sig(x): return 1/(1+math.exp(-x))
def check(eps, seed):
    R=random.Random(seed)
    pi=Rf(R,.1,.9); mz=Rf(R,-2,2); vz=Rf(R,.3,2)
    q=[Rf(R,.1,.9),Rf(R,.1,.9)]; mu=[Rf(R,-2,2),Rf(R,-2,2)]; v=Rf(R,.3,2)
    r0=Rf(R,.1,.9); ms=Rf(R,-2,2); vs=Rf(R,.3,2)   # P(s!=0|t=0)=r0
    pa=[1-pi,pi]; w=[pa[0]*q[0],pa[1]*q[1]]
    def ps_nz(t):  # P(s!=0|t)
        if t==0: return r0
        L=math.log(w[1]*phi(t,mu[1],v)/(w[0]*phi(t,mu[0],v)))
        return sig(eps*L)
    def pG(z,t,s):
        a=int(z!=0); pz=(1-pi) if z==0 else pi*phi(z,mz,vz)
        pt=(1-q[a]) if t==0 else q[a]*phi(t,mu[a],v)
        p1=ps_nz(t); pss=(1-p1) if s==0 else p1*phi(s,ms,vs)
        return pz*pt*pss
    # G' parameters, in closed form (claimed family)
    Pt0=w0z=(1-q[0])*pa[0]+(1-q[1])*pa[1]          # P(t=0)
    Ps1=Pt0*r0 + (w[1] if eps==1 else w[0])        # P(s!=0)
    # t | s: b=1_s
    def pt_given(t,b):
        if eps==1: comp = 1 if b==1 else 0
        else: comp = 0 if b==1 else 1
        Pb = Ps1 if b==1 else 1-Ps1
        p0 = Pt0*(r0 if b==1 else 1-r0)/Pb          # P(t=0|b)
        return p0 if t==0 else (w[comp]/Pb)*phi(t,mu[comp],v)
    # z | t
    def pz_given(z,t):
        if t==0: lo=math.log(pi*(1-q[1])/((1-pi)*(1-q[0])))
        else: lo=math.log(pi*q[1]*phi(t,mu[1],v)/((1-pi)*q[0]*phi(t,mu[0],v)))
        p1=sig(lo); return (1-p1) if z==0 else p1*phi(z,mz,vz)
    def pGp(z,t,s):
        b=int(s!=0); ps=(1-Ps1) if s==0 else Ps1*phi(s,ms,vs)
        return ps*pt_given(t,b)*pz_given(z,t)
    err=0
    for _ in range(2000):
        z=0 if R.random()<.3 else math.mpf(R.gauss(0,2)); t=0 if R.random()<.3 else math.mpf(R.gauss(0,2)); s=0 if R.random()<.3 else math.mpf(R.gauss(0,2))
        a,b=pG(z,t,s),pGp(z,t,s); err=max(err,abs(a-b)/max(a,1e-300))
    # z|t logit affine in t? (t != 0): check second difference
    return err
for eps in (1,-1):
    print(eps, max(check(eps,s) for s in range(20)))
R=random.Random(1)
import itertools
# debug: compare at specific categories
def dbg(eps,seed):
    global check
    R=random.Random(seed)
    # replicate parameters
    return None
