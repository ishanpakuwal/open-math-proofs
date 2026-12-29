import numpy as np, random, sys
from mpmath import mp, mpf, matrix, eigsy
from scipy.optimize import linprog
mp.dps=80
def e(t,x):
    if t=='inf': return x
    return x/(t+x)
# (a) P0_n \ C_2n
def part_a(n,c=mpf('0.3'),delta=mpf('0.1')):
    b=[mpf(i) for i in range(1,n)]; w=[mpf(1)]*(n-1)
    ell=[mp.fprod([(c-b[m])/(b[i]-b[m]) for m in range(n-1) if m!=i]) for i in range(n-1)]
    Pq=c*sum(ell[i]**2*(b[i]/c)**(2*n)/(w[i]*b[i]) for i in range(n-1)) if n>1 else 0
    beta=(1-delta)/Pq if n>1 else mpf(1)
    Pi=mp.fprod([(c-x) for x in b])
    W=beta*c*Pi**2*c**(-2*n)/delta*2+beta/c+1
    atoms=[('inf',W)]+list(zip(b,w))+[(c,-beta)]
    f=lambda x: sum(ck*e(tk,x) for tk,ck in atoms)
    fmin=min(f(mpf(10)**(mpf(k)/4)) for k in range(-60,61))
    # Lowner on n points
    worst=mpf(1); random.seed(2)
    for tr in range(300):
        mu=[mpf(10)**mpf(random.uniform(-8,6)) for _ in range(n)]
        L=matrix(n,n)
        for tk,ck in atoms:
            for x in range(n):
                for y in range(n):
                    L[x,y]+= ck*(1 if tk=='inf' else tk/((tk+mu[x])*(tk+mu[y])))
        ev=eigsy(L,eigvals_only=True); worst=min(worst,min(ev)/max(abs(v) for v in ev))
    # C_2n certificate: Q=r^2, Lambda 2n points near 0
    m=2*n; lam=[mpf(10)**(-8)*(j+1) for j in range(m)]
    D=lambda u: mp.fprod([1/(u+l) for l in lam])
    vals=[ell[i]/(w[i]*D(b[i])) for i in range(n-1)]
    r=lambda u: sum(vals[i]*mp.fprod([(u-b[q])/(b[i]-b[q]) for q in range(n-1) if q!=i]) for i in range(n-1)) if n>1 else mpf(1)
    Q=lambda u: r(u)**2
    # a_j lam_j = Q(-lam_j)/prod_{l!=j}(lam_l-lam_j)
    a=[Q(-lam[j])/mp.fprod([lam[l]-lam[j] for l in range(m) if l!=j])/lam[j] for j in range(m)]
    adm=min(sum(a[j]*lam[j]/(u+lam[j]) for j in range(m)) for u in [mpf(10)**k for k in range(-12,10)])
    adm_inf=sum(a[j]*lam[j] for j in range(m))
    af=sum(a[j]*f(lam[j]) for j in range(m))
    print("(a) n",n,"fmin>0",fmin>0,"Lowner worst",mp.nstr(worst,4),"adm min",mp.nstr(adm,4),"lam-coef",mp.nstr(adm_inf,4),"<a,f>",mp.nstr(af,6))
for n in [1,2,3,4]: part_a(n)
# LP membership in C_m: values on m points interpolated by positive comb of e_u, u in [0,inf]
U=[0.0]+list(np.geomspace(1e-5,1e5,500))+['inf']
def inC(fv,lam):
    A=np.array([[float(e(u,x)) for u in U] for x in lam])
    res=linprog(np.zeros(A.shape[1]),A_eq=A,b_eq=fv,bounds=[(0,None)]*A.shape[1],method='highs')
    return res.status==0
rng=np.random.default_rng(0)
for n in [1,2,3]:
    t=[1.0*(i+1) for i in range(n)]; s=0.5
    for eps in [1e-3,1e-2]:
        # (b) f=sum e_t - eps e_s in C_2n?
        fb=lambda x: sum(e(ti,x) for ti in t)-eps*e(s,x)
        fc=lambda x: 1+sum(e(ti,x) for ti in t)-eps*e(s,x)
        bb=sum(not inC([fb(x) for x in lam],lam) for lam in [np.sort(np.exp(rng.uniform(-6,6,2*n))) for _ in range(200)])
        bc=sum(not inC([fc(x) for x in lam],lam) for lam in [np.sort(np.exp(rng.uniform(-6,6,2*n+1))) for _ in range(200)])
        # (b) fails C_{2n+1}: Q=prod (u-t_i)^2 at 2n+1 points
        m=2*n+1; lam=np.array([0.3+0.7*j for j in range(m)])
        Qf=lambda u: np.prod([(u-ti)**2 for ti in t])
        a=[Qf(-lam[j])/np.prod([lam[l]-lam[j] for l in range(m) if l!=j])/lam[j] for j in range(m)]
        ab=sum(a[j]*fb(lam[j]) for j in range(m))
        # (c) Lowner n+1 of fc
        mu=np.array([0.2+0.9*j for j in range(n+1)])
        L=sum(np.outer(1/(ti+mu),1/(ti+mu))*ti for ti in t)-eps*s*np.outer(1/(s+mu),1/(s+mu))
        print("n",n,"eps",eps,"(b) C2n fails",bb,"/200, <a,f> for C_{2n+1}",ab,"| (c) C_{2n+1} fails",bc,"/200, min eig L_{n+1}",np.linalg.eigvalsh(L).min())
