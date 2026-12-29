from mpmath import mp, mpf, matrix, eig, eigsy
import random
mp.dps=120
def k(t,lam): return (t*lam-1)/(t+lam)
def build(N,c=mpf('0.3'),delta=mpf('0.1')):
    b=[mpf(i) for i in range(1,N)]; w=[mpf(1)]*(N-1)
    ell=[mp.fprod([(c-b[m])/(b[i]-b[m]) for m in range(N-1) if m!=i]) for i in range(N-1)]
    S=c**2*sum(ell[i]**2*(b[i]/c)**(2*N)/(b[i]**2*w[i]) for i in range(N-1))
    beta=(1-delta)/S
    L0=mp.fprod([(c-x)/(0-x) for x in b]); W=2*L0**2*S/delta+1
    t=[mpf(0)]+b+[c]; cp=[W]+w+[-beta]
    return t,cp,b,w,ell,c,beta
for N in [2,3,4,5]:
    t,cp,b,w,ell,c,beta=build(N)
    cc=[cp[i]/(1+t[i]**2) for i in range(len(t))]
    h=lambda x: sum(cc[i]*k(t[i],x) for i in range(len(t)))
    lam=[mpf(10)**(-6)*(j+1) for j in range(2*N)]
    D=lambda u: mp.fprod([1/(u+l) for l in lam])
    # r: values r(b_i)=ell_i/(w_i b_i D(b_i)), deg N-2 interpolation
    vals=[ell[i]/(w[i]*b[i]*D(b[i])) for i in range(N-1)]
    def r(u): return sum(vals[i]*mp.fprod([(u-b[m])/(b[i]-b[m]) for m in range(N-1) if m!=i]) for i in range(N-1))
    P=lambda u: u*r(u)**2
    a=[-P(-lam[j])/mp.fprod([lam[m]-lam[j] for m in range(2*N) if m!=j]) for j in range(2*N)]
    s_a=sum(a); ah=sum(a[j]*h(lam[j]) for j in range(2*N))
    pred=sum(cp[i]*P(t[i])*D(t[i]) for i in range(len(t)))
    mink=min(sum(a[j]*k(u,lam[j]) for j in range(2*N)) for u in [mpf(10)**e for e in range(-8,9)]+[mpf(0)])
    lin=sum(a[j]*lam[j] for j in range(2*N))
    # P_N check: Lowner matrices on random N-point sets, exact eig min
    worst=mpf(1)
    random.seed(1)
    for trial in range(400):
        mu=sorted(mpf(10)**mpf(random.uniform(-10,5)) for _ in range(N))
        L=matrix(N,N)
        for ti,ci in zip(t,cp):
            v=[1/(ti+m) for m in mu]
            for x in range(N):
                for y in range(N): L[x,y]+=ci*v[x]*v[y]
        ev=eigsy(L,eigvals_only=True)
        worst=min(worst,min(ev)/max(abs(e) for e in ev))
    print(N,"sum a",mp.nstr(s_a,5),"<a,h>",mp.nstr(ah,8),"pred",mp.nstr(pred,8),"min<a,k_u>",mp.nstr(mink,5),"<a,lam>",mp.nstr(lin,5),"P_N worst",mp.nstr(worst,5))
