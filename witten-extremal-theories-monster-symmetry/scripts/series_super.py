# Expansions of the twined and twisted partition functions (exact arithmetic). Prints the tables used in the write-up for k*=1,2,4,6.
# Laurent series in s=q^(1/2); exact ints/fractions
from fractions import Fraction as Fr
import sys
N=40
def mul(a,b): 
    r=[0]*N
    for i,x in enumerate(a):
        if x:
            for j in range(N-i): r[i+j]+=x*b[j]
    return r
def inv(a):
    r=[0]*N; r[0]=Fr(1)/a[0]
    for n in range(1,N): r[n]=-r[0]*sum(a[k]*r[n-k] for k in range(1,n+1))
    return r
def pw(a,n):
    r=[1]+[0]*(N-1)
    for _ in range(n): r=mul(r,a)
    return r
def th(sgn): # theta3/theta4 in s: sum s^{n^2}
    r=[0]*N; r[0]=1
    n=1
    while n*n<N: r[n*n]=2*(sgn**n); n+=1
    return r
t3=pw(th(1),4); t4=pw(th(-1),4)
l1=mul(t4,inv(t3)) # 1-lambda
lam=[-x for x in l1]; lam[0]+=1  # 16 s + ...
u=inv(lam[1:]+[0]) # 1/lam = s^-1 * u
v=inv(l1)          # 1/(1-lam)
# functions as dict exponent->coeff ; 1/lam^i shift -i
def P(i): return (-i,pw(u,i))
def Q(i): return (0,pw(v,i))
def coef(f,e): k=e-f[0]; return f[1][k] if 0<=k<N-1 else 0
def analyse(ks,maxh2):
    # c=12ks, vacuum exponent -ks/2 => s^{-ks}
    # vacuum N=1: prod (1+q^{n+1/2})/(1-q^n), n>=.. NS vac: prod_{n>=2}(1+q^{n-1/2})/(1-q^n)
    vac=[0]*N; vac[0]=1
    for n in range(2,N):
        a=[0]*N; a[0]=1
        if 2*n-1<N: a[2*n-1]=1
        vac=mul(vac,a)
        if 2*n<N:
            a=[0]*N; a[0]=1; a[2*n]=-1; vac=mul(vac,inv(a))
    # basis Phat: polys in 1/lam giving s^{-i}+O(s) ; plus constants handled by total constant
    # Z = sum_{i=1..ks} p_i lam^-i + sum_j q_j (1-lam)^-j + const ; at infinity match s^-ks..s^0
    def solve(qs,target):
        tot={e:Fr(0) for e in range(-ks,12)}
        for j,c in enumerate(qs,1):
            for e in tot: tot[e]+=c*coef(Q(j),e)
        ps={}
        for i in range(ks,0,-1):
            c=(Fr(target.get(-i,0))-tot[-i])/coef(P(i),-i); ps[i]=c
            for e in tot: tot[e]+=c*coef(P(i),e)
        const=Fr(target.get(0,0))-tot[0]; tot[0]+=const
        return ps,const,tot
    tgt={-ks+i:vac[i] for i in range(ks+1)}
    # twisted sector expansion: swap: sum q_j lam^-j + sum p_i (1-lam)^-i + const : polar s^-j; want unit vectors b_j
    # choose q's s.t. polar part at twisted cusp is unit: P-poly normalised
    units=[]
    for J in range(1,maxh2+1):
        q=[Fr(0)]*J; cur={e:Fr(0) for e in range(-J,2)}
        for i in range(J,0,-1):
            c=((1 if i==J else 0)-cur[-i])/coef(P(i),-i); q[i-1]=c
            for e in cur: cur[e]+=c*coef(P(i),e)
        units.append(q)
    def out(qs,target):
        ps,const,tot=solve(qs,target)
        tw={e:const*(e==0) for e in range(-ks,8)}
        for j,c in enumerate(qs,1):
            for e in tw: tw[e]+=c*coef(P(j),e)
        for i,c in ps.items():
            for e in tw: tw[e]+=c*coef(Q(i),e)
        # cusp lam=inf value: const ; next orders: lam^-1 small. 
        return [str(tot[e]) for e in range(-ks,7)],[str(tw[e]) for e in range(-ks,6)],str(const)
    print('k*',ks,'vac',vac[:ks+2])
    print(' base  :',*out([],tgt),sep='\n   ')
    for J in range(1,maxh2+1):
        print(' unit twisted pole s^-%d (h=%s):'%(J,Fr(ks-J,2)),*out(units[J-1],{}),sep='\n   ')
analyse(1,0); analyse(2,1); analyse(4,3); analyse(6,5)
