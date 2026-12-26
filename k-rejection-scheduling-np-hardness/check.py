"""Exact rational checks for the Partition reduction to scheduling with exactly k rejections.
Part 1: for each test Partition instance, brute force all ways to reject k=s of the 2s jobs and
compare the optimum with the threshold K. Part 2: verify the exact identity for F(T)-F(empty)."""
from fractions import Fraction as F
from itertools import combinations
import random
def build(a):
    s=len(a);B=F(sum(a),2);H=F(64*max(B,s)**2);mu=1/H**6;nu=1/H**20
    q=[F(i*(2*s+2-i),2) for i in range(1,s+1)]
    w=[1+mu*H*q[i] for i in range(s)];p=[1+mu*(H*q[i]+i+1) for i in range(s)]
    e0=s+1+1/H;J=[]
    for i in range(s):
        Wg=sum(w[i:]);rho=(e0-sum(p[:i+1]))/Wg;kap=F(a[i]**2)/(2*Wg)
        J+= [(p[i],w[i],i,0),(p[i]+nu*rho*a[i]-nu**2*kap,w[i]+nu*a[i],i,1)]
    return J,e0+nu*B,mu,nu,B,s
def cost(S,J,e):
    O=sorted((J[k] for k in S),key=lambda j:j[0]/j[1]);t=0;c=0;W=sum(j[1] for j in J)
    for j in O: t+=j[0];c+=(t-e)*j[1]
    return c+e*W
def base(J,s,e,B,nu,mu):
    # threshold: value of all-zero twins minus nu^2 B^2/2 + nu^2/4
    return cost([2*i for i in range(s)],J,e)-nu**2*B*B/2+nu**2/4
random.seed(3);bad=0;yes=no=0
tests=[[1,1],[1,3],[2,2,4],[1,2,5],[1,1,2],[3,3,3,3],[1,1,1,5],[2,3,4,5],[1,4,4,3],[3,5,8,2],[7,1,1,1]]+[x for x in [[random.randint(1,9) for _ in range(random.choice([3,4,5,6]))] for _ in range(60)] if sum(x)%2==0]
for a in tests:
    J,e,mu,nu,B,s=build(a)
    K=base(J,s,e,B,nu,mu)
    best=None
    for S in combinations(range(2*s),s):
        c=cost(S,J,e)
        if best is None or c<best[0]: best=(c,S)
    part=any(sum(x)*2==sum(a) for r in range(s+1) for x in combinations(a,r))
    one=sorted(k//2 for k in best[1])==list(range(s))
    ok=(best[0]<=K)==part and one; bad+=not ok; yes+=part;no+=not part
    if not ok or random.random()<.2: print(a,part,best[0]<=K,one,'gap/nu^2 %.4f'%float((best[0]-K)/nu**2))
print('bad',bad,'yes',yes,'no',no)

# ---- part 2: exact identity ----
import itertools
bad=0
for a in ([1,3],[2,2,4],[3,5,8,2],[7,1,2,3,1],[9,7,6,9]):
    J,e,mu,nu,B,s=build(a)
    w=[J[2*i][1] for i in range(s)];p=[J[2*i][0] for i in range(s)]
    P=[sum(p[:i+1]) for i in range(s)];G=[sum(w[i:]) for i in range(s)];e0=e-nu*B
    rho=[(e0-P[i])/G[i] for i in range(s)];kap=[F(a[i]**2)/(2*G[i]) for i in range(s)]
    F0=cost([2*i for i in range(s)],J,e)
    for r in range(s+1):
      for T in combinations(range(s),r):
        S=[2*i+(i in T) for i in range(s)];X=sum(a[i] for i in T)
        rhs=nu**2*(-B*X-F(sum(a[i]**2 for i in T),2)+sum(rho[l]*a[l]*a[i] for i in T for l in T if l<=i))-nu**3*sum(kap[l]*a[i] for i in T for l in T if l<=i)
        bad+= (cost(S,J,e)-F0)!=rhs
print('identity mismatches',bad)
