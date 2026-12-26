# Checks for Singh-Zhang-Hildebrand Conjectures 4-6: chi formula vs cylinder measure, Table 4 counts, Schwartz-Zippel bound.
import itertools, math, random
from fractions import Fraction as Fr
def K(l):
    a,b=1,0  # K() =1, K(x)=x
    # iterative: K_k = x_k K_{k-1} + K_{k-2}
    p2,p1=0,1
    for x in l: p2,p1=p1,x*p1+p2
    return p1
def chi(l):
    l=list(l); A=l[:]; A[0]+=1; B=l[:]; B[-1]+=1
    return K(A)*K(B)
def cf(l,t):  # [0;l...,t] as Fraction
    v=Fr(t)
    for x in reversed(l): v=x+1/v
    return 1/v
def pgk_direct(l):
    x1=cf(l,10**30)  # approximates p_n/q_n (t -> infinity)
    # exact endpoints: [0;a1..an] and [0;a1..an,1]
    def val(seq):
        v=Fr(seq[-1])
        for x in reversed(seq[:-1]): v=x+1/v
        return 1/v
    e1=val(l); e2=val(l+[1])
    return abs(math.log2((1+e2)/(1+e1)))
random.seed(1)
for _ in range(200):
    n=random.randint(1,7); l=[random.randint(1,9) for _ in range(n)]
    lhs=abs(math.log2(1+(-1)**n/chi(l))); rhs=pgk_direct(l)
    assert abs(lhs-rhs)<1e-12*max(1,rhs), (l,lhs,rhs)
print("chi formula agrees with direct cylinder measure on 200 random strings")
def f(N,n):
    cnt=0
    for a in itertools.combinations(range(1,N+1),n):
        vals={}
        ok=False
        for p in itertools.permutations(a):
            c=chi(p)
            vals.setdefault(c,set()).add(p)
        # nontrivial symmetry: some class contains two strings not reverses of each other
        for c,S in vals.items():
            reps={min(p,p[::-1]) for p in S}
            if len(reps)>1: ok=True;break
        cnt+=ok
    return cnt
for N in (10,20,30):
    v=f(N,4); print("n=4 N=%d f=%d  delta=%.6f  SZ bound on strings with symmetry: %d"%(N,v,v/math.comb(N,4),(math.factorial(4)//2-1)*8*N**3))
for N in (10,20): print("n=5 N=%d f=%d"%(N,f(N,5)))
print("n=6 N=10 f=%d"%f(10,6))
# F_sigma not identically zero: exhibit a point where chi(sigma a) != chi(a), for every sigma not id/reverse, n<=8
for n in range(3,9):
    a=[3**k+k for k in range(n)]  # fixed test point
    bad=0
    for p in itertools.permutations(range(n)):
        if list(p)==list(range(n)) or list(p)==list(range(n))[::-1]: continue
        if chi([a[i] for i in p])==chi(a): bad+=1
    print("n=%d: permutations (not id/reverse) with chi(sigma a)=chi(a) at test point:"%n,bad)
