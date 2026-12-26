"""Checks for Muhle-Nadeau-Williams (arXiv 1904.05573) Conjectures 8.2 and 8.3.
Signed permutations of {1..N} are tuples w with w[i-1] = image of i (signed).
For each k, n with k*n small:
  * computes the Hurwitz orbit of t = (s0..s_{k-1})(s_k..s_{2k-1})...(..s_{kn-1}) in B_{kn}
    and compares its size with k^(n-1) n^n                              (Conjecture 8.2)
  * collects all prefixes, compares their number with 2*binom(nk+n-1, n-1)
    and the number of q-1 multichains (absolute order) with q*binom(nk(q-1)+n-1, n-1)
    for q = 3, 4                                                         (Conjecture 8.3)
  * compares the rank distribution with (1/k) Ran(l,1-k,N) Ran(n-l,1-k,N)
  * checks that every delta x^-1 y of a pair x <= y of prefixes is 1 mod k (Lemma C)
"""
import sys
from math import comb
from fractions import Fraction
def ap(w,x): return w[x-1] if x>0 else -w[-x-1]
def mul(a,b): return tuple(ap(a,ap(b,i+1)) for i in range(len(a)))
def inv(a):
    r=[0]*len(a)
    for i,y in enumerate(a):
        if y>0: r[y-1]=i+1
        else: r[-y-1]=-(i+1)
    return tuple(r)
def simple(N,i):
    w=list(range(1,N+1))
    if i==0: w[0]=-1
    else: w[i-1],w[i]=w[i],w[i-1]
    return tuple(w)
def cycles(w):
    N=len(w); seen=set(); paired=[]; bal=[]
    for i in range(1,N+1):
        if i in seen: continue
        cyc=[i]; x=ap(w,i)
        while x!=i and x!=-i: cyc.append(x); x=ap(w,x)
        seen.update(abs(y) for y in cyc)
        (bal if x==-i else paired).append(len(cyc))
    return paired,bal
def reflen(w):
    p,b=cycles(w); return sum(m-1 for m in p)+sum(b)
def one_mod_k(w,k):
    p,b=cycles(w); return all(m%k==1%k for m in p) and all(m%k==0 for m in b)
def leq(x,y): return reflen(x)+reflen(mul(inv(x),y))==reflen(y)
def Ran(r,p,s): return Fraction(s, r*p+s)*comb(r*p+s, r) if r else Fraction(1)
def run(k,n,zmax):
    N=k*n; e=tuple(range(1,N+1)); s=[simple(N,i) for i in range(N)]
    g=[]
    for j in range(n):
        x=e
        for i in range(j*k,j*k+k): x=mul(x,s[i])
        g.append(x)
    start=tuple(g); seen={start}; st=[start]
    while st:
        t=st.pop()
        for i in range(n-1):
            a,b=t[i],t[i+1]
            for na,nb in ((b,mul(mul(inv(b),a),b)),(mul(mul(a,b),inv(a)),a)):
                u=t[:i]+(na,nb)+t[i+2:]
                if u not in seen: seen.add(u); st.append(u)
    pre=set()
    for t in seen:
        x=e; pre.add(x)
        for y in t: x=mul(x,y); pre.add(x)
    P=list(pre)
    print(f"k={k} n={n}: orbit {len(seen)} (conj {k**(n-1)*n**n}), elements {len(P)} (conj {2*comb(n*k+n-1,n-1)})")
    ranks=[sum(1 for w in P if reflen(w)==k*l) for l in range(n+1)]
    pred=[Fraction(1,k)*Ran(l,1-k,N)*Ran(n-l,1-k,N) for l in range(n+1)]
    print("   rank sizes", ranks, "predicted", [int(x) for x in pred], ranks==pred)
    if len(P)<=400:
        below={y:[x for x in P if leq(x,y)] for y in P}
        badC=sum(1 for y in P for x in below[y] if not one_mod_k(mul(inv(x),y),k))
        # multichains x1<=...<=x_{q-1}
        cnt={w:1 for w in P}; out=[]
        for q in range(3,zmax+1):
            cnt={y:sum(cnt[x] for x in below[y]) for y in P}
            out.append((q,sum(cnt.values()),q*comb(n*k*(q-1)+n-1,n-1)))
        print("   Z(q) computed vs conjectured:",out,"| deltas not 1 mod k:",badC)
if __name__=='__main__':
    for k in range(1,6):
        for n in range(1,6):
            if k*n<=10: run(k,n,4)
