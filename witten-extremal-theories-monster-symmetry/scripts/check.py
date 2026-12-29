# Monster symmetry of extremal CFTs, c=24k, 2<=k<=8. Exact arithmetic.
import os
from fractions import Fraction as Fr
import sys
N=34
def mul(a,b):
    r=[0]*N
    for i,x in enumerate(a):
        if x:
            for j in range(N-i): r[i+j]+=x*b[j]
    return r
def pr(m,k):
    r=[1]+[0]*(N-1)
    for n in range(1,N):
        for _ in range(abs(k)):
            if m*n>=N: break
            if k>0:
                for i in range(N-1,m*n-1,-1): r[i]-=r[i-m*n]
            else:
                for i in range(m*n,N): r[i]+=r[i-m*n]
    return r
T=mul(pr(1,24),pr(2,-24)); I=mul(pr(1,-24),pr(2,24))
Tp=[[1]+[0]*(N-1)]; Ip=[Tp[0]]
for i in range(1,32): Tp.append(mul(Tp[-1],T)); Ip.append(mul(Ip[-1],I))
cT=lambda i,e: Tp[i][e+i] if 0<=e+i<N else 0
cI=lambda i,e: 4096**i*Ip[i][e-i] if 0<=e-i<N else 0
vac=[1]+[0]*(N-1)
for n in range(2,N):
    for i in range(n,N): vac[i]+=vac[i-n]
s=[0]*N; a0=[(1 if i==0 else 0)+(64*I[i-1] if i else 0) for i in range(N)]; s[0]=1
for n in range(1,N): s[n]=(a0[n]-sum(s[k]*s[n-k] for k in range(1,n)))//2
def pole(tgt,K):
    p={};cur={e:0 for e in range(-K,1)}
    for i in range(K,0,-1):
        c=tgt.get(-i,0)-cur[-i]; p[i]=c
        for e in cur: cur[e]+=c*cT(i,e)
    return p,cur[0]
from fractions import Fraction as Fr
from functools import lru_cache
from math import comb
def parts(n,mx=None):
    mx=mx or n
    if n==0: yield (); return
    for p in range(min(n,mx),1,-1):
        for r in parts(n-p,p): yield (p,)+r
def gram(c,ps):
    @lru_cache(None)
    def vev(w): # <0| L_w0 L_w1 ... |0>
        if not w: return Fr(1)
        if sum(w)!=0: return Fr(0)
        if w[-1]>=-1: return Fr(0)
        if w[0]<=1: return Fr(0)
        # move first positive-from-right mode right
        for i in range(len(w)-2,-1,-1):
            if w[i]>=-1:
                m=w[i]; tot=Fr(0)
                for j in range(i+1,len(w)):
                    n=w[j]; pre=w[:i]+w[i+1:j]; post=w[j+1:]
                    tot+=(m-n)*vev(pre+(m+n,)+post)
                    if m+n==0: tot+=Fr(c)*(m**3-m)/12*vev(pre+post)
                return tot
        return Fr(0)
    return [[vev(tuple(reversed(p))+tuple(-x for x in q)) for q in ps] for p in ps]
def solve(G,v):
    n=len(v); A=[r[:]+[v[i]] for i,r in enumerate(G)]
    for i in range(n):
        p=next(r for r in range(i,n) if A[r][i]!=0); A[i],A[p]=A[p],A[i]
        d=A[i][i]; A[i]=[x/d for x in A[i]]
        for r in range(n):
            if r!=i and A[r][i]!=0:
                f=A[r][i]; A[r]=[x-f*y for x,y in zip(A[r],A[i])]
    return [A[i][n] for i in range(n)]
def B(h,c,n):
    ps=list(parts(n)); 
    if n==0: return Fr(1)
    if not ps: return Fr(0)
    v=[]
    for p in ps: # vector L_-p1 L_-p2..|0>, bra <0|..L_p2 L_p1 ; leftmost = last part acts first
        m=0; t=Fr(1)
        for a in reversed(p): t*=(m-2*h+h*(a+1)); m+=a
        v.append(t)
    s=solve(gram(c,ps),v); return sum(x*y for x,y in zip(s,v))
def pm(a,b,n):
    r=[Fr(0)]*(n+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if i+j<=n: r[i+j]+=x*y
    return r
def first_fail(h,c,k):
    """order n<=k at which the Virasoro vacuum block is incompatible with crossing (None if compatible up to k)."""
    H=int(2*h); one=[Fr(1)]
    # G = x^{2h}F = sum c_b A^{H-3b} B^b /(1-x)^H ; B^b=x^{2b}(1-x)^{2b}
    cols=[]
    for b in range(H//3+1):
        f=[Fr(0)]*(2*b)+[Fr(1)]
        for _ in range(H-3*b): f=pm(f,[1,-1,1],k)
        geo=[Fr(1)]*(k+1)
        for _ in range(H): f=pm(f,geo,k)
        for _ in range(2*b): f=pm(f,[1,-1],k)
        cols.append((f+[Fr(0)]*(k+1))[:k+1])
    co=[Fr(0)]*len(cols)
    for n in range(k+1):
        bn=B(h,c,n); cur=sum(co[i]*cols[i][n] for i in range(len(cols)))
        if n%2==0 and n//2<len(cols): co[n//2]=(bn-cur)/cols[n//2][n]
        elif cur!=bn: return n,str(cur),str(bn)
    return None
irr=[eval(l[2:]) for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'monster_irreps.txt')) if l.startswith('R')]
irr.sort()
# partition function dims for extremal c=24k at level k+1 : via J polys
M=20
s3=lambda n:sum(d**3 for d in range(1,n+1) if n%d==0)
def jm(a,b):
    r=[0]*M
    for i in range(M):
        for j in range(M-i): r[i+j]+=a[i]*b[j]
    return r
E4=[1]+[240*s3(n) for n in range(1,M)]; dd=[1]+[0]*(M-1)
for n in range(1,M):
    for _ in range(24):
        for i in range(n,M): dd[i]+=dd[i-n]
j=jm(jm(E4,jm(E4,E4)),dd); j[1]-=744
Jp=[[1]+[0]*(M-1)]
for i in range(12): Jp.append(jm(Jp[-1],j))
def extremal(k,lv):
    cur={e:0 for e in range(-k,lv+1)}
    for i in range(k,-1,-1):
        c=vac[k-i]-cur[-i]
        for e in cur: cur[e]+=c*(Jp[i][e+i] if 0<=e+i<M else 0)
    return [cur[e] for e in range(1,lv+1)]

cost=lambda J: sum(J//d for d in range(1,J+1) if J%d==0 and (J//d)%2==1)   # sum of odd divisors
U=[0]; Cc=[0]
for J in range(1,14):
    q,_=pole({-J:1},J); U.append(sum(c*cI(i,1) for i,c in q.items()))
print('U_J =',U[1:7]); print('24*cost =',[24*cost(J) for J in range(1,7)])
for k in range(2,9):
    # vacuum part
    p,c0=pole({-k+i:vac[i] for i in range(k)},k); f0=sum(c*cT(i,1) for i,c in p.items()); C=vac[k]-c0
    # check the formula for n_k: constant term on the twisted side of each unit
    for J in range(1,2*k):
        q,a0=pole({-J:1},J); assert a0==-24*cost(J)
    # anomalous case: P(0) must be divisible by 8
    cur={e:0 for e in range(-k,1)}
    for i in range(k,-1,-1):
        P0=vac[k-i]-cur[-i]
        for e in cur: cur[e]+=P0*sum(s[j]*cT(i,e-j) for j in range(0,k+1))
    # crossing: primaries with 2(floor(2h/3)+1) <= k are impossible
    # Step 2: n_k = C_k mod 24 is not 0 and at most 703 < 4371, so only integral weights (even H) occur below k
    assert C%24!=0 and C<4371
    H=2
    while 2*(H//3+1)<=k:
        assert first_fail(Fr(H,2),Fr(24*k),2*(H//3+1)) is not None,(k,H); H+=2
    Jm=2*k-H                      # largest possible pole order in q^(1/2)
    b=C//24; best=Fr(0)
    for J in range(2,Jm+1,2):       # chains J,J-2,... because L_-1 is injective
        ch=range(J,0,-2); best=max(best,Fr(sum(U[j] for j in ch),sum(cost(j) for j in ch)))
    ub=f0+best*b
    D=extremal(k,1)[0]; S=[x for x in irr if x[0]<=D]; low=min(Fr(x[1],x[0]) for x in S)*D
    print('k=%d f0=%d C=%d P0=%d (mod 8: %d) twisted h>=%s  2A trace <= %.4g, representations need >= %.4g : %s'%(k,f0,C,P0,P0%8,Fr(H,2),float(ub),float(low),'impossible' if ub<low and P0%8 else 'NOT excluded here'))
