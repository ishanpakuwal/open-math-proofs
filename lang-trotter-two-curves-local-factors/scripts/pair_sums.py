from fractions import Fraction as F
from functools import lru_cache
def brute(m):
    N=2**m; c=[0]*N
    for a in range(N):
        for b in range(N):
            for cc in range(N): c[(a*a+b*cc)%N]+=1
    return c
Qt={m:brute(m) for m in range(0,5)}
def o8(e): return 6 if e==1 else 4 if e==5 else 3
@lru_cache(None)
def Q(m,x):
    x%=2**m
    if m<5: return Qt[m][x]
    if x%2: return 4**(m-1)*o8(x%8)
    if x%4==2: return 3*4**(m-1)
    return 3*4**(m-1)+8*Q(m-2,x//4)
for m in range(5,7): assert all(Q(m,x)==v for x,v in enumerate(brute(m)))
def R(m,w): return sum(Q(m,x)*Q(m,x-w) for x in range(2**m))
def nu(w):
    j=0
    while w%2==0: w//=2; j+=1
    return j
for m in range(3,13):
    row={}
    for w in range(1,2**m):
        j=nu(w); row.setdefault(j,set()).add(F(R(m,w),32**m))
    print(m,{j:sorted(v) for j,v in row.items() if j<=m-1})
print("small")
for m in range(1,5):
    print(m,[(w,nu(w),F(sum(Qt[m][x]*Qt[m][(x-w)%2**m] for x in range(2**m)),32**m)) for w in range(1,2**m)])
# S values for l=2 top: sum over x even of Q(x)Q(x-delta), alpha>=3
for K in range(6,12):
  for s1,s2 in [(1,3),(1,7),(3,5),(1,15),(1,-1+32),(5,5+64)]:
    d=s1*s1-s2*s2; a=1+max(nu(abs(s1+s2)) if s1+s2 else 99, nu(abs(s1-s2)) if s1-s2 else 99)
    if a+5>K: continue
    S=sum(Q(K,x)*Q(K,x-d) for x in range(0,2**K,2))
    print(K,s1,s2,a,F(S,2**(5*K-5)), F(103,6)-F(7,3*2**(2*a-3)))
print("low K")
for s1,s2 in [(1,3),(1,7),(3,5),(1,15),(1,31),(3,13)]:
    d=s1*s1-s2*s2
    a=1+max(nu(abs(s1+s2)), nu(abs(s1-s2)))
    for K in range(a+1,a+4):
        S=sum(Q(K,x)*Q(K,x-d) for x in range(0,2**K,2))
        print(a,K,F(S,2**(5*K-5))==F(103,6)-F(7,3*2**(2*a-3)))
for s1,s2 in [(1,2),(3,4),(1,0),(5,2)]:
    d=s1*s1-s2*s2
    for K in range(2,7):
        S=sum(Q(K,x)*Q(K,x-d) for x in range(0,2**K,2))
        print('a1',K,F(S,2**(5*K-5)))
