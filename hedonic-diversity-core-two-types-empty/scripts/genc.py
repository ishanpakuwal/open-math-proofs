import itertools
from fractions import Fraction as F
X=[0,1,2,3,4]; BL=[5,6]; Z=[7,8,9]
red=lambda i: i not in (5,6)
catA=lambda i: i<=6
def rankA(r,s):
    for k,(a,b) in enumerate([(7,8),(6,7),(5,6),(8,9),(4,5)]):
        if r*b==a*s: return k
    if r==s: return 5
    return 100000-10000*r//s
def rankB(r,s):
    for k,(a,b) in enumerate([(4,5),(5,6),(6,7),(7,9),(3,4),(7,8)]):
        if r*b==a*s: return k
    if r*9==8*s: return 100001
    if r==s: return 100002
    return 100000-10000*r//s
rk=lambda i,r,s: rankA(r,s) if catA(i) else rankB(r,s)
subsets=[frozenset(S) for k in range(1,11) for S in itertools.combinations(range(10),k)]
def cur(G):
    r0=sum(1 for j in range(10) if red(j) and G[j]==0); s0=sum(1 for j in range(10) if G[j]==0)
    r1=sum(1 for j in range(10) if red(j) and G[j]==1); s1=sum(1 for j in range(10) if G[j]==1)
    return [rk(i,*( (r0,s0) if G[i]==0 else (r1,s1) if G[i]==1 else (1,1))) for i in range(10)]
Gs=[]
for vals in itertools.product(range(3),repeat=8):
    for b in (0,1):
        G=[0]*10; reds=[0,1,2,3,4,7,8,9]
        for j,v in zip(reds,vals): G[j]=v
        G[5]=0; G[6]=b
        Gs.append(tuple(G))
print(len(Gs))
info={S:(sum(1 for i in S if red(i)),len(S)) for S in subsets}
def blocks(S,c): r,s=info[S]; return all(rk(i,r,s)<c[i] for i in S)
curs={G:cur(G) for G in Gs}
# greedy cover
rem=set(Gs); chosen=[]
cand=subsets
while rem:
    best=max(cand,key=lambda S: sum(1 for G in rem if blocks(S,curs[G])))
    n=sum(1 for G in rem if blocks(best,curs[G]))
    if n==0: print("UNCOVERED",len(rem),list(rem)[:3]); break
    chosen.append(best); rem={G for G in rem if not blocks(best,curs[G])}
print(len(chosen),[sorted(S) for S in chosen])
