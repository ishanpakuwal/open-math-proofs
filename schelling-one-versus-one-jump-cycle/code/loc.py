import itertools,sys
from fractions import Fraction as F
def comps(total,k):
    # count vectors of length k with sum <= total
    for c in itertools.product(range(total+1),repeat=k):
        if sum(c)<=total: yield c
def ratio(c,t):
    a=c[t]; m=max([c[s] for s in range(len(c)) if s!=t]+[0])
    return F(0) if a+m==0 else F(a,a+m)
D=int(sys.argv[1]); k=int(sys.argv[2]); tau=F(sys.argv[3])
t,r=0,1
vecs=list(comps(D,k))
good=[(c,ratio(c,t),ratio(c,r)) for c in vecs]
neg=zero=0;ex=None
for cx,rxt,rxr in good:
    if rxt>=tau: continue
    for cy,ryt,ryr in good:
        if ryr>=tau: continue
        if ryt>rxt and rxr>ryr:
            d=cy[t]-cx[t]+cx[r]-cy[r]
            if d<0:
                neg+=1; ex=ex or (cx,cy)
            elif d==0: zero+=1
print(D,k,tau,"neg",neg,"zero",zero,ex)
seen=set()
for cx,rxt,rxr in good:
    if rxt>=tau: continue
    for cy,ryt,ryr in good:
        if ryr>=tau: continue
        if ryt>rxt and rxr>ryr and cy[t]-cx[t]+cx[r]-cy[r]==0:
            key=(cx[t],cx[r],tuple(sorted(cx[2:],reverse=True)),cy[t],cy[r],tuple(sorted(cy[2:],reverse=True)))
            if key not in seen:
                seen.add(key); print("x: t=%d r=%d oth=%s | y: t=%d r=%d oth=%s"%key, "a:",rxt,"->",ryt," b:",ryr,"->",rxr)
