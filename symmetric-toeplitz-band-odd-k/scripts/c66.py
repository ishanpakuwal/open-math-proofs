from collections import Counter
from fractions import Fraction
def cyc(k,r,s):
    T=lambda j: ((j-r)%k+s)%(k+1)
    Tinv={T(j):j for j in range(k)}
    path=set(); x=k
    while x in Tinv: x=Tinv[x]; path.add(x)
    seen=set(path); cs=[]
    for j in range(k):
        if j in seen: continue
        C=[j]; seen.add(j); y=T(j); disp=(T(j)-j)%(k+1)
        while y!=j: C.append(y); seen.add(y); disp+=(T(y)-y)%(k+1); y=T(y)
        cs.append((len(C), disp//(k+1)))
    return cs
bad=0
for k in range(1,26):
    cnt=Counter()
    for r in range(k):
        for s in range(k+1):
            cs=cyc(k,r,s)
            if cs:
                l,w=cs[0]; assert all(c==cs[0] for c in cs)
                cnt[(l,w%l,len(cs))]+=1
    from math import gcd
    for l in range(1,k+1):
        for w in range(l):
            if gcd(l,w)!=1: continue
            for z in range(1,k+1):
                pred=(z*l<=k)+((z+1)*l<=k)
                if cnt[(l,w,z)]!=pred: bad+=1; print(k,l,w,z,cnt[(l,w,z)],pred)
print("bad",bad)
