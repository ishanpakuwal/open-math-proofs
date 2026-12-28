import sys
from functools import lru_cache
def test(k,B):
    f=lambda u,w:(u+w)//k
    P={}
    # compute P positions in order of x+y+z
    pos=sorted([(x,y,z) for x in range(B+1) for z in range(B+1) for y in range(f(x,z)+1)],key=sum)
    for (x,y,z) in pos:
        opts=[(u,min(f(u,z),y),z) for u in range(x)]+[(x,v,z) for v in range(y)]+[(x,min(y,f(x,w)),w) for w in range(z)]
        P[(x,y,z)]=not any(P[o] for o in opts)
    bad=[(p) for p in pos if P[p]!=((p[0]^p[1]^p[2])==0)]
    return bad
for a in range(0,3):
    for m in range(0,4):
        k=2**(a+2)*m+2**(a+1); B=(2**(2*a+2)-2**(a+1))*m+2**(2*a+1)-1
        if B>120: continue
        bad=test(k,B); print(a,m,k,B,len(bad),bad[:4],flush=True)
        if not bad:
            bad2=test(k,B+1); print("  B+1:",len(bad2),bad2[:3])
