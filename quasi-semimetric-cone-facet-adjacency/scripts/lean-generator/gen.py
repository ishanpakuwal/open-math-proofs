from pat import *
from cert import make, coords
from ncert import find
def fl(f):
    return f"Fac.{f[0]} "+" ".join(map(str,f[1:]))
def wl(w): return "["+",".join(map(str,w))+"]"
out=["import QL5","","/-! # Certificate tables (generated) -/","","namespace QM",""]
C=[];N=[]
seen=set()
for p in patterns():
    T=p[3]; m=p[2]
    key=(m,tuple(T))
    if key in seen: continue
    seen.add(key)
    if allowed(T):
        P,span,bl=make(T,m)
        sp=",\n    ".join(f"(({u[0]},{u[1]}), [{', '.join(f'({c}, {wl(w)})' for c,w in terms)}])" for u,d,terms in span)
        assert all(d==1 for _,d,_ in span) and all(d==1 for _,d,_ in bl)
        bs=",\n    ".join(f"({a}, [{', '.join(f'({c}, {wl(w)}, {s})' for c,w,s in terms)}])" for a,d,terms in bl)
        pv="["+", ".join(f"({x},{y})" for x,y in P)+"]"
        C.append(f"  ⟨{m}, [{', '.join(fl(f) for f in T)}], {pv},\n   [{sp}],\n   [{bs}]⟩")
    else:
        H,t,a,b,ks,piv=find(T,m)
        assert t==1 and a==1 and b==1 and len(ks)==1 and ks[0][0]==1
        pv="["+", ".join(f"({x},{y})" for x,y in piv)+"]"
        N.append(f"  ⟨{m}, {fl(T[0])}, {fl(T[1])}, {fl(H)}, {fl(ks[0][1])}, {pv}⟩")
out.append("def certs : List PatCert := [\n"+",\n".join(C)+"]\n")
out.append("def ncerts : List NCert := [\n"+",\n".join(N)+"]\n")
out.append("end QM")
open('/opt/lean/jr2/QLD.lean','w').write("\n".join(out))
print(len(C),len(N))
