import sys,bisect
from collections import Counter
def lis(p):
    t=[]
    for x in p:
        i=bisect.bisect_left(t,x)
        if i==len(t): t.append(x)
        else: t[i]=x
    return len(t)
def lds(p): return lis([-x for x in p])
k,l=int(sys.argv[1]),int(sys.argv[2]); N=(k-1)*(l-1)
def av(p): return lis(p)<k and lds(p)<l
def ins(p,pos,v):
    q=[x if x<v else x+1 for x in p]; return tuple(q[:pos]+[v]+q[pos:])
def rightcr(p):
    n=len(p); return all(not av(ins(p,n,v)) for v in range(n+1))
def leftcr(p):
    n=len(p); return all(not av(ins(p,0,v)) for v in range(n+1))
def bic(p): return av(p) and rightcr(p) and leftcr(p)
def dele(p,i):
    q=p[:i]+p[i+1:]; o=sorted(q); r={v:j for j,v in enumerate(o)}; return tuple(r[v] for v in q)
level=[()]
res=Counter()
for n in range(1,N+1):
    new=set()
    for p in level:
        for v in range(n):
            q=tuple(x if x<v else x+1 for x in p)+(v,)
            if av(q): new.add(q)
    level=new
    if n>=k+2*l-5:
        B=[p for p in level if rightcr(p) and leftcr(p)]
        irr=[p for p in B if not any(bic(dele(p,i)) for i in range(n))]
        print(n,len(level),"bicrucial",len(B),"irreducible",len(irr),flush=True)
