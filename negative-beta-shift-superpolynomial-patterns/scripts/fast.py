from fractions import Fraction as F
import sys
from collections import defaultdict
def run(beta,N):
    c=1/beta
    cyl=[(F(0),F(1),[(F(1),F(0))])]
    res={}
    for k in range(1,N):
        new=[]
        for lo,hi,fs in cyl:
            a,b=fs[-1]; pts=[lo,hi]; xc=(c-b)/a
            if lo<xc<hi: pts=[lo,xc,hi]
            for u,v in zip(pts,pts[1:]):
                xm=(u+v)/2; y=a*xm+b
                new.append((u,v,fs+[(-beta*a,(1 if y<c else 2)-beta*b)]))
        cyl=new
        n=k+1
        pats=set()
        endpoints=set()
        for lo,hi,fs in cyl:
            endpoints.add(lo); endpoints.add(hi)
            ev=defaultdict(list)
            for i in range(n):
                a1,b1=fs[i]
                for j in range(i+1,n):
                    a2,b2=fs[j]
                    t=(b2-b1)/(a1-a2)
                    if lo<t<hi: ev[t].append((i,j))
            # initial order just right of lo: sort by (value at lo, slope)
            order=sorted(range(n),key=lambda i:(fs[i][0]*lo+fs[i][1],fs[i][0]))
            def rec(order):
                p=[0]*n
                for r,i in enumerate(order): p[i]=r
                pats.add(tuple(p))
            rec(order)
            pos={i:r for r,i in enumerate(order)}
            for t in sorted(ev):
                inv=set()
                for i,j in ev[t]: inv.add(i); inv.add(j)
                groups=defaultdict(list)
                for i in inv: groups[fs[i][0]*t+fs[i][1]].append(i)
                for g in groups.values():
                    bl=sorted(pos[i] for i in g)
                    els=sorted(g,key=lambda i:fs[i][0])
                    for q,e in zip(bl,els): order[q]=e; pos[e]=q
                rec(order)
        for x in endpoints:
            if x<=0: continue
            v=[x]
            for _ in range(n-1):
                y=beta*v[-1]; v.append(y.numerator//y.denominator+1-y)
            if len(set(v))<n: continue
            o=sorted(range(n),key=lambda i:v[i]); p=[0]*n
            for r,i in enumerate(o): p[i]=r
            pats.add(tuple(p))
        print(n,len(cyl),len(pats),flush=True)
run(F(sys.argv[1]),int(sys.argv[2]))
