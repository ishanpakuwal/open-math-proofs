from fractions import Fraction as F
beta=F(1001,1000); c=1/beta; n=7
def orbit(x):
    v=[x]
    for _ in range(n-1):
        y=beta*v[-1]; v.append(y.numerator//y.denominator+1-y)
    return v
def pat(v):
    o=sorted(range(n),key=lambda i:v[i]); p=[0]*n
    for r,i in enumerate(o): p[i]=r+1
    return tuple(p)
cyl=[(F(0),F(1),[(F(1),F(0))])]
for k in range(1,n):
    new=[]
    for lo,hi,fs in cyl:
        a,b=fs[-1]; pts=[lo,hi]; xc=(c-b)/a
        if lo<xc<hi: pts=[lo,xc,hi]
        for u,v in zip(pts,pts[1:]):
            xm=(u+v)/2; y=a*xm+b
            new.append((u,v,fs+[(-beta*a,(1 if y<c else 2)-beta*b)]))
    cyl=new
W={}
for lo,hi,fs in cyl:
    pts={lo,hi}
    for i in range(n):
        for j in range(i+1,n):
            a1,b1=fs[i];a2,b2=fs[j];t=(b2-b1)/(a1-a2)
            if lo<t<hi: pts.add(t)
    pts=sorted(pts)
    for x in [(u+v)/2 for u,v in zip(pts,pts[1:])]+[p for p in pts if p>0]:
        v=orbit(x)
        if len(set(v))==n: W.setdefault(pat(v),x)
print(len(W))
with open('witnesses_n7.txt','w') as f:
    f.write('# beta = 1001/1000; each line: pattern, rational x realising it (checked by exact orbit)\n')
    for p,x in sorted(W.items()):
        assert pat(orbit(x))==p
        f.write(''.join(map(str,p))+' '+str(x)+'\n')
