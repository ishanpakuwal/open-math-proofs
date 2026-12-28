from fractions import Fraction as F
def check(n,g,k):
    m=n-1
    S=[(a,b,m-a-b) for a in range(m+1) for b in range(m+1-a) if max(a,b,m-a-b)<=k]
    x={c:g[c[0]]+g[c[1]]+g[c[2]] for c in S}
    assert all(v>=0 for v in x.values())
    lines=[sum(v for c,v in x.items() if c[0]==j) for j in range(m+1)]
    ok=all(l<=1 for l in lines)
    return ok, sum(x.values()), lines
for t in range(1,30):
    n=3*t; k=2*t; U=F(1,t*(3*t+1))
    g=[F(0)]*(k+1)
    for i in range(t): g[t+i]=(3*i+1)*U
    g[2*t]=F(1,3*t+1)
    ok,tot,lines=check(n,g,k)
    target=F(3*t*(2*t+1),3*t+1)
    print(t,ok,tot==target, all(l==1 for l in lines[:k]))
print()
for t in range(1,30):
    n=3*t+2; k=2*t+1; U=F(1,(t+1)*(3*t+2))
    g=[F(0)]*(k+1)
    for i in range(1,t+1): g[t+i]=(3*i-1)*U
    g[k]=(2*t+1)*U
    ok,tot,lines=check(n,g,k)
    target=F((2*t+1)*(3*t+3),3*t+2)
    print(t,ok,tot==target, all(l==1 for l in lines[:k]))
for t in range(1,30):
    n=3*t+1; k=2*t
    # paper proves; try g from sympy pattern: n=7: g0=1/3-g4,g1=1/6-g4/2,g2=0,g3=g4/2 ; choose g4=1/3
    pass
