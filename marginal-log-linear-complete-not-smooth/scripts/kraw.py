import mpmath as mp, itertools
from fractions import Fraction
exec(open('fold.py').read().split("a=[mp.mpf")[0])
iv=mp.iv; iv.dps=40; mp.mp.dps=40
q2r=[Fraction(x).limit_denominator(10**6) for x in ['0.052413227','4.9726252','0.98328508','0.049290954','0.10240802','0.51352411','9.8872121']]
q2=[mp.mpf(x.numerator)/x.denominator for x in q2r]
target=F(q2)
q1=mp.findroot(lambda *z: F(list(z))-target, [mp.mpf(x) for x in ['0.05188731','5.0195461','1.0269746','0.055182441','0.10632565','0.49740654','10.081666']])
q1=[q1[i] for i in range(7)]
print('newton residual', mp.norm(F(q1)-target))
# interval versions
def Fi(q7):
    q=list(q7)+[iv.mpf(1)]
    r=[]
    for L,M in P:
        e=ells(q,M)
        r.append(sum((-1)**sum(x[v] for v in L)*iv.log(e[k]) for k,x in enumerate(X))/8)
    return r
def Ji(q7):
    q=list(q7)+[iv.mpf(1)]
    Jm=[[None]*7 for _ in range(7)]
    for i,(L,M) in enumerate(P):
        e=ells(q,M)
        for j in range(7):
            Jm[i][j]=sum(((-1)**sum(x[v] for v in L))*(1 if all(X[j][v]==x[v] for v in M) else 0)/e[k] for k,x in enumerate(X))/8
    return Jm
T=Fi([iv.mpf([x.numerator,x.numerator])/x.denominator for x in q2r])
xt=[iv.mpf(x) for x in q1]
r=mp.mpf('1e-15')
Xb=[iv.mpf([x-r,x+r]) for x in q1]
Y=mp.inverse(J(q1))
G=[g-t for g,t in zip(Fi(xt),T)]
JX=Ji(Xb)
K=[]
for i in range(7):
    s=xt[i]-sum(iv.mpf(Y[i,j])*G[j] for j in range(7))
    for j in range(7):
        c=(1 if i==j else 0)-sum(iv.mpf(Y[i,k])*JX[k][j] for k in range(7))
        s+=c*(Xb[j]-xt[j])
    K.append(s)
ok=all(K[i].a>Xb[i].a and K[i].b<Xb[i].b for i in range(7))
print('Krawczyk contained:',ok)
print('q2 rational:',[str(x) for x in q2r])
print('q1 approx:',[mp.nstr(x,20) for x in q1])
print('sep', max(abs(q1[i]-q2[i]) for i in range(7)))
