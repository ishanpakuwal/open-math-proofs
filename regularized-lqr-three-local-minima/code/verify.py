# Exact check: l1-regularised LQR instance with three distinct global minimisers.
from fractions import Fraction as Fr
import sympy as sp
A=sp.Matrix([[Fr(3,5),Fr(2,5),Fr(2,5)],[Fr(2,5),Fr(3,5),Fr(2,5)],[Fr(2,5),Fr(2,5),Fr(3,5)]])
r=Fr(1,10); lam=10
K=sp.Matrix([[Fr(-762,10000),0,0],[Fr(-3361,10000),Fr(-722,10000),0],[Fr(-4356,10000),Fr(-3309,10000),Fr(-746,10000)]])
Acl=A+K
M=sp.eye(3)+r*K.T*K
p=sp.symbols('p0:6'); P=sp.Matrix([[p[0],p[1],p[2]],[p[1],p[3],p[4]],[p[2],p[4],p[5]]])
eqs=P-M-Acl.T*P*Acl
sol=sp.solve([eqs[i,j] for i in range(3) for j in range(i,3)],p,dict=True)[0]
Pn=P.subs(sol)
minors=[Pn[:k,:k].det() for k in (1,2,3)]
assert all(m>0 for m in minors)   # P > 0 and M > 0 => Acl Schur stable, P = sum of the series
Mminors=[M[:k,:k].det() for k in (1,2,3)]; assert all(m>0 for m in Mminors)
J=Pn.trace(); l1=sum(abs(x) for x in K)
F=J+lam*l1
print('F(Khat) =',F,'=',float(F))
# lower bound over circulant K: F >= min_s [ sum_j m_j(s) + 3*lam*s ], a = (7/5, 1/5, 1/5)
a=[Fr(7,5),Fr(1,5),Fr(1,5)]
h=Fr(1,500); Smax=3
N=int(Smax/h)
def cell_lb(aa,ti,tj):
    # lower bound of (1+r t^2)/(1-(aa-t)^2) over t in [ti,tj], or None if the cell reaches |aa-t|>=1 only
    d=0 if ti<=aa<=tj else min(abs(aa-ti),abs(aa-tj))
    if d>=1: return None
    return (1+r*ti*ti)/(1-d*d)
prefix=[]
for aa in a:
    best=None; arr=[]
    for i in range(N):
        lb=cell_lb(aa,i*h,(i+1)*h)
        if lb is not None and (best is None or lb<best): best=lb
        arr.append(best)   # lower bound of the min over t in [0,(i+1)h]
    prefix.append(arr)
low=None
for k in range(N):   # s in [k h,(k+1) h]
    vals=[prefix[j][k] for j in range(3)]
    if any(v is None for v in vals): continue
    b=sum(vals)+3*lam*k*h
    if low is None or b<low: low=b
low=min(low,3*lam*Smax)   # s >= Smax gives F >= 3 lam Smax
print('circulant lower bound >=',float(low))
assert F<low
print('OK: the global minimiser is not circulant')
