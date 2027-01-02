# Exact certificates for 5<=r<=49: rational a_j, s(θ)=Σ a_j cos jθ = P(c), c=cosθ; prove |P|<1 on [-1,1] via Sturm (sympy count_roots) and Σ_{m<=r} a_m >= 2.
import numpy as np, sympy as sp, json, sys
from fractions import Fraction as Fr
from scipy.optimize import linprog
c=sp.symbols('c')
def lp(r,d,G=8000):
    th=np.linspace(0,np.pi,G); C=np.cos(np.outer(th,np.arange(d+1)))
    w=np.zeros(d+1); w[1:r+1]=-1
    res=linprog(w,A_ub=np.vstack([C,-C]),b_ub=np.ones(2*G),bounds=[(None,None)]*(d+1),method='highs')
    return res.x
def cheb(j): return sp.chebyshevt_poly(j,c)
T=[cheb(j) for j in range(0,60)]
def certify(r,d,a):
    gm=np.abs(np.cos(np.outer(np.linspace(0,np.pi,50*d+5000),np.arange(d+1)))@a).max()
    a=a/(gm*(1+3e-5))
    q=[sp.Rational(Fr(x).limit_denominator(10**9)) for x in a]
    val=sum(q[1:r+1])
    if val<2: return None
    P=sp.expand(sum(q[j]*T[j] for j in range(d+1)))
    ok=True
    for Q in (sp.Poly(1-P,c), sp.Poly(1+P,c)):
        if Q.count_roots(-1,1)!=0 or Q.eval(0)<=0: ok=False
    return (val,q) if ok else None
res={}
for r in range(int(sys.argv[1]),int(sys.argv[2])):
    d=r+2
    while True:
        out=certify(r,d,lp(r,d))
        if out: break
        d+=1
    val,q=out
    res[r]={'d':d,'value':str(val),'value_float':float(val),'a':[str(x) for x in q]}
    print(r,d,float(val),flush=True)
json.dump(res,open(f'cert_{sys.argv[1]}_{sys.argv[2]}.json','w'))
