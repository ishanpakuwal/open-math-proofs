import numpy as np, sympy as sp
exec(open('tame.py').read().split("# start: example")[0])
z=np.load('tame3.npy')
def nice(x):
    e=int(np.floor(x)); m=10**(x-e)
    best=min([1,2,3,5,10],key=lambda c: abs(np.log10(c)-np.log10(m)))
    return sp.Integer(best)*sp.Rational(10)**e
vals=[nice(x) for x in z]
zz=np.array([float(sp.log(v,10)) for v in vals]); print(vals); print('rounded',score(zz,True))
_,(lk,lm,_s)=viol(*build(zz)[:3])
print('log kappa, log mu', lk, lm)
