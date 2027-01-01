import sympy as sp, sys
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from d0 import phi as phinum
from mpmath import mpf
R,s=sp.symbols('R s',positive=True)
phi=(-R**2*sp.sqrt(1-R)-8*R*sp.sqrt(1-R)+20*R+24*sp.sqrt(1-R)-24)/(3*R**3*sp.sqrt(1-R)+5*R**2*sp.sqrt(1-R)+16*R*sp.sqrt(1-R)-28*R-24*sp.sqrt(1-R)+24)
print("check vs quad:",float(phi.subs(R,sp.Rational(1,2))),float(phinum(mpf(4),mpf(12),mpf(10),mpf(0.5))))
ps=sp.factor(sp.simplify(phi.subs(R,1-s**2)))
print("phi(s) =",ps)
num,den=sp.fraction(sp.together(ps))
print("num",sp.factor(num)); print("den",sp.factor(den))
