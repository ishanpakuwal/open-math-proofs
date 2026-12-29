exec(open(__import__('os').path.join(__import__('os').path.dirname(__file__),'check.py')).read().split("import sympy")[0].replace("print(","(lambda *a,**k:None)("))
import sympy as sp
from math import factorial
x=sp.symbols('n')
for L in range(1,23):
  pts=[(n,sp.Rational(K[L][n]*factorial(L),4**((L-1)//2)*cat((n-1)//2))) for n in range(1,NM+1) if (L+n)%2==1]
  P=sp.expand(sp.interpolate(pts[:L+1],x))
  ok=all(P.subs(x,a)==b for a,b in pts)
  co=sp.Poly(P,x).all_coeffs()
  print(L,ok,len(pts),sp.Poly(P,x).degree(),co[0],all(cf.is_integer for cf in co))
