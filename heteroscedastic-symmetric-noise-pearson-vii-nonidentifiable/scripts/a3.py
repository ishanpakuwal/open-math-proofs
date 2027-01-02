import sympy as sp
x=sp.symbols('x',real=True)
c=1+x+x**2; B=1+2*x**2; nu=2
L=sp.together((sp.diff(c,x)/c-sp.diff(B,x)/B)/2)        # sigma'/sigma
g=sp.factor(L**3*(B/c)*c**(-nu))                           # p_x*Cp^3 up to 1/Z
print('integrand a3:',g)
v=sp.integrate(g,(x,-sp.oo,sp.oo)); print('a3 integral =',sp.nsimplify(sp.simplify(v)),' ~',sp.N(v,25))
