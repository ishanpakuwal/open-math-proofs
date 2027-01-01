# Closed form of the paper's phi_a^GB (eq. 2.3) for n = 12, p = 10, a = 4, in s = sqrt(1 - R^2).
import sympy as sp
t, R, s = sp.symbols('t R s', positive=True)
n, p, a = 12, 10, 4
num = sp.integrate(t**sp.Rational(p-a-2, 2)*(1-t)**sp.Rational(a-2, 2)*(1-R*t)**sp.Rational(n-p-a-1, 2), (t, 0, 1))
den = sp.integrate(t**sp.Rational(p-a-2, 2)*(1-t)**sp.Rational(a-2, 2)*(1-R*t)**sp.Rational(n-p-a+1, 2), (t, 0, 1))
phi = sp.Rational(n-p-1, n-a-1)*num/den
print(sp.factor(sp.simplify(phi.subs(R, 1 - s**2))))
