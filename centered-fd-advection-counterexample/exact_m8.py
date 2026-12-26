"""Exact (sympy) check for the averaged scheme, m = 8, using the reduction M_{1,m} = -(2/(m*theta)) F(a), a = theta*nu,
F(a) = sum_{j=1}^{k-1} (a psi_j sin x_j - cos x_j)/(1 + a^2 psi_j^2), x_j = pi j/k, k = m/2 (valid for every odd symbol psi;
the reduction is checked numerically against (54) in verify.py). psi(x) = (sin x + sin 2x)/3."""
import sympy as sp
a=sp.symbols('a',positive=True); k=4
xs=[sp.pi*j/k for j in range(1,k)]
psi=lambda x:(sp.sin(x)+sp.sin(2*x))/3
F=sum((a*psi(x)*sp.sin(x)-sp.cos(x))/(1+a**2*psi(x)**2) for x in xs)
F=sp.nsimplify(sp.simplify(F))
v=sp.nsimplify(F.subs(a,57))
print("F(57) =",sp.radsimp(sp.simplify(v)),"=",sp.N(v,30))
num=sp.factor(sp.together(F))
print("F(a) =",num)
print("M_{1,8} = -(2/(8 theta)) F(57) > 0 since F(57) < 0:", sp.N(v)<0)
