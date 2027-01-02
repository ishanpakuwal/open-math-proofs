# Shomberg Conj 4.1, n = 2, r = 1, origin case: Cauchy–Kovalevskaya solution with data u(x,0) = 2x^2, u_y(x,0) = 0.
# u_yy = (K (1+u_x^2+u_y^2)^2 + u_xy^2) / u_xx,  K = -4/(1+4(x^2+y^2))^2.  Compute a_j(x) = d^j u/dy^j (x,0).
import sympy as sp
x,y=sp.symbols('x y')
K=-4/(1+4*(x**2+y**2))**2
J=5
a=[2*x**2, sp.Integer(0)]
for j in range(2,J+1):
    u=sum(a[i]*y**i/sp.factorial(i) for i in range(j))+sp.Symbol('A')*y**j/sp.factorial(j)
    # solve for a_j from the (j-2)-th y-derivative of the PDE at y=0
    E=sp.diff(u,x,2)*sp.diff(u,y,2)-sp.diff(u,x,y)**2-K*(1+sp.diff(u,x)**2+sp.diff(u,y)**2)**2
    Ej=sp.simplify(sp.diff(E,y,j-2).subs(y,0))
    sol=sp.solve(Ej,sp.Symbol('A'))
    assert len(sol)==1
    a.append(sp.simplify(sol[0]))
    print('a_%d ='%j, a[-1])
u=sum(a[i]*y**i/sp.factorial(i) for i in range(J+1))
E=sp.diff(u,x,2)*sp.diff(u,y,2)-sp.diff(u,x,y)**2-K*(1+sp.diff(u,x)**2+sp.diff(u,y)**2)**2
print('residual order check (should vanish to y^%d):'%(J-2), [sp.simplify(sp.diff(E,y,k).subs(y,0)) for k in range(J-1)])
lap=sp.diff(u,x,2)+sp.diff(u,y,2)
print('Laplacian at 0:', sp.simplify(lap.subs({x:0,y:0})))
