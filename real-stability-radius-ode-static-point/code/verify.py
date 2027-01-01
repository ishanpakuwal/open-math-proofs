# Exact check (sympy) of the example: static point E* = (1,0), eps = 1.
import sympy as sp
th,lam=sp.symbols('theta lam')
A=sp.Matrix([[0,1,0],[-2,0,-1],[0,0,-1]]); B=sp.Matrix([[0,0],[1,1],[0,1]]); C=sp.Matrix([[1,0,1]])
E=sp.Matrix([sp.cos(th),sp.sin(th)])
M=A+B*E*C
P=sp.expand(M.charpoly(lam).as_expr())
M0=M.subs(th,0); print('M(E*) =',M0.tolist(),' eigenvalues',M0.eigenvals())
# implicit derivatives of the root lam(theta) with lam(0)=i
Pl,Pt=sp.diff(P,lam),sp.diff(P,th)
l1=-Pt/Pl; l2=sp.diff(l1,th)+sp.diff(l1,lam)*l1
sub={th:0,lam:sp.I}
print("lam'(0) =",sp.simplify(l1.subs(sub)),"  lam''(0) =",sp.simplify(l2.subs(sub)))
# static: Re(u v^*) = 0 with u = B^T y, v = C x
x=sp.Matrix([1,sp.I,0]); y=sp.Matrix([1,sp.I,0])   # M0 x = i x, y^* M0 = i y^*
assert sp.simplify(M0*x-sp.I*x)==sp.zeros(3,1) and sp.simplify(y.H*M0-sp.I*y.H)==sp.zeros(1,3)
print('y^* x =',(y.H*x)[0])
u=B.T*y; v=C*x; G=(u*v.H).applyfunc(lambda z: sp.re(sp.expand(z)))
print('Re(u v^*) =',G.tolist())
