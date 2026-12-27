import sympy as sp
x,s,z=sp.symbols('x s z')
F=[sp.Integer(1)]
for a in range(1,26):
    F.append(sp.expand(sp.integrate(F[a-1].subs(x,z),(z,1-x,1))))
import numpy as np
bad=[]
for a in range(1,13):
    for b in range(a,13):
        if a+b>25: continue
        D=sp.expand(F[a]*F[b]-F[a+b])
        T=sp.Poly(sp.expand(sp.integrate(D,(x,s,1))),s)
        f=sp.lambdify(s,T.as_expr(),'numpy')
        g=np.linspace(0,1,2001); v=f(g)
        m=v[1:-1].min()
        # exact: count roots in (0,1)
        r=[rt for rt in sp.Poly(T.as_expr(),s).real_roots() if 0<rt<1]
        if m< -1e-15 or r: bad.append((a,b,m,[float(t) for t in r]))
print("bad",bad[:20], len(bad))
