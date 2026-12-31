import sympy as sp, networkx as nx, itertools, random
E1=[(0,1),(1,4),(1,5),(2,3),(2,4),(2,5),(4,5)]; E2=[(0,1),(0,2),(0,3),(0,4),(0,5),(2,3),(4,5)]
def A(E):
    M=sp.zeros(6,6)
    for a,b in E: M[a,b]=M[b,a]=1
    return M
A1,A2=A(E1),A(E2)
ps=sp.symbols('p0:36'); P=sp.Matrix(6,6,ps); j=sp.ones(6,1)
eqs=list(A1*P-P*A2)+list(P.T*j-j)
sol=sp.solve(eqs,ps,dict=True)[0]
Pg=P.subs(sol); free=sorted(Pg.free_symbols,key=str); print('free',len(free))
random.seed(1)
for t in range(200):
    vals={f:random.randint(-2,2) for f in free}
    Pn=Pg.subs(vals)
    if Pn.det()!=0:
        print(Pn, Pn.det()); print(Pn.inv()); break
best=None
import itertools
for vals in itertools.product(range(-3,4),repeat=len(free)):
    Pn=Pg.subs(dict(zip(free,vals)))
    if all(x.is_integer for x in Pn):
        d=Pn.det()
        if d!=0 and (best is None or abs(d)<abs(best[0])):
            best=(d,Pn); print(d,Pn.tolist(),flush=True)
            if abs(d)==1: break
