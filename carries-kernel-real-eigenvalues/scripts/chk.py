import sympy as sp
from ev import kern
from pn import P
q,x=sp.symbols('q x')
for b,n in ((3,8),(4,9),(5,12)):
    c=kern(b,n+3)
    K=sp.Matrix(n,n,lambda i,j: c[j-i+1] if j-i+1>=0 else 0)
    cp=sp.Poly(K.charpoly(x).as_expr(),x)
    fac=[(f,m) for f,m in sp.sqf_list(cp)[1]]
    ev=[]
    for f,m in fac: ev+= [round(float(sp.re(r)),7) for r in sp.Poly(f,x).nroots(n=25)]*1 + (['x%d'%m] if m>1 else [])
    p=sp.Poly(sp.cancel(P(b,n).as_expr()/q),q)
    rt=sorted(round(float(1/(1-sp.re(r))),7) for r in p.nroots(n=25))
    print(b,n,[str(f.as_expr()) if sp.Poly(f,x).degree()==1 else '' for f,m in fac],sorted(e for e in ev if not isinstance(e,str))); print('   P:',rt)
