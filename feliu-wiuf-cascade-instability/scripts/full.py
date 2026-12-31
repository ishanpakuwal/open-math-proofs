import sympy as sp
R=sp.Rational
sp_names='E F1 F2 S0 P0 X1 X2 S1 P1 Y1 Y2'.split()
k=dict(a1E=R(1,10**9),b1E=R(1,10**6),c1E=R(1,1000),a2E=1,b2E=R(1,10),c2E=1,
       a1F=R(1,10**6),b1F=R(1,10**6),c1F=R(1,1000),a2F=1,b2F=R(1,10**6),c2F=R(1,10**6))
c=dict(E=10**6,S0=1000,X1=R(10**6,1001),Y1=R(10**6,1001),S1=1,F1=10**6,P0=10**5,X2=R(10**6,11),P1=R(2*10**6,11),F2=1,Y2=R(10**12,11))
x=sp.symbols(sp_names); X=dict(zip(sp_names,x))
Rx=[('S0 E','X1','a1E'),('X1','S0 E','b1E'),('X1','S1 E','c1E'),
    ('P0 S1','X2','a2E'),('X2','P0 S1','b2E'),('X2','P1 S1','c2E'),
    ('S1 F1','Y1','a1F'),('Y1','S1 F1','b1F'),('Y1','S0 F1','c1F'),
    ('P1 F2','Y2','a2F'),('Y2','P1 F2','b2F'),('Y2','P0 F2','c2F')]
f=[0]*11; N=sp.zeros(11,12)
for j,(l,r,kk) in enumerate(Rx):
    rate=k[kk]*sp.Mul(*[X[s] for s in l.split()])
    for s in l.split(): f[sp_names.index(s)]-=rate; N[sp_names.index(s),j]-=1
    for s in r.split(): f[sp_names.index(s)]+=rate; N[sp_names.index(s),j]+=1
sub={X[n]:c[n] for n in sp_names}
print('steady state residuals', [sp.simplify(fi.subs(sub)) for fi in f])
Jf=sp.Matrix(11,11,lambda i,j: sp.diff(f[i],x[j])).subs(sub)
# basis of stoichiometric subspace: columnspace of N
B=sp.Matrix.hstack(*N.columnspace()); print('rank',B.shape)
# J restricted: Jf*B = B*M  -> M = pinv solve
M=(B.T*B).inv()*B.T*Jf*B
assert sp.simplify(Jf*B-B*M)==sp.zeros(11,B.shape[1])
lam=sp.symbols('lam'); a=sp.Poly(M.charpoly(lam).as_expr(),lam).all_coeffs()
print('coeffs positive', all(ai>0 for ai in a))
H=sp.Matrix(5,5,lambda i,j: a[2*(j+1)-(i+1)] if 0<=2*(j+1)-(i+1)<=6 else 0)
print('Delta5 sign', sp.sign(H.det()), 'Delta3>0', H[:3,:3].det()>0)
print('eigs', [complex(z) for z in sp.Poly(a,lam).nroots(n=50)])
print('totals', dict(E=c['E']+c['X1'], F1=c['F1']+c['Y1'], F2=c['F2']+c['Y2'], S=c['S0']+c['S1']+c['X1']+c['X2']+c['Y1'], P=c['P0']+c['P1']+c['X2']+c['Y2']))
