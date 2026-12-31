import sympy as sp, mpmath as mp, pickle
mp.mp.dps=int(__import__("sys").argv[1]) if len(__import__("sys").argv)>1 else 50
exec(open('../tamefull.py').read().split("for kap,mu")[0])
c,r,tot=model(R(1,10**4),5)
a_,D,d5,rts=pickle.load(open('liu.pkl','rb'))
musym=sp.Symbol('mu',positive=True)
lo,hi=sp.Rational(1155119,10000),sp.Rational(1155120,10000)
for _ in range(170):
    m=(lo+hi)/2
    if d5.eval(m)<0: lo=m
    else: hi=m
mu0=lo; print("mu0",sp.N(mu0,30))
r=dict(r); r['b1E']=r['b1E']*mu0; r['a1E']=(r['b1E']+r['c1E'])*c['X1']/(c['E']*c['S0'])
E,F1,F2,S0,P0,X1,X2,S1,P1,Y1,Y2=sp.symbols('E F1 F2 S0 P0 X1 X2 S1 P1 Y1 Y2')
k=r
v=[k['a1E']*S0*E,k['b1E']*X1,k['c1E']*X1,k['a2E']*P0*S1,k['b2E']*X2,k['c2E']*X2,
   k['a1F']*S1*F1,k['b1F']*Y1,k['c1F']*Y1,k['a2F']*P1*F2,k['b2F']*Y2,k['c2F']*Y2]
dX1=v[0]-v[1]-v[2]; dX2=v[3]-v[4]-v[5]; dS1=v[2]-v[3]+v[4]+v[5]-v[6]+v[7]; dP1=v[5]-v[9]+v[10]
dY1=v[6]-v[7]-v[8]; dY2=v[9]-v[10]-v[11]
# conservation: E+X1, F1+Y1, F2+Y2, S0+S1+X1+X2+Y1, P0+P1+X2+Y2
z=sp.symbols('z0:6'); keep=[X1,X2,S1,P1,Y1,Y2]
sub={kk:c[str(kk)]+zz for kk,zz in zip(keep,z)}
sub[E]=tot['E']-sub[X1]; sub[F1]=tot['F1']-sub[Y1]; sub[F2]=tot['F2']-sub[Y2]
sub[S0]=tot['S']-sub[S1]-sub[X1]-sub[X2]-sub[Y1]; sub[P0]=tot['P']-sub[P1]-sub[X2]-sub[Y2]
G=[sp.expand(e.subs(sub)) for e in [dX1,dX2,dS1,dP1,dY1,dY2]]
print('G(0)=',[sp.N(g.subs({zz:0 for zz in z}),5) for g in G])
A=mp.matrix([[mp.mpf(sp.N(sp.diff(g,zi).subs({zz:0 for zz in z}),50)) for zi in z] for g in G])
H=[[[mp.mpf(sp.N(sp.diff(g,zi,zj),50)) for zj in z] for zi in z] for g in G]
def Bf(x,y): return mp.matrix([sum(H[i][a][b]*x[a]*y[b] for a in range(6) for b in range(6)) for i in range(6)])
ev,vr=mp.eig(A); ev=list(ev)
i0=max(range(6),key=lambda i: mp.im(ev[i]) if abs(mp.re(ev[i]))<1e-20 else -1)
print('eigs',[mp.nstr(e,8) for e in ev])
w=mp.im(ev[i0]); q=vr[:,i0]
evl,vl=mp.eig(A.T); j0=min(range(6),key=lambda j: abs(evl[j]-mp.conj(ev[i0])))
p=vl[:,j0]; q=q/mp.norm(q); p=p/mp.conj(sum(mp.conj(p[i])*q[i] for i in range(6)))
dot=lambda x,y: sum(mp.conj(x[i])*y[i] for i in range(6))
qb=mp.matrix([mp.conj(x) for x in q])
t1=mp.lu_solve(A,Bf(q,qb)); t2=mp.lu_solve(2j*w*mp.eye(6)-A,Bf(q,q))
l1=mp.re(-2*dot(p,Bf(q,t1))+dot(p,Bf(qb,t2)))/(2*w)
print('omega',mp.nstr(w,10),'l1',mp.nstr(l1,10), 'check <p,q>',mp.nstr(dot(p,q),5))
# scale-free: l1 * |q|... report also relative
