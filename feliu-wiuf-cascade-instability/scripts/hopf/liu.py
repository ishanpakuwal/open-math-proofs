import sympy as sp
exec(open('../tamefull.py').read().split("for kap,mu")[0])
c,r,tot=model(R(1,10**4),5)
mu=sp.Symbol('mu',positive=True)
r=dict(r); r['b1E']=r['b1E']*mu; r['a1E']=(r['b1E']+r['c1E'])*c['X1']/(c['E']*c['S0'])
a1E,b1E,c1E,a2E,b2E,c2E=[r[k] for k in 'a1E b1E c1E a2E b2E c2E'.split()]
a1F,b1F,c1F,a2F,b2F,c2F=[r[k] for k in 'a1F b1F c1F a2F b2F c2F'.split()]
u=a1E*c['E'];W=a1E*c['S0']+b1E;p=a2E*c['S1'];q=a2E*c['P0'];rr=a1F*c['F1'];sg=a1F*c['S1']+b1F;t=a2F*c['F2'];ta=a2F*c['P1']+b2F
M=sp.Matrix([[-u-W-c1E,-u,-u,0,-u,0],[0,-p-b2E-c2E,q,-p,0,-p],[c1E,p+b2E+c2E,-rr-q,p,sg,p],[0,c2E,0,-t,0,ta],[0,0,rr,0,-sg-c1F,0],[0,0,0,t,0,-ta-c2F]])
lam=sp.Symbol('lam')
P=sp.Poly((lam*sp.eye(6)-M).det(),lam); a=[sp.expand(x) for x in P.all_coeffs()]  # a0=1..a6
def hur(k):
    H=sp.zeros(k,k)
    for i in range(k):
        for j in range(k):
            idx=2*(j+1)-(i+1)
            H[i,j]=a[idx] if 0<=idx<=6 else 0
    return sp.expand(H.det())
D=[None]+[hur(k) for k in range(1,6)]
d5=sp.Poly(sp.numer(sp.together(D[5])),mu)
print('deg D5',d5.degree(),'coeff signs',[sp.sign(x) for x in d5.all_coeffs()][:12])
rts=[x for x in sp.real_roots(d5) if x>0]
print('positive roots',[sp.N(x,15) for x in rts])
import pickle; pickle.dump((a,D,d5,rts),open('liu.pkl','wb'))
for x0 in rts:
    iv=x0.interval if hasattr(x0,'interval') else None
    vals={k:sp.N(D[k].subs(mu,x0),30) for k in range(1,5)}
    print('root',sp.N(x0,20),'D1..D4',vals,'a_i',[sp.N(ai.subs(mu,x0),10) for ai in a],'dD5/dmu',sp.N(d5.diff(mu).eval(x0) if False else sp.diff(d5.as_expr(),mu).subs(mu,x0),10))
