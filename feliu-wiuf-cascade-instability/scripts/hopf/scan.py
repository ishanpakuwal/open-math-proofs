import numpy as np
exec(open('../tamefull.py').read().split("for kap,mu")[0])
c,r,tot=model(R(1,10**4),5)
c={k:float(v) for k,v in c.items()}; r0={k:float(v) for k,v in r.items()}
def M_of(r):
    a1E,b1E,c1E,a2E,b2E,c2E=[r[k] for k in 'a1E b1E c1E a2E b2E c2E'.split()]
    a1F,b1F,c1F,a2F,b2F,c2F=[r[k] for k in 'a1F b1F c1F a2F b2F c2F'.split()]
    u=a1E*c['E'];W=a1E*c['S0']+b1E;p=a2E*c['S1'];q=a2E*c['P0'];rr=a1F*c['F1'];sg=a1F*c['S1']+b1F;t=a2F*c['F2'];ta=a2F*c['P1']+b2F
    return np.array([[-u-W-c1E,-u,-u,0,-u,0],[0,-p-b2E-c2E,q,-p,0,-p],[c1E,p+b2E+c2E,-rr-q,p,sg,p],[0,c2E,0,-t,0,ta],[0,0,rr,0,-sg-c1F,0],[0,0,0,t,0,-ta-c2F]])
def fam(name,mu):
    r=dict(r0)
    if name in ('b1E','b2E','b1F','b2F'):
        r[name]*=mu
        # recompute a's
        L=name[1]; X={'1E':('X1','E','S0'),'2E':('X2','S1','P0'),'1F':('Y1','F1','S1'),'2F':('Y2','F2','P1')}[name[1:]]
        cx=c['c'+name[1:]] if False else r['c'+name[1:]]
        r['a'+name[1:]]=(r[name]+cx)*c[X[0]]/(c[X[1]]*c[X[2]])
    return r
for name in ['b1E','b2E','b1F','b2F']:
    out=[]
    for mu in np.logspace(-3,3,25):
        ev=np.linalg.eigvals(M_of(fam(name,mu))); out.append((round(np.log10(mu),2), max(ev.real)>0))
    print(name, [m for m,u in out if u])
