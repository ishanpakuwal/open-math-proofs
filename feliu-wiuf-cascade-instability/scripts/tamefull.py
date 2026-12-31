import sympy as sp, itertools
R=sp.Rational
conc0=dict(E=10**6,F1=2*10**7,F2=1,S0=5000,P0=10**7,S1=1,P1=10**7,X1=5000,X2=10**6)
r0=dict(b1E=R(1,2*10**6),b2E=R(1,500),b1F=R(1,2*10**6),b2F=R(1,10**6),c1E=R(1,10**4),c2E=1,c1F=R(1,10**4),c2F=R(1,2))
def model(kap,mu):
    c={n:sp.nsimplify(v)*kap for n,v in conc0.items()}
    r={n:v*mu for n,v in r0.items()}
    c['Y1']=r['c1E']*c['X1']/r['c1F']; c['Y2']=r['c2E']*c['X2']/r['c2F']
    r['a1E']=(r['b1E']+r['c1E'])*c['X1']/(c['E']*c['S0']); r['a2E']=(r['b2E']+r['c2E'])*c['X2']/(c['S1']*c['P0'])
    r['a1F']=(r['b1F']+r['c1F'])*c['Y1']/(c['F1']*c['S1']); r['a2F']=(r['b2F']+r['c2F'])*c['Y2']/(c['F2']*c['P1'])
    tot=dict(E=c['E']+c['X1'],F1=c['F1']+c['Y1'],F2=c['F2']+c['Y2'],S=c['S0']+c['S1']+c['X1']+c['X2']+c['Y1'],P=c['P0']+c['P1']+c['X2']+c['Y2'])
    return c,r,tot
for kap,mu in itertools.product([R(1,10**4),R(2,10**4),R(1,5000)],[1,2,R(1,1),5]):
    c,r,tot=model(kap,mu)
    vals=list(r.values())+list(tot.values())
    ok=all(R(1,10**6)<=v<=10**4 for v in vals)
    print(kap,mu,ok, float(min(vals)), float(max(vals)))
c,r,tot=model(R(1,10**4),5)
print('rates',{k:str(v) for k,v in r.items()}); print('conc',{k:str(v) for k,v in c.items()}); print('totals',{k:str(v) for k,v in tot.items()})
src=open('full.py').read()
src=src.split("x=sp.symbols")[1]
k={'a1E':r['a1E'],'b1E':r['b1E'],'c1E':r['c1E'],'a2E':r['a2E'],'b2E':r['b2E'],'c2E':r['c2E'],
   'a1F':r['a1F'],'b1F':r['b1F'],'c1F':r['c1F'],'a2F':r['a2F'],'b2F':r['b2F'],'c2F':r['c2F']}
sp_names='E F1 F2 S0 P0 X1 X2 S1 P1 Y1 Y2'.split()
exec("x=sp.symbols"+src.split("print('totals'")[0])
