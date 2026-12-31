import numpy as np, mpmath as mp
from scipy.optimize import minimize, linprog
mp.mp.dps=30
# z: log10 of E,F1,F2,S0,P0,X1?.. we use concentrations E,F1,F2,S0,P0,S1,P1 and rates b1E,b2E,b1F,b2F,c1E,c2E, plus X1,X2 (Y's determined)
def build(z):
    E,F1,F2,S0,P0,S1,P1,X1,X2,b1E,b2E,b1F,b2F,c1E,c2E,c1F,c2F=10.0**z
    Y1=c1E*X1/c1F; Y2=c2E*X2/c2F
    a1E=(b1E+c1E)*X1/(E*S0); a2E=(b2E+c2E)*X2/(S1*P0)
    a1F=(b1F+c1F)*Y1/(F1*S1); a2F=(b2F+c2F)*Y2/(F2*P1)
    bi=np.array([a1E,a2E,a1F,a2F]); mono=np.array([b1E,c1E,b2E,c2E,b1F,c1F,b2F,c2F])
    tot=np.array([E+X1,F1+Y1,F2+Y2,S0+S1+X1+X2+Y1,P0+P1+X2+Y2])
    u=a1E*E; W=a1E*S0+b1E; p=a2E*S1; q=a2E*P0; r=a1F*F1; sg=a1F*S1+b1F; t=a2F*F2; ta=a2F*P1+b2F
    k2=b2E+c2E
    M=[[-u-W-c1E,-u,-u,0,-u,0],[0,-p-k2,q,-p,0,-p],[c1E,p+k2,-r-q,p,sg,p],[0,c2E,0,-t,0,ta],[0,0,r,0,-sg-c1F,0],[0,0,0,t,0,-ta-c2F]]
    return bi,mono,tot,M
def viol(bi,mono,tot):
    # vars lk (log10 kappa), lm (log10 mu); minimize slack s
    A=[];b=[]
    for x in np.log10(bi): A+= [[-1,1,-1],[1,-1,-1]]; b+=[4-x, x+6]
    for x in np.log10(mono): A+= [[0,1,-1],[0,-1,-1]]; b+=[4-x, x+6]
    for x in np.log10(tot): A+= [[1,0,-1],[-1,0,-1]]; b+=[4-x, x+6]
    r=linprog([0,0,1],A_ub=A,b_ub=b,bounds=[(None,None),(None,None),(0,None)],method='highs')
    return r.fun, r.x
def score(z,ret=False):
    bi,mono,tot,M=build(z)
    ev=mp.eig(mp.matrix(M))[0]
    s=max(float(e.real/abs(e)) for e in ev)
    v,_=viol(bi,mono,tot)
    if ret: return s,v
    return -(s) + 0.01*v
# start: example
z0=np.log10([1e6,1e6,1,1e3,1e5,1,2e6/11,1e6/1001,1e6/11, 1e-6,0.1,1e-6,1e-6,1e-3,1,1e-3,1e-6])
print(score(z0,True))
best=(score(z0),z0)
rng=np.random.default_rng(0)
for pen in [0.01,0.03,0.1,0.3,1.0]:
    def obj(z): 
        s,v=score(z,True); return -s+pen*v
    for rep in range(3):
        r=minimize(obj,best[1]+rng.normal(0,0.05,17),method='Nelder-Mead',options={'maxiter':4000,'xatol':1e-5,'fatol':1e-12})
        s,v=score(r.x,True)
        print(pen,rep,round(s,6),round(v,3),flush=True)
        if v<1e-9 and s>0: np.save('tame_best.npy',r.x); print('FEASIBLE UNSTABLE',np.round(r.x,3))
        best=(r.fun,r.x)
