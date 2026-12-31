# n-layer one-site cascade, Example A for layers 1-2, extra layers with substrate totals eta
import mpmath as mp, sympy as sp, sys
mp.mp.dps=60
R=sp.Rational
exec(open('tamefull.py').read().split("for kap,mu")[0])
c2,r2,tot2=model(R(1,10**4),5)
def build(n):
    sp_=['E']+[f'{s}{i}' for i in range(1,n+1) for s in ('S0_','S1_','X','Y','F')]
    idx={s:i for i,s in enumerate(sp_)}
    reac=[]
    for i in range(1,n+1):
        K='E' if i==1 else f'S1_{i-1}'
        reac+= [((f'S0_{i}',K),(f'X{i}',)),((f'X{i}',),(f'S0_{i}',K)),((f'X{i}',),(f'S1_{i}',K)),
                ((f'S1_{i}',f'F{i}'),(f'Y{i}',)),((f'Y{i}',),(f'S1_{i}',f'F{i}')),((f'Y{i}',),(f'S0_{i}',f'F{i}'))]
    N=sp.zeros(len(sp_),len(reac))
    for j,(l,r) in enumerate(reac):
        for s in l: N[idx[s],j]-=1
        for s in r: N[idx[s],j]+=1
    return sp_,idx,reac,N
def rates(n,extra):
    k=[]
    L=[('a1E','b1E','c1E','a1F','b1F','c1F'),('a2E','b2E','c2E','a2F','b2F','c2F')]
    for i in range(n):
        if i<2: a,b,c,aF,bF,cF=[r2[x] for x in L[i]]
        else: a,b,c,aF,bF,cF=extra
        k+=[a,b,c,aF,bF,cF]
    return k
def run(n,etas,extra=(1,1,1,1,1,1),Fbar=1):
    sp_,idx,reac,N=build(n); k=rates(n,extra)
    x=sp.symbols('x0:%d'%len(sp_))
    v=[]
    for j,(l,r) in enumerate(reac):
        t=k[j]
        for s in l: t*=x[idx[s]]
        v.append(t)
    f=N*sp.Matrix(v)
    W=N.T.nullspace(); W=sp.Matrix.hstack(*W).T   # conservation
    # initial guess: layers 1-2 at Example A steady state; extra layers tiny
    m={'E':c2['E'],'S0_1':c2['S0'],'S1_1':c2['S1'],'X1':c2['X1'],'Y1':c2['Y1'],'F1':c2['F1'],
       'S0_2':c2['P0'],'S1_2':c2['P1'],'X2':c2['X2'],'Y2':c2['Y2'],'F2':c2['F2']}
    x0=[mp.mpf(sp.N(m.get(s,0),60)) for s in sp_]
    for i in range(3,n+1):
        e=etas[i-3]; x0[idx[f'S0_{i}']]=e/2; x0[idx[f'S1_{i}']]=e/2; x0[idx[f'F{i}']]=Fbar
    T=[sum(W[r,j]*x0[j] for j in range(len(sp_))) for r in range(W.rows)]
    F=sp.lambdify(x,list(f)+[sum(W[r,j]*x[j] for j in range(len(sp_)))-sp.Symbol('T%d'%r) for r in range(W.rows)],'mpmath')
    J=sp.lambdify(x,f.jacobian(x),'mpmath')
    Ts=[sp.Symbol('T%d'%r) for r in range(W.rows)]
    G=sp.Matrix(list(f)+[sum(W[r,j]*x[j] for j in range(len(sp_)))-Ts[r] for r in range(W.rows)])
    Gf=sp.lambdify(list(x)+Ts,list(G),'mpmath'); GJ=sp.lambdify(list(x)+Ts,G.jacobian(x),'mpmath')
    xs=mp.matrix(x0)
    for it in range(60):
        g=mp.matrix(Gf(*(list(xs)+T))); A=mp.matrix(GJ(*(list(xs)+T)))
        dx=mp.lu_solve(A.T*A, A.T*g); xs-=dx
        if mp.norm(dx)<mp.mpf(10)**-40: break
    res=mp.norm(mp.matrix(Gf(*(list(xs)+T))))
    # Jacobian on stoich subspace
    B=sp.Matrix.hstack(*N.columnspace())
    Bm=mp.matrix(B.tolist()); Jm=mp.matrix(J(*xs))
    Bp=mp.inverse(Bm.T*Bm)*Bm.T
    Mr=Bp*Jm*Bm
    ev=sorted(mp.eig(Mr)[0],key=lambda z:-mp.re(z))
    return min(xs), res, ev[:3], Mr.rows
for n,etas in [(2,[]),(3,[mp.mpf('1e-3')]),(3,[mp.mpf('1e-1')]),(4,[mp.mpf('1e-3'),mp.mpf('1e-3')]),(5,[mp.mpf('1e-3')]*3)]:
    mn,res,ev,d=run(n,etas)
    print(n,[mp.nstr(e,3) for e in etas],'minconc',mp.nstr(mn,4),'res',mp.nstr(res,3),'dim',d,'top eigs',[mp.nstr(z,6) for z in ev],flush=True)
