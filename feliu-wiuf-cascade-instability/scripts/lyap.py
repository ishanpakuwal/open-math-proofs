import sympy as sp, pickle
exec(open('full.py').read().split("lam=sp.symbols")[0].replace("print(","(lambda *a,**k:None)("))
# selection L of kept coords X1,X2,S1,P1,Y1,Y2
keep=['X1','X2','S1','P1','Y1','Y2']
Lm=sp.zeros(6,11)
for i,n in enumerate(keep): Lm[i,sp_names.index(n)]=1
# conservation W (5x11)
W=sp.Matrix(N.T.nullspace()).reshape(len(N.T.nullspace()),11) if False else sp.Matrix.vstack(*[v.T for v in N.T.nullspace()])
print('W rows',W.shape)
assert W*Jf==sp.zeros(5,11)
# B: 11x6 with W B=0, L B=I : solve
Bm=sp.zeros(11,6)
for i,n in enumerate(keep): Bm[sp_names.index(n),i]=1
elim=[n for n in sp_names if n not in keep]
Ei=[sp_names.index(n) for n in elim]; Ki=[sp_names.index(n) for n in keep]
WE=W[:,Ei]; WK=W[:,Ki]
T=-WE.inv()*WK
for a,i in enumerate(Ei):
    for j in range(6): Bm[i,j]=T[a,j]
assert W*Bm==sp.zeros(5,6) and Lm*Bm==sp.eye(6)
M=Lm*Jf*Bm
print(M)
Ps=sp.Matrix(6,6,lambda i,j: sp.Symbol('p%d%d'%(min(i,j),max(i,j))))
eqs=list(M.T*Ps+Ps*M-sp.eye(6))
sol=sp.solve(eqs,list(set(Ps)),dict=True)[0]
P=Ps.subs(sol)
print('P eigen signs', [sp.sign(e) for e in []])
import mpmath
print([float(x) for x in sp.Matrix(P).evalf(30).eigenvals(multiple=True)] if False else '')
Pn=sp.matrix2numpy(P.evalf(40),dtype=float)
import numpy as np
print(np.linalg.eigvalsh(Pn))
pickle.dump((Jf,W,Bm,Lm,M,P,c,k),open('lyap.pkl','wb'))
print('max denom digits', max(len(str(sp.fraction(x)[1])) for x in P), max(len(str(sp.fraction(x)[0])) for x in P))
