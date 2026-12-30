import pickle, sympy as sp, itertools
D=pickle.load(open('sol3.pkl','rb'))
n=3; X=sp.symbols('x0:3')
M=lambda k: sum(x**k for x in X)
Q=sp.expand((M(2)**3-5*M(2)*M(4)+6*M(6))*(M(2)**3-7*M(2)*M(4)+12*M(6)))
V=[];vals=[];Hs={}
mvec=lambda L: sp.Matrix([sp.prod([X[i]**e[i] for i in range(n)]) for e in L])
tot=0
for k,((B,L),H) in D.items():
    # nicer basis: rref of B^T so basis polys have small integer coeffs
    Bt=B.T.rref()[0]; Bt=Bt*sp.ilcm(*[sp.fraction(x)[1] for x in Bt]) ; B2=Bt.T
    r=B2.shape[1]; Hm=sp.zeros(r,r)
    for i in range(r):
        for j in range(i,r):
            v=sp.Symbol(f'h{len(V)}'); V.append(v); Hm[i,j]=Hm[j,i]=v
    Hs[k]=(B2,L,Hm); w=B2.T*mvec(L); tot+=(w.T*Hm*w)[0]
eqs=sp.Poly(sp.expand(tot-Q),*X).coeffs()
A,b=sp.linear_eq_to_matrix(eqs,V)
sol=sp.linsolve((A,b),V); sol=list(sol)[0]
free=sorted(set().union(*[s.free_symbols for s in sol]),key=str)
print("free",len(free))
# numerical target: least squares fit of free vars to a numerically PD point -> use SDP on free vars
import cvxpy as cp, numpy as np
fv=cp.Variable(len(free)); t=cp.Variable(); cons=[]
sub=lambda e: sum(float(e.coeff(f))*fv[i] for i,f in enumerate(free))+float(e.subs({f:0 for f in free}))
idx={v:i for i,v in enumerate(V)}
for k,(B2,L,Hm) in Hs.items():
    r=Hm.shape[0]
    Mx=cp.bmat([[sub(sp.sympify(sol[idx[Hm[i,j]]])) for j in range(r)] for i in range(r)])
    cons.append(Mx-t*np.eye(r)>>0)
cp.Problem(cp.Maximize(t),cons+[cp.abs(fv)<=1e4]).solve(solver='CLARABEL'); print("t",t.value)
for den in [1,2,4,10,20,100]:
    fr={f:sp.Rational(round(fv.value[i]*den),den) for i,f in enumerate(free)}
    ok=True; out=[]
    for k,(B2,L,Hm) in Hs.items():
        H1=Hm.subs({v:sp.sympify(sol[idx[v]]).subs(fr) for v in V})
        if not all(H1[:i,:i].det()>0 for i in range(1,H1.shape[0]+1)): ok=False;break
        out.append((k,B2,L,H1))
    print(den,ok)
    if ok:
        pickle.dump(out,open('nice3.pkl','wb')); 
        for k,B2,L,H1 in out: print(k,B2.T, H1)
        break
