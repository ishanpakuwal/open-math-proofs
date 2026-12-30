import pickle, sympy as sp, itertools
from collections import defaultdict
n=3; X=sp.symbols('x0:3')
M=lambda k: sum(x**k for x in X)
Q=sp.expand((M(2)**3-5*M(2)*M(4)+6*M(6))*(M(2)**3-7*M(2)*M(4)+12*M(6)))
D=pickle.load(open('sol3.pkl','rb'))
# unknowns: symmetric H entries; round to rationals, then fix linear constraints via least-norm exact correction
vars_=[]; Hsym={}
for k,((B,L),H) in D.items():
    r=B.shape[0+1]
    Hs=sp.zeros(r,r)
    for i in range(r):
        for j in range(i,r):
            v=sp.Symbol('h_%s_%d_%d'%(''.join(map(str,k)),i,j)); vars_.append((v,sp.Rational(round(H[i,j]*10**6),10**6)))
            Hs[i,j]=Hs[j,i]=v
    Hsym[k]=(B,L,Hs)
mvec=lambda L: sp.Matrix([sp.prod([X[i]**e[i] for i in range(n)]) for e in L])
tot=0
for k,(B,L,Hs) in Hsym.items():
    m=mvec(L); w=B.T*m; tot+= (w.T*Hs*w)[0]
eqs=sp.Poly(sp.expand(tot-Q),*X).coeffs()
V=[v for v,_ in vars_]; x0=sp.Matrix([c for _,c in vars_])
A,b=sp.linear_eq_to_matrix(eqs,V)
res=A*x0-b
# min-norm correction: delta = A^T (A A^T)^+ (-res); use pinv via solving on row space
AAt=A*A.T
# use least squares exact
delta=A.T*(AAt.pinv()*(-res))
x1=x0+delta
assert all(e==0 for e in (A*x1-b)), "not exact"
sub=dict(zip(V,x1))
ok=True; Gram={}
for k,(B,L,Hs) in Hsym.items():
    H1=Hs.subs(sub); ev=[float(e) for e in H1.evalf().eigenvals(multiple=True)] if False else None
    # exact PSD check via leading principal minors (positive definite)
    pd=all(H1[:i,:i].det()>0 for i in range(1,H1.shape[0]+1))
    print(k,H1.shape,pd); ok&=pd; Gram[k]=(B,L,H1)
tot=0
for k,(B,L,H1) in Gram.items():
    w=B.T*mvec(L); tot+=(w.T*H1*w)[0]
print("identity exact:",sp.expand(tot-Q)==0, "all PD:",ok)
pickle.dump(Gram,open('gram3_exact.pkl','wb'))
