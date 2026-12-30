import pickle, sympy as sp
out=pickle.load(open('nice3.pkl','rb'))
X=sp.symbols('x0:3')
M=lambda k: sum(x**k for x in X)
Q=sp.expand((M(2)**3-5*M(2)*M(4)+6*M(6))*(M(2)**3-7*M(2)*M(4)+12*M(6)))
sq=[]
for k,B2,L,H in out:
    m=sp.Matrix([sp.prod([X[i]**e[i] for i in range(3)]) for e in L]); w=B2.T*m
    Lm,Dm=H.LDLdecomposition(); g=Lm.T*w
    for i in range(H.shape[0]):
        gi=sp.expand(g[i]); den=sp.ilcm(*[sp.fraction(c)[1] for c in sp.Poly(gi,*X).coeffs()])
        num=sp.igcd(*[sp.fraction(c*den)[0] for c in sp.Poly(gi,*X).coeffs()])
        s=sp.Rational(den,num); sq.append((Dm[i,i]/s**2, sp.expand(gi*s)))
N=sp.ilcm(*[sp.fraction(c)[1] for c,_ in sq])
E=[c*N for c,_ in sq]
assert sp.expand(sum(e*g**2 for e,(c,g) in zip(E,sq))-N*Q)==0 and all(e>0 for e in E)
print("N",N,"E",E)
for e,(c,g) in zip(E,sq): print(e, g)
pickle.dump((N,E,[g for _,g in sq]),open('q3cert.pkl','wb'))
