import pickle, sympy as sp
Gram=pickle.load(open('gram3_exact.pkl','rb'))
X=sp.symbols('x0:3')
out=[]
for k,(B,L,H) in Gram.items():
    m=sp.Matrix([sp.prod([X[i]**e[i] for i in range(3)]) for e in L])
    w=B.T*m
    Lm,D,_=H.LDLdecomposition(hermitian=True) if False else (None,None,None)
    Lm,Dm=H.LDLdecomposition()
    g=Lm.T*w
    for i in range(H.shape[0]): out.append((Dm[i,i],sp.expand(g[i])))
M=lambda k: sum(x**k for x in X)
Q=sp.expand((M(2)**3-5*M(2)*M(4)+6*M(6))*(M(2)**3-7*M(2)*M(4)+12*M(6)))
print(all(c>0 for c,_ in out), sp.expand(sum(c*g**2 for c,g in out)-Q)==0, len(out))
with open('q3_sos.txt','w') as f:
    for c,g in out: f.write(f"{c} * ({g})**2\n")
print(max(len(str(c)) for c,_ in out))
