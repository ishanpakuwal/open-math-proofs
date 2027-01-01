import sympy as sp
R=sp.Rational
Kh=[[R(-762,10000),0,0],[R(-3361,10000),R(-722,10000),0],[R(-4356,10000),R(-3309,10000),R(-746,10000)]]
Pt=[[R(369,250),R(549,1000),R(313,500)],[R(549,1000),R(233,100),R(1761,1000)],[R(313,500),R(1761,1000),R(97,25)]]
A=sp.Matrix(3,3,lambda i,j: R(3,5) if i==j else R(2,5))
K=sp.Matrix(Kh); P=sp.Matrix(Pt); Ac=A+K; M=sp.eye(3)+R(1,10)*K.T*K
E=P-Ac.T*P*Ac-M
def ldl(S):
    L=sp.eye(3); D=[0]*3
    for j in range(3):
        D[j]=S[j,j]-sum(L[j,k]**2*D[k] for k in range(j))
        for i in range(j+1,3):
            L[i,j]=(S[i,j]-sum(L[i,k]*L[j,k]*D[k] for k in range(j)))/D[j]
    return L,D
def lean(q): 
    q=sp.Rational(q); return f"({q.p}/{q.q}:ℝ)" if q.q!=1 else f"({q.p}:ℝ)"
def sos(S,col):
    L,D=ldl(S); terms=[]
    for i in range(3):
        lin=" + ".join(f"{lean(L[j,i])} * X {j} {col}" for j in range(3) if L[j,i]!=0)
        terms.append(f"{lean(D[i])} * ({lin}) ^ 2")
    return terms, D
def mat(S): return "!![" + "; ".join(", ".join(lean(S[i,j]) for j in range(3)) for i in range(3)) + "]"
out={}
out['K']=mat(K); out['P']=mat(P)
tE=[];tP=[]
for c in range(3):
    t,_=sos(E,c); tE+=t
    t,_=sos(P,c); tP+=t
out['sosE']=" + ".join(tE); out['sosP']=" + ".join(tP)
import json; json.dump(out,open('lean_parts.json','w'))
print(out['K']); print(out['P']); print(len(out['sosE']))
print([float(x) for x in ldl(E)[1]],[float(x) for x in ldl(P)[1]])
