import numpy as np, sympy as sp
from fractions import Fraction as Fr
from scipy.linalg import solve_discrete_lyapunov as dlyap
A=np.array([[.6,.4,.4],[.4,.6,.4],[.4,.4,.6]])
Kh=np.array([[-0.0762,0,0],[-0.3361,-0.0722,0],[-0.4356,-0.3309,-0.0746]])
Acl=A+Kh; M=np.eye(3)+0.1*Kh.T@Kh
P=dlyap(Acl.T,M); P2=dlyap(Acl.T,np.eye(3))
Pt=np.round((P+0.02*P2)*1000)/1000
print(Pt, np.trace(Pt), np.trace(P))
S=lambda x: sp.Rational(str(x))
As=sp.Matrix(3,3,lambda i,j: [sp.Rational(3,5),sp.Rational(2,5)][0 if i==j else 1])
Ks=sp.Matrix(3,3,lambda i,j:S(Kh[i,j]))
Ps=sp.Matrix(3,3,lambda i,j:S(Pt[i,j]))
Ac=As+Ks; Ms=sp.eye(3)+sp.Rational(1,10)*Ks.T*Ks
E=Ps-Ac.T*Ps*Ac-Ms
def ldl(S):
    S=sp.Matrix(S); n=3; L=sp.eye(3); D=[0]*3
    for j in range(n):
        D[j]=S[j,j]-sum(L[j,k]**2*D[k] for k in range(j))
        for i in range(j+1,n):
            L[i,j]=(S[i,j]-sum(L[i,k]*L[j,k]*D[k] for k in range(j)))/D[j]
    return L,D
for name,X in [('P',Ps),('E',E)]:
    L,D=ldl(X); print(name,[float(d) for d in D]); print(' L',L.tolist()); print(' D',D)
print('l1',sum(abs(x) for x in Ks), 'bound F <=', float(Ps.trace()+10*sum(abs(x) for x in Ks)))
print('Pt',Ps.tolist())
