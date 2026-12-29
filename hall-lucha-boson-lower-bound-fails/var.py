import numpy as np, sys
from scipy.integrate import quad
from scipy.linalg import eigh
from itertools import combinations
from math import sqrt,pi
N=int(sys.argv[1]); m=float(sys.argv[2]); beta=float(sys.argv[3]); a=(N-1)/N
M=np.eye(N); M[:,0]=1; Q,_=np.linalg.qr(M); B=Q.T
b=B[1:]; n=N-1
dirs_k=[b[:,i]/np.linalg.norm(b[:,i]) for i in range(N)]
dirs_v=[(b[:,i]-b[:,j])/sqrt(2) for i,j in combinations(range(N),2)]
def I2(f): return quad(f,0,1,limit=300)[0]+quad(f,1,np.inf,limit=300)[0]
def EK(v):  # E K(|X|), X ~ N(0,v I3)
    assert v<1
    f=lambda s:(1-np.exp(-s*m*m)*(1+2*s*a)**-1.5*(1-2*v*s*a/(1+2*s*a))**-1.5)*s**-1.5
    return I2(f)/(2*sqrt(pi))
def ET(t2): # E sqrt(a|Y|^2+m^2), Y~N(0,t2 I3)
    f=lambda r: np.sqrt(a*r*r+m*m)*r*r*np.exp(-r*r/(2*t2))
    return quad(f,0,np.inf)[0]/quad(lambda r:r*r*np.exp(-r*r/(2*t2)),0,np.inf)[0]
def ov(A,Bm): return np.linalg.det(A+Bm)**-1.5   # common (2pi)^{n/2} factor dropped
def hel(A,Bm):
    C=A+Bm; Ci=np.linalg.inv(C); D=np.linalg.inv(A)+np.linalg.inv(Bm); Di=np.linalg.inv(D)
    kin=sum(ET(w@Di@w) for w in dirs_k)
    pot=sum(-(2/(N-1))*EK(w@Ci@w) for w in dirs_v)   # V(sqrt2|w.rho|) = -(2/(N-1))K(|w.rho|)
    return ov(A,Bm)*(kin+pot)
I=np.eye(n)
basis=[I]+[I-beta*np.outer(w,w) for w in dirs_k]
k=len(basis)
S=np.array([[ov(basis[i],basis[j]) for j in range(k)] for i in range(k)])
H=np.array([[hel(basis[i],basis[j]) for j in range(k)] for i in range(k)])
print('<Psi H Psi>/<Psi|Psi> =',H[0,0]/S[0,0])
# symmetric combination
v=np.array([0]+[1]*N,float); u=np.array([1]+[0]*N,float)
S2=np.array([[u@S@u,u@S@v],[v@S@u,v@S@v]]); H2=np.array([[u@H@u,u@H@v],[v@H@u,v@H@v]])
print('lowest eigenvalue in span{Psi, chi}:',eigh(H2,S2,eigvals_only=True)[0])
