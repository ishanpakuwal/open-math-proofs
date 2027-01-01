import numpy as np
from scipy.linalg import eigh
rng=np.random.default_rng(3)
def hlog(M): w,U=eigh((M+M.conj().T)/2); return U@np.diag(np.log(w))@U.conj().T
def hexp(H): w,U=eigh((H+H.conj().T)/2); return U@np.diag(np.exp(w))@U.conj().T
nA,nB=2,3
def trA(M): return np.einsum('aiaj->ij',M.reshape(nA,nB,nA,nB))
def rdm(n):
    X=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); R=X@X.conj().T; return R/np.trace(R).real
# basis index (a,b) -> a*nB+b
J1=rdm(2)                       # on A, with b=0
psi=np.zeros((2,2),complex); psi[0,0]=psi[1,1]=1/np.sqrt(2)  # Bell on A x span{b=1,b=2}
Kb=0.7*np.outer(psi.ravel(),psi.ravel().conj())+0.3*rdm(4)   # entangled, full rank on 4-dim block
def joint(t):
    J=np.zeros((6,6),complex)
    idx0=[a*nB+0 for a in range(2)]; idx12=[a*nB+b for a in range(2) for b in (1,2)]
    J[np.ix_(idx0,idx0)]=t*J1; J[np.ix_(idx12,idx12)]=(1-t)*Kb; return J
def cond(J): return hexp(hlog(J)-np.kron(np.eye(nA),hlog(trA(J))))
def ptB(J): return J.reshape(nA,nB,nA,nB).transpose(0,3,2,1).reshape(6,6)
for t in [0.2,0.5,0.8]:
    J=joint(t); C=cond(J)
    print(t,'trC',round(np.trace(C).real,6),'minEig PT',round(eigh(ptB(J))[0].min(),4),'comm',round(np.linalg.norm(hlog(J)@np.kron(np.eye(2),hlog(trA(J)))-np.kron(np.eye(2),hlog(trA(J)))@hlog(J)),4))
print('C diff', np.linalg.norm(cond(joint(0.2))-cond(joint(0.8))), 'J diff', np.linalg.norm(joint(0.2)-joint(0.8)))
