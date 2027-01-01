import numpy as np
from scipy.linalg import eigh
rng=np.random.default_rng(5)
def hlog(M): w,U=eigh((M+M.conj().T)/2); return U@np.diag(np.log(w))@U.conj().T
def hexp(H): w,U=eigh((H+H.conj().T)/2); return U@np.diag(np.exp(w))@U.conj().T
def rdm(n):
    X=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); R=X@X.conj().T; return R/np.trace(R).real
def trA(M,nA,nB): return np.einsum('aiaj->ij',M.reshape(nA,nB,nA,nB))
def cond(J,nA,nB): return hexp(hlog(J)-np.kron(np.eye(nA),hlog(trA(J,nA,nB))))
# 1) separable, B classical, q nondegenerate, rho1 rho2 noncommuting: tr C = nB but not decoupled; two different q give same C
r1,r2=rdm(2),rdm(2)
def J(q): 
    e0=np.diag([1,0]);e1=np.diag([0,1]); return q*np.kron(r1,e0)+(1-q)*np.kron(r2,e1)
print('trC',np.trace(cond(J(.3),2,2)).real,'[r1,r2]',np.linalg.norm(r1@r2-r2@r1),'Cdiff',np.linalg.norm(cond(J(.3),2,2)-cond(J(.6),2,2)))
# 2) single block, b^L dim2 entangled with A, b^R dim 2: B = bL x bR (nB=4); rho = rho_{A bL} x tau
K=rdm(4); 
def J2(tau): return np.kron(K,tau)   # order A,bL,bR -> A x B with B=bL x bR
t1,t2=rdm(2),rdm(2)
print('single block Cdiff',np.linalg.norm(cond(J2(t1),2,4)-cond(J2(t2),2,4)),'Jdiff',np.linalg.norm(J2(t1)-J2(t2)),'trC',np.trace(cond(J2(t1),2,4)).real)
