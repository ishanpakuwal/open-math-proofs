# Sanity checks for the counterexample L = diag(-(n-1),1,...,1), M = E12 + E21.
# (1) Over many random orthogonal R, the residual |diag(R^T L R)|^2 + (R M R^T)_{11}^2,
#     minimised by local optimisation from many starts, stays bounded away from 0.
# (2) On the set {R : R^T L R hollow} (first row = signs/sqrt n), (R M R^T)_{11} = +-2/n.
# (3) The complex (unitary) analogue does have a full conjugate hollowization (n=3).
import numpy as np
from scipy.optimize import minimize
from scipy.linalg import expm
rng=np.random.default_rng(0)
def orth(p,n):
    X=np.zeros((n,n)); iu=np.triu_indices(n,1); X[iu]=p; X=X-X.T; return expm(X)
for n in [3,4,5]:
    L=np.diag([-(n-1.)]+[1.]*(n-1)); M=np.zeros((n,n)); M[0,1]=M[1,0]=1
    def F(p):
        R=orth(p,n); a=np.diag(R.T@L@R); b=(R@M@R.T)[0,0]
        return np.sum(a**2)+b**2
    best=min(minimize(F,rng.normal(size=n*(n-1)//2)*2,method='BFGS').fun for _ in range(200))
    print(f"n={n}: min over 200 local searches of |diag(R^T L R)|^2+(RMR^T)_11^2 = {best:.6f}  (theory: >0; on hollow set (RMR^T)_11=+-{2/n:.4f})")
    # (2) exact: any R with hollow R^T L R has |R_1i|=1/sqrt n
    s=rng.choice([-1,1],size=n)/np.sqrt(n); print("   r1^T M r1 for a sign row:", s@M@s)
# (3) unitary case n=3
def U_of(p,n):
    X=np.zeros((n,n),complex); iu=np.triu_indices(n,1); k=len(iu[0])
    X[iu]=p[:k]+1j*p[k:2*k]; X=X-X.conj().T; X+=np.diag(1j*p[2*k:]); return expm(X)
n=3; L=np.diag([-2.,1,1]); M=np.zeros((3,3)); M[0,1]=M[1,0]=1
G=lambda p: np.sum(np.real(np.diag(U_of(p,n).conj().T@L@U_of(p,n)))**2)+np.sum(np.real(np.diag(U_of(p,n)@M@U_of(p,n).conj().T))**2)
print("unitary n=3 best residual:", min(minimize(G,rng.normal(size=9)*2,method='BFGS').fun for _ in range(50)))
