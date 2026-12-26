"""Numerical checks for the write-up (double precision).
1. M = (I - th*nu*L)^{-1} (I + (1-th)*nu*L) with the Fourier spectral collocation matrix L
   (even m): M[0,m-1] equals -(2 nu/m) S_n(th*nu) and is negative.
2. Lemma: T_N(y) = sum_{k<=N} sin(ky)/k has its global maximum at y = pi/(N+1), N < 200.
3. Integral representation S_n(t) = -(1/t^3) int_1^inf e^{-(a-1)/t} E(a) da.
4. (Not proved) the finite-difference version (Remark 16): orders 2..16, m <= 160."""
import numpy as np
from math import factorial as fa
from scipy.integrate import quad
def Lspec(m):
    i,j=np.meshgrid(np.arange(m),np.arange(m),indexing='ij'); L=np.zeros((m,m)); o=i!=j
    L[o]=np.pi/m*(-1.0)**(i[o]+j[o])/np.tan((i[o]-j[o])*np.pi/m); return L
def S(n,t):
    x=np.pi*np.arange(1,n)/n; return np.sum(x*(np.sin(x)+t*x*np.cos(x))/(1+t*t*x*x))
rng=np.random.default_rng(1); worst=0; cnt=0
for m in range(4,62,2):
    L=Lspec(m); I=np.eye(m)
    for _ in range(40):
        th=rng.uniform(0,1); nu=np.exp(rng.uniform(-5,7))
        M=np.linalg.solve(I-th*nu*L, I+(1-th)*nu*L); f=-(2*nu/m)*S(m//2,th*nu)
        worst=max(worst,abs(M[0,m-1]-f)/abs(f)); assert M[0,m-1]<0; cnt+=1
print(f"1. {cnt} random (m,theta,nu): M[0,m-1]<0 always; max rel. diff from formula {worst:.1e}")
bad=0
for N in range(1,200):
    ys=np.linspace(1e-5,2*np.pi,40001); k=np.arange(1,N+1)[:,None]
    v=(np.sin(k*ys)/k).sum(0); M=np.sum(np.sin(np.arange(1,N+1)*np.pi/(N+1))/np.arange(1,N+1))
    bad+= v.max()>M+1e-12
print("2. lemma violations for N<200:",bad)
for n in [2,3,5,8]:
  for t in [0.2,1.0,5.0]:
    E=lambda a: sum(n/(np.pi*j)*(np.sin(np.pi*j*a/n)-np.sin(np.pi*j/n)) for j in range(1,n))
    val=quad(lambda a: np.exp(-(a-1)/t)*E(a),1,1+80*t,limit=4000)[0]
    print(f"3. n={n} t={t}: S={S(n,t):.10f}  rep={-val/t**3:.10f}")
def psi(p,x): return sum(2*(-1)**(k+1)*fa(p)**2/(k*fa(p-k)*fa(p+k))*np.sin(k*x) for k in range(1,p+1))
mn=np.inf
for p in range(1,9):
  for m in range(4,161,2):
    x=2*np.pi*np.arange(1,m//2+1)/m; s=psi(p,x)
    for t in np.exp(np.linspace(-6,8,300)):
        mn=min(mn,t*np.sum(s*(np.sin(x)+t*s*np.cos(x))/(1+t*t*s*s)))
print("4. finite differences, min of t*sum over grid (positive means M_{1,m}<0):",mn)
