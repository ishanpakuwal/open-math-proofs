# Numerical checks for the proof of Conjecture 1 of Garoni-Manni-Pelosi-Serra-Capizzano-Speleers
# (Numer. Math. 127 (2014) 751-799): lim n^2 lambda_j(K_n^[p]) = j^2 pi^2.
# K = (1/n)[int N_j' N_i'], M = n[int N_j N_i], B-splines of degree p, uniform knots, n elements,
# open knot vector, first and last B-spline removed (Dirichlet). Gauss quadrature with p+2 nodes is exact.
import numpy as np
from scipy.interpolate import BSpline
from scipy.linalg import eigh
from numpy.polynomial.legendre import leggauss
def mats(n,p):
    t=np.r_[[0.]*p, np.linspace(0,1,n+1), [1.]*p]; N=len(t)-p-1
    xg,wg=leggauss(p+2); A=np.zeros((N,N)); G=np.zeros((N,N))
    B=[BSpline(t,np.eye(N)[i],p) for i in range(N)]; dB=[b.derivative() for b in B]
    for e in range(n):
        a,b=e/n,(e+1)/n; x=(a+b)/2+(b-a)/2*xg; w=wg*(b-a)/2
        V=np.array([f(x) for f in B]); D=np.array([f(x) for f in dB])
        A+=(D*w)@D.T; G+=(V*w)@V.T
    return A[1:-1,1:-1]/n, n*G[1:-1,1:-1]
print("p   n   n^2*lambda_j(K)/pi^2, j=1..4   |  mu_j/pi^2 (Galerkin)  |  C_n = max x'(I-M)x / x'Kx  |  lambda_max(M)")
for p in [1,2,3,4,5]:
    for n in [2*p+2, 40, 80, 160, 320]:
        K,M=mats(n,p)
        lk=np.linalg.eigvalsh(K)[:4]; mu=eigh(K,M,eigvals_only=True)[:4]*n**2
        I=np.eye(len(K)); C=eigh(I-M,K,eigvals_only=True)[-1]
        ok=np.all(n**2*lk<=mu*(1+1e-10)) and np.all(n**2*lk>=mu*(1-C*mu/n**2)-1e-9)
        print(p,n,np.round(n**2*lk/np.pi**2,5),np.round(mu/np.pi**2,6),round(C,5),round(np.linalg.eigvalsh(M)[-1],6),"bounds hold" if ok else "BOUNDS FAIL",flush=True)
