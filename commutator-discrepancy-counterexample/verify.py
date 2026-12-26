import numpy as np, cvxpy as cp, sympy as sp, itertools
from fractions import Fraction as F
I=sp.I
A=np.array([[13+8j,-7+15j,-3+24j],[3+3j,1+8j,-6+21j],[-6-13j,0-22j,30-5j]])
B=np.array([[-9-24j,-9-8j,-10-17j],[-10+3j,-26-11j,9-17j],[-21-3j,-6+18j,39+7j]])
n=3
def tosym(M): return sp.Matrix(n,n,lambda i,j: sp.Rational(int(round(M[i,j].real)))+I*sp.Rational(int(round(M[i,j].imag))))
As,Bs=tosym(A),tosym(B)
def ratc(z,den=10**8): return sp.Rational(round(z.real*den),den)+I*sp.Rational(round(z.imag*den),den)
def sv_intervals(Ms):
    # rigorous intervals for singular values of exact Gaussian-rational matrix Ms
    G=(Ms.H*Ms).applyfunc(sp.expand)
    x=sp.symbols('x'); p=sp.Poly(sp.expand(G.charpoly(x).as_expr()),x)
    assert all(sp.im(c)==0 for c in p.all_coeffs())
    p=sp.Poly([sp.re(c) for c in p.all_coeffs()],x)
    roots=p.intervals(eps=sp.Rational(1,10**30))
    out=[]
    for (lo,hi),mult in roots:
        for _ in range(mult): out.append((max(lo,0),hi))
    out.sort(key=lambda t:-t[0])
    return out  # intervals for squared singular values, decreasing
def sqrt_lo(q): return sp.Rational(sp.integer_nthroot(int(q*10**60),2)[0],10**30)  # floor sqrt (q>=0 rational)
def sqrt_hi(q): return sqrt_lo(q)+sp.Rational(1,10**30)
def kyfan_hi(Ms,k): return sum(sqrt_hi(hi) for lo,hi in sv_intervals(Ms)[:k])
def kyfan_lo(Ms,k): return sum(sqrt_lo(lo) for lo,hi in sv_intervals(Ms)[:k])
def nuc_hi(Ms): return kyfan_hi(Ms,n)
def opnorm_hi(Ms): return sqrt_hi(sv_intervals(Ms)[0][1])
def semi_bounds(Mnp,Ms,k):
    # upper: primal min over alpha
    a=cp.Variable(complex=True); s=cp.Variable(); Z=cp.Variable((2*n,2*n),hermitian=True)
    X=Mnp-a*np.eye(n); H=cp.bmat([[np.zeros((n,n)),X],[X.H,np.zeros((n,n))]])
    cp.Problem(cp.Minimize(k*s+cp.real(cp.trace(Z))),[Z>>0,Z-H+s*np.eye(2*n)>>0]).solve(solver='CLARABEL')
    al=ratc(a.value)
    up=kyfan_hi((Ms-al*sp.eye(n)).applyfunc(sp.expand),k)
    # lower: dual max Re tr(A M), ||M||<=1, ||M||_*<=k, tr M=0
    M=cp.Variable((n,n),complex=True)
    cp.Problem(cp.Maximize(cp.real(cp.trace(Mnp@M))),[cp.sigma_max(M)<=1,cp.normNuc(M)<=k,cp.trace(M)==0]).solve(solver='CLARABEL')
    Mr=sp.Matrix(n,n,lambda i,j: ratc(M.value[i,j]))
    Mr[n-1,n-1]=Mr[n-1,n-1]-Mr.trace()  # exact traceless
    Mr=Mr.applyfunc(sp.expand)
    on=opnorm_hi(Mr); nn=nuc_hi(Mr)
    c=min(1/on, sp.Rational(k)/nn, 1)
    lo=sp.re(sp.expand(c*(Ms*Mr).trace()))
    return sp.nsimplify(lo),up
sA=[(0,0)]+[semi_bounds(A,As,k) for k in range(1,n+1)]
sB=[(0,0)]+[semi_bounds(B,Bs,k) for k in range(1,n+1)]
for k in range(n+1): print("s_A",k,float(sA[k][0]),float(sA[k][1]),"  s_B",float(sB[k][0]),float(sB[k][1]))
# max of RHS over box vertices
best=None
for va in itertools.product(*[(0,1)]*n):
  for vb in itertools.product(*[(0,1)]*n):
    s=[0]+[sA[k+1][va[k]] for k in range(n)]; t=[0]+[sB[k+1][vb[k]] for k in range(n)]
    r=2*sum((s[i]-s[i-1])*(t[i]-t[i-1]) for i in range(1,n+1))
    best=r if best is None or r>best else best
C=(As*Bs-Bs*As).applyfunc(sp.expand)
lhs=kyfan_lo(C,n)
print("rigorous LHS >=",float(lhs)," rigorous RHS <=",float(best)," excess >=",float(lhs-best))
print("CERTIFIED" if lhs>best else "NOT certified")
