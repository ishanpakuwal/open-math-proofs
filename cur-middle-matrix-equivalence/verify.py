# Checks: (1) identity C^+ C U^+ R R^+ = U^+ for arbitrary A, I, J (exact, sympy rationals);
# (2) the equivalence U^+ = C^+ A R^+  <=>  C U^+ R = C C^+ A R^+ R on random cases, incl. cases
#     where U^+ != C^+ A R^+ (then both sides of the second also differ), complex, redundant indices.
import random, numpy as np, sympy as sp
random.seed(1); np.random.seed(1)
def pinv(M): return M.pinv()
ok=0; diffcases=0
for trial in range(150):
    m=random.randint(2,5); n=random.randint(2,5); k=random.randint(1,min(m,n))
    A=sp.Matrix(m,k,lambda i,j:random.randint(-3,3))*sp.Matrix(k,n,lambda i,j:random.randint(-3,3))
    I=[random.randrange(m) for _ in range(random.randint(1,m))]
    J=[random.randrange(n) for _ in range(random.randint(1,n))]
    C=A.extract(list(range(m)),J); R=A.extract(I,list(range(n))); U=A.extract(I,J)
    Cp,Rp,Up=pinv(C),pinv(R),pinv(U)
    assert sp.simplify(Cp*C*Up*R*Rp-Up)==sp.zeros(*Up.shape)
    e1 = sp.simplify(Up-Cp*A*Rp)==sp.zeros(*Up.shape)
    e2 = sp.simplify(C*Up*R-C*Cp*A*Rp*R)==sp.zeros(m,n)
    assert e1==e2
    diffcases += (not e1); ok+=1
print('exact rational cases:',ok,' of which U^+ != C^+AR^+ :',diffcases)
ok=0; diffcases=0
for trial in range(2000):
    m=np.random.randint(2,9); n=np.random.randint(2,9); k=np.random.randint(1,min(m,n)+1)
    A=(np.random.randn(m,k)+1j*np.random.randn(m,k))@(np.random.randn(k,n)+1j*np.random.randn(k,n))
    I=np.random.randint(0,m,np.random.randint(1,m+1)); J=np.random.randint(0,n,np.random.randint(1,n+1))
    C=A[:,J]; R=A[I,:]; U=A[np.ix_(I,J)]
    pv=lambda M: np.linalg.pinv(M,rcond=1e-10)
    Cp,Rp,Up=pv(C),pv(R),pv(U)
    assert np.allclose(Cp@C@Up@R@Rp,Up,atol=1e-7*max(1,np.abs(Up).max()))
    e1=np.allclose(Up,Cp@A@Rp,atol=1e-7*max(1,np.abs(Up).max()))
    e2=np.allclose(C@Up@R,C@Cp@A@Rp@R,atol=1e-7*max(1,np.abs(A).max()**2))
    assert e1==e2; ok+=1; diffcases+=(not e1)
print('complex float cases:',ok,' of which U^+ != C^+AR^+ :',diffcases)
