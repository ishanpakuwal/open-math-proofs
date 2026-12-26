# Exact lower bounds on the Definition 3.1 seminorms s_k = max sum_j Re<A x_j, y_j>,
# x_j orthonormal, y_j orthonormal, sum_j <x_j, y_j> = 0, via explicit feasible systems in exact arithmetic.
import numpy as np, sympy as sp
from scipy.linalg import expm
exec(open('def31.py').read().split("def best")[0])   # reuse U_, M1, M2, M3, T2, A, B
P=np.load('def31_params.npy',allow_pickle=True).item()
I=sp.I; n=3
def symM(M): return sp.Matrix(n,n,lambda i,j: sp.Integer(int(round(M[i,j].real)))+I*sp.Integer(int(round(M[i,j].imag))))
def rat(x,d=10**6): return sp.Rational(int(round(x*d)),d)
def cayley_exact(Un):
    Hn=1j*(np.eye(n)-Un)@np.linalg.inv(np.eye(n)+Un); Hn=(Hn+Hn.conj().T)/2
    H=sp.Matrix(n,n,lambda i,j: rat(Hn[i,j].real)+I*rat(Hn[i,j].imag))
    H=(H+H.H)/2
    X=((sp.eye(n)+I*H)*(sp.eye(n)-I*H).inv()).applyfunc(sp.simplify)
    assert sp.simplify(X.H*X-sp.eye(n))==sp.zeros(n,n)
    return X
def unit_phase(ph):  # exact rational point on the unit circle near e^{i ph}
    t=rat(np.tan(ph/2),10**6); return (1-t**2+2*I*t)/(1+t**2)  # = (1+it)^2/(1+t^2)
def check(name,k,Ms,M):
    tr=sp.simplify(M.trace()); 
    # x_j,y_j orthonormal and sum <x_j,y_j> = tr(M) where M = sum x_j y_j^*
    val=sp.re(sp.expand((Ms*M).trace()))
    print(name,k,"trace(M) =",tr,"  value =",sp.N(val,30))
    return val
Asym,Bsym=symM(A),symM(B)
res={}
for name,Mat,Ms in (('A',A,Asym),('B',B,Bsym)):
    # k=1
    p=P[(name,1)]; X=cayley_exact(U_(p[:9]))
    M=(X[:,0]*X[:,1].H).applyfunc(sp.expand); res[(name,1)]=check(name,1,Ms,M)
    # k=2
    p=P[(name,2)]; X=cayley_exact(U_(p[:9])); Y=cayley_exact(U_(p[9:18]))
    V=X[:,:2]; U=Y[:,:2]; N=(U.H*V).applyfunc(sp.expand)
    ar,ai,br,bi=sp.symbols('ar ai br bi',real=True)
    a=ar+I*ai; b=br+I*bi
    expr=sp.expand(a*N[0,0]-sp.conjugate(b)*N[1,0]+b*N[0,1]+sp.conjugate(a)*N[1,1])
    eqs=[sp.re(expr),sp.im(expr)]
    Mlin=sp.Matrix([[sp.diff(e,v) for v in (ar,ai,br,bi)] for e in eqs])
    K=Mlin.nullspace()
    Tn=T2(np.array(V.evalf(),dtype=complex),np.array(U.evalf(),dtype=complex),p[18],p[19])
    # pick rational combination of kernel vectors close to numeric optimum
    Kn=np.array([[complex(sp.N(x)) .real for x in kv] for kv in K])
    target=np.array([Tn[0,0].real,Tn[0,0].imag,Tn[1,0].real,Tn[1,0].imag])/np.exp(1j*p[19]).real if False else None
    Kf=[np.array([float(x) for x in kv]) for kv in K]
    Vf=np.array(V.evalf(),dtype=complex); Uf=np.array(U.evalf(),dtype=complex)
    from scipy.optimize import minimize as mz
    def fv(q):
        v=np.cos(q[0])*Kf[0]+np.sin(q[0])*Kf[1]; v=v/np.linalg.norm(v); av=v[0]+1j*v[1]; bv=v[2]+1j*v[3]
        T=np.exp(1j*q[1])*np.array([[av,-np.conj(bv)],[bv,np.conj(av)]]); return -np.real(np.trace(Mat@Vf@T@Uf.conj().T))
    q=min((mz(fv,[a0,b0],method='Nelder-Mead') for a0 in np.linspace(0,3,4) for b0 in np.linspace(0,6,4)),key=lambda r:r.fun).x
    c=[rat(np.cos(q[0]),10**6),rat(np.sin(q[0]),10**6)]
    v=c[0]*K[0]+c[1]*K[1]; nrm=sp.sqrt(sum(x**2 for x in v)); v=v/nrm
    av=v[0]+I*v[1]; bv=v[2]+I*v[3]
    best=(None,unit_phase(q[1])*sp.Matrix([[av,-sp.conjugate(bv)],[bv,sp.conjugate(av)]]))
    M=(V*best[1]*U.H); res[(name,2)]=check(name,2,Ms,M)
    # k=3 (only needed for B)
    if name=='B':
        p=P[(name,3)]; X=cayley_exact(U_(p[:9])); w=sp.Rational(-1,2)+I*sp.sqrt(3)/2
        M=(unit_phase(p[9])*X*sp.diag(1,w,w**2)*X.H); res[(name,3)]=check(name,3,Ms,M)
np.save('lower_exact.npy',{k:str(v) for k,v in res.items()},allow_pickle=True)
