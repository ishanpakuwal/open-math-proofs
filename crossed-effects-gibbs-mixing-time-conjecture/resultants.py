import sympy as sp
r,t,z=sp.symbols('rho tau z',real=True)
def polys(K):
    S=sum(r**(K-m)*z**m*(sp.cos(m*sp.pi/K)+sp.I*t*sp.sin(m*sp.pi/K)) for m in range(1,K))
    f=sp.expand(S+1)
    # f*(z) = z^{K-1} conj(f(1/conj z))
    fs=sp.expand(z**(K-1)*sp.conjugate(f.subs(z,1/z)).subs(sp.conjugate(z),z))
    fs=sp.expand(sp.simplify(fs.subs({sp.conjugate(r):r,sp.conjugate(t):t})))
    return f,fs
for K in [2,3,4,5]:
    f,fs=polys(K)
    R=sp.resultant(f,fs,z)
    R=sp.factor(sp.expand(sp.nsimplify(sp.simplify(R))))
    print(K,R)
