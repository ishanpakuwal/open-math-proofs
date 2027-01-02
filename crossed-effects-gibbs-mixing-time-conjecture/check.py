# Exact check: Gibbs sampler for the crossed random effects model of
# Papaspiliopoulos-Roberts-Zanella (arXiv 1803.09460), K=5 factors, 2 levels each,
# N=2 observations (levels (0,0,0,0,0) and (1,1,1,1,1)), tau0=1, tau_k=1.
import sympy as sp
K,I,N=5,2,2
rows=[(0,)*K,(1,)*K]
p=1+K*I
X=sp.zeros(N,p)
for n,r in enumerate(rows):
    X[n,0]=1
    for k in range(K): X[n,1+k*I+r[k]]=1
tau0=sp.Integer(1); tau=[sp.Integer(1)]*K
Q=tau0*X.T*X+sp.diag(*([0]+[tau[k] for k in range(K) for _ in range(I)]))
blocks=[[0]]+[[1+k*I+j for j in range(I)] for k in range(K)]
M=sp.zeros(p,p)
for b in range(len(blocks)):
    for c in range(b+1):
        for i in blocks[b]:
            for j in blocks[c]: M[i,j]=Q[i,j]
B=M.inv()*(M-Q)           # E[x(t+1)|x(t)] = B x(t) + const (block Gauss-Seidel)
z=sp.symbols('z')
cp=sp.factor(B.charpoly(z).as_expr()); print('charpoly of Gibbs operator:',cp)
rho=[N*tau0/(N*tau0+I*t) for t in tau]; print('conjectured rate max rho_k =',max(rho))
g=sp.Poly(32*z**4-49*z**3+31*z**2-9*z+1,z)
assert sp.rem(sp.Poly(B.charpoly(z).as_expr(),z),g).is_zero
# certified: w=2z roots; interval box shows |w|>1
h=sp.Poly(sp.expand(g.as_expr().subs(z,z/2)),z)
for (a,b),m in h.intervals(all=True,eps=sp.Rational(1,10**6))[1]:
    lo=min(abs(sp.re(a)),abs(sp.re(b)))**2+min(abs(sp.im(a)),abs(sp.im(b)))**2
    print('root box of 2z, |2z|^2 >=',float(lo))
print('numeric moduli:',sorted(abs(complex(r)) for r in g.nroots()))
