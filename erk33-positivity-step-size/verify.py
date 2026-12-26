"""Exact verification for Fekete-Ketcheson-Loczi (arXiv 1610.00228) Conjecture 1.
1. Build P0..P3 for the generic 3-stage 3rd-order explicit RK method (Case I, parameters alpha, beta)
   applied to u_k' = q_k (u_{k-1}-u_k), symbolically; check they are multilinear in the 6 variables.
2. List the values of P0..P3 at the 64 vertices of [0,1]^6 (rational functions of alpha, beta).
3. Certify each value is >= 0 on the closed triangles R1, R2 whose union is the closure of B,
   by exact Bernstein coefficients (with subdivision where needed).
4. Sanity: random points of [0,1]^6 and random (alpha,beta) in B give P_i >= 0."""
import sympy as sp, itertools, random
from math import factorial
al,be,l1,l2,l3=sp.symbols('alpha beta l1 l2 l3'); R=sp.Rational
A=[[0,0,0],[al,0,0],[be-(al-be)*be/(al*(3*al-2)),(al-be)*be/(al*(3*al-2)),0]]
b=[(6*al*be-3*al-3*be+2)/(6*al*be),(2-3*be)/(6*al*(al-be)),(3*al-2)/(6*be*(al-be))]
c=[sum(r) for r in A]
oc=[sum(b)-1, sum(b[i]*c[i] for i in range(3))-R(1,2), sum(b[i]*c[i]**2 for i in range(3))-R(1,3),
    sum(b[i]*A[i][j]*c[j] for i in range(3) for j in range(3))-R(1,6)]
assert all(sp.simplify(e)==0 for e in oc); print("order conditions: OK")
K=range(-6,1)
xi={(l,k):sp.Symbol(f'xi{l+1}_{k}') for l in range(3) for k in K}
U={k:sp.Symbol(f'U{k}') for k in K}; memo={}
def stage(j,k):
    if (j,k) not in memo:
        memo[(j,k)]=U[k]+sum(A[j][l]*xi[(l,k)]*(stage(l,k-1)-stage(l,k)) for l in range(j) if A[j][l]!=0)
    return memo[(j,k)]
un=sp.expand(U[0]+sum(b[l]*xi[(l,0)]*(stage(l,-1)-stage(l,0)) for l in range(3)))
P=[sp.expand(un.coeff(U[-i])) for i in range(4)]
V=sorted(set().union(*[p.free_symbols for p in P])-{al,be},key=str)
print("variables (xi<stage>_<cell offset>):",V)
assert all(sp.Poly(p,*V).degree(v)<=1 for p in P for v in V); print("P0..P3 multilinear: OK")
assert sp.simplify(P[3]-xi[(0,-2)]*xi[(1,-1)]*xi[(2,0)]/6)==0
vals=set()
for p in P:
    for pt in itertools.product([0,1],repeat=6):
        f=sp.factor(sp.together(p.subs(dict(zip(V,pt)))))
        if f!=0: vals.add(f)
vals=sorted(vals,key=str); print(len(vals),"distinct nonzero vertex values:")
for f in vals: print("  ",f)
tris={'R1':[(R(1,2),R(2,3)),(R(1,2),R(3,4)),(R(2,3),R(2,3))],'R2':[(R(2,3),R(2,3)),(R(1),R(1,2)),(R(1),R(2,3))]}
interior={'R1':(R(5,9),R(25,36)),'R2':(R(8,9),R(11,18))}
def bern(g,T):
    (x1,y1),(x2,y2),(x3,y3)=T; n=sp.Poly(g,al,be).total_degree()
    h=sp.expand(g.subs({al:l1*x1+l2*x2+l3*x3,be:l1*y1+l2*y2+l3*y3},simultaneous=True))
    H=sum(co*l1**a*l2**bb*l3**cc*(l1+l2+l3)**(n-a-bb-cc) for (a,bb,cc),co in sp.Poly(h,l1,l2,l3).terms())
    return [co*R(factorial(a)*factorial(bb)*factorial(cc),factorial(n)) for (a,bb,cc),co in sp.Poly(sp.expand(H),l1,l2,l3).terms()]
def ok(g,T,d=0):
    if min(bern(g,T))>=0: return True
    if d>6: return False
    A_,B_,C_=T; m=lambda p,q:((p[0]+q[0])/2,(p[1]+q[1])/2); ab,bc,ca=m(A_,B_),m(B_,C_),m(C_,A_)
    return all(ok(g,t,d+1) for t in [(A_,ab,ca),(ab,B_,bc),(ca,bc,C_),(ab,bc,ca)])
allok=True
for f in vals:
    n,d=sp.fraction(sp.factor(f))
    for name,T in tris.items():
        sd=sp.sign(d.subs({al:interior[name][0],be:interior[name][1]}))  # denominator = const*alpha^i*beta^j*(alpha-beta)^k: constant sign on open triangle
        g=sp.expand(n*sd); allok &= bool(g>=0) if not g.free_symbols else ok(g,T)
print("every vertex value >= 0 on closure of B (exact Bernstein certificate):",allok)
random.seed(1); Pf=[sp.lambdify((al,be,*V),p) for p in P]; mn=1
for _ in range(20000):
    while True:
        a=random.uniform(0.5,1); bb=random.uniform(0.5,0.75)
        if (a<2/3 and 2/3<=bb<=1-a/2) or (a>2/3 and 1-a/2<=bb<=2/3): break
    pt=[random.random() for _ in V]; mn=min(mn,min(f(a,bb,*pt) for f in Pf))
print("random check, min P_i over 20000 samples:",mn)
