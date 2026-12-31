import sympy as sp, mpmath as mp
R=sp.Rational
def test(v,show=False):
    u,W,c1,p,b2,c2,q,r,sg,g1,t,ta,g2=v; k2=b2+c2
    J=sp.Matrix([[-u-W-c1,-u,-u,0,-u,0],[0,-p-k2,q,-p,0,-p],[c1,p+k2,-r-q,p,sg,p],[0,c2,0,-t,0,ta],[0,0,r,0,-sg-g1,0],[0,0,0,t,0,-ta-g2]])
    x=sp.symbols('x'); a=sp.Poly(J.charpoly(x).as_expr(),x).all_coeffs()
    H=sp.Matrix(5,5,lambda i,j: a[2*(j+1)-(i+1)] if 0<=2*(j+1)-(i+1)<=6 else 0)
    d5=H.det(); d3=H[:3,:3].det()
    ev=[complex(z) for z in sp.Poly(a,x).nroots(n=40)]
    return [all(c>0 for c in a), d3>0, sp.sign(d5), max(e.real for e in ev)]
for (e1,e2,b2,e3,tt) in [(4,8,R(1,20),8,1),(4,8,R(1,20),8,R(1,1)),(3,6,R(1,20),6,1),(4,6,R(1,10),6,1),(3,5,R(1,10),5,1)]:
    s=R(1,10**e1); w=R(1,10**e2); Q=10**e3
    v=[s,w,s,1,b2,1,Q,1,w,s,tt,Q,w]
    print((e1,e2,b2,e3,tt),test(v))
print('---')
for W in [R(1,10**5),R(2,10**5),R(1,10**6)]:
  for g2 in [R(1,10**5),R(1,10**6),R(2,10**5)]:
    for ta in [10**5,2*10**5,10**6]:
        v=[R(1,1000),W,R(1,1000),1,R(1,10),1,10**5,1,W,R(1,1000),1,ta,g2]
        print(W,g2,ta,test(v))
