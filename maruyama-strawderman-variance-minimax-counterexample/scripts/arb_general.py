# Rigorous enclosure of the beta=0 Stein-risk excess of delta_a^GB (Maruyama-Strawderman 2013)
# for even p, even a, odd k = n-p-1.  phi is an exact rational function of s = sqrt(1-R^2):
#   int_0^1 t^e (1-Rt)^h dt = R^{-e-1} sum_i C(e,i)(-1)^i (1 - s^{2(h+i+1)})/(h+i+1),   R = 1-s^2.
import sys, sympy as sp
from math import comb
from flint import acb, arb, ctx
p,k,a=[int(x) for x in sys.argv[1:4]]; n=p+k+1
assert p%2==0 and a%2==0 and k%2==1 and 2<a<p
s=sp.symbols('s',positive=True); Rr=1-s**2
m=(p-a)//2-1; j=a//2-1
def J(e,h):
    return sum(comb(e,i)*(-1)**i*(1-s**int(2*(h+i+1)))/(h+i+1) for i in range(e+1))/Rr**(e+1)
def I(h):
    return sum(comb(j,l)*(-1)**l*J(m+l,h) for l in range(j+1))
h1=sp.Rational(n-p-a-1,2); h2=sp.Rational(n-p-a+1,2)
phi=sp.cancel(sp.together(sp.Rational(n-p-1,n-a-1)*I(h1)/I(h2)))
P,Q=sp.fraction(phi)
P=sp.Poly(P,s); Q=sp.Poly(Q,s)
# both numerator and denominator have no roots in [0,1] and the same sign => phi > 0 there
print("roots of P, Q in [0,1]:",P.count_roots(0,1),Q.count_roots(0,1)," signs at 0:",sp.sign(P.eval(0)),sp.sign(Q.eval(0)))
if len(sys.argv)>4: print("phi =",sp.factor(phi))
Pc=[int(c) for c in P.all_coeffs()]; Qc=[int(c) for c in Q.all_coeffs()]
ctx.prec=int(__import__("os").environ.get("PREC","200"))
def ev(cs,x):
    r=acb(0)
    for c in cs: r=r*x+c
    return r
def w(x): return (1-x*x)**(p//2-1)*x**(k-1)
def f(x,_):
    ph=ev(Pc,x)/ev(Qc,x)
    return w(x)*(acb(n-1)/k*(ph-1)*x*x-ph.log())
D=acb.integral(f,0,1).real/acb.integral(lambda x,_: w(x),0,1).real
print(f"n={n} p={p} a={a} k={k}: Delta(beta=0) = {D}   positive: {D>0}")
