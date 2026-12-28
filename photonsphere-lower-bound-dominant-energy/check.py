"""Independent check of the example (sympy + mpmath). Units G = c = 1, r_H = 1.
Metric ds^2 = -mu dt^2 + dr^2/mu + r^2 dOmega^2 (delta = 0).
Einstein tensor for this metric: G^t_t = G^r_r = (r mu' + mu - 1)/r^2, G^th_th = (r mu'' + 2 mu')/(2r).
"""
import sympy as sp
r = sp.symbols('r', positive=True)
mu = (r - 1)*(r**2 - 3*r + 4)/(r*(r**2 + 3*r + 4))
Gtt = (r*sp.diff(mu, r) + mu - 1)/r**2
Gth = (r*sp.diff(mu, r, 2) + 2*sp.diff(mu, r))/(2*r)
rho = sp.simplify(-Gtt/(8*sp.pi)); p = sp.simplify(Gtt/(8*sp.pi)); pT = sp.simplify(Gth/(8*sp.pi))
T = sp.simplify(-rho + p + 2*pT)
print("rho  =", sp.factor(rho)); print("p    =", sp.factor(p)); print("pT   =", sp.factor(pT)); print("T    =", sp.factor(T))
print("rho - pT =", sp.factor(rho - pT)); print("rho + pT =", sp.factor(rho + pT))
# conservation (Bianchi): p' = -(rho+p) * (g_tt)'/(2 g_tt) + 2 (pT - p)/r
cons = sp.simplify(sp.diff(p, r) + (rho + p)*sp.diff(mu, r)/(2*mu) - 2*(pT - p)/r)
print("conservation residual:", cons)
# positivity on r >= 1, checked by substituting r = 1 + t and looking at coefficients
t = sp.symbols('t', nonnegative=True)
for name, poly in [("mu numerator factor r^2-3r+4", r**2 - 3*r + 4), ("r^2+2r-1", r**2 + 2*r - 1),
                   ("r^3+6r^2+6r-2", r**3 + 6*r**2 + 6*r - 2), ("r^4+4r^3+3r^2-r-2", r**4 + 4*r**3 + 3*r**2 - r - 2)]:
    print(name, "at r=1+t:", sp.expand(poly.subs(r, 1 + t)))
print("disc(r^2-3r+4) =", sp.discriminant(r**2 - 3*r + 4, r))
# photon spheres: d/dr (mu/r^2) = 0
ph = sp.factor(sp.together(sp.diff(mu/r**2, r))); print("d(mu/r^2)/dr =", ph)
Q = 2*r**5 - 9*r**4 + 4*r**3 + 27*r**2 + 8*r - 48
print("real roots of Q:", [sp.N(x, 15) for x in sp.real_roots(sp.Poly(Q, r))])
print("Sturm count of roots of Q in (1, oo):", sp.Poly(Q, r).count_roots(1, None))
print("Q(1.33) =", Q.subs(r, sp.Rational(133, 100)), " Q(1.34) =", Q.subs(r, sp.Rational(134, 100)))
print("horizon: mu(1) =", mu.subs(r, 1), " mu'(1) =", sp.diff(mu, r).subs(r, 1), " -8 pi p(1) =", sp.simplify(-8*sp.pi*p.subs(r, 1)))
print("ADM mass:", sp.limit(r*(1 - mu)/2, r, sp.oo), " r^4 rho -> ", sp.limit(r**4*rho, r, sp.oo))
# Hod's monotonicity assumption |r^3 p| decreasing fails near the horizon:
print("d/dr |r^3 p| at r=1:", sp.simplify(sp.diff(-r**3*p, r).subs(r, 1)), "(positive, so not decreasing)")
