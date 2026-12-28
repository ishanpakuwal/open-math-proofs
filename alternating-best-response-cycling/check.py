"""Exact check of the 4-state counterexample (needs sympy).
Values are normalised discounted values (1-g)(I-gP)^{-1} r as exact rational functions of g;
"near g = 1" comparisons use the sign of the lowest-order coefficient in x = 1 - g.
It lists every pure Blackwell best response of each player to every pure strategy of the other."""
import sympy as sp, itertools
x = sp.symbols('x')                      # x = 1 - gamma
h = sp.Rational(1, 2)
own = [1, 2, 2, 1]                       # states 0,3: player 1 (max); 1,2: player 2 (min)
T = [[[1,0,0,0],[0,0,h,h]], [[0,0,0,1],[0,1,0,0]], [[1,0,0,0],[0,h,0,h]], [[0,0,h,h],[0,h,0,h]]]
R = [[2,-4],[0,0],[3,3],[-5,4]]
def V(f, g):
    a = [f[s] if own[s] == 1 else g[s] for s in range(4)]
    P = sp.Matrix(4, 4, lambda s, t: T[s][a[s]][t])
    r = sp.Matrix([R[s][a[s]] for s in range(4)])
    return [sp.cancel(v) for v in (x * (sp.eye(4) - (1 - x) * P).LUsolve(r))]
def sign_near_1(e):
    num, den = sp.fraction(sp.cancel(e))
    if num == 0: return 0
    low = lambda p: next(c for c in sp.Poly(p, x).all_coeffs()[::-1] if c != 0)
    return sp.sign(low(num)) * sp.sign(low(den))
F = [(a,0,0,b) for a in (0,1) for b in (0,1)]
G = [(0,a,b,0) for a in (0,1) for b in (0,1)]
val = {(f,g): V(f,g) for f in F for g in G}
ge = lambda u, w: all(sign_near_1(u[s]-w[s]) >= 0 for s in range(4))
BR1 = {g: [f for f in F if all(ge(val[(f,g)], val[(f2,g)]) for f2 in F)] for g in G}
BR2 = {f: [g for g in G if all(ge(val[(f,g2)], val[(f,g)]) for g2 in G)] for f in F}
for g in G: print("player 1's best responses to", g, ":", BR1[g])
for f in F: print("player 2's best responses to", f, ":", BR2[f])
fA, gA, fB, gB = (0,0,0,0), (0,1,0,0), (1,0,0,1), (0,0,1,0)
assert BR1[gA] == [fA] and BR2[fA] == [gB] and BR1[gB] == [fB] and BR2[fB] == [gA]
print("cycle (fA,gA) -> (fB,gB) -> (fA,gA): all best responses unique; never mutual. OK")
