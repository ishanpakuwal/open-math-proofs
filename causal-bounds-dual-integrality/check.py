"""Exact check of the counterexample to the Dual Integrality conjecture (standard library only).
Graph: Z1 -> X -> Y -> W, Z0 -> Y; X, Y, W share an unobserved confounder.
Query: P(Y(X=0)=1 | Z0=1, Z1=1)."""
from fractions import Fraction as F
from itertools import product
CTX = list(product((0, 1), repeat=2))
H = {}   # valid hyperarc -> set of values of Y(Z0=1, X=0) over its response functions
for fx in product((0, 1), repeat=2):
    for fy in product((0, 1), repeat=4):
        for fw in product((0, 1), repeat=2):
            h = tuple((fx[b], fy[2*a+fx[b]], fw[fy[2*a+fx[b]]]) for a, b in CTX)
            H.setdefault(h, set()).add(fy[2])
cL = {h: int(s == {1}) for h, s in H.items()}
cU = {h: int(1 in s) for h, s in H.items()}
cU0 = {h: int(0 in s) for h, s in H.items()}     # query with Y = 0
print("valid hyperarcs:", len(H))
lam = {("00","001"):1,("00","011"):1,("01","000"):1,("10","001"):-1,("10","010"):1,
       ("10","100"):1,("11","000"):-2,("11","100"):-1,("11","111"):-1}
lam = {(tuple(map(int, z)), tuple(map(int, b))): F(c, 2) for (z, b), c in lam.items()}
L = lambda h: sum(lam.get((z, b), 0) for z, b in zip(CTX, h))
assert all(L(h) <= cL[h] for h in H); print("dual (29) solution feasible")
assert all(1 - L(h) >= cU0[h] for h in H); print("dual (30) solution feasible, for Y = 0")
arcs = ["000 000 010 010","001 101 001 101","000 100 000 110","001 101 010 110",
        "011 111 000 100","011 111 001 101","100 000 100 010","100 100 100 100"]
arcs = [tuple(tuple(map(int, w)) for w in s.split()) for s in arcs]
assert all(h in H for h in arcs)
p = {}
for h in arcs:
    for z, b in zip(CTX, h): p[z, b] = p.get((z, b), 0) + F(1, 8)
for z in CTX: print("p(xyw|z0z1=%d%d): " % z, {"%d%d%d" % b: str(v) for (y, b), v in sorted(p.items()) if y == z})
assert set(p.values()) == {F(1, 4)} and len(p) == 16
primal = sum(F(cL[h], 8) for h in arcs); dual = sum(v * lam.get(k, 0) for k, v in p.items())
print("lower bound: primal", primal, " dual", dual); assert primal == dual == F(3, 8)
pU = sum(F(cU0[h], 8) for h in arcs); print("upper bound for Y = 0: primal", pU, " dual", 1 - dual); assert pU == 1 - dual == F(5, 8)
