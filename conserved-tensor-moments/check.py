"""Independent checks: (1) ranks of the moment equations, (2) an explicit conserved tensor."""
import itertools, sympy as sp
from collections import Counter
# (1) unknowns M(u,v): u = multiset of m coordinates, v = multiset of r indices, n letters
def full(n, m, r):
    ms = lambda k: list(itertools.combinations_with_replacement(range(n), k))
    ix = {p: i for i, p in enumerate(itertools.product(ms(m), ms(r)))}
    rows = []
    for u in ms(m + 1):
        for v in ms(r - 1):
            row = [0] * len(ix)
            for j, c in Counter(u).items():
                w = list(u); w.remove(j)
                row[ix[(tuple(w), tuple(sorted(v + (j,))))]] += c
            rows.append(row)
    return sp.Matrix(rows).rank() == len(ix)
for n in (1, 2, 3):
    for m in range(4):
        for r in range(1, 5):
            if n == 3 and m + r > 5: continue
            ok = full(n, m, r)
            assert ok or m >= r, (n, m, r)
            print(f"n={n} m={m} r={r}: all moments forced to vanish: {ok}")
# (2) rank 2 in the plane: T = (f_yy, -f_xy; -f_xy, f_xx), f = (polynomial) * Gaussian
x, y = sp.symbols('x y', real=True)
f = (1 + x + 2*x*y**2 + x**3) * sp.exp(-x**2 - y**2)
T = {(0,0): sp.diff(f,y,2), (0,1): -sp.diff(f,x,y), (1,1): sp.diff(f,x,2)}
I = lambda g: sp.simplify(sp.integrate(sp.integrate(sp.expand(g),(x,-sp.oo,sp.oo)),(y,-sp.oo,sp.oo)))
for k, t in T.items():
    assert [I(q*t) for q in (1, x, y)] == [0, 0, 0]
print("plane example: moments of degree 0, 1 vanish; degree 2 moment (yy;00) =", I(y**2*T[(0,0)]))
