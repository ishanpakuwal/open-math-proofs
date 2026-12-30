"""Exact check of the chains and antichain in the 3-generator lattice of relatively
convex sets (Bergman, math/0409288, end of Sec. 12).  Elements of each factor are
coded by Bergman's coordinates a_i = 1/lambda_i (inf = only the origin on that ray).
Factor 1: snowflake, centrally symmetric sets [a1,a2,a3]; relatively convex iff each
a_i <= sum of the other two.  Factor 2: four rays through (0,3),(1,2),(2,1),(3,0);
relatively convex iff a2 <= (a1+a3)/2, a3 <= (a2+a4)/2, a2 <= (2a1+a4)/3, a3 <= (a1+2a4)/3
(the last two matter when a2 = a3 = inf, e.g. <1,inf,inf,1> is not relatively convex).
Order: x <= y iff every coordinate of x is >= the coordinate of y."""
from fractions import Fraction as F
INF = float('inf')

def close1(v):
    # snowflake: only the largest entry can exceed the sum of the other two; lower it (Bergman)
    v = list(v)
    for i in range(3):
        s = v[(i + 1) % 3] + v[(i + 2) % 3]
        if v[i] > s:
            v[i] = s
    return tuple(v)

def close2(u):
    # greatest (x2,x3) <= (u2,u3) satisfying all four factor-2 inequalities
    # (exact: each coordinate is tight at one of its upper bounds)
    u1, u2, u3, u4 = u
    def feas(x2, x3):
        return (x2 <= u2 and x3 <= u3 and x2 <= (u1 + x3) / 2 and x3 <= (x2 + u4) / 2
                and x2 <= (2 * u1 + u4) / 3 and x3 <= (u1 + 2 * u4) / 3)
    c2 = [u2, (2 * u1 + u4) / 3, None]; c3 = [u3, (u1 + 2 * u4) / 3, None]
    cands = []
    for A in c2:
        for B in c3:
            if A is None and B is None:
                x2, x3 = (2 * u1 + u4) / 3, (u1 + 2 * u4) / 3
            elif A is None:
                x2, x3 = (u1 + B) / 2, B
            elif B is None:
                x2, x3 = A, (A + u4) / 2
            else:
                x2, x3 = A, B
            if feas(x2, x3):
                cands.append((x2, x3))
    x2 = max(c[0] for c in cands); x3 = max(c[1] for c in cands)
    assert feas(x2, x3)
    return (u1, x2, x3, u4)

C1 = [(0, lambda v: v[1] + v[2]), (1, lambda v: v[0] + v[2]), (2, lambda v: v[0] + v[1])]
C2 = [(1, lambda v: (v[0] + v[2]) / 2), (2, lambda v: (v[1] + v[3]) / 2),
      (1, lambda v: (2 * v[0] + v[3]) / 3), (2, lambda v: (v[0] + 2 * v[3]) / 3)]

def ok(v, cons):
    return all(v[i] <= f(v) for i, f in cons)

class E:
    def __init__(s, a, b):
        assert ok(a, C1) and ok(b, C2)
        s.a, s.b = tuple(a), tuple(b)
    def __or__(s, o):
        return E(close1([min(x, y) for x, y in zip(s.a, o.a)]),
                 close2([min(x, y) for x, y in zip(s.b, o.b)]))
    def __and__(s, o):
        return E([max(x, y) for x, y in zip(s.a, o.a)], [max(x, y) for x, y in zip(s.b, o.b)])
    def __le__(s, o):
        return all(x >= y for x, y in zip(s.a + s.b, o.a + o.b))
    def __eq__(s, o):
        return s.a == o.a and s.b == o.b
    def __repr__(s):
        return f"{s.a} | {s.b}"

X1 = E((1, INF, INF), (F(1), F(2), INF, INF))
X2 = E((INF, 1, INF), (INF, F(1), F(1), INF))
X3 = E((INF, INF, 1), (INF, INF, F(2), F(1)))

K = 30
rho = [X1 & X2]
for k in range(1, K):
    rho.append((rho[-1] | (X3 if k % 2 else X1)) & X2)
g = [X1, X2, X3]; tau = []
for k in range(1, K):
    g = [(g[1] | g[2]) & g[0], (g[0] | g[2]) & g[1], (g[0] | g[1]) & g[2]]
    tau.append(g[0])
e = [r | t for r, t in zip(rho[1:], tau)]

for k in range(1, K):
    r = rho[k]
    assert r.a == (INF, INF, INF)
    assert r.b == (INF, 1 + F(1, 4 ** (k // 2)), 1 + F(1, 2 ** (2 * ((k + 1) // 2) - 1)), INF), (k, r)
for k, t in enumerate(tau, 1):
    assert t.a == (2 ** k, INF, INF) and t.b == (INF, F(2), INF, INF)
for k in range(len(rho) - 1):
    assert rho[k] <= rho[k + 1] and not (rho[k] == rho[k + 1])
for k in range(len(tau) - 1):
    assert tau[k + 1] <= tau[k] and not (tau[k] == tau[k + 1])
for i in range(len(e)):
    for j in range(i + 1, len(e)):
        assert not (e[i] <= e[j]) and not (e[j] <= e[i])
print("rho strictly ascending, tau strictly descending, e pairwise incomparable, k <", K)
print("rho_1..4:", rho[1:5]); print("tau_1..3:", tau[:3]); print("e_1..3:", e[:3])
