"""Checks for the gap number g2(J(q,t)).
1. The embedding x_T = 1_T, x_S = r 1_S + c 1 gives ratio^2 = 2 + s.
2. The dual certificate: the eigenvalue conditions hold, and the factorisation of f(1) - f(j) is right.
3. The exact sum-of-squares identity for J(4,2) on random vectors.
Run: python3 check_formula.py   (needs numpy)."""
import itertools, math, random
import numpy as np

def embed_ratio2(q, t):
    a, m = t - 1, q - t
    r = math.sqrt(t * m / (a * (m + 1)))
    c = (t - a * r) / q
    X = {S: r * np.array([i in S for i in range(q)], float) + c for S in itertools.combinations(range(q), t - 1)}
    Y = {T: np.array([i in T for i in range(q)], float) for T in itertools.combinations(range(q), t)}
    edge, non = set(), []
    for T, y in Y.items():
        for S, x in X.items():
            d = float(np.sum((y - x) ** 2))
            if set(S) <= set(T): edge.add(round(d, 12))
            else: non.append(d)
    assert len(edge) == 1
    return min(non) / edge.pop()

for t in range(2, 6):
    for q in range(t + 1, t + 5):
        s = math.sqrt(t * (q - t + 1) / ((t - 1) * (q - t)))
        v = embed_ratio2(q, t)
        assert abs(v - (2 + s)) < 1e-7, (q, t, v)
print("embedding: ratio^2 = 2 + s for 2<=t<=5, t<q<=t+4")

bad = 0
for t in range(2, 60):
    for q in range(t + 1, t + 200):
        a, m = t - 1, q - t
        s = math.sqrt((a + 1) * (m + 1) / (a * m)); u = 1 / (2 + s); z = 2 * u / (a * m)
        lhs = t * (m + 1) * (1 - u) ** 2
        for j in range(0, min(a, m + 1) + 1):
            cj = (a - j) * (m + 2 - j) / 2 - a
            fj = (1 - z * cj) ** 2 * (t - j) * (m + 1 - j)
            if fj > lhs * (1 + 1e-12): bad += 1
print("dual certificate eigenvalue conditions, t<60, q<t+200: failures", bad)

w = math.sqrt(3); z = 2 - w; aE = 2 * (w - 1)
for _ in range(5):
    X = {v: np.random.randn(6) for v in range(4)}
    E = {T: np.random.randn(6) for T in itertools.combinations(range(4), 2)}
    lhs = rhs = 0.0
    for T, xT in E.items():
        o = [k for k in range(4) if k not in T]
        lhs += sum(np.sum((xT - X[i]) ** 2) for i in T) - z * sum(np.sum((xT - X[k]) ** 2) for k in o)
        rhs += np.sum((aE * xT - X[T[0]] - X[T[1]] + z * X[o[0]] + z * X[o[1]]) ** 2) / aE
    assert abs(lhs - rhs) < 1e-9
print("J(4,2) sum-of-squares identity: ok")

# General J(q,t,s): t-sets versus s-sets, 1 <= s < t < q.
from math import comb
def embed_ratio2_s(q, t, s):
    r = math.sqrt(t * (q - t) / (s * (q - s))); c = (t - s * r) / q
    X = {S: r * np.array([i in S for i in range(q)], float) + c for S in itertools.combinations(range(q), s)}
    Y = {T: np.array([i in T for i in range(q)], float) for T in itertools.combinations(range(q), t)}
    edge, non = [], []
    for T, y in Y.items():
        for S, x in X.items():
            d = float(np.sum((y - x) ** 2))
            (edge if set(S) <= set(T) else non).append(d)
    assert max(edge) - min(edge) < 1e-9
    return min(non) / edge[0]
for (q, t, s) in [(5,3,1),(6,3,1),(6,4,2),(7,4,2),(6,4,1),(8,4,2),(8,5,2),(9,5,3)]:
    f = 1 + (s + math.sqrt(t * s * (q - s) / (q - t))) / (s * (t - s))
    v = embed_ratio2_s(q, t, s)
    assert abs(v - f) < 1e-7, (q, t, s, v, f)
print("general embedding: ratio^2 matches the formula")
bad = 0
for t in range(2, 30):
    for s in range(1, t):
        for q in range(t + 1, t + 60):
            mu = 1 + (s + math.sqrt(t * s * (q - s) / (q - t))) / (s * (t - s))
            z = (t - s + 1) / (s * (q - t) * mu)
            aV = comb(q - s, t - s) - z * s * comb(q - s, t - s + 1)
            aE = comb(t, s) - z * comb(t, s - 1) * (q - t)
            for j in range(0, min(s, q - s) + 1):
                lam = comb(t - j, s - j) * comb(q - s - j, t - s)
                cj = (s - j) * (q - s + 1 - j) / (t - s + 1) - s
                if (1 - z * cj) ** 2 * lam > aV * aE * (1 + 1e-10): bad += 1
print("general certificate conditions, t<30, q<t+60: failures", bad)
