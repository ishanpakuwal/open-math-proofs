"""Numerical check of the two-ring construction and of the claim that M = 5 has no solution."""
import numpy as np
from scipy.optimize import minimize
def rings(k, m):
    s = 1 / np.sqrt(3 * k * m); out = []
    for q, z in ((k, m * s), (m, -k * s)):
        t = 2 * np.pi * np.arange(q) / q; r = np.sqrt(max(0, 1 - z * z))
        out.append(np.c_[r * np.cos(t), r * np.sin(t), np.full(q, z)])
    return np.vstack(out)
def XtX_eigs(v):  # parameterisation matrix of the paper: columns 1/sqrt2, bloch/sqrt2
    X = np.c_[np.ones(len(v)), v] / np.sqrt(2); return np.linalg.eigvalsh(X.T @ X)[::-1]
print("M  (k,m)  eigenvalues of X^T X * 6/M  (optimal: 3,1,1,1)   sum of inverses / (20/M)")
worst = 0
for M in [4] + list(range(6, 201)):
    k, m = (3, 1) if M == 4 else (M // 2, M - M // 2)
    v = rings(k, m); e = XtX_eigs(v)
    worst = max(worst, abs(e * 6 / M - [3, 1, 1, 1]).max(), abs((v ** 2).sum(1) - 1).max())
    if M < 12: print(M, (k, m), np.round(e * 6 / M, 12), round((1 / e).sum() / (20 / M), 12))
print("largest deviation for M = 4 and 6..200:", worst)
rng = np.random.default_rng(0)
def f(x, M):
    v = x.reshape(M, 3); v = v / np.linalg.norm(v, axis=1)[:, None]
    return (1 / XtX_eigs(v)).sum() / (20 / M)
for M in (5, 7): print(f"M={M}: best found sum of inverse eigenvalues relative to the bound:",
    round(min(minimize(f, rng.normal(size=3 * M), args=(M,)).fun for _ in range(20)), 6))
