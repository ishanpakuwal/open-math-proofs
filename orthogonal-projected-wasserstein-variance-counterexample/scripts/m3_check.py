# M = 3, d = 2: exact arc-by-arc computation of Var f and Cov(f(v), f(Rv)).
# f is constant between the finitely many tie directions, so the integrals are finite sums
# of arc lengths (floating point; the margin is large).
import numpy as np, itertools
X = np.array([[-2, -1], [-5, 3], [3, -1]], float)
Y = np.array([[0, -1], [6, 4], [0, 7]], float)
D = np.linalg.norm(X[:, None] - Y[None], axis=2) ** 2
def f(v):
    return D[np.argsort(X @ v), np.argsort(Y @ v)].mean()
cuts = {0.0, np.pi}
for P in (X, Y):
    for i, j in itertools.combinations(range(3), 2):
        d = P[i] - P[j]
        a = np.arctan2(d[1], d[0]) + np.pi / 2
        cuts |= {a % np.pi, (a + np.pi / 2) % np.pi}
cuts = sorted(cuts)
m1 = m2 = c = 0.0
for a, b in zip(cuts, cuts[1:]):
    t = (a + b) / 2; w = (b - a) / np.pi
    f0 = f(np.array([np.cos(t), np.sin(t)])); f1 = f(np.array([-np.sin(t), np.cos(t)]))
    m1 += w * f0; m2 += w * f0 ** 2; c += w * f0 * f1
var = m2 - m1 ** 2; cov = c - m1 ** 2
print("mean", m1, "Var f", var, "Cov(f(v),f(Rv))", cov, "corr", cov / var)
print("Var_orth / Var_iid (N = 2) =", 1 + cov / var)
