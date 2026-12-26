"""Numerical check of the tradeoff (36), with c(1-c) under the root.
Part 1: the explicit qubit model gives every entry of Table II.
Part 2: search for a violation. Averaging over the symmetries of Table II, any model becomes one with
  rho2 = U rho1 U, sig1 = V rho1 V, sig2 = V rho2 V, where conjugation by U swaps 1 and 2 and by V swaps rho and sigma.
  With E1 = (1+B)/2 and B odd under V, all constraints hold exactly, and the best s is (1+||odd-odd part of rho1||_1)/2."""
import numpy as np
from scipy.optimize import minimize
rng = np.random.default_rng(3)
def best(c, e): return .5 * (1 + np.sqrt(max(0, 1 - e + 2 * np.sqrt(max(0, e * (1 - e) * c * (1 - c))) + c * (2 * e - 1))))
R = lambda t: np.array([[1 + np.cos(t), np.sin(t)], [np.sin(t), 1 - np.cos(t)]]) / 2
w = 0
for _ in range(5000):
    e = rng.uniform(0, .5); c = rng.uniform(e, 1 - e)
    a, b = np.arccos(1 - 2 * e), np.arccos(2 * c - 1); s = best(c, e)
    st = [R(0), R(a + b), R(np.pi), R(a + b + np.pi)]; ef = [R(a), R(b), R((a + b) / 2 - np.pi / 2)]
    T = np.array([[np.trace(E @ r) for r in st] for E in ef])
    w = max(w, abs(T - [[1 - e, c, e, 1 - c], [c, 1 - e, 1 - c, e], [s, 1 - s, 1 - s, s]]).max(), abs(st[0] + st[2] - st[1] - st[3]).max())
print("part 1: largest deviation from Table II over 5000 pairs (c, eps):", w)
X, Y, Z, I = np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]), np.eye(2)
def model(x, U, V):
    d = len(U); A, B = (x[:2*d*d].reshape(2, d, d), x[2*d*d:].reshape(2, d, d))
    A = A[0] + 1j * A[1]; B = B[0] + 1j * B[1]; B = B + B.conj().T
    u = lambda M: U @ M @ U; v = lambda M: V @ M @ V
    r = A @ A.conj().T; r = r / np.trace(r).real
    bad = (r - u(r) + v(r) - u(v(r))) / 4                 # must vanish for rho1+sig1 = rho2+sig2
    r = r - bad; m = np.linalg.eigvalsh(r)[0]
    if m < 0: r = (r - m * np.eye(d)) / (1 - m * d)        # mix in noise until positive
    B = (B - v(B)) / 2; B = B / np.abs(np.linalg.eigvalsh(B)).max()
    e = (1 - np.trace(B @ r).real) / 2; c = (1 + np.trace(B @ u(r)).real) / 2
    o = (r - u(r) - v(r) + u(v(r))) / 4
    return r, B, c, e, (1 + np.abs(np.linalg.eigvalsh(o)).sum()) / 2
top = -9; worst = 0; n = 0
for name, U, V in [("d=2", Z, Y), ("d=4 anticommuting", np.kron(Z, I), np.kron(Y, I)), ("d=4 commuting", np.kron(Z, I), np.kron(I, Z)),
                   ("d=6 anticommuting", np.kron(Z, np.eye(3)), np.kron(Y, np.eye(3)))]:
    U, V = U.astype(complex), V.astype(complex); d = len(U); g = []
    def f(x):
        global n; n += 1
        _, _, c, e, s = model(x, U, V); return s - best(c, e)
    for _ in range(300): g.append(f(rng.normal(size=4 * d * d)))
    rnd = max(g); opt = []
    for _ in range(6 if d == 2 else 2):
        q = minimize(lambda x: -f(x), rng.normal(size=4 * d * d), method="L-BFGS-B", options=dict(maxiter=60)); opt.append(-q.fun)
        r, B, c, e, s = model(q.x, U, V); r2, s1 = U @ r @ U, V @ r @ V; s2 = V @ r2 @ V; E1 = (np.eye(d) + B) / 2
        t = lambda A, C: np.trace(A @ C).real
        worst = max(worst, -np.linalg.eigvalsh(r)[0], np.abs(r + s1 - r2 - s2).max(), abs(t(E1, s1) - e), abs(t(E1, s2) - 1 + c))
    top = max(top, rnd, *opt); print(f"part 2: {name}: s - (36), best random {rnd:.4f}, best after optimising {max(opt):.1e}", flush=True)
print(f"models tried {n}; largest s - (36): {top:.1e}; largest constraint error {worst:.1e}")
