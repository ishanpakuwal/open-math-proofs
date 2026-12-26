"""Numerical checks for the two conjectures of arXiv:1510.04425. The protocol is simulated step by step
(measure, collapse, evolve, measure); no formula from the proof is used in parts 1 and 2."""
import numpy as np
from scipy.optimize import minimize
rng = np.random.default_rng(5); H = lambda M: M.conj().T
def channel(d, k, x=None):
    G = (rng.normal(size=(k*d, d)) + 1j*rng.normal(size=(k*d, d))) if x is None else x.reshape(2, k*d, d)[0] + 1j*x.reshape(2, k*d, d)[1]
    Q, _ = np.linalg.qr(G); K = Q.reshape(k, d, d); return lambda X: sum(A @ X @ H(A) for A in K)
def obs(d, x=None, r=1):
    G = (rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d))) if x is None else x.reshape(2, d, d)[0] + 1j*x.reshape(2, d, d)[1]
    Q, _ = np.linalg.qr(G); return Q @ np.diag([1]*r + [-1]*(d-r)) @ H(Q)
def corr(rho, before, A, after, B):
    r = before(rho); d = len(r); I = np.eye(d); t = 0
    for x in (1, -1):
        P = (I + x*A)/2; out = after(P @ r @ P)
        for y in (1, -1): t += x*y*np.trace((I + y*B)/2 @ out).real
    return t
def bell(rho, LA, LE, LB, A1, A2, B1, B2):
    id = lambda X: X
    return (corr(rho, id, A1, lambda X: LE(LA(X)), B1) + corr(rho, id, A1, lambda X: LB(LE(LA(X))), B2)
            + corr(rho, LA, A2, LE, B1) - corr(rho, LA, A2, lambda X: LB(LE(X)), B2))
print("part 1: all channels, bound 2*sqrt(2) =", 2*2**.5)
top = 0
for d in (2, 3):
    n2 = 2*d*d; k = 2; nc = 2*k*d*d
    def f(x, r=1):
        s = np.split(x, np.cumsum([n2, nc, nc, nc, n2, n2, n2])); g = s[0].reshape(2, d, d)[0] + 1j*s[0].reshape(2, d, d)[1]
        rho = g @ H(g); rho /= np.trace(rho).real
        return bell(rho, channel(d, k, s[1]), channel(d, k, s[2]), channel(d, k, s[3]), *[obs(d, s[i], r) for i in (4, 5, 6, 7)])
    N = 5*n2 + 3*nc
    ran = max(abs(f(rng.normal(size=N))) for _ in range(2000))
    opt = max(-minimize(lambda x: -f(x), rng.normal(size=N), method="L-BFGS-B", options=dict(maxiter=60 if d == 2 else 25)).fun for _ in range(4 if d == 2 else 2))
    top = max(top, ran, opt); print(f"  dimension {d}: largest of 2000 random models {ran:.4f}, after optimising {opt:.6f}")
assert top <= 2*2**.5 + 1e-9
print("part 2: maximally mixed qubit input, entanglement-breaking middle channel, conjectured bound 2")
sz = np.diag([1., -1]).astype(complex); sx = np.array([[0, 1], [1, 0]], complex); z0, z1, pl = np.diag([1., 0]), np.diag([0, 1.]), (np.eye(2) + sx)/2
LA = lambda X: X[0, 0]*z0 + X[1, 1]*pl; LE = lambda X: np.diag(np.diag(X)); LB = lambda X: np.trace(X)*z1
print("  explicit example:", bell(np.eye(2)/2, LA, LE, LB, sz, (3*sz + sx)/10**.5, sz, sz), " (1+sqrt(10))/2 =", (1+10**.5)/2)
print("part 3: search for the true maximum in part 2, over all channels and all measure-and-prepare channels with 4 outcomes")
def g(x):
    s = np.split(x, np.cumsum([32, 32, 8])); LA = channel(2, 4, s[0]); q, _ = np.linalg.qr(s[1].reshape(2, 8, 2)[0] + 1j*s[1].reshape(2, 8, 2)[1])
    F = [H(a) @ a for a in q.reshape(4, 2, 2)]; A1, A2 = obs(2, s[2]), obs(2, s[3]); r = LA(np.eye(2)/2); o = LA(A1/2)
    return 2*sum(max(abs(np.trace(E @ o)), abs(np.trace(E @ (A2 @ r + r @ A2)/2))) for E in F)
b = max(-minimize(lambda x: -g(x), rng.normal(size=80), method="L-BFGS-B", options=dict(maxiter=300)).fun for _ in range(25))
h = lambda p: np.sin(p[0])*np.sin(p[1]) + np.sqrt(1 + np.cos(p[0])**2 + 2*np.cos(p[0])*np.cos(p[1]))
print(f"  largest found {b:.7f}; best of the two-angle family {-minimize(lambda p: -h(p), [.6, 1.2], tol=1e-13).fun:.7f}")
