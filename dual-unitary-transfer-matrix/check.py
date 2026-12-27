"""Numerical checks for Conjecture 1 of arXiv:2103.12794. The matrix N_n is built directly from (B18):
<a|N_n|a> = tr[(W^dag)^{(x)n} (a (x)_e Pi_n) W^{(x)n} (a^dag (x)_e 1)]."""
import numpy as np, itertools
rng = np.random.default_rng(7)
def haar(m):
    q, r = np.linalg.qr(rng.normal(size=(m, m)) + 1j*rng.normal(size=(m, m))); return q*(np.diag(r)/abs(np.diag(r)))
def shift(n, d):
    s = np.zeros((d**n, d**n)); idx = lambda t: int(np.ravel_multi_index(t, (d,)*n))
    for p in itertools.product(range(d), repeat=n): s[idx(p), idx(p[1:] + p[:1])] = 1
    return s
def bigW(W, n, x, d):
    B = W
    for _ in range(n-1): B = np.kron(B, W)
    B = B.reshape((x, d)*(2*n)); ev = list(range(0, 2*n, 2)); od = list(range(1, 2*n, 2))
    return B.transpose(ev + od + [2*n+i for i in ev] + [2*n+i for i in od]).reshape((x*d)**n, (x*d)**n)
def Nmat(W, n, x, d):
    X, D = x**n, d**n; B = bigW(W, n, x, d).reshape(X, D, X, D); BP = np.einsum('pq,vqto->vpto', shift(n, d), B)
    return np.einsum('upso,vpto->stuv', B.conj(), BP, optimize=True).reshape(X*X, X*X)
def report(W, n, x, d):
    N = Nmat(W, n, x, d); ev = np.sort(abs(np.linalg.eigvals(N)))[::-1]; return np.linalg.norm(N, 2), ev[0], ev[1]
print("part 1: swap gate, d = 2")
S = np.eye(4)[[0, 2, 1, 3]]
for n in (2, 3):
    a = np.eye(2**n) + shift(n, 2); B = bigW(S, n, 2, 2); I = np.eye(2**n)
    lhs = abs(np.trace(B.conj().T @ np.kron(a, shift(n, 2)) @ B @ np.kron(a.T, I))); print(f"  n={n}: left side of (B21) {lhs:.4f}, right side {2*np.trace(a@a.T):.4f}; largest singular value, two largest |eigenvalues|:", np.round(report(S, n, 2, 2), 6))
print("part 2: Haar-random W. Claim: largest |eigenvalue| = d, second one smaller. Largest singular value is above d")
for x, d, n, k in ((2, 2, 2, 200), (2, 2, 3, 40), (3, 2, 2, 40), (2, 3, 2, 60), (3, 3, 2, 10), (4, 2, 2, 4)):
    r = np.array([report(haar(x*d), n, x, d) for _ in range(k)])
    assert abs(r[:, 1] - d).max() < 1e-6 and r[:, 2].max() < d and r[:, 0].min() > d
    print(f"  chi={x} d={d} n={n}, {k} samples: |eigenvalue| {r[:,1].min():.6f} to {r[:,1].max():.6f}, second at most {r[:,2].max():.4f}, singular value {r[:,0].min():.4f} to {r[:,0].max():.4f}")
print("part 3: why random test states miss it (d=2, n=2): largest |<a|N|a>| over 5000 random a, against d and the true maximum")
for _ in range(3):
    N = Nmat(haar(4), 2, 2, 2); a = rng.normal(size=(5000, 16)) + 1j*rng.normal(size=(5000, 16)); a /= np.linalg.norm(a, axis=1)[:, None]
    w = max(np.linalg.eigvalsh((np.exp(1j*t)*N + np.exp(-1j*t)*N.conj().T)/2)[-1] for t in np.linspace(0, 2*np.pi, 181)); print(f"  random {abs(np.einsum('ka,ab,kb->k', a.conj(), N, a)).max():.3f}, d = 2, true {w:.4f}")
