# Spectral error of classical random Fourier features on points in [-1, 1], Gaussian kernel.
# Prints the smallest s (powers of sqrt 2) whose median error over 21 draws is at most 1/2.
import numpy as np
rng = np.random.default_rng(1)
n = 200; x = np.linspace(-1, 1, n)
K = np.exp(-(x[:, None] - x[None]) ** 2 / 2)
w, V = np.linalg.eigh(K); w = np.clip(w, 0, None)
for e in range(1, 10):
    N = 10.0 ** e; lam = n / N
    W = V / np.sqrt(w + lam)              # columns: whitened eigenvectors
    P = np.diag(w / (w + lam)); s = 2.0
    while True:
        k = int(round(s)); errs = []
        for _ in range(21):
            Z = np.exp(-1j * np.outer(x, rng.standard_normal(k))) / np.sqrt(k)
            Y = W.T @ Z
            errs.append(np.abs(np.linalg.eigvalsh(Y @ Y.conj().T - P)).max())
        if np.median(errs) <= 0.5: break
        s *= 2 ** 0.5
    print(f"N = 1e{e:<2d}  features needed ~ {k}", flush=True)
