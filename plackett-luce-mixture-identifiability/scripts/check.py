"""Numerical sanity check: smallest singular value of the matrix of ranking probabilities
(normalised columns). m parameters over m items: bounded away from 0 in the samples.
m + 1 parameters that differ only in the weight of one item: 0."""
import itertools
import numpy as np
rng = np.random.default_rng(1)
def vec(t):
    out = []
    for s in itertools.permutations(range(len(t))):
        r, p = t.sum(), 1.0
        for i in s:
            p *= t[i] / r if r > 1e-12 else 1.0
            r -= t[i]
        out.append(p)
    return np.array(out)
def smin(ps):
    M = np.array([vec(np.array(p, float) / sum(p)) for p in ps])
    M /= np.linalg.norm(M, axis=1)[:, None]
    return np.linalg.svd(M, compute_uv=False)[-1]
for m in (3, 4, 5):
    w = 9
    for t in range(400):
        pts = set()
        while len(pts) < m:
            v = rng.integers(0, 2 + t % 2, m); pts.add(tuple(v - v.min()))
        w = min(w, smin([3.0 ** np.array(p) for p in pts]))
    print(m, "m parameters:", w, " m+1 on a line:", smin([[r + 1] + [1] * (m - 1) for r in range(m + 1)]))
