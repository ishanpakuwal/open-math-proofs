"""Numerical check (40 digits) of Eq. (2.102) of Marino-Reis, arXiv 1909.12134, and of the steps
of the proof in writeup.md. Needs mpmath. Runs in a few seconds."""
from mpmath import mp, mpf, pi, cos, sin, log, psi, euler, sqrt, e, nstr
mp.dps = 40
worst = [mpf(0)] * 5
for N in list(range(2, 31)) + [50, 80]:
    D, M = mpf(1) / N, 2 * N
    c = cos(pi * D / 2)
    x = [cos(pi * D * (k - mpf(1) / 2)) for k in range(1, N + 1)]
    pairs = [(i, j) for j in range(N) for i in range(j)]
    lhs = sum(((x[j] - x[i]) / c) ** 2 * (log(abs(x[j] - x[i]) / c) - mpf(1) / 2) for i, j in pairs)
    eta = psi(0, 1 + D / 2) + psi(0, 1 - D / 2) + 2 * euler
    rhs = (log(sqrt(e) / (2 * c)) - D / 2 * eta) / (2 * (D * c) ** 2)
    ls = [log(2 * sin(pi * m / M)) for m in range(1, M)]
    # step 1: unfolding
    a = sum((x[j] - x[i]) ** 2 * log(abs(x[j] - x[i])) for i, j in pairs)
    b = N * sum(sin(pi * m / M) ** 2 * ls[m - 1] for m in range(1, M)) - mpf(N) ** 2 / 2 * log(2)
    # step 2: sum of (x_j - x_i)^2 and product of sines
    s2 = sum((x[j] - x[i]) ** 2 for i, j in pairs) - mpf(N) ** 2 / 2
    pr = sum(ls) - log(M)
    # step 3: Gauss
    g = eta - (M - 2 * log(M) + 2 * sum(cos(2 * pi * m / M) * ls[m - 1] for m in range(1, M)))
    for k, v in enumerate([(lhs - rhs) / rhs, a - b, s2, pr, g]):
        worst[k] = max(worst[k], abs(v))
    if N <= 6:
        print("N =", N, " left", nstr(lhs, 20), " right", nstr(rhs, 20))
for name, w in zip(["(2.102), relative", "unfolding", "sum of squares", "sine product", "eta formula"], worst):
    print(f"largest error, {name}: {nstr(w, 3)}")
    assert w < mpf(10) ** -30
print("all checks passed for N = 2..30, 50, 80")
