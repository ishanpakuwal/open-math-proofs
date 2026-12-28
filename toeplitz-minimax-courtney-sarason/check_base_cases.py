# Exact-arithmetic check (mpmath, 60 digits) of the two base witnesses.
# psi = +1 on (t0,t1), -1 on (t1,t2), +1 on (t2,t3), ... (alternating, 2N jumps).
# Prints ||A_{psi,N}|| (largest |eigenvalue| of the (N+1)x(N+1) Toeplitz compression)
# and 1/||A||, which is a lower bound for c_N (Courtney-Sarason, Thm 4.2 and Sec. 4-5).
from mpmath import mp, mpf, mpc, exp, pi, matrix, eighe
mp.dps = 60
def coeffs(t, N):
    n2 = len(t); c = [mpc(0)] * (N + 1)
    for i in range(n2):
        a = t[i]; b = t[(i + 1) % n2] + (2 * pi if i == n2 - 1 else 0)
        s = 1 if i % 2 == 0 else -1
        c[0] += s * (b - a) / (2 * pi)
        for m in range(1, N + 1):
            c[m] += s * (exp(-1j * m * a) - exp(-1j * m * b)) / (1j * m * 2 * pi)
    return c
def norm(t, N):
    c = coeffs(t, N); A = matrix(N + 1, N + 1)
    for j in range(N + 1):
        for k in range(N + 1):
            d = j - k; A[j, k] = c[d] if d >= 0 else c[-d].conjugate()
    E = eighe(A, eigvals_only=True)
    return max(abs(e) for e in E)
W2 = [mpf('1.2035'), mpf('1.6310'), mpf('3.5253'), mpf('5.5924')]
W3 = [mpf('0.1559'), mpf('0.4982'), mpf('1.8976'), mpf('3.2977'), mpf('3.6392'), mpf('5.0390')]
for N, t in [(2, W2), (3, W3)]:
    n = norm(t, N)
    print(f"N={N}: ||A|| = {mp.nstr(n, 12)}   1/||A|| = {mp.nstr(1/n, 12)}   2/pi = {mp.nstr(2/pi, 12)}   below 2/pi: {n < 2/pi}")
