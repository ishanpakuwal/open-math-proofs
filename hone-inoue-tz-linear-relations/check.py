# Independent exact check (Python fractions) of the Hone-Inoue conjecture for N = 3..8 and of
# the twisted periodicity J(n+N-1) = Z(n+1) J(n) used in the proof.
from fractions import Fraction as Fr
import random
ok = True
for N in range(3, 9):
    q = N - 2; s = (N - 1) * (N - 2)
    for seed in range(2):
        R = random.Random(100 * N + seed)
        zb = [Fr(R.randint(1, 5), R.randint(1, 5)) for _ in range(q)]
        Z = lambda n: zb[n % (2*q)] if n % (2*q) < q else 1 / zb[n % (2*q) - q]
        x = [Fr(R.randint(1, 5), R.randint(1, 5)) for _ in range(N)]
        M = 4 * s + 16
        for n in range(M): x.append(Z(n) * (x[n+N-1] * x[n+1] + 1) / x[n])
        J = lambda n: (x[n+2] + x[n] / Z(n)) / x[n+1]
        for n in range(6):
            if J(n + N - 1) != Z(n + 1) * J(n): ok = False; print('twist fails', N, n)
        if N % 2 == 0:
            Cc = (x[4*s] + x[0]) / x[2*s]
            for n in range(6):
                if x[n+4*s] - Cc*x[n+2*s] + x[n] != 0: ok = False; print('even fails', N, n)
        else:
            # constants as given by the proof: r = prod_{j<q} Z(1+j)^((-1)^j), t from n = 0
            r = Fr(1)
            for j in range(q): r *= Z(1 + j) if j % 2 == 0 else 1 / Z(1 + j)
            t = (x[2*s] + r * x[0]) / x[s]
            A = t + t / r; B = r + 1 / r + t * t / r
            for n in range(0, 12, 2):
                if x[n+2*s] - t*x[n+s] + r*x[n] != 0: ok = False; print('even-n relation fails', N, n)
            for n in range(1, 12, 2):
                if r*x[n+2*s] - t*x[n+s] + x[n] != 0: ok = False; print('odd-n relation fails', N, n)
            for n in range(6):
                if x[n+4*s] - A*(x[n+3*s] + x[n+s]) + B*x[n+2*s] + x[n] != 0:
                    ok = False; print('odd fails', N, n)
print('ALL CHECKS PASSED' if ok else 'SOME CHECKS FAILED')
