"""Checks for the proof of Conjecture 15 of Claesson, Franklin, Steingrimsson,
'Permutations with few inversions' (EJC 30(4) P4.7, 2023).

1. Computes I_n(k) (permutations of [n] with k inversions) exactly, and the series
   D_i = (x^i S_{-i} - S_0 C^{-i}) (1-x)^i, truncated at x^NMAX.
2. Computes the explicit polynomial P_i from the proof.
3. Confirms they agree (so D_i is a polynomial of degree 3i-2), for i = 1..IMAX.
"""
import sys
import sympy as sp
from sympy.utilities.iterables import partitions
x, q = sp.symbols('x q')
IMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 10
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 60

def mahonian(n, K):
    row = [1] + [0] * K
    for j in range(1, n + 1):
        pre = [0]
        for v in row: pre.append(pre[-1] + v)
        row = [pre[k + 1] - pre[max(0, k - j + 1)] for k in range(K + 1)]
    return row
I = {n: mahonian(n, NMAX + IMAX + 2) for n in range(NMAX + 1)}
def S(j): return sum(I[n][n - j] * x**n for n in range(NMAX + 1) if 0 <= n - j)

def euler(M):  # coefficients of prod_{j>=1} (1-q^j) up to q^M (pentagonal theorem)
    e = [0] * (M + 1)
    for k in range(-M, M + 1):
        p = k * (3 * k - 1) // 2
        if 0 <= p <= M: e[p] += (-1) ** abs(k)
    return e

def f(n, s, e):  # [q^s] E(q) (1-q)^(-n)
    if s < 0: return 0
    if n == 0: return e[s]
    return sum(e[m] * sp.binomial(n - 1 + s - m, s - m) for m in range(s + 1))

def P_formula(i):
    e = euler(4 * i + 10)
    c = lambda p: sp.expand(sum(e[m] * q**m for m in range(i + 1)) * (1 - q)**p).coeff(q, i - p)
    xiL = sum(c(p) * x**(i - p) for p in range(1, i + 1))            # x^i L_i
    g = lambda t: 1 / (1 - x) if t == 0 else x / (1 - x)**(t + 1)
    T = sum(e[m] * g(s - m) for s in range(i) for m in range(s + 1))  # T_i
    Poly = 0
    for n in range(0, i - 1):
        tot = 0
        for size in range(2 * (n + 1), n + i + 1):
            for part in partitions(size):
                if sum(part.values()) >= 2 and min(part) > n:
                    tot += f(n, n + i - size, e)
        Poly += tot * x**n
    return sp.expand(sp.cancel((1 - x)**i * (-xiL + x**i * T + x**i * Poly)))

# exact integer power-series arithmetic (lists of coefficients, truncated at NMAX)
def mul(a, b):
    out = [0] * (NMAX + 1)
    for i, ai in enumerate(a):
        if ai:
            for j in range(NMAX + 1 - i): out[i + j] += ai * b[j]
    return out
Cl = [int(sp.catalan(n)) for n in range(NMAX + 1)]
Cinv = [0] * (NMAX + 1); Cinv[0] = 1          # 1/C = 1 - xC
for n in range(1, NMAX + 1): Cinv[n] = -Cl[n - 1]
S0 = [I[n][n] for n in range(NMAX + 1)]
allok = True
Ci = [1] + [0] * NMAX
for i in range(1, IMAX + 1):
    Ci = mul(Ci, Cinv)
    lhs = [0] * (NMAX + 1)
    for n in range(NMAX + 1 - i): lhs[n + i] = I[n][n + i]
    diff = [a - b for a, b in zip(lhs, mul(S0, Ci))]
    om = [int(sp.binomial(i, k)) * (-1) ** k for k in range(i + 1)] + [0] * (NMAX - i)
    D = mul(diff, om)
    Pi = P_formula(i)
    Pc = [int(Pi.coeff(x, k)) for k in range(NMAX + 1)]
    M = NMAX - i
    ok = D[:M] == Pc[:M]
    allok &= ok
    print(f"i={i}: (x^i S_-i - S_0 C^-i)(1-x)^i equals the proof's P_i through x^{M-1}: {ok}; "
          f"deg P_i = {sp.Poly(Pi, x).degree()} (3i-2 = {3*i-2}); leading coeff {sp.Poly(Pi, x).LC()}", flush=True)
    if i <= 4: print("   P_i =", Pi)
print("ALL OK:", allok)
