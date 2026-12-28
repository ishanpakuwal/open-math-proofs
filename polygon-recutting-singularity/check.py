"""Checks for the polygon-recutting singularity result (Affolter, de Tilière, Melotti, Conjecture conj:recutsing).
1. Exact (sympy): the paper's odd-m sums equal our determinant ratio (generalized Laplace expansion), m = 3, 5, 7,
   with y_i and t_i = |y_i|^2 as independent symbols; and the corrected even-m sums equal ours, m = 2, 4, 6.
2. Numerics (mpmath, 40 digits): run polygon recutting on random m-closed data, m = 2..9; compare with
   the determinant formula, the paper's printed formula and the corrected even formula.
3. Exact counterexample to the printed even formula, m = 2, y = (1, 2): true 3, printed 6/7.
"""
import itertools, random
import sympy as sp, mpmath as mp

def V(S, t):
    p = 1
    for a, b in itertools.combinations(sorted(S), 2): p *= (t[a] - t[b])
    return p

def paper(ys, t, mod):           # mod = sympy or mpmath helpers; returns (num, den, prefactor)
    m = len(ys); idx = range(m); prod = lambda L: sp.Mul(*L) if mod == 'sp' else mp.fprod(L)
    comp = lambda I: [i for i in idx if i not in I]
    if m % 2 == 1:
        k = (m - 1) // 2
        num = sum((-1) ** sum(I) * prod([ys[i] for i in comp(I)]) * V(I, t) * V(comp(I), t) for I in itertools.combinations(idx, k))
        den = sum((-1) ** sum(I) * prod([ys[i] for i in I]) * V(I, t) * V(comp(I), t) for I in itertools.combinations(idx, k))
        return num, den, (-1) ** k
    k = m // 2
    num = sum((-1) ** sum(I) * prod([t[i] for i in I]) * prod([ys[i] for i in comp(I)]) * V(I, t) * V(comp(I), t) for I in itertools.combinations(idx, k - 1))
    den = sum((-1) ** sum(I) * prod([t[i] for i in I]) * prod([ys[i] for i in I]) * V(I, t) * V(comp(I), t) for I in itertools.combinations(idx, k))
    return num, den, (-1) ** (k + 1)

def corrected_even(ys, t, mod):  # denominator: y over the complement of I instead of over I
    m = len(ys); idx = range(m); prod = lambda L: sp.Mul(*L) if mod == 'sp' else mp.fprod(L)
    comp = lambda I: [i for i in idx if i not in I]; k = m // 2
    num = sum((-1) ** sum(I) * prod([t[i] for i in I]) * prod([ys[i] for i in comp(I)]) * V(I, t) * V(comp(I), t) for I in itertools.combinations(idx, k - 1))
    den = sum((-1) ** sum(I) * prod([t[i] for i in I]) * prod([ys[i] for i in comp(I)]) * V(I, t) * V(comp(I), t) for I in itertools.combinations(idx, k))
    return num, den

def detform(ys, t, M=sp.Matrix):  # the determinant form proved in Lean (MO / ME and their updated columns)
    m = len(ys)
    if m % 2 == 1:
        k = (m - 1) // 2
        row = lambda r: [ys[r] * t[r] ** c for c in range(k)] + [t[r] ** s for s in range(k + 1)]
        A = M([row(r) for r in range(m)]); B = M([row(r)[:-1] + [ys[r] * t[r] ** k] for r in range(m)])
    else:
        k = m // 2 - 1
        row = lambda r: [ys[r] * t[r] ** c for c in range(k + 1)] + [t[r] ** s for s in range(1, k + 2)]
        A = M([row(r) for r in range(m)]); B = M([row(r)[:-1] + [ys[r] * t[r] ** (k + 1)] for r in range(m)])
    if M is sp.Matrix: return B.det(), A.det()      # z = first / second
    return mp.det(B), mp.det(A)

print("1. exact identities")
def syms(m):  # symbols for m <= 5; for larger m, random exact rationals (exact arithmetic, not symbolic)
    if m <= 5: return sp.symbols(f'y0:{m}'), sp.symbols(f't0:{m}')
    rnd = random.Random(m)
    return ([sp.Rational(rnd.randint(-99, 99), rnd.randint(1, 50)) for _ in range(m)],
            [sp.Rational(rnd.randint(1, 99), rnd.randint(1, 50)) for _ in range(m)])
for m in (3, 5, 7):
    y, t = syms(m)
    num, den, s = paper(y, t, 'sp'); N, D = detform(y, t)
    r1 = sp.expand(s * num - N); r2 = sp.expand(den - D); r3 = sp.expand(s * num + N); r4 = sp.expand(den + D)
    print(f"  m={m}: paper odd sums equal the determinants: {(r1 == 0 and r2 == 0) or (r3 == 0 and r4 == 0)}")
for m in (2, 4, 6, 8):
    y, t = syms(m)
    num, den = corrected_even(y, t, 'sp'); N, D = detform(y, t)
    ok = [sp.expand(a * num - N) == 0 and sp.expand(b * den - D) == 0 for a in (1, -1) for b in (1, -1)]
    signs = [(a, b) for a in (1, -1) for b in (1, -1)][ok.index(True)] if any(ok) else None
    print(f"  m={m}: corrected even sums equal the determinants up to signs {signs}")

print("2. numerics")
mp.mp.dps = 40
def refl(p, a, b):
    c = (a + b) / 2; u = (b - a) / abs(b - a); return c - u * u * mp.conj(p - c)
def run(ys):
    m = len(ys); N = 2 * m; Z = {}
    for i in range(-4 * N, 4 * N):
        if i % 2 == 0: Z[(i, 0)] = mp.mpc(0)
        else: Z[(i, 1)] = ys[((i - 1) // 2) % m]
    for j in range(2, m + 1):
        for i in range(-4 * N + j, 4 * N - j):
            if (i + j) % 2 == 0: Z[(i, j)] = refl(Z[(i, j - 2)], Z[(i - 1, j - 1)], Z[(i + 1, j - 1)])
    return [Z[(i, m)] for i in range(-4, 6) if (i + m) % 2 == 0]
random.seed(7)
for m in range(2, 10):
    ys = [mp.mpc(random.uniform(-2, 2), random.uniform(-2, 2)) for _ in range(m)]
    t = [abs(v) ** 2 for v in ys]; row = run(ys); z = row[0]
    N, D = detform(ys, t, mp.matrix); num, den, s = paper(ys, t, 'mp')
    line = f"  m={m}: row spread {mp.nstr(max(abs(x - z) for x in row), 3)}, |det form - z| {mp.nstr(abs(N / D - z), 3)}, |printed - z| {mp.nstr(abs(s * num / den - z), 3)}"
    if m % 2 == 0:
        cn, cd = corrected_even(ys, t, 'mp'); line += f", |corrected even - z| {mp.nstr(abs(cn / cd - z), 3)}"
    print(line)

print("3. exact counterexample, m = 2, y = (1, 2)")
y0, y1 = sp.Integer(1), sp.Integer(2)
c = (y0 + y1) / 2; u = (y1 - y0) / sp.Abs(y1 - y0); true = c - u * u * sp.conjugate(0 - c)
num, den, s = paper([y0, y1], [y0 ** 2, y1 ** 2], 'sp')
print("  true vertex", sp.nsimplify(true), " printed formula", sp.nsimplify(s * num / den))
