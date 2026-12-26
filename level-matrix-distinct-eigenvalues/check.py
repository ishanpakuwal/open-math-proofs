"""Checks for the classification of rooted trees with 3 or 4 distinct level eigenvalues
(Dossou-Olory, The level matrix of a tree and its spectrum, arXiv 2309.11194, Question 1).
The level spectrum depends only on the level profile (n_0=1, n_1, ..., n_h); its nonzero
part is the spectrum of D N, D = (|i-j|), N = diag(n_i)."""
import itertools, sympy as sp, numpy as np

def Bmat(w, m):
    """Double-eigenvalue conditions: entries vanish iff every solution of the
    second-difference recurrence is an eigenvector of D N for eigenvalue m."""
    h = len(w) - 1; rows = []
    for (y0, y1) in [(1, 0), (0, 1)]:
        y = [sp.Integer(y0), sp.Integer(y1)]
        for i in range(1, h):
            y.append(sp.expand(2*y[i] - y[i-1] + 2*w[i]*y[i]/m))
        S = sum(w[j]*y[j] for j in range(h+1))
        e0 = m*y[0] - sum(j*w[j]*y[j] for j in range(h+1))
        e1 = m*(y[1]-y[0]) - (2*w[0]*y[0] - S)
        rows += [sp.numer(sp.together(sp.expand(e0))), sp.numer(sp.together(sp.expand(e1)))]
    return rows

m, s = sp.symbols('mu s'); A, B, C, D = sp.symbols('A B C D')
print("h=3 Groebner basis (double eigenvalue mu != 0):")
for g in sp.groebner(Bmat([1, A, B, C], m) + [m*s-1], s, A, B, C, m, order='lex').exprs: print("  ", sp.factor(g))
print("h=4 Groebner basis:")
for g in sp.groebner(Bmat([1, A, B, C, D], m) + [m*s-1], s, A, B, C, D, m, order='lex').exprs: print("  ", sp.factor(g))
p, q = sp.symbols('p q')
c1 = 16*p**2 + 14*p*q + 120*p + 3*q**2 + 72*q + 144
c2 = 16*p**2 + 30*p*q + 56*p + 9*q**2 + 72*q + 48
print("two doubles at h=4, (p,q) = (mu1+mu2, mu1*mu2), q != 0:", [r for r in sp.solve([c1, c2], [p, q], dict=True) if r[q] != 0])

# exact spectra of the two special trees
x = sp.symbols('x')
for prof in ([1, 4, 1], [1, 1, 6, 1, 1]):
    lv = [i for i, c in enumerate(prof) for _ in range(c)]; n = len(lv)
    L = sp.Matrix(n, n, lambda i, j: abs(lv[i]-lv[j]))
    print(prof, "char poly:", sp.factor(L.charpoly(x).as_expr()))
# paths P_2..P_8: simple spectrum
for n in range(2, 9):
    P = sp.Matrix(n, n, lambda i, j: abs(i-j)).charpoly(x).as_expr()
    assert sp.degree(sp.gcd(P, sp.diff(P, x)), x) == 0
print("paths P2..P8: all eigenvalues simple")

# exhaustive numeric confirmation over all level profiles with n <= N
def comps(mm, h):
    for c in itertools.combinations(range(1, mm), h-1):
        yield [b-a for a, b in zip((0,)+c, c+(mm,))]
N = 22; bad = 0; counts = {3: [], 4: []}
for n in range(2, N+1):
    for h in range(1, n):
        for c in comps(n-1, h):
            w = np.array([1]+c, float); idx = np.arange(h+1)
            M = np.sqrt(w)[:, None]*abs(idx[:, None]-idx[None, :])*np.sqrt(w)[None, :]
            ev = np.sort(np.linalg.eigvalsh(M))
            distinct = 1 + sum(1 for a, b in zip(ev, ev[1:]) if b-a > 1e-8) + (1 if n > h+1 else 0)
            mult = max(sum(1 for e in ev if abs(e-t) < 1e-8) for t in ev)
            if mult > 2: bad += 1
            if distinct in counts and h != 2: counts[distinct].append([1]+c)
            if h == 2 and n > 3:
                expect = 3 if [1]+c == [1, 4, 1] else 4
                if distinct != expect: bad += 1
print(f"all profiles n <= {N}: violations = {bad}")
print("  profiles with lmax != 2 and exactly 3 distinct:", sorted(set(map(tuple, counts[3])), key=len)[:5], "... stars (1,m) only" if all(len(t) == 2 or t == (1, 1, 1) for t in map(tuple, counts[3])) else "UNEXPECTED")
print("  profiles with lmax != 2 and exactly 4 distinct:", sorted(set(map(tuple, counts[4]))))
