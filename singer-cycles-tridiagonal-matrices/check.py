"""Checks for Farrokhi D. G., arXiv:1910.09844, Conjectures 4.1 and 4.2.
E_k, O_k: k x k tridiagonal 0/1-matrices with all diagonal and off-diagonal entries 1,
except E_k[k,k] = 2 and O_k[k,k-1] = 2 (E_1 = [2], O_1 = [1]).
(1) det formulas (period 6) for k <= 60;
(2) number of irreducible factors over Q of the characteristic polynomials, k <= 40
    (E_k irreducible iff 2k+1 prime, O_k irreducible iff k is a power of 2);
(3) which k in [2,40] give an element of order q^k - 1 in GL_k(q), q in {2,3,5,7,11,13};
(4) O_k over F_3 for k = 2,4,...,128 has order 3^k - 1."""
import sympy as sp, sys
from sympy import Poly
x = sp.symbols('x')

def tri(k, kind):
    M = sp.zeros(k, k)
    for i in range(k):
        M[i, i] = 1
        if i + 1 < k: M[i, i+1] = M[i+1, i] = 1
    if kind == 'E': M[k-1, k-1] = 2
    elif k >= 2: M[k-1, k-2] = 2
    return M

def charpoly(k, kind):          # continuant recurrence, exact over Z
    p0, p1 = Poly(1, x), Poly(x - 1, x)     # leading principal minors of xI - T
    for _ in range(2, k): p0, p1 = p1, Poly(x - 1, x) * p1 - p0
    if k == 1: return Poly(x - 2, x) if kind == 'E' else Poly(x - 1, x)
    if kind == 'E': return Poly(x - 2, x) * p1 - p0
    return Poly(x - 1, x) * p1 - 2 * p0

def full_order(f, q, k):
    fq = Poly(f.as_expr(), x, modulus=q)
    if not fq.is_irreducible: return False
    N = q**k - 1
    for l in sp.factorint(N):
        res, b, e = Poly(1, x, modulus=q), Poly(x, x, modulus=q), N // l
        while e:
            if e & 1: res = (res * b).rem(fq)
            b = (b * b).rem(fq); e >>= 1
        if res == Poly(1, x, modulus=q): return False
    return True

a = [1, 1]
for j in range(2, 62): a.append(a[-1] - a[-2])
for k in range(2, 61):
    dE, dO = tri(k, 'E').det(), tri(k, 'O').det()
    assert dE == 2*a[k-1] - a[k-2] and dO == a[k-1] - 2*a[k-2]
    assert abs(dE) == (2 if k % 3 == 1 else 1) and abs(dO) == (2 if k % 3 == 0 else 1)
    if k <= 12: assert charpoly(k, 'E') == Poly(tri(k, 'E').charpoly(x).as_expr(), x)
print("det formulas checked for 2 <= k <= 60: |det E_k| = 2 iff k = 1 mod 3, |det O_k| = 2 iff k = 0 mod 3")

for k in range(2, 41):
    nE = len(sp.factor_list(charpoly(k, 'E').as_expr())[1])
    nO = len(sp.factor_list(charpoly(k, 'O').as_expr())[1])
    assert (nE == 1) == sp.isprime(2*k + 1)
    assert (nO == 1) == (k & (k - 1) == 0)
print("irreducibility over Q checked for 2 <= k <= 40")

for kind in 'EO':
    for q in [2, 3, 5, 7, 11, 13]:
        hits = [k for k in range(2, 41) if full_order(charpoly(k, kind), q, k)]
        print(f"{kind}_k of order q^k-1 in GL_k({q}), 2<=k<=40: {hits}")
        if q > 3: assert hits == []
        if kind == 'O' and q == 2: assert hits == []
for a2 in range(1, 8):
    k = 2**a2
    assert full_order(charpoly(k, 'O'), 3, k)
    print(f"O_{k} has order 3^{k}-1 in GL_{k}(3)", flush=True)
