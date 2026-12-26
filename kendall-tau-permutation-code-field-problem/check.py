"""Checks for the Wang-Zhang-Yang-Ge field problem (arXiv 1611.07188, Sec. 4).

For q a prime power and y a root of an irreducible y^2 = a*y + b over F_q, call (a,b)
GOOD if there are no pairwise distinct i,j,k in F_q with (y+i)(y+j)(y+k) = 1 in F_{q^2}
(equivalently their two displayed equations have no solution with i,j,k distinct).
Prints, for each q, the number of good (a,b); for q = 2^n also checks that
a = 1, b = any element of absolute trace 1 is good, that some such y is primitive,
and (n even) that even repeated i,j,k give no solution.
"""
import itertools
from sympy.polys.galoistools import gf_irreducible_p
from sympy.polys.domains import ZZ

def field(p, k):
    for co in itertools.product(range(p), repeat=k):
        f = [1] + list(co)
        if gf_irreducible_p(f, p, ZZ):
            break
    els = list(itertools.product(range(p), repeat=k))
    idx = {e: i for i, e in enumerate(els)}
    fl = f[::-1]
    def mulv(a, b):
        r = [0] * (2 * k - 1)
        for i in range(k):
            for j in range(k):
                r[i + j] = (r[i + j] + a[i] * b[j]) % p
        for d in range(2 * k - 2, k - 1, -1):
            c = r[d]
            if c:
                for t in range(k + 1):
                    r[d - k + t] = (r[d - k + t] - c * fl[t]) % p
        return tuple(r[:k])
    q = p ** k
    M = [[idx[mulv(els[x], els[z])] for z in range(q)] for x in range(q)]
    A = [[idx[tuple((u + v) % p for u, v in zip(els[x], els[z]))] for z in range(q)] for x in range(q)]
    return q, M, A, idx[tuple([0] * k)], idx[tuple([1] + [0] * (k - 1))]

def analyse(p, k):
    q, M, A, Z, O = field(p, k)
    sq = {M[x][x] for x in range(q)}
    four = A[A[O][O]][A[O][O]]
    def irreducible(a, b):
        if p == 2:  # y^2 + a y + b irreducible: a != 0 and Tr(b/a^2) = 1
            if a == Z: return False
            ainv = next(z for z in range(q) if M[a][z] == O)
            t = M[b][M[ainv][ainv]]; s = t; x = t
            for _ in range(k - 1):
                x = M[x][x]; s = A[s][x]
            return s == O
        return A[M[a][a]][M[four][b]] not in sq
    res = {}
    for a in range(q):
        for b in range(q):
            if not irreducible(a, b): continue
            def m2(x, z):
                u1, v1 = x; u2, v2 = z; vv = M[v1][v2]
                return (A[M[u1][u2]][M[vv][b]], A[A[M[u1][v2]][M[v1][u2]]][M[vv][a]])
            def order(x):
                e, r = 1, x
                while r != (O, Z):
                    r = m2(r, x); e += 1
                return e
            dist = any(m2(m2((i, O), (j, O)), (l, O)) == (O, Z)
                       for i, j, l in itertools.combinations(range(q), 3))
            rep = any(m2(m2((i, O), (j, O)), (l, O)) == (O, Z)
                      for i, j, l in itertools.combinations_with_replacement(range(q), 3))
            prim = any(order((i, O)) == q * q - 1 for i in range(q))
            res[(a, b)] = (not dist, not rep, prim)
    good = [ab for ab, v in res.items() if v[0]]
    line = f"q={q}: irreducible pairs {len(res)}, good (distinct) {len(good)}, " \
           f"good even with repeats {sum(v[1] for v in res.values())}"
    if good:
        line += f", good with a primitive root y+i {sum(res[ab][2] for ab in good)}"
    if p == 2:
        ones = [ab for ab in res if ab[0] == O]
        line += f" | a=1 pairs {len(ones)}: all good {all(res[ab][0] for ab in ones)}, " \
                f"all good with repeats {all(res[ab][1] for ab in ones)}, " \
                f"some primitive {any(res[ab][2] for ab in ones)}"
    print(line, flush=True)

for p, k in [(2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6),
             (3, 1), (5, 1), (7, 1), (3, 2), (11, 1), (13, 1), (17, 1), (19, 1),
             (23, 1), (5, 2), (3, 3)]:
    analyse(p, k)
