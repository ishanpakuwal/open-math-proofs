"""Exhaustive check over small prime fields F_q: for every pair (f, g) of
polynomials of degree exactly n (any constant terms), decide whether the
Sylvester matrix Syl(f, g) is invertible with inverse again of Sylvester shape
Syl(f', g') (f', g' of degree <= n, arbitrary). Compare with the theorem:
this happens iff f = a + b x^n, g = c + d x^n with ad - bc != 0.
Also count the LBCA case (all of a, b, c, d nonzero): (q-1)^3 (q-2) pairs."""
import itertools

def syl(f, g, n):
    M = [[0]*(2*n) for _ in range(2*n)]
    for i in range(n):
        for j in range(n+1):
            M[i][i+j] = f[j]; M[n+i][i+j] = g[j]
    return M

def inverse(M, q):
    N = len(M); A = [row[:] + [int(i == r) for i in range(N)] for r, row in enumerate(M)]
    for c in range(N):
        p = next((r for r in range(c, N) if A[r][c] % q), None)
        if p is None: return None
        A[c], A[p] = A[p], A[c]
        inv = pow(A[c][c], q-2, q); A[c] = [x*inv % q for x in A[c]]
        for r in range(N):
            if r != c and A[r][c]:
                t = A[r][c]; A[r] = [(x - t*y) % q for x, y in zip(A[r], A[c])]
    return [row[N:] for row in A]

for q in (2, 3, 5, 7):
    for n in (1, 2, 3):
        if q == 7 and n == 3: continue
        polys = [p for p in itertools.product(range(q), repeat=n+1) if p[n]]
        hits = 0; lbca = 0
        for f in polys:
            for g in polys:
                Mi = inverse(syl(f, g, n), q)
                if Mi is None: continue
                fp, gp = Mi[0][:n+1], Mi[n][:n+1]
                if Mi != syl(fp, gp, n): continue
                hits += 1
                binom = all(f[j] == 0 and g[j] == 0 for j in range(1, n))
                det = (f[0]*g[n] - f[n]*g[0]) % q
                assert binom and det, (q, n, f, g)
                if f[0] and g[0]: lbca += 1
        # predicted: binomials with b,d != 0 (degree n) and ad-bc != 0
        pred = sum(1 for a, b, c, d in itertools.product(range(q), repeat=4)
                   if b and d and (a*d - b*c) % q)
        pred_lbca = (q-1)**3 * (q-2)
        print(f"q={q} n={n}: Sylvester-inverse pairs {hits} (predicted {pred}); "
              f"with nonzero constant terms {lbca} (predicted {pred_lbca})")
        assert hits == pred and lbca == pred_lbca
print("all checks passed")
