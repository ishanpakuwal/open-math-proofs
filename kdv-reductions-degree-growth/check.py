"""Independent check of the statements, by exact computation (sympy).
Follows van der Kamp's own recurrences (10), (11) for a_n, b_n, reduces x_n = a_n / b_n with a gcd,
and compares with the Lean statements. The pair (3,1) is included to show that it is a true exception."""
import sympy as sp
def dcs(a, b, N):
    q = a + b; d = [0] * q
    for n in range(q, N): d.append(d[n - a] + d[n - b] - d[n - q] + 1)
    return d
def run(a, b, N, Nconj, alpha=sp.Integer(3)):
    q = a + b; R, *X = sp.ring(['x%d' % i for i in range(q)], sp.QQ)
    deg = lambda f: max(sum(m) for m in f.monoms())
    A, B = list(X), [R(1)] * q; W = {}
    P, C = list(X), [R(1)] * q; d = dcs(a, b, N)
    ok_deg = []
    for n in range(q, N):                      # reduced fractions, by gcd only
        num = P[n-q]*(P[n-a]*C[n-b]-P[n-b]*C[n-a]) - alpha*C[n-a]*C[n-b]*C[n-q]
        den = C[n-q]*(P[n-a]*C[n-b]-P[n-b]*C[n-a])
        g = num.gcd(den); P.append(num.quo(g)); C.append(den.quo(g))
        ok_deg.append(deg(P[n]) == d[n] + 1 and deg(C[n]) == d[n])
    ok_conj = []
    for n in range(q, Nconj):                  # unreduced a_n, b_n
        w = A[n-a]*B[n-b]-A[n-b]*B[n-a]; W[n] = w
        A.append(A[n-q]*w - alpha*B[n-a]*B[n-b]*B[n-q]); B.append(B[n-q]*w)
        if n - q >= q: ok_conj.append(divmod(A[n], W[n-q]**2)[1] == 0 and divmod(B[n], W[n-q]**2)[1] == 0)
    print((a, b), 'degrees agree:', all(ok_deg), '(n < %d)' % N, '| actual', [deg(c) for c in C][q:], '| d_n', d[q:], '| conjecture 1:', all(ok_conj), '(%d case)' % len(ok_conj), flush=True)
for args in [(2,1,12,7),(3,2,13,11),(4,1,12,11),(4,3,16,15),(5,2,15,15),(5,1,13,13),(3,1,11,9)]: run(*args)

def proj(a, b, N, alpha=3):
    """Conjecture 2 and the projective degree: iterate the projective map without removing factors, over a prime field
    along a random line x_i = u_i + v_i t, and count how often the first new factor divides the last coordinate."""
    from sympy import Poly, symbols, GF
    import random
    random.seed(5); t = symbols('t'); p = 1000003; q = a + b
    P = lambda e: Poly(e, t, modulus=p)
    V = [P(random.randrange(p) + random.randrange(1, p)*t) for _ in range(q)]; L = P(1)
    first = V[b] - V[a]; out = []; deg = []
    for n in range(N):
        W = V[b] - V[a]; V, L = [v*W for v in V[1:]] + [V[0]*W - alpha*L*L], L*W
        k = 0; r = L
        while True:
            u, rem = r.div(first)
            if not rem.is_zero: break
            r = u; k += 1
        out.append(k); g = L
        for v in V: g = g.gcd(v)
        deg.append(max([L.degree() - g.degree()] + [v.degree() - g.degree() for v in V]))
    pred = [1]
    for k in range(1, N): pred.append(2*pred[-1] + (1 if k == q else 0) - (1 if k in (a, b) else 0))
    d = dcs(a, b, N + q + 1)
    print((a, b), 'multiplicities', out, 'as in conjecture_two:', out == pred, '| projective degrees', deg,
          'as in projective_degree:', deg == [1 + sum(d[n:n+q]) for n in range(1, N + 1)], flush=True)
for args in [(2,1,8),(3,2,9),(4,1,9),(5,2,9),(3,1,8)]: proj(*args)
