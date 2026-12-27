"""Exact check of the trace formulas (3.32) of arXiv:1902.06755 against the q-Newton identities.

Everything is built literally from the printed definitions: L (3.28), X+ (3.33), X- (3.34),
C^{t2}, and the Macdonald operators S_k (3.35). An operator is stored as {shift: coefficient},
with the coefficient evaluated at a random point of the prime field with p = 2^61 - 1, so all
arithmetic is exact. It does not use the closed form or anything else from the proof.
"""
import random
from itertools import combinations, product

P = (1 << 61) - 1
random.seed(20261227)
inv = lambda x: pow(x % P, P - 2, P)
q, w = random.randrange(2, P), random.randrange(2, P)

def shift(Q, mu): return [x * pow(q, m, P) % P for x, m in zip(Q, mu)]

def Lcoef(Q):
    N = len(Q)
    b = [1] * N
    for j in range(N):
        for a in range(N):
            if a != j: b[j] = b[j] * (w * Q[j] - Q[a]) % P * inv(Q[j] - Q[a]) % P
    return [[(1 - w) * Q[i] * inv(Q[i] - w * Q[j]) % P * b[j] % P for j in range(N)] for i in range(N)]

def kron_add(X, N, c, A, B):
    for (i, j), u in A.items():
        for (k, l), v in B.items():
            X[i * N + k][j * N + l] = (X[i * N + k][j * N + l] + c * u * v) % P

def Xmat(Q, sign):
    N = len(Q)
    X = [[int(r == s) for s in range(N * N)] for r in range(N * N)]
    for i, j in product(range(N), repeat=2):
        den = inv(Q[i] - q * Q[j])
        d = {(i, j): 1}; d[(j, j)] = d.get((j, j), 0) - 1            # E_ij - E_jj
        e = {(i, i): 1}; e[(i, j)] = e.get((i, j), 0) - 1            # E_ii - E_ij
        if sign > 0:
            kron_add(X, N, (1 - q) * Q[i] * den % P, {(i, j): 1}, d)
        else:
            kron_add(X, N, (1 - q) * Q[j] * den % P, {(i, j): 1}, d)
            kron_add(X, N, (1 - q) * inv(q) % P, e, {(j, j): 1})
    return X

def traces(Q0, kmax, sign):
    """I_1, ..., I_kmax as {shift: coefficient at Q0}."""
    N = len(Q0); n2 = N * N; zero = (0,) * N
    C = [[int(r // N == r % N and s // N == s % N) for s in range(n2)] for r in range(n2)]
    A = [[{zero: C[r][s]} for s in range(n2)] for r in range(n2)]     # running product
    cL, cX = {}, {}
    def L_at(mu):
        if mu not in cL: cL[mu] = Lcoef(shift(Q0, mu))
        return cL[mu]
    def X_at(mu):
        if mu not in cX: cX[mu] = Xmat(shift(Q0, mu), sign)
        return cX[mu]
    def timesL(A):
        B = [[{} for _ in range(n2)] for _ in range(n2)]
        for r, s in product(range(n2), repeat=2):
            for mu, v in A[r][s].items():
                if v:
                    L = L_at(mu); i, e = divmod(s, N)
                    for j in range(N):
                        nu = tuple(m + (x == j) for x, m in enumerate(mu))
                        d = B[r][j * N + e]; d[nu] = (d.get(nu, 0) + v * L[i][j]) % P
        return B
    def timesX(A):
        B = [[{} for _ in range(n2)] for _ in range(n2)]
        for r, s in product(range(n2), repeat=2):
            for mu, v in A[r][s].items():
                if v:
                    X = X_at(mu)[s]
                    for t in range(n2):
                        if X[t]: B[r][t][mu] = (B[r][t].get(mu, 0) + v * X[t]) % P
        return B
    out = []
    for k in range(1, kmax + 1):
        A = timesL(A if k == 1 else timesX(A))
        tr = {}
        for r in range(n2):
            for mu, v in A[r][r].items(): tr[mu] = (tr.get(mu, 0) + v) % P
        out.append(tr)
    return out

def S(k, Q):
    N = len(Q); out = {}
    for J in combinations(range(N), k):
        c = pow(w, k * (k - 1) // 2, P)
        for i in J:
            for j in range(N):
                if j not in J: c = c * (w * Q[i] - Q[j]) % P * inv(Q[i] - Q[j]) % P
        out[tuple(int(i in J) for i in range(N))] = c
    return out

def newton(Q, kmax, sign):
    N = len(Q)
    cache = {}
    def I(mu, m):
        if mu not in cache: cache[mu] = traces(shift(Q, mu), kmax, sign)
        return cache[mu][m - 1]
    res = []
    r = q if sign > 0 else inv(q)
    for k in range(1, kmax + 1):
        lhs = {mu: c * sum(pow(r, n, P) for n in range(k)) % P for mu, c in S(k, Q).items()}
        rhs = {}
        for m in range(1, k + 1):
            for mu, c in S(k - m, Q).items():
                for nu, v in I(mu, m).items():
                    key = tuple(x + y for x, y in zip(mu, nu))
                    rhs[key] = (rhs.get(key, 0) + (-1) ** (m - 1) * c * v) % P
        res.append(all((lhs.get(x, 0) - rhs.get(x, 0)) % P == 0 for x in set(lhs) | set(rhs)))
    return res

if __name__ == "__main__":
    for N, kmax in ((1, 4), (2, 5), (3, 4), (4, 3)):
        Q = [random.randrange(1, P) for _ in range(N)]
        for sign in (1, -1):
            print(f"N={N} family {'+' if sign > 0 else '-'} k=1..{kmax}:", newton(Q, kmax, sign), flush=True)
