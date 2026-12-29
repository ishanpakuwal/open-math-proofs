"""Brute-force checks for the phi^p region theorem (AI-assisted proof (Claude)).

1. For small (n, p), every weak ordering of the points x_0..x_{n-3} (with x_0 = 0) is tested:
   H(x) = 0 exactly when x lies in the region of a non-crossing (p-2)-chord diagram.
2. The Gimenez Umbert-Yeats formula equals H on random integer points (p = 5, 6, 7).
Runs in under a minute."""
import itertools, random
from math import comb

def Delta(x, a, b, n):
    if 2 <= a <= b - 1 and 4 <= b <= n:
        return min(x[a - 2:b - 2])
    return 0

def f(x, a, b, n):
    return Delta(x, a, b, n) - Delta(x, a, b + 1, n) - Delta(x, a - 1, b, n) + Delta(x, a - 1, b + 1, n)

def H(x, n, p):
    return sum(f(x, a, b, n) for a in range(1, n + 1) for b in range(a + 1, n + 1) if (b - a) % (p - 2))

def diagrams(pts, k):
    if not pts:
        yield []
        return
    first, rest = pts[0], pts[1:]
    for c in itertools.combinations(range(len(rest)), k - 1):
        block = [first] + [rest[i] for i in c]
        idx = [-1] + list(c) + [len(rest)]
        gaps = [rest[idx[j] + 1:idx[j + 1]] for j in range(len(idx) - 1)]
        if any(len(g) % k for g in gaps):
            continue
        for choice in itertools.product(*[list(diagrams(g, k)) for g in gaps]):
            yield [block] + [b for ch in choice for b in ch]

def in_region(x, D):
    if any(len({x[i] for i in B}) > 1 for B in D):
        return False
    for B in D:
        for C in D:
            if B is not C and all(any(a < c < b for a in B for b in B) for c in C):
                if not x[B[0]] < x[C[0]]:
                    return False
    return True

def weak_orders(N):
    for m in range(1, N + 1):
        for r in itertools.product(range(m), repeat=N):
            if len(set(r)) == m:
                yield r

for (n, p) in [(6, 4), (8, 4), (8, 5), (6, 6), (10, 6)]:
    k, N = p - 2, n - 2
    Ds = list(diagrams(list(range(N)), k))
    m = N // k
    assert len(Ds) == comb(m * k, m) // ((k - 1) * m + 1)   # Fuss-Catalan number
    bad = zeros = 0
    for r in weak_orders(N):
        x = [ri - r[0] for ri in r]
        z = H(x, n, p) == 0
        hits = sum(in_region(x, D) for D in Ds)
        zeros += z
        bad += (z != (hits > 0)) or hits > 1
    print(f"n={n} p={p}: {len(Ds)} diagrams, {zeros} zero cells, {bad} mismatches")
    assert bad == 0

def HGY(x, n, p):
    k, N = p - 2, n - 2
    s = sum(x[:N])
    for a in range(N):
        for b in range(a + 1, N):
            d = b - a
            if (d + 1) % k == 0 or (d - 1) % k == 0:
                s -= min(x[a:b + 1])
            if d % k == 0:
                s += 2 * min(x[a:b + 1])
    return s

random.seed(1)
for p in [5, 6, 7]:
    for n in range(p, p + 4 * (p - 2) + 1):
        if (n - 2) % (p - 2):
            continue
        for _ in range(200):
            x = [0] + [random.randint(-6, 6) for _ in range(n - 3)]
            assert H(x, n, p) == HGY(x, n, p)
print("Gimenez Umbert-Yeats formula equals H on all random tests")
