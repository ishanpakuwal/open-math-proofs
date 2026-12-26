"""Checks for Sanyal-Stump (arXiv 1703.10586) Conjecture 3.12.
(a) G^{Ldes}(P,z) = sum_{tau in DC(P)} z^{ides(tau)}  (both computed from the definitions)
(b) the bijection y = (k+1) q + r between lattice points of k L(P) and
    functions r: P -> {0..k} with chain-independent strict-descent counts.
(a) for all naturally labelled posets on n <= 6 elements and 60 random ones on 7;
(b) for all n <= 4 with k <= 3 and all n = 5 with k = 1."""
import itertools, random
from collections import Counter

def closure(n, rel):
    rel = set(rel)
    for c in range(1, n+1):
        for a in range(1, n+1):
            for b in range(1, n+1):
                if (a, c) in rel and (c, b) in rel: rel.add((a, b))
    return rel

def covers(n, rel):
    return [(a, b) for (a, b) in rel if not any((a, c) in rel and (c, b) in rel for c in range(1, n+1))]

def lower(n, rel):
    cov = covers(n, rel)
    down = {b: [a for (a, bb) in cov if bb == b] for b in range(1, n+1)}
    for b in down:
        if not down[b]: down[b] = [0]
    return down

def q_of(n, down, tau):           # tau[a] for a = 0..n, tau[0] = 0
    q = {0: 0}
    for b in range(1, n+1):       # natural labelling: lower covers have smaller labels
        vals = {q[a] + (1 if tau[a] > tau[b] else 0) for a in down[b]}
        if len(vals) > 1: return None
        q[b] = vals.pop()
    return q

def gen_funcs(n, rel):
    down = lower(n, rel)
    GL, GI = Counter(), Counter()
    for perm in itertools.permutations(range(1, n+1)):
        tau = (0,) + perm
        q = q_of(n, down, tau)
        if q is None: continue
        that = [0]*(n+1)
        for a in range(n+1): that[tau[a]] = a
        ides = sum(that[i] > that[i+1] for i in range(1, n))
        L = sum(1 for i in range(n) if q[that[i]] < q[that[i+1]] or (q[that[i]] == q[that[i+1]] and that[i] > that[i+1]))
        GL[L] += 1; GI[ides] += 1
    return GL, GI

def bijection_check(n, rel, k):
    down = lower(n, rel)
    # lattice points of k L(P)
    Y = []
    for y in itertools.product(range(0, k*n+1), repeat=n):
        yy = (0,) + y
        if all(0 <= yy[b] - yy[a] <= k for b in range(1, n+1) for a in down[b]): Y.append(y)
    # good functions r
    R = []
    for r in itertools.product(range(k+1), repeat=n):
        rr = (-1,) + r
        q = {0: 0}; ok = True
        for b in range(1, n+1):
            vals = {q[a] + (1 if rr[a] > rr[b] else 0) for a in down[b]}
            if len(vals) > 1: ok = False; break
            q[b] = vals.pop()
        if ok: R.append((r, q))
    image = {tuple((k+1)*q[a] + r[a-1] for a in range(1, n+1)) for (r, q) in R}
    assert len(image) == len(R) and image == set(Y), (n, rel, k)
    return len(Y)

def all_posets(n):
    pairs = [(a, b) for a in range(1, n+1) for b in range(a+1, n+1)]
    seen = set()
    for mask in range(1 << len(pairs)):
        rel = frozenset(closure(n, [pairs[i] for i in range(len(pairs)) if mask >> i & 1]))
        if rel not in seen:
            seen.add(rel); yield rel

total = 0
for n in range(1, 7):
    cnt = 0
    for rel in all_posets(n):
        GL, GI = gen_funcs(n, rel)
        assert GL == GI, (n, sorted(rel), GL, GI)
        if n <= 4:
            for k in range(1, 4): bijection_check(n, rel, k)
        elif n == 5:
            bijection_check(n, rel, 1)
        # n = 6: generating functions only
        cnt += 1
    print(f"n={n}: all {cnt} naturally labelled posets pass (a)" + ("; bijection (b) checked" if n <= 5 else ""))
    total += cnt
random.seed(2026)
for n in (7,):
    for t in range(60):
        p = random.choice([0.2, 0.35, 0.5, 0.7])
        rel = closure(n, [(a, b) for a in range(1, n+1) for b in range(a+1, n+1) if random.random() < p])
        GL, GI = gen_funcs(n, rel)
        assert GL == GI
        total += 1
    print(f"n={n}: random posets pass (a)")
print("total posets checked:", total)
