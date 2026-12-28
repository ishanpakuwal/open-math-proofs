"""Exact check of Conjecture 9.1 of Cachazo and Early (arXiv:2003.07958), written from the paper's definitions.
I_a and I_b are built twice: from the paper's decomposition of J into cyclic intervals, and as in the Lean file."""
import itertools, sys
from fractions import Fraction as Q

def kin(k, n):                              # eq. (2.2); each value is a coefficient vector in x_1..x_{n-1}
    N, s = n-1, {}
    def add(I, plus, minus):
        w = s.setdefault(frozenset(I), [0]*N); w[plus % N] += 1; w[minus % N] -= 1
    for i in range(N):
        add([(i+r) % N + 1 for r in range(k)], i, i+k-1)
        add([(i+r) % N + 1 for r in range(k-1)] + [n], i+k-1, i-1)
    return s

def L(j, v, n): return sum(t*v[(j+t-1) % n] for t in range(1, n))   # x_{j+1} + 2x_{j+2} + ... + (n-1)x_{j-1}

def eta(J, s, n):
    out = [Q(0)]*(n-1)
    for I, c in s.items():
        v = [(i in I)-(i in J) for i in range(1, n+1)]
        m = min(L(j, v, n) for j in range(1, n+1))
        out = [o - Q(m*a, n) for o, a in zip(out, c)]
    return out

def paper(J, n, k):                         # blocks (C, I): a cyclic interval I with the gap C before it
    pred = lambda j: (j-2) % n + 1
    blocks = []
    for j in [j for j in J if pred(j) not in J]:
        I = [j]
        while I[-1] % n + 1 in J: I.append(I[-1] % n + 1)
        C, c = [], pred(j)
        while c not in J: C.insert(0, c); c = pred(c)
        blocks.append((C, I))
    b = next(a for a, (C, I) in enumerate(blocks) if n in C+I)
    i0 = (blocks[(b+1) % len(blocks)][0])[0]
    return {i0+r for r in range(k-len(blocks[b][1]))}, set(J)-set(blocks[b][1]), len(blocks)

def lean(J, n):
    f = next(i for i in range(1, n+2) if i not in J and (n in J or any(j < i for j in J)))
    blk = {j for j in J if j < f or all(t in J for t in range(j, n+1))}
    return set(range(f, f+len(J)-len(blk))), set(J)-blk

def run(k, n):
    s, count = kin(k, n), 0
    for j in range(1, n+1): assert not any(sum(c[a] for I, c in s.items() if j in I) for a in range(n-1))
    for J in itertools.combinations(range(1, n+1), k):
        A, B, blocks = paper(J, n, k)
        if blocks > 1: assert (A, B) == lean(J, n); count += 1
        else: A, B = lean(J, n); assert A == B == set()
        assert max(A | B | {1}) <= n-1
        assert eta(J, s, n) == [(i in A)-(i in B) for i in range(1, n)]
        assert all(i < j for i in A-B for j in B-A)
    return count

ex = {(9, (2,4,7,8)): ({3,4,5}, {4,7,8}), (6, (1,4,5)): ({2,3}, {4,5})}
for (n, J), v in ex.items(): assert paper(J, n, len(J))[:2] == v
A, B, _ = paper((1,3,6,8), 9, 4); assert (A-B, B-A) == ({2,4}, {6,8})
# for (2,6), J = {2,5} the paper lists {3,4} and {4,5}; its own definition gives {3} and {5}, the same difference
A, B, _ = paper((2,5), 6, 2); assert (A, B) == ({3}, {5})
print("the paper's worked examples agree")
for k, n in [(2,4),(2,5),(2,6),(2,7),(2,8),(3,5),(3,6),(3,7),(3,8),(3,9),(4,6),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,8),(6,9)]:
    print((k, n), "all", run(k, n), "nonfrozen J agree, frozen J give 0")
