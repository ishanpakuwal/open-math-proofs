"""Checks of the sets behind Theorem 1(b) (Elkies' Conjecture B fails for ceil(sqrt k) <= n < k).

1. The explicit set of the Lean proof: on (Z/6)^k split coordinates into blocks {j : j // n = c};
   G = {0,1,2}; P(x) = some block has all coordinates in G;
   T_b = {x : P(x) <-> (sum x even <-> b)}. For k = 2..6 and n = ceil(sqrt k):
   one of T_true, T_false has 6^k/2 + 1 points and both have maximum induced degree <= n
   on the torus C6^k (hence on Z^k, since the lift keeps degrees).
2. Delta_3(2): the same set for k = 3, n = 2 has 109 = 216/2 + 1 points; written to delta3_2_set.txt.
"""
import itertools, math

def torus_sets(k, n):
    m = 6
    V = list(itertools.product(range(m), repeat=k))
    def P(x):
        blocks = {}
        for j in range(k):
            blocks.setdefault(j // n, []).append(x[j])
        return any(all(a < 3 for a in b) for b in blocks.values())
    out = {}
    for b in (True, False):
        T = {x for x in V if P(x) == ((sum(x) % 2 == 0) == b)}
        worst = 0
        for x in T:
            d = 0
            for i in range(k):
                for s in (1, -1):
                    y = list(x); y[i] = (y[i] + s) % m
                    d += tuple(y) in T
            worst = max(worst, d)
        out[b] = (T, worst)
    return out

for k in range(2, 7):
    n = math.isqrt(k - 1) + 1  # ceil(sqrt k)
    out = torus_sets(k, n)
    sizes = {b: len(T) for b, (T, w) in out.items()}
    worst = {b: w for b, (T, w) in out.items()}
    assert max(sizes.values()) == 6 ** k // 2 + 1 and min(sizes.values()) == 6 ** k // 2 - 1
    assert all(w <= n for w in worst.values())
    print(f"k={k}, n={n}: sizes {sizes}, max degrees {worst}, 6^k/2+1 = {6**k//2+1}")
    if k == 3:
        big = max(out.values(), key=lambda p: len(p[0]))[0]
        open("delta3_2_set.txt", "w").write(
            "# 109 residues x in (Z/6)^3; their lift to Z^3 has density 109/216 and max degree 2\n"
            + "\n".join(" ".join(map(str, x)) for x in sorted(big)) + "\n")
print("all checks passed")
