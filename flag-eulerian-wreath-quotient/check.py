"""Check F_n^alpha(x) = A_n(x) * (1 + x + ... + x^(alpha-1))^(n-1)
(Hedmark-Hettle-Olsen, arXiv:1611.06259), and the bijection h <-> (w, c, gaps) used in the proof.
F_n^alpha = sum over colored permutations w_1^{c_1} ... w_n^{c_n} with c_n = 0 of x^fdes,
fdes = alpha*#{i: c_i = c_{i+1}, w_i > w_{i+1}} + alpha*#{i: c_i < c_{i+1}} + c_1."""
import itertools
from collections import Counter

def polymul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b): r[i+j] += u*v
    return r

def eulerian(n):
    C = Counter(sum(w[i] > w[i+1] for i in range(n-1)) for w in itertools.permutations(range(n)))
    return [C[k] for k in range(n)]

def fdes(w, c, a):
    n = len(w)
    return (a*sum(1 for i in range(n-1) if c[i] == c[i+1] and w[i] > w[i+1])
            + a*sum(1 for i in range(n-1) if c[i] < c[i+1]) + c[0])

def F(n, a):
    C = Counter()
    for w in itertools.permutations(range(1, n+1)):
        for cols in itertools.product(range(a), repeat=n-1):
            C[fdes(w, list(cols)+[0], a)] += 1
    return [C[k] for k in range(a*(n-1)+1)]

for a in range(1, 6):
    for n in range(1, 8 if a <= 2 else (7 if a == 3 else 6)):
        rhs = eulerian(n)
        for _ in range(n-1): rhs = polymul(rhs, [1]*a)
        lhs = F(n, a)
        assert lhs == rhs, (n, a, lhs, rhs)
        # unimodality / log-concavity of the product
        assert all(lhs[i]**2 >= lhs[i-1]*lhs[i+1] for i in range(1, len(lhs)-1))
        assert lhs == lhs[::-1]
    print(f"alpha={a}: identity, palindromicity and log-concavity checked for n <= {n}")

# the bijection behind the proof: h: [n] -> {0..m}  <->  (w, c, t), t_i >= 0, slack values
def to_triple(h, a):
    n = len(h)
    w = sorted(range(1, n+1), key=lambda j: (h[j-1], j))
    hv = [h[j-1] for j in w]
    c = [(hv[-1] - v) % a for v in hv]
    return tuple(w), tuple(c), hv
for a in (2, 3):
    for n in (3, 4):
        for m in range(0, 5):
            seen = set(); stat = Counter()
            for h in itertools.product(range(m+1), repeat=n):
                w, c, hv = to_triple(h, a)
                S = fdes(w, c, a)
                # minimal value of hv[-1] given (w, c) is exactly S; slack is a multiple of... check
                gmin = sum(((c[i]-c[i+1]) % a) + (a if (c[i] == c[i+1] and w[i] > w[i+1]) else 0) for i in range(n-1))
                assert gmin == S and hv[-1] - hv[0] >= S and (hv[-1] - hv[0] - S) % a == 0
                stat[(w, c)] += 1
print("bijection invariants checked (alpha = 2, 3; n = 3, 4; m <= 4)")
