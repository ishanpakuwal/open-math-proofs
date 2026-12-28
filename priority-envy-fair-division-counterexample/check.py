"""Exact brute-force check of the example (standard library only)."""
from itertools import product, permutations
u = ((3, 3, 3, 4, 3), (2, 1, 1, 3, 2), (4, 3, 3, 2, 4))
n, m = 3, 5
allocs = []
for a in product(range(n), repeat=m):
    v = [[sum(u[i][g] for g in range(m) if a[g] == k) for k in range(n)] for i in range(n)]
    allocs.append((a, v))
profiles = {tuple(v[i][i] for i in range(n)) for _, v in allocs}
def ef1(a, v):
    return all(v[i][k] - max([u[i][g] for g in range(m) if a[g] == k] + [0]) <= v[i][i]
               for i in range(n) for k in range(n))
def po(v):
    s = tuple(v[i][i] for i in range(n))
    return not any(t != s and all(x >= y for x, y in zip(t, s)) for t in profiles)
good = [(a, v) for a, v in allocs if ef1(a, v) and po(v)]
print("allocations:", len(allocs), " EF1:", sum(ef1(a, v) for a, v in allocs), " EF1 and PO:", len(good))
for a, v in good:
    print(" bundles", [[g + 1 for g in range(m) if a[g] == k] for k in range(n)], "own values", [v[i][i] for i in range(n)],
          "envy", [f"{i+1}->{k+1}" for i in range(n) for k in range(n) if v[i][k] > v[i][i]])
for p in permutations(range(n)):
    c = sum(all(v[p[x]][p[y]] <= v[p[x]][p[x]] for x in range(n) for y in range(x + 1, n)) for _, v in good)
    print("priority order", [x + 1 for x in p], "EF1+PO allocations respecting it:", c)
top = [(a, v) for a, v in allocs if ef1(a, v) and all(v[i][k] <= v[i][i] for i in range(n) for k in range(i + 1, n))]
print("EF1 allocations respecting 1>2>3 (all are Pareto dominated):")
for a, v in top:
    s = [v[i][i] for i in range(n)]
    d = next((b, [w[i][i] for i in range(n)]) for b, w in allocs if [w[i][i] for i in range(n)] != s and all(w[i][i] >= s[i] for i in range(n)))
    f = lambda a: [[g + 1 for g in range(m) if a[g] == k] for k in range(n)]
    print(" ", f(a), s, "dominated by", f(d[0]), d[1])
