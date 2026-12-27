# Brute-force count of cds-sortable permutations (0 and n in different cycles of C = Y X,
# Adamyk et al. Thm 2.18) against the closed forms.
import itertools, math
def cnt(n):
    N = n + 1; c = 0
    for p in itertools.permutations(range(1, n + 1)):
        cyc = list(reversed(p)) + [0]          # Y = (a_n ... a_1 0)
        Y = {cyc[i]: cyc[(i + 1) % N] for i in range(N)}
        x = 0; same = False
        while True:
            x = Y[(x + 1) % N]                 # C = Y X, X = (0 1 ... n)
            if x == n: same = True
            if x == 0: break
        c += not same
    return c
def formula(n):
    if n % 2: k = (n - 1) // 2; return (k + 1) * math.factorial(2 * k)
    return math.factorial(n - 1) * (n * n + 3 * n - 2) // (2 * (n + 2))
for n in range(1, 11):
    print(n, cnt(n), formula(n))
