"""General k: checks the closed-form inequality G_k(n) and the k = 4 small counts.
Usage: python3 -I check_k.py   (needs sympy; reads k4_counts.log made by run4.sh with allowed.c)"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f import a, psi, bp
def allow(n, k): return int(sum(bp(n, j) for j in range(2, k+1)))          # Theorem 6.9
def G(n, k):
    Imax = a(n, k) + (k-1)*k**(n-2)                                           # Theorem 4.7, largest case
    Th = 2*sum(k**(n-1-2*c)*psi(k, c) for c in range(1, (n-1)//2+1))
    X = n*(k-2)**(n-2)
    return bool(Imax + Th + X <= 2*allow(n, k))
def crit(n, k): return n-1 >= k*math.log(9*(n+k))
ok = True
# k = 4: closed form from n = 12 up to where the criterion takes over
n1 = min(n for n in range(3, 500) if crit(n, 4))
for n in range(12, n1+1):
    if not G(n, 4): ok = False; print('G fails', n)
print('k=4: G holds for 12 <=', 'n <=', n1, '; criterion holds from', n1)
# k = 5: closed form from n = 16 up to the criterion
n5 = min(n for n in range(3, 500) if crit(n, 5))
if not all(G(n, 5) for n in range(16, n5+1)): ok = False; print('G fails for k = 5')
print('k=5: G holds for 16 <= n <=', n5)
# k = 4: exact counts for n <= 11
L = [l.split() for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'k4_counts.log'))]
d = {(int(n), s): int(c) for n, s, c in L}
for n in range(3, 12):
    A4 = allow(n, 4)
    if d[(n, '++++')] != A4: ok = False; print('formula mismatch', n)
    mx = max(c for (m, s), c in d.items() if m == n and len(set(s)) > 1)
    if mx > A4: ok = False
    print(n, '|Allow(S4)|', A4, 'largest mixed', mx)
# the corollary n >= k(2 ln k + 8) implies the criterion (spot check; the proof is in the write-up)
for k in list(range(3, 200)) + [10**3, 10**4, 10**6]:
    n = math.ceil(k*(2*math.log(k)+8))
    if not crit(n, k): ok = False; print('corollary fails', k)
print('ALL CHECKS PASSED' if ok else 'SOME CHECK FAILED')
