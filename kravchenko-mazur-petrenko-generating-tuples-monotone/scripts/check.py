# Checks for the monotonicity of gen_{k,n}(q) (Kravchenko-Mazur-Petrenko, Question 8.5).
# 1. Brute force: g_{2,2}(q) for q = 2, 3 (pairs generating M_2(F_q)) against the paper's formula.
# 2. The inequality R(q) = (1+1/q)^(n^2+1) * c(q) * (1 - B(q+1)) > 1 used in the proof,
#    with the exact union bound B, for n = 2..12 and q = 2..5000 (k = 2 is the worst case).
from fractions import Fraction as Fr
from itertools import product
from math import prod

def gen_pairs_M2(p):
    # count pairs (A,B) of 2x2 matrices over F_p generating M_2(F_p): det(AB-BA) != 0 (paper Prop 8.6)
    mats = list(product(range(p), repeat=4))
    cnt = 0
    for a in mats:
        for b in mats:
            ab = [(a[0]*b[0]+a[1]*b[2]) % p, (a[0]*b[1]+a[1]*b[3]) % p, (a[2]*b[0]+a[3]*b[2]) % p, (a[2]*b[1]+a[3]*b[3]) % p]
            ba = [(b[0]*a[0]+b[1]*a[2]) % p, (b[0]*a[1]+b[1]*a[3]) % p, (b[2]*a[0]+b[3]*a[2]) % p, (b[2]*a[1]+b[3]*a[3]) % p]
            n = [(x-y) % p for x, y in zip(ab, ba)]
            if (n[0]*n[3]-n[1]*n[2]) % p: cnt += 1
    return cnt

for p in (2, 3):
    g = gen_pairs_M2(p)
    pgl = (p*p-1)*(p*p-p)//(p-1)
    formula = p**3*(p**2-1)*(p**2-p)//(p**2-1)   # gen_{m,2}(q) = q^{2m-1}(q^m-1)(q^m-q)/(q^2-1), m=2
    print("q=%d: generating pairs %d, gen = %s, formula %d" % (p, g, Fr(g, pgl), formula))

def phi(Q, T=60): return prod(1-Q**-i for i in range(1, T))
def c(q, T=60): return prod(1-q**-i for i in range(2, T))
def B(Q, n, k=2):
    e = k-1
    s = sum(Q**(-e*d*(n-d)) for d in range(1, n))/phi(Q)
    pr = [r for r in range(2, n+1) if n % r == 0 and all(r % t for t in range(2, r))]
    return s + sum(Q**(-e*n*n*(1-1/r)) for r in pr)/phi(Q*Q)
worst = min(((1+1/q)**(n*n+1)*c(q)*(1-B(q+1, n)), n, q) for n in range(2, 13) for q in range(2, 5001))
print("min R(q) over n=2..12, q=2..5000:", worst)
