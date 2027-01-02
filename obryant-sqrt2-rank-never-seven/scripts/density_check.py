"""Checks for the density remark in writeup.md.
1. The pairing k -> k1 (value -(conjugate of {k sqrt2}) rescaled by powers of 3-2sqrt2 into (v,1))
   is an involution on indices with {k sqrt2} > v and preserves B (exact integer arithmetic, k < 400).
2. Counts of primitive indices with B <= M and of missing values (floating point, long double).
"""
from math import isqrt
from decimal import Decimal, getcontext
getcontext().prec = 60
R = Decimal(2).sqrt(); V = 3 - 2*R
s = lambda j: isqrt(2*j*j)
def less(a, b):   # {a sqrt2} < {b sqrt2}, exact: (a-b) sqrt2 < s(a)-s(b)
    d, e = a - b, s(a) - s(b)
    if d < 0: return e >= 0 or e*e < 2*d*d
    return e > 0 and 2*d*d < e*e
def B(k): return sum(1 for j in range(1, k) if less(j, k))
def small(k):    # {k sqrt2} < v  <=>  (k+2) sqrt2 < s(k)+3
    d, e = k + 2, s(k) + 3
    return e > 0 and 2*d*d < e*e
def partner(k):
    a, b = s(k), k                 # -(conjugate of z0) = s(k) + k sqrt2
    while a + b*R > 1: a, b = 3*a - 4*b, 3*b - 2*a
    assert V < a + b*R < 1 and b > 0
    return b
fixed = []; n = 0
for k in range(1, 400):
    if small(k): continue
    k1 = partner(k); n += 1
    assert not small(k1) and partner(k1) == k and B(k1) == B(k)
    if k1 == k: fixed.append(k)
print("primitive k < 400:", n, "pairing is a B-preserving involution; fixed points:", fixed)

import numpy as np
from sortedcontainers import SortedList
M = 100000
r2 = np.sqrt(np.longdouble(2)); v = 3 - 2*r2
K = int(M/float(v)) + 200
fr = (np.arange(1, K+1, dtype=np.longdouble)*r2) % 1
sl = SortedList(); prim = 0; att = np.zeros(M+1, bool)
for i in range(K):
    f = float(fr[i]); b = sl.bisect_left(f); sl.add(f)
    if fr[i] > v and b <= M: prim += 1; att[b] = True
print("M =", M, "primitive k with B <= M:", prim, "ratio", prim/M, "ln(3+2sqrt2) =", float(np.log(3+2*np.sqrt(2))))
print("attained values <= M:", int(att.sum()), "missing:", M+1-int(att.sum()))
