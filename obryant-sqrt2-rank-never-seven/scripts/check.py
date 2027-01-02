from math import isqrt
from functools import cmp_to_key
def h(j): return isqrt(2*j*j)
def less(a,b):
    # {a√2} < {b√2} ⇔ (a-b)√2 < h(a)-h(b)
    d=a-b; e=h(a)-h(b)
    # compare d*√2 with e
    if d>=0 and e<=0: return False if (d>0 or e<0) else False
    if d<=0 and e>=0: return True if (d<0 or e>0) else False
    if d>0: return 2*d*d < e*e   # both positive
    return 2*d*d > e*e            # both negative
def frac_lt_v(j):  # {j√2} < 3-2√2  ⇔ (j+2)√2 < h+3
    return 2*(j+2)**2 < (h(j)+3)**2
def B(k): return sum(1 for j in range(1,k) if less(j,k))
# K0
cnt=0;K0=None
for j in range(1,100000):
    if frac_lt_v(j): cnt+=1
    if cnt>=8: K0=j+1;break
print("K0",K0)
prim=[k for k in range(1,K0) if not frac_lt_v(k)]
vals={}
for k in prim: vals.setdefault(B(k),k)
print(sorted(vals.items()))
print("7 attained?",7 in vals)
# sanity: check invariance B(k)=B(3k+2h) for k<200
import itertools
bad=[k for k in range(1,150) if B(k)!=B(3*k+2*h(k))]
print("invariance failures",bad)
