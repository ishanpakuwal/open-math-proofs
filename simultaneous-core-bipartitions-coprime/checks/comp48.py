# Builds every bicore in C(s|0,a) ∩ C(t|0,a) from the composition model of the proof
# (base-runner-0 compositions k satisfying the congruence, marked set A in supp k),
# constructs lambda and mu as beta-sets, checks the containment conditions of Fayers'
# Prop 2.7, checks the size identity |mu| = |lambda| + sum_{A'} x(r) + a(1-a)/2,
# and compares the exact average with Conjecture 4.8 and the count with the formula.
import itertools, sys
from fractions import Fraction
from math import gcd, factorial
def comps(n, parts):
    if parts == 1: yield (n,); return
    for i in range(n+1):
        for r in comps(n-i, parts-1): yield (i,)+r
def size_from_sset(x, s):
    # 2 s |lam| = sum x^2 - sum r^2
    v = sum(xx*xx for xx in x) - sum(r*r for r in range(s))
    assert v % (2*s) == 0
    return v // (2*s)
def beta_from_sset(x, s, lo):
    return frozenset(y for y in range(lo, max(x)+1) if y < x[y % s])
def ok_contain(Bl, Bm, shift_hi, shift_lo, lo):
    # Bl+shift_hi ⊇ Bm ⊇ Bl+shift_lo, compared on a window well above lo
    W = range(lo+60, lo+400)
    up = {y+shift_hi for y in Bl}; dn = {y+shift_lo for y in Bl}
    return all((y in Bm) <= (y in up) and (y in dn) <= (y in Bm) for y in W)
def run(s, t, a, full=True):
    tot = Fraction(0); cnt = 0
    for k in comps(t, s):
        c = sum((s-1-j)*k[j] for j in range(s)) - (t-1)*(s-1)//2
        if c % s: continue
        X = [c]
        for j in range(s-1): X.append(X[-1] + t - s*k[j])
        x = [0]*s
        for i in range(s): x[(i*t) % s] = X[i]
        assert sum(x) == s*(s-1)//2
        szl = size_from_sset(x, s)
        supp = [i for i in range(s) if k[i] >= 1]
        for A in itertools.combinations(supp, a):
            runners = [((i+1)*t) % s for i in A]
            yp = list(x)
            for r in runners: yp[r] += s
            y = [yp[(j+a) % s] - a for j in range(s)]
            szm = size_from_sset(y, s)
            assert 2*(szm - szl) == 2*sum(x[r] for r in runners) + a*(1-a)
            if full:
                lo = -200
                Bl = beta_from_sset(x, s, lo); Bm = beta_from_sset(y, s, lo)
                ea, et = (-a) % s, (-a) % t
                assert ok_contain(Bl, Bm, ea, ea-s, lo) and ok_contain(Bl, Bm, et, et-t, lo)
            tot += szl + szm; cnt += 1
    pred = Fraction((s-1)*(t-1)*(s+t-2*a+1) - 2*a*a + 2*a, 12)
    cpred = factorial(s+t-a-1) // (factorial(a)*factorial(s-a)*factorial(t-a))
    return cnt, tot/cnt, cnt == cpred, tot/cnt == pred
bad = 0; n = 0
for s in range(2, 8):
    for t in range(s+1, 13):
        if gcd(s, t) != 1: continue
        for a in range(s):
            cnt, avg, okc, oka = run(s, t, a, full=(s <= 5 and t <= 8))
            n += 1; bad += (not okc) or (not oka)
            print(s, t, a, cnt, avg, okc, oka)
print("cases", n, "bad", bad)
