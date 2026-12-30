"""Checks for: seven equidistant points in l_p^5 (Swanepoel, Arch. Math. 2004, "no examples for d = 5").

1. The exponent p* (root of G) and the 21 distances of the explicit configuration, 60 digits.
2. The family for 1 < p <= p*: for sample p, solve for lambda, build u, v by rotation, check 21 distances.
3. Interval arithmetic: G(p) < 0 on [log2(5/2), p* - 1e-8], so the lower endpoint
   lambda^p = 2^(p-1) gives g < 0 there (used for the middle range of the family).
"""
import itertools
from mpmath import mp, mpf, findroot, iv, log, cos, sin, pi, diff

mp.dps = 60

def G(p):
    A = 2**p - mpf(3)/2; B = 2**p - mpf(5)/2
    return 1 + (A**(1/p) + B**(1/p))**p - 2**p

def dist(x, y, p):
    return sum(abs(a - b)**p for a, b in zip(x, y))**(1/p)

def config(p, u, v, mu, rho, b):
    A = [(mu, u[0], u[1], 0, 0), (mu, -u[0], -u[1], 0, 0), (-mu, v[0], v[1], 0, 0), (-mu, -v[0], -v[1], 0, 0)]
    C = [(0, 0, 0, 0, rho), (0, 0, 0, 1, -b), (0, 0, 0, -1, -b)]
    return A + C

def check_all(P, p):
    ds = [dist(P[i], P[j], p) for i, j in itertools.combinations(range(7), 2)]
    return max(abs(d - 2) for d in ds)

# 1. explicit p*
ps = findroot(G, mpf('1.43'))
m = mpf(2)**(-1/ps)
rho = (2**ps - mpf(3)/2)**(1/ps); b = (2**ps - mpf(5)/2)**(1/ps)
P = [(m, m, m, 0, 0), (m, -m, -m, 0, 0), (-m, -m, m, 0, 0), (-m, m, -m, 0, 0),
     (0, 0, 0, 0, rho), (0, 0, 0, 1, -b), (0, 0, 0, -1, -b)]
print("p* =", mp.nstr(ps, 30))
print("explicit configuration: max |distance - 2| =", mp.nstr(check_all(P, ps), 5))
assert check_all(P, ps) < mpf(10)**-50

# 2. family
def uv(p, theta):
    a, c = cos(theta), sin(theta)
    n = (abs(a)**p + abs(c)**p)**(1/p)
    a, c = a/n, c/n
    return (a, c), (-c, a)
def lam_p(p, theta):
    u, v = uv(p, theta)
    return abs(u[0] + v[0])**p + abs(u[1] + v[1])**p
def g(p, L):  # L = lambda^p
    R = 2**p - 2 + L / 2**p
    r = R**(1/p); bb = (R - 1)**(1/p)
    return 1 + (r + bb)**p - 2**p
for p in [mpf('1.02'), mpf('1.1'), mpf('1.2'), mpf('1.3'), mpf('1.38'), mpf('1.42')]:
    # find L with g = 0 (R >= 1), then theta with lam_p = L
    Lmin = max(2**(p - 1), 2**p * (3 - 2**p))
    lo, hi = Lmin, mpf(2)
    for _ in range(200):
        mid = (lo + hi) / 2
        if g(p, mid) < 0: lo = mid
        else: hi = mid
    L = lo
    tl, th = mpf(0), pi / 4   # lam_p(0) = 2, lam_p(pi/4) = 2^(p-1)
    for _ in range(200):
        tm = (tl + th) / 2
        if lam_p(p, tm) > L: tl = tm
        else: th = tm
    u, v = uv(p, tl)
    mu = (1 - L / 2**p)**(1/p)
    R = 2**p - 2 + L / 2**p
    Pf = config(p, u, v, mu, R**(1/p), (R - 1)**(1/p))
    err = check_all(Pf, p)
    print(f"p = {mp.nstr(p,4)}: lambda^p = {mp.nstr(L,12)}, max |distance - 2| = {mp.nstr(err,3)}")
    assert err < mpf(10)**-40

# 3. interval arithmetic on [log2(5/2), p*]
iv.dps = 40
def Giv(p):
    A = iv.mpf(2)**p - iv.mpf(3)/2; B = iv.mpf(2)**p - iv.mpf(5)/2
    return 1 + (A**(1/p) + B**(1/p))**p - iv.mpf(2)**p
a = log(mpf(5)/2, 2) + mpf(10)**-12   # B > 0 needs p > log2(5/2)
end = ps - mpf(10)**-8
def certify(lo, hi, depth=0):
    if Giv(iv.mpf([lo, hi])).b < 0:
        return 1
    if depth > 60:
        raise RuntimeError("no certificate near %s" % lo)
    mid = (lo + hi) / 2
    return certify(lo, mid, depth + 1) + certify(mid, hi, depth + 1)
pieces = certify(a, end)
print(f"interval arithmetic: G < 0 on [log2(5/2)+1e-12, p*-1e-8] ({pieces} boxes)")
print("all checks passed")
