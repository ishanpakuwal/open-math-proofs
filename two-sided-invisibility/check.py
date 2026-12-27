"""Numerical check, independent of the Lean file (needs mpmath).
1. Common zeros of J_{nu+1} and J_{1-nu}.
2. Direct integration of -psi'' + v psi = k^2 psi across the layer: transfer matrix and R, T."""
from mpmath import mp, mpf, besselj, findroot, pi, exp, matrix, sqrt
mp.dps = 25

print("common zeros of J_(nu+1) and J_(1-nu), 1 < nu < 2")
sols = []
for guess in [(1.135, 5.3), (1.08, 8.53), (1.06, 11.7), (1.04, 14.9)]:
    s = findroot(lambda n, x: [besselj(n + 1, x), besselj(1 - n, x)], guess)
    nu, x = s
    assert 1 < nu < 2 and abs(besselj(nu + 1, x)) < 1e-18 and abs(besselj(1 - nu, x)) < 1e-18
    sols.append((nu, x)); print("  nu = %s   x = %s" % (mp.nstr(nu, 14), mp.nstr(x, 14)))
assert len({mp.nstr(s[1], 6) for s in sols}) == 4

def scatter(z, k0, L, k, steps=4000):
    """RK4 for (psi, psi') over [0, L], then left/right reflection and transmission."""
    h = mpf(L) / steps
    f = lambda x, p, q: (q, (z * exp(-2j * k0 * x) - k * k) * p)
    cols = []
    for (p, q) in [(mpf(1), 1j * k), (mpf(1), -1j * k)]:
        x = mpf(0)
        for _ in range(steps):
            a = f(x, p, q); b = f(x + h/2, p + h/2*a[0], q + h/2*a[1])
            c = f(x + h/2, p + h/2*b[0], q + h/2*b[1]); d = f(x + h, p + h*c[0], q + h*c[1])
            p += h/6*(a[0] + 2*b[0] + 2*c[0] + d[0]); q += h/6*(a[1] + 2*b[1] + 2*c[1] + d[1]); x += h
        A = (p + q / (1j * k)) / 2 * exp(-1j * k * L); B = (p - q / (1j * k)) / 2 * exp(1j * k * L)
        cols.append((A, B))
    (m11, m21), (m12, m22) = cols
    return -m21 / m22, m12 / m22, 1 / m22

mp.dps = 18
nu, x = sols[0]
for m in (1, 2):
    Rl, Rr, T = scatter(x * x, 1, m * pi, nu)
    print("layer of length %d pi, k = nu:   |R_left| = %s  |R_right| = %s  |T - 1| = %s" % (
        m, *[mp.nstr(abs(v), 3) for v in (Rl, Rr, T - 1)]))
    assert max(abs(Rl), abs(Rr), abs(T - 1)) < 1e-7
Rl, Rr, T = scatter(x * x, 1, pi, nu + mpf("0.05"))
print("for comparison, k = nu + 0.05: |R_left| = %s  |R_right| = %s  |T - 1| = %s" % tuple(
    mp.nstr(abs(v), 3) for v in (Rl, Rr, T - 1)))
print("all checks passed")
