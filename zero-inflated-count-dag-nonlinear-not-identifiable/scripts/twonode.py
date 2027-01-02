# Two-node nonlinear zero-inflated Poisson DAG, X1 -> X2, whose law is also a nonlinear ZIP DAG X2 -> X1.
from mpmath import mp, mpf, exp, factorial, log
mp.dps = 50
def zip_pmf(x, pi, lam):
    pois = exp(-lam) * lam**x / factorial(x)
    return pi + (1 - pi) * pois if x == 0 else (1 - pi) * pois
pi1, lam1 = mpf('0.5'), mpf(1)                  # X1 root
pi2 = {0: mpf('0.3'), 1: mpf('0.5')}; lam2 = mpf(2)  # X2 | X1: zero-inflation depends on 1{X1 != 0}
N = 80
def p(x1, x2): return zip_pmf(x1, pi1, lam1) * zip_pmf(x2, pi2[int(x1 != 0)], lam2)
tot = sum(p(a, b) for a in range(N) for b in range(N)); print('total mass', tot)
# reversed model: X2 root ZIP(pibar, lam2); X1 | X2=x ZIP(pi1'(1{x!=0}), lam1)
P1nz = 1 - zip_pmf(0, pi1, lam1)
pibar = (1 - P1nz) * pi2[0] + P1nz * pi2[1]
def solve_pi(pzero, lam):   # ZIP with P(0)=pzero and Poisson(lam) tail: pi = (pzero - e^-lam)/(1 - e^-lam)
    return (pzero - exp(-lam)) / (1 - exp(-lam))
pstar = {}
for b in (0, 1):
    x2 = 0 if b == 0 else 1
    m = sum(p(a, x2) for a in range(N))
    pstar[b] = solve_pi(p(0, x2) / m, lam1)
print('pibar', pibar, 'pi1* given X2=0 and X2!=0:', pstar[0], pstar[1])
err = 0
for a in range(40):
    for b in range(40):
        q = zip_pmf(b, pibar, lam2) * zip_pmf(a, pstar[int(b != 0)], lam1)
        err = max(err, abs(q - p(a, b)) / p(a, b))
print('max relative difference of the two joints', err)
# dependence: P(X2=0 | X1=0) vs P(X2=0 | X1 != 0)
print('P(X2=0|X1=0)', zip_pmf(0, pi2[0], lam2), 'P(X2=0|X1!=0)', zip_pmf(0, pi2[1], lam2))
print('logit pi1*:', log(pstar[0]/(1-pstar[0])), log(pstar[1]/(1-pstar[1])))
# general condition check: pi* > 0 iff A1(x)/A0(x) < z1/((1-pi1) e^{-lam1}) for x = 0 and x >= 1
z1 = zip_pmf(0, pi1, lam1)
bound = z1 / ((1 - pi1) * exp(-lam1))
r0 = zip_pmf(0, pi2[1], lam2) / zip_pmf(0, pi2[0], lam2); r1 = (1 - pi2[1]) / (1 - pi2[0])
print('bound', bound, 'ratio at 0', r0, 'ratio at x>=1', r1)
