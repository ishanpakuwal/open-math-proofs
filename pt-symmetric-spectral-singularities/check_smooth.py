"""Numerical check of the smooth counterexample V = -fEven + i fOdd (formulas as in SmoothPT.lean)."""
import numpy as np
from scipy.integrate import solve_ivp
def V(x):
    S, T = 1/np.cosh(x), np.tanh(x); q = 100*S**4-100*S**2+169
    fe = S**2*(15210000*S**8-34800000*S**6+11159800*S**4+41588000*S**2+5942209)/(676*q**2)
    fo = S*T*(30000*S**8-50000*S**6+306400*S**4-300700*S**2+129389)/(2*q**2)
    return -fe+1j*fo
def J(s, L=14):
    """start with exp(sx) on the left; zero iff the solution is a multiple of exp(-sx) on the right"""
    r = solve_ivp(lambda x, y: [y[1], -2*s*y[1]+V(x)*y[0]], (-L, L), [1+0j, 0j], rtol=1e-9, atol=1e-11)
    w, wp = r.y[:, -1]; return w+wp/(2*s)
x = np.linspace(-15, 15, 3001)
print("range of Re V:", V(x).real.min(), V(x).real.max())
print("bound state at E = -144/169, residual:", abs(J(12/13)))
print("spectral singularity at k = 5/13, residual outgoing, incoming:", abs(J(-5j/13)), abs(J(5j/13)))
x0, x1, y1 = .02, 2.5, 2.5
c = [x0-1j*y1, x1-1j*y1, x1+1j*y1, x0+1j*y1, x0-1j*y1]
w = np.concatenate([np.linspace(p, r, 250) for p, r in zip(c, c[1:])])
v = np.array([J(s) for s in w]); a = np.angle(v[1:]/v[:-1])
print("eigenvalues E = -s^2 with 0.02 < Re s < 2.5, |Im s| < 2.5:", round(a.sum()/2/np.pi), "(largest phase step", round(abs(a).max(), 2), ")")
