"""Numerical checks of the two counterexamples (point interactions) and of a smooth version."""
import numpy as np
from scipy.optimize import brentq, fsolve
from scipy.integrate import solve_ivp

def D(s, a, b, c):
    z = 2*s; X = np.exp(-z*a)
    return (z**2+b**2)*(z+c) - 2*c*b**2*X + b**2*(c-z)*X**2

def count(f, x0, x1, y1, n=40000):
    """zeros of f in the box x0<Re<x1, |Im|<y1, by the argument principle"""
    c = [x0-1j*y1, x1-1j*y1, x1+1j*y1, x0+1j*y1, x0-1j*y1]
    w = np.concatenate([np.linspace(p, q, n) for p, q in zip(c, c[1:])])
    v = f(w); return round(np.sum(np.angle(v[1:]/v[:-1]))/(2*np.pi))

print("1. V = i d(x+a) - d(x) - i d(x-a), a = 4 pi/(3 sqrt 3)")
a = 4*np.pi/(3*np.sqrt(3)); k = np.sqrt(3)/2
print("   |D| at k = sqrt(3)/2, outgoing and incoming:", abs(D(-1j*k, a, 1, -1)), abs(D(1j*k, a, 1, -1)))
x = brentq(lambda x: np.exp(-a*x)-1+x, .1, 1); print("   bound state energy:", -(x/2)**2)
print("   zeros of D with Re s > 1e-3 (box 5 x 10):", count(lambda s: D(s, a, 1, -1), 1e-3, 5, 5))

print("2. two singularities, a = 1")
def G(u):
    v = np.arccos(1/(2*np.cos(u))); return (np.pi+v)*np.sin(u)-(np.pi-u)*np.sin(v)
u = brentq(G, 1e-9, np.pi/3-1e-9); v = np.arccos(1/(2*np.cos(u)))
b = (np.pi-u)/np.sin(u); c = 2*b*(np.cos(u)-np.cos(v))
print("   beta, c =", b, c, " k1, k2 =", np.pi-u, np.pi+v)
print("   |D| at k1, k2:", abs(D(-1j*(np.pi-u), 1, b, c)), abs(D(-1j*(np.pi+v), 1, b, c)))

print("3. smooth version: delta replaced by a normalised Gaussian of width w (same a = 4 pi/(3 sqrt 3), V1 = -1)")
def jost(s, b, w, c=-1., a=a):
    g = lambda x: np.exp(-x*x/(2*w*w))/(w*np.sqrt(2*np.pi))
    L = a+9*w
    V = lambda x: c*g(x)+1j*b*(g(x+a)-g(x-a))
    r = solve_ivp(lambda x, y: [y[1], (s*s+V(x))*y[0]], (-L, L), [1+0j, s+0j], rtol=1e-9, atol=1e-11, max_step=w)
    return (r.y[1, -1]+s*r.y[0, -1])*np.exp(-s*2*L)   # zero iff the solution is exp(-s x) on the right
for w in (.1, .3):
    f = lambda p: (lambda F: [F.real, F.imag])(jost(-1j*p[0], p[1], w))
    k, b = fsolve(f, [np.sqrt(3)/2, 1.]); print(f"   w = {w}: singularity at k = {k:.6f}, V2 = {b:.6f}, residual {abs(jost(-1j*k, b, w)):.1e}")
    s = brentq(lambda s: jost(s, b, w).real, .1, 1); print(f"      real bound state E = {-s*s:.6f}, residual {abs(jost(s, b, w)):.1e}")
    F = np.vectorize(lambda s: jost(s, b, w))
    print("      eigenvalues with Re s > 0.02 (box 1.5 x 4):", count(F, .02, 1.5, 2, n=60))
