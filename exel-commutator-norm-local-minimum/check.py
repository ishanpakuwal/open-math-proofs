# Numerical and exact checks for the counterexample to Exel's Conjecture 5.5 (Soft Torus II).
import numpy as np
from scipy.linalg import expm
w = np.exp(2j*np.pi/3)
u0 = np.diag([1, w, w*w, 1]).astype(complex)
v0 = np.zeros((4, 4), complex); v0[1, 0] = v0[2, 1] = v0[0, 2] = 1; v0[3, 3] = 1
def off(a):
    M = np.zeros((4, 4), complex); M[:3, 3] = a; M[3, :3] = np.conj(a); return M
def herm3(p):
    M = np.zeros((4, 4), complex)
    M[0, 0], M[1, 1], M[2, 2] = p[0], p[1], p[2]
    M[0, 1] = p[3]+1j*p[4]; M[0, 2] = p[5]+1j*p[6]; M[1, 2] = p[7]+1j*p[8]
    M[1, 0] = np.conj(M[0, 1]); M[2, 0] = np.conj(M[0, 2]); M[2, 1] = np.conj(M[1, 2]); return M
a = 1j*np.ones(3); b = np.ones(3)          # first-order coupling of the 3x3 block with the 1x1 block
def family(t, p):
    u = u0 @ expm(1j*(t*off(a) + t*t*herm3(p[:9])))
    v = v0 @ expm(1j*(t*off(b) + t*t*herm3(p[9:])))
    return u, v
def schur(t, p):
    u, v = family(t, p); g = u@v@u.conj().T@v.conj().T; X = g + g.conj().T + np.eye(4)
    return (X[:3, :3] - np.outer(X[:3, 3], X[3, :3])/X[3, 3])/t**2
t = 1e-4
Y0 = schur(t, np.zeros(18))
print("trace of second-order Schur complement:", np.trace(Y0).real, " exact 6*sqrt(3)-3 =", 6*np.sqrt(3)-3)
# solve for the order-t^2 block corrections D, E that make the Schur complement scalar
cols = [schur(t, np.eye(18)[k]) - Y0 for k in range(18)]
vec = lambda M: np.concatenate([M.real.ravel(), M.imag.ravel()])
A = np.array([vec(c) for c in cols]).T
c = np.trace(Y0).real/3
p = np.linalg.lstsq(A, vec(c*np.eye(3) - Y0), rcond=None)[0]
print("D, E parameters:", np.round(p, 6))
print("predicted slope -(1 - 1/(2 sqrt 3)) =", -(1 - 1/(2*np.sqrt(3))))
for tt in [0.1, 0.03, 0.01, 0.003, 0.001]:
    u, v = family(tt, p)
    nr = np.linalg.norm(u@v - v@u, 2)
    print(f"t={tt}:  ||uv-vu|| - sqrt(3) = {nr-np.sqrt(3):.3e},  divided by t^2: {(nr-np.sqrt(3))/tt**2:.5f}")
