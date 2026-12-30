"""Checks for the Hillar-Johnson generalized symmetric word note (sympy + numpy/scipy)."""
import sympy as sp, numpy as np
from scipy.optimize import least_squares
from scipy.linalg import expm
# 1. exact formulas for W = A s A^2 s A, A = [[a, b+iz],[b-iz, d]] Hermitian, s = swap
a, b, d, z = sp.symbols('a b d z', real=True)
A = sp.Matrix([[a, b + sp.I*z], [b - sp.I*z, d]]); s = sp.Matrix([[0, 1], [1, 0]])
W = (A*s*A*A*s*A).expand()
print("W11 - W22 =", sp.factor(sp.expand(W[0, 0] - W[1, 1])))
print("W12       =", sp.factor(sp.expand(W[0, 1])))
assert sp.expand(W[0, 0] - W[1, 1] - 4*b**2*(a**2 - d**2)) == 0
assert sp.expand(W[0, 1] - 2*b*(a + d)*(a*d + (b + sp.I*z)**2)) == 0
# 2. non-properness: A = diag(L, 1/L) gives W = I for every L
L = sp.symbols('L', positive=True)
assert sp.simplify(sp.diag(L, 1/L)*s*sp.diag(L, 1/L)**2*s*sp.diag(L, 1/L) - sp.eye(2)) == sp.zeros(2)
# 3. numerics: diag(1,4) unreachable; generic targets reachable
rng = np.random.default_rng(0)
def herm(v): return np.array([[v[0], v[1] + 1j*v[2]], [v[1] - 1j*v[2], v[3]]])
def solve(P, C, p1, p2, tries=200):
    def f(v):
        A = expm(herm(v)); R = np.linalg.matrix_power(A, p1) @ C @ np.linalg.matrix_power(A, p2) @ C.conj().T @ np.linalg.matrix_power(A, p1) - P
        return np.array([R[0, 0].real, R[1, 1].real, R[0, 1].real, R[0, 1].imag])
    best = np.inf
    for _ in range(tries):
        r = least_squares(f, rng.normal(size=4)); best = min(best, np.abs(r.fun).max())
        if best < 1e-9: break
    return best
sw = np.array([[0, 1], [1, 0]], complex)
print("A s A^2 s A = diag(1,4): best residual", solve(np.diag([1, 4.]).astype(complex), sw, 1, 2))
# positive side: p2 < 2 p1, C with 0 in F(C) (swap and a random non-normal one)
Cr = np.array([[0, 2], [0.5, 1j]], complex)   # e1* Cr e1 = 0, so 0 in F(Cr)
worst = 0
for C in [sw, Cr]:
    for p1, p2 in [(1, 1), (2, 1), (2, 3)]:
        for _ in range(5):
            X = rng.normal(size=(2, 2)) + 1j*rng.normal(size=(2, 2)); P = X @ X.conj().T + 0.1*np.eye(2)
            worst = max(worst, solve(P, C, p1, p2))
print("p2 < 2 p1, random P: worst residual", worst)
assert worst < 1e-8
print("ALL CHECKS PASSED")
