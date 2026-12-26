"""Checks the closed form of the three-copy estimation fidelity of the qutrit SICs against a direct computation."""
import itertools, math
import numpy as np
from collections import Counter
w = np.exp(2j * np.pi / 3); X = np.roll(np.eye(3), 1, axis=0); Z = np.diag([1, w, w * w])
def sic(phi):
    v = np.array([0, 1, -np.exp(1j * phi)]) / 2 ** .5
    V = [np.linalg.matrix_power(X, j) @ np.linalg.matrix_power(Z, k) @ v for j in range(3) for k in range(3)]
    return [np.outer(u, u.conj()) / 3 for u in V]
def Q_partial_trace(A, B, C):
    """Definition (33), (36): 4! tr_123 [P_sym (A x B x C x 1)], from the 24 permutations."""
    T = np.zeros((3, 3), complex); M = [A, B, C, np.eye(3)]
    for s in itertools.permutations(range(4)):
        # follow the cycle through site 3; the other cycles give traces
        seen = set(); f = 1
        P = np.eye(3); i = 3
        while True:
            P = P @ M[i]; seen.add(i); i = s[i]
            if i == 3: break
        for j in range(3):
            if j not in seen:
                R = np.eye(3); i = j
                while i not in seen: R = R @ M[i]; seen.add(i); i = s[i]
                f = f * np.trace(R)
        T += f * P
    return T
def fid(phi):
    A = sic(phi); n = [np.linalg.norm(Q_partial_trace(*t), 2) for t in itertools.product(A, repeat=3)]
    return sum(n) / 360, n
c, p = math.cos, math.pi
G = lambda f: 21/2 + 5/2 * (c(f - p/3) + 2*c(p/9)*c(f)) + c(2*f - 2*p/3) + 2*c(2*p/9)*c(2*f)
if __name__ == "__main__":
    F0, n = fid(0.1)
    cnt = Counter()
    for t, v in zip(itertools.product(range(9), repeat=3), n):
        blocks = len({a // 3 for a in t}); cnt[(len(set(t)), blocks, round(27 * v, 9))] += 1
    print("norms (distinct outcomes, distinct blocks, 27*norm): count, at phi = 0.1")
    for k in sorted(cnt): print("  ", k, cnt[k])
    vals = [fid(f) for f in np.linspace(0, p/9, 13)]
    C0 = 9720 * vals[0][0] - 54 * G(0)
    print("constant C0 =", C0)
    for f, (F, _) in zip(np.linspace(0, p/9, 13), vals): print(f"phi {f:.5f}  direct {F:.12f}  closed form {(C0 + 54*G(f))/9720:.12f}")
    assert all(b[0] > a[0] for a, b in zip(vals, vals[1:])); print("strictly increasing on [0, pi/9]")
