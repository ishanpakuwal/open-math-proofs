# Second-order trace form T(alpha, beta) for (Omega_n + 1, S_n + 1); a positive value means
# (Omega_n (+) I_m, S_n (+) I_m) is not a local minimum (same argument as for n = 3).
import numpy as np
def form(n):
    w = np.exp(2j*np.pi/n); U = np.diag(w**np.arange(n)); V = np.roll(np.eye(n), 1, axis=0)
    Z = np.zeros((n, n))
    M1 = np.hstack([V@U@V.T, Z]); M3 = np.hstack([V@U, Z]); M2 = np.hstack([Z, V@U]); M4 = np.hstack([Z, V])
    C = lambda A, B: B.conj().T@A
    G = -np.eye(2*n) - (C(M1, M2)-C(M1, M3)-C(M1, M4)-C(M2, M3)-C(M2, M4)+C(M3, M4))
    H = w*G + np.conj(w)*G.conj().T
    Yv = M1+M2-M3-M4
    H = H - Yv.conj().T@Yv
    return (H+H.conj().T)/2
for n in [3, 4, 5, 6, 8, 12, 20, 50, 100, 200]:
    ev = np.linalg.eigvalsh(form(n)); print(n, ev[-1], n*ev[-1])
