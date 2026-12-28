# Numerical sanity check of the block-splitting lemma: for every N in 2..30 (N != 3),
# g(theta) = psi2(k*theta) with k = floor(N/2) is an alternating step function of order 2k <= N,
# and ||A_{g,N}|| equals ||A_{psi2,2}||, so c_N >= 1/||A_{psi2,2}|| > pi/2.
import numpy as np
W2 = np.array([1.2035, 1.6310, 3.5253, 5.5924])
def coeffs_of(t, N):
    n2 = len(t); c = np.zeros(N + 1, complex)
    for i in range(n2):
        a = t[i]; b = t[(i + 1) % n2] + (2*np.pi if i == n2 - 1 else 0)
        s = 1 if i % 2 == 0 else -1
        c[0] += s*(b - a)/(2*np.pi)
        for m in range(1, N + 1):
            c[m] += s*(np.exp(-1j*m*a) - np.exp(-1j*m*b))/(1j*m*2*np.pi)
    return c
def norm(t, N):
    c = coeffs_of(np.sort(np.mod(t, 2*np.pi)), N)
    A = np.array([[c[j-k] if j >= k else np.conj(c[k-j]) for k in range(N+1)] for j in range(N+1)])
    return np.max(np.abs(np.linalg.eigvalsh(A)))
base = norm(W2, 2)
for N in range(2, 31):
    if N == 3: continue
    k = N // 2
    jumps = np.concatenate([(W2 + 2*np.pi*r)/k for r in range(k)])  # psi2(k*theta)
    print(N, k, round(norm(jumps, N), 12), round(base, 12))
