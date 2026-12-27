"""Numerical check, independent of the Lean file (numpy only).
Qubit order: Alice = qubit x shield (dimension d), Bob = qubit x shield (dimension d)."""
import numpy as np
rng = np.random.default_rng(1)

def pt(r, D): return r.reshape(D, D, D, D).transpose(0, 3, 2, 1).reshape(D*D, D*D)
def ham(d):
    z = np.concatenate([np.ones(d), -np.ones(d)])
    return (z[:, None] + z[None, :]).ravel()
def qfi(r, h):
    p, U = np.linalg.eigh(r); p = p.clip(0)
    H = U.conj().T @ (h[:, None]*U)
    s = p[:, None]+p[None, :]
    w = np.where(s > 1e-13, 2*(p[:, None]-p[None, :])**2/np.where(s > 1e-13, s, 1), 0)
    return float((w*abs(H)**2).sum())
conj = lambda d: 16*np.sqrt(d)/(1+np.sqrt(d))
def gen(d):
    s = np.sqrt(d); y = 1+2/s; return 16*(1-(np.sqrt(y*y+3)-y)/s)

def best(d):
    """the state of Theorem 3 for the group Z_d"""
    D = 2*d; s = np.sqrt(d); q = 1/(1+s); p = s*q
    r = np.zeros((D*D, D*D)); ix = lambda s1, a, s2, b: (s1*d+a)*D+(s2*d+b)
    for i in range(d):
        for j in range(d):
            v = np.zeros(D*D); v[ix(0, i, 0, j)] = 1; v[ix(1, j, 1, (i+j) % d)] = 1
            r += p/(2*d*d)*np.outer(v, v)
    for m in range(d):
        v = np.zeros(D*D)
        for i in range(d): v[ix(0, i, 1, (m-i) % d)] = 1
        r += q/(2*d*d)*np.outer(v, v)
        k = ix(1, m, 0, m); r[k, k] += q/(2*d)
    return r

print("1. states that reach the conjectured value, and the proved general limit")
print("  d   min eig PT     QFI        16 sqrt d/(1+sqrt d)   general limit")
for d in range(1, 6):
    r = best(d); D = 2*d
    assert abs(np.trace(r)-1) < 1e-12 and np.linalg.eigvalsh(r)[0] > -1e-12
    m = np.linalg.eigvalsh(pt(r, D))[0]; F = qfi(r, ham(d))
    assert m > -1e-12 and abs(F-conj(d)) < 1e-9 and gen(d) >= conj(d)-1e-12
    print(f"  {d}  {m:10.1e}  {F:10.6f}   {conj(d):10.6f}             {gen(d):10.6f}")
for d in (10, 100, 10000): print(f"  {d}: conjecture {conj(d):.5f}, general limit {gen(d):.5f}")

print("2. random and perturbed PPT states: QFI against both limits")
def mixtoppt(r, D):
    """smallest admixture of white noise that makes the partial transpose positive"""
    m = np.linalg.eigvalsh(pt(r, D))[0]; n = 1/(D*D)
    t = 0 if m >= 0 else -m/(n-m); return (1-t)*r+t*np.eye(D*D)*n
for d in (1, 2, 3):
    D = 2*d; h = ham(d); par = (np.concatenate([np.ones(d), -np.ones(d)])[:, None]*np.concatenate([np.ones(d), -np.ones(d)])[None, :]).ravel()
    ms = mg = mq = -9.
    b = best(d)
    for t in range(400 if d < 3 else 120):
        rk = rng.integers(1, D*D+1); X = rng.normal(size=(D*D, rk))+1j*rng.normal(size=(D*D, rk))
        r = X@X.conj().T; r /= np.trace(r).real
        e = 10**rng.uniform(-4, 0); r = mixtoppt((1-e)*b+e*r, D)
        s = (r+par[:, None]*r*par[None, :])/2           # parity-symmetric part, also PPT
        s = mixtoppt(s, D)
        q = float(np.diag(s).real[par < 0].sum())
        Fs, F = qfi(s, h), qfi(r, h)
        assert Fs <= conj(d)+1e-8 and Fs <= 16*np.sqrt(d)*q+1e-8 and Fs <= 16*(1-q)+1e-8
        assert F <= gen(d)+1e-8
        ms, mg = max(ms, Fs), max(mg, F)
    print(f"  d={d}: largest parity-symmetric {ms:.5f}, largest general {mg:.5f}, conjecture {conj(d):.5f}, limit {gen(d):.5f}")
print("all checks passed")
