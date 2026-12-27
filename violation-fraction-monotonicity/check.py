"""Simulation of the counterexample (numpy only, about a minute). Phi is computed in two ways:
from the forward and reversed histograms, Eq. (2), and from the average of exp(-S), Eq. (15)."""
import numpy as np
rng = np.random.default_rng(1)
print("Overdamped particle in a moving harmonic trap, Eqs. (37)-(38) of the paper, T = 1.")
print("   Protocol: trap centre 0 -> 2 during the first fifth of the time, then back to 1.")
def lam(s): return np.where(s < .2, 10*s, 2-(s-.2)*1.25)
def run(tau, reverse, n=200000, steps=1000):
    s = np.arange(steps+1)/steps; l = lam(1-s if reverse else s); dt = tau/steps
    x = l[0]+rng.standard_normal(n); S = np.zeros(n); v = np.zeros(n)
    for i in range(steps):
        dl = l[i+1]-l[i]; mid = (l[i]+l[i+1])/2
        d = dl*(mid-x); S += d; v += d < 0            # sigma dt = lambda' (lambda - x) dt
        x += -(x-l[i+1])*dt+np.sqrt(2*dt)*rng.standard_normal(n)
    return v/steps, S
for tau in (.002, .02, .2, 1.):
    v, S = run(tau, False); vR, SR = run(tau, True)
    print(f"   tau={tau}: <exp(-S)> = {np.exp(-S).mean():.3f} (theory 1), <S> = {S.mean():.3f}")
    for a, b in ((.1, .3), (.3, .5), (.5, .7), (.7, .9)):
        f = ((v >= a) & (v < b)); r = ((1-vR >= a) & (1-vR < b))
        if f.sum() < 50 or r.sum() < 50: print(f"     v in [{a},{b}): too few samples ({f.sum()}, {r.sum()})"); continue
        print(f"     v in [{a},{b}): Phi = {np.log(f.mean()/r.mean()):+.3f}   from the average of exp(-S): {-np.log(np.exp(-S[f]).mean()):+.3f}   (P = {f.mean():.4f})")
