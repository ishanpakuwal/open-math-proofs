# Agrawal et al. (AISTATS 2019) Remark after Thm 4.1: greedy (1-1/e) bound for the MI objective with an
# arbitrary target functional f. Counterexample: MEC = three disjoint undirected edges A-B, C-D, E-F
# (8 DAGs), f(G) = 1{A-B and C-D oriented "the same way"} (XOR of two orientations).
import numpy as np
from scipy import integrate
from scipy.stats import norm
w, a, delta = 1.0, 6.0, 0.1
# channel for do(X=a) on edge X-Y: Y ~ N(w a, 1) if X->Y, else Y is a root with N(0, 1+w^2)
# (MEC-equivalent parameters, so all 8 DAGs have the same observational law)
def lik(y, o): return norm.pdf(y, w*a, 1.0) if o == 1 else norm.pdf(y, 0.0, np.sqrt(1+w*w))
def h(p):
    p = np.clip(p, 1e-300, 1-1e-16); return -(p*np.log2(p) + (1-p)*np.log2(1-p))
# prior over (oAB, oCD, oEF): oAB, oCD iid uniform; P(oEF = f) = 1/2 + delta
def prior(oab, ocd, oef):
    f = int(oab == ocd); return 0.25*((0.5+delta) if oef == f else (0.5-delta))
def MI(obs):
    """obs: list of edges observed once each via an intervention ('AB','CD','EF'); returns I(f; Y) in bits."""
    states = [(x, y, z) for x in (0, 1) for y in (0, 1) for z in (0, 1)]
    idx = {'AB': 0, 'CD': 1, 'EF': 2}
    def integrand(*ys):
        tot = 0.0; pf1 = 0.0
        for s in states:
            p = prior(*s)
            for e, y in zip(obs, ys): p *= lik(y, s[idx[e]])
            tot += p; pf1 += p * (s[0] == s[1])
        return tot * h(pf1 / tot) if tot > 0 else 0.0
    lo, hi = -12.0, w*a + 12.0
    if len(obs) == 1:
        Hc = integrate.quad(integrand, lo, hi, limit=400, points=[0, w*a])[0]
    else:
        Hc = integrate.nquad(integrand, [[lo, hi]]*len(obs), opts={'limit': 200, 'points': [0, w*a]})[0]
    return 1.0 - Hc
single = {e: MI([e]) for e in ('AB', 'CD', 'EF')}
print('step-1 gains (bits):', single)
pairs = {('EF','EF'): MI(['EF','EF']), ('EF','AB'): MI(['EF','AB']), ('AB','CD'): MI(['AB','CD'])}
print('pair values (bits):', pairs)
print('cap for greedy: I(f; oEF) =', 1 - h(0.5+delta))
g = max(pairs[('EF','EF')], pairs[('EF','AB')]); o = pairs[('AB','CD')]
print('greedy/opt =', g/o, ' vs 1-1/e =', 1-np.exp(-1))
