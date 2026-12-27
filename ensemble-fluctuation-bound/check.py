"""Independent numerical checks (numpy, mpmath)."""
import numpy as np, mpmath as mp
mp.mp.dps = 40
def ferm(b, m, e): return 1/(mp.exp(b*(e-m))+1)
def thermo(e, GL, GR, bL=2, bR=1, mL=1, mR=-1):
    a, b = ferm(bL, mL, e), ferm(bR, mR, e)
    T1 = GL*GR/(GL+GR); T2 = 2*GL**2*GR**2/(GL+GR)**3
    return T1*(a-b), T1*(a*(1-b)+b*(1-a)) - T2*(a-b)**2
def compare(ms):           # list of (output, input, current, noise)
    a = sum(o*j for o, i, j, s in ms)/sum(i*j for o, i, j, s in ms)
    n = sum(o**2*s for o, i, j, s in ms)/sum(i**2*s for o, i, j, s in ms)
    return n, a**2, (a**2-n)/a**2
M = mp.mpf
print("1. thermoelectric refrigerators, the paper's temperatures and potentials (2, 1, 1, -1)")
ms = []
for e, GL, GR in ((M('1.031'), M('.035'), M('.032')), (M('1.0275'), M('.066'), M('.0033'))):
    j, s = thermo(e, GL, GR); assert j > 0; ms.append((e-1, M(2), j, s))
r = compare(ms); print("   noise ratio, efficiency^2, relative gap:", *(mp.nstr(x, 8) for x in r)); assert r[2] > 0
def rates(tq, g, bq, bh, bw, th=1):
    n = lambda b, t: 1/mp.expm1(b*t); tw = th-tq
    return [g[0]*tq*n(bq,tq), g[1]*tw*n(bw,tw), g[2]*th*(n(bh,th)+1)], [g[0]*tq*(n(bq,tq)+1), g[1]*tw*(n(bw,tw)+1), g[2]*th*n(bh,th)]
def formula(p, m):
    c1 = p[0]*p[1]+m[2]*p[1]+m[2]*m[0]+p[1]*p[2]+m[0]*p[2]+m[0]*m[1]+p[2]*p[0]+m[1]*p[0]+m[1]*m[2]
    P, Q = p[0]*p[1]*p[2], m[0]*m[1]*m[2]; J = (P-Q)/c1
    return J, (P+Q-2*sum(p+m)*J*J)/c1
def spectral(p, m):        # cumulants from the dominant eigenvalue, cycles counted on the work bond
    def lam(z):
        A = mp.matrix([[-(p[0]+m[2]), m[0], p[2]], [p[0], -(m[0]+p[1]), m[1]*mp.exp(-z)], [m[2], p[1]*mp.exp(z), -(m[1]+p[2])]])
        return max((mp.re(x) for x in mp.eig(A, left=False, right=False)))
    h = M('1e-10'); return (lam(h)-lam(-h))/(2*h), (lam(h)-2*lam(0)+lam(-h))/h**2
def three(name, bs, t1, t2, g1, g2, engine=False):
    ms = []
    for t, g in ((t1, g1), (t2, g2)):
        p, m = rates(t, g, *bs); J, S = formula(p, m); K, N = spectral(p, m)
        assert abs(J-K) < 1e-8*abs(J) and abs(S-N) < 1e-8*S
        assert (J < 0) if engine else (J > 0)
        ms.append(((1-t, 1, J, S) if engine else (t, 1-t, J, S)))
    r = compare(ms); print(name, *(mp.nstr(x, 8) for x in r)); assert r[2] > 0
print("2. three-level machines: noise ratio, efficiency^2, relative gap")
f = lambda *x: [M(y) for y in x]
three("   refrigerators, inverse temperatures 8, 4, 0.1:", f('8','4','.1'), M('.031'), M('.0228'), f('.027','.023','.0125'), f('.0082','.404','.69'))
import random
random.seed(1); best = None
for name, bs in (("the paper's 0.4, 0.2, 0.1", f('.4','.2','.1')), ("8, 4, 0.1", f('8','4','.1'))):
    edge = (bs[1]-bs[2])/(bs[0]-bs[2])
    for eng in (False, True):
        t = edge*M('.5') if not eng else edge+(1-edge)*M('.5')
        g = f('.5','.5','.5'); p, m = rates(t, g, *bs); J, S = formula(p, m)
        F = S/abs(J); t2 = None; g2 = f('.01','.5','.5')
        for k in range(1, 200):       # shrink the difference until the violation appears
            d = M('.2')/2**(k/M(2)); u = t+d if eng else t-d
            if not 0 < u < 1: continue
            p2, m2 = rates(u, g2, *bs); J2, S2 = formula(p2, m2)
            if J*J2 < 0: continue
            q = compare([((1-t,1,J,S) if eng else (t,1-t,J,S)), ((1-u,1,J2,S2) if eng else (u,1-u,J2,S2))])
            if q[2] > 0: break
        three(f"   {'engines' if eng else 'refrigerators'}, inverse temperatures {name}, cold gaps {mp.nstr(t,5)} and {mp.nstr(u,9)}:", bs, t, u, g, g2, eng)
print("3. random pairs of thermoelectric refrigerators, sampled as in the paper")
rng = np.random.default_rng(0); n = 2_000_000
e = rng.uniform(1, 3, (2, n)); GL = rng.uniform(0, .5, (2, n)); GR = rng.uniform(0, .5, (2, n))
a = 1/(np.exp(2*(e-1))+1); b = 1/(np.exp(e+1)+1); T1 = GL*GR/(GL+GR); T2 = 2*GL**2*GR**2/(GL+GR)**3
j = T1*(a-b); s = T1*(a*(1-b)+b*(1-a))-T2*(a-b)**2; eta = (e-1)/2
E2 = ((eta*j).sum(0)/j.sum(0))**2; r = (E2-(eta**2*s).sum(0)/s.sum(0))/E2
print(f"   {100*(r>1e-10).mean():.3f} percent of pairs violate the bound, by at most {100*r.max():.2f} percent")
print("4. random pairs of three-level refrigerators (inverse temperatures cold, hot, work)")
def qar(tq, g, bq, bh, bw):
    tw = 1-tq; N = lambda b, t: 1/np.expm1(b*t); kq, kw, kh = g[0]*tq, g[1]*tw, g[2]
    p = [kq*N(bq,tq), kw*N(bw,tw), kh*(N(bh,1.)+1)]; m = [kq*(N(bq,tq)+1), kw*(N(bw,tw)+1), kh*N(bh,1.)]
    return formula(p, m)
for bs in ((.4,.2,.1), (4,2,1), (8,4,.1), (20,8,.1), (40,10,.01)):
    for same in (False, True):
        tq = rng.uniform(0, (bs[1]-bs[2])/(bs[0]-bs[2]), (2, n)); g = rng.uniform(0, 1, (3, 2, n))
        if same: g[:, 1] = g[:, 0]
        J, S = qar(tq, g, *bs); E2 = ((tq*J).sum(0)/((1-tq)*J).sum(0))**2
        r = (E2-(tq**2*S).sum(0)/((1-tq)**2*S).sum(0))/E2
        print("  ", bs, "same couplings:" if same else "free couplings:", f"{100*(r>1e-9).mean():.4f} percent violate, largest relative gap {r.max():.1e}")
