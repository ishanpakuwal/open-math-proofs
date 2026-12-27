"""Numerical checks for the output distribution of the symmetric Preisach model
(Schubert and Radons, arXiv:1706.05182, Eq. (22)).  Runs in about a minute."""
import numpy as np
from fractions import Fraction as Fr
from math import comb
from scipy import stats
rng = np.random.default_rng(20261227)
nu = 2.5                                  # input density ~ (1+|x|)^-(nu+1), as in the paper

print("1. The definition itself, full input histories of 1000 steps")
def history(nu0, T, runs, units):
    """Exact output (continuum of units) and output of `units` discrete units, for the same inputs."""
    x = ((1-rng.random((runs, T)))**(-1/nu)-1)*np.where(rng.random((runs, T)) < .5, 1, -1)
    W = lambda a: (1+a)**(-nu0)           # weight of the units above a, from the density in Eq. (9)
    # exact: a unit has the sign of the last input at least as large as its threshold
    back_ = np.abs(x[:, ::-1]); m = np.maximum.accumulate(back_, axis=1)
    prev = np.hstack([np.zeros((runs, 1)), m[:, :-1]])
    exact = (np.sign(x[:, ::-1])*(W(prev)-W(m))).sum(axis=1)   # never-touched units: state 0
    # discrete: update every unit at every step, exactly as the switches are defined
    al = (1-(np.arange(units)+.5)/units)**(-1/nu0)-1
    s = np.zeros((runs, units), dtype=np.int8)
    for t in range(T):
        c = x[:, t][:, None]
        s = np.where(c >= al, 1, np.where(c <= -al, -1, s)).astype(np.int8)
    return exact, s.mean(axis=1)
for gam in (0.8, 1.2, 2.0):
    y, d = history(gam*nu, 1000, 3000, 400); a = 1/(2*gam); F = stats.beta(a, a).cdf
    k = stats.kstest((1+y)/2, F); kd = stats.kstest((1+d)/2, F)
    print(f"   gamma={gam}: variance {y.var():.4f}, predicted {gam/(gam+1):.4f}; KS distance {k.statistic:.4f}, p={k.pvalue:.2f}")
    print(f"      400 discrete units, same inputs: largest difference in y {np.abs(y-d).max():.4f}; KS distance {kd.statistic:.4f};"
          f" share exactly at -1: {np.mean(d == -1):.4f}, predicted share within 1/400 of -1: {F(1/800):.4f}")

print("1b. Is the remaining gap in part 1 a finite-time effect? Larger samples, varying history length T")
def exact(gam,T,runs):
    # full history of T inputs, tail u of |x| uniform; weight above = u^gam
    out=[]
    for _ in range(runs//2000):
        u=rng.random((2000,T)); s=np.where(rng.random((2000,T))<.5,1,-1)
        m=np.minimum.accumulate(u,axis=1); p=np.hstack([np.ones((2000,1)),m[:,:-1]])
        out.append((s*(p**gam-m**gam)).sum(1))
    return np.concatenate(out)
def fast(gam,T,n):
    u=np.ones(n);y=np.zeros(n);used=np.zeros(n);live=np.ones(n,bool)
    while live.any():
        with np.errstate(divide='ignore'):
            w=np.where(u<1,np.ceil(np.log(rng.random(n))/np.log1p(-np.minimum(u,1-1e-16))),1)
        used+=np.maximum(w,1); live&=used<=T
        v=u*rng.random(n); y+=live*np.where(rng.random(n)<.5,1,-1)*(u**gam-v**gam); u=np.where(live,v,u)
    return y
for g in (1.2, 2.0):
    a = 1/(2*g); F = stats.beta(a, a).cdf
    for T in (30, 1000):
        y = exact(g, T, 60000); k = stats.kstest((1+y)/2, F)
        print(f"   gamma={g}, T={T}, full histories, 60000 samples: KS distance {k.statistic:.4f}, p={k.pvalue:.2g}")
    for T in (1e6, 1e12, 1e40):
        k = stats.kstest((1+fast(g, T, 400000))/2, F)
        print(f"   gamma={g}, T={T:.0e}, skipping, 400000 samples: KS distance {k.statistic:.4f}, p={k.pvalue:.2g}")

print("2. Same model, looking back from time T and skipping inputs that change nothing (T=1e40)")
def back(gam, n, T=1e40, p=0.5):
    out = np.empty(n)
    for i in range(n):
        u, y, used = 1.0, 0.0, 0.0        # units still undecided have |X|-tail < u and weight u^gamma
        while True:
            used += np.ceil(np.log(rng.random())/np.log1p(-u)) if u < 1 else 1
            if used > T: break            # the initial state (all 0) survives there
            v = u*rng.random()            # tail of the next larger input
            y += (1 if rng.random() < p else -1)*(u**gam-v**gam); u = v
        out[i] = y
    return out
for gam in (0.2, 0.5, 1.2):               # 1/5 and 6/5 are the two cases in the paper
    y = back(gam, 10000); a = 1/(2*gam)
    k = stats.kstest((1+y)/2, stats.beta(a, a).cdf)
    print(f"   gamma={gam}: variance {y.var():.4f}, predicted {gam/(gam+1):.4f}; KS distance {k.statistic:.4f}, p={k.pvalue:.2f}")

print("3. Control: a wrong exponent (a=1/gamma) is rejected")
k = stats.kstest((1+back(0.5, 10000))/2, stats.beta(2, 2).cdf); print(f"   KS distance {k.statistic:.4f}, p={k.pvalue:.1e}")

print("4. Exact moments: the fixed-point equation against the Beta moments")
def moments(g, N):
    m = [Fr(1)]
    for n in range(1, N+1):               # M_n = sum_k C(n,k) E[eps^k] E[(1-V)^k V^(n-k)] M_(n-k), V=U^g
        def E(k, j):                      # int_0^1 (1-u^g)^k u^(g j) du
            return sum(Fr((-1)**i*comb(k, i))/(g*(i+j)+1) for i in range(k+1))
        s = sum(comb(n, k)*E(k, n-k)*m[n-k] for k in range(2, n+1, 2))
        m.append(s/(1-E(0, n)))
    return m
for g in (Fr(1, 5), Fr(1, 2), Fr(6, 5), Fr(7, 3)):
    m = moments(g, 20); a = 1/(2*g); b = [Fr(1), Fr(0)]
    for n in range(0, 19): b.append(b[n]*Fr(n+1)/(2*a+n+1))
    assert m == b
print("   equal for n <= 20 and gamma = 1/5, 1/2, 6/5, 7/3")

print("5. Remark (by hand): input positive with probability p, independently of its size")
for gam, p in ((0.5, 0.3), (1.2, 0.8)):
    y = back(gam, 10000, p=p); k = stats.kstest((1+y)/2, stats.beta(p/gam, (1-p)/gam).cdf)
    print(f"   gamma={gam}, p={p}: KS distance {k.statistic:.4f}, p-value {k.pvalue:.2f}")
