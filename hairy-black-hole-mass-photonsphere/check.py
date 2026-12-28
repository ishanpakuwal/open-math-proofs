"""Numerical check of the black hole family with most hair below the photonsphere."""
import numpy as np
from scipy.integrate import cumulative_simpson, quad

def st(x):
    def e(y):
        o = np.zeros_like(y); p = y > 0; o[p] = np.exp(-1/y[p]); return o
    return e(x)/(e(x)+e(1-x))

def dst(x):
    o = np.zeros_like(x); p = (x > 0) & (x < 1); y = x[p]
    a, b = np.exp(-1/y), np.exp(-1/(1-y))
    o[p] = (a/y**2*b + a*b/(1-y)**2)/(a+b)**2
    return o

A = 150.0
def run(D, KAP=4.0):
    r = np.unique(np.concatenate([np.linspace(2.0001, 3-D, 20001), np.linspace(3-D, 3, 40001),
                                  np.linspace(3, 3+10*D, 20001), np.geomspace(3+10*D, 1e5, 60001)]))
    x = (r-3)/D+1
    s, ds = st(x), dst(x)
    k = KAP*A/r**3
    q = s*k+(1-s)/(2*r)                 # second part: weak charge-like tail down to the horizon
    K = cumulative_simpson(q, x=r, initial=0)
    m = 1+D*s+D**2*K
    u = ds+D**2*q                     # m' = 4 pi r^2 rho
    h1 = A*r/(r*r+16); dh1 = A*(16-r*r)/(r*r+16)**2
    h = D**2*(s*h1+(1-s)*r/2)                       # -4 pi r^4 p
    dh = D*ds*(h1-r/2)+D**2*(s*dh1+(1-s)/2)
    mu = 1-2*m/r
    N = 3*mu-1+2*h/r**2
    v = -h/r**2                         # 4 pi r^2 p
    # 4 pi r^2 T from the conservation equation (9) of the paper
    T = (-dh - r/(2*mu)*N*(u-h/r**2))/r
    pT = (T+u-v)/2                      # 4 pi r^2 p_T
    M = 1+D+D**2*(K[-1]+KAP*A/(2*r[-1]**2))
    i = np.where(np.diff(np.sign(N)) != 0)[0]
    g = i[0]
    tol = 1e-13
    ok = dict(mu=mu.min() > 0, wec=(u-np.abs(v)).min() >= -tol, T=(T <= tol).all(), Tmax=T.max(),
              dec=(u-np.abs(pT)).min() >= -tol)
    ok = {a: (float(b) if a == 'Tmax' else bool(b)) for a, b in ok.items()}
    print('D =', D, 'photonspheres', len(i), 'r=%.5f' % r[g], 'M=%.6f' % M, 'below %.3e above %.3e above/below %.4f'
          % (m[g]-1, M-m[g], (M-m[g])/(m[g]-1)), ok)

# the proof covers D <= 0.001
for D in (0.005, 0.002, 0.001, 0.0001):
    run(D)
