"""Independent checker for hexagon flex certificates.
Each certificate line: design (6 measurement codes) | fixed set S | 12 floats x*.
Measurement codes are re-derived here from scratch (index order documented below)."""
import sys, itertools
from mpmath import mp, mpf, sqrt, atan2, pi, matrix, lu_solve, inverse, mnorm, floor
mp.dps = 40
# measurement list, same order as the generator (re-implemented independently)
MS = [('d', i, j) for i, j in itertools.combinations(range(6), 2)]
MS += [('a', j, i, k) for j in range(6) for i, k in itertools.combinations([t for t in range(6) if t != j], 2)]
SEG = list(itertools.combinations(range(6), 2))
MS += [('g', a, b, c, d) for (a, b), (c, d) in itertools.combinations(SEG, 2) if len({a, b, c, d}) == 4]
assert len(MS) == 120
s3 = sqrt(3)
HX = [(mpf(1), mpf(0)), (mpf(1)/2, s3/2), (-mpf(1)/2, s3/2), (mpf(-1), mpf(0)), (-mpf(1)/2, -s3/2), (mpf(1)/2, -s3/2)]
def P(x, i): return (x[2*i], x[2*i+1])
def sub(p, q): return (p[0]-q[0], p[1]-q[1])
def cr(u, v): return u[0]*v[1]-u[1]*v[0]
def dt(u, v): return u[0]*v[0]+u[1]*v[1]
X0 = [c for p in HX for c in p]
def raw(m, x):
    if m[0] == 'd':
        u = sub(P(x, m[1]), P(x, m[2])); return sqrt(dt(u, u))
    if m[0] == 'a':
        u = sub(P(x, m[2]), P(x, m[1])); v = sub(P(x, m[3]), P(x, m[1])); return atan2(abs(cr(u, v)), dt(u, v))
    u = sub(P(x, m[2]), P(x, m[1])); v = sub(P(x, m[4]), P(x, m[3])); return atan2(cr(u, v), dt(u, v))
def val(m, x):
    t = raw(m, x)
    if m[0] != 'g': return t
    t0 = raw(m, X0); d = t - t0 + pi/2; d = d - pi*floor(d/pi) - pi/2   # line angle, branch at H
    return t0 + d
def grad(m, x, h=mpf(10)**-15):
    g = []
    for k in range(12):
        xp = list(x); xm = list(x); xp[k] += h; xm[k] -= h
        g.append((val(m, xp)-val(m, xm))/(2*h))
    return g
def _garg(x, i, j, s, g):
    # gradient of s*arg(P_j - P_i)
    w = sub(P(x, j), P(x, i)); q = dt(w, w)
    g[2*j] += s*(-w[1]/q); g[2*j+1] += s*(w[0]/q); g[2*i] -= s*(-w[1]/q); g[2*i+1] -= s*(w[0]/q)
def agrad(m, x):
    # analytic gradients (exact up to working precision)
    g = [mpf(0)]*12
    if m[0] == 'd':
        u = sub(P(x, m[1]), P(x, m[2])); l = sqrt(dt(u, u))
        g[2*m[1]] = u[0]/l; g[2*m[1]+1] = u[1]/l; g[2*m[2]] = -u[0]/l; g[2*m[2]+1] = -u[1]/l; return g
    if m[0] == 'a':   # angle = |arg(v) - arg(u)| with sign of cr(u,v) (never 0 or pi near H)
        u = sub(P(x, m[2]), P(x, m[1])); v = sub(P(x, m[3]), P(x, m[1])); s = 1 if cr(u, v) > 0 else -1
        _garg(x, m[1], m[3], s, g); _garg(x, m[1], m[2], -s, g); return g
    _garg(x, m[3], m[4], 1, g); _garg(x, m[1], m[2], -1, g); return g
def hessbound(m, x, rho):
    # sup of ||Hess m||_2 over the ball of radius rho: distance 2/|w|, angle sum of 2/|w|^2
    def L(i, j):
        u = sub(P(x, i), P(x, j)); return sqrt(dt(u, u)) - 2*rho
    if m[0] == 'd': return 2/L(m[1], m[2])
    if m[0] == 'a': return 2/L(m[1], m[2])**2 + 2/L(m[1], m[3])**2
    return 2/L(m[1], m[2])**2 + 2/L(m[3], m[4])**2
def check(line):
    a, b, c = line.split('|')
    ids = [int(t) for t in a.split()]; S = [int(t) for t in b.split()]; xs = [mpf(t) for t in c.split()]
    x = list(xs)
    for p in S: x[2*p], x[2*p+1] = HX[p]          # fixed points exactly at H
    free = [k for p in range(6) if p not in S for k in (2*p, 2*p+1)]
    E0 = [i for i in ids if any(q not in S for q in MS[i][1:])]
    # Angle measurements are differences of line directions (mod pi). With S fixed at H, lines inside S
    # have known directions: merge them into one ground node. An angle whose two lines are already
    # connected by kept angles (through ground or not) is implied exactly by them, so it is dropped.
    lines = {e: k for k, e in enumerate(itertools.combinations(range(6), 2))}
    par = list(range(16))
    def fnd(z):
        while par[z] != z: z = par[z]
        return z
    for (p, q), k in lines.items():
        if p in S and q in S: par[fnd(k)] = fnd(15)
    E = []; dropped = []
    for i in E0:
        m = MS[i]
        if m[0] == 'd': E.append(i); continue
        u, v = ((lines[tuple(sorted((m[1], m[2])))], lines[tuple(sorted((m[1], m[3])))]) if m[0] == 'a'
                else (lines[tuple(sorted((m[1], m[2])))], lines[tuple(sorted((m[3], m[4])))]))
        if fnd(u) == fnd(v): dropped.append(i); continue
        par[fnd(u)] = fnd(v); E.append(i)
    # measurements inside S hold exactly since S is placed exactly at H
    gauge = len(S) == 0
    rows = [agrad(MS[i], x) for i in E]
    for i in E:   # cross-check analytic vs finite-difference gradient
        assert max(abs(a-b) for a, b in zip(agrad(MS[i], x), grad(MS[i], x))) < mpf(10)**-20
    if gauge:   # translations and rotation about the origin, fixed by linear gauge rows (x - X0).t = 0
        tr = [[1 if k % 2 == 0 else 0 for k in range(12)], [1 if k % 2 == 1 else 0 for k in range(12)],
              [(-X0[k+1] if k % 2 == 0 else X0[k-1]) for k in range(12)]]
        rows += tr
    A = matrix([[r[k] for k in free] for r in rows])
    n = len(free); ne = A.rows
    if ne >= n: return False, 'no room'
    # slices: orthonormal complement of the row space (via QR of A^T padded)
    Q, R = mp.qr(A.T, mode='full')
    W = [[Q[k, j] for k in range(n)] for j in range(ne, n)]
    J = matrix(rows_to := [[A[i, k] for k in range(n)] for i in range(ne)] + W)
    F = [val(MS[i], x) - val(MS[i], X0) for i in E]
    if gauge: F += [sum((x[k]-X0[k])*tr[j][k] for k in range(12)) for j in range(3)]
    F += [mpf(0)]*(n-ne)     # slice targets are W.(x - x*) = 0
    F = matrix(F)
    Ji = inverse(J)
    beta = mnorm(Ji, 'F')                                           # Frobenius >= 2-norm
    eta = mnorm(Ji*F, 'F')
    rho = mpf(10)**-6
    Lc = sqrt(sum(hessbound(MS[i], x, rho)**2 for i in E))
    h = beta*Lc*eta
    # J is F'(x) up to rounding at 40 digits (delta <= 1e-35 entrywise, 12x12): enlarge beta accordingly
    dl = 12*mpf(10)**-35
    if not beta*dl < mpf(1)/2: return False, 'ill-conditioned'
    beta = beta/(1-beta*dl); h = beta*Lc*eta
    if not h <= mpf(1)/4: return False, 'kantorovich h=%s' % h
    r = 2*eta*1.01
    if not r < rho: return False, 'radius'
    # non-congruence: some pairwise distance differs from H by more than 4r
    gap = max(abs(raw(('d', i, j), x) - raw(('d', i, j), X0)) for i, j in itertools.combinations(range(6), 2))
    if not gap > 4*r + mpf(10)**-20: return False, 'congruent?'
    # strict convexity in the order A0..A5 (counterclockwise), kept on the whole ball of radius r:
    # every vertex moves by at most r, so each cross product of consecutive edges u, v moves by at most
    # 2r(|u|+|v|) + 4r^2; all crosses stay positive on the ball, so the turning number (computed at x) is constant.
    tot = mpf(0)
    for k in range(6):
        u = sub(P(x, (k+1) % 6), P(x, k)); v = sub(P(x, (k+2) % 6), P(x, (k+1) % 6))
        c = cr(u, v); bound = 2*r*(sqrt(dt(u, u))+sqrt(dt(v, v))) + 4*r*r
        if not c > bound: return False, 'not convex'
        tot += atan2(c, dt(u, v))
    if abs(tot - 2*pi) > mpf(10)**-20: return False, 'turning number'
    # derivative accuracy: finite-difference gradients at 40 digits have error ~1e-25, absorbed by margins
    for i in dropped:   # sanity only: implied measurements also hold at x*
        if abs(val(MS[i], x) - val(MS[i], X0)) > mpf(10)**-12: return False, 'dropped fails'
    return True, 'h=%.1e r=%.1e gap=%.2e' % (float(h), float(r), float(gap))
if __name__ == '__main__':
    ok = bad = 0
    for line in open(sys.argv[1]):
        res, msg = check(line)
        if res: ok += 1
        else: bad += 1; print('FAIL', msg, line.split('|')[0])
    print('ok', ok, 'fail', bad)
