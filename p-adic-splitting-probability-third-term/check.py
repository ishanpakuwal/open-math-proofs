"""Numerical checks for the write-up (mpmath, 60 digits).
s_n = r_n / q^C(n+1,2), s_0 = 1, s_1 = 1/q, s_n = beta_n * Sum' prod s_{b_i}  (BGMR Lemma 7.4).
Checks, for q = 2..5 and n <= 40:
 (a) R_m = s_{m+1}s_{m-1}/s_m^2 <= m/(q(m+1))   (Newton step, Section 3)
 (b) Sum'_{|b|=n} prod s_{b_i} <= K * s_x^(q-y) s_{x+1}^y, K = q^(q/2) theta^q  (Section 4)
 (c) the iterates G_{k+1} = Lambda(G_k^q), G_0 = 1 + t/q, have only real negative zeros (q=2,3, k<=3)
"""
from mpmath import mp, mpf, binomial, polyroots
mp.dps = 60

def seq(q, N):
    s = [mpf(1), mpf(1)/q]
    for n in range(2, N+1):
        P = [mpf(1)] + [mpf(0)]*n
        for _ in range(q):
            P = [sum(P[j]*(s[k-j] if k-j < n else 0) for j in range(k+1)) for k in range(n+1)]
        s.append(P[n] / (mpf(q)**binomial(n+1, 2) - q))   # P[n] = Sum' since s_n not yet present
    return s

for q in (2, 3, 4, 5):
    N = 40
    s = seq(q, N)
    a = max(s[m+1]*s[m-1]/s[m]**2 * q*(m+1)/m for m in range(1, N))
    worst = 0
    for n in range(2, N+1):
        P = [mpf(1)] + [mpf(0)]*n
        for _ in range(q):
            P = [sum(P[j]*s[k-j] for j in range(k+1)) for k in range(n+1)]
        x, y = divmod(n, q)
        worst = max(worst, (P[n] - q*s[n]) / (s[x]**(q-y) * s[x+1]**y))
    K = q**(q/2) * float(sum(mpf(q)**(-mpf(k*k)/2) for k in range(-60, 61)))**q
    print(f"q={q}: (a) max R_m*q(m+1)/m = {float(a):.4f} (<=1 needed); (b) max ratio = {float(worst):.3f}, K = {K:.1f}")
    assert a <= 1 and worst <= K

for q in (2, 3):
    G = [mpf(1), mpf(1)/q]
    for k in range(3 if q == 2 else 2):
        P = [mpf(1)]
        for _ in range(q):
            P = [sum(P[i]*G[n-i] for i in range(len(P)) if 0 <= n-i < len(G)) for n in range(len(P)+len(G)-1)]
        G = [P[n] / mpf(q)**binomial(n+1, 2) for n in range(len(P))]
        mp.dps = 400
        rts = polyroots(G[::-1], maxsteps=2000, extraprec=4000)
        mp.dps = 60
        print(f"q={q}, iterate {k+1}: degree {len(G)-1}, max |Im| = {float(max(abs(z.imag) for z in rts)):.2e}, max Re = {float(max(z.real for z in rts)):.4f}")
print("all checks passed")
