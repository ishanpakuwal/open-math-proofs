# Checks for the Jain et al. (AISTATS 2022, App. C.2) beta-function inequality.
# G(f) = theta*^a (1-theta*)^(t-a) / B(a+1, t-a+1), t=a+b+f, theta* the crossing point.
# Checks: (1) b/t <= theta* <= min(a/t, 1/2); (2) G(f+1) > G(f); (3) G(f+1)/G(f) >= the proof's bound;
# (4) the original inequality with K=3 and K -> infinity (strongest).
from mpmath import mp, mpf, factorial, beta, log
mp.dps = 50
def G(a,b,f):
    t=a+b+f
    r=(factorial(a)*factorial(t-a)/(factorial(b)*factorial(t-b)))**(mpf(1)/(a-b))
    th=r/(1+r)
    return th, th**a*(1-th)**(t-a)/beta(a+1,t-a+1)
def bound(t):  # (t+2)/(t+1) (t/(t+1))^t ((t+1)/(t-1))^((t-1)/2)
    t=mpf(t); return (t+2)/(t+1)*(t/(t+1))**t*((t+1)/(t-1))**((t-1)/2)
n=0; worst=mpf(10)
for a in range(2,41):
  for b in range(1,a):
    prev=None
    for f in range(0,81):
        t=a+b+f; th,g=G(a,b,f)
        assert mpf(b)/t <= th <= mpf(a)/t and th <= mpf(1)/2 + mpf(10)**-40
        if prev is not None:
            assert g>prev and g/prev >= bound(t-1)*(1-mpf(10)**-30)
        prev=g
        rhs_inf=1/(2**(a+b)*beta(a+1,b+1))          # K -> infinity
        rhs3=mpf(2)/3*rhs_inf
        assert g>=rhs3 and (f==0 or g>rhs_inf)
        worst=min(worst,g/rhs_inf); n+=1
for t in range(3,100000,7): assert bound(t)>1
print('cases',n,'all checks passed; min over f>=0 of LHS/RHS(K->inf) =',worst)
