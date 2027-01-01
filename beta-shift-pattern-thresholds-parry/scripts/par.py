import itertools,sys
from mpmath import mp,findroot,mpf
mp.dps=30
def val(v,b,K=400): return sum(int(v[i%len(v)] if False else 0) for i in range(0))
def seq(u,p,K):
    s=u+p*((K//len(p))+2); return s[:K]
def bhat(u,p):
    # solve sum v_i b^-i = 1 exactly via closed form: 1 = U(b) + b^-|u| P(b)/(1-b^-|p|)
    f=lambda b: sum(int(c)*b**-(i+1) for i,c in enumerate(u)) + b**-len(u)*sum(int(c)*b**-(i+1) for i,c in enumerate(p))/(1-b**-len(p)) -1
    lo,hi=mpf(1)+mpf(10)**-20,mpf(12)
    for _ in range(100):
        m=(lo+hi)/2
        if f(m)>0: lo=m
        else: hi=m
    return lo
L=int(sys.argv[1]); AL=sys.argv[2]; BMAX=float(sys.argv[3]); out={}
for tot in range(1,L+1):
  for lu in range(0,tot):
    lp=tot-lu
    for u in itertools.product(AL,repeat=lu):
      for p in itertools.product(AL,repeat=lp):
        u_=''.join(u);p_=''.join(p)
        if set(p_)=={'0'}: continue
        s=seq(u_,p_,80)
        if s[0]=="0": continue
        if any(s[k:k+60]>s[:60] for k in range(1,20)): continue
        b=bhat(u_,p_)
        if b<BMAX: out.setdefault(round(float(b),7),(u_,p_))
for b in sorted(out): print(b,out[b])
