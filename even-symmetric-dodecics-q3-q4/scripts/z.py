import numpy as np, sys
from scipy.optimize import minimize
n=int(sys.argv[1])
def Q(x):
    x=x/np.linalg.norm(x); M=lambda k:(x**k).sum()
    return (M(2)**3-5*M(2)*M(4)+6*M(6))*(M(2)**3-7*M(2)*M(4)+12*M(6))
def f1(x):
    x=x/np.linalg.norm(x); M=lambda k:(x**k).sum(); return M(2)**3-5*M(2)*M(4)+6*M(6)
def f2(x):
    x=x/np.linalg.norm(x); M=lambda k:(x**k).sum(); return M(2)**3-7*M(2)*M(4)+12*M(6)
rng=np.random.default_rng(1); sols=set()
for f,name in [(f1,'f1'),(f2,'f2')]:
  S=set()
  for _ in range(3000):
    r=minimize(f,rng.normal(size=n),method='BFGS',options={'gtol':1e-12})
    if r.fun<1e-9:
        x=np.abs(r.x)/np.abs(r.x).max(); S.add(tuple(np.round(np.sort(x),4)))
  print(name,sorted(S)[:20])
