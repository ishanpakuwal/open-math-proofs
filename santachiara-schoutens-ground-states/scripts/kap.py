from m import configs, Qup
from qs import Qs
from x1 import X1
ONE={k:(lambda n,m:1) for k in X1}
def kappa(s,L):
    F=sum(c[1] for c in s)
    for c in s:
        if c[0]+c[1]>L:  # wrapped
            y=c[0]+c[1]-L; return (-1)**(y*(F-y))
    return 1
for L in range(4,10):
    bad=0
    for s in configs(L):
        if sum(c[1] for c in s)>L-2: continue
        a=Qs(s,L); b=Qup(s,L,ONE)
        for t in set(a)|set(b):
            if a.get(t,0)!=b.get(t,0)*kappa(t,L)*kappa(s,L): bad+=1
    print(L,bad)
