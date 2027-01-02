import numpy as np
from fractions import Fraction as F
from math import comb
n=5
def test(a,b,c,d):
    z=complex(a,b); w=complex(c,d); L=[1,z,z.conjugate(),w,w.conjugate()]
    if abs(z)>=0.95 or abs(w)>=0.95 or b==0 or d==0: return None
    s=[sum(x**k for x in L).real for k in range(0,300)]
    if min(s[1:])<=0: return None
    for k in range(1,150):
        for m in range(2,300):
            if k*m>=300: break
            if s[k]**m > 5**(m-1)*s[k*m]*(1-1e-9): return None
    cp=np.poly(L).real; k1,k2,k3=cp[1],cp[2],cp[3]
    if k1>0 or k2>0.4*k1*k1: return None
    if (n-1)*(n-4)/(2*(n-2)**2)*k1**2<k2: bd=(n-2)/n*(k1*k2+(n-1)/(3*n)*((k1**2-2*n*k2/(n-1))**1.5-k1**3))
    else: bd=k1*k2-(n-1)*(n-3)/(3*(n-2)**2)*k1**3
    if k3>bd-1e-6: return None
    mu=[1-x for x in L]; cm=np.poly(mu); e=[((-1)**i*cm[i]).real for i in range(6)]
    cc=[e[i]/comb(5,i) for i in range(6)]
    return min(cc[i]**2-cc[i-1]*cc[i+1] for i in range(1,5)), bd-k3
best=[]
for den in [10,20]:
  for A in range(int(0.55*den),int(0.85*den)+1):
    for B in range(int(0.25*den),int(0.6*den)+1):
      for C in range(int(-0.5*den),int(-0.1*den)+1):
        for D in range(int(0.4*den),int(0.75*den)+1):
          r=test(A/den,B/den,C/den,D/den)
          if r and r[0]<0: best.append((r[0],den,A,B,C,D,r[1]))
best.sort(); print(len(best)); 
for x in best[:10]: print(x)
