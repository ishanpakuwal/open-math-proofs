# Exact check of the counterexample to sufficiency of Malamud's conditions (3.9)
# lambda = (0,1,2,3) (spectrum of a 4x4 normal = Hermitian matrix), mu = (3/4, 1/2), m = 2.
from fractions import Fraction as F
import itertools, random, cmath, math
lam=[F(0),F(1),F(2),F(3)]; mu=[F(3,4),F(1,2)]
# k = 1: U = R(theta) (x) R(phi), cos^2 theta = 15/16, cos^2 phi = 3/8. |U_ij|^2 are products.
ct,st,cp,sp=F(15,16),F(1,16),F(3,8),F(5,8)
R1=[[ct,st],[st,ct]]; R2=[[cp,sp],[sp,cp]]   # squared moduli of the rotations
W=[[R1[i//2][j//2]*R2[i%2][j%2] for j in range(4)] for i in range(4)]  # index (i,j) -> 2i+j
assert all(sum(r)==1 for r in W) and all(sum(W[i][j] for i in range(4))==1 for j in range(4))
rows=[sum(W[r][j]*lam[j] for j in range(4)) for r in range(4)]
print("k=1: first two rows of O*lambda:",rows[:2])
assert rows[0]==mu[0] and rows[1]==mu[1]   # and (O(lam-a))_r = (O lam)_r - a for every a, rows sum to 1
# k = 2: weights 15/16 on {0,1}, 1/16 on {2,3}; (e1,e2) must match
p={(0,1):F(15,16),(2,3):F(1,16)}
s=sum(w*(lam[i]+lam[j]) for (i,j),w in p.items()); q=sum(w*lam[i]*lam[j] for (i,j),w in p.items())
print("k=2: e1,e2 of mu:",mu[0]+mu[1],mu[0]*mu[1]," weighted:",s,q)
assert s==mu[0]+mu[1] and q==mu[0]*mu[1]
# hence (mu1-a)(mu2-a) = sum_p w (lam_i-a)(lam_j-a) for all complex a (both sides a^2 - s a + q)
for _ in range(1000):
    a=complex(random.uniform(-9,9),random.uniform(-9,9))
    L=(0.75-a)*(0.5-a); Rr=15/16*(0-a)*(1-a)+1/16*(2-a)*(3-a)
    assert abs(L-Rr)<1e-9
# impossibility (Cauchy interlacing): every 2-dim compression of diag(0,1,2,3) has largest eigenvalue >= 1.
import numpy as np
worst=9
for _ in range(20000):
    Z=np.random.randn(4,2)+1j*np.random.randn(4,2); Q,_=np.linalg.qr(Z)
    B=Q.conj().T@np.diag([0,1,2,3])@Q; worst=min(worst,max(np.linalg.eigvalsh(B)))
print("min over 20000 random compressions of the largest eigenvalue:",worst," (>= 1, while mu_max = 3/4)")
print("ALL CHECKS PASSED")
