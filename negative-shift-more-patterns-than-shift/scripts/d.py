from f import *
from sympy import symbols, expand, Poly, mobius, divisors
from functools import lru_cache
x=symbols('x')
@lru_cache(None)
def A(m,k):
  if m==0: return 1 if k==0 else 0
  if k<1 or k>m: return 0
  return k*A(m-1,k)+(m-k+1)*A(m-1,k-1)
def Ax(m): return sum(A(m,k)*x**k for k in range(0,m+1))
def Dx(n):
  e=2*(Ax(n-2)-Ax(n-3))
  for c in range(3,(n-1)//2+1,2):
    for d in divisors(c):
      m=n-2*c-1+c//d
      e-=2*mobius(d)*Ax(m)*((1-x)**(c-c//d)-(1-x)**(2*c-1-c//d))
  return Poly(expand(e),x).all_coeffs()[::-1]
for n in range(4,26):
  B=[bp(n,k) for k in range(2,n+1)]; C=[b(n,k) for k in range(2,n+1)]
  f=g=0; diff=[0,0]
  for k in range(len(B)):
    f+=B[k]; g+=C[k]; diff.append(g-f)
  co=Dx(n); co=co+[0]*(len(diff)-len(co))
  print(n, diff==co[:len(diff)] and all(v==0 for v in co[len(diff):]))
