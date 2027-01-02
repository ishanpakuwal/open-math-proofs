from fractions import Fraction as Fr
def leg(e,l): return 1 if pow(e%l,(l-1)//2,l)==1 else -1
def rho(x,l,k):
  M=l**k; x%=M
  if x==0: return 1+Fr(1,l)-Fr(1,l**(k//2+1))
  j=0
  while x%l==0: x//=l; j+=1
  if j%2==0:
    return 1+Fr(1,l) if leg(x,l)==1 else 1+Fr(1,l)-Fr(2,l**(j//2+1))
  return (1+Fr(1,l))*(1-Fr(1,l**((j+1)//2)))
def Sk(t1,t2,l,k):
  M=l**k; inv4=pow(4,-1,M)
  tot=Fr(0)
  for u in range(M):
    if u%l==0: continue
    tot+=rho((t1*t1-4*u)*inv4,l,k)*rho((t2*t2-4*u)*inv4,l,k)
  return tot*Fr(M**4, l**(5*k-5))
def conj(t1,t2,l):
  a=0
  while (t1+t2)%l**(a+1)==0 or (t1-t2)%l**(a+1)==0: a+=1
  if a==0: return Fr(l**2*(l**3-l**2-2*l-2)), a
  return (Fr(l**2*(l**4-2*l**2-3*l-1)) - Fr(l**2*(l**2+l+1), l**(2*a)))/(l+1), a
import sys
for l in [3,5,7]:
  for (t1,t2) in [(1,2),(1,3),(1,4),(2,7),(1,6),(1,8),(1,10),(1,26),(4,5),(3,4),(1,24),(2,3)]:
    if (2*t1*t2)%l==0: continue
    c,a=conj(t1,t2,l)
    vals=[Sk(t1,t2,l,k) for k in range(1,6) if l**k<=40000]
    print(l,(t1,t2),'alpha',a,[str(v) for v in vals], 'conj:',str(c))
