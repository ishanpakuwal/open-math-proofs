exec(open(__import__('os').path.join(__import__('os').path.dirname(__file__),'check.py')).read().split("import sympy")[0].replace("print(","(lambda *a,**k:None)("))
import sympy as sp
from math import factorial, comb
from fractions import Fraction as F
m,n=sp.symbols('m n')
def df(k):
  r=1
  while k>1: r*=k; k-=2
  return r
def rbin(a,r):  # binom(a,r) for rational a
  v=F(1)
  for i in range(r): v=v*(a-i)/(i+1)
  return v
def cL(L,r):
  A=lambda q: rbin(F(-L,2),q)*(-12)**q if q>=0 else 0
  return A(r)-24*A(r-1)
def fall2(k): return sp.prod([m-2*i for i in range(k)])
def oddrise(d): return sp.prod([m+2*i-1 for i in range(1,d+1)])
v2=lambda x: (lambda q:(q & -q).bit_length()-1)(abs(x)) if x else 99
worst={}
for L in range(2,23):
  e=L%2; f=(L-1)//2
  pre=F(factorial(L-1),2*4**f)
  tot=0; byj={}
  for j in range(0,L):
    for b in range(0,j+1):
      if (L-1-2*j+b)%2: continue
      r=(L-1-2*j+b)//2
      cf=pre*comb(j,b)*2**b*3**(j-b)*cL(L,r)
      if b>=1:
        k=(b-1-e)//2
        poly=(m+2)*fall2(k)*oddrise(j-k)*sp.Rational(2)**(j-2*k-1)/factorial(j)
      else:
        poly=4*sum((m+2)*oddrise(i)/(2*df(2*i-1)) for i in range(j+1))-2
        cf=cf*comb(2*j,j)
      term=sp.expand(sp.Rational(cf.numerator,cf.denominator)*poly)
      tot+=term; byj[j]=byj.get(j,0)+term
  P=sp.expand(tot.subs(m,n-1-e))
  Pd=sp.Poly(P,n)
  # compare with data
  ok=all(P.subs(n,nn)*4**f*cat((nn-1)//2)==K[L][nn]*factorial(L) for nn in range(1,NM+1) if (L+nn)%2==1)
  intg=all(sp.Rational(x).q==1 for x in Pd.all_coeffs())
  badj=[j for j,t in byj.items() if t!=0 and any(sp.Rational(x).q!=1 for x in sp.Poly(t,m).all_coeffs())]
  print(L,ok,intg,"non-integral j-groups:",badj)
