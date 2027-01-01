from math import comb
from sympy import mobius, divisors
def psi(k,t): return sum(mobius(d)*k**(t//d) for d in divisors(t))
def a(n,k): return sum(k**(n-i-1)*psi(k,i) for i in range(1,n))
def Ip(n,k): return a(n,k)+(k-2)*k**(n-2)
def p(n,k):
    s=a(n,k)+(k*k-2)*k**(n-3)-2*sum(j**(n-3) for j in range(1,k))
    s-=2*sum(comb(c+k-j-2,k-j)*j**(n-2*c-1)*psi(j,c) for c in range(1,(n-1)//2+1,2) for j in range(1,k))
    return s
def bp(n,k): return sum((-1)**(k-j)*comb(n,k-j)*Ip(n,j) for j in range(2,k+1))
def b(n,k): return sum((-1)**(k-j)*comb(n,k-j)*p(n,j) for j in range(2,k+1))
