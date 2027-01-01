# Build the Fibonacci family and check the definition exactly (sympy rationals).
import sympy
from fractions import Fraction
def step(M):
    n=len(M)
    N=[[1-M[i][j] for j in range(n)]+[1] for i in range(n)]
    N.append([1]*n+[0])
    return N
M=[[1]]
for n in range(1,16):
    A=sympy.Matrix(M)
    d=A.det(); assert d!=0
    b=A.solve(sympy.ones(n,1)); a=A.T.solve(sympy.ones(n,1))
    x=1/sum(b); wb=[v*x for v in b]; wa=[v*x for v in a]
    assert all(v>0 for v in wa+wb) and sum(wa)==1 and sum(wb)==1
    assert all(sum(M[i][j]*wb[j] for j in range(n))==x for i in range(n))
    assert all(sum(M[i][j]*wa[i] for i in range(n))==x for j in range(n))
    print(n,'x =',x,'det',d)
    M=step(M)
