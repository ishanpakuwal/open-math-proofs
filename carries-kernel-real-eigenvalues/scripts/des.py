import sympy as sp, itertools
from ev import kern
x=sp.symbols('x')
for b,n in ((3,5),(4,5),(3,7)):
    c=kern(b,n+3); m=n-1
    K=sp.Matrix(m,m,lambda i,j: c[j-i+1] if j-i+1>=0 else 0)
    L=sp.expand((sp.eye(m)+(x-1)*K).det())
    R=sp.expand(sum(x**sum(w[i]>w[i+1] for i in range(n-1)) for w in itertools.product(range(b),repeat=n))/sp.Integer(b)**n)
    print(b,n,sp.expand(L-R)==0)
