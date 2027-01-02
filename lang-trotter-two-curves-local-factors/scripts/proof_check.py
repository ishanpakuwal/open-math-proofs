import sympy as sp
l,k,m,j=sp.symbols('l k m j',positive=True,integer=True)
lam=1+1/l
def S_from(C):  # S_k = l^(5-k)[ |X| lam^2 - 2 lam l^(k-1) + C ]
    return sp.simplify(l**(5-k)*(l**(k-1)*(l-1)*lam**2-2*lam*l**(k-1)+C))
# alpha = 0
C0=l**(k-3)*(l-1)
print('alpha0', sp.factor(S_from(C0)), ' conj', sp.factor(l**2*(l**3-l**2-2*l-2)))
def conj(a): return (l**2*(l**4-2*l**2-3*l-1)-l**(2-2*a)*(l**2+l+1))/(l+1)
# A1(alpha): odd j<alpha: (l-1)lam^2 l^(k-2j-2); even j<alpha: 2(l-1) l^(k-2j-3)
def A1(a, nodd, neven):
    so=sp.summation((l-1)*lam**2*l**(k-2*(2*j+1)-2),(j,0,nodd-1))
    se=sp.summation(2*(l-1)*l**(k-2*(2*j)-3),(j,0,neven-1))
    return so+se
# alpha even = 2m (m>=1): odd j<2m: m of them; even j: m of them. Rest = l^(k-2a-3)(l-1)
a=2*m
C=A1(a,m,m)+l**(k-2*a-3)*(l-1)
d=sp.simplify(sp.expand(S_from(C)-conj(a)))
print('alpha even diff', sp.simplify(sp.powsimp(sp.expand(d),force=True)))
# alpha odd = 2m+1 (m>=0): odd j<2m+1: m; even: m+1. Rest = 2 lam l^(k-2a-3) + (l-2) lam^2 l^(k-2a-2)
a=2*m+1
C=A1(a,m,m+1)+2*lam*l**(k-2*a-3)+(l-2)*lam**2*l**(k-2*a-2)
d=sp.simplify(sp.expand(S_from(C)-conj(a)))
print('alpha odd diff', sp.simplify(sp.powsimp(sp.expand(d),force=True)))
