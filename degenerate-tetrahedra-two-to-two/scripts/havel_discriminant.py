from sympy import *
al,be,ga,de,s,u,v,w,Z=symbols('alpha beta gamma delta varsigma u v w Z')
# Havel cubic
aP=4*ga*de*(al-ga)*(al-de)*(be-ga)*(be-de)
bP=-2*al*be*ga*de*((al-ga)*(be-de)+(al-de)*(be-ga))*s
cP=al**2*be**2*ga*de*s**2
dP=2*al**2*be**2*(al-be)**2*(ga-de)**2*s
Psi=aP*u**3+bP*u**2+cP*u+dP
# derive own: Omega0, Sigma, uvw
O0=ga*de*u+be*de*v+be*ga*w
Sg=2*(al*be+ga*de)*ga*de*u+2*(al*ga+be*de)*be*de*v+2*(al*de+be*ga)*be*ga*w-al*be*ga*de*s
sol=solve([O0,Sg],[v,w],dict=True)[0]
cub=factor(numer(together(u*sol[v]*sol[w]-s*al**2/2)))
print('own cubic in u:',cub)
print('ratio:',factor(cub/Psi))
D=discriminant(Psi,u)
x=symbols('x')
Dp=factor(D)
print('disc:',Dp)
x=symbols('x')
pref=-4*al**4*be**4*ga**2*de**2*s**2*(al-be)**2*(ga-de)**2
Inner=cancel(D/pref)
N=expand(-Inner.subs(s**2,x).subs(s,sqrt(x)))
N=expand(N)
print('N degree', Poly(N,x).degree(), 'coeffs factored:')
for c in Poly(N,x).all_coeffs(): print(factor(c))
def perm(e,m): return e.subs(m,simultaneous=True)
print('sym bg', expand(N-perm(N,{be:ga,ga:be})), 'sym gd', expand(N-perm(N,{ga:de,de:ga})))
H=4*al**6*be**6*ga**4*de**4*(al-be)**2*(ga-de)**2*s**6 + 32*al**5*be**5*ga**3*de**3*((al-ga)*(be-de)+(al-de)*(be-ga))*((al-be)*(ga-de)+(al-ga)*(be-de))*((al-be)*(ga-de)-(al-de)*(be-ga))*(al-be)**2*(ga-de)**2*s**4 - 1728*al**4*be**4*ga**2*de**2*(al-be)**4*(al-ga)**2*(al-de)**2*(be-ga)**2*(be-de)**2*(ga-de)**4*s**2
print('printed - computed:', factor(expand(H-D)))
