"""Check for Shomberg (Math. Bohemica 130 (2005)), Conjecture 4.1, n = 2, r = 1.
u(x,y) = F(|z|), F'(s) = sqrt((4s^2+3)/(4s^2-1)) on the annulus |z| > 1/2.
1) exact (sympy): for the radial graph, K = F'F''/(s(1+F'^2)^2) equals -[d/ds arctan(2s)]^2;
   Laplacian F'' + F'/s is not identically 0.
2) general n >= 2, r > 0, A in (0,1): 1/(1+F'^2) = A - (n-1)/(1+(r n s^(n-1))^2) gives
   K = -[d/ds arctan(r n s^(n-1))]^2 exactly.
3) numeric: finite-difference Hessian of the 2-D function at a few points."""
import sympy as sp, mpmath as mp
s,A,r,n=sp.symbols('s A r n',positive=True)
w=(4*s**2+3)/(4*s**2-1); Fp=sp.sqrt(w); Fpp=sp.diff(Fp,s)
K=Fp*Fpp/(s*(1+w)**2); target=-(sp.diff(sp.atan(2*s),s))**2
print('n=2 K-target:',sp.simplify(K-target))
print('Laplacian:',sp.factor(sp.simplify(Fpp+Fp/s)))
m=r*n*s**(n-1); q=A-(n-1)/(1+m**2); W=1/q-1
Kg=sp.diff(W,s)/(2*s*(1+W)**2)
print('general K-target:',sp.simplify(Kg+(sp.diff(m,s)/(1+m**2))**2))
mp.mp.dps=30
Fpn=lambda t: mp.sqrt((4*t**2+3)/(4*t**2-1))
F=lambda t: mp.quad(Fpn,[1,t])
u=lambda x,y: F(mp.sqrt(x**2+y**2))
for (x,y) in [(0.7,0.3),(1.5,-2.0),(-0.2,0.9)]:
    h=mp.mpf('1e-6')
    ux=(u(x+h,y)-u(x-h,y))/(2*h); uy=(u(x,y+h)-u(x,y-h))/(2*h)
    uxx=(u(x+h,y)-2*u(x,y)+u(x-h,y))/h**2; uyy=(u(x,y+h)-2*u(x,y)+u(x,y-h))/h**2
    uxy=(u(x+h,y+h)-u(x+h,y-h)-u(x-h,y+h)+u(x-h,y-h))/(4*h*h)
    Kn=(uxx*uyy-uxy**2)/(1+ux**2+uy**2)**2; S=mp.sqrt(x**2+y**2)
    print((x,y),'K=',mp.nstr(Kn,10),'target=',mp.nstr(-4/(1+4*S**2)**2,10),'Lap=',mp.nstr(uxx+uyy,8))
