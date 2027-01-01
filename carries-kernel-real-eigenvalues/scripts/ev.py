import numpy as np, sympy as sp
t=sp.symbols('t')
def kern(b,M):
    # 1/(1-(1-t)^b) = 1/(t*g(t)), g=(1-(1-t)^b)/t
    g=sp.expand(sp.cancel((1-(1-t)**b)/t))
    s=sp.series(1/g,t,0,M+2).removeO()
    c=[s.coeff(t,i) for i in range(M+2)]  # k(m)=c[m+1]
    return c
if __name__=="__main__":
  for b in (3,4,5):
     c=kern(b,70)
     for n in range(2,61):
         K=np.array([[float(c[j-i+1]) if j-i+1>=0 else 0.0 for j in range(n)] for i in range(n)])
         ev=np.linalg.eigvals(K)
         im=np.abs(ev.imag).max()
         if im>1e-9: print(b,n,im, sorted(ev,key=lambda z:-abs(z.imag))[:2]); break
     else: print(b,'all real to 60 (numerically)')
 