"""Counterexamples to Remark 16 of Hadjimichael-Ketcheson-Loczi, arXiv:2105.07403.
M_{1,j} is taken literally from the paper's formula (54):
  M_{1,j} = (1/m) sum_{l=1}^m [ (1 - th(1-th) nu^2 psi_l^2) cos((j-1)xi_l) + nu psi_l sin((j-1)xi_l) ] / (1 + th^2 nu^2 psi_l^2),
  xi_l = 2 pi (l-1)/m,  psi = symbol of the centered scheme  D u_j = sum_r c_r (u_{j+r} - u_{j-r}) / (2h),
  psi(x) = sum_r c_r sin(r x).
Part A: rigorous interval evaluation (mpmath.iv) of M_{1,m} > 0.
Part B: independent check: build L (circulant) and M = (I - th nu L)^{-1}(I + (1-th) nu L) in floating point,
        compare the whole first row with (54) under the orientation that matches, report M_{1,m}.
"""
import mpmath as mp, numpy as np
from mpmath import iv
iv.dps=50
def M1j_iv(m,coef,th,nu,j):
    s=iv.mpf(0); th=iv.mpf(th); nu=iv.mpf(nu)
    for l in range(1,m+1):
        xi=2*iv.pi*(l-1)/m
        p=sum(iv.mpf(c)*iv.sin(r*xi) for r,c in enumerate(coef,1))
        s+=((1-th*(1-th)*nu**2*p**2)*iv.cos((j-1)*xi)+nu*p*iv.sin((j-1)*xi))/(1+th**2*nu**2*p**2)
    return s/m
cases=[("averaged 5-point scheme (u_{j+1}-u_{j-1}+u_{j+2}-u_{j-2})/(6h)",[mp.mpf(1)/3,mp.mpf(1)/3],8,"57"),
       ("5-point scheme [25(u_{j+1}-u_{j-1})-12(u_{j+2}-u_{j-2})]/(2h), positive symbol",[25,-12],16,"12.09/25")]
for name,coef,m,nus in cases:
    nu0=mp.mpf(eval(nus))
    print(name, " m =",m)
    # consistency: sum r c_r = 1
    print("   consistency sum r*c_r =",sum(r*c for r,c in enumerate(coef,1)))
    for th in ["1","1/2","1/4"]:
        t=mp.mpf(eval(th)); nu=nu0/t      # theta*nu fixed
        v=M1j_iv(m,coef,t,nu,m)
        print("   theta=%s nu=%s : M_{1,m} in [%s, %s]  ->  positive: %s"%(th,mp.nstr(nu,8),mp.nstr(mp.mpf(v.a.a),15),mp.nstr(mp.mpf(v.b.b),15),v.a>0))
    # Part B
    cf=[float(c) for c in coef]; t=1.0; nu=float(nu0)
    j=np.arange(m); L=np.zeros((m,m))
    for r,c in enumerate(cf,1):
        L[j,(j+r)%m]+=c/2; L[j,(j-r)%m]-=c/2
    for sgn in (1,-1):
        Mm=np.linalg.solve(np.eye(m)-t*nu*sgn*L,np.eye(m)+(1-t)*nu*sgn*L)
        row=[float(mp.mpf(M1j_iv(m,coef,t,nu,jj).mid)) for jj in range(1,m+1)]
        if np.allclose(Mm[0],row,atol=1e-12):
            print("   matrix check (orientation %+d): first row of M equals (54); M_{1,m} = %.6e, min entry of M = %.3e"%(sgn,Mm[0,m-1],Mm.min()))
