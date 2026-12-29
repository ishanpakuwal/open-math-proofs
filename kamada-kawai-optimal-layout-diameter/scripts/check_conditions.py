# check the three first-order conditions for the explicit family, any r: n=r-1
import numpy as np
for n in (1,2,3,6):
    dl=np.sqrt(2)*(1+1/(8*n)); beta=1/(20*n)
    for eta in (1e-3,1e-4,1e-5,1e-6,1e-8):
        b=np.sqrt(eta); h=eta/4; E=1-h; L=np.longdouble
        th=np.r_[0,np.geomspace(1e-3*eta,np.pi/2,4000)].astype(L)
        rng=np.random.default_rng(1); dirs=[np.eye(n)[0],np.ones(n)/np.sqrt(n)]+[x/np.linalg.norm(x) for x in rng.normal(size=(6,n))]
        def av(x1,s,p1,rad,dist,om): # mean over +-i of (|u-p|/dist-1)^2*dist^2
            r=0
            for w in om:
                for sg in(1,-1): r=r+(np.sqrt((x1-p1)**2+s**2-2*sg*rad*s*L(w)+rad**2)-dist)**2
            return r/(2*n)
        oko=okp=True; mo=mp=9
        for om in dirs:
            for sgn in(-1,1):
                c=sgn*np.cos(th); s=np.sin(th)
                Vo=av(c,s,-(1-L(eta)),L(eta),L(dl*eta),om)+beta*av(c,s,L(h),L(b),L(1),om)
                Vp=(dl*eta)**2*av(c,s,-(1-L(eta)),L(eta),L(1),om)+beta/E**2*av(c,s,L(h),L(b),L(E),om)
                if sgn==-1: V0=Vo[0]
                else: W0=Vp[0]
                w=np.minimum(th**2,1)[1:]
                if sgn==-1: mo=min(mo,((Vo-V0)[1:]/w).min()/1); keep=Vp.min()
                else: mo=min(mo,(Vo-V0).min()); mp=min(mp,((Vp-W0)[1:]/w).min()/eta,(keep-W0)/eta**2)
        rA=np.hypot(eta,eta); fo=2*(rA-dl*eta)*eta/rA; rB=np.hypot(1+h,b); fo+=2*beta*(rB-1)*(1+h)/rB
        rA=np.hypot(2-eta,eta); fp=2*(dl*eta)**2*(rA-1)*(2-eta)/rA; rB=np.hypot(1-h,b); fp+=2*beta/E**2*(rB-E)*(1-h)/rB
        print(n,eta,"o margin %.3g"%mo,"o' margin %.3g"%mp,"Vr sum/eta %.4f"%((fo+fp)/eta),"diamAB-1 %.1e"%(np.hypot(1-eta+h,b+eta)-1))
