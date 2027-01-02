# 5-chain x0->x1->x2->x3->x4 following S -I-> M -P-> S -I-> M -P-> S.
# Check: each reversed conditional p(x_i | x_{i+1}) (from the G-joint) is hurdle-Gaussian in x_i with
# fixed variance, logit and mean polynomial (affine) in x_{i+1}; and the leaf marginal is root-form.
import numpy as np
from numpy.polynomial import polynomial as P
sig=lambda x:1/(1+np.exp(-x))
phi=lambda x,m,v: np.exp(-(x-m)**2/(2*v))/np.sqrt(2*np.pi*v)
rng=np.random.default_rng(3)
X=np.linspace(-14,14,28001); dx=X[1]-X[0]
# node spec: function giving (P(nonzero), mean, var) given parent value y (scalar, y==0 allowed)
pi0,m0,v0=0.4,0.3,1.0
# x1: I-edge, means differ by 1_x0
q1=(0.35,0.7); mu1=(-1.0,1.5); v1=0.8
# marginal weights of x1's components
w1=np.array([(1-pi0)*q1[0], pi0*q1[1]])
# x2: P-edge: P(x2!=0|x1)=posterior of comp 1 of x1 (t!=0), r0 at x1=0 ; mean const
r2=0.55; m2,v2=-0.5,1.3
# x3: I-edge from S node x2, means differ
q3=(0.6,0.25); mu3=(0.8,-1.2); v3=0.6
# x4: P-edge with eps=-1
r4=0.3; m4,v4=1.0,0.7
def spec(i,y):
    a=int(y!=0)
    if i==1: return q1[a], mu1[a], v1
    if i==2:
        if y==0: return r2,m2,v2
        L=np.log(w1[1]*phi(y,mu1[1],v1)/(w1[0]*phi(y,mu1[0],v1))); return sig(L),m2,v2
    if i==3: return q3[a], mu3[a], v3
    if i==4:
        if y==0: return r4,m4,v4
        L=np.log(w3[1]*phi(y,mu3[1],v3)/(w3[0]*phi(y,mu3[0],v3))); return sig(-L),m4,v4
# marginals: atom a_i and density d_i on grid
def vec_spec(i,Y):
    out=[spec(i,y) for y in Y]; return np.array(out).T
atom=[1-pi0]; dens=[pi0*phi(X,m0,v0)]
w3=None
for i in range(1,5):
    if i==3:
        P2nz=1-atom[2]; w3=np.array([atom[2]*q3[0], P2nz*q3[1]])
    # transition: from parent atom and parent density
    p0,mm0,vv0=spec(i,0.0)
    # parent density part: p(x_i != 0 | y) etc
    Ysub=X[::20].copy(); Ysub[Ysub==0]=1e-12; pp,mm,vv=vec_spec(i,Ysub); dsub=dens[i-1][::20]*dx*20
    a=atom[i-1]*(1-p0)+np.sum(dsub*(1-pp))
    d=atom[i-1]*p0*phi(X,mm0,vv0)+ (dsub*pp)@phi(X[None,:],mm[:,None],vv[:,None])
    atom.append(a); dens.append(d)
    print(i,'mass',a+d.sum()*dx)
# leaf marginal given nonzero: single Gaussian? fit log density quadratic
def quadres(logd,Xs):
    c=P.polyfit(Xs,logd,4); return c
msk=np.abs(X)<4
print('leaf x4 log-density quartic fit coeffs (x^3,x^4 should be ~0):',quadres(np.log(dens[4][msk]),X[msk])[3:])
print('x2 marginal:',quadres(np.log(dens[2][msk]),X[msk])[3:])
print('x1 marginal (mixture, expect nonzero):',quadres(np.log(dens[1][msk]),X[msk])[3:])
# reversed conditional x_i | x_{i+1}=y : for x_i!=0 density ∝ dens_i(x) p(y|x). check log in x is quadratic with leading -1/(2 v_i)
vi={0:v0,1:v1,2:v2,3:v3}
for i in range(0,4):
    for y in [0.0,-1.3,0.4,2.1]:
        Xs=X[msk][::10]; Xs=Xs[Xs!=0]
        pp,mm,vv=vec_spec(i+1,Xs)
        lik=(1-pp) if y==0 else pp*phi(y,mm,vv)
        ld=np.log(dens[i][msk][::10][X[msk][::10]!=0]*lik)
        c=P.polyfit(Xs,ld,4)
        print(f'x{i}|x{i+1}={y}: x^2 coef {c[2]:.6f} (want {-1/(2*vi[i]):.6f}), x^3 {c[3]:.1e}, x^4 {c[4]:.1e}')
