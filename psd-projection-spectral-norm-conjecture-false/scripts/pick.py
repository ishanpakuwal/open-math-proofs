import numpy as np, sympy as sp, pickle
n=7; K=100
X=np.load('X7.npy'); signs=(1,1,-1,-1,1,1,-1)
D=np.diag(signs); Xd=X@D
S=np.linalg.solve(np.eye(n)+Xd,np.eye(n)-Xd); S=(S-S.T)/2
den=4
Sr=sp.Matrix(n,n,lambda a,b: sp.Rational(round(S[a,b]*den),den))
Xr=((sp.eye(n)-Sr)*(sp.eye(n)+Sr).inv())*sp.diag(*signs)
assert sp.simplify(Xr.T*Xr-sp.eye(n))==sp.zeros(n)
print(Sr); d=sp.lcm([sp.fraction(e)[1] for e in Xr]); print('common den',d)
p=[sp.Integer(K)**(2*(n-1-i)+1) for i in range(n)]; q=[sp.Integer(K)**(2*(n-1-j)) for j in range(n)]
MX=sp.Matrix(n,n,lambda j,i: p[i]/(p[i]+q[j])*Xr[j,i])
G=np.array(MX.evalf(),dtype=float); U,s,Vt=np.linalg.svd(G); print('sigma',s[0])
b=[sp.Rational(round(U[j,0]*1000),1000) for j in range(n)]; a=[sp.Rational(round(Vt[0,i]*1000),1000) for i in range(n)]
c=sum(b[j]*MX[j,i]*a[i] for i in range(n) for j in range(n))
na=sum(x*x for x in a); nb=sum(x*x for x in b)
val=(2*c/(na+nb))**2; print('val',float(val), val>2)
print('Xr num', (Xr*d).tolist()); print('a',a); print('b',b)
pickle.dump((Xr,d,a,b),open('pick.pkl','wb'))
