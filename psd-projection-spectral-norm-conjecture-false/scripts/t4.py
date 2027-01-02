import numpy as np, mpmath as mp, time, pickle
h=3.0; k=64
s=h*np.arange(k); t=s+h/2
M=1/(1+np.exp(np.subtract.outer(t,s)))   # M[j,i]=p_i/(p_i+q_j), p=e^s, q=e^t
I=np.arange(k)[:,None]; J=np.arange(k)[None,:]
R=1/(I-J+0.5); best=0; bestR=None
for it in range(400):
  R/=np.linalg.norm(R,2)
  G=M*R; U,sv,Vt=np.linalg.svd(G)
  if sv[0]>best: best=sv[0]; bestR=R.copy()
  g=M*np.outer(U[:,0],Vt[0]); R=R+0.5*g/np.linalg.norm(g,2)
print('multiplier lower bound',best)
# rational-ish R: round to 6 decimals
X=np.round(bestR*1e6)/1e6
print('rounded lin',np.linalg.norm(M*X,2)/np.linalg.norm(X,2))
pickle.dump(X,open('X.pkl','wb'))
mp.mp.dps=140
eps=mp.mpf(10)**-12
n=2*k
A=mp.zeros(n,n)
for i in range(k): A[i,i]=mp.e**(mp.mpf(3)*i)
for j in range(k): A[k+j,k+j]=-mp.e**(mp.mpf(3)*j+mp.mpf(1.5))
for j in range(k):
  for i in range(k):
    v=eps*mp.mpf(str(X[j,i])); A[k+j,i]=v; A[i,k+j]=v
t0=time.time(); E,Q=mp.eigsy(A); print('eig',time.time()-t0)
D=mp.zeros(n,n)
for a in range(n):
  if E[a]>0: D[a,a]=E[a]
P=Q*D*Q.T
for i in range(k): P[i,i]-=A[i,i]
Pn=np.array([[float(P[a,b]) for b in range(n)] for a in range(n)])
Xn=X*1e-12
print('ratio',np.linalg.norm(Pn,2)/np.linalg.norm(Xn,2))
