import numpy as np, mpmath as mp, sys
mp.mp.dps=80
X=np.load('X7.npy'); n=7
def run(K,eps,den=100):
  Xr=[[mp.mpf(int(round(X[j,i]*den)))/den for i in range(n)] for j in range(n)]
  N=2*n
  U=[]; Wv=[]
  for i in range(n):
    v=[mp.mpf(0)]*N; v[i]=mp.mpf(1)
    for j in range(n): v[n+j]=eps*Xr[j][i]/(mp.mpf(K)**(2*(n-1-i)+1)+mp.mpf(K)**(2*(n-1-j)))
    U.append(v)
  for j in range(n):
    v=[mp.mpf(0)]*N; v[n+j]=mp.mpf(1)
    for i in range(n): v[i]=-eps*Xr[j][i]/(mp.mpf(K)**(2*(n-1-i)+1)+mp.mpf(K)**(2*(n-1-j)))
    Wv.append(v)
  def gs(L):
    out=[]
    for v in L:
      w=v[:]
      for o in out:
        c=sum(a*b for a,b in zip(w,o))/sum(b*b for b in o); w=[a-c*b for a,b in zip(w,o)]
      out.append(w)
    return out
  U=gs(U); Wv=gs(Wv)
  Z=mp.zeros(N,N); A=mp.zeros(N,N)
  for i,u in enumerate(U):
    p=mp.mpf(K)**(2*(n-1-i)+1); nn=sum(a*a for a in u)
    for a in range(N):
      for b in range(N):
        t=p*u[a]*u[b]/nn; Z[a,b]+=t; A[a,b]+=t
  for j,w in enumerate(Wv):
    q=mp.mpf(K)**(2*(n-1-j)); nn=sum(a*a for a in w)
    for a in range(N):
      for b in range(N): A[a,b]-=q*w[a]*w[b]/nn
  E=mp.zeros(N,N)
  for a in range(N):
    for b in range(N):
      E[a,b]=(A[a,b] if (a<n and b<n) else 0)-Z[a,b]
  R=np.array([[float(A[n+j,i]) for i in range(n)] for j in range(n)])
  En=np.array([[float(E[a,b]) for b in range(N)] for a in range(N)])
  # check blocks
  A11=np.array([[float(A[a,b]) for b in range(n)] for a in range(n)]); A22=np.array([[float(A[n+a,n+b]) for b in range(n)] for a in range(n)])
  ok1=all(mp.det(mp.matrix([[A[a,b] for b in range(m)] for a in range(m)]))>0 for m in range(1,n+1)); ok2=all(mp.det(mp.matrix([[-A[n+a,n+b] for b in range(m)] for a in range(m)]))>0 for m in range(1,n+1))
  return np.linalg.norm(En,2)/np.linalg.norm(R,2), ok1, ok2
for K in [10,30,100,1000]:
  for eps in [mp.mpf('1e-3'),mp.mpf('1e-6')]:
    r,a,b=run(K,eps); print(K,float(eps),r,r*r,a,b)
