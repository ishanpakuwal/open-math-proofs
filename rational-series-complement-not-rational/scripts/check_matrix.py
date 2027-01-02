import numpy as np
def a(n):
    x,y=1,1
    for _ in range(n): x,y=y,2*y-5*x
    return x
M=np.array([[3,4,6,0],[0,3,4,6],[6,0,3,4],[4,6,0,3]],dtype=object)
u=np.array([0,0,1,7],dtype=object); v=np.array([3,0,2,1],dtype=object)
R=np.identity(4,dtype=object)
for n in range(30):
    P=u.dot(R).dot(v)
    lhs=16**(n+1)-2*a(n+1)**2
    rhs=4*16**n+12*(16**n-13**n)+5**n+P
    assert lhs==rhs,(n,lhs,rhs)
    R=R.dot(M)
print("ok", [16**n-2*a(n)**2 for n in range(5)])
# full 9x9 G
G=np.zeros((9,9),dtype=object)
# states: 0=s0, 1=A, 2=t1, 3=t2, 4=F5, 5..8 circ
G[0,1]=4;G[0,2]=1;G[0,4]=1;G[0,5:9]=u
G[1,1]=16;G[2,2]=16;G[2,3]=36;G[3,3]=13;G[4,4]=5;G[5:9,5:9]=M
y=np.zeros(9,dtype=object);y[0]=1;y[1]=1;y[3]=1;y[4]=1;y[5:9]=v
x=np.zeros(9,dtype=object);x[0]=1
R=np.identity(9,dtype=object)
for n in range(25):
    f=16**n-(2*a(n)**2 if n>0 else 0)
    assert x.dot(R).dot(y)==f,(n)
    R=R.dot(G)
print("G ok"); print(G.tolist())
