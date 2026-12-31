import numpy as np, itertools
rng=np.random.default_rng(1)
def data(P,A,N=12):
    return np.array([np.linalg.matrix_power(P,n)[np.ix_(A,A)] for n in range(N)])
# directed cycle S=6, hidden {1,3} nonadjacent -> check two chains with same data are equal (random search for counterexample impossible; instead verify swap ambiguity for adjacent)
S=6
def cyc(d):
    P=np.zeros((S,S))
    for i in range(S): P[i,i]=d[i]; P[i,(i+1)%S]=1-d[i]
    return P
d=rng.random(S); d2=d.copy(); d2[[1,2]]=d2[[2,1]]
A=[0,3,4,5]
print("adjacent hidden swap same data:",np.allclose(data(cyc(d),A),data(cyc(d2),A)))
A=[0,2,4,5]
d3=d.copy(); d3[[1,3]]=d3[[3,1]]
print("nonadjacent swap differs:",not np.allclose(data(cyc(d),A),data(cyc(d3),A)))
# reconstruct from K0,K1 for A=[0,2,4,5]: hidden 1,3
P=cyc(d); M=data(P,A); H=[1,3]
PAA=M[1]; 
# K_m via first return recursion
K=[]
for n in range(1,10):
    Kn1=M[n+1]-PAA@M[n]-sum(K[m]@M[n-1-m] for m in range(n-1))
    K.append(Kn1)
print("K0(0->2) =",K[0][0,1],"expected",P[0,1]*P[1,2]," d1 rec",K[1][0,1]/K[0][0,1],d[1])
# penta-sun
edges=[(1,2),(2,3),(3,6),(3,4),(4,5),(4,8),(2,7),(7,8),(7,9),(8,10)]
def rnd():
    P=np.zeros((11,11))
    for (i,j) in edges: P[i,j]=rng.random(); P[j,i]=rng.random()
    for i in range(1,11): P[i,i]=rng.random()*(rng.random()<0.7)
    P=P[1:,1:]; P=P/P.sum(1,keepdims=True); return P
P=rnd(); Ap=[1,3,6,7,8,9]  # 0-indexed {2,4,7,8,9,10}
M=data(P,Ap,14); PAA=M[1]; K=[]
for n in range(1,12):
    K.append(M[n+1]-PAA@M[n]-sum(K[m]@M[n-1-m] for m in range(n-1)))
p=lambda i,j:P[i-1,j-1]
ix={2:0,4:1}
g=K[0][0,1]; c=[K[m][0,1]/g for m in range(4)]
P33=c[1]; x=c[2]-P33**2; P66=(c[3]-P33**3-2*P33*x)/x
print("P33,P66,P36P63",P33,p(3,3),P66,p(6,6),x,p(3,6)*p(6,3))
