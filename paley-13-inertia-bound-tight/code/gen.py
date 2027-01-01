from fractions import Fraction as F
import numpy as np, math
p=13; Q={(x*x)%p for x in range(1,p)}
E=[(i,j) for i in range(p) for j in range(i+1,p) if (j-i)%p in Q]
w=[3, 4, 3, -2, 2, -2, 4, -3, -2, 2, 2, 2, 3, -4, -2, 2, -3, -3, -2, 2, -2, -2, -2, 1, 2, -2, -1, 3, -4, 2, -3, -2, 3, 3, 3, -2, -4, -4, -3]
W=[[0]*p for _ in range(p)]
for (i,j),x in zip(E,w): W[i][j]=W[j][i]=x
ev=sorted(np.linalg.eigvalsh(np.array(W,float))); print(ev)
# points (numerator over 100)
pts=[-1200,-1100,-1000,10,35,45,55,80,102,200,400,700,1000,1200]
for k in range(13): assert pts[k]/100<ev[k]<pts[k+1]/100, k
def mat(a): return [[(a if i==j else 0)-100*W[i][j] for j in range(p)] for i in range(p)]
def cert(N):
    # rational LU without pivoting
    A=[[F(x) for x in r] for r in N]; n=p
    L=[[F(int(i==j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        assert A[c][c]!=0
        for r in range(c+1,n):
            f=A[r][c]/A[c][c]; L[r][c]=f
            A[r]=[a-f*b for a,b in zip(A[r],A[c])]
    U=A
    # T = D L^{-1}
    Li=[[F(int(i==j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        for r in range(c+1,n):
            f=L[r][c]
            Li[r]=[a-f*b for a,b in zip(Li[r],Li[c])]
    T=[];V=[]
    for i in range(n):
        d=1
        for x in Li[i]+U[i]: d=d*x.denominator//math.gcd(d,x.denominator)
        T.append([int(x*d) for x in Li[i]]); V.append([int(x*d) for x in U[i]])
    # check
    for i in range(n):
        for j in range(n):
            assert sum(T[i][k]*N[k][j] for k in range(n))==V[i][j]
    return T,V
def lm(M): return '!![' + ';\n  '.join(', '.join(str(x) for x in r) for r in M)+']'
out=[]
signs=[]
for k,a in enumerate(pts):
    N=mat(a); T,V=cert(N)
    dT=math.prod(T[i][i] for i in range(p)); dV=math.prod(V[i][i] for i in range(p))
    s=(1 if dT*dV>0 else -1); signs.append(s)
    out.append((a,T,V,dT>0,dV>0,s))
print(signs)
pickle=__import__('pickle'); pickle.dump((W,pts,out),open('cert.pkl','wb'))
print(max(abs(x) for (_,T,V,_,_,_) in out for M in (T,V) for r in M for x in r))
N0=[[-W[i][j] for j in range(p)] for i in range(p)]
N0s=[N0[1],N0[0]]+N0[2:]
try:
    T,V=cert(N0s); print('swap01 ok', math.prod(V[i][i] for i in range(p)), math.prod(T[i][i] for i in range(p)))
except AssertionError as e: print('fail')
