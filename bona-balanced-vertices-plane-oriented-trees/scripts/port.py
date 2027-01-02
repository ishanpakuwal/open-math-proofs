from fractions import Fraction as Fr
from math import comb
N=45
def mul(a,b,n): return sum(a[i]*b[n-i] for i in range(n+1))
f=[Fr(0)]+[Fr(comb(2*m-2,m-1),m*2**(m-1)) for m in range(1,N+1)]
# balanced-root series: b0=x, b_k' = b_{k-1}/(1-b_{k-1})
B=[[Fr(0)]*(N+1)]; B[0][1]=Fr(1)
while True:
    prev=B[-1]
    # g = prev/(1-prev) = sum prev^j
    g=[Fr(0)]*(N+1); pw=prev[:]
    while any(pw):
        g=[g[i]+pw[i] for i in range(N+1)]
        pw=[mul(pw,prev,n) for n in range(N+1)]
    b=[Fr(0)]+[g[n]/(n+1) for n in range(N)]
    if not any(b): break
    B.append(b)
bal=[sum(bb[n] for bb in B) for n in range(N+1)]
p=[None]+[bal[n]/f[n] for n in range(1,N+1)]
P=[None]
for n in range(1,N+1):
    S=sum(p[m]/((2*m-1)*(2*m+1)) for m in range(1,n))
    P.append(((2*n-1)*S+p[n])/n)
for n in range(1,N+1): print(n, str(P[n]) if n<10 else '', float(P[n]), float(p[n]))
print('decrease steps', [n for n in range(1,N) if P[n+1]<P[n]])
print('increase steps', [n for n in range(1,N) if P[n+1]>P[n]])
print('limit approx', float(2*sum(p[m]/((2*m-1)*(2*m+1)) for m in range(1,N+1))))

