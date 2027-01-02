from fractions import Fraction as Fr
import math,sys
N=30
var=sys.argv[1]
D=N+2
ph={'rec':[Fr(1,math.factorial(k)) for k in range(D)],'np':[1,1,Fr(1,2)]+[0]*(D-3),'pl':[1,1,1]+[0]*(D-3)}[var]
def mul(a,b,n): return sum(a[i]*b[n-i] for i in range(n+1))
def compose(phc,g,n):
    tot=Fr(0); pw=[Fr(1)]+[Fr(0)]*n
    for k in range(n+1):
        tot+=phc[k]*pw[n]; pw=[mul(pw,g,j) for j in range(n+1)]
    return tot
f=[Fr(0)]*(N+1)
for n in range(N): f[n+1]=compose(ph,f,n)/(n+1)
B=[[Fr(0)]*(N+1)]; B[0][1]=Fr(1)
while True:
    prev=B[-1]; b=[Fr(0)]*(N+1)
    for n in range(1,N): b[n+1]=compose(ph,prev,n)/(n+1)
    if not any(b): break
    B.append(b)
bad=[]
for k,b in enumerate(B):
    p=[b[n]/f[n] if f[n] else 0 for n in range(N+1)]
    for n in range(k+1,N):
        if p[n+1]>p[n]: bad.append((k,n))
print(var,'p_{n,k} increases (k,n):',bad[:20])
