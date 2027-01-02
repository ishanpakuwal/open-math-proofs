from fractions import Fraction as Fr
import sys, math
N=int(sys.argv[1]); var=sys.argv[2]
D=N+2
if var=='np': ph=[1,1,Fr(1,2)]
elif var=='pl': ph=[1,1,1]
elif var=='bin': ph=[1,2,1]
elif var=='ter': ph=[1,3,3,1]
elif var=='rec': ph=[Fr(1,math.factorial(k)) for k in range(D)]
elif var=='por': ph=[1]*D
elif var=='u12': ph=[1,0,1]   # 0 or 2 children, plane
ph=ph+[0]*(D-len(ph))
def mul(a,b,n): return sum(a[i]*b[n-i] for i in range(n+1))
def compose(phc,g,n):
    # [x^n] sum_k phc[k] g^k, g[0]=0
    tot=Fr(0); pw=[Fr(1)]+[Fr(0)]*n
    for k in range(0,n+1):
        tot+=phc[k]*pw[n]
        pw=[mul(pw,g,j) for j in range(n+1)]
    return tot
f=[Fr(0)]*(N+1)
for n in range(N): f[n+1]=compose(ph,f,n)/(n+1)
# root balanced rank k: b_k' = phi(b_{k-1}) - phi(0)  (at least one child), b_0 = x*phi0
B=[[Fr(0)]*(N+1)]; B[0][1]=Fr(ph[0])
while True:
    prev=B[-1]; b=[Fr(0)]*(N+1)
    for n in range(1,N): b[n+1]=compose(ph,prev,n)/(n+1)
    if all(x==0 for x in b): break
    B.append(b)
bal=[sum(bb[n] for bb in B) for n in range(N+1)]
p=[None]+[bal[n]/f[n] for n in range(1,N+1)]
inc=[n for n in range(2,N+1) if p[n]>p[n-1]]
print(var,'p_n increases at',inc)
print([round(float(p[n]),4) for n in range(1,N+1)])
# pi_n(m): G_m' = m*f[m] x^{m-1} + phi'(f) G_m
dph=[Fr(0)]*(N+1)
dphc=[(k+1)*ph[k+1] for k in range(D-1)]+[0]
for n in range(N+1): dph[n]=compose(dphc,f,n)
tails_ok=True
pis={}
for m in range(1,N+1):
    g=[Fr(0)]*(N+1)
    for n in range(N):
        g[n+1]=((m*f[m] if n+1==m else 0)+mul(dph,g,n))/(n+1)
    pis[m]=g
for n in range(1,N):
    for t in range(1,n+1):
        a=sum(pis[m][n] for m in range(t,n+1))/(n*f[n])
        b=sum(pis[m][n+1] for m in range(t,n+2))/((n+1)*f[n+1])
        if b<a: tails_ok=False; print('dominance fails',n,t,float(a),float(b)); break
print('stochastic dominance ok' if tails_ok else '')
P=[sum(pis[m][n]*p[m] for m in range(1,n+1))/(n*f[n]) for n in range(1,N+1)]
print('P inc at',[n for n in range(1,N) if P[n]>P[n-1]])
