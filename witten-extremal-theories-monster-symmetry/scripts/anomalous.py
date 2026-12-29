# anomalous case: phi=(2E2(2t)-E2(t))/(eta(t)^8/eta(2t)^4), S-side leading integrality of 8*... check phi^2=1+x/64
N=30
def mul(a,b):
    r=[0]*N
    for i,x in enumerate(a):
        for j in range(N-i): r[i+j]+=x*b[j]
    return r
def ep(m,k): # prod (1-q^{mn})^k
    r=[1]+[0]*(N-1)
    for n in range(1,N):
        for _ in range(abs(k)):
            if m*n>=N: break
            if k>0:
                for i in range(N-1,m*n-1,-1): r[i]-=r[i-m*n]
            else:
                for i in range(m*n,N): r[i]+=r[i-m*n]
    return r
sg=lambda n:sum(d for d in range(1,n+1) if n%d==0)
E2=[1]+[-24*sg(n) for n in range(1,N)]
e=[2*(E2[i//2] if i%2==0 else 0)-E2[i] for i in range(N)]
phi=mul(e,mul(ep(1,-8),ep(2,4))); x=mul(ep(2,24),ep(1,-24)); x=[0]+x[:-1]
print(mul(phi,phi)==[(1 if i==0 else 0)+64*x[i] for i in range(N)], phi[:5])
