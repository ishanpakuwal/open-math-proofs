# check: sigma(p)=d_p^2 - C(p) == 0 mod (b-1) except few p, and (b-1)n^2 = -sum_p sigma'(p) b^p identity via M
import random
def digs(x,b):
    r=[]
    while x: r.append(x%b); x//=b
    return r
def mono(x,b):
    d=digs(x,b); return all(d[i]>=d[i+1] for i in range(len(d)-1))
for b in [10,17,26]:
    # take solutions from tree search
    import subprocess
    sols=[]
    stack=[(d,1,d) for d in range(1,b)]
    while stack and len(sols)<4000:
        n,k,ld=stack.pop(); sq=n*n; x=sq; prev=None; ok=True
        for i in range(k):
            dd=x%b; x//=b
            if prev is not None and dd>prev: ok=False;break
            prev=dd
        if not ok: continue
        if mono(sq,b): sols.append(n)
        if k<18:
            for d in range(1,ld+1): stack.append((n+d*b**k,k+1,d))
    worst=0
    for n in sols:
        d=digs(n,b); N=len(d)
        M=[0]*(2*N+1)
        for i in range(N):
            for j in range(N): M[i+j]+=d[i]*d[j]
        dM=[M[p]-(M[p-1] if p>0 else 0) for p in range(2*N+1)]
        bad=sum(1 for v in dM if v%(b-1))
        worst=max(worst,bad)
    print(b,len(sols),"max #positions with dM != 0 mod b-1:",worst)
