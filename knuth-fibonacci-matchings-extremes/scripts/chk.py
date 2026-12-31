import itertools
F=[0,1]
for i in range(40): F.append(F[-1]+F[-2])
def maps(S,n):
    S=sorted(S); out=[]
    for d in itertools.product((-1,0,1),repeat=len(S)):
        im=[s+e for s,e in zip(S,d)]
        if all(1<=x<=n for x in im) and len(set(im))==len(im): out.append(dict(zip(S,im)))
    return out
def A(T,n):
    if not T: return 1
    t=max(T); return sum(1 for f in maps(T,n) if f[t]<=t)
bad=0
for n in range(1,11):
    for k in range(0,n+1):
        for S in itertools.combinations(range(1,n+1),k):
            Nv=len(maps(S,n)); s=sorted(S)
            a=A(S,n)
            if a<F[k+1] or (a==F[k+1])!=(list(s)==list(range(1,k+1))): bad+=1;print('B',n,S,a)
            if n not in S:
                if Nv!=sum(A(s[:j],n) for j in range(k+1)): bad+=1;print('A',n,S)
            if 1 in S and n in S and 2<=k<=n-2:
                if Nv<F[k+3]-1 or (Nv==F[k+3]-1)!=(k==2): bad+=1;print('P2',n,S,Nv)
print('bad',bad)
