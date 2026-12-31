import itertools, numpy as np, sys
n=int(sys.argv[1])
tup=list(itertools.permutations(range(n),2)); idx={t:i for i,t in enumerate(tup)}
A=np.zeros((len(tup),len(tup))); B=np.zeros((n,n)); cnt=0
for p in itertools.permutations(range(n)):
    mx=-1; ok=True
    for i in range(n-1):
        if p[i]>mx: mx=p[i]
        if mx==i: ok=False; break
    if not ok: continue
    cnt+=1
    for x in range(n): B[p[x],x]+=1
    for i,(a,b) in enumerate(tup): A[idx[(p[a],p[b])],i]+=1
evA=sorted(np.linalg.eigvalsh((A+A.T)/2))[::-1]; evB=sorted(np.linalg.eigvalsh(B))[::-1]
print(n,cnt,'pair',[round(e,3) for e in evA[:3]],'B',[round(e,3) for e in evB[:3]],flush=True)
