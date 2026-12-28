import random, itertools
from functools import lru_cache
def run(n,D):
    # exact OPT by subset DP over binary trees
    full=(1<<n)-1
    def cross(A,B):
        a=[i for i in range(n) if A>>i&1]; b=[i for i in range(n) if B>>i&1]
        return sum(D[x][y] for x in a for y in b)/(2*len(a)*len(b))
    @lru_cache(None)
    def opt(S):
        if S&(S-1)==0: return 0.0
        low=S&-S; best=1e18; sub=(S-1)&S
        while sub:
            if sub&low:
                o=S^sub
                if o: best=min(best,cross(sub,o)+opt(sub)+opt(o))
            sub=(sub-1)&S
        return best
    O=opt(full)
    # UPGMA, random tie-break
    cl=[[i] for i in range(n)]; sc=0
    while len(cl)>1:
        best=None
        for i in range(len(cl)):
            for j in range(i+1,len(cl)):
                v=sum(D[x][y] for x in cl[i] for y in cl[j])/(len(cl[i])*len(cl[j]))
                if best is None or v<best[0]-1e-12 or (abs(v-best[0])<1e-12 and random.random()<.5): best=(v,i,j)
        v,i,j=best; sc+=v/2; cl[i]=cl[i]+cl[j]; del cl[j]
    return sc,O
worst={}
random.seed(1)
for trial in range(3000):
    n=random.randint(3,9)
    k=random.choice(['u','b','s'])
    D=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            if k=='u': v=random.random()
            elif k=='b': v=random.choice([0,0,0,1])
            else: v=random.choice([0,1,10,1000])*random.random()
            D[i][j]=D[j][i]=v
    u,o=run(n,D)
    if o>1e-12:
        r=u/o
        if r>worst.get(n,(0,))[0]: worst[n]=(r,)
        assert u<=n/2*o+1e-9,(n,u,o)
print({n:round(worst[n][0],3) for n in sorted(worst)}, 'bound n/2 holds')
