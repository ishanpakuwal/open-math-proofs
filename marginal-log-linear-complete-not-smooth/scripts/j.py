import numpy as np, itertools, sys
V=3
X=np.array(list(itertools.product([0,1],repeat=V)))  # 8 x 3
subs=[frozenset(s) for r in range(1,V+1) for s in itertools.combinations(range(V),r)]
def lam_grad(p, L, M):
    # lambda_L^M = 2^-|M| sum_{xM} (-1)^{|x_L|} log p_M(x_M); gradient wrt eta (log-linear) via chain through p
    Ml=sorted(M)
    # p_M
    keys=[tuple(x[Ml]) for x in X]
    pm={}
    for k,pp in zip(keys,p): pm[k]=pm.get(k,0)+pp
    # d lambda / d p(x) = 2^-|M| (-1)^{|x_L|} / p_M(x_M)
    g=np.array([ (2.0**-len(M))*(-1)**sum(x[list(L)]) / pm[k] for x,k in zip(X,keys)])
    return g
# eta coordinates: log p = sum_L (-1)^{|x_L|} eta_L - log Z ; dp/deta_K = p*( s_K(x) - E s_K )
S=np.array([[(-1)**sum(x[list(L)]) for L in subs] for x in X],float)  # 8 x 7
def jac(p, P):
    dpd=p[:,None]*(S - p@S)   # 8 x 7
    rows=[lam_grad(p,L,M)@dpd for (L,M) in P]
    return np.array(rows)
# enumerate complete assignments
choices=[[M for M in subs if L<=M] for L in subs]
allP=[]
for ch in itertools.product(*choices):
    allP.append(list(zip(subs,ch)))
rng=np.random.default_rng(int(sys.argv[1]))
res=[]
for idx,P in enumerate(allP):
    signs=set(); mn=1e9
    for t in range(int(sys.argv[2])):
        a=rng.choice([0.05,0.3,1,3])
        p=rng.dirichlet(np.full(8,a))
        p=np.maximum(p,1e-12); p/=p.sum()
        d=np.linalg.det(jac(p,P))
        signs.add(np.sign(d)); mn=min(mn,abs(d))
    if len(signs)>1: res.append(idx); print('SIGN CHANGE',idx,[(''.join(str(i+1) for i in sorted(L)),''.join(str(i+1) for i in sorted(M))) for L,M in P]); sys.stdout.flush()
print('done',len(allP),len(res))
