import numpy as np, itertools, pickle, sys
B=list(itertools.combinations(range(7),4)); BI={b:i for i,b in enumerate(B)}
perms=list(itertools.permutations(range(7)))
# for each perm: index map and sign for each basis
def psign(t):
    t=list(t); s=1
    for i in range(len(t)):
        for j in range(i+1,len(t)):
            if t[i]>t[j]: s=-s
    return s
IDX=np.zeros((len(perms),35),dtype=np.int64); SG=np.zeros((len(perms),35),dtype=np.int8)
for pi,p in enumerate(perms):
    for bi,b in enumerate(B):
        img=[p[x] for x in b]
        IDX[pi,bi]=BI[tuple(sorted(img))]; SG[pi,bi]=psign(img)
# reorientation signs: for r in 0..127, sign of basis = prod over elements in basis of (-1)^bit
R=np.array([[np.prod([(-1)**((r>>x)&1) for x in b]) for b in B] for r in range(128)],dtype=np.int8)
def chi(V):
    return np.array([int(np.sign(round(np.linalg.det(V[list(b)])))) for b in B],dtype=np.int8)
def canon(c):
    # relabel: new chirotope c'(b) = c(p^-1 ...) ; we just take all images: c'[IDX[pi,bi]] = SG*c[bi]
    imgs=np.zeros((len(perms),35),dtype=np.int8)
    np.put_along_axis(imgs,IDX,SG*c[None,:],axis=1)
    allv=(imgs[:,None,:]*R[None,:,:]).reshape(-1,35)
    allv=np.concatenate([allv,-allv])
    # lexicographic min
    keys=[tuple(x) for x in np.unique(allv,axis=0)[:1]]
    stab=0
    return keys[0]
rng=np.random.default_rng(int(sys.argv[1]))
found={}
for it in range(int(sys.argv[2])):
    if len(found)>=11: break
    k=rng.choice([3,10,100])
    V=rng.integers(-k,k+1,size=(7,4)).astype(float)
    c=chi(V)
    if 0 in c: continue
    key=canon(c)
    if key not in found: found[key]=V.astype(int); print("new class",len(found),"at",it,flush=True)
pickle.dump(found,open(f'./cls_{sys.argv[1]}.pkl','wb'))
print("classes",len(found))
