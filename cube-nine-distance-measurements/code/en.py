import numpy as np, itertools, math
G=np.load('G.npy'); n=28
combs=np.array(list(itertools.combinations(range(n),9)),dtype=np.int8)
print(len(combs))
ranks=np.empty(len(combs),np.int8); smin=np.empty(len(combs)); 
B=200000
for s in range(0,len(combs),B):
    M=G[combs[s:s+B]]            # (b,9,12)
    sv=np.linalg.svd(M,compute_uv=False)
    smin[s:s+B]=sv[:,-1]; ranks[s:s+B]=(sv>1e-8).sum(1)
print('rank counts',np.unique(ranks,return_counts=True))
full=smin[ranks==9]; dep=smin[ranks<9]
print('min kept',full.min(),'max dropped',dep.max() if len(dep) else None)
np.save('dep.npy',combs[ranks<9])
