# Remark check: non-symmetric positive doubly stochastic A, target prod_{k>=2}(1-sigma_k^2)^{-1/2}
import numpy as np, importlib.util, sys
spec=importlib.util.spec_from_file_location('c','check.py')
src=open('check.py').read().split("A2=[[")[0]; ns={}; exec(src,ns)
A=[[0.5,0.2,0.3],[0.1,0.5,0.4],[0.4,0.3,0.3]]
s=np.linalg.svd(np.array(A)),
sv=sorted(np.linalg.svd(np.array(A))[1])[::-1]
print('target',np.prod([(1-x*x)**-0.5 for x in sv[1:]]))
for m in [10,20,40,60]: print(' m',m,float(ns['lhs'](A,m)))
