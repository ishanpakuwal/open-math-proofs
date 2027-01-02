# random finite frames: C_sigma = ||S_sigma S^{-1}|| never exceeds (sqrt(B/A)+sqrt(A/B))/2
import numpy as np
rng=np.random.default_rng(0); worst=0
for t in range(20000):
  d=rng.integers(2,6); M=rng.integers(d,d+5); F=rng.normal(size=(d,M))*rng.exponential(size=M)
  S=F@F.T; ev=np.linalg.eigvalsh(S); k=rng.integers(1,M)
  C=np.linalg.norm(F[:,:k]@F[:,:k].T@np.linalg.inv(S),2); q=ev[-1]/ev[0]
  worst=max(worst,C/((1+q)/(2*np.sqrt(q))))
print('largest C_sigma / bound over 20000 random frames:',worst)
