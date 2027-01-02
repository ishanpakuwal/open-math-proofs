import numpy as np, cvxpy as cp
for n in [2,3,4,5,6,8,10,12,16,24,32]:
  T=np.tril(np.ones((n,n)),-1)
  Z=cp.Variable((2*n,2*n),PSD=True); t=cp.Variable()
  cons=[Z[:n,n:]==T, cp.diag(Z)<=t]
  cp.Problem(cp.Minimize(t),cons).solve(solver=cp.CLARABEL)
  print(n, float(t.value))
