import numpy as np
from scipy.optimize import minimize
lam=np.array([6.,-36.,-1.]); k=2
M=lam[:,None]/lam[None,:]+lam[None,:]/lam[:,None]+k
def f(x):
    X=x.reshape(3,3); return np.linalg.norm(M*X,2)/np.linalg.norm(X,2)
best=None
rng=np.random.default_rng(0)
for t in range(200):
    r=minimize(f,rng.normal(size=9),method='Nelder-Mead',options={'maxiter':20000,'xatol':1e-12,'fatol':1e-14})
    if best is None or r.fun<best.fun: best=r
print(best.fun); X=best.x.reshape(3,3); X/=np.abs(X).max(); print(np.round(X,4))
# try symmetric simple X guesses
for X in [np.array([[0,1,1],[1,0,0],[1,0,0]]),np.array([[2,-1,-1],[-1,0,0],[-1,0,0]]), np.array([[1,1,1],[1,1,-1],[1,-1,1]])]:
    print(X.tolist(), np.linalg.norm(M*X,2), 4*np.linalg.norm(X,2))
