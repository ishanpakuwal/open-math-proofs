import numpy as np, sympy as sp
src=open('tame.py').read().split("# start: example")[0].replace("4-x","3.5-x").replace("x+6]","x+5.5]")
exec(src)
from scipy.optimize import minimize
z=np.array([6.413,7.398,-0.032,3.807,6.901,-0.004,6.989,3.806,6.611,-6.838,-2.201,-6.838,-2.766,-3.867,-0.001,-3.863,-0.179])
for pen in [1,3,10]:
    r=minimize(lambda x: -score(x,True)[0]+pen*score(x,True)[1], z, method='Nelder-Mead',options={'maxiter':3000})
    z=r.x; print(pen, score(z,True), flush=True)
np.save('tame3.npy',z); print(np.round(z,3))
