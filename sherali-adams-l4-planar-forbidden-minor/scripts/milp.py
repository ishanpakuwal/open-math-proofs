import numpy as np, itertools, time, sys
from fractions import Fraction as F
exec(open('dec.py').read().split('# random search')[0])
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix, csr_matrix, vstack, hstack
# directions
def dirn(a,b):
    if a==0 and b==0: return None,0
    g=max(abs(a),abs(b)); return (F(-a)/g,F(-b)/g), g   # e = -S/|S|_inf, t=g
groups={}; zero=[]
for i,r in enumerate(rows):
    e,t=dirn(r[2],r[3])
    if e is None: zero.append(i)
    else: groups.setdefault(e,[]).append((i,float(t)))
D=list(groups); print('dirs',len(D),'zero rows',len(zero))
# zero rows check
bad0=0
for i in zero:
    c=Y[i]; res=linprog(c,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=beq,b_eq=[1],bounds=[(None,None)]*len(subs),method='highs')
    if res.fun+Cst[i] < -1e-7: bad0+=1
print('zero-direction violations',bad0,flush=True)
# combos
combos=[]
for a,b in itertools.combinations(range(len(D)),2):
    if D[a][0]==-D[b][0] and D[a][1]==-D[b][1]: combos.append(((a,b),(1,1)))
for a,b,c in itertools.combinations(range(len(D)),3):
    M3=np.array([[float(D[k][0]) for k in (a,b,c)],[float(D[k][1]) for k in (a,b,c)]])
    # find lambda>0 with M3 lambda=0
    ns=np.linalg.svd(np.vstack([M3,np.zeros(3)]))[2][-1]
    if np.allclose(M3@ns,0) and (np.all(ns>1e-12) or np.all(ns<-1e-12)) and np.linalg.matrix_rank(M3)==2:
        combos.append(((a,b,c),tuple(abs(ns))))
print('combos',len(combos),flush=True)
np.save('dummy.npy',np.zeros(1))
pickle.dump((D,groups,combos),open('combos.pkl','wb'))
