import numpy as np, itertools
X=np.array([[0,1],[1,0]]);Z=np.array([[1,0],[0,-1]]);J=np.array([[0,-1],[1,0]]);I=np.eye(2,dtype=int)
D={'I':I,'X':X,'Z':Z,'Y':J}
S=['IIIX','IIIZ','IIYY','IYXY','XYZY','YIZY','YXXY','YZXY']
def m(s):
    M=np.array([[1]])
    for c in s: M=np.kron(M,D[c])
    return M
M=[m(s) for s in S]
for a in M: assert (a==a.T).all() and (a@a==np.eye(16)).all()
for i,j in itertools.combinations(range(8),2): assert (M[i]@M[j]+M[j]@M[i]==0).all()
e0=np.zeros(16,int);e0[0]=1
used=[np.nonzero(a@e0)[0][0] for a in M]
print('images of e0:',used)
for mm in range(16):
    v=e0.copy(); v[mm]+=1
    if mm!=0 and all(v@a@v==0 for a in M): print('m=',mm, 'bits', format(mm,'04b'))
