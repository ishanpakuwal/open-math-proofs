import numpy as np, itertools
X=np.array([[0,1],[1,0]]);Z=np.array([[1,0],[0,-1]]);J=np.array([[0,-1],[1,0]]);I=np.eye(2,dtype=int)
D={'I':I,'X':X,'Z':Z,'Y':J}
S=['IIIX','IIIZ','IIYY','IYXY','XYZY','YIZY','YXXY','YZXY']
def m(s):
    M=np.array([[1]])
    for c in s: M=np.kron(M,D[c])
    return M
M=[m(s) for s in S]
v=np.zeros(16);v[0]=1;v[5]=1;p=np.outer(v,v)/2
tot=np.zeros((16,16))
for r in range(9):
  for sub in itertools.combinations(range(8),r):
    P=np.eye(16)
    for i in sub: P=P@M[i]
    c=np.trace(p@P.T)/16
    if abs(c)>1e-12:
        Pr=np.eye(16)
        for i in reversed(sub): Pr=Pr@M[i]
        sym=np.allclose(P,Pr)
        print(sub, c, 'sym' if sym else 'NOT SYM')
        tot+=c*P
print(np.allclose(tot,p))
