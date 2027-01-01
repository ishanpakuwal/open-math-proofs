import numpy as np
from scipy.optimize import linprog
def strict_min(U,BIG=1e4):
    d=U.shape[0]; pairs=[(i,j) for i in range(d) for j in range(i+1,d)]; m=len(pairs)
    B=[]
    for (i,j) in pairs:
        M=np.zeros((d,d)); M[i]+=U[j]; M[j]-=U[i]; B.append(M)   # left mult by Omega=E_ij-E_ji
    Z=[(a,b) for a in range(d) for b in range(d) if abs(U[a,b])<1e-12]
    NZ=[(a,b) for a in range(d) for b in range(d) if abs(U[a,b])>=1e-12]
    nz=len(Z); c=np.zeros(m+nz)
    for (a,b) in NZ:
        for k in range(m): c[k]+=np.sign(U[a,b])*B[k][a,b]
    c[m:]=1
    A=[];bb=[]
    for q,(a,b) in enumerate(Z):
        r=np.zeros(m+nz); r[:m]=[B[k][a,b] for k in range(m)]; r[m+q]=-1; A.append(r); bb.append(0)
        r=np.zeros(m+nz); r[:m]=[-B[k][a,b] for k in range(m)]; r[m+q]=-1; A.append(r); bb.append(0)
    best=1e9
    for k in range(m):
        for s in [1,-1]:
            bounds=[(-BIG,BIG)]*m+[(0,None)]*nz
            bounds[k]=(1,BIG) if s==1 else (-BIG,-1)
            r=linprog(c,A_ub=np.array(A),b_ub=bb,bounds=bounds,method='highs')
            best=min(best,r.fun)
    return best
if __name__=="__main__":
    src=open('test.py').read(); exec(src[src.index("def circ7"):src.index("for name,W")])
    import numpy as np
    U=circ7()/2; print("circ7 strict min:",strict_min(U))
    C=np.array([[0,1,1,1],[1,0,1,-1],[1,-1,0,1],[1,1,-1,0]])/np.sqrt(3); print("C4:",strict_min(C))
    P=np.eye(5); print("perm:",strict_min(P))
