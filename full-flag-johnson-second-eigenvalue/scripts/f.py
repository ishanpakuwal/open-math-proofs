import itertools, numpy as np, sys
from scipy.sparse import lil_matrix, csr_matrix
from scipy.sparse.linalg import eigsh
def blocks(p):
    n=len(p); cnt=0; mx=-1
    for i in range(n):
        mx=max(mx,p[i])
        if mx==i: cnt+=1
    return cnt
def run(n,r):
    perms=list(itertools.permutations(range(n))); idx={p:i for i,p in enumerate(perms)}
    T=[p for p in perms if blocks(p)==n-r]
    B=np.zeros((n,n))
    for t in T:
        for x in range(n): B[t[x],x]+=1
    lb=sorted(np.linalg.eigvalsh(B))[::-1]
    N=len(perms)
    rows=[];cols=[]
    for i,g in enumerate(perms):
        for t in T:
            h=tuple(t[g[x]] for x in range(n))  # t∘g
            rows.append(i); cols.append(idx[h])
    A=csr_matrix((np.ones(len(rows)),(rows,cols)),shape=(N,N))
    if N<=5040:
        ev=sorted(np.linalg.eigvalsh(A.toarray()))[::-1]
    else:
        ev=sorted(eigsh(A,k=6,which='LA',return_eigenvectors=False))[::-1]
    print(n,r,'|T|',len(T),'lam1',round(ev[0],6),'lam2 graph',round(ev[1],6),'lam2 B',round(lb[1],6), 'EQUAL' if abs(ev[1]-lb[1])<1e-6 else 'DIFF',flush=True)
if __name__=="__main__":
  for n in range(4,9):
    for r in range(3,n):
        if n==8 and r>=6: continue
        run(n,r)
