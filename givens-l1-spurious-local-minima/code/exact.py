import sympy as sp, itertools
r=[1,-1,-1,0,-1,0,0]
n=7
W=sp.Matrix(n,n,lambda i,j: r[(j-i)%n])
print(W*W.T==4*sp.eye(n))
pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
Z=[(a,b) for a in range(n) for b in range(n) if W[a,b]==0]
rows=[]
for (a,b) in Z:
    row=[]
    for (i,j) in pairs:
        M=sp.zeros(n,n); M[i,j]=1; M[j,i]=-1
        row.append((M*W)[a,b])
    rows.append(row)
A=sp.Matrix(rows); print(A.shape, A.rank(), A.det())
# row/col supports distinct?
print(len(set(tuple(W[i,:].applyfunc(lambda x: x!=0)) for i in range(n))))
