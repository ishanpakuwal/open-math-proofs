import sys
from sympy import Matrix
def odd(x):
    while x%2==0: x//=2
    return x
def mats(n):
    N=2**n
    A=[[0]*(N+1) for _ in range(N+1)]
    for i in range(1,N+1):
        for j in range(1,N+1):
            if i!=j and odd(j-i)%4==1: A[i][j]=1
    import copy
    B=copy.deepcopy(A); C=copy.deepcopy(A)
    for v in range(1,N+1):
        if v%2==0: B[0][v]=1; C[v][0]=1
        else: B[v][0]=1; C[0][v]=1
    return B,C
def det(M):
    import flint
    return int(flint.fmpz_mat(M).det())
for n in range(1,int(sys.argv[1])+1):
    B,C=mats(n); b,c=det(B),det(C); print(n,b,c,b-c,flush=True)
