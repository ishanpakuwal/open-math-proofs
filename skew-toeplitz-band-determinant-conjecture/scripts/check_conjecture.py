import sympy as sp, sys
def A0(n,k):
    return sp.Matrix(n,n,lambda i,j: (1 if 0<j-i<=k else (-1 if 0<i-j<=k else 0)))
def U(n): return sp.Matrix(n,n,lambda i,j: (1 if j>i else (-1 if j<i else 0)))
if __name__=="__main__":
    bad=[]
    for n in range(2,41,2):
        for k in range(1,n):
            A=A0(n,k); V=A.nullspace()
            d=len(V)
            if d==0: continue
            Vm=sp.Matrix.hstack(*V)
            Q=Vm.T*U(n)*Vm
            if Q.rank()!=d: bad.append((n,k,d,Q.rank()))
    print("bad",bad)
    