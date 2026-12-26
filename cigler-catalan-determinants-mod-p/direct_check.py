"""Direct determinant checks (exact integer arithmetic, Bareiss via sympy)."""
from math import comb
from sympy import Matrix
def m3(x): return {0:0,1:1,2:-1}[x%3]
def C(n,k): return 0 if n<0 else (1 if n==0 else k*comb(2*n+k-1,n)//(n+k))
def v2(x): return (x&-x).bit_length()-1
print("Conj 14, n=1..40:", all(Matrix(n,n,lambda i,j:comb(i+j+1,i-j+1)%3 if i>=j-1 else 0).det()==m3(C(n,1)) for n in range(1,41)))
M=Matrix(4,4,lambda i,j:comb(i+j+6,i-j+1)%2 if i>=j-1 else 0)
print("k=6, n=4 matrix:",M.tolist(),"det =",M.det(),"; Cigler predicts",(-1)**5*(C(4,6)%2),"(C_4^(6) =",C(4,6),")")
bad=[(k,n) for k in range(1,41) for n in range(1,25)
     if Matrix(n,n,lambda i,j:comb(i+j+k,i-j+1)%2 if i>=j-1 else 0).det()!=(-1)**(k-1)*(C(n,k)%2)]
print("(109) as stated fails at",len(bad),"pairs with k<=40,n<=24; first:",bad[:8])
def s(n,k): return -1 if (k%2==0 and v2(n)<=v2(k)) else 1
print("(109) corrected, k<=40, n<=24:", all(Matrix(n,n,lambda i,j:comb(i+j+k,i-j+1)%2 if i>=j-1 else 0).det()==s(n,k)*(C(n,k)%2) for k in range(1,41) for n in range(1,25)))
print("(110), m<=6, n<=12:", all(Matrix(n,n,lambda i,j:comb(i+j+m,i-j+m)%2 if i>=j-m else 0).det()==Matrix(m,m,lambda i,j:C(n+i-j,2*j+1)%2).det() for m in range(1,7) for n in range(1,13)))
N=40
A=Matrix(N,N,lambda i,j:(-1)**(i-j)*(comb(i+j,i-j)%2) if i>=j else 0)
B=Matrix(N,N,lambda i,j:C(i-j,2*j+1)%2)
print("Conj 12, N=40:", A*B==Matrix.eye(N))
