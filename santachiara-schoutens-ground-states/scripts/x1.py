from math import comb
from m import *
X1={'t':lambda n,m:(-1)**(m*n)*comb(n+1,m),
    'y':lambda n,m:(-1)**(n*(m+1))*comb(n,m),
    'z':lambda n,m:(-1)**((m-1)*(n-1))*comb(n,m-1),
    'zp':lambda n,m:(-1)**(m*(n-1))*comb(n,m),
    'xe':lambda n,m:(-1)**(m*(n-1))*comb(n,m),
    'xo':lambda n,m:(-1)**(n*(m+1))*comb(n,m)}
if __name__=='__main__':
    for L in range(3,10): print(L,check_nil(L,X1))
