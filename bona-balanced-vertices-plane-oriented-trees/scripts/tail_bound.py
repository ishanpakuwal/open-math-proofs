# Rigorous-by-hand constants for the tail step (floating point, large margins).
from math import log, comb, sqrt
x=0.7
M=[x, -x-log(1-x)]           # b_0(x0)=x0, b_1(x0)=-x0-ln(1-x0)
for k in range(2,14): M.append(x*M[-1]/((k+1)*(1-M[-1])))
print('M_k =',M); print('B(0.7) <=',sum(M)+1e-6)
Bx=1.51
for n in range(34,60):
    bound=Bx*2*n*sqrt(n-1)/(2**(n-1)*x**n)*(n+1)   # >= p_n (2n^2-1)/(2n-1)
    print(n, bound, bound<3/7)
