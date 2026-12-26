"""Compare the generating functions with brute-force counts.
321-avoiding king permutations: K(x) = c(I)/(1 + x^2 c(I)), I = x/(1+x), c = Catalan GF.
Baxter king permutations: B(x(1-x)/(1+x)), B = Baxter GF."""
from math import comb
from sympy import symbols, series, sqrt
x=symbols('x')
I=x/(1+x); c=(1-sqrt(1-4*I))/(2*I)
print('321 king GF :', series(c/(1+x**2*c),x,0,25))
print('321 king brute force (count_321_king.py): 1, 1, 0, 0, 2, 6, 13, 30, 76, 198, 518, 1366, 3640, 9789, 26522, 72317, 198304, 546535, 1513101, 4206125, 11735219, 32851039, 92242075, 259728765, 733203317')
B=[1]+[sum(comb(n+1,k-1)*comb(n+1,k)*comb(n+1,k+1) for k in range(1,n+1))//(comb(n+1,1)*comb(n+1,2)) for n in range(1,16)]
w=x*(1-x)/(1+x)
print('Baxter king GF:', series(sum(B[n]*w**n for n in range(16)),x,0,16))
print('Baxter king brute force (count_baxter_king.c), n=1..12: 1 0 0 0 2 8 32 120 468 1858 7582 31570')
