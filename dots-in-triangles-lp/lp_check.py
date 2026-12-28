import sys
from fractions import Fraction
from scipy.optimize import linprog
import numpy as np
def lp(n):
    cells=[(i,j) for i in range(n) for j in range(n) if i+j<=n-1]  # row i, col j, diag i+j? 
    # triangle: cells on or below longest standard diagonal; lines: rows (i), columns (j), diagonals (i+j)
    idx={c:k for k,c in enumerate(cells)}
    A=[]
    for r in range(n): A.append([1 if c[0]==r else 0 for c in cells])
    for r in range(n): A.append([1 if c[1]==r else 0 for c in cells])
    for r in range(n): A.append([1 if c[0]+c[1]==r else 0 for c in cells])
    res=linprog(-np.ones(len(cells)),A_ub=np.array(A),b_ub=np.ones(len(A)),bounds=(0,1),method='highs')
    return -res.fun
for n in range(2,int(sys.argv[1])):
    v=lp(n); print(n, round(v,6), Fraction(v).limit_denominator(200))
