import json,sys,numpy as np
from fractions import Fraction
from math import lcm
from scipy.optimize import linprog
o=json.load(open('tables_6_9.json'))
def frac(k):
    Q=o[str(k)]
    idx={};c=0
    for i in range(k):
        for j in range(k):
            for d in range(k):
                if Q[i][d]!=Q[k+j][d]: idx[(i,j,d)]=c;c+=1
    A=[];b=[]
    for i in range(k):
        for j in range(k):
            r=np.zeros(c)
            for d in range(k):
                if (i,j,d) in idx: r[idx[(i,j,d)]]=1
            A.append(r);b.append(1)
    for i in range(k):
        for d in range(k):
            r=np.zeros(c)
            for j in range(k):
                if (i,j,d) in idx: r[idx[(i,j,d)]]=1
            A.append(r);b.append(1)
    for j in range(k):
        for d in range(k):
            r=np.zeros(c)
            for i in range(k):
                if (i,j,d) in idx: r[idx[(i,j,d)]]=1
            A.append(r);b.append(1)
    res=linprog(np.zeros(c),A_eq=np.array(A),b_eq=b,bounds=(0,None),method='highs-ds')
    x={key:Fraction(res.x[v]).limit_denominator(100) for key,v in idx.items()}
    D=1
    for v in x.values(): D=lcm(D,v.denominator)
    y=[[[int(x.get((i,j,d),0)*D) for d in range(k)] for j in range(k)] for i in range(k)]
    ok=all(sum(y[i][j])==D for i in range(k) for j in range(k)) and all(sum(y[i][j][d] for j in range(k))==D for i in range(k) for d in range(k)) and all(sum(y[i][j][d] for i in range(k))==D for j in range(k) for d in range(k)) and all(y[i][j][d]==0 or Q[i][d]!=Q[k+j][d] for i in range(k) for j in range(k) for d in range(k)) and all(v>=0 for a in y for b_ in a for v in b_)
    return D,y,ok
if __name__=='__main__':
    for k in range(6,10):
        D,y,ok=frac(k); print(k,D,ok)
