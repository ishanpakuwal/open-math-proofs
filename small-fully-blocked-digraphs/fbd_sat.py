import sys,itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc
n=int(sys.argv[1])
vid=[0]
def nv(): vid[0]+=1; return vid[0]
x={(i,j):nv() for i in range(n) for j in range(n) if i!=j}
cl=[]
for i in range(n):
    for j in range(i+1,n): cl.append([-x[i,j],-x[j,i]])
for i,j,k in itertools.permutations(range(n),3):
    if i<j and i<k: cl.append([-x[i,j],-x[j,k],-x[k,i]])
for (i,j) in x:
    ys=[]
    for k in range(n):
        if k in(i,j):continue
        y=nv(); ys.append(y); cl+= [[-y,x[i,k]],[-y,x[k,j]]]
    cl.append([-x[i,j]]+ys)
# nonempty, symmetry: edge 0->1
cl.append([x[0,1]])
s=Cadical153(bootstrap_with=cl)
r=s.solve(); print(n,r)
if r:
    m=set(v for v in s.get_model() if v>0)
    print([(i,j) for (i,j) in x if x[i,j] in m])
