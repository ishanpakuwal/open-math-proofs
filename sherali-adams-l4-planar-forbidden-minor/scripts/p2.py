import itertools, time
import cdd.gmp as C
from fractions import Fraction as F
# octahedron on 1..6 (FqL labels): edges
E=[(1,2),(1,3),(1,5),(1,6),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6)]
V=[1,2,3,4,5,6]
P=[]
for x in itertools.product([0,1],repeat=6):
    d=dict(zip(V,x))
    P.append([1]+[d[v] for v in V]+[d[i]*d[j] for i,j in E]+[d[1]*d[2]*d[6]])
t=time.time(); H=C.copy_inequalities(C.polyhedron_from_matrix(C.matrix_from_array(P,rep_type=C.RepType.GENERATOR)))
A=H.array; print(len(A),time.time()-t)
k12=1+6+E.index((1,2)); k126=len(P[0])-1
import collections
c=collections.Counter((F(r[k12]).numerator>0)-(F(r[k12]).numerator<0) for r in A); c2=collections.Counter((F(r[k126]).numerator>0)-(F(r[k126]).numerator<0) for r in A)
print('s12 signs',c,'s126 signs',c2)
import pickle; pickle.dump([[str(v) for v in r] for r in A],open('p2.pkl','wb'))
