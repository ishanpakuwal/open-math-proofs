import itertools, pickle, numpy as np, time
from fractions import Fraction as F
import cdd.gmp as C
from sa import build
from scipy.optimize import linprog
n=7
EF=[(0,1),(0,2),(0,6),(1,3),(1,5),(1,6),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6)]
subs,idx,A=build(n,4); beq=np.zeros((1,len(subs))); beq[0,0]=1
# piece2 rows: coords [1..6 nodes], E2 edges, triple126
E2=[(1,2),(1,3),(1,5),(1,6),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6)]
R2=[[F(v) for v in r] for r in pickle.load(open('p2.pkl','rb'))]
def row2(r):  # returns (const, ydict over subs index, a12, a126)
    yd={}; 
    for k,v in enumerate([1,2,3,4,5,6]): yd[(v,)]=r[1+k]
    a12=None
    for k,e in enumerate(E2):
        if e==(1,2): a12=r[7+k]
        else: yd[e]=r[7+k]
    return r[0],yd,a12,r[-1]
# piece1 facets
V1=[0,1,2,6]; E1=[(0,1),(0,2),(0,6),(1,6),(2,6)]
P=[]
for x in itertools.product([0,1],repeat=4):
    d=dict(zip(V1,x)); P.append([1]+[d[v] for v in V1]+[d[i]*d[j] for i,j in E1]+[d[1]*d[2],d[1]*d[2]*d[6]])
H1=C.copy_inequalities(C.polyhedron_from_matrix(C.matrix_from_array(P,rep_type=C.RepType.GENERATOR)))
R1=[]
for r in H1.array:
    r=[F(v) for v in r]; yd={}
    for k,v in enumerate(V1): yd[(v,)]=r[1+k]
    for k,e in enumerate(E1): yd[e]=r[5+k]
    R1.append((r[0],yd,r[10],r[11]))
rows=[row2(r) for r in R2]+R1
print('rows',len(rows),'piece1',len(R1))
# constraint: const + yd.y + a12 s12 + a126 s126 >= 0
M=len(rows)
Cst=np.array([float(r[0]) for r in rows]); S=np.array([[float(r[2]),float(r[3])] for r in rows])
Y=np.zeros((M,len(subs)))
for i,r in enumerate(rows):
    for T,v in r[1].items(): Y[i,idx[T]]=float(v)
# For a y, s-feasibility LP: -S s <= Cst + Y y
def feas(y):
    rhs=Cst+Y@y
    res=linprog(np.zeros(2),A_ub=-S,b_ub=rhs,bounds=[(None,None)]*2,method='highs')
    return res.status==0, res
# random search: L4 vertices from random objectives on FqL coords, test s-feasibility
rng=np.random.default_rng(1); t0=time.time(); cnt=0
cols=[idx[(i,)] for i in range(n)]+[idx[e] for e in EF]
while time.time()-t0<float(__import__('sys').argv[1]):
    c=np.zeros(len(subs)); w=rng.normal(size=len(cols))*rng.choice([0.1,1,10],size=len(cols))
    for k,col in enumerate(cols): c[col]=w[k]
    r=linprog(c,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=beq,b_eq=[1],bounds=[(None,None)]*len(subs),method='highs-ds')
    ok,_=feas(r.x); cnt+=1
    if not ok: print('INFEASIBLE y found', cnt); np.save('yA.npy',r.x); break
print('tested',cnt)
