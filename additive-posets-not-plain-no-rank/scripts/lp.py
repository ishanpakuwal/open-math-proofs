import itertools, numpy as np
from scipy.optimize import linprog
rel=[(1, 14), (4, 12), (5, 3), (6, 3), (7, 13), (8, 12), (9, 2), (10, 13), (11, 2), (15, 14)]
N=16; le=lambda x,y: x==y or x==0 or (x,y) in rel
ind=[(b,c) for b in range(1,N) for c in range(1,N) if b<c and le(b,b^c)]
def S(K):
    co=np.zeros(N)
    for j in range(1,len(K)+1):
        for J in itertools.combinations(K,j):
            s=0
            for x in J: s^=x
            co[s]+=(-1)**(j+1)
    return co[1:]
for kmax in range(2,9):
    A=[];b=[]
    for k in range(2,kmax+1):
        for K in itertools.combinations(range(1,N),k):
            A.append(-S(K)); b.append(0)
    Aeq=[];beq=[]
    for x,y in ind:
        row=np.zeros(N); row[x^y]+=1; row[x]-=1; row[y]-=1; Aeq.append(row[1:]); beq.append(0)
    res=linprog(np.zeros(15),A_ub=np.array(A),b_ub=b,A_eq=np.array(Aeq),b_eq=beq,bounds=[(1,None)]*15,method='highs')
    print(kmax,res.status,len(A))
    if res.status==2: break

Ks=[K for k in (2,3) for K in itertools.combinations(range(1,N),k)]
def feas(Ks):
    A=[-S(K) for K in Ks] or [np.zeros(15)]
    res=linprog(np.zeros(15),A_ub=np.array(A),b_ub=[0]*len(A),A_eq=np.array(Aeq),b_eq=beq,bounds=[(1,None)]*15,method='highs')
    return res.status==0
cur=list(Ks)
# remove in chunks
step=64
while step>=1:
    i=0
    while i<len(cur):
        trial=cur[:i]+cur[i+step:]
        if not feas(trial): cur=trial
        else: i+=step
    step//=2
print(len(cur),cur)
for K in cur: print(K, {x+1:int(c) for x,c in enumerate(S(K)) if c})
