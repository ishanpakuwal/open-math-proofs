exec(open('cn.py').read().split("# calibrate")[0])
import random
from functools import lru_cache
def Nprime(d,Tu,Td):
    U,D=setup(d)
    A=[];E=[]
    for u in U:
        nd=(u[0],u[1],u[2]-1) if u[2]>0 else None
        inU=u in Tu; inD=nd in Td if nd else False
        if inU and not inD: A.append(u)
        if inD and not inU: E.append(u)
    # DAG: from vertex at up-triangle u in Tu, to vertex v+e_z for v in {u-e_x,u-e_y} in Td
    def succ(u):
        if u not in Tu: return []
        out=[]
        for v in [(u[0]-1,u[1],u[2]),(u[0],u[1]-1,u[2])]:
            if min(v)>=0 and v in Td: out.append((v[0],v[1],v[2]+1))
        return out
    def count(s,t):
        memo={}
        def f(x):
            if x==t: return 1
            if x in memo: return memo[x]
            r=sum(f(y) for y in succ(x)); memo[x]=r; return r
        return f(s)
    if len(A)!=len(E): return None
    return sp.Matrix(len(A),len(E),lambda i,j: count(A[i],E[j]))
random.seed(5)
stats={'trinum':0}
mis=0;tested=0;ex=[]
for trial in range(3000):
    d=random.randint(3,6)
    U,D=setup(d)
    rd=random.randint(0,3); ru=d+rd
    if ru>len(U): continue
    Tu=set(U)-set(random.sample(U,ru)); Td=set(D)-set(random.sample(D,rd))
    if len(Tu)!=len(Td) or not Tu: continue
    Ul=sorted(Tu); Dl=sorted(Td)
    Z=sp.Matrix(len(Ul),len(Dl),lambda i,j: 1 if sum(abs(x-y) for x,y in zip(Ul[i],Dl[j]))==1 else 0)
    Np=Nprime(d,Tu,Td)
    if Np is None: continue
    tested+=1
    dz,dn=abs(Z.det()),abs(Np.det())
    if dz!=dn:
        mis+=1
        if len(ex)<4: ex.append((d,sorted(set(U)-Tu),sorted(set(D)-Td),dz,dn,Z.per()))
print('tested',tested,'mismatch',mis); 
for e in ex: print(e)
