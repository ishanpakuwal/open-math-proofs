exec(open('cn3.py').read().split("random.seed(5)")[0])
import random
def Nv(d,Tu,Td):
    U,D=setup(d)
    Vs={u for u in U if u in Tu or (u[2]>0 and (u[0],u[1],u[2]-1) in Td)}
    A=[u for u in U if u in Tu and not (u[2]>0 and (u[0],u[1],u[2]-1) in Td)]
    E=[u for u in U if u not in Tu and (u[2]>0 and (u[0],u[1],u[2]-1) in Td)]
    def succ(u):
        out=[]
        for w in [(u[0]-1,u[1],u[2]+1),(u[0],u[1]-1,u[2]+1)]:
            if min(w)>=0 and w in Vs: out.append(w)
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
U,D=setup(4)
Tu=set(U)-{(0,0,3),(0,1,2),(0,2,1),(2,1,0),(3,0,0)};Td=set(D)-{(0,1,1)}
print(Nv(4,Tu,Td), Nv(4,Tu,Td).det())
random.seed(3);mis=0;t=0
for trial in range(1500):
    d=random.randint(3,6);U,D=setup(d)
    Tu={u for u in U if random.random()<0.8};Dl=list(D);random.shuffle(Dl)
    if len(Tu)>len(D): continue
    Td=set(Dl[:len(Tu)])
    r=mats(d,Tu,Td,2)
    if r is None or r[0]=='AE': continue
    nv=Nv(d,Tu,Td); t+=1
    if abs(nv.det())!=r[0]: mis+=1
print('tested',t,'mismatch vertex-only',mis)
