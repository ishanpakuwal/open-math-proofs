import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
r=int(sys.argv[1]); M=2**(r-1)+1 if len(sys.argv)<3 else int(sys.argv[2])
N=2**r
bv=lambda x:x  # var ids 1..N-1 for x
pc=lambda a,b: bin(a&b).count('1')&1
top=N-1
cl=[]
for k in range(1,N):
    zs=[]
    for f in range(1,N):
        if pc(f,k): continue
        top+=1; z=top; zs.append(z)
        for x in range(1,N):
            if pc(f,x) and x< (x^k):
                cl.append([-z,-x,-(x^k)])
    cl.append(zs)
enc=CardEnc.atleast(lits=list(range(1,N)),bound=M,top_id=top,encoding=EncType.seqcounter)
cl+=enc.clauses; top=max(top,enc.nv)
for i in range(r): cl.append([1<<i])   # basis in B (B spans V)
bmax=3*2**(r-3)-1
for f in range(1,N):
    lits=[x for x in range(1,N) if not pc(f,x)]
    e=CardEnc.atmost(lits=lits,bound=bmax,top_id=top,encoding=EncType.seqcounter)
    top=max(top,e.nv); cl+=e.clauses
s=Cadical153(bootstrap_with=cl)
print(r,M,s.solve()); m=s.get_model()
if m: print(sorted(x for x in range(1,N) if m[x-1]>0))
