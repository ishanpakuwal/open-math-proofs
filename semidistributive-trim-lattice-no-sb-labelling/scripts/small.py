import random,sys
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from chk import lattice_from_closure, randfam
from sat import msd, sb_exists
random.seed(int(sys.argv[1])); best=None; st={}
for t in range(int(sys.argv[2])):
    g=random.randint(3,int(sys.argv[4])); fam=randfam(g,random.randint(2,10))
    if len(fam)>int(sys.argv[3]): continue
    L=lattice_from_closure(fam)
    if not msd(*L): continue
    n=L[0]; ne=sum(1 for i in range(n) for j in range(n) if i!=j and L[1][i][j] and not any(k!=i and k!=j and L[1][i][k] and L[1][k][j] for k in range(n)))
    ok,_=sb_exists(*L,K=ne); st[ok]=st.get(ok,0)+1
    if not ok and (best is None or n<best[0]):
        best=(n,sorted(map(sorted,fam))); print(best,flush=True)
print(st)
