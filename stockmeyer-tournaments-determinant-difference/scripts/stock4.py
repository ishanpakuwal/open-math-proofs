# generic check of: det(H_E) - det(H^T_E) = (c-b)^2-(a-f)^2 for random X (level n-1), with parity vectors
import random, flint
def adj(X,m):
    import sympy
    return sympy.Matrix(X).adjugate()
random.seed(1)
for m in [2,4,6]:
  for trial in range(3):
    X=[[random.randint(-3,3) for _ in range(m)] for _ in range(m)]
    M=adj(X,m); ev=[1 if (i+1)%2==0 else 0 for i in range(m)]; od=[1-x for x in ev]
    bil=lambda x,y: sum(x[i]*M[i,j]*y[j] for i in range(m) for j in range(m))
    a,b,c,f=bil(ev,ev),bil(ev,od),bil(od,ev),bil(od,od)
    P0=[[1 if (i-j)%2==0 else 0 for j in range(m)] for i in range(m)]
    P1=[[1-x for x in r] for r in P0]
    def blk(TL,TR,BL,BR): return [TL[i]+TR[i] for i in range(m)]+[BL[i]+BR[i] for i in range(m)]
    XT=[list(r) for r in zip(*X)]
    H1=blk(X,P0,[[x+1 for x in r] for r in P1],X)
    H2=blk(XT,P1,[[x+1 for x in r] for r in P0],XT)
    lhs=flint.fmpz_mat(H1).det()-flint.fmpz_mat(H2).det()
    print(m,lhs,(c-b)**2-(a-f)**2)
