import sympy as sp, itertools, pickle, math
y={(0,0,0,12):1073,(0,0,2,10):500,(0,0,4,8):453,(0,0,6,6):439,(0,2,2,8):178,
   (0,2,4,6):163,(0,4,4,4):153,(2,2,2,6):60,(2,2,4,4):57}
def Y(v): return 0 if any(a%2 for a in v) or sum(v)!=12 else y[tuple(sorted(v))]
mons=[e for e in itertools.product(range(7),repeat=4) if sum(e)==6]
cls={}
for e in mons: cls.setdefault(tuple(a%2 for a in e),[]).append(e)
order=sorted(cls, key=lambda c:(sum(c),c))
E=[]; blk=[]
for bi,c in enumerate(order):
    for e in cls[c]: E.append(e); blk.append(bi)
n=len(E); A=sp.Matrix(n,n,lambda i,j: Y(tuple(a+b for a,b in zip(E[i],E[j]))))
U=[[0]*n for _ in range(n)]; W=[0]*n; Nb=[0]*8
start=0
for bi,c in enumerate(order):
    m=len(cls[c]); idx=list(range(start,start+m)); start+=m
    B=A.extract(idx,idx); Lm,Dm=B.LDLdecomposition()
    ws=[];cols=[]
    for k in range(m):
        col=[Lm[t,k] for t in range(m)]
        den=sp.ilcm(*[sp.fraction(x)[1] for x in col]); col=[x*den for x in col]
        g=math.gcd(*[int(x) for x in col if x!=0]); col=[int(x/g) for x in col]
        ws.append(Dm[k,k]*sp.Rational(g,den)**2); cols.append(col)
    N=sp.ilcm(*[sp.fraction(w)[1] for w in ws]); Nb[bi]=int(N)
    for k in range(m):
        W[idx[k]]=int(ws[k]*N)
        for t in range(m): U[idx[k]][idx[t]]=cols[k][t]
    for i in idx:
        for j in idx: assert N*A[i,j]==sum(W[k]*U[k][i]*U[k][j] for k in idx)
    print(bi,m,"digits N",len(str(N)),"max w digits",max(len(str(W[k])) for k in idx),"max u digits",max(len(str(abs(U[k][t]))) for k in idx for t in idx))
pickle.dump((E,blk,y,Nb,W,U),open('cert4b.pkl','wb'))
