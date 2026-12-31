import sympy as sp, pickle, time, flint, sys
u,W,c1,p,b2,c2,q,r,sg,g1,t,ta,g2,lam=sp.symbols('u W c1 p b2 c2 q r sg g1 t ta g2 lam',positive=True)
k2=b2+c2
J=sp.Matrix([[-u-W-c1,-u,-u,0,-u,0],
 [0,-p-k2,q,-p,0,-p],
 [c1,p+k2,-r-q,p,sg,p],
 [0,c2,0,-t,0,ta],
 [0,0,r,0,-sg-g1,0],
 [0,0,0,t,0,-ta-g2]])
syms=[u,W,c1,p,b2,c2,q,r,sg,g1,t,ta,g2]
co=[sp.expand(x) for x in sp.Poly((lam*sp.eye(6)-J).det(method='berkowitz'),lam).all_coeffs()]
names=[str(x) for x in syms]
ctx=flint.fmpz_mpoly_ctx.get(names,'lex')
def conv(e):
    P=sp.Poly(e,*syms); return ctx.from_dict({tuple(k):int(v) for k,v in P.terms()})
a=[conv(x) for x in co]
print([len(x.to_dict()) for x in a],flush=True)
Z=ctx.from_dict({})
def ent(i,j):
    k=2*(j+1)-(i+1); return a[k] if 0<=k<=6 else Z
def det(M):
    M=[row[:] for row in M]; n=len(M); prev=ctx.from_dict({tuple([0]*len(names)):1}); sign=1
    for k in range(n-1):
        assert M[k][k]!=0
        for i in range(k+1,n):
            for j in range(k+1,n):
                q_,rem=divmod(M[i][j]*M[k][k]-M[i][k]*M[k][j],prev); assert rem==0; M[i][j]=q_
        prev=M[k][k]
    return sign*M[n-1][n-1]
res={}
for m in [3,5]:
    t0=time.time(); d=det([[ent(i,j) for j in range(m)] for i in range(m)])
    dd=d.to_dict(); neg=sum(1 for v in dd.values() if v<0)
    print(m,len(dd),neg,time.time()-t0,flush=True); res[m]=dd
    pickle.dump((names,res),open('hd2.pkl','wb'))
