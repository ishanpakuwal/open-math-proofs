import pickle, sympy as sp
keys,y,mats,cls=pickle.load(open('dual4.pkl','rb'))
X=sp.symbols('x0:4'); M=lambda k: sum(x**k for x in X)
Q=sp.expand((M(2)**3-5*M(2)*M(4)+6*M(6))*(M(2)**3-7*M(2)*M(4)+12*M(6)))
idx={k:i for i,k in enumerate(keys)}; terms=sp.Poly(Q,*X).terms()
for s in [1,2,5,10,20,50,100]:
    yr=[sp.Integer(round(v/s)) for v in y]
    ok=all(all(sp.Matrix([[yr[Mx[i][j]] for j in range(len(Mx))] for i in range(len(Mx))])[:i,:i].det()>0 for i in range(1,len(Mx)+1)) for Mx in mats.values())
    LQ=sum(v*yr[idx[tuple(sorted(e))]] for e,v in terms)
    print(s,ok,LQ,list(zip(keys,yr)) if ok and LQ<0 else "")
