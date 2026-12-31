import sympy as sp, pickle, time, flint
exec(open('hd2.py').read().split('Z=ctx.from_dict')[0])
A=sp.symbols('A0:7')
H=sp.Matrix(5,5,lambda i,j: A[2*(j+1)-(i+1)] if 0<=2*(j+1)-(i+1)<=6 else 0)
D5=sp.expand(H.det().subs(A[0],1)); print(D5,flush=True)
one=ctx.from_dict({tuple([0]*len(names)):1})
cache={}
def pw(i,e):
    if (i,e) not in cache: cache[(i,e)]=a[i]**e
    return cache[(i,e)]
tot=ctx.from_dict({})
t0=time.time()
for term in sp.Add.make_args(D5):
    c,m=term.as_coeff_Mul(); pr=one*int(c)
    for f,e in m.as_powers_dict().items():
        pr=pr*pw(A.index(f),int(e))
    tot=tot+pr; print(term,len(pr.to_dict()) if False else '',time.time()-t0,flush=True)
dd=tot.to_dict(); neg={k:v for k,v in dd.items() if v<0}
print('D5 terms',len(dd),'neg',len(neg),flush=True)
pickle.dump((names,dd),open('d5.pkl','wb'))
