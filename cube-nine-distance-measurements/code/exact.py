"""Exact second-order rigidity check at the unit cube, within hexahedra with planar faces (sympy)."""
import sympy as sp, itertools, sys
X=sp.symbols('x0:24')
V=[(v&1,(v>>1)&1,(v>>2)&1) for v in range(8)]
X0={X[3*v+k]:V[v][k] for v in range(8) for k in range(3)}
P=[sp.Matrix(X[3*v:3*v+3]) for v in range(8)]
faces=[[0,1,3,2],[4,5,7,6],[0,1,5,4],[2,3,7,6],[0,2,6,4],[1,3,7,5]]
def planar(f):
    a,b,c,d=f; return sp.Matrix.hstack(P[b]-P[a],P[c]-P[a],P[d]-P[a]).det()
pairs=list(itertools.combinations(range(8),2))
def d2(i,j): w=P[i]-P[j]; return w.dot(w)       # squared distance: same level sets as the distance
rig=[]
for k in range(3):
    rig.append(sum(X[3*v+k] for v in range(8)))
for k in range(3):   # infinitesimal rotation about axis k, as a linear functional
    e=[0,0,0]; e[k]=1
    rig.append(sum((sp.Matrix(e).cross(sp.Matrix(V[v]))).dot(P[v]) for v in range(8)))
def check(design):
    F=[d2(*pairs[i]) for i in design]+[planar(f) for f in faces]+rig
    J=sp.Matrix([[sp.diff(f,x) for x in X] for f in F]).subs(X0)
    left=J.T.nullspace(); ker=J.nullspace()
    if len(left)!=1: return 'stress dim %d'%len(left)
    lam=left[0]
    Q=sp.zeros(24,24)
    for k,f in enumerate(F):
        if lam[k]!=0: Q+=lam[k]*sp.hessian(f,X).subs(X0)
    K=sp.Matrix.hstack(*ker); q=sp.simplify(K.T*Q*K)
    minors=[sp.simplify(q[:m,:m].det()) for m in range(1,q.shape[0]+1)]
    pos=all(m>0 for m in minors); neg=all((m>0 if i%2 else m<0) for i,m in enumerate(minors))
    return ('kernel dim',len(ker),'minors',minors,'definite',pos or neg)
D=[(0,1),(0,2),(0,3),(0,5),(0,6),(3,7),(5,6),(5,7),(6,7)]
print(check([pairs.index(p) for p in D]))
if __name__=='__main__' and len(sys.argv)>1:
    import pickle
    for ids,_ in pickle.load(open('so.pkl','rb'))['definite']:
        print([pairs[i] for i in ids], check(list(ids)))
