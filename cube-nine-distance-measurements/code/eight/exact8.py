import sympy as sp, sys
sys.argv=[sys.argv[0]]
import exact as E
def dotc(i,j,k):  # angle at j between ji, jk is 90 deg  <=>  (Pi-Pj).(Pk-Pj)=0
    return (E.P[i]-E.P[j]).dot(E.P[k]-E.P[j])
def check(F):
    F=F+[E.planar(f) for f in E.faces]+E.rig
    J=sp.Matrix([[sp.diff(f,x) for x in E.X] for f in F]).subs(E.X0)
    left=J.T.nullspace(); ker=J.nullspace()
    if len(left)!=1: return 'stress dim %d'%len(left)
    lam=left[0]; Q=sp.zeros(24,24)
    for k,f in enumerate(F):
        if lam[k]!=0: Q+=lam[k]*sp.hessian(f,E.X).subs(E.X0)
    K=sp.Matrix.hstack(*ker); q=sp.simplify(K.T*Q*K)
    minors=[sp.simplify(q[:m,:m].det()) for m in range(1,q.shape[0]+1)]
    pos=all(m>0 for m in minors); neg=all((m>0 if i%2 else m<0) for i,m in enumerate(minors))
    return ('kernel dim',len(ker),'stress',list(lam),'minors',minors,'definite',pos or neg)
D=[(0,1),(0,2),(1,6),(1,7),(3,4),(3,5),(3,6)]
print(check([E.d2(*p) for p in D]+[dotc(0,4,7)]))
