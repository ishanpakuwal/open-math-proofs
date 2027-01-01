from fractions import Fraction as Fr
import itertools, math, sys, json
def inv3(E):
    a,b,c=E[0];d,e,f=E[1];g,h,i=E[2]
    det=a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    adj=[[e*i-f*h,c*h-b*i,b*f-c*e],[f*g-d*i,a*i-c*g,c*d-a*f],[d*h-e*g,b*g-a*h,a*e-b*d]]
    return det,[[x/det for x in r] for r in adj]
def verify(V,W=3):
    # V list of 4 rational points, V[0]=origin
    E=[[V[k][j]-V[0][j] for j in range(3)] for k in (1,2,3)]
    det,Ei=inv3(E)  # Ei = E^{-1}; E rows edges -> x = V0 + lam @ E ; lam = (x-V0) @ Ei
    assert det!=0
    # hollow: lattice x with lam_k>0 and sum<1
    lo=[math.floor(min(v[j] for v in V)) for j in range(3)]; hi=[math.ceil(max(v[j] for v in V)) for j in range(3)]
    inside=[]
    for x in itertools.product(*[range(lo[j],hi[j]+1) for j in range(3)]):
        d=[x[j]-V[0][j] for j in range(3)]
        lam=[sum(d[j]*Ei[j][k] for j in range(3)) for k in range(3)]
        if all(l>0 for l in lam) and sum(lam)<1: inside.append(x)
    # width: integer f != 0 with f.(Vi-Vj) in [-W,W] all i,j  => f = Ei t, |t_k|<=W
    bnd=[math.floor(W*sum(abs(Ei[i][k]) for k in range(3))) for i in range(3)]
    small=[]; best=None
    for f in itertools.product(*[range(-b,b+1) for b in bnd]):
        if f<= (0,0,0): continue
        vals=[sum(f[j]*v[j] for j in range(3)) for v in V]
        w=max(vals)-min(vals)
        if best is None or w<best[0]: best=(w,f)
        if w<=W: small.append((w,f))
    return inside,small,best,bnd
if __name__=='__main__':
    V=json.loads(sys.argv[1]); V=[[Fr(x) for x in v] for v in V]
    ins,sm,best,bnd=verify(V)
    print('interior lattice pts',ins); print('functionals with width<=3',sm); print('min width',best, float(best[0]),'box',bnd)
