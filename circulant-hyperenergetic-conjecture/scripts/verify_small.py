# Independent check of the stored rational certificates (5 <= r <= 49).
import json, glob, sympy as sp
c=sp.symbols('c')
cert={}
for f in glob.glob('cert_*.json'): cert.update({int(k):v for k,v in json.load(open(f)).items()})
assert sorted(cert)==list(range(5,50)), sorted(cert)
minval=None
for r in sorted(cert):
    a=[sp.Rational(x) for x in cert[r]['a']]; d=cert[r]['d']; assert len(a)==d+1
    val=sum(a[1:r+1]); assert val>=2, r
    P=sp.expand(sum(a[j]*sp.chebyshevt_poly(j,c) for j in range(d+1)))
    for Q in (sp.Poly(1-P,c), sp.Poly(1+P,c)):
        assert Q.count_roots(-1,1)==0 and Q.eval(0)>0, r
    if minval is None or val<minval[1]: minval=(r,val)
    print(r,d,float(val),flush=True)
print('all certificates verified; smallest coefficient sum',minval[0],float(minval[1]))
