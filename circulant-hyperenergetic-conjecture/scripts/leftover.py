# Interval-arithmetic check of E(r,N) > 2(N-1) for 2r+3 <= N <= r+d (pairs not covered by the certificate of degree d)
import json, glob
from mpmath import iv
iv.dps=40
cert={}
for f in glob.glob('cert_*.json'): cert.update({int(k):v for k,v in json.load(open(f)).items()})
worst=None; count=0
for r in sorted(cert):
    d=cert[r]['d']
    for N in range(2*r+3, r+d+1):
        E=iv.mpf(2*r)  # k=0 term; E is a certified LOWER bound
        for k in range(1,N):
            u=sum(2*iv.cos(2*iv.pi*j*k/N) for j in range(1,r+1))
            if u.a>0: E+=u
            elif u.b<0: E-=u
            # else: |u| >= 0, add nothing
        margin=E-2*(N-1); count+=1
        assert margin.a>0, (r,N,margin)
        if worst is None or margin.a<worst[2]: worst=(r,N,float(margin.a))
print('pairs checked',count,'smallest certified margin',worst)
