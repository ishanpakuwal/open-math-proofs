import sys
P={}
for l in open(sys.argv[1]):
    b,r=l.split(None,1); u,p=eval(r); P[float(b)]=len(u)+len(p)
B=set(float(l.split()[0]) for l in open(sys.argv[2])); n=int(sys.argv[3])
bmax=max(B)
miss=[(b,t) for b,t in sorted(P.items()) if t<=n-1 and b<bmax and not any(abs(b-x)<3e-6 for x in B)]
extra=[x for x in sorted(B) if x>1 and not any(abs(x-b)<3e-6 and P[b]<=n-1 for b in P)]
print('missing short Parry:',miss[:40],len(miss)); print('B values not short Parry:',extra)
