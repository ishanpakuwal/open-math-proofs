import itertools, mpmath as mp, sys
mp.mp.dps=60
def delta(x,y):
    d=abs(x-y)%2; return min(d,2-d)
def exprs(X):
    out=set()
    for a1,a2,b1,b2 in itertools.product(X,repeat=4):
        L=(delta(a1,a2),delta(b1,b2)); R=(delta(a1,b1),delta(a1,b2),delta(a2,b1),delta(a2,b2))
        out.add((tuple(sorted(L)),tuple(sorted(R))))
    return out
def ok(E,p):
    for L,R in E:
        if sum(mp.mpf(x)**p for x in L if x>0) > sum(mp.mpf(x)**p for x in R if x>0)+mp.mpf(10)**-40: return False
    return True
tau=mp.mpf(sys.argv[1])
X=[tau/109, mp.mpf(55)/109, mp.mpf(163)/109, 2-tau/109]
E=exprs(X)
ps=[mp.mpf(k)/100 for k in range(1,int(sys.argv[2])*100)]
prev=None; out=[]
for p in ps:
    v=ok(E,p)
    if v!=prev: out.append((float(p),v)); prev=v
print(sys.argv[1],out)
