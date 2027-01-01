import itertools, sys
from math import comb
def succ(v): return 1 if v==-1 else v+1
def elems(n):
    for perm in itertools.permutations(range(1,n+1)):
        for signs in itertools.product([1,-1],repeat=n):
            w=[p*s for p,s in zip(perm,signs)]
            if n>=2 and not w[n-2]<w[n-1]: continue
            yield w
def P(w,i): return w[i-1] if i>0 else -w[-i-1]
def reg(n,a):
    if abs(a)<=n-2: return a
    return 'R' if a>0 else '-R'
def aligned(n,w):
    pos=[i for i in range(-n,n+1) if i]
    for a in range(len(pos)):
        i=pos[a]
        for b in range(a+1,len(pos)):
            j=pos[b]
            if j<=0: continue
            for c in range(b+1,len(pos)):
                k=pos[c]
                if len({reg(n,i),reg(n,j),reg(n,k)})<3: continue
                if P(w,i)==succ(P(w,k)) and P(w,i)<P(w,j): return False
    return True
def cov(n,w):
    c=sum(1 for i in range(1,n+1) if P(w,i)==-1)
    c+=sum(1 for i in range(1,n+1) for j in range(i+1,n+1) if P(w,i)==P(w,j)+1)
    c+=sum(1 for i in range(1,n+1) for j in range(i+1,n+1) if P(w,-j)==P(w,i)+1)
    return c
for n in range(2,int(sys.argv[1])+1):
    H=[w for w in elems(n) if aligned(n,w)]
    poly={}
    for w in H: poly[cov(n,w)]=poly.get(cov(n,w),0)+1
    print(n,len(H),(3*n-2)*comb(2*n-2,n-1)//n, sorted(poly.items()))
