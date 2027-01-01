import sys
sys.argv=['x','1']
exec(open(__file__.replace('check_bijection.py','check_count.py')).read().split('for n in range(2')[0])
def alignedB(n,w):  # fine regions, (0,1,...,1)
    pos=[i for i in range(-n,n+1) if i]
    for a in range(len(pos)):
        i=pos[a]
        for b in range(a+1,len(pos)):
            j=pos[b]
            if j<=0: continue
            for c in range(b+1,len(pos)):
                k=pos[c]
                if P(w,i)==succ(P(w,k)) and P(w,i)<P(w,j): return False
    return True
import itertools
def allsp(n):
    for perm in itertools.permutations(range(1,n+1)):
        for signs in itertools.product([1,-1],repeat=n):
            yield [p*s for p,s in zip(perm,signs)]
for n in range(3,7):
    H=[w for w in elems(n) if aligned(n,w)]
    Hs=set(map(tuple,[w for w in elems(n-1) if aligned(n-1,w)]))
    Bs=set(map(tuple,[w for w in allsp(n-1) if alignedB(n-1,w)]))
    from collections import Counter
    c=Counter()
    for w in H:
        p=[i for i in range(n) if abs(w[i])==n][0]
        r=tuple(x for x in w if abs(x)!=n)
        where = 'inB' if p>=n-2 else 'out'
        c[(where, w[p]>0, r in Hs, r in Bs)]+=1
    print(n,len(H),dict(c))
    # sub-relation: B_n elements with w[n-2]<w[n-1] in H?
    Bn=[w for w in allsp(n) if alignedB(n,w)]
    Hset=set(map(tuple,H))
    print('  B with inc', sum(1 for w in Bn if w[n-2]<w[n-1]), 'of which in H', sum(1 for w in Bn if w[n-2]<w[n-1] and tuple(w) in Hset))

def std(r):
    s=sorted(abs(x) for x in r); rk={v:i+1 for i,v in enumerate(s)}
    return tuple((1 if x>0 else -1)*rk[abs(x)] for x in r)
for n in range(2,7):
    Bn=[w for w in allsp(n) if alignedB(n,w)]
    D=[w for w in Bn if w[n-2]>w[n-1]]
    ok=all(w[n-2]==succ(w[n-1]) for w in D)
    B1=set(map(tuple,[w for w in allsp(n-1) if alignedB(n-1,w)]))
    img=[std(w[:n-2]+w[n-1:]) for w in D]
    print(n,len(D),ok,len(set(img))==len(img), set(img)==B1)
