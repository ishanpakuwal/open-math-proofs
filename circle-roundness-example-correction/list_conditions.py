import itertools
pts='abcd'
D={frozenset('ab'):'u',frozenset('cd'):'u',frozenset('bc'):'m',frozenset('ad'):'w',frozenset('ac'):'e',frozenset('bd'):'e'}
def d(x,y): return '0' if x==y else D[frozenset((x,y))]
S=set()
for a1,a2,b1,b2 in itertools.product(pts,repeat=4):
    L=tuple(sorted(x for x in (d(a1,a2),d(b1,b2)) if x!='0'))
    R=tuple(sorted(x for x in (d(a1,b1),d(a1,b2),d(a2,b1),d(a2,b2)) if x!='0'))
    # cancel common
    L2=list(L); R2=list(R)
    for x in list(L2):
        if x in R2: L2.remove(x); R2.remove(x)
    if L2: S.add((tuple(L2),tuple(sorted(R2))))
for s in sorted(S): print(s)
