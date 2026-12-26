"""Direct check of conditions 1-3 of a column-insertion certificate (independent of the SAT encoding)."""
import json,sys,itertools
def alt(seq,a,b):
    s=[x for x in seq if x in (a,b)]
    return len(s)==6 and all(s[i]!=s[i+1] for i in range(5))
def check(cert):
    m=cert['m']; rows=range(m)
    A=[tuple(x) for x in cert['A']]; B=[tuple(x) for x in cert['B']]
    def path_ok(W):
        for r in rows:
            if [i for (rr,i) in W if rr==r]!=[0,1,2]: return False
        lab=[rr for rr,i in W]
        return all(alt(lab,r,s)==(abs(r-s)==1) for r,s in itertools.combinations(rows,2))
    assert path_ok(A) and path_ok(B), 'column words'
    def consec(W,p,q):
        return W.index(q)==W.index(p)+1
    TA=set((tuple(p),tuple(q)) for p,q in cert['TA']); TB=set((tuple(p),tuple(q)) for p,q in cert['TB'])
    for (p,q) in TA: assert consec(A,p,q)
    for (p,q) in TB: assert consec(B,p,q)
    def merge_ok(M,Wold,Wnew,Tin,Tout):
        M=[tuple(x) for x in M]
        old=[(x[1],x[2]) for x in M if x[0]=='o']; new=[(x[1],x[2]) for x in M if x[0]=='n']
        assert old==Wold and new==Wnew, 'restrictions'
        # marker placement: ('m',p) right after p (before next old)
        for idx,x in enumerate(M):
            if x[0]=='m' and x[1]!='s':
                p=('o',x[1],x[2]); j=M.index(p); assert j<idx
                assert not any(y[0]=='o' for y in M[j+1:idx]), 'marker not in its gap'
        s=M.index(('m','s')); assert not any(y[0]=='o' for y in M[:s])
        tightcells=set(p for p,q in Tin)
        def active(x): return x[0]=='m' and (x[1]=='s' or (x[1],x[2]) not in tightcells)
        # condition 1: cross adjacency
        lab=[(x[0],x[1]) for x in M if x[0] in 'on']
        for r in rows:
            for s_ in rows:
                assert alt(lab,('o',r),('n',s_))==(abs(r-s_)<=1), ('cross',r,s_)
        # condition 2: locality
        for r in rows:
            ok=False
            for i in range(2):
                a=M.index(('n',r,i)); b=M.index(('n',r,i+1))
                if not any(active(y) for y in M[a+1:b]): ok=True
            assert ok, ('locality',r)
        # condition 3: output tightness
        for p,q in Tout:
            a=M.index(('n',)+p); b=M.index(('n',)+q)
            assert a<b and not any(y[0]=='o' or y[0]=='n' or active(y) for y in M[a+1:b]), ('tight',p,q)
        return True
    merge_ok(cert['M1'],A,B,TA,TB)
    merge_ok(cert['M2'],B,A,TB,TA)   # tight set produced by M2 must contain TA: checked by using TA as Tout
    return True
for f in sys.argv[1:]:
    print(f, check(json.load(open(f))))
