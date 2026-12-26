"""Independent check of the column-insertion certificates.
For each certificate (m rows), build the word Y_n for n = 1..NMAX columns by
repeatedly inserting a new column according to the merge patterns M1 (old column
pattern A, new column pattern B) and M2 (old B, new A), and then check by brute
force that Y_n is 3-uniform and represents the king graph King_{m,n}.
Also checks, in every Y_n, the invariant that each pair listed as tight is
adjacent in the actual word."""
import json, sys, itertools
def king_adj(u,v):
    return u!=v and max(abs(u[0]-v[0]),abs(u[1]-v[1]))<=1
def represents(word,m,n):
    pos={}
    for t,x in enumerate(word): pos.setdefault(x,[]).append(t)
    V=[(r,c) for r in range(m) for c in range(n)]
    if any(len(pos.get(v,[]))!=3 for v in V) or len(word)!=3*len(V): return False
    for u,v in itertools.combinations(V,2):
        s=sorted([(t,0) for t in pos[u]]+[(t,1) for t in pos[v]])
        alt=all(s[i][1]!=s[i+1][1] for i in range(5))
        if alt!=king_adj(u,v): return False
    return True
def run(cert,NMAX):
    m=cert['m']
    # occurrence = (row, col, copy); word is a list of occurrences
    A=[tuple(x) for x in cert['A']]; B=[tuple(x) for x in cert['B']]
    word=[(r,0,i) for r,i in A]
    tight_now=set((tuple(p),tuple(q)) for p,q in cert['TA'])  # cells of current last column
    for c in range(1,NMAX):
        M=cert['M1'] if c%2==1 else cert['M2']
        Tout=cert['TB'] if c%2==1 else cert['TA']
        # check claimed tight pairs of the old column are adjacent in the actual word
        for p,q in tight_now:
            i1=word.index((p[0],c-1,p[1])); i2=word.index((q[0],c-1,q[1]))
            assert i2==i1+1, ('tight pair not adjacent',c,p,q)
        tightset=set(p for p,q in tight_now)
        # walk the merge: determine insertion anchors
        inserts=[]  # (anchor_type, anchor_cell, newcell) in merge order
        state=('begin',None)   # before start marker
        for x in M:
            x=tuple(x)
            if x[0]=='o': state=('after',(x[1],x[2]))
            elif x[0]=='m':
                if x[1]=='s': state=('beforefirst',None)
                else:
                    cell=(x[1],x[2])
                    if cell not in tightset: state=('beforenext',cell)
            else:
                inserts.append((state,(x[1],x[2])))
        old_order=[x for x in word if x[1]==c-1]
        # build the new word: process insert groups
        new=list(word)
        def idx(occ): return new.index(occ)
        groups={}
        for st,cell in inserts: groups.setdefault(st,[]).append(cell)
        for st,cells in groups.items():
            occs=[(r,c,i) for r,i in cells]
            kind,anchor=st
            if kind=='begin': pos=0
            elif kind=='beforefirst': pos=idx(old_order[0])
            elif kind=='after': pos=idx((anchor[0],c-1,anchor[1]))+1
            elif kind=='beforenext':
                j=old_order.index((anchor[0],c-1,anchor[1]))
                pos=idx(old_order[j+1]) if j+1<len(old_order) else len(new)
            new[pos:pos]=occs
        word=new
        # restriction check of new column order
        pat=B if c%2==1 else A
        assert [ (x[0],x[2]) for x in word if x[1]==c]==list(pat)
        tight_now=set((tuple(p),tuple(q)) for p,q in Tout)
        n=c+1
        ok=represents([(r,cc) for r,cc,i in word],m,n)
        print(f'm={m} n={n} represents King_{{{m},{n}}}: {ok}',flush=True)
        if not ok: return False
    return True
if __name__=='__main__':
    NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 12
    for f in sys.argv[2:]:
        cert=json.load(open(f))
        print('certificate',f,'->',run(cert,NMAX))
