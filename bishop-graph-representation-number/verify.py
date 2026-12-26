"""Independent checks for the bishop-graph column-insertion certificates.
(1) check_cert: conditions 1-3 directly from the certificate.
(2) simulate: build words for each colour class by literal insertion, concatenate them,
    and brute-force check that the result is 3-uniform and represents Bishop_{m,n}."""
import json,sys,itertools
K=3
def alt(seq,a,b):
    s=[x for x in seq if x in (a,b)]
    return all(s[i]!=s[i+1] for i in range(len(s)-1))
def badj(u,v):  # u=(r,c)
    return u!=v and abs(u[0]-v[0])==abs(u[1]-v[1])
def rows_of(m,par): return [r for r in range(m) if (r+par)%2==0]
def check_cert(c):
    m,W,NS=c['m'],c['WIN'],c['NS']
    P=[[tuple(x) for x in p] for p in c['P']]; T=[set((tuple(a),tuple(b)) for a,b in t) for t in c['T']]
    for s in range(NS):
        cells=P[s]
        # window pattern: vertices (j,r) with column parity (s+j)%2
        verts=sorted(set((j,r) for j,r,i in cells))
        assert set(verts)==set((j,r) for j in range(W) for r in rows_of(m,(s+j)%2))
        lab=[(j,r) for j,r,i in cells]
        for v in verts: assert [i for j,r,i in cells if (j,r)==v]==[0,1,2]
        for u,v in itertools.combinations(verts,2):
            assert alt(lab,u,v)==badj((u[1],u[0]),(v[1],v[0])), ('pattern',s,u,v)
        for a,b in T[s]: assert cells.index(b)==cells.index(a)+1
        M=[tuple(x) for x in c['M'][s]]
        so=(s+1)%NS
        old=[x for x in M if x[0] not in ('z','m')]
        assert old==cells
        tightcells=set(a for a,b in T[s])
        for idx,x in enumerate(M):
            if x[0]=='m' and x[1]!='s':
                p=x[1:]; j=M.index(p); assert j<idx and not any(y[0] not in ('z','m') for y in M[j+1:idx])
        st=M.index(('m','s')); assert not any(y[0] not in ('z','m') for y in M[:st])
        def active(x): return x[0]=='m' and (x[1]=='s' or x[1:] not in tightcells)
        npar=(s+W)%2
        nrows=rows_of(m,npar)
        assert [ (x[1],x[2]) for x in M if x[0]=='z']==[(x[1],x[2]) for x in sorted([x for x in M if x[0]=='z'],key=lambda y:M.index(y))]
        lab2=[(x[0],x[1]) for x in M if x[0]!='m']
        allv=verts+[('z',r) for r in nrows]
        def coord(v): return (v[1],W) if v[0]=='z' else (v[1],v[0])
        for r in nrows:
            assert [x[2] for x in M if x[0]=='z' and x[1]==r]==[0,1,2]
            for v in allv:
                if v==('z',r): continue
                if v[0]=='z' and v[1]<r: continue
                assert alt(lab2,('z',r),v)==badj(coord(('z',r)),coord(v)), ('cross',s,r,v)
            ok=False
            for i in range(2):
                a=M.index(('z',r,i)); b=M.index(('z',r,i+1))
                if not any(active(y) for y in M[a+1:b]): ok=True
            assert ok, ('locality',s,r)
        def ren(a):
            return (a[0]+1,)+a[1:] if a[0]+1<W else ('z',)+a[1:]
        newpat=[x for x in M if x[0]!='m' and x[0]!=0]
        assert [ren(a) for a in P[so]]==newpat, ('output pattern',s)
        for a,b in T[so]:
            A,B=M.index(ren(a)),M.index(ren(b))
            assert A<B and not any(y[0]!='m' or active(y) for y in M[A+1:B]), ('tight',s,a,b)
    return True
def simulate_component(c,n,par0):
    """word for the colour class whose column 0 has parity par0 (rows r with (r+par0)%2==0 at column 0)."""
    m,W,NS=c['m'],c['WIN'],c['NS']
    # find a state whose window column 0 has parity par0: state s has column j parity (s+j)%2
    s=par0%2  # with NS=2 or 4 states s and s+2 have same parities
    P=[tuple(x) for x in c['P'][s]]
    word=[(r,j,i) for j,r,i in P]   # occurrences (row, absolute column, copy)
    tight=set((tuple(a),tuple(b)) for a,b in c['T'][s])
    base=0   # absolute column of window column 0
    for col in range(W,n):
        M=[tuple(x) for x in c['M'][s]]
        for a,b in tight:
            ia=word.index((a[1],base+a[0],a[2])); ib=word.index((b[1],base+b[0],b[2])); assert ib==ia+1
        tc=set(a for a,b in tight)
        def occ(x): return (x[1],base+x[0],x[2])
        oldseq=[occ(x) for x in M if x[0] not in ('z','m')]
        groups=[]; state=('begin',None)
        for x in M:
            if x[0]=='m':
                if x[1]=='s': state=('beforefirst',None)
                elif x[1:] not in tc: state=('beforenext',x[1:])
            elif x[0]=='z':
                if groups and groups[-1][0]==state: groups[-1][1].append((x[1],col,x[2]))
                else: groups.append((state,[(x[1],col,x[2])]))
            else: state=('after',x)
        for (kind,anc),occs in groups:
            if kind=='begin': p=0
            elif kind=='beforefirst': p=word.index(oldseq[0])
            elif kind=='after': p=word.index(occ(anc))+1
            else:
                j=oldseq.index(occ(anc)); p=word.index(oldseq[j+1]) if j+1<len(oldseq) else len(word)
            word[p:p]=occs
        s=(s+1)%NS; base+=1
        tight=set((tuple(a),tuple(b)) for a,b in c['T'][s])
    return word
def represents(word,verts):
    pos={}
    for t,(r,cc,i) in enumerate(word): pos.setdefault((r,cc),[]).append(t)
    assert set(pos)==set(verts) and all(len(v)==3 for v in pos.values())
    for u,v in itertools.combinations(verts,2):
        s=sorted([(t,0) for t in pos[u]]+[(t,1) for t in pos[v]])
        if all(s[i][1]!=s[i+1][1] for i in range(5))!=badj(u,v): return False
    return True
if __name__=='__main__':
    NMAX=int(sys.argv[1])
    for f in sys.argv[2:]:
        c=json.load(open(f)); print(f,'certificate conditions:',check_cert(c))
        m=c['m']
        for n in range(c['WIN'],NMAX+1):
            w=[]
            for par0 in (0,1):
                w+=simulate_component(c,n,par0)
            V=[(r,cc) for r in range(m) for cc in range(n)]
            print(f'  Bishop_{{{m},{n}}} represented by 3-uniform word: {represents(w,V)}',flush=True)
