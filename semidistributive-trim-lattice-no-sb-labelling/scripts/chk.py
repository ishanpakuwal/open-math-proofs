import random, itertools, sys
def lattice_from_closure(fam):
    # fam: set of frozensets closed under intersection incl ground; order = inclusion
    E=sorted(fam,key=lambda s:(len(s),sorted(s)))
    n=len(E); idx={s:i for i,s in enumerate(E)}
    le=[[E[i]<=E[j] for j in range(n)] for i in range(n)]
    meet=[[idx[E[i]&E[j]] for j in range(n)] for i in range(n)]
    join=[[None]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            ub=[k for k in range(n) if le[i][k] and le[j][k]]
            m=[k for k in ub if all(le[k][l] for l in ub)]
            join[i][j]=m[0]
    return n,le,meet,join
def randfam(g,k):
    ground=frozenset(range(g)); fam={ground}
    for _ in range(k):
        fam.add(frozenset(x for x in range(g) if random.random()<0.5))
    ch=True
    while ch:
        ch=False
        for a in list(fam):
            for b in list(fam):
                c=a&b
                if c not in fam: fam.add(c); ch=True
    return fam
def check(n,le,meet,join):
    cov=[[i!=j and le[i][j] and not any(k!=i and k!=j and le[i][k] and le[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    # meet-SD
    for a in range(n):
        for b in range(n):
            for c in range(n):
                if meet[a][b]==meet[a][c] and meet[a][join[b][c]]!=meet[a][b]: return None
    lab={}
    for x in range(n):
        for y in range(n):
            if cov[x][y]:
                S=[z for z in range(n) if le[x][z] and meet[z][y]==x]
                m=[z for z in S if all(le[w][z] for w in S)]
                assert len(m)==1
                lab[(x,y)]=m[0]
    def chains(a,b):
        if a==b: yield []; return
        for c in range(n):
            if cov[a][c] and le[c][b]:
                for ch in chains(c,b): yield [lab[(a,c)]]+ch
    for x in range(n):
        atoms=[y for y in range(n) if cov[x][y]]
        if len(set(lab[(x,y)] for y in atoms))<len(atoms): return 'SB1 fail'
        for r in range(1,len(atoms)+1):
            for B in itertools.combinations(atoms,r):
                b=B[0]
                for y in B[1:]: b=join[b][y]
                want={lab[(x,y)] for y in B}
                for ch in chains(x,b):
                    if set(ch)!=want: return ('SB2 fail',x,B,ch)
    return 'ok'
if __name__=="__main__":
 random.seed(int(sys.argv[1]))
 cnt={}
 for t in range(int(sys.argv[2])):
     g=random.randint(3,6); fam=randfam(g,random.randint(2,9))
     if len(fam)>22: continue
     r=check(*lattice_from_closure(fam))
     key=r if isinstance(r,str) or r is None else r[0]
     cnt[key]=cnt.get(key,0)+1
     if r not in (None,'ok'): print(r, sorted(map(sorted,fam))); break
 print(cnt)
 