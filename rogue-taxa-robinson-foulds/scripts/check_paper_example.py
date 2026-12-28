import itertools
exec(open('check_ties.py').read().split('n=int(sys.argv[1])')[0])
def nw(s):
    s=s.replace(' ','');pos=[0];E=[];cnt=[0]
    def node():
        if s[pos[0]]=='(':
            pos[0]+=1; u='v%d'%cnt[0]; cnt[0]+=1; ch=[]
            while True:
                ch.append(node())
                if s[pos[0]]==',': pos[0]+=1; continue
                if s[pos[0]]==')': pos[0]+=1; break
            for c in ch: E.append((c,u))
            return u
        j=pos[0]
        while s[j].isdigit(): j+=1
        v=int(s[pos[0]:j]); pos[0]=j; return v
    r=node()
    # suppress degree-2 root
    from collections import Counter
    d=Counter([a for e in E for a in e])
    if d[r]==2:
        nb=[a if b==r else b for a,b in E if r in (a,b)]
        E=[e for e in E if r not in e]+[(nb[0],nb[1])]
    return E
T0=nw('(((1,2),5),((3,4),6))'); low=[1,2,3,4,5,6]; n=7
P0=paths(T0,low); edges=sorted({frozenset(e) for e in T0},key=lambda z:sorted(map(str,z)))
for s in ['(1,((((2,3),(4,7)),6),5))','(1,((((2,6),(4,7)),3),5))']:
    T=nw(s); P=paths(T,list(range(1,8)))
    coef=[sum(2**(n-len(P[(i,j)])) for i,j in itertools.combinations(low,2) if e in P0[(i,j)]) for e in edges]
    print(coef,[2**(n-len(P[(i,7)])) for i in low], len(splits(T0,low)^restrict(T,list(range(1,8)),7)))
