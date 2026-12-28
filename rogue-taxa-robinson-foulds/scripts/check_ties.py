import itertools, sys
from collections import defaultdict
def trees(taxa):
    # unrooted binary trees as edge lists; build by stepwise addition
    t=[ [(taxa[0],'u0'),(taxa[1],'u0'),(taxa[2],'u0')] ]
    k=1
    for x in taxa[3:]:
        nt=[]
        for T in t:
            for idx,(a,b) in enumerate(T):
                u='u%d'%k
                E=T[:idx]+T[idx+1:]+[(a,u),(u,b),(x,u)]
                nt.append(E)
        t=nt; k+=1
    return t
def adj(E):
    A=defaultdict(list)
    for a,b in E: A[a].append(b); A[b].append(a)
    return A
def paths(E,leaves):
    A=adj(E); P={}
    for s in leaves:
        prev={s:None}; st=[s]
        while st:
            v=st.pop()
            for w in A[v]:
                if w not in prev: prev[w]=v; st.append(w)
        for t in leaves:
            if t==s: continue
            p=[];v=t
            while prev[v] is not None: p.append(frozenset((v,prev[v]))); v=prev[v]
            P[(s,t)]=p
    return P
def splits(E,leaves):
    A=adj(E); S=set(); L=set(leaves)
    for a,b in E:
        if a in L or b in L: continue
        # component of a without b
        seen={a,b}; st=[a]; comp=set()
        while st:
            v=st.pop()
            if v in L: comp.add(v)
            for w in A[v]:
                if w not in seen: seen.add(w); st.append(w)
        c=frozenset(comp)
        S.add(min(c,frozenset(L-c),key=lambda z:sorted(z)))
    return S
def restrict(E,leaves,x):
    # splits of T restricted to leaves minus x
    S=set(); L=set(leaves)-{x}
    for s in splits(E,leaves)|{frozenset([l]) for l in leaves}:
        a=frozenset(s)-{x}; b=frozenset(L-a)
        if len(a)>=2 and len(b)>=2: S.add(min(a,b,key=lambda z:sorted(z)))
    return S
n=int(sys.argv[1]); taxa=list(range(1,n+1)); low=taxa[:-1]; x=n
for T0 in trees(low)[:int(sys.argv[2])]:
    P0=paths(T0,low); edges=sorted({frozenset(e) for e in T0},key=lambda z:sorted(map(str,z)))
    S0=splits(T0,low)
    groups=defaultdict(list)
    for T in trees(taxa):
        P=paths(T,taxa)
        coef={e:0 for e in edges}
        for i,j in itertools.combinations(low,2):
            c=2**(n-len(P[(i,j)]))
            for e in P0[(i,j)]: coef[e]+=c
        key=tuple(coef[e] for e in edges)+tuple(2**(n-len(P[(i,x)])) for i in low)
        rf=frozenset(S0&restrict(T,taxa,x))
        groups[key].append(rf)
    bad=[g for g in groups.values() if len(set(g))>1]
    print('T0 groups',len(groups),'multi',sum(len(g)>1 for g in groups.values()),'unequal RF',len(bad), bad[:3])
