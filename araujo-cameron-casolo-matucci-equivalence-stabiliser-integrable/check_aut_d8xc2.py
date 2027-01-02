import itertools
# D8 x C2 as tuples: D8 elements (r,s) r in Z4, s in {0,1}: (r1,s1)(r2,s2)=(r1+(-1)^s1 r2, s1+s2); C2 coordinate c
def mul(x,y):
    (r1,s1,c1),(r2,s2,c2)=x,y
    return ((r1+(r2 if s1==0 else -r2))%4,(s1+s2)%2,(c1+c2)%2)
G=[(r,s,c) for r in range(4) for s in range(2) for c in range(2)]
e=(0,0,0)
def inv(x): return [y for y in G if mul(x,y)==e][0]
def order(x):
    k=1;y=x
    while y!=e: y=mul(y,x);k+=1
    return k
gens=[(1,0,0),(0,1,0),(0,0,1)]
def gen_closure(gs):
    S={e};q=[e]
    for a in q:
        for g in gs:
            b=mul(a,g)
            if b not in S:S.add(b);q.append(b)
    return S
# words for each element from gens
word={e:()};q=[e]
for a in q:
    for i,g in enumerate(gens):
        b=mul(a,g)
        if b not in word: word[b]=word[a]+(i,);q.append(b)
def extend(imgs):
    f={}
    for x,w in word.items():
        y=e
        for i in w: y=mul(y,imgs[i])
        f[x]=y
    # check hom and bijective
    if len(set(f.values()))!=16: return None
    for a in G:
        for b in G:
            if f[mul(a,b)]!=mul(f[a],f[b]): return None
    return tuple(f[x] for x in G)
auts=set()
for im in itertools.product(G,repeat=3):
    f=extend(im)
    if f: auts.add(f)
auts=list(auts); print("|Aut|",len(auts))
idx={x:i for i,x in enumerate(G)}
def comp(f,g): return tuple(f[idx[g[i]]] for i in range(16))  # f∘g
def ainv(f):
    r=[None]*16
    for i,x in enumerate(G): r[idx[f[i]]]=x
    return tuple(r)
A=set(auts)
# derived subgroup of Aut
comms={comp(comp(ainv(f),ainv(g)),comp(f,g)) for f in auts for g in auts}
D=set(comms);ch=True
while ch:
    ch=False
    for a in list(D):
        for b in list(D):
            c=comp(a,b)
            if c not in D: D.add(c);ch=True
print("|Aut'|",len(D))
inn={tuple(mul(mul(h,x),inv(h)) for x in G) for h in G}
print("|Inn|",len(inn),"Inn <= Aut'?",inn<=D)
