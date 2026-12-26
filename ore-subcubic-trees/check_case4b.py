# runs the written construction of case 4b literally on random graphs H=G-x and verifies each claim
import random,sys,time,collections
random.seed(int(sys.argv[1])); T0=time.time(); st=collections.Counter()
def run(t):
    i=(t-3)//2; sg=random.choice([2*t+4,2*t+4,2*t+6,3*t+1+(3*t+1)%2,3*t+5+(3*t+5)%2]); m=random.randint(max(0,t-3),14)
    I=list(range(m+t)); M=list(range(m+t,2*m+t)); S=list(range(2*m+t,2*m+t+sg)); N=2*m+t+sg
    A=[set() for _ in range(N)]
    def add(u,v): A[u].add(v);A[v].add(u)
    def rem(u,v): A[u].discard(v);A[v].discard(u)
    # t alternating paths covering I u M (min cover size of K-type graph is t)
    k=[1]*t
    for _ in range(m): k[random.randrange(t)]+=1
    ii=iter(I);mm=iter(M);paths=[]
    for a in k:
        p=[next(ii)]
        for _ in range(a-1): p+=[next(mm),next(ii)]
        paths.append(p)
    order=list(range(t));random.shuffle(order)
    # component colour: sizes odd, sum t
    sizes=[1,1,1]
    for _ in range(i): sizes[random.randrange(3)]+=2
    col=[];[col.extend([c]*sizes[c]) for c in range(3)]
    miss=[random.randrange(3) if random.random()<.3 else j%3 for j in range(sg)]
    for a in I:
        for b in M: add(a,b)
    for a in M:
        for b in M:
            if a<b and random.random()<.5: add(a,b)
        for b in S: add(a,b)
    ends=set()
    for q,p in enumerate(paths):
        for a in p[::2]:
            isend=a in(p[0],p[-1])
            if isend: ends.add(a)
            for j,b in enumerate(S):
                if not isend or miss[j]!=col[q]: add(a,b)
    for a in S:
        for b in S:
            if a<b: add(a,b)
    ok=lambda u,v: v in A[u] or len(A[u])+len(A[v])>=N
    if not all(ok(u,v) for u in range(N) for v in range(u)): return 'noinst'
    E=[(u,v) for u in S for v in range(N) if v in A[u] and (v not in S or v<u)]
    random.shuffle(E)
    if random.random()<.7: E.sort(key=lambda e:e[1] not in S)
    pe={frozenset(x) for p in paths for x in zip(p,p[1:])}
    for u,v in E:
        rem(u,v)
        if not(all(ok(u,y) for y in range(N) if y!=u) and all(ok(v,y) for y in range(N) if y!=v)): add(u,v)
    SS=set(S); As=lambda u:A[u]&SS
    # marks per colour/component; mergers inside colour
    tr=[set() for _ in range(N)]
    def ta(u,v): assert v in A[u] and v not in tr[u]; tr[u].add(v);tr[v].add(u)
    def tr_(u,v): tr[u].remove(v);tr[v].remove(u)
    for p in paths:
        for a,b in zip(p,p[1:]): ta(a,b)
    comps=[];used=set()
    for c in range(3):
        L=[[p[0],p[-1]] for q,p in enumerate(paths) if col[q]==c]
        while len(L)>1:
            tri=[L.pop(random.randrange(len(L))) for _ in range(3)]
            for r in tri: random.shuffle(r)
            e=[r.pop() for r in tri]
            C=As(e[0])&As(e[1])&As(e[2])-used
            if not C:return 'nomerge'
            w=random.choice(sorted(C));used.add(w)
            for y in e: ta(y,w)
            L.append(sum(tri,[]))
        comps.append(L[0])
    X,Y,Z=comps
    if any(As(a)&As(b)&As(c)-used for a in X for b in Y for c in Z): return '4a'
    assert sg>=2*t+4 and all(2*len(As(a))>=3*t+3 for r in comps for a in r)
    for r in comps: random.shuffle(r)
    if t==3:
        a,b,c=X[0],Y[0],Z[0]
        best=max([(X,Y,Z),(X,Z,Y),(Y,Z,X)],key=lambda q:len(As(q[0][0])&As(q[1][0])))
        P,Q,O=best; assert len(As(P[0])&As(Q[0]))>=4
        pr=[(P[0],Q[0]),(P[1],O[0])]; rest=[Q[1],O[1]]
    else:
        random.shuffle(comps);X,Y,Z=comps
        pr=[(X[0],Y[0]),(X[1],Z[0])];rest=X[2:]+Y[1:]+Z[1:]
    B=[As(a)&As(b) for a,b in pr]; assert min(map(len,B))>=t
    p=[0,0];b=[0,0];tk=set(used)
    for q in(1,0):
        ch=sorted(B[q]-tk); assert len(ch)>=2
        # adversarial: prefer low internal degree
        random.shuffle(ch); ch.sort(key=lambda v:len(As(v)));p[q],b[q]=ch[:2];tk|=set(ch[:2])
    for q in(0,1):
        ta(pr[q][0],p[q]);ta(pr[q][1],p[q])
    assert len(rest)==(t+1)//2
    for y in sorted(rest,key=lambda v:len(As(v))):
        ch=sorted(As(y)-tk);assert ch;w=random.choice(ch);tk.add(w);ta(y,w)
    R=lambda:{v for v in S if not tr[v]}
    assert len(R())==sg-t-1
    done=[0,0]
    while 1:
        for q in(0,1):
            if done[q]:continue
            F=R()-set(b)
            if A[p[q]]&F: ta(p[q],min(A[p[q]]&F));done[q]=1;st['s1p']+=1;break
            if A[b[q]]&F:
                y=min(A[b[q]]&F)
                assert tr[p[q]]==set(pr[q])
                for e in pr[q]: tr_(e,p[q])
                for e in pr[q]: ta(e,b[q])
                ta(b[q],y);done[q]=1;st['s1b']+=1;break
        else:break
    for q in(0,1):
        if done[q]:continue
        P,z=p[q],b[q]; assert z in R()
        if z in A[P]: ta(P,z);st['s2adj']+=1;continue
        r=R(); bz=sum(2-len(tr[v]) for v in A[z] if tr[v])
        assert len(A[P]&r)+len(A[z]&r)+bz<=len(r)
        stk=[(P,-1)];f=0
        while stk:
            v,pa=stk.pop()
            for u in tr[v]:
                if u!=pa:
                    if v in A[z] and u in A[P]: f=(v,u);break
                    stk.append((u,v))
            if f:break
        assert f; v,u=f;tr_(v,u);ta(P,u);ta(v,z);st['s2ins']+=1
    V=[v for v in range(N) if tr[v]]
    assert sum(len(tr[v]) for v in V)==2*len(V)-2
    seen={V[0]};stk=[V[0]]
    while stk:
        for u in tr[stk.pop()]:
            if u not in seen:seen.add(u);stk.append(u)
    assert len(seen)==len(V)
    assert all(len(tr[v])==2 for v in I+M) and all(len(tr[v]) in(1,3) for v in S if tr[v])
    return '4b ok t=%d'%t
while time.time()-T0<50: st[run(random.choice([3,3,5,7]))]+=1
print(dict(st))
