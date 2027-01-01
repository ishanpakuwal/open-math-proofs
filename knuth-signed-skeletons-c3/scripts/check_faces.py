import sys, itertools, networkx as nx
def systems(G):
    E=sorted(tuple(sorted(e)) for e in G.edges())
    nb={v:sorted(G[v]) for v in G}
    for bits in range(1<<len(E)):
        s={E[i]:(bits>>i)&1 for i in range(len(E))}
        def nxt(v,w,p):
            # at v, corner {w,p} travels along v->w; return q: corner at w is {v,q}
            ov=[x for x in nb[v] if x!=w]; ow=[x for x in nb[w] if x!=v]
            e=tuple(sorted((v,w))); i=ov.index(p)
            # canonical: index relative to smaller endpoint
            if v<w: j=i^s[e]
            else:
                # inverse map: from w side index i -> v side index i^s
                j=i^s[e]
            return ow[j]
        used=set(); cycles=[]
        for v in G:
            for (a,b) in itertools.combinations(nb[v],2):
                for (p,w) in ((a,b),(b,a)):
                    if (v,frozenset((p,w))) in used: continue
                    cyc=[]; cv,cp,cw=v,p,w; ok=True
                    while True:
                        key=(cv,frozenset((cp,cw)))
                        if key in used: break
                        used.add(key); cyc.append(cv)
                        q=nxt(cv,cw,cp)
                        cv,cp,cw=cw,cv,q
                    cycles.append(cyc)
        yield bits,cycles
def orientable(G,cycles):
    # directed edge usage; try to orient each cycle so every edge is used once each direction
    occ={}
    for k,c in enumerate(cycles):
        L=len(c)
        for i in range(L):
            a,b=c[i],c[(i+1)%L]
            occ.setdefault(frozenset((a,b)),[]).append((k,(a,b)))
    sign={0:1}; stack=[0]
    adj={}
    for e,lst in occ.items():
        (k1,d1),(k2,d2)=lst
        same=(d1==d2)  # same direction in base orientation -> need opposite signs
        adj.setdefault(k1,[]).append((k2,same)); adj.setdefault(k2,[]).append((k1,same))
    while stack:
        k=stack.pop()
        for (j,same) in adj.get(k,[]):
            want=-sign[k] if same else sign[k]
            if j not in sign: sign[j]=want; stack.append(j)
            elif sign[j]!=want: return False
    return True
def collinear_dead(G,cycles):
    # two adjacent faces lie in distinct planes, so their common vertices are collinear;
    # collinear sets sharing two points lie on one line
    sets=[set(c) for c in cycles]
    edges_of=[set(frozenset((c[i],c[(i+1)%len(c)])) for i in range(len(c))) for c in cycles]
    lines=[]
    for i in range(len(cycles)):
        for j in range(i+1,len(cycles)):
            if edges_of[i]&edges_of[j]: lines.append(sets[i]&sets[j])
    ch=True
    while ch:
        ch=False
        for x in range(len(lines)):
            for y in range(x+1,len(lines)):
                if len(lines[x]&lines[y])>=2:
                    lines[x]|=lines[y]; del lines[y]; ch=True; break
            if ch: break
    for K in lines:
        for v in K:
            if sum(1 for u in G[v] if u in K)>=2: return True
    return False
def dead(G,cycles):
    for c in cycles:
        if len(set(c))!=len(c): return True   # face visits a vertex twice: impossible
    if ORIENT and not orientable(G,cycles): return True
    if collinear_dead(G,cycles): return True
    for F in cycles:
        S=set(F); ch=True
        while ch:
            ch=False
            for C in cycles:
                if set(C)<=S: continue
                L=len(C)
                if any(C[i] in S and C[(i+1)%L] in S and C[(i+2)%L] in S for i in range(L)):
                    S|=set(C); ch=True
            for v in S:
                if all(u in S for u in G[v]): return True
    return False
n=int(sys.argv[1]); ORIENT=(sys.argv[2]=="o"); PLANAR=(len(sys.argv)>3)
for line in sys.stdin:
    G=nx.from_graph6_bytes(line.strip().encode())
    if PLANAR != nx.check_planarity(G)[0]: continue
    surv=[ (b,c) for b,c in systems(G) if not dead(G,c)]
    print(n,line.strip(),"systems",1<<G.number_of_edges(),"survivors",len(surv))
    for b,c in surv[:3]: print("   ",c)
