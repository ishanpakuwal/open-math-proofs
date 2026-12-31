"""Generic transfer automaton over classes for a (q+1) x (T q) board, component options from brute force at row count q0+1.
Validation: T=6 should accept at q=q0 (n = 12k exists); T=4 rejects."""
import sys, itertools
T=int(sys.argv[1]); q0=int(sys.argv[2]); Qmax=int(sys.argv[3])
def comp_opts(eps,q):
    cells=[(t,y) for t in range(T) for y in range(q+1) if (t+y)%2==eps]; S=set(cells)
    edges=[(a,b) for a in cells for b in [(a[0]+1,a[1]+1),(a[0]+1,a[1]-1)] if b in S]
    deg={c:0 for c in cells}; chosen=[]; pats=set(); mid=lambda c:0<c[1]<q
    inc={c:[] for c in cells}
    for i,(a,b) in enumerate(edges): inc[a].append(i); inc[b].append(i)
    last={c:max(inc[c]) if inc[c] else -1 for c in cells}
    def fin():
        if any(mid(c) and deg[c]!=2 for c in cells): return
        adj={c:[] for c in cells}
        for a,b in chosen: adj[a].append(b); adj[b].append(a)
        seen=set(); pairs=[]
        for c in cells:
            if c in seen or deg[c]==2: continue
            prev=None;cur=c;seen.add(c)
            while True:
                nx=[x for x in adj[cur] if x!=prev]
                if not nx: break
                prev,cur=cur,nx[0]; seen.add(cur)
            pairs.append(tuple(sorted((c,cur))))
        if len(seen)<len(cells): return
        conv=lambda c:(c[0],0 if c[1]==0 else 1)
        pats.add((tuple(sorted((conv(a),conv(b)) for a,b in pairs)), tuple(sorted((conv(c),2-deg[c]) for c in cells if not mid(c)))))
    def rec(i):
        # prune middle cells whose last edge passed with deg<2
        if i>0:
            a,b=edges[i-1]
            for c in (a,b):
                if mid(c) and last[c]==i-1 and deg[c]!=2: return
        if i==len(edges): fin(); return
        a,b=edges[i]
        if deg[a]<2 and deg[b]<2:
            deg[a]+=1;deg[b]+=1;chosen.append((a,b)); rec(i+1); chosen.pop();deg[a]-=1;deg[b]-=1
        rec(i+1)
    rec(0); return [ (list(p), dict(d)) for p,d in pats]
OPTS=[comp_opts(0,q0),comp_opts(1,q0)]
print("options per component:",len(OPTS[0]),len(OPTS[1]))
CELLS=[(t,r) for t in range(T) for r in (0,1)]
def trans(left_used,left_avail,right_avail):
    for o0 in OPTS[0]:
        for o1 in OPTS[1]:
            dem={}; dem.update(o0[1]); dem.update(o1[1]); paths=o0[0]+o1[0]; right=set(); ok=True
            for c in CELLS:
                if c in left_used and c not in left_avail: ok=False;break
                d=dem[c]-(1 if c in left_used else 0)
                if d<0 or d>1 or (d==1 and c not in right_avail): ok=False;break
                if d==1: right.add(c)
            if ok: yield frozenset(right),paths
def links(left_used,right,paths,pairing,rtok):
    tok={c:[] for c in CELLS}
    for c in left_used: tok[c].append(('L',c))
    for c in right: tok[c].append(rtok(c))
    link={}
    def add(a,b): link.setdefault(a,[]).append(b); link.setdefault(b,[]).append(a)
    for u,v in paths:
        if u==v: add(tok[u][0],tok[u][1])
        else: add(tok[u][0],tok[v][0])
    for a,b in pairing.items():
        if a<b: add(a,b)
    return link
def comps(link):
    seen=set(); out=[]
    for s in link:
        if s in seen: continue
        comp=[s];seen.add(s);st=[s]
        while st:
            a=st.pop()
            for b in link[a]:
                if b not in seen: seen.add(b);comp.append(b);st.append(b)
        out.append(comp)
    return out
def step(S,left_avail,right_avail):
    out=set()
    for lu,pt in S:
        pairing=dict(pt)
        for right,paths in trans(lu,left_avail,right_avail):
            link=links(lu,right,paths,pairing,lambda c:('R',c))
            np={}; bad=False
            for comp in comps(link):
                ends=[a for a in comp if len(link[a])==1]
                if not ends: bad=True;break
                np[ends[0]]=ends[1]; np[ends[1]]=ends[0]
            if bad: continue
            rl=lambda a:('L',(a[1][0],1-a[1][1])) if a[0]=='R' else a
            out.add((frozenset((c[0],1-c[1]) for c in right), tuple(sorted((rl(a),rl(b)) for a,b in np.items()))))
    return out
def accept(S):
    allc=set(CELLS); ra={c for c in CELLS if c[0]<T-1}
    for lu,pt in S:
        pairing=dict(pt); W={a[1] for a in pairing if a[0]=='w'}
        for right,paths in trans(lu,allc,ra):
            if {(c[0]+1,1-c[1]) for c in right}!=W: continue
            link=links(lu,right,paths,pairing,lambda c:('w',(c[0]+1,1-c[1])))
            if all(len(v)==2 for v in link.values()) and len(comps(link))==1: return True
    return False
wrap=[c for c in CELLS if c[0]>=1]; allc=set(CELLS)
init=set()
for m in range(1<<len(wrap)):
    W=frozenset(c for i,c in enumerate(wrap) if m>>i&1)
    p={}
    for c in W: p[('L',c)]=('w',c); p[('w',c)]=('L',c)
    init.add((W,tuple(sorted(p.items()))))
S=step(init,set(wrap),allc); seq=[S]
for j in range(1,Qmax-1): seq.append(step(seq[-1],allc,allc))
for j,S in enumerate(seq):
    if (j+2)%2==0: print("q =",j+2,"states",len(S),"ACCEPT" if accept(S) else "reject")
for i in range(len(seq)):
    for j in range(i):
        if seq[i]==seq[j]: print("repeat S_%d == S_%d"%(i,j)); sys.exit()
