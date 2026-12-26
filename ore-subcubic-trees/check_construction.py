"""Runs the written construction (Steps 3-5: a 'good' tree in G - x) literally, asserting every inequality it uses.
Random graphs: W' = disjoint paths, S'' and x; edges deleted at random while the hypotheses persist."""
import random,sys,itertools
from collections import Counter
def good_tree(N,adj,paths,Spp,x,stat):
    S2=set(Spp); sig=len(S2); t=len(paths); H=N-1
    A=lambda u:adj[u]&S2
    T={v:set() for p in paths for v in p}
    def add(a,b):
        T.setdefault(a,set());T.setdefault(b,set()); assert b in adj[a] and b not in T[a]; T[a].add(b);T[b].add(a)
    def rem(a,b): T[a].remove(b);T[b].remove(a)
    for p in paths:
        for a,b in zip(p,p[1:]): add(a,b)
    # marks: [vertex,path index]; comps: lists of marks
    comps=[[(p[0],i,0),(p[-1],i,1)] for i,p in enumerate(paths)]
    for i,j in itertools.combinations(range(t),2):
        for a in comps[i]:
            for b in comps[j]: assert len(A(a[0]))+len(A(b[0]))>=sig+t
    used=set(); touched=set()
    def triple(cs):
        for tr in itertools.combinations(cs,3):
            for ms in itertools.product(*tr):
                c=(A(ms[0][0])&A(ms[1][0])&A(ms[2][0]))-used
                if c: return tr,ms,random.choice(sorted(c))
    def merge(tr,ms,c):
        used.add(c)
        for m in ms: add(m[0],c); touched.add(m[1])
        new=[m for q in tr for m in q if m not in ms]
        for q in tr: comps.remove(q)
        comps.append(new)
    def insert(p,y,R):
        """insertion lemma in H=G-x, eps=0"""
        r=len(R); 
        if y in adj[p]: add(p,y); return
        b=sum(2-len(T[v]) for v in adj[y] if v in T)
        assert len(adj[p]&R)+len(adj[y]&R)+b<=r,"insertion hypothesis"
        par={p:None};st=[p]
        while st:
            v=st.pop()
            for u in T[v]:
                if u not in par: par[u]=v;st.append(u)
        for u,v in par.items():
            if v is not None and v in adj[y] and u in adj[p]:
                rem(v,u); add(p,u); add(v,y); return
        assert False,"insertion conclusion"
    def leaves(marks,avoid,strict=True):
        assert len({m[1] for m in marks})==len(marks) and touched==set(range(t))
        for m in sorted(marks,key=lambda m:len(A(m[0]))):
            c=A(m[0])-used-avoid
            if not c: return m
            y=random.choice(sorted(c)); used.add(y); add(m[0],y)
        return None
    while len(comps)>=4:
        q=triple(comps); assert q,"merge with >=4 components"; merge(*q)
    if t%2:
        q=triple(comps)
        if q:
            stat['4a']+=1; merge(*q); assert leaves(comps[0],set()) is None
        else:
            stat['4b']+=1; i=(t-3)//2
            for q in comps:
                for m in q: assert 2*len(A(m[0]))>=3*t+3
            assert sig>=2*t+4
            ok=False
            opts=[]
            for perm in itertools.permutations(range(3)):
                a_,b_,c_=[comps[k] for k in perm]
                for a in a_:
                    for (b,b2) in itertools.permutations(b_,2):
                        for c in c_:
                            B1=A(a[0])&A(b[0]);B2=A(b2[0])&A(c[0]); assert len(B1)>=t and len(B2)>=t
                            if t==3 and len(B1)<4: continue
                            opts.append((a,b,b2,c,B1,B2))
            assert opts
            a,b,b2,c,B1,B2=random.choice(opts)
            # try to pick connectors isolated in S'' so that stage 2 is exercised
            iso=lambda X:sorted(X-used,key=lambda v:(len(adj[v]&S2),random.random()))
            p2,q2=iso(B2)[:2]; r1=[v for v in iso(B1) if v not in(p2,q2)]; p1,q1=r1[:2]
            for m,p in((a,p1),(b,p1),(b2,p2),(c,p2)): add(m[0],p); touched.add(m[1])
            used|={p1,p2}
            marks=[m for q in comps for m in q if m not in(a,b,b2,c)]
            assert leaves(marks,{q1,q2}) is None
            R=S2-used; assert q1 in R and q2 in R and len(R)==sig-t-1>=t+3
            P={1:p1,2:p2};Q={1:q1,2:q2};todo={1,2}
            go=True
            while go:
                go=False
                for k in sorted(todo):
                    y=(adj[P[k]]&R)-{q1,q2}
                    if y: y=min(y);add(P[k],y);R.discard(y);todo.discard(k);go=True;stat['stage1 attach']+=1;break
                    y=(adj[Q[k]]&R)-{q1,q2} if Q[k] in R else set()
                    if y:
                        y=min(y); nb=list(T[P[k]])
                        for v in nb: rem(P[k],v); add(v,Q[k])
                        del T[P[k]]; add(Q[k],y); R.discard(y);R.discard(Q[k]);R.add(P[k]);todo.discard(k);go=True;stat['stage1 swap']+=1;break
            for k in sorted(todo):
                assert Q[k] in R
                lv=sum(len(T[v])==1 for v in T if v in S2)
                if Q[k] not in adj[P[k]]: assert 2+lv<=len(R)
                insert(P[k],Q[k],R);R.discard(Q[k]);stat['stage2 insert']+=1
    else:
        assert sig>=t+2 and len(comps)==2
        D=set(used); c1,c2=comps; u,v=random.choice(c1),random.choice(c2); B=A(u[0])&A(v[0]); assert len(B)>=t
        good=[(p,y) for p in B-D for y in (adj[p]&S2)-D]
        rest=[m for q in comps for m in q if m not in(u,v)]
        if not good:
            stat['5a']+=1; p=random.choice(sorted(B-D)); used.add(p)
            for m in(u,v): add(m[0],p);touched.add(m[1])
            assert leaves(rest,set()) is None
            R=S2-used; assert len(R)==sig-t-1; insert(p,random.choice(sorted(R)),R)
        else:
            p,y=random.choice(sorted(good)); used|={p,y}
            for m in(u,v): add(m[0],p);touched.add(m[1])
            add(p,y); f=leaves(rest,set())
            if f is None: stat['5b']+=1
            elif t==2 and len(A(f[0]))==2: stat['5b(i) reached']+=1; return None
            else: assert sig==t+2 and len(used)==t+1; stat['5b(ii) reached']+=1; return None
    # final validation
    E_=sum(map(len,T.values()))//2; assert E_==len(T)-1
    seen={next(iter(T))};st=list(seen)
    while st:
        for w in T[st.pop()]:
            if w not in seen: seen.add(w);st.append(w)
    assert len(seen)==len(T) and x not in T
    for v in T: assert (len(T[v]) in(1,3)) if v in S2 else len(T[v])==2
    for p in paths: assert all(v in T for v in p)
    return T
def instance(t,sig,plen,mode):
    paths=[];k=0
    for _ in range(t):
        l=random.randint(1,plen); paths.append(list(range(k,k+l)));k+=l
    W=range(k);S=list(range(k,k+sig));x=k+sig;N=x+1
    adj={v:set(range(N))-{v} for v in range(N)}
    pid={v:i for i,p in enumerate(paths) for v in p}
    for a in W:
        for b in W:
            if pid[a]!=pid[b]: adj[a].discard(b)   # W' induces disjoint cliques: minimum cover = t paths
    def ok(a,b): return len(adj[a])+len(adj[b])>=N+1
    if not all(ok(a,b) for a in range(N) for b in range(a) if b not in adj[a]): return None
    cand=[(a,b) for a in range(N) for b in adj[a] if a<b and not(a<k and b<k)]
    if mode==1: # thin out triple intersections first: assign each S'' vertex a path it avoids
        pref=[]
        for y in S:
            i=random.randrange(t); pref+= [(a,y) for a in paths[i]]
        random.shuffle(cand); cand=pref+cand
    elif mode==2:
        pref=[(a,b) for a in S for b in S if a<b]; random.shuffle(pref); random.shuffle(cand); cand=pref+cand
    else: random.shuffle(cand)
    done=set()
    for a,b in cand:
        if (a,b) in done or b not in adj[a]: continue
        done.add((a,b)); adj[a].discard(b);adj[b].discard(a)
        if not(ok(a,b) and all(ok(a,c) for c in range(N) if c!=a and c not in adj[a]) and all(ok(b,c) for c in range(N) if c!=b and c not in adj[b])):
            adj[a].add(b);adj[b].add(a)
    return N,adj,paths,S,x
if __name__=="__main__":
    random.seed(int(sys.argv[1])); import time; T0=time.time(); st=Counter();tot=Counter()
    while time.time()-T0<float(sys.argv[2]):
        t=random.choice([2,3,3,3,4,5,5,6,7]); lo=t+2 if t%2==0 else t+1
        sig=lo+2*random.randint(0,(t+6)//2+1)
        g=instance(t,sig,random.choice([1,1,2,3]),random.randrange(3))
        if not g: tot['no instance']+=1; continue
        for _ in range(4):
            c=Counter(); good_tree(*g,c); tot[f't={t}']+=1
            for q in c: st[(q,'t=%d'%t)]+=c[q]
    print(dict(tot)); print({f'{a} {b}':n for (a,b),n in sorted(st.items())})
