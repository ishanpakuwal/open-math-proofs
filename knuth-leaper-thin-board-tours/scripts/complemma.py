"""Brute-force check of the component lemma for n = 8k: a component H(c,eps) (4 blocks x rows 0..q, one parity)
inside a Hamiltonian circuit is covered by vertex-disjoint paths using only B-edges, every middle-row cell has
degree 2 in H, end-row cells degree <= 2, no cycle. List all (path end pairing, A-demand) patterns."""
import sys, itertools
q=int(sys.argv[1])
for eps in (0,1):
    cells=[(t,y) for t in range(4) for y in range(q+1) if (t+y)%2==eps]
    S=set(cells)
    edges=[(a,b) for a in cells for b in [(a[0]+1,a[1]+1),(a[0]+1,a[1]-1)] if b in S]
    # backtracking over edges with degree constraints
    deg={c:0 for c in cells}; chosen=[]; pats=set()
    mid=lambda c: 0<c[1]<q
    def ok_final():
        if any(mid(c) and deg[c]!=2 for c in cells): return False
        # paths/cycles
        adj={c:[] for c in cells}
        for a,b in chosen: adj[a].append(b); adj[b].append(a)
        seen=set(); pairs=[]
        for c in cells:
            if c in seen or deg[c]==2: continue
            # endpoint (deg 0 or 1)
            path=[c]; seen.add(c); prev=None; cur=c
            while True:
                nx=[x for x in adj[cur] if x!=prev]
                if not nx: break
                prev,cur=cur,nx[0]; seen.add(cur); path.append(cur)
            pairs.append(tuple(sorted((path[0],path[-1]))))
        if len(seen)<len(cells): return False  # cycle exists
        dem={c:2-deg[c] for c in cells if not mid(c)}
        pats.add((tuple(sorted(pairs)), tuple(sorted(dem.items()))))
        return True
    def rec(i):
        if i==len(edges): ok_final(); return
        a,b=edges[i]
        # prune: a cell whose all edges are decided must... simple degree pruning
        if deg[a]<2 and deg[b]<2:
            deg[a]+=1;deg[b]+=1;chosen.append((a,b)); rec(i+1); chosen.pop();deg[a]-=1;deg[b]-=1
        rec(i+1)
    rec(0)
    # restrict to patterns with number of paths = E-O  (forced by counting) -- report all, mark
    E=sum(1 for c in cells if c[1]%2==0); O=len(cells)-E
    good=[p for p in pats if len(p[0])==E-O]
    print("eps",eps,"cells",len(cells),"patterns",len(pats),"with E-O=%d paths:"%(E-O),len(good))
    for p in sorted(good): print("  ",p)
