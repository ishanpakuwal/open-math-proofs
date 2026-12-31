"""Transfer-matrix proof that no {1,2k}-leaper Hamiltonian circuit exists on (2k+1) x 8k, for all k >= 2,
given the component lemma (each component H(c,eps) has exactly the three local options below).
Cells: class c, block t in 0..3, end row r in {0 (row 0), 1 (row q)}.
Type E (eps=0) owns blocks 0,2; type O (eps=1) owns blocks 1,3.
Option = (paths, demand): paths = list of (endcell, endcell) [same cell twice = singleton], demand = A-degree of each end cell."""
import itertools, sys
# cell ids within a class: (t, r)
E_opts = [  # blocks 0 and 2
  ([((0,0),(0,1)), ((2,0),(2,1))], {(0,0):1,(0,1):1,(2,0):1,(2,1):1}),
  ([((0,0),(0,0)), ((0,1),(2,1))], {(0,0):2,(0,1):1,(2,0):0,(2,1):1}),
  ([((0,1),(0,1)), ((0,0),(2,0))], {(0,0):1,(0,1):2,(2,0):1,(2,1):0}),
]
O_opts = [  # blocks 1 and 3 ; (1,r) zigzag ends, (3,r) cells
  ([((1,1),(3,1)), ((3,0),(3,0))], {(1,0):0,(1,1):1,(3,0):2,(3,1):1}),
  ([((1,0),(3,0)), ((3,1),(3,1))], {(1,0):1,(1,1):0,(3,0):1,(3,1):2}),
  ([((1,0),(1,1)), ((3,0),(3,1))], {(1,0):1,(1,1):1,(3,0):1,(3,1):1}),
]
# A-edges: cell (t,r) in class c joins (t, 1-r) in class c+1 (right) and (t,1-r) in class c-1 (left).
# Across the wrap: class q-1 block t joins class 0 block t+1.
# Edge between class c and c+1 at block t is identified by (t, r) = (block, row of the class-c end).
CELLS=[(t,r) for t in range(4) for r in (0,1)]
def class_trans(left_used, left_avail, right_avail):
    """left_used: set of (t,r) of the class-c cells that use their left edge.
    Yields (right_used set of (t,r) class-c cells using right edge, internal paths) for all option combos."""
    for eo in E_opts:
        for oo in O_opts:
            dem={}; dem.update(eo[1]); dem.update(oo[1]); paths=eo[0]+oo[0]
            right=set(); ok=True
            for cell in CELLS:
                d=dem[cell]-(1 if cell in left_used else 0)
                if d<0 or d>1 or (d==1 and cell not in right_avail): ok=False;break
                if d==1: right.add(cell)
                if cell in left_used and cell not in left_avail: ok=False;break
            if ok: yield frozenset(right), paths
def step(state, left_avail, right_avail, closing=False):
    """state: (left_used frozenset of class-c cells using left edge, pairing dict over end labels)
    end labels: ('w',t,r) wrap-start ends, ('L',cell) current left edge ends.
    pairing maps label -> partner label (open fragments)."""
    left_used, pairing = state
    for right, paths in class_trans(left_used, left_avail, right_avail):
        # build adjacency of tokens: left edge token at cell = ('L',cell); right token ('R',cell)
        # each cell with tokens: list of its A tokens; path links cell ends
        tok={c:[] for c in CELLS}
        for c in left_used: tok[c].append(('L',c))
        for c in right: tok[c].append(('R',c))
        link={}  # undirected links between tokens
        def add(a,b): link.setdefault(a,[]).append(b); link.setdefault(b,[]).append(a)
        for (u,v) in paths:
            if u==v:
                if len(tok[u])==2: add(tok[u][0],tok[u][1])
                else: raise Exception
            else:
                add(tok[u][0],tok[v][0])
        # previous pairing: left tokens ('L',c) are the same edges as previous right tokens; pairing keys are ('L',c) or ('w',..)
        for a,b in pairing.items():
            if a<b: add(a,b)
        # now trace fragments: endpoints = tokens of degree 1 among R tokens and w tokens
        nodes=set(link)
        seen=set(); newpair={}; cycles=0
        for s in nodes:
            if s in seen: continue
            # walk component
            comp=[s]; seen.add(s); stack=[s]
            while stack:
                a=stack.pop()
                for b in link[a]:
                    if b not in seen: seen.add(b); comp.append(b); stack.append(b)
            ends=[a for a in comp if len(link[a])==1]
            if not ends: cycles+=1; continue
            assert len(ends)==2
            newpair[ends[0]]=ends[1]; newpair[ends[1]]=ends[0]
        if cycles: continue  # premature cycle (closing handled separately)
        # relabel R tokens to L tokens for next class (block t, row r -> next class cell (t,1-r))
        def rl(a):
            if a[0]=='R': c=a[1]; return ('L',(c[0],1-c[1]))
            return a
        np={rl(a):rl(b) for a,b in newpair.items()}
        nl=frozenset((c[0],1-c[1]) for c in right)
        yield (nl, tuple(sorted(np.items())))
def run(qmax):
    allc=set(CELLS)
    results={}
    # choose wrap usage W: class 0 cells (t,r) t>=1 using their left edge (from class q-1 block t-1)
    wrapcells=[c for c in CELLS if c[0]>=1]
    init=[]
    for m in range(1<<len(wrapcells)):
        W=frozenset(c for i,c in enumerate(wrapcells) if m>>i&1)
        pairing={('L',c):('w',c) for c in W}; pairing.update({('w',c):('L',c) for c in W})
        init.append((W,pairing))
    # class 0: left available only t>=1
    S=set()
    for W,p in init:
        for ns in step((W,p), set(wrapcells), allc):
            S.add(ns)
    seq=[S]
    for j in range(1,qmax-1):  # after j middle classes
        T=set()
        for (lu,pt) in seq[-1]:
            for ns in step((lu,dict(pt)), allc, allc): T.add(ns)
        seq.append(T)
    return seq
def accept(S):
    """apply last class q-1: right edges at t<3 are wrap edges into class 0 cell (t+1, 1-r); t=3 unavailable.
    Accept if some config closes into exactly one cycle consistent with W."""
    allc=set(CELLS); right_avail={c for c in CELLS if c[0]<3}
    for (lu,pt) in S:
        pairing=dict(pt)
        for right, paths in class_trans(lu, allc, right_avail):
            # the wrap tokens used at start must match: class-0 cell (t+1,1-r) used left iff class q-1 cell (t,r) uses right
            W=set(a[1] for a in pairing if a[0]=='w')
            if {(c[0]+1,1-c[1]) for c in right}!=W: continue
            tok={c:[] for c in CELLS}
            for c in lu: tok[c].append(('L',c))
            for c in right: tok[c].append(('w',(c[0]+1,1-c[1])))
            link={}
            def add(a,b): link.setdefault(a,[]).append(b); link.setdefault(b,[]).append(a)
            for (u,v) in paths:
                if u==v: add(tok[u][0],tok[u][1])
                else: add(tok[u][0],tok[v][0])
            for a,b in pairing.items():
                if a<b: add(a,b)
            # count cycles
            seen=set(); cyc=0
            for s in link:
                if s in seen: continue
                cyc+=1; stack=[s]; seen.add(s)
                while stack:
                    a=stack.pop()
                    for b in link[a]:
                        if b not in seen: seen.add(b); stack.append(b)
            if cyc==1 and all(len(v)==2 for v in link.values()): return True
    return False
if __name__=="__main__":
    Q=int(sys.argv[1])
    seq=run(Q)
    for j,S in enumerate(seq):
        q=j+2
        print("q =",q,"(k = %s)"%(q/2), "states",len(S),"accept" if accept(S) else "no circuit")
    # periodicity
    for i in range(len(seq)):
        for j in range(i):
            if seq[i]==seq[j]: print("state set repeats: S_%d == S_%d"%(i,j)); sys.exit()
