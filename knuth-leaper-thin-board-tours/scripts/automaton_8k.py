"""Mirror of the Lean automaton (KnuthLeaper/AutoDefs.lean) for the n = 8k case.
Prints reachable state counts per class and accepting runs (none) for q = 4..12, and writes
the state lists S_0..S_6 (as codes) to lists.json, which gen_autodata.py reads."""
# Mirror of the Lean automaton. Class options: (lE,hE,lO,hO) bools with lE|hE, lO|hO.
# Row cell index (t,r): t block 0..3, r 0 (row 0) or 1 (row q).
import itertools
OPTS=[o for o in itertools.product((0,1),repeat=4) if (o[0] or o[1]) and (o[2] or o[3])]
def dem(o):
    lE,hE,lO,hO=o
    return {(0,0):2-lE,(0,1):2-hE,(1,0):lO,(1,1):hO,(2,0):lE,(2,1):hE,(3,0):2-lO,(3,1):2-hO}
def pieces(o):
    lE,hE,lO,hO=o; P=[]
    if lE and hE: P+=[((0,0),(0,1)),((2,0),(2,1))]
    elif hE: P+=[((0,1),(2,1))]
    else: P+=[((0,0),(2,0))]
    if lO and hO: P+=[((1,0),(1,1)),((3,0),(3,1))]
    elif hO: P+=[((1,1),(3,1))]
    else: P+=[((1,0),(3,0))]
    return P
def cyc(oL,oR,bit,sh):
    # bit[(t,r)]: A-edge from left cell (t,r) to right cell (t+sh,1-r)
    PR=[frozenset(p) for p in pieces(oR)]
    for (e1,e2) in pieces(oL):
        if bit.get(e1,0) and bit.get(e2,0):
            f=frozenset([(e1[0]+sh,1-e1[1]),(e2[0]+sh,1-e2[1])])
            if f in PR: return True
    return False
CELLS=[(t,r) for t in range(4) for r in (0,1)]
def run(q):
    S=set()
    for pin in itertools.product((0,1),repeat=6):
        pb={(t,r):pin[2*t+r] for t in range(3) for r in (0,1)}
        inc={(t,r):(pb[(t-1,1-r)] if t>=1 else 0) for (t,r) in CELLS}
        for o in OPTS:
            d=dem(o); rest={c:d[c]-inc[c] for c in CELLS}
            if all(v in (0,1) for v in rest.values()):
                S.add((tuple(rest[c] for c in CELLS),o,o,pin))
    hist=[frozenset(S)]
    for c in range(1,q):
        N=set()
        for (out,o0,first,pin) in S:
            ob=dict(zip(CELLS,out))
            for o in OPTS:
                if cyc(o0,o,ob,0): continue
                d=dem(o); rest={cl:d[cl]-ob[(cl[0],1-cl[1])] for cl in CELLS}
                if all(v in (0,1) for v in rest.values()):
                    N.add((tuple(rest[cl] for cl in CELLS),o,first,pin))
        S=N; hist.append(frozenset(S))
    acc=0
    for (out,o,first,pin) in S:
        ob=dict(zip(CELLS,out))
        if ob[(3,0)] or ob[(3,1)]: continue
        if any(ob[(t,r)]!=pin[2*t+r] for t in range(3) for r in (0,1)): continue
        if cyc(o,first,ob,1): continue
        acc+=1
    return acc,hist
for q in (4,6,8,10,12):
    a,h=run(q); print(q,a,[len(x) for x in h])
a,h=run(12)
print([c for c in range(len(h)-4) if h[c]==h[c+4]][:3])

def code(st):
    out,o,f,pin=st
    bits=list(out)+list(o)+list(f)+list(pin)
    return sum(b<<i for i,b in enumerate(bits))
a,h=run(12)
import json
json.dump({i:sorted(code(s) for s in h[i]) for i in range(7)},open('lists.json','w'))
print([len(h[i]) for i in range(7)])
