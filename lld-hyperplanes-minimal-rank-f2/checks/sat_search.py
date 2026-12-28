import itertools, sys
from pysat.solvers import Cadical153
d=int(sys.argv[1]); m=int(sys.argv[2]); n=int(sys.argv[3]); R=2*n-1
cnt=[0]
def new(): cnt[0]+=1; return cnt[0]
A=[[[new() for c in range(d)] for r in range(m)] for k in range(n)]
B=[[new() for c in range(d)] for r in range(m)]
cl=[]
def xor_var(lits):
    # returns var equal to XOR of lits (list of var ids)
    if not lits:
        v=new(); cl.append([-v]); return v
    cur=lits[0]
    for l in lits[1:]:
        v=new()
        cl.extend([[-v,cur,l],[-v,-cur,-l],[v,-cur,l],[v,cur,-l]])
        cur=v
    return cur
vecs=[v for v in itertools.product((0,1),repeat=d) if any(v)]
coefs=[c for c in itertools.product((0,1),repeat=n) if any(c)]
# rank >= 4 condition: for d==4: injective. for d==5: kernel dim<=1 : no two distinct nonzero kernel vectors
kern={}
for c in coefs:
    for y in vecs:
        rows=[]
        for r in range(m):
            lits=[A[k][r][j] for k in range(n) if c[k] for j in range(d) if y[j]]
            rows.append(xor_var(lits))
        kv=new()  # kv true iff M_c y == 0
        # kv -> all rows 0 ; (all rows 0) -> kv
        for rv in rows: cl.append([-kv,-rv])
        cl.append([kv]+rows)
        kern[(c,y)]=kv
need=d-R
for c in coefs:
    if need==0:
        for y in vecs: cl.append([-kern[(c,y)]])
    elif need==1:
        for y1,y2 in itertools.combinations(vecs,2): cl.append([-kern[(c,y1)],-kern[(c,y2)]])
    elif need==2:
        # no 3-dim kernel: forbid y1,y2,y3 independent all in kernel
        import numpy as np
        for y1,y2,y3 in itertools.combinations(vecs,3):
            y12=tuple(a^b for a,b in zip(y1,y2))
            if y3==y12: continue
            cl.append([-kern[(c,y1)],-kern[(c,y2)],-kern[(c,y3)]])
if need>=3: raise SystemExit('need too big')
# covering
for x in vecs:
    sel=[]
    for eps in (0,1):
     for s in itertools.product((0,1),repeat=n):
        if eps==0 and not any(s): continue
        z=new(); sel.append(z)
        for r in range(m):
            lits=([B[r][j] for j in range(d) if x[j]] if eps else [])+[A[k][r][j] for k in range(n) if s[k] for j in range(d) if x[j]]
            v=xor_var(lits); cl.append([-z,-v])
    cl.append(sel)
# g not in S: covered implicitly? if B in S then B+s=0 for some s -> rank... B+s = 0 matrix kills all x: allowed! must forbid B in S: B + sum s A != 0 for all s
for s in itertools.product((0,1),repeat=n):
    lits=[]
    for r in range(m):
        for j in range(d):
            lits.append(xor_var([B[r][j]]+[A[k][r][j] for k in range(n) if s[k]]))
    cl.append(lits)
S=Cadical153(bootstrap_with=cl)
r=S.solve()
print('d',d,'m',m,'SAT' if r else 'UNSAT', 'vars',cnt[0],'clauses',len(cl))
if r:
    mod=set(l for l in S.get_model() if l>0)
    for k in range(n): print('A%d'%k,[[int(A[k][r][c] in mod) for c in range(d)] for r in range(m)])
    print('B',[[int(B[r][c] in mod) for c in range(d)] for r in range(m)])
