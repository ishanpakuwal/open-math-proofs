# integer (ℤ) nested-if functions -> flat specs (no truncated subtraction)
class F:
    def __init__(s,b): s.b=b   # list of (conds:[(lean,py)], (lean,py))
def br(conds,expr): return (conds,expr)
def C(lean,py): return (lean,py)
def mkF(spec):  # spec: list of ([ (leanfmt, pyfun(x,k)) ], (leanfmt, pyfun))
    return F(spec)
X=lambda f:f
P={
 'nx':mkF([([C('{x} + 1 = k',lambda x,k:x+1==k)],C('0',lambda x,k:0)),
           ([C('{x} + 1 ≠ k',lambda x,k:x+1!=k)],C('{x} + 1',lambda x,k:x+1))]),
 'pr':mkF([([C('{x} = 0',lambda x,k:x==0)],C('k - 1',lambda x,k:k-1)),
           ([C('{x} ≠ 0',lambda x,k:x!=0)],C('{x} - 1',lambda x,k:x-1))]),
 'r1':mkF([([C('{x} = 0',lambda x,k:x==0)],C('0',lambda x,k:0)),
           ([C('{x} ≠ 0',lambda x,k:x!=0),C('2 * {x} ≤ k',lambda x,k:2*x<=k)],C('2 * {x} - 1',lambda x,k:2*x-1)),
           ([C('{x} ≠ 0',lambda x,k:x!=0),C('¬ 2 * {x} ≤ k',lambda x,k:not 2*x<=k)],C('2 * (k - {x})',lambda x,k:2*(k-x)))]),
 'rm1':mkF([([C('{x} = 0',lambda x,k:x==0)],C('0',lambda x,k:0)),
           ([C('{x} ≠ 0',lambda x,k:x!=0),C('2 * (k - {x}) ≤ k',lambda x,k:2*(k-x)<=k)],C('2 * (k - {x}) - 1',lambda x,k:2*(k-x)-1)),
           ([C('{x} ≠ 0',lambda x,k:x!=0),C('¬ 2 * (k - {x}) ≤ k',lambda x,k:not 2*(k-x)<=k)],C('2 * {x}',lambda x,k:2*x))]),
 'mC':mkF([([C('{x} = 0',lambda x,k:x==0)],C('0',lambda x,k:0)),([C('{x} ≠ 0',lambda x,k:x!=0)],C('2 * {x} - 1',lambda x,k:2*x-1))]),
 'mB':mkF([([C('{x} + 2 ≤ k',lambda x,k:x+2<=k)],C('2 * {x} + 2',lambda x,k:2*x+2)),([C('¬ {x} + 2 ≤ k',lambda x,k:not x+2<=k)],C('2 * k - 1',lambda x,k:2*k-1))]),
 'mA':mkF([([C('{x} = 0',lambda x,k:x==0)],C('3 * k',lambda x,k:3*k)),([C('{x} = 1',lambda x,k:x==1)],C('3 * k + 1',lambda x,k:3*k+1)),
           ([C('{x} ≠ 0',lambda x,k:x!=0),C('{x} ≠ 1',lambda x,k:x!=1)],C('3 * k + 1 + {x}',lambda x,k:3*k+1+x))]),
}
def aff(lean,py): return F([([],C(lean,py))])
def comp(f,g):
    out=[]
    for gc,(ge,gp) in g.b:
        for fc,(fe,fp) in f.b:
            sub='('+ge+')'
            conds=list(gc)+[(c.replace('{x}',sub),(lambda c_,gp_:(lambda x,k:c_(gp_(x,k),k)))(cp,gp)) for c,cp in fc]
            out.append((conds,(fe.replace('{x}',sub),(lambda fp_,gp_:(lambda x,k:fp_(gp_(x,k),k)))(fp,gp))))
    return F(out)
km1=aff('k - 1 - {x}',lambda x,k:k-1-x); plusk=aff('k + {x}',lambda x,k:k+x)
r1n=comp(P['r1'],P['nx']); rm1n=comp(P['rm1'],P['nx']); r1nn=comp(P['r1'],comp(P['nx'],P['nx']))
# name: (lean body, symbolic, unfold list)
U='nx, r1, rm1, mA, mB, mC'
DEFS=[
 ('nx','if x + 1 = k then 0 else x + 1',P['nx'],''),
 ('pr','if x = 0 then k - 1 else x - 1',P['pr'],''),
 ('r1','if x = 0 then 0 else if 2 * x ≤ k then 2 * x - 1 else 2 * (k - x)',P['r1'],''),
 ('rm1','if x = 0 then 0 else if 2 * (k - x) ≤ k then 2 * (k - x) - 1 else 2 * x',P['rm1'],''),
 ('r1n','r1 k (nx k x)',r1n,'nx, r1'),
 ('rm1n','rm1 k (nx k x)',rm1n,'nx, rm1'),
 ('r1nn','r1 k (nx k (nx k x))',r1nn,'nx, r1'),
 ('mA','if x = 0 then 3 * k else if x = 1 then 3 * k + 1 else 3 * k + 1 + x',None,''),
 ('mB','if x + 2 ≤ k then 2 * x + 2 else 2 * k - 1',None,''),
 ('mC','if x = 0 then 0 else 2 * x - 1',None,''),
 ('reA','mA k (k - 1 - rm1 k x)',comp(P['mA'],comp(km1,P['rm1'])),'mA, rm1'),
 ('reB','k + mB k (k - 1 - r1n k x)',comp(plusk,comp(P['mB'],comp(km1,r1n))),'mB, r1n, r1, nx'),
 ('reC','k + mC (k - 1 - rm1n k x)',comp(plusk,comp(P['mC'],comp(km1,rm1n))),'mC, rm1n, rm1, nx'),
 ('roA','mA k (k - 1 - r1n k x)',comp(P['mA'],comp(km1,r1n)),'mA, r1n, r1, nx'),
 ('roB','k + mB k (k - 1 - rm1n k x)',comp(plusk,comp(P['mB'],comp(km1,rm1n))),'mB, rm1n, rm1, nx'),
 ('roC','k + mC (k - 1 - r1nn k x)',comp(plusk,comp(P['mC'],comp(km1,r1nn))),'mC, r1nn, r1, nx'),
]
SPEC_NAMES=[d[0] for d in DEFS if d[2] is not None]
def lean():
    out=[]
    for nm,body,f,unf in DEFS:
        out.append(f'def {nm} (x : ℤ) : ℤ := {body}')
        if f is None: continue
        fl=[]
        for conds,(e,p) in f.b:
            if any(all(cp(x,k) for _,cp in conds) for k in range(3,70) for x in range(k)):
                fl.append(([c for c in conds if ('{x}' in c[0] or 'k' in c[0])],e))
        disj=' ∨\n    '.join('('+' ∧ '.join([c.replace('{x}','x') for c,_ in conds]+[f'{nm} k x = {e.replace("{x}","x")}'])+')' for conds,e in fl)
        u=(nm+(', '+unf if unf else ''))
        out.append(f'lemma {nm}.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨\n    {disj} := by\n  simp only [{u}]; split_ifs at * <;> (try split_ifs at *) <;> omega\n')
    return '\n'.join(out)
if __name__=='__main__': print(lean())
