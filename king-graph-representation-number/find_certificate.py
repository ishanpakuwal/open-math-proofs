import sys,itertools
from pysat.solvers import Cadical153
m=int(sys.argv[1]); k=3
S=Cadical153(); cnt=[0]
def nv(): cnt[0]+=1; return cnt[0]
class Order:
    def __init__(s,items):
        s.items=items; s.v={}
        for x,y in itertools.combinations(items,2): s.v[(x,y)]=nv()
        for x,y,z in itertools.permutations(items,3): S.add_clause([-s.lt(x,y),-s.lt(y,z),s.lt(x,z)])
    def lt(s,x,y):
        return s.v[(x,y)] if (x,y) in s.v else -s.v[(y,x)]
def AND(lits):
    x=nv()
    for l in lits: S.add_clause([-x,l])
    S.add_clause([x]+[-l for l in lits]); return x
def OR(lits):
    x=nv()
    for l in lits: S.add_clause([x,-l])
    S.add_clause([-x]+lits); return x
rows=range(m)
def path_rep(order,tag):
    for r in rows:
        for i in range(k-1): S.add_clause([order.lt((tag,r,i),(tag,r,i+1))])
    for r,s_ in itertools.combinations(rows,2):
        U=[order.lt((tag,r,i),(tag,s_,i)) for i in range(k)]+[order.lt((tag,s_,i),(tag,r,i+1)) for i in range(k-1)]
        W=[order.lt((tag,s_,i),(tag,r,i)) for i in range(k)]+[order.lt((tag,r,i),(tag,s_,i+1)) for i in range(k-1)]
        if s_-r==1: S.add_clause([AND(U),AND(W)])
        else: S.add_clause([-AND(U)]); S.add_clause([-AND(W)])
# merge M: old tag 'o', new tag 'n'; markers ('m',r,i) after each old item, plus ('m','s') start marker
def build_merge(Told, Aw, Bw):
    # Aw,Bw: orders on single columns, used to tie internal orders (by equivalence)
    oi=[('o',r,i) for r in rows for i in range(k)]
    ni=[('n',r,i) for r in rows for i in range(k)]
    mk=[('m',r,i) for r in rows for i in range(k)]+[('m','s')]
    O=Order(oi+ni+mk)
    # internal orders equal to Aw (old) and Bw (new)
    for (x,y) in itertools.combinations([(r,i) for r in rows for i in range(k)],2):
        a=O.lt(('o',)+x,('o',)+y); b=Aw.lt(('c',)+x,('c',)+y)
        S.add_clause([-a,b]);S.add_clause([a,-b])
        a=O.lt(('n',)+x,('n',)+y); b=Bw.lt(('c',)+x,('c',)+y)
        S.add_clause([-a,b]);S.add_clause([a,-b])
    # markers: ('m',r,i) after ('o',r,i) and before every old item that is after ('o',r,i)
    for p in oi:
        mp=('m',p[1],p[2]); S.add_clause([O.lt(p,mp)])
        for q in oi:
            if q!=p: S.add_clause([-O.lt(p,q),O.lt(mp,q)])
    for q in oi: S.add_clause([O.lt(('m','s'),q)])
    # active markers: start always active; ('m',p) active iff gap after p not tight; Told[(p,q)] tight pairs (vars over cells)
    active={('m','s'):None}
    cells=[(r,i) for r in rows for i in range(k)]
    for p in cells:
        # tight after p iff exists q with Told[(p,q)]
        t=OR([Told[(p,q)] for q in cells if q!=p])
        active[('m',)+p]=-t
    # cross adjacency
    for r in rows:
        for s_ in rows:
            u=('o',r); v=('n',s_)
            U=[O.lt(u+(i,),v+(i,)) for i in range(k)]+[O.lt(v+(i,),u+(i+1,)) for i in range(k-1)]
            W=[O.lt(v+(i,),u+(i,)) for i in range(k)]+[O.lt(u+(i,),v+(i+1,)) for i in range(k-1)]
            if abs(r-s_)<=1: S.add_clause([AND(U),AND(W)])
            else: S.add_clause([-AND(U)]); S.add_clause([-AND(W)])
    # condition 3: each new letter has a consecutive pair with no active marker between
    def no_active_between(x,y):
        lits=[]
        for mm in mk:
            bet=AND([O.lt(x,mm),O.lt(mm,y)])
            if active[mm] is None: lits.append(-bet)
            else: lits.append(OR([-bet,-active[mm]]))
        return AND(lits)
    for r in rows:
        S.add_clause([no_active_between(('n',r,i),('n',r,i+1)) for i in range(k-1)])
    # output tightness Tnew[(p,q)] over cells: p,q consecutive in new col order, no old item and no active marker between
    Tn={}
    for p in cells:
        for q in cells:
            if p==q: continue
            t=nv(); Tn[(p,q)]=t
            x=('n',)+p; y=('n',)+q
            S.add_clause([-t,O.lt(x,y)])
            for z in oi+[('n',)+c for c in cells if c not in (p,q)]:
                S.add_clause([-t,-O.lt(x,z),-O.lt(z,y)])
            S.add_clause([-t,no_active_between(x,y)])
    return Tn,O
cellsc=[('c',r,i) for r in rows for i in range(k)]
A=Order(cellsc); B=Order(cellsc)
path_rep(A,'c'); path_rep(B,'c')
TA={}
cells=[(r,i) for r in rows for i in range(k)]
for p in cells:
    for q in cells:
        if p!=q: TA[(p,q)]=nv()
# TA pairs must be consecutive in A
for (p,q),t in TA.items():
    S.add_clause([-t,A.lt(('c',)+p,('c',)+q)])
    for z in cells:
        if z not in (p,q): S.add_clause([-t,-A.lt(('c',)+p,('c',)+z),-A.lt(('c',)+z,('c',)+q)])
TB,O1=build_merge(TA,A,B)
TA2,O2=build_merge(TB,B,A)
for key,t in TA.items(): S.add_clause([-t,TA2[key]])
r=S.solve(); print(m,'SAT' if r else 'UNSAT',flush=True)
if r:
    M=set(l for l in S.get_model() if l>0)
    from functools import cmp_to_key
    def word(O,items):
        def cmp(x,y):
            l=O.lt(x,y); return -1 if (l>0 and l in M) or (l<0 and -l not in M) else 1
        return sorted(items,key=cmp_to_key(cmp))
    print('A:',' '.join(f'{r}{i}' for _,r,i in word(A,cellsc)))
    print('B:',' '.join(f'{r}{i}' for _,r,i in word(B,cellsc)))
    print('TA:',sorted(k_ for k_,t in TA.items() if t in M))
    print('TB:',sorted(k_ for k_,t in TB.items() if t in M))
    import json
    oi=[('o',r,i) for r in rows for i in range(k)]; ni=[('n',r,i) for r in rows for i in range(k)]
    mk=[('m',r,i) for r in rows for i in range(k)]+[('m','s')]
    cert={'m':m,'A':[[r,i] for _,r,i in word(A,cellsc)],'B':[[r,i] for _,r,i in word(B,cellsc)],
      'TA':[list(map(list,k_)) for k_,t in TA.items() if t in M],'TB':[list(map(list,k_)) for k_,t in TB.items() if t in M],
      'M1':[list(x) for x in word(O1,oi+ni+mk)],'M2':[list(x) for x in word(O2,oi+ni+mk)]}
    json.dump(cert,open(f'cert_m{m}.json','w'))
