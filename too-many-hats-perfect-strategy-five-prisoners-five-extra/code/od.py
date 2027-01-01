import itertools,sys,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
import os
N,V=int(os.environ.get("N",5)),int(os.environ.get("V",10))
def closure(gens):
    idg=(tuple(range(V)),tuple(range(N)))
    G={idg};fr=[idg]
    while fr:
        nf=[]
        for g in fr:
            for h in gens:
                s=tuple(h[0][g[0][x]] for x in range(V)); t=tuple(h[1][g[1][i]] for i in range(N))
                if (s,t) not in G: G.add((s,t)); nf.append((s,t))
        fr=nf
    return list(G)
def act(g,v):
    s,t=g; w=[None]*N
    for i in range(N): w[t[i]]=s[v[i]]
    return tuple(w)
def run(gens,name,tl=600):
    G=closure(gens); print(name,'|G|=',len(G),flush=True)
    verts=list(itertools.permutations(range(V),N))
    orb={};reps=[]
    for v in verts:
        if v in orb: continue
        k=len(reps);reps.append(v)
        for g in G: orb[act(g,v)]=k
    # lines: position p, rest fixed
    seen=set();cl=[]
    for v in verts:
        for p in range(N):
            key=(p,v[:p]+v[p+1:])
            if key in seen: continue
            # orbit of line
            rest=set(range(V))-set(v[:p]+v[p+1:])
            L=[v[:p]+(x,)+v[p+1:] for x in rest]
            for g in G:
                Lg=[act(g,u) for u in L]
                # find p' : position where they differ
                a,b=Lg[0],Lg[1]; q=[i for i in range(N) if a[i]!=b[i]][0]
                seen.add((q,a[:q]+a[q+1:]))
            cl.append([orb[u] for u in L])
    print('orbits',len(reps),'line orbits',len(cl),flush=True)
    s=Cadical153(); top=len(reps)
    for c in cl:
        lits=[k+1 for k in c]
        from collections import Counter
        cnt=Counter(lits)
        for l,m in cnt.items():
            if m>1: s.add_clause([-l])
        u=list(cnt)
        enc=CardEnc.equals(lits=u,bound=1,top_id=top,encoding=EncType.pairwise)
        for cc in enc.clauses: s.add_clause(cc)
    t=time.time(); r=s.solve(); print(name,'SAT' if r else 'UNSAT',round(time.time()-t,1),flush=True)
    if r:
        m=set(x for x in s.get_model() if x>0)
        X=[v for v in verts if orb[v]+1 in m]; print('size',len(X))
        open('sol_'+name+'.txt','w').write('\n'.join(''.join(map(str,v)) for v in X))
    return r
idP=tuple(range(N)); idS=tuple(range(V))
def cyc(*cs,n=V):
    p=list(range(n))
    for c in cs:
        for i in range(len(c)): p[c[i]]=c[(i+1)%len(c)]
    return tuple(p)
if __name__=='__main__':
    which=sys.argv[1]
    if which=='z5':  # positions 5-cycle with symbols two 5-cycles
        run([(cyc((0,1,2,3,4),(5,6,7,8,9)),cyc((0,1,2,3,4),n=N))],which)
    if which=='z10': run([(cyc(tuple(range(10))),idP)],which)
    if which=='z5z5':
        run([(cyc((0,1,2,3,4),(5,6,7,8,9)),cyc((0,1,2,3,4),n=N)),(cyc((0,1,2,3,4)),idP)],which)
    if which=='agl9':
        # F9 elements a+bi -> index 3a+b, infinity=9
        def ix(a,b): return 3*(a%3)+(b%3)
        def mul(x,y): a,b=divmod(x,3);c,d=divmod(y,3); return ix(a*c-b*d,a*d+b*c)
        add=lambda x,y: ix(x//3+y//3,x%3+y%3)
        t=tuple([add(x,1) for x in range(9)]+[9]); t2=tuple([add(x,ix(0,1)) for x in range(9)]+[9])
        m=tuple([mul(x,ix(1,1)) for x in range(9)]+[9])
        run([(t,idP),(t2,idP),(m,idP)],which)
    if which=='psl29':
        def ix(a,b): return 3*(a%3)+(b%3)
        def mul(x,y): a,b=divmod(x,3);c,d=divmod(y,3); return ix(a*c-b*d,a*d+b*c)
        add=lambda x,y: ix(x//3+y//3,x%3+y%3)
        inv={x:y for x in range(1,9) for y in range(1,9) if mul(x,y)==ix(1,0)}
        neg=lambda x: ix(-(x//3),-(x%3))
        t=tuple([add(x,1) for x in range(9)]+[9]); m=tuple([mul(x,ix(0,1)**0 and mul(ix(1,1),ix(1,1))) for x in range(9)]+[9])
        r=tuple([9 if x==0 else neg(inv[x]) for x in range(9)]+[0])
        run([(t,idP),(m,idP),(r,idP)],which)
    if which=='test':
        run([(idS,cyc((0,1),n=N)),(idS,cyc(tuple(range(N-1)),n=N))],which)
    if which=='triv': run([(idS,idP)],which)
    if which=='s3pos': run([(idS,cyc((0,1),n=N)),(idS,cyc((0,1,2),n=N))],which)
    if which=='z2pos_z5': run([(idS,cyc((0,1),n=N)),(cyc((0,1,2,3,4),(5,6,7,8,9)),idP)],which)
    if which=='z9': run([(cyc(tuple(range(9))),idP)],which)
    if which=='z3z3': run([(cyc((0,1,2),(3,4,5),(6,7,8)),idP),(cyc((0,3,6),(1,4,7),(2,5,8)),idP)],which)
    if which=='z5pos': run([(cyc((0,1,2,3,4),(5,6,7,8,9)),cyc((0,1,2,3,4),n=N))],which)
    if which=='d5pos': run([(cyc((0,1,2,3,4),(5,6,7,8,9)),cyc((0,1,2,3,4),n=N)),(cyc((1,4),(2,3),(6,9),(7,8)),cyc((1,4),(2,3),n=N))],which)
