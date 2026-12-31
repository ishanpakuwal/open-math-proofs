exec(open('mk.py').read())
class Emit:
    def __init__(s,c,gnames_full):
        s.c=c; s.n=c.name; s.L=c.L; s.G=c.G; s.P=c.P; s.gn=c.gn; s.out=[]; s.k=0
        Lw=s.L; G=s.G; P=s.P
        s.st={'L':lambda w:[mul(g,w) for g in G if Lw[mul(g,w)]==Lw[w]+1],
              'R':lambda w:[mul(w,g) for g in G if Lw[mul(w,g)]==Lw[w]+1],
              'S':lambda w:[mul(p,w) for p in P if Lw[mul(p,w)]>Lw[w]]}
        s.dn={'L':lambda w:[mul(inv(g),w) for g in G if Lw[mul(inv(g),w)]==Lw[w]-1],
              'R':lambda w:[mul(w,inv(g)) for g in G if Lw[mul(w,inv(g))]==Lw[w]-1],
              'S':lambda w:[mul(inv(p),w) for p in P if Lw[mul(inv(p),w)]<Lw[w]]}
        s.le={'L':'leLW gens ell','R':'leRW gens ell','S':'leLS gens ell'}
        s.cache={}
    def fresh(s,p): s.k+=1; return '%s%d'%(p,s.k)
    def gname(s,g): return s.gn[s.G.index(g)]
    def step(s,o,a,b):
        if o=='L': return f"⟨{s.gname(mul(b,inv(a)))}, by decide, by decide, by decide⟩"
        if o=='R': return f"⟨{s.gname(mul(inv(a),b))}, by decide, by decide, by decide⟩"
        p=mul(b,inv(a)); return f"⟨{s.n(p)}, pal_of_mem _ (by decide), by decide, by decide⟩"
    def path(s,o,a,b):
        # BFS path in generating relation from a to b
        from collections import deque
        prev={a:None}; dq=deque([a])
        while dq:
            x=dq.popleft()
            for y in s.st[o](x):
                if y not in prev: prev[y]=x; dq.append(y)
        assert b in prev
        p=[b]
        while prev[p[-1]] is not None: p.append(prev[p[-1]])
        return p[::-1]
    def leproof(s,o,a,b):
        p=s.path(o,a,b)
        t="ReflTransGen.refl"
        for i in range(len(p)-2,-1,-1):
            t=f"(ReflTransGen.head (b := {s.n(p[i+1])}) {s.step(o,p[i],p[i+1])} {t})"
        return t
    def closure(s,x,f):
        S={x}; ch=True
        while ch:
            ch=False
            for w in list(S):
                for z in f(w):
                    if z not in S: S.add(z); ch=True
        return sorted(S,key=lambda w:s.c.Wp.index(w))
    def down(s,o,x):
        key=('d',o,x)
        if key in s.cache: return s.cache[key]
        S=s.closure(x,s.dn[o]); nm=s.fresh('dn'+o)
        lem={'L':'downL gens ell _','R':'downR gens ell _','S':'downS gens ell Pl mem_of_pal _'}[o]
        s.out.append(f"theorem {nm} {{z : G}} (h : {s.le[o]} z {s.n(x)}) : z ∈ {L(s.c,S)} :=\n  {lem} (by decide +kernel) (by decide) h")
        s.cache[key]=(nm,S); return nm,S
    def up(s,o,x):
        key=('u',o,x)
        if key in s.cache: return s.cache[key]
        S=s.closure(x,s.st[o]); nm=s.fresh('up'+o)
        lem={'L':'upL gens ell _','R':'upR gens ell _','S':'upS gens ell Pl mem_of_pal _'}[o]
        s.out.append(f"theorem {nm} {{z : G}} (h : {s.le[o]} {s.n(x)} z) : z ∈ {L(s.c,S)} :=\n  {lem} (by decide +kernel) (by decide) h")
        s.cache[key]=(nm,S); return nm,S
    def covers(s,o):
        Wp=s.c.Wp
        abv={}
        for w in sorted(Wp,key=lambda w:-s.L[w]):
            S={w}
            for y in s.st[o](w): S|=abv[y]
            abv[w]=S
        return {w:[y for y in abv[w] if y!=w and not any(z not in (w,y) and y in abv[z] for z in abv[w])] for w in Wp}
    def coverproof(s,o,a,b):
        if s.L[b]==s.L[a]+1:
            f={'L':'coverL_of_step','R':'coverR_of_step','S':'cover_of_step'}[o]
            extra=' (by decide)' if o=='S' else ''
            return f"{f} gens ell {s.step(o,a,b)}{extra}"
        assert o=='S'
        key=('jc',a,b)
        if key in s.cache: return s.cache[key]
        un,U=s.up('S',a); dn_,D=s.down('S',b); nm=s.fresh('jump')
        s.out.append(f"""theorem {nm} : IsCover (leLS gens ell) {s.n(a)} {s.n(b)} := by
  refine ⟨by decide, ReflTransGen.single {s.step('S',a,b)}, fun z h1 h2 => ?_⟩
  have key : ∀ q ∈ {L(s.c,U)}, q ∈ {L(s.c,D)} → q = {s.n(a)} ∨ q = {s.n(b)} := by decide +kernel
  exact key z ({un} h1) ({dn_} h2)""")
        s.cache[key]=nm; return nm
    def maxchains(s,o):
        cov=s.covers(o); e=s.c.e
        best={}
        def dfs(w,ch):
            if not cov[w]:
                k=len(ch)
                if k not in best: best[k]=list(ch)
                return
            for y in cov[w]: dfs(y,ch+[y])
        dfs(e,[e])
        ks=sorted(best); return best[ks[0]],best[ks[-1]]
    def chainthm(s,o,C,nm):
        t="List.IsChain.singleton _"
        for i in range(len(C)-2,-1,-1):
            t=f"List.IsChain.cons_cons ({s.coverproof(o,C[i],C[i+1])})\n      ({t})"
        m=C[-1]; un,U=s.up(o,m); assert U==[m]
        d1,D1=s.down(o,s.c.e); assert D1==[s.c.e]
        s.out.append(f"""def {nm} : List G := {L(s.c,C)}
theorem {nm}_max : IsMaxChain ({s.le[o]}) {nm} := by
  refine ⟨?_, ⟨w0, rfl, fun z h => by simpa using {d1} h⟩, ⟨{s.n(m)}, rfl, fun z h => by simpa using {un} h⟩⟩
  exact {t}""")
    def notgraded(s,o,tag):
        C1,C2=s.maxchains(o); assert len(C1)!=len(C2)
        a=f'chain{tag}{o}1'; b=f'chain{tag}{o}2'
        s.chainthm(o,C1,a); s.chainthm(o,C2,b)
        return a,b,len(C1)-1,len(C2)-1
def PLset(s,w): return frozenset(p for p in s.P if s.L[mul(p,w)]<s.L[w])
def q257(s,tag):
    Wp=s.c.Wp; seen={}
    for w in Wp:
        k=PLset(s,w)
        if k in seen: v=seen[k]; break
        seen[k]=w
    n=s.n
    s.out.append(f"""/-- **Question 2.5.7: no.** `P_L` does not determine the element. -/
theorem q257_false_{tag} : {n(v)} ≠ {n(w)} ∧ PL gens ell {n(v)} = PL gens ell {n(w)} := by
  refine ⟨by decide, Set.ext fun p => ⟨fun ⟨hp, hl⟩ => ⟨hp, ?_⟩, fun ⟨hp, hl⟩ => ⟨hp, ?_⟩⟩⟩
  · have key : ∀ q ∈ Pl, ell (q * {n(v)}) < ell {n(v)} → ell (q * {n(w)}) < ell {n(w)} := by
      decide +kernel
    exact key p (mem_of_pal p hp) hl
  · have key : ∀ q ∈ Pl, ell (q * {n(w)}) < ell {n(w)} → ell (q * {n(v)}) < ell {n(v)} := by
      decide +kernel
    exact key p (mem_of_pal p hp) hl""")
    return v,w
def q262(s,tag):
    Wp=s.c.Wp
    for v in Wp:
        for u in Wp:
            if PLset(s,v)<=PLset(s,u) and v not in s.closure(u,s.dn['R']):
                n=s.n; dn,D=s.down('R',u)
                s.out.append(f"""/-- **Question 2.6.2: no.** `P_L(v) ⊆ P_L(u)` but `v ≰_RW u`. -/
theorem q262_false_{tag} : PL gens ell {n(v)} ⊆ PL gens ell {n(u)} ∧ ¬ leRW gens ell {n(v)} {n(u)} := by
  refine ⟨fun p ⟨hp, hl⟩ => ⟨hp, ?_⟩, fun h => ?_⟩
  · have key : ∀ q ∈ Pl, ell (q * {n(v)}) < ell {n(v)} → ell (q * {n(u)}) < ell {n(u)} := by
      decide +kernel
    exact key p (mem_of_pal p hp) hl
  · have := {dn} h; revert this; decide""")
                return v,u
def q264(s,tag):
    Wp=s.c.Wp; n=s.n
    D={w:set(s.closure(w,s.dn['L'])) for w in Wp}
    for x,y in itertools.combinations(Wp,2):
        C=D[x]&D[y]; mx=[m for m in C if not any(z!=m and m in D[z] for z in C)]
        if len(mx)!=1: break
    dx,Dx=s.down('L',x); dy,Dy=s.down('L',y)
    cases=[]
    for m in Dx:
        if m not in D[y]:
            cases.append(f"  · have := {dy} hmy; revert this; decide")
        else:
            z=[z for z in C if z not in D[m]][0]
            dm,_=s.down('L',m)
            cases.append(f"  · have := {dm} (hmax {n(z)} {s.leproof('L',z,x)}\n      {s.leproof('L',z,y)}); revert this; decide")
    s.out.append(f"""/-- **Question 2.6.4: no.** The left weak order is not a meet semilattice:
`{n(x)}` and `{n(y)}` have no greatest lower bound. -/
theorem q264_false_{tag} : ¬ ∃ m, leLW gens ell m {n(x)} ∧ leLW gens ell m {n(y)} ∧
    ∀ z, leLW gens ell z {n(x)} → leLW gens ell z {n(y)} → leLW gens ell z m := by
  rintro ⟨m, hmx, hmy, hmax⟩
  have hm := {dx} hmx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with {'|'.join(['rfl']*len(Dx))}
""" + '\n'.join(cases))
    return x,y
