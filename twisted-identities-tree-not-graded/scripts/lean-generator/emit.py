import sys
from collections import deque
from data import *
F=["a%d%d"%(i,j) for i in range(4) for j in range(4)]
def qlit(m): return "(Q.mk "+" ".join(("("+str(m[i][j])+")") if m[i][j]<0 else str(m[i][j]) for i in range(4) for j in range(4))+")"
def L(w): return "["+", ".join(map(str,w))+"]"
head=open('head.lean').read()
# Q.mul
terms=[]
for i in range(4):
    for j in range(4):
        terms.append(" + ".join(f"x.a{i}{k} * y.a{k}{j}" for k in range(4)))
qmul="def Q.mul (x y : Q) : Q :=\n  ⟨"+",\n   ".join(terms)+"⟩"
head=head.replace("QMULDEF",qmul)
head=head.replace("GENDEF","def gen : Fin 4 → Q := !["+", ".join(qlit(S[i]) for i in range(4))+"]")
def d(a,c): return f"(q.a{a}{c} - 1)" if a==c else f"q.a{a}{c}"
pairs=[(a,b) for a in range(4) for b in range(a+1,4)]
mins=[f"{d(a,c)} * {d(b,e)} - {d(a,e)} * {d(b,c)} = 0" for (a,b) in pairs for (c,e) in pairs]
head=head.replace("MINORSDEF","/-- All 2×2 minors of `q - 1` vanish. -/\ndef MinorsOK (q : Q) : Prop :=\n  "+" ∧\n  ".join(mins)+"\ninstance (q : Q) : Decidable (MinorsOK q) := by unfold MinorsOK; infer_instance")
rows=[[S[i][i][j]-(1 if i==j else 0) for j in range(4)] for i in range(4)]
head=head.replace("ROWV","!["+", ".join("!["+", ".join(map(str,r))+"]" for r in rows)+"]")
pr=[]
for a in range(4):
    for c in range(4):
        lhs=f"q.a{a}{c} - 1" if a==c else f"q.a{a}{c}"
        pr.append(f"  have h{a}{c} : {lhs} = x {a} * y {c} := by have := e {a} {c}; simpa [toMat] using this")
pr.append("  unfold MinorsOK")
pr.append("  rw ["+", ".join(f"h{a}{c}" for a in range(4) for c in range(4))+"]")
pr.append("  refine ⟨"+", ".join(["?_"]*36)+"⟩ <;> ring")
head=head.replace("  MINORSPROOF","\n".join(pr))
out=[head]
# ---- data
out.append("""
/-! ## The ball of radius 12: normal forms, matrices, successor table (a balanced tree) -/

structure Ent where
  word : List (Fin 4)
  mat : Q
  inv : Q
  sc : List ℕ

inductive BT
  | lf (e : Ent)
  | nd (m : ℕ) (l r : BT)

def BT.get : BT → ℕ → Ent
  | lf e, _ => e
  | nd m l r, k => if k < m then l.get k else r.get k
""")
def sc(k): return L([succ[i][k] for i in range(4)]) if k<N11 else "[]"
ents=[f"(BT.lf (Ent.mk {L(nfs[k])} {qlit(mats[k])} {qlit(inv(k))} {sc(k)}))" for k in range(N)]
def btree(a,b,leaf):
    if b==a+1: return leaf(a)
    m=(a+b)//2
    return f"(BT.nd {m} {btree(a,m,leaf)} {btree(m,b,leaf)})"
CH=32
nch=(N+CH-1)//CH
for c in range(nch):
    lo=c*CH; hi=min(N,(c+1)*CH)
    out.append(f"def ch{c} : BT :=\n  "+btree(lo,hi,lambda k: ents[k]))
bounds=[c*CH for c in range(nch)]+[N]
def ctree(a,b):
    if b==a+1: return f"ch{a}"
    m=(a+b)//2
    return f"(BT.nd {bounds[m]} {ctree(a,m)} {ctree(m,b)})"
out.append("def tabT : BT := "+ctree(0,nch)+"\n")
out.append(f"""def ent (k : ℕ) : Ent := tabT.get k
def nf (k : ℕ) : List (Fin 4) := (ent k).word
def lev (k : ℕ) : ℕ := (nf k).length
def matT (k : ℕ) : Q := (ent k).mat
def invT (k : ℕ) : Q := (ent k).inv
def succ (i : Fin 4) (k : ℕ) : ℕ := (ent k).sc.getD i.val 0

theorem mat_ok : ∀ k < {N}, matT k = ((nf k).map gen).prod := by decide +kernel
theorem ρ_nf (k : ℕ) (hk : k < {N}) : ρ (π (nf k)) = matT k := by
  rw [ρ_word]; exact (mat_ok k hk).symm
theorem tab_ok : ∀ k < {N11}, ∀ i : Fin 4, succ i k < {N} ∧ lev (succ i k) ≤ lev k + 1 := by
  decide +kernel
theorem lev_lt : ∀ k < {N}, lev k ≤ 11 → k < {N11} := by decide +kernel
theorem lev_le : ∀ k < {N}, lev k ≤ 12 := by decide +kernel

/-! ## Braid moves in `W` -/

theorem st (x r r' y : List (Fin 4)) (h : π r = π r') : π (x ++ r ++ y) = π (x ++ r' ++ y) := by
  simp only [cs.wordProd_append, h]
theorem Rd (i : Fin 4) : π [i, i] = π [] := by
  simp only [CoxeterSystem.wordProd, List.map, List.prod_cons, List.prod_nil, mul_one]
  exact cs.simple_mul_simple_self i
theorem Rd0 : π [0, 0] = π [] := Rd 0
theorem Rd1 : π [1, 1] = π [] := Rd 1
theorem Rd2 : π [2, 2] = π [] := Rd 2
theorem Rd3 : π [3, 3] = π [] := Rd 3
""")
M=[[1,4,2,2],[4,1,3,2],[2,3,1,4],[2,2,4,1]]
def bw(i,j,m): return [j if (m-1-t)%2==0 else i for t in range(m)]
rules=[([i,i],[],f"Rd{i}") for i in range(4)]
for i in range(4):
    for j in range(i+1,4):
        m=M[i][j]
        out.append(f"theorem B{i}{j} : π {L(bw(i,j,m))} = π {L(bw(j,i,m))} := by\n  have h := cs.wordProd_braidWord_eq {i} {j}\n  rwa [show CoxeterSystem.braidWord MX {i} {j} = {L(bw(i,j,m))} by decide,\n    show CoxeterSystem.braidWord MX {j} {i} = {L(bw(j,i,m))} by decide] at h\n")
        rules.append((bw(i,j,m),bw(j,i,m),f"B{i}{j}")); rules.append((bw(j,i,m),bw(i,j,m),f"B{i}{j}.symm"))
def nbrs(w):
    for r,r2,t in rules:
        Lr=len(r)
        for p in range(len(w)-Lr+1):
            if w[p:p+Lr]==r: yield w[:p]+r2+w[p+Lr:], (w[:p],r,r2,w[p+Lr:],t)
def path(src,dst):
    src=tuple(src); dst=tuple(dst); prev={src:None}; q=deque([src])
    while q:
        w=q.popleft()
        if w==dst: break
        for w2,info in nbrs(list(w)):
            w2=tuple(w2)
            if w2 not in prev and len(w2)<=len(src): prev[w2]=(w,info); q.append(w2)
    steps=[]; w=dst
    while prev[w] is not None: steps.append((w,prev[w][1])); w=prev[w][0]
    return steps[::-1]
out.append("""
/-! ## Every element of length ≤ 12 is the product of its normal form -/

def Qc (k : ℕ) : Prop := ∀ i : Fin 4, π (i :: nf k) = π (nf (succ i k))
theorem rsplit {P : ℕ → Prop} {a m b : ℕ} (h1 : ∀ k, a ≤ k → k < m → P k)
    (h2 : ∀ k, m ≤ k → k < b → P k) : ∀ k, a ≤ k → k < b → P k :=
  fun k ha hb => if h : k < m then h1 k ha h else h2 k (by omega) hb
theorem rone {P : ℕ → Prop} {a : ℕ} (h : P a) : ∀ k, a ≤ k → k < a + 1 → P k := fun k ha hb => by
  obtain rfl : k = a := by omega
  exact h
""")
nsteps=0
for k in range(N11):
    s=f"theorem cl{k} : Qc {k} := by\n  intro i; fin_cases i\n"
    for i in range(4):
        src=[i]+nfs[k]; dst=nfs[succ[i][k]]
        s+=f"  · show π {L(src)} = π {L(dst)}\n"
        steps=path(src,dst); nsteps+=len(steps)
        if not steps: s+="    rfl\n"
        else:
            terms=[f"(st {L(x)} {L(r)} {L(r2)} {L(y)} {t})" for w2,(x,r,r2,y,t) in steps]
            t=terms[-1]
            for tt in terms[-2::-1]: t=f"{tt}.trans\n      {t}" if False else f"(Eq.trans {tt} {t})"
            s+=f"    exact {t}\n"
    out.append(s)
print("braid steps",nsteps,file=sys.stderr)
def tree(a,b):
    if b==a+1: return f"(rone (P := Qc) (a := {a}) cl{a})"
    m=(a+b)//2
    return f"(rsplit (m := {m})\n    {tree(a,m)}\n    {tree(m,b)})"
out.append(f"theorem allcl : ∀ k, 0 ≤ k → k < {N11} → Qc k :=\n  {tree(0,N11)}\n")
out.append(open('mid.lean').read().replace("NN11",str(N11)).replace("NN",str(N)))
# ---- chains
def walk_ok(w):
    k=0
    for a in reversed(w):
        if lev[k]>11: return None
        k=succ[a][k]
    return k
chS=[[],[0,3],[0,1,2,3],[0,1,0,3,2,3],[0,1,0,1,2,3,2,3],[1,0,1,2,3,2,1,0,1,2,3,2]]
chL=[[],[0,3],[0,1,2,3],[0,1,0,3,2,3],[0,1,0,2,1,3,2,3],[0,1,2,3,2,1,0,1,2,3],[1,0,1,2,3,2,1,0,1,2,3,2]]
iS=[idx[wmat(w)] for w in chS]; iL=[idx[wmat(w)] for w in chL]
# witnesses
wit={}
seen={I4:[]}; q=deque([[]])
need=set(iS+iL)
while q and need-set(wit):
    w=q.popleft()
    word=[FL[a] for a in reversed(w)]+w
    k=walk_ok(word)
    if k is not None and k in need and k not in wit: wit[k]=w
    if len(w)<7:
        for a in range(4): q.append(w+[a])
assert need<=set(wit), (need, wit)
for k in sorted(need):
    w=wit[k]
    out.append(f"theorem tw{k} : TwId (π (nf {k})) := twid_of {k} {L(w)} (by decide) (by decide)")
# deletion paths
def dels(ka,kb):
    # find sequence of indices from kb down to ka by single deletions
    if ka==kb: return []
    for j in range(len(nfs[kb])):
        w=nfs[kb][:j]+nfs[kb][j+1:]
        k=walk_ok(w)
        if k is None or lev[k]!=lev[kb]-1: continue
        if lev[k]<lev[ka]: continue
        # check ka below k? recursive
        r=dels(ka,k) if lev[k]>lev[ka] else ([] if k==ka else None)
        if r is not None: return [(kb,j,k)]+r
    return None
def bru_term(ka,kb):
    ds=dels(ka,kb); assert ds is not None
    ds=ds[::-1]  # from bottom
    t="Relation.ReflTransGen.refl"
    for (b,j,a) in ds:
        t=f"(Relation.ReflTransGen.tail {t} (brc_del {b} {j} {a} (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))"
    return t
needL=set()
covs=[]
for ch in (iS,iL):
    for a,b in zip(ch,ch[1:]):
        if (a,b) in covs: continue
        covs.append((a,b))
for (a,b) in covs:
    out.append(f"theorem br{a}_{b} : bru (π (nf {a})) (π (nf {b})) :=\n  {bru_term(a,b)}")
u=iS[4]; v=iS[5]
for (a,b) in covs:
    if (a,b)==(u,v): continue
    assert lev[b]==lev[a]+2
    out.append(f"theorem cov{a}_{b} : CovI (π (nf {a})) (π (nf {b})) :=\n  cov2 {a} {b} (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) tw{a} tw{b} br{a}_{b}")
# jump
U=upclosure(u,10)
C=[k for k in U if lev[k]==10 and twinv(mats[k])]
out.append(f"def SU : List ℕ := {L(U)}")
for k in C:
    out.append(f"def SU{k} : List ℕ := {L(upclosure(k,12))}")
cases="\n".join(f"""  · have hUp : ∀ k' ∈ SU{k}, k' < {N} ∧ matT k' ≠ matT {v} := by decide +kernel
    obtain ⟨k', hk', hv⟩ := ucl SU{k} 12 le_rfl (by decide +kernel) (by decide +kernel) ⟨{k}, by decide, rfl⟩ h2 (by rw [ev]; decide)
    exact (hUp k' hk').2 (by rw [← ρ_nf k' (hUp k' hk').1, ← hv, ρ_nf {v} (by decide)])""" for k in C)
out.append(f"""theorem cov{u}_{v} : CovI (π (nf {u})) (π (nf {v})) := by
  have eu := len_exact {u} (by decide) (by decide +kernel)
  have ev := len_exact {v} (by decide) (by decide +kernel)
  refine ⟨tw{u}, tw{v}, fun h => by rw [h] at eu; rw [eu] at ev; exact absurd ev (by decide), br{u}_{v}, fun c tc h1 h2 => ?_⟩
  rcases bru_mono h1 with h | h
  · left; exact h.symm
  rcases bru_mono h2 with h' | h'
  · right; exact h'
  exfalso
  have pc := twid_even tc
  have lu : lev {u} = 8 := by decide
  have lv : lev {v} = 12 := by decide
  have hc10 : ℓ c = 10 := by omega
  have hSU : ∀ k ∈ SU, k < {N} ∧ Lmin k := by decide +kernel
  have hCd : ∀ k ∈ SU, lev k = 10 → Pm * matT k * Pm * matT k = 1 → {" ∨ ".join(f"k = {k}" for k in C)} := by
    decide +kernel
  obtain ⟨k, hkU, rfl⟩ := ucl SU 10 (by decide) (by decide +kernel) (by decide +kernel) ⟨{u}, by decide, rfl⟩ h1 (by omega)
  have hlk : lev k = 10 := by
    rw [← len_exact k (hSU k hkU).1 (hSU k hkU).2]; exact hc10
  have htw := twid_twinv tc
  rw [ρ_nf k (hSU k hkU).1] at htw
  rcases hCd k hkU hlk htw with {" | ".join(["rfl"]*len(C))}
{cases}
""")
def chain_term(ch):
    t="(List.IsChain.singleton _)"
    for a,b in list(zip(ch,ch[1:]))[::-1]:
        t=f"(List.IsChain.cons_cons cov{a}_{b} {t})"
    return t
out.append(f"""def chainShort : List W := [{", ".join(f"π (nf {k})" for k in iS)}]
def chainLong : List W := [{", ".join(f"π (nf {k})" for k in iL)}]
theorem chainShort_max : MaxChainI 1 (π (nf {v})) chainShort :=
  ⟨rfl, rfl, {chain_term(iS)}⟩
theorem chainLong_max : MaxChainI 1 (π (nf {v})) chainLong :=
  ⟨rfl, rfl, {chain_term(iL)}⟩

/-- The element `v = s₁s₀s₁s₂s₃s₂s₁s₀s₁s₂s₃s₂`, of length 12. -/
theorem v_eq : π (nf {v}) = π {L(chS[-1])} := by
  rw [walk_spec {L(chS[-1])} (by decide), show walk {L(chS[-1])} = {v} by decide]
theorem v_len : ℓ (π (nf {v})) = 12 := len_exact {v} (by decide) (by decide +kernel)
theorem v_twid : TwId (π (nf {v})) := tw{v}

/-- **Answer to Hultman's Question 6.2.** For `W` of type `C̃₃` (a tree) and `θ` the diagram flip,
the interval `[e, v]` of `Br(ι(θ))` has maximal chains with 5 and with 6 steps. -/
theorem two_chain_lengths : MaxChainI 1 (π (nf {v})) chainShort ∧ MaxChainI 1 (π (nf {v})) chainLong ∧
    chainShort.length = 6 ∧ chainLong.length = 7 :=
  ⟨chainShort_max, chainLong_max, rfl, rfl⟩

theorem not_graded : ¬ Graded := fun h => by
  have := h _ _ _ _ chainShort_max chainLong_max
  simp [chainShort, chainLong] at this

end Hult

#print axioms Hult.not_graded
#print axioms Hult.two_chain_lengths
#print axioms Hult.v_eq
""")
open('Hultman.lean','w').write("\n".join(out))
print("U",len(U),"C",C, "chains",iS,iL,file=sys.stderr)
