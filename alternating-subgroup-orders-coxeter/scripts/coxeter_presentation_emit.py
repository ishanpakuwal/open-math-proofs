import sys
from collections import deque
def perm_mul(p,q):  # (p*q)(x)=p(q(x)) as tuples
    return tuple(p[q[x]] for x in range(len(q)))
def swap(n,a,b):
    p=list(range(n)); p[a],p[b]=b,a; return tuple(p)
def emit(name, n, gens, gen_lean, M):
    N3=3
    def prod(w):
        p=tuple(range(n))
        for i in w: p=perm_mul(p,gens[i])
        return p
    # shortlex normal forms by BFS
    nf={prod([]):[]}; q=deque([[]])
    while q:
        w=q.popleft()
        for i in range(N3):
            w2=w+[i]; p=prod(w2)
            if p not in nf: nf[p]=w2; q.append(w2)
    nfs=sorted(nf.values(), key=lambda w:(len(w),w))
    idx={tuple(w):k for k,w in enumerate(nfs)}
    pidx={prod(w):k for k,w in enumerate(nfs)}
    N=len(nfs)
    def bw(i,j,m):  # alternating, length m, ending with j
        return [j if (m-1-t)%2==0 else i for t in range(m)]
    rules=[]  # (r, r', leanterm)
    for i in range(N3): rules.append(([i,i],[],f"Rd{i}"))
    for i in range(N3):
        for j in range(i+1,N3):
            m=M[i][j]; a=bw(i,j,m); b=bw(j,i,m)
            rules.append((a,b,f"B{i}{j}")); rules.append((b,a,f"(B{i}{j}).symm"))
    def nbrs(w):
        for r,r2,t in rules:
            L=len(r)
            for p in range(len(w)-L+1):
                if w[p:p+L]==r: yield w[:p]+r2+w[p+L:], (w[:p],r,r2,w[p+L:],t)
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
    L=lambda w:"["+", ".join(map(str,w))+"]"
    out=[]
    out.append(f"namespace {name}Cox\nopen Equiv\n")
    out.append(f"def MX : CoxeterMatrix (Fin 3) where\n  M := !![{M[0][0]}, {M[0][1]}, {M[0][2]}; {M[1][0]}, {M[1][1]}, {M[1][2]}; {M[2][0]}, {M[2][1]}, {M[2][2]}]\n  off_diagonal := by intro i i'; fin_cases i <;> fin_cases i' <;> simp\n")
    out.append("abbrev cs : CoxeterSystem MX MX.Group := MX.toCoxeterSystem\n")
    out.append(f"def gen : Fin 3 → Perm (Fin {n}) := {gen_lean}\n")
    out.append("""theorem liftable : MX.IsLiftable gen := by unfold CoxeterMatrix.IsLiftable; decide
noncomputable def φ : MX.Group →* Perm (Fin %d) := cs.lift ⟨gen, liftable⟩
theorem φ_word (l : List (Fin 3)) : φ (cs.wordProd l) = (l.map gen).prod := by
  induction l with
  | nil => simp [CoxeterSystem.wordProd]
  | cons i l ih => rw [cs.wordProd_cons, map_mul, ih, φ, cs.lift_apply_simple]; rfl
theorem st (x r r' y : List (Fin 3)) (h : cs.wordProd r = cs.wordProd r') :
    cs.wordProd (x ++ r ++ y) = cs.wordProd (x ++ r' ++ y) := by
  simp only [cs.wordProd_append, h]
theorem Rd (i : Fin 3) : cs.wordProd [i, i] = cs.wordProd [] := by
  simp only [CoxeterSystem.wordProd, List.map, List.prod_cons, List.prod_nil, mul_one]
  exact cs.simple_mul_simple_self i
theorem Rd0 : cs.wordProd [0, 0] = cs.wordProd [] := Rd 0
theorem Rd1 : cs.wordProd [1, 1] = cs.wordProd [] := Rd 1
theorem Rd2 : cs.wordProd [2, 2] = cs.wordProd [] := Rd 2
""" % n)
    for i in range(N3):
        for j in range(i+1,N3):
            m=M[i][j]
            out.append(f"theorem B{i}{j} : cs.wordProd {L(bw(i,j,m))} = cs.wordProd {L(bw(j,i,m))} := by\n  have h := cs.wordProd_braidWord_eq {i} {j}\n  rwa [show CoxeterSystem.braidWord MX {i} {j} = {L(bw(i,j,m))} by decide,\n    show CoxeterSystem.braidWord MX {j} {i} = {L(bw(j,i,m))} by decide] at h\n")
    out.append("def nfs : List (List (Fin 3)) := ["+", ".join(L(w) for w in nfs)+"]\n")
    T=[[pidx[prod([i]+w)] for w in nfs] for i in range(N3)]
    out.append("def tbl : List (List ℕ) := ["+", ".join(L(r) for r in T)+"]\n")
    out.append("def T (i : Fin 3) (k : ℕ) : ℕ := (tbl.getD i.val []).getD k 0\n")
    out.append(f"theorem Tlt : ∀ i : Fin 3, ∀ k, k < {N} → T i k < {N} := by decide\n")
    names=[]
    for i in range(N3):
        for k,w in enumerate(nfs):
            src=[i]+w; dst=nfs[T[i][k]]
            nm=f"c{i}_{k}"; names.append(nm)
            s=f"theorem {nm} : cs.wordProd ({i} :: nfs.getD {k} []) = cs.wordProd (nfs.getD (T {i} {k}) []) := by\n  show cs.wordProd {L(src)} = cs.wordProd {L(dst)}\n"
            steps=path(src,dst)
            if not steps: s+="  rfl\n"
            else:
                cur=src; s+="  calc cs.wordProd "+L(src)
                first=True
                for w2,(x,r,r2,y,t) in steps:
                    s+=("" if first else "\n    _") + f" = cs.wordProd {L(list(w2))} := st {L(x)} {L(r)} {L(r2)} {L(y)} {t}"
                    first=False
                s+="\n"
            out.append(s)
    out.append(f"theorem cl (i : Fin 3) (k : ℕ) (hk : k < {N}) :\n    cs.wordProd (i :: nfs.getD k []) = cs.wordProd (nfs.getD (T i k) []) := by\n  fin_cases i <;> interval_cases k\n  exacts [{', '.join(names)}]\n")
    out.append(f"""theorem all_nf (w : MX.Group) : ∃ k < {N}, w = cs.wordProd (nfs.getD k []) := by
  obtain ⟨l, rfl⟩ := cs.wordProd_surjective w
  induction l with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons i l ih =>
    obtain ⟨k, hk, h⟩ := ih
    exact ⟨T i k, Tlt i k hk, by rw [cs.wordProd_cons, h, ← cs.wordProd_cons, cl i k hk]⟩
theorem distinct : ∀ k < {N}, ∀ k' < {N},
    ((nfs.getD k []).map gen).prod = ((nfs.getD k' []).map gen).prod → k = k' := by decide +kernel
theorem φ_inj : Function.Injective φ := by
  intro a b h
  obtain ⟨k, hk, rfl⟩ := all_nf a
  obtain ⟨k', hk', rfl⟩ := all_nf b
  rw [φ_word, φ_word] at h
  rw [distinct k hk k' hk' h]
theorem card_group : Nat.card MX.Group = {N} := by
  have hb : Function.Bijective (fun k : Fin {N} => cs.wordProd (nfs.getD k.val [])) := by
    refine ⟨fun a b h => ?_, fun w => ?_⟩
    · have h2 := congrArg φ h
      simp only [φ_word] at h2
      exact Fin.ext (distinct a.val a.isLt b.val b.isLt h2)
    · obtain ⟨k, hk, rfl⟩ := all_nf w
      exact ⟨⟨k, hk⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective _ hb, Nat.card_eq_fintype_card, Fintype.card_fin]
""")
    return "\n".join(out), N
if __name__=="__main__":
    n4=4
    A,NA=emit("A3",4,[swap(4,0,1),swap(4,1,2),swap(4,2,3)],"![A3.s1, A3.s2, A3.s3]",[[1,3,2],[3,1,3],[2,3,1]])
    def sw2(n,a,b,c,d): return perm_mul(swap(n,a,b),swap(n,c,d))
    B,NB=emit("B3",6,[swap(6,0,3),sw2(6,0,1,3,4),sw2(6,1,2,4,5)],"![B3.t0, B3.t1, B3.t2]",[[1,4,2],[4,1,3],[2,3,1]])
    print(NA,NB,file=sys.stderr)
    open("A.lean","w").write(A); open("B.lean","w").write(B)
