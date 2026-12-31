/-
  LexBFS⁺ sweeps on trees reach a 2-cycle by the third sweep.

  AI-assisted proof (Claude).

  For every tree on {0,…,n-1} (given by an edge list E, as a Mathlib `SimpleGraph.IsTree`)
  and every starting ordering σ₀, the sequence σ_{i+1} = LexBFS⁺(σ_i) satisfies σ₅ = σ₃
  (`CocompLex.tree_lexBFSplus`). The index 3 is sharp: on a 6-vertex tree, σ₄ ≠ σ₂
  (`CocompLex.sharp_tree_counterexample`).

  Part 1: LexBFS⁺ as an executable algorithm `lexPlus` (same code as in our LexCycle
  cocomparability files) and the converse certificate: its output satisfies the
  stamp-free criterion `CritL`, and `CritL` determines the output (`critL_unique`).
  Part 2: an abstract tree metric `TM` (closer-neighbour function `nh`, triangle
  inequality, median, double sweep).
  Part 3: structure of a LexBFS⁺ output on a tree (`Out`): parents come first, prefixes
  are closed, sibling order follows the previous sweep, depth is monotone, and the last
  vertex lemma; then `Out.five_three`: five consecutive sweeps give σ₅ = σ₃.
  Part 4: the path metric of a Mathlib tree is a `TM`, the main theorem, and the example.
-/

import Mathlib

namespace CocompLex

/-- Lexicographic "strictly greater" on labels. -/
def lexGt : List ℕ → List ℕ → Bool
  | [], _ => false
  | _ :: _, [] => true
  | a :: as, b :: bs => if a = b then lexGt as bs else decide (b < a)

section Alg
variable (E : List (ℕ × ℕ))

def adj (u v : ℕ) : Bool := E.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

/-- Pick, among `rem`, a vertex of largest label, ties broken by latest position in `σ`. -/
def pick (σ : List ℕ) (lab : ℕ → List ℕ) : List ℕ → Option ℕ
  | [] => none
  | v :: vs =>
    match pick σ lab vs with
    | none => some v
    | some u =>
      if lexGt (lab v) (lab u) then some v
      else if lexGt (lab u) (lab v) then some u
      else if σ.idxOf u < σ.idxOf v then some v else some u

def relabel (v : ℕ) (rem : List ℕ) (lab : ℕ → List ℕ) (k : ℕ) : ℕ → List ℕ :=
  fun u => if adj E v u && rem.contains u && u != v then lab u ++ [k] else lab u

/-- LexBFS⁺ run with `fuel` steps. -/
def run (σ : List ℕ) : ℕ → List ℕ → (ℕ → List ℕ) → List ℕ → List ℕ
  | 0, _, _, acc => acc.reverse
  | k + 1, rem, lab, acc =>
    match pick σ lab rem with
    | none => acc.reverse
    | some v => run σ k (rem.erase v) (relabel E v rem lab (k + 1)) (v :: acc)

def lexPlus (n : ℕ) (σ : List ℕ) : List ℕ := run E σ n (List.range n) (fun _ => []) []

end Alg

/-! ## Generic certificate for LexBFS⁺ -/

section Gen
variable (E : List (ℕ × ℕ))

/-- Stamps of visited neighbours of `u`: the `i`-th visited vertex carries stamp `s - i`. -/
def labAux : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | d :: V, s, u => (if adj E d u then [s] else []) ++ labAux V (s - 1) u

lemma labAux_le : ∀ (V : List ℕ) (s u x : ℕ), x ∈ labAux E V s u → x ≤ s
  | [], _, _, _, h => by simp [labAux] at h
  | d :: V, s, u, x, h => by
    simp only [labAux, List.mem_append] at h
    rcases h with h | h
    · split_ifs at h <;> simp_all
    · have := labAux_le V (s - 1) u x h; omega

lemma labAux_append : ∀ (V : List ℕ) (s v u : ℕ), V.length ≤ s →
    labAux E (V ++ [v]) s u = labAux E V s u ++ (if adj E v u then [s - V.length] else [])
  | [], s, v, u, _ => by simp [labAux]
  | d :: V, s, v, u, h => by
    simp only [List.cons_append, labAux, List.append_assoc]
    rw [labAux_append V (s - 1) v u (by simp at h; omega)]
    simp only [List.length_cons] at h ⊢
    rw [show s - 1 - V.length = s - (V.length + 1) by omega]

lemma lexGt_self : ∀ l : List ℕ, lexGt l l = false
  | [] => rfl
  | a :: as => by simp [lexGt, lexGt_self as]

lemma lexGt_asymm : ∀ l m : List ℕ, lexGt l m = true → lexGt m l = false
  | [], _, h => by simp [lexGt] at h
  | _ :: _, [], _ => rfl
  | a :: as, b :: bs, h => by
    by_cases hab : a = b
    · subst hab; simp only [lexGt, if_true] at h ⊢; exact lexGt_asymm as bs h
    · simp only [lexGt, if_neg hab, if_neg (Ne.symm hab), decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
      omega

/-- the first separating vertex -/
def sepF (V : List ℕ) (a b : ℕ) : Option ℕ := V.find? (fun d => adj E d a != adj E d b)

lemma lexGt_nil_left (l : List ℕ) : lexGt [] l = false := by cases l <;> rfl

lemma lexGt_head_big (s : ℕ) (l m : List ℕ) (hm : ∀ x ∈ m, x < s) : lexGt (s :: l) m = true := by
  cases m with
  | nil => rfl
  | cons c cs =>
    have := hm c (by simp)
    simp only [lexGt, decide_eq_true_eq]
    rw [if_neg (by omega)]; exact decide_eq_true this

lemma lab_cmp : ∀ (V : List ℕ) (s a b : ℕ), V.length ≤ s →
    (lexGt (labAux E V s a) (labAux E V s b) = true ↔ ∃ d, sepF E V a b = some d ∧ adj E d a = true)
    ∧ (labAux E V s a = labAux E V s b ↔ sepF E V a b = none)
  | [], s, a, b, _ => by simp [labAux, sepF, lexGt]
  | d :: V, s, a, b, h => by
    have ih := lab_cmp V (s - 1) a b (by simp at h; omega)
    have hs : 1 ≤ s := by simp at h; omega
    have lea : ∀ x ∈ labAux E V (s - 1) a, x < s := fun x hx => by
      have := labAux_le E V (s - 1) a x hx; omega
    have leb : ∀ x ∈ labAux E V (s - 1) b, x < s := fun x hx => by
      have := labAux_le E V (s - 1) b x hx; omega
    unfold sepF at ih ⊢
    simp only [labAux, List.find?_cons]
    cases ha : adj E d a <;> cases hb : adj E d b <;>
      simp only [Bool.false_eq_true, if_false, if_true, List.nil_append, List.singleton_append,
        bne_self_eq_false, Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true]
    · exact ih
    · refine ⟨⟨fun hg => ?_, ?_⟩, ⟨fun heq => ?_, ?_⟩⟩
      · have := lexGt_asymm _ _ (lexGt_head_big s (labAux E V (s - 1) b) (labAux E V (s - 1) a) lea); rw [this] at hg; simp at hg
      · rintro ⟨e, he, he2⟩; simp at he; subst he; rw [ha] at he2; simp at he2
      · have := lea s (by rw [heq]; simp); omega
      · simp
    · refine ⟨⟨fun _ => ⟨d, by simp, ha⟩, fun _ => lexGt_head_big s (labAux E V (s - 1) a) (labAux E V (s - 1) b) leb⟩, ⟨fun heq => ?_, ?_⟩⟩
      · have := leb s (by rw [← heq]; simp); omega
      · simp
    · simp only [lexGt, if_true, List.cons.injEq, true_and]
      exact ih

/-- `a` beats `b` for the algorithm (larger label, or equal label and later in `σ`). -/
def Beat (σ : List ℕ) (lab : ℕ → List ℕ) (a b : ℕ) : Prop :=
  lexGt (lab a) (lab b) = true ∨ (lab a = lab b ∧ σ.idxOf b < σ.idxOf a)

lemma pick_mem (σ : List ℕ) (lab : ℕ → List ℕ) :
    ∀ (l : List ℕ) (u : ℕ), pick σ lab l = some u → u ∈ l
  | [], u, h => by simp [pick] at h
  | v :: vs, u, h => by
    simp only [pick] at h
    rcases hp : pick σ lab vs with _ | w
    · rw [hp] at h; simp at h; simp [h]
    · rw [hp] at h
      have := pick_mem σ lab vs w hp
      simp only at h
      split_ifs at h <;> simp at h <;> subst h <;> simp [this]

lemma pick_none (σ : List ℕ) (lab : ℕ → List ℕ) :
    ∀ (l : List ℕ), l ≠ [] → pick σ lab l ≠ none
  | [], h => absurd rfl h
  | v :: vs, _ => by
    simp only [pick]
    rcases pick σ lab vs with _ | w
    · simp
    · simp only; split_ifs <;> simp

lemma pick_eq (σ : List ℕ) (lab : ℕ → List ℕ) :
    ∀ (l : List ℕ) (m : ℕ), l.Nodup → m ∈ l → (∀ u ∈ l, u ≠ m → Beat σ lab m u) →
      pick σ lab l = some m
  | [], m, _, hm, _ => by simp at hm
  | v :: vs, m, hnd, hm, hb => by
    simp only [pick]
    have hnd' := (List.nodup_cons.mp hnd)
    rcases List.mem_cons.mp hm with rfl | hmv
    · rcases hp : pick σ lab vs with _ | w
      · simp
      · have hw := pick_mem σ lab vs w hp
        have hwm : w ≠ m := fun h => hnd'.1 (h ▸ hw)
        rcases hb w (by simp [hw]) hwm with h | ⟨he, hi⟩
        · simp [h]
        · simp [he, lexGt_self, hi]
    · have hvm : v ≠ m := fun h => hnd'.1 (h ▸ hmv)
      have := pick_eq σ lab vs m hnd'.2 hmv (fun u hu hum => hb u (by simp [hu]) hum)
      rw [this]
      rcases hb v (by simp) hvm with h | ⟨he, hi⟩
      · simp [lexGt_asymm _ _ h, h]
      · simp [he, lexGt_self]; omega

/-- Certificate: `τ` is the LexBFS⁺ of `σ` if every vertex of `τ` beats every later one. -/
def Crit (n : ℕ) (σ τ : List ℕ) : Prop :=
  ∀ t (ht : t < τ.length), ∀ u ∈ τ.drop (t + 1), Beat σ (labAux E (τ.take t) n) τ[t] u

lemma run_eq (n : ℕ) (σ τ : List ℕ) (hnd : τ.Nodup) (hlen : τ.length = n) (hC : Crit E n σ τ) :
    ∀ f t (rem : List ℕ) (lab : ℕ → List ℕ) (acc : List ℕ), t + f = n → rem.Nodup →
      (∀ x, x ∈ rem ↔ x ∈ τ.drop t) → (∀ u ∈ rem, lab u = labAux E (τ.take t) n u) →
      acc = (τ.take t).reverse → run E σ f rem lab acc = τ
  | 0, t, rem, lab, acc, htf, _, _, _, hacc => by
    simp only [run, hacc, List.reverse_reverse]; rw [List.take_of_length_le (by omega)]
  | f + 1, t, rem, lab, acc, htf, hnd', hmem, hlab, hacc => by
    have ht : t < τ.length := by omega
    have hdrop : τ.drop t = τ[t] :: τ.drop (t + 1) := List.drop_eq_getElem_cons ht
    have hndd : (τ.drop t).Nodup := hnd.sublist (List.drop_sublist _ _)
    have hmt : τ[t] ∈ τ.drop t := List.mem_iff_getElem.mpr ⟨0, by simp; omega, by simp⟩
    have hsub : ∀ x, x ∈ τ.drop (t + 1) → x ∈ τ.drop t := fun x hx =>
      (List.drop_sublist_drop_left τ (Nat.le_succ t)).subset hx
    rw [hdrop] at hndd
    have hpick : pick σ lab rem = some τ[t] := by
      apply pick_eq σ lab rem τ[t] hnd' ((hmem _).2 hmt)
      intro u hu hut
      have hu' : u ∈ τ.drop (t + 1) := by
        have := (hmem u).1 hu; rw [hdrop] at this
        rcases List.mem_cons.mp this with h | h
        · exact absurd h hut
        · exact h
      have hb := hC t ht u hu'
      unfold Beat at hb ⊢
      rw [hlab _ hu, hlab _ ((hmem _).2 hmt)]
      exact hb
    simp only [run, hpick]
    apply run_eq n σ τ hnd hlen hC f (t + 1) _ _ _ (by omega) (hnd'.erase _)
    · intro x
      rw [List.Nodup.mem_erase_iff hnd']
      constructor
      · rintro ⟨hx1, hx2⟩
        have := (hmem x).1 hx2; rw [hdrop] at this
        rcases List.mem_cons.mp this with h | h
        · exact absurd h hx1
        · exact h
      · intro hx
        refine ⟨fun h => (List.nodup_cons.mp hndd).1 (h ▸ hx), (hmem x).2 (hsub x hx)⟩
    · intro u hu
      rw [List.Nodup.mem_erase_iff hnd'] at hu
      simp only [relabel]
      have hlt : (τ.take t).length = t := by simp; omega
      rw [List.take_succ_eq_append_getElem ht, labAux_append E _ n _ _ (by omega), hlt, ← hlab u hu.2]
      have hc : rem.contains u = true := by simpa using hu.2
      by_cases ha : adj E τ[t] u = true
      · simp [ha, hu.1, hu.2]; omega
      · simp [ha]
    · have e : τ.take (t + 1) = τ.take t ++ [τ[t]] := List.take_succ_eq_append_getElem ht
      rw [hacc, e, List.reverse_append]; rfl

theorem lexPlus_eq (n : ℕ) (σ τ : List ℕ) (hnd : τ.Nodup) (hlen : τ.length = n)
    (hmem : ∀ x, x ∈ τ ↔ x < n) (hC : Crit E n σ τ) : lexPlus E n σ = τ := by
  unfold lexPlus
  apply run_eq E n σ τ hnd hlen hC n 0 _ _ _ (by omega) List.nodup_range
  · intro x; simp [hmem]
  · intro u _; simp [labAux]
  · simp

end Gen

/-- The simple graph on `Fin n` with edge list `E`, as in `LongCycles.lean`. -/
def G (E : List (ℕ × ℕ)) (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v : Fin n => adj E u.val v.val = true)

end CocompLex

namespace CocompLex

/-! ## Converse: the actual LexBFS⁺ output satisfies the criterion -/
section Conv
variable (E : List (ℕ × ℕ))

lemma lexGt_trans : ∀ a b c : List ℕ, lexGt a b = true → lexGt b c = true → lexGt a c = true
  | [], _, _, h, _ => by simp [lexGt] at h
  | _ :: _, [], _, _, h => by simp [lexGt] at h
  | _ :: _, _ :: _, [], _, _ => rfl
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [lexGt] at h1 h2 ⊢
    by_cases hxy : x = y
    · subst hxy
      by_cases hxz : x = z
      · subst hxz; simp only [if_true] at h1 h2 ⊢; exact lexGt_trans xs ys zs h1 h2
      · simp only [if_true, if_neg hxz] at h1 h2 ⊢; exact h2
    · simp only [if_neg hxy, decide_eq_true_eq] at h1
      by_cases hyz : y = z
      · subst hyz; simp [if_neg hxy, h1]
      · simp only [if_neg hyz, decide_eq_true_eq] at h2
        rw [if_neg (by omega)]; exact decide_eq_true (by omega)

lemma lexGt_total : ∀ a b : List ℕ, a ≠ b → lexGt a b = true ∨ lexGt b a = true
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => Or.inr rfl
  | _ :: _, [], _ => Or.inl rfl
  | x :: xs, y :: ys, h => by
    simp only [lexGt]
    by_cases hxy : x = y
    · subst hxy
      have : xs ≠ ys := fun e => h (by rw [e])
      simpa using lexGt_total xs ys this
    · rw [if_neg hxy, if_neg (Ne.symm hxy)]
      simp only [decide_eq_true_eq]; omega

lemma beat_trans (σ : List ℕ) (lab : ℕ → List ℕ) (a b c : ℕ) :
    Beat σ lab a b → Beat σ lab b c → Beat σ lab a c := by
  rintro (h1 | ⟨e1, i1⟩) (h2 | ⟨e2, i2⟩)
  · exact Or.inl (lexGt_trans _ _ _ h1 h2)
  · left; rw [← e2]; exact h1
  · left; rw [e1]; exact h2
  · exact Or.inr ⟨e1.trans e2, by omega⟩

lemma beat_total (σ : List ℕ) (hσ : σ.Nodup) (lab : ℕ → List ℕ) (a b : ℕ) (ha : a ∈ σ) (hb : b ∈ σ)
    (hab : a ≠ b) : Beat σ lab a b ∨ Beat σ lab b a := by
  by_cases he : lab a = lab b
  · have : σ.idxOf a ≠ σ.idxOf b := fun h => hab (by
      have := congrArg (fun i => σ[i]?) h
      simpa [List.getElem?_idxOf ha, List.getElem?_idxOf hb] using this)
    rcases Nat.lt_or_gt_of_ne this with h | h
    · exact Or.inr (Or.inr ⟨he.symm, h⟩)
    · exact Or.inl (Or.inr ⟨he, h⟩)
  · rcases lexGt_total _ _ he with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)

lemma pick_max (σ : List ℕ) (hσ : σ.Nodup) (lab : ℕ → List ℕ) :
    ∀ (l : List ℕ) (m : ℕ), l.Nodup → (∀ x ∈ l, x ∈ σ) → pick σ lab l = some m →
      ∀ u ∈ l, u ≠ m → Beat σ lab m u
  | [], m, _, _, h => by simp [pick] at h
  | v :: vs, m, hnd, hs, h => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [pick] at h
    rcases hp : pick σ lab vs with _ | w
    · rw [hp] at h
      have hvs : vs = [] := by
        by_contra hne; exact pick_none σ lab vs hne hp
      subst hvs; simp at h; subst h
      intro u hu hum; simp at hu; exact absurd hu hum
    · rw [hp] at h
      have hw := pick_mem σ lab vs w hp
      have ih := pick_max σ hσ lab vs w hnd'.2 (fun x hx => hs x (by simp [hx])) hp
      have hvw : v ≠ w := fun e => hnd'.1 (e ▸ hw)
      have hwv : Beat σ lab w v → ∀ u ∈ v :: vs, u ≠ w → Beat σ lab w u := by
        intro hb u hu huw
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hb
        · exact ih u hu huw
      have hvw' : Beat σ lab v w → ∀ u ∈ v :: vs, u ≠ v → Beat σ lab v u := by
        intro hb u hu huv
        rcases List.mem_cons.mp hu with rfl | hu
        · exact absurd rfl huv
        · by_cases huw : u = w
          · subst huw; exact hb
          · exact beat_trans σ lab _ _ _ hb (ih u hu huw)
      simp only at h
      split_ifs at h with h1 h2 h3 <;> simp only [Option.some.injEq] at h <;> subst h
      · exact hvw' (Or.inl h1)
      · exact hwv (Or.inl h2)
      · have he : lab v = lab w := by
          by_contra hne
          rcases lexGt_total _ _ hne with h | h
          · exact h1 (by simpa using h)
          · exact h2 (by simpa using h)
        exact hvw' (Or.inr ⟨he, h3⟩)
      · have he : lab w = lab v := by
          by_contra hne
          rcases lexGt_total _ _ hne with h | h
          · exact h2 (by simpa using h)
          · exact h1 (by simpa using h)
        rcases beat_total σ hσ lab w v (hs w (by simp [hw])) (hs v (by simp)) hvw.symm with hb | hb
        · exact hwv hb
        · rcases hb with hb | ⟨_, hi⟩
          · exact absurd hb (by simpa using h1)
          · exact absurd hi h3

lemma run_crit (n : ℕ) (σ : List ℕ) (hσ : σ.Nodup) :
    ∀ f (rem : List ℕ) (lab : ℕ → List ℕ) (acc : List ℕ), rem.length = f → rem.Nodup →
      (∀ x ∈ rem, x ∈ σ) → (∀ x ∈ rem, x ∉ acc) →
      (∀ u ∈ rem, lab u = labAux E acc.reverse n u) → acc.length + f = n →
      ∃ rest, run E σ f rem lab acc = acc.reverse ++ rest ∧ rest.Perm rem ∧
        ∀ t (ht : t < rest.length), ∀ u ∈ rest.drop (t + 1),
          Beat σ (labAux E (acc.reverse ++ rest.take t) n) rest[t] u
  | 0, rem, lab, acc, hl, _, _, _, _, _ => by
    have : rem = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    exact ⟨[], by simp [run], List.Perm.refl _, fun t ht => by simp at ht⟩
  | f + 1, rem, lab, acc, hl, hnd, hs, hdis, hlab, hn => by
    have hne : rem ≠ [] := by rintro rfl; simp at hl
    obtain ⟨m, hp⟩ := Option.ne_none_iff_exists'.mp (pick_none σ lab rem hne)
    have hm := pick_mem σ lab rem m hp
    have hmax := pick_max σ hσ lab rem m hnd hs hp
    obtain ⟨rest, hrun, hperm, hcrit⟩ := run_crit n σ hσ f (rem.erase m)
      (relabel E m rem lab (f + 1)) (m :: acc)
      (by rw [List.length_erase_of_mem hm]; omega) (hnd.erase m)
      (fun x hx => hs x (List.mem_of_mem_erase hx))
      (by
        intro x hx
        rw [List.Nodup.mem_erase_iff hnd] at hx
        simp only [List.mem_cons, not_or]
        exact ⟨hx.1, hdis x hx.2⟩)
      (by
        intro u hu
        rw [List.Nodup.mem_erase_iff hnd] at hu
        simp only [relabel, List.reverse_cons]
        rw [labAux_append E _ n _ _ (by simp; omega), ← hlab u hu.2]
        have hc : rem.contains u = true := by simpa using hu.2
        by_cases ha : adj E m u = true
        · simp [ha, hu.1, hu.2]; omega
        · simp [ha])
      (by simp; omega)
    refine ⟨m :: rest, ?_, ?_, ?_⟩
    · simp only [run, hp, hrun, List.reverse_cons, List.append_assoc, List.singleton_append]
    · exact (hperm.cons m).trans (List.perm_cons_erase hm).symm
    · intro t ht u hu
      cases t with
      | zero =>
        simp only [List.drop_succ_cons, List.drop_zero] at hu
        have hu' := hperm.subset hu
        rw [List.Nodup.mem_erase_iff hnd] at hu'
        have hb := hmax u hu'.2 hu'.1
        simp only [List.take_zero, List.append_nil, List.getElem_cons_zero]
        unfold Beat at hb ⊢
        rw [← hlab u hu'.2, ← hlab m hm]; exact hb
      | succ t =>
        simp only [List.drop_succ_cons] at hu
        have e : acc.reverse ++ (m :: rest).take (t + 1) = (m :: acc).reverse ++ rest.take t := by
          simp
        rw [e]
        simp only [List.getElem_cons_succ]
        exact hcrit t (by simp at ht; omega) u hu

theorem lexPlus_crit (n : ℕ) (σ : List ℕ) (hσ : σ.Nodup) (hσn : ∀ x < n, x ∈ σ) :
    (lexPlus E n σ).Perm (List.range n) ∧ Crit E n σ (lexPlus E n σ) := by
  obtain ⟨rest, hrun, hperm, hcrit⟩ := run_crit E n σ hσ n (List.range n) (fun _ => []) []
    (by simp) List.nodup_range (fun x hx => hσn x (by simpa using hx)) (by simp)
    (by intro u _; simp [labAux]) (by simp)
  have h : lexPlus E n σ = rest := by unfold lexPlus; rw [hrun]; simp
  rw [h]
  refine ⟨hperm, ?_⟩
  intro t ht u hu
  have := hcrit t ht u hu
  simpa using this

/-! ### Stamp-free, index-free criterion -/

def BeatS (σ V : List ℕ) (a c : ℕ) : Prop :=
  (∃ d, sepF E V a c = some d ∧ adj E d a = true) ∨ (sepF E V a c = none ∧ σ.idxOf c < σ.idxOf a)

def CritL (σ τ : List ℕ) : Prop :=
  ∀ A x B, τ = A ++ x :: B → ∀ u ∈ B, BeatS E σ A x u

lemma sepF_comm (V : List ℕ) (a c : ℕ) : sepF E V a c = sepF E V c a := by
  unfold sepF; congr 1; funext d; exact bne_comm

lemma crit_to_critL (n : ℕ) (σ τ : List ℕ) (hl : τ.length ≤ n) (hC : Crit E n σ τ) :
    CritL E σ τ := by
  intro A x B hτ u hu
  have ht : A.length < τ.length := by rw [hτ]; simp
  have h1 : τ.take A.length = A := by rw [hτ]; simp
  have h2 : τ[A.length] = x := by simp [hτ]
  have h3 : u ∈ τ.drop (A.length + 1) := by rw [hτ]; simpa using hu
  have hb := hC A.length ht u h3
  rw [h1, h2] at hb
  have hc := lab_cmp E A n x u (by have : A.length ≤ τ.length := ht.le; omega)
  rcases hb with hb | ⟨he, hi⟩
  · exact Or.inl (hc.1.mp hb)
  · exact Or.inr ⟨hc.2.mp he, hi⟩

lemma beatS_asymm (σ V : List ℕ) (a c : ℕ) (h1 : BeatS E σ V a c) (h2 : BeatS E σ V c a) : False := by
  rw [BeatS, sepF_comm E V a c] at h1
  rcases h1 with ⟨d, hd, hda⟩ | ⟨hn, hi⟩ <;> rcases h2 with ⟨d', hd', hdc⟩ | ⟨hn', hi'⟩
  · rw [hd] at hd'; cases hd'
    have := List.find?_some hd
    rw [hda, hdc] at this; simp at this
  · rw [hd] at hn'; cases hn'
  · rw [hn] at hd'; cases hd'
  · omega

lemma critL_unique (σ : List ℕ) : ∀ (r1 P r2 : List ℕ), CritL E σ (P ++ r1) → CritL E σ (P ++ r2) →
    r1.Perm r2 → r1 = r2
  | [], P, r2, _, _, hp => (List.Perm.nil_eq hp)
  | x :: s1, P, r2, h1, h2, hp => by
    cases r2 with
    | nil => exact absurd hp.length_eq (by simp)
    | cons y s2 =>
      by_cases hxy : x = y
      · subst hxy
        have := critL_unique σ s1 (P ++ [x]) s2 (by simpa using h1) (by simpa using h2)
          (List.Perm.cons_inv hp)
        rw [this]
      · have hy : y ∈ s1 := by
          have := hp.symm.subset (List.mem_cons_self (a := y) (l := s2))
          rcases List.mem_cons.mp this with h | h
          · exact absurd h.symm hxy
          · exact h
        have hx : x ∈ s2 := by
          have := hp.subset (List.mem_cons_self (a := x) (l := s1))
          rcases List.mem_cons.mp this with h | h
          · exact absurd h hxy
          · exact h
        exact (beatS_asymm E σ P x y (h1 P x s1 rfl y hy) (h2 P y s2 rfl x hx)).elim

end Conv

end CocompLex


namespace CocompLex

/-! ## Abstract tree metric -/

lemma adjS (E : List (ℕ × ℕ)) (u v : ℕ) : adj E u v = adj E v u := by
  unfold adj; congr 1; funext e; exact Bool.or_comm _ _

section TM
variable (E : List (ℕ × ℕ)) (n : ℕ) (d : ℕ → ℕ → ℕ)

/-- `d` is the path metric of a tree on `{0,…,n-1}` with adjacency `adj E`: every vertex `x ≠ y`
has exactly one neighbour closer to `y`, and all its other neighbours are one step farther. -/
structure TM : Prop where
  symm : ∀ x y, d x y = d y x
  zero : ∀ x y, x < n → y < n → (d x y = 0 ↔ x = y)
  step : ∀ x y, x < n → y < n → x ≠ y → ∃ z, z < n ∧ z ≠ x ∧ adj E x z = true ∧ d z y + 1 = d x y ∧
    ∀ w, w < n → w ≠ x → adj E x w = true → w ≠ z → d w y = d x y + 1

variable {E n d}

lemma TM.self (h : TM E n d) (x : ℕ) (hx : x < n) : d x x = 0 := (h.zero x x hx hx).mpr rfl

noncomputable def nh (h : TM E n d) (x y : ℕ) : ℕ :=
  if hh : x < n ∧ y < n ∧ x ≠ y then Classical.choose (h.step x y hh.1 hh.2.1 hh.2.2) else x

lemma nh_spec (h : TM E n d) (x y : ℕ) (hx : x < n) (hy : y < n) (hxy : x ≠ y) :
    nh h x y < n ∧ nh h x y ≠ x ∧ adj E x (nh h x y) = true ∧ d (nh h x y) y + 1 = d x y ∧
    ∀ w, w < n → w ≠ x → adj E x w = true → w ≠ nh h x y → d w y = d x y + 1 := by
  have hh : x < n ∧ y < n ∧ x ≠ y := ⟨hx, hy, hxy⟩
  unfold nh; rw [dif_pos hh]; exact Classical.choose_spec (h.step x y hx hy hxy)

/-- a neighbour that is one step closer is `nh`. -/
lemma nh_unique (h : TM E n d) (x y w : ℕ) (hx : x < n) (hy : y < n) (hxy : x ≠ y) (hw : w < n)
    (hwx : w ≠ x) (ha : adj E x w = true) (hd : d w y + 1 = d x y) : w = nh h x y := by
  by_contra hne
  have := (nh_spec h x y hx hy hxy).2.2.2.2 w hw hwx ha hne
  omega

lemma nb_le (h : TM E n d) (x w z : ℕ) (hx : x < n) (hw : w < n) (hz : z < n) (hwx : w ≠ x)
    (ha : adj E x w = true) : d w z ≤ d x z + 1 ∧ d x z ≤ d w z + 1 := by
  have key : ∀ x w, x < n → w < n → w ≠ x → adj E x w = true → d w z ≤ d x z + 1 := by
    intro x w hx hw hwx ha
    by_cases hxz : x = z
    · subst hxz
      have hwz : w ≠ x := hwx
      obtain ⟨_, _, _, h4, h5⟩ := nh_spec h w x hw hx hwz
      by_cases he : x = nh h w x
      · rw [← he, h.self x hx] at h4; omega
      · have := h5 x hx (Ne.symm hwz) (by rw [adjS]; exact ha) he
        rw [h.self x hx] at this; omega
    · obtain ⟨_, _, _, h4, h5⟩ := nh_spec h x z hx hz hxz
      by_cases he : w = nh h x z
      · subst he; omega
      · have := h5 w hw hwx ha he; omega
  exact ⟨key x w hx hw hwx ha, key w x hw hx (Ne.symm hwx) (by rw [adjS]; exact ha)⟩

lemma tri (h : TM E n d) : ∀ k x y z, d x y = k → x < n → y < n → z < n → d x z ≤ d x y + d y z := by
  intro k
  induction k with
  | zero =>
    intro x y z hk hx hy hz
    have := (h.zero x y hx hy).mp hk; subst this; omega
  | succ k ih =>
    intro x y z hk hx hy hz
    have hxy : x ≠ y := by intro e; subst e; rw [h.self x hx] at hk; omega
    obtain ⟨h1, h2, h3, h4, _⟩ := nh_spec h x y hx hy hxy
    have := ih (nh h x y) y z (by omega) h1 hy hz
    have := (nb_le h x (nh h x y) z hx h1 hz h2 h3).2
    omega

lemma tri' (h : TM E n d) (x y z : ℕ) (hx : x < n) (hy : y < n) (hz : z < n) :
    d x z ≤ d x y + d y z := tri h _ x y z rfl hx hy hz

/-- If the first step from `x` towards `y` is a step away from `z`, then `x` lies between `y`
and `z`. -/
lemma claimC (h : TM E n d) : ∀ k x y z, d x y = k → x < n → y < n → z < n → x ≠ y →
    d (nh h x y) z = d x z + 1 → d y z = d y x + d x z := by
  intro k
  induction k with
  | zero => intro x y z hk hx hy hz hxy; exact absurd ((h.zero x y hx hy).mp hk) hxy
  | succ k ih =>
    intro x y z hk hx hy hz hxy hw
    obtain ⟨h1, h2, h3, h4, h5⟩ := nh_spec h x y hx hy hxy
    generalize hwdef : nh h x y = w at h1 h2 h3 h4 h5 hw
    by_cases hwy : w = y
    · subst hwy
      have e0 : d w w = 0 := h.self w h1
      rw [h.symm w x]; omega
    · have hwz : w ≠ z := by
        intro e; subst e; rw [h.self w h1] at hw; omega
      obtain ⟨g1, g2, g3, g4, g5⟩ := nh_spec h w z h1 hz hwz
      have hxw : x = nh h w z :=
        nh_unique h w z x h1 hz hwz hx (Ne.symm h2) (by rw [adjS]; exact h3) (by omega)
      obtain ⟨k1, k2, k3, k4, k5⟩ := nh_spec h w y h1 hy hwy
      have hne : nh h w y ≠ x := by
        intro e; rw [e] at k4; omega
      have hstep : d (nh h w y) z = d w z + 1 := by
        apply g5 _ k1 k2 k3; rw [← hxw]; exact hne
      have := ih w y z (by omega) h1 hy hz hwy hstep
      have e1 : d y w = d w y := h.symm y w
      have e2 : d y x = d x y := h.symm y x
      omega

lemma claimC' (h : TM E n d) (m t a : ℕ) (hm : m < n) (ht : t < n) (ha : a < n) (hmt : m ≠ t)
    (hma : m ≠ a) (hne : nh h m t ≠ nh h m a) : d t a = d t m + d m a := by
  obtain ⟨h1, h2, h3, _, _⟩ := nh_spec h m t hm ht hmt
  have := (nh_spec h m a hm ha hma).2.2.2.2 _ h1 h2 h3 hne
  exact claimC h _ m t a rfl hm ht ha hmt this

lemma median (h : TM E n d) : ∀ k x y z, d x y + d x z = k → x < n → y < n → z < n →
    ∃ m, m < n ∧ d x y = d x m + d m y ∧ d x z = d x m + d m z ∧ d y z = d y m + d m z := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x y z hk hx hy hz
    by_cases hxy : x = y
    · subst hxy; exact ⟨x, hx, by simp [h.self x hx], by simp [h.self x hx], by simp [h.self x hx]⟩
    by_cases hxz : x = z
    · subst hxz
      refine ⟨x, hx, by simp [h.self x hx], by simp [h.self x hx], ?_⟩
      rw [h.self x hx, h.symm y x]; simp
    obtain ⟨a1, a2, a3, a4, a5⟩ := nh_spec h x y hx hy hxy
    obtain ⟨b1, b2, b3, b4, b5⟩ := nh_spec h x z hx hz hxz
    by_cases he : nh h x y = nh h x z
    · set w := nh h x y
      rw [← he] at b4
      obtain ⟨m, hm, e1, e2, e3⟩ := ih (d w y + d w z) (by omega) w y z rfl a1 hy hz
      have t1 := tri' h x w m hx a1 hm
      have t2 := tri' h x m y hx hm hy
      have t3 := tri' h x m z hx hm hz
      have dxw : d x w = 1 := by
        have := (nb_le h x w w hx a1 a1 a2 a3).2; rw [h.self w a1] at this
        have : d x w ≠ 0 := fun e => a2 ((h.zero x w hx a1).mp e).symm
        omega
      refine ⟨m, hm, ?_, ?_, e3⟩ <;> omega
    · refine ⟨x, hx, by simp [h.self x hx], by simp [h.self x hx], ?_⟩
      have := claimC' h x y z hx hy hz hxy hxz he
      simpa [h.self x hx] using this

/-- Double sweep: if `b` is farthest from `a` and `c` is farthest from `b`, then `c` is farthest
from every vertex's point of view: `ecc(c) = d(c, b)`. -/
lemma double_sweep (h : TM E n d) (a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : ∀ u, u < n → d a u ≤ d a b) (hbc : ∀ u, u < n → d b u ≤ d b c) :
    ∀ x, x < n → d c x ≤ d c b := by
  intro x hx
  obtain ⟨m, hm, e1, e2, e3⟩ := median h _ c x b rfl hc hx hb
  -- d c x = d c m + d m x, d c b = d c m + d m b, d x b = d x m + d m b
  by_contra hcon
  have hmx : d m x > d m b := by omega
  have hbx := hbc x hx
  have s1 := h.symm b x; have s2 := h.symm b c; have s3 := h.symm x m; have s4 := h.symm c m
  have s5 := h.symm b m
  have hmxc : d m x ≤ d m c := by omega
  have hmx0 : m ≠ x := by intro e; subst e; rw [h.self m hm] at hmx; omega
  have hmc0 : m ≠ c := by intro e; subst e; rw [h.self m hm] at hmxc; omega
  -- branches at m
  have dist_br : ∀ t s, t < n → s < n → m ≠ t → m ≠ s → d t s = d t m + d m s → nh h m t ≠ nh h m s := by
    intro t s ht hs hmt hms hts he
    obtain ⟨a1, a2, a3, a4, _⟩ := nh_spec h m t hm ht hmt
    obtain ⟨_, _, _, b4, _⟩ := nh_spec h m s hm hs hms
    have := tri' h t (nh h m t) s ht a1 hs
    rw [he] at this a4
    have := h.symm t (nh h m s)
    have := h.symm t m
    omega
  have hxc : nh h m x ≠ nh h m c := dist_br x c hx hc hmx0 hmc0 (by rw [h.symm x c, h.symm x m]; omega)
  have hac := hab c hc
  have hax := hab x hx
  have tab := tri' h a m b ha hm hb
  by_cases hma : m = a
  · subst hma; omega
  by_cases hwa : nh h m x = nh h m a
  · -- a hangs on x's branch: then d a c = d a m + d m c
    have hca : nh h m c ≠ nh h m a := by rw [← hwa]; exact Ne.symm hxc
    have := claimC' h m c a hm hc ha hmc0 hma hca
    have : d a b = d a m + d m b := by
      by_cases hmb : m = b
      · subst hmb; rw [h.self m hm]; simp
      · have hxb : nh h m x ≠ nh h m b :=
          dist_br x b hx hb hmx0 hmb (by rw [h.symm x m]; omega)
        have hba : nh h m b ≠ nh h m a := by rw [← hwa]; exact Ne.symm hxb
        have := claimC' h m b a hm hb ha hmb hma hba
        rw [h.symm a b, h.symm a m, this, h.symm b m]; omega
    have := h.symm a c; have := h.symm c m; have := h.symm a m
    omega
  · have := claimC' h m x a hm hx ha hmx0 hma hwa
    have := h.symm a x; have := h.symm a m
    omega

end TM

end CocompLex


namespace CocompLex

section TL
variable {E : List (ℕ × ℕ)} {n : ℕ} {d : ℕ → ℕ → ℕ}

/-- `A` is closed towards `r`: it contains the next vertex towards `r` of each of its vertices. -/
def Closed (h : TM E n d) (r : ℕ) (A : List ℕ) : Prop := ∀ a ∈ A, a ≠ r → nh h a r ∈ A

lemma N1 (h : TM E n d) (r : ℕ) (hr : r < n) (A : List ℕ) (hA : ∀ a ∈ A, a < n) (hcl : Closed h r A)
    (hrA : r ∈ A) (v w : ℕ) (hv : v < n) (hvA : v ∉ A) (hwA : w ∈ A) (hadj : adj E w v = true) :
    w = nh h v r := by
  have hvr : v ≠ r := fun e => hvA (e ▸ hrA)
  have hwv : w ≠ v := fun e => hvA (e ▸ hwA)
  have hw := hA w hwA
  by_contra hne
  have h1 := (nh_spec h v r hv hr hvr).2.2.2.2 w hw hwv (by rw [adjS]; exact hadj) hne
  have hwr : w ≠ r := by intro e; subst e; rw [h.self w hw] at h1; omega
  have := nh_unique h w r v hw hr hwr hv (Ne.symm hwv) hadj (by omega)
  exact hvA (this ▸ hcl w hwA hwr)

lemma reach_out (h : TM E n d) (r : ℕ) (hr : r < n) (A : List ℕ) (hrA : r ∈ A) :
    ∀ k v, d v r = k → v < n → v ∉ A → ∃ v' w, v' < n ∧ v' ∉ A ∧ w ∈ A ∧ adj E w v' = true := by
  intro k
  induction k with
  | zero => intro v hk hv hvA; exact absurd (((h.zero v r hv hr).mp hk) ▸ hrA) hvA
  | succ k ih =>
    intro v hk hv hvA
    have hvr : v ≠ r := fun e => hvA (e ▸ hrA)
    obtain ⟨h1, _, h3, h4, _⟩ := nh_spec h v r hv hr hvr
    by_cases hy : nh h v r ∈ A
    · exact ⟨v, nh h v r, hv, hvA, hy, by rw [adjS]; exact h3⟩
    · exact ih _ (by omega) h1 hy

lemma sepF_none_iff (V : List ℕ) (a c : ℕ) :
    sepF E V a c = none ↔ ∀ e ∈ V, adj E e a = adj E e c := by
  unfold sepF; rw [List.find?_eq_none]; simp

variable (h : TM E n d)

/-- Basic structure of a LexBFS⁺ output `τ` on a tree, with root `r` (its first vertex). -/
structure Out (σ τ : List ℕ) (r : ℕ) : Prop where
  perm : τ.Perm (List.range n)
  crit : CritL E σ τ
  head : τ.head? = some r

lemma Out.nodup {σ τ : List ℕ} {r : ℕ} (o : Out (n := n) (E := E) σ τ r) : τ.Nodup :=
  o.perm.nodup_iff.mpr List.nodup_range

lemma Out.lt {σ τ : List ℕ} {r : ℕ} (o : Out (n := n) (E := E) σ τ r) (x : ℕ) (hx : x ∈ τ) : x < n := by
  simpa using o.perm.subset hx

lemma Out.mem {σ τ : List ℕ} {r : ℕ} (o : Out (n := n) (E := E) σ τ r) (x : ℕ) (hx : x < n) : x ∈ τ :=
  o.perm.symm.subset (by simpa using hx)

lemma Out.r_mem {σ τ : List ℕ} {r : ℕ} (o : Out (n := n) (E := E) σ τ r) : r ∈ τ :=
  List.mem_of_mem_head? o.head

/-- par: every non-root vertex is preceded by its next vertex towards the root. -/
lemma Out.par {σ τ : List ℕ} {r : ℕ} (o : Out (n := n) (E := E) σ τ r) :
    ∀ (k : ℕ) (A : List ℕ) x B, A.length = k → τ = A ++ x :: B → x ≠ r → nh h x r ∈ A := by
  have hnd := o.nodup
  have hr : r < n := o.lt r o.r_mem
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A x B hk hτ hxr
    have hAne : A ≠ [] := by
      rintro rfl; simp [hτ] at o; exact hxr (by have := o.head; simpa [hτ] using this)
    have hrA : r ∈ A := by
      obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil hAne
      have := o.head; rw [hτ] at this; simp at this; subst this; simp
    have hAn : ∀ a ∈ A, a < n := fun a ha => o.lt a (by rw [hτ]; simp [ha])
    have hx : x < n := o.lt x (by rw [hτ]; simp)
    have hndA : (A ++ x :: B).Nodup := hτ ▸ hnd
    have hxA : x ∉ A := by
      intro hm
      have := List.disjoint_of_nodup_append hndA hm
      exact this (by simp)
    -- A is closed
    have hcl : Closed h r A := by
      intro a ha har
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hsplit : τ = A.take i ++ A[i] :: (A.drop (i + 1) ++ x :: B) := by
        have e : A.take i ++ A[i] :: A.drop (i+1) = A := by
          rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
        rw [hτ]; have e2 := congrArg (· ++ x :: B) e; simp only [List.append_assoc, List.cons_append] at e2
        exact e2.symm
      have := ih i (by rw [← hk]; exact hi) (A.take i) A[i] _ (by simp; omega) hsplit har
      exact List.mem_of_mem_take this
    by_contra hpar
    have hnoA : ∀ w ∈ A, adj E w x = false := by
      intro w hw
      cases hh : adj E w x
      · rfl
      · exact absurd ((N1 h r hr A hAn hcl hrA x w hx hxA hw hh) ▸ hw) hpar
    obtain ⟨v, w, hv, hvA, hwA, hvw⟩ := reach_out h r hr A hrA _ x rfl hx hxA
    have hvB : v = x ∨ v ∈ B := by
      have := o.mem v hv; rw [hτ] at this
      simp only [List.mem_append, List.mem_cons] at this
      rcases this with h' | h' | h'
      · exact absurd h' hvA
      · exact Or.inl h'
      · exact Or.inr h'
    rcases hvB with rfl | hvB
    · rw [hnoA w hwA] at hvw; exact absurd hvw (by simp)
    · have hb := o.crit A x B hτ v hvB
      rcases hb with ⟨e, he, hex⟩ | ⟨hn, _⟩
      · have heA : e ∈ A := List.mem_of_find?_eq_some he
        rw [hnoA e heA] at hex; exact absurd hex (by simp)
      · have := (sepF_none_iff A x v).mp hn w hwA
        rw [hnoA w hwA, hvw] at this; exact absurd this (by simp)

lemma split_at {τ : List ℕ} (x : ℕ) (hx : x ∈ τ) :
    τ = τ.take (τ.idxOf x) ++ x :: τ.drop (τ.idxOf x + 1) := by
  have hi : τ.idxOf x < τ.length := List.idxOf_lt_length_iff.mpr hx
  conv_lhs => rw [← List.take_append_drop (τ.idxOf x) τ]
  rw [List.drop_eq_getElem_cons hi, List.getElem_idxOf hi]

lemma mem_take_idx {τ : List ℕ} (hnd : τ.Nodup) (x y : ℕ) (hx : x ∈ τ) :
    y ∈ τ.take (τ.idxOf x) ↔ y ∈ τ ∧ τ.idxOf y < τ.idxOf x := by
  constructor
  · intro hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have hj' : j < τ.idxOf x := by simpa using (show j < (τ.take (τ.idxOf x)).length from hj) |>.trans_le (by simp)
    have hjl : j < τ.length := by have := List.idxOf_lt_length_iff.mpr hx; omega
    rw [List.getElem_take]
    refine ⟨List.getElem_mem _, ?_⟩
    rw [List.Nodup.idxOf_getElem hnd]; exact hj'
  · rintro ⟨hy, hlt⟩
    rw [List.mem_iff_getElem]
    refine ⟨τ.idxOf y, by simp; exact ⟨hlt, List.idxOf_lt_length_iff.mpr hy⟩, ?_⟩
    rw [List.getElem_take, List.getElem_idxOf]

lemma mem_drop_idx {τ : List ℕ} (hnd : τ.Nodup) (x y : ℕ) (hx : x ∈ τ) :
    y ∈ τ.drop (τ.idxOf x + 1) ↔ y ∈ τ ∧ τ.idxOf x < τ.idxOf y := by
  constructor
  · intro hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rw [List.getElem_drop]
    refine ⟨List.getElem_mem _, ?_⟩
    rw [List.Nodup.idxOf_getElem hnd]; omega
  · rintro ⟨hy, hlt⟩
    rw [List.mem_iff_getElem]
    have := List.idxOf_lt_length_iff.mpr hy
    refine ⟨τ.idxOf y - (τ.idxOf x + 1), by simp; omega, ?_⟩
    rw [List.getElem_drop]
    have e : τ.idxOf x + 1 + (τ.idxOf y - (τ.idxOf x + 1)) = τ.idxOf y := by omega
    simp only [e, List.getElem_idxOf]

lemma Out.par_idx {σ τ : List ℕ} {r : ℕ} (o : Out (n := n) (E := E) σ τ r) (x : ℕ) (hx : x ∈ τ)
    (hxr : x ≠ r) : nh h x r ∈ τ ∧ τ.idxOf (nh h x r) < τ.idxOf x := by
  have := o.par h _ _ x _ rfl (split_at x hx) hxr
  exact (mem_take_idx o.nodup x _ hx).mp this

lemma Out.closed {σ τ : List ℕ} {r : ℕ} (o : Out (n := n) (E := E) σ τ r) (x : ℕ) (hx : x ∈ τ) :
    Closed h r (τ.take (τ.idxOf x)) := by
  intro a ha har
  rw [mem_take_idx o.nodup x _ hx] at ha ⊢
  obtain ⟨h1, h2⟩ := o.par_idx h a ha.1 har
  exact ⟨h1, by omega⟩

/-- the vertex `w` before `v` adjacent to `v` is the next vertex from `v` towards the root. -/
lemma Out.nbr {σ τ : List ℕ} {r : ℕ} (o : Out (n := n) (E := E) σ τ r) (v w : ℕ) (hv : v ∈ τ)
    (hw : w ∈ τ) (hlt : τ.idxOf w < τ.idxOf v) (hadj : adj E w v = true) : w = nh h v r := by
  have hr := o.r_mem
  have hrv : r ≠ v ∨ r = v := by tauto
  have hnd := o.nodup
  have hr0 : τ.idxOf r = 0 := by
    have := o.head; obtain ⟨t, ht⟩ : ∃ t, τ = r :: t := by
      cases τ with
      | nil => simp at this
      | cons a t => simp at this; exact ⟨t, by rw [this]⟩
    rw [ht]; simp
  apply N1 h r (o.lt r hr) (τ.take (τ.idxOf v)) (fun a ha => o.lt a (List.mem_of_mem_take ha))
    (o.closed h v hv)
  · rw [mem_take_idx hnd v r hv]; refine ⟨hr, ?_⟩; omega
  · exact o.lt v hv
  · rw [mem_take_idx hnd v v hv]; omega
  · rw [mem_take_idx hnd v w hv]; exact ⟨hw, hlt⟩
  · exact hadj

lemma Out.r_idx {σ τ : List ℕ} {r : ℕ} (o : Out (n := n) (E := E) σ τ r) : τ.idxOf r = 0 := by
  have := o.head; obtain ⟨t, ht⟩ : ∃ t, τ = r :: t := by
    cases τ with
    | nil => simp at this
    | cons a t => simp at this; exact ⟨t, by rw [this]⟩
  rw [ht]; simp

/-- the root of `τ` is the last vertex of `σ`. -/
lemma Out.last {σ τ : List ℕ} {r : ℕ} (o : Out (n := n) (E := E) σ τ r) (u : ℕ) (hu : u ∈ τ)
    (hur : u ≠ r) : σ.idxOf u < σ.idxOf r := by
  obtain ⟨t, ht⟩ : ∃ t, τ = r :: t := by
    have := o.head
    cases τ with
    | nil => simp at this
    | cons a t => simp at this; exact ⟨t, by rw [this]⟩
  have hut : u ∈ t := by rw [ht] at hu; simpa [hur] using hu
  rcases o.crit [] r t (by simpa using ht) u hut with ⟨e, he, _⟩ | ⟨_, hi⟩
  · simp [sepF] at he
  · exact hi

end TL

lemma idx_split {τ P Q : List ℕ} {e : ℕ} (hτ : τ = P ++ e :: Q) (he : e ∉ P) :
    τ.idxOf e = P.length := by
  subst hτ
  induction P with
  | nil => simp
  | cons a P ih =>
    have hae : a ≠ e := fun h' => he (h' ▸ List.mem_cons_self)
    have := ih (fun h' => he (List.mem_cons_of_mem _ h'))
    simp only [List.cons_append, List.idxOf_cons, List.length_cons]
    rw [this]; simp [beq_iff_eq, hae]

lemma idx_inj {τ : List ℕ} {x y : ℕ} (hx : x ∈ τ) (hy : y ∈ τ) (he : τ.idxOf x = τ.idxOf y) : x = y := by
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy)
  have l1 := List.idxOf_lt_length_iff.mpr hx
  have l2 := List.idxOf_lt_length_iff.mpr hy
  calc x = τ[τ.idxOf x] := h1.symm
    _ = τ[τ.idxOf y] := by simp only [he]
    _ = y := h2

lemma before_split {τ P Q : List ℕ} {e w : ℕ} (hnd : τ.Nodup) (hτ : τ = P ++ e :: Q) (hw : w ∈ τ)
    (hwP : w ∉ P) (hwe : w ≠ e) : τ.idxOf e < τ.idxOf w := by
  have heP : e ∉ P := by
    intro hm; rw [hτ] at hnd; exact List.disjoint_of_nodup_append hnd hm (by simp)
  have he : e ∈ τ := by rw [hτ]; simp
  by_contra hc
  rcases Nat.lt_or_ge (τ.idxOf w) (τ.idxOf e) with hlt | hge
  · have := (mem_take_idx hnd e w he).mpr ⟨hw, hlt⟩
    rw [idx_split hτ heP] at this
    rw [hτ, List.take_left'] at this
    · exact hwP this
    · rfl
  · exact hwe (idx_inj hw he (by omega))

section TL2
variable {E : List (ℕ × ℕ)} {n : ℕ} {d : ℕ → ℕ → ℕ} (h : TM E n d)
include h

lemma Out.order {σ τ : List ℕ} {r : ℕ} (o : Out (n := n) (E := E) σ τ r) (x u : ℕ) (hx : x ∈ τ)
    (hu : u ∈ τ) (hxr : x ≠ r) (hur : u ≠ r) (hlt : τ.idxOf x < τ.idxOf u) :
    (nh h x r = nh h u r ∧ σ.idxOf u < σ.idxOf x) ∨ τ.idxOf (nh h x r) < τ.idxOf (nh h u r) := by
  have hnd := o.nodup
  have hr := o.lt r o.r_mem
  have hxn := o.lt x hx
  have hun := o.lt u hu
  have hsplit := split_at x hx
  have huB : u ∈ τ.drop (τ.idxOf x + 1) := (mem_drop_idx hnd x u hx).mpr ⟨hu, hlt⟩
  have huA : u ∉ τ.take (τ.idxOf x) := by rw [mem_take_idx hnd x u hx]; omega
  have hxA : x ∉ τ.take (τ.idxOf x) := by rw [mem_take_idx hnd x x hx]; omega
  have hpx := o.par_idx h x hx hxr
  have hpxA : nh h x r ∈ τ.take (τ.idxOf x) := by rw [mem_take_idx hnd x _ hx]; exact hpx
  have hcl := o.closed h x hx
  have hAn : ∀ a ∈ τ.take (τ.idxOf x), a < n := fun a ha => o.lt a (List.mem_of_mem_take ha)
  have hrA : r ∈ τ.take (τ.idxOf x) := by
    rw [mem_take_idx hnd x r hx]; refine ⟨o.r_mem, ?_⟩; rw [o.r_idx]; have := hpx.2; omega
  have sx := nh_spec h x r hxn hr hxr
  have su := nh_spec h u r hun hr hur
  have hb := o.crit _ x _ hsplit u huB
  rcases hb with ⟨e, he, hex⟩ | ⟨hn, hi⟩
  · have heA : e ∈ τ.take (τ.idxOf x) := List.mem_of_find?_eq_some he
    have hepx : e = nh h x r := N1 h r hr _ hAn hcl hrA x e hxn hxA heA hex
    unfold sepF at he
    obtain ⟨hp, as, bs, hAs, has⟩ := List.find?_eq_some_iff_append.mp he
    have heu : adj E e u = false := by
      rw [hex] at hp; cases hh : adj E e u
      · rfl
      · rw [hh] at hp; simp at hp
    right
    by_cases hpuA : nh h u r ∈ τ.take (τ.idxOf x)
    · have hne : nh h u r ≠ e := by
        intro hc; rw [← hc, adjS] at heu; rw [su.2.2.1] at heu; cases heu
      have hnas : nh h u r ∉ as := by
        intro hm
        have := has _ hm
        have hux : adj E (nh h u r) u = true := by rw [adjS]; exact su.2.2.1
        rw [hux] at this
        have hxx : adj E (nh h u r) x = true := by
          cases hh : adj E (nh h u r) x
          · rw [hh] at this; simp at this
          · rfl
        exact hne ((N1 h r hr _ hAn hcl hrA x _ hxn hxA hpuA hxx).trans hepx.symm)
      have hτ' : τ = as ++ e :: (bs ++ x :: τ.drop (τ.idxOf x + 1)) := by
        conv_lhs => rw [hsplit]
        rw [hAs]; simp
      have := before_split hnd hτ' (o.mem _ su.1) hnas hne
      rw [← hepx]; exact this
    · have := (mem_take_idx hnd x (nh h u r) hx).not.mp hpuA
      have hm := o.mem _ su.1
      have : ¬ τ.idxOf (nh h u r) < τ.idxOf x := fun hc => this ⟨hm, hc⟩
      omega
  · left
    refine ⟨?_, hi⟩
    have hadj := (sepF_none_iff _ x u).mp hn _ hpxA
    have hpx1 : adj E (nh h x r) x = true := by rw [adjS]; exact sx.2.2.1
    rw [hpx1] at hadj
    exact o.nbr h u _ hu hpx.1 (by omega) hadj.symm

lemma Out.mono {σ τ : List ℕ} {r : ℕ} (o : Out (n := n) (E := E) σ τ r) :
    ∀ k u, d u r = k → u ∈ τ → ∀ x ∈ τ, τ.idxOf x < τ.idxOf u → d x r ≤ d u r := by
  have hr := o.lt r o.r_mem
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u hk hu x hx hlt
    have hur : u ≠ r := by intro e; subst e; rw [o.r_idx] at hlt; omega
    by_cases hxr : x = r
    · subst hxr; rw [h.self x hr]; omega
    have sx := nh_spec h x r (o.lt x hx) hr hxr
    have su := nh_spec h u r (o.lt u hu) hr hur
    rcases o.order h x u hx hu hxr hur hlt with ⟨he, _⟩ | hl
    · rw [he] at sx; omega
    · have := ih (d (nh h u r) r) (by omega) _ rfl (o.par_idx h u hu hur).1 _
        (o.par_idx h x hx hxr).1 hl
      omega

lemma flip_nh (c v w : ℕ) (hc : c < n) (hv : v < n) (hw : w < n) (hvw : v ≠ w)
    (ha : adj E w v = true) (hwc : w ≠ c) (hne : nh h w c ≠ v) : v ≠ c ∧ w = nh h v c := by
  have e1 := (nh_spec h w c hw hc hwc).2.2.2.2 v hv hvw ha (Ne.symm hne)
  have hvc : v ≠ c := by intro e; subst e; rw [h.self v hv] at e1; omega
  refine ⟨hvc, nh_unique h v c w hv hc hvc hw (Ne.symm hvw) (by rw [adjS]; exact ha) (by omega)⟩

lemma Out.geo {σ π τ : List ℕ} {a b : ℕ} (o1 : Out (n := n) (E := E) σ π b)
    (o2 : Out (n := n) (E := E) π τ a) :
    ∀ k y z, d y a = k → y < n → z < n → d y a + d y b = d a b → d z a = d y a → z ≠ y →
      τ.idxOf z < τ.idxOf y := by
  have ha := o2.lt a o2.r_mem
  have hb := o1.lt b o1.r_mem
  intro k
  induction k with
  | zero =>
    intro y z hk hy hz _ hza hzy
    have := (h.zero y a hy ha).mp hk
    have := (h.zero z a hz ha).mp (by omega)
    exact absurd (by subst_vars; rfl) hzy
  | succ k ih =>
    intro y z hk hy hz hgeo hza hzy
    have hya : y ≠ a := by intro e; subst e; rw [h.self y ha] at hk; omega
    have hza' : z ≠ a := by intro e; subst e; rw [h.self z ha] at hza; omega
    have sy := nh_spec h y a hy ha hya
    have sz := nh_spec h z a hz ha hza'
    have hmem := o2.mem
    have l1 := (nb_le h y (nh h y a) b hy sy.1 hb sy.2.1 sy.2.2.1).1
    have l2 := tri' h a (nh h y a) b ha sy.1 hb
    have s1 := h.symm a (nh h y a)
    have hpyb : d (nh h y a) b = d y b + 1 := by omega
    have byord : ¬ τ.idxOf y < τ.idxOf z → τ.idxOf z < τ.idxOf y := by
      intro hc
      rcases Nat.lt_or_ge (τ.idxOf z) (τ.idxOf y) with h' | h'
      · exact h'
      · exact absurd (idx_inj (hmem z hz) (hmem y hy) (by omega)) hzy
    apply byord
    intro hlt
    rcases o2.order h y z (hmem y hy) (hmem z hz) hya hza' hlt with ⟨heq, hi⟩ | hl
    · -- siblings
      set p := nh h y a with hp
      have hpn : p < n := sy.1
      have hpb : p ≠ b := by intro e; rw [e, h.self b hb] at hpyb; omega
      have hyp : y = nh h p b :=
        nh_unique h p b y hpn hb hpb hy (Ne.symm sy.2.1) (by rw [adjS]; exact sy.2.2.1) (by omega)
      have hzp : z ≠ p := by rw [heq]; exact sz.2.1.symm
      have hpz : adj E p z = true := by rw [heq, adjS]; exact sz.2.2.1
      have zfar := (nh_spec h p b hpn hb hpb).2.2.2.2 z hz hzp hpz (by rw [← hyp]; exact hzy)
      have hzb : z ≠ b := by intro e; rw [e, h.self b hb] at zfar; omega
      have hpz' : p = nh h z b :=
        nh_unique h z b p hz hb hzb hpn (by rw [heq]; exact sz.2.1) (by rw [heq]; exact sz.2.2.1)
          (by omega)
      have q1 := (o1.par_idx h p (o1.mem p hpn) hpb).2
      have q2 := (o1.par_idx h z (o1.mem z hz) hzb).2
      rw [← hyp] at q1; rw [← hpz'] at q2
      omega
    · have hne : nh h y a ≠ nh h z a := by intro e; rw [e] at hl; omega
      have := ih (nh h y a) (nh h z a) (by omega) sy.1 sz.1 (by omega) (by omega) (Ne.symm hne)
      omega

lemma Out.lastv {σ π τ : List ℕ} {a b : ℕ} (o1 : Out (n := n) (E := E) σ π b)
    (o2 : Out (n := n) (E := E) π τ a) (hfar : ∀ u, u < n → d u a ≤ d b a) :
    ∀ z ∈ τ, z ≠ b → τ.idxOf z < τ.idxOf b := by
  intro z hz hzb
  have hb := o1.lt b o1.r_mem
  have hbτ := o2.mem b hb
  by_contra hc
  have hlt : τ.idxOf b < τ.idxOf z := by
    rcases Nat.lt_or_ge (τ.idxOf b) (τ.idxOf z) with h' | h'
    · exact h'
    · exact absurd (idx_inj hz hbτ (by omega)) hzb
  have m := o2.mono h _ z rfl hz b hbτ hlt
  have f := hfar z (o2.lt z hz)
  have := o1.geo h o2 _ b z rfl hb (o2.lt z hz) (by rw [h.self b hb, h.symm a b]; omega) (by omega) hzb
  omega

/-- the root of the next sweep is farthest from the current root. -/
lemma Out.far {σ τ τ' : List ℕ} {r r' : ℕ} (o : Out (n := n) (E := E) σ τ r)
    (o' : Out (n := n) (E := E) τ τ' r') : ∀ u, u < n → d u r ≤ d r' r := by
  intro u hu
  by_cases hur : u = r'
  · subst hur; rfl
  have := o'.last u (o'.mem u hu) hur
  exact o.mono h _ r' rfl (o.mem r' (o'.lt r' o'.r_mem)) u (o.mem u hu) this

theorem Out.five_three {σ0 σ1 σ2 σ3 σ4 σ5 : List ℕ} {r1 r2 r3 r4 r5 : ℕ}
    (O1 : Out (n := n) (E := E) σ0 σ1 r1) (O2 : Out (n := n) (E := E) σ1 σ2 r2)
    (O3 : Out (n := n) (E := E) σ2 σ3 r3) (O4 : Out (n := n) (E := E) σ3 σ4 r4)
    (O5 : Out (n := n) (E := E) σ4 σ5 r5) : σ5 = σ3 := by
  have h1 := O1.lt r1 O1.r_mem
  have h2 := O2.lt r2 O2.r_mem
  have h3 := O3.lt r3 O3.r_mem
  have f1 := O1.far h O2
  have f2 := O2.far h O3
  have ds := double_sweep h r1 r2 r3 h1 h2 h3
    (fun u hu => by rw [h.symm r1 u, h.symm r1 r2]; exact f1 u hu)
    (fun u hu => by rw [h.symm r2 u, h.symm r2 r3]; exact f2 u hu)
  have L1 := O2.lastv h O3 (fun u hu => by rw [h.symm u r3, h.symm r2 r3]; exact ds u hu)
  have e42 : r4 = r2 := by
    by_contra hne
    have a1 := O4.last r2 (O4.mem r2 h2) (Ne.symm hne)
    have a2 := L1 r4 (O3.mem r4 (O4.lt r4 O4.r_mem)) hne
    omega
  subst r4
  have L2 := O3.lastv h O4 f2
  have hnd3 := O3.nodup
  have crit : CritL E σ4 σ3 := by
    intro A x B hτ u huB
    rcases O3.crit A x B hτ u huB with hb | ⟨hn, hi⟩
    · exact Or.inl hb
    right
    refine ⟨hn, ?_⟩
    have hx : x ∈ σ3 := by rw [hτ]; simp
    have hu : u ∈ σ3 := by rw [hτ]; simp [huB]
    have hxA : x ∉ A := by
      intro hm; rw [hτ] at hnd3; exact List.disjoint_of_nodup_append hnd3 hm (by simp)
    have hux : u ≠ x := by
      intro e; subst e; rw [hτ] at hnd3
      exact (List.nodup_cons.mp (List.nodup_append.mp hnd3).2.1).1 huB
    have huA : u ∉ A := by
      intro hm; rw [hτ] at hnd3; exact List.disjoint_of_nodup_append hnd3 hm (by simp [huB])
    have hlt := before_split hnd3 hτ hu huA hux
    have hxn := O3.lt x hx
    have hun := O3.lt u hu
    by_cases hx3 : x = r3
    · subst hx3; exact L2 u (O4.mem u hun) hux
    have hu3 : u ≠ r3 := by intro e; subst e; rw [O3.r_idx] at hlt; omega
    have px := O3.par_idx h x hx hx3
    have sx := nh_spec h x r3 hxn h3 hx3
    have hpxA : nh h x r3 ∈ A := by
      by_contra hc
      have := before_split hnd3 hτ px.1 hc sx.2.1
      omega
    have hadj := (sepF_none_iff A x u).mp hn _ hpxA
    have hpx1 : adj E (nh h x r3) x = true := by rw [adjS]; exact sx.2.2.1
    rw [hpx1] at hadj
    have hvu : nh h x r3 = nh h u r3 := O3.nbr h u _ hu px.1 (by omega) hadj.symm
    set v := nh h x r3 with hv
    have hvn : v < n := sx.1
    have su := nh_spec h u r3 hun h3 hu3
    rw [← hvu] at su
    have hx4 := O4.mem x hxn
    have hu4 := O4.mem u hun
    by_cases hx2 : x = r2
    · subst hx2; rw [O2.r_idx] at hi; omega
    by_cases hu2 : u = r2
    · subst hu2; rw [O4.r_idx]
      rcases Nat.eq_zero_or_pos (σ4.idxOf x) with h0 | h0
      · exact absurd (idx_inj hx4 hu4 (by rw [h0, O4.r_idx])) (Ne.symm hux)
      · exact h0
    by_cases hxv : nh h x r2 = v
    · by_cases huv : nh h u r2 = v
      · by_contra hc
        have hlt4 : σ4.idxOf x < σ4.idxOf u := by
          rcases Nat.lt_or_ge (σ4.idxOf x) (σ4.idxOf u) with h' | h'
          · exact h'
          · exact absurd (idx_inj hu4 hx4 (by omega)) hux
        rcases O4.order h x u hx4 hu4 hx2 hu2 hlt4 with ⟨_, hi'⟩ | hl
        · omega
        · rw [hxv, huv] at hl; omega
      · obtain ⟨hv2, hu'⟩ := flip_nh h r2 v u h2 hvn hun su.2.1 su.2.2.1 hu2 huv
        have q1 := (O4.par_idx h v (O4.mem v hvn) hv2).2
        have q2 := (O4.par_idx h x hx4 hx2).2
        rw [← hu'] at q1; rw [hxv] at q2
        omega
    · obtain ⟨hv2, hx'⟩ := flip_nh h r2 v x h2 hvn hxn sx.2.1 sx.2.2.1 hx2 hxv
      have huv : nh h u r2 = v := by
        by_contra huv
        obtain ⟨_, hu'⟩ := flip_nh h r2 v u h2 hvn hun su.2.1 su.2.2.1 hu2 huv
        exact hux (hu'.trans hx'.symm)
      have q1 := (O2.par_idx h v (O2.mem v hvn) hv2).2
      have q2 := (O2.par_idx h u (O2.mem u hun) hu2).2
      rw [← hx'] at q1; rw [huv] at q2
      omega
  have := critL_unique E σ4 σ5 [] σ3 (by simpa using O5.crit) (by simpa using crit)
    (O5.perm.trans O3.perm.symm)
  exact this

end TL2

end CocompLex


open SimpleGraph

namespace CocompLex

/-! ## The path metric of a tree satisfies `TM` -/

lemma tree_step {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (x y : V) (hxy : x ≠ y) :
    ∃ z, G.Adj x z ∧ G.dist z y + 1 = G.dist x y ∧
      ∀ w, G.Adj x w → w ≠ z → G.dist w y = G.dist x y + 1 := by
  classical
  have hc := hT.connected
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ z _ hxz q =>
    have hpath := (Walk.cons hxz q).isPath_of_length_eq_dist hp
    simp only [Walk.length_cons] at hp
    have h1 := dist_le q
    have h2 : G.dist x y ≤ G.dist x z + G.dist z y := hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hxz] at h2
    refine ⟨z, hxz, by omega, ?_⟩
    intro w hxw hwz
    have h3 : G.dist w y ≤ G.dist w x + G.dist x y := hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr hxw.symm] at h3
    obtain ⟨q', hq'⟩ := hc.exists_walk_length_eq_dist w y
    by_cases hxs : x ∈ q'.support
    · have hsp := q'.take_spec hxs
      have hl := congrArg Walk.length hsp
      rw [Walk.length_append] at hl
      have a1 := dist_le (q'.takeUntil x hxs)
      have a2 := dist_le (q'.dropUntil x hxs)
      rw [dist_eq_one_iff_adj.mpr hxw.symm] at a1
      omega
    · have hq'p := q'.isPath_of_length_eq_dist hq'
      have hpath' : (Walk.cons hxw q').IsPath := (Walk.cons_isPath_iff hxw q').mpr ⟨hq'p, hxs⟩
      have := (hT.isAcyclic.subsingleton_path x y).elim ⟨_, hpath⟩ ⟨_, hpath'⟩
      have e := congrArg (fun p : G.Path x y => (p : G.Walk x y).snd) this
      simp only [Walk.snd_cons] at e
      exact absurd e.symm hwz

lemma G_adj (E : List (ℕ × ℕ)) (n : ℕ) (u v : Fin n) :
    (G E n).Adj u v ↔ u ≠ v ∧ adj E u.val v.val = true := by
  unfold G; rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, by rw [adjS]; exact h⟩
  · rintro ⟨hne, h⟩; exact ⟨hne, Or.inl h⟩

noncomputable def tdist (E : List (ℕ × ℕ)) (n : ℕ) (x y : ℕ) : ℕ :=
  if hx : x < n ∧ y < n then (G E n).dist ⟨x, hx.1⟩ ⟨y, hx.2⟩ else 0

lemma tdist_eq (E : List (ℕ × ℕ)) (n x y : ℕ) (hx : x < n) (hy : y < n) :
    tdist E n x y = (G E n).dist ⟨x, hx⟩ ⟨y, hy⟩ := by
  unfold tdist; rw [dif_pos ⟨hx, hy⟩]

theorem tree_TM (E : List (ℕ × ℕ)) (n : ℕ) (hT : (G E n).IsTree) : TM E n (tdist E n) where
  symm x y := by
    unfold tdist
    by_cases h : x < n ∧ y < n
    · rw [dif_pos h, dif_pos (show y < n ∧ x < n from ⟨h.2, h.1⟩), dist_comm]
    · rw [dif_neg h, dif_neg (fun h' => h ⟨h'.2, h'.1⟩)]
  zero x y hx hy := by
    rw [tdist_eq E n x y hx hy, hT.connected.dist_eq_zero_iff]
    constructor
    · intro e; exact congrArg Fin.val e
    · intro e; subst e; rfl
  step x y hx hy hxy := by
    obtain ⟨z, hz, hd, hw⟩ := tree_step hT ⟨x, hx⟩ ⟨y, hy⟩ (fun e => hxy (congrArg Fin.val e))
    have hz' := (G_adj E n _ _).mp hz
    refine ⟨z.val, z.isLt, fun e => hz'.1 (Fin.ext e.symm), hz'.2, ?_, ?_⟩
    · rw [tdist_eq E n z y z.isLt hy, tdist_eq E n x y hx hy]; exact hd
    · intro w hwn hwx ha hwz
      have hadj : (G E n).Adj ⟨x, hx⟩ ⟨w, hwn⟩ :=
        (G_adj E n _ _).mpr ⟨fun e => hwx (congrArg Fin.val e).symm, ha⟩
      have := hw ⟨w, hwn⟩ hadj (fun e => hwz (congrArg Fin.val e))
      rw [tdist_eq E n w y hwn hy, tdist_eq E n x y hx hy]; exact this

/-! ## Main theorem -/

lemma iter_perm (E : List (ℕ × ℕ)) (n : ℕ) (σ : List ℕ) (hσ : σ.Perm (List.range n)) :
    ∀ j, ((lexPlus E n)^[j] σ).Perm (List.range n) := by
  intro j
  induction j with
  | zero => exact hσ
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (lexPlus_crit E n _ (ih.nodup_iff.mpr List.nodup_range)
      (fun x hx => ih.symm.subset (by simpa using hx))).1

lemma out_of (E : List (ℕ × ℕ)) (n : ℕ) (hn : 0 < n) (σ : List ℕ) (hσ : σ.Perm (List.range n)) :
    Out (n := n) (E := E) σ (lexPlus E n σ) ((lexPlus E n σ).headD 0) := by
  obtain ⟨hp, hc⟩ := lexPlus_crit E n σ (hσ.nodup_iff.mpr List.nodup_range)
    (fun x hx => hσ.symm.subset (by simpa using hx))
  refine ⟨hp, crit_to_critL E n σ _ (by rw [hp.length_eq]; simp) hc, ?_⟩
  have hl := hp.length_eq
  cases h : lexPlus E n σ with
  | nil => rw [h] at hl; simp at hl; omega
  | cons a t => rfl

/-- **LexBFS⁺ on trees.** For every tree on `{0,…,n-1}` and every starting order `σ`,
the sequence `σ_{i+1} = LexBFS⁺(σ_i)` satisfies `σ_5 = σ_3`. -/
theorem tree_lexBFSplus (E : List (ℕ × ℕ)) (n : ℕ) (hT : (G E n).IsTree) (σ : List ℕ)
    (hσ : σ.Perm (List.range n)) : (lexPlus E n)^[5] σ = (lexPlus E n)^[3] σ := by
  have hn : 0 < n := by
    obtain ⟨v⟩ := hT.connected.nonempty; exact Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
  have h := tree_TM E n hT
  have P := iter_perm E n σ hσ
  have O : ∀ j, Out (n := n) (E := E) ((lexPlus E n)^[j] σ) ((lexPlus E n)^[j+1] σ)
      (((lexPlus E n)^[j+1] σ).headD 0) := by
    intro j; rw [Function.iterate_succ_apply']; exact out_of E n hn _ (P j)
  exact Out.five_three h (O 0) (O 1) (O 2) (O 3) (O 4)

/-! ## Sharpness: the index 3 cannot be lowered -/

def Esharp : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 3), (0, 5), (3, 4)]

theorem sharp_iterates :
    (lexPlus Esharp 6)^[1] [0, 1, 2, 3, 4, 5] = [5, 0, 3, 1, 4, 2] ∧
    (lexPlus Esharp 6)^[2] [0, 1, 2, 3, 4, 5] = [2, 1, 0, 3, 5, 4] ∧
    (lexPlus Esharp 6)^[3] [0, 1, 2, 3, 4, 5] = [4, 3, 0, 5, 1, 2] ∧
    (lexPlus Esharp 6)^[4] [0, 1, 2, 3, 4, 5] = [2, 1, 0, 5, 3, 4] ∧
    (lexPlus Esharp 6)^[5] [0, 1, 2, 3, 4, 5] = [4, 3, 0, 5, 1, 2] := by
  decide

theorem sharp_not_four_two :
    (lexPlus Esharp 6)^[4] [0, 1, 2, 3, 4, 5] ≠ (lexPlus Esharp 6)^[2] [0, 1, 2, 3, 4, 5] := by
  rw [sharp_iterates.2.1, sharp_iterates.2.2.2.1]; decide

end CocompLex

namespace CocompLex

instance (E : List (ℕ × ℕ)) (n : ℕ) : DecidableRel (G E n).Adj :=
  fun u v => decidable_of_iff _ (G_adj E n u v).symm

lemma sharp_adj (a b : Fin 6) (h : a ≠ b ∧ adj Esharp a.val b.val = true) : (G Esharp 6).Adj a b :=
  (G_adj _ _ _ _).mpr h

/-- the sharpness example is a tree (a path 2-1-0-3-4 with a leaf 5 at 0). -/
theorem sharp_isTree : (G Esharp 6).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun w => ?_⟩
    have a01 := sharp_adj 0 1 (by decide)
    have a12 := sharp_adj 1 2 (by decide)
    have a03 := sharp_adj 0 3 (by decide)
    have a05 := sharp_adj 0 5 (by decide)
    have a34 := sharp_adj 3 4 (by decide)
    fin_cases w
    · exact Reachable.refl _
    · exact a01.reachable
    · exact a01.reachable.trans a12.reachable
    · exact a03.reachable
    · exact a03.reachable.trans a34.reachable
    · exact a05.reachable
  · rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    decide

/-- On the tree `sharp_isTree`, starting from `0 1 2 3 4 5`, the fourth and second sweeps differ,
so `σ_4 = σ_2` fails for trees and the index 3 in `tree_lexBFSplus` is sharp. -/
theorem sharp_tree_counterexample :
    (G Esharp 6).IsTree ∧ [0, 1, 2, 3, 4, 5].Perm (List.range 6) ∧
    (lexPlus Esharp 6)^[4] [0, 1, 2, 3, 4, 5] ≠ (lexPlus Esharp 6)^[2] [0, 1, 2, 3, 4, 5] :=
  ⟨sharp_isTree, List.Perm.refl _, sharp_not_four_two⟩

end CocompLex

