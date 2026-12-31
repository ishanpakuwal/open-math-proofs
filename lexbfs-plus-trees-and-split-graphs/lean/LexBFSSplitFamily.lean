/-
  LexBFS⁺ on split graphs: eventual cycles of every length 4k, k ≥ 16.

  AI-assisted proof (Claude).

  For every k ≥ 16, `SplitFam.E k` is a connected split graph on 3k vertices: the clique
  K_i = i (0 ≤ i < k) and the independent classes X_i = k + i, Y_i = 2k + i, where X_i is
  adjacent to K_{i+s} for s ∈ {0,3,5} and Y_i to K_{i+s} for s ∈ {0,1,3,5,6} (indices mod k).
  From the explicit ordering `T 0 k` the LexBFS⁺ sweeps return to `T 0 k` exactly at the
  multiples of 4k (`SplitFam.split_family`).

  Part 1: LexBFS⁺ as an executable algorithm `lexPlus` and the criterion `CritL`: the actual
  output satisfies it, and it determines the output (`critL_unique`); restriction and
  relabelling lemmas.
  Part 2: the graph, the five orderings as piece lists (fixed vertices plus long runs), and a
  Boolean form of the criterion for the base case.
  Part 3: deleting one index turns each ordering at size k+1 into the ordering at size k,
  adjacency survives away from the deleted index, and so the criterion passes from k to k+1.
  Base case k = 69, and each k from 16 to 68, by kernel computation (`decide +kernel`).
  Part 4: the rotation i ↦ i+1 is an automorphism, the fifth ordering is the first one
  rotated, and the exact period.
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

lemma adjS (E : List (ℕ × ℕ)) (u v : ℕ) : adj E u v = adj E v u := by
  unfold adj; congr 1; funext e; exact Bool.or_comm _ _

lemma G_adj (E : List (ℕ × ℕ)) (n : ℕ) (u v : Fin n) :
    (G E n).Adj u v ↔ u ≠ v ∧ adj E u.val v.val = true := by
  unfold G; rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, by rw [adjS]; exact h⟩
  · rintro ⟨hne, h⟩; exact ⟨hne, Or.inl h⟩

section Conv2
variable (E : List (ℕ × ℕ))

lemma sepF_filter (p : ℕ → Bool) (a c : ℕ) (hmod : ∀ d, p d = false → adj E d a = adj E d c) :
    ∀ V : List ℕ, sepF E (V.filter p) a c = sepF E V a c
  | [] => rfl
  | d :: V => by
    have ih := sepF_filter p a c hmod V
    unfold sepF at ih ⊢
    cases hp : p d
    · simp only [List.filter_cons, hp, Bool.false_eq_true, if_false, List.find?_cons, hmod d hp,
        bne_self_eq_false]
      exact ih
    · simp only [List.filter_cons, hp, if_true, List.find?_cons]
      rw [ih]

lemma idxOf_filter_lt (p : ℕ → Bool) :
    ∀ (σ : List ℕ) (a c : ℕ), a ∈ σ → c ∈ σ → p a = true → p c = true →
      ((σ.filter p).idxOf c < (σ.filter p).idxOf a ↔ σ.idxOf c < σ.idxOf a)
  | [], a, _, ha, _, _, _ => by simp at ha
  | y :: l, a, c, ha, hc, hpa, hpc => by
    by_cases hya : y = a
    · subst hya
      simp [List.filter_cons, hpa, List.idxOf_cons]
    · by_cases hyc : y = c
      · subst hyc
        simp [List.filter_cons, hpc, List.idxOf_cons, hya]
      · have ha' : a ∈ l := by simpa [Ne.symm hya] using ha
        have hc' : c ∈ l := by simpa [Ne.symm hyc] using hc
        have ih := idxOf_filter_lt p l a c ha' hc' hpa hpc
        cases hp : p y
        · simp [List.filter_cons, hp, List.idxOf_cons, hya, hyc, ih]
        · simp [List.filter_cons, hp, List.idxOf_cons, hya, hyc, ih]

lemma critL_filter (p : ℕ → Bool) (σ τ : List ℕ)
    (hmod : ∀ d, p d = false → ∀ a c, p a = true → p c = true → adj E d a = adj E d c)
    (hτσ : ∀ x ∈ τ, x ∈ σ) (h : CritL E σ τ) : CritL E (σ.filter p) (τ.filter p) := by
  intro A' x B' hτ u hu
  obtain ⟨l1, l2, rfl, hl1, hl2⟩ := List.filter_eq_append_iff.mp hτ
  obtain ⟨m1, m2, rfl, hm1, hpx, hm2⟩ := List.filter_eq_cons_iff.mp hl2
  have hu' : u ∈ m2 := by rw [← hm2] at hu; exact (List.mem_filter.mp hu).1
  have hpu : p u = true := by rw [← hm2] at hu; exact (List.mem_filter.mp hu).2
  have hb := h (l1 ++ m1) x m2 (by simp) u hu'
  have hA : A' = (l1 ++ m1).filter p := by
    rw [List.filter_append, hl1, List.filter_eq_nil_iff.mpr (by simpa using hm1)]; simp
  rw [hA]
  unfold BeatS at hb ⊢
  rw [sepF_filter E p x u (fun d hd => hmod d hd x u hpx hpu)]
  rw [idxOf_filter_lt p σ x u (hτσ x (by simp)) (hτσ u (by simp [hu'])) hpx hpu]
  exact hb

/-! ### Relabelling -/

lemma sepF_map (E' : List (ℕ × ℕ)) (φ : ℕ → ℕ) (hφ : Function.Injective φ) (a c : ℕ) :
    ∀ V : List ℕ, (∀ d ∈ V, adj E (φ d) (φ a) = adj E' d a ∧ adj E (φ d) (φ c) = adj E' d c) →
      sepF E (V.map φ) (φ a) (φ c) = (sepF E' V a c).map φ
  | [], _ => rfl
  | d :: V, h => by
    have ih := sepF_map E' φ hφ a c V (fun d hd => h d (by simp [hd]))
    unfold sepF at ih ⊢
    obtain ⟨h1, h2⟩ := h d (by simp)
    simp only [List.map_cons, List.find?_cons, h1, h2]
    split <;> simp_all

lemma idxOf_map_inj (φ : ℕ → ℕ) (hφ : Function.Injective φ) (a : ℕ) :
    ∀ σ : List ℕ, (σ.map φ).idxOf (φ a) = σ.idxOf a
  | [] => rfl
  | y :: l => by
    simp only [List.map_cons, List.idxOf_cons, idxOf_map_inj φ hφ a l]
    by_cases h : y = a
    · simp [h]
    · have : φ y ≠ φ a := fun e => h (hφ e)
      simp [h, this]

lemma critL_map (E' : List (ℕ × ℕ)) (φ : ℕ → ℕ) (hφ : Function.Injective φ) (σ τ : List ℕ)
    (hadj : ∀ x ∈ τ, ∀ y ∈ τ, adj E (φ x) (φ y) = adj E' x y) (h : CritL E' σ τ) :
    CritL E (σ.map φ) (τ.map φ) := by
  intro A x B hτ u hu
  obtain ⟨l1, l2, rfl, hl1, hl2⟩ := List.map_eq_append_iff.mp hτ
  obtain ⟨x0, B0, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hl2
  obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
  subst hl1
  have hb := h l1 x0 B0 rfl u0 hu0
  have hmem : ∀ d ∈ l1, d ∈ l1 ++ x0 :: B0 := fun d hd => by simp [hd]
  have hx0 : x0 ∈ l1 ++ x0 :: B0 := by simp
  have hu0' : u0 ∈ l1 ++ x0 :: B0 := by simp [hu0]
  unfold BeatS at hb ⊢
  rw [sepF_map E E' φ hφ x0 u0 l1 (fun d hd => ⟨hadj d (hmem d hd) x0 hx0, hadj d (hmem d hd) u0 hu0'⟩),
    idxOf_map_inj φ hφ, idxOf_map_inj φ hφ]
  rcases hb with ⟨d, hd, hda⟩ | ⟨hn, hi⟩
  · left; refine ⟨φ d, by rw [hd]; rfl, ?_⟩
    have hdl : d ∈ l1 := by
      have := List.mem_of_find?_eq_some hd; exact this
    rw [hadj d (hmem d hdl) x0 hx0]; exact hda
  · right; rw [hn]; exact ⟨rfl, hi⟩

end Conv2

end CocompLex

namespace SplitFam
open CocompLex

structure IE where
  top : Bool
  o : ℕ

def IE.v (k : ℕ) (e : IE) : ℕ := if e.top then k - e.o else e.o

inductive Pc
  | tok (cl : ℕ) (e : IE)
  | run (pat : List (ℕ × ℕ)) (lo hi : IE) (desc : Bool)

def runL (k : ℕ) (pat : List (ℕ × ℕ)) (js : List ℕ) : List ℕ :=
  js.flatMap (fun j => pat.map (fun p => p.1 * k + (j + p.2)))

def Pc.ev (k : ℕ) : Pc → List ℕ
  | .tok cl e => [cl * k + e.v k]
  | .run pat lo hi desc =>
    if desc then runL k pat (List.range' (lo.v k) (hi.v k + 1 - lo.v k)).reverse
    else runL k pat (List.range' (lo.v k) (hi.v k + 1 - lo.v k))

def evP (k : ℕ) (P : List Pc) : List ℕ := P.flatMap (Pc.ev k)

def nbX (k i j : ℕ) : Bool := [0, 3, 5].any (fun s => j == i + s || j + k == i + s)
def nbY (k i j : ℕ) : Bool := [0, 1, 3, 5, 6].any (fun s => j == i + s || j + k == i + s)
/-- independent vertex `w ∈ [k, 3k)` against clique vertex `j` -/
def ind (k w j : ℕ) : Bool := if w < 2 * k then nbX k (w - k) j else nbY k (w - 2 * k) j

def A (k a b : ℕ) : Bool :=
  if a < k then (if b < k then a != b else if b < 3 * k then ind k b a else false)
  else if a < 3 * k then (if b < k then ind k a b else false) else false

def sepB (k : ℕ) (V : List ℕ) (a b : ℕ) : Option ℕ := V.find? (fun d => A k d a != A k d b)

def beatB (k : ℕ) (σ V : List ℕ) (a c : ℕ) : Bool :=
  match sepB k V a c with
  | some d => A k d a
  | none => decide (σ.idxOf c < σ.idxOf a)

def critB (k : ℕ) (σ : List ℕ) : List ℕ → List ℕ → Bool
  | _, [] => true
  | V, x :: B => B.all (fun u => beatB k σ V x u) && critB k σ (V ++ [x]) B

def P0 : List Pc := [.tok 1 ⟨false, 0⟩,
  .tok 0 ⟨false, 0⟩,
  .tok 0 ⟨false, 3⟩,
  .tok 0 ⟨false, 5⟩,
  .tok 2 ⟨false, 0⟩,
  .tok 0 ⟨false, 6⟩,
  .tok 0 ⟨false, 1⟩,
  .tok 0 ⟨true, 2⟩,
  .tok 0 ⟨false, 4⟩,
  .run [(0, 0)] ⟨false, 7⟩ ⟨true, 8⟩ false,
  .tok 0 ⟨true, 5⟩,
  .tok 0 ⟨true, 6⟩,
  .tok 0 ⟨true, 7⟩,
  .tok 0 ⟨false, 2⟩,
  .tok 0 ⟨true, 3⟩,
  .tok 0 ⟨true, 1⟩,
  .tok 0 ⟨true, 4⟩,
  .tok 2 ⟨true, 3⟩,
  .tok 2 ⟨true, 1⟩,
  .tok 2 ⟨true, 5⟩,
  .tok 1 ⟨true, 5⟩,
  .tok 2 ⟨true, 6⟩,
  .tok 1 ⟨true, 3⟩,
  .tok 2 ⟨false, 2⟩,
  .tok 2 ⟨false, 3⟩,
  .tok 1 ⟨false, 3⟩,
  .tok 2 ⟨true, 2⟩,
  .tok 1 ⟨true, 2⟩,
  .tok 2 ⟨false, 5⟩,
  .tok 2 ⟨false, 4⟩,
  .tok 1 ⟨false, 2⟩,
  .tok 1 ⟨false, 5⟩,
  .tok 2 ⟨false, 1⟩,
  .tok 1 ⟨false, 1⟩,
  .tok 2 ⟨false, 6⟩,
  .tok 1 ⟨false, 6⟩,
  .tok 2 ⟨true, 4⟩,
  .tok 1 ⟨true, 4⟩,
  .tok 2 ⟨true, 8⟩,
  .tok 2 ⟨true, 7⟩,
  .tok 1 ⟨true, 7⟩,
  .tok 1 ⟨false, 4⟩,
  .tok 1 ⟨true, 1⟩,
  .run [(2, 0), (1, 0)] ⟨false, 7⟩ ⟨true, 9⟩ false,
  .tok 1 ⟨true, 8⟩,
  .tok 1 ⟨true, 6⟩]

def P1 : List Pc := [.tok 1 ⟨true, 6⟩,
  .tok 0 ⟨true, 1⟩,
  .tok 0 ⟨true, 3⟩,
  .tok 0 ⟨true, 6⟩,
  .tok 2 ⟨true, 6⟩,
  .tok 0 ⟨true, 5⟩,
  .tok 0 ⟨false, 0⟩,
  .tok 0 ⟨true, 4⟩,
  .tok 0 ⟨false, 2⟩,
  .run [(0, 0)] ⟨false, 7⟩ ⟨true, 7⟩ true,
  .tok 0 ⟨false, 4⟩,
  .tok 0 ⟨true, 2⟩,
  .tok 0 ⟨false, 1⟩,
  .tok 0 ⟨false, 6⟩,
  .tok 0 ⟨false, 5⟩,
  .tok 0 ⟨false, 3⟩,
  .tok 2 ⟨true, 4⟩,
  .tok 2 ⟨true, 7⟩,
  .tok 2 ⟨true, 1⟩,
  .tok 1 ⟨true, 4⟩,
  .tok 1 ⟨true, 1⟩,
  .tok 2 ⟨true, 2⟩,
  .tok 2 ⟨true, 9⟩,
  .tok 2 ⟨true, 8⟩,
  .tok 1 ⟨true, 8⟩,
  .tok 2 ⟨true, 3⟩,
  .tok 1 ⟨true, 3⟩,
  .tok 2 ⟨true, 11⟩,
  .tok 1 ⟨true, 9⟩,
  .tok 2 ⟨true, 12⟩,
  .tok 1 ⟨true, 11⟩,
  .tok 2 ⟨true, 5⟩,
  .tok 1 ⟨true, 5⟩,
  .tok 2 ⟨true, 10⟩,
  .tok 1 ⟨true, 10⟩,
  .tok 2 ⟨false, 0⟩,
  .tok 1 ⟨false, 0⟩,
  .tok 1 ⟨true, 7⟩,
  .tok 2 ⟨false, 2⟩,
  .tok 2 ⟨false, 1⟩,
  .tok 1 ⟨false, 2⟩,
  .run [(2, 0), (1, 1)] ⟨false, 3⟩ ⟨true, 13⟩ true,
  .tok 1 ⟨false, 3⟩,
  .tok 1 ⟨false, 1⟩,
  .tok 1 ⟨true, 2⟩]

def P2 : List Pc := [.tok 1 ⟨true, 2⟩,
  .tok 0 ⟨false, 3⟩,
  .tok 0 ⟨false, 1⟩,
  .tok 0 ⟨true, 2⟩,
  .tok 2 ⟨true, 2⟩,
  .tok 0 ⟨false, 4⟩,
  .tok 0 ⟨true, 1⟩,
  .run [(0, 0)] ⟨false, 5⟩ ⟨true, 7⟩ false,
  .tok 0 ⟨false, 2⟩,
  .tok 0 ⟨true, 4⟩,
  .tok 0 ⟨false, 0⟩,
  .tok 0 ⟨true, 5⟩,
  .tok 0 ⟨true, 6⟩,
  .tok 0 ⟨true, 3⟩,
  .tok 2 ⟨false, 0⟩,
  .tok 2 ⟨true, 3⟩,
  .tok 2 ⟨false, 3⟩,
  .tok 2 ⟨false, 2⟩,
  .tok 1 ⟨false, 0⟩,
  .tok 1 ⟨false, 3⟩,
  .tok 2 ⟨true, 5⟩,
  .tok 2 ⟨false, 1⟩,
  .tok 1 ⟨false, 1⟩,
  .tok 2 ⟨true, 4⟩,
  .tok 1 ⟨true, 4⟩,
  .tok 2 ⟨true, 7⟩,
  .tok 2 ⟨true, 8⟩,
  .tok 1 ⟨true, 7⟩,
  .tok 1 ⟨true, 5⟩,
  .tok 2 ⟨true, 1⟩,
  .tok 1 ⟨true, 1⟩,
  .tok 2 ⟨false, 4⟩,
  .tok 1 ⟨false, 4⟩,
  .tok 2 ⟨true, 6⟩,
  .tok 1 ⟨true, 6⟩,
  .tok 2 ⟨false, 5⟩,
  .tok 1 ⟨false, 2⟩,
  .run [(1, 0), (2, 1)] ⟨false, 5⟩ ⟨true, 10⟩ false,
  .tok 1 ⟨true, 9⟩,
  .tok 1 ⟨true, 8⟩,
  .tok 1 ⟨true, 3⟩]

def P3 : List Pc := [.tok 1 ⟨true, 3⟩,
  .tok 0 ⟨true, 3⟩,
  .tok 0 ⟨false, 0⟩,
  .tok 0 ⟨false, 2⟩,
  .tok 2 ⟨true, 3⟩,
  .tok 0 ⟨true, 2⟩,
  .tok 0 ⟨false, 3⟩,
  .tok 0 ⟨true, 6⟩,
  .tok 0 ⟨true, 5⟩,
  .tok 0 ⟨true, 4⟩,
  .run [(0, 0)] ⟨false, 5⟩ ⟨true, 7⟩ true,
  .tok 0 ⟨true, 1⟩,
  .tok 0 ⟨false, 4⟩,
  .tok 0 ⟨false, 1⟩,
  .tok 2 ⟨true, 6⟩,
  .tok 2 ⟨true, 4⟩,
  .tok 2 ⟨true, 8⟩,
  .tok 2 ⟨true, 9⟩,
  .tok 1 ⟨true, 6⟩,
  .tok 1 ⟨true, 8⟩,
  .tok 2 ⟨true, 1⟩,
  .tok 2 ⟨true, 5⟩,
  .tok 1 ⟨true, 5⟩,
  .tok 2 ⟨false, 0⟩,
  .tok 1 ⟨false, 0⟩,
  .tok 2 ⟨false, 2⟩,
  .tok 2 ⟨false, 1⟩,
  .tok 1 ⟨false, 2⟩,
  .tok 1 ⟨true, 1⟩,
  .tok 2 ⟨true, 2⟩,
  .tok 1 ⟨true, 2⟩,
  .tok 2 ⟨true, 7⟩,
  .tok 1 ⟨true, 7⟩,
  .tok 2 ⟨false, 3⟩,
  .tok 1 ⟨false, 3⟩,
  .tok 2 ⟨true, 11⟩,
  .tok 1 ⟨true, 9⟩,
  .tok 2 ⟨true, 12⟩,
  .tok 1 ⟨true, 11⟩,
  .tok 2 ⟨true, 10⟩,
  .tok 1 ⟨true, 10⟩,
  .tok 1 ⟨true, 4⟩,
  .run [(2, 0), (1, 1)] ⟨false, 4⟩ ⟨true, 13⟩ true,
  .tok 1 ⟨false, 4⟩,
  .tok 1 ⟨false, 1⟩]

def P4 : List Pc := [.tok 1 ⟨false, 1⟩,
  .tok 0 ⟨false, 1⟩,
  .tok 0 ⟨false, 4⟩,
  .tok 0 ⟨false, 6⟩,
  .tok 2 ⟨false, 1⟩,
  .tok 0 ⟨false, 7⟩,
  .tok 0 ⟨false, 2⟩,
  .tok 0 ⟨true, 1⟩,
  .tok 0 ⟨false, 5⟩,
  .run [(0, 0)] ⟨false, 8⟩ ⟨true, 7⟩ false,
  .tok 0 ⟨true, 4⟩,
  .tok 0 ⟨true, 5⟩,
  .tok 0 ⟨true, 6⟩,
  .tok 0 ⟨false, 3⟩,
  .tok 0 ⟨true, 2⟩,
  .tok 0 ⟨false, 0⟩,
  .tok 0 ⟨true, 3⟩,
  .tok 2 ⟨true, 2⟩,
  .tok 2 ⟨false, 0⟩,
  .tok 2 ⟨true, 4⟩,
  .tok 1 ⟨true, 4⟩,
  .tok 2 ⟨true, 5⟩,
  .tok 1 ⟨true, 2⟩,
  .tok 2 ⟨false, 3⟩,
  .tok 2 ⟨false, 4⟩,
  .tok 1 ⟨false, 4⟩,
  .tok 2 ⟨true, 1⟩,
  .tok 1 ⟨true, 1⟩,
  .tok 2 ⟨false, 6⟩,
  .tok 2 ⟨false, 5⟩,
  .tok 1 ⟨false, 3⟩,
  .tok 1 ⟨false, 6⟩,
  .tok 2 ⟨false, 2⟩,
  .tok 1 ⟨false, 2⟩,
  .tok 2 ⟨false, 7⟩,
  .tok 1 ⟨false, 7⟩,
  .tok 2 ⟨true, 3⟩,
  .tok 1 ⟨true, 3⟩,
  .tok 2 ⟨true, 7⟩,
  .tok 2 ⟨true, 6⟩,
  .tok 1 ⟨true, 6⟩,
  .tok 1 ⟨false, 5⟩,
  .tok 1 ⟨false, 0⟩,
  .run [(2, 0), (1, 0)] ⟨false, 8⟩ ⟨true, 8⟩ false,
  .tok 1 ⟨true, 7⟩,
  .tok 1 ⟨true, 5⟩]
end SplitFam


namespace SplitFam
open CocompLex

/-! ## Part A: the graph and the Boolean criterion -/

def E (k : ℕ) : List (ℕ × ℕ) :=
  (List.range (3 * k)).flatMap
    (fun a => ((List.range (3 * k)).filter (fun b => a < b && A k a b)).map (fun b => (a, b)))

lemma A_symm (k a b : ℕ) : A k a b = A k b a := by
  unfold A; split_ifs <;> simp_all [bne_comm]

lemma A_irrefl (k a : ℕ) : A k a a = false := by
  unfold A; split_ifs <;> simp_all

lemma A_range (k a b : ℕ) (h : A k a b = true) : a < 3 * k ∧ b < 3 * k := by
  unfold A at h; split_ifs at h <;> simp_all <;> omega

lemma adjE (k : ℕ) : adj (E k) = A k := by
  funext u v
  rw [Bool.eq_iff_iff]
  unfold adj E
  simp only [List.any_eq_true, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨a, ha, b, ⟨hb, hab, hA⟩, rfl⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · simp at h1 h2; subst h1 h2; exact hA
    · simp at h1 h2; subst h1 h2; rw [A_symm]; exact hA
  · intro h
    obtain ⟨hu, hv⟩ := A_range k u v h
    rcases lt_trichotomy u v with huv | huv | huv
    · exact ⟨(u, v), ⟨u, hu, v, ⟨hv, huv, h⟩, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · subst huv; rw [A_irrefl] at h; cases h
    · exact ⟨(v, u), ⟨v, hv, u, ⟨hu, huv, by rw [A_symm]; exact h⟩, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

lemma sepF_eq (k : ℕ) (V : List ℕ) (a b : ℕ) : sepF (E k) V a b = sepB k V a b := by
  unfold sepF sepB; rw [adjE]

lemma beatB_sound (k : ℕ) (σ V : List ℕ) (a c : ℕ) (h : beatB k σ V a c = true) :
    BeatS (E k) σ V a c := by
  unfold beatB at h; unfold BeatS
  rw [sepF_eq, adjE]
  cases hs : sepB k V a c with
  | none => rw [hs] at h; right; exact ⟨rfl, by simpa using h⟩
  | some d => rw [hs] at h; left; exact ⟨d, rfl, h⟩

lemma critB_sound (k : ℕ) (σ : List ℕ) : ∀ (τ P : List ℕ), critB k σ P τ = true →
    ∀ A x B, τ = A ++ x :: B → ∀ u ∈ B, BeatS (E k) σ (P ++ A) x u
  | [], _, _, A, x, B, hτ, _, _ => by simp at hτ
  | y :: τ, P, h, A, x, B, hτ, u, hu => by
    simp only [critB, Bool.and_eq_true, List.all_eq_true] at h
    cases A with
    | nil =>
      simp at hτ; obtain ⟨rfl, rfl⟩ := hτ
      simpa using beatB_sound k σ P y u (h.1 u hu)
    | cons a A =>
      simp at hτ; obtain ⟨rfl, hτ⟩ := hτ
      have := critB_sound k σ τ (P ++ [y]) h.2 A x B hτ u hu
      simpa using this

lemma critL_of_critB (k : ℕ) (σ τ : List ℕ) (h : critB k σ [] τ = true) : CritL (E k) σ τ := by
  intro A x B hτ u hu
  simpa using critB_sound k σ τ [] h A x B hτ u hu

end SplitFam


namespace SplitFam
open CocompLex

/-! ## Part B: deleting one index -/

def cls (k v : ℕ) : ℕ := if v < k then 0 else if v < 2 * k then 1 else 2
def idx (k v : ℕ) : ℕ := if v < k then v else if v < 2 * k then v - k else v - 2 * k

/-- keep a vertex of `G_{k+1}` unless its index is the cut of its class -/
def keep (k : ℕ) (cut : ℕ → ℕ) (v : ℕ) : Bool := idx (k + 1) v != cut (cls (k + 1) v)

/-- renumber a kept vertex of `G_{k+1}` as a vertex of `G_k` -/
def del (k : ℕ) (cut : ℕ → ℕ) (v : ℕ) : ℕ :=
  cls (k + 1) v * k + (if idx (k + 1) v < cut (cls (k + 1) v) then idx (k + 1) v else idx (k + 1) v - 1)

lemma cls_vert (k cl i : ℕ) (hcl : cl ≤ 2) (hi : i < k) : cls k (cl * k + i) = cl := by
  unfold cls; interval_cases cl <;> simp <;> (try split_ifs) <;> omega

lemma idx_vert (k cl i : ℕ) (hcl : cl ≤ 2) (hi : i < k) : idx k (cl * k + i) = i := by
  unfold idx; interval_cases cl <;> simp <;> (try split_ifs) <;> omega

lemma keep_vert (k : ℕ) (cut : ℕ → ℕ) (cl i : ℕ) (hcl : cl ≤ 2) (hi : i < k + 1) :
    keep k cut (cl * (k + 1) + i) = (i != cut cl) := by
  unfold keep; rw [cls_vert _ _ _ hcl hi, idx_vert _ _ _ hcl hi]

lemma del_vert (k : ℕ) (cut : ℕ → ℕ) (cl i : ℕ) (hcl : cl ≤ 2) (hi : i < k + 1) :
    del k cut (cl * (k + 1) + i) = cl * k + (if i < cut cl then i else i - 1) := by
  unfold del; rw [cls_vert _ _ _ hcl hi, idx_vert _ _ _ hcl hi]

def dec (c j : ℕ) : ℕ := if j < c then j else j - 1

/-- one period of a run -/
lemma period_del (k : ℕ) (cut : ℕ → ℕ) (c j : ℕ) :
    ∀ pat : List (ℕ × ℕ), (∀ q ∈ pat, q.1 ≤ 2 ∧ cut q.1 = c + q.2 ∧ j + q.2 < k + 1) →
      ((pat.map (fun p => p.1 * (k + 1) + (j + p.2))).filter (keep k cut)).map (del k cut)
        = if j = c then [] else pat.map (fun p => p.1 * k + (dec c j + p.2))
  | [], _ => by split_ifs <;> rfl
  | q :: pat, h => by
    have ih := period_del k cut c j pat (fun q hq => h q (by simp [hq]))
    obtain ⟨h1, h2, h3⟩ := h q (by simp)
    simp only [List.map_cons, List.filter_cons, keep_vert k cut q.1 (j + q.2) h1 h3]
    by_cases hj : j = c
    · subst hj; simp only [h2, bne_self_eq_false, Bool.false_eq_true, if_false]; rw [ih]; simp
    · have hb : (j + q.2 != cut q.1) = true := by rw [h2]; simp; omega
      rw [if_pos hb, List.map_cons, ih, del_vert k cut q.1 (j + q.2) h1 h3]
      simp only [hj, if_false, List.cons.injEq, and_true]
      unfold dec; rw [h2]; split_ifs <;> omega

lemma runL_del (k : ℕ) (cut : ℕ → ℕ) (c : ℕ) (pat : List (ℕ × ℕ))
    (hp : ∀ q ∈ pat, q.1 ≤ 2 ∧ cut q.1 = c + q.2) :
    ∀ js : List ℕ, (∀ j ∈ js, ∀ q ∈ pat, j + q.2 < k + 1) →
      ((runL (k + 1) pat js).filter (keep k cut)).map (del k cut)
        = runL k pat ((js.filter (fun j => j != c)).map (dec c))
  | [], _ => rfl
  | j :: js, h => by
    have ih := runL_del k cut c pat hp js (fun j hj => h j (by simp [hj]))
    have hj := period_del k cut c j pat (fun q hq => ⟨(hp q hq).1, (hp q hq).2, h j (by simp) q hq⟩)
    simp only [runL, List.flatMap_cons, List.filter_append, List.map_append] at ih hj ⊢
    rw [hj, ih]
    by_cases hjc : j = c
    · subst hjc; simp
    · simp [hjc, List.filter_cons, runL, List.flatMap_cons]

lemma range_del (c : ℕ) : ∀ (n a : ℕ), a ≤ c → c ≤ a + n →
    ((List.range' a (n + 1)).filter (fun j => j != c)).map (dec c) = List.range' a n
  | 0, a, h1, h2 => by
    have : a = c := by omega
    subst this; simp
  | n + 1, a, h1, h2 => by
    rw [List.range'_succ]
    by_cases hac : a = c
    · subst hac
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, if_false]
      have hf : (List.range' (a + 1) (n + 1)).filter (fun j => j != a) = List.range' (a + 1) (n + 1) := by
        rw [List.filter_eq_self]; intro j hj; simp [List.mem_range'] at hj; simp; omega
      rw [hf]
      apply List.ext_getElem (by simp); intro i h1 h2; simp [dec]; omega
    · have hb : (a != c) = true := by simp [hac]
      simp only [List.filter_cons, hb, if_true, List.map_cons]
      rw [range_del c n (a + 1) (by omega) (by omega)]
      rw [show List.range' a (n + 1) = a :: List.range' (a + 1) n from List.range'_succ]
      simp [dec, show a < c by omega]

end SplitFam


namespace SplitFam
open CocompLex

def goodP (k : ℕ) (cut : ℕ → ℕ) (c : ℕ) : Pc → Prop
  | .tok cl e => cl ≤ 2 ∧ cut cl ≤ k ∧ (e.top = true → 1 ≤ e.o ∧ cut cl + e.o < k + 1) ∧
      (e.top = false → e.o < cut cl)
  | .run pat lo hi _ => lo.top = false ∧ hi.top = true ∧ lo.o ≤ c ∧ c + hi.o ≤ k ∧
      ∀ q ∈ pat, q.1 ≤ 2 ∧ cut q.1 = c + q.2 ∧ q.2 < hi.o

lemma ev_del (k : ℕ) (cut : ℕ → ℕ) (c : ℕ) (p : Pc) (h : goodP k cut c p) :
    ((p.ev (k + 1)).filter (keep k cut)).map (del k cut) = p.ev k := by
  cases p with
  | tok cl e =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [Pc.ev, IE.v]
    cases ht : e.top
    · have := h4 ht
      simp only [Bool.false_eq_true, if_false, List.filter_cons, List.filter_nil]
      rw [keep_vert k cut cl e.o h1 (by omega), if_pos (by simp; omega)]
      simp [del_vert k cut cl e.o h1 (by omega)]; omega
    · obtain ⟨h5, h6⟩ := h3 ht
      simp only [if_true, List.filter_cons, List.filter_nil]
      rw [keep_vert k cut cl _ h1 (by omega), if_pos (by simp; omega)]
      simp only [List.map_cons, List.map_nil]
      rw [del_vert k cut cl _ h1 (by omega)]; simp; split_ifs <;> omega
  | run pat lo hi desc =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have hp : ∀ q ∈ pat, q.1 ≤ 2 ∧ cut q.1 = c + q.2 := fun q hq => ⟨(h5 q hq).1, (h5 q hq).2.1⟩
    simp only [Pc.ev, IE.v, h1, h2, Bool.false_eq_true, if_false, if_true]
    have e1 : k + 1 - hi.o + 1 - lo.o = (k + 1 - hi.o - lo.o) + 1 := by omega
    have e2 : k - hi.o + 1 - lo.o = k + 1 - hi.o - lo.o := by omega
    have hr := range_del c (k + 1 - hi.o - lo.o) lo.o h3 (by omega)
    have hb : ∀ j ∈ List.range' lo.o (k + 1 - hi.o - lo.o + 1), ∀ q ∈ pat, j + q.2 < k + 1 := by
      intro j hj q hq; simp [List.mem_range'] at hj; have := (h5 q hq).2.2; omega
    rw [e1, e2]
    cases desc
    · simp only [Bool.false_eq_true, if_false]
      rw [runL_del k cut c pat hp _ hb, hr]
    · simp only [if_true]
      rw [runL_del k cut c pat hp _ (fun j hj => hb j (by simpa using hj)), List.filter_reverse,
        List.map_reverse, hr]

lemma evP_del (k : ℕ) (cut : ℕ → ℕ) (c : ℕ) : ∀ P : List Pc, (∀ p ∈ P, goodP k cut c p) →
    ((evP (k + 1) P).filter (keep k cut)).map (del k cut) = evP k P
  | [], _ => rfl
  | p :: P, h => by
    have e : ∀ m, evP m (p :: P) = p.ev m ++ evP m P := fun m => by simp [evP]
    rw [e, e, List.filter_append, List.map_append]
    rw [ev_del k cut c p (h p (by simp)), evP_del k cut c P (fun q hq => h q (by simp [hq]))]

/-! ## Adjacency survives the deletion -/

def far (i c : ℕ) : Prop := i + 8 ≤ c ∨ c + 9 ≤ i

lemma vert_decomp (k v : ℕ) (hv : v < 3 * k) :
    cls k v ≤ 2 ∧ idx k v < k ∧ v = cls k v * k + idx k v := by
  unfold cls idx; split_ifs <;> omega

set_option maxHeartbeats 0 in
lemma A_del (k c : ℕ) (cut : ℕ → ℕ) (hcut : ∀ cl, cut cl = c ∨ cut cl = c + 1) (hc6 : 6 ≤ c) (hck : c + 8 ≤ k)
    (d x : ℕ) (hd : d < 3 * (k + 1)) (hx : x < 3 * (k + 1)) (hkd : keep k cut d = true)
    (hfar : far (idx (k + 1) x) c) :
    A (k + 1) d x = A k (del k cut d) (del k cut x) := by
  obtain ⟨cd, id, hd'⟩ := vert_decomp (k + 1) d hd
  obtain ⟨cx, ix, hx'⟩ := vert_decomp (k + 1) x hx
  generalize cls (k + 1) d = a at *
  generalize idx (k + 1) d = i at *
  generalize cls (k + 1) x = b at *
  generalize idx (k + 1) x = j at *
  subst hd' hx'
  rw [keep_vert k cut a i cd id] at hkd
  rw [del_vert k cut a i cd id, del_vert k cut b j cx ix]
  have h0 := hcut 0; have h1 := hcut 1; have h2 := hcut 2
  unfold far at hfar
  simp only [bne_iff_ne, ne_eq] at hkd
  rw [Bool.eq_iff_iff]
  interval_cases a <;> interval_cases b <;>
    simp only [A, ind, nbX, nbY, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] <;>
    split_ifs <;>
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.false_eq_true, false_iff,
      iff_false, not_or] <;> omega

end SplitFam


namespace SplitFam
open CocompLex

/-! ## Transfer of one beat from size `k` to size `k+1` -/

lemma sepF_del (E1 E0 : List (ℕ × ℕ)) (kp : ℕ → Bool) (δ : ℕ → ℕ) (x u : ℕ) :
    ∀ V : List ℕ, (∀ d ∈ V, kp d = true → adj E1 d x = adj E0 (δ d) (δ x) ∧
        adj E1 d u = adj E0 (δ d) (δ u)) →
      (∀ d, sepF E1 V x u = some d → kp d = true) →
      sepF E0 ((V.filter kp).map δ) (δ x) (δ u) = (sepF E1 V x u).map δ
  | [], _, _ => rfl
  | d :: V, ha, hF => by
    have ih := sepF_del E1 E0 kp δ x u V (fun d hd => ha d (by simp [hd]))
    unfold sepF at ih hF ⊢
    by_cases hs : (adj E1 d x != adj E1 d u) = true
    · have hk : kp d = true := hF d (by simp [List.find?_cons, hs])
      obtain ⟨h1, h2⟩ := ha d (by simp) hk
      simp only [List.filter_cons, hk, if_true, List.map_cons, List.find?_cons, List.find?_cons]
      rw [← h1, ← h2]; simp [hs]
    · have hs' : (adj E1 d x != adj E1 d u) = false := by simpa using hs
      have ih' := ih (fun d' hd' => hF d' (by simp [List.find?_cons, hs', hd']))
      cases hk : kp d
      · simp only [List.filter_cons, hk, Bool.false_eq_true, if_false, List.find?_cons, hs']
        exact ih'
      · obtain ⟨h1, h2⟩ := ha d (by simp) hk
        simp only [List.filter_cons, hk, if_true, List.map_cons, List.find?_cons]
        rw [← h1, ← h2, hs']; simp only [hs']; exact ih'

lemma beat_transfer (E1 E0 : List (ℕ × ℕ)) (kp : ℕ → Bool) (δ : ℕ → ℕ) (σ1 σ0 τ0 : List ℕ)
    (A B : List ℕ) (x u : ℕ) (hu : u ∈ B) (hkx : kp x = true) (hku : kp u = true)
    (hτ : τ0 = ((A ++ x :: B).filter kp).map δ) (hcrit : CritL E0 σ0 τ0)
    (hadj : ∀ d ∈ A, kp d = true → adj E1 d x = adj E0 (δ d) (δ x) ∧
        adj E1 d u = adj E0 (δ d) (δ u))
    (hF : ∀ d, sepF E1 A x u = some d → kp d = true)
    (hσ : σ0.idxOf (δ u) < σ0.idxOf (δ x) → σ1.idxOf u < σ1.idxOf x) :
    BeatS E1 σ1 A x u := by
  have hsplit : τ0 = (A.filter kp).map δ ++ δ x :: (B.filter kp).map δ := by
    rw [hτ]; simp [List.filter_append, List.filter_cons, hkx]
  have hb := hcrit _ _ _ hsplit (δ u) (List.mem_map.2 ⟨u, List.mem_filter.2 ⟨hu, hku⟩, rfl⟩)
  have hs := sepF_del E1 E0 kp δ x u A hadj hF
  unfold BeatS at hb ⊢
  rw [hs] at hb
  rcases hb with ⟨d', hd', hda⟩ | ⟨hn, hi⟩
  · cases h : sepF E1 A x u with
    | none => rw [h] at hd'; cases hd'
    | some d =>
      rw [h] at hd'; simp at hd'; subst hd'
      left; refine ⟨d, rfl, ?_⟩
      have hdA : d ∈ A := List.mem_of_find?_eq_some h
      rw [(hadj d hdA (hF d h)).1]; exact hda
  · cases h : sepF E1 A x u with
    | none => right; exact ⟨rfl, hσ hi⟩
    | some d => rw [h] at hn; cases hn

/-! ## Order in a filtered and renumbered list -/

lemma idxOf_map_injOn (φ : ℕ → ℕ) (a : ℕ) :
    ∀ l : List ℕ, a ∈ l → (∀ y ∈ l, φ y = φ a → y = a) → (l.map φ).idxOf (φ a) = l.idxOf a
  | [], h, _ => by simp at h
  | y :: l, ha, hinj => by
    simp only [List.map_cons, List.idxOf_cons]
    by_cases h : y = a
    · subst h; simp
    · have hne : φ y ≠ φ a := fun e => h (hinj y (by simp) e)
      have ha' : a ∈ l := by simpa [Ne.symm h] using ha
      simp [h, hne, idxOf_map_injOn φ a l ha' (fun z hz => hinj z (by simp [hz]))]

lemma order_transfer (kp : ℕ → Bool) (δ : ℕ → ℕ) (σ1 : List ℕ) (x u : ℕ)
    (hx : x ∈ σ1) (hu : u ∈ σ1) (hkx : kp x = true) (hku : kp u = true)
    (hinj : ∀ y ∈ σ1, ∀ z ∈ σ1, kp y = true → kp z = true → δ y = δ z → y = z) :
    (((σ1.filter kp).map δ).idxOf (δ u) < ((σ1.filter kp).map δ).idxOf (δ x) ↔
      σ1.idxOf u < σ1.idxOf x) := by
  have hx' : x ∈ σ1.filter kp := List.mem_filter.2 ⟨hx, hkx⟩
  have hu' : u ∈ σ1.filter kp := List.mem_filter.2 ⟨hu, hku⟩
  have i1 := idxOf_map_injOn δ x _ hx' (fun y hy e => by
    rw [List.mem_filter] at hy; exact hinj y hy.1 x hx hy.2 hkx e)
  have i2 := idxOf_map_injOn δ u _ hu' (fun y hy e => by
    rw [List.mem_filter] at hy; exact hinj y hy.1 u hu hy.2 hku e)
  rw [i1, i2]
  exact idxOf_filter_lt kp σ1 x u hx hu hkx hku

/-! ## Injectivity of the renumbering on kept vertices -/

lemma del_inj (k : ℕ) (cut : ℕ → ℕ) (hcut : ∀ cl, cut cl ≤ k) (v w : ℕ) (hv : v < 3 * (k + 1))
    (hw : w < 3 * (k + 1)) (hkv : keep k cut v = true) (hkw : keep k cut w = true)
    (e : del k cut v = del k cut w) : v = w := by
  obtain ⟨cv, iv, hv'⟩ := vert_decomp (k + 1) v hv
  obtain ⟨cw, iw, hw'⟩ := vert_decomp (k + 1) w hw
  generalize cls (k + 1) v = a at *
  generalize idx (k + 1) v = i at *
  generalize cls (k + 1) w = b at *
  generalize idx (k + 1) w = j at *
  subst hv' hw'
  rw [keep_vert k cut a i cv iv] at hkv
  rw [keep_vert k cut b j cw iw] at hkw
  rw [del_vert k cut a i cv iv, del_vert k cut b j cw iw] at e
  have h0 := hcut 0; have h1 := hcut 1; have h2 := hcut 2
  simp only [bne_iff_ne, ne_eq] at hkv hkw
  interval_cases a <;> interval_cases b <;> split_ifs at e <;> omega

/-! ## Choosing the index to delete -/

lemma choose_c (L a b f : ℕ) : ∃ c, L ≤ c ∧ c ≤ L + 48 ∧ far a c ∧ far b c ∧ far f c := by
  unfold far
  by_cases h1 : (a + 8 ≤ L ∨ L + 9 ≤ a) ∧ (b + 8 ≤ L ∨ L + 9 ≤ b) ∧ (f + 8 ≤ L ∨ L + 9 ≤ f)
  · exact ⟨L, le_refl _, by omega, h1⟩
  by_cases h2 : (a + 8 ≤ L + 16 ∨ L + 16 + 9 ≤ a) ∧ (b + 8 ≤ L + 16 ∨ L + 16 + 9 ≤ b) ∧
      (f + 8 ≤ L + 16 ∨ L + 16 + 9 ≤ f)
  · exact ⟨L + 16, by omega, by omega, h2⟩
  by_cases h3 : (a + 8 ≤ L + 32 ∨ L + 32 + 9 ≤ a) ∧ (b + 8 ≤ L + 32 ∨ L + 32 + 9 ≤ b) ∧
      (f + 8 ≤ L + 32 ∨ L + 32 + 9 ≤ f)
  · exact ⟨L + 32, by omega, by omega, h3⟩
  refine ⟨L + 48, by omega, le_refl _, ?_⟩
  omega

end SplitFam


namespace SplitFam
open CocompLex

def Ps : ℕ → List Pc
  | 0 => P0 | 1 => P1 | 2 => P2 | 3 => P3 | _ => P4

def T (r k : ℕ) : List ℕ := evP k (Ps r)

def sh (r cl : ℕ) : ℕ := if (r = 1 ∨ r = 3) ∧ cl = 1 then 1 else if r = 2 ∧ cl = 2 then 1 else 0

def cutr (r c cl : ℕ) : ℕ := c + sh r cl

lemma cutr_cases (r c cl : ℕ) : cutr r c cl = c ∨ cutr r c cl = c + 1 := by
  unfold cutr sh; split_ifs <;> simp

set_option maxHeartbeats 0 in
lemma good_r (r : ℕ) (hr : r ≤ 4) (k c : ℕ) (h1 : 8 ≤ c) (h2 : c + 13 ≤ k) :
    ∀ p ∈ Ps r, goodP k (cutr r c) c p := by
  interval_cases r <;>
  simp only [Ps, P0, P1, P2, P3, P4, List.forall_mem_cons, List.forall_mem_nil, goodP, cutr, sh,
    and_true, implies_true, Bool.false_eq_true, Bool.true_eq_false, IsEmpty.forall_iff,
    forall_const, true_implies, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq] <;> norm_num <;> omega


def Pc.len (k : ℕ) : Pc → ℕ
  | .tok _ _ => 1
  | .run pat lo hi _ => pat.length * (hi.v k + 1 - lo.v k)

lemma runL_len (k : ℕ) (pat : List (ℕ × ℕ)) : ∀ js : List ℕ, (runL k pat js).length = js.length * pat.length
  | [] => by simp [runL]
  | j :: js => by
    have := runL_len k pat js
    simp only [runL, List.flatMap_cons, List.length_append, List.length_map] at this ⊢
    rw [this]; simp [Nat.succ_mul]; ring

lemma ev_len (k : ℕ) (p : Pc) : (p.ev k).length = p.len k := by
  cases p with
  | tok cl e => simp [Pc.ev, Pc.len]
  | run pat lo hi desc =>
    cases desc <;> simp [Pc.ev, Pc.len, runL_len, Nat.mul_comm]

lemma evP_cons (k : ℕ) (p : Pc) (P : List Pc) : evP k (p :: P) = p.ev k ++ evP k P := by
  simp [evP]

lemma evP_len (k : ℕ) : ∀ P : List Pc, (evP k P).length = (P.map (Pc.len k)).sum
  | [] => rfl
  | p :: P => by rw [evP_cons, List.length_append, ev_len, evP_len k P]; simp

set_option maxHeartbeats 0 in
lemma length_T (r : ℕ) (hr : r ≤ 4) (k : ℕ) (hk : 20 ≤ k) : (T r k).length = 3 * k := by
  unfold T; rw [evP_len]
  interval_cases r <;>
  simp only [Ps, P0, P1, P2, P3, P4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Pc.len, IE.v, List.length_cons, List.length_nil, ↓reduceIte, Bool.false_eq_true] <;> omega

lemma ev_bound (k : ℕ) (cut : ℕ → ℕ) (c : ℕ) (p : Pc) (h : goodP k cut c p) :
    ∀ v ∈ p.ev (k + 1), v < 3 * (k + 1) := by
  cases p with
  | tok cl e =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    intro v hv; simp [Pc.ev, IE.v] at hv; subst hv
    cases ht : e.top
    · have := h4 ht; simp; interval_cases cl <;> omega
    · have := h3 ht; simp; interval_cases cl <;> omega
  | run pat lo hi desc =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    intro v hv
    have key : ∀ js : List ℕ, (∀ j ∈ js, j ≤ k + 1 - hi.o) → v ∈ runL (k + 1) pat js → v < 3 * (k + 1) := by
      intro js hjs hv
      simp only [runL, List.mem_flatMap, List.mem_map] at hv
      obtain ⟨j, hj, q, hq, rfl⟩ := hv
      obtain ⟨q1, q2, q3⟩ := h5 q hq
      have := hjs j hj
      interval_cases hq1 : q.1 <;> omega
    simp only [Pc.ev, IE.v, h1, h2, Bool.false_eq_true, if_false, if_true] at hv
    cases desc
    · simp only [Bool.false_eq_true, if_false] at hv
      exact key _ (fun j hj => by simp [List.mem_range'] at hj; omega) hv
    · simp only [if_true] at hv
      exact key _ (fun j hj => by simp [List.mem_range'] at hj; omega) hv

lemma evP_bound (k : ℕ) (cut : ℕ → ℕ) (c : ℕ) (P : List Pc) (h : ∀ p ∈ P, goodP k cut c p) :
    ∀ v ∈ evP (k + 1) P, v < 3 * (k + 1) := by
  intro v hv
  simp only [evP, List.mem_flatMap] at hv
  obtain ⟨p, hp, hv⟩ := hv
  exact ev_bound k cut c p (h p hp) v hv

lemma mem_run (k : ℕ) (cut : ℕ → ℕ) (c : ℕ) (pat : List (ℕ × ℕ)) (lo hi : IE) (desc : Bool)
    (h : goodP k cut c (.run pat lo hi desc)) (q : ℕ × ℕ) (hq : q ∈ pat) :
    q.1 * (k + 1) + (c + q.2) ∈ (Pc.run pat lo hi desc).ev (k + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hc : c ∈ List.range' lo.o (k + 1 - hi.o + 1 - lo.o) := by rw [List.mem_range'_1]; omega
  have key : ∀ js : List ℕ, c ∈ js → q.1 * (k + 1) + (c + q.2) ∈ runL (k + 1) pat js := by
    intro js hjs
    simp only [runL, List.mem_flatMap, List.mem_map]
    exact ⟨c, hjs, q, hq, rfl⟩
  simp only [Pc.ev, IE.v, h1, h2, Bool.false_eq_true, if_false, if_true]
  cases desc
  · simp only [Bool.false_eq_true, if_false]; exact key _ hc
  · simp only [if_true]; exact key _ (by simpa using hc)

lemma del_lt (k : ℕ) (cut : ℕ → ℕ) (hcut : ∀ cl, cut cl ≤ k) (v : ℕ) (hv : v < 3 * (k + 1))
    (hk : keep k cut v = true) : del k cut v < 3 * k := by
  obtain ⟨cv, iv, hv'⟩ := vert_decomp (k + 1) v hv
  generalize cls (k + 1) v = a at *
  generalize idx (k + 1) v = i at *
  subst hv'
  rw [keep_vert k cut a i cv iv] at hk
  rw [del_vert k cut a i cv iv]
  have h0 := hcut 0; have h1 := hcut 1; have h2 := hcut 2
  simp only [bne_iff_ne, ne_eq] at hk
  interval_cases a <;> split_ifs <;> omega

lemma tmpl_del (r : ℕ) (hr : r ≤ 4) (k c : ℕ) (h1 : 8 ≤ c) (h2 : c + 13 ≤ k) :
    ((T r (k + 1)).filter (keep k (cutr r c))).map (del k (cutr r c)) = T r k :=
  evP_del k (cutr r c) c (Ps r) (good_r r hr k c h1 h2)

lemma run_wit (r : ℕ) (hr : r ≤ 4) (cl : ℕ) (hcl : cl ≤ 2) :
    ∃ pat lo hi desc, Pc.run pat lo hi desc ∈ Ps r ∧ (cl, sh r cl) ∈ pat := by
  interval_cases r <;> interval_cases cl
  · exact ⟨_, _, _, _, (List.getElem_mem (l := Ps 0) (n := 9) (by decide) : (.run [(0, 0)] ⟨false, 7⟩ ⟨true, 8⟩ false) ∈ Ps 0), by simp [sh]⟩
  · exact ⟨_, _, _, _, (List.getElem_mem (l := Ps 0) (n := 43) (by decide) : (.run [(2, 0), (1, 0)] ⟨false, 7⟩ ⟨true, 9⟩ false) ∈ Ps 0), by simp [sh]⟩
  · exact ⟨_, _, _, _, (List.getElem_mem (l := Ps 0) (n := 43) (by decide) : (.run [(2, 0), (1, 0)] ⟨false, 7⟩ ⟨true, 9⟩ false) ∈ Ps 0), by simp [sh]⟩
  · exact ⟨_, _, _, _, (List.getElem_mem (l := Ps 1) (n := 9) (by decide) : (.run [(0, 0)] ⟨false, 7⟩ ⟨true, 7⟩ true) ∈ Ps 1), by simp [sh]⟩
  · exact ⟨_, _, _, _, (List.getElem_mem (l := Ps 1) (n := 41) (by decide) : (.run [(2, 0), (1, 1)] ⟨false, 3⟩ ⟨true, 13⟩ true) ∈ Ps 1), by simp [sh]⟩
  · exact ⟨_, _, _, _, (List.getElem_mem (l := Ps 1) (n := 41) (by decide) : (.run [(2, 0), (1, 1)] ⟨false, 3⟩ ⟨true, 13⟩ true) ∈ Ps 1), by simp [sh]⟩
  · exact ⟨_, _, _, _, (List.getElem_mem (l := Ps 2) (n := 7) (by decide) : (.run [(0, 0)] ⟨false, 5⟩ ⟨true, 7⟩ false) ∈ Ps 2), by simp [sh]⟩
  · exact ⟨_, _, _, _, (List.getElem_mem (l := Ps 2) (n := 37) (by decide) : (.run [(1, 0), (2, 1)] ⟨false, 5⟩ ⟨true, 10⟩ false) ∈ Ps 2), by simp [sh]⟩
  · exact ⟨_, _, _, _, (List.getElem_mem (l := Ps 2) (n := 37) (by decide) : (.run [(1, 0), (2, 1)] ⟨false, 5⟩ ⟨true, 10⟩ false) ∈ Ps 2), by simp [sh]⟩
  · exact ⟨_, _, _, _, (List.getElem_mem (l := Ps 3) (n := 10) (by decide) : (.run [(0, 0)] ⟨false, 5⟩ ⟨true, 7⟩ true) ∈ Ps 3), by simp [sh]⟩
  · exact ⟨_, _, _, _, (List.getElem_mem (l := Ps 3) (n := 42) (by decide) : (.run [(2, 0), (1, 1)] ⟨false, 4⟩ ⟨true, 13⟩ true) ∈ Ps 3), by simp [sh]⟩
  · exact ⟨_, _, _, _, (List.getElem_mem (l := Ps 3) (n := 42) (by decide) : (.run [(2, 0), (1, 1)] ⟨false, 4⟩ ⟨true, 13⟩ true) ∈ Ps 3), by simp [sh]⟩
  · exact ⟨_, _, _, _, (List.getElem_mem (l := Ps 4) (n := 9) (by decide) : (.run [(0, 0)] ⟨false, 8⟩ ⟨true, 7⟩ false) ∈ Ps 4), by simp [sh]⟩
  · exact ⟨_, _, _, _, (List.getElem_mem (l := Ps 4) (n := 43) (by decide) : (.run [(2, 0), (1, 0)] ⟨false, 8⟩ ⟨true, 8⟩ false) ∈ Ps 4), by simp [sh]⟩
  · exact ⟨_, _, _, _, (List.getElem_mem (l := Ps 4) (n := 43) (by decide) : (.run [(2, 0), (1, 0)] ⟨false, 8⟩ ⟨true, 8⟩ false) ∈ Ps 4), by simp [sh]⟩

lemma perm_step (r : ℕ) (hr : r ≤ 4) (k : ℕ) (hk : 21 ≤ k) (h : (T r k).Perm (List.range (3 * k))) :
    (T r (k + 1)).Perm (List.range (3 * (k + 1))) := by
  have hg := good_r r hr k 8 (le_refl _) (by omega)
  have hcut : ∀ cl, cutr r 8 cl ≤ k := fun cl => by rcases cutr_cases r 8 cl with e | e <;> omega
  have hsub : List.range (3 * (k + 1)) ⊆ T r (k + 1) := by
    intro v hv
    rw [List.mem_range] at hv
    cases hkv : keep k (cutr r 8) v
    · -- the deleted vertices lie in the runs
      obtain ⟨cv, iv, hv'⟩ := vert_decomp (k + 1) v hv
      have hi : idx (k + 1) v = cutr r 8 (cls (k + 1) v) := by
        unfold keep at hkv; simpa using hkv
      obtain ⟨pat, lo, hi', desc, hp, hq⟩ := run_wit r hr (cls (k + 1) v) cv
      have := mem_run k (cutr r 8) 8 pat lo hi' desc (hg _ hp) _ hq
      simp only [cutr] at this hi
      rw [hv', hi]
      simp only [T, evP, List.mem_flatMap]
      exact ⟨_, hp, this⟩
    · have hd := del_lt k (cutr r 8) hcut v hv hkv
      have hm : del k (cutr r 8) v ∈ T r k := h.symm.subset (by simpa using hd)
      rw [← tmpl_del r hr k 8 (le_refl _) (by omega)] at hm
      obtain ⟨w, hw, e⟩ := List.mem_map.1 hm
      rw [List.mem_filter] at hw
      have hwb := evP_bound k (cutr r 8) 8 (Ps r) hg w hw.1
      have := del_inj k (cutr r 8) hcut w v hwb hv hw.2 hkv e
      rw [← this]; exact hw.1
  have hl : (T r (k + 1)).length = 3 * (k + 1) := length_T r hr (k + 1) (by omega)
  exact ((List.subperm_of_subset List.nodup_range hsub).perm_of_length_le (by simp [hl])).symm

end SplitFam


namespace SplitFam
open CocompLex

lemma far_keep (k c r : ℕ) (hck : c + 2 ≤ k) (v : ℕ) (hv : v < 3 * (k + 1)) (hf : far (idx (k + 1) v) c) :
    keep k (cutr r c) v = true := by
  unfold keep far at *
  rcases cutr_cases r c (cls (k + 1) v) with e | e <;> rw [e] <;> simp <;> omega

lemma far_del (k c r r' : ℕ) (v : ℕ) (hf : far (idx (k + 1) v) c) :
    del k (cutr r c) v = del k (cutr r' c) v := by
  unfold del far at *
  rcases cutr_cases r c (cls (k + 1) v) with e | e <;>
  rcases cutr_cases r' c (cls (k + 1) v) with e' | e' <;> rw [e, e'] <;> split_ifs <;> omega

lemma crit_step (r : ℕ) (hr : r < 4) (k : ℕ) (hk : 69 ≤ k)
    (hcrit : CritL (E k) (T r k) (T (r + 1) k))
    (hσ : (T r (k + 1)).Perm (List.range (3 * (k + 1))))
    (hτ : (T (r + 1) (k + 1)).Perm (List.range (3 * (k + 1)))) :
    CritL (E (k + 1)) (T r (k + 1)) (T (r + 1) (k + 1)) := by
  intro A x B hsplit u hu
  have hnd : (T (r + 1) (k + 1)).Nodup := hτ.nodup_iff.mpr List.nodup_range
  have hmem : ∀ v ∈ T (r + 1) (k + 1), v < 3 * (k + 1) := fun v hv => by
    simpa using hτ.subset hv
  have hxm : x ∈ T (r + 1) (k + 1) := by rw [hsplit]; simp
  have hum : u ∈ T (r + 1) (k + 1) := by rw [hsplit]; simp [hu]
  have hx := hmem x hxm
  have hub := hmem u hum
  have hxu : x ≠ u := by
    rintro rfl; rw [hsplit] at hnd
    have := (List.nodup_append.mp hnd).2.1; simp at this; exact this.1 hu
  set iF := match sepF (E (k + 1)) A x u with
    | some d => idx (k + 1) d
    | none => idx (k + 1) x with hiF
  obtain ⟨c, hc1, hc2, fx, fu, fF⟩ := choose_c 8 (idx (k + 1) x) (idx (k + 1) u) iF
  have hck : c + 13 ≤ k := by omega
  set kp := keep k (cutr (r + 1) c)
  set δ := del k (cutr (r + 1) c)
  have hcut : ∀ cl, cutr (r + 1) c cl = c ∨ cutr (r + 1) c cl = c + 1 := cutr_cases (r + 1) c
  apply beat_transfer (E (k + 1)) (E k) kp δ (T r (k + 1)) (T r k) (T (r + 1) k) A B x u hu
    (far_keep k c (r + 1) (by omega) x hx fx) (far_keep k c (r + 1) (by omega) u hub fu)
  · rw [← hsplit]; exact (tmpl_del (r + 1) (by omega) k c (by omega) hck).symm
  · exact hcrit
  · intro d hd hkd
    have hdb : d < 3 * (k + 1) := hmem d (by rw [hsplit]; simp [hd])
    rw [adjE, adjE]
    exact ⟨A_del k c _ hcut (by omega) (by omega) d x hdb hx hkd fx,
      A_del k c _ hcut (by omega) (by omega) d u hdb hub hkd fu⟩
  · intro d hd
    have hdA : d ∈ A := List.mem_of_find?_eq_some hd
    have hdb : d < 3 * (k + 1) := hmem d (by rw [hsplit]; simp [hdA])
    have : iF = idx (k + 1) d := by rw [hiF, hd]
    rw [this] at fF
    exact far_keep k c (r + 1) (by omega) d hdb fF
  · -- order in σ
    intro h
    have hxs : x ∈ T r (k + 1) := hσ.symm.subset (by simpa using hx)
    have hus : u ∈ T r (k + 1) := hσ.symm.subset (by simpa using hub)
    have hσb : ∀ v ∈ T r (k + 1), v < 3 * (k + 1) := fun v hv => by simpa using hσ.subset hv
    have hcutσ : ∀ cl, cutr r c cl ≤ k := fun cl => by rcases cutr_cases r c cl with e | e <;> omega
    have ht := order_transfer (keep k (cutr r c)) (del k (cutr r c)) (T r (k + 1)) x u hxs hus
      (far_keep k c r (by omega) x hx fx) (far_keep k c r (by omega) u hub fu)
      (fun y hy z hz hky hkz e => del_inj k (cutr r c) hcutσ y z (hσb y hy) (hσb z hz) hky hkz e)
    rw [tmpl_del r (by omega) k c (by omega) hck] at ht
    simp only [δ] at h
    rw [far_del k c (r + 1) r x fx, far_del k c (r + 1) r u fu] at h
    exact ht.mp h

def Valid (k : ℕ) : Prop :=
  (∀ r ≤ 4, (T r k).Perm (List.range (3 * k))) ∧ ∀ r < 4, CritL (E k) (T r k) (T (r + 1) k)

lemma valid_step (k : ℕ) (hk : 69 ≤ k) (h : Valid k) : Valid (k + 1) := by
  have hp : ∀ r ≤ 4, (T r (k + 1)).Perm (List.range (3 * (k + 1))) :=
    fun r hr => perm_step r hr k (by omega) (h.1 r hr)
  exact ⟨hp, fun r hr => crit_step r hr k hk (h.2 r hr) (hp r (by omega)) (hp (r + 1) (by omega))⟩

end SplitFam


namespace SplitFam
open CocompLex

/-! ## The rotation `i ↦ i + 1` of all three classes -/

def rot (k v : ℕ) : ℕ :=
  if v < 3 * k then cls k v * k + (if idx k v + 1 = k then 0 else idx k v + 1) else v

lemma rot_vert (k cl i : ℕ) (hcl : cl ≤ 2) (hi : i < k) :
    rot k (cl * k + i) = cl * k + (if i + 1 = k then 0 else i + 1) := by
  unfold rot; rw [cls_vert _ _ _ hcl hi, idx_vert _ _ _ hcl hi]
  rw [if_pos (by interval_cases cl <;> omega)]

def rotPc : Pc → Pc
  | .tok cl e => if e.top then (if e.o = 1 then .tok cl ⟨false, 0⟩ else .tok cl ⟨true, e.o - 1⟩)
      else .tok cl ⟨false, e.o + 1⟩
  | .run pat lo hi d => .run pat ⟨lo.top, lo.o + 1⟩ ⟨hi.top, hi.o - 1⟩ d

def goodR (k : ℕ) : Pc → Prop
  | .tok cl e => cl ≤ 2 ∧ (e.top = true → 1 ≤ e.o ∧ e.o ≤ k) ∧ (e.top = false → e.o + 1 < k)
  | .run pat lo hi _ => lo.top = false ∧ hi.top = true ∧ 2 ≤ hi.o ∧ lo.o + hi.o ≤ k ∧
      ∀ q ∈ pat, q.1 ≤ 2 ∧ q.2 + 2 ≤ hi.o

lemma runL_rot (k : ℕ) (pat : List (ℕ × ℕ)) (b : ℕ) (hp : ∀ q ∈ pat, q.1 ≤ 2 ∧ q.2 + 2 ≤ b) :
    ∀ js : List ℕ, (∀ j ∈ js, j + b ≤ k) →
      (runL k pat js).map (rot k) = runL k pat (js.map (· + 1))
  | [], _ => rfl
  | j :: js, h => by
    have ih := runL_rot k pat b hp js (fun j hj => h j (by simp [hj]))
    simp only [runL, List.flatMap_cons, List.map_append, List.map_cons] at ih ⊢
    rw [ih]; congr 1
    rw [List.map_map]; apply List.map_congr_left; intro q hq
    obtain ⟨h1, h2⟩ := hp q hq
    have := h j (by simp)
    simp only [Function.comp]
    rw [rot_vert k q.1 (j + q.2) h1 (by omega), if_neg (by omega)]; ring

lemma ev_rot (k : ℕ) (p : Pc) (h : goodR k p) : (p.ev k).map (rot k) = (rotPc p).ev k := by
  cases p with
  | tok cl e =>
    obtain ⟨h1, h2, h3⟩ := h
    cases ht : e.top
    · have := h3 ht
      simp only [Pc.ev, rotPc, IE.v, ht, Bool.false_eq_true, if_false, List.map_cons, List.map_nil]
      rw [rot_vert k cl e.o h1 (by omega), if_neg (by omega)]
    · obtain ⟨h4, h5⟩ := h2 ht
      simp only [Pc.ev, rotPc, IE.v, ht, if_true, List.map_cons, List.map_nil]
      rw [rot_vert k cl _ h1 (by omega)]
      by_cases ho : e.o = 1
      · simp only [ho, if_true, IE.v, Bool.false_eq_true, if_false]; rw [if_pos (by omega)]
      · simp only [ho, if_false, IE.v, if_true]; rw [if_neg (by omega)]; congr 1; omega
  | run pat lo hi d =>
    obtain ⟨h1, h2, h0, h3, hp⟩ := h
    have hb : ∀ j ∈ List.range' lo.o (k - hi.o + 1 - lo.o), j + hi.o ≤ k := by
      intro j hj; rw [List.mem_range'_1] at hj; omega
    have hr : (List.range' lo.o (k - hi.o + 1 - lo.o)).map (· + 1)
        = List.range' (lo.o + 1) (k - (hi.o - 1) + 1 - (lo.o + 1)) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2; simp; omega
    simp only [Pc.ev, rotPc, IE.v, h1, h2, Bool.false_eq_true, if_false, if_true]
    cases d
    · simp only [Bool.false_eq_true, if_false]
      rw [runL_rot k pat hi.o hp _ hb, hr]
    · simp only [if_true]
      rw [runL_rot k pat hi.o hp _ (fun j hj => hb j (by simpa using hj)), List.map_reverse, hr]

lemma evP_rot (k : ℕ) : ∀ P : List Pc, (∀ p ∈ P, goodR k p) →
    (evP k P).map (rot k) = evP k (P.map rotPc)
  | [], _ => rfl
  | p :: P, h => by
    rw [List.map_cons, evP_cons, evP_cons, List.map_append, ev_rot k p (h p (by simp)),
      evP_rot k P (fun q hq => h q (by simp [hq]))]

lemma P4_eq : P4 = P0.map rotPc := by rfl

set_option maxHeartbeats 0 in
lemma goodR_P0 (k : ℕ) (hk : 16 ≤ k) : ∀ p ∈ P0, goodR k p := by
  simp only [P0, List.forall_mem_cons, List.forall_mem_nil, goodR, and_true, implies_true,
    Bool.false_eq_true, Bool.true_eq_false, IsEmpty.forall_iff, forall_const, true_implies,
    List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] <;> norm_num <;> omega

lemma T4_rot (k : ℕ) (hk : 16 ≤ k) : T 4 k = (T 0 k).map (rot k) := by
  unfold T; simp only [Ps]; rw [evP_rot k P0 (goodR_P0 k hk), P4_eq]

/-! ## The rotation is an automorphism -/

lemma rot_inj (k : ℕ) (hk : 2 ≤ k) : Function.Injective (rot k) := by
  intro a b e
  by_cases ha : a < 3 * k <;> by_cases hb : b < 3 * k
  · obtain ⟨c1, i1, ea⟩ := vert_decomp k a ha
    obtain ⟨c2, i2, eb⟩ := vert_decomp k b hb
    generalize cls k a = x at *; generalize idx k a = i at *
    generalize cls k b = y at *; generalize idx k b = j at *
    subst ea eb
    rw [rot_vert k x i c1 i1, rot_vert k y j c2 i2] at e
    interval_cases x <;> interval_cases y <;> split_ifs at e <;> omega
  · obtain ⟨c1, i1, ea⟩ := vert_decomp k a ha
    have : rot k b = b := by unfold rot; simp [hb]
    rw [this] at e; rw [ea] at e; rw [rot_vert k _ _ c1 i1] at e
    interval_cases (cls k a) <;> split_ifs at e <;> omega
  · obtain ⟨c2, i2, eb⟩ := vert_decomp k b hb
    have : rot k a = a := by unfold rot; simp [ha]
    rw [this] at e; rw [eb] at e; rw [rot_vert k _ _ c2 i2] at e
    interval_cases (cls k b) <;> split_ifs at e <;> omega
  · unfold rot at e; simpa [ha, hb] using e

lemma rot_lt (k v : ℕ) (hv : v < 3 * k) : rot k v < 3 * k := by
  obtain ⟨c1, i1, ea⟩ := vert_decomp k v hv
  rw [ea, rot_vert k _ _ c1 i1]
  interval_cases (cls k v) <;> split_ifs <;> omega

set_option maxHeartbeats 0 in
lemma A_rot (k : ℕ) (hk : 7 ≤ k) (a b : ℕ) : A k (rot k a) (rot k b) = A k a b := by
  by_cases ha : a < 3 * k
  · by_cases hb : b < 3 * k
    · obtain ⟨c1, i1, ea⟩ := vert_decomp k a ha
      obtain ⟨c2, i2, eb⟩ := vert_decomp k b hb
      generalize cls k a = x at *; generalize idx k a = i at *
      generalize cls k b = y at *; generalize idx k b = j at *
      subst ea eb
      rw [rot_vert k x i c1 i1, rot_vert k y j c2 i2, Bool.eq_iff_iff]
      interval_cases x <;> interval_cases y <;>
        simp only [A, ind, nbX, nbY, List.any_cons, List.any_nil, Bool.or_false] <;>
        split_ifs <;>
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.false_eq_true, false_iff,
          iff_false, not_or, not_true_eq_false, not_false_eq_true, true_iff, iff_true] <;> omega
    · have e : rot k b = b := by unfold rot; simp [hb]
      rw [e]
      have h1 : A k (rot k a) b = false := by
        unfold A; split_ifs <;> first | rfl | omega
      have h2 : A k a b = false := by
        unfold A; split_ifs <;> first | rfl | omega
      rw [h1, h2]
  · have e : rot k a = a := by unfold rot; simp [ha]
    rw [e]
    have h1 : ∀ c, A k a c = false := fun c => by unfold A; split_ifs <;> first | rfl | omega
    rw [h1, h1]

end SplitFam


namespace SplitFam
open CocompLex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem base_perm : ∀ r ≤ 4, (T r 69).Perm (List.range (3 * 69)) := by
  intro r hr; interval_cases r <;> decide +kernel

theorem base_c0 : critB 69 (T 0 69) [] (T 1 69) = true := by decide +kernel
theorem base_c1 : critB 69 (T 1 69) [] (T 2 69) = true := by decide +kernel
theorem base_c2 : critB 69 (T 2 69) [] (T 3 69) = true := by decide +kernel
theorem base_c3 : critB 69 (T 3 69) [] (T 4 69) = true := by decide +kernel

theorem valid_base : Valid 69 := by
  refine ⟨base_perm, fun r hr => ?_⟩
  apply critL_of_critB
  interval_cases r
  · exact base_c0
  · exact base_c1
  · exact base_c2
  · exact base_c3

theorem valid_all (k : ℕ) (hk : 69 ≤ k) : Valid k := by
  induction k, hk using Nat.le_induction with
  | base => exact valid_base
  | succ k hk ih => exact valid_step k hk ih

end SplitFam


namespace SplitFam
open CocompLex
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem valid_16 : Valid 16 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_19 : Valid 19 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_23 : Valid 23 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_24 : Valid 24 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_27 : Valid 27 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_32 : Valid 32 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_34 : Valid 34 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_37 : Valid 37 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_41 : Valid 41 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_42 : Valid 42 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_45 : Valid 45 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_50 : Valid 50 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_53 : Valid 53 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_54 : Valid 54 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_59 : Valid 59 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_60 : Valid 60 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_63 : Valid 63 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_68 : Valid 68 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

end SplitFam


namespace SplitFam
open CocompLex
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem valid_17 : Valid 17 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_18 : Valid 18 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_21 : Valid 21 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_26 : Valid 26 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_29 : Valid 29 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_30 : Valid 30 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_33 : Valid 33 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_38 : Valid 38 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_40 : Valid 40 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_43 : Valid 43 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_47 : Valid 47 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_48 : Valid 48 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_51 : Valid 51 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_56 : Valid 56 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_58 : Valid 58 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_61 : Valid 61 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_64 : Valid 64 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_67 : Valid 67 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

end SplitFam


namespace SplitFam
open CocompLex
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem valid_20 : Valid 20 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_22 : Valid 22 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_25 : Valid 25 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_28 : Valid 28 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_31 : Valid 31 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_35 : Valid 35 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_36 : Valid 36 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_39 : Valid 39 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_44 : Valid 44 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_46 : Valid 46 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_49 : Valid 49 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_52 : Valid 52 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_55 : Valid 55 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_57 : Valid 57 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_62 : Valid 62 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_65 : Valid 65 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

theorem valid_66 : Valid 66 := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · interval_cases r <;> decide +kernel
  · apply critL_of_critB; interval_cases r <;> decide +kernel

end SplitFam


namespace SplitFam

theorem valid16 (k : ℕ) (hk : 16 ≤ k) : Valid k := by
  by_cases h : 69 ≤ k
  · exact valid_all k h
  · interval_cases k
    · exact valid_16
    · exact valid_17
    · exact valid_18
    · exact valid_19
    · exact valid_20
    · exact valid_21
    · exact valid_22
    · exact valid_23
    · exact valid_24
    · exact valid_25
    · exact valid_26
    · exact valid_27
    · exact valid_28
    · exact valid_29
    · exact valid_30
    · exact valid_31
    · exact valid_32
    · exact valid_33
    · exact valid_34
    · exact valid_35
    · exact valid_36
    · exact valid_37
    · exact valid_38
    · exact valid_39
    · exact valid_40
    · exact valid_41
    · exact valid_42
    · exact valid_43
    · exact valid_44
    · exact valid_45
    · exact valid_46
    · exact valid_47
    · exact valid_48
    · exact valid_49
    · exact valid_50
    · exact valid_51
    · exact valid_52
    · exact valid_53
    · exact valid_54
    · exact valid_55
    · exact valid_56
    · exact valid_57
    · exact valid_58
    · exact valid_59
    · exact valid_60
    · exact valid_61
    · exact valid_62
    · exact valid_63
    · exact valid_64
    · exact valid_65
    · exact valid_66
    · exact valid_67
    · exact valid_68

end SplitFam


namespace SplitFam
open CocompLex

/-! ## LexBFS⁺ commutes with a graph automorphism -/

lemma map_perm_range (n : ℕ) (φ : ℕ → ℕ) (hφ : Function.Injective φ) (hr : ∀ v < n, φ v < n)
    (l : List ℕ) (hl : l.Perm (List.range n)) : (l.map φ).Perm (List.range n) := by
  have h1 : ((List.range n).map φ).Perm (List.range n) := by
    have hs : (List.range n).map φ ⊆ List.range n := by
      intro v hv; obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv; simpa using hr w (by simpa using hw)
    exact (List.subperm_of_subset (List.nodup_range.map hφ) hs).perm_of_length_le (by simp)
  exact (hl.map φ).trans h1

lemma lexPlus_equiv (E0 : List (ℕ × ℕ)) (n : ℕ) (φ : ℕ → ℕ) (hφ : Function.Injective φ)
    (hr : ∀ v < n, φ v < n) (hadj : ∀ x y, adj E0 (φ x) (φ y) = adj E0 x y)
    (σ : List ℕ) (hσ : σ.Perm (List.range n)) :
    lexPlus E0 n (σ.map φ) = (lexPlus E0 n σ).map φ := by
  have hσ' := map_perm_range n φ hφ hr σ hσ
  obtain ⟨hτ, hC⟩ := lexPlus_crit E0 n σ (hσ.nodup_iff.mpr List.nodup_range)
    (fun x hx => hσ.symm.subset (by simpa using hx))
  obtain ⟨hτ', hC'⟩ := lexPlus_crit E0 n (σ.map φ) (hσ'.nodup_iff.mpr List.nodup_range)
    (fun x hx => hσ'.symm.subset (by simpa using hx))
  have hL := crit_to_critL E0 n σ _ (by rw [hτ.length_eq]; simp) hC
  have hL' := crit_to_critL E0 n _ _ (by rw [hτ'.length_eq]; simp) hC'
  have h2 := critL_map E0 E0 φ hφ σ _ (fun x _ y _ => hadj x y) hL
  exact critL_unique E0 (σ.map φ) _ [] _ (by simpa using hL') (by simpa using h2)
    (hτ'.trans (map_perm_range n φ hφ hr _ hτ).symm)

/-! ## The sweeps of the family -/

abbrev f (k : ℕ) : List ℕ → List ℕ := lexPlus (E k) (3 * k)

lemma sweep_step (k : ℕ) (hk : 16 ≤ k) (r : ℕ) (hr : r < 4) : f k (T r k) = T (r + 1) k := by
  have hv := valid16 k hk
  have hσ := hv.1 r (by omega)
  obtain ⟨hτ, hC⟩ := lexPlus_crit (E k) (3 * k) (T r k) (hσ.nodup_iff.mpr List.nodup_range)
    (fun x hx => hσ.symm.subset (by simpa using hx))
  have hL := crit_to_critL (E k) (3 * k) _ _ (by rw [hτ.length_eq]; simp) hC
  exact critL_unique (E k) (T r k) _ [] _ (by simpa using hL) (by simpa using hv.2 r hr)
    (hτ.trans (hv.1 (r + 1) (by omega)).symm)

lemma sweeps_upto (k : ℕ) (hk : 16 ≤ k) : ∀ r ≤ 4, (f k)^[r] (T 0 k) = T r k
  | 0, _ => rfl
  | r + 1, hr => by
    rw [Function.iterate_succ_apply', sweeps_upto k hk r (by omega), sweep_step k hk r (by omega)]

lemma rotit_inj (k : ℕ) (hk : 2 ≤ k) (m : ℕ) : Function.Injective (rot k)^[m] :=
  (rot_inj k hk).iterate m

lemma rotit_lt (k : ℕ) (m : ℕ) : ∀ v < 3 * k, (rot k)^[m] v < 3 * k := by
  induction m with
  | zero => intro v hv; simpa using hv
  | succ m ih => intro v hv; rw [Function.iterate_succ_apply']; exact rot_lt k _ (ih v hv)

lemma A_rotit (k : ℕ) (hk : 7 ≤ k) (m : ℕ) : ∀ a b, A k ((rot k)^[m] a) ((rot k)^[m] b) = A k a b := by
  induction m with
  | zero => intro a b; rfl
  | succ m ih => intro a b; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', A_rot k hk, ih]

lemma iter_equiv (k : ℕ) (hk : 7 ≤ k) (m : ℕ) :
    ∀ j σ, σ.Perm (List.range (3 * k)) → (f k)^[j] (σ.map (rot k)^[m]) = ((f k)^[j] σ).map (rot k)^[m]
  | 0, _, _ => rfl
  | j + 1, σ, hσ => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iter_equiv k hk m j σ hσ]
    have hp : ((f k)^[j] σ).Perm (List.range (3 * k)) := by
      clear iter_equiv
      induction j with
      | zero => exact hσ
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact (lexPlus_crit _ _ _ (ih.nodup_iff.mpr List.nodup_range)
          (fun x hx => ih.symm.subset (by simpa using hx))).1
    exact lexPlus_equiv (E k) (3 * k) _ (rotit_inj k (by omega) m) (rotit_lt k m)
      (fun x y => by rw [adjE]; exact A_rotit k hk m x y) _ hp

theorem sweeps_rot (k : ℕ) (hk : 16 ≤ k) :
    ∀ m r, r < 4 → (f k)^[4 * m + r] (T 0 k) = (T r k).map (rot k)^[m]
  | 0, r, hr => by simpa using sweeps_upto k hk r (by omega)
  | m + 1, r, hr => by
    have hT0 := (valid16 k hk).1 0 (by omega)
    rw [show 4 * (m + 1) + r = (4 * m + r) + 4 by ring, Function.iterate_add_apply,
      sweeps_upto k hk 4 (le_refl _), T4_rot k (by omega)]
    rw [show (T 0 k).map (rot k) = (T 0 k).map (rot k)^[1] by rfl, iter_equiv k (by omega) 1 _ _ hT0,
      sweeps_rot k hk m r hr, List.map_map, ← Function.iterate_add]
    congr 2; omega

/-! ## Rotating `m` times -/

lemma rotit_vert (k : ℕ) (hk : 2 ≤ k) (cl i : ℕ) (hcl : cl ≤ 2) (hi : i < k) :
    ∀ m, (rot k)^[m] (cl * k + i) = cl * k + (i + m) % k
  | 0 => by simp [Nat.mod_eq_of_lt hi]
  | m + 1 => by
    rw [Function.iterate_succ_apply', rotit_vert k hk cl i hcl hi m,
      rot_vert k cl _ hcl (Nat.mod_lt _ (by omega))]
    congr 1
    have h1 : (i + (m + 1)) % k = ((i + m) % k + 1) % k := by
      rw [← Nat.add_assoc, Nat.add_mod (i + m) 1 k, Nat.mod_eq_of_lt (show 1 < k by omega)]
    rw [h1]
    have := Nat.mod_lt (i + m) (show 0 < k by omega)
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact (Nat.mod_eq_of_lt (by omega : (i + m) % k + 1 < k)).symm

lemma T0_el (k : ℕ) : (T 0 k)[0]? = some k ∧ (T 0 k)[1]? = some 0 ∧ (T 0 k)[6]? = some 1 := by
  simp [T, Ps, P0, evP_cons, Pc.ev, IE.v]
lemma T1_el (k : ℕ) : (T 1 k)[0]? = some (k + (k - 6)) ∧ (T 1 k)[1]? = some (k - 1) := by
  simp [T, Ps, P1, evP_cons, Pc.ev, IE.v]
lemma T2_el (k : ℕ) : (T 2 k)[0]? = some (k + (k - 2)) ∧ (T 2 k)[1]? = some 3 := by
  simp [T, Ps, P2, evP_cons, Pc.ev, IE.v]
lemma T3_el (k : ℕ) : (T 3 k)[0]? = some (k + (k - 3)) ∧ (T 3 k)[6]? = some 3 := by
  simp [T, Ps, P3, evP_cons, Pc.ev, IE.v]


lemma mod_add_lt (k i m : ℕ) (hi : i < k) :
    (i + m) % k = if i + m % k < k then i + m % k else i + m % k - k := by
  have hk : 0 < k := by omega
  have := Nat.mod_lt m hk
  rw [Nat.add_mod, Nat.mod_eq_of_lt hi]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem period_exact (k : ℕ) (hk : 16 ≤ k) (j : ℕ) : (f k)^[j] (T 0 k) = T 0 k ↔ 4 * k ∣ j := by
  have hT0 := (valid16 k hk).1 0 (by omega)
  have hb : ∀ v ∈ T 0 k, v < 3 * k := fun v hv => by simpa using hT0.subset hv
  have hrot : ∀ m cl i, cl ≤ 2 → i < k → (rot k)^[m] (cl * k + i) = cl * k + (i + m) % k :=
    fun m cl i hcl hi => rotit_vert k (by omega) cl i hcl hi m
  constructor
  · intro h
    have hj : j = 4 * (j / 4) + j % 4 := (Nat.div_add_mod j 4).symm
    rw [hj, sweeps_rot k hk (j / 4) (j % 4) (Nat.mod_lt _ (by omega))] at h
    set m := j / 4 with hm
    have g : ∀ i, ((T (j % 4) k)[i]?).map (rot k)^[m] = (T 0 k)[i]? := fun i => by
      rw [← h, List.getElem?_map]
    have hmk := Nat.mod_lt m (show 0 < k by omega)
    obtain ⟨a0, a1, a6⟩ := T0_el k
    have hr4 : j % 4 < 4 := Nat.mod_lt _ (by omega)
    interval_cases hr : j % 4
    · have g0 := g 0
      rw [a0] at g0; simp only [Option.map_some, Option.some.injEq] at g0
      have e := hrot m 1 (0) (by omega) (by omega)
      simp only [one_mul, zero_mul, zero_add, add_zero] at e
      rw [e] at g0; (try rw [mod_add_lt k _ m (by omega)] at g0)
      have hm0 : m % k = 0 := by (try split_ifs at g0) <;> omega
      refine ⟨m / k, ?_⟩
      have := Nat.div_add_mod m k
      rw [hm0] at this
      rw [hj]; nlinarith
    · obtain ⟨b0, b1⟩ := T1_el k
      have g0 := g 0; have g1 := g 1
      rw [a0, b0] at g0; rw [a1, b1] at g1
      simp only [Option.map_some, Option.some.injEq] at g0 g1
      have e := hrot m 1 (k - 6) (by omega) (by omega)
      simp only [one_mul, zero_mul, zero_add, add_zero] at e
      rw [e] at g0; (try rw [mod_add_lt k _ m (by omega)] at g0)
      have e := hrot m 0 (k - 1) (by omega) (by omega)
      simp only [one_mul, zero_mul, zero_add, add_zero] at e
      rw [e] at g1; (try rw [mod_add_lt k _ m (by omega)] at g1)
      (try split_ifs at g0 g1) <;> omega
    · obtain ⟨b0, b1⟩ := T2_el k
      have g0 := g 0; have g1 := g 1
      rw [a0, b0] at g0; rw [a1, b1] at g1
      simp only [Option.map_some, Option.some.injEq] at g0 g1
      have e := hrot m 1 (k - 2) (by omega) (by omega)
      simp only [one_mul, zero_mul, zero_add, add_zero] at e
      rw [e] at g0; (try rw [mod_add_lt k _ m (by omega)] at g0)
      have e := hrot m 0 (3) (by omega) (by omega)
      simp only [one_mul, zero_mul, zero_add, add_zero] at e
      rw [e] at g1; (try rw [mod_add_lt k _ m (by omega)] at g1)
      (try split_ifs at g0 g1) <;> omega
    · obtain ⟨b0, b6⟩ := T3_el k
      have g0 := g 0; have g6 := g 6
      rw [a0, b0] at g0; rw [a6, b6] at g6
      simp only [Option.map_some, Option.some.injEq] at g0 g6
      have e := hrot m 1 (k - 3) (by omega) (by omega)
      simp only [one_mul, zero_mul, zero_add, add_zero] at e
      rw [e] at g0; (try rw [mod_add_lt k _ m (by omega)] at g0)
      have e := hrot m 0 (3) (by omega) (by omega)
      simp only [one_mul, zero_mul, zero_add, add_zero] at e
      rw [e] at g6; (try rw [mod_add_lt k _ m (by omega)] at g6)
      (try split_ifs at g0 g6) <;> omega
  · rintro ⟨t, rfl⟩
    have e : 4 * k * t = 4 * (k * t) + 0 := by ring
    rw [e, sweeps_rot k hk (k * t) 0 (by omega)]
    conv_rhs => rw [← List.map_id (T 0 k)]
    apply List.map_congr_left
    intro v hv
    obtain ⟨c1, i1, ev⟩ := vert_decomp k v (hb v hv)
    rw [ev, hrot _ _ _ c1 i1]
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i1]

/-! ## The graph -/

theorem family_clique (k : ℕ) : ∀ u < k, ∀ v < k, u ≠ v → adj (E k) u v = true := by
  intro u hu v hv huv; rw [adjE]; unfold A; simp [hu, hv, huv]

theorem family_indep (k : ℕ) : ∀ u v, k ≤ u → k ≤ v → adj (E k) u v = false := by
  intro u v hu hv; rw [adjE]; unfold A; split_ifs <;> first | rfl | omega

theorem family_connected (k : ℕ) (hk : 1 ≤ k) : (G (E k) (3 * k)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨0, by omega⟩, fun w => ?_⟩
  have hK : ∀ a b : Fin (3 * k), a ≠ b → a.val < k → b.val < k → (G (E k) (3 * k)).Reachable a b :=
    fun a b hab ha hb => ((G_adj _ _ _ _).mpr ⟨hab, family_clique k a.val ha b.val hb
      (fun e => hab (Fin.ext e))⟩).reachable
  have hK' : ∀ a : Fin (3 * k), a.val < k → (G (E k) (3 * k)).Reachable ⟨0, by omega⟩ a := by
    intro a ha
    by_cases h0 : a.val = 0
    · have : a = ⟨0, by omega⟩ := Fin.ext h0
      rw [this]
    · exact hK _ _ (fun e => h0 (by rw [← e])) (by simp; omega) ha
  by_cases hw : w.val < k
  · exact hK' w hw
  · -- w is X_i or Y_i, adjacent to K_i
    set i := if w.val < 2 * k then w.val - k else w.val - 2 * k with hi
    have hik : i < k := by have := w.isLt; simp only [hi]; split_ifs <;> omega
    have hadj : (G (E k) (3 * k)).Adj ⟨i, by omega⟩ w := by
      rw [G_adj]; refine ⟨fun e => hw (by rw [← e]; exact hik), ?_⟩
      rw [adjE]; unfold A ind nbX nbY
      have := w.isLt
      simp only [hi] at hik ⊢
      split_ifs <;> simp_all <;> omega
    exact (hK' _ hik).trans hadj.reachable

/-! ## Main theorem -/

/-- For every `k ≥ 16`, `E k` is a connected split graph on `3k` vertices (clique `0, …, k-1`,
independent set `k, …, 3k-1`), the ordering `T 0 k` is an ordering of its vertices, and the
LexBFS⁺ sweeps from `T 0 k` return to it exactly at the multiples of `4k`. -/
theorem split_family (k : ℕ) (hk : 16 ≤ k) :
    (∀ u < k, ∀ v < k, u ≠ v → adj (E k) u v = true) ∧
    (∀ u v, k ≤ u → k ≤ v → adj (E k) u v = false) ∧
    (G (E k) (3 * k)).Connected ∧
    (T 0 k).Perm (List.range (3 * k)) ∧
    ∀ j, (lexPlus (E k) (3 * k))^[j] (T 0 k) = T 0 k ↔ 4 * k ∣ j :=
  ⟨family_clique k, family_indep k, family_connected k (by omega), (valid16 k hk).1 0 (by omega),
    period_exact k hk⟩

end SplitFam


#print axioms SplitFam.split_family
