/-
  LexCycle is unbounded, and not bounded by any polynomial, on connected cocomparability graphs.

  AI-assisted proof (Claude).

  For every k ≥ 3, the graph G_k (cliques A, B, C, D indexed by ℤ_k, plus g and f) is a
  connected cocomparability graph on 4k+2 vertices, and the LexBFS⁺ sweeps from the
  cocomparability ordering S(1/4) have least period exactly 4k.

  Part 1 (namespace CocompLex): the LexBFS⁺ definitions copied verbatim from
  CocompLexCycle.lean (result 364), a certificate theorem `lexPlus_eq`, and its key form
  `crit_of_keys`.
  Part 2 (namespace LexFam): the vertex model of G_k over ℤ, the closed forms of the four
  orderings S(1/4), R(1/4), S(-1/4), R(-1/4), and the four sweep claims C1e, C2e, C1o, C2o,
  checked case by case (generated proof script; every case closed by `omega`).
  Part 3: transfer to vertex numbers, the shift, and the main theorems
  `lexcycle_family` and `lexcycle_unbounded`.
  Part 4 (section Conv): the converse of the certificate theorem (`lexPlus_crit`: the actual
  LexBFS⁺ output satisfies the pairwise criterion), uniqueness of orderings satisfying it, and the
  module lemma (`transfer`, `transfer_iter`): restricting a sweep to a module that is a shifted
  copy of another graph gives that graph's sweep.
  Part 5: the graph H (a universal vertex joined to disjoint copies of G_k) and the main theorems
  `lexcycle_H`, `lexcycle_superpoly` (every eventual period is divisible by 4·∏ p over the odd
  primes p ≤ m), `lexcycle_centralBinom` (k = 3, …, 2r: every eventual period P satisfies
  4^r ≤ 2r·P, on at most 32r² vertices) and `lexcycle_not_polynomial` (for every d, every
  eventual period exceeds n^d).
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

/-! ## Orderings given by key functions -/

section Keys
variable (E : List (ℕ × ℕ))

/-- `κ` is a bijection from `{0,…,n-1}` to itself. -/
structure GoodKey (n : ℕ) (κ : ℕ → ℕ) : Prop where
  lt : ∀ v < n, κ v < n
  inj : ∀ v w, v < n → w < n → κ v = κ w → v = w

lemma GoodKey.surj {n : ℕ} {κ : ℕ → ℕ} (h : GoodKey n κ) : ∀ r < n, ∃ v, v < n ∧ κ v = r := by
  intro r hr
  have hsub : (Finset.range n).image κ ⊆ Finset.range n := by
    intro x hx; simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
    obtain ⟨v, hv, rfl⟩ := hx; exact h.lt v hv
  have hcard : (Finset.range n).card ≤ ((Finset.range n).image κ).card := by
    rw [Finset.card_image_of_injOn]
    intro v hv w hw hvw; exact h.inj v w (by simpa using hv) (by simpa using hw) hvw
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : r ∈ (Finset.range n).image κ := by rw [heq]; simpa using hr
  simp only [Finset.mem_image, Finset.mem_range] at this
  exact this

noncomputable def invKey (n : ℕ) (κ : ℕ → ℕ) (r : ℕ) : ℕ :=
  if h : ∃ v, v < n ∧ κ v = r then Classical.choose h else 0

lemma invKey_spec {n : ℕ} {κ : ℕ → ℕ} (h : GoodKey n κ) (r : ℕ) (hr : r < n) :
    invKey n κ r < n ∧ κ (invKey n κ r) = r := by
  have hex := h.surj r hr
  unfold invKey; rw [dif_pos hex]; exact Classical.choose_spec hex

lemma invKey_key {n : ℕ} {κ : ℕ → ℕ} (h : GoodKey n κ) (v : ℕ) (hv : v < n) :
    invKey n κ (κ v) = v := by
  have := invKey_spec h (κ v) (h.lt v hv)
  exact h.inj _ _ this.1 hv this.2

/-- The ordering whose `r`-th vertex is the vertex of key `r`. -/
noncomputable def listOfKey (n : ℕ) (κ : ℕ → ℕ) : List ℕ := (List.range n).map (invKey n κ)

lemma listOfKey_length (n : ℕ) (κ : ℕ → ℕ) : (listOfKey n κ).length = n := by simp [listOfKey]

lemma listOfKey_get (n : ℕ) (κ : ℕ → ℕ) (r : ℕ) (hr : r < (listOfKey n κ).length) :
    (listOfKey n κ)[r] = invKey n κ r := by simp [listOfKey]

lemma listOfKey_mem {n : ℕ} {κ : ℕ → ℕ} (h : GoodKey n κ) (x : ℕ) :
    x ∈ listOfKey n κ ↔ x < n := by
  simp only [listOfKey, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact (invKey_spec h r hr).1
  · intro hx; exact ⟨κ x, h.lt x hx, invKey_key h x hx⟩

lemma listOfKey_nodup {n : ℕ} {κ : ℕ → ℕ} (h : GoodKey n κ) : (listOfKey n κ).Nodup := by
  unfold listOfKey
  apply List.Nodup.map_on _ List.nodup_range
  intro r hr s hs hrs
  simp only [List.mem_range] at hr hs
  have a := (invKey_spec h r hr).2; have b := (invKey_spec h s hs).2
  rw [hrs] at a; omega

lemma listOfKey_idxOf {n : ℕ} {κ : ℕ → ℕ} (h : GoodKey n κ) (v : ℕ) (hv : v < n) :
    (listOfKey n κ).idxOf v = κ v := by
  have hl : κ v < (listOfKey n κ).length := by rw [listOfKey_length]; exact h.lt v hv
  have hg : (listOfKey n κ)[κ v] = v := by rw [listOfKey_get]; exact invKey_key h v hv
  conv_lhs => rw [← hg]
  exact List.Nodup.idxOf_getElem (listOfKey_nodup h) _ hl

/-- Key form of the certificate. Every separator before `a` that favours `b` is preceded by
one that favours `a`; and if nothing before `a` separates them, `a` is later in `σ`. -/
def KBeat (n : ℕ) (κσ κτ : ℕ → ℕ) (a b : ℕ) : Prop :=
  (∀ d < n, κτ d < κτ a → adj E d b = true → adj E d a = false →
      ∃ e < n, κτ e < κτ d ∧ adj E e a = true ∧ adj E e b = false) ∧
  ((∀ d < n, κτ d < κτ a → adj E d a = adj E d b) → κσ b < κσ a)

theorem crit_of_keys {n : ℕ} {κσ κτ : ℕ → ℕ} (hσ : GoodKey n κσ) (hτ : GoodKey n κτ)
    (H : ∀ a b, a < n → b < n → κτ a < κτ b → KBeat E n κσ κτ a b) :
    Crit E n (listOfKey n κσ) (listOfKey n κτ) := by
  intro t ht u hu
  set τ := listOfKey n κτ
  have hlen : τ.length = n := listOfKey_length n κτ
  have hta : τ[t] = invKey n κτ t := listOfKey_get n κτ t ht
  obtain ⟨han, hka⟩ := invKey_spec hτ t (by omega)
  rw [hta]
  set a := invKey n κτ t
  -- facts about u
  obtain ⟨i, hi, hui⟩ := List.mem_iff_getElem.mp hu
  simp only [List.length_drop] at hi
  rw [List.getElem_drop, listOfKey_get] at hui
  obtain ⟨hun, hku⟩ := invKey_spec hτ (t + 1 + i) (by omega)
  rw [hui] at hun hku
  -- membership in the prefix
  have htake : ∀ x, x ∈ τ.take t ↔ x < n ∧ κτ x < t := by
    intro x
    constructor
    · intro hx
      obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hx
      simp only [List.length_take] at hj
      rw [List.getElem_take, listOfKey_get] at hxj
      obtain ⟨h1, h2⟩ := invKey_spec hτ j (by omega)
      rw [hxj] at h1 h2; exact ⟨h1, by omega⟩
    · rintro ⟨hx, hkx⟩
      apply List.mem_iff_getElem.mpr
      refine ⟨κτ x, by simp; omega, ?_⟩
      rw [List.getElem_take, listOfKey_get]; exact invKey_key hτ x hx
  have hV : (τ.take t).length ≤ n := by simp; omega
  have hcmp := lab_cmp E (τ.take t) n a u hV
  have hKB := H a u han hun (by omega)
  unfold Beat
  rcases hs : sepF E (τ.take t) a u with _ | d
  · right
    refine ⟨hcmp.2.mpr hs, ?_⟩
    rw [listOfKey_idxOf hσ u hun, listOfKey_idxOf hσ a han]
    apply hKB.2
    intro d hd hkd
    unfold sepF at hs
    have := List.find?_eq_none.mp hs d ((htake d).2 ⟨hd, by omega⟩)
    revert this; cases adj E d a <;> cases adj E d u <;> simp
  · left
    apply hcmp.1.mpr
    refine ⟨d, hs, ?_⟩
    unfold sepF at hs
    obtain ⟨hpred, j, hj, hdj, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hs
    simp only [List.length_take] at hj
    rw [List.getElem_take, listOfKey_get] at hdj
    obtain ⟨hdn, hkd⟩ := invKey_spec hτ j (by omega)
    rw [hdj] at hdn hkd
    by_contra hna
    have hna' : adj E d a = false := by simpa using hna
    have hdu : adj E d u = true := by
      revert hpred; rw [hna']; cases adj E d u <;> simp
    obtain ⟨e, hen, hke, hea, heu⟩ := hKB.1 d hdn (by omega) hdu hna'
    have hb := hbefore (κτ e) (by omega)
    rw [List.getElem_take, listOfKey_get, invKey_key hτ e hen] at hb
    simp [hea, heu] at hb

end Keys

end CocompLex


set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LexFam

/-- Vertices of `G_k`: four cliques `A, B, C, D` indexed by `ℤ_k` (as `0,…,k-1`), and `f`, `g`. -/
inductive Vx where
  | A (i : ℤ) | B (i : ℤ) | C (i : ℤ) | D (i : ℤ) | f | g
  deriving DecidableEq

open Vx

variable (k : ℤ)

def Val : Vx → Prop
  | A i => 0 ≤ i ∧ i < k
  | B i => 0 ≤ i ∧ i < k
  | C i => 0 ≤ i ∧ i < k
  | D i => 0 ≤ i ∧ i < k
  | f => True
  | g => True

/-! Index arithmetic mod `k`, ranks by circular distance, and the closed-form positions. -/

def nx (x : ℤ) : ℤ := if x + 1 = k then 0 else x + 1
lemma nx.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x + 1 = k ∧ nx k x = 0) ∨
    (x + 1 ≠ k ∧ nx k x = x + 1) := by
  simp only [nx]; split_ifs at * <;> (try split_ifs at *) <;> omega

def pr (x : ℤ) : ℤ := if x = 0 then k - 1 else x - 1
lemma pr.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x = 0 ∧ pr k x = k - 1) ∨
    (x ≠ 0 ∧ pr k x = x - 1) := by
  simp only [pr]; split_ifs at * <;> (try split_ifs at *) <;> omega

def r1 (x : ℤ) : ℤ := if x = 0 then 0 else if 2 * x ≤ k then 2 * x - 1 else 2 * (k - x)
lemma r1.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x = 0 ∧ r1 k x = 0) ∨
    (x ≠ 0 ∧ 2 * x ≤ k ∧ r1 k x = 2 * x - 1) ∨
    (x ≠ 0 ∧ ¬ 2 * x ≤ k ∧ r1 k x = 2 * (k - x)) := by
  simp only [r1]; split_ifs at * <;> (try split_ifs at *) <;> omega

def rm1 (x : ℤ) : ℤ := if x = 0 then 0 else if 2 * (k - x) ≤ k then 2 * (k - x) - 1 else 2 * x
lemma rm1.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x = 0 ∧ rm1 k x = 0) ∨
    (x ≠ 0 ∧ 2 * (k - x) ≤ k ∧ rm1 k x = 2 * (k - x) - 1) ∨
    (x ≠ 0 ∧ ¬ 2 * (k - x) ≤ k ∧ rm1 k x = 2 * x) := by
  simp only [rm1]; split_ifs at * <;> (try split_ifs at *) <;> omega

def r1n (x : ℤ) : ℤ := r1 k (nx k x)
lemma r1n.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x + 1 = k ∧ r1n k x = 0) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ 2 * (x + 1) ≤ k ∧ r1n k x = 2 * (x + 1) - 1) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ ¬ 2 * (x + 1) ≤ k ∧ r1n k x = 2 * (k - (x + 1))) := by
  simp only [r1n, nx, r1]; split_ifs at * <;> (try split_ifs at *) <;> omega

def rm1n (x : ℤ) : ℤ := rm1 k (nx k x)
lemma rm1n.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x + 1 = k ∧ rm1n k x = 0) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ 2 * (k - (x + 1)) ≤ k ∧ rm1n k x = 2 * (k - (x + 1)) - 1) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ ¬ 2 * (k - (x + 1)) ≤ k ∧ rm1n k x = 2 * (x + 1)) := by
  simp only [rm1n, nx, rm1]; split_ifs at * <;> (try split_ifs at *) <;> omega

def r1nn (x : ℤ) : ℤ := r1 k (nx k (nx k x))
lemma r1nn.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x + 1 = k ∧ (0) + 1 ≠ k ∧ 2 * ((0) + 1) ≤ k ∧ r1nn k x = 2 * ((0) + 1) - 1) ∨
    (x + 1 ≠ k ∧ (x + 1) + 1 = k ∧ r1nn k x = 0) ∨
    (x + 1 ≠ k ∧ (x + 1) + 1 ≠ k ∧ ((x + 1) + 1) ≠ 0 ∧ 2 * ((x + 1) + 1) ≤ k ∧ r1nn k x = 2 * ((x + 1) + 1) - 1) ∨
    (x + 1 ≠ k ∧ (x + 1) + 1 ≠ k ∧ ((x + 1) + 1) ≠ 0 ∧ ¬ 2 * ((x + 1) + 1) ≤ k ∧ r1nn k x = 2 * (k - ((x + 1) + 1))) := by
  simp only [r1nn, nx, r1]; split_ifs at * <;> (try split_ifs at *) <;> omega

def mA (x : ℤ) : ℤ := if x = 0 then 3 * k else if x = 1 then 3 * k + 1 else 3 * k + 1 + x
def mB (x : ℤ) : ℤ := if x + 2 ≤ k then 2 * x + 2 else 2 * k - 1
def mC (x : ℤ) : ℤ := if x = 0 then 0 else 2 * x - 1
def reA (x : ℤ) : ℤ := mA k (k - 1 - rm1 k x)
lemma reA.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x = 0 ∧ (k - 1 - (0)) ≠ 0 ∧ (k - 1 - (0)) ≠ 1 ∧ reA k x = 3 * k + 1 + (k - 1 - (0))) ∨
    (x ≠ 0 ∧ 2 * (k - x) ≤ k ∧ (k - 1 - (2 * (k - x) - 1)) = 0 ∧ reA k x = 3 * k) ∨
    (x ≠ 0 ∧ 2 * (k - x) ≤ k ∧ (k - 1 - (2 * (k - x) - 1)) = 1 ∧ reA k x = 3 * k + 1) ∨
    (x ≠ 0 ∧ 2 * (k - x) ≤ k ∧ (k - 1 - (2 * (k - x) - 1)) ≠ 0 ∧ (k - 1 - (2 * (k - x) - 1)) ≠ 1 ∧ reA k x = 3 * k + 1 + (k - 1 - (2 * (k - x) - 1))) ∨
    (x ≠ 0 ∧ ¬ 2 * (k - x) ≤ k ∧ (k - 1 - (2 * x)) = 0 ∧ reA k x = 3 * k) ∨
    (x ≠ 0 ∧ ¬ 2 * (k - x) ≤ k ∧ (k - 1 - (2 * x)) = 1 ∧ reA k x = 3 * k + 1) ∨
    (x ≠ 0 ∧ ¬ 2 * (k - x) ≤ k ∧ (k - 1 - (2 * x)) ≠ 0 ∧ (k - 1 - (2 * x)) ≠ 1 ∧ reA k x = 3 * k + 1 + (k - 1 - (2 * x))) := by
  simp only [reA, mA, rm1]; split_ifs at * <;> (try split_ifs at *) <;> omega

def reB (x : ℤ) : ℤ := k + mB k (k - 1 - r1n k x)
lemma reB.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x + 1 = k ∧ ¬ (k - 1 - (0)) + 2 ≤ k ∧ reB k x = k + (2 * k - 1)) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ 2 * (x + 1) ≤ k ∧ (k - 1 - (2 * (x + 1) - 1)) + 2 ≤ k ∧ reB k x = k + (2 * (k - 1 - (2 * (x + 1) - 1)) + 2)) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ ¬ 2 * (x + 1) ≤ k ∧ (k - 1 - (2 * (k - (x + 1)))) + 2 ≤ k ∧ reB k x = k + (2 * (k - 1 - (2 * (k - (x + 1)))) + 2)) := by
  simp only [reB, mB, r1n, r1, nx]; split_ifs at * <;> (try split_ifs at *) <;> omega

def reC (x : ℤ) : ℤ := k + mC (k - 1 - rm1n k x)
lemma reC.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x + 1 = k ∧ (k - 1 - (0)) ≠ 0 ∧ reC k x = k + (2 * (k - 1 - (0)) - 1)) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ 2 * (k - (x + 1)) ≤ k ∧ (k - 1 - (2 * (k - (x + 1)) - 1)) = 0 ∧ reC k x = k + (0)) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ 2 * (k - (x + 1)) ≤ k ∧ (k - 1 - (2 * (k - (x + 1)) - 1)) ≠ 0 ∧ reC k x = k + (2 * (k - 1 - (2 * (k - (x + 1)) - 1)) - 1)) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ ¬ 2 * (k - (x + 1)) ≤ k ∧ (k - 1 - (2 * (x + 1))) = 0 ∧ reC k x = k + (0)) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ ¬ 2 * (k - (x + 1)) ≤ k ∧ (k - 1 - (2 * (x + 1))) ≠ 0 ∧ reC k x = k + (2 * (k - 1 - (2 * (x + 1))) - 1)) := by
  simp only [reC, mC, rm1n, rm1, nx]; split_ifs at * <;> (try split_ifs at *) <;> omega

def roA (x : ℤ) : ℤ := mA k (k - 1 - r1n k x)
lemma roA.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x + 1 = k ∧ (k - 1 - (0)) ≠ 0 ∧ (k - 1 - (0)) ≠ 1 ∧ roA k x = 3 * k + 1 + (k - 1 - (0))) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ 2 * (x + 1) ≤ k ∧ (k - 1 - (2 * (x + 1) - 1)) = 0 ∧ roA k x = 3 * k) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ 2 * (x + 1) ≤ k ∧ (k - 1 - (2 * (x + 1) - 1)) = 1 ∧ roA k x = 3 * k + 1) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ 2 * (x + 1) ≤ k ∧ (k - 1 - (2 * (x + 1) - 1)) ≠ 0 ∧ (k - 1 - (2 * (x + 1) - 1)) ≠ 1 ∧ roA k x = 3 * k + 1 + (k - 1 - (2 * (x + 1) - 1))) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ ¬ 2 * (x + 1) ≤ k ∧ (k - 1 - (2 * (k - (x + 1)))) = 0 ∧ roA k x = 3 * k) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ ¬ 2 * (x + 1) ≤ k ∧ (k - 1 - (2 * (k - (x + 1)))) = 1 ∧ roA k x = 3 * k + 1) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ ¬ 2 * (x + 1) ≤ k ∧ (k - 1 - (2 * (k - (x + 1)))) ≠ 0 ∧ (k - 1 - (2 * (k - (x + 1)))) ≠ 1 ∧ roA k x = 3 * k + 1 + (k - 1 - (2 * (k - (x + 1))))) := by
  simp only [roA, mA, r1n, r1, nx]; split_ifs at * <;> (try split_ifs at *) <;> omega

def roB (x : ℤ) : ℤ := k + mB k (k - 1 - rm1n k x)
lemma roB.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x + 1 = k ∧ ¬ (k - 1 - (0)) + 2 ≤ k ∧ roB k x = k + (2 * k - 1)) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ 2 * (k - (x + 1)) ≤ k ∧ (k - 1 - (2 * (k - (x + 1)) - 1)) + 2 ≤ k ∧ roB k x = k + (2 * (k - 1 - (2 * (k - (x + 1)) - 1)) + 2)) ∨
    (x + 1 ≠ k ∧ (x + 1) ≠ 0 ∧ ¬ 2 * (k - (x + 1)) ≤ k ∧ (k - 1 - (2 * (x + 1))) + 2 ≤ k ∧ roB k x = k + (2 * (k - 1 - (2 * (x + 1))) + 2)) := by
  simp only [roB, mB, rm1n, rm1, nx]; split_ifs at * <;> (try split_ifs at *) <;> omega

def roC (x : ℤ) : ℤ := k + mC (k - 1 - r1nn k x)
lemma roC.spec (x : ℤ) : x < 0 ∨ k ≤ x ∨ k < 3 ∨
    (x + 1 = k ∧ (0) + 1 ≠ k ∧ 2 * ((0) + 1) ≤ k ∧ (k - 1 - (2 * ((0) + 1) - 1)) ≠ 0 ∧ roC k x = k + (2 * (k - 1 - (2 * ((0) + 1) - 1)) - 1)) ∨
    (x + 1 ≠ k ∧ (x + 1) + 1 = k ∧ (k - 1 - (0)) ≠ 0 ∧ roC k x = k + (2 * (k - 1 - (0)) - 1)) ∨
    (x + 1 ≠ k ∧ (x + 1) + 1 ≠ k ∧ ((x + 1) + 1) ≠ 0 ∧ 2 * ((x + 1) + 1) ≤ k ∧ (k - 1 - (2 * ((x + 1) + 1) - 1)) = 0 ∧ roC k x = k + (0)) ∨
    (x + 1 ≠ k ∧ (x + 1) + 1 ≠ k ∧ ((x + 1) + 1) ≠ 0 ∧ 2 * ((x + 1) + 1) ≤ k ∧ (k - 1 - (2 * ((x + 1) + 1) - 1)) ≠ 0 ∧ roC k x = k + (2 * (k - 1 - (2 * ((x + 1) + 1) - 1)) - 1)) ∨
    (x + 1 ≠ k ∧ (x + 1) + 1 ≠ k ∧ ((x + 1) + 1) ≠ 0 ∧ ¬ 2 * ((x + 1) + 1) ≤ k ∧ (k - 1 - (2 * (k - ((x + 1) + 1)))) = 0 ∧ roC k x = k + (0)) ∨
    (x + 1 ≠ k ∧ (x + 1) + 1 ≠ k ∧ ((x + 1) + 1) ≠ 0 ∧ ¬ 2 * ((x + 1) + 1) ≤ k ∧ (k - 1 - (2 * (k - ((x + 1) + 1)))) ≠ 0 ∧ roC k x = k + (2 * (k - 1 - (2 * (k - ((x + 1) + 1)))) - 1)) := by
  simp only [roC, mC, r1nn, r1, nx]; split_ifs at * <;> (try split_ifs at *) <;> omega

section Tac
open Lean Meta Elab Tactic

partial def collectSpecs (names : Array Name) (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc :=
    match e.getAppFn with
    | .const n _ =>
      if names.contains n && e.getAppNumArgs == 2 && !e.hasLooseBVars &&
          !acc.contains e then acc.push e else acc
    | _ => acc
  match e with
  | .app fn a => collectSpecs names a (collectSpecs names fn acc)
  | .lam _ t b _ => collectSpecs names b (collectSpecs names t acc)
  | .forallE _ t b _ => collectSpecs names b (collectSpecs names t acc)
  | .mdata _ b => collectSpecs names b acc
  | _ => acc

/-- Add the case-split specification of every `nx, pr, r1, rm1, mC, mB, mA` application. -/
elab "addspecs" : tactic => withMainContext do
  let names := #[``nx, ``pr, ``r1, ``rm1, ``r1n, ``rm1n, ``r1nn, ``reA, ``reB, ``reC, ``roA, ``roB, ``roC]
  let mut acc : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    acc := collectSpecs names (← instantiateMVars d.type) acc
  acc := collectSpecs names (← instantiateMVars (← getMainTarget)) acc
  for e in acc do
    let .const n _ := e.getAppFn | continue
    let pf ← mkAppM (n ++ `spec) e.getAppArgs
    let t ← inferType pf
    let g ← getMainGoal
    let (_, g') ← (← g.assert `hspec t pf).intro1P
    replaceMainGoal [g']

end Tac

/-- Adjacency in `G_k`. -/
def ad : Vx → Vx → Bool
  | A i, A j => decide (i ≠ j)
  | A i, B j => decide ((i = j + 1 ∧ j + 1 ≠ k ∨ i = 0 ∧ j + 1 = k))
  | A i, C j => decide ((i = j + 1 ∧ j + 1 ≠ k ∨ i = 0 ∧ j + 1 = k))
  | A i, D j => decide (False)
  | A i, f => decide (False)
  | A i, g => decide (True)
  | B i, A j => decide ((j = i + 1 ∧ i + 1 ≠ k ∨ j = 0 ∧ i + 1 = k))
  | B i, B j => decide (i ≠ j)
  | B i, C j => decide (True)
  | B i, D j => decide (i = j)
  | B i, f => decide (False)
  | B i, g => decide (True)
  | C i, A j => decide ((j = i + 1 ∧ i + 1 ≠ k ∨ j = 0 ∧ i + 1 = k))
  | C i, B j => decide (True)
  | C i, C j => decide (i ≠ j)
  | C i, D j => decide ((j = i ∨ j = i + 1 ∧ i + 1 ≠ k ∨ j = 0 ∧ i + 1 = k))
  | C i, f => decide (False)
  | C i, g => decide (False)
  | D i, A j => decide (False)
  | D i, B j => decide (i = j)
  | D i, C j => decide ((i = j ∨ i = j + 1 ∧ j + 1 ≠ k ∨ i = 0 ∧ j + 1 = k))
  | D i, D j => decide (i ≠ j)
  | D i, f => decide (False)
  | D i, g => decide (False)
  | f, A j => decide (False)
  | f, B j => decide (False)
  | f, C j => decide (False)
  | f, D j => decide (False)
  | f, f => decide (False)
  | f, g => decide (True)
  | g, A j => decide (True)
  | g, B j => decide (True)
  | g, C j => decide (False)
  | g, D j => decide (False)
  | g, f => decide (True)
  | g, g => decide (False)

/-- The ordering `S(1/4)` as positions. -/
def SE : Vx → ℤ
  | A i => 2 + r1 k i
  | B i => 2 + k + r1n k i
  | C i => 2 + 2 * k + r1n k i
  | D i => 2 + 3 * k + r1n k i
  | f => 0
  | g => 1

/-- The ordering `R(1/4)`. -/
def RE : Vx → ℤ
  | A i => reA k i
  | B i => reB k i
  | C i => reC k i
  | D i => k - 1 - r1n k i
  | f => 4 * k + 1
  | g => 3 * k + 2

/-- The ordering `S(-1/4)`. -/
def SO : Vx → ℤ
  | A i => 2 + rm1 k i
  | B i => 2 + k + rm1n k i
  | C i => 2 + 2 * k + rm1n k i
  | D i => 2 + 3 * k + rm1n k i
  | f => 0
  | g => 1

/-- The ordering `R(-1/4)`. -/
def RO : Vx → ℤ
  | A i => roA k i
  | B i => roB k i
  | C i => roC k i
  | D i => k - 1 - rm1n k i
  | f => 4 * k + 1
  | g => 3 * k + 2

/-- `S(1/4)` after the shift `X_i ↦ X_{i+1}`. -/
def SSH : Vx → ℤ
  | A i => 2 + r1n k i
  | B i => 2 + k + r1nn k i
  | C i => 2 + 2 * k + r1nn k i
  | D i => 2 + 3 * k + r1nn k i
  | f => 0
  | g => 1

/-- Key form of the LexBFS⁺ certificate for one pair `a` (earlier) and `b`. -/
def KBp (ks kt : Vx → ℤ) (a b : Vx) : Prop :=
  kt a < kt b →
  (∀ d, Val k d → kt d < kt a → ad k d b = true → ad k d a = false →
      ∃ e, Val k e ∧ kt e < kt d ∧ ad k e a = true ∧ ad k e b = false) ∧
  ((∀ d, Val k d → kt d < kt a → ad k d a = ad k d b) → ks b < ks a)

def KB (ks kt : Vx → ℤ) : Prop := ∀ a b, Val k a → Val k b → KBp k ks kt a b


set_option maxHeartbeats 0 in
theorem C1e_AA (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (A i) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      by_contra H
      have h0 : ¬ (Val k (C (pr k i)) ∧ (RE k) (C (pr k i)) < (RE k) (B j) ∧ ad k (C (pr k i)) (A i) = true ∧ ad k (C (pr k i)) (A l) = false) := fun h => H ⟨(C (pr k i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      by_contra H
      have h0 : ¬ (Val k (C (pr k i)) ∧ (RE k) (C (pr k i)) < (RE k) (C j) ∧ ad k (C (pr k i)) (A i) = true ∧ ad k (C (pr k i)) (A l) = false) := fun h => H ⟨(C (pr k i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    have h0 : Val k (B (pr k i)) → (RE k) (B (pr k i)) < (RE k) (A i) → ad k (B (pr k i)) (A i) = ad k (B (pr k i)) (A l) := H _
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_AB (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (A i) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_AC (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (A i) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_AD (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (A i) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_Af (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (SE k) (RE k) (A i) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_Ag (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (SE k) (RE k) (A i) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      by_contra H
      have h0 : ¬ (Val k (C (pr k i)) ∧ (RE k) (C (pr k i)) < (RE k) (B j) ∧ ad k (C (pr k i)) (A i) = true ∧ ad k (C (pr k i)) (g) = false) := fun h => H ⟨(C (pr k i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_BA (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (B i) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_BB (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (B i) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      by_contra H
      have h0 : ¬ (Val k (D (i)) ∧ (RE k) (D (i)) < (RE k) (D j) ∧ ad k (D (i)) (B i) = true ∧ ad k (D (i)) (B l) = false) := fun h => H ⟨(D (i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_BC (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (B i) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      by_contra H
      have h0 : ¬ (Val k (D (i)) ∧ (RE k) (D (i)) < (RE k) (D j) ∧ ad k (D (i)) (B i) = true ∧ ad k (D (i)) (C l) = false) := fun h => H ⟨(D (i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    have h0 : Val k (D (i)) → (RE k) (D (i)) < (RE k) (B i) → ad k (D (i)) (B i) = ad k (D (i)) (C l) := H _
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_BD (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (B i) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_Bf (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (SE k) (RE k) (B i) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_Bg (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (SE k) (RE k) (B i) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_CA (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (C i) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_CB (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (C i) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      by_contra H
      have h0 : ¬ (Val k (D (i)) ∧ (RE k) (D (i)) < (RE k) (D j) ∧ ad k (D (i)) (C i) = true ∧ ad k (D (i)) (B l) = false) := fun h => H ⟨(D (i)), h⟩
      have h1 : ¬ (Val k (D (nx k i)) ∧ (RE k) (D (nx k i)) < (RE k) (D j) ∧ ad k (D (nx k i)) (C i) = true ∧ ad k (D (nx k i)) (B l) = false) := fun h => H ⟨(D (nx k i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_CC (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (C i) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      by_contra H
      have h0 : ¬ (Val k (D (i)) ∧ (RE k) (D (i)) < (RE k) (D j) ∧ ad k (D (i)) (C i) = true ∧ ad k (D (i)) (C l) = false) := fun h => H ⟨(D (i)), h⟩
      have h1 : ¬ (Val k (D (nx k i)) ∧ (RE k) (D (nx k i)) < (RE k) (D j) ∧ ad k (D (nx k i)) (C i) = true ∧ ad k (D (nx k i)) (C l) = false) := fun h => H ⟨(D (nx k i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    have h0 : Val k (D (i)) → (RE k) (D (i)) < (RE k) (C i) → ad k (D (i)) (C i) = ad k (D (i)) (C l) := H _
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_CD (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (C i) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_Cf (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (SE k) (RE k) (C i) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_Cg (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (SE k) (RE k) (C i) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_DA (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (D i) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_DB (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (D i) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_DC (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (D i) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_DD (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (D i) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_Df (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (SE k) (RE k) (D i) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_Dg (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (SE k) (RE k) (D i) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_fA (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (f) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_fB (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (f) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_fC (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (f) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_fD (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (f) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_ff (hk : 3 ≤ k)  : KBp k (SE k) (RE k) (f) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_fg (hk : 3 ≤ k)  : KBp k (SE k) (RE k) (f) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_gA (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (g) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      by_contra H
      have h0 : ¬ (Val k (B (pr k j)) ∧ (RE k) (B (pr k j)) < (RE k) (C j) ∧ ad k (B (pr k j)) (g) = true ∧ ad k (B (pr k j)) (A l) = false) := fun h => H ⟨(B (pr k j)), h⟩
      have h1 : ¬ (Val k (B (nx k l)) ∧ (RE k) (B (nx k l)) < (RE k) (C j) ∧ ad k (B (nx k l)) (g) = true ∧ ad k (B (nx k l)) (A l) = false) := fun h => H ⟨(B (nx k l)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    have h0 : Val k (B (l)) → (RE k) (B (l)) < (RE k) (g) → ad k (B (l)) (g) = ad k (B (l)) (A l) := H _
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_gB (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (g) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_gC (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (g) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_gD (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SE k) (RE k) (g) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_gf (hk : 3 ≤ k)  : KBp k (SE k) (RE k) (g) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1e_gg (hk : 3 ≤ k)  : KBp k (SE k) (RE k) (g) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

theorem C1e (hk : 3 ≤ k) : KB k (SE k) (RE k) := by
  intro a b ha hb
  match a, b, ha, hb with
  | A i, A l, ha, hb => exact C1e_AA k hk i ha l hb
  | A i, B l, ha, hb => exact C1e_AB k hk i ha l hb
  | A i, C l, ha, hb => exact C1e_AC k hk i ha l hb
  | A i, D l, ha, hb => exact C1e_AD k hk i ha l hb
  | A i, f, ha, hb => exact C1e_Af k hk i ha
  | A i, g, ha, hb => exact C1e_Ag k hk i ha
  | B i, A l, ha, hb => exact C1e_BA k hk i ha l hb
  | B i, B l, ha, hb => exact C1e_BB k hk i ha l hb
  | B i, C l, ha, hb => exact C1e_BC k hk i ha l hb
  | B i, D l, ha, hb => exact C1e_BD k hk i ha l hb
  | B i, f, ha, hb => exact C1e_Bf k hk i ha
  | B i, g, ha, hb => exact C1e_Bg k hk i ha
  | C i, A l, ha, hb => exact C1e_CA k hk i ha l hb
  | C i, B l, ha, hb => exact C1e_CB k hk i ha l hb
  | C i, C l, ha, hb => exact C1e_CC k hk i ha l hb
  | C i, D l, ha, hb => exact C1e_CD k hk i ha l hb
  | C i, f, ha, hb => exact C1e_Cf k hk i ha
  | C i, g, ha, hb => exact C1e_Cg k hk i ha
  | D i, A l, ha, hb => exact C1e_DA k hk i ha l hb
  | D i, B l, ha, hb => exact C1e_DB k hk i ha l hb
  | D i, C l, ha, hb => exact C1e_DC k hk i ha l hb
  | D i, D l, ha, hb => exact C1e_DD k hk i ha l hb
  | D i, f, ha, hb => exact C1e_Df k hk i ha
  | D i, g, ha, hb => exact C1e_Dg k hk i ha
  | f, A l, ha, hb => exact C1e_fA k hk l hb
  | f, B l, ha, hb => exact C1e_fB k hk l hb
  | f, C l, ha, hb => exact C1e_fC k hk l hb
  | f, D l, ha, hb => exact C1e_fD k hk l hb
  | f, f, ha, hb => exact C1e_ff k hk 
  | f, g, ha, hb => exact C1e_fg k hk 
  | g, A l, ha, hb => exact C1e_gA k hk l hb
  | g, B l, ha, hb => exact C1e_gB k hk l hb
  | g, C l, ha, hb => exact C1e_gC k hk l hb
  | g, D l, ha, hb => exact C1e_gD k hk l hb
  | g, f, ha, hb => exact C1e_gf k hk 
  | g, g, ha, hb => exact C1e_gg k hk 

set_option maxHeartbeats 0 in
theorem C2e_AA (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (A i) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_AB (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (A i) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_AC (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (A i) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_AD (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (A i) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_Af (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (RE k) (SO k) (A i) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_Ag (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (RE k) (SO k) (A i) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_BA (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (B i) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_BB (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (B i) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      by_contra H
      have h0 : ¬ (Val k (A (nx k i)) ∧ (SO k) (A (nx k i)) < (SO k) (A j) ∧ ad k (A (nx k i)) (B i) = true ∧ ad k (A (nx k i)) (B l) = false) := fun h => H ⟨(A (nx k i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    have h0 : Val k (A (nx k i)) → (SO k) (A (nx k i)) < (SO k) (B i) → ad k (A (nx k i)) (B i) = ad k (A (nx k i)) (B l) := H _
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_BC (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (B i) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      by_contra H
      have h0 : ¬ (Val k g ∧ (SO k) g < (SO k) (A j) ∧ ad k g (B i) = true ∧ ad k g (C l) = false) := fun h => H ⟨g, h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    have h0 : Val k (A (nx k i)) → (SO k) (A (nx k i)) < (SO k) (B i) → ad k (A (nx k i)) (B i) = ad k (A (nx k i)) (C l) := H _
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_BD (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (B i) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_Bf (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (RE k) (SO k) (B i) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_Bg (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (RE k) (SO k) (B i) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_CA (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (C i) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_CB (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (C i) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_CC (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (C i) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      by_contra H
      have h0 : ¬ (Val k (A (nx k i)) ∧ (SO k) (A (nx k i)) < (SO k) (A j) ∧ ad k (A (nx k i)) (C i) = true ∧ ad k (A (nx k i)) (C l) = false) := fun h => H ⟨(A (nx k i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_CD (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (C i) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_Cf (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (RE k) (SO k) (C i) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_Cg (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (RE k) (SO k) (C i) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_DA (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (D i) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_DB (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (D i) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_DC (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (D i) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_DD (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (D i) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      by_contra H
      have h0 : ¬ (Val k (B (i)) ∧ (SO k) (B (i)) < (SO k) (B j) ∧ ad k (B (i)) (D i) = true ∧ ad k (B (i)) (D l) = false) := fun h => H ⟨(B (i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      by_contra H
      have h0 : ¬ (Val k (B (i)) ∧ (SO k) (B (i)) < (SO k) (C j) ∧ ad k (B (i)) (D i) = true ∧ ad k (B (i)) (D l) = false) := fun h => H ⟨(B (i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    have h0 : Val k (B (i)) → (SO k) (B (i)) < (SO k) (D i) → ad k (B (i)) (D i) = ad k (B (i)) (D l) := H _
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_Df (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (RE k) (SO k) (D i) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_Dg (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (RE k) (SO k) (D i) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_fA (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (f) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_fB (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (f) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_fC (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (f) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_fD (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (f) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_ff (hk : 3 ≤ k)  : KBp k (RE k) (SO k) (f) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_fg (hk : 3 ≤ k)  : KBp k (RE k) (SO k) (f) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_gA (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (g) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    have h0 : Val k f → (SO k) f < (SO k) (g) → ad k f (g) = ad k f (A l) := H _
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_gB (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (g) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_gC (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (g) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_gD (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RE k) (SO k) (g) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_gf (hk : 3 ≤ k)  : KBp k (RE k) (SO k) (g) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2e_gg (hk : 3 ≤ k)  : KBp k (RE k) (SO k) (g) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

theorem C2e (hk : 3 ≤ k) : KB k (RE k) (SO k) := by
  intro a b ha hb
  match a, b, ha, hb with
  | A i, A l, ha, hb => exact C2e_AA k hk i ha l hb
  | A i, B l, ha, hb => exact C2e_AB k hk i ha l hb
  | A i, C l, ha, hb => exact C2e_AC k hk i ha l hb
  | A i, D l, ha, hb => exact C2e_AD k hk i ha l hb
  | A i, f, ha, hb => exact C2e_Af k hk i ha
  | A i, g, ha, hb => exact C2e_Ag k hk i ha
  | B i, A l, ha, hb => exact C2e_BA k hk i ha l hb
  | B i, B l, ha, hb => exact C2e_BB k hk i ha l hb
  | B i, C l, ha, hb => exact C2e_BC k hk i ha l hb
  | B i, D l, ha, hb => exact C2e_BD k hk i ha l hb
  | B i, f, ha, hb => exact C2e_Bf k hk i ha
  | B i, g, ha, hb => exact C2e_Bg k hk i ha
  | C i, A l, ha, hb => exact C2e_CA k hk i ha l hb
  | C i, B l, ha, hb => exact C2e_CB k hk i ha l hb
  | C i, C l, ha, hb => exact C2e_CC k hk i ha l hb
  | C i, D l, ha, hb => exact C2e_CD k hk i ha l hb
  | C i, f, ha, hb => exact C2e_Cf k hk i ha
  | C i, g, ha, hb => exact C2e_Cg k hk i ha
  | D i, A l, ha, hb => exact C2e_DA k hk i ha l hb
  | D i, B l, ha, hb => exact C2e_DB k hk i ha l hb
  | D i, C l, ha, hb => exact C2e_DC k hk i ha l hb
  | D i, D l, ha, hb => exact C2e_DD k hk i ha l hb
  | D i, f, ha, hb => exact C2e_Df k hk i ha
  | D i, g, ha, hb => exact C2e_Dg k hk i ha
  | f, A l, ha, hb => exact C2e_fA k hk l hb
  | f, B l, ha, hb => exact C2e_fB k hk l hb
  | f, C l, ha, hb => exact C2e_fC k hk l hb
  | f, D l, ha, hb => exact C2e_fD k hk l hb
  | f, f, ha, hb => exact C2e_ff k hk 
  | f, g, ha, hb => exact C2e_fg k hk 
  | g, A l, ha, hb => exact C2e_gA k hk l hb
  | g, B l, ha, hb => exact C2e_gB k hk l hb
  | g, C l, ha, hb => exact C2e_gC k hk l hb
  | g, D l, ha, hb => exact C2e_gD k hk l hb
  | g, f, ha, hb => exact C2e_gf k hk 
  | g, g, ha, hb => exact C2e_gg k hk 

set_option maxHeartbeats 0 in
theorem C1o_AA (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (A i) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      by_contra H
      have h0 : ¬ (Val k (C (pr k i)) ∧ (RO k) (C (pr k i)) < (RO k) (B j) ∧ ad k (C (pr k i)) (A i) = true ∧ ad k (C (pr k i)) (A l) = false) := fun h => H ⟨(C (pr k i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      by_contra H
      have h0 : ¬ (Val k (C (pr k i)) ∧ (RO k) (C (pr k i)) < (RO k) (C j) ∧ ad k (C (pr k i)) (A i) = true ∧ ad k (C (pr k i)) (A l) = false) := fun h => H ⟨(C (pr k i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    have h0 : Val k (B (pr k i)) → (RO k) (B (pr k i)) < (RO k) (A i) → ad k (B (pr k i)) (A i) = ad k (B (pr k i)) (A l) := H _
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_AB (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (A i) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_AC (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (A i) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_AD (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (A i) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_Af (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (SO k) (RO k) (A i) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_Ag (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (SO k) (RO k) (A i) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      by_contra H
      have h0 : ¬ (Val k (C (pr k i)) ∧ (RO k) (C (pr k i)) < (RO k) (B j) ∧ ad k (C (pr k i)) (A i) = true ∧ ad k (C (pr k i)) (g) = false) := fun h => H ⟨(C (pr k i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_BA (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (B i) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_BB (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (B i) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      by_contra H
      have h0 : ¬ (Val k (D (i)) ∧ (RO k) (D (i)) < (RO k) (D j) ∧ ad k (D (i)) (B i) = true ∧ ad k (D (i)) (B l) = false) := fun h => H ⟨(D (i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_BC (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (B i) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      by_contra H
      have h0 : ¬ (Val k (D (i)) ∧ (RO k) (D (i)) < (RO k) (D j) ∧ ad k (D (i)) (B i) = true ∧ ad k (D (i)) (C l) = false) := fun h => H ⟨(D (i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    have h0 : Val k (D (i)) → (RO k) (D (i)) < (RO k) (B i) → ad k (D (i)) (B i) = ad k (D (i)) (C l) := H _
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_BD (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (B i) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_Bf (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (SO k) (RO k) (B i) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_Bg (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (SO k) (RO k) (B i) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_CA (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (C i) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_CB (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (C i) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      by_contra H
      have h0 : ¬ (Val k (D (nx k i)) ∧ (RO k) (D (nx k i)) < (RO k) (D j) ∧ ad k (D (nx k i)) (C i) = true ∧ ad k (D (nx k i)) (B l) = false) := fun h => H ⟨(D (nx k i)), h⟩
      have h1 : ¬ (Val k (D (i)) ∧ (RO k) (D (i)) < (RO k) (D j) ∧ ad k (D (i)) (C i) = true ∧ ad k (D (i)) (B l) = false) := fun h => H ⟨(D (i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_CC (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (C i) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      by_contra H
      have h0 : ¬ (Val k (D (nx k i)) ∧ (RO k) (D (nx k i)) < (RO k) (D j) ∧ ad k (D (nx k i)) (C i) = true ∧ ad k (D (nx k i)) (C l) = false) := fun h => H ⟨(D (nx k i)), h⟩
      have h1 : ¬ (Val k (D (i)) ∧ (RO k) (D (i)) < (RO k) (D j) ∧ ad k (D (i)) (C i) = true ∧ ad k (D (i)) (C l) = false) := fun h => H ⟨(D (i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    have h0 : Val k (D (nx k i)) → (RO k) (D (nx k i)) < (RO k) (C i) → ad k (D (nx k i)) (C i) = ad k (D (nx k i)) (C l) := H _
    have h1 : Val k (D (i)) → (RO k) (D (i)) < (RO k) (C i) → ad k (D (i)) (C i) = ad k (D (i)) (C l) := H _
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_CD (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (C i) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_Cf (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (SO k) (RO k) (C i) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_Cg (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (SO k) (RO k) (C i) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_DA (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (D i) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_DB (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (D i) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_DC (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (D i) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_DD (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (D i) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_Df (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (SO k) (RO k) (D i) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_Dg (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (SO k) (RO k) (D i) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_fA (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (f) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_fB (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (f) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_fC (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (f) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_fD (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (f) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_ff (hk : 3 ≤ k)  : KBp k (SO k) (RO k) (f) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_fg (hk : 3 ≤ k)  : KBp k (SO k) (RO k) (f) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_gA (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (g) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      by_contra H
      have h0 : ¬ (Val k (B (nx k l)) ∧ (RO k) (B (nx k l)) < (RO k) (C j) ∧ ad k (B (nx k l)) (g) = true ∧ ad k (B (nx k l)) (A l) = false) := fun h => H ⟨(B (nx k l)), h⟩
      have h1 : ¬ (Val k (B (pr k j)) ∧ (RO k) (B (pr k j)) < (RO k) (C j) ∧ ad k (B (pr k j)) (g) = true ∧ ad k (B (pr k j)) (A l) = false) := fun h => H ⟨(B (pr k j)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    have h0 : Val k (B (l)) → (RO k) (B (l)) < (RO k) (g) → ad k (B (l)) (g) = ad k (B (l)) (A l) := H _
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_gB (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (g) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_gC (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (g) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_gD (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (SO k) (RO k) (g) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_gf (hk : 3 ≤ k)  : KBp k (SO k) (RO k) (g) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C1o_gg (hk : 3 ≤ k)  : KBp k (SO k) (RO k) (g) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

theorem C1o (hk : 3 ≤ k) : KB k (SO k) (RO k) := by
  intro a b ha hb
  match a, b, ha, hb with
  | A i, A l, ha, hb => exact C1o_AA k hk i ha l hb
  | A i, B l, ha, hb => exact C1o_AB k hk i ha l hb
  | A i, C l, ha, hb => exact C1o_AC k hk i ha l hb
  | A i, D l, ha, hb => exact C1o_AD k hk i ha l hb
  | A i, f, ha, hb => exact C1o_Af k hk i ha
  | A i, g, ha, hb => exact C1o_Ag k hk i ha
  | B i, A l, ha, hb => exact C1o_BA k hk i ha l hb
  | B i, B l, ha, hb => exact C1o_BB k hk i ha l hb
  | B i, C l, ha, hb => exact C1o_BC k hk i ha l hb
  | B i, D l, ha, hb => exact C1o_BD k hk i ha l hb
  | B i, f, ha, hb => exact C1o_Bf k hk i ha
  | B i, g, ha, hb => exact C1o_Bg k hk i ha
  | C i, A l, ha, hb => exact C1o_CA k hk i ha l hb
  | C i, B l, ha, hb => exact C1o_CB k hk i ha l hb
  | C i, C l, ha, hb => exact C1o_CC k hk i ha l hb
  | C i, D l, ha, hb => exact C1o_CD k hk i ha l hb
  | C i, f, ha, hb => exact C1o_Cf k hk i ha
  | C i, g, ha, hb => exact C1o_Cg k hk i ha
  | D i, A l, ha, hb => exact C1o_DA k hk i ha l hb
  | D i, B l, ha, hb => exact C1o_DB k hk i ha l hb
  | D i, C l, ha, hb => exact C1o_DC k hk i ha l hb
  | D i, D l, ha, hb => exact C1o_DD k hk i ha l hb
  | D i, f, ha, hb => exact C1o_Df k hk i ha
  | D i, g, ha, hb => exact C1o_Dg k hk i ha
  | f, A l, ha, hb => exact C1o_fA k hk l hb
  | f, B l, ha, hb => exact C1o_fB k hk l hb
  | f, C l, ha, hb => exact C1o_fC k hk l hb
  | f, D l, ha, hb => exact C1o_fD k hk l hb
  | f, f, ha, hb => exact C1o_ff k hk 
  | f, g, ha, hb => exact C1o_fg k hk 
  | g, A l, ha, hb => exact C1o_gA k hk l hb
  | g, B l, ha, hb => exact C1o_gB k hk l hb
  | g, C l, ha, hb => exact C1o_gC k hk l hb
  | g, D l, ha, hb => exact C1o_gD k hk l hb
  | g, f, ha, hb => exact C1o_gf k hk 
  | g, g, ha, hb => exact C1o_gg k hk 

set_option maxHeartbeats 0 in
theorem C2o_AA (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (A i) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_AB (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (A i) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_AC (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (A i) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_AD (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (A i) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_Af (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (RO k) (SSH k) (A i) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_Ag (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (RO k) (SSH k) (A i) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_BA (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (B i) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_BB (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (B i) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      by_contra H
      have h0 : ¬ (Val k (A (nx k i)) ∧ (SSH k) (A (nx k i)) < (SSH k) (A j) ∧ ad k (A (nx k i)) (B i) = true ∧ ad k (A (nx k i)) (B l) = false) := fun h => H ⟨(A (nx k i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    have h0 : Val k (A (nx k i)) → (SSH k) (A (nx k i)) < (SSH k) (B i) → ad k (A (nx k i)) (B i) = ad k (A (nx k i)) (B l) := H _
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_BC (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (B i) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      by_contra H
      have h0 : ¬ (Val k g ∧ (SSH k) g < (SSH k) (A j) ∧ ad k g (B i) = true ∧ ad k g (C l) = false) := fun h => H ⟨g, h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    have h0 : Val k (A (nx k i)) → (SSH k) (A (nx k i)) < (SSH k) (B i) → ad k (A (nx k i)) (B i) = ad k (A (nx k i)) (C l) := H _
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_BD (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (B i) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_Bf (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (RO k) (SSH k) (B i) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_Bg (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (RO k) (SSH k) (B i) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_CA (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (C i) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_CB (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (C i) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_CC (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (C i) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      by_contra H
      have h0 : ¬ (Val k (A (nx k i)) ∧ (SSH k) (A (nx k i)) < (SSH k) (A j) ∧ ad k (A (nx k i)) (C i) = true ∧ ad k (A (nx k i)) (C l) = false) := fun h => H ⟨(A (nx k i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_CD (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (C i) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_Cf (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (RO k) (SSH k) (C i) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_Cg (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (RO k) (SSH k) (C i) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_DA (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (D i) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_DB (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (D i) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_DC (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (D i) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_DD (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (D i) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      by_contra H
      have h0 : ¬ (Val k (B (i)) ∧ (SSH k) (B (i)) < (SSH k) (B j) ∧ ad k (B (i)) (D i) = true ∧ ad k (B (i)) (D l) = false) := fun h => H ⟨(B (i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      by_contra H
      have h0 : ¬ (Val k (B (i)) ∧ (SSH k) (B (i)) < (SSH k) (C j) ∧ ad k (B (i)) (D i) = true ∧ ad k (B (i)) (D l) = false) := fun h => H ⟨(B (i)), h⟩
      clear H
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    have h0 : Val k (B (i)) → (SSH k) (B (i)) < (SSH k) (D i) → ad k (B (i)) (D i) = ad k (B (i)) (D l) := H _
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_Df (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (RO k) (SSH k) (D i) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_Dg (hk : 3 ≤ k) (i : ℤ) (hi : 0 ≤ i ∧ i < k) : KBp k (RO k) (SSH k) (D i) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_fA (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (f) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_fB (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (f) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_fC (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (f) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_fD (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (f) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_ff (hk : 3 ≤ k)  : KBp k (RO k) (SSH k) (f) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_fg (hk : 3 ≤ k)  : KBp k (RO k) (SSH k) (f) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_gA (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (g) (A l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    have h0 : Val k f → (SSH k) f < (SSH k) (g) → ad k f (g) = ad k f (A l) := H _
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_gB (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (g) (B l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_gC (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (g) (C l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_gD (hk : 3 ≤ k) (l : ℤ) (hl : 0 ≤ l ∧ l < k) : KBp k (RO k) (SSH k) (g) (D l) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_gf (hk : 3 ≤ k)  : KBp k (RO k) (SSH k) (g) (f) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

set_option maxHeartbeats 0 in
theorem C2o_gg (hk : 3 ≤ k)  : KBp k (RO k) (SSH k) (g) (g) := by
  intro hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    cases d with
    | A j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | B j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | C j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | D j =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | f =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
    | g =>
      simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega
  · intro H
    clear H
    simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at * <;> addspecs <;> omega

theorem C2o (hk : 3 ≤ k) : KB k (RO k) (SSH k) := by
  intro a b ha hb
  match a, b, ha, hb with
  | A i, A l, ha, hb => exact C2o_AA k hk i ha l hb
  | A i, B l, ha, hb => exact C2o_AB k hk i ha l hb
  | A i, C l, ha, hb => exact C2o_AC k hk i ha l hb
  | A i, D l, ha, hb => exact C2o_AD k hk i ha l hb
  | A i, f, ha, hb => exact C2o_Af k hk i ha
  | A i, g, ha, hb => exact C2o_Ag k hk i ha
  | B i, A l, ha, hb => exact C2o_BA k hk i ha l hb
  | B i, B l, ha, hb => exact C2o_BB k hk i ha l hb
  | B i, C l, ha, hb => exact C2o_BC k hk i ha l hb
  | B i, D l, ha, hb => exact C2o_BD k hk i ha l hb
  | B i, f, ha, hb => exact C2o_Bf k hk i ha
  | B i, g, ha, hb => exact C2o_Bg k hk i ha
  | C i, A l, ha, hb => exact C2o_CA k hk i ha l hb
  | C i, B l, ha, hb => exact C2o_CB k hk i ha l hb
  | C i, C l, ha, hb => exact C2o_CC k hk i ha l hb
  | C i, D l, ha, hb => exact C2o_CD k hk i ha l hb
  | C i, f, ha, hb => exact C2o_Cf k hk i ha
  | C i, g, ha, hb => exact C2o_Cg k hk i ha
  | D i, A l, ha, hb => exact C2o_DA k hk i ha l hb
  | D i, B l, ha, hb => exact C2o_DB k hk i ha l hb
  | D i, C l, ha, hb => exact C2o_DC k hk i ha l hb
  | D i, D l, ha, hb => exact C2o_DD k hk i ha l hb
  | D i, f, ha, hb => exact C2o_Df k hk i ha
  | D i, g, ha, hb => exact C2o_Dg k hk i ha
  | f, A l, ha, hb => exact C2o_fA k hk l hb
  | f, B l, ha, hb => exact C2o_fB k hk l hb
  | f, C l, ha, hb => exact C2o_fC k hk l hb
  | f, D l, ha, hb => exact C2o_fD k hk l hb
  | f, f, ha, hb => exact C2o_ff k hk 
  | f, g, ha, hb => exact C2o_fg k hk 
  | g, A l, ha, hb => exact C2o_gA k hk l hb
  | g, B l, ha, hb => exact C2o_gB k hk l hb
  | g, C l, ha, hb => exact C2o_gC k hk l hb
  | g, D l, ha, hb => exact C2o_gD k hk l hb
  | g, f, ha, hb => exact C2o_gf k hk 
  | g, g, ha, hb => exact C2o_gg k hk 

/-! ## Symmetry, the shift automorphism, ranges of the keys, cocomparability -/

section Extra


lemma ad_symm (x y : Vx) : ad k x y = ad k y x := by
  cases x <;> cases y <;> simp only [ad, decide_eq_decide] <;> omega

lemma ad_irrefl (x : Vx) : ad k x x = false := by
  cases x <;> simp [ad]

/-- The shift `X_i ↦ X_{i+1}` (indices mod `k`). -/
def sh : Vx → Vx
  | A i => A (nx k i)
  | B i => B (nx k i)
  | C i => C (nx k i)
  | D i => D (nx k i)
  | f => f
  | g => g

def shp : Vx → Vx
  | A i => A (pr k i)
  | B i => B (pr k i)
  | C i => C (pr k i)
  | D i => D (pr k i)
  | f => f
  | g => g

lemma val_sh (hk : 3 ≤ k) (x : Vx) (hx : Val k x) : Val k (sh k x) := by
  cases x <;> simp only [Val, sh] at hx ⊢ <;> (try trivial) <;> addspecs <;> omega

lemma val_shp (hk : 3 ≤ k) (x : Vx) (hx : Val k x) : Val k (shp k x) := by
  cases x <;> simp only [Val, shp] at hx ⊢ <;> (try trivial) <;> addspecs <;> omega

lemma sh_shp (hk : 3 ≤ k) (x : Vx) (hx : Val k x) : sh k (shp k x) = x := by
  cases x <;> simp only [Val, sh, shp, Vx.A.injEq, Vx.B.injEq, Vx.C.injEq, Vx.D.injEq] at hx ⊢ <;>
    addspecs <;> omega

set_option maxHeartbeats 0 in
lemma ad_sh (hk : 3 ≤ k) (x y : Vx) (hx : Val k x) (hy : Val k y) :
    ad k (sh k x) (sh k y) = ad k x y := by
  cases x <;> cases y <;> simp only [Val, ad, sh, decide_eq_decide] at hx hy ⊢ <;> addspecs <;> omega

/-- The certificate is invariant under the shift. -/
theorem KB_sh (hk : 3 ≤ k) (ks kt : Vx → ℤ) (H : KB k ks kt) :
    KB k (fun x => ks (sh k x)) (fun x => kt (sh k x)) := by
  intro a b ha hb hab
  obtain ⟨h1, h2⟩ := H (sh k a) (sh k b) (val_sh k hk a ha) (val_sh k hk b hb) hab
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    rw [← ad_sh k hk d b hd hb] at hdb
    rw [← ad_sh k hk d a hd ha] at hda
    obtain ⟨e, he, hke, hea, heb⟩ := h1 (sh k d) (val_sh k hk d hd) hkd hdb hda
    refine ⟨shp k e, val_shp k hk e he, ?_, ?_, ?_⟩
    · simp only [sh_shp k hk e he]; exact hke
    · rw [← ad_sh k hk _ a (val_shp k hk e he) ha, sh_shp k hk e he]; exact hea
    · rw [← ad_sh k hk _ b (val_shp k hk e he) hb, sh_shp k hk e he]; exact heb
  · intro hall
    apply h2
    intro d hd hkd
    have := hall (shp k d) (val_shp k hk d hd) (by simp only [sh_shp k hk d hd]; exact hkd)
    rwa [← ad_sh k hk _ a (val_shp k hk d hd) ha, ← ad_sh k hk _ b (val_shp k hk d hd) hb,
      sh_shp k hk d hd] at this

theorem KB_shn (hk : 3 ≤ k) (ks kt : Vx → ℤ) (H : KB k ks kt) :
    ∀ m : ℕ, KB k (fun x => ks ((sh k)^[m] x)) (fun x => kt ((sh k)^[m] x)) := by
  intro m
  induction m with
  | zero => simpa using H
  | succ m ih =>
    have := KB_sh k hk _ _ ih
    simpa only [Function.iterate_succ_apply] using this

lemma val_shn (hk : 3 ≤ k) (m : ℕ) (x : Vx) (hx : Val k x) : Val k ((sh k)^[m] x) := by
  induction m generalizing x with
  | zero => simpa using hx
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih _ (val_sh k hk x hx)

lemma SSH_eq (x : Vx) : SSH k x = SE k (sh k x) := by
  cases x <;> rfl

/-- Keys are positions `0, …, 4k+1`, and distinct vertices get distinct positions. -/
def GoodV (ks : Vx → ℤ) : Prop :=
  (∀ x, Val k x → 0 ≤ ks x ∧ ks x < 4 * k + 2) ∧ (∀ x y, Val k x → Val k y → ks x = ks y → x = y)

set_option maxHeartbeats 0 in
lemma good_SE (hk : 3 ≤ k) : GoodV k (SE k) := by
  refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_⟩
  · cases x <;> simp only [Val, SE] at hx ⊢ <;> addspecs <;> omega
  · cases x <;> cases y <;> simp only [Val, SE, Vx.A.injEq, Vx.B.injEq, Vx.C.injEq, Vx.D.injEq,
      reduceCtorEq] at hx hy hxy ⊢ <;> addspecs <;> omega

set_option maxHeartbeats 0 in
lemma good_SO (hk : 3 ≤ k) : GoodV k (SO k) := by
  refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_⟩
  · cases x <;> simp only [Val, SO] at hx ⊢ <;> addspecs <;> omega
  · cases x <;> cases y <;> simp only [Val, SO, Vx.A.injEq, Vx.B.injEq, Vx.C.injEq, Vx.D.injEq,
      reduceCtorEq] at hx hy hxy ⊢ <;> addspecs <;> omega

set_option maxHeartbeats 0 in
lemma good_RE (hk : 3 ≤ k) : GoodV k (RE k) := by
  refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_⟩
  · cases x <;> simp only [Val, RE] at hx ⊢ <;> addspecs <;> omega
  · cases x <;> cases y <;> simp only [Val, RE, Vx.A.injEq, Vx.B.injEq, Vx.C.injEq, Vx.D.injEq,
      reduceCtorEq] at hx hy hxy ⊢ <;> addspecs <;> omega

set_option maxHeartbeats 0 in
lemma good_RO (hk : 3 ≤ k) : GoodV k (RO k) := by
  refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_⟩
  · cases x <;> simp only [Val, RO] at hx ⊢ <;> addspecs <;> omega
  · cases x <;> cases y <;> simp only [Val, RO, Vx.A.injEq, Vx.B.injEq, Vx.C.injEq, Vx.D.injEq,
      reduceCtorEq] at hx hy hxy ⊢ <;> addspecs <;> omega

lemma good_shn (hk : 3 ≤ k) (ks : Vx → ℤ) (h : GoodV k ks) (m : ℕ) :
    GoodV k (fun x => ks ((sh k)^[m] x)) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_⟩
    · simp only [Function.iterate_succ_apply]; exact ih.1 _ (val_sh k hk x hx)
    · simp only [Function.iterate_succ_apply] at hxy
      have := ih.2 _ _ (val_sh k hk x hx) (val_sh k hk y hy) hxy
      have e1 := congrArg (shp k) this
      cases x <;> cases y <;> simp only [Val, sh, shp, Vx.A.injEq, Vx.B.injEq, Vx.C.injEq,
        Vx.D.injEq, reduceCtorEq] at hx hy this e1 ⊢ <;> addspecs <;> omega

set_option maxHeartbeats 0 in
/-- `S(1/4)` is an umbrella-free ordering: `f, g, A, B, C, D`. -/
lemma cocomp_SE (hk : 3 ≤ k) (x y z : Vx) (hx : Val k x) (hy : Val k y) (hz : Val k z)
    (h1 : SE k x < SE k y) (h2 : SE k y < SE k z) (h : ad k x z = true) :
    ad k x y = true ∨ ad k y z = true := by
  cases x <;> cases y <;> cases z <;>
    simp only [Val, SE, ad, decide_eq_true_eq, true_or, or_true, not_true_eq_false] at hx hy hz h1 h2 h ⊢ <;>
    (try trivial) <;> addspecs <;> omega

end Extra

end LexFam

/-! ## From the vertex model to lists of natural numbers -/

namespace CocompLex

open LexFam

/-- Umbrella-free (cocomparability) ordering, as in `LongCycles.lean`. -/
def Cocomp (E : List (ℕ × ℕ)) (σ : List ℕ) : Prop :=
  ∀ i j k : Fin σ.length, i < j → j < k → adj E σ[i] σ[k] = true →
    adj E σ[i] σ[j] = true ∨ adj E σ[j] σ[k] = true

/-- The simple graph on `Fin n` with edge list `E`, as in `LongCycles.lean`. -/
def G (E : List (ℕ × ℕ)) (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v : Fin n => adj E u.val v.val = true)

section Glue

variable (k : ℕ)

/-- Number of vertices of `G_k`. -/
def nV : ℕ := 4 * k + 2

/-- Vertex numbering: `A_i = i`, `B_i = k+i`, `C_i = 2k+i`, `D_i = 3k+i`, `f = 4k`, `g = 4k+1`. -/
def dec (v : ℕ) : Vx :=
  if v < k then .A (v : ℤ) else if v < 2 * k then .B ((v : ℤ) - k)
  else if v < 3 * k then .C ((v : ℤ) - 2 * k) else if v < 4 * k then .D ((v : ℤ) - 3 * k)
  else if v = 4 * k then .f else .g

def enc : Vx → ℕ
  | .A i => i.toNat
  | .B i => k + i.toNat
  | .C i => 2 * k + i.toNat
  | .D i => 3 * k + i.toNat
  | .f => 4 * k
  | .g => 4 * k + 1

lemma dec_val (v : ℕ) (hv : v < nV k) : Val (k : ℤ) (dec k v) := by
  unfold dec nV at *; split_ifs <;> simp only [Val] <;> omega

lemma enc_dec (v : ℕ) (hv : v < nV k) : enc k (dec k v) = v := by
  unfold dec nV at *; split_ifs <;> simp only [enc] <;> omega

lemma dec_enc (x : Vx) (hx : Val (k : ℤ) x) : dec k (enc k x) = x := by
  cases x <;> simp only [Val] at hx <;> simp only [enc] <;> unfold dec <;> split_ifs <;>
    first | rfl | (exfalso; omega) | (congr 1; push_cast; omega)

lemma enc_lt (x : Vx) (hx : Val (k : ℤ) x) : enc k x < nV k := by
  cases x <;> simp only [Val, enc, nV] at hx ⊢ <;> omega

/-- The edge list of `G_k`. -/
def Ek : List (ℕ × ℕ) :=
  ((List.range (nV k)) ×ˢ (List.range (nV k))).filter
    (fun p => decide (p.1 < p.2) && ad (k : ℤ) (dec k p.1) (dec k p.2))

lemma adj_Ek (u v : ℕ) (hu : u < nV k) (hv : v < nV k) :
    adj (Ek k) u v = ad (k : ℤ) (dec k u) (dec k v) := by
  rw [Bool.eq_iff_iff]
  simp only [adj, Ek, List.any_eq_true, List.mem_filter, List.mem_product, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨_, _⟩, _, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hab
    · rwa [ad_symm]
  · intro h
    have hne : u ≠ v := by
      rintro rfl; rw [ad_irrefl] at h; exact absurd h (by simp)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨u, v, ⟨⟨hu, hv⟩, hlt, h⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, u, ⟨⟨hv, hu⟩, hlt, by rwa [ad_symm]⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- A key on vertices, read on the numbering. -/
def toN (ks : Vx → ℤ) (v : ℕ) : ℕ := (ks (dec k v)).toNat

lemma goodKey_toN (ks : Vx → ℤ) (h : GoodV (k : ℤ) ks) : GoodKey (nV k) (toN k ks) := by
  constructor
  · intro v hv
    have := h.1 _ (dec_val k v hv)
    unfold toN nV at *; omega
  · intro v w hv hw hvw
    have h1 := h.1 _ (dec_val k v hv)
    have h2 := h.1 _ (dec_val k w hw)
    have : ks (dec k v) = ks (dec k w) := by unfold toN at hvw; omega
    have := h.2 _ _ (dec_val k v hv) (dec_val k w hw) this
    rw [← enc_dec k v hv, ← enc_dec k w hw, this]

/-- One sweep, from a certificate on the vertex model. -/
theorem step (ks kt : Vx → ℤ) (hKB : KB (k : ℤ) ks kt) (hs : GoodV (k : ℤ) ks)
    (ht : GoodV (k : ℤ) kt) :
    lexPlus (Ek k) (nV k) (listOfKey (nV k) (toN k ks)) = listOfKey (nV k) (toN k kt) := by
  have gs := goodKey_toN k ks hs
  have gt := goodKey_toN k kt ht
  apply lexPlus_eq _ _ _ _ (listOfKey_nodup gt) (listOfKey_length _ _) (listOfKey_mem gt)
  apply crit_of_keys _ gs gt
  intro a b ha hb hab
  have va := dec_val k a ha
  have vb := dec_val k b hb
  have pa := ht.1 _ va
  have pb := ht.1 _ vb
  have hab' : kt (dec k a) < kt (dec k b) := by unfold toN at hab; omega
  obtain ⟨h1, h2⟩ := hKB _ _ va vb hab'
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    have vd := dec_val k d hd
    have pd := ht.1 _ vd
    rw [adj_Ek k _ _ hd hb] at hdb
    rw [adj_Ek k _ _ hd ha] at hda
    obtain ⟨e, ve, hke, hea, heb⟩ :=
      h1 _ vd (by unfold toN at hkd; omega) hdb hda
    have pe := ht.1 _ ve
    refine ⟨enc k e, enc_lt k e ve, ?_, ?_, ?_⟩
    · unfold toN; rw [dec_enc k e ve]; omega
    · rw [adj_Ek k _ _ (enc_lt k e ve) ha, dec_enc k e ve]; exact hea
    · rw [adj_Ek k _ _ (enc_lt k e ve) hb, dec_enc k e ve]; exact heb
  · intro hall
    have := h2 (fun d vd hkd => by
      have hh := hall (enc k d) (enc_lt k d vd) (by
        have pd := ht.1 _ vd
        unfold toN; rw [dec_enc k d vd]; omega)
      rwa [adj_Ek k _ _ (enc_lt k d vd) ha, adj_Ek k _ _ (enc_lt k d vd) hb, dec_enc k d vd] at hh)
    have qa := hs.1 _ va
    have qb := hs.1 _ vb
    unfold toN; omega

/-- The base orderings `S(1/4), R(1/4), S(-1/4), R(-1/4)`. -/
def base : ℕ → Vx → ℤ
  | 0 => SE (k : ℤ)
  | 1 => RE (k : ℤ)
  | 2 => SO (k : ℤ)
  | _ => RO (k : ℤ)

/-- The key of the `t`-th ordering of the sweep sequence: `σ_{4m+r} = base_r ∘ shift^m`. -/
def keyAt (t : ℕ) : Vx → ℤ := fun x => base k (t % 4) ((sh (k : ℤ))^[t / 4] x)

/-- The `t`-th ordering of the sweep sequence, as a list of vertex numbers. -/
noncomputable def Lt (t : ℕ) : List ℕ := listOfKey (nV k) (toN k (keyAt k t))

lemma good_base (hk : 3 ≤ k) (r : ℕ) : GoodV (k : ℤ) (base k r) := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  match r with
  | 0 => exact good_SE _ hk'
  | 1 => exact good_RE _ hk'
  | 2 => exact good_SO _ hk'
  | _ + 3 => exact good_RO _ hk'

lemma good_keyAt (hk : 3 ≤ k) (t : ℕ) : GoodV (k : ℤ) (keyAt k t) :=
  good_shn _ (by exact_mod_cast hk) _ (good_base k hk _) _

theorem step_t (hk : 3 ≤ k) (t : ℕ) : lexPlus (Ek k) (nV k) (Lt k t) = Lt k (t + 1) := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  unfold Lt
  apply step k _ _ _ (good_keyAt k hk t) (good_keyAt k hk (t + 1))
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ t = 4 * m + r := ⟨t / 4, t % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have e1 : (4 * m + r) / 4 = m := by omega
  have e2 : (4 * m + r) % 4 = r := by omega
  interval_cases r
  · have e3 : (4 * m + 0 + 1) / 4 = m := by omega
    have e4 : (4 * m + 0 + 1) % 4 = 1 := by omega
    unfold keyAt; rw [e1, e2, e3, e4]
    exact KB_shn _ hk' _ _ (C1e _ hk') m
  · have e3 : (4 * m + 1 + 1) / 4 = m := by omega
    have e4 : (4 * m + 1 + 1) % 4 = 2 := by omega
    unfold keyAt; rw [e1, e2, e3, e4]
    exact KB_shn _ hk' _ _ (C2e _ hk') m
  · have e3 : (4 * m + 2 + 1) / 4 = m := by omega
    have e4 : (4 * m + 2 + 1) % 4 = 3 := by omega
    unfold keyAt; rw [e1, e2, e3, e4]
    exact KB_shn _ hk' _ _ (C1o _ hk') m
  · have e3 : (4 * m + 3 + 1) / 4 = m + 1 := by omega
    have e4 : (4 * m + 3 + 1) % 4 = 0 := by omega
    unfold keyAt; rw [e1, e2, e3, e4]
    have := KB_shn _ hk' _ _ (C2o _ hk') m
    simp only [SSH_eq] at this
    simpa only [base, Function.iterate_succ_apply'] using this

theorem iter_Lt (hk : 3 ≤ k) (t : ℕ) : (lexPlus (Ek k) (nV k))^[t] (Lt k 0) = Lt k t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, step_t k hk]

/-! ### Iterating the shift -/

lemma nx_emod (hk : (3 : ℤ) ≤ k) (a : ℤ) : nx (k : ℤ) (a % k) = (a + 1) % k := by
  have h0 : 0 ≤ a % (k : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : a % (k : ℤ) < k := Int.emod_lt_of_pos _ (by omega)
  have h1k : (1 : ℤ) % k = 1 := Int.emod_eq_of_lt (by norm_num) (by omega)
  rw [Int.add_emod, h1k]
  unfold nx
  split_ifs with h
  · rw [h, Int.emod_self]
  · rw [Int.emod_eq_of_lt (a := a % k + 1) (by omega) (by omega)]

/-- `shift^m` adds `m` to every index, mod `k`. -/
def shm (m : ℕ) : Vx → Vx
  | .A i => .A ((i + m) % k)
  | .B i => .B ((i + m) % k)
  | .C i => .C ((i + m) % k)
  | .D i => .D ((i + m) % k)
  | .f => .f
  | .g => .g

lemma shn_eq (hk : 3 ≤ k) (m : ℕ) (x : Vx) (hx : Val (k : ℤ) x) :
    (sh (k : ℤ))^[m] x = shm k m x := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  induction m with
  | zero =>
    cases x <;> simp only [Val] at hx <;> simp only [Function.iterate_zero, id, shm,
      Nat.cast_zero, add_zero] <;> (try rw [Int.emod_eq_of_lt hx.1 hx.2])
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    cases x <;> simp only [shm, sh, nx_emod k hk', Nat.cast_succ, add_assoc]

lemma shn_k (hk : 3 ≤ k) (x : Vx) (hx : Val (k : ℤ) x) : (sh (k : ℤ))^[k] x = x := by
  rw [shn_eq k hk k x hx]
  cases x <;> simp only [Val] at hx <;> simp only [shm, ← Int.emod_eq_add_self_emod] <;>
    (try rw [Int.emod_eq_of_lt hx.1 hx.2])

lemma listOfKey_congr {n : ℕ} {κ κ' : ℕ → ℕ} (h : GoodKey n κ) (h' : GoodKey n κ')
    (e : ∀ v < n, κ v = κ' v) : listOfKey n κ = listOfKey n κ' := by
  unfold listOfKey
  apply List.map_congr_left
  intro r hr
  simp only [List.mem_range] at hr
  obtain ⟨a1, a2⟩ := invKey_spec h r hr
  obtain ⟨b1, b2⟩ := invKey_spec h' r hr
  exact h'.inj _ _ a1 b1 (by rw [← e _ a1, a2, b2])

theorem period (hk : 3 ≤ k) : Lt k (4 * k) = Lt k 0 := by
  unfold Lt
  apply listOfKey_congr (goodKey_toN k _ (good_keyAt k hk _)) (goodKey_toN k _ (good_keyAt k hk _))
  intro v hv
  unfold toN keyAt
  rw [show 4 * k % 4 = 0 by omega, show 4 * k / 4 = k by omega, shn_k k hk _ (dec_val k v hv)]
  simp

lemma idx_Lt (hk : 3 ≤ k) (t : ℕ) (x : Vx) (hx : Val (k : ℤ) x) :
    (Lt k t).idxOf (enc k x) = (keyAt k t x).toNat := by
  unfold Lt
  rw [listOfKey_idxOf (goodKey_toN k _ (good_keyAt k hk t)) _ (enc_lt k x hx)]
  unfold toN; rw [dec_enc k x hx]

theorem distinct (hk : 3 ≤ k) (P : ℕ) (hP0 : 0 < P) (hP : P < 4 * k) : Lt k P ≠ Lt k 0 := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  intro hEq
  have key : ∀ x, Val (k : ℤ) x → (keyAt k P x).toNat = (keyAt k 0 x).toNat := by
    intro x hx; rw [← idx_Lt k hk P x hx, ← idx_Lt k hk 0 x hx, hEq]
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ P = 4 * m + r := ⟨P / 4, P % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have e1 : (4 * m + r) / 4 = m := by omega
  have e2 : (4 * m + r) % 4 = r := by omega
  have hf := key .f (show Val (k : ℤ) Vx.f from trivial)
  have hA0 := key (.A 0) (by simp only [Val]; omega)
  have hA1 := key (.A 1) (by simp only [Val]; omega)
  simp only [keyAt, e1, e2, Nat.zero_mod, Nat.zero_div, Function.iterate_zero, id] at hf hA0 hA1
  rw [shn_eq k hk m _ (show Val (k : ℤ) Vx.f from trivial)] at hf
  rw [shn_eq k hk m (.A 0) (by simp only [Val]; omega)] at hA0
  rw [shn_eq k hk m (.A 1) (by simp only [Val]; omega)] at hA1
  have hm : m < k := by omega
  have hmod : (m : ℤ) % k = m := Int.emod_eq_of_lt (by omega) (by omega)
  interval_cases r
  · simp only [base, shm, SE, zero_add, hmod] at hA0
    have hm0 : m ≠ 0 := by omega
    have := r1.spec (k : ℤ) m
    have := r1.spec (k : ℤ) 0
    omega
  · simp only [base, shm, SE, RE] at hf; omega
  · simp only [base, shm, SE, SO, zero_add, hmod] at hA0 hA1
    have := rm1.spec (k : ℤ) m
    have := r1.spec (k : ℤ) 0
    have h1 : ((1 : ℤ) + m) % k = 1 + m ∨ ((1 : ℤ) + m) % k = 0 := by
      rcases Nat.lt_or_ge (m + 1) k with h | h
      · left; exact Int.emod_eq_of_lt (by omega) (by omega)
      · right; rw [show (1 : ℤ) + m = k by omega, Int.emod_self]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp only [Nat.cast_zero, add_zero] at hA1
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at hA1
      have := rm1.spec (k : ℤ) 1
      have := r1.spec (k : ℤ) 1
      omega
    · omega
  · simp only [base, shm, SE, RO] at hf; omega

/-! ### Cocomparability, permutation, connectivity -/

theorem cocomp_L0 (hk : 3 ≤ k) : Cocomp (Ek k) (Lt k 0) := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have gk := goodKey_toN k _ (good_keyAt k hk 0)
  have hlen : (Lt k 0).length = nV k := listOfKey_length _ _
  intro i j l hij hjl h
  have get : ∀ p : Fin (Lt k 0).length, (Lt k 0)[p] < nV k ∧
      toN k (keyAt k 0) (Lt k 0)[p] = p.val := by
    intro p
    have hp : p.val < nV k := by rw [← hlen]; exact p.isLt
    have e : (Lt k 0)[p] = invKey (nV k) (toN k (keyAt k 0)) p.val := by
      rw [Fin.getElem_fin]; exact listOfKey_get _ _ _ _
    rw [e]; exact invKey_spec gk _ hp
  obtain ⟨hi1, hi2⟩ := get i
  obtain ⟨hj1, hj2⟩ := get j
  obtain ⟨hl1, hl2⟩ := get l
  rw [adj_Ek k _ _ hi1 hl1] at h
  rw [adj_Ek k _ _ hi1 hj1, adj_Ek k _ _ hj1 hl1]
  have vi := dec_val k _ hi1
  have vj := dec_val k _ hj1
  have vl := dec_val k _ hl1
  have pi := (good_keyAt k hk 0).1 _ vi
  have pj := (good_keyAt k hk 0).1 _ vj
  have pl := (good_keyAt k hk 0).1 _ vl
  simp only [toN] at hi2 hj2 hl2
  simp only [keyAt, Nat.zero_mod, Nat.zero_div, Function.iterate_zero, id, base] at hi2 hj2 hl2 pi pj pl
  have hij' : (i : ℕ) < j := hij
  have hjl' : (j : ℕ) < l := hjl
  exact cocomp_SE _ hk' _ _ _ vi vj vl (by omega) (by omega) h

theorem perm_L0 (hk : 3 ≤ k) : (Lt k 0).Perm (List.range (nV k)) := by
  have gk := goodKey_toN k _ (good_keyAt k hk 0)
  unfold Lt
  rw [List.perm_ext_iff_of_nodup (listOfKey_nodup gk) List.nodup_range]
  intro x
  rw [List.mem_range]
  exact listOfKey_mem gk x

theorem connected (hk : 3 ≤ k) : (G (Ek k) (nV k)).Connected := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hn : 4 * k + 1 < nV k := by unfold nV; omega
  let gv : Fin (nV k) := ⟨4 * k + 1, hn⟩
  have adjG : ∀ (x y : Vx) (hx : Val (k : ℤ) x) (hy : Val (k : ℤ) y), ad (k : ℤ) x y = true →
      (G (Ek k) (nV k)).Adj ⟨enc k x, enc_lt k x hx⟩ ⟨enc k y, enc_lt k y hy⟩ := by
    intro x y hx hy h
    simp only [G, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl ?_⟩
    · intro e
      have : x = y := by
        rw [← dec_enc k x hx, ← dec_enc k y hy]; exact congrArg (fun v : Fin (nV k) => dec k v.val) e
      subst this; rw [ad_irrefl] at h; exact absurd h (by simp)
    · rw [adj_Ek k _ _ (enc_lt k x hx) (enc_lt k y hy), dec_enc k x hx, dec_enc k y hy]; exact h
  have reach : ∀ v : Fin (nV k), (G (Ek k) (nV k)).Reachable v gv := by
    intro v
    have hv := dec_val k v.val v.isLt
    have hve : v = ⟨enc k (dec k v.val), enc_lt k _ hv⟩ := Fin.ext (enc_dec k v.val v.isLt).symm
    have hg : gv = ⟨enc k .g, enc_lt k .g (show Val (k : ℤ) Vx.g from trivial)⟩ := rfl
    rw [hve, hg]
    generalize dec k v.val = x at hv
    cases x with
    | A i => exact (adjG _ _ hv (show Val (k : ℤ) Vx.g from trivial) (by simp [ad])).reachable
    | B i => exact (adjG _ _ hv (show Val (k : ℤ) Vx.g from trivial) (by simp [ad])).reachable
    | C i =>
      have hb : Val (k : ℤ) (.B i) := hv
      exact (adjG (.C i) (.B i) hv hb (by simp [ad])).reachable.trans
        (adjG (.B i) .g hb (show Val (k : ℤ) Vx.g from trivial) (by simp [ad])).reachable
    | D i =>
      have hb : Val (k : ℤ) (.B i) := hv
      exact (adjG (.D i) (.B i) hv hb (by simp [ad])).reachable.trans
        (adjG (.B i) .g hb (show Val (k : ℤ) Vx.g from trivial) (by simp [ad])).reachable
    | f => exact (adjG _ _ hv (show Val (k : ℤ) Vx.g from trivial) (by simp [ad])).reachable
    | g => rfl
  haveI : Nonempty (Fin (nV k)) := ⟨gv⟩
  exact SimpleGraph.Connected.mk fun u v => (reach u).trans (reach v).symm

end Glue

/-! ## Main theorem -/

/-- For every `k ≥ 3`, `G_k` is a connected cocomparability graph on `4k+2` vertices (with a
cocomparability ordering `S(1/4)` of all its vertices), and the LexBFS⁺ sweeps starting from
`S(1/4)` return to it after exactly `4k` steps and not before. -/
theorem lexcycle_family (k : ℕ) (hk : 3 ≤ k) :
    (G (Ek k) (nV k)).Connected ∧
    (Cocomp (Ek k) (Lt k 0) ∧ (Lt k 0).Perm (List.range (nV k))) ∧
    (lexPlus (Ek k) (nV k))^[4 * k] (Lt k 0) = Lt k 0 ∧
    ∀ P, 0 < P → P < 4 * k → (lexPlus (Ek k) (nV k))^[P] (Lt k 0) ≠ Lt k 0 := by
  refine ⟨connected k hk, ⟨cocomp_L0 k hk, perm_L0 k hk⟩, ?_, ?_⟩
  · rw [iter_Lt k hk, period k hk]
  · intro P hP0 hP
    rw [iter_Lt k hk]
    exact distinct k hk P hP0 hP

/-- No constant bounds LexCycle on connected cocomparability graphs: for every `N` there is a
connected cocomparability graph and a cocomparability ordering whose LexBFS⁺ sweep sequence is
periodic with least period larger than `N`. -/
theorem lexcycle_unbounded (N : ℕ) :
    ∃ (n : ℕ) (E : List (ℕ × ℕ)) (σ : List ℕ) (L : ℕ),
      (G E n).Connected ∧ Cocomp E σ ∧ σ.Perm (List.range n) ∧ N < L ∧
      (lexPlus E n)^[L] σ = σ ∧ ∀ P, 0 < P → P < L → (lexPlus E n)^[P] σ ≠ σ := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := lexcycle_family (N + 3) (by omega)
  exact ⟨_, _, _, 4 * (N + 3), h1, h2, h3, by omega, h4, h5⟩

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

/-! ### Restriction to a module -/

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

/-! ### Module transfer -/

/-- If the vertices `b, …, b+n'-1` form a module of the graph `E` on `{0,…,n-1}`, and that module
with the shift `v ↦ v + b` is a copy of the graph `E'` on `{0,…,n'-1}`, then one LexBFS⁺ step
commutes with restricting to the module. -/
theorem transfer (E' : List (ℕ × ℕ)) (n n' b : ℕ) (σ σ' : List ℕ) (hbn : b + n' ≤ n)
    (hσ : σ.Perm (List.range n)) (hσ' : σ'.Perm (List.range n'))
    (hadj : ∀ v < n', ∀ w < n', adj E (v + b) (w + b) = adj E' v w)
    (hmod : ∀ d, ¬ (b ≤ d ∧ d < b + n') → ∀ a c, b ≤ a → a < b + n' → b ≤ c → c < b + n' →
      adj E d a = adj E d c)
    (hf : σ.filter (fun v => decide (b ≤ v ∧ v < b + n')) = σ'.map (· + b)) :
    (lexPlus E n σ).filter (fun v => decide (b ≤ v ∧ v < b + n')) = (lexPlus E' n' σ').map (· + b) := by
  set p : ℕ → Bool := fun v => decide (b ≤ v ∧ v < b + n') with hp
  have hφ : Function.Injective (· + b : ℕ → ℕ) := fun x y h => by simpa using h
  have hσnd := hσ.nodup_iff.mpr List.nodup_range
  have hσ'nd := hσ'.nodup_iff.mpr List.nodup_range
  obtain ⟨hτ, hC⟩ := lexPlus_crit E n σ hσnd (fun x hx => hσ.symm.subset (by simpa using hx))
  obtain ⟨hτ', hC'⟩ := lexPlus_crit E' n' σ' hσ'nd (fun x hx => hσ'.symm.subset (by simpa using hx))
  set τ := lexPlus E n σ
  set τ' := lexPlus E' n' σ'
  have hL := crit_to_critL E n σ τ (by rw [hτ.length_eq]; simp) hC
  have hL' := crit_to_critL E' n' σ' τ' (by rw [hτ'.length_eq]; simp) hC'
  have h1 := critL_filter E p σ τ
    (fun d hd a c ha hc => hmod d (by simpa [hp] using hd) a c
      (by simp [hp] at ha; omega) (by simp [hp] at ha; omega)
      (by simp [hp] at hc; omega) (by simp [hp] at hc; omega))
    (fun x hx => hσ.symm.subset (by simpa using hτ.subset hx)) hL
  have h2 := critL_map E E' (· + b) hφ σ' τ'
    (fun x hx y hy => hadj x (by simpa using hτ'.subset hx) y (by simpa using hτ'.subset hy)) hL'
  rw [hf] at h1
  apply critL_unique E (σ'.map (· + b)) _ [] _ (by simpa using h1) (by simpa using h2)
  rw [List.perm_ext_iff_of_nodup ((hτ.nodup_iff.mpr List.nodup_range).filter _)
    ((hτ'.nodup_iff.mpr List.nodup_range).map hφ)]
  intro x
  simp only [List.mem_filter, List.mem_map, hp, decide_eq_true_eq]
  constructor
  · rintro ⟨hx, h1, h2⟩
    exact ⟨x - b, hτ'.symm.subset (by simp; omega), by omega⟩
  · rintro ⟨y, hy, rfl⟩
    have := hτ'.subset hy; simp at this
    exact ⟨hτ.symm.subset (by simp; omega), by omega, by omega⟩

/-- Iterated form. -/
theorem transfer_iter (E' : List (ℕ × ℕ)) (n n' b : ℕ) (σ σ' : List ℕ) (hbn : b + n' ≤ n)
    (hσ : σ.Perm (List.range n)) (hσ' : σ'.Perm (List.range n'))
    (hadj : ∀ v < n', ∀ w < n', adj E (v + b) (w + b) = adj E' v w)
    (hmod : ∀ d, ¬ (b ≤ d ∧ d < b + n') → ∀ a c, b ≤ a → a < b + n' → b ≤ c → c < b + n' →
      adj E d a = adj E d c)
    (hf : σ.filter (fun v => decide (b ≤ v ∧ v < b + n')) = σ'.map (· + b)) :
    ∀ j, ((lexPlus E n)^[j] σ).filter (fun v => decide (b ≤ v ∧ v < b + n'))
      = ((lexPlus E' n')^[j] σ').map (· + b) ∧ ((lexPlus E n)^[j] σ).Perm (List.range n)
      ∧ ((lexPlus E' n')^[j] σ').Perm (List.range n')
  | 0 => ⟨hf, hσ, hσ'⟩
  | j + 1 => by
    obtain ⟨h1, h2, h3⟩ := transfer_iter E' n n' b σ σ' hbn hσ hσ' hadj hmod hf j
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨transfer E E' n n' b _ _ hbn h2 h3 hadj hmod h1, ?_, ?_⟩
    · exact (lexPlus_crit E n _ (h2.nodup_iff.mpr List.nodup_range)
        (fun x hx => h2.symm.subset (by simpa using hx))).1
    · exact (lexPlus_crit E' n' _ (h3.nodup_iff.mpr List.nodup_range)
        (fun x hx => h3.symm.subset (by simpa using hx))).1

end Conv

end CocompLex


namespace CocompLex

open LexFam

/-! ## Basic adjacency facts -/

lemma adj_symm (E : List (ℕ × ℕ)) (u v : ℕ) : adj E u v = adj E v u := by
  unfold adj; congr 1; funext e; exact Bool.or_comm _ _

lemma adj_append (E1 E2 : List (ℕ × ℕ)) (u v : ℕ) :
    adj (E1 ++ E2) u v = (adj E1 u v || adj E2 u v) := by
  simp [adj, List.any_append]

def shE (b : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) := E.map (fun e => (e.1 + b, e.2 + b))

lemma adj_shE (b : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) :
    adj (shE b E) u v = true ↔ b ≤ u ∧ b ≤ v ∧ adj E (u - b) (v - b) = true := by
  simp only [adj, shE, List.any_map, List.any_eq_true, Function.comp, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, Prod.exists]
  constructor
  · rintro ⟨a, c, h, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨by omega, by omega, a, c, h, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨by omega, by omega, a, c, h, Or.inr ⟨by omega, by omega⟩⟩
  · rintro ⟨hu, hv, a, c, h, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · exact ⟨a, c, h, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨a, c, h, Or.inr ⟨by omega, by omega⟩⟩

lemma adj_shE_add (b : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) :
    adj (shE b E) (u + b) (v + b) = adj E u v := by
  rw [Bool.eq_iff_iff, adj_shE]; simp

lemma adj_shE_lt (b : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) (h : u < b) : adj (shE b E) u v = false := by
  cases hh : adj (shE b E) u v
  · rfl
  · have := (adj_shE b E u v).mp hh; omega

lemma adj_Ek_lt (k u v : ℕ) (h : adj (Ek k) u v = true) : u < nV k ∧ v < nV k := by
  simp only [adj, Ek, List.any_eq_true, List.mem_filter, List.mem_product, List.mem_range,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists] at h
  obtain ⟨a, c, ⟨⟨ha, hc⟩, _⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := h
  · exact ⟨ha, hc⟩
  · exact ⟨hc, ha⟩

lemma adj_Ek_ge (k u v : ℕ) (h : nV k ≤ u ∨ nV k ≤ v) : adj (Ek k) u v = false := by
  cases hh : adj (Ek k) u v
  · rfl
  · have := adj_Ek_lt k u v hh; omega

/-! ## The disjoint union of copies of `G_k` and the graph `H` -/

def DE : List ℕ → List (ℕ × ℕ)
  | [] => []
  | k :: ks => Ek k ++ shE (nV k) (DE ks)

def ND : List ℕ → ℕ
  | [] => 0
  | k :: ks => nV k + ND ks

noncomputable def LD : List ℕ → List ℕ
  | [] => []
  | k :: ks => Lt k 0 ++ (LD ks).map (· + nV k)

lemma adj_DE_lt : ∀ (ks : List ℕ) (u v : ℕ), adj (DE ks) u v = true → u < ND ks ∧ v < ND ks
  | [], u, v, h => by simp [DE, adj] at h
  | k :: ks, u, v, h => by
    simp only [DE, ND, adj_append, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · have := adj_Ek_lt k u v h; omega
    · obtain ⟨hu, hv, h⟩ := (adj_shE _ _ u v).mp h
      have := adj_DE_lt ks _ _ h; omega

lemma perm_LD (hks : ∀ k ∈ ks, 3 ≤ k) : (LD ks).Perm (List.range (ND ks)) := by
  induction ks with
  | nil => simp [LD, ND]
  | cons k ks ih =>
    simp only [LD, ND]
    have h1 := perm_L0 k (hks k (by simp))
    have h2 := ih (fun k' hk' => hks k' (by simp [hk']))
    rw [List.range_add]
    apply List.Perm.append h1
    have := h2.map (· + nV k)
    refine this.trans ?_
    apply List.Perm.of_eq
    congr 1; funext x; omega

lemma comp_DE (ks : List ℕ) (hks : ∀ k ∈ ks, 3 ≤ k) : ∀ k ∈ ks, ∃ b, b + nV k ≤ ND ks ∧
    (∀ v < nV k, ∀ w < nV k, adj (DE ks) (v + b) (w + b) = adj (Ek k) v w) ∧
    (∀ d a, ¬ (b ≤ d ∧ d < b + nV k) → b ≤ a → a < b + nV k → adj (DE ks) d a = false) ∧
    (LD ks).filter (fun v => decide (b ≤ v ∧ v < b + nV k)) = (Lt k 0).map (· + b) := by
  induction ks with
  | nil => intro k hk; simp at hk
  | cons k1 ks ih =>
    intro k hk
    have hL1 : ∀ x ∈ Lt k1 0, x < nV k1 := fun x hx => by
      simpa using (perm_L0 k1 (hks k1 (by simp))).subset hx
    have hLD : ∀ x ∈ LD ks, x < ND ks := fun x hx => by
      simpa using (perm_LD (fun k' hk' => hks k' (by simp [hk']))).subset hx
    by_cases hk1 : k = k1
    · subst hk1
      refine ⟨0, by simp [ND], ?_, ?_, ?_⟩
      · intro v hv w hw
        simp only [DE, adj_append, Nat.add_zero, adj_shE_lt _ _ _ _ hv, Bool.or_false]
      · intro d a hd ha1 ha2
        simp only [DE, adj_append, adj_shE_lt _ _ _ _ (show a < nV k by omega),
          adj_symm _ d a, Bool.or_false]
        exact adj_Ek_ge k a d (Or.inr (by omega))
      · simp only [LD, List.filter_append, Nat.zero_add, zero_le, true_and, List.map_id']
        rw [List.filter_eq_self.mpr (fun x hx => by simpa using hL1 x hx),
          List.filter_eq_nil_iff.mpr (fun x hx => by
            obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; simp)]
        simp
    · obtain ⟨b, hb, hadj, hno, hfil⟩ := ih (fun k' hk' => hks k' (by simp [hk'])) k
        (by simpa [hk1] using hk)
      refine ⟨b + nV k1, by simp [ND]; omega, ?_, ?_, ?_⟩
      · intro v hv w hw
        simp only [DE, adj_append, adj_Ek_ge k1 (v + (b + nV k1)) _ (Or.inl (by omega)),
          Bool.false_or]
        rw [show v + (b + nV k1) = (v + b) + nV k1 by omega,
          show w + (b + nV k1) = (w + b) + nV k1 by omega, adj_shE_add]
        exact hadj v hv w hw
      · intro d a hd ha1 ha2
        simp only [DE, adj_append, adj_Ek_ge k1 d a (Or.inr (by omega)), Bool.false_or]
        cases hh : adj (shE (nV k1) (DE ks)) d a
        · rfl
        · obtain ⟨h1, h2, h3⟩ := (adj_shE _ _ d a).mp hh
          rw [hno (d - nV k1) (a - nV k1) (by omega) (by omega) (by omega)] at h3
          exact absurd h3 (by simp)
      · simp only [LD, List.filter_append]
        rw [List.filter_eq_nil_iff.mpr (fun x hx => by have := hL1 x hx; simp; omega),
          List.nil_append, List.filter_map]
        have : ((fun v => decide (b + nV k1 ≤ v ∧ v < b + nV k1 + nV k)) ∘ (· + nV k1)) =
            (fun v => decide (b ≤ v ∧ v < b + nV k)) := by
          funext v; simp only [Function.comp, decide_eq_decide]; omega
        rw [this, hfil, List.map_map]
        congr 1; funext x; simp; omega

/-- `H`: a universal vertex `0` joined to the disjoint union of the `G_k`, `k ∈ ks`
(shifted by one). -/
def HE (ks : List ℕ) : List (ℕ × ℕ) := (List.range (ND ks)).map (fun v => (0, v + 1)) ++ shE 1 (DE ks)

def nH (ks : List ℕ) : ℕ := ND ks + 1

noncomputable def LH (ks : List ℕ) : List ℕ := 0 :: (LD ks).map (· + 1)

lemma adj_HE_succ (ks : List ℕ) (v w : ℕ) : adj (HE ks) (v + 1) (w + 1) = adj (DE ks) v w := by
  have : adj ((List.range (ND ks)).map (fun v => (0, v + 1))) (v + 1) (w + 1) = false := by
    simp [adj]
  simp only [HE, adj_append, this, Bool.false_or, adj_shE_add]

lemma adj_HE_zero (ks : List ℕ) (v : ℕ) (hv : v < ND ks) : adj (HE ks) 0 (v + 1) = true := by
  simp only [HE, adj_append, Bool.or_eq_true]
  left
  simp only [adj, List.any_map, List.any_eq_true, List.mem_range, Function.comp]
  exact ⟨v, hv, by simp⟩

lemma perm_LH (ks : List ℕ) (hks : ∀ k ∈ ks, 3 ≤ k) : (LH ks).Perm (List.range (nH ks)) := by
  unfold LH nH
  rw [List.range_succ_eq_map]
  exact ((perm_LD hks).map _).cons 0

/-! ## Cocomparability -/

lemma cocomp_congr (E E' : List (ℕ × ℕ)) (σ : List ℕ)
    (h : ∀ x ∈ σ, ∀ y ∈ σ, adj E x y = adj E' x y) (hc : Cocomp E σ) : Cocomp E' σ := by
  intro i j k hij hjk hik
  simp only [Fin.getElem_fin] at hik ⊢
  rw [← h _ (List.getElem_mem _) _ (List.getElem_mem _)] at hik
  rw [← h _ (List.getElem_mem _) _ (List.getElem_mem _), ← h _ (List.getElem_mem _) _ (List.getElem_mem _)]
  exact hc i j k hij hjk hik

lemma cocomp_map (b : ℕ) (E : List (ℕ × ℕ)) (l : List ℕ) (hc : Cocomp E l) :
    Cocomp (shE b E) (l.map (· + b)) := by
  intro i j k hij hjk hik
  have := hc ⟨i, by simpa using i.2⟩ ⟨j, by simpa using j.2⟩ ⟨k, by simpa using k.2⟩ hij hjk
  simp only [Fin.getElem_fin, List.getElem_map, adj_shE_add] at hik ⊢ this
  exact this hik

lemma cocomp_append (E : List (ℕ × ℕ)) (A B : List ℕ) (hA : Cocomp E A) (hB : Cocomp E B)
    (hx : ∀ a ∈ A, ∀ c ∈ B, adj E a c = false) : Cocomp E (A ++ B) := by
  intro i j k hij hjk hik
  have hij' : i.val < j.val := hij
  have hjk' : j.val < k.val := hjk
  by_cases hkA : k.val < A.length
  · have := hA ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, hkA⟩ (by show i.val < j.val; omega) (by show j.val < k.val; omega)
    simp only [Fin.getElem_fin] at hik ⊢ this
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hik ⊢
    rw [List.getElem_append_left (by omega)]
    exact this hik
  · by_cases hiA : i.val < A.length
    · exfalso
      simp only [Fin.getElem_fin] at hik
      rw [List.getElem_append_left hiA, List.getElem_append_right (by omega)] at hik
      rw [hx _ (List.getElem_mem _) _ (List.getElem_mem _)] at hik
      exact absurd hik (by simp)
    · have hk2 : k.val - A.length < B.length := by have := k.2; simp at this; omega
      have := hB ⟨i - A.length, by omega⟩ ⟨j - A.length, by omega⟩ ⟨k - A.length, hk2⟩
        (by show i.val - A.length < j.val - A.length; omega)
        (by show j.val - A.length < k.val - A.length; omega)
      simp only [Fin.getElem_fin] at hik ⊢ this
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hik ⊢
      rw [List.getElem_append_right (by omega)]
      exact this hik

lemma cocomp_cons_univ (E : List (ℕ × ℕ)) (u : ℕ) (l : List ℕ) (hl : Cocomp E l)
    (hu : ∀ x ∈ l, adj E u x = true) : Cocomp E (u :: l) := by
  intro i j k hij hjk hik
  have hij' : i.val < j.val := hij
  have hjk' : j.val < k.val := hjk
  have hk2 : k.val - 1 < l.length := by have := k.2; simp at this; omega
  obtain ⟨j', hj'⟩ : ∃ j', j.val = j' + 1 := ⟨j.val - 1, by omega⟩
  obtain ⟨k', hk'⟩ : ∃ k', k.val = k' + 1 := ⟨k.val - 1, by omega⟩
  simp only [Fin.getElem_fin, hj', hk', List.getElem_cons_succ] at hik ⊢
  by_cases hi : i.val = 0
  · left
    have : (u :: l)[i.val] = u := by simp [hi]
    rw [this]
    exact hu _ (List.getElem_mem _)
  · obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 1 := ⟨i.val - 1, by omega⟩
    simp only [hi', List.getElem_cons_succ] at hik ⊢
    exact hl ⟨i', by omega⟩ ⟨j', by omega⟩ ⟨k', by omega⟩
      (by show i' < j'; omega) (by show j' < k'; omega) hik

lemma cocomp_LD (ks : List ℕ) (hks : ∀ k ∈ ks, 3 ≤ k) : Cocomp (DE ks) (LD ks) := by
  induction ks with
  | nil => intro i; exact absurd i.2 (by simp [LD])
  | cons k ks ih =>
    have hL1 : ∀ x ∈ Lt k 0, x < nV k := fun x hx => by
      simpa using (perm_L0 k (hks k (by simp))).subset hx
    simp only [DE, LD]
    apply cocomp_append
    · apply cocomp_congr (Ek k) _ _ _ (cocomp_L0 k (hks k (by simp)))
      intro x hx y _
      rw [adj_append, adj_shE_lt _ _ _ _ (hL1 x hx)]; simp
    · apply cocomp_congr (shE (nV k) (DE ks)) _ _ _
        (cocomp_map _ _ _ (ih (fun k' hk' => hks k' (by simp [hk']))))
      intro x hx y _
      obtain ⟨x0, _, rfl⟩ := List.mem_map.mp hx
      rw [adj_append, adj_Ek_ge k _ _ (Or.inl (by omega))]; simp
    · intro a ha c hc
      obtain ⟨c0, _, rfl⟩ := List.mem_map.mp hc
      rw [adj_append, adj_Ek_ge k _ _ (Or.inr (by omega)), adj_shE_lt _ _ _ _ (hL1 a ha)]; rfl

lemma cocomp_LH (ks : List ℕ) (hks : ∀ k ∈ ks, 3 ≤ k) : Cocomp (HE ks) (LH ks) := by
  have hLD : ∀ x ∈ LD ks, x < ND ks := fun x hx => by simpa using (perm_LD hks).subset hx
  apply cocomp_cons_univ
  · apply cocomp_congr (shE 1 (DE ks)) _ _ _ (cocomp_map _ _ _ (cocomp_LD ks hks))
    intro x hx y hy
    obtain ⟨x0, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y0, _, rfl⟩ := List.mem_map.mp hy
    rw [adj_HE_succ, adj_shE_add]
  · intro x hx
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
    exact adj_HE_zero ks x0 (hLD x0 hx0)

/-! ## Connectedness -/

theorem connected_H (ks : List ℕ) : (G (HE ks) (nH ks)).Connected := by
  let z : Fin (nH ks) := ⟨0, by simp [nH]⟩
  have reach : ∀ v : Fin (nH ks), (G (HE ks) (nH ks)).Reachable v z := by
    intro v
    by_cases hv : v.val = 0
    · have : v = z := Fin.ext hv
      rw [this]
    · apply SimpleGraph.Adj.reachable
      simp only [G, SimpleGraph.fromRel_adj]
      refine ⟨fun h => hv (by rw [h]), Or.inr ?_⟩
      obtain ⟨w, hw⟩ : ∃ w, v.val = w + 1 := ⟨v.val - 1, by omega⟩
      have := v.2; simp only [nH] at this
      show adj (HE ks) 0 v.val = true
      rw [hw]; exact adj_HE_zero ks w (by omega)
  haveI : Nonempty (Fin (nH ks)) := ⟨z⟩
  exact SimpleGraph.Connected.mk fun u v => (reach u).trans (reach v).symm

/-! ## Periods -/

lemma period_dvd (k : ℕ) (hk : 3 ≤ k) (j P : ℕ)
    (h : (lexPlus (Ek k) (nV k))^[j + P] (Lt k 0) = (lexPlus (Ek k) (nV k))^[j] (Lt k 0)) :
    4 * k ∣ P := by
  obtain ⟨_, _, h4, hd⟩ := lexcycle_family k hk
  set f := lexPlus (Ek k) (nV k)
  set x := Lt k 0
  have hx : Function.IsPeriodicPt f (4 * k) x := h4
  have hmem : x ∈ Function.periodicPts f := Function.mk_mem_periodicPts (by omega) hx
  have hm : Function.minimalPeriod f x = 4 * k := by
    have hle := hx.minimalPeriod_le (by omega)
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hmem
    by_contra hne
    exact hd _ hpos (by omega) (Function.iterate_minimalPeriod)
  have hP : Function.IsPeriodicPt f P (f^[j] x) := by
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [← Function.iterate_add_apply, Nat.add_comm]; exact h
  have := hP.minimalPeriod_dvd
  rwa [Function.minimalPeriod_apply_iterate hmem, hm] at this

theorem H_period_dvd (ks : List ℕ) (hks : ∀ k ∈ ks, 3 ≤ k) (j P : ℕ)
    (h : (lexPlus (HE ks) (nH ks))^[j + P] (LH ks) = (lexPlus (HE ks) (nH ks))^[j] (LH ks)) :
    ∀ k ∈ ks, 4 * k ∣ P := by
  intro k hk
  obtain ⟨b, hb, hadj, hno, hfil⟩ := comp_DE ks hks k hk
  have hLD : ∀ x ∈ LD ks, x < ND ks := fun x hx => by simpa using (perm_LD hks).subset hx
  have T := transfer_iter (HE ks) (Ek k) (nH ks) (nV k) (b + 1) (LH ks) (Lt k 0)
    (by simp [nH]; omega) (perm_LH ks hks) (perm_L0 k (hks k hk))
    (by
      intro v hv w hw
      rw [show v + (b + 1) = (v + b) + 1 by omega, show w + (b + 1) = (w + b) + 1 by omega,
        adj_HE_succ]
      exact hadj v hv w hw)
    (by
      intro d hd a c ha1 ha2 hc1 hc2
      obtain ⟨a0, rfl⟩ : ∃ a0, a = a0 + 1 := ⟨a - 1, by omega⟩
      obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := ⟨c - 1, by omega⟩
      rcases d with _ | d0
      · rw [adj_HE_zero ks a0 (by omega), adj_HE_zero ks c0 (by omega)]
      · rw [adj_HE_succ, adj_HE_succ, hno d0 a0 (by omega) (by omega) (by omega),
          hno d0 c0 (by omega) (by omega) (by omega)])
    (by
      unfold LH
      rw [List.filter_cons_of_neg (by simp), List.filter_map]
      have : ((fun v => decide (b + 1 ≤ v ∧ v < b + 1 + nV k)) ∘ (· + 1)) =
          (fun v => decide (b ≤ v ∧ v < b + nV k)) := by
        funext v; simp only [Function.comp, decide_eq_decide]; omega
      rw [this, hfil, List.map_map]
      rfl)
  have e := (T (j + P)).1
  rw [h, (T j).1] at e
  have hinj : Function.Injective (List.map (· + (b + 1))) :=
    List.map_injective_iff.mpr (fun x y hxy => by simpa using hxy)
  exact period_dvd k (hks k hk) j P (hinj e).symm

lemma ND_eq (ks : List ℕ) : ND ks = (ks.map (fun k => 4 * k + 2)).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [ND, ih, nV]

/-- The sweep sequence from any ordering of `{0,…,n-1}` is eventually periodic. -/
theorem eventually_periodic (E : List (ℕ × ℕ)) (n : ℕ) (σ : List ℕ) (hσ : σ.Perm (List.range n)) :
    ∃ j P, 0 < P ∧ (lexPlus E n)^[j + P] σ = (lexPlus E n)^[j] σ := by
  have hperm : ∀ j, ((lexPlus E n)^[j] σ).Perm (List.range n) := by
    intro j
    induction j with
    | zero => exact hσ
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (lexPlus_crit E n _ (ih.nodup_iff.mpr List.nodup_range)
        (fun x hx => ih.symm.subset (by simpa using hx))).1
  let S := (List.range n).permutations.toFinset
  let g : ℕ → S := fun j => ⟨(lexPlus E n)^[j] σ, by
    simp only [S, List.mem_toFinset, List.mem_permutations]; exact hperm j⟩
  obtain ⟨a, c, hac, hg⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hg' : (lexPlus E n)^[a] σ = (lexPlus E n)^[c] σ := congrArg Subtype.val hg
  rcases Nat.lt_or_gt_of_ne hac with h | h
  · exact ⟨a, c - a, by omega, by rw [Nat.add_sub_cancel' h.le]; exact hg'.symm⟩
  · exact ⟨c, a - c, by omega, by rw [Nat.add_sub_cancel' h.le]; exact hg'⟩

/-- Main theorem for a list `ks` of parameters `≥ 3`: `H` is a connected cocomparability graph on
`1 + Σ (4k+2)` vertices; its LexBFS⁺ sweep sequence from the cocomparability ordering `LH` is
eventually periodic, and every eventual period is divisible by `4k` for every `k ∈ ks`. -/
theorem lexcycle_H (ks : List ℕ) (hks : ∀ k ∈ ks, 3 ≤ k) :
    (G (HE ks) (nH ks)).Connected ∧ Cocomp (HE ks) (LH ks) ∧ (LH ks).Perm (List.range (nH ks)) ∧
    nH ks = 1 + (ks.map (fun k => 4 * k + 2)).sum ∧
    (∃ j P, 0 < P ∧ (lexPlus (HE ks) (nH ks))^[j + P] (LH ks) = (lexPlus (HE ks) (nH ks))^[j] (LH ks)) ∧
    ∀ j P, (lexPlus (HE ks) (nH ks))^[j + P] (LH ks) = (lexPlus (HE ks) (nH ks))^[j] (LH ks) →
      ∀ k ∈ ks, 4 * k ∣ P :=
  ⟨connected_H ks, cocomp_LH ks hks, perm_LH ks hks, by rw [nH, ND_eq]; omega,
    eventually_periodic _ _ _ (perm_LH ks hks), H_period_dvd ks hks⟩

/-! ## The superpolynomial corollary (finite form) -/

/-- The odd primes `3 ≤ p ≤ m`. -/
def oddPrimes (m : ℕ) : List ℕ := (List.range (m + 1)).filter (fun p => decide (Nat.Prime p ∧ 3 ≤ p))

lemma prod_primes_dvd (P : ℕ) : ∀ l : List ℕ, l.Nodup → (∀ p ∈ l, p.Prime) → (∀ p ∈ l, p ∣ P) →
    l.prod ∣ P
  | [], _, _, _ => by simp
  | p :: l, hnd, hpr, hdv => by
    have hnd' := List.nodup_cons.mp hnd
    have ih := prod_primes_dvd P l hnd'.2 (fun q hq => hpr q (by simp [hq])) (fun q hq => hdv q (by simp [hq]))
    have hcop : Nat.Coprime p l.prod := by
      rw [Nat.coprime_list_prod_right_iff]
      intro q hq
      exact (Nat.coprime_primes (hpr p (by simp)) (hpr q (by simp [hq]))).mpr
        (fun e => hnd'.1 (e ▸ hq))
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdv p (by simp)) ih

/-- For every `m ≥ 3` there is a connected cocomparability graph on
`n = 1 + Σ_{3 ≤ p ≤ m, p prime} (4p+2)` vertices, with a cocomparability ordering `σ` of all its
vertices, whose LexBFS⁺ sweep sequence from `σ` is eventually periodic, and every eventual period
is divisible by `4 · ∏_{3 ≤ p ≤ m, p prime} p`. (By the prime number theorem this gives
LexCycle ≥ exp((1/2 - o(1)) √(n ln n)); that estimate is not formalised here.) -/
theorem lexcycle_superpoly (m : ℕ) (hm : 3 ≤ m) :
    ∃ (n : ℕ) (E : List (ℕ × ℕ)) (σ : List ℕ),
      (G E n).Connected ∧ Cocomp E σ ∧ σ.Perm (List.range n) ∧
      n = 1 + ((oddPrimes m).map (fun p => 4 * p + 2)).sum ∧
      (∃ j P, 0 < P ∧ (lexPlus E n)^[j + P] σ = (lexPlus E n)^[j] σ) ∧
      ∀ j P, (lexPlus E n)^[j + P] σ = (lexPlus E n)^[j] σ → 4 * (oddPrimes m).prod ∣ P := by
  have hks : ∀ k ∈ oddPrimes m, 3 ≤ k := fun k hk => by
    simp only [oddPrimes, List.mem_filter, decide_eq_true_eq] at hk; exact hk.2.2
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lexcycle_H (oddPrimes m) hks
  refine ⟨_, _, _, h1, h2, h3, h4, h5, ?_⟩
  intro j P hP
  have hd := h6 j P hP
  have h3m : 3 ∈ oddPrimes m := by
    simp only [oddPrimes, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, Nat.prime_three, le_refl _⟩
  have h4P : 4 ∣ P := Nat.dvd_trans ⟨3, rfl⟩ (hd 3 h3m)
  have hprod : (oddPrimes m).prod ∣ P := by
    apply prod_primes_dvd P _ ((List.nodup_range).filter _)
    · intro p hp
      simp only [oddPrimes, List.mem_filter, decide_eq_true_eq] at hp; exact hp.2.1
    · intro p hp
      exact Nat.dvd_trans (Dvd.intro_left 4 rfl) (hd p hp)
  have hcop : Nat.Coprime 4 (oddPrimes m).prod := by
    rw [Nat.coprime_list_prod_right_iff]
    intro p hp
    simp only [oddPrimes, List.mem_filter, decide_eq_true_eq] at hp
    have h2p : Nat.Coprime 2 p :=
      (Nat.coprime_primes Nat.prime_two hp.2.1).mpr (by omega)
    simpa using Nat.Coprime.pow_left 2 h2p
  exact hcop.mul_dvd_of_dvd_of_dvd h4P hprod

/-! ## No polynomial bound (fully formal) -/

lemma centralBinom_dvd_of_all_dvd (r P : ℕ) (hr : 0 < r) (hP : P ≠ 0)
    (h : ∀ i, 1 ≤ i → i ≤ 2 * r → i ∣ P) : r.centralBinom ∣ P := by
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.centralBinom_pos r).ne' hP]
  intro p hp
  rw [← hp.pow_dvd_iff_le_factorization hP]
  apply h
  · exact Nat.one_le_pow _ _ hp.pos
  · rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.pow_factorization_choose_le (by omega)

/-- `ks = 3, 4, …, 2r`. -/
def upTo (r : ℕ) : List ℕ := List.range' 3 (2 * r - 2)

lemma nH_upTo_le (r : ℕ) (hr : 2 ≤ r) : nH (upTo r) ≤ 32 * r ^ 2 := by
  rw [nH, ND_eq]
  have hb : ((upTo r).map (fun k => 4 * k + 2)).sum ≤ ((upTo r).map (fun k => 4 * k + 2)).length • (8 * r + 2) := by
    apply List.sum_le_card_nsmul
    intro x hx
    simp only [upTo, List.mem_map, List.mem_range'_1] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    omega
  simp only [List.length_map, upTo, List.length_range', smul_eq_mul] at hb
  have : (2 * r - 2) * (8 * r + 2) ≤ 2 * r * (8 * r + 2) := Nat.mul_le_mul_right _ (by omega)
  unfold upTo
  generalize ((List.range' 3 (2 * r - 2)).map (fun k => 4 * k + 2)).sum = S at hb ⊢
  nlinarith

/-- For every `r ≥ 2` there is a connected cocomparability graph on `2 ≤ n ≤ 32 r²` vertices, with a
cocomparability ordering `σ`, whose sweep sequence from `σ` is eventually periodic, and every
eventual period `P > 0` is a multiple of the central binomial coefficient `C(2r, r)`, so that
`4^r ≤ 2r · P`. -/
theorem lexcycle_centralBinom (r : ℕ) (hr : 2 ≤ r) :
    ∃ (n : ℕ) (E : List (ℕ × ℕ)) (σ : List ℕ),
      2 ≤ n ∧ n ≤ 32 * r ^ 2 ∧
      (G E n).Connected ∧ Cocomp E σ ∧ σ.Perm (List.range n) ∧
      (∃ j P, 0 < P ∧ (lexPlus E n)^[j + P] σ = (lexPlus E n)^[j] σ) ∧
      ∀ j P, 0 < P → (lexPlus E n)^[j + P] σ = (lexPlus E n)^[j] σ →
        r.centralBinom ∣ P ∧ 4 ^ r ≤ 2 * r * P := by
  have hks : ∀ k ∈ upTo r, 3 ≤ k := fun k hk => by
    simp only [upTo, List.mem_range'_1] at hk; omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lexcycle_H (upTo r) hks
  have h3m : 3 ∈ upTo r := by simp only [upTo, List.mem_range'_1]; omega
  refine ⟨_, _, _, ?_, nH_upTo_le r hr, h1, h2, h3, h5, ?_⟩
  · rw [h4]
    have : 4 * 3 + 2 ≤ ((upTo r).map (fun k => 4 * k + 2)).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := fun k => 4 * k + 2) h3m)
    omega
  · intro j P hP0 hP
    have hd := h6 j P hP
    have hdiv : r.centralBinom ∣ P := by
      apply centralBinom_dvd_of_all_dvd r P (by omega) (by omega)
      intro i hi1 hi2
      by_cases hi3 : 3 ≤ i
      · exact Nat.dvd_trans (Dvd.intro_left 4 rfl) (hd i (by simp only [upTo, List.mem_range'_1]; omega))
      · have h4 : 4 ∣ P := Nat.dvd_trans ⟨3, rfl⟩ (hd 3 h3m)
        exact Nat.dvd_trans (by interval_cases i <;> norm_num) h4
    refine ⟨hdiv, ?_⟩
    have := Nat.four_pow_le_two_mul_self_mul_centralBinom r (by omega)
    have := Nat.le_of_dvd hP0 hdiv
    calc 4 ^ r ≤ 2 * r * r.centralBinom := by assumption
      _ ≤ 2 * r * P := Nat.mul_le_mul_left _ this

lemma exists_pow_lt_four_pow (K : ℕ) : ∃ r, 2 ≤ r ∧ r ^ K < 4 ^ r := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt K (show (1 : ℝ) < 4 by norm_num)
  have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).and
    (Filter.eventually_ge_atTop 2)
  obtain ⟨r, hr, hr2⟩ := hev.exists
  refine ⟨r, hr2, ?_⟩
  have h4 : (0 : ℝ) < 4 ^ r := by positivity
  rw [div_lt_one h4] at hr
  exact_mod_cast hr

/-- LexCycle is not bounded by any polynomial on connected cocomparability graphs: for every `d`
there is a connected cocomparability graph on `n ≥ 2` vertices and a cocomparability ordering `σ`
of it whose sweep sequence is eventually periodic, with every eventual period larger than `n ^ d`. -/
theorem lexcycle_not_polynomial (d : ℕ) :
    ∃ (n : ℕ) (E : List (ℕ × ℕ)) (σ : List ℕ),
      2 ≤ n ∧ (G E n).Connected ∧ Cocomp E σ ∧ σ.Perm (List.range n) ∧
      (∃ j P, 0 < P ∧ (lexPlus E n)^[j + P] σ = (lexPlus E n)^[j] σ) ∧
      ∀ j P, 0 < P → (lexPlus E n)^[j + P] σ = (lexPlus E n)^[j] σ → n ^ d < P := by
  obtain ⟨r, hr, hlt⟩ := exists_pow_lt_four_pow (7 * d + 2)
  obtain ⟨n, E, σ, hn2, hn, h1, h2, h3, h5, h6⟩ := lexcycle_centralBinom r hr
  refine ⟨n, E, σ, hn2, h1, h2, h3, h5, ?_⟩
  intro j P hP0 hP
  have hb := (h6 j P hP0 hP).2
  -- n ≤ 32 r² ≤ r⁷, so n^d ≤ r^(7d); and 2r ≤ r², so 4^r ≤ r² P.
  have h32 : 32 ≤ r ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ r ^ 5 := Nat.pow_le_pow_left hr 5
  have hn7 : n ≤ r ^ 7 := by
    calc n ≤ 32 * r ^ 2 := hn
      _ ≤ r ^ 5 * r ^ 2 := Nat.mul_le_mul_right _ h32
      _ = r ^ 7 := by ring
  have hnd : n ^ d ≤ r ^ (7 * d) := by
    calc n ^ d ≤ (r ^ 7) ^ d := Nat.pow_le_pow_left hn7 d
      _ = r ^ (7 * d) := by ring
  have h2r : 2 * r ≤ r ^ 2 := by nlinarith
  have hP2 : 4 ^ r ≤ r ^ 2 * P := le_trans hb (Nat.mul_le_mul_right _ h2r)
  by_contra hcon
  push_neg at hcon
  have : r ^ (7 * d + 2) ≥ 4 ^ r := by
    calc 4 ^ r ≤ r ^ 2 * P := hP2
      _ ≤ r ^ 2 * r ^ (7 * d) := Nat.mul_le_mul_left _ (le_trans hcon hnd)
      _ = r ^ (7 * d + 2) := by ring
  omega

end CocompLex

#print axioms CocompLex.lexcycle_H
#print axioms CocompLex.lexcycle_superpoly
#print axioms CocompLex.lexcycle_centralBinom
#print axioms CocompLex.lexcycle_not_polynomial

#print axioms CocompLex.lexcycle_family
#print axioms CocompLex.lexcycle_unbounded
