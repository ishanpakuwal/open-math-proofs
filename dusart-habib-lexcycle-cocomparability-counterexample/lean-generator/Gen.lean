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
