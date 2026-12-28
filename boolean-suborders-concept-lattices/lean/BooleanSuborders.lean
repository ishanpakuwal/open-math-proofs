import Mathlib

open Set Function Order Concept

namespace BooleanFCA

variable {α β : Type*}

/-- `[H, N]` is (a relabelling of) the contranominal scale of dimension `k`. -/
def IsContranominal (r : α → β → Prop) (k : ℕ) (H : Set α) (N : Set β) : Prop :=
  ∃ (g : Fin k → α) (m : Fin k → β), range g = H ∧ range m = N ∧ ∀ i j, r (g i) (m j) ↔ i ≠ j

/-- The Boolean lattice of dimension `k`: the concept lattice of the contranominal scale. -/
abbrev B (k : ℕ) : Type := Concept (Fin k) (Fin k) (· ≠ ·)

/-- The set `SRB_k` of reduced Boolean subcontexts of dimension `k`. -/
def SRB (r : α → β → Prop) (k : ℕ) : Set (Set α × Set β) :=
  {S | IsContranominal r k S.1 S.2}

/-- The set `SOB_k` of Boolean suborders of dimension `k` of the concept lattice. -/
def SOB (r : α → β → Prop) (k : ℕ) : Set (Set (Concept α β r)) :=
  {S | Nonempty (S ≃o B k)}

/-- No two objects have the same row, no two attributes have the same column. -/
def Clarified (r : α → β → Prop) : Prop :=
  (∀ a a', (∀ b, r a b ↔ r a' b) → a = a') ∧ (∀ b b', (∀ a, r a b ↔ r a b') → b = b')

/-- No object and no attribute is reducible. -/
def Reduced (r : α → β → Prop) : Prop :=
  (∀ (a : α) (X : Set α), a ∉ X → upperPolar r {a} ≠ upperPolar r X) ∧
  (∀ (b : β) (X : Set β), b ∉ X → lowerPolar r {b} ≠ lowerPolar r X)

theorem Reduced.clarified {r : α → β → Prop} (h : Reduced r) : Clarified r := by
  constructor
  · intro a a' e
    by_contra hne
    apply h.1 a {a'} (by simpa using hne)
    ext b; simp [mem_upperPolar_iff, e b]
  · intro b b' e
    by_contra hne
    apply h.2 b {b'} (by simpa using hne)
    ext a; simp [mem_lowerPolar_iff, e a]

/-- The Boolean lattice of dimension `k` is the power set of a `k`-element set. -/
noncomputable def boolIso (k : ℕ) : B k ≃o Set (Fin k) :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun c : B k => c.extent) (fun _ _ => Iff.rfl)) (by
      intro s
      have hu : upperPolar (fun i j : Fin k => i ≠ j) s = sᶜ := by
        ext j; simp only [mem_upperPolar_iff, mem_compl_iff]
        exact ⟨fun h hj => h hj rfl, fun h a ha e => h (e ▸ ha)⟩
      have hl : lowerPolar (fun i j : Fin k => i ≠ j) sᶜ = s := by
        ext j; simp only [mem_lowerPolar_iff, mem_compl_iff]
        exact ⟨fun h => by_contra fun hj => h hj rfl, fun h a ha e => ha (e ▸ h)⟩
      exact ⟨⟨s, sᶜ, hu, hl⟩, rfl⟩)

theorem mem_SOB_iff {r : α → β → Prop} {k : ℕ} {S : Set (Concept α β r)} :
    S ∈ SOB r k ↔ ∃ f : Set (Fin k) ↪o Concept α β r, range f = S := by
  constructor
  · rintro ⟨e⟩
    let e' := (e.trans (boolIso k)).symm
    refine ⟨e'.toOrderEmbedding.trans (OrderEmbedding.subtype _), ?_⟩
    ext x; constructor
    · rintro ⟨y, rfl⟩; exact (e' y).2
    · intro hx; exact ⟨e'.symm ⟨x, hx⟩, by simp⟩
  · rintro ⟨f, rfl⟩
    exact ⟨(f.orderIso.symm.trans (boolIso k).symm)⟩

section main
variable {r : α → β → Prop} {k : ℕ}

open Classical in
/-- The embedding: atoms go to object concepts, coatoms to attribute concepts. -/
noncomputable def phi (r : α → β → Prop) (g : Fin k → α) (m : Fin k → β) (T : Set (Fin k)) :
    Concept α β r :=
  if T = univ then ⊤ else if h : ∃ j, T = {j}ᶜ then ofAttribute r (m h.choose)
  else ofObjects r (g '' T)

theorem phi_compl (g : Fin k → α) (m : Fin k → β) (j : Fin k) :
    phi r g m {j}ᶜ = ofAttribute r (m j) := by
  have h1 : ({j}ᶜ : Set (Fin k)) ≠ univ := by
    intro h; have : j ∈ ({j}ᶜ : Set (Fin k)) := h ▸ mem_univ j
    simp at this
  have h : ∃ i, ({j}ᶜ : Set (Fin k)) = {i}ᶜ := ⟨j, rfl⟩
  have h2 : h.choose = j := by
    have := h.choose_spec
    rw [compl_inj_iff, singleton_eq_singleton_iff] at this
    exact this.symm
  rw [phi, ite_eq_right h1, dite_eq_left h, h2]

theorem phi_obj (g : Fin k → α) (m : Fin k → β) (T : Set (Fin k)) (h1 : T ≠ univ)
    (h2 : ¬ ∃ j, T = {j}ᶜ) : phi r g m T = ofObjects r (g '' T) := by
  rw [phi, ite_eq_right h1, dite_eq_right h2]

theorem phi_univ (g : Fin k → α) (m : Fin k → β) : phi r g m univ = ⊤ := by
  rw [phi, ite_eq_left rfl]

theorem phi_singleton (hk : 3 ≤ k) (g : Fin k → α) (m : Fin k → β) (i : Fin k) :
    phi r g m {i} = ofObject r (g i) := by
  have key : ∀ j : Fin k, ∃ l, l ≠ i ∧ l ≠ j := by
    intro j
    by_contra hc
    push Not at hc
    have : (Finset.univ : Finset (Fin k)) ⊆ {i, j} := by
      intro l _
      by_cases h : l = i
      · simp [h]
      · simp [hc l h]
    have := Finset.card_le_card this
    have h2 := Finset.card_le_two (a := i) (b := j)
    simp at this; omega
  rw [phi_obj]
  · simp
  · intro h
    obtain ⟨l, h1, _⟩ := key i
    have : l ∈ ({i} : Set (Fin k)) := h ▸ mem_univ l
    exact h1 this
  · rintro ⟨j, h⟩
    obtain ⟨l, h1, h2⟩ := key j
    have : l ∈ ({i} : Set (Fin k)) := by rw [h]; exact h2
    exact h1 this

theorem phi_cases (T : Set (Fin k)) :
    T = univ ∨ (∃ j, T = {j}ᶜ) ∨ (T ≠ univ ∧ ¬ ∃ j, T = {j}ᶜ) := by tauto

theorem phi_le_iff {g : Fin k → α} {m : Fin k → β}
    (h : ∀ i j, r (g i) (m j) ↔ i ≠ j) (T U : Set (Fin k)) :
    phi r g m T ≤ phi r g m U ↔ T ⊆ U := by
  have low : ∀ T : Set (Fin k), ∀ i ∈ T, ofObject r (g i) ≤ phi r g m T := by
    intro T i hi
    rcases phi_cases T with rfl | ⟨j, rfl⟩ | ⟨h1, h2⟩
    · rw [phi_univ]; exact le_top
    · rw [phi_compl, ofObject_le_ofAttribute_iff, h]; exact hi
    · rw [phi_obj _ _ _ h1 h2, ofObjects_le_iff, singleton_subset_iff]
      exact subset_lowerPolar_upperPolar r _ (mem_image_of_mem g hi)
  have up : ∀ T : Set (Fin k), ∀ i ∉ T, phi r g m T ≤ ofAttribute r (m i) := by
    intro T i hi
    rcases phi_cases T with rfl | ⟨j, rfl⟩ | ⟨h1, h2⟩
    · exact absurd (mem_univ i) hi
    · have : i = j := by simpa using hi
      rw [phi_compl, this]
    · rw [phi_obj _ _ _ h1 h2, ofObjects_le_iff]
      rintro _ ⟨t, ht, rfl⟩
      have : r (g t) (m i) := (h t i).2 (fun e => hi (e ▸ ht))
      simpa [mem_lowerPolar_iff] using this
  constructor
  · intro hle i hi
    by_contra hU
    have := ((low T i hi).trans hle).trans (up U i hU)
    rw [ofObject_le_ofAttribute_iff, h] at this
    exact this rfl
  · intro hTU
    rcases phi_cases U with rfl | ⟨j, rfl⟩ | ⟨h1, h2⟩
    · rw [phi_univ]; exact le_top
    · rw [phi_compl]
      exact up T j (fun hj => absurd rfl (show j ≠ j from hTU hj))
    · have hT1 : T ≠ univ := fun e => h1 (univ_subset_iff.1 (e ▸ hTU))
      have hT2 : ¬ ∃ j, T = {j}ᶜ := by
        rintro ⟨j, rfl⟩
        by_cases hj : j ∈ U
        · apply h1
          ext x; simp only [mem_univ, iff_true]
          by_cases hx : x = j
          · exact hx ▸ hj
          · exact hTU hx
        · exact h2 ⟨j, subset_antisymm (fun x hx (e : x = j) => hj (e ▸ hx)) hTU⟩
      rw [phi_obj _ _ _ h1 h2, phi_obj _ _ _ hT1 hT2, ofObjects_le_iff]
      exact (image_mono hTU).trans (subset_lowerPolar_upperPolar r _)

/-- Two order embeddings of a power set with the same range agree up to a permutation. -/
theorem same_range {P : Type*} [PartialOrder P] (f f' : Set (Fin k) ↪o P)
    (h : range f = range f') (i : Fin k) :
    (∃ j, f' {i} = f {j}) ∧ (∃ j, f' {i}ᶜ = f {j}ᶜ) := by
  let e : Set (Fin k) ≃o Set (Fin k) :=
    (f'.orderIso.trans (Set.orderIsoOfEq _ _ h.symm)).trans f.orderIso.symm
  have he : ∀ T, f (e T) = f' T := by
    intro T
    have : f.orderIso (e T) = (Set.orderIsoOfEq _ _ h.symm) (f'.orderIso T) := by simp [e]
    exact congrArg Subtype.val this
  constructor
  · have : IsAtom (e {i}) := (OrderIso.isAtom_iff e _).2 (Set.isAtom_singleton i)
    obtain ⟨j, hj⟩ := Set.isAtom_iff.1 this
    exact ⟨j, by rw [← he, hj]⟩
  · have : IsCoatom (e {i}ᶜ) := (OrderIso.isCoatom_iff e _).2 (Set.isCoatom_singleton_compl i)
    obtain ⟨j, hj⟩ := (Set.isCoatom_iff _).1 this
    exact ⟨j, by rw [← he, hj]⟩

theorem ofObject_inj (hc : Clarified r) {a a' : α} (h : ofObject r a = ofObject r a') : a = a' := by
  apply hc.1
  intro b
  have := congrArg (fun c => b ∈ c.intent) h
  simpa [mem_upperPolar_iff] using this

theorem ofAttribute_inj (hc : Clarified r) {b b' : β} (h : ofAttribute r b = ofAttribute r b') :
    b = b' := by
  apply hc.2
  intro a
  have := congrArg (fun c => a ∈ c.extent) h
  simpa [mem_lowerPolar_iff] using this

instance [Finite α] : Finite (Concept α β r) := Finite.of_injective _ extent_injective

/-- **The conjecture holds in every dimension `k ≥ 3`.** -/
theorem card_le_of_three_le [Finite α] (hc : Clarified r) (hk : 3 ≤ k) :
    (SRB r k).ncard ≤ (SOB r k).ncard := by
  classical
  choose g m hg hm h using fun (S : SRB r k) => S.2
  let f : SRB r k → (Set (Fin k) ↪o Concept α β r) := fun S =>
    OrderEmbedding.ofMapLEIff (phi r (g S) (m S)) (phi_le_iff (h S))
  let G : SRB r k → SOB r k := fun S => ⟨range (f S), mem_SOB_iff.2 ⟨f S, rfl⟩⟩
  have key : ∀ S S' : SRB r k, range (f S) = range (f S') →
      S'.1.1 ⊆ S.1.1 ∧ S'.1.2 ⊆ S.1.2 := by
    intro S S' e
    have sr := same_range (f S) (f S') e
    constructor
    · rw [← hg S, ← hg S']
      rintro _ ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := (sr i).1
      change phi r _ _ _ = phi r _ _ _ at hj
      rw [phi_singleton hk, phi_singleton hk] at hj
      exact ⟨j, (ofObject_inj hc hj).symm⟩
    · rw [← hm S, ← hm S']
      rintro _ ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := (sr i).2
      change phi r _ _ _ = phi r _ _ _ at hj
      rw [phi_compl, phi_compl] at hj
      exact ⟨j, (ofAttribute_inj hc hj).symm⟩
  have hG : Injective G := by
    intro S S' e
    have e' : range (f S) = range (f S') := congrArg Subtype.val e
    have a := key S S' e'
    have b := key S' S e'.symm
    exact Subtype.ext (Prod.ext (subset_antisymm b.1 a.1) (subset_antisymm b.2 a.2))
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective G hG

theorem card_le_zero [Finite α] : (SRB r 0).ncard ≤ (SOB r 0).ncard := by
  have h1 : SRB r 0 ⊆ {((∅ : Set α), (∅ : Set β))} := by
    rintro ⟨H, N⟩ ⟨g, m, hg, hm, _⟩
    simp only [range_eq_empty] at hg hm
    simp [← hg, ← hm]
  have h2 : (SOB r 0).Nonempty := by
    refine ⟨{⊥}, mem_SOB_iff.2 ⟨OrderEmbedding.ofMapLEIff (fun _ => ⊥) ?_, ?_⟩⟩
    · intro a b; simp [Subsingleton.elim a b]
    · ext x; simp
  calc _ ≤ 1 := (ncard_le_ncard h1).trans (by simp)
    _ ≤ _ := (ncard_pos (toFinite _)).2 h2

end main

section definitions
/-! ### The definition of `SRB` agrees with the paper's Definition 1 -/
variable {k : ℕ}

/-- In a reduced context with Boolean concept lattice, object concepts are atoms. -/
theorem ofObject_atom {s : α → β → Prop} (hs : Reduced s) (E : Concept α β s ≃o Set (Fin k))
    (a : α) : ∃ i, E (ofObject s a) = {i} := by
  by_contra hno
  push Not at hno
  apply hs.1 a ((ofObject s a).extent \ {a}) (by simp)
  have ha : a ∈ (ofObject s a).extent := subset_lowerPolar_upperPolar s _ rfl
  have h1 : ofObjects s ((ofObject s a).extent \ {a}) ≤ ofObject s a :=
    ofObjects_le_iff.2 sdiff_subset
  have h2 : ofObject s a ≤ ofObjects s ((ofObject s a).extent \ {a}) := by
    rw [← E.le_iff_le]
    intro i hi
    have h3 : E.symm {i} ≤ ofObject s a := by
      rw [← E.le_iff_le, E.apply_symm_apply]; exact singleton_subset_iff.2 hi
    have h4 : a ∉ (E.symm {i}).extent := by
      intro h
      have h5 : ofObject s a ≤ E.symm {i} := ofObjects_le_iff.2 (singleton_subset_iff.2 h)
      exact hno i (by rw [le_antisymm h5 h3, E.apply_symm_apply])
    have h6 : E.symm {i} ≤ ofObjects s ((ofObject s a).extent \ {a}) := by
      apply le_ofObjects_of_extent_subset
      intro x hx
      exact ⟨h3 hx, fun e => h4 ((show x = a from e) ▸ hx)⟩
    rw [← E.le_iff_le, E.apply_symm_apply] at h6
    exact h6 rfl
  exact congrArg Concept.intent (le_antisymm h2 h1)

theorem exists_equiv {s : α → β → Prop} (hs : Reduced s) (E : Concept α β s ≃o Set (Fin k)) :
    ∃ e : α ≃ Fin k, ∀ a, E (ofObject s a) = {e a} := by
  choose f hf using ofObject_atom hs E
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro a a' h
    exact ofObject_inj hs.clarified (E.injective (by rw [hf, hf, h]))
  · intro i
    have hne : (E.symm {i}).extent.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have h1 : E.symm {i} ≤ E.symm ∅ := by
        intro x hx; exact absurd (h ▸ hx : x ∈ (∅ : Set α)) (notMem_empty x)
      have h2 : ({i} : Set (Fin k)) ⊆ ∅ := E.symm.le_iff_le.1 h1
      exact h2 rfl
    obtain ⟨a, ha⟩ := hne
    refine ⟨a, ?_⟩
    have h1 : ofObject s a ≤ E.symm {i} := ofObjects_le_iff.2 (singleton_subset_iff.2 ha)
    rw [← E.le_iff_le, E.apply_symm_apply, hf] at h1
    exact singleton_subset_singleton.1 h1

theorem Reduced.swap {s : α → β → Prop} (hs : Reduced s) : Reduced (Function.swap s) :=
  ⟨hs.2, hs.1⟩

/-- A context is reduced with concept lattice `B k` iff it is a contranominal scale. -/
theorem reduced_boolean_iff (s : α → β → Prop) (k : ℕ) :
    (Reduced s ∧ Nonempty (Concept α β s ≃o B k)) ↔
      ∃ (e : Fin k ≃ α) (d : Fin k ≃ β), ∀ i j, s (e i) (d j) ↔ i ≠ j := by
  constructor
  · rintro ⟨hs, ⟨E0⟩⟩
    let E := E0.trans (boolIso k)
    obtain ⟨e, he⟩ := exists_equiv hs E
    let E' : Concept β α (Function.swap s) ≃o Set (Fin k) :=
      (Concept.swapEquiv.symm.trans E.dual).trans (OrderIso.compl (Set (Fin k))).symm
    obtain ⟨d, hd⟩ := exists_equiv hs.swap E'
    have hd' : ∀ b, E (ofAttribute s b) = {d b}ᶜ := by
      intro b
      have h1 : E' (ofObject (Function.swap s) b) = (E (ofAttribute s b))ᶜ := rfl
      rw [← hd b, h1, compl_compl]
    refine ⟨e.symm, d.symm, fun i j => ?_⟩
    rw [← ofObject_le_ofAttribute_iff (r := s), ← E.le_iff_le, he, hd']
    simp [eq_comm]
  · rintro ⟨e, d, h⟩
    have h' : ∀ a b, s a b ↔ e.symm a ≠ d.symm b := fun a b => by
      rw [← h, e.apply_symm_apply, d.apply_symm_apply]
    constructor
    · constructor
      · intro a X ha hX
        have h1 : d (e.symm a) ∈ upperPolar s X := by
          intro x hx
          rw [h', d.symm_apply_apply]
          exact fun hh => ha (e.symm.injective hh ▸ hx)
        rw [← hX] at h1
        have := h1 rfl
        rw [h', d.symm_apply_apply] at this
        exact this rfl
      · intro b X hb hX
        have h1 : e (d.symm b) ∈ lowerPolar s X := by
          intro x hx
          rw [h', e.symm_apply_apply]
          exact fun hh => hb (d.symm.injective hh ▸ hx)
        rw [← hX] at h1
        have := h1 rfl
        rw [h', e.symm_apply_apply] at this
        exact this rfl
    · refine ⟨OrderIso.trans (RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
        (fun c : Concept α β s => e ⁻¹' c.extent) ?_) ?_) (boolIso k).symm⟩
      · intro c c'
        constructor
        · intro hc x hx
          have := @hc (e.symm x) (by simpa using hx)
          simpa using this
        · intro hc x hx; exact hc hx
      · intro T
        have hu : upperPolar s (e '' T) = d '' Tᶜ := by
          ext b
          constructor
          · intro hb
            refine ⟨d.symm b, fun hT => ?_, by simp⟩
            have := hb (mem_image_of_mem e hT)
            rw [h', e.symm_apply_apply] at this
            exact this rfl
          · rintro ⟨j, hj, rfl⟩ _ ⟨i, hi, rfl⟩
            exact (h i j).2 (fun hh => hj (hh ▸ hi))
        have hl : lowerPolar s (d '' Tᶜ) = e '' T := by
          ext a
          constructor
          · intro ha
            refine ⟨e.symm a, by_contra fun hT => ?_, by simp⟩
            have := ha (mem_image_of_mem d hT)
            rw [h', d.symm_apply_apply] at this
            exact this rfl
          · rintro ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
            exact (h i j).2 (fun hh => hj (hh ▸ hi))
        exact ⟨⟨e '' T, d '' Tᶜ, hu, hl⟩, by simp⟩

/-- `SRB r k` is literally the paper's set: subcontexts `[H, N]` that are reduced and whose concept
lattice is Boolean of dimension `k`. -/
theorem mem_SRB_iff (r : α → β → Prop) (k : ℕ) (H : Set α) (N : Set β) :
    (H, N) ∈ SRB r k ↔ Reduced (fun (a : H) (b : N) => r a b) ∧
      Nonempty (Concept H N (fun a b => r a b) ≃o B k) := by
  rw [reduced_boolean_iff]
  constructor
  · rintro ⟨g, m, rfl, rfl, h⟩
    have hg : Injective g := fun i j e => by
      by_contra hne
      have h1 := (h i j).2 hne
      rw [e] at h1
      exact (h j j).1 h1 rfl
    have hm : Injective m := fun i j e => by
      by_contra hne
      have h1 := (h i j).2 hne
      rw [← e] at h1
      exact (h i i).1 h1 rfl
    exact ⟨Equiv.ofInjective g hg, Equiv.ofInjective m hm, fun i j => h i j⟩
  · rintro ⟨e, d, h⟩
    refine ⟨fun i => e i, fun i => d i, ?_, ?_, h⟩
    · ext x; constructor
      · rintro ⟨i, rfl⟩; exact (e i).2
      · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
    · ext x; constructor
      · rintro ⟨i, rfl⟩; exact (d i).2
      · intro hx; exact ⟨d.symm ⟨x, hx⟩, by simp⟩

end definitions

section examples

/-- The extent of a concept as a finite set. -/
noncomputable def ext' {n : ℕ} {r : Fin n → Fin n → Prop} (c : Concept (Fin n) (Fin n) r) :
    Finset (Fin n) := by classical exact Finset.univ.filter (· ∈ c.extent)

theorem mem_ext' {n : ℕ} {r : Fin n → Fin n → Prop} (c : Concept (Fin n) (Fin n) r) (a : Fin n) :
    a ∈ ext' c ↔ a ∈ c.extent := by simp [ext']

theorem ext'_subset {n : ℕ} {r : Fin n → Fin n → Prop} (c d : Concept (Fin n) (Fin n) r) :
    ext' c ⊆ ext' d ↔ c ≤ d := by
  simp only [Finset.subset_iff, mem_ext']; exact Iff.rfl

theorem ext'_injective {n : ℕ} {r : Fin n → Fin n → Prop} :
    Injective (ext' : Concept (Fin n) (Fin n) r → _) := fun c d h =>
  le_antisymm ((ext'_subset c d).1 h.subset) ((ext'_subset d c).1 h.symm.subset)

/-- All extents of a finite context. -/
def extents {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun A => ∀ a, (∀ b, (∀ a' ∈ A, r a' b) → r a b) → a ∈ A

theorem ext'_mem {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (c : Concept (Fin n) (Fin n) r) : ext' c ∈ extents r := by
  simp only [extents, Finset.mem_filter, Finset.mem_univ, true_and, mem_ext']
  intro a ha
  rw [← c.lowerPolar_intent, ← c.upperPolar_extent]
  exact fun b hb => ha b hb

theorem ncard_SOB_le {n k : ℕ} {r : Fin n → Fin n → Prop} (Q : Finset (Finset (Finset (Fin n))))
    (hQ : ∀ f : Set (Fin k) ↪o Concept (Fin n) (Fin n) r,
      ∃ q ∈ Q, (q : Set (Finset (Fin n))) = ext' '' range f) :
    (SOB r k).ncard ≤ Q.card := by
  classical
  rw [← ncard_coe_finset Q, ← ncard_image_of_injective _ (ext'_injective.image_injective),
    ← ncard_image_of_injective _ Finset.coe_injective]
  refine ncard_le_ncard ?_ (toFinite _)
  rintro _ ⟨S, hS, rfl⟩
  obtain ⟨f, rfl⟩ := mem_SOB_iff.1 hS
  obtain ⟨q, hq, h⟩ := hQ f
  exact ⟨q, hq, h⟩

/-! #### Dimension 1: the nominal scale with four objects -/

def nominal (a b : Fin 4) : Prop := a = b
instance : DecidableRel nominal := fun a b => inferInstanceAs (Decidable (a = b))

def Q1 : Finset (Finset (Finset (Fin 4))) :=
  (((extents nominal) ×ˢ (extents nominal)).filter fun p => p.1 ⊆ p.2 ∧ ¬ p.2 ⊆ p.1).image
    fun p => {p.1, p.2}

theorem card_Q1 : Q1.card = 9 := by decide +kernel

theorem nominal_reduced : Reduced nominal := by
  constructor
  · intro a X ha h
    have h1 : a ∈ upperPolar nominal X := h ▸ (by simp [mem_upperPolar_iff, nominal])
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · obtain ⟨b, hb⟩ := exists_ne a
      have h2 : b ∈ upperPolar nominal {a} := h ▸ (by simp)
      exact hb (h2 rfl).symm
    · exact ha ((show x = a from h1 hx) ▸ hx)
  · intro a X ha h
    have h1 : a ∈ lowerPolar nominal X := h ▸ (by simp [mem_lowerPolar_iff, nominal])
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · obtain ⟨b, hb⟩ := exists_ne a
      have h2 : b ∈ lowerPolar nominal {a} := h ▸ (by simp)
      exact hb (h2 rfl)
    · exact ha ((show a = x from h1 hx) ▸ hx)

theorem nominal_SOB : (SOB nominal 1).ncard ≤ 9 := by
  rw [← card_Q1]
  apply ncard_SOB_le
  intro f
  refine ⟨{ext' (f ∅), ext' (f univ)}, ?_, ?_⟩
  · refine Finset.mem_image.2 ⟨(ext' (f ∅), ext' (f univ)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, ext'_mem, ext'_subset, f.le_iff_le, true_and]
    simp
  · rw [← range_comp]
    ext x
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
      mem_range, comp]
    constructor
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
    · rintro ⟨T, rfl⟩
      rcases Subsingleton.eq_empty_or_singleton (subsingleton_of_subsingleton (s := T)) with
        h | ⟨y, h⟩
      · left; rw [h]
      · right; congr 2; rw [h]; ext z; simp [Subsingleton.elim z y]

theorem nominal_SRB : 12 ≤ (SRB nominal 1).ncard := by
  classical
  let T : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
    ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p => ¬ nominal p.1 p.2).image
      fun p => ({p.1}, {p.2})
  have hT : T.card = 12 := by decide +kernel
  rw [← hT, ← ncard_coe_finset T,
    ← ncard_image_of_injective (f := Prod.map (fun s : Finset (Fin 4) => (s : Set (Fin 4)))
      (fun s : Finset (Fin 4) => (s : Set (Fin 4)))) (T : Set _)
      (Finset.coe_injective.prodMap Finset.coe_injective)]
  refine ncard_le_ncard ?_ (toFinite _)
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
  have hp := (Finset.mem_filter.1 hp).2
  refine ⟨fun _ => p.1, fun _ => p.2, by simp, by simp, ?_⟩
  intro i j; simp [hp, Subsingleton.elim i j]

/-! #### Dimension 2: two disjoint chains -/

def chains (a b : Fin 4) : Prop := a.val / 2 = b.val / 2 ∧ a ≤ b
instance : DecidableRel chains := fun a b =>
  inferInstanceAs (Decidable (a.val / 2 = b.val / 2 ∧ a ≤ b))

def Q2 : Finset (Finset (Finset (Fin 4))) :=
  (((extents chains) ×ˢ (extents chains) ×ˢ (extents chains) ×ˢ (extents chains)).filter fun p =>
    p.1 ⊆ p.2.1 ∧ p.1 ⊆ p.2.2.1 ∧ p.2.1 ⊆ p.2.2.2 ∧ p.2.2.1 ⊆ p.2.2.2 ∧
      ¬ p.2.1 ⊆ p.2.2.1 ∧ ¬ p.2.2.1 ⊆ p.2.1).image
    fun p => {p.1, p.2.1, p.2.2.1, p.2.2.2}

theorem card_Q2 : Q2.card = 4 := by decide +kernel

theorem chains_reduced : Reduced chains := by
  have h1 : ∀ (a : Fin 4) (X : Finset (Fin 4)), a ∉ X →
      ¬ ∀ b, (chains a b ↔ ∀ x ∈ X, chains x b) := by decide +kernel
  have h2 : ∀ (b : Fin 4) (X : Finset (Fin 4)), b ∉ X →
      ¬ ∀ a, (chains a b ↔ ∀ x ∈ X, chains a x) := by decide +kernel
  classical
  constructor
  · intro a X ha h
    apply h1 a X.toFinset (by simpa using ha)
    intro b
    have := congrArg (b ∈ ·) h
    simpa [mem_upperPolar_iff] using this
  · intro b X hb h
    apply h2 b X.toFinset (by simpa using hb)
    intro a
    have := congrArg (a ∈ ·) h
    simpa [mem_lowerPolar_iff] using this

theorem chains_SOB : (SOB chains 2).ncard ≤ 4 := by
  refine le_of_le_of_eq (ncard_SOB_le Q2 ?_) card_Q2
  intro f
  refine ⟨{ext' (f ∅), ext' (f {0}), ext' (f {1}), ext' (f univ)}, ?_, ?_⟩
  · refine Finset.mem_image.2 ⟨(ext' (f ∅), ext' (f {0}), ext' (f {1}), ext' (f univ)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, ext'_mem, ext'_subset, f.le_iff_le, true_and]
    simp
  · rw [← range_comp]
    ext x
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
      mem_range, comp]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    · rintro ⟨T, rfl⟩
      have : T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = univ := by
        by_cases h0 : (0 : Fin 2) ∈ T <;> by_cases h1 : (1 : Fin 2) ∈ T
        · right; right; right; ext z; fin_cases z <;> simp [h0, h1]
        · right; left; ext z; fin_cases z <;> simp [h0, h1]
        · right; right; left; ext z; fin_cases z <;> simp [h0, h1]
        · left; ext z; fin_cases z <;> simp [h0, h1]
      rcases this with h | h | h | h <;> simp [h]

theorem chains_SRB : 9 ≤ (SRB chains 2).ncard := by
  classical
  let T : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
    ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4)).filter fun p =>
      ¬ chains p.1 p.2.2.1 ∧ chains p.1 p.2.2.2 ∧ chains p.2.1 p.2.2.1 ∧
        ¬ chains p.2.1 p.2.2.2).image
      fun p => ({p.1, p.2.1}, {p.2.2.1, p.2.2.2})
  have hT : T.card = 9 := by decide +kernel
  rw [← hT, ← ncard_coe_finset T,
    ← ncard_image_of_injective (f := Prod.map (fun s : Finset (Fin 4) => (s : Set (Fin 4)))
      (fun s : Finset (Fin 4) => (s : Set (Fin 4)))) (T : Set _)
      (Finset.coe_injective.prodMap Finset.coe_injective)]
  refine ncard_le_ncard ?_ (toFinite _)
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
  obtain ⟨h1, h2, h3, h4⟩ := (Finset.mem_filter.1 hp).2
  refine ⟨![p.1, p.2.1], ![p.2.2.1, p.2.2.2], by simp [pair_comm], by simp [pair_comm], ?_⟩
  intro i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]

end examples

/-- **Koyda and Stumme, Conjecture 1, settled in every dimension.** For clarified finite contexts
the inequality `|SRB_k| ≤ |SOB_k|` always holds exactly when `k` is neither 1 nor 2. -/
theorem koyda_stumme (k : ℕ) :
    (∀ (α β : Type) [Finite α] [Finite β] (r : α → β → Prop), Clarified r →
      (SRB r k).ncard ≤ (SOB r k).ncard) ↔ k ≠ 1 ∧ k ≠ 2 := by
  constructor
  · intro h
    constructor
    · rintro rfl
      have := h _ _ nominal nominal_reduced.clarified
      have := nominal_SRB; have := nominal_SOB; omega
    · rintro rfl
      have := h _ _ chains chains_reduced.clarified
      have := chains_SRB; have := chains_SOB; omega
  · rintro ⟨h1, h2⟩ α β _ _ r hc
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact card_le_zero
    · exact card_le_of_three_le hc (by omega)

/-- The same for reduced contexts, the standard contexts of finite lattices. -/
theorem koyda_stumme_reduced (k : ℕ) :
    (∀ (α β : Type) [Finite α] [Finite β] (r : α → β → Prop), Reduced r →
      (SRB r k).ncard ≤ (SOB r k).ncard) ↔ k ≠ 1 ∧ k ≠ 2 := by
  constructor
  · intro h
    constructor
    · rintro rfl
      have := h _ _ nominal nominal_reduced
      have := nominal_SRB; have := nominal_SOB; omega
    · rintro rfl
      have := h _ _ chains chains_reduced
      have := chains_SRB; have := chains_SOB; omega
  · exact fun h α β _ _ r hr => (koyda_stumme k).2 h α β r hr.clarified

end BooleanFCA

#print axioms BooleanFCA.koyda_stumme
#print axioms BooleanFCA.koyda_stumme_reduced
#print axioms BooleanFCA.mem_SRB_iff
