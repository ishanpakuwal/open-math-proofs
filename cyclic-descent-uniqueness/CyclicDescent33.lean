import Mathlib

/-! Problem 7.4 of Adin–Elizalde–Roichman: a unique cyclic descent map does not force
at most two descent numbers. The example is the 2 × 3 rectangle, shape (3,3), with n = 6.
Entries are 0,…,5 instead of 1,…,6, so "n" is the entry 5. -/

namespace CyclicDescent

/-- Standard Young tableaux of shape (3,3): bijective fillings (injective on six boxes with
six values) that increase along rows and down columns. -/
def IsSYT (T : Fin 2 → Fin 3 → Fin 6) : Prop :=
  (∀ a b a' b', T a b = T a' b' → a = a' ∧ b = b') ∧
  (∀ a b b', b < b' → T a b < T a b') ∧ (∀ a a' b, a < a' → T a b < T a' b)

abbrev SYT := {T : Fin 2 → Fin 3 → Fin 6 // IsSYT T}

/-- `i` is a descent when `i+1` lies in a strictly lower row. Never contains the last entry. -/
def Des (T : Fin 2 → Fin 3 → Fin 6) : Finset (Fin 6) :=
  Finset.univ.filter fun i => ∃ a b a' b', T a b = i ∧ (T a' b' : ℕ) = i + 1 ∧ a < a'

/-- Cyclic rotation by one step. -/
def rot (S : Finset (Fin 6)) : Finset (Fin 6) := S.image (· + 1)

/-- Cyclic descent map, Definition 1.3 of the paper: `cDes T` agrees with `Des T` away from the
last entry, and the multiset of values is closed under rotation. -/
def IsCyclicDescentMap [Fintype SYT] (c : SYT → Finset (Fin 6)) : Prop :=
  (∀ T, (c T).erase 5 = Des T.1) ∧
  (Finset.univ.val.map c).map rot = Finset.univ.val.map c

/-- Cyclic extension of the descent map, Definition 3.1 of the paper. -/
def IsCyclicExtension (c : SYT → Finset (Fin 6)) (φ : SYT ≃ SYT) : Prop :=
  (∀ T, (c T).erase 5 = Des T.1) ∧ (∀ T, c (φ T) = rot (c T)) ∧
  (∀ T, c T ≠ ∅ ∧ c T ≠ Finset.univ)

instance : DecidablePred IsSYT := fun T => by unfold IsSYT; infer_instance

def tab : Fin 5 → Fin 2 → Fin 3 → Fin 6 :=
  ![![![0,1,2],![3,4,5]], ![![0,1,3],![2,4,5]], ![![0,1,4],![2,3,5]],
    ![![0,2,3],![1,4,5]], ![![0,2,4],![1,3,5]]]

lemma tab_syt : ∀ i, IsSYT (tab i) := by decide

lemma pruned : ∀ a b c : Fin 6, a < b → b < c → ∀ d, a < d → ∀ e, b < e → d < e → ∀ f, c < f → e < f →
    a ≠ b → c ≠ d → c ≠ e → b ≠ d → ∃ i, tab i = ![![a,b,c],![d,e,f]] := by decide

lemma syt_cases (T : Fin 2 → Fin 3 → Fin 6) (h : IsSYT T) : ∃ i, tab i = T := by
  obtain ⟨inj, row, col⟩ := h
  have e : T = ![![T 0 0, T 0 1, T 0 2], ![T 1 0, T 1 1, T 1 2]] := by
    ext a b; fin_cases a <;> fin_cases b <;> rfl
  rw [e]
  refine pruned _ _ _ (row 0 0 1 (by decide)) (row 0 1 2 (by decide)) _ (col 0 1 0 (by decide)) _
    (col 0 1 1 (by decide)) (row 1 0 1 (by decide)) _ (col 0 1 2 (by decide)) (row 1 1 2 (by decide))
    ?_ ?_ ?_ ?_ <;> intro h <;> have := inj _ _ _ _ h <;> revert this <;> decide

def e : Fin 5 → SYT := fun i => ⟨tab i, tab_syt i⟩

lemma e_bij : Function.Bijective e := by
  constructor
  · have : Function.Injective tab := by decide
    intro i j h; exact this (congrArg Subtype.val h)
  · rintro ⟨T, hT⟩; obtain ⟨i, rfl⟩ := syt_cases T hT; exact ⟨i, rfl⟩

noncomputable def E : Fin 5 ≃ SYT := Equiv.ofBijective e e_bij

def des : Fin 5 → Finset (Fin 6) := ![{2}, {1,3}, {1,4}, {0,3}, {0,2,4}]
def cd : Fin 5 → Finset (Fin 6) := ![{2,5}, {1,3,5}, {1,4}, {0,3}, {0,2,4}]

lemma Des_tab : ∀ i, Des (tab i) = des i := by decide

lemma erase_cases (S D : Finset (Fin 6)) (h : S.erase 5 = D) : S = D ∨ S = insert 5 D := by
  by_cases h5 : (5 : Fin 6) ∈ S
  · right; rw [← h, Finset.insert_erase h5]
  · left; rw [← h, Finset.erase_eq_of_notMem h5]

def choice (b : Fin 5 → Bool) (i : Fin 5) : Finset (Fin 6) := if b i then insert 5 (des i) else des i

lemma finite_check : ∀ b : Fin 5 → Bool,
    (Finset.univ.val.map (choice b)).map rot = Finset.univ.val.map (choice b) → choice b = cd := by
  decide +kernel

lemma unique_core (c : Fin 5 → Finset (Fin 6)) (h : ∀ i, (c i).erase 5 = des i)
    (hr : (Finset.univ.val.map c).map rot = Finset.univ.val.map c) : c = cd := by
  have : c = choice (fun i => decide ((5 : Fin 6) ∈ c i)) := by
    funext i
    by_cases h5 : (5 : Fin 6) ∈ c i
    · simp [choice, h5, ← h i, Finset.insert_erase h5]
    · simp [choice, h5, ← h i, Finset.erase_eq_of_notMem h5]
  rw [this]; apply finite_check; rw [← this]; exact hr

noncomputable instance : Fintype SYT := Fintype.ofEquiv _ E

lemma map_E (c : SYT → Finset (Fin 6)) :
    (Finset.univ : Finset SYT).val.map c = (Finset.univ : Finset (Fin 5)).val.map (c ∘ E) := by
  rw [← Multiset.map_map]; congr 1

/-- The set of descent numbers is {1,2,3}: more than two values. -/
theorem descent_numbers : Set.range (fun T : SYT => (Des T.1).card) = {1, 2, 3} := by
  ext m; constructor
  · rintro ⟨T, rfl⟩
    obtain ⟨i, rfl⟩ := E.surjective T
    have : ∀ i, (des i).card = 1 ∨ (des i).card = 2 ∨ (des i).card = 3 := by decide
    have h := this i
    rw [← Des_tab] at h
    change (Des (tab i)).card ∈ ({1, 2, 3} : Set ℕ)
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h
  · rintro (rfl | rfl | rfl)
    · exact ⟨E 0, by change (Des (tab 0)).card = 1; rw [Des_tab]; decide⟩
    · exact ⟨E 1, by change (Des (tab 1)).card = 2; rw [Des_tab]; decide⟩
    · exact ⟨E 4, by change (Des (tab 4)).card = 3; rw [Des_tab]; decide⟩

/-- Exactly one cyclic descent map (Definition 1.3) exists for the shape (3,3). -/
theorem existsUnique_map : ∃! c : SYT → Finset (Fin 6), IsCyclicDescentMap c := by
  refine ⟨cd ∘ E.symm, ⟨?_, ?_⟩, ?_⟩
  · intro T; obtain ⟨i, rfl⟩ := E.surjective T
    change (cd (E.symm (E i))).erase 5 = Des (tab i)
    rw [E.symm_apply_apply, Des_tab]; revert i; decide
  · rw [map_E]
    have : (cd ∘ E.symm) ∘ E = cd := by funext i; simp
    rw [this]; decide +kernel
  · intro c hc
    have : c ∘ E = cd := unique_core _ (fun i => (hc.1 (E i)).trans (Des_tab i)) (by
      have := hc.2; rwa [map_E] at this)
    rw [← this]; funext T; simp

/-- Exactly one cyclic extension map (Definition 3.1, with a bijection φ and the non-Escher
condition) exists for the shape (3,3). -/
theorem existsUnique_extension : ∃! c : SYT → Finset (Fin 6), ∃ φ, IsCyclicExtension c φ := by
  let p : Equiv.Perm (Fin 5) := ⟨![3,4,0,2,1], ![2,4,3,0,1], by decide, by decide⟩
  refine ⟨cd ∘ E.symm, ⟨(E.symm.trans p).trans E, ?_, ?_, ?_⟩, ?_⟩
  · intro T; obtain ⟨i, rfl⟩ := E.surjective T
    change (cd (E.symm (E i))).erase 5 = Des (tab i)
    rw [E.symm_apply_apply, Des_tab]; revert i; decide
  · intro T; obtain ⟨i, rfl⟩ := E.surjective T
    simp only [Function.comp, Equiv.trans_apply, E.symm_apply_apply]
    revert i; decide
  · intro T; obtain ⟨i, rfl⟩ := E.surjective T
    simp only [Function.comp, E.symm_apply_apply]
    revert i; decide
  · rintro c ⟨φ, h1, h2, -⟩
    refine existsUnique_map.unique ⟨h1, ?_⟩ existsUnique_map.choose_spec.1 |>.trans ?_
    · rw [Multiset.map_map]
      have : rot ∘ c = c ∘ φ := by funext T; exact (h2 T).symm
      rw [this, ← Multiset.map_map]
      congr 1
      have := Finset.map_univ_equiv φ
      conv_rhs => rw [← this]
      rfl
    · refine existsUnique_map.unique existsUnique_map.choose_spec.1 ⟨?_, ?_⟩
      · intro T; obtain ⟨i, rfl⟩ := E.surjective T
        change (cd (E.symm (E i))).erase 5 = Des (tab i)
        rw [E.symm_apply_apply, Des_tab]; revert i; decide
      · rw [map_E]
        have : (cd ∘ E.symm) ∘ E = cd := by funext i; simp
        rw [this]; decide +kernel

end CyclicDescent

#print axioms CyclicDescent.descent_numbers
#print axioms CyclicDescent.existsUnique_map
#print axioms CyclicDescent.existsUnique_extension
