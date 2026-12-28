import Mathlib
import Dpt.Matrix
/-! Upper bound (an explicit 7-column matrix for every `n ≥ 7`) and the main theorem. -/
namespace Dpt

/-- rows of the 7 × 7 matrix `M₇` (row `i`, column `j`) -/
def M7rows : Fin 7 → Fin 7 → Bool :=
  ![![false, false, false, true, true, true, true],
    ![false, false, true, true, true, true, false],
    ![false, true, false, false, true, true, true],
    ![false, true, true, false, true, true, false],
    ![true, false, false, true, false, true, true],
    ![true, true, false, false, false, true, true],
    ![true, true, true, false, false, true, false]]

/-- `M₇` as a set of columns -/
def M7 : Finset (Fin 7 → Bool) := Finset.univ.image fun j : Fin 7 => fun i : Fin 7 => M7rows i j

lemma M7_card : M7.card = 7 := by decide

lemma M7_free : ¬ ∃ a b c : Fin 7, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    ∀ p ∈ allPP.toFinset, ∃ S ∈ M7, (S a, S b, S c) = p := by decide +kernel

lemma M7_sat_code : ∀ u ∈ Finset.range 128, (fun i : Fin 7 => u.testBit i) ∉ M7 →
    ∃ a b c : Fin 7, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    ∀ p ∈ allPP.toFinset, ∃ S ∈ insert (fun i : Fin 7 => u.testBit i) M7, (S a, S b, S c) = p := by
  decide +kernel

lemma M7_sat (U : Fin 7 → Bool) (hU : U ∉ M7) : ∃ a b c : Fin 7, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    ∀ p ∈ allPP.toFinset, ∃ S ∈ insert U M7, (S a, S b, S c) = p := by
  have hU' : U = fun i : Fin 7 => (encL (List.ofFn U)).testBit i := by
    funext i; rw [testBit_encL_ofFn]; simp
  rw [hU'] at hU ⊢
  exact M7_sat_code _ (Finset.mem_range.mpr (by simpa using encL_ofFn_lt U)) hU

lemma M7_row0 : ∀ S ∈ M7, ∀ S' ∈ M7, (∀ k : Fin 7, k ≠ 0 → S k = S' k) → S = S' := by decide +kernel

section upper
variable {n : ℕ} (hn : 7 ≤ n)

/-- rows `≥ 7` are copies of row `0` -/
def fold7 (i : Fin n) : Fin 7 := if h : i.val < 7 then ⟨i.val, h⟩ else 0

def emb7 (k : Fin 7) : Fin n := ⟨k.val, by omega⟩

lemma fold7_emb7 (k : Fin 7) : fold7 (emb7 hn k) = k := by
  simp [fold7, emb7, k.2]

/-- `M₇` with row `0` copied to rows `7, …, n-1` -/
def Mn : Finset (Fin n → Bool) := M7.image fun S => S ∘ fold7

include hn in
lemma Mn_card : (Mn (n := n)).card = 7 := by
  rw [Mn, Finset.card_image_of_injective, M7_card]
  intro S S' h
  funext k
  have := congrFun h (emb7 hn k)
  simpa [Function.comp, fold7_emb7 hn] using this

include hn in
lemma Mn_free : ¬ Contains (Mn (n := n)) := by
  rw [contains_iff]
  rintro ⟨a, b, c, hab, hbc, hac, h⟩
  have h' : ∀ p ∈ allPP, ∃ S ∈ M7, (S (fold7 a), S (fold7 b), S (fold7 c)) = p := by
    intro p hp
    obtain ⟨S', hS', e⟩ := h p hp
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hS'
    exact ⟨S, hS, e⟩
  by_cases d1 : fold7 a = fold7 b
  · obtain ⟨S, -, e⟩ := h' (true, false, true) (by decide)
    simp only [Prod.mk.injEq, d1] at e; rw [e.1] at e; exact absurd e.2.1 (by simp)
  by_cases d2 : fold7 b = fold7 c
  · obtain ⟨S, -, e⟩ := h' (true, true, false) (by decide)
    simp only [Prod.mk.injEq, d2] at e; rw [e.2.1] at e; exact absurd e.2.2 (by simp)
  by_cases d3 : fold7 a = fold7 c
  · obtain ⟨S, -, e⟩ := h' (true, true, false) (by decide)
    simp only [Prod.mk.injEq, d3] at e; rw [e.1] at e; exact absurd e.2.2 (by simp)
  exact M7_free ⟨fold7 a, fold7 b, fold7 c, d1, d2, d3,
    fun p hp => h' p (List.mem_toFinset.mp hp)⟩

/-- lifting a copy of `F` from `M₇ + U` along a row map `g` with `fold7 ∘ g = id` -/
lemma lift {T : Fin n → Bool} {U : Fin 7 → Bool} (g : Fin 7 → Fin n) (hg : Function.Injective g)
    (hfg : ∀ k, fold7 (g k) = k) (hTU : ∀ k, T (g k) = U k) (hU : U ∉ M7) :
    Contains (insert T (Mn (n := n))) := by
  obtain ⟨a, b, c, hab, hbc, hac, h⟩ := M7_sat U hU
  rw [contains_iff]
  refine ⟨g a, g b, g c, hg.ne hab, hg.ne hbc, hg.ne hac, fun p hp => ?_⟩
  obtain ⟨S, hS, e⟩ := h p (List.mem_toFinset.mpr hp)
  rcases Finset.mem_insert.mp hS with rfl | hS
  · exact ⟨T, Finset.mem_insert_self _ _, by rw [hTU, hTU, hTU]; exact e⟩
  · refine ⟨S ∘ fold7, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hS), ?_⟩
    simp only [Function.comp, hfg]; exact e

include hn in
lemma Mn_sat : Saturated (Mn (n := n)) := by
  refine ⟨Mn_free hn, fun T hT => ?_⟩
  have emb_inj : Function.Injective (emb7 (n := n) hn) := by
    intro k k' h; simp [emb7, Fin.ext_iff] at h; exact Fin.ext h
  by_cases hc : ∀ i : Fin n, 7 ≤ i.val → T i = T (emb7 hn 0)
  · apply lift (U := T ∘ emb7 hn) (emb7 hn) emb_inj (fold7_emb7 hn) (fun k => rfl)
    intro hU
    apply hT
    refine Finset.mem_image.mpr ⟨T ∘ emb7 hn, hU, ?_⟩
    funext i
    simp only [Function.comp, fold7]
    split_ifs with h
    · simp [emb7]
    · rw [hc i (by omega)]
  · push_neg at hc
    obtain ⟨x, hx, hTx⟩ := hc
    let U2 : Fin 7 → Bool := fun k => if k = 0 then T x else T (emb7 hn k)
    by_cases hU1 : T ∘ emb7 hn ∈ M7
    · have hU2 : U2 ∉ M7 := by
        intro hU2
        have := M7_row0 _ hU1 _ hU2 (fun k hk => by simp [U2, hk])
        have h0 := congrFun this 0
        simp [U2] at h0
        exact hTx h0.symm
      let g : Fin 7 → Fin n := fun k => if k = 0 then x else emb7 hn k
      have hg : Function.Injective g := by
        intro k k' h
        by_cases hk : k = 0 <;> by_cases hk' : k' = 0
        · rw [hk, hk']
        · simp only [g, hk, hk', if_true, if_false] at h
          exfalso; have := congrArg Fin.val h; simp [emb7] at this; omega
        · simp only [g, hk, hk', if_true, if_false] at h
          exfalso; have := congrArg Fin.val h; simp [emb7] at this; omega
        · simp only [g, hk, hk', if_false] at h; exact emb_inj h
      refine lift (U := U2) g hg (fun k => ?_) (fun k => ?_) hU2
      · by_cases hk : k = 0
        · simp [g, hk, fold7, show ¬ x.val < 7 by omega]
        · simp [g, hk, fold7_emb7 hn]
      · by_cases hk : k = 0 <;> simp [g, U2, hk]
    · exact lift (U := T ∘ emb7 hn) (emb7 hn) emb_inj (fold7_emb7 hn) (fun k => rfl) hU1

end upper

/-- **Dudek–Pikhurko–Thomason, Conjecture 4.12.** For `F = [T₃⁰, T₃², T₃³]` and every `n ≥ 8`,
`sat(n, F) = 7`: the least number of columns of an `F`-saturated `n`-row matrix is `7`. -/
theorem conjecture_4_12 (n : ℕ) (hn : 8 ≤ n) :
    IsLeast {k | ∃ M : Finset (Fin n → Bool), Saturated M ∧ M.card = k} 7 :=
  ⟨⟨Mn (n := n), Mn_sat (by omega), Mn_card (by omega)⟩,
    fun _ ⟨_, hM, hk⟩ => hk ▸ lower_bound (by omega) hM⟩

/-- the same for every `n ≥ 7` -/
theorem sat_eq_seven (n : ℕ) (hn : 7 ≤ n) :
    IsLeast {k | ∃ M : Finset (Fin n → Bool), Saturated M ∧ M.card = k} 7 :=
  ⟨⟨Mn (n := n), Mn_sat hn, Mn_card hn⟩, fun _ ⟨_, hM, hk⟩ => hk ▸ lower_bound (by omega) hM⟩

end Dpt
