import F114.Count

/-!
# Window vectors and pairs `(σ, j)`

The window vectors `v ∈ D s t` correspond bijectively to pairs `(σ, j)` where `σ` is the
indicator of a set `A`, `j ≥ 0` vanishes on `A`, and `Σ j = t`, via
`v r = σ r - σ (r - t) - j r`. The inverse: `σ r = 1` iff some window ending at `r` has sum `1`.
-/

open Finset Fayers

namespace F114

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {s : ℕ} [NeZero s]

/-- indicator of a set of runners -/
def ind (A : Finset (ZMod s)) : ZMod s → ℤ := fun r => if r ∈ A then 1 else 0

/-- `j ≥ 0`, vanishing on `A`, with sum `t` -/
noncomputable def J (t : ℕ) (A : Finset (ZMod s)) : Finset (ZMod s → ℤ) :=
  ((Aᶜ).finsuppAntidiag t).image (fun f r => ((f r : ℕ) : ℤ))

lemma mem_J {t : ℕ} {A : Finset (ZMod s)} {j : ZMod s → ℤ} :
    j ∈ J t A ↔ (∀ r, 0 ≤ j r) ∧ (∀ r ∈ A, j r = 0) ∧ ∑ r, j r = t := by
  unfold J
  rw [mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [mem_finsuppAntidiag] at hf
    refine ⟨fun r => by positivity, fun r hr => ?_, ?_⟩
    · have : r ∉ f.support := fun h => by have := hf.2 h; simp [hr] at this
      simp only [Finsupp.mem_support_iff, not_not] at this; simp [this]
    · rw [← hf.1]; push_cast
      rw [← sum_subset (subset_univ Aᶜ)]
      intro r _ hr
      have : r ∈ A := by simpa using hr
      have : r ∉ f.support := fun h => by have := hf.2 h; simp [this] at *
      simp only [Finsupp.mem_support_iff, not_not] at this; simp [this]
  · rintro ⟨h0, hA, hsum⟩
    refine ⟨Finsupp.equivFunOnFinite.symm (fun r => (j r).toNat), ?_, ?_⟩
    · rw [mem_finsuppAntidiag]
      constructor
      · have : ∑ r ∈ Aᶜ, ((j r).toNat : ℤ) = t := by
          rw [← hsum, ← sum_subset (subset_univ Aᶜ)]
          · exact sum_congr rfl (fun r _ => Int.toNat_of_nonneg (h0 r))
          · intro r _ hr; have : r ∈ A := by simpa using hr
            rw [hA r this]
        simp only [Finsupp.coe_equivFunOnFinite_symm]
        exact_mod_cast this
      · intro r hr
        rw [Finsupp.mem_support_iff] at hr
        simp only [Finsupp.coe_equivFunOnFinite_symm] at hr
        rw [mem_compl]; intro hrA; apply hr; rw [hA r hrA]; rfl
    · funext r; simp [Int.toNat_of_nonneg (h0 r)]

lemma card_J (t : ℕ) (A : Finset (ZMod s)) : (J t A).card = (s - A.card + t - 1).choose t := by
  unfold J
  rw [card_image_of_injective _ ?_, card_finsuppAntidiag_nat_eq_choose, card_compl, ZMod.card]
  intro f g h
  ext r
  have := congrFun h r
  simp only at this
  exact_mod_cast this

/-- the pairs `(σ, j)` -/
noncomputable def Q (s t : ℕ) [NeZero s] : Finset ((ZMod s → ℤ) × (ZMod s → ℤ)) :=
  (univ : Finset (ZMod s)).powerset.biUnion (fun A => (J t A).image (fun j => (ind A, j)))

lemma mem_Q {t : ℕ} {p : (ZMod s → ℤ) × (ZMod s → ℤ)} :
    p ∈ Q s t ↔ ∃ A : Finset (ZMod s), p.1 = ind A ∧ p.2 ∈ J t A := by
  unfold Q
  simp only [mem_biUnion, mem_powerset, subset_univ, true_and, mem_image]
  constructor
  · rintro ⟨A, j, hj, rfl⟩; exact ⟨A, rfl, hj⟩
  · rintro ⟨A, h1, h2⟩; exact ⟨A, p.2, h2, by rw [← h1]⟩

lemma ind_inj {A B : Finset (ZMod s)} (h : ind A = ind B) : A = B := by
  ext r
  have := congrFun h r
  unfold ind at this
  by_cases ha : r ∈ A <;> by_cases hb : r ∈ B <;> simp_all

lemma card_Q (t : ℕ) :
    (Q s t).card = ∑ A ∈ (univ : Finset (ZMod s)).powerset, (s - A.card + t - 1).choose t := by
  unfold Q
  rw [card_biUnion]
  · refine sum_congr rfl (fun A _ => ?_)
    rw [card_image_of_injective _ (fun j j' h => by simpa using congrArg Prod.snd h), card_J]
  · intro A _ B _ hAB
    rw [Function.onFun, disjoint_left]
    intro p hpA hpB
    obtain ⟨j, -, rfl⟩ := mem_image.1 hpA
    obtain ⟨j', -, h⟩ := mem_image.1 hpB
    exact hAB (ind_inj (congrArg Prod.fst h)).symm

/-- the window vector of a pair -/
def Psi (t : ℕ) (p : (ZMod s → ℤ) × (ZMod s → ℤ)) : ZMod s → ℤ :=
  fun r => p.1 r - p.1 (r - t) - p.2 r

lemma WS_Psi (t : ℕ) (p : (ZMod s → ℤ) × (ZMod s → ℤ)) (r : ZMod s) (L : ℕ) :
    WS t (Psi t p) r L =
      p.1 r - p.1 (r - (L : ZMod s) * t) - ∑ i ∈ range L, p.2 (r - (i : ZMod s) * t) := by
  induction L with
  | zero => simp [WS]
  | succ L ih =>
    unfold WS at ih ⊢
    rw [sum_range_succ, ih, sum_range_succ]
    unfold Psi
    push_cast
    rw [show r - (L : ZMod s) * t - t = r - ((L : ZMod s) + 1) * t by ring]; ring

lemma ind01 (A : Finset (ZMod s)) (r : ZMod s) : ind A r = 0 ∨ ind A r = 1 := by
  unfold ind; split_ifs <;> simp

lemma Psi_mem_D {t : ℕ} {p : (ZMod s → ℤ) × (ZMod s → ℤ)} (hp : p ∈ Q s t) :
    Psi t p ∈ D s t := by
  obtain ⟨A, h1, h2⟩ := mem_Q.1 hp
  obtain ⟨h0, -, hsum⟩ := mem_J.1 h2
  rw [mem_D]
  refine ⟨?_, fun r L => ?_⟩
  · unfold Psi
    rw [sum_sub_distrib, sum_sub_distrib, sum_comp_sub p.1, hsum]; ring
  · rw [WS_Psi, h1]
    have : 0 ≤ ∑ i ∈ range L, p.2 (r - (i : ZMod s) * t) := sum_nonneg (fun i _ => h0 _)
    rcases ind01 A r with h | h <;> rcases ind01 A (r - (L : ZMod s) * t) with h' | h' <;>
      rw [h, h'] <;> linarith

open Classical in
/-- `σ r = 1` iff some window ending at `r` has sum `1` -/
noncomputable def sigmaOf (t : ℕ) (v : ZMod s → ℤ) : ZMod s → ℤ :=
  fun r => if ∃ L, WS t v r L = 1 then 1 else 0

noncomputable def jOf (t : ℕ) (v : ZMod s → ℤ) : ZMod s → ℤ :=
  fun r => sigmaOf t v r - sigmaOf t v (r - t) - v r

lemma WS_succ (t : ℕ) (v : ZMod s → ℤ) (r : ZMod s) (L : ℕ) :
    WS t v r (L + 1) = v r + WS t v (r - t) L := by
  unfold WS
  rw [sum_range_succ', add_comm]
  congr 1
  · simp
  · refine sum_congr rfl (fun i _ => ?_); congr 1; push_cast; ring

/-- the pair of a window vector lies in `Q` -/
lemma mem_Q_of_D {t : ℕ} (ht : 1 ≤ t) {v : ZMod s → ℤ} (hv : v ∈ D s t) :
    (sigmaOf t v, jOf t v) ∈ Q s t := by
  classical
  obtain ⟨hsum, hW⟩ := mem_D.1 hv
  have hv1 : ∀ r, v r ≤ 1 := fun r => by have := hW r 1; simpa [WS] using this
  set A : Finset (ZMod s) := univ.filter (fun r => ∃ L, WS t v r L = 1)
  have hsA : sigmaOf t v = ind A := by
    funext r; unfold sigmaOf ind; simp [A]
  -- the key inequalities
  have key : ∀ r, 0 ≤ jOf t v r ∧ (sigmaOf t v r = 1 → jOf t v r = 0) := by
    intro r
    unfold jOf sigmaOf
    by_cases h1 : ∃ L, WS t v r L = 1
    · obtain ⟨L, hL⟩ := h1
      rw [if_pos ⟨L, hL⟩]
      have hL0 : L ≠ 0 := by rintro rfl; simp [WS] at hL
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      rw [WS_succ] at hL
      by_cases h2 : ∃ L, WS t v (r - t) L = 1
      · rw [if_pos h2]
        obtain ⟨L2, hL2⟩ := h2
        have := hW r (L2 + 1); rw [WS_succ, hL2] at this
        have := hW (r - t) L'
        constructor <;> intros <;> linarith
      · rw [if_neg h2]
        have h3 : WS t v (r - t) L' ≠ 1 := fun h => h2 ⟨L', h⟩
        have := hW (r - t) L'
        have := hv1 r
        have h4 : WS t v (r - t) L' ≤ 0 := by omega
        constructor <;> intros <;> linarith
    · rw [if_neg h1]
      refine ⟨?_, fun h => by simp at h⟩
      by_cases h2 : ∃ L, WS t v (r - t) L = 1
      · rw [if_pos h2]
        obtain ⟨L2, hL2⟩ := h2
        have h3 : WS t v r (L2 + 1) ≠ 1 := fun h => h1 ⟨_, h⟩
        have := hW r (L2 + 1); rw [WS_succ, hL2] at this h3
        omega
      · rw [if_neg h2]
        have h3 : WS t v r 1 ≠ 1 := fun h => h1 ⟨_, h⟩
        simp [WS] at h3
        have := hv1 r
        omega
  refine mem_Q.2 ⟨A, hsA, mem_J.2 ⟨fun r => (key r).1, fun r hr => (key r).2 ?_, ?_⟩⟩
  · rw [hsA]; unfold ind; simp [hr]
  · unfold jOf
    rw [sum_sub_distrib, sum_sub_distrib, sum_comp_sub (sigmaOf t v), hsum]; ring

lemma Psi_jOf {t : ℕ} (v : ZMod s → ℤ) : Psi t (sigmaOf t v, jOf t v) = v := by
  funext r; unfold Psi jOf; ring

/-- the indicator is recovered from the window vector -/
lemma sigmaOf_Psi {t : ℕ} (ht : 1 ≤ t) (hcop : Nat.Coprime s t) {p : (ZMod s → ℤ) × (ZMod s → ℤ)}
    (hp : p ∈ Q s t) : sigmaOf t (Psi t p) = p.1 := by
  classical
  obtain ⟨A, h1, h2⟩ := mem_Q.1 hp
  obtain ⟨h0, hA, hsum⟩ := mem_J.1 h2
  have hu : IsUnit ((t : ℕ) : ZMod s) := (ZMod.isUnit_iff_coprime t s).2 hcop.symm
  funext r
  unfold sigmaOf
  rcases ind01 A r with hr | hr
  · rw [h1, hr, if_neg]
    rintro ⟨L, hL⟩
    rw [WS_Psi, h1, hr] at hL
    have : 0 ≤ ∑ i ∈ range L, p.2 (r - (i : ZMod s) * t) := sum_nonneg (fun i _ => h0 _)
    rcases ind01 A (r - (L : ZMod s) * t) with h' | h' <;> rw [h'] at hL <;> linarith
  · rw [h1, hr, if_pos]
    -- some runner is not in `A`
    have hex : ∃ r0, r0 ∉ A := by
      by_contra hc; push Not at hc
      have : ∑ r, p.2 r = 0 := sum_eq_zero (fun r _ => hA r (hc r))
      omega
    obtain ⟨r0, hr0⟩ := hex
    have hexL : ∃ L : ℕ, r - (L : ZMod s) * t ∉ A := by
      refine ⟨((r - r0) * ((t : ℕ) : ZMod s)⁻¹).val, ?_⟩
      rw [ZMod.natCast_zmod_val, mul_assoc, ZMod.inv_mul_of_unit _ hu, mul_one,
        show r - (r - r0) = r0 by ring]; exact hr0
    set L := Nat.find hexL
    have hLs : r - ((L : ℕ) : ZMod s) * t ∉ A := Nat.find_spec hexL
    have hLm : ∀ i < L, r - (i : ZMod s) * t ∈ A := fun i hi => by
      have := Nat.find_min hexL hi; push Not at this; exact this
    refine ⟨L, ?_⟩
    rw [WS_Psi, h1, hr]
    have e1 : ind A (r - (L : ZMod s) * t) = 0 := by unfold ind; simp [hLs]
    have e2 : ∑ i ∈ range L, p.2 (r - (i : ZMod s) * t) = 0 :=
      sum_eq_zero (fun i hi => hA _ (hLm i (mem_range.1 hi)))
    rw [e1, e2]; ring

/-- `#D = #Q` -/
theorem card_D_eq {t : ℕ} (ht : 1 ≤ t) (hcop : Nat.Coprime s t) : (D s t).card = (Q s t).card := by
  refine card_nbij' (fun v => (sigmaOf t v, jOf t v)) (Psi t) (fun v hv => mem_Q_of_D ht hv)
    (fun p hp => Psi_mem_D hp) (fun v hv => Psi_jOf v) ?_
  intro p hp
  have hs := sigmaOf_Psi ht hcop hp
  ext r
  · exact congrFun hs r
  · show jOf t (Psi t p) r = p.2 r
    unfold jOf; rw [hs]; unfold Psi; ring

end F114
