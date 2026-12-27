import Fayers.Average

/-!
# The two families: 0/1 strings with fixed weight, and weak compositions
-/

open Finset

namespace Fayers

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {s : ℕ} [NeZero s]

/-- 0/1 vectors with sum `k`. -/
def U01 (s : ℕ) [NeZero s] (k : ℤ) : Finset (ZMod s → ℤ) :=
  (Fintype.piFinset fun _ => ({0, 1} : Finset ℤ)).filter (fun u => ∑ j, u j = k)

/-- weak compositions of `k` into `s` parts. -/
def Comp (s : ℕ) [NeZero s] (k : ℤ) : Finset (ZMod s → ℤ) :=
  (Fintype.piFinset fun _ => Icc (0 : ℤ) k).filter (fun v => ∑ j, v j = k)

lemma mem_U01 {k : ℤ} {u : ZMod s → ℤ} :
    u ∈ U01 s k ↔ (∀ j, u j = 0 ∨ u j = 1) ∧ ∑ j, u j = k := by
  simp [U01, Fintype.mem_piFinset]

lemma mem_Comp {k : ℤ} {v : ZMod s → ℤ} :
    v ∈ Comp s k ↔ (∀ j, 0 ≤ v j) ∧ ∑ j, v j = k := by
  simp only [Comp, mem_filter, Fintype.mem_piFinset, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun j => (h1 j).1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ⟨h1 j, ?_⟩, h2⟩
    rw [← h2]
    exact Finset.single_le_sum (f := v) (fun i _ => h1 i) (mem_univ j)

/-- families closed under permutations of the coordinates -/
def PermClosed (W : Finset (ZMod s → ℤ)) : Prop :=
  ∀ u ∈ W, ∀ σ : Equiv.Perm (ZMod s), u ∘ σ ∈ W

lemma permClosed_U01 (k : ℤ) : PermClosed (U01 s k) := by
  intro u hu σ; rw [mem_U01] at hu ⊢
  exact ⟨fun j => hu.1 (σ j), by rw [← hu.2]; exact Equiv.sum_comp σ u⟩

lemma permClosed_Comp (k : ℤ) : PermClosed (Comp s k) := by
  intro u hu σ; rw [mem_Comp] at hu ⊢
  exact ⟨fun j => hu.1 (σ j), by rw [← hu.2]; exact Equiv.sum_comp σ u⟩

lemma shU_eq_comp (c : ZMod s) (u : ZMod s → ℤ) : shU c u = u ∘ (Equiv.subRight c) := rfl

lemma perm_sum {W : Finset (ZMod s → ℤ)} (hW : PermClosed W) (σ : Equiv.Perm (ZMod s))
    (G : (ZMod s → ℤ) → ℤ) : ∑ u ∈ W, G (u ∘ σ) = ∑ u ∈ W, G u := by
  refine Finset.sum_nbij' (fun u => u ∘ σ) (fun u => u ∘ σ.symm) (fun u hu => hW u hu σ)
    (fun u hu => hW u hu σ.symm) ?_ ?_ (fun _ _ => rfl)
  · intro u _; funext j; simp
  · intro u _; funext j; simp

lemma moment1 {W : Finset (ZMod s → ℤ)} (hW : PermClosed W) (i : ZMod s) :
    ∑ u ∈ W, u i = ∑ u ∈ W, u 0 := by
  have := perm_sum hW (Equiv.swap 0 i) (fun u => u 0)
  simp only [Function.comp, Equiv.swap_apply_left] at this; exact this

lemma moment0 {W : Finset (ZMod s → ℤ)} (hW : PermClosed W) (i : ZMod s) :
    ∑ u ∈ W, u i ^ 2 = ∑ u ∈ W, u 0 ^ 2 := by
  have := perm_sum hW (Equiv.swap 0 i) (fun u => u 0 ^ 2)
  simp only [Function.comp, Equiv.swap_apply_left] at this; exact this

lemma moment2 {W : Finset (ZMod s → ℤ)} (hW : PermClosed W) :
    ∃ C : ℤ, ∀ i j : ZMod s, i ≠ j → ∑ u ∈ W, u i * u j = C := by
  by_cases h : ∃ i0 j0 : ZMod s, i0 ≠ j0
  · obtain ⟨i0, j0, hij0⟩ := h
    refine ⟨∑ u ∈ W, u i0 * u j0, fun i j hij => ?_⟩
    set τ1 := Equiv.swap i i0
    set j1 := τ1 j
    have hj1 : j1 ≠ i0 := by
      intro h; apply hij; apply τ1.injective
      rw [show τ1 i = i0 from Equiv.swap_apply_left _ _]; exact h.symm
    set τ2 := Equiv.swap j1 j0
    have := perm_sum hW (τ1.trans τ2) (fun u => u i * u j)
    have e1 : (τ1.trans τ2) i = i0 := by
      simp only [Equiv.trans_apply, τ1, Equiv.swap_apply_left, τ2]
      exact Equiv.swap_apply_of_ne_of_ne hj1.symm hij0
    have e2 : (τ1.trans τ2) j = j0 := by
      simp only [Equiv.trans_apply]; exact Equiv.swap_apply_left _ _
    simp only [Function.comp, e1, e2] at this
    exact this.symm
  · push Not at h
    exact ⟨0, fun i j hij => absurd (h i j) hij⟩


/-- the symmetric relations between the moments. -/
lemma rel_sym {W : Finset (ZMod s → ℤ)} (hW : PermClosed W) {k : ℤ} (hk : ∀ u ∈ W, ∑ j, u j = k)
    {C : ℤ} (hC : ∀ i j : ZMod s, i ≠ j → ∑ u ∈ W, u i * u j = C) :
    (s : ℤ) * ∑ u ∈ W, u 0 = k * W.card ∧
    (s : ℤ) * ∑ u ∈ W, u 0 ^ 2 + s * (s - 1) * C = k ^ 2 * W.card := by
  constructor
  · have : ∑ i : ZMod s, ∑ u ∈ W, u i = ∑ u ∈ W, ∑ i, u i := sum_comm
    rw [sum_congr rfl (fun i _ => moment1 hW i), sum_const, card_univ, ZMod.card,
      sum_congr rfl hk, sum_const] at this
    simp only [nsmul_eq_mul] at this; linarith
  · have e : ∑ u ∈ W, (∑ i, u i) ^ 2 = ∑ i : ZMod s, ∑ j : ZMod s, ∑ u ∈ W, u i * u j := by
      rw [sum_congr rfl (fun u _ => by rw [sq, sum_mul_sum])]
      rw [sum_comm]; exact sum_congr rfl (fun i _ => sum_comm)
    have e2 : ∀ i : ZMod s, ∑ j : ZMod s, ∑ u ∈ W, u i * u j =
        ∑ u ∈ W, u 0 ^ 2 + (s - 1) * C := by
      intro i
      rw [← add_sum_erase _ _ (mem_univ i)]
      rw [show ∑ u ∈ W, u i * u i = ∑ u ∈ W, u i ^ 2 from sum_congr rfl (fun _ _ => by ring),
        moment0 hW i]
      rw [sum_congr rfl (fun j hj => hC i j (Ne.symm (ne_of_mem_erase hj))), sum_const,
        card_erase_of_mem (mem_univ i), card_univ, ZMod.card, nsmul_eq_mul]
      have : 1 ≤ s := by have := NeZero.ne s; omega
      push_cast [this]; ring
    rw [sum_congr rfl (fun i _ => e2 i), sum_const, card_univ, ZMod.card, nsmul_eq_mul] at e
    rw [sum_congr rfl (fun u hu => by rw [hk u hu]), sum_const, nsmul_eq_mul] at e
    linarith

/-- the parameter `κ` for 0/1 strings: `(s - 1) (k² N - s² C) = k (s - k) N`. -/
lemma kappa_U01 (k : ℤ) {C : ℤ} (hC : ∀ i j : ZMod s, i ≠ j → ∑ u ∈ U01 s k, u i * u j = C) :
    ((s : ℤ) - 1) * (k ^ 2 * (U01 s k).card - s ^ 2 * C) = k * (s - k) * (U01 s k).card := by
  obtain ⟨h1, h0⟩ := rel_sym (permClosed_U01 k) (fun u hu => (mem_U01.1 hu).2) hC
  have hsq : ∑ u ∈ U01 s k, u 0 ^ 2 = ∑ u ∈ U01 s k, u 0 :=
    sum_congr rfl (fun u hu => by rcases (mem_U01.1 hu).1 0 with h | h <;> rw [h] <;> norm_num)
  rw [hsq] at h0
  linear_combination -(s : ℤ) * h0 + (s : ℤ) * h1


section comp

/-- the unit vector at `0`. -/
def e0 (s : ℕ) [NeZero s] : ZMod s → ℤ := Pi.single 0 1

lemma sum_e0 : ∑ j, e0 s j = 1 := by simp [e0]

lemma lower (g : (ZMod s → ℤ) → ℤ) (b : ℕ) :
    ∑ w ∈ Comp s ((b : ℤ) + 1), w 0 * g w = ∑ v ∈ Comp s b, (v 0 + 1) * g (v + e0 s) := by
  rw [← sum_filter_add_sum_filter_not (p := fun w : ZMod s → ℤ => 1 ≤ w 0)]
  have hz : ∑ w ∈ (Comp s ((b : ℤ) + 1)).filter (fun w => ¬ 1 ≤ w 0), w 0 * g w = 0 := by
    refine sum_eq_zero (fun w hw => ?_)
    rw [mem_filter, mem_Comp] at hw
    have : w 0 = 0 := by have := hw.1.1 0; omega
    rw [this, zero_mul]
  rw [hz, add_zero]
  refine Finset.sum_nbij' (fun w => w - e0 s) (fun v => v + e0 s) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_filter, mem_Comp] at hw
    rw [mem_Comp]
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j = 0
      · subst hj; simp [e0]; linarith [hw.2]
      · simp [e0, hj]; exact hw.1.1 j
    · simp only [Pi.sub_apply, sum_sub_distrib, hw.1.2, sum_e0]; ring
  · intro v hv
    rw [mem_Comp] at hv
    rw [mem_filter, mem_Comp]
    refine ⟨⟨fun j => ?_, ?_⟩, ?_⟩
    · by_cases hj : j = 0
      · subst hj; simp [e0]; linarith [hv.1 0]
      · simp [e0, hj]; exact hv.1 j
    · simp only [Pi.add_apply, sum_add_distrib, hv.2, sum_e0]
    · simp [e0]; linarith [hv.1 0]
  · intro w _; simp
  · intro v _; simp
  · intro w _; simp [e0]

lemma comp0 {v : ZMod s → ℤ} (hv : v ∈ Comp s 0) : v 0 = 0 := by
  rw [mem_Comp] at hv
  have h := Finset.single_le_sum (f := v) (fun i _ => hv.1 i) (mem_univ (0 : ZMod s))
  have := hv.1 0; rw [hv.2] at h; omega

/-- the second moment of weak compositions. -/
lemma comp_F2 (b : ℕ) :
    (s : ℤ) * (s + 1) * ∑ v ∈ Comp s b, v 0 ^ 2 = b * (2 * b + s - 1) * (Comp s b).card := by
  induction b with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_mul, mul_zero]
    rw [sum_eq_zero (fun v hv => by rw [comp0 hv]; ring), mul_zero]
  | succ b ih =>
    have hb : ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 := by push_cast; ring
    obtain ⟨C0, hC0⟩ := moment2 (permClosed_Comp (s := s) (b : ℤ))
    obtain ⟨C1, hC1⟩ := moment2 (permClosed_Comp (s := s) ((b : ℤ) + 1))
    have sym := (rel_sym (permClosed_Comp (b : ℤ)) (fun u hu => (mem_Comp.1 hu).2) hC0).1
    have sym' := (rel_sym (permClosed_Comp ((b : ℤ) + 1)) (fun u hu => (mem_Comp.1 hu).2) hC1).1
    have hF1 := lower (s := s) (fun _ => 1) b
    simp only [mul_one] at hF1
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hF1
    have hF2 := lower (s := s) (fun w => w 0 - 1) b
    have e1 : ∑ w ∈ Comp s ((b : ℤ) + 1), w 0 * (w 0 - 1) =
        ∑ w ∈ Comp s ((b : ℤ) + 1), w 0 ^ 2 - ∑ w ∈ Comp s ((b : ℤ) + 1), w 0 := by
      rw [← sum_sub_distrib]; exact sum_congr rfl (fun _ _ => by ring)
    have e2 : ∑ v ∈ Comp s b, (v 0 + 1) * ((v + e0 s) 0 - 1) =
        ∑ v ∈ Comp s b, v 0 ^ 2 + ∑ v ∈ Comp s b, v 0 := by
      rw [← sum_add_distrib]; exact sum_congr rfl (fun _ _ => by simp [e0]; ring)
    rw [e1, e2] at hF2
    rw [hb]
    have hM : ((b : ℤ) + 1) * (Comp s ((b : ℤ) + 1)).card = ((b : ℤ) + s) * (Comp s b).card := by
      linear_combination -sym' + (s : ℤ) * hF1 + sym
    linear_combination (s : ℤ) * (s + 1) * hF2 + ih + ((s : ℤ) + 1) * sym
      + ((s : ℤ) + 1) * sym' - 2 * (b : ℤ) * hM

/-- the parameter `κ` for compositions: `s (s-1) (s+1) (b² M - s² C) = s (s-1) b (b+s) M`. -/
lemma kappa_Comp (b : ℕ) {C : ℤ}
    (hC : ∀ i j : ZMod s, i ≠ j → ∑ v ∈ Comp s b, v i * v j = C) :
    (s : ℤ) * (s - 1) * (s + 1) * ((b : ℤ) ^ 2 * (Comp s b).card - s ^ 2 * C) =
      s * (s - 1) * b * (b + s) * (Comp s b).card := by
  obtain ⟨-, h0⟩ := rel_sym (permClosed_Comp (b : ℤ)) (fun u hu => (mem_Comp.1 hu).2) hC
  have h2 := comp_F2 (s := s) b
  linear_combination (-(s : ℤ) ^ 2 * (s + 1)) * h0 + (s : ℤ) ^ 2 * h2

end comp

end Fayers
