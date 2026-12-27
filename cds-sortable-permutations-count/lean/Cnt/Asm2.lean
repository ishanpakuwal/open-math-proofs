import Cnt.Asm1

/-! `Σ_{full cycles Y} c(Y Z) = Σ_{A ⊆ univ ∖ o} T(A, Z)` and the values of `T`. -/

open Equiv Finset Function

namespace Cnt

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `σ` is a single cycle through every point (`o` is in the cycle of every point). -/
def Full (σ : Perm α) (o : α) : Prop := ∀ v, σ.SameCycle o v

instance (o : α) : DecidablePred (fun σ : Perm α => Full σ o) := fun σ => by
  unfold Full; infer_instance

noncomputable def T (A : Finset α) (Z : Perm α) : ℤ :=
  ∑ σ ∈ univ.filter (Inv · A), wt σ A * cyc (σ * Z)

theorem full_sum (o : α) (Z : Perm α) :
    ∑ σ ∈ univ.filter (fun σ => Full σ o), (cyc (σ * Z) : ℤ) =
      ∑ A ∈ (univ.erase o).powerset, T A Z := by
  have e1 : ∑ σ ∈ univ.filter (fun σ => Full σ o), (cyc (σ * Z) : ℤ) =
      ∑ σ : Perm α, (if Full σ o then (1 : ℤ) else 0) * cyc (σ * Z) := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro σ _; split_ifs <;> simp
  rw [e1]
  simp_rw [show ∀ σ : Perm α, (if Full σ o then (1 : ℤ) else 0) =
    (if ∀ v, σ.SameCycle o v then (1 : ℤ) else 0) from fun σ => rfl, indicator, Finset.sum_mul]
  unfold T
  rw [Finset.sum_comm' (t' := (univ.erase o).powerset) (s' := fun A => univ.filter (Inv · A))]
  intro σ A
  simp [invSets]
  tauto

lemma wt_mul_SA {A : Finset α} {a b : Perm α} (ha : SuppIn a A) (hb : SuppIn b (univ \ A)) :
    wt (a * b) A = (-1) ^ A.card * (Perm.sign a : ℤ) := by
  unfold wt; rw [(fr_mul_SA ha hb).1]

theorem T_ge_two {A : Finset α} {m : ℕ} (hA : A.card = m + 2) (Z : Perm α) :
    T A Z = (m.factorial : ℤ) *
      (if (exits Z A).card ≤ 1 then ((univ \ A).card.factorial : ℤ) * Perm.sign (fr Z A) else 0) := by
  unfold T
  rw [sum_inv_split, Finset.sum_comm]
  have e : ∀ b ∈ SA (univ \ A), ∑ a ∈ SA A, wt (a * b) A * cyc (a * b * Z) =
      (-1) ^ A.card * ((Perm.sign (fr (b * Z) A) : ℤ) * ((-1) ^ m * (m.factorial : ℤ))) := by
    intro b hb
    rw [← inner_sum hA (b * Z), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a ha
    rw [wt_mul_SA (mem_SA.1 ha) (mem_SA.1 hb), mul_assoc a b Z]; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← Finset.sum_mul, beta_sum, hA]
  split_ifs
  · rw [pow_add]; ring_nf
    have : ((-1 : ℤ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination (↑m.factorial * ↑(#(univ \ A)).factorial * ↑(Perm.sign (fr Z A))) * this
  · ring

theorem T_empty (Z : Perm α) : T ∅ Z = ∑ σ : Perm α, (cyc σ : ℤ) := by
  unfold T wt
  simp only [card_empty, pow_zero, fr_empty, Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
  have : univ.filter (Inv · (∅ : Finset α)) = univ := by
    ext σ; simp [Inv]
  rw [this]
  apply Finset.sum_nbij' (fun σ => σ * Z) (fun σ => σ * Z⁻¹) <;> simp

theorem T_single (x : α) (Z : Perm α) :
    T {x} Z = - ∑ σ ∈ univ.filter (fun σ : Perm α => σ x = x), (cyc (σ * Z) : ℤ) := by
  unfold T wt
  have h1 : ∀ σ : Perm α, Inv σ {x} ↔ σ x = x := by intro σ; simp [Inv]
  have h2 : ∀ σ : Perm α, σ x = x → fr σ {x} = 1 := by
    intro σ h; ext v
    by_cases hv : v = x
    · subst hv; rw [fr_apply, K_one (by simp) (by simpa using h)]; simpa using h
    · rw [fr_apply, frf_not_mem (by simpa using hv)]; rfl
  rw [← Finset.sum_neg_distrib]
  have : univ.filter (Inv · {x}) = univ.filter (fun σ : Perm α => σ x = x) := by
    ext σ; simp [h1]
  rw [this]
  apply Finset.sum_congr rfl; intro σ hσ
  rw [mem_filter] at hσ
  rw [h2 σ hσ.2]; simp

/-! ## Conjugation invariance of the cycle count -/

lemma cyc_conj (g ρ : Perm α) : cyc (g * ρ * g⁻¹) = cyc ρ := by
  unfold cyc
  have ho : ∀ w, orb (g * ρ * g⁻¹) w = (orb ρ (g⁻¹ w)).map g.toEmbedding := by
    intro w; ext u
    rw [mem_map_equiv, mem_orb, mem_orb, Perm.sameCycle_conj]; rfl
  have e : univ.image (orb (g * ρ * g⁻¹)) =
      (univ.image (orb ρ)).image (fun O => O.map g.toEmbedding) := by
    rw [Finset.image_image]
    ext O; simp only [mem_image, mem_univ, true_and, comp]
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨g⁻¹ w, (ho w).symm⟩
    · rintro ⟨w, rfl⟩; exact ⟨g w, by rw [ho]; simp⟩
  rw [e, card_image_of_injective _ (Finset.map_injective _)]

/-- `G(y, x) = Σ_{ρ y = x} c(ρ)` does not depend on `(y, x)` with `y ≠ x`. -/
lemma G_const {y x y' x' : α} (h : y ≠ x) (h' : y' ≠ x') :
    ∑ ρ ∈ univ.filter (fun ρ : Perm α => ρ y = x), (cyc ρ : ℤ) =
      ∑ ρ ∈ univ.filter (fun ρ : Perm α => ρ y' = x'), (cyc ρ : ℤ) := by
  set h0 := swap y y'
  set g := swap x' (h0 x) * h0
  have hgy : g y = y' := by
    simp only [g, Perm.mul_apply, h0, swap_apply_left]
    apply swap_apply_of_ne_of_ne h' ?_
    intro e
    -- `swap y y' x = y'` forces `x = y`
    have : x = y := by
      by_contra hxy
      rcases eq_or_ne x y' with rfl | hxy'
      · rw [swap_apply_right] at e; exact h (e.symm ▸ rfl) |>.elim
      · rw [swap_apply_of_ne_of_ne hxy hxy'] at e; exact hxy' e.symm
    exact h this.symm
  have hgx : g x = x' := by simp [g, h0]
  apply Finset.sum_nbij' (fun ρ => g * ρ * g⁻¹) (fun ρ => g⁻¹ * ρ * g)
  · intro ρ hρ; simp only [mem_coe, mem_filter, mem_univ, true_and] at hρ ⊢
    rw [Perm.mul_apply, Perm.mul_apply, ← hgy, show g⁻¹ (g y) = y by simp, hρ, hgx]
  · intro ρ hρ; simp only [mem_coe, mem_filter, mem_univ, true_and] at hρ ⊢
    rw [Perm.mul_apply, Perm.mul_apply, hgy, hρ, ← hgx, show g⁻¹ (g x) = x by simp]
  · intro ρ _; simp [mul_assoc]
  · intro ρ _; simp [mul_assoc]
  · intro ρ _; exact_mod_cast (cyc_conj g ρ).symm

lemma single_sum_eq {x : α} (Z : Perm α) :
    ∑ σ ∈ univ.filter (fun σ : Perm α => σ x = x), (cyc (σ * Z) : ℤ) =
      ∑ ρ ∈ univ.filter (fun ρ : Perm α => ρ (Z⁻¹ x) = x), (cyc ρ : ℤ) := by
  apply Finset.sum_nbij' (fun σ => σ * Z) (fun ρ => ρ * Z⁻¹)
  · intro σ h; simp only [mem_coe, mem_filter, mem_univ, true_and] at h ⊢; simpa using h
  · intro ρ h; simp only [mem_coe, mem_filter, mem_univ, true_and] at h ⊢; simpa using h
  · intro σ _; simp
  · intro ρ _; simp
  · intro _ _; rfl

/-- The `|A| = 1` terms agree for two permutations moving every point of `univ ∖ o`. -/
theorem T_single_sum_eq (o : α) {Z Z' : Perm α} (hZ : ∀ x, x ≠ o → Z⁻¹ x ≠ x)
    (hZ' : ∀ x, x ≠ o → Z'⁻¹ x ≠ x) :
    ∑ x ∈ univ.erase o, T {x} Z = ∑ x ∈ univ.erase o, T {x} Z' := by
  apply Finset.sum_congr rfl; intro x hx
  have hxo := (mem_erase.1 hx).1
  rw [T_single, T_single, single_sum_eq, single_sum_eq,
    G_const (hZ x hxo) (hZ' x hxo)]

end Cnt
