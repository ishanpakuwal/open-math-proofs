import LT.TZ4

/-! # Level-one counts for GSp₄ (part 3: elementary counts) -/

open Finset BigOperators

namespace TZ

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "q" => Fintype.card F

lemma card_ne_zero' : ((univ : Finset F).filter (fun a => a ≠ 0)).card = q - 1 := by
  rw [filter_ne' univ (0:F), card_erase_of_mem (mem_univ _), card_univ]

lemma one_le_q : 1 ≤ q := Fintype.card_pos

/-- number of solutions of `a * d = u` -/
lemma card_mul_ne {u : F} (hu : u ≠ 0) :
    ((univ : Finset (F × F)).filter (fun p => p.1 * p.2 = u)).card = q - 1 := by
  have : (univ : Finset (F × F)).filter (fun p => p.1 * p.2 = u) =
      ((univ : Finset F).filter (fun a => a ≠ 0)).image (fun a => (a, u / a)) := by
    ext ⟨a, d⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · intro h
      have ha : a ≠ 0 := by rintro rfl; simp at h; exact hu h.symm
      exact ⟨a, ha, rfl, by field_simp; linear_combination -h⟩
    · rintro ⟨a', ha', rfl, rfl⟩; field_simp
  rw [this, card_image_of_injective _ (fun x y h => (Prod.mk.injEq _ _ _ _).mp h |>.1), card_ne_zero']

lemma card_mul_zero :
    ((univ : Finset (F × F)).filter (fun p => p.1 * p.2 = 0)).card + 1 = 2 * q := by
  have h : (univ : Finset (F × F)).filter (fun p => p.1 * p.2 = 0) =
      (univ ×ˢ {0}) ∪ ({0} ×ˢ univ) := by
    ext ⟨a, d⟩; simp [mul_eq_zero, eq_comm, or_comm]
  have hi : (univ ×ˢ {(0:F)}) ∩ ({0} ×ˢ univ) = {((0:F), (0:F))} := by
    ext ⟨a, d⟩; simp [eq_comm, and_comm]
  have := card_union_add_card_inter ((univ : Finset F) ×ˢ {(0:F)}) ({(0:F)} ×ˢ (univ : Finset F))
  rw [← h, hi] at this
  rw [card_singleton, card_product, card_product, card_singleton, card_univ] at this
  omega

/-- `M u = #{(b,e) : b e = u}` as a rational number -/
lemma card_mul_q (u : F) :
    (((univ : Finset (F × F)).filter (fun p => p.1 * p.2 = u)).card : ℚ) =
      if u = 0 then 2 * (q:ℚ) - 1 else (q:ℚ) - 1 := by
  split_ifs with hu
  · subst hu; have := card_mul_zero (F := F)
    have h2 : (((univ : Finset (F × F)).filter (fun p => p.1 * p.2 = 0)).card : ℚ) + 1 = 2 * q := by
      exact_mod_cast this
    linarith
  · rw [card_mul_ne hu]; have := one_le_q (F := F); push_cast [this]; rfl

lemma card_mul_zero_q :
    (((univ : Finset (F × F)).filter (fun p => p.1 * p.2 = 0)).card : ℚ) = 2 * q - 1 := by
  have := card_mul_q (F := F) 0; simpa using this

lemma sum_M (f : F → F) (hf : ∀ x, f x = 0 ↔ x = 0) :
    ∑ a : F, (((univ : Finset (F × F)).filter (fun p => p.1 * p.2 = f a)).card : ℚ) =
      (2 * q - 1) + (q - 1) * (q - 1) := by
  simp_rw [card_mul_q, hf]
  rw [Fintype.sum_eq_add_sum_compl 0]
  simp only [if_true]
  rw [Finset.sum_congr rfl (g := fun _ => (q:ℚ) - 1)]
  · simp only [sum_const, card_compl, card_singleton, card_univ, nsmul_eq_mul]
    have := one_le_q (F := F); push_cast [this]; ring
  · intro x hx; exact if_neg (by simpa using hx)

lemma sum_M2 :
    ∑ p : F × F, (((univ : Finset (F × F)).filter (fun r => r.1 * r.2 = p.1 * p.2)).card : ℚ) =
      (2 * q - 1) ^ 2 + (q - 1) * (q - 1) ^ 2 := by
  simp_rw [card_mul_q]
  rw [Finset.sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (F × F))) (fun p => p.1 * p.2 = 0)
  have hc' : ((univ.filter (fun p : F × F => p.1 * p.2 = 0)).card : ℚ) +
      ((univ.filter (fun p : F × F => ¬ p.1 * p.2 = 0)).card : ℚ) = q ^ 2 := by
    rw [card_univ, Fintype.card_prod] at hc; exact_mod_cast (by rw [hc]; ring)
  rw [card_mul_zero_q] at hc' ⊢
  have : ((univ.filter (fun p : F × F => ¬ p.1 * p.2 = 0)).card : ℚ) = q ^ 2 - (2 * q - 1) := by
    linarith
  rw [this]; ring

lemma card_D1 : ((D1 : Finset (F × F × F × F)).card : ℚ) = q ^ 3 * (q - 1) := by
  have : (D1 : Finset (F × F × F × F)) =
      univ ×ˢ univ ×ˢ univ ×ˢ ((univ : Finset F).filter (fun a => a ≠ 0)) := by
    ext ⟨a, b, e, d⟩; simp [D1]
  rw [this]; simp only [card_product, card_univ, card_ne_zero']
  have := one_le_q (F := F); push_cast [this]; ring

lemma card_det_zero :
    (((univ : Finset (F × F × F × F)).filter
      (fun t => t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 0)).card : ℚ) =
      (2 * q - 1) ^ 2 + (q - 1) * (q - 1) ^ 2 := by
  rw [← sum_M2, card_filter]
  simp_rw [card_filter]
  push_cast
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  apply Finset.sum_congr rfl; intro d _
  congr 1; apply propext; constructor <;> intro h <;> linear_combination -h

lemma card_D0 : ((D0 : Finset (F × F × F × F)).card : ℚ) = q ^ 4 - q ^ 3 - q ^ 2 + q := by
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (F × F × F × F)))
    (fun t => t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 0)
  simp only [card_univ, Fintype.card_prod] at hc
  have hc' : (((univ : Finset (F × F × F × F)).filter
      (fun t => t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 0)).card : ℚ) + ((D0 : Finset (F × F × F × F)).card : ℚ)
        = q ^ 4 := by
    rw [D0]; exact_mod_cast (by rw [hc]; ring)
  rw [card_det_zero] at hc'; linear_combination hc'

lemma M_eq (u : F) : (∑ b : F, ∑ e : F, (if b * e = u then (1:ℚ) else 0)) =
    (((univ : Finset (F × F)).filter (fun r => r.1 * r.2 = u)).card : ℚ) := by
  rw [card_filter]; push_cast; rw [Fintype.sum_prod_type]

lemma card_Z : ((((D0 : Finset (F × F × F × F))).filter (fun t => t.1 + t.2.2.2 = 0)).card : ℚ) =
    q ^ 3 - q ^ 2 := by
  rw [D0, filter_filter, card_filter]; push_cast
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ a b e : F, (∑ d : F, if a * d - b * e ≠ 0 ∧ a + d = 0 then (1:ℚ) else 0) =
      1 - if b * e = -(a * a) then 1 else 0 := by
    intro a b e
    rw [Finset.sum_eq_single (-a)]
    · by_cases h : b * e = -(a * a)
      · rw [if_pos h, if_neg]; · ring
        rintro ⟨h', -⟩; apply h'; linear_combination -h
      · rw [if_neg h, if_pos]; · ring
        exact ⟨fun h' => h (by linear_combination -h'), by ring⟩
    · intro d _ hd; rw [if_neg]; rintro ⟨-, h⟩; exact hd (by linear_combination h)
    · simp
  simp_rw [h1, Finset.sum_sub_distrib, M_eq]
  rw [sum_M (fun a => -(a * a)) (by intro x; simp)]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  ring

end TZ
