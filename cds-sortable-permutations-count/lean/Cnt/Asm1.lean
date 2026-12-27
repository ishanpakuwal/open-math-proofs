import Cnt.Ind

/-! Splitting `Σ_{σ A = A}` and the value of each term. -/

open Equiv Finset Function

namespace Cnt

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma inv_compl {σ : Perm α} {A : Finset α} (h : Inv σ A) : Inv σ (univ \ A) := by
  intro b hb
  by_contra h''
  have h' : σ b ∈ A := by simpa using h''
  rw [mem_sdiff] at hb
  -- `σ` maps `A` onto `A`
  have hsurj : ∀ y ∈ A, ∃ x ∈ A, σ x = y := by
    have hinj : Set.InjOn σ A := fun x _ y _ e => σ.injective e
    have := Finset.surj_on_of_inj_on_of_card_le (s := A) (t := A) (fun x _ => σ x)
      (fun x hx => h x hx) (fun x y _ _ e => σ.injective e) le_rfl
    intro y hy; obtain ⟨x, hx, e⟩ := this y hy; exact ⟨x, hx, e.symm⟩
  obtain ⟨x, hx, e⟩ := hsurj _ h'
  have := σ.injective e; subst this; exact hb.2 hx

lemma suppIn_compl_fix {β : Perm α} {A : Finset α} (h : SuppIn β (univ \ A)) {a : α} (ha : a ∈ A) :
    β a = a := h a (by simp [ha])

lemma fr_mul_SA {A : Finset α} {a b : Perm α} (ha : SuppIn a A) (hb : SuppIn b (univ \ A)) :
    fr (a * b) A = a ∧ fr (a * b) (univ \ A) = b := by
  constructor
  · ext v
    by_cases hv : v ∈ A
    · have e : (a * b) v = a v := by rw [Perm.mul_apply, suppIn_compl_fix hb hv]
      rw [fr_apply, K_one hv (by rw [e]; exact ha.mem hv), e]
    · rw [fr_apply, frf_not_mem hv, ha v hv]
  · ext v
    by_cases hv : v ∈ univ \ A
    · have hbv : b v ∈ univ \ A := hb.mem hv
      have e : (a * b) v = b v := by
        rw [Perm.mul_apply]; exact ha _ (by simpa using hbv)
      rw [fr_apply, K_one hv (by rw [e]; exact hbv), e]
    · have hvA : v ∈ A := by simpa using hv
      rw [fr_apply, frf_not_mem hv, suppIn_compl_fix hb hvA]

lemma decomp_inv {σ : Perm α} {A : Finset α} (h : Inv σ A) :
    fr σ A * fr σ (univ \ A) = σ := by
  have hc := inv_compl h
  ext v
  rw [Perm.mul_apply, fr_inv hc, fr_inv h]
  by_cases hv : v ∈ A
  · have : v ∉ univ \ A := by simp [hv]
    simp [hv, this]
  · have : v ∈ univ \ A := by simp [hv]
    have h2 : σ v ∉ A := by
      have := hc v this; simpa using this
    simp [hv, this, h2]

lemma sum_inv_split (A : Finset α) (F : Perm α → ℤ) :
    ∑ σ ∈ univ.filter (Inv · A), F σ = ∑ a ∈ SA A, ∑ b ∈ SA (univ \ A), F (a * b) := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_nbij' (fun p : Perm α × Perm α => p.1 * p.2)
    (fun σ => (fr σ A, fr σ (univ \ A)))
  · rintro ⟨a, b⟩ h
    simp only [mem_coe, mem_product, mem_SA, mem_filter, mem_univ, true_and] at h ⊢
    intro x hx
    rw [Perm.mul_apply, suppIn_compl_fix h.2 hx]; exact h.1.mem hx
  · intro σ h
    simp only [mem_coe, mem_product, mem_SA] at h ⊢
    exact ⟨suppIn_fr σ, suppIn_fr σ⟩
  · rintro ⟨a, b⟩ h
    simp only [mem_coe, mem_product, mem_SA] at h
    obtain ⟨e1, e2⟩ := fr_mul_SA h.1 h.2
    simp [e1, e2]
  · intro σ h
    simp only [mem_coe, mem_filter, mem_univ, true_and] at h
    exact decomp_inv h
  · intro _ _; rfl

lemma card_SA : ∀ (m : ℕ) (B : Finset α), B.card = m → (SA B).card = m.factorial := by
  intro m
  induction m with
  | zero =>
    intro B hB
    rw [card_eq_zero.1 hB]
    have : SA (∅ : Finset α) = {1} := by
      ext β; rw [mem_SA, mem_singleton]
      constructor
      · intro h; ext v; exact h v (by simp)
      · rintro rfl; intro b _; rfl
    rw [this]; rfl
  | succ m ih =>
    intro B hB
    obtain ⟨z, hz⟩ : B.Nonempty := by rw [← card_pos]; omega
    have h := sum_SA_split hz (fun _ => (1 : ℤ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, nsmul_eq_mul] at h
    rw [ih (B.erase z) (by rw [card_erase_of_mem hz]; omega), hB] at h
    rw [Nat.factorial_succ]
    have : ((SA B).card : ℤ) = ((m + 1) * m.factorial : ℕ) := by rw [h]; push_cast; ring
    exact_mod_cast this

lemma sum_SA_mul_right {A : Finset α} {ρ : Perm α} (hρ : SuppIn ρ A) (F : Perm α → ℤ) :
    ∑ a ∈ SA A, F (a * ρ) = ∑ a ∈ SA A, F a := by
  apply Finset.sum_nbij' (fun a => a * ρ) (fun a => a * ρ⁻¹)
  · intro a h; simp only [mem_coe, mem_SA] at h ⊢
    intro b hb; rw [Perm.mul_apply, hρ b hb, h b hb]
  · intro a h; simp only [mem_coe, mem_SA] at h ⊢
    intro b hb; rw [Perm.mul_apply, hρ.inv b hb, h b hb]
  · intro a _; simp
  · intro a _; simp
  · intro a _; rfl

/-- The inner sum: `Σ_{α ∈ S_A} sgn α · c(α τ) = sgn(τ_A) · (-1)^|A| (|A|-2)!`. -/
lemma inner_sum {A : Finset α} {m : ℕ} (hA : A.card = m + 2) (τ : Perm α) :
    ∑ a ∈ SA A, (Perm.sign a : ℤ) * cyc (a * τ) =
      (Perm.sign (fr τ A) : ℤ) * ((-1) ^ m * (m.factorial : ℤ)) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < A.card)
  have h0 := sum_sign_SA hx hy hxy
  have e1 : ∀ a ∈ SA A, (Perm.sign a : ℤ) * cyc (a * τ) =
      (Perm.sign a : ℤ) * cyc (a * fr τ A) +
        (Perm.sign a : ℤ) * ((mB τ A : ℤ) - (univ \ A).card) := by
    intro a ha
    have := cyc_mul a (mem_SA.1 ha) τ
    have : (cyc (a * τ) : ℤ) = cyc (a * fr τ A) + ((mB τ A : ℤ) - (univ \ A).card) := by
      push_cast; omega
    rw [this]; ring
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.sum_mul, h0, zero_mul, add_zero]
  set ρ := fr τ A
  have hρ : SuppIn ρ A := suppIn_fr τ
  have e2 := sum_SA_mul_right hρ.inv (fun a => (Perm.sign a : ℤ) * cyc (a * ρ))
  simp only [inv_mul_cancel_right] at e2
  rw [← e2]
  have e3 : ∀ a ∈ SA A, (Perm.sign (a * ρ⁻¹) : ℤ) * cyc a =
      (Perm.sign ρ : ℤ) * ((Perm.sign a : ℤ) * cyc a) := by
    intro a _
    rw [Perm.sign_mul, Perm.sign_inv]; push_cast; ring
  rw [Finset.sum_congr rfl e3, ← Finset.mul_sum, signed_cyc_sum m A hA]

/-- Sum over `β`: zero with two exits, constant with at most one. -/
lemma beta_sum (A : Finset α) (Z : Perm α) :
    ∑ b ∈ SA (univ \ A), (Perm.sign (fr (b * Z) A) : ℤ) =
      if (exits Z A).card ≤ 1 then ((univ \ A).card.factorial : ℤ) * Perm.sign (fr Z A) else 0 := by
  split_ifs with hex
  · have : ∀ b ∈ SA (univ \ A), (Perm.sign (fr (b * Z) A) : ℤ) = Perm.sign (fr Z A) := by
      intro b hb
      rw [fr_mul_one_exit (fun a ha => suppIn_compl_fix (mem_SA.1 hb) ha) hex]
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_SA _ _ rfl, nsmul_eq_mul]
  · obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < (exits Z A).card)
    simp only [exits, mem_filter] at hx1 hx2
    have hp : Z x1 ∈ univ \ A := by simp [hx1.2]
    have hq : Z x2 ∈ univ \ A := by simp [hx2.2]
    have hpq : Z x1 ≠ Z x2 := fun e => hne (Z.injective e)
    set s := swap (Z x1) (Z x2)
    have hs : SuppIn s (univ \ A) := fun b hb =>
      swap_apply_of_ne_of_ne (by rintro rfl; exact hb hp) (by rintro rfl; exact hb hq)
    have e := sum_SA_mul_right hs (fun b => (Perm.sign (fr (b * Z) A) : ℤ))
    have e2 : ∀ b : Perm α, (Perm.sign (fr (b * s * Z) A) : ℤ) = - Perm.sign (fr (b * Z) A) := by
      intro b
      have : b * s * Z = b * Z * swap x1 x2 := by
        rw [mul_assoc, mul_assoc, mul_swap_eq_swap_mul Z x1 x2]
      rw [this, fr_mul_swap _ hx1.1 hx2.1, Perm.sign_mul, Perm.sign_swap hne]; simp
    simp only [e2, Finset.sum_neg_distrib] at e
    linarith

end Cnt
