import Cnt.FR

/-! The signed cycle sum `Σ_{β ∈ S_A} sgn β · c(β) = (-1)^a (a-2)!`. -/

open Equiv Finset Function

namespace Cnt

variable {α : Type*} [Fintype α] [DecidableEq α]

instance (A : Finset α) : DecidablePred (fun β : Perm α => SuppIn β A) := fun β => by
  unfold SuppIn; infer_instance

/-- Permutations moving only points of `A`. -/
def SA (A : Finset α) : Finset (Perm α) := univ.filter fun β => SuppIn β A

lemma mem_SA {A : Finset α} {β : Perm α} : β ∈ SA A ↔ SuppIn β A := by simp [SA]

lemma suppIn_fr_self {A : Finset α} {β : Perm α} (h : SuppIn β A) : fr β A = β := by
  ext v
  by_cases hv : v ∈ A
  · rw [fr_apply, K_one hv (h.mem hv)]
  · rw [fr_apply, frf_not_mem hv, h v hv]

lemma suppIn_fr {A : Finset α} (β : Perm α) : SuppIn (fr β A) A := fun b hb => fr_fix hb

/-- `Σ_{ρ ∈ S_A} sgn ρ = 0` once `A` has two points. -/
lemma sum_sign_SA {A : Finset α} {x y : α} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    ∑ ρ ∈ SA A, (Perm.sign ρ : ℤ) = 0 := by
  have hs : SuppIn (swap x y) A := fun b hb =>
    swap_apply_of_ne_of_ne (by rintro rfl; exact hb hx) (by rintro rfl; exact hb hy)
  have e : ∑ ρ ∈ SA A, (Perm.sign ρ : ℤ) = ∑ ρ ∈ SA A, (Perm.sign (ρ * swap x y) : ℤ) := by
    apply Finset.sum_nbij' (fun ρ => ρ * swap x y) (fun ρ => ρ * swap x y)
    · intro ρ h; simp only [mem_coe, mem_SA] at h ⊢
      intro b hb; rw [Perm.mul_apply, hs b hb, h b hb]
    · intro ρ h; simp only [mem_coe, mem_SA] at h ⊢
      intro b hb; rw [Perm.mul_apply, hs b hb, h b hb]
    · intro ρ _; simp [mul_assoc]
    · intro ρ _; simp [mul_assoc]
    · intro ρ _; simp [mul_assoc]
  have e2 : ∀ ρ : Perm α, (Perm.sign (ρ * swap x y) : ℤ) = - (Perm.sign ρ : ℤ) := by
    intro ρ; rw [Perm.sign_mul, Perm.sign_swap hxy]; simp
  simp only [e2, Finset.sum_neg_distrib] at e
  linarith

lemma SA_singleton (x : α) : SA ({x} : Finset α) = {1} := by
  ext β; rw [mem_SA, mem_singleton]
  constructor
  · intro h; ext v
    by_cases hv : v = x
    · subst hv; have := h.mem (mem_singleton_self v); simpa using this
    · simpa using h v (by simpa using hv)
  · rintro rfl; intro b _; rfl

section insert

variable {A : Finset α} {z : α}

lemma swap_suppIn (hz : z ∈ A) {ρ : Perm α} (hρ : SuppIn ρ (A.erase z)) {w : α} (hw : w ∈ A) :
    SuppIn (ρ * swap w z) A := by
  intro b hb
  have hbz : b ≠ z := by rintro rfl; exact hb hz
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by rintro rfl; exact hb hw) hbz]
  exact hρ b (by simp [hb])

lemma fr_swap (hz : z ∈ A) {ρ : Perm α} (hρ : SuppIn ρ (A.erase z)) {w : α} (hw : w ∈ A) :
    fr (ρ * swap w z) (A.erase z) = ρ := by
  have hρz : ρ z = z := hρ z (by simp)
  rcases eq_or_ne w z with rfl | hwz
  · have hs1 : swap w w = (1 : Perm α) := swap_self w
    rw [hs1, mul_one]
    exact suppIn_fr_self hρ
  ext v
  by_cases hv : v ∈ A.erase z
  · have hvz : v ≠ z := (mem_erase.1 hv).1
    by_cases hvw : v = w
    · subst hvw
      have hK : K (ρ * swap v z) (A.erase z) v = 2 := by
        apply K_eq hv (by norm_num)
        · simp only [pow_two, Perm.mul_apply, swap_apply_left, hρz, swap_apply_right]
          exact hρ.mem hv
        · intro j hj1 hj2
          obtain rfl : j = 1 := by omega
          simp only [pow_one, Perm.mul_apply, swap_apply_left, hρz]; simp
      obtain ⟨-, -, -, h4⟩ := K_spec (τ := ρ * swap v z) hv
      rw [fr_apply, h4, hK]
      simp only [pow_two, Perm.mul_apply, swap_apply_left, hρz, swap_apply_right]
    · have e : (ρ * swap w z) v = ρ v := by
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne hvw hvz]
      rw [fr_apply, K_one hv (by rw [e]; exact hρ.mem hv), e]
  · rw [fr_apply, frf_not_mem hv]
    by_cases hvz : v = z
    · subst hvz; exact hρz.symm
    · exact (hρ v hv).symm

lemma swap_inv_z {ρ : Perm α} (hρz : ρ z = z) (w : α) : (ρ * swap w z)⁻¹ z = w := by
  rw [Perm.inv_eq_iff_eq, Perm.mul_apply, swap_apply_left, hρz]

lemma decomp (hz : z ∈ A) {β : Perm α} (hβ : SuppIn β A) :
    fr β (A.erase z) * swap (β⁻¹ z) z = β := by
  ext v
  rw [Perm.mul_apply]
  rcases eq_or_ne (β⁻¹ z) z with hfix | hnf
  · have hβz : β z = z := by rw [Perm.inv_eq_iff_eq] at hfix; exact hfix.symm
    rw [hfix, swap_self, Equiv.refl_apply]
    have : SuppIn β (A.erase z) := by
      intro b hb
      by_cases hbz : b = z
      · subst hbz; exact hβz
      · exact hβ b (by simpa [hbz] using hb)
    rw [suppIn_fr_self this]
  set w := β⁻¹ z with hw
  have hβw : β w = z := by rw [hw]; simp
  have hwA : w ∈ A := by
    by_contra h; have := hβ w h; rw [hβw] at this; exact hnf this.symm
  have hwA' : w ∈ A.erase z := by simp [hnf, hwA]
  by_cases hvw : v = w
  · subst hvw; rw [swap_apply_left, fr_apply, frf_not_mem (by simp), hβw]
  by_cases hvz : v = z
  · subst hvz
    rw [swap_apply_right]
    have hK : K β (A.erase v) w = 2 := by
      apply K_eq hwA' (by norm_num)
      · rw [pow_two, Perm.mul_apply, hβw]
        have hβv : β v ≠ v := fun e => hnf (by rw [hw, Perm.inv_eq_iff_eq, e])
        refine mem_erase.2 ⟨hβv, hβ.mem hz⟩
      · intro j hj1 hj2; obtain rfl : j = 1 := by omega
        rw [pow_one, hβw]; simp
    obtain ⟨-, -, -, h4⟩ := K_spec (τ := β) hwA'
    rw [fr_apply, h4, hK, pow_two, Perm.mul_apply, hβw]
  · rw [swap_apply_of_ne_of_ne hvw hvz]
    by_cases hv : v ∈ A
    · have hv' : v ∈ A.erase z := by simp [hvz, hv]
      have hβv : β v ∈ A.erase z := by
        refine mem_erase.2 ⟨fun e => hvw ?_, hβ.mem hv⟩
        rw [hw, Perm.eq_inv_iff_eq, e]
      rw [fr_apply, K_one hv' hβv]
    · rw [fr_apply, frf_not_mem (by simp [hv]), hβ v hv]

/-- Splitting `S_A` as `S_{A∖z} × A` by `(ρ, w) ↦ ρ (w z)`. -/
lemma sum_SA_split (hz : z ∈ A) (g : Perm α → ℤ) :
    ∑ β ∈ SA A, g β = ∑ ρ ∈ SA (A.erase z), ∑ w ∈ A, g (ρ * swap w z) := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_nbij' (fun p : Perm α × α => p.1 * Equiv.swap p.2 z)
    (fun β : Perm α => (fr β (A.erase z), β⁻¹ z))
  · rintro ⟨ρ, w⟩ h
    simp only [mem_coe, mem_product, mem_SA] at h ⊢
    exact swap_suppIn hz h.1 h.2
  · intro β h
    simp only [mem_coe, mem_product, mem_SA] at h ⊢
    refine ⟨suppIn_fr β, ?_⟩
    by_contra h'
    have h2 := h _ h'
    rw [show β (β⁻¹ z) = z by simp] at h2
    exact h' (h2 ▸ hz)
  · rintro ⟨ρ, w⟩ h
    simp only [mem_coe, mem_product, mem_SA] at h
    have hρz : ρ z = z := h.1 z (by simp)
    simp only [fr_swap hz h.1 h.2, swap_inv_z hρz]
  · intro β h
    simp only [mem_coe, mem_SA] at h
    exact decomp hz h
  · intro _ _; rfl

/-- Cycles of `ρ (w z)`. -/
lemma cyc_swap (hz : z ∈ A) {ρ : Perm α} (hρ : SuppIn ρ (A.erase z)) {w : α} (hw : w ∈ A)
    (hwz : w ≠ z) : (cyc (ρ * swap w z) : ℤ) = cyc ρ - 1 := by
  have h := cyc_fr (ρ * swap w z) (A.erase z)
  rw [fr_swap hz hρ hw] at h
  have hρz : ρ z = z := hρ z (by simp)
  set β := ρ * swap w z with hβ
  have hβs := swap_suppIn hz hρ hw
  -- cycles of β avoiding A∖z are the points outside A
  have hm : mB β (A.erase z) = (univ \ A).card := by
    unfold mB
    have e1 : (univ.image (orb β)).filter (fun O => Disjoint O (A.erase z)) =
        (univ \ A).image (fun b => ({b} : Finset α)) := by
      ext O; simp only [mem_filter, mem_image, mem_univ, true_and, mem_sdiff]
      constructor
      · rintro ⟨⟨v, rfl⟩, hd⟩
        by_cases hvA : v ∈ A
        · exfalso
          by_cases hvz : v = z
          · have hbv : β v = ρ w := by rw [hvz, hβ, Perm.mul_apply, swap_apply_right]
            have hwO : ρ w ∈ orb β v := by
              rw [mem_orb, sc_iff]; exact ⟨1, by rw [pow_one, hbv]⟩
            exact Finset.disjoint_left.1 hd hwO (hρ.mem (by simp [hwz, hw]))
          · exact Finset.disjoint_left.1 hd (by simp [orb, Perm.SameCycle.refl] : v ∈ orb β v)
              (by simp [hvz, hvA])
        · refine ⟨v, hvA, ?_⟩
          symm; ext u; rw [mem_orb, mem_singleton, sc_iff]
          constructor
          · rintro ⟨k, rfl⟩
            induction k with
            | zero => rfl
            | succ k ih => rw [pow_succ', Perm.mul_apply, ih]; exact hβs v hvA
          · rintro rfl; exact ⟨0, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        refine ⟨⟨b, ?_⟩, by simp [hb]⟩
        ext u; rw [mem_orb, mem_singleton, sc_iff]
        constructor
        · rintro ⟨k, rfl⟩
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ', Perm.mul_apply, ih]; exact hβs b hb
        · rintro rfl; exact ⟨0, rfl⟩
    rw [e1, card_image_of_injective _ Finset.singleton_injective]
  rw [hm] at h
  have e2 : (univ \ A.erase z).card = (univ \ A).card + 1 := by
    have : univ \ A.erase z = insert z (univ \ A) := by
      ext v; by_cases hv : v = z <;> simp [hv, hz]
    rw [this, card_insert_of_notMem (by simp [hz])]
  omega

/-- **Signed cycle sum.** For `|A| ≥ 2`, `Σ_{β ∈ S_A} sgn β · c(β) = (-1)^|A| (|A|-2)!`. -/
theorem signed_cyc_sum : ∀ (m : ℕ) (A : Finset α), A.card = m + 2 →
    ∑ β ∈ SA A, (Perm.sign β : ℤ) * cyc β = (-1) ^ m * (m.factorial : ℤ) := by
  intro m
  induction m with
  | zero => ?_
  | succ m ih => ?_
  all_goals
    intro A hA
    obtain ⟨z, hz⟩ : A.Nonempty := by rw [← card_pos]; omega
    rw [sum_SA_split hz]
    have hsplit : ∀ ρ ∈ SA (A.erase z), ∑ w ∈ A, (Perm.sign (ρ * swap w z) : ℤ) *
        cyc (ρ * swap w z) = Perm.sign ρ * (cyc ρ - ((A.card : ℤ) - 1) * (cyc ρ - 1)) := by
      intro ρ hρ
      rw [mem_SA] at hρ
      rw [← Finset.add_sum_erase _ _ hz]
      have hs1 : swap z z = (1 : Perm α) := swap_self z
      rw [hs1, mul_one]
      rw [Finset.sum_congr rfl (fun w hw => by
        rw [Perm.sign_mul, Perm.sign_swap (mem_erase.1 hw).1,
          cyc_swap hz hρ (mem_erase.1 hw).2 (mem_erase.1 hw).1])]
      simp only [Finset.sum_const, card_erase_of_mem hz, nsmul_eq_mul]
      push_cast
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [Finset.sum_congr rfl hsplit]
  · -- |A| = 2: `A ∖ z` is a single point
    obtain ⟨x, hx⟩ : ∃ x, A.erase z = {x} := by
      apply Finset.card_eq_one.1; rw [card_erase_of_mem hz]; omega
    rw [hx, SA_singleton]; simp [hA]
  · have hA' : (A.erase z).card = m + 2 := by rw [card_erase_of_mem hz]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < (A.erase z).card)
    have h0 := sum_sign_SA hx hy hxy
    have e : ∑ ρ ∈ SA (A.erase z), (Perm.sign ρ : ℤ) * (cyc ρ - ((A.card : ℤ) - 1) * (cyc ρ - 1)) =
        (2 - (A.card : ℤ)) * ∑ ρ ∈ SA (A.erase z), (Perm.sign ρ : ℤ) * cyc ρ +
          ((A.card : ℤ) - 1) * ∑ ρ ∈ SA (A.erase z), (Perm.sign ρ : ℤ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ρ _; ring
    rw [e, ih _ hA', h0, hA]
    push_cast; rw [Nat.factorial_succ]; push_cast; ring

end insert

end Cnt
