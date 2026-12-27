import Cnt.CycSum

/-! Multiplying by a transposition changes the cycle count by one; words and full cycles. -/

open Equiv Finset Function

namespace Cnt

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma suppIn_pair_cases {x y : α} (hxy : x ≠ y) {f : Perm α} (hf : SuppIn f {x, y}) :
    f = 1 ∨ f = swap x y := by
  have hx : x ∈ ({x, y} : Finset α) := by simp
  have hy : y ∈ ({x, y} : Finset α) := by simp
  have hfx := hf.mem hx
  have hfy := hf.mem hy
  simp only [mem_insert, mem_singleton] at hfx hfy
  have out : ∀ z, z ≠ x → z ≠ y → f z = z := fun z h1 h2 => hf z (by simp [h1, h2])
  rcases hfx with h1 | h1
  · have h2 : f y = y := by
      rcases hfy with h | h
      · exact absurd (f.injective (h.trans h1.symm)) hxy.symm
      · exact h
    left; ext z
    by_cases hzx : z = x; · subst hzx; simp [h1]
    by_cases hzy : z = y; · subst hzy; simp [h2]
    simp [out z hzx hzy]
  · have h2 : f y = x := by
      rcases hfy with h | h
      · exact h
      · exact absurd (f.injective (h.trans h1.symm)) hxy.symm
    right; ext z
    by_cases hzx : z = x; · subst hzx; simp [h1]
    by_cases hzy : z = y; · subst hzy; simp [h2]
    simp [out z hzx hzy, swap_apply_of_ne_of_ne hzx hzy]

/-- Multiplying by a transposition splits or merges cycles. -/
theorem cyc_mul_swap (τ : Perm α) {x y : α} (hxy : x ≠ y) :
    (cyc (τ * swap x y) : ℤ) = cyc τ + if τ.SameCycle x y then 1 else -1 := by
  have hc : cyc (τ * swap x y) = cyc (swap x y * τ) := by
    rw [← cyc_conj (swap x y) (τ * swap x y)]
    congr 1
    rw [swap_inv, mul_assoc, mul_assoc, swap_mul_self, mul_one]
  set A : Finset α := {x, y}
  have hx : x ∈ A := by simp [A]
  have hy : y ∈ A := by simp [A]
  have hβ : SuppIn (swap x y) A := fun b hb => by
    simp only [A, mem_insert, mem_singleton, not_or] at hb
    exact swap_apply_of_ne_of_ne hb.1 hb.2
  have h1 := cyc_mul (swap x y) hβ τ
  have h2 := cyc_fr τ A
  have hsw : (cyc (swap x y) : ℤ) = cyc (1 : Perm α) - 1 := by
    have hρ : SuppIn (1 : Perm α) (A.erase y) := fun _ _ => rfl
    have := cyc_swap hy hρ hx hxy
    rwa [one_mul] at this
  rw [hc]
  rcases suppIn_pair_cases hxy (suppIn_fr (A := A) τ) with hf | hf
  · have hns : ¬ τ.SameCycle x y := by
      intro h
      have := (sc_fr hx hy).2 h
      rw [hf, Perm.sameCycle_one] at this; exact hxy this
    rw [if_neg hns]
    rw [hf, mul_one] at h1; rw [hf] at h2
    have h1' : (cyc (swap x y * τ) : ℤ) + (univ \ A).card = cyc (swap x y) + mB τ A := by
      exact_mod_cast h1
    have h2' : (cyc τ : ℤ) + (univ \ A).card = cyc (1 : Perm α) + mB τ A := by exact_mod_cast h2
    linarith
  · have hs : τ.SameCycle x y := by
      apply (sc_fr hx hy).1
      rw [hf]; exact (sc_iff _ _ _).2 ⟨1, by simp⟩
    rw [if_pos hs]
    rw [hf, swap_mul_self] at h1; rw [hf] at h2
    have h1' : (cyc (swap x y * τ) : ℤ) + (univ \ A).card = cyc (1 : Perm α) + mB τ A := by
      exact_mod_cast h1
    have h2' : (cyc τ : ℤ) + (univ \ A).card = cyc (swap x y) + mB τ A := by exact_mod_cast h2
    linarith

lemma mem_SA_erase {o : α} {u : Perm α} : u ∈ SA (univ.erase o) ↔ u o = o := by
  rw [mem_SA]
  constructor
  · intro h; exact h o (by simp)
  · intro h b hb
    have : b = o := by simpa using hb
    subst this; exact h

lemma full_cycle {σ : Perm α} {o : α} (h : Full σ o) (hne : ∃ v, v ≠ o) :
    σ.IsCycle ∧ σ.support = univ := by
  have hσo : σ o ≠ o := by
    intro hf
    obtain ⟨v, hv⟩ := hne
    exact hv ((h v).eq_of_left hf).symm
  refine ⟨⟨o, hσo, fun y _ => h y⟩, ?_⟩
  ext v; simp only [Perm.mem_support, mem_univ, iff_true]
  intro hv
  exact hσo (by rw [((h v).eq_of_right hv)]; exact hv)

/-- Words fixing `o` correspond to full cycles, via `u ↦ u X⁻¹ u⁻¹`. -/
theorem sum_bridge {X : Perm α} (hX : X.IsCycle) (hW : X.support = univ) (o : α)
    (g : Perm α → ℤ) :
    ∑ u ∈ SA (univ.erase o), g (u * X⁻¹ * u⁻¹) = ∑ σ ∈ univ.filter (fun σ => Full σ o), g σ := by
  have hXi : X⁻¹.IsCycle := hX.inv
  have mv : ∀ z, X⁻¹ z ≠ z := fun z => by
    rw [← Perm.mem_support, Perm.support_inv, hW]; exact mem_univ z
  apply sum_bij (fun u _ => u * X⁻¹ * u⁻¹)
  · intro u hu
    rw [mem_filter]; refine ⟨mem_univ _, fun v => ?_⟩
    rw [Perm.sameCycle_conj]; exact hXi.sameCycle (mv _) (mv _)
  · intro u1 hu1 u2 hu2 h
    rw [mem_SA_erase] at hu1 hu2
    set w := u2⁻¹ * u1
    have hcomm : Commute w X⁻¹ := by
      show u2⁻¹ * u1 * X⁻¹ = X⁻¹ * (u2⁻¹ * u1)
      have := congrArg (fun p => u2⁻¹ * p * u1) h
      simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at this
      simpa [mul_assoc] using this
    have hwo : w o = o := by
      simp only [w, Perm.mul_apply, hu1]; rw [Perm.inv_eq_iff_eq]; exact hu2.symm
    have hw1 : w = 1 := by
      ext z
      obtain ⟨k, hk⟩ := hXi.exists_pow_eq (mv o) (mv z)
      rw [← hk, ← Perm.mul_apply, (hcomm.pow_right k).eq, Perm.mul_apply, hwo]; rfl
    have : u1 = u2 := by
      have := congrArg (fun p => u2 * p) hw1
      simpa [w] using this
    exact this
  · intro σ hσ
    have hσF : Full σ o := (mem_filter.1 hσ).2
    have hXo : X o ≠ o := by rw [← Perm.mem_support, hW]; exact mem_univ o
    have hne : ∃ v, v ≠ o := ⟨X o, hXo⟩
    obtain ⟨hσc, hσW⟩ := full_cycle hσF hne
    have hct : X⁻¹.cycleType = σ.cycleType := by
      rw [hXi.cycleType, hσc.cycleType, Perm.support_inv, hW, hσW]
    obtain ⟨c, hc⟩ := isConj_iff.1 (Perm.isConj_iff_cycleType_eq.2 hct)
    have hco : c⁻¹ o ≠ X⁻¹ (c⁻¹ o) := (mv _).symm
    obtain ⟨k, hk⟩ := hXi.exists_pow_eq (mv o) (mv (c⁻¹ o))
    refine ⟨c * X⁻¹ ^ k, ?_, ?_⟩
    · rw [mem_SA_erase, Perm.mul_apply, hk]; simp
    · have hpc : X⁻¹ ^ k * X⁻¹ = X⁻¹ * X⁻¹ ^ k := (Commute.self_pow X⁻¹ k).symm.eq
      rw [← hc, mul_inv_rev]
      calc c * X⁻¹ ^ k * X⁻¹ * ((X⁻¹ ^ k)⁻¹ * c⁻¹)
          = c * (X⁻¹ ^ k * X⁻¹) * (X⁻¹ ^ k)⁻¹ * c⁻¹ := by simp only [mul_assoc]
        _ = c * X⁻¹ * c⁻¹ := by rw [hpc]; simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  · intro u _; rfl

end Cnt
