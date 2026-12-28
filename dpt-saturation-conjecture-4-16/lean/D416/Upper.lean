import D416.Rank
/-! # The complete graph on `s` points has rank at most `2s - 3` -/
namespace D416
open Module Submodule

variable {n : ℕ}

def phi1 : V n →ₗ[ℚ] ℚ := ∑ k, (LinearMap.fst ℚ ℚ ℚ) ∘ₗ LinearMap.proj k
def phi2 : V n →ₗ[ℚ] ℚ := ∑ k, (LinearMap.snd ℚ ℚ ℚ) ∘ₗ LinearMap.proj k
def phi3 : V n →ₗ[ℚ] ℚ :=
  ∑ k, (px k • LinearMap.snd ℚ ℚ ℚ - (px k ^ 2) • LinearMap.fst ℚ ℚ ℚ) ∘ₗ LinearMap.proj k

lemma phi1_apply (w : V n) : phi1 w = ∑ k, (w k).1 := by simp [phi1]
lemma phi2_apply (w : V n) : phi2 w = ∑ k, (w k).2 := by simp [phi2]
lemma phi3_apply (w : V n) : phi3 w = ∑ k, (px k * (w k).2 - px k ^ 2 * (w k).1) := by
  simp [phi3]

/-- vectors supported on `S`, orthogonal to the three rigid motions -/
def Z (S : Finset (Fin n)) : Submodule ℚ (V n) :=
  (⨅ k ∈ Sᶜ, LinearMap.ker (LinearMap.proj k : V n →ₗ[ℚ] ℚ × ℚ)) ⊓ LinearMap.ker phi1 ⊓
    LinearMap.ker phi2 ⊓ LinearMap.ker phi3

lemma mem_Z {S : Finset (Fin n)} {w : V n} :
    w ∈ Z S ↔ (∀ k, k ∉ S → w k = 0) ∧ ∑ k, (w k).1 = 0 ∧ ∑ k, (w k).2 = 0 ∧
      ∑ k, (px k * (w k).2 - px k ^ 2 * (w k).1) = 0 := by
  simp only [Z, mem_inf, mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply, Finset.mem_compl,
    phi1_apply, phi2_apply, phi3_apply]
  tauto

lemma row_mem_Z {S : Finset (Fin n)} {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    row a b ∈ Z S := by
  have hz : ∀ x, x ≠ a ∧ x ≠ b → row a b x = 0 := fun x hx => row_apply_out hx.1 hx.2
  have hra : row a b a = pt a - pt b := by simp [row]
  have hrb : row a b b = pt b - pt a := by simp [row, hab.symm]
  rw [mem_Z]
  refine ⟨fun k hk => row_apply_out (fun h => hk (h ▸ ha)) (fun h => hk (h ▸ hb)), ?_, ?_, ?_⟩
  · rw [Fintype.sum_eq_add a b hab (fun x hx => by simp [hz x hx]), hra, hrb]; simp
  · rw [Fintype.sum_eq_add a b hab (fun x hx => by simp [hz x hx]), hra, hrb]; simp
  · rw [Fintype.sum_eq_add a b hab (fun x hx => by simp [hz x hx]), hra, hrb]
    simp only [pt, Prod.fst_sub, Prod.snd_sub]; ring

theorem rank_complete_le {S : Finset (Fin n)} (hS : 2 ≤ S.card) :
    finrank ℚ (R (fun _ _ => True) S) + 3 ≤ 2 * S.card := by
  obtain ⟨a0, ha0, b0, hb0, hab⟩ := Finset.one_lt_card.mp hS
  set T := (S.erase a0).erase b0 with hT
  have hTc : T.card = S.card - 2 := by
    rw [hT, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb0⟩),
      Finset.card_erase_of_mem ha0]; omega
  let Θ : V n →ₗ[ℚ] (T → ℚ × ℚ) × ℚ :=
    LinearMap.prod (LinearMap.pi fun k : T => LinearMap.proj (k : Fin n))
      ((LinearMap.fst ℚ ℚ ℚ) ∘ₗ LinearMap.proj b0)
  have hle : R (fun _ _ => True) S ≤ Z S := by
    apply span_le.mpr
    rintro v ⟨a, ha, b, hb, hab, -, rfl⟩
    exact row_mem_Z ha hb hab
  have hinj : Function.Injective (Θ.domRestrict (R (fun _ _ => True) S)) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨w, hw⟩ hker
    rw [LinearMap.mem_ker] at hker
    have hzT : ∀ k ∈ T, w k = 0 := fun k hk => by
      have := congrArg (fun p => p.1 ⟨k, hk⟩) hker
      simpa [Θ] using this
    have hk2 : (w b0).1 = 0 := by
      have := congrArg (fun p => p.2) hker
      simpa [Θ] using this
    obtain ⟨hout, s1, s2, s3⟩ := mem_Z.mp (hle hw)
    have hz : ∀ x, x ≠ a0 ∧ x ≠ b0 → w x = 0 := by
      intro x hx
      by_cases hxS : x ∈ S
      · exact hzT x (by simp [hT, hx.1, hx.2, hxS])
      · exact hout x hxS
    have e : ∀ f : ℚ × ℚ → ℚ, f 0 = 0 → ∑ k, f (w k) = f (w a0) + f (w b0) := fun f hf =>
      Fintype.sum_eq_add a0 b0 hab (fun x hx => by rw [hz x hx, hf])
    rw [e (fun p => p.1) rfl] at s1
    rw [e (fun p => p.2) rfl] at s2
    have s3' := s3
    have hf3 : ∀ k, px k * (w k).2 - px k ^ 2 * (w k).1 = 0 ∨ (k = a0 ∨ k = b0) := by
      intro k
      by_cases h : k = a0 ∨ k = b0
      · exact Or.inr h
      · push_neg at h; left; simp [hz k h]
    rw [Fintype.sum_eq_add a0 b0 hab (fun x hx => by simp [hz x hx])] at s3'
    have hb1 : (w b0).1 = 0 := hk2
    have ha1 : (w a0).1 = 0 := by linarith
    have hb2 : (w b0).2 = 0 := by
      have h' : (w b0).2 * (px b0 - px a0) = 0 := by
        rw [ha1, hb1] at s3'; linear_combination s3' - px a0 * s2
      rcases mul_eq_zero.mp h' with h | h
      · exact h
      · exact absurd h (px_sub_ne hab.symm)
    have ha2 : (w a0).2 = 0 := by linarith
    have : w = 0 := by
      funext x
      by_cases hx : x = a0
      · subst hx; exact Prod.ext ha1 ha2
      by_cases hx' : x = b0
      · subst hx'; exact Prod.ext hb1 hb2
      exact hz x ⟨hx, hx'⟩
    simp [this]
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  have h2 : finrank ℚ ((T → ℚ × ℚ) × ℚ) = 2 * T.card + 1 := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype]
    simp [Module.finrank_prod, Fintype.card_coe]; ring
  omega

end D416
