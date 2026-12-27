import Cnt.Final

/-! Holmes–Plummer Conjecture 8.1: the number of cds-sortable permutations. -/

open Equiv Finset Function

namespace Cnt

open Classical in
/-- The number of cds-sortable permutations of `[n]`, as framed words `u` with `u 0 = 0`. -/
noncomputable def D (n : ℕ) : ℕ :=
  ((univ : Finset (Cds.W n)).filter fun u => u 0 = 0 ∧ Cds.Sortable u).card

lemma C_eq (m : ℕ) (u : Perm (Fin (m + 3))) : ⇑(u * (X m)⁻¹ * u⁻¹ * X m) = Cds.C u := by
  funext a
  simp only [Perm.mul_apply, Perm.inv_def, X, finRotate_apply, finRotate_symm_apply, Cds.C]

lemma sameCyc_iff (m : ℕ) (u : Perm (Fin (m + 3))) :
    Cds.SameCyc0n u ↔ (u * (X m)⁻¹ * u⁻¹ * X m).SameCycle 0 (Fin.last _) := by
  rw [sc_iff]; unfold Cds.SameCyc0n
  rw [← C_eq]; simp_rw [← Perm.coe_pow]

theorem count_main (m : ℕ) : (2 * D (m + 2) : ℤ) = (m + 2).factorial + E (m + 2) := by
  set B : Finset (Fin (m + 3)) := univ.erase 0
  set P : Perm (Fin (m + 3)) → Prop := fun u => (u * (X m)⁻¹ * u⁻¹ * X m).SameCycle 0 (Fin.last _)
  have hb := sum_bridge (X_cycle m) (X_supp m) 0
    (fun σ => (cyc (σ * X' m) : ℤ) - cyc (σ * X m))
  have hd := diff_full m
  rw [← sum_sub_distrib] at hd
  rw [hd] at hb
  have h0l : (0 : Fin (m + 3)) ≠ Fin.last _ := by simp [Fin.ext_iff]
  have hterm : ∀ u ∈ SA B, ((cyc (u * (X m)⁻¹ * u⁻¹ * X' m) : ℤ) - cyc (u * (X m)⁻¹ * u⁻¹ * X m))
      = if P u then 1 else -1 := by
    intro u _
    rw [X', ← mul_assoc, cyc_mul_swap _ h0l]; ring
  rw [sum_congr rfl hterm, sum_ite, sum_const, sum_const] at hb
  have hcard := card_filter_add_card_filter_not (s := SA B) P
  rw [card_SA _ _ (card_B m)] at hcard
  have hD : ((SA B).filter fun u => ¬ P u).card = D (m + 2) := by
    unfold D; congr 1; ext u
    simp only [mem_filter, mem_univ, true_and, B, mem_SA_erase, P]
    constructor
    · rintro ⟨h0, hn⟩; exact ⟨h0, (Cds.sortable_iff (by omega) u h0).2 (by rwa [sameCyc_iff])⟩
    · rintro ⟨h0, hs⟩; exact ⟨h0, by rw [← sameCyc_iff]; exact (Cds.sortable_iff (by omega) u h0).1 hs⟩
  rw [hD] at hcard
  simp only [nsmul_eq_mul, mul_one, mul_neg] at hb
  rw [hD] at hb
  have : (((SA B).filter P).card : ℤ) + D (m + 2) = (m + 2).factorial := by exact_mod_cast hcard
  linarith

/-- Telescoping: `j!(n-j)!(n+2) = j!(n+1-j)! + (j+1)!(n-j)!`. -/
lemma tele (n : ℕ) : ∀ s, s + 2 ≤ n + 1 →
    (n + 2 : ℤ) * ∑ a ∈ Ico 2 (s + 2), (-1) ^ a * ((a - 1).factorial : ℤ) * ((n + 1 - a).factorial : ℤ)
      + (-1) ^ s * ((s + 1).factorial : ℤ) * ((n - s).factorial : ℤ) = n.factorial := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    rw [show s + 1 + 2 = (s + 2) + 1 by omega, sum_Ico_succ_top (by omega), mul_add]
    have ih' := ih (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, n = s + 1 + k := ⟨n - (s + 1), by omega⟩
    rw [show s + 1 + k - s = k + 1 by omega] at ih'
    rw [show s + 2 - 1 = s + 1 by omega, show s + 1 + k + 1 - (s + 2) = k by omega,
      show s + 1 + k - (s + 1) = k by omega]
    rw [Nat.factorial_succ (s + 1), Nat.factorial_succ k] at *
    push_cast at *
    rw [pow_succ, pow_succ] at *
    linear_combination ih'

theorem E_closed (n : ℕ) (hn : 2 ≤ n) :
    (n + 2 : ℤ) * E n = n.factorial - (-1) ^ n * 2 * ((n - 1).factorial : ℤ) := by
  have := tele n (n - 2) (by omega)
  rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega,
    show n - (n - 2) = 2 by omega] at this
  unfold E
  have hp : ((-1 : ℤ) ^ (n - 2)) = (-1) ^ n := by
    rw [show n = n - 2 + 2 by omega, pow_add]; simp
  rw [hp] at this
  simp only [Nat.factorial_two, Nat.cast_ofNat] at this
  linarith

/-- `2(n+2) D(n) = (n+2) n! + n! - 2(-1)^n (n-1)!` for `n ≥ 2`. -/
theorem D_formula (n : ℕ) (hn : 2 ≤ n) :
    (2 * (n + 2) * D n : ℤ) = (n + 2) * n.factorial + n.factorial - (-1) ^ n * 2 * ((n - 1).factorial : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 := count_main m
  have h2 := E_closed (m + 2) hn
  push_cast at h2 ⊢
  linear_combination (↑m + 2 + 2 : ℤ) * h1 + h2

lemma D_one : D 1 = 1 := by
  unfold D
  rw [card_eq_one]; refine ⟨1, ?_⟩
  ext u
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨h0, -⟩
    have h1 : u 1 = 1 := by
      have : u 1 ≠ 0 := fun h => by
        have := u.injective (h.trans h0.symm); exact absurd this (by decide)
      apply Fin.ext
      have h2 := (u 1).isLt
      have h3 : (u 1).val ≠ 0 := fun h => this (Fin.ext h)
      show (u 1).val = 1
      omega
    ext i; fin_cases i <;> simp [h0, h1]
  · rintro rfl; exact ⟨rfl, Relation.ReflTransGen.refl⟩

/-- **Holmes–Plummer Conjecture 8.1, odd case.** For `n = 2k+1` there are `(k+1)·(2k)!`
cds-sortable permutations of `[n]`. -/
theorem cds_count_odd (k : ℕ) : D (2 * k + 1) = (k + 1) * (2 * k).factorial := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using D_one
  have h := D_formula (2 * k + 1) (by omega)
  rw [show 2 * k + 1 - 1 = 2 * k by omega, Nat.factorial_succ (2 * k)] at h
  have hodd : ((-1 : ℤ) ^ (2 * k + 1)) = -1 := by rw [pow_succ, pow_mul]; simp
  rw [hodd] at h
  push_cast at h
  have : ((D (2 * k + 1) : ℤ)) = (k + 1) * (2 * k).factorial := by
    have hpos : (0 : ℤ) < 2 * (2 * k + 1 + 2) := by positivity
    have : (2 * (2 * k + 1 + 2) : ℤ) * D (2 * k + 1) = 2 * (2 * k + 1 + 2) * ((k + 1) * (2 * k).factorial) := by
      linear_combination h
    exact mul_left_cancel₀ hpos.ne' this
  exact_mod_cast this

/-- **The even case** (not part of the Holmes–Plummer conjecture). For even `n ≥ 2`,
`2(n+2)·#(cds-sortable) = (n-1)!·(n² + 3n - 2)`. -/
theorem cds_count_even (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    2 * (n + 2) * D n = (n - 1).factorial * (n ^ 2 + 3 * n - 2) := by
  have h := D_formula n hn
  have hev : ((-1 : ℤ) ^ n) = 1 := he.neg_one_pow
  rw [hev] at h
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [show j + 1 - 1 = j by omega, Nat.factorial_succ j] at h
  rw [show j + 1 - 1 = j by omega]
  have hsub : (j + 1) ^ 2 + 3 * (j + 1) - 2 = j ^ 2 + 5 * j + 2 := by
    rw [show (j + 1) ^ 2 + 3 * (j + 1) = (j ^ 2 + 5 * j + 2) + 2 by ring]; omega
  rw [hsub]
  have : ((2 * (j + 1 + 2) * D (j + 1) : ℕ) : ℤ) = ((j.factorial * (j ^ 2 + 5 * j + 2) : ℕ) : ℤ) := by
    push_cast at h ⊢; linear_combination h
  exact_mod_cast this

end Cnt
