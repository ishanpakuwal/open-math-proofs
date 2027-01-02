import Mathlib

namespace EQ
open Finset

/-- Hermite's identity in the form `∑_{j<t} ⌊(M+j)/t⌋ = M`. -/
lemma hermite (t : ℕ) (ht : 0 < t) : ∀ M : ℕ, ∑ j : Fin t, (M + j) / t = M := by
  intro M
  rw [Fin.sum_univ_eq_sum_range (fun j => (M + j) / t)]
  induction M with
  | zero =>
    rw [Finset.sum_eq_zero]; intro j hj
    simp only [mem_range] at hj; simp [Nat.div_eq_of_lt hj]
  | succ M ih =>
    have h1 : ∑ j ∈ range t, (M + 1 + j) / t = ∑ j ∈ range t, (M + (j + 1)) / t := by
      refine sum_congr rfl (fun j _ => by ring_nf)
    have h2 := Finset.sum_range_succ (fun j => (M + j) / t) t
    have h3 := Finset.sum_range_succ' (fun j => (M + j) / t) t
    have h4 : (M + t) / t = M / t + 1 := by
      rw [Nat.add_div_right _ ht]
    simp only [add_zero] at h3
    rw [h1]; omega

/-- `⌊(x+D)/t⌋ ≤ ⌊x/t⌋ + ⌈D/t⌉`. -/
lemma div_add_le (x D t : ℕ) (ht : 0 < t) : (x + D) / t ≤ x / t + (D + t - 1) / t := by
  have hx := Nat.div_add_mod x t
  have hr := Nat.mod_lt x ht
  calc (x + D) / t ≤ (D + t - 1 + t * (x / t)) / t := by
        apply Nat.div_le_div_right; omega
    _ = x / t + (D + t - 1) / t := by rw [Nat.add_mul_div_left _ _ ht]; ring

lemma key_aux (n t P : ℕ) (hn : 2 ≤ n) (ht : n ≤ t) (hdvd : n ∣ P) (hP : n ≤ P) :
    t * ((P + t - 1) / t) ≤ (t - n + 1) * P := by
  have ht0 : 0 < t := by omega
  have hmul : (P + t - 1) / t * t ≤ P + t - 1 := Nat.div_mul_le_self _ _
  obtain h | hlt := Nat.eq_or_lt_of_le ht
  · subst h
    obtain ⟨q, rfl⟩ := hdvd
    have : (n * q + n - 1) / n = q := by
      rw [show n * q + n - 1 = (n - 1) + q * n by rw [mul_comm]; omega]
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]; simp
    rw [this, show n - n + 1 = 1 by omega, one_mul]
  · rcases Nat.lt_or_ge P t with hPt | hPt
    · have hPc1 : (P + t - 1) / t ≤ 1 := by
        apply Nat.le_of_lt_succ; rw [Nat.div_lt_iff_lt_mul ht0]; omega
      have h1 : t ≤ (t - n + 1) * n := by
        obtain ⟨s, hs⟩ : ∃ s, t = n + s := ⟨t - n, by omega⟩
        subst hs
        rw [show n + s - n + 1 = s + 1 by omega]; nlinarith
      have h2 : (t - n + 1) * n ≤ (t - n + 1) * P := Nat.mul_le_mul_left _ hP
      have h3 : t * ((P + t - 1) / t) ≤ t * 1 := Nat.mul_le_mul_left _ hPc1
      omega
    · have h2 : 2 ≤ t - n + 1 := by omega
      have : 2 * P ≤ (t - n + 1) * P := Nat.mul_le_mul_right _ h2
      have : t * ((P + t - 1) / t) = (P + t - 1) / t * t := mul_comm _ _
      omega

/-- The key inequality `⌈mP/t⌉ ≤ (k-1)(P - ⌈P/t⌉)`, with `K = k - 1`. -/
lemma key (K n t P : ℕ) (hn : 2 ≤ n) (ht : n ≤ t) (hdvd : n ∣ P) (hP : n ≤ P) :
    (K * (n - 1) * P + t - 1) / t ≤ K * (P - (P + t - 1) / t) := by
  have ht0 : 0 < t := by omega
  have hmain := key_aux n t P hn ht hdvd hP
  generalize (P + t - 1) / t = Pc at hmain ⊢
  have hPcP : Pc ≤ P := by
    have : (t - n + 1) * P ≤ t * P := Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left (hmain.trans this) ht0
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul ht0]
  have e1 : (n - 1) * P ≤ t * (P - Pc) := by
    rw [Nat.mul_sub]
    have : (t - n + 1) * P + (n - 1) * P = t * P := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have e2 : K * ((n - 1) * P) ≤ K * (t * (P - Pc)) := Nat.mul_le_mul_left _ e1
  have : (K * (P - Pc) + 1) * t = K * (t * (P - Pc)) + t := by ring
  rw [this]
  have : K * (n - 1) * P = K * ((n - 1) * P) := by ring
  omega

end EQ
