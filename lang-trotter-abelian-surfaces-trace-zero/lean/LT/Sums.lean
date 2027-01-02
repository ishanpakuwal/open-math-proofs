import LT.Char

open Finset BigOperators Classical

namespace LT

variable {p : ℕ} [hp : Fact p.Prime]

/-- ε on a residue class of ZMod p -/
noncomputable def E0 (x : ZMod p) : ℚ := if IsSquare x then 0 else 2 / p

lemma e0_cast (n : ℕ) : e0 p n = E0 (n : ZMod p) := by
  unfold e0 E0; congr 1

lemma pos : 0 < p := hp.out.pos
lemma one_lt : 1 < p := hp.out.one_lt

lemma cast_zero_iff {n : ℕ} : (n : ZMod p) = 0 ↔ n % p = 0 := by
  rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_iff_mod_eq_zero

lemma eps_unit' {k n : ℕ} (hk : 1 ≤ k) (hn : (n : ZMod p) ≠ 0) : eps p k n = E0 (n : ZMod p) := by
  rw [eps_unit hk (fun h => hn (cast_zero_iff.mpr h)), e0_cast]
  congr 1; simp

lemma range_to_zmod (f : ℕ → ℚ) (G : ZMod p → ℚ) (h : ∀ r < p, f r = G r) :
    ∑ r ∈ range p, f r = ∑ x : ZMod p, G x := by
  rw [← sum_range_zmod]; apply Finset.sum_congr rfl; intro r hr
  exact h r (Finset.mem_range.mp hr)

/-- units part, function of the class mod p -/
lemma units_zmod (k : ℕ) (G : ZMod p → ℚ) :
    ∑ n ∈ range (p ^ (k + 1)), (if (n : ZMod p) ≠ 0 then G (n : ZMod p) else 0) =
      p ^ k * ∑ x : ZMod p, (if x ≠ 0 then G x else 0) := by
  have h1 : ∀ n : ℕ, (if (n : ZMod p) ≠ 0 then G (n : ZMod p) else 0) =
      if n % p ≠ 0 then (fun r : ℕ => G (r : ZMod p)) (n % p) else 0 := by
    intro n
    have : ((n % p : ℕ) : ZMod p) = (n : ZMod p) := by simp
    simp only [this, ne_eq, ← cast_zero_iff]
  simp_rw [h1]
  have hs := sum_units (p := p) k (fun r : ℕ => G (r : ZMod p))
  rw [hs]
  congr 1
  apply range_to_zmod
  intro r hr
  have : r ≠ 0 ↔ (r : ZMod p) ≠ 0 := by
    rw [ne_eq, ne_eq, cast_zero_iff, Nat.mod_eq_of_lt hr]
  by_cases h : r = 0
  · simp [h]
  · rw [if_pos h, if_pos (this.mp h)]

/-- split with units expressed through ZMod p -/
lemma split' (k : ℕ) (f : ℕ → ℚ) :
    ∑ n ∈ range (p ^ (k + 1)), f n =
      ∑ n ∈ range (p ^ (k + 1)), (if (n : ZMod p) ≠ 0 then f n else 0) +
      ∑ y ∈ range (p ^ k), f (p * y) := by
  rw [split pos k f]
  congr 1
  apply Finset.sum_congr rfl; intro n _
  simp only [ne_eq, cast_zero_iff]

/-- the non-unit part -/
lemma nonunits (k : ℕ) (f : ℕ → ℚ) :
    ∑ n ∈ range (p ^ (k + 1)), (if (n : ZMod p) = 0 then f n else 0) =
      ∑ y ∈ range (p ^ k), f (p * y) := by
  have h := split' (p := p) k f
  have h2 : ∑ n ∈ range (p ^ (k + 1)), f n =
      ∑ n ∈ range (p ^ (k + 1)), (if (n : ZMod p) ≠ 0 then f n else 0) +
      ∑ n ∈ range (p ^ (k + 1)), (if (n : ZMod p) = 0 then f n else 0) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro n _
    by_cases h : (n : ZMod p) = 0 <;> simp [h]
  linarith

/-! ## shift -/

/-- n ↦ n - δ mod N -/
def sb (N n δ : ℕ) : ℕ := (n + N - δ) % N

lemma sum_shift {N δ : ℕ} (hN : 0 < N) (hδ : δ ≤ N) (F : ℕ → ℕ → ℚ) :
    ∑ n ∈ range N, F n (sb N n δ) = ∑ m ∈ range N, F ((m + δ) % N) m := by
  refine Finset.sum_nbij' (fun n => sb N n δ) (fun m => (m + δ) % N) ?_ ?_ ?_ ?_ ?_
  · intro n _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
  · intro m _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
  · intro n hn
    rw [Finset.mem_range] at hn
    unfold sb
    rw [Nat.mod_add_mod, show n + N - δ + δ = n + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hn]
  · intro m hm
    rw [Finset.mem_range] at hm
    unfold sb
    by_cases h : m + δ < N
    · rw [Nat.mod_eq_of_lt h, show m + δ + N - δ = m + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hm]
    · have : (m + δ) % N = m + δ - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this, show m + δ - N + N - δ = m by omega, Nat.mod_eq_of_lt hm]
  · intro n hn
    rw [Finset.mem_range] at hn
    unfold sb
    rw [Nat.mod_add_mod, show n + N - δ + δ = n + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hn]

lemma sb_cast {N n δ : ℕ} (hpN : p ∣ N) (hδ : δ ≤ N) :
    ((sb N n δ : ℕ) : ZMod p) = (n : ZMod p) - δ := by
  unfold sb
  have h1 : ∀ x : ℕ, ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
    intro x
    have := Nat.mod_add_div x N
    have hN : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
    conv_rhs => rw [← this]
    push_cast; rw [hN]; ring
  rw [h1, Nat.cast_sub (by omega)]
  have hN : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  push_cast; rw [hN]; ring

end LT
