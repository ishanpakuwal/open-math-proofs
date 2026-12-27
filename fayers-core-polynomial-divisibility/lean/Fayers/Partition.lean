import Mathlib

/-!
# Partitions and beta-sets

A partition is a weakly decreasing sequence of natural numbers that is eventually zero.
Its beta-set (Fayers, Section 2.4) is `B λ = {λ_a - a | a ≥ 1}`; with 0-based indexing
this is `{λ i - i - 1 | i : ℕ}`.
-/

open Finset

namespace Fayers

/-- A partition: a weakly decreasing, eventually zero sequence of natural numbers. -/
@[ext]
structure Ptn where
  f : ℕ → ℕ
  anti : Antitone f
  fin : ∃ N, f N = 0

namespace Ptn

variable (l : Ptn)

lemma eq_zero_of_ge {N i : ℕ} (hN : l.f N = 0) (hi : N ≤ i) : l.f i = 0 :=
  Nat.eq_zero_of_le_zero (hN ▸ l.anti hi)

/-- The size `|λ|`. -/
noncomputable def size : ℕ := ∑ i ∈ range (Nat.find l.fin), l.f i

lemma size_eq {N : ℕ} (hN : l.f N = 0) : l.size = ∑ i ∈ range N, l.f i := by
  unfold size
  set M := Nat.find l.fin
  have hM : l.f M = 0 := Nat.find_spec l.fin
  rcases le_total M N with h | h
  · rw [← Finset.sum_range_add_sum_Ico _ h]
    rw [Finset.sum_eq_zero (s := Ico M N) (fun i hi => l.eq_zero_of_ge hM (mem_Ico.1 hi).1)]
    simp
  · rw [← Finset.sum_range_add_sum_Ico _ h]
    rw [Finset.sum_eq_zero (s := Ico N M) (fun i hi => l.eq_zero_of_ge hN (mem_Ico.1 hi).1)]
    simp

/-- beta numbers `λ_i - i - 1` (0-based `i`). -/
def beta (i : ℕ) : ℤ := (l.f i : ℤ) - i - 1

/-- The beta-set. -/
def B : Set ℤ := Set.range l.beta

lemma beta_succ_lt (i : ℕ) : l.beta (i + 1) < l.beta i := by
  have : l.f (i + 1) ≤ l.f i := l.anti (Nat.le_succ i)
  unfold beta; push_cast; omega

lemma beta_strictAnti : StrictAnti l.beta := strictAnti_nat_of_succ_lt l.beta_succ_lt

lemma beta_ge (i : ℕ) : -(i : ℤ) - 1 ≤ l.beta i := by unfold beta; omega

lemma beta_of_ge {N i : ℕ} (hN : l.f N = 0) (hi : N ≤ i) : l.beta i = -(i : ℤ) - 1 := by
  unfold beta; rw [l.eq_zero_of_ge hN hi]; simp

/-- Below `-K` everything is in the beta-set, once `λ_K = 0`. -/
lemma mem_B_of_lt {K : ℕ} (hK : l.f K = 0) {y : ℤ} (hy : y < -(K : ℤ)) : y ∈ l.B := by
  refine ⟨(-y - 1).toNat, ?_⟩
  have h1 : ((-y - 1).toNat : ℤ) = -y - 1 := Int.toNat_of_nonneg (by omega)
  rw [l.beta_of_ge hK (by omega), h1]; ring

lemma beta_ge_iff {K : ℕ} (hK : l.f K = 0) (i : ℕ) : -(K : ℤ) ≤ l.beta i ↔ i < K := by
  constructor
  · intro h; by_contra h'; push Not at h'
    rw [l.beta_of_ge hK h'] at h; omega
  · intro h; have := l.beta_ge i; omega

/-- The part of the beta-set at or above `-K` is the image of `range K`. -/
lemma window {K : ℕ} (hK : l.f K = 0) (y : ℤ) :
    (y ∈ l.B ∧ -(K : ℤ) ≤ y) ↔ y ∈ (range K).image l.beta := by
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩
    exact mem_image.2 ⟨i, mem_range.2 ((l.beta_ge_iff hK i).1 h), rfl⟩
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h
    exact ⟨⟨i, rfl⟩, (l.beta_ge_iff hK i).2 (mem_range.1 hi)⟩

lemma size_eq_beta {K : ℕ} (hK : l.f K = 0) :
    (l.size : ℤ) = ∑ i ∈ range K, l.beta i + ∑ i ∈ range K, ((i : ℤ) + 1) := by
  rw [l.size_eq hK, ← Finset.sum_add_distrib]; push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_); unfold beta; ring

/-- A partition is determined by its beta-set. -/
lemma card_above (i : ℕ) : {z ∈ l.B | l.beta i < z} = l.beta '' (Set.Iio i) := by
  ext z; constructor
  · rintro ⟨⟨j, rfl⟩, h⟩
    exact ⟨j, Set.mem_Iio.2 (l.beta_strictAnti.lt_iff_gt.1 h), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, rfl⟩, l.beta_strictAnti hj⟩

lemma ncard_above (i : ℕ) : {z ∈ l.B | l.beta i < z}.ncard = i := by
  rw [card_above, Set.ncard_image_of_injective _ l.beta_strictAnti.injective]
  simp [Set.ncard_eq_toFinset_card']

theorem eq_of_B_eq {l m : Ptn} (h : l.B = m.B) : l = m := by
  have hb : ∀ i, l.beta i = m.beta i := by
    intro i
    have hi : m.beta i ∈ l.B := h ▸ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hi
    have e1 := l.ncard_above j
    have e2 := m.ncard_above i
    rw [hj, h] at e1
    rw [e1] at e2
    rw [← hj, e2]
  ext i
  have := hb i
  unfold beta at this; omega

end Ptn
end Fayers

namespace Fayers

lemma strictAnti_add (g : ℕ → ℤ) (hg : ∀ i, g (i + 1) < g i) (i k : ℕ) :
    g (i + k) + k ≤ g i := by
  induction k with
  | zero => simp
  | succ k ih => have := hg (i + k); rw [show i + (k + 1) = i + k + 1 by ring]; push_cast; omega

open Classical in
/-- Every "charge zero" Maya diagram is the beta-set of a partition. -/
theorem exists_ptn_of_maya (M : Set ℤ) (N : ℕ) (hlow : ∀ y : ℤ, y < -(N : ℤ) → y ∈ M)
    (hhigh : ∀ y : ℤ, (N : ℤ) ≤ y → y ∉ M)
    (hcard : ((Ico (-(N : ℤ)) N).filter (· ∈ M)).card = N) : ∃ l : Ptn, l.B = M := by
  set F := (Ico (-(N : ℤ)) N).filter (· ∈ M) with hFdef
  set e := F.orderEmbOfFin hcard
  let g : ℕ → ℤ := fun i => if h : i < N then e ⟨N - 1 - i, by omega⟩ else -(i : ℤ) - 1
  have heF : ∀ k : Fin N, e k ∈ F := fun k => F.orderEmbOfFin_mem hcard k
  have hgN : ∀ i : ℕ, N ≤ i → g i = -(i : ℤ) - 1 := fun i hi => by simp [g, not_lt.2 hi]
  have hsucc : ∀ i : ℕ, g (i + 1) < g i := by
    intro i
    by_cases h1 : i + 1 < N
    · simp only [g, dif_pos h1, dif_pos (show i < N by omega)]
      apply e.strictMono
      rw [Fin.lt_def]; simp; omega
    · by_cases h2 : i < N
      · have hi : i + 1 = N := by omega
        simp only [g, dif_neg h1, dif_pos h2]
        have := heF ⟨N - 1 - i, by omega⟩
        rw [hFdef, mem_filter, mem_Ico] at this
        push_cast; omega
      · simp only [g, dif_neg h1, dif_neg h2]; push_cast; omega
  have hge : ∀ i : ℕ, -(i : ℤ) - 1 ≤ g i := by
    intro i
    by_cases h : i < N
    · have := strictAnti_add g hsucc i (N - i)
      rw [show i + (N - i) = N by omega, hgN N le_rfl] at this
      push_cast [show i ≤ N by omega] at this; omega
    · rw [hgN i (by omega)]
  let l : Ptn :=
    { f := fun i => (g i + i + 1).toNat
      anti := by
        apply antitone_nat_of_succ_le
        intro i; have := hsucc i; push_cast
        apply Int.toNat_le_toNat; omega
      fin := ⟨N, by simp only [hgN N le_rfl]; apply Int.toNat_of_nonpos; omega⟩ }
  have hbeta : ∀ i : ℕ, l.beta i = g i := by
    intro i; simp only [Ptn.beta, l]
    rw [Int.toNat_of_nonneg (by have := hge i; omega)]; ring
  refine ⟨l, ?_⟩
  ext y; constructor
  · rintro ⟨i, rfl⟩
    rw [hbeta]
    by_cases h : i < N
    · simp only [g, dif_pos h]
      have := heF ⟨N - 1 - i, by omega⟩
      rw [hFdef, mem_filter] at this; exact this.2
    · rw [hgN i (by omega)]; exact hlow _ (by omega)
  · intro hy
    by_cases hlt : y < -(N : ℤ)
    · refine ⟨(-y - 1).toNat, ?_⟩
      rw [hbeta, hgN _ (by omega), Int.toNat_of_nonneg (by omega)]; ring
    · have hyN : y < N := by
        by_contra h; exact hhigh y (by omega) hy
      have hyF : y ∈ F := by rw [hFdef, mem_filter, mem_Ico]; exact ⟨⟨by omega, hyN⟩, hy⟩
      have : y ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hyF
      obtain ⟨k, hk⟩ := this
      refine ⟨N - 1 - k, ?_⟩
      rw [hbeta]
      simp only [g, dif_pos (show N - 1 - (k : ℕ) < N by omega)]
      rw [← hk]; congr 1; ext; simp; omega

end Fayers
