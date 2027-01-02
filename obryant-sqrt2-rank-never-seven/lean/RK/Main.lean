import Mathlib

/-!
# O'Bryant's question (Western Number Theory 2002, Problem 002:07) for α = √2

`B(k) = #{ j : 1 ≤ j < k, fract (j √2) < fract (k √2) }` is never `7`.
-/

open Real

namespace RK

/-- The set counted by `B_√2(k)`. -/
noncomputable def S (k : ℕ) : Finset ℕ :=
  (Finset.Ico 1 k).filter (fun j => Int.fract ((j : ℝ) * √2) < Int.fract ((k : ℝ) * √2))

/-- `⌊j √2⌋`, computed as an integer square root. -/
def s (j : ℕ) : ℕ := Nat.sqrt (2 * j * j)

/-- The unit `3 - 2√2`. -/
noncomputable def v : ℝ := 3 - 2 * √2

/-- The self-similarity map `j ↦ 3j + 2⌊j√2⌋`. -/
def f (j : ℕ) : ℕ := 3 * j + 2 * s j

lemma h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
lemma hpos : (0 : ℝ) < √2 := by positivity
lemma hgt1 : (1 : ℝ) < √2 := by
  rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
lemma hlt : √2 < 3 / 2 := by nlinarith [h2, hpos]
lemma v_pos : 0 < v := by unfold v; linarith [hlt]
lemma v_lt_one : v < 1 := by unfold v; linarith [hgt1]

lemma jsq (j : ℕ) : (j : ℝ) * √2 = √(2 * j * j) := by
  rw [show (2:ℝ) * j * j = (j:ℝ) ^ 2 * 2 by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

lemma floor_eq (j : ℕ) : ⌊(j : ℝ) * √2⌋ = (s j : ℤ) := by
  rw [Int.floor_eq_iff, jsq]
  have h1 := Nat.sqrt_le' (2 * j * j)
  have h3 := Nat.lt_succ_sqrt' (2 * j * j)
  constructor
  · push_cast
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : ((s j : ℕ) : ℝ) ^ 2 ≤ ((2 * j * j : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this; exact this
  · push_cast
    rw [Real.sqrt_lt' (by positivity)]
    have : ((2 * j * j : ℕ) : ℝ) < ((Nat.sqrt (2 * j * j) + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h3
    push_cast at this; simpa [s] using this

lemma fract_eq (j : ℕ) : Int.fract ((j : ℝ) * √2) = (j : ℝ) * √2 - s j := by
  unfold Int.fract; rw [floor_eq]; push_cast; ring

/-- A decidable form of `d √2 < e`. -/
def R (d e : ℤ) : Prop := (d < 0 ∧ (0 ≤ e ∨ e ^ 2 < 2 * d ^ 2)) ∨ (0 ≤ d ∧ 0 < e ∧ 2 * d ^ 2 < e ^ 2)

instance (d e : ℤ) : Decidable (R d e) := by unfold R; infer_instance

lemma lt_iff (d e : ℤ) : (d : ℝ) * √2 < e ↔ R d e := by
  have hh := h2; have hp := hpos
  unfold R
  constructor
  · intro h
    by_cases hd : d < 0
    · refine Or.inl ⟨hd, ?_⟩
      by_cases he : 0 ≤ e
      · exact Or.inl he
      · right; push Not at he
        have hd' : (d : ℝ) < 0 := by exact_mod_cast hd
        have he' : (e : ℝ) < 0 := by exact_mod_cast he
        have : (e : ℝ) ^ 2 < 2 * (d : ℝ) ^ 2 := by nlinarith
        exact_mod_cast this
    · push Not at hd
      have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
      have he' : (0 : ℝ) < e := by nlinarith
      refine Or.inr ⟨hd, by exact_mod_cast he', ?_⟩
      have hpp : 0 < ((e:ℝ) - d * √2) * ((e:ℝ) + d * √2) :=
        mul_pos (by linarith) (by positivity)
      have : 2 * (d : ℝ) ^ 2 < (e : ℝ) ^ 2 := by nlinarith
      exact_mod_cast this
  · rintro (⟨hd, he | he⟩ | ⟨hd, he, hde⟩)
    · have hd' : (d : ℝ) < 0 := by exact_mod_cast hd
      have he' : (0 : ℝ) ≤ e := by exact_mod_cast he
      nlinarith
    · have hd' : (d : ℝ) < 0 := by exact_mod_cast hd
      have he' : (e : ℝ) ^ 2 < 2 * (d : ℝ) ^ 2 := by exact_mod_cast he
      by_contra hc; push Not at hc
      have hq : (0:ℝ) < -(d:ℝ) * √2 := by nlinarith
      have hpp : 0 ≤ ((d:ℝ) * √2 - e) * (-(d:ℝ) * √2 - e) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    · have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
      have he' : (0 : ℝ) < e := by exact_mod_cast he
      have hde' : 2 * (d : ℝ) ^ 2 < (e : ℝ) ^ 2 := by exact_mod_cast hde
      by_contra hc; push Not at hc
      nlinarith

/-- Decidable form of `fract (a √2) < fract (b √2)`. -/
def Q (a b : ℕ) : Prop := R ((a : ℤ) - b) ((s a : ℤ) - s b)

instance (a b : ℕ) : Decidable (Q a b) := by unfold Q; infer_instance

lemma fract_lt_iff (a b : ℕ) :
    Int.fract ((a : ℝ) * √2) < Int.fract ((b : ℝ) * √2) ↔ Q a b := by
  rw [fract_eq, fract_eq, Q, ← lt_iff]; push_cast
  constructor <;> intro h <;> linarith

/-- Decidable form of `fract (j √2) < v`. -/
lemma fract_lt_v_iff (j : ℕ) : Int.fract ((j : ℝ) * √2) < v ↔ R ((j : ℤ) + 2) ((s j : ℤ) + 3) := by
  rw [fract_eq, v, ← lt_iff]; push_cast
  constructor <;> intro h <;> linarith

lemma S_eq (k : ℕ) : S k = (Finset.Ico 1 k).filter (fun j => Q j k) := by
  unfold S; exact Finset.filter_congr (fun j _ => fract_lt_iff j k)

lemma mem_S {j k : ℕ} : j ∈ S k ↔ 1 ≤ j ∧ j < k ∧
    Int.fract ((j : ℝ) * √2) < Int.fract ((k : ℝ) * √2) := by
  simp [S, and_assoc]

/-- The finite check. -/
lemma small : ∀ k, k < 47 → ((Finset.Ico 1 k).filter (fun j => Q j k)).card ≠ 7 := by
  decide +kernel

lemma s_mono {j k : ℕ} (h : j ≤ k) : s j ≤ s k := by
  unfold s; apply Nat.sqrt_le_sqrt; exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) h

lemma f_strictMono : StrictMono f := by
  intro j k h; unfold f; have := s_mono h.le; omega

lemma fract_f (j : ℕ) : Int.fract ((f j : ℝ) * √2) = v * Int.fract ((j : ℝ) * √2) := by
  rw [Int.fract_eq_iff]
  have hv := v_pos; have hv1 := v_lt_one
  have hf0 := Int.fract_nonneg ((j : ℝ) * √2)
  have hf1 := Int.fract_lt_one ((j : ℝ) * √2)
  refine ⟨by positivity, by nlinarith, ⟨4 * j + 3 * s j, ?_⟩⟩
  rw [fract_eq]; unfold f v; push_cast
  linear_combination (2 * (j : ℝ)) * h2

lemma exists_pre (m : ℕ) (hm : 1 ≤ m) (hv : Int.fract ((m : ℝ) * √2) < v) :
    ∃ j, 1 ≤ j ∧ f j = m := by
  have hsq := Nat.sqrt_le' (2 * m * m)
  have hlt2 : 2 * s m < 3 * m := by
    by_contra hc; push Not at hc
    have : (3 * m) * (3 * m) ≤ (2 * s m) * (2 * s m) := Nat.mul_le_mul hc hc
    unfold s at this; nlinarith
  refine ⟨3 * m - 2 * s m, by omega, ?_⟩
  set j := 3 * m - 2 * s m with hj
  have hjz : (j : ℤ) = 3 * m - 2 * s m := by omega
  have hsj : ((s j : ℕ) : ℤ) = 3 * s m - 4 * m := by
    rw [← floor_eq, Int.floor_eq_iff]
    have hjr : (j : ℝ) = 3 * m - 2 * s m := by exact_mod_cast hjz
    have hfr := fract_eq m
    have hf0 := Int.fract_nonneg ((m : ℝ) * √2)
    have key : (j : ℝ) * √2 - ((3 * s m - 4 * m : ℤ) : ℝ) = (3 + 2 * √2) * Int.fract ((m : ℝ) * √2) := by
      rw [hfr, hjr]; push_cast; linear_combination (-2 * (m : ℝ)) * h2
    have hu : (3 + 2 * √2) * v = 1 := by unfold v; linear_combination (-4) * h2
    constructor
    · have : 0 ≤ (3 + 2 * √2) * Int.fract ((m : ℝ) * √2) := by
        have := hpos; positivity
      linarith
    · have : (3 + 2 * √2) * Int.fract ((m : ℝ) * √2) < 1 := by
        rw [← hu]; exact mul_lt_mul_of_pos_left hv (by linarith [hpos])
      push_cast at key ⊢; linarith
  have : (f j : ℤ) = m := by unfold f; push_cast; rw [hsj, hjz]; ring
  exact_mod_cast this

lemma card_S_f (k : ℕ) : (S (f k)).card = (S k).card := by
  symm
  apply Finset.card_nbij f
  · intro j hj
    simp only [Finset.mem_coe] at hj ⊢
    rw [mem_S] at hj ⊢
    obtain ⟨h1, h2', h3⟩ := hj
    refine ⟨by unfold f; omega, f_strictMono h2', ?_⟩
    rw [fract_f, fract_f]; exact mul_lt_mul_of_pos_left h3 v_pos
  · intro a _ b _ h; exact f_strictMono.injective h
  · intro m hm
    rw [Finset.mem_coe, mem_S] at hm
    obtain ⟨h1, h2', h3⟩ := hm
    have hlv : Int.fract ((m : ℝ) * √2) < v := by
      rw [fract_f] at h3
      have := Int.fract_lt_one ((k : ℝ) * √2)
      have := v_pos
      nlinarith
    obtain ⟨j, hj1, hjm⟩ := exists_pre m h1 hlv
    refine ⟨j, ?_, hjm⟩
    rw [Finset.mem_coe, mem_S]
    refine ⟨hj1, f_strictMono.lt_iff_lt.mp (hjm ▸ h2'), ?_⟩
    rw [← hjm, fract_f, fract_f] at h3
    exact lt_of_mul_lt_mul_left h3 v_pos.le

lemma reduce : ∀ k, 1 ≤ k → ∃ k' : ℕ, 1 ≤ k' ∧ v ≤ Int.fract ((k' : ℝ) * √2) ∧ (S k').card = (S k).card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hv : v ≤ Int.fract ((k : ℝ) * √2)
    · exact ⟨k, hk, hv, rfl⟩
    · push Not at hv
      obtain ⟨j, hj1, hjk⟩ := exists_pre k hk hv
      have hlt : j < k := by rw [← hjk]; unfold f; omega
      obtain ⟨k', h1, h2', h3⟩ := ih j hlt hj1
      exact ⟨k', h1, h2', by rw [h3, ← hjk, card_S_f]⟩

/-- Eight indices below 47 with `fract (j √2) < v`. -/
lemma eight : ∀ j ∈ ({5, 10, 17, 22, 29, 34, 39, 46} : Finset ℕ), R ((j : ℤ) + 2) ((s j : ℤ) + 3) := by
  decide +kernel

lemma large (k : ℕ) (hk : 47 ≤ k) (hv : v ≤ Int.fract ((k : ℝ) * √2)) : 8 ≤ (S k).card := by
  have hsub : ({5, 10, 17, 22, 29, 34, 39, 46} : Finset ℕ) ⊆ S k := by
    intro j hj
    rw [mem_S]
    have hR := eight j hj
    rw [← fract_lt_v_iff] at hR
    have hj47 : j < 47 := by simp at hj; omega
    have hj1 : 1 ≤ j := by simp at hj; omega
    exact ⟨hj1, by omega, lt_of_lt_of_le hR hv⟩
  have := Finset.card_le_card hsub
  simpa using this

/-- **Main theorem.** `B_√2(k) ≠ 7` for every `k ≥ 1`. -/
theorem obryant_sqrt2 (k : ℕ) (hk : 1 ≤ k) :
    ((Finset.Ico 1 k).filter
      (fun j : ℕ => Int.fract ((j : ℝ) * √2) < Int.fract ((k : ℝ) * √2))).card ≠ 7 := by
  change (S k).card ≠ 7
  obtain ⟨k', h1, hv, hc⟩ := reduce k hk
  rw [← hc]
  by_cases h47 : k' < 47
  · rw [S_eq]; exact small k' h47
  · push Not at h47
    have := large k' h47 hv
    omega

end RK
