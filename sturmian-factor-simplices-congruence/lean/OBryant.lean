import Mathlib
open Finset

namespace OB

noncomputable section

/-- letter `k` of the word read on the circle from position `x`, slope `α` -/
def L (α x : ℝ) (k : ℕ) : ℤ := ⌊((k : ℝ) + 1) * α + x⌋ - ⌊(k : ℝ) * α + x⌋

lemma L_add_int (α x : ℝ) (z : ℤ) (k : ℕ) : L α (x + z) k = L α x k := by
  unfold L
  rw [show ((k : ℝ) + 1) * α + (x + z) = (((k : ℝ) + 1) * α + x) + z by ring,
    show (k : ℝ) * α + (x + z) = ((k : ℝ) * α + x) + z by ring,
    Int.floor_add_intCast, Int.floor_add_intCast]
  ring

lemma L_sub_int (α x : ℝ) (z : ℤ) (k : ℕ) : L α (x - z) k = L α x k := by
  rw [sub_eq_add_neg, show -(z : ℝ) = ((-z : ℤ) : ℝ) by push_cast; ring, L_add_int]

lemma L_zero_or_one {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (x : ℝ) (k : ℕ) :
    L α x k = 0 ∨ L α x k = 1 := by
  unfold L
  have e : ((k : ℝ) + 1) * α + x = ((k : ℝ) * α + x) + α := by ring
  rw [e]
  set y := (k : ℝ) * α + x
  have a1 := Int.floor_le y
  have a2 := Int.lt_floor_add_one y
  have b1 := Int.floor_le (y + α)
  have b2 := Int.lt_floor_add_one (y + α)
  have c1 : ⌊y⌋ ≤ ⌊y + α⌋ := Int.floor_mono (by linarith)
  have c2 : ⌊y + α⌋ ≤ ⌊y⌋ + 1 := by
    have : (⌊y + α⌋ : ℝ) < ⌊y⌋ + 2 := by linarith
    have : ⌊y + α⌋ < ⌊y⌋ + 2 := by exact_mod_cast this
    omega
  omega

/-- if no point `z - m` (z integer) lies in `(x, y]`, the floors agree -/
lemma floor_eq_of_no_int {m x y : ℝ} (hxy : x ≤ y)
    (h : ∀ z : ℤ, ¬ (x < (z : ℝ) - m ∧ (z : ℝ) - m ≤ y)) : ⌊m + y⌋ = ⌊m + x⌋ := by
  apply le_antisymm
  · apply Int.le_floor.2
    by_contra hc
    push Not at hc
    exact h ⌊m + y⌋ ⟨by linarith, by linarith [Int.floor_le (m + y)]⟩
  · exact Int.floor_mono (by linarith)

/-- words agree on a stretch of the circle free of the cut points `-kα`, `k ≤ n` -/
lemma L_eq_of_gap {α x y : ℝ} {n : ℕ} (hxy : x ≤ y)
    (h : ∀ k ≤ n, ∀ z : ℤ, ¬ (x < (z : ℝ) - k * α ∧ (z : ℝ) - k * α ≤ y)) :
    ∀ k < n, L α y k = L α x k := by
  intro k hk
  unfold L
  have h1 := floor_eq_of_no_int (m := ((k : ℝ) + 1) * α) hxy (by
    intro z; have := h (k + 1) (by omega) z; push_cast at this; exact this)
  have h2 := floor_eq_of_no_int (m := (k : ℝ) * α) hxy (h k hk.le)
  rw [h1, h2]

lemma fract_eq_of {k : ℝ} {z : ℤ} (h0 : 0 ≤ (z : ℝ) - k) (h1 : (z : ℝ) - k < 1) :
    Int.fract (-k) = (z : ℝ) - k := by
  rw [Int.fract_eq_iff]
  exact ⟨h0, h1, ⟨-z, by push_cast; ring⟩⟩

/-- every position reads the same word as one of the cut points `-jα`, `j ≤ n` -/
lemma exists_cut (α x : ℝ) (n : ℕ) :
    ∃ j ≤ n, ∀ k < n, L α x k = L α (-((j : ℝ) * α)) k := by
  set x' := Int.fract x
  have hx : ∀ k, L α x k = L α x' k := fun k => by
    rw [show x' = x - ⌊x⌋ from rfl, L_sub_int]
  let S := (range (n + 1)).filter (fun j : ℕ => Int.fract (-((j : ℝ) * α)) ≤ x')
  have hS : S.Nonempty := ⟨0, by simp [S, x', Int.fract_nonneg]⟩
  obtain ⟨j, hjS, hjmax⟩ := S.exists_max_image (fun j : ℕ => Int.fract (-((j : ℝ) * α))) hS
  simp only [S, mem_filter, mem_range] at hjS hjmax
  refine ⟨j, by omega, fun k hk => ?_⟩
  set b := Int.fract (-((j : ℝ) * α))
  have hb : ∀ k, L α (-((j : ℝ) * α)) k = L α b k := fun k => by
    rw [show b = -((j : ℝ) * α) - ⌊-((j : ℝ) * α)⌋ from rfl, L_sub_int]
  rw [hx, hb]
  apply L_eq_of_gap (n := n) hjS.2 _ k hk
  intro l hl z ⟨h1, h2⟩
  have b0 : 0 ≤ b := Int.fract_nonneg _
  have x1 : x' < 1 := Int.fract_lt_one _
  have hf := fract_eq_of (k := (l : ℝ) * α) (z := z) (by linarith) (by linarith)
  have := hjmax l ⟨by omega, by rw [hf]; exact h2⟩
  rw [hf] at this
  linarith

lemma exists_gap (T : Finset ℝ) (b : ℝ) : ∃ δ > 0, ∀ t ∈ T, t ≤ b ∨ b + δ ≤ t := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a T _ ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    by_cases ha : a ≤ b
    · exact ⟨δ, hδ, by
        intro t ht; rcases mem_insert.1 ht with rfl | ht
        · exact Or.inl ha
        · exact h t ht⟩
    · push Not at ha
      refine ⟨min δ (a - b), lt_min hδ (by linarith), ?_⟩
      intro t ht; rcases mem_insert.1 ht with rfl | ht
      · exact Or.inr (by linarith [min_le_right δ (t - b)])
      · rcases h t ht with h' | h'
        · exact Or.inl h'
        · exact Or.inr (by linarith [min_le_left δ (a - b)])

/-- the one-sided orbit `iα + ρ` enters every interval `[b, b+δ)` modulo 1 -/
lemma orbit_dense {α : ℝ} (hα : Irrational α) (b ρ δ : ℝ) (hδ : 0 < δ) :
    ∃ i : ℕ, ∃ z : ℤ, b ≤ (i : ℝ) * α + ρ - z ∧ (i : ℝ) * α + ρ - z < b + δ := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  obtain ⟨j, k, hk0, -, hk⟩ := Real.exists_int_int_abs_mul_sub_le α (n := N + 1) (by omega)
  have hsmall : |(k : ℝ) * α - j| < δ := by
    refine lt_of_le_of_lt hk (lt_of_le_of_lt ?_ hN)
    apply one_div_le_one_div_of_le (by positivity); push_cast; linarith
  set e := (k : ℝ) * α - j with he
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hne : e ≠ 0 := by
    intro h0
    apply hα
    refine ⟨(j : ℚ) / k, ?_⟩
    push_cast
    field_simp
    linarith
  have hkk : ((k.toNat : ℕ) : ℝ) = k := by
    have : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0.le
    exact_mod_cast this
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- e < 0
    set f := -e
    have hf : 0 < f := by simp [f]; linarith
    have hfδ : f < δ := by have := abs_lt.1 hsmall; simp [f]; linarith
    set z0 := ⌊ρ - b - f⌋
    set T := b + f + z0
    have hT : T ≤ ρ := by simp only [T]; linarith [Int.floor_le (ρ - b - f)]
    set t := ⌈(ρ - T) / f⌉₊
    have t1 : (ρ - T) / f ≤ t := Nat.le_ceil _
    have t2 : (t : ℝ) < (ρ - T) / f + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith) hf.le)
    rw [div_le_iff₀ hf] at t1
    have t2' : (t : ℝ) * f < ρ - T + f := by
      have := (lt_div_iff₀ hf).1 (show (t : ℝ) - 1 < (ρ - T) / f by linarith); linarith
    refine ⟨t * k.toNat, t * j + z0, ?_, ?_⟩
    · push_cast; rw [hkk]
      have : (t : ℝ) * k * α = t * j + t * e := by rw [he]; ring
      rw [this]; simp only [f, T] at t1 t2' ⊢; linarith
    · push_cast; rw [hkk]
      have : (t : ℝ) * k * α = t * j + t * e := by rw [he]; ring
      rw [this]; simp only [f, T] at t1 t2' hfδ ⊢; linarith
  · -- e > 0
    have heδ : e < δ := by have := abs_lt.1 hsmall; linarith
    set z0 := ⌈ρ - b⌉
    set T := b + z0
    have hT : ρ ≤ T := by simp only [T]; linarith [Int.le_ceil (ρ - b)]
    set t := ⌈(T - ρ) / e⌉₊
    have t1 : (T - ρ) / e ≤ t := Nat.le_ceil _
    have t2 : (t : ℝ) < (T - ρ) / e + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith) hpos.le)
    rw [div_le_iff₀ hpos] at t1
    have t2' : (t : ℝ) * e < T - ρ + e := by
      have := (lt_div_iff₀ hpos).1 (show (t : ℝ) - 1 < (T - ρ) / e by linarith); linarith
    refine ⟨t * k.toNat, t * j + z0, ?_, ?_⟩
    · push_cast; rw [hkk]
      have : (t : ℝ) * k * α = t * j + t * e := by rw [he]; ring
      rw [this]; simp only [T] at t1 t2' ⊢; linarith
    · push_cast; rw [hkk]
      have : (t : ℝ) * k * α = t * j + t * e := by rw [he]; ring
      rw [this]; simp only [T] at t1 t2' ⊢; linarith

/-- every cut-point word is read somewhere on the one-sided orbit -/
lemma exists_pos (α : ℝ) (hα : Irrational α) (ρ : ℝ) (n j : ℕ) :
    ∃ i : ℕ, ∀ k < n, L α ((i : ℝ) * α + ρ) k = L α (-((j : ℝ) * α)) k := by
  set b := Int.fract (-((j : ℝ) * α))
  have b0 : 0 ≤ b := Int.fract_nonneg _
  have b1 : b < 1 := Int.fract_lt_one _
  obtain ⟨δ, hδ, hgap⟩ := exists_gap ((range (n + 1)).image
    (fun l : ℕ => Int.fract (-((l : ℝ) * α)))) b
  obtain ⟨i, z, h1, h2⟩ := orbit_dense hα b ρ (min δ (1 - b)) (lt_min hδ (by linarith))
  refine ⟨i, fun k hk => ?_⟩
  rw [← L_sub_int α _ z, show L α (-((j : ℝ) * α)) k = L α b k by
    rw [show b = -((j : ℝ) * α) - ⌊-((j : ℝ) * α)⌋ from rfl, L_sub_int]]
  apply L_eq_of_gap (n := n) h1 _ k hk
  intro l hl z' ⟨c1, c2⟩
  have hf := fract_eq_of (k := (l : ℝ) * α) (z := z') (by linarith) (by
    linarith [min_le_right δ (1 - b)])
  rcases hgap _ (mem_image.2 ⟨l, mem_range.2 (by omega), rfl⟩) with h | h
  · rw [hf] at h; linarith
  · rw [hf] at h; linarith [min_le_left δ (1 - b)]

/-- distinct cut points read distinct words -/
lemma cut_words_ne (α : ℝ) (n j : ℕ) (hj : j ≤ n) (x : ℝ) (hx0 : 0 ≤ x)
    (hx : x < Int.fract (-((j : ℝ) * α))) :
    ¬ ∀ k < n, L α x k = L α (Int.fract (-((j : ℝ) * α))) k := by
  intro h
  set y := Int.fract (-((j : ℝ) * α))
  have y1 : y < 1 := Int.fract_lt_one _
  let χ : ℕ → ℤ := fun m => ⌊(m : ℝ) * α + y⌋ - ⌊(m : ℝ) * α + x⌋
  have step : ∀ m < n, χ (m + 1) = χ m := by
    intro m hm
    have := h m hm
    simp only [L] at this
    simp only [χ]; push_cast; linarith
  have all : ∀ m ≤ n, χ m = χ 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih => rw [step m (by omega), ih (by omega)]
  have c0 : χ 0 = 0 := by
    simp only [χ]; push_cast; simp
    rw [Int.floor_eq_zero_iff.2 ⟨hx0, by linarith⟩,
      Int.floor_eq_zero_iff.2 ⟨Int.fract_nonneg _, y1⟩]; rfl
  have cj : χ j = 1 := by
    simp only [χ]
    have hy : (j : ℝ) * α + y = ((-⌊-((j : ℝ) * α)⌋ : ℤ) : ℝ) := by
      simp only [y, Int.fract]; push_cast; ring
    rw [hy, Int.floor_intCast]
    have : ⌊(j : ℝ) * α + x⌋ = -⌊-((j : ℝ) * α)⌋ - 1 := by
      rw [Int.floor_eq_iff]; push_cast at hy ⊢
      constructor <;> linarith
    rw [this]; ring
  have := all j hj
  rw [cj, c0] at this
  exact one_ne_zero this

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- the lower mechanical word of slope `α` and intercept `ρ` -/
def mech (α ρ : ℝ) (i : ℕ) : ℤ := ⌊((i : ℝ) + 1) * α + ρ⌋ - ⌊(i : ℝ) * α + ρ⌋

/-- its factors of length `n`, as points of `ℝⁿ` -/
def factorSet (α ρ : ℝ) (n : ℕ) : Set (E n) :=
  Set.range fun i : ℕ => WithLp.toLp 2 (fun k : Fin n => (mech α ρ (i + k) : ℝ))

/-- the word read from the cut point `-jα` -/
def cutWord (α : ℝ) (n j : ℕ) : E n :=
  WithLp.toLp 2 (fun k : Fin n => (L α (-((j : ℝ) * α)) k : ℝ))

def V (α : ℝ) (n : ℕ) : Finset (E n) := (range (n + 1)).image (cutWord α n)

lemma mech_eq (α ρ : ℝ) (i k : ℕ) : mech α ρ (i + k) = L α ((i : ℝ) * α + ρ) k := by
  unfold mech L; push_cast; ring_nf

lemma factorSet_eq {α : ℝ} (hα : Irrational α) (ρ : ℝ) (n : ℕ) :
    factorSet α ρ n = ↑(V α n) := by
  ext w
  simp only [factorSet, V, Set.mem_range, coe_image, coe_range, Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj, h⟩ := exists_cut α ((i : ℝ) * α + ρ) n
    refine ⟨j, by omega, ?_⟩
    ext k
    simp [cutWord, mech_eq, h k k.isLt]
  · rintro ⟨j, -, rfl⟩
    obtain ⟨i, h⟩ := exists_pos α hα ρ n j
    refine ⟨i, ?_⟩
    ext k
    simp [cutWord, mech_eq, h k k.isLt]

lemma cutWord_inj {α : ℝ} (hα : Irrational α) {n j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    (h : cutWord α n j = cutWord α n j') : j = j' := by
  have hk : ∀ k < n, L α (-((j : ℝ) * α)) k = L α (-((j' : ℝ) * α)) k := by
    intro k hk
    have := congrArg (fun w : E n => w ⟨k, hk⟩) h
    simp only [cutWord, PiLp.toLp_apply] at this
    exact_mod_cast this
  have fr : ∀ (m : ℕ) k, L α (-((m : ℝ) * α)) k = L α (Int.fract (-((m : ℝ) * α))) k := by
    intro m k; rw [show Int.fract (-((m : ℝ) * α)) = -((m : ℝ) * α) - ⌊-((m : ℝ) * α)⌋ from rfl,
      L_sub_int]
  by_contra hne
  rcases lt_trichotomy (Int.fract (-((j : ℝ) * α))) (Int.fract (-((j' : ℝ) * α))) with hlt | heq | hgt
  · exact cut_words_ne α n j' hj' _ (Int.fract_nonneg _) hlt (fun k hk' => by
      rw [← fr, ← fr]; exact hk k hk')
  · obtain ⟨z, hz⟩ := (Int.fract_eq_fract).1 heq
    apply hα
    refine ⟨(z : ℚ) / ((j' : ℚ) - j), ?_⟩
    have : (j' : ℝ) - j ≠ 0 := by
      intro h0; apply hne; exact_mod_cast (by linarith : (j : ℝ) = j')
    push_cast
    field_simp
    linarith
  · exact cut_words_ne α n j hj _ (Int.fract_nonneg _) hgt (fun k hk' => by
      rw [← fr, ← fr]; exact (hk k hk').symm)

lemma card_V {α : ℝ} (hα : Irrational α) (n : ℕ) : (V α n).card = n + 1 := by
  rw [V, card_image_of_injOn, card_range]
  intro a ha b hb hab
  simp only [coe_range, Set.mem_Iio] at ha hb
  exact cutWord_inj hα (by omega) (by omega) hab

/-- sum of squared edge lengths -/
def Q {n : ℕ} (S : Finset (E n)) : ℝ := ∑ x ∈ S, ∑ y ∈ S, dist x y ^ 2

lemma Q_image {n : ℕ} (f : E n ≃ᵢ E n) (S : Finset (E n)) : Q (S.image f) = Q S := by
  unfold Q
  rw [sum_image (fun x _ y _ h => f.injective h)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_image (fun x _ y _ h => f.injective h)]
  simp [f.dist_eq]

lemma sq_sum_pairs (s : Finset ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
      2 * (s.card * ∑ i ∈ s, a i ^ 2 - (∑ i ∈ s, a i) ^ 2) := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  ring_nf

/-- column count: the number of factors with a `1` in position `k` -/
def colc (α : ℝ) (n k : ℕ) : ℤ := ⌊((k : ℝ) + 1) * α⌋ - ⌊((k : ℝ) - n) * α⌋

lemma col_sum (α : ℝ) (n k : ℕ) :
    ∑ j ∈ range (n + 1), L α (-((j : ℝ) * α)) k = colc α n k := by
  have : ∀ j ∈ range (n + 1), L α (-((j : ℝ) * α)) k =
      ⌊((k : ℝ) + 1 - j) * α⌋ - ⌊((k : ℝ) + 1 - ((j + 1 : ℕ) : ℝ)) * α⌋ := by
    intro j _
    unfold L; push_cast; ring_nf
  rw [sum_congr rfl this, sum_range_sub' (fun j : ℕ => ⌊((k : ℝ) + 1 - j) * α⌋)]
  unfold colc; push_cast; ring_nf

lemma Q_V {α : ℝ} (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    Q (V α n) = ∑ k : Fin n, 2 * ((colc α n k : ℝ) * ((n : ℝ) + 1 - colc α n k)) := by
  unfold Q V
  have inj : Set.InjOn (cutWord α n) ↑(range (n + 1)) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    exact cutWord_inj hα (by omega) (by omega) hab
  rw [sum_image inj]
  simp_rw [sum_image inj]
  have key : ∀ a b : ℕ, dist (cutWord α n a) (cutWord α n b) ^ 2 =
      ∑ k : Fin n, ((L α (-((a : ℝ) * α)) k : ℝ) - L α (-((b : ℝ) * α)) k) ^ 2 := by
    intro a b
    rw [EuclideanSpace.dist_sq_eq]
    simp [cutWord, Real.dist_eq, sq_abs]
  simp_rw [key]
  rw [show (∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), ∑ k : Fin n,
      ((L α (-((x : ℝ) * α)) k : ℝ) - L α (-((y : ℝ) * α)) k) ^ 2) =
      ∑ k : Fin n, ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1),
      ((L α (-((x : ℝ) * α)) k : ℝ) - L α (-((y : ℝ) * α)) k) ^ 2 by
    refine (Finset.sum_congr rfl fun x _ => ?_).trans Finset.sum_comm
    exact Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sq_sum_pairs, card_range]
  have h01 : ∀ j, ((L α (-((j : ℝ) * α)) k : ℝ)) ^ 2 = L α (-((j : ℝ) * α)) k := by
    intro j
    rcases L_zero_or_one h0 h1 (-((j : ℝ) * α)) k with h | h <;> rw [h] <;> norm_num
  simp_rw [h01]
  have hc : ∑ j ∈ range (n + 1), (L α (-((j : ℝ) * α)) k : ℝ) = colc α n k := by
    exact_mod_cast col_sum α n k
  rw [hc]; push_cast; ring

lemma colc_bound {α : ℝ} (_h0 : 0 < α) (h1 : α < 1 / 2) (n k : ℕ) (hk : k < n) :
    2 * colc α n k ≤ n + 1 := by
  unfold colc
  have a1 := Int.floor_le (((k : ℝ) + 1) * α)
  have a2 := Int.lt_floor_add_one (((k : ℝ) - n) * α)
  have hkn : ((k : ℝ) - n) < 0 := by
    have : (k : ℝ) < n := by exact_mod_cast hk
    linarith
  have e1 : (⌊((k : ℝ) + 1) * α⌋ : ℝ) < ((k : ℝ) + 1) / 2 := by nlinarith
  have e2 : ((k : ℝ) - n) / 2 - 1 < (⌊((k : ℝ) - n) * α⌋ : ℝ) := by nlinarith
  have i1 : 2 * ⌊((k : ℝ) + 1) * α⌋ < k + 1 := by
    have : ((2 * ⌊((k : ℝ) + 1) * α⌋ : ℤ) : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have i2 : (k : ℤ) - n - 2 < 2 * ⌊((k : ℝ) - n) * α⌋ := by
    have : (((k : ℤ) - n - 2 : ℤ) : ℝ) < ((2 * ⌊((k : ℝ) - n) * α⌋ : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  omega

lemma colc_floors_mono {α β : ℝ} (_h0 : 0 ≤ α) (hab : α ≤ β) (n k : ℕ) (hk : k ≤ n) :
    ⌊((k : ℝ) + 1) * α⌋ ≤ ⌊((k : ℝ) + 1) * β⌋ ∧ ⌊((k : ℝ) - n) * β⌋ ≤ ⌊((k : ℝ) - n) * α⌋ := by
  have hkn : ((k : ℝ) - n) ≤ 0 := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    linarith
  exact ⟨Int.floor_mono (by nlinarith), Int.floor_mono (by nlinarith)⟩

lemma g_mono (n : ℕ) {c c' : ℤ} (h : c ≤ c') (h' : 2 * c' ≤ n + 1) :
    (c : ℝ) * ((n : ℝ) + 1 - c) ≤ (c' : ℝ) * ((n : ℝ) + 1 - c') ∧
    ((c : ℝ) * ((n : ℝ) + 1 - c) = (c' : ℝ) * ((n : ℝ) + 1 - c') → c = c') := by
  have hr : (c : ℝ) ≤ c' := by exact_mod_cast h
  have hr' : 2 * (c' : ℝ) ≤ n + 1 := by exact_mod_cast h'
  refine ⟨by nlinarith, fun heq => ?_⟩
  by_contra hne
  have hlt : (c : ℝ) < c' := lt_of_le_of_ne hr (by exact_mod_cast hne)
  have : (c' : ℝ) * ((n : ℝ) + 1 - c') - c * ((n : ℝ) + 1 - c) =
      (c' - c) * ((n : ℝ) + 1 - c - c') := by ring
  have : 0 < (c' - c) * ((n : ℝ) + 1 - c - c') := mul_pos (by linarith) (by linarith)
  linarith

lemma L_cut_eq (α : ℝ) (j k : ℕ) :
    L α (-((j : ℝ) * α)) k =
      ⌊(((k + 1 : ℤ) - j : ℤ) : ℝ) * α⌋ - ⌊(((k : ℤ) - j : ℤ) : ℝ) * α⌋ := by
  unfold L; push_cast; ring_nf

lemma V_eq_of_floors {α β : ℝ} (n : ℕ)
    (h : ∀ m : ℤ, -(n : ℤ) ≤ m → m ≤ n → ⌊(m : ℝ) * α⌋ = ⌊(m : ℝ) * β⌋) : V α n = V β n := by
  unfold V
  refine image_congr fun j hj => ?_
  simp only [coe_range, Set.mem_Iio] at hj
  ext k
  simp only [cutWord, PiLp.toLp_apply]
  have hk := k.isLt
  rw [L_cut_eq, L_cut_eq, h _ (by omega) (by omega), h _ (by omega) (by omega)]

lemma V_eq_of_Q_eq {α β : ℝ} (hα : Irrational α) (hβ : Irrational β) (ha0 : 0 < α)
    (ha1 : α < 1 / 2) (hb1 : β < 1 / 2) (hab : α ≤ β) (n : ℕ) (hQ : Q (V α n) = Q (V β n)) :
    V α n = V β n := by
  have hb0 : 0 < β := lt_of_lt_of_le ha0 hab
  rw [Q_V hα ha0 (by linarith), Q_V hβ hb0 (by linarith)] at hQ
  have hle : ∀ k : Fin n, 2 * ((colc α n k : ℝ) * ((n : ℝ) + 1 - colc α n k)) ≤
      2 * ((colc β n k : ℝ) * ((n : ℝ) + 1 - colc β n k)) := by
    intro k
    have m := colc_floors_mono ha0.le hab n k k.isLt.le
    have := (g_mono n (c := colc α n k) (c' := colc β n k)
      (by unfold colc; omega) (colc_bound hb0 hb1 n k k.isLt)).1
    linarith
  have heq := (sum_eq_sum_iff_of_le (fun k _ => hle k)).1 hQ
  have hc : ∀ k : Fin n, colc α n k = colc β n k := by
    intro k
    have m := colc_floors_mono ha0.le hab n k k.isLt.le
    exact (g_mono n (c := colc α n k) (c' := colc β n k)
      (by unfold colc; omega) (colc_bound hb0 hb1 n k k.isLt)).2
      (by linarith [heq k (mem_univ _)])
  apply V_eq_of_floors
  intro m hm1 hm2
  rcases lt_trichotomy m 0 with hneg | rfl | hpos
  · -- m = k - n with k = m + n < n
    set k := (m + n).toNat
    have hk : (k : ℤ) = m + n := Int.toNat_of_nonneg (by omega)
    have hkn : k < n := by omega
    have m1 := colc_floors_mono ha0.le hab n k hkn.le
    have := hc ⟨k, hkn⟩
    simp only [colc] at this
    have e : ((k : ℝ) - n) = (m : ℝ) := by
      have : ((k : ℤ) : ℝ) = ((m + n : ℤ) : ℝ) := by rw [hk]
      push_cast at this; linarith
    rw [e] at m1 this
    omega
  · simp
  · set k := (m - 1).toNat
    have hk : (k : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
    have hkn : k < n := by omega
    have m1 := colc_floors_mono ha0.le hab n k hkn.le
    have := hc ⟨k, hkn⟩
    simp only [colc] at this
    have e : ((k : ℝ) + 1) = (m : ℝ) := by
      have : ((k : ℤ) : ℝ) = ((m - 1 : ℤ) : ℝ) := by rw [hk]
      push_cast at this; linarith
    rw [e] at m1 this
    omega

/-- the all-ones vector -/
def one (n : ℕ) : E n := WithLp.toLp 2 (fun _ => (1 : ℝ))

/-- complementation `x ↦ 𝟏 - x`, an isometry -/
def cmp (n : ℕ) : E n ≃ᵢ E n where
  toFun x := one n - x
  invFun x := one n - x
  left_inv x := by simp
  right_inv x := by simp
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    show dist (one n - x) (one n - y) = dist x y
    rw [dist_eq_norm, dist_eq_norm, ← norm_neg]; congr 1; abel

lemma cmp_cmp (n : ℕ) (x : E n) : cmp n (cmp n x) = x := by simp [cmp]

lemma floor_one_sub {α : ℝ} (hα : Irrational α) (a : ℕ) :
    ⌊(a : ℝ) * (1 - α) + α / 2⌋ = a - ⌊(a : ℝ) * α - α / 2⌋ - 1 := by
  set u := (a : ℝ) * α - α / 2
  have hu : Irrational u := by
    have : u = (((a : ℚ) - 1 / 2 : ℚ) : ℝ) * α := by simp only [u]; push_cast; ring
    rw [this]
    refine Irrational.ratCast_mul hα ?_
    intro h0
    have : (2 : ℚ) * a = 1 := by linarith
    have : (2 * a : ℕ) = 1 := by exact_mod_cast this
    omega
  have e : (a : ℝ) * (1 - α) + α / 2 = ((a : ℤ) : ℝ) + -u := by simp only [u]; push_cast; ring
  rw [e, Int.floor_intCast_add, Int.floor_neg]
  have : ⌈u⌉ = ⌊u⌋ + 1 := by
    rw [Int.ceil_eq_iff]; push_cast
    refine ⟨lt_of_le_of_ne (by linarith [Int.floor_le u]) ?_, by linarith [Int.lt_floor_add_one u]⟩
    intro h; exact hu.ne_int ⌊u⌋ (by linarith)
  rw [this]; ring

lemma mech_one_sub {α : ℝ} (hα : Irrational α) (i : ℕ) :
    mech (1 - α) (α / 2) i = 1 - mech α (-(α / 2)) i := by
  unfold mech
  have h1 := floor_one_sub hα (i + 1)
  have h2 := floor_one_sub hα i
  push_cast at h1 h2
  rw [h1, h2]
  ring_nf

lemma factorSet_one_sub {α : ℝ} (hα : Irrational α) (n : ℕ) :
    factorSet (1 - α) (α / 2) n = cmp n '' factorSet α (-(α / 2)) n := by
  ext w
  simp only [factorSet, Set.mem_range, Set.mem_image, exists_exists_eq_and]
  refine exists_congr fun i => ?_
  rw [show cmp n (WithLp.toLp 2 fun k : Fin n => (mech α (-(α / 2)) (i + k) : ℝ)) =
      WithLp.toLp 2 (fun k : Fin n => (mech (1 - α) (α / 2) (i + k) : ℝ)) by
    ext k; simp [cmp, one, mech_one_sub hα]]

/-- `F_n(α)`: the length-`n` factors of the mechanical word of slope `α`, intercept `0` -/
def Fn (α : ℝ) (n : ℕ) : Set (E n) := factorSet α 0 n

/-- the factor set does not depend on the intercept -/
theorem factorSet_intercept {α : ℝ} (hα : Irrational α) (ρ : ℝ) (n : ℕ) :
    factorSet α ρ n = Fn α n := by
  rw [Fn, factorSet_eq hα, factorSet_eq hα]

lemma V_one_sub {α : ℝ} (hα : Irrational α) (n : ℕ) :
    V (1 - α) n = (V α n).image (cmp n) := by
  have h1 : Irrational (1 - α) := by
    have := Irrational.intCast_sub hα 1; simpa using this
  apply Finset.coe_injective
  rw [coe_image, ← factorSet_eq h1 (α / 2), ← factorSet_eq hα (-(α / 2)), factorSet_one_sub hα]

lemma Fn_one_sub {α : ℝ} (hα : Irrational α) (n : ℕ) : Fn (1 - α) n = cmp n '' Fn α n := by
  have h1 : Irrational (1 - α) := by
    have := Irrational.intCast_sub hα 1; simpa using this
  rw [Fn, factorSet_eq h1, V_one_sub hα, coe_image, Fn, factorSet_eq hα]

lemma image_cmp_cmp {n : ℕ} (S : Finset (E n)) : (S.image (cmp n)).image (cmp n) = S := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := S)]
  exact image_congr fun x _ => cmp_cmp n x

lemma reduce {α : ℝ} (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    ∃ α', Irrational α' ∧ 0 < α' ∧ α' < 1 / 2 ∧ Q (V α' n) = Q (V α n) ∧
      (V α' n = V α n ∨ V α' n = (V α n).image (cmp n)) := by
  have hne : α ≠ 1 / 2 := fun h => hα ⟨1 / 2, by rw [h]; norm_num⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨α, hα, h0, h, rfl, Or.inl rfl⟩
  · refine ⟨1 - α, by have := Irrational.intCast_sub hα 1; simpa using this,
      by linarith, by linarith, ?_,
      Or.inr (V_one_sub hα n)⟩
    rw [V_one_sub hα, Q_image]

/-- **O'Bryant's conjecture.** For irrational `α, β ∈ (0,1)`, the simplices `F_n(α)` and
`F_n(β)` are congruent (an isometry of `ℝⁿ` maps one onto the other) iff `F_n(α) = F_n(β)` or
`F_n(α) = F_n(1 - β)`. -/
theorem obryant_conjecture (n : ℕ) {α β : ℝ} (hα : Irrational α) (ha0 : 0 < α) (ha1 : α < 1)
    (hβ : Irrational β) (hb0 : 0 < β) (hb1 : β < 1) :
    (∃ f : E n ≃ᵢ E n, f '' Fn α n = Fn β n) ↔ Fn α n = Fn β n ∨ Fn α n = Fn (1 - β) n := by
  constructor
  · rintro ⟨f, hf⟩
    have hFα : Fn α n = ↑(V α n) := factorSet_eq hα 0 n
    have hFβ : Fn β n = ↑(V β n) := factorSet_eq hβ 0 n
    have himg : (V α n).image f = V β n := by
      apply Finset.coe_injective; rw [coe_image, ← hFα, hf, hFβ]
    have hQ : Q (V α n) = Q (V β n) := by rw [← himg, Q_image]
    obtain ⟨α', hα', a0, a1, qa, ea⟩ := reduce hα ha0 ha1 n
    obtain ⟨β', hβ', b0, b1, qb, eb⟩ := reduce hβ hb0 hb1 n
    have hQ' : Q (V α' n) = Q (V β' n) := by rw [qa, qb, hQ]
    have hV : V α' n = V β' n := by
      rcases le_total α' β' with h | h
      · exact V_eq_of_Q_eq hα' hβ' a0 a1 b1 h n hQ'
      · exact (V_eq_of_Q_eq hβ' hα' b0 b1 a1 h n hQ'.symm).symm
    have hcomp : Fn (1 - β) n = ↑((V β n).image (cmp n)) := by
      rw [Fn_one_sub hβ, hFβ, coe_image]
    rw [hFα, hFβ, hcomp]
    rcases ea with ea | ea <;> rcases eb with eb | eb
    · left; rw [← ea, hV, eb]
    · right; rw [← ea, hV, eb]
    · right; rw [← image_cmp_cmp (V α n), ← ea, hV, eb]
    · left; rw [← image_cmp_cmp (V α n), ← ea, hV, eb, image_cmp_cmp]
  · rintro (h | h)
    · exact ⟨IsometryEquiv.refl _, by rw [h]; exact Set.image_id _⟩
    · refine ⟨cmp n, ?_⟩
      rw [h, Fn_one_sub hβ, Set.image_image]
      simp only [cmp_cmp, Set.image_id']

/-! ### Upper mechanical words -/

/-- the upper mechanical word of slope `α` and intercept `ρ` -/
def umech (α ρ : ℝ) (i : ℕ) : ℤ := ⌈((i : ℝ) + 1) * α + ρ⌉ - ⌈(i : ℝ) * α + ρ⌉

/-- its factors of length `n` -/
def ufactorSet (α ρ : ℝ) (n : ℕ) : Set (E n) :=
  Set.range fun i : ℕ => WithLp.toLp 2 (fun k : Fin n => (umech α ρ (i + k) : ℝ))

lemma ceil_eq_floor_sub {x ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hε1 : ε < 1)
    (h : Int.fract x ≤ 0 ∨ δ ≤ Int.fract x) : ⌈x⌉ = ⌊x - ε⌋ + 1 := by
  have f0 := Int.fract_nonneg x
  rcases h with h | h
  · have hf : Int.fract x = 0 := le_antisymm h f0
    have hx : x = ⌊x⌋ := by have := Int.self_sub_floor x; rw [Int.fract] at hf; linarith
    rw [hx, Int.ceil_intCast]
    have : ⌊(⌊x⌋ : ℝ) - ε⌋ = ⌊x⌋ - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [this]; ring
  · have hpos : 0 < Int.fract x := by linarith
    have c : ⌈x⌉ = ⌊x⌋ + 1 := by
      rw [Int.ceil_eq_iff]; push_cast
      have := Int.floor_le x
      have := Int.lt_floor_add_one x
      constructor
      · rw [Int.fract] at hpos; linarith
      · linarith
    have : ⌊x - ε⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]
      have := Int.floor_le x; have := Int.lt_floor_add_one x
      rw [Int.fract] at h
      constructor <;> linarith
    rw [c, this]

/-- the upper mechanical words have the same factors as the lower ones -/
theorem ufactorSet_eq {α : ℝ} (hα : Irrational α) (ρ : ℝ) (n : ℕ) :
    ufactorSet α ρ n = Fn α n := by
  ext w
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨δ, hδ, hgap⟩ := exists_gap ((range (i + n + 2)).image
      (fun j : ℕ => Int.fract ((j : ℝ) * α + ρ))) 0
    set ε := min δ 1 / 2
    have hε : 0 < ε := by positivity
    have hεδ : ε < δ := by simp only [ε]; linarith [min_le_left δ 1]
    have hε1 : ε < 1 := by simp only [ε]; linarith [min_le_right δ 1]
    have key : ∀ j : ℕ, j < i + n + 2 →
        ⌈(j : ℝ) * α + ρ⌉ = ⌊(j : ℝ) * α + ρ - ε⌋ + 1 := by
      intro j hj
      apply ceil_eq_floor_sub hε hεδ hε1
      rcases hgap _ (mem_image.2 ⟨j, mem_range.2 hj, rfl⟩) with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    rw [← factorSet_intercept hα (ρ - ε)]
    refine ⟨i, ?_⟩
    ext k
    simp only [PiLp.toLp_apply]
    congr 1
    have hk := k.isLt
    have e1 := key (i + k + 1) (by omega)
    have e2 := key (i + k) (by omega)
    push_cast at e1 e2
    unfold umech mech
    push_cast
    rw [e1, e2]
    ring_nf
  · intro hw
    -- a start `M` after which no `jα + ρ` is an integer
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ j : ℕ, M ≤ j → ∀ z : ℤ, (j : ℝ) * α + ρ ≠ z := by
      by_cases h : ∃ j0 : ℕ, ∃ z0 : ℤ, (j0 : ℝ) * α + ρ = z0
      · obtain ⟨j0, z0, h0⟩ := h
        refine ⟨j0 + 1, fun j hj z hz => ?_⟩
        apply hα
        refine ⟨((z : ℚ) - z0) / ((j : ℚ) - j0), ?_⟩
        have hne : (j : ℝ) - j0 ≠ 0 := by
          have : (j0 : ℝ) + 1 ≤ j := by exact_mod_cast hj
          linarith
        push_cast
        field_simp
        linarith
      · push Not at h
        exact ⟨0, fun j _ z => h j z⟩
    rw [← factorSet_intercept hα (ρ + M * α)] at hw
    obtain ⟨i, rfl⟩ := hw
    refine ⟨M + i, ?_⟩
    ext k
    simp only [PiLp.toLp_apply]
    congr 1
    have ce : ∀ j : ℕ, M ≤ j → ⌈(j : ℝ) * α + ρ⌉ = ⌊(j : ℝ) * α + ρ⌋ + 1 := by
      intro j hj
      rw [Int.ceil_eq_iff]; push_cast
      refine ⟨lt_of_le_of_ne (by linarith [Int.floor_le ((j : ℝ) * α + ρ)]) ?_,
        by linarith [Int.lt_floor_add_one ((j : ℝ) * α + ρ)]⟩
      intro h; exact hM j hj ⌊(j : ℝ) * α + ρ⌋ (by linarith)
    have e1 := ce (M + i + k + 1) (by omega)
    have e2 := ce (M + i + k) (by omega)
    push_cast at e1 e2
    unfold umech mech
    push_cast
    rw [e1, e2]
    ring_nf

end

end OB

#print axioms OB.obryant_conjecture
#print axioms OB.factorSet_intercept
#print axioms OB.ufactorSet_eq
