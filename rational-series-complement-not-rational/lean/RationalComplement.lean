/-
  A language with an ℕ-rational commutative characteristic series whose complement's
  commutative characteristic series is not ℕ-rational.

  Answers the first question of Section 9 of A. Carpi, F. D'Alessandro, O. H. Ibarra,
  I. McQuillan, "Relationships between bounded languages, counter machines, finite-index
  grammars, ambiguity, and commutative regularity", Theoret. Comput. Sci. 862 (2021)
  97-118 (arXiv 2212.03359), and gives series of the kind asked for in Section 7 of
  A. Carpi, F. D'Alessandro, IJFCS 32 (2021).

  Alphabet: Bool (false = a, true = b).  Main results: `CRS.main`, `CRS.main_regular`, and
  the same over ℕ ∪ {∞}: `CRS.mainE`, `CRS.main_regularE` (via `CRS.cratE_iff`).
  AI-assisted proof (Claude).
-/
import Mathlib

open Matrix Finset Real

namespace CRS

/-! ## Powers of the Gaussian integer z = 1 + 2i -/

def ab : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n+1 => ((ab n).1 - 2 * (ab n).2, 2 * (ab n).1 + (ab n).2)

def a (n : ℕ) : ℤ := (ab n).1
def b (n : ℕ) : ℤ := (ab n).2

@[simp] lemma a_zero : a 0 = 1 := rfl
@[simp] lemma b_zero : b 0 = 0 := rfl
lemma a_succ (n : ℕ) : a (n+1) = a n - 2 * b n := rfl
lemma b_succ (n : ℕ) : b (n+1) = 2 * a n + b n := rfl

lemma norm_ab (n : ℕ) : a n ^ 2 + b n ^ 2 = 5 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [a_succ, b_succ]; linear_combination (5:ℤ) * ih

lemma ab_add (n p : ℕ) :
    a (n+p) = a n * a p - b n * b p ∧ b (n+p) = a n * b p + b n * a p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [← add_assoc, a_succ (n+p), b_succ (n+p), a_succ p, b_succ p, ih.1, ih.2]; constructor <;> ring

lemma ab_mod (n : ℕ) : ¬ (5:ℤ) ∣ a (n+1) ∧ (5:ℤ) ∣ b (n+1) - 2 * a (n+1) := by
  induction n with
  | zero => simp [a_succ, b_succ]
  | succ n ih =>
    rw [a_succ (n+1), b_succ (n+1)]
    obtain ⟨h1, h2⟩ := ih
    constructor <;> omega

lemma a_ne_zero (n : ℕ) : a n ≠ 0 := by
  cases n with
  | zero => simp
  | succ n => intro h; exact (ab_mod n).1 (by rw [h]; exact dvd_zero _)

lemma b_ne_zero (n : ℕ) (hn : 1 ≤ n) : b n ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h
  obtain ⟨h1, h2⟩ := ab_mod m
  rw [h] at h2
  omega

/-! ## Trigonometric form -/

noncomputable def s5 : ℝ := √5
noncomputable def θ : ℝ := arccos (1 / √5)

lemma s5_sq : s5 ^ 2 = 5 := by unfold s5; rw [sq_sqrt]; norm_num
lemma s5_pos : 0 < s5 := by unfold s5; positivity

lemma hc : s5 * cos θ = 1 := by
  unfold θ
  rw [cos_arccos]
  · unfold s5; field_simp
  · have : 0 ≤ 1 / √5 := by positivity
    linarith
  · rw [div_le_one (by positivity)]
    rw [show (1:ℝ) = √1 by simp]
    exact sqrt_le_sqrt (by norm_num)

lemma hs : s5 * sin θ = 2 := by
  have h0 : 0 ≤ sin θ := by unfold θ; rw [sin_arccos]; positivity
  have h1 : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
  have h2 := hc
  have h3 := s5_sq
  have h4 := s5_pos
  have h5 : (s5 * sin θ) ^ 2 = 4 := by
    have : (s5 * sin θ) ^ 2 + (s5 * cos θ) ^ 2 = 5 := by
      rw [mul_pow, mul_pow, ← mul_add, add_comm (sin θ ^ 2), cos_sq_add_sin_sq, mul_one, h3]
    rw [h2] at this; linarith
  have h6 : 0 ≤ s5 * sin θ := by positivity
  nlinarith [h5, h6]

lemma trig (n : ℕ) : (a n : ℝ) = s5 ^ n * cos (n * θ) ∧ (b n : ℝ) = s5 ^ n * sin (n * θ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [a_succ, b_succ]
    push_cast
    rw [ih.1, ih.2, add_mul, one_mul, cos_add, sin_add]
    have h1 := hc
    have h2 := hs
    constructor
    · linear_combination (-(s5 ^ n * cos (n * θ))) * h1 + (s5 ^ n * sin (n * θ)) * h2
    · linear_combination (-(s5 ^ n * sin (n * θ))) * h1 - (s5 ^ n * cos (n * θ)) * h2

lemma cos_ne_zero' (n : ℕ) : cos (n * θ) ≠ 0 := by
  intro h
  have := (trig n).1
  rw [h, mul_zero] at this
  exact a_ne_zero n (by exact_mod_cast this)

lemma irr : Irrational (θ / π) := by
  rintro ⟨q, hq⟩
  have hd : (0:ℝ) < q.den := by exact_mod_cast q.pos
  have hq' : (q.num : ℝ) / q.den = θ / π := by rw [← hq, Rat.cast_def]
  have hθ : ((2 * q.den : ℕ) : ℝ) * θ = ((2 * q.num : ℤ) : ℝ) * π := by
    have hp : π ≠ 0 := pi_ne_zero
    rw [div_eq_div_iff hd.ne' hp] at hq'
    push_cast; linarith
  have hs0 : sin (((2 * q.den : ℕ) : ℝ) * θ) = 0 := by rw [hθ]; exact sin_int_mul_pi _
  have := (trig (2 * q.den)).2
  rw [hs0, mul_zero] at this
  exact b_ne_zero (2 * q.den) (by have := q.pos; omega) (by exact_mod_cast this)

lemma exists_eta (n0 : ℕ) : ∃ η > 0, ∀ j < n0, η ≤ |cos (j * θ)| := by
  induction n0 with
  | zero => exact ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨η, hη, h⟩ := ih
    refine ⟨min η |cos (n * θ)|, lt_min hη (abs_pos.2 (cos_ne_zero' n)), fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact (min_le_left _ _).trans (h j hj)
    · exact min_le_right _ _

lemma density (ε : ℝ) (hε : 0 < ε) (n0 : ℕ) : ∃ n ≥ n0, cos (n * θ) ^ 2 < ε := by
  obtain ⟨η, hη, hηj⟩ := exists_eta n0
  set δ := min (min η ε) 1 with hδ
  have hδpos : 0 < δ := lt_min (lt_min hη hε) one_pos
  have hD : Dense (AddSubgroup.closure {θ, π} : Set ℝ) := dense_addSubgroupClosure_pair_iff.2 irr
  obtain ⟨z, hz, hz2⟩ := hD.exists_between (show π/2 - δ < π/2 + δ by linarith)
  obtain ⟨k, m, hkm⟩ := AddSubgroup.mem_closure_pair.1 hz
  have hcz : |cos z| < δ := by
    have := abs_cos_sub_cos_le z (π/2)
    rw [cos_pi_div_two, sub_zero] at this
    have : |z - π/2| < δ := by rw [abs_lt]; constructor <;> linarith [hz2.1, hz2.2]
    linarith
  have hck : |cos (k * θ)| < δ := by
    rw [← hkm, zsmul_eq_mul, zsmul_eq_mul, cos_add_int_mul_pi, abs_mul] at hcz
    have h1 : |(-1:ℝ) ^ m| = 1 := by simp
    rwa [h1, one_mul] at hcz
  have hcn : |cos ((k.natAbs : ℕ) * θ)| < δ := by
    rcases Int.natAbs_eq k with h | h
    · rw [h, Int.cast_natCast] at hck; exact hck
    · rw [h, Int.cast_neg, Int.cast_natCast, neg_mul, cos_neg] at hck; exact hck
  refine ⟨k.natAbs, ?_, ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have := hηj _ hlt
    have : δ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  · have h1 : δ ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : δ ≤ 1 := min_le_right _ _
    have h3 : cos ((k.natAbs : ℕ) * θ) ^ 2 = |cos ((k.natAbs : ℕ) * θ)| ^ 2 := (sq_abs _).symm
    rw [h3]
    have h4 := abs_nonneg (cos ((k.natAbs : ℕ) * θ))
    nlinarith

/-- The key contradiction: `a n ^ 2` cannot satisfy a shifted upper bound. -/
theorem no_shift_bound (p : ℕ) (hp : 1 ≤ p) (K n0 : ℕ)
    (h : ∀ n ≥ n0, a (n+p) ^ 2 ≤ K * a n ^ 2) : False := by
  set A := a p
  set B := b p
  have hB : B ≠ 0 := b_ne_zero p hp
  set C : ℤ := 2 * K + 2 * A ^ 2 + 1 with hC
  have hCpos : (0:ℝ) < C := by rw [hC]; push_cast; positivity
  obtain ⟨n, hn, hcos⟩ := density (1 / C) (by positivity) n0
  have key : (5:ℤ) ^ n ≤ C * a n ^ 2 := by
    have h1 := h n hn
    rw [(ab_add n p).1] at h1
    have h2 := norm_ab n
    have hB2 : 1 ≤ B ^ 2 := by
      have : 0 < B ^ 2 := by positivity
      omega
    have h3 : (b n * B) ^ 2 ≤ 2 * (a n * A) ^ 2 + 2 * (a n * A - b n * B) ^ 2 := by
      nlinarith [sq_nonneg (a n * A + (a n * A - b n * B))]
    have h4 : b n ^ 2 ≤ (b n * B) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (b n)]
    rw [hC]
    nlinarith
  have hreal : ((5:ℤ) ^ n : ℝ) ≤ (C : ℝ) * (a n : ℝ) ^ 2 := by exact_mod_cast key
  rw [(trig n).1, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, s5_sq] at hreal
  push_cast at hreal
  have h5 : (0:ℝ) < 5 ^ n := by positivity
  have : (C:ℝ) * cos (n * θ) ^ 2 < 1 := by
    rw [lt_div_iff₀ hCpos] at hcos; linarith
  nlinarith

/-! ## Nonnegative integer matrices: eventual shifted domination -/

lemma mul_le {ι : Type*} [Fintype ι] (A B C : Matrix ι ι ℕ) (K : ℕ)
    (h : ∀ i j, B i j ≤ K * C i j) (i j : ι) : (A * B) i j ≤ K * (A * C) i j := by
  simp only [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  calc A i k * B k j ≤ A i k * (K * C k j) := Nat.mul_le_mul_left _ (h k j)
    _ = K * (A i k * C k j) := by ring

lemma dot_le {ι : Type*} [Fintype ι] (u v : ι → ℕ) (A C : Matrix ι ι ℕ) (K : ℕ)
    (h : ∀ i j, A i j ≤ K * C i j) : u ⬝ᵥ (A *ᵥ v) ≤ K * (u ⬝ᵥ (C *ᵥ v)) := by
  simp only [dotProduct, mulVec]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc u i * ∑ j, A i j * v j ≤ u i * ∑ j, K * C i j * v j :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (h i j))
    _ = K * (u i * ∑ j, C i j * v j) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

lemma shift_bound_of {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℕ) (u v : ι → ℕ) (n0 n1 : ℕ)
    (hlt : n0 < n1) (hsupp : ∀ i j, ((N ^ n0) i j = 0 ↔ (N ^ n1) i j = 0)) :
    ∃ p K, 1 ≤ p ∧ ∀ m ≥ n0, u ⬝ᵥ (N ^ (m + p) *ᵥ v) ≤ K * (u ⬝ᵥ (N ^ m *ᵥ v)) := by
  classical
  set K := ∑ i, ∑ j, (N ^ n1) i j
  have hK : ∀ i j, (N ^ n1) i j ≤ K * (N ^ n0) i j := by
    intro i j
    by_cases h0 : (N ^ n0) i j = 0
    · rw [(hsupp i j).1 h0]; exact Nat.zero_le _
    · have h1 : (N ^ n1) i j ≤ K :=
        (Finset.single_le_sum (f := fun j => (N ^ n1) i j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, (N ^ n1) i j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i))
      calc (N ^ n1) i j ≤ K := h1
        _ ≤ K * (N ^ n0) i j := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0)
  refine ⟨n1 - n0, K, by omega, fun m hm => ?_⟩
  apply dot_le
  intro i j
  have e1 : N ^ (m + (n1 - n0)) = N ^ (m - n0) * N ^ n1 := by
    rw [← pow_add]; congr 1; omega
  have e2 : N ^ m = N ^ (m - n0) * N ^ n0 := by
    rw [← pow_add]; congr 1; omega
  rw [e1, e2]
  exact mul_le _ _ _ K hK i j

theorem shift_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℕ) (u v : ι → ℕ) :
    ∃ n0 p K, 1 ≤ p ∧ ∀ m ≥ n0, u ⬝ᵥ (N ^ (m + p) *ᵥ v) ≤ K * (u ⬝ᵥ (N ^ m *ᵥ v)) := by
  let f : ℕ → (ι → ι → Bool) := fun n i j => decide ((N ^ n) i j = 0)
  obtain ⟨x, y, hxy, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hs : ∀ i j, ((N ^ x) i j = 0 ↔ (N ^ y) i j = 0) := by
    intro i j
    have := congrFun (congrFun hf i) j
    simpa [f] using this
  rcases lt_or_gt_of_ne hxy with h | h
  · obtain ⟨p, K, hp, hb⟩ := shift_bound_of N u v x y h hs
    exact ⟨x, p, K, hp, hb⟩
  · obtain ⟨p, K, hp, hb⟩ := shift_bound_of N u v y x h (fun i j => (hs i j).symm)
    exact ⟨y, p, K, hp, hb⟩

/-- The sequence `2 a_n²` is not of the form `u N^n v` with nonnegative integer data
(on `n ≥ 1`). -/
theorem not_rat_seq {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℕ) (u v : ι → ℕ)
    (h : ∀ n ≥ 1, ((u ⬝ᵥ (N ^ n *ᵥ v) : ℕ) : ℤ) = 2 * a n ^ 2) : False := by
  obtain ⟨n0, p, K, hp, hb⟩ := shift_bound N u v
  apply no_shift_bound p hp K (max n0 1)
  intro n hn
  have h1 := hb n (le_of_max_le_left hn)
  have h2 : ((u ⬝ᵥ (N ^ (n + p) *ᵥ v) : ℕ) : ℤ) ≤ K * ((u ⬝ᵥ (N ^ n *ᵥ v) : ℕ) : ℤ) := by
    exact_mod_cast h1
  rw [h (n + p) (by omega), h n (le_of_max_le_right hn)] at h2
  linarith

end CRS

namespace CRS
open Matrix Finset

/-! ## The matrix `G` and the sequence `16^n - 2 a_n^2` -/

def G : Matrix (Fin 9) (Fin 9) ℕ :=
  !![0,4,1,0,1,0,0,1,7; 0,16,0,0,0,0,0,0,0; 0,0,16,36,0,0,0,0,0; 0,0,0,13,0,0,0,0,0;
     0,0,0,0,5,0,0,0,0; 0,0,0,0,0,3,4,6,0; 0,0,0,0,0,0,3,4,6; 0,0,0,0,0,6,0,3,4;
     0,0,0,0,0,4,6,0,3]

def y : Fin 9 → ℕ := ![1,1,0,1,1,3,0,2,1]

lemma r_succ (n : ℕ) : G ^ (n+1) *ᵥ y = G *ᵥ (G ^ n *ᵥ y) := by
  rw [pow_succ', ← mulVec_mulVec]

lemma coords (n : ℕ) :
    ((G ^ n *ᵥ y) 1 : ℤ) = 16 ^ n ∧ ((G ^ n *ᵥ y) 2 : ℤ) = 12 * (16 ^ n - 13 ^ n) ∧
    ((G ^ n *ᵥ y) 3 : ℤ) = 13 ^ n ∧ ((G ^ n *ᵥ y) 4 : ℤ) = 5 ^ n ∧
    2 * ((G ^ n *ᵥ y) 5 : ℤ) = 3 * 13 ^ n + 2 * 5 ^ n + (a n ^ 2 - b n ^ 2) - 2 * a n * b n ∧
    2 * ((G ^ n *ᵥ y) 6 : ℤ) = 3 * 13 ^ n - 2 * 5 ^ n - (a n ^ 2 - b n ^ 2) - 2 * a n * b n ∧
    2 * ((G ^ n *ᵥ y) 7 : ℤ) = 3 * 13 ^ n + 2 * 5 ^ n - (a n ^ 2 - b n ^ 2) + 2 * a n * b n ∧
    2 * ((G ^ n *ᵥ y) 8 : ℤ) = 3 * 13 ^ n - 2 * 5 ^ n + (a n ^ 2 - b n ^ 2) + 2 * a n * b n := by
  induction n with
  | zero => simp [y]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    rw [r_succ]
    generalize G ^ n *ᵥ y = r at *
    simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, G]
    simp
    push_cast
    rw [a_succ, b_succ]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h1]; ring
    · rw [h2, h3]; ring
    · rw [h3]; ring
    · rw [h4]; ring
    · linear_combination 3 * h5 + 4 * h6 + 6 * h7
    · linear_combination 3 * h6 + 4 * h7 + 6 * h8
    · linear_combination 6 * h5 + 3 * h7 + 4 * h8
    · linear_combination 4 * h5 + 6 * h6 + 3 * h8

lemma r0_formula (n : ℕ) :
    ((G ^ (n+1) *ᵥ y) 0 : ℤ) = 16 ^ (n+1) - 2 * a (n+1) ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := coords n
  rw [r_succ]
  generalize G ^ n *ᵥ y = r at *
  simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, G]
  simp
  push_cast
  rw [a_succ]
  have hn := norm_ab n
  have : 2 * (4 * (r 1 : ℤ) + (r 2 : ℤ) + (r 4 : ℤ)
      + (r 7 : ℤ) + 7 * (r 8 : ℤ))
      = 2 * (16 ^ (n+1) - 2 * (a n - 2 * b n) ^ 2) := by
    linear_combination 8 * h1 + 2 * h2 + 2 * h4 + h7 + 7 * h8 + 10 * hn
  linarith

def h (n : ℕ) : ℕ := if n = 0 then 0 else 2 * (a n).natAbs ^ 2

lemma h_cast (n : ℕ) (hn : 1 ≤ n) : (h n : ℤ) = 2 * a n ^ 2 := by
  simp [h, show n ≠ 0 by omega, Int.natCast_natAbs, sq_abs]

lemma r0_add_h (n : ℕ) : (G ^ n *ᵥ y) 0 + h n = 16 ^ n := by
  cases n with
  | zero => simp [h, y]
  | succ n =>
    have h1 := r0_formula n
    have h2 := h_cast (n+1) (by omega)
    have : ((G ^ (n+1) *ᵥ y) 0 : ℤ) + (h (n+1) : ℤ) = 16 ^ (n+1) := by rw [h1, h2]; ring
    exact_mod_cast this

end CRS

namespace CRS
open Matrix Finset

/-! ## Words, Parikh vectors and commutative characteristic series -/

/-- Parikh vector: (number of `false` = letter a, number of `true` = letter b). -/
def parikh (w : List Bool) : ℕ × ℕ := (w.count false, w.count true)

lemma length_eq_count (w : List Bool) : w.length = w.count false + w.count true := by
  induction w with
  | nil => rfl
  | cons c w ih => cases c <;> simp [List.count_cons] <;> omega

/-- All words of length `n`. -/
def allWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (allWords n).image (List.cons false) ∪ (allWords n).image (List.cons true)

lemma mem_allWords : ∀ {n : ℕ} {w : List Bool}, w ∈ allWords n ↔ w.length = n
  | 0, w => by cases w <;> simp [allWords]
  | n+1, w => by
    cases w with
    | nil => simp [allWords]
    | cons c w => cases c <;> simp [allWords, mem_allWords]

lemma card_allWords : ∀ n, (allWords n).card = 2 ^ n
  | 0 => rfl
  | n+1 => by
    rw [allWords, card_union_of_disjoint, card_image_of_injective _ (List.cons_injective),
      card_image_of_injective _ (List.cons_injective), card_allWords n]
    · ring
    · rw [Finset.disjoint_left]; intro w h1 h2
      simp at h1 h2
      obtain ⟨x, -, rfl⟩ := h1
      obtain ⟨z, -, hz⟩ := h2
      simp at hz

/-- Words with Parikh vector `p`. -/
def classWords (p : ℕ × ℕ) : Finset (List Bool) :=
  (allWords (p.1 + p.2)).filter (fun w => parikh w = p)

lemma mem_classWords {p : ℕ × ℕ} {w : List Bool} : w ∈ classWords p ↔ parikh w = p := by
  simp only [classWords, mem_filter, mem_allWords, and_iff_right_iff_imp]
  rintro rfl; exact length_eq_count w

/-- The commutative characteristic series of a language: the coefficient of the
commutative monomial `a^p.1 b^p.2` is the number of words of `L` with Parikh vector `p`. -/
noncomputable def charSeries (L : Set (List Bool)) (p : ℕ × ℕ) : ℕ := by
  classical exact ((classWords p).filter (· ∈ L)).card

/-- Weight of a word in a weighted automaton with nonnegative integer weights. -/
def wt {ι : Type} [Fintype ι] [DecidableEq ι] (u v : ι → ℕ) (μ : Bool → Matrix ι ι ℕ)
    (w : List Bool) : ℕ :=
  u ⬝ᵥ ((w.map μ).prod *ᵥ v)

/-- A commutative series with coefficients in ℕ is rational if it is the commutative image of an
ℕ-weighted finite automaton, i.e. of an ℕ-rational series in noncommuting variables. -/
def CRat (S : ℕ × ℕ → ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (u v : ι → ℕ) (μ : Bool → Matrix ι ι ℕ),
    ∀ p, S p = ∑ w ∈ classWords p, wt u v μ w

/-! ### Closure under sums -/

theorem CRat.add {S T : ℕ × ℕ → ℕ} (hS : CRat S) (hT : CRat T) : CRat (S + T) := by
  obtain ⟨ι, _, _, u, v, μ, h⟩ := hS
  obtain ⟨κ, _, _, u', v', μ', h'⟩ := hT
  refine ⟨ι ⊕ κ, inferInstance, inferInstance, Sum.elim u u', Sum.elim v v',
    fun c => fromBlocks (μ c) 0 0 (μ' c), fun p => ?_⟩
  have hprod : ∀ w : List Bool, (w.map fun c => fromBlocks (μ c) 0 0 (μ' c)).prod
      = fromBlocks (w.map μ).prod 0 0 (w.map μ').prod := by
    intro w
    induction w with
    | nil => simp [fromBlocks_one]
    | cons c w ih => simp [ih, fromBlocks_multiply]
  have hwt : ∀ w, wt (Sum.elim u u') (Sum.elim v v') (fun c => fromBlocks (μ c) 0 0 (μ' c)) w
      = wt u v μ w + wt u' v' μ' w := by
    intro w
    simp only [wt, hprod, fromBlocks_mulVec]
    rw [show (Sum.elim v v' ∘ Sum.inl) = v from rfl, show (Sum.elim v v' ∘ Sum.inr) = v' from rfl]
    simp [sumElim_dotProduct_sumElim]
  simp only [Pi.add_apply, h, h', hwt, Finset.sum_add_distrib]

/-! ### Deterministic automata -/

theorem dfa_weight {σ : Type} [Fintype σ] [DecidableEq σ] (δ : σ → Bool → σ) (s0 : σ)
    (F : σ → Prop) [DecidablePred F] (w : List Bool) :
    wt (Pi.single s0 1) (fun t => if F t then 1 else 0)
      (fun c => Matrix.of fun s t => if δ s c = t then 1 else 0) w
      = if F (w.foldl δ s0) then 1 else 0 := by
  have hP : ∀ (w : List Bool) (s t : σ),
      (w.map (fun c => (Matrix.of fun s t => if δ s c = t then 1 else 0 : Matrix σ σ ℕ))).prod s t
        = if w.foldl δ s = t then 1 else 0 := by
    intro w
    induction w with
    | nil => intro s t; by_cases hst : s = t <;> simp [hst, Matrix.one_apply]
    | cons c w ih =>
      intro s t
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, ih, Matrix.of_apply,
        List.foldl_cons]
      rw [Finset.sum_eq_single (δ s c)]
      · by_cases hh : List.foldl δ (δ s c) w = t <;> simp [hh]
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
  simp only [wt, dotProduct, mulVec, hP, Pi.single_apply]
  rw [Finset.sum_eq_single s0]
  · simp only [ite_true, one_mul]
    rw [Finset.sum_eq_single (w.foldl δ s0)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

end CRS

namespace CRS
open Matrix Finset

/-! ## The regular language `J = enc({0,1}^{4k})`, `enc 0 = ab`, `enc 1 = ba` -/

def enc (bits : List Bool) : List Bool := bits.flatMap (fun c => [c, !c])

@[simp] lemma enc_nil : enc [] = [] := rfl
@[simp] lemma enc_cons (c : Bool) (bits : List Bool) : enc (c :: bits) = c :: (!c) :: enc bits := by
  simp [enc]

lemma enc_inj : Function.Injective enc := by
  intro x
  induction x with
  | nil => intro z hz; cases z with
    | nil => rfl
    | cons c z => simp at hz
  | cons c x ih => intro z hz; cases z with
    | nil => simp at hz
    | cons d z =>
      simp only [enc_cons, List.cons.injEq] at hz
      rw [hz.1, ih hz.2.2]

lemma parikh_enc (bits : List Bool) : parikh (enc bits) = (bits.length, bits.length) := by
  induction bits with
  | nil => rfl
  | cons c bits ih =>
    simp only [parikh, Prod.mk.injEq] at ih
    cases c <;> simp [parikh, List.count_cons, ih]

abbrev St := Option (Fin 4 × Option Bool)

def δJ : St → Bool → St
  | none, _ => none
  | some (i, none), x => some (i, some x)
  | some (i, some x), z => if x = z then none else some (i + 1, none)

lemma foldl_none (w : List Bool) : w.foldl δJ none = none := by
  induction w with
  | nil => rfl
  | cons c w ih => simpa [δJ] using ih

lemma fin4_succ : ∀ i : Fin 4, ((i + 1 : Fin 4) : ℕ) = ((i : ℕ) + 1) % 4 := by decide

theorem run_iff : ∀ (w : List Bool) (i : Fin 4),
    w.foldl δJ (some (i, none)) = some (0, none) ↔
      ∃ bits, w = enc bits ∧ ((i : ℕ) + bits.length) % 4 = 0
  | [], i => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq, and_true]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl⟩
    · rintro ⟨bits, hb, hm⟩
      cases bits with
      | nil => ext; simp at hm; omega
      | cons c bs => simp at hb
  | [x], i => by
    simp only [List.foldl_cons, List.foldl_nil, δJ]
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_iff]
    rintro ⟨bits, hb, -⟩
    cases bits with
    | nil => simp at hb
    | cons c bs => simp at hb
  | x :: z :: w, i => by
    simp only [List.foldl_cons, δJ]
    by_cases hxz : x = z
    · simp only [hxz, ite_true, foldl_none, reduceCtorEq, false_iff]
      rintro ⟨bits, hb, -⟩
      cases bits with
      | nil => simp at hb
      | cons c bs =>
        simp only [enc_cons, List.cons.injEq] at hb
        obtain ⟨h1, h2, -⟩ := hb
        rw [h1] at h2; cases c <;> simp at h2
    · simp only [hxz, ite_false]
      rw [run_iff w (i + 1), fin4_succ]
      constructor
      · rintro ⟨bits, rfl, hm⟩
        refine ⟨x :: bits, ?_, ?_⟩
        · cases x <;> cases z <;> simp_all
        · simp only [List.length_cons]; omega
      · rintro ⟨bits, hb, hm⟩
        cases bits with
        | nil => simp at hb
        | cons c bs =>
          simp only [enc_cons, List.cons.injEq] at hb
          refine ⟨bs, hb.2.2, ?_⟩
          simp only [List.length_cons] at hm; omega

/-- The language `J`, defined by the deterministic automaton `δJ`. -/
def J : Set (List Bool) := {w | w.foldl δJ (some (0, none)) = some (0, none)}

instance : DecidablePred (· ∈ J) := fun w =>
  inferInstanceAs (Decidable (w.foldl δJ (some (0, none)) = some (0, none)))

lemma mem_J (w : List Bool) : w ∈ J ↔ ∃ bits, w = enc bits ∧ bits.length % 4 = 0 := by
  have := run_iff w 0
  simp only [Fin.val_zero, zero_add] at this
  exact this

lemma J_class (p : ℕ × ℕ) :
    (classWords p).filter (· ∈ J) =
      if p.1 = p.2 ∧ p.1 % 4 = 0 then (allWords p.1).image enc else ∅ := by
  ext w
  simp only [mem_filter, mem_classWords, mem_J]
  split_ifs with hp
  · simp only [mem_image, mem_allWords]
    constructor
    · rintro ⟨hw, bits, rfl, -⟩
      refine ⟨bits, ?_, rfl⟩
      rw [parikh_enc] at hw; rw [← hw]
    · rintro ⟨bits, hb, rfl⟩
      refine ⟨?_, bits, rfl, by omega⟩
      rw [parikh_enc, hb]; ext <;> simp [hp.1]
  · simp only [Finset.notMem_empty, iff_false, not_and]
    rintro hw ⟨bits, rfl, hm⟩
    rw [parikh_enc] at hw
    apply hp; rw [← hw]; exact ⟨rfl, hm⟩

lemma J_class_card (p : ℕ × ℕ) :
    ((classWords p).filter (· ∈ J)).card =
      if p.1 = p.2 ∧ p.1 % 4 = 0 then 2 ^ p.1 else 0 := by
  rw [J_class]
  split_ifs
  · rw [card_image_of_injective _ enc_inj, card_allWords]
  · rfl

/-! ## The second automaton: weight `x G^n y` on `(ab)^{4n}`, zero elsewhere -/

def alt : Bool → ℕ → List Bool
  | _, 0 => []
  | q, n+1 => q :: alt (!q) n

lemma length_alt : ∀ q n, (alt q n).length = n
  | _, 0 => rfl
  | q, n+1 => by simp [alt, length_alt]

lemma parikh_alt (q : Bool) : ∀ k, parikh (alt q (2 * k)) = (k, k)
  | 0 => rfl
  | k+1 => by
    have := parikh_alt q k
    simp only [parikh, Prod.mk.injEq] at this
    rw [show 2 * (k+1) = 2 * k + 1 + 1 by ring]
    cases q <;> simp [alt, parikh, this]

def par (j : Fin 8) : Bool := decide ((j : ℕ) % 2 = 1)

def μ2 (c : Bool) : Matrix (Fin 8 × Fin 9) (Fin 8 × Fin 9) ℕ := Matrix.of fun js jt =>
  if c = par js.1 ∧ jt.1 = js.1 + 1 then
    (if js.1 = 7 then G js.2 jt.2 else if js.2 = jt.2 then 1 else 0) else 0

def v2 : Fin 8 × Fin 9 → ℕ := fun jt => if jt.1 = 0 then y jt.2 else 0

end CRS

namespace CRS
open Matrix Finset

lemma par_succ : ∀ j : Fin 8, par (j + 1) = !par j := by decide
lemma fin8_succ : ∀ j : Fin 8, j ≠ 7 → ((j + 1 : Fin 8) : ℕ) = (j : ℕ) + 1 := by decide
lemma par_zero : par 0 = false := rfl
lemma par_seven : par 7 = true := rfl

lemma alt_cons_iff (c : Bool) (w : List Bool) (q : Bool) :
    c :: w = alt q (w.length + 1) ↔ c = q ∧ w = alt (!q) w.length := by
  simp [alt]

lemma seven_succ : (7 : Fin 8) + 1 = 0 := by decide

lemma mu2_mulVec (c : Bool) (r : Fin 8 × Fin 9 → ℕ) (j : Fin 8) (s : Fin 9) :
    (μ2 c *ᵥ r) (j, s) =
      if c = par j then (if j = 7 then (G *ᵥ fun t => r (0, t)) s else r (j + 1, s)) else 0 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, μ2, Matrix.of_apply]
  by_cases hc : c = par j
  · simp only [hc, true_and, ite_mul, zero_mul, if_true]
    rw [Finset.sum_eq_single (j + 1)]
    · by_cases h7 : j = 7
      · subst h7; simp [seven_succ]
      · simp only [h7, if_false, if_true]
        rw [Finset.sum_eq_single s]
        · simp
        · intro t _ ht; simp [Ne.symm ht]
        · intro h; exact absurd (Finset.mem_univ _) h
    · intro j' _ hj'; simp [hj']
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hc]

theorem col (w : List Bool) : ∀ (j : Fin 8) (s : Fin 9),
    ((w.map μ2).prod *ᵥ v2) (j, s) =
      if w = alt (par j) w.length ∧ ((j : ℕ) + w.length) % 8 = 0 then
        (G ^ (((j : ℕ) + w.length) / 8) *ᵥ y) s else 0 := by
  induction w with
  | nil =>
    intro j s
    simp only [List.map_nil, List.prod_nil, one_mulVec, v2, List.length_nil, add_zero]
    by_cases hj : j = 0
    · subst hj; simp [alt]
    · have : (j : ℕ) % 8 ≠ 0 := by
        have := j.isLt; have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h); omega
      simp [hj, this]
  | cons c w ih =>
    intro j s
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec]
    generalize (w.map μ2).prod *ᵥ v2 = r at ih
    rw [mu2_mulVec]
    simp only [List.length_cons, alt_cons_iff]
    by_cases hc : c = par j
    · simp only [hc, true_and, if_true]
      by_cases h7 : j = 7
      · subst h7
        simp only [if_true]
        have e : (fun t => r (0, t)) = fun t =>
            if w = alt false w.length ∧ w.length % 8 = 0 then
              (G ^ (w.length / 8) *ᵥ y) t else 0 := by
          funext t; rw [ih]; simp [par_zero]
        rw [e, par_seven]
        simp only [Bool.not_true]
        have hm : ((7 : Fin 8) : ℕ) = 7 := rfl
        rw [hm]
        by_cases hw : w = alt false w.length ∧ w.length % 8 = 0
        · rw [if_pos ⟨hw.1, by omega⟩]
          simp only [if_pos hw]
          rw [show (7 + (w.length + 1)) / 8 = w.length / 8 + 1 by omega, r_succ]
        · rw [if_neg (fun h => hw ⟨h.1, by omega⟩)]
          simp only [if_neg hw]
          simp [mulVec, dotProduct]
      · simp only [h7, if_false]
        rw [ih, fin8_succ j h7, par_succ]
        by_cases hw : w = alt (!par j) w.length ∧ ((j : ℕ) + 1 + w.length) % 8 = 0
        · rw [if_pos hw, if_pos ⟨hw.1, by omega⟩]; congr 3; omega
        · rw [if_neg hw, if_neg]; rintro ⟨h1, h2⟩; exact hw ⟨h1, by omega⟩
    · simp [hc]

def u2 : Fin 8 × Fin 9 → ℕ := Pi.single ((0 : Fin 8), (0 : Fin 9)) 1

lemma wt2 (w : List Bool) :
    wt u2 v2 μ2 w = if w = alt false w.length ∧ w.length % 8 = 0 then
      (G ^ (w.length / 8) *ᵥ y) 0 else 0 := by
  have : wt u2 v2 μ2 w = ((w.map μ2).prod *ᵥ v2) ((0 : Fin 8), (0 : Fin 9)) := by
    simp [wt, u2]
  rw [this, col]
  simp [par_zero]

lemma A2_class (p : ℕ × ℕ) :
    ∑ w ∈ classWords p, wt u2 v2 μ2 w =
      if p.1 = p.2 ∧ p.1 % 4 = 0 then (G ^ (p.1 / 4) *ᵥ y) 0 else 0 := by
  have hlen : ∀ w ∈ classWords p, w.length = p.1 + p.2 := by
    intro w hw; rw [mem_classWords] at hw; rw [length_eq_count]; rw [← hw]; rfl
  rw [Finset.sum_congr rfl (fun w hw => by rw [wt2, hlen w hw, ite_and])]
  rw [Finset.sum_ite_eq']
  by_cases hp : p.1 = p.2 ∧ p.1 % 4 = 0
  · have hm : alt false (p.1 + p.2) ∈ classWords p := by
      rw [mem_classWords, show p.1 + p.2 = 2 * p.1 by omega, parikh_alt]
      ext <;> simp [hp.1]
    rw [if_pos hm, if_pos (by omega), if_pos hp, show (p.1 + p.2) / 8 = p.1 / 4 by omega]
  · rw [if_neg hp]
    split_ifs with hm h8
    · exfalso
      rw [mem_classWords, show p.1 + p.2 = 2 * ((p.1 + p.2) / 2) by omega, parikh_alt] at hm
      apply hp
      have e1 := congrArg Prod.fst hm
      have e2 := congrArg Prod.snd hm
      simp only at e1 e2
      omega
    · rfl
    · rfl

/-! ## The counterexample -/

lemma two_five_le (n : ℕ) (hn : 1 ≤ n) : 2 * 5 ^ n ≤ 16 ^ n := by
  calc 2 * 5 ^ n ≤ 2 ^ n * 8 ^ n :=
        Nat.mul_le_mul (Nat.le_self_pow (by omega) 2) (Nat.pow_le_pow_left (by norm_num) n)
    _ = 16 ^ n := by rw [← mul_pow]; norm_num

lemma h_le (n : ℕ) : h n ≤ 16 ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h]
  · have h1 : (h n : ℤ) ≤ 2 * 5 ^ n := by
      rw [h_cast n hn, ← norm_ab n]; nlinarith [sq_nonneg (b n)]
    have h2 : ((2 * 5 ^ n : ℕ) : ℤ) ≤ ((16 ^ n : ℕ) : ℤ) := by exact_mod_cast two_five_le n hn
    push_cast at h2
    exact_mod_cast h1.trans h2

lemma exists_T : ∃ T : ℕ → Finset (List Bool), ∀ n,
    T n ⊆ (allWords (4 * n)).image enc ∧ (T n).card = h n := by
  have : ∀ n, ∃ t ⊆ (allWords (4 * n)).image enc, t.card = h n := by
    intro n
    apply Finset.exists_subset_card_eq
    rw [card_image_of_injective _ enc_inj, card_allWords, pow_mul]
    exact h_le n
  choose T hT1 hT2 using this
  exact ⟨T, fun n => ⟨hT1 n, hT2 n⟩⟩

/-- Words of length `m`, split into Parikh classes. -/
lemma sum_allWords (m : ℕ) (f : List Bool → ℕ) :
    ∑ w ∈ allWords m, f w = ∑ j ∈ range (m + 1), ∑ w ∈ classWords (j, m - j), f w := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => w.count false) (t := range (m + 1))]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext w
    simp only [mem_filter, mem_allWords, mem_classWords, parikh, Prod.mk.injEq]
    have := length_eq_count w
    constructor
    · rintro ⟨h1, h2⟩; omega
    · rintro ⟨h1, h2⟩; omega
  · intro w hw
    rw [mem_allWords] at hw
    have := length_eq_count w
    rw [mem_range]; omega

lemma sum_wt_allWords {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℕ)
    (μ : Bool → Matrix ι ι ℕ) : ∀ (m : ℕ) (u : ι → ℕ),
    ∑ w ∈ allWords m, wt u v μ w = u ⬝ᵥ ((μ false + μ true) ^ m *ᵥ v)
  | 0, u => by simp [allWords, wt]
  | m+1, u => by
    rw [allWords, Finset.sum_union, Finset.sum_image (fun _ _ _ _ h => List.cons_injective h),
      Finset.sum_image (fun _ _ _ _ h => List.cons_injective h)]
    · have e : ∀ c w, wt u v μ (c :: w) = wt (u ᵥ* μ c) v μ w := by
        intro c w
        simp only [wt, List.map_cons, List.prod_cons, ← mulVec_mulVec, dotProduct_mulVec]
      simp only [e, sum_wt_allWords v μ m]
      rw [← add_dotProduct, ← vecMul_add, ← dotProduct_mulVec, mulVec_mulVec, ← pow_succ']
    · rw [Finset.disjoint_left]; intro w h1 h2
      simp at h1 h2
      obtain ⟨x, -, rfl⟩ := h1
      obtain ⟨z, -, hz⟩ := h2
      simp at hz

end CRS

namespace CRS
open Matrix Finset

/-- **Main theorem.** There is a language `L ⊆ {a,b}*` whose commutative characteristic series
is ℕ-rational while the commutative characteristic series of its complement is not. -/
theorem main : ∃ L : Set (List Bool), CRat (charSeries L) ∧ ¬ CRat (charSeries Lᶜ) := by
  classical
  obtain ⟨T, hT⟩ := exists_T
  set K : Set (List Bool) := {w | ∃ n, w ∈ T n} with hK
  have hTpar : ∀ n w, w ∈ T n → parikh w = (4 * n, 4 * n) := by
    intro n w hw
    obtain ⟨bits, hb, rfl⟩ := mem_image.1 ((hT n).1 hw)
    rw [parikh_enc, mem_allWords.1 hb]
  have hKclass : ∀ p, charSeries K p = if p.1 = p.2 ∧ p.1 % 4 = 0 then h (p.1 / 4) else 0 := by
    intro p
    have hf : (classWords p).filter (· ∈ K) =
        if p.1 = p.2 ∧ p.1 % 4 = 0 then T (p.1 / 4) else ∅ := by
      ext w
      simp only [mem_filter, mem_classWords, hK, Set.mem_setOf_eq]
      split_ifs with hp
      · constructor
        · rintro ⟨hw, n, hn⟩
          have := hTpar n w hn
          rw [hw] at this
          have e : p.1 / 4 = n := by
            have := congrArg Prod.fst this; simp only at this; omega
          rw [e]; exact hn
        · intro hw
          refine ⟨?_, _, hw⟩
          rw [hTpar _ w hw]; ext <;> simp <;> omega
      · simp only [Finset.notMem_empty, iff_false, not_and, not_exists]
        intro hw n hn
        have := hTpar n w hn
        rw [hw] at this
        apply hp
        have e1 := congrArg Prod.fst this
        have e2 := congrArg Prod.snd this
        simp only at e1 e2; omega
    have : charSeries K p = ((classWords p).filter (· ∈ K)).card := by
      unfold charSeries; congr 1
    rw [this, hf]
    split_ifs <;> simp [(hT _).2]
  refine ⟨Kᶜ, ?_, ?_⟩
  · -- the series of `Kᶜ` is rational
    have hdfa : CRat (fun p => ((classWords p).filter (· ∉ J)).card) := by
      refine ⟨St, inferInstance, inferInstance, Pi.single (some (0, none)) 1,
        fun t => if t ≠ some (0, none) then 1 else 0,
        fun c => Matrix.of fun s t => if δJ s c = t then 1 else 0, fun p => ?_⟩
      simp only [dfa_weight]
      rw [Finset.sum_boole]
      simp only [Nat.cast_id]
      congr 1
    have hA2 : CRat (fun p => if p.1 = p.2 ∧ p.1 % 4 = 0 then (G ^ (p.1 / 4) *ᵥ y) 0 else 0) :=
      ⟨Fin 8 × Fin 9, inferInstance, inferInstance, u2, v2, μ2, fun p => (A2_class p).symm⟩
    have hsum := hdfa.add hA2
    convert hsum using 1
    funext p
    simp only [Pi.add_apply]
    have h1 := card_filter_add_card_filter_not (s := classWords p) (fun w => w ∈ J)
    have h2 := J_class_card p
    have h3 : charSeries Kᶜ p + charSeries K p = (classWords p).card := by
      unfold charSeries; rw [add_comm]
      convert card_filter_add_card_filter_not (s := classWords p) (fun w => w ∈ K)
    rw [hKclass] at h3
    have e1 : ((classWords p).filter (fun w => ¬ w ∈ J)).card
        = ((classWords p).filter (· ∉ J)).card := rfl
    rw [e1] at h1
    generalize ((classWords p).filter (· ∉ J)).card = A at h1 ⊢
    generalize ((classWords p).filter (· ∈ J)).card = B at h1 h2
    generalize (classWords p).card = C at h1 h3
    split_ifs at h2 h3 ⊢ with hc
    · obtain ⟨k, hk⟩ : ∃ k, p.1 = 4 * k := ⟨p.1 / 4, by omega⟩
      have hk4 : p.1 / 4 = k := by omega
      rw [hk4] at h3 ⊢
      rw [hk, pow_mul] at h2
      norm_num at h2
      have := r0_add_h k
      omega
    · omega
  · -- the series of `K` is not rational
    rw [compl_compl]
    rintro ⟨ι, _, _, u, v, μ, hrep⟩
    apply not_rat_seq ((μ false + μ true) ^ 8) u v
    intro n hn
    have htot := sum_wt_allWords v μ (8 * n) u
    rw [sum_allWords] at htot
    simp only [← hrep, hKclass] at htot
    rw [Finset.sum_eq_single (4 * n)] at htot
    · rw [if_pos (by omega)] at htot
      rw [← pow_mul, ← htot, show 4 * n / 4 = n by omega, h_cast n hn]
    · intro j _ hj; rw [if_neg]; omega
    · intro hm; exfalso; apply hm; rw [mem_range]; omega

end CRS


namespace CRS
open Matrix Finset

/-! ## Corollary: a rational series bounded by the multinomial coefficients that is not the
commutative characteristic series of any regular language -/

/-- Languages accepted by a deterministic finite automaton. -/
def IsRegular (R : Set (List Bool)) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (δ : σ → Bool → σ) (s0 : σ) (F : Set σ),
    R = {w | w.foldl δ s0 ∈ F}

lemma charSeries_compl (L : Set (List Bool)) (p : ℕ × ℕ) :
    charSeries Lᶜ p + charSeries L p = (classWords p).card := by
  classical
  unfold charSeries; rw [add_comm]
  convert card_filter_add_card_filter_not (s := classWords p) (fun w => w ∈ L)

lemma charSeries_le (L : Set (List Bool)) (p : ℕ × ℕ) :
    charSeries L p ≤ (classWords p).card := by
  have := charSeries_compl L p; omega

lemma IsRegular.compl {R : Set (List Bool)} (hR : IsRegular R) : IsRegular Rᶜ := by
  obtain ⟨σ, i1, i2, δ, s0, F, rfl⟩ := hR
  exact ⟨σ, i1, i2, δ, s0, Fᶜ, rfl⟩

lemma IsRegular.crat {R : Set (List Bool)} (hR : IsRegular R) : CRat (charSeries R) := by
  classical
  obtain ⟨σ, i1, i2, δ, s0, F, rfl⟩ := hR
  refine ⟨σ, i1, i2, Pi.single s0 1, fun t => if t ∈ F then 1 else 0,
    fun c => Matrix.of fun s t => if δ s c = t then 1 else 0, fun p => ?_⟩
  simp only [dfa_weight]
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  unfold charSeries
  congr 1

/-- The series of the main theorem is rational, is bounded coefficientwise by the number of
words in each Parikh class (the multinomial coefficient), and is not the commutative
characteristic series of any regular language. -/
theorem main_regular : ∃ L : Set (List Bool), CRat (charSeries L) ∧
    (∀ p, charSeries L p ≤ (classWords p).card) ∧
    ¬ ∃ R, IsRegular R ∧ charSeries R = charSeries L := by
  obtain ⟨L, h1, h2⟩ := main
  refine ⟨L, h1, charSeries_le L, ?_⟩
  rintro ⟨R, hR, hRL⟩
  apply h2
  have : charSeries Rᶜ = charSeries Lᶜ := by
    funext p
    have a1 := charSeries_compl R p
    have a2 := charSeries_compl L p
    rw [hRL] at a1
    omega
  rw [← this]
  exact hR.compl.crat

lemma card_count : ∀ n i, ((allWords n).filter (fun w => w.count false = i)).card = n.choose i
  | 0, i => by cases i <;> simp [allWords, Finset.filter_singleton]
  | n+1, i => by
    rw [allWords, Finset.filter_union, card_union_of_disjoint, Finset.filter_image,
      Finset.filter_image, card_image_of_injective _ List.cons_injective,
      card_image_of_injective _ List.cons_injective]
    · simp only [List.count_cons_self, List.count_cons]
      cases i with
      | zero =>
        have : (allWords n).filter (fun w => w.count false + 1 = 0) = ∅ := by
          ext w; simp
        simp [card_count n 0]
      | succ k =>
        simp [card_count n k, card_count n (k+1), Nat.choose_succ_succ]
    · rw [Finset.disjoint_left]; intro w h1 h2
      simp at h1 h2
      obtain ⟨⟨x, -, rfl⟩, -⟩ := h1
      obtain ⟨⟨z, -, hz⟩, -⟩ := h2
      simp at hz

/-- The Parikh class of `p` has `(p.1 + p.2).choose p.1` words (the multinomial bound (13)). -/
lemma card_classWords (p : ℕ × ℕ) : (classWords p).card = Nat.choose (p.1 + p.2) p.1 := by
  rw [← card_count]
  unfold classWords
  congr 1
  apply Finset.filter_congr
  intro w hw
  rw [mem_allWords] at hw
  have := length_eq_count w
  simp only [parikh, Prod.ext_iff]
  omega

end CRS



namespace CRS
open Matrix Finset

/-! ## Coefficients in `ℕ∞ = ℕ ∪ {∞}`

The paper works with series with coefficients in `ℕ ∪ {∞}`. We show that a finite-valued
series that is rational over `ℕ∞` (commutative image of an `ℕ∞`-weighted automaton) is
rational over `ℕ`, and conversely, and restate the main theorems over `ℕ∞`. -/

def wtE {ι : Type} [Fintype ι] [DecidableEq ι] (u v : ι → ℕ∞) (μ : Bool → Matrix ι ι ℕ∞)
    (w : List Bool) : ℕ∞ :=
  u ⬝ᵥ ((w.map μ).prod *ᵥ v)

/-- Rationality over `ℕ∞`: commutative image of an `ℕ∞`-weighted finite automaton. -/
def CRatE (S : ℕ × ℕ → ℕ∞) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (u v : ι → ℕ∞) (μ : Bool → Matrix ι ι ℕ∞),
    ∀ p, S p = ∑ w ∈ classWords p, wtE u v μ w

lemma dot_toNat {ι : Type} [Fintype ι] (x y : ι → ℕ∞) (h : x ⬝ᵥ y ≠ ⊤) :
    x ⬝ᵥ y = (((fun i => (x i).toNat) ⬝ᵥ (fun i => (y i).toNat) : ℕ) : ℕ∞) := by
  simp only [dotProduct] at h ⊢
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := (ENat.sum_ne_top.1 h) i hi
  rw [← ENat.toNat_mul, ENat.natCast_toNat hi']

section trunc
variable {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℕ∞) (μ : Bool → Matrix ι ι ℕ∞)

/-- Truncated data: replace every `∞` by `0`. -/
def μT (c : Bool) : Matrix ι ι ℕ := (μ c).map ENat.toNat
def vT : ι → ℕ := fun i => (v i).toNat

lemma colT_le (w : List Bool) (j : ι) :
    ((((w.map (μT μ)).prod *ᵥ vT v) j : ℕ) : ℕ∞) ≤ ((w.map μ).prod *ᵥ v) j := by
  induction w generalizing j with
  | nil => simp only [List.map_nil, List.prod_nil, one_mulVec]; exact ENat.natCast_toNat_le_self _
  | cons c w ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    generalize (w.map (μT μ)).prod *ᵥ vT v = C' at ih
    generalize (w.map μ).prod *ᵥ v = C at ih
    simp only [mulVec, dotProduct, Nat.cast_sum, Nat.cast_mul, μT, Matrix.map_apply]
    apply Finset.sum_le_sum
    intro i _
    gcongr
    · exact ENat.natCast_toNat_le_self _
    · exact ih i

theorem trunc_weight (w : List Bool) : ∀ r : ι → ℕ∞,
    r ⬝ᵥ ((w.map μ).prod *ᵥ v) ≠ ⊤ →
      r ⬝ᵥ ((w.map μ).prod *ᵥ v) =
        (((fun i => (r i).toNat) ⬝ᵥ ((w.map (μT μ)).prod *ᵥ vT v) : ℕ) : ℕ∞) := by
  induction w with
  | nil =>
    intro r hr
    simp only [List.map_nil, List.prod_nil, one_mulVec] at hr ⊢
    exact dot_toNat r v hr
  | cons c w ih =>
    intro r hr
    simp only [List.map_cons, List.prod_cons] at hr ⊢
    rw [← mulVec_mulVec, dotProduct_mulVec] at hr
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec r, dotProduct_mulVec (fun i => (r i).toNat)]
    rw [ih _ hr]
    congr 1
    simp only [dotProduct]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h0 : ((w.map (μT μ)).prod *ᵥ vT v) j = 0
    · rw [h0, mul_zero, mul_zero]
    · congr 1
      have hC : ((w.map μ).prod *ᵥ v) j ≠ 0 := by
        intro hz
        have := colT_le v μ w j
        rw [hz] at this
        exact h0 (by exact_mod_cast le_antisymm this (zero_le))
      have hterm := (ENat.sum_ne_top.1 (by simpa [dotProduct] using hr)) j hj
      have hs : (r ᵥ* μ c) j ≠ ⊤ := by
        intro ht; rw [ht] at hterm; exact hterm (WithTop.top_mul hC)
      have := dot_toNat r (fun i => μ c i j) (by simpa [vecMul] using hs)
      have e : (r ᵥ* μ c) j = r ⬝ᵥ (fun i => μ c i j) := rfl
      rw [e, this, ENat.toNat_natCast]
      rfl

end trunc

theorem cratE_iff (S : ℕ × ℕ → ℕ) : CRatE (fun p => (S p : ℕ∞)) ↔ CRat S := by
  constructor
  · rintro ⟨ι, i1, i2, u, v, μ, h⟩
    refine ⟨ι, i1, i2, fun i => (u i).toNat, vT v, μT μ, fun p => ?_⟩
    have hp := h p
    have hfin : ∑ w ∈ classWords p, wtE u v μ w ≠ ⊤ := by rw [← hp]; exact ENat.natCast_ne_top _
    have : ∑ w ∈ classWords p, wtE u v μ w =
        ((∑ w ∈ classWords p, wt (fun i => (u i).toNat) (vT v) (μT μ) w : ℕ) : ℕ∞) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro w hw
      exact trunc_weight v μ w u ((ENat.sum_ne_top.1 hfin) w hw)
    rw [this] at hp
    simp only at hp
    exact_mod_cast hp
  · rintro ⟨ι, i1, i2, u, v, μ, h⟩
    refine ⟨ι, i1, i2, fun i => (u i : ℕ∞), fun i => (v i : ℕ∞),
      fun c => (μ c).map (Nat.cast : ℕ → ℕ∞), fun p => ?_⟩
    show ((S p : ℕ) : ℕ∞) = _
    rw [h p, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro w _
    have hprod : (w.map fun c => (μ c).map (Nat.cast : ℕ → ℕ∞)) =
        (w.map μ).map (Nat.castRingHom ℕ∞).mapMatrix := by
      simp [List.map_map, Function.comp_def, RingHom.mapMatrix_apply]
    unfold wt wtE
    rw [hprod, ← map_list_prod]
    simp only [RingHom.mapMatrix_apply, dotProduct, mulVec, Nat.cast_sum, Nat.cast_mul,
      Matrix.map_apply, Nat.coe_castRingHom]

/-- **Main theorem over `ℕ ∪ {∞}`.** -/
theorem mainE : ∃ L : Set (List Bool),
    CRatE (fun p => (charSeries L p : ℕ∞)) ∧ ¬ CRatE (fun p => (charSeries Lᶜ p : ℕ∞)) := by
  obtain ⟨L, h1, h2⟩ := main
  exact ⟨L, (cratE_iff _).2 h1, fun h => h2 ((cratE_iff _).1 h)⟩

theorem main_regularE : ∃ L : Set (List Bool), CRatE (fun p => (charSeries L p : ℕ∞)) ∧
    (∀ p, charSeries L p ≤ Nat.choose (p.1 + p.2) p.1) ∧
    ¬ ∃ R, IsRegular R ∧ charSeries R = charSeries L := by
  obtain ⟨L, h1, h2, h3⟩ := main_regular
  exact ⟨L, (cratE_iff _).2 h1, fun p => card_classWords p ▸ h2 p, h3⟩

end CRS

#print axioms CRS.main
#print axioms CRS.main_regular
#print axioms CRS.mainE
#print axioms CRS.main_regularE
