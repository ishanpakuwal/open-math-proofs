/-
  AI-assisted proof (Claude).
  Bauschke–Burachik–Herman–Kaya (Optim. Lett. 2020, arXiv 2001.06747), Sec. 5 ask whether MAP is
  never slower than Dykstra when both have the same limit.  Counterexample in the Euclidean plane
  ℝ × ℝ (Euclidean inner product written out as `dot`):
    A = {x | n1·x ≤ 0, n2·x ≤ 0},  n1 = (-1,2), n2 = (4,-3);   B = ℝ u, u = (-2,-5);  z = (-7/2, 3).
  Projections are NOT assumed: each step is only required to return a nearest point (`IsProj`).
-/
import Mathlib

noncomputable section

namespace DykMAP

def dot (x y : ℝ × ℝ) : ℝ := x.1 * y.1 + x.2 * y.2
def nsq (x : ℝ × ℝ) : ℝ := dot x x

def n1 : ℝ × ℝ := (-1, 2)
def n2 : ℝ × ℝ := (4, -3)
def u : ℝ × ℝ := (-2, -5)
def z : ℝ × ℝ := (-7/2, 3)

def A : Set (ℝ × ℝ) := {x | dot n1 x ≤ 0 ∧ dot n2 x ≤ 0}
def B : Set (ℝ × ℝ) := {x | ∃ t : ℝ, x = t • u}

/-- p is a nearest point of S to x (Euclidean distance). -/
def IsProj (S : Set (ℝ × ℝ)) (x p : ℝ × ℝ) : Prop :=
  p ∈ S ∧ ∀ y ∈ S, nsq (x - p) ≤ nsq (x - y)

/-- nearest points to convex sets are unique (midpoint argument). -/
lemma proj_unique {S : Set (ℝ × ℝ)} (hS : ∀ p ∈ S, ∀ q ∈ S, ((1:ℝ)/2) • (p + q) ∈ S)
    {x p q : ℝ × ℝ} (hp : IsProj S x p) (hq : IsProj S x q) : p = q := by
  obtain ⟨hpS, hpm⟩ := hp
  obtain ⟨hqS, hqm⟩ := hq
  have h1 := hpm q hqS
  have h2 := hqm p hpS
  have h3 := hpm _ (hS p hpS q hqS)
  simp only [nsq, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul] at h1 h2 h3
  have e1 : p.1 = q.1 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have e2 : p.2 = q.2 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  exact Prod.ext e1 e2

lemma A_conv : ∀ p ∈ A, ∀ q ∈ A, ((1:ℝ)/2) • (p + q) ∈ A := by
  intro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩
  simp only [dot, n1, n2] at hp1 hp2 hq1 hq2
  refine ⟨?_, ?_⟩ <;> simp only [dot, n1, n2, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul] <;> linarith

lemma B_conv : ∀ p ∈ B, ∀ q ∈ B, ((1:ℝ)/2) • (p + q) ∈ B := by
  rintro p ⟨s, rfl⟩ q ⟨t, rfl⟩
  exact ⟨(1/2) * (s + t), by rw [← add_smul, smul_smul]⟩

/-- normal-cone criterion: x = p + μ n, μ ≥ 0, n·p = 0, n·y ≤ 0 on S. -/
lemma isProj_normal {S : Set (ℝ × ℝ)} {x p n : ℝ × ℝ} {μ : ℝ} (hp : p ∈ S)
    (hx : x = p + μ • n) (hμ : 0 ≤ μ) (hnp : dot n p = 0) (hS : ∀ y ∈ S, dot n y ≤ 0) :
    IsProj S x p := by
  refine ⟨hp, fun y hy => ?_⟩
  have hy' := hS y hy
  subst hx
  simp only [nsq, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul] at *
  nlinarith [sq_nonneg (p.1 - y.1), sq_nonneg (p.2 - y.2), mul_nonneg hμ (neg_nonneg.mpr hy')]

/-- projection onto the line B. -/
lemma isProj_B (x : ℝ × ℝ) : IsProj B x ((dot x u / 29) • u) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro y ⟨t, rfl⟩
  simp only [nsq, dot, u, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  nlinarith [sq_nonneg ((x.1 * -2 + x.2 * -5) / 29 - t)]

lemma projB_eq {x b : ℝ × ℝ} (h : IsProj B x b) : b = (dot x u / 29) • u :=
  proj_unique B_conv h (isProj_B x)

lemma projA_eq {x a a' : ℝ × ℝ} (h : IsProj A x a) (h' : IsProj A x a') : a = a' :=
  proj_unique A_conv h h'

def w1 : ℝ × ℝ := (-18/5, -9/5)     -- projection of u onto the edge line n1·x = 0
def w2 : ℝ × ℝ := (-78/25, -104/25) -- projection of u onto the edge line n2·x = 0
def a1 : ℝ × ℝ := (-8/5, -4/5)      -- P_A z

lemma A_n1 : ∀ y ∈ A, dot n1 y ≤ 0 := fun _ h => h.1
lemma A_n2 : ∀ y ∈ A, dot n2 y ≤ 0 := fun _ h => h.2

lemma first_A : IsProj A z a1 := by
  refine isProj_normal (n := n1) (μ := 19/10) ?_ ?_ (by norm_num) ?_ A_n1
  · simp [A, dot, n1, n2, a1]; norm_num
  · simp [z, a1, n1]; norm_num
  · simp [dot, n1, a1]; norm_num

lemma stepA1 (c μ : ℝ) (hc : 0 ≤ c) (hμ : 0 ≤ μ - 8/5 * c) :
    IsProj A (c • u + μ • n1) (c • w1) := by
  refine isProj_normal (n := n1) (μ := μ - 8/5 * c) ?_ ?_ hμ ?_ A_n1
  · simp [A, dot, n1, n2, w1]; constructor <;> nlinarith
  · ext <;> simp [u, n1, w1] <;> ring
  · simp [dot, n1, w1]; ring

lemma stepA2 (c : ℝ) (hc : 0 ≤ c) : IsProj A (c • u) (c • w2) := by
  refine isProj_normal (n := n2) (μ := 7/25 * c) ?_ ?_ (by positivity) ?_ A_n2
  · simp [A, dot, n1, n2, w2]; constructor <;> nlinarith
  · ext <;> simp [u, n2, w2] <;> ring
  · simp [dot, n2, w2]; ring

/-- MAP: b₀ = z, a_{n+1} ∈ P_A b_n, b_{n+1} ∈ P_B a_{n+1}.  Closed form for all n ≥ 1. -/
theorem map_closed (b a : ℕ → ℝ × ℝ) (h0 : b 0 = z)
    (hA : ∀ n, IsProj A (b n) (a (n + 1))) (hB : ∀ n, IsProj B (a (n + 1)) (b (n + 1))) :
    ∀ n, b (n + 1) = ((36/145 : ℝ) * (676/725) ^ n) • u := by
  intro n
  induction n with
  | zero =>
    have h := hA 0
    rw [h0] at h
    have ha : a 1 = a1 := projA_eq h first_A
    rw [projB_eq (hB 0), ha]; congr 1; simp [dot, a1, u]; norm_num
  | succ k ih =>
    have hc : (0:ℝ) ≤ (36/145) * (676/725) ^ k := by positivity
    have h := hA (k + 1)
    rw [ih] at h
    have ha := projA_eq h (stepA2 _ hc)
    rw [projB_eq (hB (k + 1)), ha]
    congr 1; simp [dot, w2, u, pow_succ]; ring

/-- Dykstra: b₀ = z, p₀ = q₀ = 0, a_{n+1} ∈ P_A(b_n + p_n), p_{n+1} = b_n + p_n - a_{n+1},
    b_{n+1} ∈ P_B(a_{n+1} + q_n), q_{n+1} = a_{n+1} + q_n - b_{n+1}. -/
theorem dykstra_closed (b a p q : ℕ → ℝ × ℝ) (h0 : b 0 = z) (hp0 : p 0 = 0) (hq0 : q 0 = 0)
    (hA : ∀ n, IsProj A (b n + p n) (a (n + 1))) (hp : ∀ n, p (n + 1) = b n + p n - a (n + 1))
    (hB : ∀ n, IsProj B (a (n + 1) + q n) (b (n + 1)))
    (hq : ∀ n, q (n + 1) = a (n + 1) + q n - b (n + 1)) :
    ∀ n, b (n + 1) = ((36/145 : ℝ) * (81/145) ^ n) • u ∧
      p (n + 1) = ((1:ℝ) + 9/10 * (81/145) ^ n) • n1 ∧ dot (q (n + 1)) u = 0 := by
  intro n
  induction n with
  | zero =>
    have h := hA 0
    rw [h0, hp0, add_zero] at h
    have ha : a 1 = a1 := projA_eq h first_A
    have hb : b 1 = ((36/145 : ℝ) * (81/145) ^ 0) • u := by
      rw [projB_eq (hB 0), ha, hq0, add_zero]; congr 1; simp [dot, a1, u]; norm_num
    refine ⟨hb, ?_, ?_⟩
    · rw [hp 0, h0, hp0, ha]; ext <;> simp [z, a1, n1] <;> norm_num
    · rw [hq 0, ha, hq0, hb]; simp [dot, a1, u]; norm_num
  | succ k ih =>
    obtain ⟨hb, hpk, hqk⟩ := ih
    set r : ℝ := (81/145) ^ k with hr
    have r0 : 0 ≤ r := by positivity
    have hc : (0:ℝ) ≤ (36/145) * r := by positivity
    have hμ : (0:ℝ) ≤ (1 + 9/10 * r) - 8/5 * ((36/145) * r) := by nlinarith
    have ha : a (k + 2) = ((36/145) * r) • w1 :=
      projA_eq (by have h := hA (k + 1); rw [hb, hpk] at h; exact h) (stepA1 _ _ hc hμ)
    have hbn : b (k + 2) = ((36/145 : ℝ) * (81/145) ^ (k + 1)) • u := by
      rw [projB_eq (hB (k + 1)), ha]
      have : dot (((36/145) * r) • w1 + q (k + 1)) u = dot (((36/145) * r) • w1) u := by
        simp only [dot, Prod.fst_add, Prod.snd_add] at hqk ⊢; nlinarith [hqk]
      rw [this]; congr 1; simp [dot, w1, u, pow_succ, hr]; ring
    refine ⟨hbn, ?_, ?_⟩
    · rw [hp (k + 1), hb, hpk, ha]; ext <;> simp [u, n1, w1, pow_succ, hr] <;> ring
    · rw [hq (k + 1), ha, hbn]
      simp only [dot, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hqk ⊢
      simp [w1, u, pow_succ, hr] at hqk ⊢; nlinarith [hqk]


/-- The hypotheses are satisfiable (the theorems are not vacuous): explicit MAP sequences. -/
theorem map_exists : ∃ b a : ℕ → ℝ × ℝ, b 0 = z ∧ (∀ n, IsProj A (b n) (a (n + 1))) ∧
    (∀ n, IsProj B (a (n + 1)) (b (n + 1))) := by
  let b : ℕ → ℝ × ℝ := fun n => Nat.casesOn n z (fun k => ((36/145 : ℝ) * (676/725) ^ k) • u)
  let a : ℕ → ℝ × ℝ := fun n => Nat.casesOn n 0
    (fun k => Nat.casesOn k a1 (fun j => ((36/145 : ℝ) * (676/725) ^ j) • w2))
  refine ⟨b, a, rfl, ?_, ?_⟩
  · intro n; cases n with
    | zero => exact first_A
    | succ k => exact stepA2 _ (by positivity)
  · intro n
    have key : ∀ x y : ℝ × ℝ, y = (dot x u / 29) • u → IsProj B x y := by
      intro x y hy; rw [hy]; exact isProj_B x
    apply key
    cases n with
    | zero => show ((36/145 : ℝ) * (676/725) ^ 0) • u = (dot a1 u / 29) • u
              congr 1; simp [dot, a1, u]; norm_num
    | succ k => show ((36/145 : ℝ) * (676/725) ^ (k + 1)) • u =
                  (dot (((36/145 : ℝ) * (676/725) ^ k) • w2) u / 29) • u
                congr 1; simp [dot, w2, u, pow_succ]; ring

/-- explicit Dykstra sequences satisfying all the hypotheses. -/
theorem dykstra_exists : ∃ b a p q : ℕ → ℝ × ℝ, b 0 = z ∧ p 0 = 0 ∧ q 0 = 0 ∧
    (∀ n, IsProj A (b n + p n) (a (n + 1))) ∧ (∀ n, p (n + 1) = b n + p n - a (n + 1)) ∧
    (∀ n, IsProj B (a (n + 1) + q n) (b (n + 1))) ∧
    (∀ n, q (n + 1) = a (n + 1) + q n - b (n + 1)) := by
  let c : ℕ → ℝ := fun k => (36/145 : ℝ) * (81/145) ^ k
  let b : ℕ → ℝ × ℝ := fun n => Nat.casesOn n z (fun k => c k • u)
  let a : ℕ → ℝ × ℝ := fun n => Nat.casesOn n 0
    (fun k => Nat.casesOn k a1 (fun j => c j • w1))
  let p : ℕ → ℝ × ℝ := fun n => Nat.casesOn n 0 (fun k => ((1:ℝ) + 9/10 * (81/145) ^ k) • n1)
  let q : ℕ → ℝ × ℝ := fun n => Nat.casesOn n 0 (fun k => Nat.casesOn k (a1 - c 0 • u)
    (fun j => (a1 - c 0 • u) + ∑ i ∈ Finset.range (j + 1), (c i • w1 - c (i + 1) • u)))
  have qperp : ∀ k, dot (q (k + 1)) u = 0 := by
    intro k; cases k with
    | zero => simp [q, c, dot, a1, u]; norm_num
    | succ j =>
      show dot ((a1 - c 0 • u) + ∑ i ∈ Finset.range (j + 1), (c i • w1 - c (i + 1) • u)) u = 0
      have hlin : ∀ s : Finset ℕ, dot (∑ i ∈ s, (c i • w1 - c (i + 1) • u)) u = 0 := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [dot]
        | insert x s hx ih =>
          rw [Finset.sum_insert hx]
          simp only [dot, Prod.fst_add, Prod.snd_add] at ih ⊢
          have : (c x • w1 - c (x + 1) • u).1 * u.1 + (c x • w1 - c (x + 1) • u).2 * u.2 = 0 := by
            simp [c, w1, u, pow_succ]; ring
          linarith
      have h0 := hlin (Finset.range (j + 1))
      simp only [dot, Prod.fst_add, Prod.snd_add] at h0 ⊢
      have : (a1 - c 0 • u).1 * u.1 + (a1 - c 0 • u).2 * u.2 = 0 := by
        simp [c, a1, u]; norm_num
      linarith
  refine ⟨b, a, p, q, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro n; cases n with
    | zero => show IsProj A (z + 0) a1; rw [add_zero]; exact first_A
    | succ k =>
      show IsProj A (c k • u + ((1:ℝ) + 9/10 * (81/145) ^ k) • n1) (c k • w1)
      exact stepA1 _ _ (by positivity) (by simp only [c]; nlinarith [pow_nonneg (show (0:ℝ) ≤ 81/145 by norm_num) k])
  · intro n; cases n with
    | zero => show ((1:ℝ) + 9/10 * (81/145) ^ 0) • n1 = z + 0 - a1
              ext <;> simp [z, a1, n1] <;> norm_num
    | succ k => show ((1:ℝ) + 9/10 * (81/145) ^ (k + 1)) • n1 =
                  c k • u + ((1:ℝ) + 9/10 * (81/145) ^ k) • n1 - c k • w1
                ext <;> simp [c, u, n1, w1, pow_succ] <;> ring
  · intro n
    have key : ∀ x y : ℝ × ℝ, y = (dot x u / 29) • u → IsProj B x y := by
      intro x y hy; rw [hy]; exact isProj_B x
    apply key
    cases n with
    | zero => show c 0 • u = (dot (a1 + 0) u / 29) • u
              congr 1; simp [c, dot, a1, u]; norm_num
    | succ k =>
      show c (k + 1) • u = (dot (c k • w1 + q (k + 1)) u / 29) • u
      have hq := qperp k
      congr 1
      simp only [dot, Prod.fst_add, Prod.snd_add] at hq ⊢
      have : (c k • w1).1 * u.1 + (c k • w1).2 * u.2 = c (k + 1) * 29 := by
        simp [c, w1, u, pow_succ]; ring
      linarith
  · intro n; cases n with
    | zero => show a1 - c 0 • u = a1 + 0 - c 0 • u; simp
    | succ j =>
      show (a1 - c 0 • u) + ∑ i ∈ Finset.range (j + 1), (c i • w1 - c (i + 1) • u) =
        c j • w1 + q (j + 1) - c (j + 1) • u
      cases j with
      | zero => simp [q]; abel
      | succ m =>
        show _ = c (m + 1) • w1 + ((a1 - c 0 • u) + ∑ i ∈ Finset.range (m + 1),
          (c i • w1 - c (i + 1) • u)) - c (m + 1 + 1) • u
        rw [Finset.sum_range_succ]; abel

/-- A ∩ B = {0}, so 0 is the projection of z onto A ∩ B. -/
theorem inter_zero : ∀ y ∈ A ∩ B, y = 0 := by
  rintro y ⟨⟨h1, h2⟩, ⟨t, rfl⟩⟩
  simp [dot, n1, n2, u] at h1 h2
  have : t = 0 := by linarith
  simp [this]

theorem proj_inter : IsProj (A ∩ B) z 0 := by
  refine ⟨⟨by simp [A, dot], ⟨0, by simp⟩⟩, fun y hy => ?_⟩
  rw [inter_zero y hy]

/-- Euclidean norm. -/
noncomputable def enorm (x : ℝ × ℝ) : ℝ := Real.sqrt (nsq x)

lemma enorm_smul_u (c : ℝ) : enorm (c • u) = |c| * Real.sqrt 29 := by
  unfold enorm nsq dot
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, u]
  rw [show c * -2 * (c * -2) + c * -5 * (c * -5) = c ^ 2 * 29 by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Main theorem: both methods converge to P_{A∩B} z = 0, and the ratio of MAP's error to
    Dykstra's error is (ρ₂/ρ₁)^n → ∞, ρ₂ = 676/725 > ρ₁ = 81/145. -/
theorem main (b a b' a' p q : ℕ → ℝ × ℝ)
    (h0 : b 0 = z) (hA : ∀ n, IsProj A (b n) (a (n + 1))) (hB : ∀ n, IsProj B (a (n + 1)) (b (n + 1)))
    (h0' : b' 0 = z) (hp0 : p 0 = 0) (hq0 : q 0 = 0)
    (hA' : ∀ n, IsProj A (b' n + p n) (a' (n + 1))) (hp : ∀ n, p (n + 1) = b' n + p n - a' (n + 1))
    (hB' : ∀ n, IsProj B (a' (n + 1) + q n) (b' (n + 1)))
    (hq : ∀ n, q (n + 1) = a' (n + 1) + q n - b' (n + 1)) :
    Filter.Tendsto (fun n => enorm (b n)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => enorm (b' n)) Filter.atTop (nhds 0) ∧
    IsProj (A ∩ B) z 0 ∧
    (∀ n, enorm (b (n + 1)) / enorm (b' (n + 1)) = ((676/725) / (81/145)) ^ n) ∧
    Filter.Tendsto (fun n => enorm (b (n + 1)) / enorm (b' (n + 1))) Filter.atTop Filter.atTop := by
  have hM := map_closed b a h0 hA hB
  have hD := fun n => (dykstra_closed b' a' p q h0' hp0 hq0 hA' hp hB' hq n).1
  have eM : ∀ n, enorm (b (n + 1)) = (36/145) * (676/725) ^ n * Real.sqrt 29 := by
    intro n; rw [hM, enorm_smul_u, abs_of_nonneg (by positivity)]
  have eD : ∀ n, enorm (b' (n + 1)) = (36/145) * (81/145) ^ n * Real.sqrt 29 := by
    intro n; rw [hD, enorm_smul_u, abs_of_nonneg (by positivity)]
  have hs : 0 < Real.sqrt 29 := by positivity
  have ratio : ∀ n, enorm (b (n + 1)) / enorm (b' (n + 1)) = ((676/725) / (81/145)) ^ n := by
    intro n; rw [eM, eD, div_pow]; field_simp; rw [← mul_pow, ← mul_pow]; norm_num
  refine ⟨?_, ?_, proj_inter, ratio, ?_⟩
  · rw [← Filter.tendsto_add_atTop_iff_nat 1]
    simp_rw [eM]
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 676/725)
      (by norm_num)).const_mul (36/145) |>.mul_const (Real.sqrt 29)
    simpa using this
  · rw [← Filter.tendsto_add_atTop_iff_nat 1]
    simp_rw [eD]
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 81/145)
      (by norm_num)).const_mul (36/145) |>.mul_const (Real.sqrt 29)
    simpa using this
  · simp_rw [ratio]
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

end DykMAP

end

#print axioms DykMAP.main
#print axioms DykMAP.map_exists
#print axioms DykMAP.dykstra_exists
