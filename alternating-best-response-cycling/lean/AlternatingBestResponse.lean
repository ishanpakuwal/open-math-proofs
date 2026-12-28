import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset Matrix

namespace RSCounter

/-! ## Definitions (mirroring PaperLib.Probability.MarkovGame.Blackwell) -/

def IsProbDist {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

section Defs
variable {S : Type*} {A : S → Type*}

def IsStateDepPolicy [∀ s, Fintype (A s)] (f : ∀ s, A s → ℝ) : Prop :=
  ∀ s, IsProbDist (f s)

noncomputable def stateDepPurePolicy (d : ∀ s, A s) : ∀ s, A s → ℝ :=
  fun s a ↦ by classical exact if d s = a then 1 else 0

def stateDepMDPMatrix [∀ s, Fintype (A s)] (q : ∀ s, A s → S → ℝ) (f : ∀ s, A s → ℝ) :
    Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a : A s, f s a * q s a s'

def stateDepMDPReward [∀ s, Fintype (A s)] (r : ∀ s, A s → ℝ) (f : ∀ s, A s → ℝ) : S → ℝ :=
  fun s ↦ ∑ a : A s, f s a * r s a

noncomputable def stateDepDiscountedValue [Fintype S] [∀ s, Fintype (A s)]
    (q : ∀ s, A s → S → ℝ) (r : ∀ s, A s → ℝ) (γ : ℝ) (f : ∀ s, A s → ℝ) : S → ℝ := by
  classical
  exact (1 - γ) • ((1 - γ • stateDepMDPMatrix q f)⁻¹ *ᵥ stateDepMDPReward r f)

def IsBlackwellOptimalPolicy [Fintype S] [∀ s, Fintype (A s)]
    (q : ∀ s, A s → S → ℝ) (r : ∀ s, A s → ℝ) (f : ∀ s, A s → ℝ) : Prop :=
  IsStateDepPolicy f ∧ ∃ γ₀ ∈ Set.Ico (0 : ℝ) 1, ∀ γ ∈ Set.Ico γ₀ 1,
    ∀ f', IsStateDepPolicy f' → ∀ s,
      stateDepDiscountedValue q r γ f' s ≤ stateDepDiscountedValue q r γ f s

def IsBlackwellMinOptimalPolicy [Fintype S] [∀ s, Fintype (A s)]
    (q : ∀ s, A s → S → ℝ) (r : ∀ s, A s → ℝ) (f : ∀ s, A s → ℝ) : Prop :=
  IsBlackwellOptimalPolicy q (fun s a ↦ -r s a) f

end Defs

def IsPerfectInfoPartition {S : Type*} (A B : S → Type*) (S₁ S₂ : Set S) : Prop :=
  S₁ ∪ S₂ = Set.univ ∧ Disjoint S₁ S₂ ∧
    (∀ s ∈ S₁, Subsingleton (B s)) ∧ (∀ s ∈ S₂, Subsingleton (A s))

section Game
variable {S : Type*} [Fintype S] {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]

def IsMutualBlackwellBestResponse (q : ∀ s, A s → B s → S → ℝ) (r : ∀ s, A s → B s → ℝ)
    (f : ∀ s, A s) (g : ∀ s, B s) : Prop :=
  IsBlackwellOptimalPolicy (fun s a ↦ q s a (g s)) (fun s a ↦ r s a (g s))
      (stateDepPurePolicy f) ∧
    IsBlackwellMinOptimalPolicy (fun s b ↦ q s (f s) b) (fun s b ↦ r s (f s) b)
      (stateDepPurePolicy g)

def IsBlackwellBestResponseOrbit (q : ∀ s, A s → B s → S → ℝ) (r : ∀ s, A s → B s → ℝ)
    (seq : ℕ → (∀ s, A s) × (∀ s, B s)) : Prop :=
  ∀ k : ℕ,
    IsBlackwellOptimalPolicy (fun s a ↦ q s a ((seq k).2 s))
      (fun s a ↦ r s a ((seq k).2 s)) (stateDepPurePolicy (seq k).1) ∧
    ((IsBlackwellMinOptimalPolicy (fun s b ↦ q s ((seq k).1 s) b)
        (fun s b ↦ r s ((seq k).1 s) b) (stateDepPurePolicy (seq k).2) ∧
      seq (k + 1) = seq k) ∨
    (¬ IsBlackwellMinOptimalPolicy (fun s b ↦ q s ((seq k).1 s) b)
        (fun s b ↦ r s ((seq k).1 s) b) (stateDepPurePolicy (seq k).2) ∧
      IsBlackwellMinOptimalPolicy (fun s b ↦ q s ((seq k).1 s) b)
        (fun s b ↦ r s ((seq k).1 s) b) (stateDepPurePolicy (seq (k + 1)).2)))

def HasBlackwellBestResponseTermination (q : ∀ s, A s → B s → S → ℝ)
    (r : ∀ s, A s → B s → ℝ) : Prop :=
  ∀ seq, IsBlackwellBestResponseOrbit q r seq →
    ∃ k, IsMutualBlackwellBestResponse q r (seq k).1 (seq k).2

end Game

def RaghavanSyedBlackwellTerminationConjecture : Prop :=
  ∀ (n : ℕ) (mA mB : Fin n → ℕ) (S₁ S₂ : Set (Fin n)),
    IsPerfectInfoPartition (fun s ↦ Fin (mA s + 1)) (fun s ↦ Fin (mB s + 1)) S₁ S₂ →
    ∀ (q : ∀ s : Fin n, Fin (mA s + 1) → Fin (mB s + 1) → Fin n → ℝ)
      (r : ∀ s : Fin n, Fin (mA s + 1) → Fin (mB s + 1) → ℝ),
      (∀ s a b, (∀ s', 0 ≤ q s a b s') ∧ ∑ s', q s a b s' = 1) →
        HasBlackwellBestResponseTermination q r

/-! ## General lemmas -/

section General
variable {S : Type*} [Fintype S]

/-- Minimum principle: if `D ≥ γ P D` for a stochastic `P` and `0 ≤ γ < 1`, then `D ≥ 0`. -/
theorem nonneg_of_sub_harmonic (P : Matrix S S ℝ) (hP0 : ∀ s t, 0 ≤ P s t)
    (hP1 : ∀ s, ∑ t, P s t = 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (D : S → ℝ)
    (hD : ∀ s, γ * ∑ t, P s t * D t ≤ D s) : ∀ s, 0 ≤ D s := by
  intro s
  have hne : (Finset.univ : Finset S).Nonempty := ⟨s, mem_univ _⟩
  obtain ⟨s0, -, hs0⟩ := Finset.exists_min_image Finset.univ D hne
  have h1 : D s0 ≤ ∑ t, P s0 t * D t := by
    calc D s0 = ∑ t, P s0 t * D s0 := by rw [← Finset.sum_mul, hP1, one_mul]
      _ ≤ ∑ t, P s0 t * D t := Finset.sum_le_sum fun t _ ↦
          mul_le_mul_of_nonneg_left (hs0 t (mem_univ _)) (hP0 s0 t)
  have h2 := hD s0
  have h3 : 0 ≤ D s0 := by nlinarith
  exact le_trans h3 (hs0 s (mem_univ _))

theorem isUnit_one_sub [DecidableEq S] (P : Matrix S S ℝ) (hP0 : ∀ s t, 0 ≤ P s t)
    (hP1 : ∀ s, ∑ t, P s t = 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsUnit (1 - γ • P) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have key : ∀ x : S → ℝ, (1 - γ • P) *ᵥ x = 0 → x = 0 := by
    intro x hx
    have hx' : ∀ s, x s = γ * ∑ t, P s t * x t := by
      intro s
      have := congrFun hx s
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec,
        dotProduct] at this
      linarith
    have h1 := nonneg_of_sub_harmonic P hP0 hP1 hγ0 hγ1 x (fun s ↦ (hx' s).ge)
    have h2 := nonneg_of_sub_harmonic P hP0 hP1 hγ0 hγ1 (fun s ↦ -x s) (fun s ↦ by
      have := hx' s
      simp only [mul_neg, Finset.sum_neg_distrib]; linarith)
    funext s; have := h1 s; have := h2 s; simp only [Pi.zero_apply]; linarith
  intro x y hxy
  have : (1 - γ • P) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  exact sub_eq_zero.mp (key _ this)

variable {A : S → Type*} [∀ s, Fintype (A s)]

def IsKernel (q : ∀ s, A s → S → ℝ) : Prop := ∀ s a, (∀ s', 0 ≤ q s a s') ∧ ∑ s', q s a s' = 1

theorem matrix_nonneg {q : ∀ s, A s → S → ℝ} (hq : IsKernel q) {f : ∀ s, A s → ℝ}
    (hf : IsStateDepPolicy f) (s t : S) : 0 ≤ stateDepMDPMatrix q f s t :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg ((hf s).1 a) ((hq s a).1 t)

theorem matrix_row {q : ∀ s, A s → S → ℝ} (hq : IsKernel q) {f : ∀ s, A s → ℝ}
    (hf : IsStateDepPolicy f) (s : S) : ∑ t, stateDepMDPMatrix q f s t = 1 := by
  simp only [stateDepMDPMatrix, Matrix.of_apply]
  rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (hq s _).2, mul_one]; exact (hf s).2

/-- The value satisfies the Bellman equation. -/
theorem value_bellman {q : ∀ s, A s → S → ℝ} (hq : IsKernel q) (r : ∀ s, A s → ℝ)
    {f : ∀ s, A s → ℝ} (hf : IsStateDepPolicy f) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) :
    stateDepDiscountedValue q r γ f s = (1 - γ) * stateDepMDPReward r f s +
      γ * ∑ t, stateDepMDPMatrix q f s t * stateDepDiscountedValue q r γ f t := by
  classical
  have hV : stateDepDiscountedValue q r γ f = (1 - γ) •
      ((1 - γ • stateDepMDPMatrix q f)⁻¹ *ᵥ stateDepMDPReward r f) := rfl
  have hU : IsUnit (1 - γ • stateDepMDPMatrix q f).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub _ (matrix_nonneg hq hf) (matrix_row hq hf) hγ0 hγ1)
  have hMV : (1 - γ • stateDepMDPMatrix q f) *ᵥ stateDepDiscountedValue q r γ f =
      (1 - γ) • stateDepMDPReward r f := by
    rw [hV, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU,
      Matrix.one_mulVec]
  have := congrFun hMV s
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at this
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at this
  linarith

/-- Uniqueness: a solution of the Bellman equation is the value. -/
theorem value_eq_of_bellman {q : ∀ s, A s → S → ℝ} (hq : IsKernel q) (r : ∀ s, A s → ℝ)
    {f : ∀ s, A s → ℝ} (hf : IsStateDepPolicy f) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (v : S → ℝ) (hv : ∀ s, v s = (1 - γ) * stateDepMDPReward r f s +
      γ * ∑ t, stateDepMDPMatrix q f s t * v t) :
    stateDepDiscountedValue q r γ f = v := by
  have hW := value_bellman hq r hf hγ0 hγ1
  have hD : ∀ s, stateDepDiscountedValue q r γ f s - v s = γ * ∑ t, stateDepMDPMatrix q f s t *
      (stateDepDiscountedValue q r γ f t - v t) := by
    intro s; rw [hW s, hv s]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
  have h1 := nonneg_of_sub_harmonic _ (matrix_nonneg hq hf) (matrix_row hq hf) hγ0 hγ1
    (fun s ↦ stateDepDiscountedValue q r γ f s - v s) (fun s ↦ (hD s).ge)
  have h2 := nonneg_of_sub_harmonic _ (matrix_nonneg hq hf) (matrix_row hq hf) hγ0 hγ1
    (fun s ↦ -(stateDepDiscountedValue q r γ f s - v s)) (fun s ↦ by
      have := hD s; simp only [mul_neg, Finset.sum_neg_distrib]; linarith)
  funext s; have := h1 s; have := h2 s; linarith

theorem pure_isPolicy (d : ∀ s, A s) : IsStateDepPolicy (stateDepPurePolicy d) := by
  classical
  intro s
  refine ⟨fun a ↦ ?_, ?_⟩
  · simp only [stateDepPurePolicy]; split_ifs <;> norm_num
  · simp only [stateDepPurePolicy]; simp

theorem pure_matrix (q : ∀ s, A s → S → ℝ) (d : ∀ s, A s) (s t : S) :
    stateDepMDPMatrix q (stateDepPurePolicy d) s t = q s (d s) t := by
  classical
  simp only [stateDepMDPMatrix, stateDepPurePolicy, Matrix.of_apply]
  simp

theorem pure_reward (r : ∀ s, A s → ℝ) (d : ∀ s, A s) (s : S) :
    stateDepMDPReward r (stateDepPurePolicy d) s = r s (d s) := by
  classical
  simp only [stateDepMDPReward, stateDepPurePolicy]
  simp

/-- Bellman optimality inequalities near `γ = 1` give Blackwell optimality. -/
theorem blackwell_of_bellman {q : ∀ s, A s → S → ℝ} (hq : IsKernel q) (r : ∀ s, A s → ℝ)
    (d : ∀ s, A s) (γ₀ : ℝ) (hγ₀ : γ₀ ∈ Set.Ico (0 : ℝ) 1) (v : ℝ → S → ℝ)
    (hbell : ∀ γ ∈ Set.Ico γ₀ 1, ∀ s, v γ s = (1 - γ) * r s (d s) +
      γ * ∑ t, q s (d s) t * v γ t)
    (hopt : ∀ γ ∈ Set.Ico γ₀ 1, ∀ s (a : A s),
      (1 - γ) * r s a + γ * ∑ t, q s a t * v γ t ≤ v γ s) :
    IsBlackwellOptimalPolicy q r (stateDepPurePolicy d) := by
  refine ⟨pure_isPolicy d, γ₀, hγ₀, fun γ hγ f' hf' s ↦ ?_⟩
  have hγ0 : 0 ≤ γ := le_trans hγ₀.1 hγ.1
  have hγ1 : γ < 1 := hγ.2
  have hV : stateDepDiscountedValue q r γ (stateDepPurePolicy d) = v γ :=
    value_eq_of_bellman hq r (pure_isPolicy d) hγ0 hγ1 (v γ) (fun s ↦ by
      rw [pure_reward, hbell γ hγ s]; simp only [pure_matrix])
  rw [hV]
  have hW := value_bellman hq r hf' hγ0 hγ1
  -- averaged Bellman inequality
  have havg : ∀ s, (1 - γ) * stateDepMDPReward r f' s +
      γ * ∑ t, stateDepMDPMatrix q f' s t * v γ t ≤ v γ s := by
    intro s
    have e : (1 - γ) * stateDepMDPReward r f' s + γ * ∑ t, stateDepMDPMatrix q f' s t * v γ t
        = ∑ a, f' s a * ((1 - γ) * r s a + γ * ∑ t, q s a t * v γ t) := by
      simp only [stateDepMDPReward, stateDepMDPMatrix, Matrix.of_apply, Finset.sum_mul,
        Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro a _; ring
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro t _; ring
    rw [e]
    calc ∑ a, f' s a * ((1 - γ) * r s a + γ * ∑ t, q s a t * v γ t)
        ≤ ∑ a, f' s a * v γ s := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (hopt γ hγ s a) ((hf' s).1 a)
      _ = v γ s := by rw [← Finset.sum_mul, (hf' s).2, one_mul]
  have hD := nonneg_of_sub_harmonic _ (matrix_nonneg hq hf') (matrix_row hq hf') hγ0 hγ1
    (fun s ↦ v γ s - stateDepDiscountedValue q r γ f' s) (fun s ↦ by
      have h1 := havg s; have h2 := hW s
      simp only [mul_sub, Finset.sum_sub_distrib]; linarith)
  have := hD s; linarith

/-- A pure policy that does strictly better somewhere, arbitrarily close to `γ = 1`,
refutes Blackwell optimality. -/
theorem not_blackwell {q : ∀ s, A s → S → ℝ} (hq : IsKernel q) (r : ∀ s, A s → ℝ)
    (d d' : ∀ s, A s) (c : ℝ) (hc : c < 1) (s₀ : S) (v v' : ℝ → S → ℝ)
    (hbell : ∀ γ ∈ Set.Ico c 1, 0 ≤ γ → ∀ s, v γ s = (1 - γ) * r s (d s) +
      γ * ∑ t, q s (d s) t * v γ t)
    (hbell' : ∀ γ ∈ Set.Ico c 1, 0 ≤ γ → ∀ s, v' γ s = (1 - γ) * r s (d' s) +
      γ * ∑ t, q s (d' s) t * v' γ t)
    (hlt : ∀ γ ∈ Set.Ico c 1, 0 ≤ γ → v γ s₀ < v' γ s₀) :
    ¬ IsBlackwellOptimalPolicy q r (stateDepPurePolicy d) := by
  rintro ⟨-, γ₀, hγ₀, h⟩
  set γ := max γ₀ c
  have hγ : γ ∈ Set.Ico γ₀ 1 := ⟨le_max_left _ _, max_lt hγ₀.2 hc⟩
  have hγc : γ ∈ Set.Ico c 1 := ⟨le_max_right _ _, max_lt hγ₀.2 hc⟩
  have hγ0 : 0 ≤ γ := le_trans hγ₀.1 (le_max_left _ _)
  have hV : stateDepDiscountedValue q r γ (stateDepPurePolicy d) = v γ :=
    value_eq_of_bellman hq r (pure_isPolicy d) hγ0 hγ.2 (v γ) (fun s ↦ by
      rw [pure_reward, hbell γ hγc hγ0 s]; simp only [pure_matrix])
  have hV' : stateDepDiscountedValue q r γ (stateDepPurePolicy d') = v' γ :=
    value_eq_of_bellman hq r (pure_isPolicy d') hγ0 hγ.2 (v' γ) (fun s ↦ by
      rw [pure_reward, hbell' γ hγc hγ0 s]; simp only [pure_matrix])
  have := h γ hγ _ (pure_isPolicy d') s₀
  rw [hV, hV'] at this
  linarith [hlt γ hγc hγ0]

end General

end RSCounter

/-! ## The counterexample -/

namespace RSCounter
namespace Example

noncomputable section

def mA : Fin 4 → ℕ := ![1, 0, 0, 1]
def mB : Fin 4 → ℕ := ![0, 1, 1, 0]

def Q0 : Fin 4 → Fin 4 → ℝ :=
  ![![1, 0, 0, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1/2, 1/2]]
def Q1 : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 1/2, 1/2], ![0, 1, 0, 0], ![0, 1/2, 0, 1/2], ![0, 1/2, 0, 1/2]]
def R0 : Fin 4 → ℝ := ![2, 0, 3, -5]
def R1 : Fin 4 → ℝ := ![-4, 0, 3, 4]

def qq (s : Fin 4) (k : ℕ) : Fin 4 → ℝ := if k = 0 then Q0 s else Q1 s
def rr (s : Fin 4) (k : ℕ) : ℝ := if k = 0 then R0 s else R1 s

/-- Transitions: the action index is `a + b` (one of the two is always `0`). -/
def q (s : Fin 4) (a : Fin (mA s + 1)) (b : Fin (mB s + 1)) : Fin 4 → ℝ := qq s (a.val + b.val)
def r (s : Fin 4) (a : Fin (mA s + 1)) (b : Fin (mB s + 1)) : ℝ := rr s (a.val + b.val)

def S₁ : Set (Fin 4) := {0, 3}
def S₂ : Set (Fin 4) := {1, 2}

theorem partition :
    IsPerfectInfoPartition (fun s ↦ Fin (mA s + 1)) (fun s ↦ Fin (mB s + 1)) S₁ S₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext s; fin_cases s <;> simp [S₁, S₂]
  · rw [Set.disjoint_left]; intro s h1 h2; fin_cases s <;> simp_all [S₁, S₂]
  · intro s hs
    rcases hs with rfl | rfl
    · exact (inferInstance : Subsingleton (Fin 1))
    · exact (inferInstance : Subsingleton (Fin 1))
  · intro s hs
    rcases hs with rfl | rfl
    · exact (inferInstance : Subsingleton (Fin 1))
    · exact (inferInstance : Subsingleton (Fin 1))

theorem qq_kernel (s : Fin 4) (k : ℕ) : (∀ t, 0 ≤ qq s k t) ∧ ∑ t, qq s k t = 1 := by
  unfold qq
  split_ifs <;> fin_cases s <;>
    refine ⟨fun t ↦ by fin_cases t <;> norm_num [Q0, Q1], by norm_num [Q0, Q1, Fin.sum_univ_four]⟩

theorem kernel : ∀ s a b, (∀ s', 0 ≤ q s a b s') ∧ ∑ s', q s a b s' = 1 :=
  fun s a b ↦ qq_kernel s _

/-- The two pure strategies of each player that the orbit alternates between. -/
def fA : ∀ s, Fin (mA s + 1) := fun _ ↦ 0
def fB : ∀ s, Fin (mA s + 1) := fun s ↦ Fin.last (mA s)
def gA : ∀ s, Fin (mB s + 1) := fun s ↦ if s = 1 then Fin.last (mB s) else 0
def gB : ∀ s, Fin (mB s + 1) := fun s ↦ if s = 2 then Fin.last (mB s) else 0

theorem fA_val (s : Fin 4) : (fA s).val = 0 := rfl
theorem fB_val (s : Fin 4) : (fB s).val = ![1, 0, 0, 1] s := by fin_cases s <;> rfl
theorem gA_val (s : Fin 4) : (gA s).val = ![0, 1, 0, 0] s := by fin_cases s <;> rfl
theorem gB_val (s : Fin 4) : (gB s).val = ![0, 0, 1, 0] s := by fin_cases s <;> rfl

theorem fA_ne_fB : fA ≠ fB := by
  intro h; have := congrArg Fin.val (congrFun h 0); simp [fA_val, fB_val] at this

theorem gA_ne_gB : gA ≠ gB := by
  intro h; have := congrArg Fin.val (congrFun h 1); simp [gA_val, gB_val] at this

/-! Discounted values (normalised by `1 - γ`) of the four pure profiles. -/

def vAA (γ : ℝ) : Fin 4 → ℝ := ![2, 0, 3 - γ, (13 * γ - 10 - γ ^ 2) / (2 - γ)]
def vAB (γ : ℝ) : Fin 4 → ℝ :=
  ![2, 2 * γ * (3 * γ - 10) / (γ ^ 2 + 2 * γ + 4), -2 * (5 * γ ^ 2 + 8 * γ - 6) / (γ ^ 2 + 2 * γ + 4),
    2 * (3 * γ - 10) / (γ ^ 2 + 2 * γ + 4)]
def vBB (γ : ℝ) : Fin 4 → ℝ :=
  ![(γ ^ 3 + 9 * γ ^ 2 + 22 * γ - 16) / (2 * (γ + 2)), 8 * γ / (γ + 2), (γ ^ 2 + γ + 6) / (γ + 2),
    8 / (γ + 2)]
def vBA (γ : ℝ) : Fin 4 → ℝ :=
  ![(γ - 1) * (3 * γ ^ 2 - 22 * γ + 16) / ((2 - γ) * (2 - γ ^ 2)), 0,
    -2 * (γ - 1) * (8 * γ ^ 2 - 11 * γ + 6) / ((2 - γ) * (2 - γ ^ 2)), 8 * (1 - γ) / (2 - γ)]

/-- The Bellman equation of the Markov chain with action indices `k`. -/
def Bell (γ : ℝ) (k : Fin 4 → ℕ) (v : Fin 4 → ℝ) : Prop :=
  ∀ s, v s = (1 - γ) * rr s (k s) + γ * ∑ t, qq s (k s) t * v t

theorem bellAA (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ < 1) : Bell γ ![0, 1, 0, 0] (vAA γ) := by
  have : (2 - γ) ≠ 0 := by intro h; linarith
  intro s; fin_cases s <;>
    simp [vAA, qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] <;> field_simp <;> ring

theorem bellAB (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ < 1) : Bell γ ![0, 0, 1, 0] (vAB γ) := by
  have : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  intro s; fin_cases s <;>
    simp [vAB, qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] <;> field_simp <;> ring

theorem bellBB (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ < 1) : Bell γ ![1, 0, 1, 1] (vBB γ) := by
  have : (γ + 2) ≠ 0 := by intro h; linarith
  intro s; fin_cases s <;>
    simp [vBB, qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] <;> field_simp <;> ring

theorem bellBA (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ < 1) : Bell γ ![1, 1, 0, 1] (vBA γ) := by
  have : (2 - γ) ≠ 0 := by intro h; linarith
  have : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  intro s; fin_cases s <;>
    simp [vBA, qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] <;> field_simp <;> ring

section Opt

theorem ineqAA_0_0 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    (1 - γ) * (2) + γ * ((1) * vAA γ 0 + (0) * vAA γ 1 + (0) * vAA γ 2 + (0) * vAA γ 3) ≤ vAA γ 0 := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vAA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_of_eq; field_simp; ring

theorem ineqAA_0_1 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    (1 - γ) * (-4) + γ * ((0) * vAA γ 0 + (0) * vAA γ 1 + (1/2) * vAA γ 2 + (1/2) * vAA γ 3) ≤ vAA γ 0 := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vAA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have key : 0 ≤ 12 * (1 - γ) / (2 - γ) := div_nonneg (by linarith) (by linarith)
  rw [← sub_nonneg]; convert key using 1; field_simp; ring

theorem ineqAA_1_0 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    (1 - γ) * (0) + γ * ((0) * vAA γ 0 + (1) * vAA γ 1 + (0) * vAA γ 2 + (0) * vAA γ 3) ≤ vAA γ 1 := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vAA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_of_eq; field_simp; ring

theorem ineqAA_2_0 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    (1 - γ) * (3) + γ * ((1) * vAA γ 0 + (0) * vAA γ 1 + (0) * vAA γ 2 + (0) * vAA γ 3) ≤ vAA γ 2 := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vAA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_of_eq; field_simp; ring

theorem ineqAA_3_0 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    (1 - γ) * (-5) + γ * ((0) * vAA γ 0 + (0) * vAA γ 1 + (1/2) * vAA γ 2 + (1/2) * vAA γ 3) ≤ vAA γ 3 := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vAA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_of_eq; field_simp; ring

theorem ineqAA_3_1 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    (1 - γ) * (4) + γ * ((0) * vAA γ 0 + (1/2) * vAA γ 1 + (0) * vAA γ 2 + (1/2) * vAA γ 3) ≤ vAA γ 3 := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vAA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have key : 0 ≤ (21 * γ - γ ^ 2 - 18) / 2 := div_nonneg (by nlinarith) (by norm_num)
  rw [← sub_nonneg]; convert key using 1; field_simp; ring

theorem ineqBB_0_0 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    (1 - γ) * (2) + γ * ((1) * vBB γ 0 + (0) * vBB γ 1 + (0) * vBB γ 2 + (0) * vBB γ 3) ≤ vBB γ 0 := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vBB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have key : 0 ≤ (1 - γ) * (γ ^ 3 + 9 * γ ^ 2 + 18 * γ - 24) / (2 * (γ + 2)) := div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by linarith)
  rw [← sub_nonneg]; convert key using 1; field_simp; ring

theorem ineqBB_0_1 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    (1 - γ) * (-4) + γ * ((0) * vBB γ 0 + (0) * vBB γ 1 + (1/2) * vBB γ 2 + (1/2) * vBB γ 3) ≤ vBB γ 0 := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vBB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_of_eq; field_simp; ring

theorem ineqBB_1_0 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    (1 - γ) * (0) + γ * ((0) * vBB γ 0 + (0) * vBB γ 1 + (0) * vBB γ 2 + (1) * vBB γ 3) ≤ vBB γ 1 := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vBB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_of_eq; field_simp; ring

theorem ineqBB_2_0 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    (1 - γ) * (3) + γ * ((0) * vBB γ 0 + (1/2) * vBB γ 1 + (0) * vBB γ 2 + (1/2) * vBB γ 3) ≤ vBB γ 2 := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vBB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_of_eq; field_simp; ring

theorem ineqBB_3_0 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    (1 - γ) * (-5) + γ * ((0) * vBB γ 0 + (0) * vBB γ 1 + (1/2) * vBB γ 2 + (1/2) * vBB γ 3) ≤ vBB γ 3 := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vBB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have key : 0 ≤ (1 - γ) * (γ + 6) ^ 2 / (2 * (γ + 2)) := div_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)
  rw [← sub_nonneg]; convert key using 1; field_simp; ring

theorem ineqBB_3_1 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    (1 - γ) * (4) + γ * ((0) * vBB γ 0 + (1/2) * vBB γ 1 + (0) * vBB γ 2 + (1/2) * vBB γ 3) ≤ vBB γ 3 := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vBB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_of_eq; field_simp; ring

theorem ineqAB_0_0 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    vAB γ 0 ≤ (1 - γ) * (2) + γ * ((1) * vAB γ 0 + (0) * vAB γ 1 + (0) * vAB γ 2 + (0) * vAB γ 3) := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vAB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_of_eq; field_simp; ring

theorem ineqAB_1_0 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    vAB γ 1 ≤ (1 - γ) * (0) + γ * ((0) * vAB γ 0 + (0) * vAB γ 1 + (0) * vAB γ 2 + (1) * vAB γ 3) := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vAB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_of_eq; field_simp; ring

theorem ineqAB_1_1 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    vAB γ 1 ≤ (1 - γ) * (0) + γ * ((0) * vAB γ 0 + (1) * vAB γ 1 + (0) * vAB γ 2 + (0) * vAB γ 3) := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vAB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have key : 0 ≤ 2 * γ * (1 - γ) * (10 - 3 * γ) / (γ ^ 2 + 2 * γ + 4) := div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by nlinarith)
  rw [← sub_nonneg]; convert key using 1; field_simp; ring

theorem ineqAB_2_0 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    vAB γ 2 ≤ (1 - γ) * (3) + γ * ((1) * vAB γ 0 + (0) * vAB γ 1 + (0) * vAB γ 2 + (0) * vAB γ 3) := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vAB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have key : 0 ≤ γ * (18 + 11 * γ - γ ^ 2) / (γ ^ 2 + 2 * γ + 4) := div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by nlinarith)
  rw [← sub_nonneg]; convert key using 1; field_simp; ring

theorem ineqAB_2_1 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    vAB γ 2 ≤ (1 - γ) * (3) + γ * ((0) * vAB γ 0 + (1/2) * vAB γ 1 + (0) * vAB γ 2 + (1/2) * vAB γ 3) := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vAB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_of_eq; field_simp; ring

theorem ineqAB_3_0 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    vAB γ 3 ≤ (1 - γ) * (-5) + γ * ((0) * vAB γ 0 + (0) * vAB γ 1 + (1/2) * vAB γ 2 + (1/2) * vAB γ 3) := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vAB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_of_eq; field_simp; ring

theorem ineqBA_0_0 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    vBA γ 0 ≤ (1 - γ) * (-4) + γ * ((0) * vBA γ 0 + (0) * vBA γ 1 + (1/2) * vBA γ 2 + (1/2) * vBA γ 3) := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vBA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_of_eq; field_simp; ring

theorem ineqBA_1_0 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    vBA γ 1 ≤ (1 - γ) * (0) + γ * ((0) * vBA γ 0 + (0) * vBA γ 1 + (0) * vBA γ 2 + (1) * vBA γ 3) := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vBA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have key : 0 ≤ 8 * γ * (1 - γ) / (2 - γ) := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  rw [← sub_nonneg]; convert key using 1; field_simp; ring

theorem ineqBA_1_1 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    vBA γ 1 ≤ (1 - γ) * (0) + γ * ((0) * vBA γ 0 + (1) * vBA γ 1 + (0) * vBA γ 2 + (0) * vBA γ 3) := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vBA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_of_eq; field_simp; ring

theorem ineqBA_2_0 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    vBA γ 2 ≤ (1 - γ) * (3) + γ * ((1) * vBA γ 0 + (0) * vBA γ 1 + (0) * vBA γ 2 + (0) * vBA γ 3) := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vBA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_of_eq; field_simp; ring

theorem ineqBA_2_1 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    vBA γ 2 ≤ (1 - γ) * (3) + γ * ((0) * vBA γ 0 + (1/2) * vBA γ 1 + (0) * vBA γ 2 + (1/2) * vBA γ 3) := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vBA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have key : 0 ≤ γ * (1 - γ) * (24 - 22 * γ - γ ^ 2) / ((2 - γ) * (2 - γ ^ 2)) := div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith)) (mul_nonneg (by linarith) (by nlinarith))
  rw [← sub_nonneg]; convert key using 1; field_simp; ring

theorem ineqBA_3_0 (γ : ℝ) (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) :
    vBA γ 3 ≤ (1 - γ) * (4) + γ * ((0) * vBA γ 0 + (1/2) * vBA γ 1 + (0) * vBA γ 2 + (1/2) * vBA γ 3) := by
  obtain ⟨h0, h1⟩ := hγ
  have d1 : (2 - γ) ≠ 0 := by intro h; linarith
  have d2 : (2 - γ ^ 2) ≠ 0 := by intro h; nlinarith
  have d3 : (γ + 2) ≠ 0 := by intro h; linarith
  have d4 : (γ ^ 2 + 2 * γ + 4) ≠ 0 := by nlinarith
  simp only [vBA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_of_eq; field_simp; ring


variable (γ : ℝ)

theorem optAA (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) (s : Fin 4) (k : ℕ) (hk : k ≤ mA s) :
    (1 - γ) * rr s (k + ![0, 1, 0, 0] s) +
      γ * ∑ t, qq s (k + ![0, 1, 0, 0] s) t * vAA γ t ≤ vAA γ s := by
  have hk1 : k ≤ 1 := le_trans hk (by fin_cases s <;> simp [mA])
  interval_cases k <;> fin_cases s <;> (try simp [mA] at hk) <;>
    first
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqAA_0_0 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqAA_0_1 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqAA_1_0 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqAA_2_0 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqAA_3_0 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqAA_3_1 γ hγ

theorem optBB (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) (s : Fin 4) (k : ℕ) (hk : k ≤ mA s) :
    (1 - γ) * rr s (k + ![0, 0, 1, 0] s) +
      γ * ∑ t, qq s (k + ![0, 0, 1, 0] s) t * vBB γ t ≤ vBB γ s := by
  have hk1 : k ≤ 1 := le_trans hk (by fin_cases s <;> simp [mA])
  interval_cases k <;> fin_cases s <;> (try simp [mA] at hk) <;>
    first
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqBB_0_0 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqBB_0_1 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqBB_1_0 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqBB_2_0 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqBB_3_0 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqBB_3_1 γ hγ

theorem optAB (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) (s : Fin 4) (k : ℕ) (hk : k ≤ mB s) :
    vAB γ s ≤ (1 - γ) * rr s (0 + k) + γ * ∑ t, qq s (0 + k) t * vAB γ t := by
  have hk1 : k ≤ 1 := le_trans hk (by fin_cases s <;> simp [mB])
  interval_cases k <;> fin_cases s <;> (try simp [mB] at hk) <;>
    first
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqAB_0_0 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqAB_1_0 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqAB_1_1 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqAB_2_0 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqAB_2_1 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqAB_3_0 γ hγ

theorem optBA (hγ : γ ∈ Set.Ico (9/10 : ℝ) 1) (s : Fin 4) (k : ℕ) (hk : k ≤ mB s) :
    vBA γ s ≤ (1 - γ) * rr s (![1, 0, 0, 1] s + k) +
      γ * ∑ t, qq s (![1, 0, 0, 1] s + k) t * vBA γ t := by
  have hk1 : k ≤ 1 := le_trans hk (by fin_cases s <;> simp [mB])
  interval_cases k <;> fin_cases s <;> (try simp [mB] at hk) <;>
    first
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqBA_0_0 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqBA_1_0 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqBA_1_1 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqBA_2_0 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqBA_2_1 γ hγ
    | simpa [qq, rr, Q0, Q1, R0, R1, Fin.sum_univ_four] using ineqBA_3_0 γ hγ

end Opt


section Main

theorem kerP1 (g : ∀ s, Fin (mB s + 1)) : IsKernel (fun s a ↦ q s a (g s)) :=
  fun s a ↦ kernel s a (g s)
theorem kerP2 (f : ∀ s, Fin (mA s + 1)) : IsKernel (fun s b ↦ q s (f s) b) :=
  fun s b ↦ kernel s (f s) b

theorem ico : (9/10 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-- Player 1's `fA` is a Blackwell best response to `gA`. -/
theorem opt_fA_gA : IsBlackwellOptimalPolicy (fun s a ↦ q s a (gA s)) (fun s a ↦ r s a (gA s))
    (stateDepPurePolicy fA) := by
  refine blackwell_of_bellman (kerP1 gA) _ fA (9/10) ico vAA ?_ ?_
  · intro γ hγ s
    have := bellAA γ (by linarith [hγ.1]) hγ.2 s
    simp only [q, r, fA_val, gA_val, zero_add]; exact this
  · intro γ hγ s a
    have := optAA γ hγ s a.val (Nat.lt_succ_iff.mp a.isLt)
    simp only [q, r, gA_val]; exact this

/-- Player 1's `fB` is a Blackwell best response to `gB`. -/
theorem opt_fB_gB : IsBlackwellOptimalPolicy (fun s a ↦ q s a (gB s)) (fun s a ↦ r s a (gB s))
    (stateDepPurePolicy fB) := by
  refine blackwell_of_bellman (kerP1 gB) _ fB (9/10) ico vBB ?_ ?_
  · intro γ hγ s
    have := bellBB γ (by linarith [hγ.1]) hγ.2 s
    have e : ∀ s, (fB s).val + (gB s).val = ![1, 0, 1, 1] s := by
      intro s; fin_cases s <;> rfl
    simp only [q, r, e]; exact this
  · intro γ hγ s a
    have := optBB γ hγ s a.val (Nat.lt_succ_iff.mp a.isLt)
    simp only [q, r, gB_val]; exact this

theorem neg_bell {k : Fin 4 → ℕ} {γ : ℝ} {v : Fin 4 → ℝ} (h : Bell γ k v) (s : Fin 4) :
    -v s = (1 - γ) * (-rr s (k s)) + γ * ∑ t, qq s (k s) t * (-v t) := by
  have := h s; simp only [mul_neg, Finset.sum_neg_distrib]; linarith

/-- Player 2's `gB` is a Blackwell best response to `fA`. -/
theorem opt_gB_fA : IsBlackwellMinOptimalPolicy (fun s b ↦ q s (fA s) b)
    (fun s b ↦ r s (fA s) b) (stateDepPurePolicy gB) := by
  refine blackwell_of_bellman (kerP2 fA) _ gB (9/10) ico (fun γ s ↦ -vAB γ s) ?_ ?_
  · intro γ hγ s
    have := neg_bell (bellAB γ (by linarith [hγ.1]) hγ.2) s
    simp only [q, r, fA_val, gB_val, zero_add]; exact this
  · intro γ hγ s b
    have := optAB γ hγ s b.val (Nat.lt_succ_iff.mp b.isLt)
    simp only [q, r, fA_val, mul_neg, Finset.sum_neg_distrib]; linarith

/-- Player 2's `gA` is a Blackwell best response to `fB`. -/
theorem opt_gA_fB : IsBlackwellMinOptimalPolicy (fun s b ↦ q s (fB s) b)
    (fun s b ↦ r s (fB s) b) (stateDepPurePolicy gA) := by
  refine blackwell_of_bellman (kerP2 fB) _ gA (9/10) ico (fun γ s ↦ -vBA γ s) ?_ ?_
  · intro γ hγ s
    have := neg_bell (bellBA γ (by linarith [hγ.1]) hγ.2) s
    have e : ∀ s, (fB s).val + (gA s).val = ![1, 1, 0, 1] s := by
      intro s; fin_cases s <;> rfl
    simp only [q, r, e]; exact this
  · intro γ hγ s b
    have := optBA γ hγ s b.val (Nat.lt_succ_iff.mp b.isLt)
    simp only [q, r, fB_val, mul_neg, Finset.sum_neg_distrib]; linarith

/-- `gA` is NOT a Blackwell best response to `fA`. -/
theorem not_opt_gA_fA : ¬ IsBlackwellMinOptimalPolicy (fun s b ↦ q s (fA s) b)
    (fun s b ↦ r s (fA s) b) (stateDepPurePolicy gA) := by
  refine not_blackwell (kerP2 fA) _ gA gB (1/2) (by norm_num) 1
    (fun γ s ↦ -vAA γ s) (fun γ s ↦ -vAB γ s) ?_ ?_ ?_
  · intro γ hγ h0 s
    have := neg_bell (bellAA γ h0 hγ.2) s
    simp only [q, r, fA_val, gA_val, zero_add]; exact this
  · intro γ hγ h0 s
    have := neg_bell (bellAB γ h0 hγ.2) s
    simp only [q, r, fA_val, gB_val, zero_add]; exact this
  · intro γ hγ _
    obtain ⟨h0, h1⟩ := hγ
    simp only [vAA, vAB, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
    have hd : 0 < γ ^ 2 + 2 * γ + 4 := by nlinarith
    have : 2 * γ * (3 * γ - 10) / (γ ^ 2 + 2 * γ + 4) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) hd
    linarith

/-- `gB` is NOT a Blackwell best response to `fB`. -/
theorem not_opt_gB_fB : ¬ IsBlackwellMinOptimalPolicy (fun s b ↦ q s (fB s) b)
    (fun s b ↦ r s (fB s) b) (stateDepPurePolicy gB) := by
  refine not_blackwell (kerP2 fB) _ gB gA (1/2) (by norm_num) 1
    (fun γ s ↦ -vBB γ s) (fun γ s ↦ -vBA γ s) ?_ ?_ ?_
  · intro γ hγ h0 s
    have := neg_bell (bellBB γ h0 hγ.2) s
    have e : ∀ s, (fB s).val + (gB s).val = ![1, 0, 1, 1] s := by
      intro s; fin_cases s <;> rfl
    simp only [q, r, e]; exact this
  · intro γ hγ h0 s
    have := neg_bell (bellBA γ h0 hγ.2) s
    have e : ∀ s, (fB s).val + (gA s).val = ![1, 1, 0, 1] s := by
      intro s; fin_cases s <;> rfl
    simp only [q, r, e]; exact this
  · intro γ hγ _
    obtain ⟨h0, h1⟩ := hγ
    simp only [vBB, vBA, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
    have : 0 < 8 * γ / (γ + 2) := div_pos (by linarith) (by linarith)
    linarith

/-- The alternating best-response orbit `(fA, gA), (fB, gB), (fA, gA), ...`. -/
def orbit (k : ℕ) : (∀ s, Fin (mA s + 1)) × (∀ s, Fin (mB s + 1)) :=
  if Even k then (fA, gA) else (fB, gB)

theorem orbit_valid : IsBlackwellBestResponseOrbit q r orbit := by
  intro k
  rcases Nat.even_or_odd k with hk | hk
  · have h1 : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
    simp only [orbit, hk, h1, ite_true, ite_false]
    exact ⟨opt_fA_gA, Or.inr ⟨not_opt_gA_fA, opt_gB_fA⟩⟩
  · have h0 : ¬ Even k := Nat.not_even_iff_odd.mpr hk
    have h1 : Even (k + 1) := by rw [Nat.even_add_one]; exact h0
    simp only [orbit, h0, h1, ite_true, ite_false]
    exact ⟨opt_fB_gB, Or.inr ⟨not_opt_gB_fB, opt_gA_fB⟩⟩

theorem orbit_never_mutual (k : ℕ) :
    ¬ IsMutualBlackwellBestResponse q r (orbit k).1 (orbit k).2 := by
  rintro ⟨-, h⟩
  by_cases hk : Even k
  · simp only [orbit, hk, ite_true] at h; exact not_opt_gA_fA h
  · simp only [orbit, hk, ite_false] at h; exact not_opt_gB_fB h

/-- The game has no Blackwell best-response termination. -/
theorem no_termination : ¬ HasBlackwellBestResponseTermination q r := fun h ↦ by
  obtain ⟨k, hk⟩ := h orbit orbit_valid
  exact orbit_never_mutual k hk

end Main

end

end Example

/-- **Main theorem.** The termination claim for alternating Blackwell best responses, as stated in
`PaperLib.Probability.MarkovGame.Blackwell` and used by Bakshi and Sinha, is false. The name is the
library's; this is not a claim about Raghavan and Syed's own paper. -/
theorem not_raghavanSyedBlackwellTerminationConjecture :
    ¬ RaghavanSyedBlackwellTerminationConjecture := fun h ↦
  Example.no_termination (h 4 Example.mA Example.mB Example.S₁ Example.S₂ Example.partition
    Example.q Example.r Example.kernel)

end RSCounter

#print axioms RSCounter.not_raghavanSyedBlackwellTerminationConjecture
