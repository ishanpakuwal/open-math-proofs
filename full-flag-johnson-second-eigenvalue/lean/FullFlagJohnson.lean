import Mathlib

/-!
# Huang–Huang–Cioabă, Problem 5.3, fails for n = 4, r = 3

arXiv 1808.01118, Problem 5.3: for 3 ≤ r < n, does the quotient matrix (5) always
contain the second eigenvalue of the Full-Flag Johnson graph FJ(n, r) = Cay(Sₙ, RP(r))?

Here n = 4, r = 3: the second eigenvalue of Cay(S₄, RP(3)) is not an eigenvalue of B.
-/

open Equiv Matrix

namespace FFJ

/-- `σ` maps the initial segment `{0, …, k-1}` onto itself. -/
def prefixInv {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) : Prop :=
  ∀ i : Fin n, (i.val < k ↔ (σ i).val < k)

instance {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) : Decidable (prefixInv σ k) := by
  unfold prefixInv; infer_instance

/-- Number of blocks in the unique finest partition of `[n]` into contiguous
blocks each mapped onto itself by `σ` (= number of cut points `k ∈ {1,…,n}`). -/
def blocks {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  ((Finset.range n).filter (fun k => prefixInv σ (k + 1))).card

/-- `RP(r)`: the `(n - r)`-reducible permutations of `Sₙ`. -/
def RP (n r : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter (fun σ => blocks σ = n - r)

/-- Adjacency matrix of `Cay(Sₙ, T)`: edges `{γ, τγ}` with `τ ∈ T`. -/
def cay {n : ℕ} (T : Finset (Perm (Fin n))) : Matrix (Perm (Fin n)) (Perm (Fin n)) ℝ :=
  fun g h => if h * g⁻¹ ∈ T then 1 else 0

/-- The quotient matrix (5): `b_st` = number of elements of `T` mapping `t` to `s`. -/
def quot {n : ℕ} (T : Finset (Perm (Fin n))) : Matrix (Fin n) (Fin n) ℝ :=
  fun s t => ((T.filter (fun τ => τ t = s)).card : ℝ)

/-- `μ` is an eigenvalue of the square matrix `M`. -/
def IsEig {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (μ : ℝ) : Prop :=
  Module.End.HasEigenvalue (Matrix.toLin' M) μ

lemma isEig_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (μ : ℝ) :
    IsEig M μ ↔ ∃ v : ι → ℝ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  unfold IsEig
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    refine ⟨v, hv.2, ?_⟩
    have := Module.End.mem_eigenspace_iff.mp hv.1
    simpa using this
  · rintro ⟨v, hv0, hv⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv0⟩
    rw [Module.End.mem_eigenspace_iff]
    simpa using hv

lemma isEig_finite {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    {μ | IsEig M μ}.Finite :=
  Module.End.finite_hasEigenvalue (Matrix.toLin' M)

abbrev T4 : Finset (Perm (Fin 4)) := RP 4 3

/-! ### Finite facts, checked by the kernel -/

set_option maxRecDepth 100000

theorem card_T4 : T4.card = 13 := by decide +kernel

theorem deg_T4 : ∀ g : Perm (Fin 4),
    (Finset.univ.filter (fun h => h * g⁻¹ ∈ T4)).card = 13 := by decide +kernel

/-- Diameter at most two. -/
theorem diam_T4 : ∀ x : Perm (Fin 4), x = 1 ∨ x ∈ T4 ∨ ∃ τ ∈ T4, x * τ⁻¹ ∈ T4 := by
  decide +kernel

def Pt : Fin 4 → Fin 4 → Fin 4 → ℤ := ![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, -2, 0, 2], ![0, 2, -2, 0]], ![![0, 0, 2, -2], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![2, -2, 0, 0]], ![![0, 2, -2, 0], ![-2, 0, 2, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]
def Qt : Fin 4 → Fin 4 → Fin 4 → ℤ := ![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, -1, 1, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![-1, 0, 0, 1], ![2, 0, -2, 0]], ![![0, 2, 0, -2], ![-1, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, -1, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

def P (g : Perm (Fin 4)) : ℤ := Pt (g 0) (g 1) (g 2)
def Q (g : Perm (Fin 4)) : ℤ := Qt (g 0) (g 1) (g 2)

theorem eqP : ∀ g : Perm (Fin 4),
    ∑ h ∈ Finset.univ.filter (fun h => h * g⁻¹ ∈ T4), P h = P g + 2 * Q g := by
  decide +kernel

theorem eqQ : ∀ g : Perm (Fin 4),
    ∑ h ∈ Finset.univ.filter (fun h => h * g⁻¹ ∈ T4), Q h = P g + Q g := by
  decide +kernel

theorem PQ_swap : P (swap 1 2) = -2 ∧ Q (swap 1 2) = 0 := by decide +kernel

/-- The quotient matrix as integers. -/
def Bn : Fin 4 → Fin 4 → ℕ := ![![0, 3, 4, 6], ![3, 3, 3, 4], ![4, 3, 3, 3], ![6, 4, 3, 0]]

theorem quot_card : ∀ s t : Fin 4, (T4.filter (fun τ => τ t = s)).card = Bn s t := by
  decide +kernel


/-! ### Linear algebra -/

lemma cay_mulVec (v : Perm (Fin 4) → ℝ) (g : Perm (Fin 4)) :
    (cay T4 *ᵥ v) g = ∑ h ∈ Finset.univ.filter (fun h => h * g⁻¹ ∈ T4), v h := by
  simp only [mulVec, dotProduct, cay, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_filter]

/-- The test vector, with entries in `ℤ[√2]`. -/
noncomputable def v4 (g : Perm (Fin 4)) : ℝ := P g + Q g * √2

theorem v4_eig : cay T4 *ᵥ v4 = (1 + √2) • v4 := by
  funext g
  rw [cay_mulVec]
  simp only [v4, Finset.sum_add_distrib, ← Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
  rw [← Int.cast_sum, ← Int.cast_sum, eqP g, eqQ g]
  push_cast
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (-(Q g : ℝ)) * h2

theorem v4_ne : v4 ≠ 0 := by
  intro h
  have := congrFun h (swap 1 2)
  simp only [v4, PQ_swap.1, PQ_swap.2, Pi.zero_apply] at this
  norm_num at this

theorem eig_one_add_sqrt2 : IsEig (cay T4) (1 + √2) :=
  (isEig_iff _ _).2 ⟨v4, v4_ne, v4_eig⟩

/-- At a maximum of an eigenvector for `13`, every neighbour has the same value. -/
lemma nbr_eq (v : Perm (Fin 4) → ℝ) (hv : cay T4 *ᵥ v = (13 : ℝ) • v) (g : Perm (Fin 4))
    (hmax : ∀ h, v h ≤ v g) (h : Perm (Fin 4)) (hh : h * g⁻¹ ∈ T4) : v h = v g := by
  have e := congrFun hv g
  rw [cay_mulVec] at e
  simp only [Pi.smul_apply, smul_eq_mul] at e
  set S := Finset.univ.filter (fun h => h * g⁻¹ ∈ T4) with hS
  have hc : (S.card : ℝ) = 13 := by rw [hS, deg_T4 g]; norm_num
  have hsum : ∑ x ∈ S, (v g - v x) = 0 := by
    rw [Finset.sum_sub_distrib, e, Finset.sum_const, nsmul_eq_mul, hc]; ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sub_nonneg.2 (hmax x))).1 hsum h
    (by simp [hS, hh])
  linarith

theorem top_simple (v : Perm (Fin 4) → ℝ) (hv : cay T4 *ᵥ v = (13 : ℝ) • v) :
    ∃ c, v = fun _ => c := by
  obtain ⟨g0, -, hg0⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hmax : ∀ h, v h ≤ v g0 := fun h => hg0 h (Finset.mem_univ _)
  refine ⟨v g0, funext fun g => ?_⟩
  rcases diam_T4 (g * g0⁻¹) with h1 | h1 | ⟨τ, hτ, h2⟩
  · rw [mul_inv_eq_one] at h1; rw [h1]
  · exact nbr_eq v hv g0 hmax g h1
  · have hm : v (τ * g0) = v g0 := nbr_eq v hv g0 hmax _ (by simpa using hτ)
    have hmax' : ∀ h, v h ≤ v (τ * g0) := fun h => hm ▸ hmax h
    rw [← hm]
    exact nbr_eq v hv _ hmax' g (by simpa [_root_.mul_inv_rev, mul_assoc] using h2)

theorem eig_13 : IsEig (cay T4) 13 := by
  refine (isEig_iff _ _).2 ⟨fun _ => 1, fun h => by simpa using congrFun h 1, ?_⟩
  funext g
  rw [cay_mulVec]
  simp [deg_T4 g]

theorem eig_le_13 (ν : ℝ) (h : IsEig (cay T4) ν) : ν ≤ 13 := by
  obtain ⟨v, hv0, hv⟩ := (isEig_iff _ _).1 h
  obtain ⟨g0, -, hg0⟩ := Finset.exists_max_image Finset.univ (fun g => |v g|)
    Finset.univ_nonempty
  have hmax : ∀ h, |v h| ≤ |v g0| := fun h => hg0 h (Finset.mem_univ _)
  have hpos : 0 < |v g0| := by
    by_contra hn
    apply hv0; funext h
    have := hmax h
    have : |v h| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    simpa using this
  have e := congrFun hv g0
  rw [cay_mulVec] at e
  simp only [Pi.smul_apply, smul_eq_mul] at e
  have hle : |ν * v g0| ≤ 13 * |v g0| := by
    rw [← e]
    calc |∑ h ∈ Finset.univ.filter (fun h => h * g0⁻¹ ∈ T4), v h|
        ≤ ∑ h ∈ Finset.univ.filter (fun h => h * g0⁻¹ ∈ T4), |v h| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ Finset.univ.filter (fun h => h * g0⁻¹ ∈ T4), |v g0| :=
          Finset.sum_le_sum fun h _ => hmax h
      _ = 13 * |v g0| := by rw [Finset.sum_const, deg_T4 g0]; simp
  rw [abs_mul] at hle
  have : |ν| ≤ 13 := le_of_mul_le_mul_right hle hpos
  linarith [le_abs_self ν]

/-! ### The quotient matrix -/

noncomputable def Br : Matrix (Fin 4) (Fin 4) ℝ := fun s t => (Bn s t : ℝ)

theorem quot_eq : quot T4 = Br := by
  funext s t
  simp only [quot, Br, quot_card s t]

/-- Cayley–Hamilton for `B`, with `χ_B(x) = (x-13)(x+1)(x²+6x-1) = x⁴-6x³-86x²-66x+13`. -/
theorem cayley_hamilton (u : Fin 4 → ℝ) :
    Br *ᵥ (Br *ᵥ (Br *ᵥ (Br *ᵥ u))) - (6 : ℝ) • (Br *ᵥ (Br *ᵥ (Br *ᵥ u)))
      - (86 : ℝ) • (Br *ᵥ (Br *ᵥ u)) - (66 : ℝ) • (Br *ᵥ u) + (13 : ℝ) • u = 0 := by
  funext i
  fin_cases i <;>
  simp only [Br, mulVec, dotProduct, Fin.sum_univ_four, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;>
  simp [Bn] <;> ring

theorem quot_eig_root (μ : ℝ) (h : IsEig (quot T4) μ) :
    (μ - 13) * (μ + 1) * (μ ^ 2 + 6 * μ - 1) = 0 := by
  rw [quot_eq] at h
  obtain ⟨w, hw0, hw⟩ := (isEig_iff _ _).1 h
  have h2 : Br *ᵥ (Br *ᵥ w) = μ ^ 2 • w := by
    rw [hw, mulVec_smul, hw, smul_smul, sq]
  have h3 : Br *ᵥ (Br *ᵥ (Br *ᵥ w)) = μ ^ 3 • w := by
    rw [h2, mulVec_smul, hw, smul_smul, ← pow_succ]
  have h4 : Br *ᵥ (Br *ᵥ (Br *ᵥ (Br *ᵥ w))) = μ ^ 4 • w := by
    rw [h3, mulVec_smul, hw, smul_smul, ← pow_succ]
  have key : ((μ - 13) * (μ + 1) * (μ ^ 2 + 6 * μ - 1)) • w = 0 := by
    have := cayley_hamilton w
    rw [h4, h3, h2, hw] at this
    rw [← this]; module
  exact (smul_eq_zero.1 key).resolve_right hw0

/-! ### Main theorem -/

/-- **Problem 5.3 of Huang–Huang–Cioabă fails for `n = 4`, `r = 3`.**
The largest eigenvalue of `Cay(S₄, RP(3))` is `13` (simple), the second largest `μ` is
at least `1 + √2`, and `μ` is not an eigenvalue of the quotient matrix (5). -/
theorem problem_5_3_fails :
    IsEig (cay T4) 13 ∧
    (∀ v, cay T4 *ᵥ v = (13 : ℝ) • v → ∃ c, v = fun _ => c) ∧
    (∀ ν, IsEig (cay T4) ν → ν ≤ 13) ∧
    ∃ μ, IsEig (cay T4) μ ∧ μ < 13 ∧ (∀ ν, IsEig (cay T4) ν → ν < 13 → ν ≤ μ) ∧
      1 + √2 ≤ μ ∧ ¬ IsEig (quot (RP 4 3)) μ := by
  refine ⟨eig_13, top_simple, eig_le_13, ?_⟩
  have hs2 : √2 < 12 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs1 : 1 ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  set S := {ν | IsEig (cay T4) ν ∧ ν < 13} with hS
  have hfin : S.Finite := (isEig_finite (cay T4)).subset fun x hx => hx.1
  have hne : S.Nonempty := ⟨1 + √2, eig_one_add_sqrt2, by linarith⟩
  obtain ⟨μ, ⟨hμ, hμ13⟩, hmax⟩ := Set.exists_max_image S id hfin hne
  have hge : 1 + √2 ≤ μ := hmax _ ⟨eig_one_add_sqrt2, by linarith⟩
  refine ⟨μ, hμ, hμ13, fun ν hν h13 => hmax ν ⟨hν, h13⟩, hge, fun hB => ?_⟩
  have hr := quot_eig_root μ hB
  have a : μ - 13 ≠ 0 := by linarith
  have b : μ + 1 ≠ 0 := by linarith
  have c : μ ^ 2 + 6 * μ - 1 ≠ 0 := by nlinarith
  exact mul_ne_zero (mul_ne_zero a b) c hr

end FFJ

#print axioms FFJ.problem_5_3_fails
