import Mathlib

open Matrix Complex

/-! Counterexample to Question 8.12 of Hogben–Reinhart (survey, arXiv 2103.00647).
Digraph Γ on vertices 0,1,2,3 with arcs 1→0, 0→2, 2→1, 2→3, 3→2.
Γ' = Γ + arc 0→1. -/

/-- arcs of Γ (adjacency), as a Bool matrix -/
def arcΓ : Fin 4 → Fin 4 → Bool := fun i j =>
  (i, j) ∈ [((1:Fin 4),(0:Fin 4)), (0,2), (2,1), (2,3), (3,2)]
def arcΓ' : Fin 4 → Fin 4 → Bool := fun i j => arcΓ i j || (i == 0 && j == 1)

def D1 : Fin 4 → Fin 4 → ℕ := ![![0,2,1,2], ![1,0,2,3], ![2,1,0,1], ![3,2,1,0]]
def D2 : Fin 4 → Fin 4 → ℕ := ![![0,1,1,2], ![1,0,2,3], ![2,1,0,1], ![3,2,1,0]]

/-- Bellman equations: D i i = 0 and, for i ≠ j, D i j = 1 + min over out-neighbours k of D k j.
With positive arc lengths these characterise the shortest-path distance matrix uniquely. -/
abbrev bellman (arc : Fin 4 → Fin 4 → Bool) (D : Fin 4 → Fin 4 → ℕ) : Prop :=
  ∀ i j, (i = j → D i j = 0) ∧ (i ≠ j →
     (∃ k, arc i k = true ∧ D i j = 1 + D k j) ∧ (∀ k, arc i k = true → D i j ≤ 1 + D k j))


theorem D1_bellman : bellman arcΓ D1 := by unfold bellman arcΓ D1; decide
theorem D2_bellman : bellman arcΓ' D2 := by unfold bellman arcΓ' arcΓ D2; decide

/-- distance Laplacian T − D (T = out-transmissions = row sums) -/
def L1 : Matrix (Fin 4) (Fin 4) ℝ := !![5,-2,-1,-2; -1,6,-2,-3; -2,-1,4,-1; -3,-2,-1,6]
def L2 : Matrix (Fin 4) (Fin 4) ℝ := !![4,-1,-1,-2; -1,6,-2,-3; -2,-1,4,-1; -3,-2,-1,6]

theorem L1_def : ∀ i j, L1 i j = (if i = j then ((∑ k, D1 i k : ℕ) : ℝ) else 0) - (D1 i j : ℝ) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [L1, D1, Fin.sum_univ_four]
theorem L2_def : ∀ i j, L2 i j = (if i = j then ((∑ k, D2 i k : ℕ) : ℝ) else 0) - (D2 i j : ℝ) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [L2, D2, Fin.sum_univ_four]

/-- After adding the arc, 7 + √3 is an eigenvalue. -/
theorem L2_eig : ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ L2 *ᵥ v = (7 + Real.sqrt 3) • v := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨![13, 29 + 22*Real.sqrt 3, -12 + 3*Real.sqrt 3, -28 - 19*Real.sqrt 3], ?_, ?_⟩
  · intro h; have := congrFun h 0; simp at this
  · ext i; fin_cases i
    · simp [L2, mulVec, dotProduct, Fin.sum_univ_four]; ring
    · simp [L2, mulVec, dotProduct, Fin.sum_univ_four]; linear_combination (-22:ℝ) * h3
    · simp [L2, mulVec, dotProduct, Fin.sum_univ_four]; linear_combination (-3:ℝ) * h3
    · simp [L2, mulVec, dotProduct, Fin.sum_univ_four]; linear_combination (19:ℝ) * h3

/-- Before adding the arc: every complex eigenvalue of L1 has modulus at most 8
(the characteristic polynomial is μ(μ-8)(μ²-13μ+41)). -/
theorem L1_spec (μ : ℂ) (v : Fin 4 → ℂ) (hv : v ≠ 0)
    (h : (L1.map (fun x : ℝ => (x : ℂ))) *ᵥ v = μ • v) : ‖μ‖ ≤ 8 := by
  have e : ∀ i, ((L1.map (fun x : ℝ => (x : ℂ))) *ᵥ v) i = (μ • v) i := fun i => by rw [h]
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp [L1, mulVec, dotProduct, Fin.sum_univ_four] at e0 e1 e2 e3
  have hp0 : (μ*(μ-8)*(μ^2-13*μ+41)) * v 0 = 0 := by
    linear_combination ((-μ^3 + 16*μ^2 - 75*μ + 95))*e0 + (2*μ^2 - 25*μ + 72)*e1 + (μ^2 - 18*μ + 80)*e2 + (2*μ^2 - 27*μ + 81)*e3
  have hp1 : (μ*(μ-8)*(μ^2-13*μ+41)) * v 1 = 0 := by
    linear_combination ((μ^2 - 23*μ + 95))*e0 + (-μ^3 + 15*μ^2 - 65*μ + 72)*e1 + (2*μ^2 - 26*μ + 80)*e2 + (3*μ^2 - 31*μ + 81)*e3
  have hp2 : (μ*(μ-8)*(μ^2-13*μ+41)) * v 2 = 0 := by
    linear_combination ((2*μ^2 - 28*μ + 95))*e0 + (μ^2 - 17*μ + 72)*e1 + (-μ^3 + 17*μ^2 - 82*μ + 80)*e2 + (μ^2 - 18*μ + 81)*e3
  have hp3 : (μ*(μ-8)*(μ^2-13*μ+41)) * v 3 = 0 := by
    linear_combination ((3*μ^2 - 34*μ + 95))*e0 + (2*μ^2 - 25*μ + 72)*e1 + (μ^2 - 18*μ + 80)*e2 + (-μ^3 + 15*μ^2 - 68*μ + 81)*e3
  have hp : ∀ j, (μ*(μ-8)*(μ^2-13*μ+41)) * v j = 0 := by
    intro j; fin_cases j
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hc; push Not at hc; exact hv (funext hc)
  have hroot : μ*(μ-8)*(μ^2-13*μ+41) = 0 := by
    have := hp j; rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hj
  have s5 : ((Real.sqrt 5 : ℝ) : ℂ)^2 = 5 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs5 : Real.sqrt 5 < 3 := by
    rw [show (3:ℝ) = Real.sqrt 9 by rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have fac : μ*(μ-8)*(μ^2-13*μ+41) = μ*(μ-8)*((μ - ((13 + Real.sqrt 5)/2 : ℝ))*(μ - ((13 - Real.sqrt 5)/2 : ℝ))) := by
    push_cast; linear_combination ((1:ℂ)/4) * μ * (μ - 8) * s5
  rw [fac] at hroot
  rcases mul_eq_zero.mp hroot with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · simp [h2]
    · rw [show μ = 8 by linear_combination h2]; simp
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · rw [show μ = (((13 + Real.sqrt 5)/2 : ℝ) : ℂ) by linear_combination h2, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]; linarith
    · rw [show μ = (((13 - Real.sqrt 5)/2 : ℝ) : ℂ) by linear_combination h2, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]; linarith

theorem lt8 : (8:ℝ) < 7 + Real.sqrt 3 := by
  have : (1:ℝ) < Real.sqrt 3 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Main statement: adding the arc 0→1 strictly increases the spectral radius
of the distance Laplacian (≤ 8 before, ≥ 7+√3 > 8 after). -/
theorem answer_no :
    (∀ (μ : ℂ) (v : Fin 4 → ℂ), v ≠ 0 → (L1.map (fun x : ℝ => (x : ℂ))) *ᵥ v = μ • v → ‖μ‖ ≤ 8) ∧
    (∃ v : Fin 4 → ℝ, v ≠ 0 ∧ L2 *ᵥ v = (7 + Real.sqrt 3) • v) ∧ (8:ℝ) < 7 + Real.sqrt 3 :=
  ⟨L1_spec, L2_eig, lt8⟩

#print axioms answer_no
#print axioms D1_bellman
#print axioms D2_bellman
#print axioms L1_def
#print axioms L2_def

/-! ### Complete form: actual shortest-path distances and the spectral radius -/

/-- directed walks of a given length -/
inductive DWalk (arc : Fin 4 → Fin 4 → Bool) : ℕ → Fin 4 → Fin 4 → Prop
  | nil (i) : DWalk arc 0 i i
  | cons {n i k j} : arc i k = true → DWalk arc n k j → DWalk arc (n + 1) i j

/-- `D` is the distance matrix of the digraph: `D i j` is the least length of a directed walk from `i` to `j`
(in particular the digraph is strongly connected) -/
def IsDist (arc : Fin 4 → Fin 4 → Bool) (D : Fin 4 → Fin 4 → ℕ) : Prop := ∀ i j, IsLeast {n | DWalk arc n i j} (D i j)

theorem isDist_of_bellman {arc : Fin 4 → Fin 4 → Bool} {D : Fin 4 → Fin 4 → ℕ} (h : bellman arc D) : IsDist arc D := by
  have lower : ∀ n i j, DWalk arc n i j → D i j ≤ n := by
    intro n i j hw
    induction hw with
    | nil i => exact ((h i i).1 rfl).le
    | @cons n i k j ha _ ih =>
      by_cases hij : i = j
      · rw [(h i j).1 hij]; exact Nat.zero_le _
      · have := ((h i j).2 hij).2 k ha; omega
  have upper : ∀ n i j, D i j = n → DWalk arc n i j := by
    intro n
    induction n with
    | zero =>
      intro i j hd
      by_cases hij : i = j
      · subst hij; exact .nil _
      · obtain ⟨k, -, hk⟩ := ((h i j).2 hij).1; omega
    | succ n ih =>
      intro i j hd
      by_cases hij : i = j
      · have := (h i j).1 hij; omega
      · obtain ⟨k, hk, hk'⟩ := ((h i j).2 hij).1
        exact .cons hk (ih k j (by omega))
  exact fun i j => ⟨upper _ i j rfl, fun n hn => lower n i j hn⟩

/-- the distance Laplacian `T − D` of a distance matrix, as a complex matrix -/
def distLap (D : Fin 4 → Fin 4 → ℕ) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal (fun i => ∑ k, (D i k : ℂ)) - Matrix.of fun i j => (D i j : ℂ)

lemma mem_spec {M : Matrix (Fin 4) (Fin 4) ℂ} {μ : ℂ} : μ ∈ spectrum ℂ M ↔ ∃ v : Fin 4 → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h; obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa using hv.apply_eq_smul⟩
  · rintro ⟨v, hv, h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using h), hv⟩

lemma distLap1 : distLap D1 = L1.map (fun x : ℝ => (x : ℂ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [distLap, L1, D1, Fin.sum_univ_four, Matrix.diagonal] <;> norm_num
lemma distLap2 : distLap D2 = L2.map (fun x : ℝ => (x : ℂ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [distLap, L2, D2, Fin.sum_univ_four, Matrix.diagonal] <;> norm_num

/-- the spectral radius before is exactly 8 -/
theorem radius1 : spectralRadius ℂ (distLap D1) = 8 := by
  apply le_antisymm
  · rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ => ?_
    rw [distLap1, mem_spec] at hμ
    obtain ⟨v, hv, h⟩ := hμ
    have := L1_spec μ v hv h
    exact_mod_cast (show ‖μ‖₊ ≤ 8 from this)
  · have : (8 : ℂ) ∈ spectrum ℂ (distLap D1) := by
      rw [distLap1, mem_spec]
      refine ⟨![7, -25, -1, 15], fun h => by have := congrFun h 0; simp at this, ?_⟩
      ext i; fin_cases i <;> simp [L1, mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
    rw [spectralRadius_eq_of_unital]
    calc (8 : ENNReal) = ‖(8 : ℂ)‖₊ := by simp
      _ ≤ _ := le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ (distLap D1)) => (‖k‖₊ : ENNReal)) _ this

theorem radius2 : 8 < spectralRadius ℂ (distLap D2) := by
  obtain ⟨v, hv, h⟩ := L2_eig
  have : ((7 + Real.sqrt 3 : ℝ) : ℂ) ∈ spectrum ℂ (distLap D2) := by
    rw [distLap2, mem_spec]
    refine ⟨fun i => (v i : ℂ), fun h => hv (funext fun i => by have := congrFun h i; simpa using this), ?_⟩
    ext i
    have := congrArg (fun x : ℝ => (x : ℂ)) (congrFun h i)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply] at this ⊢
    push_cast at this ⊢; exact this
  rw [spectralRadius_eq_of_unital]
  refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ (distLap D2)) => (‖k‖₊ : ENNReal)) _ this)
  have h8 : (8 : NNReal) < ‖((7 + Real.sqrt 3 : ℝ) : ℂ)‖₊ := by
    change (8 : ℝ) < ‖((7 + Real.sqrt 3 : ℝ) : ℂ)‖
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact lt8
  exact_mod_cast h8

/-- **Question 8.12, answer no**: there are a strongly connected digraph on four vertices (loopless, given by its arcs)
and a new arc `a → b` such that adding the arc strictly increases the spectral radius of the distance Laplacian. -/
theorem question_8_12 : ∃ (arc arc' : Fin 4 → Fin 4 → Bool) (a b : Fin 4) (D D' : Fin 4 → Fin 4 → ℕ),
    (∀ i, arc i i = false) ∧ a ≠ b ∧ arc a b = false ∧ (∀ i j, arc' i j = (arc i j || (i == a && j == b))) ∧
    IsDist arc D ∧ IsDist arc' D' ∧ spectralRadius ℂ (distLap D) < spectralRadius ℂ (distLap D') :=
  ⟨arcΓ, arcΓ', 0, 1, D1, D2, by unfold arcΓ; decide, by decide, by unfold arcΓ; decide, fun _ _ => rfl, isDist_of_bellman D1_bellman,
    isDist_of_bellman D2_bellman, by rw [radius1]; exact radius2⟩

#print axioms question_8_12
