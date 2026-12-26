import Mathlib

/-!
Counterexample to Bapat's Conjectures 1 and 2 (arXiv:1411.0210, 2014).
Tree: the star with centre 0 and leaves 1, 2, 3.
Conjecture 1 matrix A (entries decrease with distance from each vertex, strictly):
  a01 = 2, a02 = 2, a03 = 3, a12 = 1, a13 = 0, a23 = 0.
Its Laplacian L = diag(row sums) - A.
-/

namespace BapatCounter

open Matrix

noncomputable section

def A : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 2, 2, 3;
     2, 0, 1, 0;
     2, 1, 0, 0;
     3, 0, 0, 0]

/-- Laplacian associated with `A`. -/
def L : Matrix (Fin 4) (Fin 4) ℝ :=
  !![7, -2, -2, -3;
     -2, 3, -1, 0;
     -2, -1, 3, 0;
     -3, 0, 0, 3]

lemma L_eq : L = Matrix.diagonal (fun i => ∑ j, A i j) - A := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [L, A, Matrix.diagonal, Fin.sum_univ_four] <;> norm_num

/-- Distances in the star. -/
def d : Fin 4 → Fin 4 → ℕ := fun i j => if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 2

def adj : Fin 4 → Fin 4 → Prop := fun i j => i ≠ j ∧ (i = 0 ∨ j = 0)

instance : DecidableRel adj := fun i j => by unfold adj; infer_instance

def Anat : Matrix (Fin 4) (Fin 4) ℕ :=
  !![0, 2, 2, 3;
     2, 0, 1, 0;
     2, 1, 0, 0;
     3, 0, 0, 0]

/-- Hypothesis of Conjecture 1, in strict form: for distinct i, j, k with j ~ k and
d(i,j) > d(i,k), a_ij < a_ik.  Checked by `decide` on the natural-number copy. -/
lemma hyp_conj1 : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → adj j k → d i j > d i k →
    Anat i j < Anat i k := by decide

lemma A_cast : ∀ i j, A i j = (Anat i j : ℝ) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [A, Anat]

lemma A_symm : A.transpose = A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A]

def lam : ℝ := 6 - 2 * Real.sqrt 3

def f : Fin 4 → ℝ := ![1, -(2 + Real.sqrt 3), -(2 + Real.sqrt 3), 3 + 2 * Real.sqrt 3]

lemma s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma s3pos : 0 < Real.sqrt 3 := by positivity
lemma s3lt2 : Real.sqrt 3 < 2 := by
  rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
lemma s3gt1 : 1 < Real.sqrt 3 := by
  rw [show (1:ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma f_eig : L.mulVec f = lam • f := by
  have h := s3
  ext i; fin_cases i <;>
    simp [L, f, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring_nf <;>
    simp [h] <;> ring_nf

/-- Every eigenvector for `lam` is a multiple of `f`: `lam` is a simple eigenvalue. -/
lemma simple (v : Fin 4 → ℝ) (hv : L.mulVec v = lam • v) : v = v 0 • f := by
  have h := s3
  have e : ∀ i, (L.mulVec v) i = (lam • v) i := fun i => by rw [hv]
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp [L, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at e0 e1 e2 e3
  -- rows 1,2: (-3+2√3) v1 = 2 v0 + v2,  (-3+2√3) v2 = 2 v0 + v1
  -- row 3: (-3+2√3) v3 = 3 v0
  have hs : Real.sqrt 3 ≠ 0 := ne_of_gt s3pos
  have h12 : v 1 = v 2 := by
    have : (2 * Real.sqrt 3 - 2) * (v 1 - v 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · nlinarith [s3gt1]
    · linarith
  have hv3 : v 3 = (3 + 2 * Real.sqrt 3) * v 0 := by
    have : (2 * Real.sqrt 3 - 3) * (v 3 - (3 + 2 * Real.sqrt 3) * v 0) = 0 := by
      ring_nf; rw [h]; ring_nf; linarith
    rcases mul_eq_zero.mp this with h' | h'
    · nlinarith [s3gt1, s3lt2, h]
    · linarith
  have hv1 : v 1 = -(2 + Real.sqrt 3) * v 0 := by
    have : (2 * Real.sqrt 3 - 4) * (v 1 + (2 + Real.sqrt 3) * v 0) = 0 := by
      rw [← h12] at e1; ring_nf; rw [h]; ring_nf; linarith
    rcases mul_eq_zero.mp this with h' | h'
    · nlinarith [s3lt2]
    · linarith
  ext i; fin_cases i
  · simp [f]
  · simp [f]; linarith
  · simp [f]; linarith
  · simp [f]; linarith

/-- The four eigenvalues: every eigenvalue of `L` is 0, `lam`, 4 or 6 + 2√3. -/
lemma spectrum (μ : ℝ) (v : Fin 4 → ℝ) (hv0 : v ≠ 0) (hv : L.mulVec v = μ • v) :
    μ = 0 ∨ μ = lam ∨ μ = 4 ∨ μ = 6 + 2 * Real.sqrt 3 := by
  have h := s3
  have e : ∀ i, (L.mulVec v) i = (μ • v) i := fun i => by rw [hv]
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at e0 e1 e2 e3
  by_contra hne
  push Not at hne
  obtain ⟨h0, hl, h4, hm⟩ := hne
  -- sum of rows: μ * Σ v = 0
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by
    have : μ * (v 0 + v 1 + v 2 + v 3) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' h0
    · exact h'
  have h12 : v 1 = v 2 := by
    have : (4 - μ) * (v 1 - v 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd (by linarith) h4
    · linarith
  -- quadratic: (μ^2 - 12 μ + 24) v0 = 0
  have q : (μ - lam) * (μ - (6 + 2 * Real.sqrt 3)) = μ ^ 2 - 12 * μ + 24 := by
    simp only [lam]; ring_nf; rw [h]; ring
  have hq : μ ^ 2 - 12 * μ + 24 ≠ 0 := by
    rw [← q]; exact mul_ne_zero (sub_ne_zero.mpr hl) (sub_ne_zero.mpr hm)
  -- from row 3: (3-μ) v3 = 3 v0 ; from row1: (2-μ) v1 = 2 v0 ; sum: v0 + 2 v1 + v3 = 0
  have r1 : (2 - μ) * v 1 = 2 * v 0 := by rw [← h12] at e1; linarith
  have r3 : (3 - μ) * v 3 = 3 * v 0 := by linarith
  have hs : v 0 + 2 * v 1 + v 3 = 0 := by linarith
  have key : (μ ^ 2 - 12 * μ + 24) * v 0 = 0 := by
    have : (2 - μ) * (3 - μ) * (v 0 + 2 * v 1 + v 3) = 0 := by rw [hs]; ring
    linear_combination this - 2 * (3 - μ) * r1 - (2 - μ) * r3
  have hv00 : v 0 = 0 := by
    rcases mul_eq_zero.mp key with h' | h'
    · exact absurd h' hq
    · exact h'
  have hv3 : v 3 = 0 := by
    have : (3 - μ) * v 3 = 0 := by rw [r3, hv00]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · -- μ = 3: then v1 = 2 v0/(2-3) = 0 and sum gives v3 = 0
      have hμ : μ = 3 := by linarith
      subst hμ
      have : v 1 = 0 := by linarith
      linarith
    · exact h'
  have hv1 : v 1 = 0 := by linarith
  apply hv0; ext i; fin_cases i <;> simp [hv00, hv1, hv3, ← h12]

lemma order : 0 < lam ∧ lam < 4 ∧ 4 < 6 + 2 * Real.sqrt 3 := by
  refine ⟨by unfold lam; nlinarith [s3lt2, s3gt1, s3pos], by unfold lam; nlinarith [s3lt2, s3gt1, s3pos],
    by nlinarith [s3lt2, s3gt1, s3pos]⟩

/-- Fiedler-type cases from Bapat's paper, stated for the star (vertex 0 adjacent to all). -/
def caseI (g : Fin 4 → ℝ) : Prop :=
  (∀ v, g v ≠ 0) ∧ ∃! e : Fin 4 × Fin 4, e.1 < e.2 ∧ adj e.1 e.2 ∧ g e.1 * g e.2 < 0

def caseII (g : Fin 4 → ℝ) : Prop := ∃ v, g v = 0

/-- Main theorem: every eigenvector for λ₂ (= `lam`, simple, second smallest) of `L`
fails both Case (i) (it changes sign on two edges) and Case (ii) (no zero entry). -/
theorem counterexample (v : Fin 4 → ℝ) (hv0 : v ≠ 0) (hv : L.mulVec v = lam • v) :
    ¬ caseI v ∧ ¬ caseII v := by
  have hvf := simple v hv
  have hc : v 0 ≠ 0 := by
    intro h; apply hv0; rw [hvf, h]; simp
  have a1 : 0 < 2 + Real.sqrt 3 := by linarith [s3pos]
  have a3 : 0 < 3 + 2 * Real.sqrt 3 := by linarith [s3pos]
  have hv' : ∀ i, v i = v 0 * f i := fun i => by
    have := congrFun hvf i
    simpa using this
  have nz : ∀ i, v i ≠ 0 := by
    intro i; rw [hv' i]; apply mul_ne_zero hc
    fin_cases i <;> simp [f] <;> linarith
  have p1 : v 0 * v 1 < 0 := by
    rw [hv' 1]; simp [f]
    have : 0 < v 0 * v 0 := mul_self_pos.mpr hc
    nlinarith
  have p2 : v 0 * v 2 < 0 := by
    rw [hv' 2]; simp [f]
    have : 0 < v 0 * v 0 := mul_self_pos.mpr hc
    nlinarith
  refine ⟨?_, ?_⟩
  · rintro ⟨_, e, _, huniq⟩
    have u1 := huniq (0, 1) ⟨by decide, by decide, p1⟩
    have u2 := huniq (0, 2) ⟨by decide, by decide, p2⟩
    rw [← u2] at u1
    simp at u1
  · rintro ⟨i, hi⟩; exact nz i hi

/-- Conjecture 2 version: A' = 3(J - I) - A is nonnegative, strictly increases with distance,
and its Laplacian is 3(4 I - J) - L, whose largest eigenvalue 12 - lam = 6 + 2√3 has the same
(simple) eigenvectors. -/
def L2 : Matrix (Fin 4) (Fin 4) ℝ := !![2, -1, -1, 0; -1, 6, -2, -3; -1, -2, 6, -3; 0, -3, -3, 6]

def A2 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 1, 0; 1, 0, 2, 3; 1, 2, 0, 3; 0, 3, 3, 0]

lemma L2_lap : L2 = Matrix.diagonal (fun i => ∑ j, A2 i j) - A2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [L2, A2, Matrix.diagonal, Fin.sum_univ_four] <;> norm_num

lemma A2_rel : ∀ i j, i ≠ j → A2 i j = 3 - A i j := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp [A2, A] at h ⊢ <;> norm_num

def Anat2 : Matrix (Fin 4) (Fin 4) ℕ :=
  !![0, 1, 1, 0;
     1, 0, 2, 3;
     1, 2, 0, 3;
     0, 3, 3, 0]

lemma hyp_conj2 : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → adj j k → d i j > d i k →
    Anat2 i j > Anat2 i k := by decide


lemma L2_eig (μ : ℝ) (v : Fin 4 → ℝ) (hv : L2.mulVec v = μ • v) (hsum : ∑ i, v i = 0) :
    L.mulVec v = (12 - μ) • v := by
  have e : ∀ i, (L2.mulVec v) i = (μ • v) i := fun i => by rw [hv]
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp [L2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at e0 e1 e2 e3 hsum
  ext i; fin_cases i
  · simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; linear_combination -3 * hsum - e0
  · simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; linear_combination -3 * hsum - e1
  · simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; linear_combination -3 * hsum - e2
  · simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; linear_combination -3 * hsum - e3

lemma L2_sum (μ : ℝ) (v : Fin 4 → ℝ) (hv : L2.mulVec v = μ • v) : μ = 0 ∨ ∑ i, v i = 0 := by
  have e : ∀ i, (L2.mulVec v) i = (μ • v) i := fun i => by rw [hv]
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp [L2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at e0 e1 e2 e3
  have : μ * (v 0 + v 1 + v 2 + v 3) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl h
  · right; simp [Fin.sum_univ_four]; exact h

/-- Every eigenvalue of `L2` is 0, 6 - 2√3, 8 or 6 + 2√3, so 6 + 2√3 is the largest. -/
theorem spectrum2 (μ : ℝ) (v : Fin 4 → ℝ) (hv0 : v ≠ 0) (hv : L2.mulVec v = μ • v) :
    μ = 0 ∨ μ = 6 - 2 * Real.sqrt 3 ∨ μ = 8 ∨ μ = 6 + 2 * Real.sqrt 3 := by
  rcases L2_sum μ v hv with h | h
  · exact Or.inl h
  · rcases spectrum (12 - μ) v hv0 (L2_eig μ v hv h) with h' | h' | h' | h'
    · exfalso; apply hv0
      have hL := L2_eig μ v hv h
      rw [show 12 - μ = 0 by linarith] at hL
      have e : ∀ i, (L.mulVec v) i = ((0:ℝ) • v) i := fun i => by rw [hL]
      have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
      simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at e0 e1 e2 e3 h
      have a3 : v 3 = v 0 := by linarith
      have a12 : v 1 = v 2 := by linarith
      have a1 : v 1 = v 0 := by linarith
      have z : v 0 = 0 := by linarith
      ext i; fin_cases i <;> simp <;> linarith
    · right; right; right; unfold lam at h'; linarith
    · right; right; left; linarith
    · right; left; linarith

/-- Conjecture 2 fails: every eigenvector of the largest eigenvalue 6 + 2√3 of `L2`
fails both Case (i) and Case (ii). -/
theorem counterexample2 (v : Fin 4 → ℝ) (hv0 : v ≠ 0)
    (hv : L2.mulVec v = (6 + 2 * Real.sqrt 3) • v) : ¬ caseI v ∧ ¬ caseII v := by
  have hne : (6 + 2 * Real.sqrt 3) ≠ 0 := by nlinarith [s3pos]
  rcases L2_sum _ v hv with h | h
  · exact absurd h hne
  · have := L2_eig _ v hv h
    have hl : (12 - (6 + 2 * Real.sqrt 3)) = lam := by unfold lam; ring
    rw [hl] at this
    exact counterexample v hv0 this

end

end BapatCounter

#print axioms BapatCounter.counterexample
#print axioms BapatCounter.spectrum
#print axioms BapatCounter.counterexample2
#print axioms BapatCounter.spectrum2
