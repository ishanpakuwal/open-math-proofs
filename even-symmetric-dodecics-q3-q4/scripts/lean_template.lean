import Mathlib

/-!
# Two even symmetric dodecics of Goel, Kuhlmann and Reznick

AI-assisted proof (Claude).

Goel, Kuhlmann and Reznick (arXiv 1509.07482, Remark 4.5) could not decide whether
`Q₃` and `Q₄` are sums of squares, where
`Q_n = (M₂³ - 5 M₂ M₄ + 6 M₆) (M₂³ - 7 M₂ M₄ + 12 M₆)` and `M_k = ∑ xᵢᵏ`.

* `EvenSymDodecic.Q3_sos`: `Q 3` is a sum of squares of real polynomials.
* `EvenSymDodecic.Q4_not_sos`: `Q 4` is not a sum of squares of any real polynomials.
-/

open MvPolynomial Finset

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace EvenSymDodecic

noncomputable section

/-- The power sum `M_k = x₀ᵏ + … + x_{n-1}ᵏ`. -/
def M (n k : ℕ) : MvPolynomial (Fin n) ℝ := ∑ i, X i ^ k

/-- The forms of Goel–Kuhlmann–Reznick. -/
def Q (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  (M n 2 ^ 3 - 5 * M n 2 * M n 4 + 6 * M n 6) *
    (M n 2 ^ 3 - 7 * M n 2 * M n 4 + 12 * M n 6)

/-! ## Part (a): `Q 3` is a sum of squares -/

def g3 : Fin 10 → MvPolynomial (Fin 3) ℝ :=
  %%G3%%

def e3 : Fin 10 → ℕ := %%E3%%

lemma Q3_scaled :
    (%%N3%% : MvPolynomial (Fin 3) ℝ) * Q 3 = ∑ i, (e3 i : MvPolynomial (Fin 3) ℝ) * g3 i ^ 2 := by
  simp only [Q, M, Fin.sum_univ_succ, Fin.sum_univ_zero, g3, e3, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  push_cast
  ring

theorem Q3_sos : ∃ (k : ℕ) (f : Fin k → MvPolynomial (Fin 3) ℝ), Q 3 = ∑ i, f i ^ 2 := by
  refine ⟨10, fun i => C (Real.sqrt ((e3 i : ℝ) / %%N3%%)) * g3 i, ?_⟩
  have h : ∀ i, (C (Real.sqrt ((e3 i : ℝ) / %%N3%%)) * g3 i) ^ 2 =
      C ((1 : ℝ) / %%N3%%) * ((e3 i : MvPolynomial (Fin 3) ℝ) * g3 i ^ 2) := by
    intro i
    rw [mul_pow, ← C_pow, Real.sq_sqrt (by positivity), ← mul_assoc, ← map_natCast C, ← C_mul]
    congr 2
    ring
  simp_rw [h]
  rw [← mul_sum, ← Q3_scaled, ← mul_assoc,
    show (%%N3%% : MvPolynomial (Fin 3) ℝ) = C %%N3%% from (map_ofNat C _).symm, ← C_mul]
  norm_num

/-! ## Part (b): reduction of an arbitrary sum of squares to sextic forms -/

section Reduction

variable {σ : Type*}

lemma deg_le_totalDegree {p : MvPolynomial σ ℝ} {s : σ →₀ ℕ} (h : s ∈ p.support) :
    s.degree ≤ p.totalDegree := by
  simpa [Finsupp.degree_apply, Finsupp.sum] using le_totalDegree h

lemma hc_mul (f g : MvPolynomial σ ℝ) (a b : ℕ) (hf : f.totalDegree ≤ a)
    (hg : g.totalDegree ≤ b) :
    homogeneousComponent (a + b) (f * g) =
      homogeneousComponent a f * homogeneousComponent b g := by
  classical
  ext d
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hd
  · apply sum_congr rfl
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hsum : x.1.degree + x.2.degree = d.degree := by rw [← map_add, hx]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = a
    · have h2 : x.2.degree = b := by omega
      simp [h1, h2]
    · rw [if_neg h1, zero_mul]
      by_cases c1 : f.coeff x.1 = 0
      · simp [c1]
      · have hle : x.1.degree ≤ a := le_trans (deg_le_totalDegree (mem_support_iff.2 c1)) hf
        have c2 : g.coeff x.2 = 0 := by
          by_contra c2
          have := le_trans (deg_le_totalDegree (mem_support_iff.2 c2)) hg
          omega
        simp [c2]
  · symm
    apply sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with h1 h2 <;> try simp
    exact absurd (by rw [← hx, map_add, h1, h2]) hd

lemma sos_eq_zero {ι : Type*} (s : Finset ι) (h : ι → MvPolynomial σ ℝ)
    (H : ∑ i ∈ s, h i ^ 2 = 0) : ∀ i ∈ s, h i = 0 := by
  intro i hi
  apply MvPolynomial.funext
  intro x
  have := congrArg (eval x) H
  simp only [map_sum, map_pow, map_zero] at this
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (eval x (h j)))).1 this i hi
  simpa using this

lemma hc_top_ne_zero (p : MvPolynomial σ ℝ) (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  have hne : p.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup p.support hne (fun s => s.sum fun _ e => e)
  intro h0
  have hdd : d.degree = p.totalDegree := by
    rw [totalDegree, hdeq]; simp [Finsupp.degree_apply, Finsupp.sum]
  have := congrArg (fun q : MvPolynomial σ ℝ => q.coeff d) h0
  simp only [coeff_homogeneousComponent] at this
  rw [if_pos hdd] at this
  exact (mem_support_iff.1 hd) (by simpa using this)

/-- If a form of degree 12 is a sum of squares of arbitrary polynomials, it is the sum of the
squares of their degree-6 homogeneous components. -/
lemma reduce (P : MvPolynomial σ ℝ) (hP : P.IsHomogeneous 12) {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) (H : P = ∑ i ∈ s, f i ^ 2) :
    P = ∑ i ∈ s, homogeneousComponent 6 (f i) ^ 2 := by
  have hPm : P ∈ homogeneousSubmodule σ ℝ 12 := (mem_homogeneousSubmodule _ _).2 hP
  have hdeg : ∀ i ∈ s, (f i).totalDegree ≤ 6 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨i0, hi0, hgt⟩ := hcon
    set D := s.sup (fun i => (f i).totalDegree) with hDdef
    have hD : 6 < D := lt_of_lt_of_le hgt (le_sup (f := fun i => (f i).totalDegree) hi0)
    have hle : ∀ i ∈ s, (f i).totalDegree ≤ D := fun i hi =>
      le_sup (f := fun i => (f i).totalDegree) hi
    have h2D : homogeneousComponent (D + D) P =
        ∑ i ∈ s, homogeneousComponent D (f i) ^ 2 := by
      rw [H, map_sum]
      apply sum_congr rfl
      intro i hi
      rw [sq, sq, hc_mul _ _ _ _ (hle i hi) (hle i hi)]
    have h0 : homogeneousComponent (D + D) P = 0 := by
      rw [homogeneousComponent_of_mem hPm, if_neg (by omega)]
    rw [h0] at h2D
    have hz := sos_eq_zero s _ h2D.symm
    obtain ⟨j, hj, hjD⟩ := exists_mem_eq_sup s ⟨i0, hi0⟩ (fun i => (f i).totalDegree)
    have hfj : f j ≠ 0 := by
      intro h
      rw [h, totalDegree_zero] at hjD
      omega
    apply hc_top_ne_zero (f j) hfj
    rw [← hjD]
    exact hz j hj
  have := congrArg (homogeneousComponent 12) H
  rw [homogeneousComponent_of_mem hPm, if_pos rfl, map_sum] at this
  rw [this]
  apply sum_congr rfl
  intro i hi
  rw [sq, sq, show (12 : ℕ) = 6 + 6 from rfl, hc_mul _ _ _ _ (hdeg i hi) (hdeg i hi)]

end Reduction

lemma M_isHomogeneous (n k : ℕ) : (M n k).IsHomogeneous k :=
  IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow i k)

lemma num_isHomogeneous (n : ℕ) (r : ℕ) [r.AtLeastTwo] :
    (OfNat.ofNat r : MvPolynomial (Fin n) ℝ).IsHomogeneous 0 := by
  have := isHomogeneous_C (Fin n) (OfNat.ofNat r : ℝ)
  rwa [map_ofNat] at this

lemma Q_isHomogeneous (n : ℕ) : (Q n).IsHomogeneous 12 := by
  have h2 := M_isHomogeneous n 2
  have h4 := M_isHomogeneous n 4
  have h6 := M_isHomogeneous n 6
  have a1 : (M n 2 ^ 3).IsHomogeneous 6 := by simpa using h2.pow 3
  have a2 : (5 * M n 2 * M n 4).IsHomogeneous 6 := by
    simpa using ((num_isHomogeneous n 5).mul h2).mul h4
  have a3 : (6 * M n 6).IsHomogeneous 6 := by simpa using (num_isHomogeneous n 6).mul h6
  have b2 : (7 * M n 2 * M n 4).IsHomogeneous 6 := by
    simpa using ((num_isHomogeneous n 7).mul h2).mul h4
  have b3 : (12 * M n 6).IsHomogeneous 6 := by simpa using (num_isHomogeneous n 12).mul h6
  have F1 := (a1.sub a2).add a3
  have F2 := (a1.sub b2).add b3
  simpa [Q] using F1.mul F2

/-! ## Part (b): the separating functional -/

def ytab : List ℕ → ℤ
%%YTAB%%
  | _ => 0

/-- Moment values: zero unless all exponents are even with sum 12; symmetric in the variables. -/
def Yz (a b c d : ℕ) : ℤ :=
  if a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0 ∧ a + b + c + d = 12 then
    ytab ([a, b, c, d].insertionSort (· ≤ ·))
  else 0

def Y (v : Fin 4 →₀ ℕ) : ℝ := (Yz (v 0) (v 1) (v 2) (v 3) : ℝ)

/-- The linear functional `L(x^v) = Y v`. -/
def Lf (p : MvPolynomial (Fin 4) ℝ) : ℝ := Finsupp.sum p.coeff (fun v r => r * Y v)

lemma Lf_add (p q : MvPolynomial (Fin 4) ℝ) : Lf (p + q) = Lf p + Lf q := by
  unfold Lf
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma Lf_zero : Lf 0 = 0 := by simp [Lf]

def LfHom : MvPolynomial (Fin 4) ℝ →+ ℝ where
  toFun := Lf
  map_zero' := Lf_zero
  map_add' := Lf_add

lemma Lf_monomial (v : Fin 4 →₀ ℕ) (r : ℝ) : Lf (monomial v r) = r * Y v := by
  unfold Lf
  exact sum_monomial_eq (zero_mul _)

lemma Lf_sum {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial (Fin 4) ℝ) :
    Lf (∑ i ∈ s, p i) = ∑ i ∈ s, Lf (p i) :=
  map_sum LfHom p s

lemma fs_eq (a b c d : ℕ) :
    Finsupp.single (0 : Fin 4) a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d =
      Finsupp.equivFunOnFinite.symm ![a, b, c, d] := by
  ext k
  fin_cases k <;> simp [Finsupp.single_apply]

lemma mon_eq (r : ℝ) (a b c d : ℕ) :
    C r * (X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d) =
      monomial (Finsupp.equivFunOnFinite.symm ![a, b, c, d]) r := by
  simp only [X_pow_eq_monomial, monomial_mul, C_mul_monomial, mul_one]
  rw [fs_eq]

lemma Y_eqv (a b c d : ℕ) : Y (Finsupp.equivFunOnFinite.symm ![a, b, c, d]) = Yz a b c d := by
  simp [Y]

lemma Q4_expand : Q 4 =
    %%Q4EXP%% := by
  simp only [Q, M, Fin.sum_univ_four]
  simp only [map_neg, map_ofNat, map_one]
  ring

lemma Lf_Q4 : Lf (Q 4) = -192 := by
  rw [Q4_expand]
  simp only [mon_eq, Lf_add, Lf_monomial, Y_eqv]
  norm_num [Yz, ytab, List.insertionSort, List.orderedInsert]

/-! ### The 84 sextic monomials and the block certificate -/

def eL : List (List ℕ) := %%EL%%

def e (i : Fin 84) (k : Fin 4) : ℕ := (eL.getD i []).getD k 0

def E (i : Fin 84) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm (e i)

def blkL : List ℕ := %%BLKL%%
def blk (i : Fin 84) : ℕ := blkL.getD i 0
def offL : List ℕ := %%OFFL%%
def uL : List (List ℤ) := %%UL%%
def U (k i : Fin 84) : ℤ :=
  if blk k = blk i then (uL.getD k []).getD (i.val - offL.getD (blk i) 0) 0 else 0
def WL : List ℕ := %%WL%%
def W (k : Fin 84) : ℕ := WL.getD k 0
def NbL : List ℕ := %%NBL%%
def Nb (b : ℕ) : ℕ := NbL.getD b 0

def A (i j : Fin 84) : ℤ := Yz (e i 0 + e j 0) (e i 1 + e j 1) (e i 2 + e j 2) (e i 3 + e j 3)

lemma cover7 : ∀ a b c d : Fin 7, a.val + b.val + c.val + d.val = 6 →
    ∃ i : Fin 84, e i 0 = a.val ∧ e i 1 = b.val ∧ e i 2 = c.val ∧ e i 3 = d.val := by
  decide +kernel

lemma cover : ∀ a < 7, ∀ b < 7, ∀ c < 7, ∀ d < 7, a + b + c + d = 6 →
    ∃ i : Fin 84, e i 0 = a ∧ e i 1 = b ∧ e i 2 = c ∧ e i 3 = d := by
  intro a ha b hb c hc d hd h
  exact cover7 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ h

lemma blk_lt : ∀ i : Fin 84, blk i < 8 := by
  decide +kernel

lemma e_inj : ∀ i j : Fin 84, e i 0 = e j 0 → e i 1 = e j 1 → e i 2 = e j 2 →
    e i 3 = e j 3 → i = j := by
  decide +kernel

lemma A_cross : ∀ i j : Fin 84, blk i ≠ blk j → A i j = 0 := by
  decide +kernel

lemma A_block : ∀ i j : Fin 84, blk i = blk j →
    (Nb (blk i) : ℤ) * A i j =
      ∑ k ∈ univ.filter (fun k => blk k = blk i), (W k : ℤ) * U k i * U k j := by
  decide +kernel

lemma Nb_pos : ∀ i : Fin 84, 0 < Nb (blk i) := by
  decide +kernel

lemma E_inj : Function.Injective E := by
  intro i j h
  have h' : ∀ k, e i k = e j k := fun k => by
    have := congrArg (fun v : Fin 4 →₀ ℕ => v k) h
    simpa [E] using this
  exact e_inj i j (h' 0) (h' 1) (h' 2) (h' 3)

lemma mem_range_E (v : Fin 4 →₀ ℕ) (hv : v.degree = 6) : ∃ i, E i = v := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hv
  obtain ⟨i, h0, h1, h2, h3⟩ := cover (v 0) (by omega) (v 1) (by omega) (v 2) (by omega)
    (v 3) (by omega) hv
  refine ⟨i, ?_⟩
  ext k
  fin_cases k <;> simp [E, h0, h1, h2, h3]

lemma decomp (h : MvPolynomial (Fin 4) ℝ) (hh : h.IsHomogeneous 6) :
    h = ∑ i, monomial (E i) (h.coeff (E i)) := by
  conv_lhs => rw [h.as_sum]
  rw [← Finset.sum_image (f := fun v => monomial v (h.coeff v)) (fun i _ j _ hij => E_inj hij)]
  apply Finset.sum_subset
  · intro v hv
    have hd : v.degree = 6 := by
      have := hh (mem_support_iff.1 hv)
      rw [Finsupp.degree_eq_weight_one]
      exact this
    obtain ⟨i, rfl⟩ := mem_range_E v hd
    exact mem_image_of_mem _ (mem_univ _)
  · intro v _ hv
    rw [notMem_support_iff.1 hv, monomial_zero]

lemma Lsq (c : Fin 84 → ℝ) :
    Lf ((∑ i, monomial (E i) (c i)) ^ 2) = ∑ i, ∑ j, c i * c j * (A i j : ℝ) := by
  rw [sq, Finset.sum_mul_sum, Lf_sum]
  apply sum_congr rfl
  intro i _
  rw [Lf_sum]
  apply sum_congr rfl
  intro j _
  rw [monomial_mul, Lf_monomial]
  simp [Y, A, E]

lemma qf_block_nonneg {ι : Type*} (R : Finset ι) (A' : ι → ι → ℤ) (W' : ι → ℕ)
    (U' : ι → ι → ℤ) (N : ℕ) (hN : 0 < N)
    (h : ∀ i ∈ R, ∀ j ∈ R, (N : ℤ) * A' i j = ∑ k ∈ R, (W' k : ℤ) * U' k i * U' k j)
    (c : ι → ℝ) : 0 ≤ ∑ i ∈ R, ∑ j ∈ R, c i * c j * (A' i j : ℝ) := by
  have h' : ∀ i ∈ R, ∀ j ∈ R,
      (N : ℝ) * (A' i j : ℝ) = ∑ k ∈ R, (W' k : ℝ) * U' k i * U' k j := by
    intro i hi j hj
    exact_mod_cast h i hi j hj
  have key : (N : ℝ) * ∑ i ∈ R, ∑ j ∈ R, c i * c j * (A' i j : ℝ) =
      ∑ k ∈ R, (W' k : ℝ) * (∑ i ∈ R, (U' k i : ℝ) * c i) ^ 2 := by
    calc (N : ℝ) * ∑ i ∈ R, ∑ j ∈ R, c i * c j * (A' i j : ℝ)
        = ∑ i ∈ R, ∑ j ∈ R, c i * c j * ((N : ℝ) * A' i j) := by
          rw [mul_sum]; refine sum_congr rfl (fun i _ => ?_)
          rw [mul_sum]; refine sum_congr rfl (fun j _ => ?_); ring
      _ = ∑ i ∈ R, ∑ j ∈ R, ∑ k ∈ R, c i * c j * ((W' k : ℝ) * U' k i * U' k j) := by
          refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
          rw [h' i hi j hj, mul_sum]
      _ = ∑ i ∈ R, ∑ k ∈ R, ∑ j ∈ R, c i * c j * ((W' k : ℝ) * U' k i * U' k j) := by
          refine sum_congr rfl (fun i _ => ?_)
          exact sum_comm
      _ = ∑ k ∈ R, ∑ i ∈ R, ∑ j ∈ R, c i * c j * ((W' k : ℝ) * U' k i * U' k j) := sum_comm
      _ = ∑ k ∈ R, ∑ i ∈ R, ∑ j ∈ R, (W' k : ℝ) * ((U' k i : ℝ) * c i) * ((U' k j : ℝ) * c j) := by
          refine sum_congr rfl (fun k _ => sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_)))
          ring
      _ = ∑ k ∈ R, (W' k : ℝ) * (∑ i ∈ R, (U' k i : ℝ) * c i) ^ 2 := by
          refine sum_congr rfl (fun k _ => ?_)
          rw [sq, sum_mul_sum, mul_sum]
          refine sum_congr rfl (fun i _ => ?_)
          rw [mul_sum]
          refine sum_congr rfl (fun j _ => ?_)
          ring
  have hR : 0 ≤ ∑ k ∈ R, (W' k : ℝ) * (∑ i ∈ R, (U' k i : ℝ) * c i) ^ 2 :=
    sum_nonneg (fun k _ => by positivity)
  rw [← key] at hR
  exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hN)).1 hR

lemma qf_nonneg (c : Fin 84 → ℝ) : 0 ≤ ∑ i, ∑ j, c i * c j * (A i j : ℝ) := by
  set R : ℕ → Finset (Fin 84) := fun b => univ.filter (fun k => blk k = b)
  have inner : ∀ i, ∑ j, c i * c j * (A i j : ℝ) = ∑ j ∈ R (blk i), c i * c j * (A i j : ℝ) := by
    intro i
    symm
    apply Finset.sum_subset (subset_univ _)
    intro j _ hj
    have : blk j ≠ blk i := by simpa [R] using hj
    rw [A_cross i j (Ne.symm this)]; simp
  simp_rw [inner]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range 8) (g := blk)
    (fun i _ => mem_range.2 (blk_lt i))]
  apply sum_nonneg
  intro b _
  have hrw : ∑ i ∈ univ.filter (fun i => blk i = b), ∑ j ∈ R (blk i), c i * c j * (A i j : ℝ) =
      ∑ i ∈ R b, ∑ j ∈ R b, c i * c j * (A i j : ℝ) := by
    apply sum_congr rfl
    intro i hi
    have : blk i = b := by simpa using hi
    rw [this]
  rw [hrw]
  by_cases hb : (R b).Nonempty
  · obtain ⟨i0, hi0⟩ := hb
    have hi0b : blk i0 = b := by simpa [R] using hi0
    apply qf_block_nonneg (R b) A W U (Nb b) (hi0b ▸ Nb_pos i0)
    intro i hi j hj
    have hib : blk i = b := by simpa [R] using hi
    have hjb : blk j = b := by simpa [R] using hj
    have := A_block i j (hib.trans hjb.symm)
    rw [hib] at this
    exact this
  · rw [Finset.not_nonempty_iff_eq_empty.1 hb]; simp

lemma Lf_sq_nonneg (h : MvPolynomial (Fin 4) ℝ) (hh : h.IsHomogeneous 6) : 0 ≤ Lf (h ^ 2) := by
  rw [decomp h hh, Lsq]
  exact qf_nonneg _

theorem Q4_not_sos {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 4) ℝ) :
    Q 4 ≠ ∑ i ∈ s, f i ^ 2 := by
  intro H
  have H' := reduce (Q 4) (Q_isHomogeneous 4) s f H
  have h1 := congrArg Lf H'
  rw [Lf_Q4, Lf_sum] at h1
  have : 0 ≤ ∑ i ∈ s, Lf (homogeneousComponent 6 (f i) ^ 2) :=
    sum_nonneg (fun i _ => Lf_sq_nonneg _ (homogeneousComponent_isHomogeneous 6 _))
  linarith

/-- Main theorem: `Q₃` is a sum of squares and `Q₄` is not. -/
theorem main :
    (∃ (k : ℕ) (f : Fin k → MvPolynomial (Fin 3) ℝ), Q 3 = ∑ i, f i ^ 2) ∧
    (∀ (k : ℕ) (f : Fin k → MvPolynomial (Fin 4) ℝ), Q 4 ≠ ∑ i, f i ^ 2) :=
  ⟨Q3_sos, fun _ f => Q4_not_sos univ f⟩

end

end EvenSymDodecic
