import KunzerWirsing.Eisenstein
open Polynomial IntermediateField Module

set_option linter.unusedSectionVars false

namespace KW

variable (K : Type) [Field K] (p ρ : ℕ) [hp : Fact p.Prime] [CharP K p]

local notation "F" => RatFunc K
local notation "ι" => algebraMap (R K) (RatFunc K)

variable {L : Type} [Field L] [Algebra (RatFunc K) L]

/-- A tower `ϖ_1 = Y`, `g(ϖ_{n+1}) = ϖ_n` (`n ≥ 1`) in an extension `L` of `F_q(Y)`. -/
def IsTower (ϖ : ℕ → L) : Prop :=
  ϖ 1 = algebraMap F L (ι X) ∧ ∀ n, 1 ≤ n → aeval (ϖ (n + 1)) ((g K p ρ).map ι) = ϖ n

lemma aeval_h {ϖ : ℕ → L} (hT : IsTower K p ρ ϖ) (m : ℕ) (hm : 1 ≤ m) (i : ℕ) :
    aeval (ϖ (m + i)) ((h K p ρ i).map ι) = ϖ m := by
  induction i with
  | zero => simp [h]
  | succ i ih =>
    simp only [h]
    rw [Polynomial.map_comp, aeval_comp, show m + (i + 1) = (m + i) + 1 by omega,
      hT.2 (m + i) (by omega), ih]

lemma aeval_μ0 {ϖ : ℕ → L} (hT : IsTower K p ρ ϖ) (i : ℕ) :
    aeval (ϖ (1 + i)) ((μ0 K p ρ i).map ι) = 0 := by
  unfold μ0 Yc
  rw [Polynomial.map_sub, map_C, aeval_sub, aeval_C, aeval_h K p ρ hT 1 le_rfl, hT.1, sub_self]

/-- `μ_{ϖ_{1+i}, F_q(Y)} = h_i(X) - Y`. -/
theorem minpoly_base (hρ : 1 ≤ ρ) {ϖ : ℕ → L} (hT : IsTower K p ρ ϖ) (i : ℕ) :
    minpoly F (ϖ (1 + i)) = (μ0 K p ρ i).map ι :=
  (minpoly.eq_of_irreducible_of_monic (μ0_irreducible_ratFunc K p ρ hρ i)
    (aeval_μ0 K p ρ hT i) ((μ0_monic K p ρ hρ i).1.map _)).symm

lemma isIntegral_ϖ (hρ : 1 ≤ ρ) {ϖ : ℕ → L} (hT : IsTower K p ρ ϖ) (i : ℕ) :
    IsIntegral F (ϖ (1 + i)) :=
  ⟨_, (μ0_monic K p ρ hρ i).1.map _, by rw [← aeval_def]; exact aeval_μ0 K p ρ hT i⟩

theorem finrank_base (hρ : 1 ≤ ρ) {ϖ : ℕ → L} (hT : IsTower K p ρ ϖ) (i : ℕ) :
    finrank F F⟮ϖ (1 + i)⟯ = (p ^ ρ) ^ i := by
  rw [adjoin.finrank (isIntegral_ϖ K p ρ hρ hT i), minpoly_base K p ρ hρ hT,
    (μ0_monic K p ρ hρ i).1.natDegree_map, (μ0_monic K p ρ hρ i).2]


/-- **Lemma 6.8 of the paper, for this tower**: for `m ≥ 1`, the minimal polynomial of `ϖ_{m+i}`
over `E_m = F_q(Y)(ϖ_m)` is `h_i(X) - ϖ_m`. -/
theorem minpoly_rel (hρ : 1 ≤ ρ) {ϖ : ℕ → L} (hT : IsTower K p ρ ϖ) (m : ℕ) (hm : 1 ≤ m)
    (i : ℕ) :
    minpoly F⟮ϖ m⟯ (ϖ (m + i)) =
      ((h K p ρ i).map ι).map (algebraMap F F⟮ϖ m⟯) - C (AdjoinSimple.gen F (ϖ m)) := by
  have hq := q_ge p ρ hρ
  obtain ⟨hhm, hhd⟩ := h_monic K p ρ hρ i
  set E := F⟮ϖ m⟯
  set x := ϖ (m + i)
  set Q : E[X] := ((h K p ρ i).map ι).map (algebraMap F E) - C (AdjoinSimple.gen F (ϖ m))
  have hpos : 0 < (p ^ ρ) ^ i := pow_pos (by omega) _
  have hQd0 : (((h K p ρ i).map ι).map (algebraMap F E)).natDegree = (p ^ ρ) ^ i := by
    rw [(hhm.map _).natDegree_map, hhm.natDegree_map, hhd]
  have hQm : Q.Monic := by
    refine ((hhm.map _).map _).sub_of_left (lt_of_le_of_lt degree_C_le ?_)
    rw [degree_eq_natDegree ((hhm.map _).map _).ne_zero, hQd0]; exact_mod_cast hpos
  have hQd : Q.natDegree = (p ^ ρ) ^ i := by rw [natDegree_sub_C, hQd0]
  have hQx : aeval x Q = 0 := by
    simp only [Q, aeval_sub, aeval_C, aeval_map_algebraMap, x, aeval_h K p ρ hT m hm i]
    simp [E]
  -- degrees
  have hm' : m = 1 + (m - 1) := by omega
  have hmi : m + i = 1 + (m - 1 + i) := by omega
  have hxF : IsIntegral F x := by
    have := isIntegral_ϖ K p ρ hρ hT (m - 1 + i); rwa [← hmi] at this
  have hyx : ϖ m ∈ F⟮x⟯ := by
    rw [← aeval_h K p ρ hT m hm i]
    have hx : x ∈ (F⟮x⟯).toSubalgebra := mem_adjoin_simple_self F x
    rw [show ϖ (m + i) = x from rfl, ← coe_aeval_mk_apply (S := (F⟮x⟯).toSubalgebra) (x := x) (h := hx)]
    exact (aeval (⟨x, hx⟩ : (F⟮x⟯).toSubalgebra) ((h K p ρ i).map ι)).2
  have hle : E ≤ F⟮x⟯ := adjoin_simple_le_iff.mpr hyx
  have h1 := finrank_bot_mul_relfinrank hle
  have hE : finrank F E = (p ^ ρ) ^ (m - 1) := by
    have := finrank_base K p ρ hρ hT (m - 1); rwa [← hm'] at this
  have hX : finrank F F⟮x⟯ = (p ^ ρ) ^ (m - 1) * (p ^ ρ) ^ i := by
    have := finrank_base K p ρ hρ hT (m - 1 + i); rwa [← hmi, pow_add] at this
  rw [relfinrank_eq_finrank_of_le hle, extendScalars_adjoin hle,
    adjoin.finrank (hxF.tower_top), hE, hX] at h1
  have hdeg : (minpoly E x).natDegree = (p ^ ρ) ^ i :=
    Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < p ^ ρ) _) h1
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxF.tower_top) hQm
    (minpoly.dvd E x hQx) (by rw [hQd, hdeg])).symm

/-- **The paper's tower is such a tower.** Take Carlitz torsion points `θ_n` with
`θ_1 ≠ 0`, `θ_1^q + Y θ_1 = 0` and `θ_{n+1}^q + Y θ_{n+1} = θ_n`, and put
`ϖ_n = -θ_n^(q-1)` (Section 6.4 of the paper). Then `ϖ_1 = Y` and `g(ϖ_{n+1}) = ϖ_n`. -/
theorem carlitz_isTower (hp2 : p ≠ 2) (hρ : 1 ≤ ρ) (θ : ℕ → L) (h1 : θ 1 ≠ 0)
    (h1' : θ 1 ^ (p ^ ρ) + algebraMap F L (ι X) * θ 1 = 0)
    (hs : ∀ n, 1 ≤ n → θ (n + 1) ^ (p ^ ρ) + algebraMap F L (ι X) * θ (n + 1) = θ n) :
    IsTower K p ρ (fun n => -θ n ^ (p ^ ρ - 1)) := by
  have hq := q_ge p ρ hρ
  refine ⟨?_, fun n hn => ?_⟩
  · have : θ 1 * (θ 1 ^ (p ^ ρ - 1) + algebraMap F L (ι X)) = 0 := by
      rw [mul_add, ← pow_succ', show p ^ ρ - 1 + 1 = p ^ ρ by omega, mul_comm (θ 1)]; exact h1'
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h h1
    · simp only; linear_combination -h
  · have key := congrArg (fun f => aeval (θ (n + 1)) (f.map ι)) (g_comp_T K p ρ hp2 hρ)
    simp only [Polynomial.map_comp, aeval_comp, Polynomial.map_neg, Polynomial.map_pow,
      T, φ, Yc, Polynomial.map_add, Polynomial.map_mul, map_X, map_C,
      map_add, map_mul, map_pow, aeval_X, aeval_C, Polynomial.map_X, map_neg] at key
    simp only
    rw [key, hs n hn]

/-- Such towers exist (in an algebraic closure of `F_q(Y)`). -/
theorem exists_tower (hρ : 1 ≤ ρ) :
    ∃ ϖ : ℕ → AlgebraicClosure F, IsTower K p ρ ϖ := by
  have hq := q_ge p ρ hρ
  set Lc := AlgebraicClosure F
  set G : Lc[X] := ((g K p ρ).map ι).map (algebraMap F Lc)
  have hG : G.natDegree = p ^ ρ := by
    rw [((g_monic K p ρ).map _).natDegree_map, (g_monic K p ρ).natDegree_map, g_natDegree K p ρ hρ]
  have hGd : G.degree = ((p ^ ρ : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree (((g_monic K p ρ).map _).map _).ne_zero, hG]
  have h0 : (0 : WithBot ℕ) < ((p ^ ρ : ℕ) : WithBot ℕ) := by
    exact_mod_cast (show 0 < p ^ ρ by omega)
  have hroot : ∀ y : Lc, ∃ x, eval x (G - C y) = 0 := fun y => by
    have hd : (G - C y).degree ≠ 0 := by
      rw [degree_sub_C (by rw [hGd]; exact h0), hGd]; exact ne_of_gt h0
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
    exact ⟨x, hx⟩
  let ϖ : ℕ → Lc := fun n => Nat.rec (algebraMap F Lc (ι X))
    (fun _ y => Classical.choose (hroot y)) (n - 1)
  refine ⟨ϖ, rfl, fun n hn => ?_⟩
  have hn' : n + 1 - 1 = (n - 1) + 1 := by omega
  have := Classical.choose_spec (hroot (ϖ n))
  rw [eval_sub, eval_C, sub_eq_zero, eval_map_algebraMap] at this
  simp only [ϖ, hn'] 
  exact this

/-- **The paper's coefficients `a_{i,j}` are the coefficients of `h_i`.** For the Carlitz tower
of Section 6.4, `m ≥ 1` and `j ≥ 1`, the coefficient of `X^j` in `μ_{ϖ_{m+i}, E_m}` is the
polynomial `[X^j] h_i ∈ F_q[Y]`, viewed in `E_m = F_q(Y)(ϖ_m)`. -/
theorem coeff_minpoly_carlitz (hp2 : p ≠ 2) (hρ : 1 ≤ ρ) (θ : ℕ → L) (h1 : θ 1 ≠ 0)
    (h1' : θ 1 ^ (p ^ ρ) + algebraMap F L (ι X) * θ 1 = 0)
    (hs : ∀ n, 1 ≤ n → θ (n + 1) ^ (p ^ ρ) + algebraMap F L (ι X) * θ (n + 1) = θ n)
    (m : ℕ) (hm : 1 ≤ m) (i j : ℕ) (hj : 1 ≤ j) :
    (minpoly F⟮-θ m ^ (p ^ ρ - 1)⟯ (-θ (m + i) ^ (p ^ ρ - 1))).coeff j =
      algebraMap F F⟮-θ m ^ (p ^ ρ - 1)⟯ (ι ((h K p ρ i).coeff j)) := by
  have hT := carlitz_isTower K p ρ hp2 hρ θ h1 h1' hs
  have := minpoly_rel K p ρ hρ hT m hm i
  rw [this, coeff_sub, coeff_C_of_ne_zero (by omega), sub_zero, coeff_map, coeff_map]

end KW
