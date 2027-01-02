import Mathlib

open Real Finset

namespace MLL

/-- Variable `v` of cell `x`, cells ordered by 4 x₁ + 2 x₂ + x₃. -/
def bit (v : Fin 3) (x : Fin 8) : Bool := Nat.testBit x.val (2 - v.val)

/-- cells `x`, `z` agree on the margin `M`. -/
def agree (M : Finset (Fin 3)) (x z : Fin 8) : Bool := decide (∀ v ∈ M, bit v x = bit v z)

/-- `(-1)^{|x_L|}`. -/
def sgn (L : Finset (Fin 3)) (x : Fin 8) : ℝ := (-1) ^ (L.filter (fun v => bit v x = true)).card

/-- marginal mass of the margin cell of `x`: `q_M(x_M)`. -/
def ell (M : Finset (Fin 3)) (x : Fin 8) : (Fin 8 → ℝ) →ₗ[ℝ] ℝ :=
  ∑ z, if agree M x z then LinearMap.proj z else 0

/-- Marginal log-linear parameter `λ_L^M = 2^{-|M|} Σ_{x_M} (-1)^{|x_L|} log p_M(x_M)`,
written as the average over all 8 full cells (each margin cell has `2^{3-|M|}` extensions). -/
noncomputable def lam (L M : Finset (Fin 3)) (q : Fin 8 → ℝ) : ℝ :=
  (1 / 8) * ∑ x, sgn L x * Real.log (ell M x q)

/-- The parameterization: margin 1: effect 1; 12: 12; 13: 13; 23: 2, 23; 123: 3, 123. -/
def effs : Fin 7 → Finset (Fin 3) × Finset (Fin 3) :=
  ![({0}, {0}), ({1}, {1, 2}), ({2}, {0, 1, 2}), ({0, 1}, {0, 1}), ({0, 2}, {0, 2}),
    ({1, 2}, {1, 2}), ({0, 1, 2}, {0, 1, 2})]

noncomputable def lamP (q : Fin 8 → ℝ) (i : Fin 7) : ℝ := lam (effs i).1 (effs i).2 q

/-- Completeness: every non-empty effect occurs exactly once, always inside its margin. -/
theorem complete :
    (∀ i, (effs i).1 ⊆ (effs i).2) ∧ Function.Injective (fun i => (effs i).1) ∧
    ∀ L : Finset (Fin 3), L.Nonempty → ∃ i, (effs i).1 = L := by
  refine ⟨by decide, by decide, ?_⟩
  intro L hL
  revert L
  decide

/-- Non-hierarchical: effect 3 sits in margin 123 although margins 13 and 23 contain it. -/
example : (effs 2).1 = {2} ∧ (effs 2).2 = {0, 1, 2} := by decide

noncomputable def dlam (L M : Finset (Fin 3)) (q : Fin 8 → ℝ) : (Fin 8 → ℝ) →ₗ[ℝ] ℝ :=
  ∑ x, (sgn L x / (8 * ell M x q)) • ell M x

lemma self_le (M : Finset (Fin 3)) (x : Fin 8) (q : Fin 8 → ℝ) (hq : ∀ z, 0 < q z) :
    0 < ell M x q := by
  simp only [ell, LinearMap.sum_apply]
  have hx : agree M x x = true := by simp [agree]
  calc (0:ℝ) < q x := hq x
    _ ≤ ∑ z, (if agree M x z then LinearMap.proj z else (0 : (Fin 8 → ℝ) →ₗ[ℝ] ℝ)) q := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      simp only [hx, ite_true, LinearMap.proj_apply]
      have : 0 ≤ ∑ z ∈ univ.erase x,
          (if agree M x z then LinearMap.proj z else (0 : (Fin 8 → ℝ) →ₗ[ℝ] ℝ)) q := by
        apply Finset.sum_nonneg; intro z _
        split_ifs <;> simp [(hq z).le]
      linarith

lemma hasDerivAt_lam (L M : Finset (Fin 3)) (q v : Fin 8 → ℝ) (hq : ∀ x, 0 < ell M x q) :
    HasDerivAt (fun t : ℝ => lam L M (q + t • v)) (dlam L M q v) 0 := by
  have h : ∀ x, HasDerivAt (fun t : ℝ => sgn L x * Real.log (ell M x (q + t • v)))
      (sgn L x * (ell M x v / ell M x q)) 0 := by
    intro x
    have e : (fun t : ℝ => sgn L x * Real.log (ell M x (q + t • v))) =
        fun t => sgn L x * Real.log (ell M x q + t * ell M x v) := by
      funext t; simp [map_add, map_smul]
    have h1 : HasDerivAt (fun t : ℝ => ell M x q + t * ell M x v) (ell M x v) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (ell M x v)).const_add (ell M x q)
    have h2 := h1.log (by simpa using (hq x).ne')
    rw [e]
    simpa using h2.const_mul (sgn L x)
  have := (HasDerivAt.sum (u := univ) (fun x _ => h x)).const_mul (1 / 8 : ℝ)
  convert this using 1
  · funext t; simp [lam, Finset.sum_apply]
  · simp only [dlam, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro x _
    have := (hq x).ne'
    field_simp

noncomputable def Jac (q : Fin 8 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  fun i j => dlam (effs i).1 (effs i).2 q (Pi.single (Fin.castSucc j) 1)

/-! Rational shadows, for exact computation. -/
def sgnQ (L : Finset (Fin 3)) (x : Fin 8) : ℚ := (-1) ^ (L.filter (fun v => bit v x = true)).card
def ellQ (M : Finset (Fin 3)) (x : Fin 8) (q : Fin 8 → ℚ) : ℚ := ∑ z, if agree M x z then q z else 0
def dlamQ (L M : Finset (Fin 3)) (q v : Fin 8 → ℚ) : ℚ := ∑ x, sgnQ L x / (8 * ellQ M x q) * ellQ M x v
def JacQ (q : Fin 8 → ℚ) : Matrix (Fin 7) (Fin 7) ℚ :=
  fun i j => dlamQ (effs i).1 (effs i).2 q (fun z => if z = Fin.castSucc j then 1 else 0)

def LAQ : Matrix (Fin 7) (Fin 7) ℚ :=
  !![(1/1 : ℚ), 0, 0, 0, 0, 0, 0;
    (4/3 : ℚ), (1/1 : ℚ), 0, 0, 0, 0, 0;
    (2/1 : ℚ), (4/1 : ℚ), (1/1 : ℚ), 0, 0, 0, 0;
    (1/1 : ℚ), 0, (-5/18 : ℚ), (1/1 : ℚ), 0, 0, 0;
    (1/1 : ℚ), (3/1 : ℚ), (8/9 : ℚ), (-1/2 : ℚ), (1/1 : ℚ), 0, 0;
    (4/3 : ℚ), (3/1 : ℚ), (16/27 : ℚ), (26/3 : ℚ), (-956/129 : ℚ), (1/1 : ℚ), 0;
    (2/1 : ℚ), (4/1 : ℚ), (22/27 : ℚ), (29/3 : ℚ), (-914/129 : ℚ), (1539/1360 : ℚ), (1/1 : ℚ)]

def UAQ : Matrix (Fin 7) (Fin 7) ℚ :=
  !![(1/16 : ℚ), (1/16 : ℚ), (1/16 : ℚ), (1/16 : ℚ), (-1/16 : ℚ), (-1/16 : ℚ), (-1/16 : ℚ);
    0, (-1/24 : ℚ), (-2/15 : ℚ), (-5/24 : ℚ), (1/6 : ℚ), (1/8 : ℚ), (1/30 : ℚ);
    0, 0, (9/20 : ℚ), (7/12 : ℚ), (-23/48 : ℚ), (-5/12 : ℚ), (13/240 : ℚ);
    0, 0, 0, (1/27 : ℚ), (-521/4320 : ℚ), (-223/2160 : ℚ), (139/864 : ℚ);
    0, 0, 0, 0, (-43/320 : ℚ), (11/160 : ℚ), (-13/192 : ℚ);
    0, 0, 0, 0, 0, (170/129 : ℚ), (-772/387 : ℚ);
    0, 0, 0, 0, 0, 0, (1423/6120 : ℚ)]

def JAQ : Matrix (Fin 7) (Fin 7) ℚ :=
  !![(1/16 : ℚ), (1/16 : ℚ), (1/16 : ℚ), (1/16 : ℚ), (-1/16 : ℚ), (-1/16 : ℚ), (-1/16 : ℚ);
    (1/12 : ℚ), (1/24 : ℚ), (-1/20 : ℚ), (-1/8 : ℚ), (1/12 : ℚ), (1/24 : ℚ), (-1/20 : ℚ);
    (1/8 : ℚ), (-1/24 : ℚ), (1/24 : ℚ), (-1/8 : ℚ), (1/16 : ℚ), (-1/24 : ℚ), (1/16 : ℚ);
    (1/16 : ℚ), (1/16 : ℚ), (-1/16 : ℚ), (-1/16 : ℚ), (-1/20 : ℚ), (-1/20 : ℚ), (1/12 : ℚ);
    (1/16 : ℚ), (-1/16 : ℚ), (1/16 : ℚ), (-1/16 : ℚ), (-1/16 : ℚ), (1/16 : ℚ), (-1/16 : ℚ);
    (1/12 : ℚ), (-1/24 : ℚ), (-1/20 : ℚ), (1/8 : ℚ), (1/12 : ℚ), (-1/24 : ℚ), (-1/20 : ℚ);
    (1/8 : ℚ), (-1/24 : ℚ), (-1/24 : ℚ), (1/8 : ℚ), (-1/16 : ℚ), (1/24 : ℚ), (1/16 : ℚ)]

def LBQ : Matrix (Fin 7) (Fin 7) ℚ :=
  !![(1/1 : ℚ), 0, 0, 0, 0, 0, 0;
    (61/3 : ℚ), (1/1 : ℚ), 0, 0, 0, 0, 0;
    (61/2 : ℚ), (3333/2140 : ℚ), (1/1 : ℚ), 0, 0, 0, 0;
    (61/101 : ℚ), 0, (-5221600/4651353 : ℚ), (1/1 : ℚ), 0, 0, 0;
    (61/21 : ℚ), (13420/75649 : ℚ), (5441200/4651353 : ℚ), (-129649/137191 : ℚ), (1/1 : ℚ), 0, 0;
    (61/3 : ℚ), (113/107 : ℚ), (8920/24123 : ℚ), (-47809461/92055161 : ℚ), (2913667236662/2571865972555 : ℚ), (1/1 : ℚ), 0;
    (61/2 : ℚ), (3333/2140 : ℚ), (53/2193 : ℚ), (-19638339/16737302 : ℚ), (2536579293066/233805997505 : ℚ), (-2339898221221/338808619418 : ℚ), (1/1 : ℚ)]

def UBQ : Matrix (Fin 7) (Fin 7) ℚ :=
  !![(5/61 : ℚ), (5/61 : ℚ), (5/61 : ℚ), (5/61 : ℚ), (-5/116 : ℚ), (-5/116 : ℚ), (-5/116 : ℚ);
    0, (-107/66 : ℚ), (-223/132 : ℚ), (-40/21 : ℚ), (295/116 : ℚ), (3529/3828 : ℚ), (817/957 : ℚ);
    0, 0, (2193/8560 : ℚ), (-1523/749 : ℚ), (-69317/49648 : ℚ), (-92139/248240 : ℚ), (-123/49648 : ℚ);
    0, 0, 0, (-83686510/32559471 : ℚ), (-528218315/269778474 : ℚ), (-24199355/29975386 : ℚ), (22740871/494593869 : ℚ);
    0, 0, 0, 0, (-19164426025/33753924876 : ℚ), (-2254750123/11251308292 : ℚ), (-574816443/123764391212 : ℚ);
    0, 0, 0, 0, 0, (-508212929127/2571865972555 : ℚ), (-503977313472/28290525698105 : ℚ);
    0, 0, 0, 0, 0, 0, (-157362857133/7453789627196 : ℚ)]

def JBQ : Matrix (Fin 7) (Fin 7) ℚ :=
  !![(5/61 : ℚ), (5/61 : ℚ), (5/61 : ℚ), (5/61 : ℚ), (-5/116 : ℚ), (-5/116 : ℚ), (-5/116 : ℚ);
    (5/3 : ℚ), (1/22 : ℚ), (-1/44 : ℚ), (-5/21 : ℚ), (5/3 : ℚ), (1/22 : ℚ), (-1/44 : ℚ);
    (5/2 : ℚ), (-1/40 : ℚ), (1/8 : ℚ), (-5/2 : ℚ), (5/4 : ℚ), (-1/4 : ℚ), (1/80 : ℚ);
    (5/101 : ℚ), (5/101 : ℚ), (-5/21 : ℚ), (-5/21 : ℚ), (-5/12 : ℚ), (-5/12 : ℚ), (1/44 : ℚ);
    (5/21 : ℚ), (-5/101 : ℚ), (5/21 : ℚ), (-5/101 : ℚ), (-5/202 : ℚ), (1/6 : ℚ), (-5/202 : ℚ);
    (5/3 : ℚ), (-1/22 : ℚ), (-1/44 : ℚ), (5/21 : ℚ), (5/3 : ℚ), (-1/22 : ℚ), (-1/44 : ℚ);
    (5/2 : ℚ), (-1/40 : ℚ), (-1/8 : ℚ), (5/2 : ℚ), (-5/4 : ℚ), (1/4 : ℚ), (1/80 : ℚ)]

def qaQ : Fin 8 → ℚ := ![1, 3, 3, 1, 2, 3, 2, 1]
def qbQ : Fin 8 → ℚ := ![1/20, 5, 1, 1/20, 1/10, 1/2, 10, 1]

lemma JacQ_a : JacQ qaQ = LAQ * UAQ := by decide +kernel
lemma JacQ_b : JacQ qbQ = LBQ * UBQ := by decide +kernel

lemma detQ_a : (JacQ qaQ).det = 1423/796262400 := by
  rw [JacQ_a, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ (by decide +kernel),
    Matrix.det_of_isUpperTriangular (by decide +kernel)]
  decide +kernel

lemma detQ_b : (JacQ qbQ).det = -1311357142775/6327089473748736 := by
  rw [JacQ_b, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ (by decide +kernel),
    Matrix.det_of_isUpperTriangular (by decide +kernel)]
  decide +kernel

lemma ell_eval (M : Finset (Fin 3)) (x : Fin 8) (q : Fin 8 → ℝ) :
    ell M x q = ∑ z, if agree M x z then q z else 0 := by
  simp only [ell, LinearMap.sum_apply]
  refine Finset.sum_congr rfl ?_; intro z _; split_ifs <;> simp

/-! Real Jacobian at rational points is the cast of the rational one. -/
lemma sgn_cast (L : Finset (Fin 3)) (x : Fin 8) : sgn L x = (sgnQ L x : ℝ) := by
  simp [sgn, sgnQ]

lemma ell_cast (M : Finset (Fin 3)) (x : Fin 8) (q : Fin 8 → ℚ) :
    ell M x (fun z => (q z : ℝ)) = (ellQ M x q : ℝ) := by
  rw [ell_eval]; simp only [ellQ]; push_cast
  refine Finset.sum_congr rfl ?_; intro z _; split_ifs <;> simp

lemma Jac_cast (q : Fin 8 → ℚ) : Jac (fun z => (q z : ℝ)) = (JacQ q).map (fun r => (r : ℝ)) := by
  ext i j
  simp only [Jac, JacQ, dlam, dlamQ, Matrix.map_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, ell_cast, sgn_cast]
  push_cast
  refine Finset.sum_congr rfl ?_; intro x _
  congr 1
  rw [ell_eval, ellQ]; push_cast
  refine Finset.sum_congr rfl ?_; intro z _
  by_cases h : z = Fin.castSucc j <;> simp [Pi.single_apply, h] <;> split_ifs <;> simp

lemma det_a : (Jac (fun z => (qaQ z : ℝ))).det = 1423/796262400 := by
  rw [Jac_cast]
  have h := (RingHom.map_det (Rat.castHom ℝ) (JacQ qaQ)).symm
  simp only [RingHom.mapMatrix_apply, Rat.coe_castHom] at h
  rw [h, detQ_a]; norm_num

lemma det_b : (Jac (fun z => (qbQ z : ℝ))).det = -1311357142775/6327089473748736 := by
  rw [Jac_cast]
  have h := (RingHom.map_det (Rat.castHom ℝ) (JacQ qbQ)).symm
  simp only [RingHom.mapMatrix_apply, Rat.coe_castHom] at h
  rw [h, detQ_b]; norm_num


/-! Intermediate value step. -/
noncomputable def qa : Fin 8 → ℝ := fun z => (qaQ z : ℝ)
noncomputable def qb : Fin 8 → ℝ := fun z => (qbQ z : ℝ)
noncomputable def seg (t : ℝ) : Fin 8 → ℝ := (1 - t) • qa + t • qb

lemma qa_pos : ∀ z, 0 < qa z := by
  intro z; fin_cases z <;> simp [qa, qaQ]
lemma qb_pos : ∀ z, 0 < qb z := by
  intro z; fin_cases z <;> simp [qb, qbQ]

lemma seg_pos {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : ∀ z, 0 < seg t z := by
  intro z
  have ha := qa_pos z; have hb := qb_pos z
  obtain ⟨h0, h1⟩ := ht
  simp only [seg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases lt_or_eq_of_le h1 with h | h
  · have : 0 < (1 - t) * qa z := mul_pos (by linarith) ha
    nlinarith [mul_nonneg h0 hb.le]
  · subst h; simpa using hb

lemma seg_last (t : ℝ) : seg t (Fin.last 7) = 1 := by
  simp [seg, qa, qb, qaQ, qbQ, Fin.last]

lemma seg_cont : Continuous seg := by unfold seg; fun_prop

lemma entry_cont (i j : Fin 7) : ContinuousOn (fun t => Jac (seg t) i j) (Set.Icc 0 1) := by
  simp only [Jac, dlam, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine continuousOn_finsetSum _ fun x _ => ?_
  refine ContinuousOn.mul (ContinuousOn.div continuousOn_const ?_ ?_) continuousOn_const
  · exact (((ell (effs i).2 x).continuous_of_finiteDimensional.comp seg_cont).const_mul 8).continuousOn
  · intro t ht
    have := self_le (effs i).2 x (seg t) (seg_pos ht)
    show (8:ℝ) * ell (effs i).2 x (seg t) ≠ 0
    exact mul_ne_zero (by norm_num) this.ne'

lemma det_contOn {n : Type*} [Fintype n] [DecidableEq n] {s : Set ℝ} (A : ℝ → Matrix n n ℝ)
    (h : ∀ i j, ContinuousOn (fun t => A t i j) s) : ContinuousOn (fun t => (A t).det) s := by
  have e : (fun t => (A t).det) =
      fun t => ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A t (σ i) i := by
    funext t; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [e]
  refine continuousOn_finsetSum _ fun σ _ => ?_
  refine continuousOn_const.mul ?_
  exact continuousOn_finsetProd _ fun i _ => h (σ i) i

lemma cont : ContinuousOn (fun t => (Jac (seg t)).det) (Set.Icc 0 1) :=
  det_contOn (fun t => Jac (seg t)) entry_cont

lemma exists_zero : ∃ t ∈ Set.Icc (0:ℝ) 1, (Jac (seg t)).det = 0 := by
  have h0 : seg 0 = qa := by simp [seg]
  have h1 : seg 1 = qb := by simp [seg]
  have hsub := intermediate_value_Icc' (zero_le_one' ℝ) cont
  have hmem : (0:ℝ) ∈ Set.Icc ((Jac (seg 1)).det) ((Jac (seg 0)).det) := by
    rw [h0, h1]
    have ea : Jac qa = Jac (fun z => (qaQ z : ℝ)) := rfl
    have eb : Jac qb = Jac (fun z => (qbQ z : ℝ)) := rfl
    rw [ea, eb, det_a, det_b]; constructor <;> norm_num
  obtain ⟨t, ht, hz⟩ := hsub hmem
  exact ⟨t, ht, hz⟩

/-! From a singular Jacobian to a tangent direction with zero derivative. -/
lemma sgn_sum (i : Fin 7) : ∑ x, sgn (effs i).1 x = 0 := by
  simp only [sgn_cast]
  have : ∀ i : Fin 7, ∑ x, sgnQ (effs i).1 x = 0 := by decide +kernel
  exact_mod_cast this i

lemma dlam_smul (L M : Finset (Fin 3)) (q h : Fin 8 → ℝ) (c : ℝ) :
    dlam L M (c • q) h = c⁻¹ * dlam L M q h := by
  simp only [dlam, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_smul]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma dlam_self (i : Fin 7) (q : Fin 8 → ℝ) (hq : ∀ z, 0 < q z) :
    dlam (effs i).1 (effs i).2 q q = 0 := by
  simp only [dlam, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have : ∀ x, sgn (effs i).1 x / (8 * ell (effs i).2 x q) * ell (effs i).2 x q =
      sgn (effs i).1 x / 8 := by
    intro x; have := (self_le (effs i).2 x q hq).ne'; field_simp
  simp only [this, ← Finset.sum_div, sgn_sum, zero_div]

noncomputable def lift (w : Fin 7 → ℝ) : Fin 8 → ℝ := fun z => Fin.lastCases 0 w z

lemma lift_eq (w : Fin 7 → ℝ) : lift w = ∑ j, w j • Pi.single (Fin.castSucc j) (1:ℝ) := by
  funext z
  induction z using Fin.lastCases with
  | last =>
    rw [Finset.sum_apply, Finset.sum_eq_zero]
    · exact Fin.lastCases_last
    · intro j _
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      rw [ite_eq_right_iff.2 (fun h => absurd h (Fin.castSucc_lt_last j).ne')]; simp
  | cast k => simp [lift, Finset.sum_apply, Pi.single_apply, Fin.castSucc_inj]

lemma dlam_lift (i : Fin 7) (q : Fin 8 → ℝ) (w : Fin 7 → ℝ) :
    dlam (effs i).1 (effs i).2 q (lift w) = Matrix.mulVec (Jac q) w i := by
  rw [lift_eq, map_sum]
  simp [map_smul, Matrix.mulVec, dotProduct, Jac, mul_comm]

/-- **Main theorem.** The complete marginal log-linear parameterization `lamP` is not smooth:
at some strictly positive distribution `p` there is a non-zero tangent direction `v`
(`Σ v = 0`) along which every one of the seven parameters has derivative `0`, so the Jacobian
of `lamP` on the 7-dimensional open simplex does not have full rank 7. -/
theorem main : ∃ p : Fin 8 → ℝ, (∀ x, 0 < p x) ∧ ∑ x, p x = 1 ∧
    ∃ v : Fin 8 → ℝ, v ≠ 0 ∧ ∑ x, v x = 0 ∧
      ∀ i : Fin 7, HasDerivAt (fun t : ℝ => lamP (p + t • v) i) 0 0 := by
  obtain ⟨t, ht, hdet⟩ := exists_zero
  set q := seg t with hqdef
  have hq : ∀ z, 0 < q z := seg_pos ht
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set S := ∑ x, q x with hS
  have hSpos : 0 < S := Finset.sum_pos (fun x _ => hq x) ⟨0, Finset.mem_univ _⟩
  set p := S⁻¹ • q with hp
  have hppos : ∀ x, 0 < p x := fun x => by simp [hp]; exact mul_pos (inv_pos.2 hSpos) (hq x)
  have hpsum : ∑ x, p x = 1 := by
    simp [hp, ← Finset.mul_sum, ← hS]; field_simp
  set W := ∑ x, lift w x
  set v := S⁻¹ • (lift w - W • p) with hv
  refine ⟨p, hppos, hpsum, v, ?_, ?_, ?_⟩
  · intro h0
    apply hw0
    have hlw : lift w = W • p := by
      have := congrArg (fun f => S • f) h0
      simp only [hv, smul_smul, mul_inv_cancel₀ hSpos.ne', one_smul, smul_zero] at this
      exact sub_eq_zero.1 this
    have hlast := congrFun hlw (Fin.last 7)
    have hpl : p (Fin.last 7) ≠ 0 := (hppos _).ne'
    simp only [lift, Fin.lastCases_last, Pi.smul_apply, smul_eq_mul] at hlast
    have hW : W = 0 := by
      rcases mul_eq_zero.1 hlast.symm with h | h
      · exact h
      · exact absurd h hpl
    rw [hW, zero_smul] at hlw
    funext j
    have := congrFun hlw (Fin.castSucc j)
    simpa [lift] using this
  · simp only [hv, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hpsum]
    rw [show ∑ x, lift w x = W from rfl]; ring
  · intro i
    have hell : ∀ x, 0 < ell (effs i).2 x p := fun x => self_le _ x p hppos
    have hd := hasDerivAt_lam (effs i).1 (effs i).2 p v hell
    show HasDerivAt (fun t : ℝ => lam (effs i).1 (effs i).2 (p + t • v)) 0 0
    convert hd using 1
    rw [hv, map_smul, smul_eq_mul, hp, dlam_smul, map_sub, map_smul, smul_eq_mul,
      map_smul, smul_eq_mul, dlam_self i q hq, dlam_lift, hw]
    simp

end MLL

#print axioms MLL.main
#print axioms MLL.complete
