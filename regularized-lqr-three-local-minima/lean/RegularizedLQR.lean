import Mathlib

open Matrix Filter Topology
open scoped ENNReal

noncomputable section

namespace RLQR

abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-- The plant matrix `A = circ(3/5, 2/5, 2/5)`; `B = Q = I`, `R = I/10`, `x₀ ~ N(0, I)`. -/
def A : M3 := !![3/5, 2/5, 2/5; 2/5, 3/5, 2/5; 2/5, 2/5, 3/5]

/-- squared Frobenius norm -/
def frob (X : M3) : ℝ := ∑ i, ∑ j, X i j ^ 2

/-- entrywise ℓ1 norm -/
def l1 (K : M3) : ℝ := ∑ i, ∑ j, |K i j|

/-- Expected stage cost at time `t` under `u = K x`, `x_{t+1} = (A + K) x_t`, `x₀ ~ N(0, I)`:
`E ‖x_t‖² + (1/10) E ‖u_t‖² = ‖(A+K)^t‖_F² + (1/10) ‖K (A+K)^t‖_F²`. -/
def stage (K : M3) (t : ℕ) : ℝ := frob ((A + K) ^ t) + (1 / 10) * frob (K * (A + K) ^ t)

/-- the LQR cost (infinite for gains that are not stabilising) -/
def cost (K : M3) : ℝ≥0∞ := ∑' t, ENNReal.ofReal (stage K t)

/-- the ℓ1-regularised LQR objective with `λ = 10` -/
def F (K : M3) : ℝ≥0∞ := cost K + ENNReal.ofReal (10 * l1 K)

lemma frob_nonneg (X : M3) : 0 ≤ frob X :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

lemma stage_nonneg (K : M3) (t : ℕ) : 0 ≤ stage K t := by
  unfold stage; have := frob_nonneg ((A + K) ^ t); have := frob_nonneg (K * (A + K) ^ t)
  positivity

lemma l1_nonneg (K : M3) : 0 ≤ l1 K :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _

/-! ## The cyclic symmetry -/

/-- conjugation by the cyclic shift -/
def rot (K : M3) : M3 := K.submatrix (finRotate 3) (finRotate 3)

lemma rot_A : rot A = A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot, A, finRotate] <;> rfl

lemma rot_add (X Y : M3) : rot (X + Y) = rot X + rot Y := rfl

lemma rot_mul (X Y : M3) : rot (X * Y) = rot X * rot Y := by
  simp [rot, submatrix_mul_equiv]

lemma rot_one : rot 1 = 1 := by simp [rot]

lemma rot_pow (X : M3) (t : ℕ) : rot (X ^ t) = rot X ^ t := by
  induction t with
  | zero => simp [rot_one]
  | succ t ih => rw [pow_succ, rot_mul, ih, pow_succ]

lemma frob_rot (X : M3) : frob (rot X) = frob X := by
  simp only [frob, rot, submatrix_apply]
  rw [Equiv.sum_comp (finRotate 3) (fun i => ∑ j, X i (finRotate 3 j) ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Equiv.sum_comp (finRotate 3) (fun j => X i j ^ 2)

lemma l1_rot (X : M3) : l1 (rot X) = l1 X := by
  simp only [l1, rot, submatrix_apply]
  rw [Equiv.sum_comp (finRotate 3) (fun i => ∑ j, |X i (finRotate 3 j)|)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Equiv.sum_comp (finRotate 3) (fun j => |X i j|)

lemma stage_rot (K : M3) (t : ℕ) : stage (rot K) t = stage K t := by
  have h : A + rot K = rot (A + K) := by rw [rot_add, rot_A]
  simp only [stage, h, ← rot_pow, ← rot_mul, frob_rot]

lemma F_rot (K : M3) : F (rot K) = F K := by
  simp only [F, cost, stage_rot, l1_rot]

lemma rot_rot_rot (K : M3) : rot (rot (rot K)) = K := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma rot_injective : Function.Injective rot := by
  intro X Y h; have := congrArg (fun Z => rot (rot Z)) h
  simpa [rot_rot_rot] using this

/-! ## Gains with equal row sums are costly -/

/-- every row of `X` sums to `a` -/
def RowSum (X : M3) (a : ℝ) : Prop := ∀ i, ∑ j, X i j = a

lemma RowSum.mul {X Y : M3} {a b : ℝ} (hX : RowSum X a) (hY : RowSum Y b) : RowSum (X * Y) (a * b) := by
  intro i
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, hY k], ← Finset.sum_mul, hX]

lemma RowSum.pow {X : M3} {a : ℝ} (hX : RowSum X a) (t : ℕ) : RowSum (X ^ t) (a ^ t) := by
  induction t with
  | zero => intro i; simp [Matrix.one_apply]
  | succ t ih => rw [pow_succ, pow_succ]; exact ih.mul hX

lemma RowSum.add {X Y : M3} {a b : ℝ} (hX : RowSum X a) (hY : RowSum Y b) : RowSum (X + Y) (a + b) := by
  intro i; simp [Matrix.add_apply, Finset.sum_add_distrib, hX i, hY i]

lemma rowSum_A : RowSum A (7 / 5) := by
  intro i; fin_cases i <;> simp [A, Fin.sum_univ_three] <;> norm_num

lemma frob_ge {X : M3} {a : ℝ} (hX : RowSum X a) : a ^ 2 ≤ frob X := by
  have row : ∀ i, a ^ 2 / 3 ≤ ∑ j, X i j ^ 2 := fun i => by
    have h := hX i
    simp only [Fin.sum_univ_three] at h ⊢
    rw [← h]
    nlinarith [sq_nonneg (X i 0 - X i 1), sq_nonneg (X i 1 - X i 2), sq_nonneg (X i 0 - X i 2)]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => row i
  simp only [frob]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

lemma l1_ge {X : M3} {a : ℝ} (hX : RowSum X a) : 3 * |a| ≤ l1 X := by
  have row : ∀ i, |a| ≤ ∑ j, |X i j| := fun i => by
    rw [← hX i]; exact Finset.abs_sum_le_sum_abs _ _
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => row i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  norm_num at this
  simp only [l1]; linarith

lemma stage_ge {K : M3} {κ : ℝ} (hK : RowSum K κ) (t : ℕ) :
    ((7 / 5 + κ) ^ 2) ^ t * (1 + κ ^ 2 / 10) + (if t = 0 then 2 else 0) ≤ stage K t := by
  have hAcl : RowSum (A + K) (7 / 5 + κ) := rowSum_A.add hK
  have h1 := frob_ge (hAcl.pow t)
  have h2 := frob_ge (hK.mul (hAcl.pow t))
  have hK2 := frob_ge hK
  have e : ((7 / 5 + κ) ^ 2) ^ t = ((7 / 5 + κ) ^ t) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [e]
  rw [mul_pow] at h2
  unfold stage
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h3 : frob (1 : M3) = 3 := by simp [frob, Matrix.one_apply, Fin.sum_univ_three]
    simp only [pow_zero, Matrix.mul_one, h3]
    norm_num
    nlinarith
  · have : t ≠ 0 := by omega
    simp only [this, if_false]
    nlinarith [sq_nonneg ((7 / 5 + κ) ^ t)]

/-- the key real inequality -/
lemma key_ineq (κ : ℝ) (hq : (7 / 5 + κ) ^ 2 < 1) :
    19 ≤ (1 + κ ^ 2 / 10) / (1 - (7 / 5 + κ) ^ 2) + 30 * |κ| := by
  have hκ1 : κ < -2 / 5 := by nlinarith
  have hκ2 : -12 / 5 < κ := by nlinarith
  rw [abs_of_neg (by linarith)]
  have hd : 0 < 1 - (7 / 5 + κ) ^ 2 := by linarith
  rw [div_add' _ _ _ hd.ne', le_div_iff₀ hd]
  nlinarith [sq_nonneg (κ + 1 / 2), mul_pos (by linarith : (0:ℝ) < -2/5 - κ) (by linarith : (0:ℝ) < κ + 12/5),
    sq_nonneg (κ + 2/5), sq_nonneg (κ + 12/5)]

theorem F_ge_of_rowSum {K : M3} {κ : ℝ} (hK : RowSum K κ) : ENNReal.ofReal 21 ≤ F K := by
  set q : ℝ := (7 / 5 + κ) ^ 2 with hqdef
  set c : ℝ := 1 + κ ^ 2 / 10 with hcdef
  have hc : 1 ≤ c := by have := sq_nonneg κ; simp only [hcdef]; linarith
  have hq0 : 0 ≤ q := sq_nonneg _
  have hcost : ENNReal.ofReal c * (1 - ENNReal.ofReal q)⁻¹ + 2 ≤ cost K := by
    have hterm : ∀ t, ENNReal.ofReal (q ^ t * c) + ENNReal.ofReal (if t = 0 then 2 else 0)
        ≤ ENNReal.ofReal (stage K t) := fun t => by
      rw [← ENNReal.ofReal_add (by positivity) (by split_ifs <;> norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have := stage_ge hK t; simp only [← hqdef, ← hcdef] at this; linarith
    calc ENNReal.ofReal c * (1 - ENNReal.ofReal q)⁻¹ + 2
        = ∑' t, ENNReal.ofReal (q ^ t * c) + ∑' t, ENNReal.ofReal (if t = 0 then 2 else 0) := by
          congr 1
          · rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun t => ?_
            rw [ENNReal.ofReal_mul (pow_nonneg hq0 t), ENNReal.ofReal_pow hq0, mul_comm]
          · rw [tsum_eq_single 0 (fun t ht => by simp [ht])]; simp
      _ = ∑' t, (ENNReal.ofReal (q ^ t * c) + ENNReal.ofReal (if t = 0 then 2 else 0)) :=
          (ENNReal.tsum_add).symm
      _ ≤ cost K := ENNReal.tsum_le_tsum hterm
  have hl1 : ENNReal.ofReal (30 * |κ|) ≤ ENNReal.ofReal (10 * l1 K) :=
    ENNReal.ofReal_le_ofReal (by have := l1_ge hK; linarith)
  unfold F
  rcases lt_or_ge q 1 with hq1 | hq1
  · have hinv : (1 - ENNReal.ofReal q)⁻¹ = ENNReal.ofReal (1 / (1 - q)) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq0, ENNReal.ofReal_div_of_pos (by linarith),
        ENNReal.ofReal_one, one_div]
    rw [hinv, ← ENNReal.ofReal_mul (by linarith)] at hcost
    have hk := key_ineq κ hq1
    calc ENNReal.ofReal 21 ≤ ENNReal.ofReal (c * (1 / (1 - q))) + 2 + ENNReal.ofReal (30 * |κ|) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_add (by
            have : 0 < 1 - q := by linarith
            positivity) (by norm_num), ← ENNReal.ofReal_add (by
            have : 0 < 1 - q := by linarith
            positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have : c * (1 / (1 - q)) = c / (1 - q) := by ring
          rw [this]; simp only [hqdef, hcdef] at hk ⊢; linarith
      _ ≤ cost K + ENNReal.ofReal (10 * l1 K) := add_le_add hcost hl1
  · have : 1 - ENNReal.ofReal q = 0 := by
      rw [tsub_eq_zero_iff_le]; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
    rw [this, ENNReal.inv_zero, ENNReal.mul_top (by simp; linarith)] at hcost
    have : cost K = ⊤ := top_le_iff.1 (le_trans (by simp) hcost)
    simp [this]

lemma rowSum_of_rot {K : M3} (h : rot K = K) : RowSum K (∑ j, K 0 j) := by
  have e : ∀ i j, K (finRotate 3 i) (finRotate 3 j) = K i j := fun i j => by
    have := congrFun (congrFun h i) j; simpa [rot] using this
  have step : ∀ i, ∑ j, K (finRotate 3 i) j = ∑ j, K i j := fun i => by
    rw [← Equiv.sum_comp (finRotate 3) (fun j => K (finRotate 3 i) j)]
    exact Finset.sum_congr rfl fun j _ => e i j
  intro i
  fin_cases i
  · rfl
  · have := step 0; rw [show finRotate 3 0 = 1 from rfl] at this; exact this
  · have h1 := step 0; have h2 := step 1
    rw [show finRotate 3 0 = 1 from rfl] at h1; rw [show finRotate 3 1 = 2 from rfl] at h2
    show ∑ j, K 2 j = ∑ j, K 0 j
    rw [h2, h1]

/-! ## The explicit gain `K̂` and its cost -/

/-- the explicit (non-circulant) gain -/
def Khat : M3 := !![(-381/5000:ℝ), (0:ℝ), (0:ℝ); (-3361/10000:ℝ), (-361/5000:ℝ), (0:ℝ); (-1089/2500:ℝ), (-3309/10000:ℝ), (-373/5000:ℝ)]

/-- a Lyapunov certificate -/
def Pt : M3 := !![(369/250:ℝ), (549/1000:ℝ), (313/500:ℝ); (549/1000:ℝ), (233/100:ℝ), (1761/1000:ℝ); (313/500:ℝ), (1761/1000:ℝ), (97/25:ℝ)]

/-- `V X = Σ_k (X e_k)ᵀ Pt (X e_k) = tr(Xᵀ Pt X)` -/
def V (X : M3) : ℝ := ∑ k, ∑ i, ∑ j, X i k * Pt i j * X j k

set_option maxHeartbeats 4000000 in
lemma V_step (X : M3) :
    frob X + (1 / 10) * frob (Khat * X) + V ((A + Khat) * X) ≤ V X := by
  have key : V X - (frob X + (1 / 10) * frob (Khat * X) + V ((A + Khat) * X)) = (1017980907/50000000000:ℝ) * ((1:ℝ) * X 0 0 + (-37057865/2035961814:ℝ) * X 1 0 + (2416351/1017980907:ℝ) * X 2 0) ^ 2 + (4050684127631493791/203596181400000000000:ℝ) * ((1:ℝ) * X 1 0 + (-3863214837228698/4050684127631493791:ℝ) * X 2 0) ^ 2 + (16174484880275823226559209/791149243678026131054687500:ℝ) * ((1:ℝ) * X 2 0) ^ 2 + (1017980907/50000000000:ℝ) * ((1:ℝ) * X 0 1 + (-37057865/2035961814:ℝ) * X 1 1 + (2416351/1017980907:ℝ) * X 2 1) ^ 2 + (4050684127631493791/203596181400000000000:ℝ) * ((1:ℝ) * X 1 1 + (-3863214837228698/4050684127631493791:ℝ) * X 2 1) ^ 2 + (16174484880275823226559209/791149243678026131054687500:ℝ) * ((1:ℝ) * X 2 1) ^ 2 + (1017980907/50000000000:ℝ) * ((1:ℝ) * X 0 2 + (-37057865/2035961814:ℝ) * X 1 2 + (2416351/1017980907:ℝ) * X 2 2) ^ 2 + (4050684127631493791/203596181400000000000:ℝ) * ((1:ℝ) * X 1 2 + (-3863214837228698/4050684127631493791:ℝ) * X 2 2) ^ 2 + (16174484880275823226559209/791149243678026131054687500:ℝ) * ((1:ℝ) * X 2 2) ^ 2 := by
    simp only [V, frob, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_three, Pt, Khat, A,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.tail_cons, Matrix.head_fin_const]
    ring
  have : 0 ≤ (1017980907/50000000000:ℝ) * ((1:ℝ) * X 0 0 + (-37057865/2035961814:ℝ) * X 1 0 + (2416351/1017980907:ℝ) * X 2 0) ^ 2 + (4050684127631493791/203596181400000000000:ℝ) * ((1:ℝ) * X 1 0 + (-3863214837228698/4050684127631493791:ℝ) * X 2 0) ^ 2 + (16174484880275823226559209/791149243678026131054687500:ℝ) * ((1:ℝ) * X 2 0) ^ 2 + (1017980907/50000000000:ℝ) * ((1:ℝ) * X 0 1 + (-37057865/2035961814:ℝ) * X 1 1 + (2416351/1017980907:ℝ) * X 2 1) ^ 2 + (4050684127631493791/203596181400000000000:ℝ) * ((1:ℝ) * X 1 1 + (-3863214837228698/4050684127631493791:ℝ) * X 2 1) ^ 2 + (16174484880275823226559209/791149243678026131054687500:ℝ) * ((1:ℝ) * X 2 1) ^ 2 + (1017980907/50000000000:ℝ) * ((1:ℝ) * X 0 2 + (-37057865/2035961814:ℝ) * X 1 2 + (2416351/1017980907:ℝ) * X 2 2) ^ 2 + (4050684127631493791/203596181400000000000:ℝ) * ((1:ℝ) * X 1 2 + (-3863214837228698/4050684127631493791:ℝ) * X 2 2) ^ 2 + (16174484880275823226559209/791149243678026131054687500:ℝ) * ((1:ℝ) * X 2 2) ^ 2 := by positivity
  linarith

set_option maxHeartbeats 4000000 in
lemma V_nonneg (X : M3) : 0 ≤ V X := by
  have key : V X = (369/250:ℝ) * ((1:ℝ) * X 0 0 + (61/164:ℝ) * X 1 0 + (313/738:ℝ) * X 2 0) ^ 2 + (348631/164000:ℝ) * ((1:ℝ) * X 1 0 + (250618/348631:ℝ) * X 2 0) ^ 2 + (986786084/392209875:ℝ) * ((1:ℝ) * X 2 0) ^ 2 + (369/250:ℝ) * ((1:ℝ) * X 0 1 + (61/164:ℝ) * X 1 1 + (313/738:ℝ) * X 2 1) ^ 2 + (348631/164000:ℝ) * ((1:ℝ) * X 1 1 + (250618/348631:ℝ) * X 2 1) ^ 2 + (986786084/392209875:ℝ) * ((1:ℝ) * X 2 1) ^ 2 + (369/250:ℝ) * ((1:ℝ) * X 0 2 + (61/164:ℝ) * X 1 2 + (313/738:ℝ) * X 2 2) ^ 2 + (348631/164000:ℝ) * ((1:ℝ) * X 1 2 + (250618/348631:ℝ) * X 2 2) ^ 2 + (986786084/392209875:ℝ) * ((1:ℝ) * X 2 2) ^ 2 := by
    simp only [V, Fin.sum_univ_three, Pt, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
    ring
  rw [key]; positivity

lemma V_one : V 1 = 7686 / 1000 := by
  simp [V, Fin.sum_univ_three, Pt, Matrix.one_apply]; norm_num

lemma l1_Khat : l1 Khat = 1657 / 1250 := by
  simp [l1, Fin.sum_univ_three, Khat, abs_of_neg, abs_of_nonneg]; norm_num

lemma partial_le (T : ℕ) : ∑ t ∈ Finset.range T, stage Khat t ≤ 7686 / 1000 := by
  have h : ∀ T, ∑ t ∈ Finset.range T, stage Khat t + V ((A + Khat) ^ T) ≤ V 1 := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ]
      have := V_step ((A + Khat) ^ T)
      rw [← pow_succ'] at this
      have hs : stage Khat T = frob ((A + Khat) ^ T) + 1 / 10 * frob (Khat * (A + Khat) ^ T) := rfl
      linarith
  have := h T; have := V_nonneg ((A + Khat) ^ T); rw [V_one] at *; linarith

lemma F_Khat : F Khat ≤ ENNReal.ofReal (20942 / 1000) := by
  have hc : cost Khat ≤ ENNReal.ofReal (7686 / 1000) := by
    apply ENNReal.tsum_le_of_sum_range_le
    intro T
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => stage_nonneg Khat t)]
    exact ENNReal.ofReal_le_ofReal (partial_le T)
  unfold F
  rw [l1_Khat]
  calc cost Khat + ENNReal.ofReal (10 * (1657 / 1250)) ≤
      ENNReal.ofReal (7686 / 1000) + ENNReal.ofReal (10 * (1657 / 1250)) := add_le_add hc le_rfl
    _ = ENNReal.ofReal (20942 / 1000) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-! ## Existence of a global minimiser, stability, and the three minimisers -/

lemma frob_continuous : Continuous frob := by
  unfold frob
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp (continuous_apply i)).pow 2

lemma l1_continuous : Continuous l1 := by
  unfold l1
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp (continuous_apply i)).abs

lemma stage_continuous (t : ℕ) : Continuous fun K => stage K t := by
  unfold stage
  have hp : Continuous fun K : M3 => (A + K) ^ t := (continuous_const.add continuous_id).pow t
  exact (frob_continuous.comp hp).add (continuous_const.mul (frob_continuous.comp (continuous_id.mul hp)))

lemma F_lsc : LowerSemicontinuous F := by
  unfold F cost
  refine LowerSemicontinuous.add ?_ ?_
  · exact lowerSemicontinuous_tsum fun t =>
      (ENNReal.continuous_ofReal.comp (stage_continuous t)).lowerSemicontinuous
  · exact (ENNReal.continuous_ofReal.comp (continuous_const.mul l1_continuous)).lowerSemicontinuous

/-- the box of gains with entries in `[-3, 3]` -/
def box : Set M3 := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-3 : ℝ) 3

lemma box_compact : IsCompact box :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

lemma Khat_mem_box : Khat ∈ box := by
  intro i _ j _
  fin_cases i <;> fin_cases j <;> simp [Khat] <;> norm_num

lemma entry_le_l1 (K : M3) (i j : Fin 3) : |K i j| ≤ l1 K := by
  unfold l1
  calc |K i j| ≤ ∑ j', |K i j'| :=
        Finset.single_le_sum (f := fun j' => |K i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', |K i' j'| :=
        Finset.single_le_sum (f := fun i' => ∑ j', |K i' j'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

lemma F_ge_l1 (K : M3) : ENNReal.ofReal (10 * l1 K) ≤ F K := by
  unfold F; exact le_add_self

lemma exists_global_min : ∃ a : M3, ∀ K, F a ≤ F K := by
  obtain ⟨a, haS, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨Khat, Khat_mem_box⟩ box_compact
    (F_lsc.lowerSemicontinuousOn box)
  refine ⟨a, fun K => ?_⟩
  by_cases hK : K ∈ box
  · exact hmin hK
  · have : ∃ i j, 3 < |K i j| := by
      by_contra h; push_neg at h
      exact hK fun i _ j _ => abs_le.1 (h i j)
    obtain ⟨i, j, hij⟩ := this
    calc F a ≤ F Khat := hmin Khat_mem_box
      _ ≤ ENNReal.ofReal (20942 / 1000) := F_Khat
      _ ≤ ENNReal.ofReal (10 * l1 K) := ENNReal.ofReal_le_ofReal (by
          have := entry_le_l1 K i j; linarith)
      _ ≤ F K := F_ge_l1 K

lemma F_lt_top_of_le {a : M3} (h : F a ≤ F Khat) : F a < ⊤ :=
  lt_of_le_of_lt (h.trans F_Khat) ENNReal.ofReal_lt_top

lemma entry_sq_le_frob (X : M3) (i j : Fin 3) : X i j ^ 2 ≤ frob X := by
  unfold frob
  calc X i j ^ 2 ≤ ∑ j', X i j' ^ 2 :=
        Finset.single_le_sum (f := fun j' => X i j' ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', X i' j' ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ j', X i' j' ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- finite cost forces stability: `(A + K)^t → 0` -/
lemma stable_of_F_lt_top {K : M3} (h : F K < ⊤) : Tendsto (fun t => (A + K) ^ t) atTop (𝓝 0) := by
  have hc : cost K ≠ ⊤ := by
    intro hc; unfold F at h; rw [hc, top_add] at h; exact lt_irrefl _ h
  have h1 : Tendsto (fun t => ENNReal.ofReal (stage K t)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hc
  have h2 : Tendsto (fun t => stage K t) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simpa [Function.comp_def, ENNReal.toReal_ofReal (stage_nonneg K _)] using this
  have h3 : Tendsto (fun t => Real.sqrt (stage K t)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h2
    simpa [Function.comp_def] using this
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  refine squeeze_zero_norm (fun t => ?_) h3
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  have := entry_sq_le_frob ((A + K) ^ t) i j
  have := frob_nonneg (K * (A + K) ^ t)
  have hs : stage K t = frob ((A + K) ^ t) + 1 / 10 * frob (K * (A + K) ^ t) := rfl
  linarith

/-- **Main theorem.** The ℓ1-regularised LQR problem with `A = circ(3/5, 2/5, 2/5)`, `B = Q = I`,
`R = I/10`, `x₀ ~ N(0, I)` and `λ = 10` has (at least) three distinct global minimisers, each with
finite cost and each stabilising. In particular it has more than two local minima. -/
theorem main : ∃ K₁ K₂ K₃ : M3, K₁ ≠ K₂ ∧ K₁ ≠ K₃ ∧ K₂ ≠ K₃ ∧
    ∀ K ∈ ({K₁, K₂, K₃} : Set M3),
      (∀ K', F K ≤ F K') ∧ F K < ⊤ ∧ Tendsto (fun t => (A + K) ^ t) atTop (𝓝 0) := by
  obtain ⟨a, ha⟩ := exists_global_min
  have hfix : rot a ≠ a := by
    intro h
    have h1 := F_ge_of_rowSum (rowSum_of_rot h)
    have h2 := (ha Khat).trans F_Khat
    have := h1.trans h2
    rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
    norm_num at this
  have hglob : ∀ K ∈ ({a, rot a, rot (rot a)} : Set M3), ∀ K', F K ≤ F K' := by
    intro K hK K'
    rcases hK with rfl | rfl | rfl
    · exact ha K'
    · rw [F_rot]; exact ha K'
    · rw [F_rot, F_rot]; exact ha K'
  refine ⟨a, rot a, rot (rot a), fun h => hfix h.symm, fun h => ?_, fun h => hfix (rot_injective h).symm, ?_⟩
  · apply hfix
    have := congrArg rot h
    rw [rot_rot_rot] at this; exact this
  · intro K hK
    have hg := hglob K hK
    have hf : F K < ⊤ := F_lt_top_of_le (hg Khat)
    exact ⟨hg, hf, stable_of_F_lt_top hf⟩

end RLQR

end

#print axioms RLQR.main
