import Mathlib

/-!
# Quantum trace formulae of the hyperbolic Ruijsenaars-Schneider model

AI-assisted proof (Claude). Equation numbers refer to G. Arutyunov, R. Klabbers, E. Olivucci,
arXiv:1902.06755, JHEP 05 (2019) 069.

* `Model`          coordinates, shifts and the genericity assumptions; `rational` constructs it from
                   rational functions of `Q_1, ..., Q_N`, the setting of the paper
* `L`, `Xp`, `Xm`, `Ct`, `trI`, `Ip`, `Im`, `S`   the printed definitions (3.28), (3.32)-(3.35)
* `newton_plus`, `newton_minus`   the trace formulae as ordered q-Newton identities, no hypothesis
* `Mac.macdonald_identity`   the scalar identity behind the commutativity of the Macdonald
                   operators, proved by partial fractions in one variable and induction
* `S_comm`         the Macdonald operators (3.35) commute, no hypothesis
* `det_formulas`   (3.38) and (3.39), no hypothesis

The heart is `U_succ`: the partial sums of the identity have a closed form without multiplicities.
-/

open Finset
namespace RS

/-- Partial fractions of `∏ (t - p z_i)/(t - z_i)`. -/
lemma pf {ι K : Type*} [DecidableEq ι] [Field K] (z : ι → K) (p : K) (J : Finset ι)
    (hz : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → z i ≠ z j) (t : K) (ht : ∀ i ∈ J, t ≠ z i) :
    ∏ i ∈ J, (t - p * z i) / (t - z i)
      = 1 + ∑ c ∈ J, (1 - p) * z c / (t - z c) * ∏ i ∈ J.erase c, (z c - p * z i) / (z c - z i) := by
  induction J using Finset.induction_on generalizing t with
  | empty => simp
  | insert b J hb ih =>
    have hz' : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → z i ≠ z j := fun i hi j hj =>
      hz i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have hbz : ∀ i ∈ J, z b ≠ z i := fun i hi =>
      hz b (mem_insert_self _ _) i (mem_insert_of_mem hi) (fun h => hb (h ▸ hi))
    have htJ : ∀ i ∈ J, t ≠ z i := fun i hi => ht i (mem_insert_of_mem hi)
    have htb : t - z b ≠ 0 := sub_ne_zero.mpr (ht b (mem_insert_self _ _))
    rw [prod_insert hb, sum_insert hb, erase_insert hb, ih hz' t htJ, ih hz' (z b) hbz]
    have : ∀ c ∈ J, (1 - p) * z c / (t - z c)
        * ∏ i ∈ (insert b J).erase c, (z c - p * z i) / (z c - z i)
        = (z c - p * z b) / (z c - z b) * ((1 - p) * z c / (t - z c)
          * ∏ i ∈ J.erase c, (z c - p * z i) / (z c - z i)) := by
      intro c hc
      have hcb : c ≠ b := fun h => hb (h ▸ hc)
      rw [erase_insert_of_ne hcb.symm, prod_insert (fun h => hb (mem_of_mem_erase h))]
      ring
    rw [sum_congr rfl this, mul_add, mul_add, mul_sum, mul_sum]
    have h2 : ∀ c ∈ J, (t - p * z b) / (t - z b) * ((1 - p) * z c / (t - z c)
          * ∏ i ∈ J.erase c, (z c - p * z i) / (z c - z i))
        = (1 - p) * z b / (t - z b) * ((1 - p) * z c / (z b - z c)
          * ∏ i ∈ J.erase c, (z c - p * z i) / (z c - z i))
        + (z c - p * z b) / (z c - z b) * ((1 - p) * z c / (t - z c)
          * ∏ i ∈ J.erase c, (z c - p * z i) / (z c - z i)) := by
      intro c hc
      have e1 : t - z c ≠ 0 := sub_ne_zero.mpr (htJ c hc)
      have e2 : z b - z c ≠ 0 := sub_ne_zero.mpr (hbz c hc)
      have e3 : z c - z b ≠ 0 := sub_ne_zero.mpr (hbz c hc).symm
      generalize ∏ i ∈ J.erase c, (z c - p * z i) / (z c - z i) = P
      rw [show z c - z b = -(z b - z c) by ring]
      field_simp
      ring
    rw [sum_congr rfl h2, sum_add_distrib]
    field_simp
    ring

section scalar
variable {ι K : Type*} [DecidableEq ι] [Field K] (z : ι → K) (q w : K) (J : Finset ι)

/-- `g_c = ∏_{i ∈ J \ c} (z_c - q z_i)/(z_c - z_i)`. -/
def g (c : ι) : K := ∏ i ∈ J.erase c, (z c - q * z i) / (z c - z i)

/-- `h_c(y)`, the ratio of the coefficients of `V[c,d]` and of the Macdonald operator. -/
def h (y : K) (c : ι) : K := (1 - w) * y / (y - w * z c) *
  ∏ i ∈ J.erase c, ((z c - w * z i) * (y - q * z i)) / ((z c - z i) * (y - w * z i))

variable {z q w J}

lemma g_sum (hz : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → z i ≠ z j) (h0 : ∀ i ∈ J, z i ≠ 0) (hq : q ≠ 1) :
    ∑ c ∈ J, g z q J c = ∑ n ∈ range J.card, q ^ n := by
  have h1 := pf z q J hz 0 (fun i hi => (h0 i hi).symm)
  have h2 : ∏ i ∈ J, (0 - q * z i) / (0 - z i) = q ^ J.card := by
    rw [prod_congr rfl (g := fun _ => q) (fun i hi => by
      have := h0 i hi
      rw [zero_sub, zero_sub, neg_div_neg_eq, mul_div_assoc, div_self this, mul_one]), prod_const]
  have h3 : ∀ c ∈ J, (1 - q) * z c / (0 - z c) * ∏ i ∈ J.erase c, (z c - q * z i) / (z c - z i)
      = (q - 1) * g z q J c := by
    intro c hc
    have := h0 c hc
    rw [g]; field_simp; ring
  rw [h2, sum_congr rfl h3, ← mul_sum] at h1
  have hq' : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  apply mul_left_cancel₀ hq'
  rw [mul_geom_sum, h1]; ring

/-- The bracket for `d ∉ J`. -/
lemma scalar_main (hz : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → z i ≠ z j) {x y : K} (hy : y ≠ 0)
    (h1 : ∀ i ∈ J, y ≠ z i) (h2 : ∀ i ∈ J, y ≠ q * z i) (h3 : ∀ i ∈ J, y ≠ w * z i)
    (h4 : ∀ i ∈ J, q * z i ≠ w * x) (h5 : y ≠ w * x) (hq0 : q ≠ 0) :
    (1 - w) * y / (y - w * x) * (1 - (1 - q) * ∑ i ∈ J, (g z q J i - h z q w J y i)
        * (z i / (z i - y)))
      - ∑ c ∈ J, h z q w J y c * ((1 - w) * (q * z c) / (q * z c - w * x))
    = (1 - w) * y / (y - w * x) * (∏ i ∈ J, (y - q * z i) / (y - w * z i))
        * ∏ i ∈ J, (w * x - w * (q * z i)) / (w * x - q * z i) := by
  set H := ∏ i ∈ J, (y - q * z i) / (y - w * z i) with hH
  let e : ι → K := fun c => ∏ i ∈ J.erase c, (z c - w * z i) / (z c - z i)
  have hF := pf z q J hz y h1
  have hE1 := pf z w J hz y h1
  have hE2 := pf z w J hz (y / q) (fun i hi hh => h2 i hi (by rw [← hh]; field_simp))
  have hE3 := pf z w J hz (w * x / q) (fun i hi hh => h4 i hi (by rw [← hh]; field_simp))
  have hE3' : ∏ i ∈ J, (w * x / q - w * z i) / (w * x / q - z i)
      = ∏ i ∈ J, (w * x - w * (q * z i)) / (w * x - q * z i) := by
    refine prod_congr rfl fun i hi => ?_
    rw [show w * x / q - w * z i = (w * x - w * (q * z i)) / q by field_simp,
      show w * x / q - z i = (w * x - q * z i) / q by field_simp, div_div_div_cancel_right₀ hq0]
  have hHE : H * ∏ i ∈ J, (y - w * z i) / (y - z i) = ∏ i ∈ J, (y - q * z i) / (y - z i) := by
    rw [hH, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    exact div_mul_div_cancel₀ (sub_ne_zero.mpr (h3 i hi))
  have hh : ∀ c ∈ J, h z q w J y c = (1 - w) * y * H / (y - q * z c) * e c := by
    intro c hc
    have a2 := sub_ne_zero.mpr (h2 c hc); have a3 := sub_ne_zero.mpr (h3 c hc)
    rw [h, hH, ← mul_prod_erase J _ hc]
    simp only [e]
    rw [show ∏ i ∈ J.erase c, ((z c - w * z i) * (y - q * z i)) / ((z c - z i) * (y - w * z i))
      = (∏ i ∈ J.erase c, (z c - w * z i) / (z c - z i)) *
        ∏ i ∈ J.erase c, (y - q * z i) / (y - w * z i) by
        rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ => by rw [mul_div_mul_comm]]
    generalize y - q * z c = D2 at a2 ⊢
    generalize y - w * z c = D3 at a3 ⊢
    field_simp
  have S1 : (1 - q) * ∑ i ∈ J, g z q J i * (z i / (z i - y))
      = 1 - ∏ i ∈ J, (y - q * z i) / (y - z i) := by
    rw [hF, mul_sum, sub_add_cancel_left, ← sum_neg_distrib]
    refine sum_congr rfl fun c hc => ?_
    have a1 := sub_ne_zero.mpr (h1 c hc); have a1' := sub_ne_zero.mpr (h1 c hc).symm
    rw [g, show z c - y = -(y - z c) by ring]; field_simp
  have S2 : (1 - q) * ∑ i ∈ J, h z q w J y i * (z i / (z i - y))
      = H * (∏ i ∈ J, (y / q - w * z i) / (y / q - z i) - ∏ i ∈ J, (y - w * z i) / (y - z i)) := by
    rw [hE1, hE2, add_sub_add_left_eq_sub, ← sum_sub_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun c hc => ?_
    have a1 := sub_ne_zero.mpr (h1 c hc); have a1' := sub_ne_zero.mpr (h1 c hc).symm
    have a2 := sub_ne_zero.mpr (h2 c hc)
    rw [hh c hc]
    simp only [e]
    generalize ∏ i ∈ J.erase c, (z c - w * z i) / (z c - z i) = P
    rw [show z c - y = -(y - z c) by ring, show y / q - z c = (y - q * z c) / q by field_simp]
    field_simp
    ring
  have S3 : ∑ c ∈ J, h z q w J y c * ((1 - w) * (q * z c) / (q * z c - w * x))
      = (1 - w) * y / (y - w * x) * (H * (∏ i ∈ J, (y / q - w * z i) / (y / q - z i)
        - ∏ i ∈ J, (w * x / q - w * z i) / (w * x / q - z i))) := by
    rw [hE2, hE3, add_sub_add_left_eq_sub, ← sum_sub_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun c hc => ?_
    have a2 := sub_ne_zero.mpr (h2 c hc); have a4 := sub_ne_zero.mpr (h4 c hc)
    have a5 := sub_ne_zero.mpr h5
    rw [hh c hc]
    simp only [e]
    generalize ∏ i ∈ J.erase c, (z c - w * z i) / (z c - z i) = P
    rw [show w * x / q - z c = -(q * z c - w * x) / q by field_simp; ring,
      show y / q - z c = (y - q * z c) / q by field_simp]
    field_simp
    ring
  have S0 : ∑ i ∈ J, (g z q J i - h z q w J y i) * (z i / (z i - y))
      = ∑ i ∈ J, g z q J i * (z i / (z i - y)) - ∑ i ∈ J, h z q w J y i * (z i / (z i - y)) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => sub_mul _ _ _
  rw [S0, mul_sub (1 - q), S1, S2, S3, ← hE3', ← hHE]
  generalize ∏ i ∈ J, (w * x / q - w * z i) / (w * x / q - z i) = P3
  generalize ∏ i ∈ J, (y / q - w * z i) / (y / q - z i) = P2
  generalize ∏ i ∈ J, (y - w * z i) / (y - z i) = P1
  generalize H = H'
  ring

/-- The bracket for `d ∈ J`. -/
lemma scalar_zero (hz : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → z i ≠ z j) {d : ι} (hd : d ∈ J)
    (h1 : ∀ i ∈ J, i ≠ d → z i ≠ q * z d) (hdq : z d ≠ q * z d) :
    1 - (1 - q) * ∑ i ∈ J, (g z q J i - if i = d then g z q J d else 0) * (z i / (z i - q * z d))
      - g z q J d = 0 := by
  have h1' : ∀ i ∈ J, q * z d ≠ z i := by
    intro i hi
    by_cases h : i = d
    · subst h; exact hdq.symm
    · exact (h1 i hi h).symm
  have hF := pf z q J hz (q * z d) h1'
  rw [prod_eq_zero hd (by simp)] at hF
  have S1 : (1 - q) * ∑ i ∈ J, g z q J i * (z i / (z i - q * z d)) = 1 := by
    have : (1 - q) * ∑ i ∈ J, g z q J i * (z i / (z i - q * z d))
        = - ∑ c ∈ J, (1 - q) * z c / (q * z d - z c)
          * ∏ i ∈ J.erase c, (z c - q * z i) / (z c - z i) := by
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun c hc => ?_
      have a1 := sub_ne_zero.mpr (h1' c hc)
      rw [g, show z c - q * z d = -(q * z d - z c) by ring]; field_simp
    rw [this]; linear_combination hF
  have S0 : ∑ i ∈ J, (g z q J i - if i = d then g z q J d else 0) * (z i / (z i - q * z d))
      = ∑ i ∈ J, g z q J i * (z i / (z i - q * z d)) - g z q J d * (z d / (z d - q * z d)) := by
    have : ∑ i ∈ J, (if i = d then g z q J d else 0) * (z i / (z i - q * z d))
        = g z q J d * (z d / (z d - q * z d)) := by
      rw [sum_eq_single d (fun b _ hb => by simp [hb]) (fun h => absurd hd h)]; simp
    rw [← this, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => sub_mul _ _ _
  rw [S0, mul_sub (1 - q), S1]
  have : z d - q * z d ≠ 0 := sub_ne_zero.mpr hdq
  have e : (1 - q) * (z d / (z d - q * z d)) = 1 := by
    rw [← mul_div_assoc, div_eq_one_iff_eq this]; ring
  linear_combination g z q J d * e
end scalar

/-! ## The model -/

/-- `N = |ι|` particles. `K` is a field of functions of the coordinates `Q_i = e^{q_i}` over the
field `F` of constants, and `τ i` is the shift `Q_i ↦ q Q_i` (the operator `⊤_i` of the paper).
The coordinates are generic: no `Q_i` is a constant multiple of another. -/
structure Model (ι F K : Type*) [Field F] [Field K] [Algebra F K] [DecidableEq ι] where
  Q : ι → K
  q : F
  ω : F
  τ : ι → (K →ₐ[F] K)
  τ_comm : ∀ i j, τ i * τ j = τ j * τ i
  τ_Q : ∀ i j, τ i (Q j) = if i = j then algebraMap F K q * Q j else Q j
  q_ne_zero : q ≠ 0
  q_ne_one : q ≠ 1
  ω_ne_one : ω ≠ 1
  Q_ne_zero : ∀ i, Q i ≠ 0
  generic : ∀ i j, i ≠ j → ∀ c : F, Q i ≠ algebraMap F K c * Q j

namespace Model
universe uK
variable {ι F : Type*} {K : Type uK} [Field F] [Field K] [Algebra F K] [DecidableEq ι] [Fintype ι]
variable (M : Model ι F K)

/-- Operators acting on `K`. -/
abbrev Op (F K : Type*) [Field F] [Field K] [Algebra F K] := Module.End F K

/-- `q` and `ω` as elements of `K`. -/
def q' : K := algebraMap F K M.q
/-- `ω` in `K`. -/
def w' : K := algebraMap F K M.ω

/-- Multiplication by a function. -/
def mm : K →ₐ[F] Op F K := Algebra.lmul F K
/-- A shift as an operator. -/
def sh (f : K →ₐ[F] K) : Op F K := f.toLinearMap

/-- `b_j` of (3.28). -/
def b (j : ι) : K := ∏ a ∈ univ.erase j, (M.w' * M.Q j - M.Q a) / (M.Q j - M.Q a)
/-- Coefficient of `⊤_j` in `L_{ij}`. -/
def l (i j : ι) : K := (M.Q i - M.w' * M.Q i) / (M.Q i - M.w' * M.Q j) * M.b j
/-- The quantum `L`-operator (3.28). -/
def L : Matrix ι ι (Op F K) := Matrix.of fun i j => mm (F := F) (M.l i j) * sh (M.τ j)

/-- The matrix unit `E_{ij}`. -/
def E (i j : ι) : Matrix ι ι K := Matrix.single i j 1

open scoped Kronecker in
/-- `R̄₂₁^{t₂} R₊₁₂^{t₂}`, Eq. (3.33). -/
def Xp : Matrix (ι × ι) (ι × ι) K :=
  1 + (1 - M.q') • ∑ i, ∑ j, (M.Q i / (M.Q i - M.q' * M.Q j)) • (E i j ⊗ₖ (E i j - E j j))

open scoped Kronecker in
/-- `R̄₂₁^{t₂} R₋₁₂^{t₂}`, Eq. (3.34). -/
def Xm : Matrix (ι × ι) (ι × ι) K :=
  1 + (1 - M.q') • ∑ i, ∑ j, ((M.Q j / (M.Q i - M.q' * M.Q j)) • (E i j ⊗ₖ (E i j - E j j))
    + (1 / M.q') • ((E i i - E i j) ⊗ₖ E j j))

open scoped Kronecker in
/-- `C₁₂^{t₂} = ∑ E_{ij} ⊗ E_{ij}`. -/
def Ct : Matrix (ι × ι) (ι × ι) K := ∑ i, ∑ j, E i j ⊗ₖ E i j

open scoped Kronecker in
/-- `L₁ = L ⊗ 1`. -/
def L1 : Matrix (ι × ι) (ι × ι) (Op F K) := M.L ⊗ₖ (1 : Matrix ι ι (Op F K))

/-- The trace formula (3.32) with a given matrix `X` between the `k` factors `L₁`. -/
def trI (X : Matrix (ι × ι) (ι × ι) K) (k : ℕ) : Op F K :=
  Matrix.trace (Ct.map (mm (F := F)) * (M.L1 * (X.map (mm (F := F)) * M.L1) ^ (k - 1)))

/-- `I_k^+`, Eq. (3.32). -/
def Ip (k : ℕ) : Op F K := M.trI M.Xp k
/-- `I_k^-`, Eq. (3.32). -/
def Im (k : ℕ) : Op F K := M.trI M.Xm k

lemma pw (J : Finset ι) : (J : Set ι).Pairwise (Function.onFun Commute M.τ) :=
  fun i _ j _ _ => M.τ_comm i j

/-- The composite shift `∏_{i ∈ J} ⊤_i`. -/
def T (J : Finset ι) : K →ₐ[F] K := J.noncommProd M.τ (M.pw J)

/-- Coefficient of the Macdonald operator. -/
def sc (J : Finset ι) : K := M.w' ^ (J.card * (J.card - 1) / 2) *
  ∏ i ∈ J, ∏ j ∈ Jᶜ, (M.w' * M.Q i - M.Q j) / (M.Q i - M.Q j)

/-- The Macdonald operators (3.35). -/
def S (k : ℕ) : Op F K := ∑ J ∈ powersetCard k univ, mm (F := F) (M.sc J) * sh (M.T J)


/-! ### Shifts -/

lemma sh_mul (f h : K →ₐ[F] K) : sh (f * h) = sh f * sh h := rfl

lemma sh_mm (f : K →ₐ[F] K) (r : K) : sh f * mm (F := F) r = mm (F := F) (f r) * sh f := by
  ext x; simp [sh, mm]

lemma T_insert {a : ι} {J : Finset ι} (ha : a ∉ J) : M.T (insert a J) = M.T J * M.τ a := by
  rw [T, noncommProd_insert_of_notMem' _ _ _ _ ha, T]

lemma T_Q (J : Finset ι) (i : ι) : M.T J (M.Q i) = if i ∈ J then M.q' * M.Q i else M.Q i := by
  induction J using Finset.induction_on with
  | empty => simp [T]
  | insert a J ha ih =>
    rw [M.T_insert ha, AlgHom.mul_apply, M.τ_Q]
    by_cases h : a = i
    · subst h; simp [ha] at ih ⊢; rw [ih]; rfl
    · rw [ite_eq_right h, ih]; simp [mem_insert, Ne.symm h]

lemma T_q (f : K →ₐ[F] K) : f M.q' = M.q' := f.commutes _
lemma T_w (f : K →ₐ[F] K) : f M.w' = M.w' := f.commutes _

lemma q'_ne_zero : M.q' ≠ 0 := by simpa [q'] using M.q_ne_zero
lemma q'_ne_one : M.q' ≠ 1 := fun h => M.q_ne_one ((algebraMap F K).injective (by simpa [q'] using h))
lemma w'_ne_one : M.w' ≠ 1 := fun h => M.ω_ne_one ((algebraMap F K).injective (by simpa [w'] using h))

lemma Q_inj {i j : ι} (h : i ≠ j) : M.Q i ≠ M.Q j := by
  simpa using M.generic i j h 1
lemma Q_q {i j : ι} (h : i ≠ j) : M.Q i ≠ M.q' * M.Q j := M.generic i j h _
lemma Q_w {i j : ι} (h : i ≠ j) : M.Q i ≠ M.w' * M.Q j := M.generic i j h _
lemma Q_wq {i j : ι} (h : i ≠ j) : M.Q i ≠ M.w' * (M.q' * M.Q j) := by
  have := M.generic i j h (M.ω * M.q)
  rwa [map_mul, mul_assoc] at this
lemma qQ_w {i j : ι} (h : i ≠ j) : M.q' * M.Q i ≠ M.w' * M.Q j := by
  intro e
  apply M.generic i j h (M.q⁻¹ * M.ω)
  rw [map_mul, map_inv₀, mul_assoc]
  change M.Q i = M.q'⁻¹ * (M.w' * M.Q j)
  rw [← e, inv_mul_cancel_left₀ M.q'_ne_zero]

/-! ### The multiplicity free partial sums -/

/-- Ratio of the coefficient of `U_{ad}` to that of the Macdonald operator. -/
def θ (J : Finset ι) (a d : ι) : K :=
  if a ∈ J then (if d = a then g M.Q M.q' J a else if d ∈ J then 0
    else h M.Q M.q' M.w' J (M.Q d) a) else 0

/-- `U_k[a,d]`, the closed form of `∑_m (-1)^(m-1) S_{k-m} W_m[a,d]`. -/
def U (k : ℕ) (a d : ι) : Op F K :=
  ∑ J ∈ powersetCard k univ, mm (F := F) (M.sc J * M.θ J a d) * sh (M.T J)

lemma U_trace (k : ℕ) : ∑ a, M.U k a a = (∑ n ∈ range k, M.q ^ n) • M.S k := by
  simp only [U]
  rw [sum_comm, S, smul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have hk := (mem_powersetCard.mp hJ).2
  rw [← sum_mul, ← map_sum, ← mul_sum]
  have : ∑ a, M.θ J a a = algebraMap F K (∑ n ∈ range k, M.q ^ n) := by
    simp only [θ, ite_true]
    rw [sum_ite_mem, univ_inter, g_sum (fun i _ j _ h => M.Q_inj h) (fun i _ => M.Q_ne_zero i)
      M.q'_ne_one, hk, map_sum]
    simp [q']
  rw [this, mul_comm, ← Algebra.smul_def, map_smul, smul_mul_assoc]

lemma sc_insert {a : ι} {J : Finset ι} (ha : a ∉ J) :
    M.sc (insert a J) * ∏ i ∈ J, (M.Q a - M.w' * M.Q i) / (M.Q a - M.Q i)
      = M.sc J * M.T J (M.b a) *
        ∏ i ∈ J, (M.w' * M.Q a - M.w' * (M.q' * M.Q i)) / (M.w' * M.Q a - M.q' * M.Q i) := by
  have hc : Jᶜ = insert a (insert a J)ᶜ := by
    ext x; simp only [mem_compl, mem_insert, not_or]
    by_cases hx : x = a
    · subst hx; simp [ha]
    · simp [hx]
  have ha' : a ∉ (insert a J)ᶜ := by simp
  have he : univ.erase a = J ∪ (insert a J)ᶜ := by
    ext x; simp only [mem_erase, mem_univ, and_true, mem_union, mem_compl, mem_insert, not_or]
    by_cases hx : x = a
    · subst hx; simp [ha]
    · simp [hx, em]
  have hd : Disjoint J (insert a J)ᶜ := by
    rw [disjoint_left]; intro x hx; simp [hx]
  have hb : M.T J (M.b a) = (∏ i ∈ J, (M.w' * M.Q a - M.q' * M.Q i) / (M.Q a - M.q' * M.Q i))
      * ∏ c ∈ (insert a J)ᶜ, (M.w' * M.Q a - M.Q c) / (M.Q a - M.Q c) := by
    rw [b, map_prod, he, prod_union hd]
    congr 1
    · refine prod_congr rfl fun i hi => ?_
      simp [M.T_Q, M.T_w, ha, hi]
    · refine prod_congr rfl fun i hi => ?_
      have : i ∉ J := fun h => by simp [h] at hi
      simp [M.T_Q, M.T_w, ha, this]
  have h1 : (∏ i ∈ J, (M.w' * M.Q a - M.q' * M.Q i) / (M.Q a - M.q' * M.Q i))
      * ∏ i ∈ J, (M.w' * M.Q a - M.w' * (M.q' * M.Q i)) / (M.w' * M.Q a - M.q' * M.Q i)
      = M.w' ^ J.card := by
    rw [← prod_mul_distrib, prod_eq_pow_card]
    intro i hi
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    have e1 := sub_ne_zero.mpr (M.qQ_w hia).symm
    have e2 := sub_ne_zero.mpr (M.Q_q hia.symm)
    rw [← mul_sub, mul_comm (_ / _), div_mul_div_cancel₀ e1, mul_div_assoc, div_self e2, mul_one]
  have h2 : ∏ i ∈ J, (M.w' * M.Q i - M.Q a) / (M.Q i - M.Q a)
      = ∏ i ∈ J, (M.Q a - M.w' * M.Q i) / (M.Q a - M.Q i) :=
    prod_congr rfl fun i _ => by rw [← neg_sub, ← neg_sub (M.Q a), neg_div_neg_eq]
  have hcard : (J.card + 1) * (J.card + 1 - 1) / 2 = J.card * (J.card - 1) / 2 + J.card := by
    rw [Nat.add_sub_cancel]
    have := Nat.triangle_succ J.card
    exact this
  rw [hb, sc, sc, card_insert_of_notMem ha, hcard, pow_add, prod_insert ha, hc]
  simp_rw [prod_insert ha']
  rw [prod_mul_distrib, h2, ← h1]
  ring


/-- The row action of `X⁺`, on scalar level after commuting functions through the shift `f`. -/
def Y (J : Finset ι) (c d : ι) : K :=
  M.θ J c d + if c = d then (1 - M.q') * ∑ i, (M.θ J i i - M.θ J i c) *
    M.T J (M.Q i / (M.Q i - M.q' * M.Q c)) else 0

lemma T_l (J : Finset ι) (c a : ι) : M.T J (M.l c a) =
    (1 - M.w') * M.T J (M.Q c) / (M.T J (M.Q c) - M.w' * M.T J (M.Q a)) * M.T J (M.b a) := by
  rw [l, map_mul, map_div₀, map_sub, map_sub, map_mul, map_mul, M.T_w]
  congr 2; ring

lemma θ_notMem {J : Finset ι} {a : ι} (d : ι) (h : a ∉ J) : M.θ J a d = 0 := by simp [θ, h]

lemma θ_self {J : Finset ι} {a : ι} (h : a ∈ J) : M.θ J a a = g M.Q M.q' J a := by simp [θ, h]

lemma key (J : Finset ι) (a d : ι) :
    M.sc J * (M.T J (M.l d a) - ∑ c, M.Y J c d * M.T J (M.l c a)) =
      if a ∈ J then 0 else M.sc (insert a J) * M.θ (insert a J) a d := by
  have hz : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → M.Q i ≠ M.Q j := fun i _ j _ h => M.Q_inj h
  have hsplit : ∀ F : ι → K, (∀ i, i ∉ J → F i = 0) → ∑ i, F i = ∑ i ∈ J, F i := fun F hF =>
    (sum_subset (subset_univ J) fun i _ hi => hF i hi).symm
  have hw1 : (1 : K) - M.w' ≠ 0 := sub_ne_zero.mpr M.w'_ne_one.symm
  by_cases hd : d ∈ J
  · -- everything vanishes
    have hY : ∀ c, M.Y J c d * M.T J (M.l c a) = if c = d then
        (1 : K) * M.T J (M.l d a) else 0 := by
      intro c
      by_cases hcd : c = d
      · subst hcd
        rw [ite_eq_left rfl]
        congr 1
        have hs := scalar_zero (z := M.Q) (q := M.q') hz hd (fun i _ h => M.Q_q h)
          (fun h => M.q'_ne_one (mul_right_cancel₀ (M.Q_ne_zero c) (by rw [← h, one_mul])))
        rw [Y, ite_eq_left rfl, M.θ_self hd, hsplit _ (fun i hi => by
          rw [M.θ_notMem _ hi, M.θ_notMem _ hi, sub_zero, zero_mul])]
        rw [sum_congr rfl (g := fun i => (g M.Q M.q' J i - if i = c then g M.Q M.q' J c else 0) *
          (M.Q i / (M.Q i - M.q' * M.Q c))) (fun i hi => ?_)]
        · linear_combination -hs
        · rw [M.θ_self hi]
          congr 1
          · congr 1
            by_cases hic : i = c
            · subst hic; simp [θ, hi]
            · simp [θ, hic, Ne.symm hic, hd]
          · rw [map_div₀, map_sub, map_mul, M.T_Q, M.T_Q, M.T_q, ite_eq_left hi, ite_eq_left hd,
              ← mul_sub, mul_div_mul_left _ _ M.q'_ne_zero]
      · rw [ite_eq_right hcd, Y, ite_eq_right hcd]
        simp [θ, hd, Ne.symm hcd]
    rw [sum_congr rfl fun c _ => hY c, sum_ite_eq' univ d, ite_eq_left (mem_univ d), one_mul,
      sub_self, mul_zero]
    by_cases ha : a ∈ J
    · simp [ha]
    · have : d ≠ a := fun h => ha (h ▸ hd)
      simp [ha, θ, this, hd]
  · -- the main case
    set x := M.T J (M.Q a) with hx
    set β := M.T J (M.b a) with hβ
    have hTd : M.T J (M.Q d) = M.Q d := by rw [M.T_Q, ite_eq_right hd]
    have h5 : M.Q d ≠ M.w' * x := by
      rw [hx, M.T_Q]
      by_cases had : a = d
      · subst had; rw [ite_eq_right hd]
        exact fun h => M.w'_ne_one (mul_right_cancel₀ (M.Q_ne_zero a) (by rw [← h, one_mul]))
      · split_ifs
        · exact M.Q_wq (Ne.symm had)
        · exact M.Q_w (Ne.symm had)
    have h4 : ∀ i ∈ J, M.q' * M.Q i ≠ M.w' * x := by
      intro i hi
      rw [hx, M.T_Q]
      by_cases hai : i = a
      · subst hai; rw [ite_eq_left hi]
        exact fun h => M.w'_ne_one (mul_right_cancel₀
          (mul_ne_zero M.q'_ne_zero (M.Q_ne_zero i)) (by rw [← h, one_mul]))
      · split_ifs
        · intro h
          exact M.Q_w hai (mul_left_cancel₀ M.q'_ne_zero (by rw [h]; ring))
        · exact M.qQ_w hai
    have hne : ∀ i ∈ J, d ≠ i := fun i hi h => hd (h ▸ hi)
    have main := scalar_main (z := M.Q) (q := M.q') (w := M.w') hz (x := x) (M.Q_ne_zero d)
      (fun i hi => M.Q_inj (hne i hi)) (fun i hi => M.Q_q (hne i hi))
      (fun i hi => M.Q_w (hne i hi)) h4 h5 M.q'_ne_zero
    have hYd : M.Y J d d = (1 - M.q') * ∑ i ∈ J, (g M.Q M.q' J i - h M.Q M.q' M.w' J (M.Q d) i)
        * (M.Q i / (M.Q i - M.Q d)) := by
      rw [Y, ite_eq_left rfl, M.θ_notMem _ hd, zero_add, hsplit _ (fun i hi => by
          rw [M.θ_notMem _ hi, M.θ_notMem _ hi, sub_zero, zero_mul])]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [M.θ_self hi]
      congr 1
      · simp [θ, hi, hd, hne i hi]
      · rw [map_div₀, map_sub, map_mul, M.T_Q, M.T_Q, M.T_q, ite_eq_left hi, ite_eq_right hd,
          ← mul_sub, mul_div_mul_left _ _ M.q'_ne_zero]
    have hsum : ∑ c, M.Y J c d * M.T J (M.l c a) = (M.Y J d d * ((1 - M.w') * M.Q d /
        (M.Q d - M.w' * x)) + ∑ c ∈ J, h M.Q M.q' M.w' J (M.Q d) c *
          ((1 - M.w') * (M.q' * M.Q c) / (M.q' * M.Q c - M.w' * x))) * β := by
      rw [← add_sum_erase _ _ (mem_univ d), M.T_l, hTd, add_mul, sum_mul, mul_assoc]
      congr 1
      have hsub : J ⊆ univ.erase d := fun i hi => by simp [(hne i hi).symm]
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun c hc => ?_
        rw [M.T_l, M.T_Q J c, ite_eq_left hc, Y, ite_eq_right (hne c hc).symm, mul_assoc]
        simp only [θ, hc, hd, hne c hc, ite_true, ite_false, add_zero]
        rfl
      · intro c hc hcJ
        have : c ≠ d := (mem_erase.mp hc).1
        rw [Y, ite_eq_right this, M.θ_notMem _ hcJ]; simp
    rw [hsum, M.T_l, hTd, hYd]
    have e : ∀ ℓ s t : K, M.sc J * (ℓ * β - (s * ℓ + t) * β) = M.sc J * β * (ℓ * (1 - s) - t) := by
      intros; ring
    rw [e, main]
    by_cases ha : a ∈ J
    · have h0 : ∏ i ∈ J, (M.w' * x - M.w' * (M.q' * M.Q i)) / (M.w' * x - M.q' * M.Q i) = 0 :=
        prod_eq_zero ha (by rw [hx, M.T_Q, ite_eq_left ha, sub_self, zero_div])
      rw [ite_eq_left ha, h0, mul_zero, mul_zero]
    · have hxa : x = M.Q a := by rw [hx, M.T_Q, ite_eq_right ha]
      rw [ite_eq_right ha, hxa]
      have hs := M.sc_insert ha
      have hH : ∏ i ∈ J, (M.Q a - M.w' * M.Q i) / (M.Q a - M.Q i) ≠ 0 ∨ True := Or.inr trivial
      have hθ : M.θ (insert a J) a d = (1 - M.w') * M.Q d / (M.Q d - M.w' * M.Q a) *
          (∏ i ∈ J, (M.Q d - M.q' * M.Q i) / (M.Q d - M.w' * M.Q i)) *
          ∏ i ∈ J, (M.Q a - M.w' * M.Q i) / (M.Q a - M.Q i) := by
        by_cases had : d = a
        · subst had
          rw [M.θ_self (mem_insert_self _ _), g, erase_insert ha]
          have : (1 - M.w') * M.Q d / (M.Q d - M.w' * M.Q d) = 1 := by
            rw [← one_sub_mul, div_self (mul_ne_zero hw1 (M.Q_ne_zero d))]
          rw [this, one_mul, ← prod_mul_distrib]
          exact prod_congr rfl fun i hi =>
            (div_mul_div_cancel₀ (sub_ne_zero.mpr (M.Q_w (hne i hi)))).symm
        · have h1 : d ∉ insert a J := by simp [had, hd]
          rw [θ, ite_eq_left (mem_insert_self _ _), ite_eq_right had, ite_eq_right h1, h,
            erase_insert ha, mul_assoc, ← prod_mul_distrib]
          congr 1
          refine prod_congr rfl fun i _ => ?_
          rw [div_mul_div_comm, mul_comm (M.Q a - _), mul_comm (M.Q a - _)]
      rw [hθ]
      linear_combination -((1 - M.w') * M.Q d / (M.Q d - M.w' * M.Q a) *
          (∏ i ∈ J, (M.Q d - M.q' * M.Q i) / (M.Q d - M.w' * M.Q i))) * hs

/-- Right action of `X⁺` on a row vector `W`, whose entries are indexed by pairs `(c,d)`. -/
def rX (W : ι → ι → Op F K) (c d : ι) : Op F K :=
  W c d + if c = d then (1 - M.q) • ∑ i, (W i i - W i c) *
    mm (F := F) (M.Q i / (M.Q i - M.q' * M.Q c)) else 0

/-- `W ↦ W X⁺ L₁`. -/
def Φ (W : ι → ι → Op F K) (a d : ι) : Op F K := ∑ c, M.rX W c d * M.L c a

lemma term_mul (r s : K) (f h : K →ₐ[F] K) :
    (mm (F := F) r * sh f) * (mm (F := F) s * sh h) = mm (F := F) (r * f s) * sh (f * h) := by
  rw [mul_assoc, ← mul_assoc (sh f), sh_mm, sh_mul, map_mul]; simp only [mul_assoc]

lemma rX_U (k : ℕ) (c d : ι) : M.rX (M.U k) c d =
    ∑ J ∈ powersetCard k univ, mm (F := F) (M.sc J * M.Y J c d) * sh (M.T J) := by
  by_cases h : c = d
  · subst h
    simp only [rX, Y, ite_true, U]
    simp_rw [mul_add, map_add, add_mul]
    rw [sum_add_distrib]
    congr 1
    simp_rw [← sum_sub_distrib, sum_mul, ← sub_mul, mul_assoc, sh_mm, ← mul_assoc, ← map_sub,
      ← map_mul]
    rw [sum_comm, smul_sum]
    refine sum_congr rfl fun J _ => ?_
    rw [← sum_mul, ← map_sum, ← smul_mul_assoc, ← map_smul, Algebra.smul_def, map_sub, map_one]
    congr 2
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change (1 - M.q') * _ = _
    ring
  · simp [rX, Y, h, U]

/-- The inductive step. -/
theorem U_succ (k : ℕ) (a d : ι) : M.U (k + 1) a d = M.S k * M.L d a - M.Φ (M.U k) a d := by
  have h1 : M.S k * M.L d a - M.Φ (M.U k) a d = ∑ J ∈ powersetCard k univ,
      mm (F := F) (if a ∈ J then 0 else M.sc (insert a J) * M.θ (insert a J) a d)
        * sh (M.T J * M.τ a) := by
    rw [Φ, S, sum_mul]
    simp_rw [M.rX_U, sum_mul, L, Matrix.of_apply, term_mul]
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun J _ => ?_
    rw [← sum_mul, ← sub_mul, ← map_sum, ← map_sub, ← M.key J a d]
    congr 2
    rw [mul_sub, mul_sum]
    simp only [mul_assoc]
  rw [h1, U]
  symm
  have h2 : ∀ J ∈ powersetCard k (univ : Finset ι),
      mm (F := F) (if a ∈ J then 0 else M.sc (insert a J) * M.θ (insert a J) a d)
        * sh (M.T J * M.τ a) = if a ∉ J then
          mm (F := F) (M.sc (insert a J) * M.θ (insert a J) a d) * sh (M.T (insert a J)) else 0 := by
    intro J _
    by_cases ha : a ∈ J
    · simp [ha]
    · simp [ha, M.T_insert ha]
  rw [sum_congr rfl h2, ← sum_filter]
  have h3 : ∀ J ∈ powersetCard (k + 1) (univ : Finset ι), J ∉ (powersetCard (k + 1) univ).filter
      (a ∈ ·) → mm (F := F) (M.sc J * M.θ J a d) * sh (M.T J) = 0 := by
    intro J hJ h
    have : a ∉ J := fun h' => h (mem_filter.mpr ⟨hJ, h'⟩)
    rw [M.θ_notMem _ this]; simp
  rw [← sum_subset (filter_subset _ _) h3]
  refine sum_bij' (fun J _ => insert a J) (fun J _ => J.erase a) ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    simp only [mem_filter, mem_powersetCard] at hJ ⊢
    exact ⟨⟨subset_univ _, by rw [card_insert_of_notMem hJ.2, hJ.1.2]⟩, mem_insert_self _ _⟩
  · intro J hJ
    simp only [mem_filter, mem_powersetCard] at hJ ⊢
    exact ⟨⟨subset_univ _, by rw [card_erase_of_mem hJ.2, hJ.1.2]; rfl⟩, notMem_erase _ _⟩
  · intro J hJ; exact erase_insert (mem_filter.mp hJ).2
  · intro J hJ; exact insert_erase (mem_filter.mp hJ).2
  · intro J hJ; rfl

lemma U_zero : M.U 0 = 0 := by
  ext1 a; ext1 d; simp [U, θ]

lemma S_zero : M.S 0 = 1 := by
  simp [S, sc, T]; rfl


lemma sgn_mul {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    (-1) ^ (m + 1) * a * b = -((-1) ^ m * a * b) := by
  rw [pow_succ, mul_neg_one, neg_mul, neg_mul]

lemma sgn_sq {R : Type*} [Ring R] (m : ℕ) : (-1 : R) ^ m * (-1) ^ m = 1 := by
  rw [← pow_add]; exact Even.neg_one_pow ⟨m, rfl⟩

lemma sgn_smul {R : Type*} [Ring R] [Module F R] [IsScalarTower F R R]
    [SMulCommClass F R R] (m : ℕ) (r p : F) (s x t l : R) :
    (-1) ^ (m + 1) * s * r • (x - p • (t * l))
      = -(r • ((-1) ^ m * s * x - p • ((-1) ^ m * s * t * l))) := by
  rw [sgn_mul, mul_smul_comm, mul_sub, mul_smul_comm]; simp only [mul_assoc]

lemma rX_smul (A : Op F K) (W : ι → ι → Op F K) (c d : ι) :
    M.rX (fun a b => A * W a b) c d = A * M.rX W c d := by
  by_cases h : c = d
  · subst h
    simp only [rX, ite_true, mul_add, mul_smul_comm, mul_sum, ← mul_sub, mul_assoc]
  · simp [rX, h]

lemma rX_sum {κ : Type*} (s : Finset κ) (W : κ → ι → ι → Op F K) (c d : ι) :
    M.rX (fun a b => ∑ m ∈ s, W m a b) c d = ∑ m ∈ s, M.rX (W m) c d := by
  by_cases h : c = d
  · subst h
    simp only [rX, ite_true, sum_add_distrib, ← smul_sum, ← sum_sub_distrib, sum_mul]
    rw [sum_comm]
  · simp [rX, h]

lemma Φ_smul (A : Op F K) (W : ι → ι → Op F K) (a d : ι) :
    M.Φ (fun a b => A * W a b) a d = A * M.Φ W a d := by
  simp only [Φ, rX_smul, mul_sum, mul_assoc]

lemma Φ_sum {κ : Type*} (s : Finset κ) (W : κ → ι → ι → Op F K) (a d : ι) :
    M.Φ (fun a b => ∑ m ∈ s, W m a b) a d = ∑ m ∈ s, M.Φ (W m) a d := by
  simp only [Φ, rX_sum, sum_mul]
  rw [sum_comm]

/-- `W_{m+1}` for the plus family. -/
def Wp : ℕ → ι → ι → Op F K
  | 0 => fun a d => M.L d a
  | m + 1 => M.Φ (Wp m)

/-- `W_{m+1}` for the minus family. -/
def Wm : ℕ → ι → ι → Op F K
  | 0 => fun a d => M.L d a
  | m + 1 => fun a d => M.q⁻¹ • (M.Φ (Wm m) a d - (1 - M.q) • ((∑ i, Wm m i i) * M.L d a))

/-- The closed form is the alternating sum of the row vectors of the plus family. -/
theorem U_eq_plus (k : ℕ) : ∀ a d, M.U (k + 1) a d =
    ∑ m ∈ range (k + 1), ((-1) ^ m * M.S (k - m)) * M.Wp m a d := by
  induction k with
  | zero =>
    intro a d
    rw [M.U_succ, M.U_zero, M.S_zero]
    simp [Φ, rX, Wp, M.S_zero]
  | succ k ih =>
    intro a d
    rw [M.U_succ, show M.U (k + 1) = fun a d => ∑ m ∈ range (k + 1),
      ((-1) ^ m * M.S (k - m)) * M.Wp m a d from funext₂ ih, Φ_sum, sum_range_succ' _ (k + 1)]
    simp only [Φ_smul, Wp, pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_add_right]
    rw [sub_eq_neg_add, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    exact (sgn_mul _ _ _).symm

/-- `[k]_q`. -/
def br (q : F) (k : ℕ) : F := ∑ n ∈ range k, q ^ n

lemma br_inv (q : F) (hq : q ≠ 0) (k : ℕ) : (q⁻¹) ^ k * br q (k + 1) = br q⁻¹ (k + 1) := by
  rw [br, br, mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun n hn => ?_
  have : n ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hn)
  rw [show k + 1 - 1 - n = k - n by omega]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le this
  rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hq, one_pow, mul_one]

lemma br_inv' (q : F) (k : ℕ) : (q⁻¹ - 1) * br q⁻¹ k = q⁻¹ ^ k - 1 := by
  rw [mul_comm]; exact geom_sum_mul _ _

/-- For the minus family the same closed form appears, up to a power of `q`. -/
theorem U_eq_minus (k : ℕ) : ∀ a d, (M.q⁻¹) ^ k • M.U (k + 1) a d =
    ∑ m ∈ range (k + 1), ((-1) ^ m * M.S (k - m)) * M.Wm m a d := by
  induction k with
  | zero =>
    intro a d
    rw [M.U_succ, M.U_zero, M.S_zero]
    simp [Φ, rX, Wm, M.S_zero]
  | succ k ih =>
    intro a d
    have hq := M.q_ne_zero
    have ht : ∑ m ∈ range (k + 1), ((-1) ^ m * M.S (k - m)) * ∑ i, M.Wm m i i
        = br M.q⁻¹ (k + 1) • M.S (k + 1) := by
      rw [← br_inv _ hq, mul_smul, br, ← M.U_trace, smul_sum]
      simp_rw [ih, mul_sum]
      rw [sum_comm]
    have hΦ : (M.q⁻¹) ^ k • M.Φ (M.U (k + 1)) a d = ∑ m ∈ range (k + 1),
        ((-1) ^ m * M.S (k - m)) * M.Φ (M.Wm m) a d := by
      have h1 : (fun a d => (algebraMap F (Op F K) (M.q⁻¹ ^ k)) * M.U (k + 1) a d) = fun a d =>
          ∑ m ∈ range (k + 1), ((-1) ^ m * M.S (k - m)) * M.Wm m a d := by
        funext a d; rw [← ih, Algebra.smul_def]
      have h2 := congrFun (congrFun (congrArg M.Φ h1) a) d
      rw [Φ_smul, Φ_sum, ← Algebra.smul_def] at h2
      rw [h2]; simp only [Φ_smul]
    rw [M.U_succ, sum_range_succ' _ (k + 1)]
    simp only [Wm, pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_add_right]
    have h3 : ∑ m ∈ range (k + 1), (-1) ^ (m + 1) * M.S (k - m) *
        M.q⁻¹ • (M.Φ (M.Wm m) a d - (1 - M.q) • ((∑ i, M.Wm m i i) * M.L d a))
        = -(M.q⁻¹ • (M.q⁻¹ ^ k • M.Φ (M.U (k + 1)) a d
          - (1 - M.q) • ((br M.q⁻¹ (k + 1) • M.S (k + 1)) * M.L d a))) := by
      rw [hΦ, ← ht, sum_mul, smul_sum, ← sum_sub_distrib, smul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun m _ => ?_
      generalize M.Φ (M.Wm m) a d = x
      generalize M.S (k - m) = s
      generalize ∑ i, M.Wm m i i = t
      generalize M.L d a = l
      rw [sgn_mul, mul_smul_comm, mul_sub, mul_smul_comm]
      simp only [mul_assoc]
    rw [h3]
    have h4 := br_inv' M.q (k + 1)
    have h5 : M.q⁻¹ * (1 - M.q) = M.q⁻¹ - 1 := by rw [mul_sub, mul_one, inv_mul_cancel₀ hq]
    rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_mul_assoc, smul_smul, h5, h4, sub_smul,
      one_smul, ← pow_succ']
    abel

/-! ### The trace formula, literally -/

lemma Ct_apply (p r : ι × ι) : (Ct : Matrix (ι × ι) (ι × ι) K) p r =
    if p.1 = p.2 ∧ r.1 = r.2 then 1 else 0 := by
  obtain ⟨p1, p2⟩ := p; obtain ⟨r1, r2⟩ := r
  simp only [Ct, E, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
  rw [sum_eq_single p1 (by intro b _ hb; simp [hb]) (by simp),
    sum_eq_single r1 (by intro b _ hb; simp [hb]) (by simp)]
  simp [ite_and]

lemma tr_Ct (R : Matrix (ι × ι) (ι × ι) (Op F K)) :
    Matrix.trace (Ct.map (mm (F := F)) * R) = ∑ a, ∑ j, R (j, j) (a, a) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Ct_apply,
    Fintype.sum_prod_type]
  simp only [ite_and, apply_ite (mm (F := F)), map_one, map_zero, ite_mul, one_mul, zero_mul]
  simp

lemma Xp_apply (p r : ι × ι) : M.Xp p r = (if p = r then 1 else 0) + (1 - M.q') *
    ((M.Q p.1 / (M.Q p.1 - M.q' * M.Q r.1)) * (if r.2 = r.1 then
      (if p.2 = p.1 then 1 else 0) - (if p.2 = r.1 then 1 else 0) else 0)) := by
  obtain ⟨p1, p2⟩ := p; obtain ⟨r1, r2⟩ := r
  simp only [Xp, E, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
  rw [sum_eq_single p1 (by intro b _ hb; simp [hb]) (by simp),
    sum_eq_single r1 (by intro b _ hb; simp [hb]) (by simp)]
  grind

lemma Xm_apply (p r : ι × ι) : M.Xm p r = (if p = r then 1 else 0) + (1 - M.q') *
    ((M.Q r.1 / (M.Q p.1 - M.q' * M.Q r.1)) * (if r.2 = r.1 then
      (if p.2 = p.1 then 1 else 0) - (if p.2 = r.1 then 1 else 0) else 0)
      + 1 / M.q' * (if p.2 = r.2 then
        (if p.1 = r.1 then 1 else 0) - (if r.1 = r.2 then 1 else 0) else 0)) := by
  obtain ⟨p1, p2⟩ := p; obtain ⟨r1, r2⟩ := r
  simp only [Xm, E, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul,
    sum_add_distrib]
  congr 3
  · rw [sum_eq_single p1 (by intro b _ hb; simp [hb]) (by simp),
      sum_eq_single r1 (by intro b _ hb; simp [hb]) (by simp)]
    grind
  · simp only [← mul_sum]
    congr 1
    rw [sum_eq_single p1 (by intro b _ hb; simp [hb]) (by simp),
      sum_eq_single p2 (by intro b _ hb; simp [hb]) (by simp)]
    grind


/-- The row vector `(v| L₁ (X L₁)^m`. -/
def row (X : Matrix (ι × ι) (ι × ι) K) (m : ℕ) (a d : ι) : Op F K :=
  ∑ j, (M.L1 * (X.map (mm (F := F)) * M.L1) ^ m) (j, j) (a, d)

lemma L1_apply (p r : ι × ι) : M.L1 p r = if p.2 = r.2 then M.L p.1 r.1 else 0 := by
  simp [L1, Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma row_zero (X : Matrix (ι × ι) (ι × ι) K) (a d : ι) : M.row X 0 a d = M.L d a := by
  simp [row, L1_apply]

lemma row_succ (X : Matrix (ι × ι) (ι × ι) K) (m : ℕ) (a d : ι) : M.row X (m + 1) a d =
    ∑ c, (∑ p : ι × ι, M.row X m p.1 p.2 * mm (F := F) (X p (c, d))) * M.L c a := by
  simp only [row]
  rw [pow_succ, ← mul_assoc, ← mul_assoc]
  set R := M.L1 * (X.map (mm (F := F)) * M.L1) ^ m
  have h : ∀ j, (R * X.map (mm (F := F)) * M.L1) (j, j) (a, d) =
      ∑ c, (∑ p : ι × ι, R (j, j) p * mm (F := F) (X p (c, d))) * M.L c a := by
    intro j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_eq_single d (fun b _ hb => by rw [L1_apply]; simp [hb]) (by simp), L1_apply]
    simp [Matrix.mul_apply]
  simp_rw [h, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]

lemma trI_eq (X : Matrix (ι × ι) (ι × ι) K) (k : ℕ) : M.trI X k = ∑ a, M.row X (k - 1) a a := by
  rw [trI, tr_Ct]; rfl

lemma Xp_row (W : ι → ι → Op F K) (c d : ι) :
    ∑ p : ι × ι, W p.1 p.2 * mm (F := F) (M.Xp p (c, d)) = M.rX W c d := by
  have hq : ∀ x : K, mm (F := F) ((1 - M.q') * x) = (1 - M.q) • mm (F := F) x := by
    intro x
    rw [← map_smul, Algebra.smul_def, map_sub, map_one]; rfl
  simp only [Xp_apply, map_add, mul_add, sum_add_distrib, rX, hq, mul_smul_comm, ← smul_sum]
  congr 1
  · rw [sum_eq_single (c, d) (fun b _ hb => by simp [hb]) (by simp)]; simp
  · by_cases h : c = d
    · subst h
      simp only [ite_true]
      congr 1
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      simp only [mul_sub, map_sub, sum_sub_distrib, sub_mul]
      congr 1
      · rw [sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]; simp
      · rw [sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]; simp
    · simp [h, Ne.symm h]

lemma row_plus (m : ℕ) : M.row M.Xp m = M.Wp m := by
  induction m with
  | zero => funext a d; rw [row_zero]; rfl
  | succ m ih =>
    funext a d
    rw [row_succ, ih, Wp, Φ]
    simp only [Xp_row]

lemma Xm_eq (p r : ι × ι) : M.Xm p r = M.q'⁻¹ * (M.Xp p r - (1 - M.q') *
    (if p.1 = p.2 ∧ r.1 = r.2 then 1 else 0)) := by
  have h : M.Q p.1 - M.q' * M.Q r.1 ≠ 0 := by
    rw [sub_ne_zero]
    by_cases e : p.1 = r.1
    · rw [e]; exact fun h => M.q'_ne_one (mul_right_cancel₀ (M.Q_ne_zero r.1) (by rw [← h, one_mul]))
    · exact M.Q_q e
  have hq := M.q'_ne_zero
  rw [Xm_apply, Xp_apply]
  obtain ⟨p1, p2⟩ := p; obtain ⟨r1, r2⟩ := r
  simp only [Prod.mk.injEq] at h ⊢
  generalize M.Q p1 = A at h ⊢
  generalize M.Q r1 = B at h ⊢
  have e1 : B / (A - M.q' * B) = M.q'⁻¹ * (A / (A - M.q' * B)) - M.q'⁻¹ := by
    rw [div_eq_iff h, sub_mul, mul_assoc, div_mul_cancel₀ _ h, mul_sub, inv_mul_cancel_left₀ hq]
    ring
  rw [e1]
  generalize A / (A - M.q' * B) = C
  rw [one_div]
  generalize M.q' = q at hq ⊢
  split_ifs <;> first
    | (exfalso; grind)
    | (field_simp; ring)

lemma row_minus (m : ℕ) : M.row M.Xm m = M.Wm m := by
  induction m with
  | zero => funext a d; rw [row_zero]; rfl
  | succ m ih =>
    funext a d
    rw [row_succ, ih]
    change _ = M.q⁻¹ • ((∑ c, M.rX (M.Wm m) c d * M.L c a)
      - (1 - M.q) • ((∑ i, M.Wm m i i) * M.L d a))
    have h : ∀ c, ∑ p : ι × ι, M.Wm m p.1 p.2 * mm (F := F) (M.Xm p (c, d)) =
        M.q⁻¹ • (M.rX (M.Wm m) c d - (1 - M.q) • if c = d then ∑ i, M.Wm m i i else 0) := by
      intro c
      rw [← Xp_row]
      have h1 : ∀ p : ι × ι, mm (F := F) (M.Xm p (c, d)) = M.q⁻¹ • (mm (F := F) (M.Xp p (c, d))
          - (1 - M.q) • if p.1 = p.2 ∧ c = d then 1 else 0) := by
        intro p
        rw [Xm_eq, show (if p.1 = p.2 ∧ c = d then (1 : Op F K) else 0) =
          mm (F := F) (if p.1 = p.2 ∧ c = d then 1 else 0) by split_ifs <;> simp,
          ← map_smul, ← map_sub, ← map_smul, Algebra.smul_def, Algebra.smul_def, map_inv₀, map_sub,
          map_one]
        rfl
      simp only [h1, mul_smul_comm, ← smul_sum, mul_sub, sum_sub_distrib]
      congr 3
      rw [Fintype.sum_prod_type]
      by_cases hcd : c = d
      · simp [hcd]
      · simp [hcd]
    simp only [h, smul_mul_assoc, sub_mul, ← smul_sum, sum_sub_distrib]
    simp

/-! ### Main theorems -/

/-- **Conjecture of Arutyunov, Klabbers and Olivucci, plus family**, as ordered `q`-Newton
identities: `[k]_q S_k = ∑_{m=1}^k (-1)^{m-1} S_{k-m} I_m^+`. -/
theorem newton_plus (k : ℕ) :
    br M.q k • M.S k = ∑ m ∈ range k, (-1) ^ m * M.S (k - 1 - m) * M.Ip (m + 1) := by
  cases k with
  | zero => simp [br]
  | succ k =>
    rw [br, ← U_trace]
    simp_rw [U_eq_plus, Ip, trI_eq, row_plus, mul_sum]
    rw [sum_comm]; rfl

/-- **Minus family**: `[k]_{1/q} S_k = ∑_{m=1}^k (-1)^{m-1} S_{k-m} I_m^-`. -/
theorem newton_minus (k : ℕ) :
    br M.q⁻¹ k • M.S k = ∑ m ∈ range k, (-1) ^ m * M.S (k - 1 - m) * M.Im (m + 1) := by
  cases k with
  | zero => simp [br]
  | succ k =>
    rw [← br_inv _ M.q_ne_zero, mul_smul, br, ← U_trace, smul_sum]
    simp_rw [U_eq_minus, Im, trI_eq, row_minus, mul_sum]
    rw [sum_comm]; rfl


/-! ### Determinants -/

section det
variable {A : Type*} [CommRing A] (c s p : ℕ → A)

/-- The matrix of (3.39), of size `n + 1`. -/
def H39 (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) A := Matrix.of fun i j =>
  if j.val = 0 then c (i + 1) * s (i + 1) else if j.val ≤ i + 1 then s (i + 1 - j) else 0

/-- The matrix of (3.38), of size `n + 1`. -/
def G38 (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) A := Matrix.of fun i j =>
  if j.val ≤ i then p (i - j + 1) else if j.val = i + 1 then c (n - i) else 0

variable {c s p}

lemma det39 (h0 : s 0 = 1)
    (hN : ∀ k, c k * s k = ∑ m ∈ range k, (-1) ^ m * s (k - 1 - m) * p (m + 1)) (n : ℕ) :
    (H39 c s n).det = p (n + 1) := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) A :=
    Matrix.of fun i j => if j.val ≤ i then s (i - j) else 0
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) A := Matrix.of fun i j =>
    if j.val = 0 then (-1) ^ i.val * p (i + 1) else if i.val + 1 = j then 1 else 0
  have hf : H39 c s n = L * B := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [H39, L, B, Matrix.of_apply]
    by_cases hj : j.val = 0
    · simp only [hj, ite_true]
      rw [hN, Fin.sum_univ_eq_sum_range (fun x => (if x ≤ i.val then s (i.val - x) else 0) *
        ((-1) ^ x * p (x + 1))) (n + 1)]
      have hs : range (i.val + 1) ⊆ range (n + 1) := range_subset_range.mpr (by omega)
      rw [← sum_subset hs]
      · refine sum_congr rfl fun m hm => ?_
        have : m ≤ i.val := by simpa [Nat.lt_succ_iff] using hm
        rw [ite_eq_left this, Nat.add_sub_cancel]; ring
      · intro x _ hx
        have : ¬ x ≤ i.val := by simpa [Nat.lt_succ_iff] using hx
        rw [ite_eq_right this, zero_mul]
    · simp only [hj, ite_false]
      have hj' : j.val - 1 < n + 1 := by omega
      rw [sum_eq_single (⟨j.val - 1, hj'⟩ : Fin (n + 1))]
      · have h1 : j.val - 1 + 1 = j.val := by omega
        simp only [h1, ite_true, mul_one]
        by_cases h2 : j.val ≤ i.val + 1
        · rw [ite_eq_left h2, ite_eq_left (by omega)]; congr 1; omega
        · rw [ite_eq_right h2, ite_eq_right (by omega)]
      · intro b _ hb
        have : b.val + 1 ≠ j.val := fun h => hb (Fin.ext (by simp; omega))
        rw [ite_eq_right this, mul_zero]
      · simp
  have hL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L]
    · simp [L, h0]
    · intro i j hij
      have : ¬ j ≤ i := not_le.mpr hij
      simp [L, this]
  have hB : B.det = p (n + 1) := by
    rw [Matrix.det_succ_row B (Fin.last n), sum_eq_single 0]
    · have : B.submatrix (Fin.last n).succAbove (Fin.succAbove 0) = 1 := by
        ext i j
        rw [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero]
        simp only [B, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc, Matrix.one_apply,
          Fin.ext_iff, Nat.add_right_cancel_iff]
        rw [ite_eq_right (by omega)]
      rw [this, Matrix.det_one]
      simp only [B, Matrix.of_apply, Fin.val_last, Fin.val_zero, ite_true, add_zero, mul_one]
      rw [← mul_assoc, ← mul_pow]; simp
    · intro j _ hj
      have h2 : n + 1 ≠ j.val := by omega
      simp [B, hj, h2]
    · simp
  rw [hf, Matrix.det_mul, hL, hB, one_mul]

lemma det38 (h0 : s 0 = 1)
    (hN : ∀ k, c k * s k = ∑ m ∈ range k, (-1) ^ m * s (k - 1 - m) * p (m + 1)) (n : ℕ) :
    (G38 c p n).det = (∏ i ∈ range (n + 1), c (i + 1)) * s (n + 1) := by
  let y : Fin (n + 1) → A := fun i => (-1) ^ i.val * s (n - i)
  have h1 := Matrix.det_updateRow_sum (G38 c p n) (Fin.last n) y
  have h2 : ∑ k, y k • G38 c p n k = fun j => if j.val = 0 then c (n + 1) * s (n + 1) else 0 := by
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, G38, Matrix.of_apply, y]
    have e1 : ∑ i : Fin (n + 1), (-1) ^ i.val * s (n - i) *
        (if j.val ≤ i then p (i - j + 1) else if j.val = i + 1 then c (n - i) else 0)
        = ∑ i : Fin (n + 1), ((-1) ^ i.val * s (n - i) * (if j.val ≤ i then p (i - j + 1) else 0))
        + ∑ i : Fin (n + 1), (if j.val = i + 1 then (-1) ^ i.val * s (n - i) * c (n - i) else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases a1 : j.val ≤ i
      · have : j.val ≠ i + 1 := by omega
        simp [a1, this]
      · simp [a1]
    have e2 : ∑ i : Fin (n + 1), ((-1) ^ i.val * s (n - i) *
        (if j.val ≤ i then p (i - j + 1) else 0))
        = (-1) ^ j.val * (c (n + 1 - j) * s (n + 1 - j)) := by
      rw [Fin.sum_univ_eq_sum_range (fun x => (-1) ^ x * s (n - x) *
        (if j.val ≤ x then p (x - j + 1) else 0)) (n + 1), hN, mul_sum]
      have hj := j.isLt
      obtain ⟨r, hr⟩ : ∃ r, n + 1 = j.val + r := ⟨n + 1 - j, by omega⟩
      rw [show n + 1 - j.val = r by omega,
        show range (n + 1) = range (j.val + r) from congrArg range hr, sum_range_add,
        sum_eq_zero (fun x hx => by
          rw [ite_eq_right (not_le.mpr (mem_range.mp hx)), mul_zero]), zero_add]
      refine sum_congr rfl fun m hm => ?_
      have := mem_range.mp hm
      rw [ite_eq_left (by omega), show n - (j.val + m) = r - 1 - m by omega,
        show j.val + m - j.val + 1 = m + 1 by omega, pow_add]
      ring
    rw [e1, e2]
    by_cases hj : j.val = 0
    · rw [ite_eq_left hj, sum_eq_zero (fun i _ => by rw [ite_eq_right (by omega)]), hj]; simp
    · have hj' : j.val - 1 < n + 1 := by omega
      rw [ite_eq_right hj, sum_eq_single (⟨j.val - 1, hj'⟩ : Fin (n + 1))]
      · obtain ⟨t, ht⟩ : ∃ t, j.val = t + 1 := ⟨j.val - 1, by omega⟩
        simp only [ht, Nat.add_sub_cancel, ite_true, Nat.add_sub_add_right]
        rw [pow_succ]; ring
      · intro b _ hb
        exact ite_eq_right fun h => hb (Fin.ext (by simp; omega))
      · simp
  rw [h2] at h1
  have hy : y (Fin.last n) = (-1) ^ n := by simp [y, h0]
  rw [hy, Matrix.det_succ_row _ (Fin.last n), sum_eq_single 0] at h1
  · have h3 : (((G38 c p n).updateRow (Fin.last n) fun j => if j.val = 0 then
        c (n + 1) * s (n + 1) else 0).submatrix (Fin.last n).succAbove (Fin.succAbove 0)).det
        = ∏ i ∈ range n, c (i + 1) := by
      rw [Matrix.det_of_isLowerTriangular]
      · rw [← prod_range_reflect, ← Fin.prod_univ_eq_prod_range (fun i => c (n - 1 - i + 1))]
        refine prod_congr rfl fun i _ => ?_
        have : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
        have hi := i.isLt
        simp [Matrix.updateRow_apply, this, G38]
        congr 1; omega
      · intro i j hij
        have : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
        have hij' : i.val < j.val := hij
        have h5 : ¬ j < i := by rw [Fin.lt_def]; omega
        have h6 : j.val ≠ i.val := by omega
        simp [Matrix.updateRow_apply, this, G38, h5, h6]
    rw [h3] at h1
    simp only [Matrix.updateRow_self, Fin.val_last, Fin.val_zero, ite_true, add_zero,
      smul_eq_mul] at h1
    have hu : ((-1 : A) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    rw [prod_range_succ]
    calc (G38 c p n).det = ((-1) ^ n * (-1) ^ n) * (G38 c p n).det := by rw [hu, one_mul]
      _ = (-1) ^ n * ((-1) ^ n * (G38 c p n).det) := by ring
      _ = ((-1) ^ n * (-1) ^ n) * ((c (n + 1) * s (n + 1)) * ∏ i ∈ range n, c (i + 1)) := by
          rw [← h1]; ring
      _ = _ := by rw [hu]; ring
  · intro j _ hj
    simp [hj]
  · simp
end det

/-- Determinant formulas (3.38) and (3.39) for one family `I` with brackets `[k]_r`. The entries
commute, so the determinants are taken in a commutative algebra `A` of operators, which `φ`
embeds in all operators. `s k` and `p k` are `S_k` and `I_k` as elements of `A`. -/
def DetFormulas (r : F) (I : ℕ → Op F K) : Prop :=
  ∃ (A : Type uK) (_ : CommRing A) (_ : Algebra F A) (φ : A →ₐ[F] Op F K) (s p : ℕ → A),
    Function.Injective φ ∧ (∀ k, φ (s k) = M.S k) ∧ (∀ k, 1 ≤ k → φ (p k) = I k) ∧
    (∀ n, p (n + 1) = (H39 (fun k => algebraMap F A (br r k)) s n).det) ∧
    (∀ n, (∏ i ∈ range (n + 1), br r (i + 1)) • s (n + 1) =
      (G38 (fun k => algebraMap F A (br r k)) p n).det)

lemma detFormulas_of_newton (hc : ∀ k l, M.S k * M.S l = M.S l * M.S k) (r : F) (I : ℕ → Op F K)
    (hN : ∀ k, br r k • M.S k = ∑ m ∈ range k, (-1) ^ m * M.S (k - 1 - m) * I (m + 1)) :
    M.DetFormulas r I := by
  let A := Algebra.adjoin F (Set.range M.S)
  have hS : ∀ k, M.S k ∈ A := fun k => Algebra.subset_adjoin ⟨k, rfl⟩
  have hI : ∀ k, I (k + 1) ∈ A := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have h := hN (k + 1)
      rw [sum_range_succ, show k + 1 - 1 - k = 0 by omega, M.S_zero, mul_one] at h
      have h2 : I (k + 1) = (-1) ^ k * (br r (k + 1) • M.S (k + 1) -
          ∑ m ∈ range k, (-1) ^ m * M.S (k + 1 - 1 - m) * I (m + 1)) := by
        rw [h, add_sub_cancel_left, ← mul_assoc, sgn_sq, one_mul]
      rw [h2]
      have hm : ∀ m, (-1 : Op F K) ^ m ∈ A := fun m => pow_mem (neg_mem (one_mem _)) _
      exact mul_mem (hm k) (sub_mem (Subalgebra.smul_mem _ (hS _) _)
        (sum_mem fun m hm' => mul_mem (mul_mem (hm m) (hS _)) (ih m (mem_range.mp hm'))))
  have hA' : IsMulCommutative A := Algebra.isMulCommutative_adjoin F (by
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ _; exact hc k l)
  letI : CommRing A := { (inferInstance : Ring A) with mul_comm := hA'.is_comm.comm }
  let s : ℕ → A := fun k => ⟨M.S k, hS k⟩
  let p : ℕ → A := fun k => if h : 1 ≤ k then ⟨I k, by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h; exact hI j⟩ else 0
  have hp : ∀ k, ((p (k + 1) : A) : Op F K) = I (k + 1) := fun k => by simp [p]
  have h0 : s 0 = 1 := Subtype.ext M.S_zero
  have hA : ∀ k, algebraMap F A (br r k) * s k =
      ∑ m ∈ range k, (-1) ^ m * s (k - 1 - m) * p (m + 1) := by
    intro k
    apply Subtype.ext
    have h := hN k
    rw [Algebra.smul_def] at h
    refine h.trans ?_
    rw [show ((∑ m ∈ range k, (-1) ^ m * s (k - 1 - m) * p (m + 1) : A) : Op F K)
      = A.val (∑ m ∈ range k, (-1) ^ m * s (k - 1 - m) * p (m + 1)) from rfl, map_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [← hp]; simp [s]
  refine ⟨A, inferInstance, inferInstance, A.val, s, p, Subtype.val_injective, fun k => rfl, ?_,
    fun n => (det39 h0 hA n).symm, fun n => ?_⟩
  · intro k hk; simp [p, hk]
  · rw [det38 (c := fun k => algebraMap F A (br r k)) h0 hA n, Algebra.smul_def, map_prod]

/-- The determinant formulas (3.38) and (3.39), both signs, given that the Macdonald operators
commute. That they do is `S_comm` below, so `det_formulas` has no hypothesis. -/
theorem det_formulas_of_commute (hc : ∀ k l, M.S k * M.S l = M.S l * M.S k) :
    M.DetFormulas M.q M.Ip ∧ M.DetFormulas M.q⁻¹ M.Im :=
  ⟨M.detFormulas_of_newton hc _ _ M.newton_plus, M.detFormulas_of_newton hc _ _ M.newton_minus⟩

lemma DetFormulas.commute {r : F} {I : ℕ → Op F K} (h : M.DetFormulas r I) (k l : ℕ) :
    I (k + 1) * I (l + 1) = I (l + 1) * I (k + 1) := by
  obtain ⟨A, _, _, φ, s, p, _, _, hp, _⟩ := h
  rw [← hp _ (Nat.le_add_left 1 k), ← hp _ (Nat.le_add_left 1 l), ← map_mul, ← map_mul, mul_comm]


/-! ### The model of the paper -/

section concrete
open MvPolynomial
variable (ι F : Type*) [Field F] [DecidableEq ι]

/-- Substitution `X_i ↦ q X_i` on polynomials. -/
noncomputable def sub (q : F) (i : ι) : MvPolynomial ι F →ₐ[F] MvPolynomial ι F :=
  aeval fun j => if i = j then C q * X j else X j

lemma sub_comp_inv (q : F) (hq : q ≠ 0) (i : ι) :
    (sub ι F q⁻¹ i).comp (sub ι F q i) = AlgHom.id F _ := by
  ext1 j
  by_cases h : i = j
  · simp [sub, h, ← mul_assoc, ← C_mul, hq]
  · simp [sub, h]

lemma sub_injective (q : F) (hq : q ≠ 0) (i : ι) : Function.Injective (sub ι F q i) := by
  have h : ∀ x, sub ι F q⁻¹ i (sub ι F q i x) = x := fun x =>
    congrArg (fun f : MvPolynomial ι F →ₐ[F] _ => f x) (sub_comp_inv ι F q hq i)
  exact Function.LeftInverse.injective h

lemma algC (r : F) : algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) (C r)
    = algebraMap F (FractionRing (MvPolynomial ι F)) r :=
  (IsScalarTower.algebraMap_apply F (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) r).symm

/-- Functions are rational functions of `Q_1, …, Q_N` over `F`, and `⊤_i` substitutes
`Q_i ↦ q Q_i`. So the assumptions of `Model` hold in the setting of the paper. -/
noncomputable def rational (q ω : F) (hq : q ≠ 0) (hq1 : q ≠ 1) (hω : ω ≠ 1) :
    Model ι F (FractionRing (MvPolynomial ι F)) where
  Q i := algebraMap _ _ (X i : MvPolynomial ι F)
  q := q
  ω := ω
  τ i := IsFractionRing.liftAlgHom (g := (IsScalarTower.toAlgHom F (MvPolynomial ι F)
    (FractionRing (MvPolynomial ι F))).comp (sub ι F q i))
    ((IsFractionRing.injective _ _).comp (sub_injective ι F q hq i))
  τ_comm i j := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι F))
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [AlgHom.mul_apply, sub]
    · intro k
      by_cases h1 : i = k <;> by_cases h2 : j = k <;>
        (simp [AlgHom.mul_apply, sub, h1, h2] <;>
          first | exact algC ι F q | exact (algC ι F q).symm)
  τ_Q i j := by
    by_cases h : i = j
    · simp [sub, h, algC]
    · simp [sub, h]
  q_ne_zero := hq
  q_ne_one := hq1
  ω_ne_one := hω
  Q_ne_zero i := by simp
  generic i j hij c h := by
    rw [IsScalarTower.algebraMap_apply F (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)),
      ← map_mul] at h
    have h' := IsFractionRing.injective (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) h
    have := congrArg (MvPolynomial.eval fun k => if k = i then (1 : F) else 0) h'
    simp [Ne.symm hij] at this
end concrete


#print axioms newton_plus
#print axioms newton_minus
#print axioms DetFormulas.commute
#print axioms rational

end Model
end RS

section MacA
open Finset

namespace Mac
variable {L : Type*} [Field L]

/-- Product of two simple-pole expansions. -/
lemma pf2 {α β : Type*} (A : Finset α) (B : Finset β) (a : α → L) (b : β → L) (u : α → L)
    (v : β → L) (c d t : L) (hta : ∀ i ∈ A, t ≠ a i) (htb : ∀ j ∈ B, t ≠ b j)
    (hab : ∀ i ∈ A, ∀ j ∈ B, a i ≠ b j) :
    (c + ∑ i ∈ A, u i / (t - a i)) * (d + ∑ j ∈ B, v j / (t - b j)) =
      c * d + ∑ i ∈ A, u i * (d + ∑ j ∈ B, v j / (a i - b j)) / (t - a i) +
        ∑ j ∈ B, v j * (c + ∑ i ∈ A, u i / (b j - a i)) / (t - b j) := by
  have key : ∀ i ∈ A, ∀ j ∈ B, u i / (t - a i) * (v j / (t - b j)) =
      u i * (v j / (a i - b j)) / (t - a i) + v j * (u i / (b j - a i)) / (t - b j) := by
    intro i hi j hj
    have h1 : t - a i ≠ 0 := sub_ne_zero.2 (hta i hi)
    have h2 : t - b j ≠ 0 := sub_ne_zero.2 (htb j hj)
    have h3 : a i - b j ≠ 0 := sub_ne_zero.2 (hab i hi j hj)
    have h4 : b j - a i ≠ 0 := sub_ne_zero.2 (hab i hi j hj).symm
    field_simp
    ring
  have cross : (∑ i ∈ A, u i / (t - a i)) * (∑ j ∈ B, v j / (t - b j)) =
      ∑ i ∈ A, u i * (∑ j ∈ B, v j / (a i - b j)) / (t - a i) +
        ∑ j ∈ B, v j * (∑ i ∈ A, u i / (b j - a i)) / (t - b j) := by
    rw [Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => key i hi j hj]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
  have e1 : ∑ i ∈ A, u i * (d + ∑ j ∈ B, v j / (a i - b j)) / (t - a i) =
      d * ∑ i ∈ A, u i / (t - a i) + ∑ i ∈ A, u i * (∑ j ∈ B, v j / (a i - b j)) / (t - a i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have e2 : ∑ j ∈ B, v j * (c + ∑ i ∈ A, u i / (b j - a i)) / (t - b j) =
      c * ∑ j ∈ B, v j / (t - b j) + ∑ j ∈ B, v j * (∑ i ∈ A, u i / (b j - a i)) / (t - b j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e1, e2]
  linear_combination cross

/-- **Partial fractions of a product.** Each factor `f k` has two simple poles `pl k i` with
residues `rs k i` and value `c k` at infinity, and poles of different factors are distinct. -/
theorem prod_pf {κ : Type*} [DecidableEq κ] (c : κ → L) (pl rs : κ → Fin 2 → L)
    (f : κ → L → L) : ∀ (S : Finset κ),
    (∀ k ∈ S, ∀ t, (∀ i, t ≠ pl k i) → f k t = c k + ∑ i, rs k i / (t - pl k i)) →
    (∀ k ∈ S, ∀ k' ∈ S, k ≠ k' → ∀ i i', pl k i ≠ pl k' i') →
    ∀ t, (∀ k ∈ S, ∀ i, t ≠ pl k i) →
    ∏ k ∈ S, f k t = ∏ k ∈ S, c k +
      ∑ k ∈ S, ∑ i, rs k i * (∏ k' ∈ S.erase k, f k' (pl k i)) / (t - pl k i) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ _ t _; simp
  | @insert a S ha ih =>
    intro hf hd t ht
    have hfS : ∀ k ∈ S, ∀ t, (∀ i, t ≠ pl k i) → f k t = c k + ∑ i, rs k i / (t - pl k i) :=
      fun k hk => hf k (mem_insert_of_mem hk)
    have hdS : ∀ k ∈ S, ∀ k' ∈ S, k ≠ k' → ∀ i i', pl k i ≠ pl k' i' :=
      fun k hk k' hk' => hd k (mem_insert_of_mem hk) k' (mem_insert_of_mem hk')
    have hka : ∀ k ∈ S, k ≠ a := fun k hk h => ha (h ▸ hk)
    rw [prod_insert ha, prod_insert ha, sum_insert ha, ih hfS hdS t
      (fun k hk => ht k (mem_insert_of_mem hk)), hf a (mem_insert_self _ _) t (ht a (mem_insert_self _ _))]
    -- apply `pf2` with `A = univ` (poles of `f a`) and `B = S ×ˢ univ`
    have := pf2 (univ : Finset (Fin 2)) (S ×ˢ (univ : Finset (Fin 2))) (pl a)
      (fun x => pl x.1 x.2) (rs a) (fun x => rs x.1 x.2 * ∏ k' ∈ S.erase x.1, f k' (pl x.1 x.2))
      (c a) (∏ k ∈ S, c k) t (fun i _ => ht a (mem_insert_self _ _) i)
      (fun x hx => ht x.1 (mem_insert_of_mem (mem_product.1 hx).1) x.2)
      (fun i _ x hx => hd a (mem_insert_self _ _) x.1 (mem_insert_of_mem (mem_product.1 hx).1)
        (hka x.1 (mem_product.1 hx).1).symm i x.2)
    simp only [Finset.sum_product] at this
    rw [this]
    -- identify the residues
    have hA : ∀ i, (∏ k ∈ S, c k + ∑ x ∈ S, ∑ j, rs x j * (∏ k' ∈ S.erase x, f k' (pl x j)) /
        (pl a i - pl x j)) = ∏ k ∈ S, f k (pl a i) := by
      intro i
      rw [ih hfS hdS (pl a i) (fun k hk j => hd a (mem_insert_self _ _) k (mem_insert_of_mem hk)
        (hka k hk).symm i j)]
    have hB : ∀ x ∈ S, ∀ j, (c a + ∑ i, rs a i / (pl x j - pl a i)) = f a (pl x j) := by
      intro x hx j
      rw [hf a (mem_insert_self _ _) (pl x j) (fun i h => hd a (mem_insert_self _ _) x
        (mem_insert_of_mem hx) (hka x hx).symm i j h.symm)]
    rw [add_assoc]; congr 1; congr 1
    · rw [erase_insert ha]
      refine sum_congr rfl fun i _ => ?_
      rw [hA i]
    · refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
      rw [hB x hx j, erase_insert_of_ne (hka x hx).symm, prod_insert]
      · ring
      · intro h; exact ha (mem_of_mem_erase h)

end Mac

end MacA

section MacB
open Finset

namespace Mac
variable {L : Type*} [Field L] {ι : Type*} [DecidableEq ι]
variable (ω q : L) (x : ι → L)

/-- The pair factor `φ(a, b) = (ωa - b)(ωb - qa) / ((a - b)(b - qa))`. -/
def phi (a b : L) : L := (ω * a - b) * (ω * b - q * a) / ((a - b) * (b - q * a))

/-- Product over `i ∈ J`, `j ∈ U \ J`. -/
def W (U J : Finset ι) : L := ∏ i ∈ J, ∏ j ∈ U \ J, phi ω q (x i) (x j)

/-- `Φ(U, r) = Σ_{|J| = r} Π_{i ∈ J, j ∈ U \ J} φ(x_i, x_j)`. -/
def Φ (U : Finset ι) (r : ℕ) : L := ∑ J ∈ powersetCard r U, W ω q x U J

/-- Genericity of the points `x_i`, `i ∈ U`. -/
structure Gen (U : Finset ι) : Prop where
  q0 : q ≠ 0
  q1 : q ≠ 1
  x0 : ∀ i ∈ U, x i ≠ 0
  sep : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ n : ℤ, x i ≠ q ^ n * x j

variable {ω q x}

lemma Gen.mono {U V : Finset ι} (h : Gen q x U) (hVU : V ⊆ U) : Gen q x V :=
  ⟨h.q0, h.q1, fun i hi => h.x0 i (hVU hi), fun i hi j hj hij => h.sep i (hVU hi) j (hVU hj) hij⟩

lemma Gen.ne0 {U : Finset ι} (h : Gen q x U) {i j : ι} (hi : i ∈ U) (hj : j ∈ U) (hij : i ≠ j) :
    x i ≠ x j := by
  have := h.sep i hi j hj hij 0; simpa using this

lemma Gen.ne1 {U : Finset ι} (h : Gen q x U) {i j : ι} (hi : i ∈ U) (hj : j ∈ U) (hij : i ≠ j) :
    x i ≠ q * x j := by
  have := h.sep i hi j hj hij 1; simpa using this

lemma Gen.ne2 {U : Finset ι} (h : Gen q x U) {i j : ι} (hi : i ∈ U) (hj : j ∈ U) (hij : i ≠ j) :
    x i ≠ x j / q := by
  have := h.sep i hi j hj hij (-1)
  rwa [zpow_neg, zpow_one, ← div_eq_inv_mul] at this

variable (ω q)

/-- Residue constants. -/
def Aa (b : L) : L := b * (ω - 1) * (ω - q) / (1 - q)
def Bb (b : L) : L := -(b * (ω - 1) * (ω - q)) / (q * (1 - q))
def Ba (b : L) : L := q * b * (ω - 1) * (ω - q) / (1 - q)

variable {ω q}

lemma phi_left (hq0 : q ≠ 0) (hq1 : q ≠ 1) {b t : L} (hb : b ≠ 0) (h1 : t ≠ b) (h2 : t ≠ b / q) :
    phi ω q t b = ω + Aa ω q b / (t - b) + Bb ω q b / (t - b / q) := by
  have e1 : t - b ≠ 0 := sub_ne_zero.2 h1
  have e2 : t - b / q ≠ 0 := sub_ne_zero.2 h2
  have e3 : b - q * t ≠ 0 := by
    intro h; apply e2; field_simp; linear_combination -h
  have e4 : 1 - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq1)
  have e5 : q * t - b ≠ 0 := by intro h; apply e3; linear_combination -h
  have hB : Bb ω q b / (t - b / q) = Bb ω q b * q / (q * t - b) := by
    rw [show t - b / q = (q * t - b) / q by field_simp, div_div_eq_mul_div]
  rw [hB]
  unfold phi Aa Bb
  have e6 : t * q - b ≠ 0 := by intro h; apply e5; linear_combination h
  have e7 : -(t * q) + b ≠ 0 := by intro h; apply e5; linear_combination -h
  have e8 : b - t * q ≠ 0 := by intro h; apply e5; linear_combination -h
  field_simp
  ring

lemma phi_right (hq0 : q ≠ 0) (hq1 : q ≠ 1) {a t : L} (ha : a ≠ 0) (h1 : t ≠ a) (h2 : t ≠ q * a) :
    phi ω q a t = ω + -Aa ω q a / (t - a) + Ba ω q a / (t - q * a) := by
  have e1 : t - a ≠ 0 := sub_ne_zero.2 h1
  have e2 : t - q * a ≠ 0 := sub_ne_zero.2 h2
  have e3 : a - t ≠ 0 := by intro h; apply e1; linear_combination -h
  have e4 : 1 - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq1)
  have e5 : t - a * q ≠ 0 := by intro h; apply e2; linear_combination h
  have e6 : -(a * q) + t ≠ 0 := by intro h; apply e2; linear_combination h
  unfold phi Aa Ba
  rw [show q * a = a * q by ring]
  field_simp
  ring

lemma phi_div_q (hq0 : q ≠ 0) (a b : L) : phi ω q (a / q) b = phi ω q b a := by
  unfold phi
  rw [show a / q - b = (a - q * b) / q by field_simp, show ω * (a / q) - b = (ω * a - q * b) / q by
    field_simp, show q * (a / q) = a by field_simp]
  rw [div_mul_eq_mul_div, mul_div_assoc, div_mul_eq_mul_div]
  by_cases h1 : a - q * b = 0
  · simp [h1]
  by_cases h2 : b - a = 0
  · simp [h2]
  field_simp
  try ring

lemma phi_mul_q (hq0 : q ≠ 0) (a b : L) : phi ω q b (q * a) = phi ω q a b := by
  unfold phi
  rw [show ω * (q * a) - q * b = q * (ω * a - b) by ring, show q * a - q * b = q * (a - b) by ring]
  by_cases h1 : b - q * a = 0
  · simp [h1]
  by_cases h2 : a - b = 0
  · simp [h2]
  field_simp
  try ring

/-- Partial fractions of `Π_{k ∈ S} φ(t, x_k)`. -/
lemma P1_exp {S : Finset ι} (hg : Gen q x S) {t : L} (ht : ∀ k ∈ S, t ≠ x k ∧ t ≠ x k / q) :
    ∏ k ∈ S, phi ω q t (x k) = ω ^ S.card + ∑ k ∈ S,
      (Aa ω q (x k) * (∏ k' ∈ S.erase k, phi ω q (x k) (x k')) / (t - x k) +
        Bb ω q (x k) * (∏ k' ∈ S.erase k, phi ω q (x k / q) (x k')) / (t - x k / q)) := by
  have := prod_pf (fun _ => ω) (fun k => ![x k, x k / q]) (fun k => ![Aa ω q (x k), Bb ω q (x k)])
    (fun k t => phi ω q t (x k)) S
    (fun k hk t h => by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [phi_left hg.q0 hg.q1 (hg.x0 k hk) (h 0) (h 1), add_assoc])
    (fun k hk k' hk' hkk' i i' => by
      fin_cases i <;> fin_cases i' <;> simp only [Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact hg.ne0 hk hk' hkk'
      · exact hg.ne2 hk hk' hkk'
      · intro h; apply hg.ne2 hk' hk (Ne.symm hkk'); exact h.symm
      · intro h; apply hg.ne0 hk hk' hkk'
        exact (div_left_inj' hg.q0).1 h)
    t (fun k hk i => by
      fin_cases i
      · exact (ht k hk).1
      · exact (ht k hk).2)
  rw [this, prod_const]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Partial fractions of `Π_{k ∈ S} φ(x_k, t)`. -/
lemma P2_exp {S : Finset ι} (hg : Gen q x S) {t : L} (ht : ∀ k ∈ S, t ≠ x k ∧ t ≠ q * x k) :
    ∏ k ∈ S, phi ω q (x k) t = ω ^ S.card + ∑ k ∈ S,
      (-Aa ω q (x k) * (∏ k' ∈ S.erase k, phi ω q (x k') (x k)) / (t - x k) +
        Ba ω q (x k) * (∏ k' ∈ S.erase k, phi ω q (x k') (q * x k)) / (t - q * x k)) := by
  have := prod_pf (fun _ => ω) (fun k => ![x k, q * x k]) (fun k => ![-Aa ω q (x k), Ba ω q (x k)])
    (fun k t => phi ω q (x k) t) S
    (fun k hk t h => by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [phi_right hg.q0 hg.q1 (hg.x0 k hk) (h 0) (h 1), add_assoc])
    (fun k hk k' hk' hkk' i i' => by
      fin_cases i <;> fin_cases i' <;> simp only [Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact hg.ne0 hk hk' hkk'
      · exact hg.ne1 hk hk' hkk'
      · intro h; apply hg.ne1 hk' hk (Ne.symm hkk'); exact h.symm
      · intro h; apply hg.ne0 hk hk' hkk'
        exact mul_left_cancel₀ hg.q0 h)
    t (fun k hk i => by
      fin_cases i
      · exact (ht k hk).1
      · exact (ht k hk).2)
  rw [this, prod_const]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

end Mac

end MacB

section MacC
open Finset

namespace Mac
variable {L : Type*} [Field L] {ι : Type*} [DecidableEq ι]
variable {ω q : L} {x : ι → L}

lemma split {m : ι} {U' : Finset ι} (hm : m ∉ U') (r : ℕ) :
    Φ ω q x (insert m U') (r + 1) =
      ∑ J ∈ powersetCard r U', (∏ j ∈ U' \ J, phi ω q (x m) (x j)) * W ω q x U' J +
      ∑ J ∈ powersetCard (r + 1) U', (∏ i ∈ J, phi ω q (x i) (x m)) * W ω q x U' J := by
  unfold Φ
  rw [powersetCard_succ_insert hm, sum_union, sum_image, add_comm]
  · congr 1
    · refine sum_congr rfl fun J hJ => ?_
      have hmJ : m ∉ J := fun h => hm ((mem_powersetCard.1 hJ).1 h)
      unfold W
      rw [prod_insert hmJ, show insert m U' \ insert m J = U' \ J by
        ext y; simp only [mem_sdiff, mem_insert]; constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (Or.inl h1) h2
          · exact ⟨h1, fun h => h2 (Or.inr h)⟩
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, fun h => h.elim (fun h' => hm (h' ▸ h1)) h2⟩]
    · refine sum_congr rfl fun J hJ => ?_
      have hmJ : m ∉ J := fun h => hm ((mem_powersetCard.1 hJ).1 h)
      unfold W
      rw [show insert m U' \ J = insert m (U' \ J) by
        ext y; simp only [mem_sdiff, mem_insert]; constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h1, h2⟩
        · rintro (h1 | ⟨h1, h2⟩)
          · exact ⟨Or.inl h1, h1 ▸ hmJ⟩
          · exact ⟨Or.inr h1, h2⟩, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [prod_insert (fun h => (mem_sdiff.1 h).1 |> hm)]
  · intro A hA B hB h
    have hmA : m ∉ A := fun h => hm ((mem_powersetCard.1 hA).1 h)
    have hmB : m ∉ B := fun h => hm ((mem_powersetCard.1 hB).1 h)
    rw [← erase_insert hmA, ← erase_insert hmB, h]
  · rw [disjoint_left]
    intro A hA hA'
    obtain ⟨B, -, rfl⟩ := mem_image.1 hA'
    exact hm ((mem_powersetCard.1 hA).1 (mem_insert_self _ _))

/-- Reindexing `Σ_J Σ_{k ∉ J}`. -/
lemma reindex1 {β : Type*} [AddCommMonoid β] (U' : Finset ι) (n : ℕ) (g : Finset ι → ι → β) :
    ∑ J ∈ powersetCard n U', ∑ k ∈ U' \ J, g J k =
      ∑ k ∈ U', ∑ J ∈ powersetCard n (U'.erase k), g J k := by
  rw [sum_comm' (t' := U') (s' := fun k => powersetCard n (U'.erase k))]
  intro J k
  simp only [mem_powersetCard, mem_sdiff, subset_erase]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, h4⟩, h2⟩, h3⟩
  · rintro ⟨⟨⟨h1, h4⟩, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- Reindexing `Σ_J Σ_{k ∈ J}`. -/
lemma reindex2 {β : Type*} [AddCommMonoid β] (U' : Finset ι) (n : ℕ) (g : Finset ι → ι → β) :
    ∑ J ∈ powersetCard (n + 1) U', ∑ k ∈ J, g J k =
      ∑ k ∈ U', ∑ J ∈ powersetCard n (U'.erase k), g (insert k J) k := by
  have h1 : ∑ J ∈ powersetCard (n + 1) U', ∑ k ∈ J, g J k =
      ∑ k ∈ U', ∑ J ∈ (powersetCard (n + 1) U').filter (fun J => k ∈ J), g J k := by
    rw [sum_comm' (t' := U') (s' := fun k => (powersetCard (n + 1) U').filter (fun J => k ∈ J))]
    intro J k
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h1 h3⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, -⟩; exact ⟨⟨h1, h2⟩, h3⟩
  rw [h1]
  refine sum_congr rfl fun k hk => ?_
  rw [show (powersetCard (n + 1) U').filter (fun J => k ∈ J) =
      (powersetCard n (U'.erase k)).image (insert k) by
    ext J
    simp only [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨J.erase k, ⟨erase_subset_erase k h1, by rw [card_erase_of_mem h3, h2]; rfl⟩,
        insert_erase h3⟩
    · rintro ⟨B, ⟨h1, h2⟩, rfl⟩
      have hkB : k ∉ B := fun h => (mem_erase.1 (h1 h)).1 rfl
      refine ⟨⟨insert_subset hk (h1.trans (erase_subset _ _)), by rw [card_insert_of_notMem hkB, h2]⟩,
        mem_insert_self _ _⟩]
  rw [sum_image]
  intro A hA B hB h
  have hkA : k ∉ A := fun h' => (mem_erase.1 ((mem_powersetCard.1 hA).1 h')).1 rfl
  have hkB : k ∉ B := fun h' => (mem_erase.1 ((mem_powersetCard.1 hB).1 h')).1 rfl
  rw [← erase_insert hkA, ← erase_insert hkB, h]

end Mac

end MacC

section MacD
open Finset

namespace Mac
variable {L : Type*} [Field L] {ι : Type*} [DecidableEq ι]
variable {ω q : L} {x : ι → L}

lemma W_split {U' J : Finset ι} {k : ι} (hJ : J ⊆ U'.erase k) (hk : k ∈ U') :
    W ω q x U' J = (∏ i ∈ J, phi ω q (x i) (x k)) * W ω q x (U'.erase k) J := by
  have hkJ : k ∉ J := fun h => (mem_erase.1 (hJ h)).1 rfl
  unfold W
  rw [show U' \ J = insert k (U'.erase k \ J) by
    ext y; simp only [mem_sdiff, mem_insert, mem_erase]; constructor
    · rintro ⟨h1, h2⟩; by_cases hy : y = k
      · exact Or.inl hy
      · exact Or.inr ⟨⟨hy, h1⟩, h2⟩
    · rintro (h1 | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨h1 ▸ hk, h1 ▸ hkJ⟩
      · exact ⟨h2, h3⟩, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_insert (fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl)]

lemma W_split_ins {U' J : Finset ι} {k : ι} (hJ : J ⊆ U'.erase k) :
    W ω q x U' (insert k J) =
      (∏ j ∈ U'.erase k \ J, phi ω q (x k) (x j)) * W ω q x (U'.erase k) J := by
  have hkJ : k ∉ J := fun h => (mem_erase.1 (hJ h)).1 rfl
  unfold W
  rw [show U' \ insert k J = U'.erase k \ J by
    ext y; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h1⟩, h3⟩
    · rintro ⟨⟨h2, h1⟩, h3⟩; exact ⟨h1, h2, h3⟩, prod_insert hkJ]

/-- **Expansion in the last variable.** -/
theorem exp {m : ι} {U' : Finset ι} (hm : m ∉ U') (hg : Gen q x (insert m U')) (r : ℕ) :
    Φ ω q x (insert m U') (r + 1) =
      ω ^ (U'.card - r) * Φ ω q x U' r + ω ^ (r + 1) * Φ ω q x U' (r + 1) +
      ∑ k ∈ U', (Bb ω q (x k) * (∏ k' ∈ U'.erase k, phi ω q (x k') (x k)) *
          Φ ω q x (U'.erase k) r / (x m - x k / q) +
        Ba ω q (x k) * (∏ k' ∈ U'.erase k, phi ω q (x k) (x k')) *
          Φ ω q x (U'.erase k) r / (x m - q * x k)) := by
  have hgU : Gen q x U' := hg.mono (subset_insert _ _)
  have hmk : ∀ k ∈ U', m ≠ k := fun k hk h => hm (h ▸ hk)
  have hm' : m ∈ insert m U' := mem_insert_self _ _
  have ht1 : ∀ k ∈ U', x m ≠ x k ∧ x m ≠ x k / q := fun k hk =>
    ⟨hg.ne0 hm' (mem_insert_of_mem hk) (hmk k hk), hg.ne2 hm' (mem_insert_of_mem hk) (hmk k hk)⟩
  have ht2 : ∀ k ∈ U', x m ≠ x k ∧ x m ≠ q * x k := fun k hk =>
    ⟨hg.ne0 hm' (mem_insert_of_mem hk) (hmk k hk), hg.ne1 hm' (mem_insert_of_mem hk) (hmk k hk)⟩
  set t := x m with htdef
  -- the four residue terms
  let a1 : Finset ι → ι → L := fun J k =>
    Aa ω q (x k) * (∏ k' ∈ (U' \ J).erase k, phi ω q (x k) (x k')) / (t - x k)
  let b1 : Finset ι → ι → L := fun J k =>
    Bb ω q (x k) * (∏ k' ∈ (U' \ J).erase k, phi ω q (x k / q) (x k')) / (t - x k / q)
  let a2 : Finset ι → ι → L := fun J k =>
    -Aa ω q (x k) * (∏ k' ∈ J.erase k, phi ω q (x k') (x k)) / (t - x k)
  let b2 : Finset ι → ι → L := fun J k =>
    Ba ω q (x k) * (∏ k' ∈ J.erase k, phi ω q (x k') (q * x k)) / (t - q * x k)
  have e1 : ∑ J ∈ powersetCard r U', (∏ j ∈ U' \ J, phi ω q t (x j)) * W ω q x U' J =
      ∑ J ∈ powersetCard r U', (ω ^ (U' \ J).card + ∑ k ∈ U' \ J, (a1 J k + b1 J k)) *
        W ω q x U' J :=
    sum_congr rfl fun J _ => by
      rw [P1_exp (hgU.mono sdiff_subset) (fun k hk => ht1 k (mem_sdiff.1 hk).1)]
  have e2 : ∑ J ∈ powersetCard (r + 1) U', (∏ i ∈ J, phi ω q (x i) t) * W ω q x U' J =
      ∑ J ∈ powersetCard (r + 1) U', (ω ^ J.card + ∑ k ∈ J, (a2 J k + b2 J k)) *
        W ω q x U' J :=
    sum_congr rfl fun J hJ => by
      rw [P2_exp (hgU.mono (mem_powersetCard.1 hJ).1)
        (fun k hk => ht2 k ((mem_powersetCard.1 hJ).1 hk))]
  rw [split hm r, e1, e2]
  -- constants
  have c1 : ∑ J ∈ powersetCard r U', ω ^ (U' \ J).card * W ω q x U' J =
      ω ^ (U'.card - r) * Φ ω q x U' r := by
    unfold Φ; rw [mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    rw [card_sdiff_of_subset (mem_powersetCard.1 hJ).1, (mem_powersetCard.1 hJ).2]
  have c2 : ∑ J ∈ powersetCard (r + 1) U', ω ^ J.card * W ω q x U' J =
      ω ^ (r + 1) * Φ ω q x U' (r + 1) := by
    unfold Φ; rw [mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    rw [(mem_powersetCard.1 hJ).2]
  have p1 := reindex1 U' r (fun J k => a1 J k * W ω q x U' J + b1 J k * W ω q x U' J)
  have p2 := reindex2 U' r (fun J k => a2 J k * W ω q x U' J + b2 J k * W ω q x U' J)
  have s1 : ∑ J ∈ powersetCard r U', (ω ^ (U' \ J).card + ∑ k ∈ U' \ J, (a1 J k + b1 J k)) *
      W ω q x U' J = ω ^ (U'.card - r) * Φ ω q x U' r +
        ∑ k ∈ U', ∑ J ∈ powersetCard r (U'.erase k),
          (a1 J k * W ω q x U' J + b1 J k * W ω q x U' J) := by
    rw [← p1, ← c1, ← sum_add_distrib]
    refine sum_congr rfl fun J _ => ?_
    rw [add_mul, sum_mul]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    ring
  have s2 : ∑ J ∈ powersetCard (r + 1) U', (ω ^ J.card + ∑ k ∈ J, (a2 J k + b2 J k)) *
      W ω q x U' J = ω ^ (r + 1) * Φ ω q x U' (r + 1) +
        ∑ k ∈ U', ∑ J ∈ powersetCard r (U'.erase k),
          (a2 (insert k J) k * W ω q x U' (insert k J) +
            b2 (insert k J) k * W ω q x U' (insert k J)) := by
    rw [← p2, ← c2, ← sum_add_distrib]
    refine sum_congr rfl fun J _ => ?_
    rw [add_mul, sum_mul]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [s1, s2]
  have key : ∀ k ∈ U', (∑ J ∈ powersetCard r (U'.erase k),
        (a1 J k * W ω q x U' J + b1 J k * W ω q x U' J)) +
      (∑ J ∈ powersetCard r (U'.erase k),
        (a2 (insert k J) k * W ω q x U' (insert k J) +
          b2 (insert k J) k * W ω q x U' (insert k J))) =
      Bb ω q (x k) * (∏ k' ∈ U'.erase k, phi ω q (x k') (x k)) *
          Φ ω q x (U'.erase k) r / (t - x k / q) +
        Ba ω q (x k) * (∏ k' ∈ U'.erase k, phi ω q (x k) (x k')) *
          Φ ω q x (U'.erase k) r / (t - q * x k) := by
    intro k hk
    unfold Φ
    rw [mul_sum, mul_sum, sum_div, sum_div, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun J hJ => ?_
    have hJ' : J ⊆ U'.erase k := (mem_powersetCard.1 hJ).1
    have hkJ : k ∉ J := fun h => (mem_erase.1 (hJ' h)).1 rfl
    have hK : (U' \ J).erase k = U'.erase k \ J := by
      ext y; simp only [mem_erase, mem_sdiff]; tauto
    simp only [a1, b1, a2, b2]
    rw [W_split hJ' hk, W_split_ins hJ', hK, erase_insert hkJ,
      prod_congr rfl (fun k' _ => phi_div_q hg.q0 (x k) (x k')),
      prod_congr rfl (fun k' _ => phi_mul_q hg.q0 (x k) (x k')),
      ← union_sdiff_of_subset hJ', prod_union disjoint_sdiff, prod_union disjoint_sdiff,
      union_sdiff_of_subset hJ']
    ring
  rw [← sum_congr rfl key, sum_add_distrib]
  ring

end Mac

end MacD

section MacE
open Finset

namespace Mac
variable {L : Type*} [Field L] {ι : Type*} [DecidableEq ι]
variable {ω q : L} {x : ι → L}

lemma Φ_zero (U : Finset ι) : Φ ω q x U 0 = 1 := by simp [Φ, W]

lemma Φ_card (U : Finset ι) : Φ ω q x U U.card = 1 := by simp [Φ, W, powersetCard_self]

/-- **The scalar identity behind the commutativity of the Macdonald operators**:
`Σ_{|I| = r} Π_{i ∈ I, j ∉ I} φ(x_i, x_j) = Σ_{|I| = s} Π_{i ∈ I, j ∉ I} φ(x_i, x_j)` whenever
`r + s = |U|`, for generic points. -/
theorem sym : ∀ (n : ℕ) (U : Finset ι), U.card = n → Gen q x U → ∀ r s, r + s = n →
    Φ ω q x U r = Φ ω q x U s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hU hg r s hrs
  rcases r with _ | r
  · rw [zero_add] at hrs; subst hrs; rw [Φ_zero, ← hU, Φ_card]
  rcases s with _ | s
  · rw [Φ_zero, show r + 1 = U.card by omega, Φ_card]
  obtain ⟨m, hm⟩ : U.Nonempty := card_pos.1 (by omega)
  have hmU' : m ∉ U.erase m := notMem_erase m U
  have hc' : (U.erase m).card = n - 1 := by rw [card_erase_of_mem hm, hU]
  have hgU : Gen q x (U.erase m) := hg.mono (erase_subset _ _)
  rw [← insert_erase hm] at hg
  rw [← insert_erase hm, exp hmU' hg r, exp hmU' hg s]
  have i1 : Φ ω q x (U.erase m) r = Φ ω q x (U.erase m) (s + 1) :=
    ih (n - 1) (by omega) _ hc' hgU r (s + 1) (by omega)
  have i2 : Φ ω q x (U.erase m) (r + 1) = Φ ω q x (U.erase m) s :=
    ih (n - 1) (by omega) _ hc' hgU (r + 1) s (by omega)
  have i3 : ∀ k ∈ U.erase m, Φ ω q x ((U.erase m).erase k) r = Φ ω q x ((U.erase m).erase k) s :=
    fun k hk => ih (n - 2) (by omega) _ (by rw [card_erase_of_mem hk, hc']; omega)
      (hgU.mono (erase_subset _ _)) r s (by omega)
  rw [show (U.erase m).card - r = s + 1 by omega, show (U.erase m).card - s = r + 1 by omega, i1, i2,
    sum_congr rfl fun k hk => by rw [i3 k hk]]
  ring

theorem macdonald_identity (U : Finset ι) (hg : Gen q x U) (r s : ℕ) (h : r + s = U.card) :
    Φ ω q x U r = Φ ω q x U s :=
  sym U.card U rfl hg r s h

end Mac


end MacE

section MacF
open Finset

namespace RS.Model
variable {ι F : Type*} {K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq ι] [Fintype ι]
variable (M : Model ι F K)

/-- `(ω a - b)/(a - b)`, the factor of the Macdonald coefficients. -/
def fr (a b : K) : K := (M.w' * a - b) / (a - b)

lemma sc_eq (J : Finset ι) : M.sc J =
    M.w' ^ (J.card * (J.card - 1) / 2) * ∏ i ∈ J, ∏ j ∈ Jᶜ, M.fr (M.Q i) (M.Q j) := rfl

/-- The coordinates after the shift `T J`. -/
def yQ (J : Finset ι) (i : ι) : K := if i ∈ J then M.q' * M.Q i else M.Q i

lemma T_sc (J J' : Finset ι) : M.T J (M.sc J') = M.w' ^ (J'.card * (J'.card - 1) / 2) *
    ∏ i ∈ J', ∏ j ∈ J'ᶜ, M.fr (M.yQ J i) (M.yQ J j) := by
  simp only [sc, fr, map_mul, map_pow, M.T_w, map_prod, map_div₀, map_sub, T_Q, yQ]

lemma fr_q (a b : K) : M.fr (M.q' * a) (M.q' * b) = M.fr a b := by
  unfold fr
  rw [show M.w' * (M.q' * a) - M.q' * b = M.q' * (M.w' * a - b) by ring,
    show M.q' * a - M.q' * b = M.q' * (a - b) by ring, mul_div_mul_left _ _ M.q'_ne_zero]

lemma phi_eq (a b : K) : Mac.phi M.w' M.q' a b = M.fr a b * M.fr b (M.q' * a) := by
  unfold Mac.phi fr; rw [mul_div_mul_comm]

lemma prod_yQ {J X Y : Finset ι} (g : K → K → K) (fx fy : ι → K) (hx : ∀ i ∈ X, M.yQ J i = fx i)
    (hy : ∀ j ∈ Y, M.yQ J j = fy j) :
    ∏ i ∈ X, ∏ j ∈ Y, g (M.yQ J i) (M.yQ J j) = ∏ i ∈ X, ∏ j ∈ Y, g (fx i) (fy j) :=
  prod_congr rfl fun i hi => prod_congr rfl fun j hj => by rw [hx i hi, hy j hj]

/-- The factors of `sc I · T_I (sc I')` that only depend on `A = I ∩ I'` and `U = I ∪ I'`. -/
def Ef (A U : Finset ι) : K :=
  (∏ a ∈ A, ∏ b ∈ U \ A, M.fr (M.Q a) (M.Q b)) *
  (∏ a ∈ A, ∏ r ∈ Uᶜ, (M.fr (M.Q a) (M.Q r) * M.fr (M.q' * M.Q a) (M.Q r))) *
  (∏ b ∈ U \ A, ∏ r ∈ Uᶜ, M.fr (M.Q b) (M.Q r))

lemma coef {A B1 B2 : Finset ι} (h1 : Disjoint A B1) (h2 : Disjoint A B2) (h3 : Disjoint B1 B2) :
    M.sc (A ∪ B1) * M.T (A ∪ B1) (M.sc (A ∪ B2)) =
      M.w' ^ ((A ∪ B1).card * ((A ∪ B1).card - 1) / 2) *
      M.w' ^ ((A ∪ B2).card * ((A ∪ B2).card - 1) / 2) *
      M.Ef A (A ∪ (B1 ∪ B2)) * ∏ i ∈ B1, ∏ j ∈ B2, Mac.phi M.w' M.q' (M.Q i) (M.Q j) := by
  set U := A ∪ (B1 ∪ B2) with hU
  have d1 := disjoint_left.1 h1
  have d2 := disjoint_left.1 h2
  have d3 := disjoint_left.1 h3
  have c1 : (A ∪ B1)ᶜ = B2 ∪ Uᶜ := by
    ext y; have := @d1 y; have := @d2 y; have := @d3 y
    simp only [hU, mem_compl, mem_union]; tauto
  have c2 : (A ∪ B2)ᶜ = B1 ∪ Uᶜ := by
    ext y; have := @d1 y; have := @d2 y; have := @d3 y
    simp only [hU, mem_compl, mem_union]; tauto
  have c3 : U \ A = B1 ∪ B2 := by
    ext y; have := @d1 y; have := @d2 y
    simp only [hU, mem_sdiff, mem_union]; tauto
  have e4 : Disjoint B2 Uᶜ := disjoint_left.2 fun y hy h => (mem_compl.1 h) (by simp [hU, hy])
  have e5 : Disjoint B1 Uᶜ := disjoint_left.2 fun y hy h => (mem_compl.1 h) (by simp [hU, hy])
  have yA : ∀ i ∈ A, M.yQ (A ∪ B1) i = M.q' * M.Q i := fun i hi => by simp [yQ, hi]
  have yB1 : ∀ i ∈ B1, M.yQ (A ∪ B1) i = M.q' * M.Q i := fun i hi => by simp [yQ, hi]
  have yB2 : ∀ i ∈ B2, M.yQ (A ∪ B1) i = M.Q i := fun i hi => by
    rw [yQ, if_neg]; simp only [mem_union, not_or]; exact ⟨fun h => d2 h hi, fun h => d3 h hi⟩
  have yR : ∀ i ∈ Uᶜ, M.yQ (A ∪ B1) i = M.Q i := fun i hi => by
    rw [yQ, if_neg]; intro h; apply mem_compl.1 hi
    rcases mem_union.1 h with h | h <;> simp [hU, h]
  rw [M.T_sc, sc_eq, c1, c2, Ef, c3]
  simp only [prod_union h1, prod_union h2, prod_union h3, prod_union e4, prod_union e5,
    prod_mul_distrib, phi_eq]
  rw [M.prod_yQ M.fr (fun i => M.q' * M.Q i) (fun i => M.q' * M.Q i) yA yB1,
    M.prod_yQ M.fr (fun i => M.q' * M.Q i) M.Q yA yR,
    M.prod_yQ M.fr M.Q (fun i => M.q' * M.Q i) yB2 yB1,
    M.prod_yQ M.fr M.Q M.Q yB2 yR]
  simp only [M.fr_q]
  rw [prod_comm (s := B2) (t := B1)]
  ring


lemma T_union {X Y : Finset ι} (h : Disjoint X Y) : M.T (X ∪ Y) = M.T X * M.T Y := by
  rw [T, noncommProd_union_of_disjoint h, T, T]

lemma T_comm (X Y : Finset ι) : M.T X * M.T Y = M.T Y * M.T X := by
  have : Commute (M.T X) (M.T Y) := noncommProd_commute _ _ _ _ fun b _ =>
    (noncommProd_commute _ _ _ _ fun a _ => M.τ_comm b a).symm
  exact this.eq

lemma T_pair {A B1 B2 : Finset ι} (h1 : Disjoint A B1) (h2 : Disjoint A B2) (h3 : Disjoint B1 B2) :
    M.T (A ∪ B1) * M.T (A ∪ B2) = M.T A * M.T (A ∪ (B1 ∪ B2)) := by
  rw [M.T_union h1, M.T_union h2, M.T_union (disjoint_union_right.2 ⟨h1, h2⟩), M.T_union h3]
  simp only [mul_assoc]
  rw [← mul_assoc (M.T B1), M.T_comm B1 A, mul_assoc]

lemma op_mul (a b : K) (f g : K →ₐ[F] K) :
    mm (F := F) a * sh f * (mm (F := F) b * sh g) = mm (F := F) (a * f b) * sh (f * g) := by
  rw [mul_assoc, ← mul_assoc (sh f), sh_mm, map_mul, sh_mul]
  simp only [mul_assoc]

lemma S_mul (k l : ℕ) : M.S k * M.S l = ∑ p ∈ powersetCard k univ ×ˢ powersetCard l univ,
    mm (F := F) (M.sc p.1 * M.T p.1 (M.sc p.2)) * sh (M.T p.1 * M.T p.2) := by
  rw [S, S, sum_mul_sum, sum_product]
  exact sum_congr rfl fun I _ => sum_congr rfl fun J _ => op_mul _ _ _ _

/-- When the pairs `(I, I')` with `|I| = k`, `|I'| = l`, `I ∩ I' = A` and `I ∪ I' = U` exist. -/
def Cnd (k l : ℕ) (y : Finset ι × Finset ι) : Prop :=
  y.1 ⊆ y.2 ∧ y.1.card ≤ k ∧ y.1.card ≤ l ∧ k + l = y.2.card + y.1.card

lemma Cnd_symm (k l : ℕ) (y : Finset ι × Finset ι) : Cnd k l y ↔ Cnd l k y := by
  unfold Cnd; constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨a, c, b, by omega⟩

open Classical in
/-- The terms of `S_k S_l` with `I ∩ I' = A` and `I ∪ I' = U`. -/
lemma fiber (k l : ℕ) (y : Finset ι × Finset ι) :
    ∑ p ∈ powersetCard k univ ×ˢ powersetCard l univ with (p.1 ∩ p.2, p.1 ∪ p.2) = y,
      mm (F := F) (M.sc p.1 * M.T p.1 (M.sc p.2)) * sh (M.T p.1 * M.T p.2) =
    if Cnd k l y then
      mm (F := F) (M.w' ^ (k * (k - 1) / 2) * M.w' ^ (l * (l - 1) / 2) * M.Ef y.1 y.2 *
        Mac.Φ M.w' M.q' M.Q (y.2 \ y.1) (k - y.1.card)) * sh (M.T y.1 * M.T y.2)
    else 0 := by
  obtain ⟨A, U⟩ := y
  split_ifs with hc
  · obtain ⟨hAU, hk, hl, hkl⟩ := hc
    simp only at hAU hk hl hkl ⊢
    unfold Mac.Φ
    rw [mul_sum, map_sum, sum_mul]
    symm
    refine sum_nbij' (fun B1 => (A ∪ B1, A ∪ ((U \ A) \ B1))) (fun p => p.1 \ A) ?_ ?_ ?_ ?_ ?_
    · intro B1 hB1
      simp only [mem_coe, mem_powersetCard] at hB1
      obtain ⟨hB1, hc1⟩ := hB1
      have dA : Disjoint A B1 := disjoint_of_subset_right hB1 disjoint_sdiff
      simp only [mem_coe, mem_filter, mem_product, mem_powersetCard, Prod.mk.injEq]
      refine ⟨⟨⟨subset_univ _, ?_⟩, subset_univ _, ?_⟩, ?_, ?_⟩
      · rw [card_union_of_disjoint dA, hc1]; omega
      · rw [card_union_of_disjoint (disjoint_of_subset_right sdiff_subset
          disjoint_sdiff), card_sdiff_of_subset hB1, card_sdiff_of_subset hAU, hc1]
        omega
      · ext z; have := @hB1 z; simp only [mem_inter, mem_union, mem_sdiff] at this ⊢
        tauto
      · ext z; have := @hB1 z; have := @hAU z; simp only [mem_union, mem_sdiff] at *; tauto
    · intro p hp
      simp only [mem_filter, mem_product, mem_powersetCard, Prod.mk.injEq] at hp
      obtain ⟨⟨⟨-, h1⟩, -, -⟩, hA, hU⟩ := hp
      subst hA hU
      simp only [mem_coe, mem_powersetCard]
      refine ⟨sdiff_subset_sdiff subset_union_left (subset_refl _), ?_⟩
      rw [card_sdiff_of_subset inter_subset_left, h1]
    · intro B1 hB1
      simp only [mem_coe, mem_powersetCard] at hB1
      have dA : Disjoint A B1 := disjoint_of_subset_right hB1.1 disjoint_sdiff
      exact union_sdiff_cancel_left dA
    · intro p hp
      simp only [mem_coe, mem_filter, mem_product, mem_powersetCard, Prod.mk.injEq] at hp
      obtain ⟨-, hA, hU⟩ := hp
      subst hA hU
      refine Prod.ext ?_ ?_ <;> (ext z; simp only [mem_union, mem_sdiff, mem_inter]; tauto)
    · intro B1 hB1
      simp only [mem_coe, mem_powersetCard] at hB1
      obtain ⟨hB1, hc1⟩ := hB1
      have d1 : Disjoint A B1 := disjoint_of_subset_right hB1 disjoint_sdiff
      have d2 : Disjoint A ((U \ A) \ B1) :=
        disjoint_of_subset_right sdiff_subset disjoint_sdiff
      have d3 : Disjoint B1 ((U \ A) \ B1) := disjoint_sdiff
      have hU : A ∪ (B1 ∪ ((U \ A) \ B1)) = U := by
        rw [union_sdiff_of_subset hB1, union_sdiff_of_subset hAU]
      have ck : (A ∪ B1).card = k := by rw [card_union_of_disjoint d1, hc1]; omega
      have cl : (A ∪ ((U \ A) \ B1)).card = l := by
        rw [card_union_of_disjoint d2, card_sdiff_of_subset hB1, card_sdiff_of_subset hAU, hc1]
        omega
      simp only
      rw [M.coef d1 d2 d3, M.T_pair d1 d2 d3, hU, ck, cl]
      rfl
  · rw [sum_eq_zero]
    intro p hp
    exfalso; apply hc
    simp only [mem_filter, mem_product, mem_powersetCard, Prod.mk.injEq] at hp
    obtain ⟨⟨⟨-, h1⟩, -, h2⟩, hA, hU⟩ := hp
    subst hA hU
    refine ⟨inter_subset_left.trans subset_union_left, ?_, ?_, ?_⟩
    · rw [← h1]; exact card_le_card inter_subset_left
    · rw [← h2]; exact card_le_card inter_subset_right
    · rw [card_union_add_card_inter, h1, h2]

lemma gen (U : Finset ι) : Mac.Gen M.q' M.Q U where
  q0 := M.q'_ne_zero
  q1 := M.q'_ne_one
  x0 := fun i _ => M.Q_ne_zero i
  sep := fun i _ j _ hij n => by simpa [q', map_zpow₀] using M.generic i j hij (M.q ^ n)

open Classical in
/-- **The Macdonald operators commute** (Ruijsenaars 1987, Macdonald). -/
theorem S_comm (k l : ℕ) : M.S k * M.S l = M.S l * M.S k := by
  rw [M.S_mul, M.S_mul, ← sum_fiberwise (powersetCard k univ ×ˢ powersetCard l univ)
      (fun p : Finset ι × Finset ι => (p.1 ∩ p.2, p.1 ∪ p.2)),
    ← sum_fiberwise (powersetCard l univ ×ˢ powersetCard k univ) (fun p : Finset ι × Finset ι => (p.1 ∩ p.2, p.1 ∪ p.2))]
  refine sum_congr rfl fun y _ => ?_
  rw [M.fiber k l y, M.fiber l k y]
  by_cases hc : Cnd k l y
  · rw [if_pos hc, if_pos ((Cnd_symm k l y).1 hc)]
    obtain ⟨hAU, hk, hl, hkl⟩ := hc
    rw [Mac.macdonald_identity (y.2 \ y.1) (M.gen _) (k - y.1.card) (l - y.1.card)
      (by rw [card_sdiff_of_subset hAU]; omega), mul_comm (M.w' ^ (k * (k - 1) / 2))]
  · rw [if_neg hc, if_neg (fun h => hc ((Cnd_symm k l y).2 h))]

end RS.Model


end MacF

namespace RS.Model
variable {ι F : Type*} {K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq ι] [Fintype ι]
variable (M : Model ι F K)

/-- **The determinant formulas (3.38) and (3.39), both signs**, with no hypothesis: the
commutativity of the Macdonald operators is proved in `S_comm`. -/
theorem det_formulas : M.DetFormulas M.q M.Ip ∧ M.DetFormulas M.q⁻¹ M.Im :=
  M.det_formulas_of_commute (M.S_comm)

end RS.Model

#print axioms Mac.macdonald_identity
#print axioms RS.Model.S_comm
#print axioms RS.Model.det_formulas
