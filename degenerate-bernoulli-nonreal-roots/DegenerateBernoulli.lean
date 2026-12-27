import Mathlib

/-!
# Alabdulmohsin's real-root conjecture for the polynomials `F_r(x)` is false (first failure: `r = 18`)

AI-assisted proof (Claude)

Source: I. M. Alabdulmohsin, arXiv 2106.07621, Section 3.2. The polynomials are defined by
`z / ((1 + x z)^(1/x) - 1) = ∑ F_r(x) z^r / r!`.
-/

open Polynomial Finset

namespace DegenerateBernoulli

/-- `F` satisfies the defining generating function: for real `x ≠ 0`,
`(∑ F_r(x) z^r / r!) * ((1 + x z)^(1/x) - 1) = z` as power series in `z`. -/
def IsF (F : ℕ → ℝ[X]) : Prop :=
  ∀ x : ℝ, x ≠ 0 → (PowerSeries.mk fun r => (F r).eval x / r.factorial) *
    (PowerSeries.rescale x (PowerSeries.binomialSeries ℝ x⁻¹) - 1) = PowerSeries.X

/-- the conjecture (Section 3.2 of the paper): for `r ≥ 2` all roots of `F_r` are real and lie in `[-1, 1]` -/
def Conjecture (F : ℕ → ℝ[X]) : Prop :=
  ∀ r, 2 ≤ r → ∀ z : ℂ, aeval z (F r) = 0 → z.im = 0 ∧ -1 ≤ z.re ∧ z.re ≤ 1

noncomputable def g (n : ℕ) : ℝ[X] := C (1 / ((n + 1).factorial : ℝ)) * ∏ i ∈ range n, (1 - C ((i : ℝ) + 1) * X)
noncomputable def G : PowerSeries ℝ[X] := PowerSeries.mk g

lemma binom {x : ℝ} (hx : x ≠ 0) : PowerSeries.rescale x (PowerSeries.binomialSeries ℝ x⁻¹) - 1 =
    PowerSeries.X * PowerSeries.map (evalRingHom x) G := by
  have h : ∀ n, (descPochhammer ℤ n).smeval x⁻¹ * x ^ n = ∏ i ∈ range n, (1 - (i : ℝ) * x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, ← ih, descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X, smeval_natCast]
      simp only [pow_one, pow_zero, nsmul_eq_mul, mul_one]
      field_simp
      ring
  ext n
  cases n with
  | zero =>
    rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff]; simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, PowerSeries.coeff_map, G, PowerSeries.coeff_mk,
      PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), sub_zero, Ring.choose_eq_smul]
    have h1 := h (n + 1)
    rw [prod_range_succ'] at h1
    simp only [Nat.cast_zero, zero_mul, sub_zero, mul_one] at h1
    simp only [smul_eq_mul, mul_one, g, coe_evalRingHom, eval_mul, eval_C, eval_prod, eval_sub, eval_one, eval_X]
    rw [show x ^ (n + 1) * (((n + 1).factorial : ℝ)⁻¹ * (descPochhammer ℤ (n + 1)).smeval x⁻¹) = ((n + 1).factorial : ℝ)⁻¹ * ((descPochhammer ℤ (n + 1)).smeval x⁻¹ * x ^ (n + 1)) by ring, h1]
    push_cast; rw [one_div]

/-- the generating function determines polynomials (so the hypothesis `IsF` below is satisfiable) -/
theorem exists_F : ∃ F, IsF F := by
  have h0 : PowerSeries.constantCoeff G = ((1 : ℝ[X]ˣ) : ℝ[X]) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, G, PowerSeries.coeff_mk]; simp [g]
  refine ⟨fun r => C (r.factorial : ℝ) * PowerSeries.coeff r (PowerSeries.invOfUnit G 1), fun x hx => ?_⟩
  have h1 : (PowerSeries.mk fun r => (C (r.factorial : ℝ) * PowerSeries.coeff r (PowerSeries.invOfUnit G 1)).eval x / r.factorial) =
      PowerSeries.map (evalRingHom x) (PowerSeries.invOfUnit G 1) := by
    ext r
    have := Nat.factorial_ne_zero r
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map, eval_mul, eval_C, coe_evalRingHom]
    field_simp
  rw [h1, binom hx, mul_left_comm, ← map_mul, mul_comm (PowerSeries.invOfUnit G 1), PowerSeries.mul_invOfUnit _ _ h0]
  simp

lemma conv {F : ℕ → ℝ[X]} (h : IsF F) {x : ℝ} (hx : x ≠ 0) (n : ℕ) :
    ∑ j ∈ range (n + 1), (F (n - j)).eval x / (n - j).factorial * (g j).eval x = if n = 0 then 1 else 0 := by
  have h1 := h x hx
  rw [binom hx, mul_left_comm] at h1
  have h2 := congrArg (PowerSeries.coeff (n + 1)) h1
  rw [PowerSeries.coeff_succ_X_mul, mul_comm, PowerSeries.coeff_mul, PowerSeries.coeff_X, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map, G, coe_evalRingHom, Nat.add_eq_right] at h2
  rw [← h2]
  exact sum_congr rfl fun j _ => mul_comm _ _

lemma g_eval (x : ℝ) (n : ℕ) : (g n).eval x = (1 / ((n + 1).factorial : ℝ)) * ∏ i ∈ range n, (1 - ((i : ℝ) + 1) * x) := by
  simp [g, eval_prod]

lemma g0 (x : ℝ) : (g 0).eval x = (1/1) * x ^ 0 := by
  rw [g_eval]; norm_num

lemma g1 (x : ℝ) : (g 1).eval x = (-1/2) * x ^ 1 + (1/2) * x ^ 0 := by
  have h := g0 x
  rw [g_eval] at h ⊢
  rw [prod_range_succ]
  have e : (1 / ((1 + 1 : ℕ).factorial : ℝ)) = (1 / ((0 + 1 : ℕ).factorial : ℝ)) * (1 / 2) := by norm_num [Nat.factorial]
  rw [e, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, h]
  push_cast; ring

lemma g2 (x : ℝ) : (g 2).eval x = (1/3) * x ^ 2 + (-1/2) * x ^ 1 + (1/6) * x ^ 0 := by
  have h := g1 x
  rw [g_eval] at h ⊢
  rw [prod_range_succ]
  have e : (1 / ((2 + 1 : ℕ).factorial : ℝ)) = (1 / ((1 + 1 : ℕ).factorial : ℝ)) * (1 / 3) := by norm_num [Nat.factorial]
  rw [e, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, h]
  push_cast; ring

lemma g3 (x : ℝ) : (g 3).eval x = (-1/4) * x ^ 3 + (11/24) * x ^ 2 + (-1/4) * x ^ 1 + (1/24) * x ^ 0 := by
  have h := g2 x
  rw [g_eval] at h ⊢
  rw [prod_range_succ]
  have e : (1 / ((3 + 1 : ℕ).factorial : ℝ)) = (1 / ((2 + 1 : ℕ).factorial : ℝ)) * (1 / 4) := by norm_num [Nat.factorial]
  rw [e, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, h]
  push_cast; ring

lemma g4 (x : ℝ) : (g 4).eval x = (1/5) * x ^ 4 + (-5/12) * x ^ 3 + (7/24) * x ^ 2 + (-1/12) * x ^ 1 + (1/120) * x ^ 0 := by
  have h := g3 x
  rw [g_eval] at h ⊢
  rw [prod_range_succ]
  have e : (1 / ((4 + 1 : ℕ).factorial : ℝ)) = (1 / ((3 + 1 : ℕ).factorial : ℝ)) * (1 / 5) := by norm_num [Nat.factorial]
  rw [e, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, h]
  push_cast; ring

lemma g5 (x : ℝ) : (g 5).eval x = (-1/6) * x ^ 5 + (137/360) * x ^ 4 + (-5/16) * x ^ 3 + (17/144) * x ^ 2 + (-1/48) * x ^ 1 + (1/720) * x ^ 0 := by
  have h := g4 x
  rw [g_eval] at h ⊢
  rw [prod_range_succ]
  have e : (1 / ((5 + 1 : ℕ).factorial : ℝ)) = (1 / ((4 + 1 : ℕ).factorial : ℝ)) * (1 / 6) := by norm_num [Nat.factorial]
  rw [e, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, h]
  push_cast; ring

lemma g6 (x : ℝ) : (g 6).eval x = (1/7) * x ^ 6 + (-7/20) * x ^ 5 + (29/90) * x ^ 4 + (-7/48) * x ^ 3 + (5/144) * x ^ 2 + (-1/240) * x ^ 1 + (1/5040) * x ^ 0 := by
  have h := g5 x
  rw [g_eval] at h ⊢
  rw [prod_range_succ]
  have e : (1 / ((6 + 1 : ℕ).factorial : ℝ)) = (1 / ((5 + 1 : ℕ).factorial : ℝ)) * (1 / 7) := by norm_num [Nat.factorial]
  rw [e, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, h]
  push_cast; ring

lemma g7 (x : ℝ) : (g 7).eval x = (-1/8) * x ^ 7 + (363/1120) * x ^ 6 + (-469/1440) * x ^ 5 + (967/5760) * x ^ 4 + (-7/144) * x ^ 3 + (23/2880) * x ^ 2 + (-1/1440) * x ^ 1 + (1/40320) * x ^ 0 := by
  have h := g6 x
  rw [g_eval] at h ⊢
  rw [prod_range_succ]
  have e : (1 / ((7 + 1 : ℕ).factorial : ℝ)) = (1 / ((6 + 1 : ℕ).factorial : ℝ)) * (1 / 8) := by norm_num [Nat.factorial]
  rw [e, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, h]
  push_cast; ring

lemma g8 (x : ℝ) : (g 8).eval x = (1/9) * x ^ 8 + (-761/2520) * x ^ 7 + (29531/90720) * x ^ 6 + (-89/480) * x ^ 5 + (1069/17280) * x ^ 4 + (-1/80) * x ^ 3 + (13/8640) * x ^ 2 + (-1/10080) * x ^ 1 + (1/362880) * x ^ 0 := by
  have h := g7 x
  rw [g_eval] at h ⊢
  rw [prod_range_succ]
  have e : (1 / ((8 + 1 : ℕ).factorial : ℝ)) = (1 / ((7 + 1 : ℕ).factorial : ℝ)) * (1 / 9) := by norm_num [Nat.factorial]
  rw [e, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, h]
  push_cast; ring

lemma g9 (x : ℝ) : (g 9).eval x = (-1/10) * x ^ 9 + (7129/25200) * x ^ 8 + (-1303/4032) * x ^ 7 + (4523/22680) * x ^ 6 + (-19/256) * x ^ 5 + (3013/172800) * x ^ 4 + (-1/384) * x ^ 3 + (29/120960) * x ^ 2 + (-1/80640) * x ^ 1 + (1/3628800) * x ^ 0 := by
  have h := g8 x
  rw [g_eval] at h ⊢
  rw [prod_range_succ]
  have e : (1 / ((9 + 1 : ℕ).factorial : ℝ)) = (1 / ((8 + 1 : ℕ).factorial : ℝ)) * (1 / 10) := by norm_num [Nat.factorial]
  rw [e, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, h]
  push_cast; ring

lemma g10 (x : ℝ) : (g 10).eval x = (1/11) * x ^ 10 + (-671/2520) * x ^ 9 + (16103/50400) * x ^ 8 + (-7645/36288) * x ^ 7 + (31063/362880) * x ^ 6 + (-781/34560) * x ^ 5 + (683/172800) * x ^ 4 + (-11/24192) * x ^ 3 + (1/30240) * x ^ 2 + (-1/725760) * x ^ 1 + (1/39916800) * x ^ 0 := by
  have h := g9 x
  rw [g_eval] at h ⊢
  rw [prod_range_succ]
  have e : (1 / ((10 + 1 : ℕ).factorial : ℝ)) = (1 / ((9 + 1 : ℕ).factorial : ℝ)) * (1 / 11) := by norm_num [Nat.factorial]
  rw [e, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, h]
  push_cast; ring

lemma g11 (x : ℝ) : (g 11).eval x = (-1/12) * x ^ 11 + (83711/332640) * x ^ 10 + (-190553/604800) * x ^ 9 + (341747/1555200) * x ^ 8 + (-139381/1451520) * x ^ 7 + (242537/8709120) * x ^ 6 + (-1903/345600) * x ^ 5 + (10831/14515200) * x ^ 4 + (-11/161280) * x ^ 3 + (1/248832) * x ^ 2 + (-1/7257600) * x ^ 1 + (1/479001600) * x ^ 0 := by
  have h := g10 x
  rw [g_eval] at h ⊢
  rw [prod_range_succ]
  have e : (1 / ((11 + 1 : ℕ).factorial : ℝ)) = (1 / ((10 + 1 : ℕ).factorial : ℝ)) * (1 / 12) := by norm_num [Nat.factorial]
  rw [e, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, h]
  push_cast; ring

lemma g12 (x : ℝ) : (g 12).eval x = (1/13) * x ^ 12 + (-6617/27720) * x ^ 11 + (128977/415800) * x ^ 10 + (-412009/1814400) * x ^ 9 + (1148963/10886400) * x ^ 8 + (-9607/290304) * x ^ 7 + (314617/43545600) * x ^ 6 + (-299/268800) * x ^ 5 + (1747/14515200) * x ^ 4 + (-13/1451520) * x ^ 3 + (19/43545600) * x ^ 2 + (-1/79833600) * x ^ 1 + (1/6227020800) * x ^ 0 := by
  have h := g11 x
  rw [g_eval] at h ⊢
  rw [prod_range_succ]
  have e : (1 / ((12 + 1 : ℕ).factorial : ℝ)) = (1 / ((11 + 1 : ℕ).factorial : ℝ)) * (1 / 13) := by norm_num [Nat.factorial]
  rw [e, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, h]
  push_cast; ring

lemma g13 (x : ℝ) : (g 13).eval x = (-1/14) * x ^ 13 + (1145993/5045040) * x ^ 12 + (-9061/29700) * x ^ 11 + (9301169/39916800) * x ^ 10 + (-355277/3110400) * x ^ 9 + (1666393/43545600) * x ^ 8 + (-112879/12441600) * x ^ 7 + (944311/609638400) * x ^ 6 + (-793/4147200) * x ^ 5 + (491/29030400) * x ^ 4 + (-13/12441600) * x ^ 3 + (41/958003200) * x ^ 2 + (-1/958003200) * x ^ 1 + (1/87178291200) * x ^ 0 := by
  have h := g12 x
  rw [g_eval] at h ⊢
  rw [prod_range_succ]
  have e : (1 / ((13 + 1 : ℕ).factorial : ℝ)) = (1 / ((12 + 1 : ℕ).factorial : ℝ)) * (1 / 14) := by norm_num [Nat.factorial]
  rw [e, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, h]
  push_cast; ring

lemma g14 (x : ℝ) : (g 14).eval x = (1/15) * x ^ 14 + (-1171733/5405400) * x ^ 13 + (30946717/103194000) * x ^ 12 + (-406841/1710720) * x ^ 11 + (21939781/179625600) * x ^ 10 + (-22463/518400) * x ^ 9 + (899683/81648000) * x ^ 8 + (-35717/17418240) * x ^ 7 + (515261/1828915200) * x ^ 6 + (-71/2488320) * x ^ 5 + (2747/1306368000) * x ^ 4 + (-1/9123840) * x ^ 3 + (1/261273600) * x ^ 2 + (-1/12454041600) * x ^ 1 + (1/1307674368000) * x ^ 0 := by
  have h := g13 x
  rw [g_eval] at h ⊢
  rw [prod_range_succ]
  have e : (1 / ((14 + 1 : ℕ).factorial : ℝ)) = (1 / ((13 + 1 : ℕ).factorial : ℝ)) * (1 / 15) := by norm_num [Nat.factorial]
  rw [e, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, h]
  push_cast; ring

lemma g15 (x : ℝ) : (g 15).eval x = (-1/16) * x ^ 15 + (1195757/5765760) * x ^ 14 + (-13215487/44844800) * x ^ 13 + (35118025721/145297152000) * x ^ 12 + (-2065639/15966720) * x ^ 11 + (277382447/5748019200) * x ^ 10 + (-2271089/174182400) * x ^ 9 + (54576553/20901888000) * x ^ 8 + (-4783/12192768) * x ^ 7 + (324509/7315660800) * x ^ 6 + (-109/29030400) * x ^ 5 + (26921/114960384000) * x ^ 4 + (-1/95800320) * x ^ 3 + (47/149448499200) * x ^ 2 + (-1/174356582400) * x ^ 1 + (1/20922789888000) * x ^ 0 := by
  have h := g14 x
  rw [g_eval] at h ⊢
  rw [prod_range_succ]
  have e : (1 / ((15 + 1 : ℕ).factorial : ℝ)) = (1 / ((14 + 1 : ℕ).factorial : ℝ)) * (1 / 16) := by norm_num [Nat.factorial]
  rw [e, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, h]
  push_cast; ring

lemma g16 (x : ℝ) : (g 16).eval x = (1/17) * x ^ 16 + (-143327/720720) * x ^ 15 + (58433327/201801600) * x ^ 14 + (-4446371981/18162144000) * x ^ 13 + (2195261857/16144128000) * x ^ 12 + (-38101097/718502400) * x ^ 11 + (86853967/5748019200) * x ^ 10 + (-8424673/2612736000) * x ^ 9 + (76492463/146313216000) * x ^ 8 + (-59279/914457600) * x ^ 7 + (44941/7315660800) * x ^ 6 + (-6341/14370048000) * x ^ 5 + (2713/114960384000) * x ^ 4 + (-17/18681062400) * x ^ 3 + (1/41845579776) * x ^ 2 + (-1/2615348736000) * x ^ 1 + (1/355687428096000) * x ^ 0 := by
  have h := g15 x
  rw [g_eval] at h ⊢
  rw [prod_range_succ]
  have e : (1 / ((16 + 1 : ℕ).factorial : ℝ)) = (1 / ((15 + 1 : ℕ).factorial : ℝ)) * (1 / 17) := by norm_num [Nat.factorial]
  rw [e, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, h]
  push_cast; ring

lemma g17 (x : ℝ) : (g 17).eval x = (-1/18) * x ^ 17 + (42142223/220540320) * x ^ 16 + (-344499373/1210809600) * x ^ 15 + (80847323107/326918592000) * x ^ 14 + (-371446039969/2615348736000) * x ^ 13 + (1356664151597/23538138624000) * x ^ 12 + (-13195009/766402560) * x ^ 11 + (334947281/86220288000) * x ^ 10 + (-7292813/10838016000) * x ^ 9 + (79243781/877879296000) * x ^ 8 + (-137581/14631321600) * x ^ 7 + (5490071/7242504192000) * x ^ 6 + (-3587/76640256000) * x ^ 5 + (19463/8966909952000) * x ^ 4 + (-17/232475443200) * x ^ 3 + (53/31384184832000) * x ^ 2 + (-1/41845579776000) * x ^ 1 + (1/6402373705728000) * x ^ 0 := by
  have h := g16 x
  rw [g_eval] at h ⊢
  rw [prod_range_succ]
  have e : (1 / ((17 + 1 : ℕ).factorial : ℝ)) = (1 / ((16 + 1 : ℕ).factorial : ℝ)) * (1 / 18) := by norm_num [Nat.factorial]
  rw [e, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, h]
  push_cast; ring

lemma g18 (x : ℝ) : (g 18).eval x = (1/19) * x ^ 18 + (-751279/4084080) * x ^ 17 + (784809203/2806876800) * x ^ 16 + (-2263547729/9081072000) * x ^ 15 + (27566944753/186810624000) * x ^ 14 + (-162356544377/2615348736000) * x ^ 13 + (227663026369/11769069312000) * x ^ 12 + (-9764119/2128896000) * x ^ 11 + (4065163957/4828336128000) * x ^ 10 + (-11795941/97542144000) * x ^ 9 + (1713017/125411328000) * x ^ 8 + (-976163/804722688000) * x ^ 7 + (27731/329204736000) * x ^ 6 + (-1501/332107776000) * x ^ 5 + (11519/62768369664000) * x ^ 4 + (-19/3487131648000) * x ^ 3 + (1/8966909952000) * x ^ 2 + (-1/711374856192000) * x ^ 1 + (1/121645100408832000) * x ^ 0 := by
  have h := g17 x
  rw [g_eval] at h ⊢
  rw [prod_range_succ]
  have e : (1 / ((18 + 1 : ℕ).factorial : ℝ)) = (1 / ((17 + 1 : ℕ).factorial : ℝ)) * (1 / 19) := by norm_num [Nat.factorial]
  rw [e, show ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, h]
  push_cast; ring

section
variable {F : ℕ → ℝ[X]} (h : IsF F) {x : ℝ} (hx : x ≠ 0)
include h hx

lemma f0 : (F 0).eval x / (0 : ℕ).factorial = (1/1) * x ^ 0 := by
  have := conv h hx 0
  rw [sum_range_one, g0] at this
  simpa using this

lemma f1 : (F 1).eval x / (1 : ℕ).factorial = (1/2) * x ^ 1 + (-1/2) * x ^ 0 := by
  have := conv h hx 1
  rw [if_neg (by norm_num), sum_range_succ'] at this
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub] at this
  rw [g0, g1, f0 h hx] at this
  linear_combination this

lemma f2 : (F 2).eval x / (2 : ℕ).factorial = (-1/12) * x ^ 2 + (1/12) * x ^ 0 := by
  have := conv h hx 2
  rw [if_neg (by norm_num), sum_range_succ'] at this
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub] at this
  rw [g0, g1, f1 h hx, g2, f0 h hx] at this
  linear_combination this

lemma f3 : (F 3).eval x / (3 : ℕ).factorial = (1/24) * x ^ 3 + (-1/24) * x ^ 1 := by
  have := conv h hx 3
  rw [if_neg (by norm_num), sum_range_succ'] at this
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub] at this
  rw [g0, g1, f2 h hx, g2, f1 h hx, g3, f0 h hx] at this
  linear_combination this

lemma f4 : (F 4).eval x / (4 : ℕ).factorial = (-19/720) * x ^ 4 + (1/36) * x ^ 2 + (-1/720) * x ^ 0 := by
  have := conv h hx 4
  rw [if_neg (by norm_num), sum_range_succ'] at this
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub] at this
  rw [g0, g1, f3 h hx, g2, f2 h hx, g3, f1 h hx, g4, f0 h hx] at this
  linear_combination this

lemma f5 : (F 5).eval x / (5 : ℕ).factorial = (3/160) * x ^ 5 + (-1/48) * x ^ 3 + (1/480) * x ^ 1 := by
  have := conv h hx 5
  rw [if_neg (by norm_num), sum_range_succ'] at this
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub] at this
  rw [g0, g1, f4 h hx, g2, f3 h hx, g3, f2 h hx, g4, f1 h hx, g5, f0 h hx] at this
  linear_combination this

lemma f6 : (F 6).eval x / (6 : ℕ).factorial = (-863/60480) * x ^ 6 + (1/60) * x ^ 4 + (-7/2880) * x ^ 2 + (1/30240) * x ^ 0 := by
  have := conv h hx 6
  rw [if_neg (by norm_num), sum_range_succ'] at this
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub] at this
  rw [g0, g1, f5 h hx, g2, f4 h hx, g3, f3 h hx, g4, f2 h hx, g5, f1 h hx, g6, f0 h hx] at this
  linear_combination this

lemma f7 : (F 7).eval x / (7 : ℕ).factorial = (275/24192) * x ^ 7 + (-1/72) * x ^ 5 + (1/384) * x ^ 3 + (-1/12096) * x ^ 1 := by
  have := conv h hx 7
  rw [if_neg (by norm_num), sum_range_succ'] at this
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub] at this
  rw [g0, g1, f6 h hx, g2, f5 h hx, g3, f4 h hx, g4, f3 h hx, g5, f2 h hx, g6, f1 h hx, g7, f0 h hx] at this
  linear_combination this

lemma f8 : (F 8).eval x / (8 : ℕ).factorial = (-33953/3628800) * x ^ 8 + (1/84) * x ^ 6 + (-29/10800) * x ^ 4 + (5/36288) * x ^ 2 + (-1/1209600) * x ^ 0 := by
  have := conv h hx 8
  rw [if_neg (by norm_num), sum_range_succ'] at this
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub] at this
  rw [g0, g1, f7 h hx, g2, f6 h hx, g3, f5 h hx, g4, f4 h hx, g5, f3 h hx, g6, f2 h hx, g7, f1 h hx, g8, f0 h hx] at this
  linear_combination this

lemma f9 : (F 9).eval x / (9 : ℕ).factorial = (8183/1036800) * x ^ 9 + (-1/96) * x ^ 7 + (469/172800) * x ^ 5 + (-1/5184) * x ^ 3 + (1/345600) * x ^ 1 := by
  have := conv h hx 9
  rw [if_neg (by norm_num), sum_range_succ'] at this
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub] at this
  rw [g0, g1, f8 h hx, g2, f7 h hx, g3, f6 h hx, g4, f5 h hx, g5, f4 h hx, g6, f3 h hx, g7, f2 h hx, g8, f1 h hx, g9, f0 h hx] at this
  linear_combination this

lemma f10 : (F 10).eval x / (10 : ℕ).factorial = (-3250433/479001600) * x ^ 10 + (1/108) * x ^ 8 + (-29531/10886400) * x ^ 6 + (1069/4354560) * x ^ 4 + (-13/2073600) * x ^ 2 + (1/47900160) * x ^ 0 := by
  have := conv h hx 10
  rw [if_neg (by norm_num), sum_range_succ'] at this
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub] at this
  rw [g0, g1, f9 h hx, g2, f8 h hx, g3, f7 h hx, g4, f6 h hx, g5, f5 h hx, g6, f4 h hx, g7, f3 h hx, g8, f2 h hx, g9, f1 h hx, g10, f0 h hx] at this
  linear_combination this

lemma f11 : (F 11).eval x / (11 : ℕ).factorial = (4671/788480) * x ^ 11 + (-1/120) * x ^ 9 + (1303/483840) * x ^ 7 + (-19/64512) * x ^ 5 + (1/92160) * x ^ 3 + (-1/10644480) * x ^ 1 := by
  have := conv h hx 11
  rw [if_neg (by norm_num), sum_range_succ'] at this
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub] at this
  rw [g0, g1, f10 h hx, g2, f9 h hx, g3, f8 h hx, g4, f7 h hx, g5, f6 h hx, g6, f5 h hx, g7, f4 h hx, g8, f3 h hx, g9, f2 h hx, g10, f1 h hx, g11, f0 h hx] at this
  linear_combination this

lemma f12 : (F 12).eval x / (12 : ℕ).factorial = (-13695779093/2615348736000) * x ^ 12 + (1/132) * x ^ 10 + (-16103/6048000) * x ^ 8 + (31063/91445760) * x ^ 6 + (-683/41472000) * x ^ 4 + (1/3991680) * x ^ 2 + (-691/1307674368000) * x ^ 0 := by
  have := conv h hx 12
  rw [if_neg (by norm_num), sum_range_succ'] at this
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub] at this
  rw [g0, g1, f11 h hx, g2, f10 h hx, g3, f9 h hx, g4, f8 h hx, g5, f7 h hx, g6, f6 h hx, g7, f5 h hx, g8, f4 h hx, g9, f3 h hx, g10, f2 h hx, g11, f1 h hx, g12, f0 h hx] at this
  linear_combination this

lemma f13 : (F 13).eval x / (13 : ℕ).factorial = (2224234463/475517952000) * x ^ 13 + (-1/144) * x ^ 11 + (190553/72576000) * x ^ 9 + (-139381/365783040) * x ^ 7 + (1903/82944000) * x ^ 5 + (-1/1935360) * x ^ 3 + (691/237758976000) * x ^ 1 := by
  have := conv h hx 13
  rw [if_neg (by norm_num), sum_range_succ'] at this
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub] at this
  rw [g0, g1, f12 h hx, g2, f11 h hx, g3, f10 h hx, g4, f9 h hx, g5, f8 h hx, g6, f7 h hx, g7, f6 h hx, g8, f5 h hx, g9, f4 h hx, g10, f3 h hx, g11, f2 h hx, g12, f1 h hx, g13, f0 h hx] at this
  linear_combination this

lemma f14 : (F 14).eval x / (14 : ℕ).factorial = (-132282840127/31384184832000) * x ^ 14 + (1/156) * x ^ 12 + (-128977/49896000) * x ^ 10 + (1148963/2743372800) * x ^ 8 + (-314617/10450944000) * x ^ 6 + (1747/1916006400) * x ^ 4 + (-13129/1426553856000) * x ^ 2 + (1/74724249600) * x ^ 0 := by
  have := conv h hx 14
  rw [if_neg (by norm_num), sum_range_succ'] at this
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub] at this
  rw [g0, g1, f13 h hx, g2, f12 h hx, g3, f11 h hx, g4, f10 h hx, g5, f9 h hx, g6, f8 h hx, g7, f7 h hx, g8, f6 h hx, g9, f5 h hx, g10, f4 h hx, g11, f3 h hx, g12, f2 h hx, g13, f1 h hx, g14, f0 h hx] at this
  linear_combination this

lemma f15 : (F 15).eval x / (15 : ℕ).factorial = (2639651053/689762304000) * x ^ 15 + (-1/168) * x ^ 13 + (9061/3564000) * x ^ 11 + (-355277/783820800) * x ^ 9 + (112879/2985984000) * x ^ 7 + (-793/547430400) * x ^ 5 + (691/31352832000) * x ^ 3 + (-1/11496038400) * x ^ 1 := by
  have := conv h hx 15
  rw [if_neg (by norm_num), sum_range_succ'] at this
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub] at this
  rw [g0, g1, f14 h hx, g2, f13 h hx, g3, f12 h hx, g4, f11 h hx, g5, f10 h hx, g6, f9 h hx, g7, f8 h hx, g8, f7 h hx, g9, f6 h hx, g10, f5 h hx, g11, f4 h hx, g12, f3 h hx, g13, f2 h hx, g14, f1 h hx, g15, f0 h hx] at this
  linear_combination this

lemma f16 : (F 16).eval x / (16 : ℕ).factorial = (-111956703448001/32011868528640000) * x ^ 16 + (1/180) * x ^ 14 + (-30946717/12383280000) * x ^ 12 + (21939781/45265651200) * x ^ 10 + (-899683/19595520000) * x ^ 8 + (515261/241416806400) * x ^ 6 + (-1898177/42796615680000) * x ^ 4 + (1/3135283200) * x ^ 2 + (-3617/10670622842880000) * x ^ 0 := by
  have := conv h hx 16
  rw [if_neg (by norm_num), sum_range_succ'] at this
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub] at this
  rw [g0, g1, f15 h hx, g2, f14 h hx, g3, f13 h hx, g4, f12 h hx, g5, f11 h hx, g6, f10 h hx, g7, f9 h hx, g8, f8 h hx, g9, f7 h hx, g10, f6 h hx, g11, f5 h hx, g12, f4 h hx, g13, f3 h hx, g14, f2 h hx, g15, f1 h hx, g16, f0 h hx] at this
  linear_combination this

lemma f17 : (F 17).eval x / (17 : ℕ).factorial = (50188465/15613165568) * x ^ 17 + (-1/192) * x ^ 15 + (13215487/5381376000) * x ^ 13 + (-2065639/4023613440) * x ^ 11 + (2271089/41803776000) * x ^ 9 + (-4783/1609445376) * x ^ 7 + (75319/951035904000) * x ^ 5 + (-1/1149603840) * x ^ 3 + (3617/1422749712384000) * x ^ 1 := by
  have := conv h hx 17
  rw [if_neg (by norm_num), sum_range_succ'] at this
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub] at this
  rw [g0, g1, f16 h hx, g2, f15 h hx, g3, f14 h hx, g4, f13 h hx, g5, f12 h hx, g6, f11 h hx, g7, f10 h hx, g8, f9 h hx, g9, f8 h hx, g10, f7 h hx, g11, f6 h hx, g12, f5 h hx, g13, f4 h hx, g14, f3 h hx, g15, f2 h hx, g16, f1 h hx, g17, f0 h hx] at this
  linear_combination this

lemma f18 : (F 18).eval x / (18 : ℕ).factorial = (-2334028946344463/786014494949376000) * x ^ 18 + (1/204) * x ^ 16 + (-58433327/24216192000) * x ^ 14 + (2195261857/4068320256000) * x ^ 12 + (-86853967/1379524608000) * x ^ 10 + (76492463/19313344512000) * x ^ 8 + (-2388787/18435465216000) * x ^ 6 + (2713/1379524608000) * x ^ 4 + (-3617/341459930972160) * x ^ 2 + (43867/5109094217170944000) * x ^ 0 := by
  have := conv h hx 18
  rw [if_neg (by norm_num), sum_range_succ'] at this
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub] at this
  rw [g0, g1, f17 h hx, g2, f16 h hx, g3, f15 h hx, g4, f14 h hx, g5, f13 h hx, g6, f12 h hx, g7, f11 h hx, g8, f10 h hx, g9, f9 h hx, g10, f8 h hx, g11, f7 h hx, g12, f6 h hx, g13, f5 h hx, g14, f4 h hx, g15, f3 h hx, g16, f2 h hx, g17, f1 h hx, g18, f0 h hx] at this
  linear_combination this

end

/-- the explicit polynomial `F₁₈` -/
noncomputable def P18 : ℝ[X] := C (-30342376302478019/1596 : ℝ) * X ^ 18 + C (31384184832000/1 : ℝ) * X ^ 16 + C (-15448836725568/1 : ℝ) * X ^ 14 + C (24183004616712/7 : ℝ) * X ^ 12 + C (-403089260847/1 : ℝ) * X ^ 10 + C (50714502969/2 : ℝ) * X ^ 8 + C (-5807141197/7 : ℝ) * X ^ 6 + C (12591033/1 : ℝ) * X ^ 4 + C (-271275/4 : ℝ) * X ^ 2 + C (43867/798 : ℝ) * X ^ 0

lemma F18 {F : ℕ → ℝ[X]} (h : IsF F) : F 18 = P18 := by
  refine eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := {x : ℝ | x ≠ 0}) ?_ (Set.Infinite.mono (s := Set.Ioi 0) (fun x hx => ne_of_gt hx) (Set.Ioi_infinite 0)))
  intro x hx
  have h1 := f18 h hx
  have h2 : (((18 : ℕ).factorial : ℕ) : ℝ) = 6402373705728000 := by norm_num [Nat.factorial]
  rw [h2, div_eq_iff (by norm_num)] at h1
  rw [Set.mem_ofPred_eq, h1, P18]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- Laguerre's inequality for a real-rooted polynomial -/
lemma laguerre (s : Multiset ℝ) (a t : ℝ) :
    (C a * (s.map fun r => X - C r).prod).eval t * (derivative (derivative (C a * (s.map fun r => X - C r).prod))).eval t ≤
      ((derivative (C a * (s.map fun r => X - C r).prod)).eval t) ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm]
    set Q := C a * (s.map fun r => X - C r).prod
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C]
    nlinarith [mul_le_mul_of_nonneg_left ih (sq_nonneg (t - r)), sq_nonneg (Q.eval t)]

/-- `F₁₈` has a non-real root -/
theorem nonreal_root {F : ℕ → ℝ[X]} (h : IsF F) : ∃ z : ℂ, aeval z (F 18) = 0 ∧ z.im ≠ 0 := by
  rw [F18 h]
  by_contra hc
  push Not at hc
  have hne : P18.map (algebraMap ℝ ℂ) ≠ 0 := by
    rw [Ne, Polynomial.map_eq_zero]
    intro h0
    have := congrArg (eval 0) h0
    simp [P18] at this
  have hs := IsAlgClosed.splits (P18.map (algebraMap ℝ ℂ))
  have h1 := hs.eq_prod_roots
  have h2 : (P18.map (algebraMap ℝ ℂ)).roots = ((P18.map (algebraMap ℝ ℂ)).roots.map Complex.re).map (algebraMap ℝ ℂ) := by
    rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id (P18.map (algebraMap ℝ ℂ)).roots]
    refine Multiset.map_congr rfl fun z hz => ?_
    have h3 := hc z (by rw [← eval_map_algebraMap]; exact (mem_roots hne).1 hz)
    apply Complex.ext <;> simp [h3]
  generalize (P18.map (algebraMap ℝ ℂ)).roots.map Complex.re = s at h2
  have h4 : P18 = C P18.leadingCoeff * (s.map fun r => X - C r).prod := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    conv_lhs => rw [h1, h2]
    rw [Polynomial.map_mul, map_C, leadingCoeff_map, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 3
    funext r
    simp
  have h5 := laguerre s P18.leadingCoeff (7 / 20)
  rw [← h4] at h5
  simp only [P18, derivative_add, derivative_mul, derivative_C, derivative_X_pow, zero_mul, zero_add, eval_add, eval_mul, eval_C, eval_pow, eval_X, map_natCast, eval_natCast] at h5
  norm_num at h5

/-- the conjecture is false -/
theorem conjecture_false {F : ℕ → ℝ[X]} (h : IsF F) : ¬ Conjecture F := fun hC => by
  obtain ⟨z, h1, h2⟩ := nonreal_root h
  exact h2 (hC 18 (by norm_num) z h1).1

end DegenerateBernoulli

#print axioms DegenerateBernoulli.exists_F
#print axioms DegenerateBernoulli.nonreal_root
#print axioms DegenerateBernoulli.conjecture_false
