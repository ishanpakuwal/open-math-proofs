import Mathlib

/-!
# Nonlinear zero-inflated Poisson DAGs on two nodes are not identifiable

Choi–Ni (JMLR 2023), Theorem 7, claims identifiability of nonlinear ZiG-DAGs.
Here: two nonlinear zero-inflated Poisson models, X₁ → X₂ and X₂ → X₁, with the same joint pmf.
-/

open Real

noncomputable section

namespace ZC

/-- Poisson pmf -/
def pois (l : ℝ) (x : ℕ) : ℝ := exp (-l) * l ^ x / (x.factorial : ℝ)

/-- zero-inflated Poisson pmf with extra-zero probability `p` and rate `l` -/
def zip (p l : ℝ) (x : ℕ) : ℝ := if x = 0 then p + (1 - p) * exp (-l) else (1 - p) * pois l x

lemma pois_pos {l : ℝ} (hl : 0 < l) (x : ℕ) : 0 < pois l x := by
  unfold pois; have := Nat.factorial_pos x; positivity

lemma zip_pos {p l : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hl : 0 < l) (x : ℕ) : 0 < zip p l x := by
  unfold zip; split_ifs
  · have := exp_pos (-l); nlinarith
  · have := pois_pos hl x; nlinarith

lemma hasSum_pois (l : ℝ) : HasSum (pois l) 1 := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) l
  rw [← Real.exp_eq_exp_ℝ] at h
  have h2 := h.mul_left (exp (-l))
  rw [← exp_add, neg_add_cancel, exp_zero] at h2
  convert h2 using 1; funext x; unfold pois; ring

lemma hasSum_zip (p l : ℝ) : HasSum (zip p l) 1 := by
  have h1 := (hasSum_pois l).mul_left (1 - p)
  have h2 := hasSum_ite_eq (0 : ℕ) p
  have h3 := h1.add h2
  rw [show (1 - p) * 1 + p = 1 by ring] at h3
  convert h3 using 1; funext x
  unfold zip; by_cases hx : x = 0
  · subst hx; simp [pois]; ring
  · simp [hx]

/-- A two-node nonlinear zero-inflated Poisson DAG, root → child: the root is ZIP(p, l); the child
given root value x is ZIP(q x, m x) for ARBITRARY functions q : ℕ → (0,1), m : ℕ → (0,∞)
(equivalently logit q = f + μ, log m = g + ν with arbitrary f, g, as in Definition 2). -/
structure TwoNode where
  p : ℝ
  l : ℝ
  q : ℕ → ℝ
  m : ℕ → ℝ
  hp : 0 < p ∧ p < 1
  hl : 0 < l
  hq : ∀ x, 0 < q x ∧ q x < 1
  hm : ∀ x, 0 < m x

/-- joint pmf of (root, child) -/
def TwoNode.pmf (M : TwoNode) (x y : ℕ) : ℝ := zip M.p M.l x * zip (M.q x) (M.m x) y

lemma TwoNode.pmf_pos (M : TwoNode) (x y : ℕ) : 0 < M.pmf x y :=
  mul_pos (zip_pos M.hp.1 M.hp.2 M.hl x) (zip_pos (M.hq x).1 (M.hq x).2 (M.hm x) y)

/-- every such model is a probability distribution on ℕ × ℕ -/
theorem TwoNode.hasSum (M : TwoNode) : HasSum (fun xy : ℕ × ℕ => M.pmf xy.1 xy.2) 1 := by
  have fib : ∀ x, HasSum (fun y => M.pmf x y) (zip M.p M.l x) := fun x => by
    have := (hasSum_zip (M.q x) (M.m x)).mul_left (zip M.p M.l x)
    rw [mul_one] at this; exact this
  have nn : 0 ≤ fun xy : ℕ × ℕ => M.pmf xy.1 xy.2 := fun xy => (M.pmf_pos _ _).le
  have hs : Summable (fun xy : ℕ × ℕ => M.pmf xy.1 xy.2) := by
    rw [summable_prod_of_nonneg nn]
    refine ⟨fun x => by simpa using (fib x).summable, ?_⟩
    simp only [fun x => (fib x).tsum_eq]
    exact (hasSum_zip _ _).summable
  convert hs.hasSum using 1
  rw [hs.tsum_prod' (fun x => by simpa using (fib x).summable)]
  simp only [fun x => (fib x).tsum_eq]
  exact (hasSum_zip _ _).tsum_eq.symm

/-! ### The example -/

def ind (x : ℕ) : ℕ := if x = 0 then 0 else 1
def π2 (b : ℕ) : ℝ := if b = 0 then 3/10 else 1/2
def z1 : ℝ := zip (1/2) 1 0
def Mx (c : ℕ) : ℝ := z1 * zip (π2 0) 2 c + (1 - z1) * zip (π2 1) 2 c
def πbar : ℝ := z1 * π2 0 + (1 - z1) * π2 1
def πs (c : ℕ) : ℝ := 1 - (1/2) * zip (π2 1) 2 c / Mx c

lemma e1_lt : exp (-1) < 1/2 := exp_neg_one_lt_half
lemma e1_pos : 0 < exp (-1) := exp_pos _
lemma e2_pos : 0 < exp (-2) := exp_pos _
lemma e2_lt : exp (-2) < 1 := by
  have := exp_lt_exp.2 (show (-2:ℝ) < 0 by norm_num); simpa using this

lemma z1_eq : z1 = 1/2 + exp (-1) / 2 := by simp [z1, zip]; ring

lemma zip_affine (a p q : ℝ) (l : ℝ) (c : ℕ) :
    a * zip p l c + (1 - a) * zip q l c = zip (a * p + (1 - a) * q) l c := by
  unfold zip; split_ifs <;> ring

lemma Mx_eq (c : ℕ) : Mx c = zip πbar 2 c := by unfold Mx πbar; rw [zip_affine]

lemma π2_mem (b : ℕ) : 0 < π2 b ∧ π2 b < 1 := by
  unfold π2; split_ifs <;> norm_num

lemma z1_mem : 0 < z1 ∧ z1 < 1 := by
  rw [z1_eq]; constructor <;> linarith [e1_lt, e1_pos]

lemma πbar_mem : 0 < πbar ∧ πbar < 1 := by
  obtain ⟨h0, h1⟩ := z1_mem
  unfold πbar π2; norm_num
  constructor <;> nlinarith

lemma Mx_pos (c : ℕ) : 0 < Mx c := by
  rw [Mx_eq]; exact zip_pos πbar_mem.1 πbar_mem.2 (by norm_num) c

lemma A1_pos (c : ℕ) : 0 < zip (π2 1) 2 c := zip_pos (π2_mem 1).1 (π2_mem 1).2 (by norm_num) c

lemma πs_lt (c : ℕ) : πs c < 1 := by
  unfold πs; have := A1_pos c; have := Mx_pos c
  have : 0 < 1/2 * zip (π2 1) 2 c / Mx c := by positivity
  linarith

lemma πs_pos (c : ℕ) : 0 < πs c := by
  unfold πs
  rw [sub_pos, div_lt_one (Mx_pos c)]
  unfold Mx; rw [z1_eq]
  unfold zip π2; simp only [if_pos rfl, one_ne_zero, if_false]
  have e1 := e1_lt; have e1' := e1_pos; have e2 := e2_pos; have e2' := e2_lt
  split_ifs with hc
  · nlinarith [mul_pos e1' e2]
  · have hp := pois_pos (show (0:ℝ) < 2 by norm_num) c
    nlinarith [mul_pos e1' hp]

lemma πs_ind (c : ℕ) : πs c = πs (ind c) := by
  unfold ind; split_ifs with hc
  · rw [hc]
  · unfold πs Mx; unfold zip; simp only [hc, one_ne_zero, if_false]
    have hp := pois_pos (show (0:ℝ) < 2 by norm_num) c
    have hp1 := pois_pos (show (0:ℝ) < 2 by norm_num) 1
    have z := z1_mem
    have a0 : 0 < 1 - π2 0 := by linarith [(π2_mem 0).2]
    have a1 : 0 < 1 - π2 1 := by linarith [(π2_mem 1).2]
    have b0 := z.1; have b1 : 0 < 1 - z1 := by linarith [z.2]
    have h1 : 0 < z1 * ((1 - π2 0) * pois 2 c) + (1 - z1) * ((1 - π2 1) * pois 2 c) := by positivity
    have h2 : 0 < z1 * ((1 - π2 0) * pois 2 1) + (1 - z1) * ((1 - π2 1) * pois 2 1) := by positivity
    field_simp

/-- G : X₁ → X₂ -/
def G : TwoNode where
  p := 1/2
  l := 1
  q := fun x => π2 (ind x)
  m := fun _ => 2
  hp := by norm_num
  hl := by norm_num
  hq := fun x => π2_mem _
  hm := fun _ => by norm_num

/-- G' : X₂ → X₁ (root X₂) -/
def G' : TwoNode where
  p := πbar
  l := 2
  q := fun y => πs (ind y)
  m := fun _ => 1
  hp := πbar_mem
  hl := by norm_num
  hq := fun y => ⟨πs_pos _, πs_lt _⟩
  hm := fun _ => by norm_num

/-- The two DAGs give the same joint pmf of (X₁, X₂). -/
theorem joint_eq (a b : ℕ) : G.pmf a b = G'.pmf b a := by
  simp only [TwoNode.pmf, G, G']
  rw [← πs_ind, ← Mx_eq]
  have hM := Mx_pos b
  by_cases ha : a = 0
  · subst ha
    have : ind 0 = 0 := by simp [ind]
    rw [this]
    unfold πs
    conv_rhs => rw [show zip (1 - 1/2 * zip (π2 1) 2 b / Mx b) 1 0
      = 1 - 1/2 * zip (π2 1) 2 b / Mx b + (1/2 * zip (π2 1) 2 b / Mx b) * exp (-1) by
        simp [zip]]
    rw [show zip (1/2) 1 0 = z1 from rfl]
    field_simp
    unfold Mx; rw [z1_eq]; ring
  · have : ind a = 1 := by simp [ind, ha]
    rw [this]
    unfold πs
    simp only [zip, ha, if_false]
    field_simp
    ring

/-- In G the child's law depends on the parent (so X₁, X₂ are dependent: the models are faithful),
and in G' too. -/
theorem G_dep : zip (G.q 0) (G.m 0) 0 ≠ zip (G.q 1) (G.m 1) 0 := by
  simp only [G, ind, zip, π2]
  norm_num
  intro h; have := e2_lt; nlinarith

theorem G'_dep : G'.q 0 ≠ G'.q 1 := by
  show πs (ind 0) ≠ πs (ind 1)
  rw [show ind 0 = 0 by simp [ind], show ind 1 = 1 by simp [ind]]
  intro h
  unfold πs at h
  have h0 := Mx_pos 0; have h1 := Mx_pos 1
  have := (show (1:ℝ)/2 * zip (π2 1) 2 0 / Mx 0 = 1/2 * zip (π2 1) 2 1 / Mx 1 by linarith)
  rw [div_eq_div_iff h0.ne' h1.ne'] at this
  unfold Mx at this; rw [z1_eq] at this
  simp only [zip, π2, if_pos rfl, one_ne_zero, if_false, pois] at this
  norm_num at this
  have e1 := e1_pos; have e1' := e1_lt; have e2 := e2_pos; have e2' := e2_lt
  nlinarith [mul_pos e1 e2, mul_pos (mul_pos e1 e2) e2]

/-- Main theorem: two distinct nonlinear ZIP DAGs (X₁ → X₂ and X₂ → X₁) induce the same joint
law on ℕ × ℕ; both are normalised; all zero-inflation probabilities lie in (0,1); the child
genuinely depends on its parent in both. -/
theorem not_identifiable :
    (∀ a b, G.pmf a b = G'.pmf b a) ∧
    HasSum (fun xy : ℕ × ℕ => G.pmf xy.1 xy.2) 1 ∧
    HasSum (fun xy : ℕ × ℕ => G'.pmf xy.1 xy.2) 1 ∧
    zip (G.q 0) (G.m 0) 0 ≠ zip (G.q 1) (G.m 1) 0 ∧ G'.q 0 ≠ G'.q 1 :=
  ⟨joint_eq, G.hasSum, G'.hasSum, G_dep, G'_dep⟩

/-! ### The general mechanism: any base count law (in particular any GHPD) -/

/-- zero-inflation of a base pmf `B` on ℕ with extra-zero probability `p` -/
def zi (p : ℝ) (B : ℕ → ℝ) (x : ℕ) : ℝ := if x = 0 then p + (1 - p) * B 0 else (1 - p) * B x

/-- Parent X₁ ~ zi(p₁, B₁); child X₂ | X₁ ~ zi(π_{1{X₁≠0}}, B₂). Then the same joint law factorises
as X₂ ~ zi(π̄, B₂) and X₁ | X₂ = y ~ zi(π*(y), B₁), with π̄ and π* explicit, whenever the
child's marginal `M y` is nonzero. (Whether π*(y) ∈ (0,1) is `gen_pistar_pos`.) -/
theorem gen_joint_eq (p₁ π₀ π₁ : ℝ) (B₁ B₂ : ℕ → ℝ) (x y : ℕ)
    (hM : (zi p₁ B₁ 0) * zi π₀ B₂ y + (1 - zi p₁ B₁ 0) * zi π₁ B₂ y ≠ 0) :
    zi p₁ B₁ x * zi (if x = 0 then π₀ else π₁) B₂ y =
      zi ((zi p₁ B₁ 0) * π₀ + (1 - zi p₁ B₁ 0) * π₁) B₂ y *
      zi (1 - (1 - p₁) * zi π₁ B₂ y /
        ((zi p₁ B₁ 0) * zi π₀ B₂ y + (1 - zi p₁ B₁ 0) * zi π₁ B₂ y)) B₁ x := by
  have hm : zi ((zi p₁ B₁ 0) * π₀ + (1 - zi p₁ B₁ 0) * π₁) B₂ y =
      (zi p₁ B₁ 0) * zi π₀ B₂ y + (1 - zi p₁ B₁ 0) * zi π₁ B₂ y := by
    unfold zi; split_ifs <;> ring
  rw [hm]
  have hz : zi p₁ B₁ 0 = p₁ + (1 - p₁) * B₁ 0 := by simp [zi]
  by_cases hx : x = 0
  · subst hx
    rw [if_pos rfl]
    generalize zi π₀ B₂ y = A₀ at hM ⊢
    generalize zi π₁ B₂ y = A₁ at hM ⊢
    have e : ∀ q : ℝ, zi q B₁ 0 = q + (1 - q) * B₁ 0 := fun q => by simp [zi]
    simp only [e] at hM ⊢
    field_simp
    ring
  · simp only [hx, if_false]
    generalize zi π₀ B₂ y = A₀ at hM ⊢
    generalize zi π₁ B₂ y = A₁ at hM ⊢
    have e : ∀ q : ℝ, zi q B₁ x = (1 - q) * B₁ x := fun q => by simp [zi, hx]
    rw [e, e]
    generalize zi p₁ B₁ 0 * A₀ + (1 - zi p₁ B₁ 0) * A₁ = Mv at hM ⊢
    field_simp
    ring

/-- π*(y) > 0 exactly when A₁(y)·(1 − p₁)·B₁(0) < z₁·A₀(y), i.e.
A₁(y)/A₀(y) < 1 + p₁/((1 − p₁) B₁(0)) when A₀(y) > 0. -/
theorem gen_pistar_pos (p₁ π₀ π₁ : ℝ) (B₁ B₂ : ℕ → ℝ) (y : ℕ)
    (hM : 0 < (zi p₁ B₁ 0) * zi π₀ B₂ y + (1 - zi p₁ B₁ 0) * zi π₁ B₂ y) :
    0 < 1 - (1 - p₁) * zi π₁ B₂ y /
        ((zi p₁ B₁ 0) * zi π₀ B₂ y + (1 - zi p₁ B₁ 0) * zi π₁ B₂ y) ↔
      zi π₁ B₂ y * ((1 - p₁) * B₁ 0) < zi p₁ B₁ 0 * zi π₀ B₂ y := by
  rw [sub_pos, div_lt_one hM]
  have : zi p₁ B₁ 0 = p₁ + (1 - p₁) * B₁ 0 := by simp [zi]
  rw [this]; constructor <;> intro h <;> nlinarith

end ZC
