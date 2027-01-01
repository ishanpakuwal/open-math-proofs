import Mathlib

/-!
# Not every convex set is the domain or range of a maximally monotone operator

AI-assisted proof (Claude).

Answers the closing questions (i)-(ii) of Moffat-Moursi-Wang (arXiv 1507.07145):
the domain and the range of any maximally monotone operator on a finite-dimensional
real inner product space are F_σ, and for `n ≥ 2` there is a convex set in
`EuclideanSpace ℝ (Fin n)` that is not F_σ.
-/

open Set Filter Topology

noncomputable section

namespace SubdiffDom

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A set-valued operator `A : E ⇉ E` is monotone. -/
def MonotoneOp (A : E → Set E) : Prop :=
  ∀ x y u v, u ∈ A x → v ∈ A y → 0 ≤ inner ℝ (u - v) (x - y)

/-- Maximal monotonicity: monotone, with no proper monotone extension (by graph inclusion). -/
def MaximalMonotone (A : E → Set E) : Prop :=
  MonotoneOp A ∧ ∀ B : E → Set E, MonotoneOp B → (∀ x, A x ⊆ B x) → ∀ x, B x = A x

def dom (A : E → Set E) : Set E := {x | (A x).Nonempty}

def ran (A : E → Set E) : Set E := {u | ∃ x, u ∈ A x}

def graph (A : E → Set E) : Set (E × E) := {p | p.2 ∈ A p.1}

/-- A set is F_σ: a countable union of closed sets. -/
def FSigma {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ k, IsClosed (F k)) ∧ s = ⋃ k, F k

/-- The graph of a maximally monotone operator is closed. -/
theorem graph_closed {A : E → Set E} (hA : MaximalMonotone A) : IsClosed (graph A) := by
  have key : graph A = {p : E × E | ∀ q ∈ graph A, 0 ≤ inner ℝ (p.2 - q.2) (p.1 - q.1)} := by
    ext p
    obtain ⟨x, w⟩ := p
    constructor
    · intro hp q hq
      exact hA.1 x q.1 w q.2 hp hq
    · intro hp
      -- extend A by the single pair (x, w)
      let B : E → Set E := fun z => A z ∪ {u | z = x ∧ u = w}
      have hB : MonotoneOp B := by
        intro a b u v hu hv
        rcases hu with hu | ⟨hax, huw⟩ <;> rcases hv with hv | ⟨hbx, hvw⟩
        · exact hA.1 _ _ _ _ hu hv
        · rw [hbx, hvw]
          have := hp (a, u) hu
          simp only at this
          rw [show u - w = -(w - u) by abel, show a - x = -(x - a) by abel, inner_neg_left,
            inner_neg_right, neg_neg]
          exact this
        · rw [hax, huw]
          exact hp (b, v) hv
        · rw [hax, huw, hbx, hvw]; simp
      have hsub : ∀ z, A z ⊆ B z := fun z => subset_union_left
      have := hA.2 B hB hsub x
      have hw : w ∈ B x := Or.inr ⟨rfl, rfl⟩
      rw [this] at hw
      exact hw
  rw [key]
  have : {p : E × E | ∀ q ∈ graph A, 0 ≤ inner ℝ (p.2 - q.2) (p.1 - q.1)} =
      ⋂ q ∈ graph A, {p : E × E | 0 ≤ inner ℝ (p.2 - q.2) (p.1 - q.1)} := by
    ext p; simp
  rw [this]
  refine isClosed_biInter fun q _ => ?_
  exact isClosed_le continuous_const
    (((continuous_snd.sub continuous_const).inner (continuous_fst.sub continuous_const)))

variable [FiniteDimensional ℝ E]

/-- Projection of a closed set along a bounded second coordinate is closed. -/
theorem proj_closed {G : Set (E × E)} (hG : IsClosed G) (k : ℝ) :
    IsClosed {x : E | ∃ u, (x, u) ∈ G ∧ ‖u‖ ≤ k} := by
  refine IsSeqClosed.isClosed ?_
  intro xs x hxs hlim
  choose us hus hnorm using hxs
  have hK : IsCompact (Metric.closedBall (0 : E) k) := isCompact_closedBall 0 k
  have hmem : ∀ n, us n ∈ Metric.closedBall (0 : E) k := by
    intro n; simpa using hnorm n
  obtain ⟨u, hu, φ, hφ, hconv⟩ := hK.tendsto_subseq hmem
  refine ⟨u, ?_, by simpa using hu⟩
  have h1 : Tendsto (fun n => (xs (φ n), us (φ n))) atTop (𝓝 (x, u)) :=
    (hlim.comp hφ.tendsto_atTop).prodMk_nhds hconv
  exact hG.mem_of_tendsto h1 (Eventually.of_forall fun n => hus (φ n))

theorem dom_fsigma_of_closed {A : E → Set E} (hA : IsClosed (graph A)) : FSigma (dom A) := by
  refine ⟨fun k => {x : E | ∃ u, (x, u) ∈ graph A ∧ ‖u‖ ≤ k}, fun k => proj_closed hA k, ?_⟩
  ext x
  simp only [dom, mem_ofPred_eq, mem_iUnion, graph]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨k, hk⟩ := exists_nat_ge ‖u‖
    exact ⟨k, u, hu, hk⟩
  · rintro ⟨k, u, hu, -⟩
    exact ⟨u, hu⟩

theorem ran_fsigma_of_closed {A : E → Set E} (hA : IsClosed (graph A)) : FSigma (ran A) := by
  have hG : IsClosed (Prod.swap ⁻¹' graph A) := hA.preimage continuous_swap
  refine ⟨fun k => {u : E | ∃ x, (u, x) ∈ Prod.swap ⁻¹' graph A ∧ ‖x‖ ≤ k},
    fun k => proj_closed hG k, ?_⟩
  ext u
  simp only [ran, mem_ofPred_eq, mem_iUnion, mem_preimage, Prod.swap_prod_mk, graph]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
    exact ⟨k, x, hx, hk⟩
  · rintro ⟨k, x, hx, -⟩
    exact ⟨x, hx⟩

theorem dom_fsigma {A : E → Set E} (hA : MaximalMonotone A) : FSigma (dom A) :=
  dom_fsigma_of_closed (graph_closed hA)

theorem ran_fsigma {A : E → Set E} (hA : MaximalMonotone A) : FSigma (ran A) :=
  ran_fsigma_of_closed (graph_closed hA)

/-- Subdifferential of `f` restricted to its effective domain `D` (`f = +∞` off `D`). -/
def subdiff (D : Set E) (f : E → ℝ) : E → Set E :=
  fun x => {u | x ∈ D ∧ ∀ y ∈ D, f x + inner ℝ u (y - x) ≤ f y}

/-- Epigraph of `f` on `D`; `f` is lower semicontinuous (as an extended-valued function
equal to `+∞` off `D`) iff this set is closed. -/
def epi (D : Set E) (f : E → ℝ) : Set (E × ℝ) := {p | p.1 ∈ D ∧ f p.1 ≤ p.2}

/-- The subdifferential of any function with closed epigraph has closed graph
(no convexity needed). -/
theorem subdiff_graph_closed {D : Set E} {f : E → ℝ} (h : IsClosed (epi D f)) :
    IsClosed (graph (subdiff D f)) := by
  refine IsSeqClosed.isClosed ?_
  intro ps p hps hlim
  have hx : Tendsto (fun k => (ps k).1) atTop (𝓝 p.1) := (continuous_fst.tendsto _).comp hlim
  have hu : Tendsto (fun k => (ps k).2) atTop (𝓝 p.2) := (continuous_snd.tendsto _).comp hlim
  -- for any y ∈ D, the points (x_k, f y - ⟪u_k, y - x_k⟫) lie in the epigraph
  have lim_in : ∀ y ∈ D, (p.1, f y - inner ℝ p.2 (y - p.1)) ∈ epi D f := by
    intro y hy
    have ht : Tendsto (fun k => ((ps k).1, f y - inner ℝ (ps k).2 (y - (ps k).1))) atTop
        (𝓝 (p.1, f y - inner ℝ p.2 (y - p.1))) :=
      hx.prodMk_nhds (tendsto_const_nhds.sub (hu.inner (tendsto_const_nhds.sub hx)))
    refine h.mem_of_tendsto ht (Eventually.of_forall fun k => ?_)
    obtain ⟨hk, hk'⟩ := hps k
    exact ⟨hk, by have := hk' y hy; linarith⟩
  have hD : p.1 ∈ D := (lim_in (ps 0).1 (hps 0).1).1
  refine ⟨hD, fun y hy => ?_⟩
  have := (lim_in y hy).2
  simp only at this
  linarith

theorem subdiff_dom_fsigma {D : Set E} {f : E → ℝ} (h : IsClosed (epi D f)) :
    FSigma (dom (subdiff D f)) := dom_fsigma_of_closed (subdiff_graph_closed h)

theorem subdiff_ran_fsigma {D : Set E} {f : E → ℝ} (h : IsClosed (epi D f)) :
    FSigma (ran (subdiff D f)) := ran_fsigma_of_closed (subdiff_graph_closed h)

end General

/-- The irrationals are not F_σ (Baire). -/
theorem irrational_not_fsigma : ¬ FSigma {a : ℝ | Irrational a} := by
  rintro ⟨F, hF, hEq⟩
  let f : ℕ ⊕ ℚ → Set ℝ := fun i => Sum.elim F (fun q : ℚ => {(q : ℝ)}) i
  have hc : ∀ i, IsClosed (f i) := by
    rintro (k | q)
    · exact hF k
    · exact isClosed_singleton
  have hU : ⋃ i, f i = univ := by
    refine eq_univ_of_forall fun a => ?_
    by_cases ha : Irrational a
    · have : a ∈ ⋃ k, F k := hEq ▸ ha
      obtain ⟨k, hk⟩ := mem_iUnion.1 this
      exact mem_iUnion.2 ⟨Sum.inl k, hk⟩
    · unfold Irrational at ha
      push_neg at ha
      obtain ⟨q, rfl⟩ := ha
      exact mem_iUnion.2 ⟨Sum.inr q, rfl⟩
  obtain ⟨i, hi⟩ := nonempty_interior_of_iUnion_of_closed hc hU
  rcases i with k | q
  · obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open isOpen_interior hi
    have h1 : (q : ℝ) ∈ ⋃ k, F k := mem_iUnion.2 ⟨k, interior_subset hq⟩
    rw [← hEq] at h1
    exact (Rat.not_irrational q) h1
  · simp [f, interior_singleton] at hi

section Example

variable {n : ℕ}

/-- The counterexample: the open epigraph of the parabola `x₁ > x₀²` together with the
points of the parabola whose first coordinate is irrational. -/
def C (hn : 2 ≤ n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (x ⟨0, by omega⟩) ^ 2 < x ⟨1, by omega⟩} ∪
    {x | x ⟨1, by omega⟩ = (x ⟨0, by omega⟩) ^ 2 ∧ Irrational (x ⟨0, by omega⟩)}

/-- The one-dimensional core of the convexity argument. -/
theorem conv_aux {a b x0 x1 y0 y1 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x0 ^ 2 < x1 ∨ (x1 = x0 ^ 2 ∧ Irrational x0))
    (hy : y0 ^ 2 < y1 ∨ (y1 = y0 ^ 2 ∧ Irrational y0)) :
    (a * x0 + b * y0) ^ 2 < a * x1 + b * y1 ∨
      (a * x1 + b * y1 = (a * x0 + b * y0) ^ 2 ∧ Irrational (a * x0 + b * y0)) := by
  have hx' : x0 ^ 2 ≤ x1 := by rcases hx with h | ⟨h, -⟩ <;> [exact h.le; exact h.ge]
  have hy' : y0 ^ 2 ≤ y1 := by rcases hy with h | ⟨h, -⟩ <;> [exact h.le; exact h.ge]
  have hb' : b = 1 - a := by linarith
  have key : a * x1 + b * y1 - (a * x0 + b * y0) ^ 2 =
      a * (x1 - x0 ^ 2) + b * (y1 - y0 ^ 2) + a * b * (x0 - y0) ^ 2 := by
    subst hb'; ring
  have t1 : 0 ≤ a * (x1 - x0 ^ 2) := mul_nonneg ha (by linarith)
  have t2 : 0 ≤ b * (y1 - y0 ^ 2) := mul_nonneg hb (by linarith)
  have t3 : 0 ≤ a * b * (x0 - y0) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  by_cases hlt : (a * x0 + b * y0) ^ 2 < a * x1 + b * y1
  · exact Or.inl hlt
  right
  have hsum : a * x1 + b * y1 - (a * x0 + b * y0) ^ 2 = 0 := by
    have := le_of_not_gt hlt; linarith
  have e1 : a * (x1 - x0 ^ 2) = 0 := by linarith
  have e2 : b * (y1 - y0 ^ 2) = 0 := by linarith
  have e3 : a * b * (x0 - y0) ^ 2 = 0 := by linarith
  refine ⟨by linarith, ?_⟩
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · -- a = 0, so b = 1 and the point is y
    have ha0' : a = 0 := ha0.symm
    subst ha0'
    have hb1 : b = 1 := by linarith
    subst hb1
    simp only [zero_mul, one_mul, zero_add] at e2 ⊢
    rcases hy with h | ⟨_, h⟩
    · exfalso; linarith
    · exact h
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · have hb0' : b = 0 := hb0.symm
    subst hb0'
    have ha1 : a = 1 := by linarith
    subst ha1
    simp only [zero_mul, one_mul, add_zero] at e1 ⊢
    rcases hx with h | ⟨_, h⟩
    · exfalso; linarith
    · exact h
  have hxy : x0 = y0 := by
    have : (x0 - y0) ^ 2 = 0 := by
      rcases mul_eq_zero.1 e3 with h | h
      · exfalso; exact (mul_pos hapos hbpos).ne' h
      · exact h
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this; linarith
  have hx1 : x1 = x0 ^ 2 := by
    rcases mul_eq_zero.1 e1 with h | h
    · exact absurd h hapos.ne'
    · linarith
  have hz : a * x0 + b * y0 = x0 := by rw [← hxy, hb']; ring
  rw [hz]
  rcases hx with h | ⟨_, h⟩
  · exfalso; linarith
  · exact h

theorem C_convex (hn : 2 ≤ n) : Convex ℝ (C hn) := by
  intro x hx y hy a b ha hb hab
  have hz0 : (a • x + b • y) ⟨0, by omega⟩ = a * x ⟨0, by omega⟩ + b * y ⟨0, by omega⟩ := by simp
  have hz1 : (a • x + b • y) ⟨1, by omega⟩ = a * x ⟨1, by omega⟩ + b * y ⟨1, by omega⟩ := by simp
  have h := conv_aux ha hb hab hx hy
  show (a • x + b • y) ∈ C hn
  unfold C
  simp only [mem_union, mem_ofPred_eq, hz0, hz1]
  exact h

/-- The parabola map `a ↦ (a, a², 0, …, 0)`. -/
def φ (hn : 2 ≤ n) (a : ℝ) : EuclideanSpace ℝ (Fin n) :=
  a • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) +
    a ^ 2 • EuclideanSpace.single (⟨1, by omega⟩ : Fin n) (1 : ℝ)

theorem φ_continuous (hn : 2 ≤ n) : Continuous (φ hn) := by
  unfold φ; fun_prop

theorem φ_preimage (hn : 2 ≤ n) : φ hn ⁻¹' C hn = {a : ℝ | Irrational a} := by
  ext a
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have e0 : φ hn a ⟨0, by omega⟩ = a := by
    simp [φ, PiLp.single_apply, h01]
  have e1 : φ hn a ⟨1, by omega⟩ = a ^ 2 := by
    simp [φ, PiLp.single_apply, h01.symm]
  simp only [mem_preimage, C, mem_union, mem_ofPred_eq, e0, e1, lt_irrefl, false_or, true_and]

theorem C_not_fsigma (hn : 2 ≤ n) : ¬ FSigma (C hn) := by
  rintro ⟨F, hF, hEq⟩
  apply irrational_not_fsigma
  refine ⟨fun k => φ hn ⁻¹' F k, fun k => (hF k).preimage (φ_continuous hn), ?_⟩
  rw [← φ_preimage hn, hEq, preimage_iUnion]

end Example

/-- **Main theorem.** For every `n ≥ 2` there is a convex set in `ℝⁿ` that is neither the
domain nor the range of any maximally monotone operator. -/
theorem main (n : ℕ) (hn : 2 ≤ n) :
    ∃ S : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ S ∧
      ∀ A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)),
        MaximalMonotone A → dom A ≠ S ∧ ran A ≠ S := by
  refine ⟨C hn, C_convex hn, fun A hA => ⟨?_, ?_⟩⟩
  · intro h; exact C_not_fsigma hn (h ▸ dom_fsigma hA)
  · intro h; exact C_not_fsigma hn (h ▸ ran_fsigma hA)

end SubdiffDom

namespace SubdiffDom

/-- **Corollary for subdifferentials.** The same convex set is neither the domain nor the
range of `∂f` for any `f : ℝⁿ → (-∞, +∞]` with closed epigraph (in particular any proper
lsc convex `f`). -/
theorem main_subdiff (n : ℕ) (hn : 2 ≤ n) :
    ∃ S : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ S ∧
      ∀ (D : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
        IsClosed (epi D f) → dom (subdiff D f) ≠ S ∧ ran (subdiff D f) ≠ S := by
  refine ⟨C hn, C_convex hn, fun D f h => ⟨?_, ?_⟩⟩
  · intro e; exact C_not_fsigma hn (e ▸ subdiff_dom_fsigma h)
  · intro e; exact C_not_fsigma hn (e ▸ subdiff_ran_fsigma h)

end SubdiffDom


namespace SubdiffDom

section Ball

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every convex function on a convex set has a subgradient at interior points. -/
theorem subgrad_interior {D : Set E} {f : E → ℝ} (hf : ConvexOn ℝ D f) {x : E}
    (hx : x ∈ interior D) : ∃ u : E, ∀ y ∈ D, f x + inner ℝ u (y - x) ≤ f y := by
  set U := interior D
  have hUo : IsOpen U := isOpen_interior
  have hUc : Convex ℝ U := hf.1.interior
  have hfU : ConvexOn ℝ U f := hf.subset interior_subset hUc
  have hcont : ContinuousOn f U := hf.continuousOn_interior
  set s : Set (E × ℝ) := {p | p.1 ∈ U ∧ f p.1 < p.2}
  have hso : IsOpen s := by
    have h1 : ContinuousOn (fun p : E × ℝ => p.2 - f p.1) (Prod.fst ⁻¹' U) :=
      continuous_snd.continuousOn.sub (hcont.comp continuous_fst.continuousOn (fun p hp => hp))
    have := h1.isOpen_inter_preimage (hUo.preimage continuous_fst) (isOpen_Ioi (a := (0 : ℝ)))
    convert this using 1
    ext p; simp [s, sub_pos]
  have hsc : Convex ℝ s := by
    intro p hp q hq a b ha hb hab
    refine ⟨hUc hp.1 hq.1 ha hb hab, ?_⟩
    have h1 := hfU.2 hp.1 hq.1 ha hb hab
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h1 ⊢
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · subst ha0
      have : b = 1 := by linarith
      subst this
      nlinarith [hq.2]
    · nlinarith [hp.2, hq.2, mul_lt_mul_of_pos_left hp.2 hapos, mul_le_mul_of_nonneg_left hq.2.le hb]
  have hxs : (x, f x) ∉ s := fun h => lt_irrefl _ h.2
  obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_point_open hsc hso hxs
  set φ : E →L[ℝ] ℝ := ℓ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  set c : ℝ := ℓ (0, 1)
  have hdec : ∀ y t, ℓ (y, t) = φ y + t * c := by
    intro y t
    have : ((y, t) : E × ℝ) = (y, 0) + t • ((0 : E), (1 : ℝ)) := by ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
    simp [φ, c]
  have hc : 0 < c := by
    have := hℓ (x, f x + 1) ⟨hx, by linarith⟩
    rw [hdec, hdec] at this; nlinarith
  -- inequality on U
  have onU : ∀ y ∈ U, φ x + f x * c ≤ φ y + f y * c := by
    intro y hy
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have := hℓ (y, f y + ε / c) ⟨hy, by linarith [div_pos hε hc]⟩
    rw [hdec, hdec] at this
    have e : (f y + ε / c) * c = f y * c + ε := by field_simp
    linarith
  set ψ : StrongDual ℝ E := -(1 / c) • φ
  refine ⟨(InnerProductSpace.toDual ℝ E).symm ψ, fun y hy => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  have hψ : ∀ v, ψ v = -(1 / c) * φ v := fun v => by simp [ψ]
  -- midpoint z between x and y lies in U
  set z : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hz : z ∈ U := hf.1.combo_interior_closure_mem_interior hx (subset_closure hy)
    (by norm_num) (by norm_num) (by norm_num)
  have h1 := onU z hz
  have h2 : f z ≤ (1 / 2) * f x + (1 / 2) * f y :=
    hf.2 (interior_subset hx) hy (by norm_num) (by norm_num) (by norm_num)
  have hzx : φ z = (1 / 2) * φ x + (1 / 2) * φ y := by simp [z]
  rw [hψ, map_sub]
  rw [hzx] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  have key : f x * c - (φ y - φ x) ≤ f y * c := by nlinarith
  rw [← sub_nonneg]
  have e : f y - (f x + -(1 / c) * (φ y - φ x)) = (f y * c - (f x * c - (φ y - φ x))) / c := by
    field_simp; ring
  rw [e]
  exact div_nonneg (by linarith) hc.le


/-- Support function of `K`, a set of unit vectors (`0` when `K` is empty). -/
noncomputable def supp (K : Set E) (y : E) : ℝ := ⨆ z : K, inner ℝ y (z : E)

variable {K : Set E}

theorem norm_of_mem (hK : K ⊆ Metric.sphere 0 1) {z : E} (hz : z ∈ K) : ‖z‖ = 1 := by
  simpa using hK hz

theorem supp_bdd (hK : K ⊆ Metric.sphere 0 1) (y : E) :
    BddAbove (range fun z : K => inner ℝ y (z : E)) := by
  refine ⟨‖y‖, ?_⟩
  rintro _ ⟨z, rfl⟩
  have := real_inner_le_norm y (z : E)
  rw [norm_of_mem hK z.2, mul_one] at this
  exact this

theorem supp_le_norm (hK : K ⊆ Metric.sphere 0 1) (y : E) : supp K y ≤ ‖y‖ := by
  rcases isEmpty_or_nonempty K with h | h
  · simp [supp, Real.iSup_of_isEmpty]
  · refine ciSup_le fun z => ?_
    have := real_inner_le_norm y (z : E)
    rw [norm_of_mem hK z.2, mul_one] at this
    exact this

theorem le_supp (hK : K ⊆ Metric.sphere 0 1) (y : E) {z : E} (hz : z ∈ K) :
    inner ℝ y z ≤ supp K y :=
  le_ciSup (f := fun z : K => inner ℝ y (z : E)) (supp_bdd hK y) ⟨z, hz⟩

theorem supp_self (hK : K ⊆ Metric.sphere 0 1) {z : E} (hz : z ∈ K) : supp K z = 1 := by
  apply le_antisymm
  · exact (supp_le_norm hK z).trans (norm_of_mem hK hz).le
  · have := le_supp hK z hz
    rwa [real_inner_self_eq_norm_sq, norm_of_mem hK hz, one_pow] at this

theorem supp_le_add (hK : K ⊆ Metric.sphere 0 1) (y y' : E) :
    supp K y ≤ supp K y' + dist y y' := by
  rcases isEmpty_or_nonempty K with h | h
  · simp [supp, Real.iSup_of_isEmpty]
  · refine ciSup_le fun z => ?_
    have h1 := le_supp hK y' z.2
    have h2 := real_inner_le_norm (y - y') (z : E)
    rw [norm_of_mem hK z.2, mul_one, inner_sub_left] at h2
    rw [dist_eq_norm]
    linarith

theorem supp_continuous (hK : K ⊆ Metric.sphere 0 1) : Continuous (supp K) :=
  (LipschitzWith.of_le_add (supp_le_add hK)).continuous

theorem supp_combo (hK : K ⊆ Metric.sphere 0 1) (y y' : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    supp K (a • y + b • y') ≤ a * supp K y + b * supp K y' := by
  rcases isEmpty_or_nonempty K with h | h
  · simp [supp, Real.iSup_of_isEmpty]
  · refine ciSup_le fun z => ?_
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 := le_supp hK y z.2
    have h2 := le_supp hK y' z.2
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

theorem supp_smul (hK : K ⊆ Metric.sphere 0 1) (y : E) {r : ℝ} (hr : 0 ≤ r) :
    supp K (r • y) = r * supp K y := by
  rcases isEmpty_or_nonempty K with h | h
  · simp [supp, Real.iSup_of_isEmpty]
  · simp only [supp, real_inner_smul_left]
    rw [Real.mul_iSup_of_nonneg hr]

theorem supp_lt_one (hKc : IsClosed K) (hK : K ⊆ Metric.sphere 0 1) {x : E} (hx : ‖x‖ = 1)
    (hxK : x ∉ K) : supp K x < 1 := by
  rcases isEmpty_or_nonempty K with h | h
  · simp [supp, Real.iSup_of_isEmpty]
  · have hcpt : IsCompact K := (isCompact_closedBall (0 : E) 1).of_isClosed_subset hKc
      (hK.trans Metric.sphere_subset_closedBall)
    obtain ⟨z0, hz0, hmax⟩ := hcpt.exists_isMaxOn (Set.nonempty_coe_sort.1 h)
      (f := fun z : E => inner ℝ x z) (continuous_const.inner continuous_id).continuousOn
    have hle : supp K x ≤ inner ℝ x z0 := ciSup_le fun z => by simpa using hmax z.2
    have hne : x - z0 ≠ 0 := sub_ne_zero.2 fun e => hxK (e ▸ hz0)
    have hpos : 0 < ‖x - z0‖ ^ 2 := by positivity
    rw [norm_sub_sq_real, hx, norm_of_mem hK hz0] at hpos
    linarith

/-- The steep base function `g y = -√(1 - ‖y‖²)`. -/
noncomputable def gfun (y : E) : ℝ := -Real.sqrt (1 - ‖y‖ ^ 2)

theorem gfun_continuous : Continuous (gfun : E → ℝ) := by
  unfold gfun; fun_prop

theorem gfun_convex : ConvexOn ℝ (Metric.closedBall (0 : E) 1) gfun := by
  refine ⟨convex_closedBall 0 1, fun y hy y' hy' a b ha hb hab => ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right] at hy hy'
  simp only [gfun, smul_eq_mul]
  have hp : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hq : 0 ≤ 1 - ‖y'‖ ^ 2 := by nlinarith [norm_nonneg y']
  have hc := Real.strictConcaveOn_sqrt.concaveOn.2 (Set.mem_Ici.2 hp) (Set.mem_Ici.2 hq) ha hb hab
  simp only [smul_eq_mul] at hc
  have hn : ‖a • y + b • y'‖ ≤ a * ‖y‖ + b * ‖y'‖ := by
    calc ‖a • y + b • y'‖ ≤ ‖a • y‖ + ‖b • y'‖ := norm_add_le _ _
      _ = a * ‖y‖ + b * ‖y'‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hn2 : ‖a • y + b • y'‖ ^ 2 ≤ a * ‖y‖ ^ 2 + b * ‖y'‖ ^ 2 := by
    have h0 : 0 ≤ ‖a • y + b • y'‖ := norm_nonneg _
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg ha hb, sq_nonneg (‖y‖ - ‖y'‖), norm_nonneg y, norm_nonneg y']
  have hmono : Real.sqrt (a * (1 - ‖y‖ ^ 2) + b * (1 - ‖y'‖ ^ 2)) ≤
      Real.sqrt (1 - ‖a • y + b • y'‖ ^ 2) := by
    apply Real.sqrt_le_sqrt
    have : a * (1 - ‖y‖ ^ 2) + b * (1 - ‖y'‖ ^ 2) = 1 - (a * ‖y‖ ^ 2 + b * ‖y'‖ ^ 2) := by
      have hb' : b = 1 - a := by linarith
      subst hb'; ring
    rw [this]; linarith
  linarith

variable (Ks : ℕ → Set E)

/-- The pieces `ψ_j = (j+1)(σ_{K_j} - 1)`. -/
noncomputable def psi (j : ℕ) (y : E) : ℝ := ((j : ℝ) + 1) * (supp (Ks j) y - 1)

/-- The supremum of the pieces. -/
noncomputable def psup (y : E) : ℝ := ⨆ j, psi Ks j y

/-- The function realising `dom ∂F = ball ∪ ⋃ K_j`. -/
noncomputable def Fball : E → ℝ := gfun ⊔ psup Ks

variable {Ks}

theorem psi_nonpos (hK : ∀ j, Ks j ⊆ Metric.sphere 0 1) {y : E} (hy : ‖y‖ ≤ 1) (j : ℕ) :
    psi Ks j y ≤ 0 := by
  have := supp_le_norm (hK j) y
  unfold psi
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

theorem psi_bdd (hK : ∀ j, Ks j ⊆ Metric.sphere 0 1) {y : E} (hy : ‖y‖ ≤ 1) :
    BddAbove (range fun j => psi Ks j y) :=
  ⟨0, by rintro _ ⟨j, rfl⟩; exact psi_nonpos hK hy j⟩

theorem psup_nonpos (hK : ∀ j, Ks j ⊆ Metric.sphere 0 1) {y : E} (hy : ‖y‖ ≤ 1) :
    psup Ks y ≤ 0 := ciSup_le fun j => psi_nonpos hK hy j

theorem psi_le_psup (hK : ∀ j, Ks j ⊆ Metric.sphere 0 1) {y : E} (hy : ‖y‖ ≤ 1) (j : ℕ) :
    psi Ks j y ≤ psup Ks y := le_ciSup (psi_bdd hK hy) j

theorem psup_convex (hK : ∀ j, Ks j ⊆ Metric.sphere 0 1) :
    ConvexOn ℝ (Metric.closedBall (0 : E) 1) (psup Ks) := by
  refine ⟨convex_closedBall 0 1, fun y hy y' hy' a b ha hb hab => ?_⟩
  have hy1 : ‖y‖ ≤ 1 := by simpa using hy
  have hy1' : ‖y'‖ ≤ 1 := by simpa using hy'
  simp only [smul_eq_mul]
  refine ciSup_le fun j => ?_
  have h1 := supp_combo (hK j) y y' ha hb
  have h2 := psi_le_psup hK hy1 j
  have h3 := psi_le_psup hK hy1' j
  unfold psi at h2 h3 ⊢
  have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_le_mul_of_nonneg_left h1 hj, mul_le_mul_of_nonneg_left h2 ha,
    mul_le_mul_of_nonneg_left h3 hb]

theorem Fball_convex (hK : ∀ j, Ks j ⊆ Metric.sphere 0 1) :
    ConvexOn ℝ (Metric.closedBall (0 : E) 1) (Fball Ks) :=
  gfun_convex.sup (psup_convex hK)

theorem Fball_epi_closed (hK : ∀ j, Ks j ⊆ Metric.sphere 0 1) :
    IsClosed (epi (Metric.closedBall (0 : E) 1) (Fball Ks)) := by
  have e : epi (Metric.closedBall (0 : E) 1) (Fball Ks) =
      (Prod.fst ⁻¹' Metric.closedBall (0 : E) 1) ∩ {p : E × ℝ | gfun p.1 ≤ p.2} ∩
        ⋂ j, {p : E × ℝ | psi Ks j p.1 ≤ p.2} := by
    ext ⟨y, t⟩
    simp only [epi, Fball, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, Pi.sup_apply,
      sup_le_iff]
    constructor
    · rintro ⟨hy, hg, hs⟩
      have hy1 : ‖y‖ ≤ 1 := by simpa using hy
      exact ⟨⟨hy, hg⟩, fun j => (psi_le_psup hK hy1 j).trans hs⟩
    · rintro ⟨⟨hy, hg⟩, hs⟩
      exact ⟨hy, hg, ciSup_le hs⟩
  rw [e]
  refine ((Metric.isClosed_closedBall.preimage continuous_fst).inter
    (isClosed_le (gfun_continuous.comp continuous_fst) continuous_snd)).inter
    (isClosed_iInter fun j => isClosed_le ?_ continuous_snd)
  exact (continuous_const.mul ((supp_continuous (hK j)).sub continuous_const)).comp continuous_fst

theorem Fball_sphere (hK : ∀ j, Ks j ⊆ Metric.sphere 0 1) {x : E} (hx : ‖x‖ = 1) :
    Fball Ks x = 0 := by
  simp only [Fball, Pi.sup_apply, gfun, hx]
  have := psup_nonpos hK hx.le
  simp only [one_pow, sub_self, Real.sqrt_zero, neg_zero]
  exact sup_eq_left.2 this


theorem sub_at_K (hK : ∀ j, Ks j ⊆ Metric.sphere 0 1) {J : ℕ} {x : E} (hx : x ∈ Ks J) :
    ∃ u : E, ∀ y ∈ Metric.closedBall (0 : E) 1, Fball Ks x + inner ℝ u (y - x) ≤ Fball Ks y := by
  have hx1 : ‖x‖ = 1 := norm_of_mem (hK J) hx
  refine ⟨((J : ℝ) + 1) • x, fun y hy => ?_⟩
  have hy1 : ‖y‖ ≤ 1 := by simpa using hy
  rw [Fball_sphere hK hx1, zero_add, real_inner_smul_left, inner_sub_right,
    real_inner_self_eq_norm_sq, hx1, one_pow, real_inner_comm]
  have h1 := le_supp (hK J) y hx
  have h2 := psi_le_psup hK hy1 J
  have h3 : psup Ks y ≤ Fball Ks y := le_sup_right
  unfold psi at h2
  have hj : (0 : ℝ) ≤ (J : ℝ) + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hj]

theorem no_sub (hKc : ∀ j, IsClosed (Ks j)) (hK : ∀ j, Ks j ⊆ Metric.sphere 0 1) {x : E}
    (hx : ‖x‖ = 1) (hxS : ∀ j, x ∉ Ks j) :
    ¬ ∃ u : E, ∀ y ∈ Metric.closedBall (0 : E) 1, Fball Ks x + inner ℝ u (y - x) ≤ Fball Ks y := by
  rintro ⟨u, hu⟩
  set M := inner ℝ u x
  set B : ℝ := |M| + 1
  have hB1 : 1 ≤ B := by simp [B]
  have hBM : M < B := by have := le_abs_self M; simp only [B]; linarith
  set N : ℕ := ⌈B⌉₊
  have hNB : B ≤ (N : ℝ) := Nat.le_ceil B
  set σ : ℕ → ℝ := fun j => supp (Ks j) x
  have hσ : ∀ j, σ j < 1 := fun j => supp_lt_one (hKc j) (hK j) hx (hxS j)
  set δ : ℕ → ℝ := fun j => min 1 (1 - σ j)
  have hδ : ∀ j, 0 < δ j := fun j => lt_min one_pos (by linarith [hσ j])
  -- choose t
  have hlin : Tendsto (fun t : ℝ => t * B) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t * B) (𝓝 0) (𝓝 (0 * B)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hsq : Tendsto (fun t : ℝ => Real.sqrt t * B) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => Real.sqrt t * B) (𝓝 0) (𝓝 (Real.sqrt 0 * B)) :=
      (Real.continuous_sqrt.mul continuous_const).tendsto 0
    rw [Real.sqrt_zero, zero_mul] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j ∈ {j : ℕ | j < N}, t * B < δ j :=
    (Filter.eventually_all_finite (Set.finite_lt_nat N)).2 fun j _ =>
      hlin.eventually (Iio_mem_nhds (hδ j))
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.sqrt t * B < 1 := hsq.eventually (Iio_mem_nhds one_pos)
  have hev3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0) |>.eventually (Iio_mem_nhds one_pos)
  have hev4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, h1, h2, h3, h4⟩ := (hev1.and (hev2.and (hev3.and hev4))).exists
  set y : E := (1 - t) • x
  have hny : ‖y‖ = 1 - t := by
    simp only [y, norm_smul, hx, mul_one, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)]
  have hy : y ∈ Metric.closedBall (0 : E) 1 := by simp [hny]; linarith
  have hy1 : ‖y‖ ≤ 1 := by rw [hny]; linarith
  have key := hu y hy
  rw [Fball_sphere hK hx, zero_add] at key
  have hin : inner ℝ u (y - x) = -t * M := by
    simp only [y, inner_sub_right, real_inner_smul_right, M]; ring
  rw [hin] at key
  -- bound on gfun
  have hg : gfun y ≤ -(t * B) := by
    have hst : t ≤ 1 - ‖y‖ ^ 2 := by rw [hny]; nlinarith
    have hs1 : Real.sqrt t ≤ Real.sqrt (1 - ‖y‖ ^ 2) := Real.sqrt_le_sqrt hst
    have hs2 : t * B ≤ Real.sqrt t := by
      have e : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt h4.le).symm
      have hs0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      calc t * B = Real.sqrt t * (Real.sqrt t * B) := by rw [← mul_assoc, ← e]
        _ ≤ Real.sqrt t * 1 := mul_le_mul_of_nonneg_left h2.le hs0
        _ = Real.sqrt t := mul_one _
    simp only [gfun]; linarith
  -- bound on the pieces
  have hp : psup Ks y ≤ -(t * B) := by
    refine ciSup_le fun j => ?_
    have hs : supp (Ks j) y = (1 - t) * σ j := supp_smul (hK j) x (by linarith)
    unfold psi
    rw [hs]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    by_cases hjN : j < N
    · have hb : (1 - t) * σ j - 1 ≤ -δ j := by
        simp only [δ]
        rcases le_or_gt 0 (σ j) with hs0 | hs0
        · have : (1 - t) * σ j ≤ σ j := by nlinarith
          have : min 1 (1 - σ j) ≤ 1 - σ j := min_le_right _ _
          linarith
        · have : (1 - t) * σ j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hs0.le
          have : min 1 (1 - σ j) ≤ 1 := min_le_left _ _
          linarith
      have hδt := h1 j hjN
      have : ((j : ℝ) + 1) * ((1 - t) * σ j - 1) ≤ ((j : ℝ) + 1) * (-δ j) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      nlinarith [hδ j]
    · have hjN' : (N : ℝ) ≤ j := by exact_mod_cast not_lt.1 hjN
      have hb : (1 - t) * σ j - 1 ≤ -t := by nlinarith [hσ j]
      have : ((j : ℝ) + 1) * ((1 - t) * σ j - 1) ≤ ((j : ℝ) + 1) * (-t) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      nlinarith
  have hF : Fball Ks y ≤ -(t * B) := by
    simp only [Fball, Pi.sup_apply]; exact sup_le hg hp
  nlinarith

/-- **Theorem 3.** For `S` a subset of the unit sphere of a finite-dimensional real inner
product space, `ball ∪ S` is the domain of the subdifferential of some convex function with
closed epigraph and effective domain the closed ball if and only if `S` is F_σ. -/
theorem ball_characterization (S : Set E) (hS : S ⊆ Metric.sphere 0 1) :
    FSigma S ↔ ∃ f : E → ℝ, ConvexOn ℝ (Metric.closedBall (0 : E) 1) f ∧
      IsClosed (epi (Metric.closedBall (0 : E) 1) f) ∧
      dom (subdiff (Metric.closedBall (0 : E) 1) f) = Metric.ball 0 1 ∪ S := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    have hK : ∀ j, F j ⊆ Metric.sphere 0 1 := fun j => (subset_iUnion F j).trans hS
    refine ⟨Fball F, Fball_convex hK, Fball_epi_closed hK, ?_⟩
    ext x
    simp only [dom, subdiff, mem_ofPred_eq, mem_union, mem_iUnion]
    constructor
    · rintro ⟨u, hxD, hu⟩
      have hx1 : ‖x‖ ≤ 1 := by simpa using hxD
      rcases lt_or_eq_of_le hx1 with hlt | heq
      · left; simpa using hlt
      · right
        by_contra hno
        push Not at hno
        exact no_sub hF hK heq hno ⟨u, hu⟩
    · rintro (hb | ⟨J, hJ⟩)
      · have hint : x ∈ interior (Metric.closedBall (0 : E) 1) := by
          rw [interior_closedBall _ one_ne_zero]; exact hb
        obtain ⟨u, hu⟩ := subgrad_interior (Fball_convex hK) hint
        exact ⟨u, interior_subset hint, hu⟩
      · obtain ⟨u, hu⟩ := sub_at_K hK hJ
        have hx1 : ‖x‖ = 1 := norm_of_mem (hK J) hJ
        exact ⟨u, by simp [hx1], hu⟩
  · rintro ⟨f, -, hepi, hdom⟩
    obtain ⟨F, hF, hEq⟩ := subdiff_dom_fsigma hepi
    refine ⟨fun k => F k ∩ Metric.sphere 0 1, fun k => (hF k).inter Metric.isClosed_sphere, ?_⟩
    rw [← iUnion_inter, ← hEq, hdom]
    ext x
    simp only [mem_inter_iff, mem_union, Metric.mem_ball, Metric.mem_sphere, dist_zero_right]
    constructor
    · intro hx
      have := hS hx
      simp only [Metric.mem_sphere, dist_zero_right] at this
      exact ⟨Or.inr hx, this⟩
    · rintro ⟨hb | hx, h1⟩
      · linarith
      · exact hx

end Ball

end SubdiffDom

#print axioms SubdiffDom.main
#print axioms SubdiffDom.main_subdiff
#print axioms SubdiffDom.ball_characterization
