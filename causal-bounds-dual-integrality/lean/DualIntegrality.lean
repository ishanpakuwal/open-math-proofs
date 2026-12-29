/-
AI-assisted proof (Claude).

Shridharan and Iyengar, "Scalable Computation of Causal Bounds" (ICML 2022, Conjecture 4.1;
JMLR 24 (2023), Conjecture 13, "Dual Integrality"):
the dual linear programs (29) and (30) have optimal solutions with values in {-1, 0, 1}.

This file states the conjecture for every causal graph of the paper's class (binary variables)
and disproves both halves, with one graph on five variables.
-/
import Mathlib

open Finset

namespace DualIntegrality

/-- A partitioned causal graph on binary variables `0, …, n-1` (Assumption 1).
`A` is the set of context variables, its complement is `B`; all variables of `B` may share
one unobserved confounder. -/
structure CausalGraph where
  n : ℕ
  A : Finset (Fin n)
  pa : Fin n → Finset (Fin n)
  topo : ∀ j, ∀ i ∈ pa j, i < j
  A_first : ∀ i ∈ A, ∀ j ∉ A, i < j
  A_noParents : ∀ i ∈ A, pa i = ∅
  A_isParent : ∀ i ∈ A, ∃ j ∉ A, i ∈ pa j

/-- Values of all variables: the pair `(v_A, v_B)`. -/
abbrev State (G : CausalGraph) := Fin G.n → Bool

/-- Response functions `r`: each variable gets a function of its parents
(only those of the variables in `B` are ever used). -/
abbrev Resp (G : CausalGraph) := (j : Fin G.n) → (({i // i ∈ G.pa j} → Bool) → Bool)

/-- `v_B = F_B(v_A, r)`. -/
def Solves (G : CausalGraph) (r : Resp G) (v : State G) : Prop :=
  ∀ j ∉ G.A, v j = r j (fun i => v i)

/-- `i` has a directed path to `O` after the arcs into `I` are removed (Definition 2). -/
def Critical (G : CausalGraph) (I O : Finset (Fin G.n)) (i : Fin G.n) : Prop :=
  ∃ o ∈ O, Relation.ReflTransGen (fun a b => b ∉ I ∧ a ∈ G.pa b) i o

/-- A valid query `P(V_O(V_I = q_I) = q_O | V_A = q_A)` (Assumption 3).
Only the values of `q` on `A ∪ I ∪ O` matter. -/
structure Query (G : CausalGraph) where
  I : Finset (Fin G.n)
  O : Finset (Fin G.n)
  q : State G
  I_sub : ∀ i ∈ I, i ∉ G.A
  O_sub : ∀ i ∈ O, i ∉ G.A
  disj : Disjoint I O
  crit : ∀ i ∈ I, Critical G I O i

/-- `r ∈ R_Q`: under `r`, the intervention `V_I = q_I` with context `q_A` gives `V_O = q_O`. -/
def InRQ (G : CausalGraph) (Q : Query G) (r : Resp G) : Prop :=
  ∃ v : State G, (∀ i ∈ G.A, v i = Q.q i) ∧ (∀ i ∈ Q.I, v i = Q.q i) ∧
    (∀ j ∉ G.A, j ∉ Q.I → v j = r j (fun i => v i)) ∧ ∀ i ∈ Q.O, v i = Q.q i

/-- Values of the context variables. -/
abbrev Ctx (G : CausalGraph) := {i // i ∈ G.A} → Bool

/-- A hyperarc `h : V_A → V_B`, written as `v_A ↦ (v_A, h(v_A))`. -/
def IsHyperarc (G : CausalGraph) (h : Ctx G → State G) : Prop :=
  ∀ z, ∀ i : {i // i ∈ G.A}, h z i = z i

/-- `r ∈ R_h`. -/
def InRh (G : CausalGraph) (h : Ctx G → State G) (r : Resp G) : Prop :=
  ∀ z, Solves G r (h z)

/-- Valid hyperarcs, the set `H` (Definition 4). -/
def Valid (G : CausalGraph) (h : Ctx G → State G) : Prop :=
  IsHyperarc G h ∧ ∃ r, InRh G h r

open Classical in
/-- `c^L_h = 1{R_h ⊆ R_Q}`. -/
noncomputable def cL (G : CausalGraph) (Q : Query G) (h : Ctx G → State G) : ℝ :=
  if ∀ r, InRh G h r → InRQ G Q r then 1 else 0

open Classical in
/-- `c^U_h = 1{R_h ∩ R_Q ≠ ∅}`. -/
noncomputable def cU (G : CausalGraph) (Q : Query G) (h : Ctx G → State G) : ℝ :=
  if ∃ r, InRh G h r ∧ InRQ G Q r then 1 else 0

open Classical in
/-- `p_{v_B . v_A}` for the model that draws `r` with probability `P r`. -/
noncomputable def condProb (G : CausalGraph) (P : Resp G → ℝ) (v : State G) : ℝ :=
  ∑ r, P r * if Solves G r v then 1 else 0

/-- `P` is a probability distribution. -/
def IsDist {α : Type*} [Fintype α] (P : α → ℝ) : Prop := (∀ r, 0 ≤ P r) ∧ ∑ r, P r = 1

/-- Objective of both dual programs. -/
noncomputable def obj (G : CausalGraph) (p : State G → ℝ) (l : State G → ℝ) : ℝ := ∑ v, p v * l v

/-- Feasibility in the dual (29) of the lower bound program. -/
def FeasL (G : CausalGraph) (Q : Query G) (l : State G → ℝ) : Prop :=
  ∀ h, Valid G h → ∑ z, l (h z) ≤ cL G Q h

/-- Feasibility in the dual (30) of the upper bound program. -/
def FeasU (G : CausalGraph) (Q : Query G) (l : State G → ℝ) : Prop :=
  ∀ h, Valid G h → cU G Q h ≤ ∑ z, l (h z)

def OptL (G : CausalGraph) (Q : Query G) (p l : State G → ℝ) : Prop :=
  FeasL G Q l ∧ ∀ m, FeasL G Q m → obj G p m ≤ obj G p l

def OptU (G : CausalGraph) (Q : Query G) (p l : State G → ℝ) : Prop :=
  FeasU G Q l ∧ ∀ m, FeasU G Q m → obj G p l ≤ obj G p m

/-- Conjecture 13 for the lower bound dual (29). -/
def ConjectureL : Prop :=
  ∀ (G : CausalGraph) (Q : Query G) (P : Resp G → ℝ), IsDist P →
    ∃ l, OptL G Q (condProb G P) l ∧ ∀ v, l v = -1 ∨ l v = 0 ∨ l v = 1

/-- Conjecture 13 for the upper bound dual (30). -/
def ConjectureU : Prop :=
  ∀ (G : CausalGraph) (Q : Query G) (P : Resp G → ℝ), IsDist P →
    ∃ l, OptU G Q (condProb G P) l ∧ ∀ v, l v = -1 ∨ l v = 0 ∨ l v = 1

/-! ### The graph: `Z₁ → X → Y → W`, `Z₀ → Y` (variables `0 = Z₀, 1 = Z₁, 2 = X, 3 = Y, 4 = W`) -/

@[reducible] def G₀ : CausalGraph where
  n := 5
  A := {0, 1}
  pa := ![∅, ∅, {1}, {0, 2}, {3}]
  topo := by decide
  A_first := by decide
  A_noParents := by decide
  A_isParent := by decide

theorem mA0 : (0 : Fin 5) ∈ G₀.A := by decide
theorem mA1 : (1 : Fin 5) ∈ G₀.A := by decide
theorem nA2 : (2 : Fin 5) ∉ G₀.A := by decide
theorem nA3 : (3 : Fin 5) ∉ G₀.A := by decide
theorem nA4 : (4 : Fin 5) ∉ G₀.A := by decide
theorem p12 : (1 : Fin 5) ∈ G₀.pa (2 : Fin 5) := by decide
theorem p03 : (0 : Fin 5) ∈ G₀.pa (3 : Fin 5) := by decide
theorem p23 : (2 : Fin 5) ∈ G₀.pa (3 : Fin 5) := by decide
theorem p34 : (3 : Fin 5) ∈ G₀.pa (4 : Fin 5) := by decide
theorem eA : ∀ i : Fin 5, i ∈ G₀.A → i = 0 ∨ i = 1 := by decide
theorem e2' : ∀ i : Fin 5, i ∈ G₀.pa (2 : Fin 5) → i = 1 := by decide
theorem e3' : ∀ i : Fin 5, i ∈ G₀.pa (3 : Fin 5) → i = 0 ∨ i = 2 := by decide
theorem e4' : ∀ i : Fin 5, i ∈ G₀.pa (4 : Fin 5) → i = 3 := by decide

/-- The query `P(Y(X = 0) = y | Z₀ = 1, Z₁ = 1)`. -/
@[reducible] def Q₀ (y : Bool) : Query G₀ where
  I := {(2 : Fin 5)}
  O := {(3 : Fin 5)}
  q := ![true, true, false, y, false]
  I_sub := by decide
  O_sub := by decide
  disj := by decide
  crit := by
    intro i hi
    have hi' : i = (2 : Fin 5) := Finset.mem_singleton.1 hi
    subst hi'
    refine ⟨(3 : Fin 5), by decide, Relation.ReflTransGen.single ⟨by decide, by decide⟩⟩

/-- A state from its five values. -/
def st (a b x y w : Bool) : State G₀ := (![a, b, x, y, w] : Fin 5 → Bool)

/-- Response functions from ordinary Boolean functions. -/
def mk (fx : Bool → Bool) (fy : Bool → Bool → Bool) (fw : Bool → Bool) : Resp G₀ :=
  fun j => match j with
  | ⟨0, _⟩ => fun _ => false
  | ⟨1, _⟩ => fun _ => false
  | ⟨2, _⟩ => fun u => fx (u ⟨(1 : Fin 5), p12⟩)
  | ⟨3, _⟩ => fun u => fy (u ⟨(0 : Fin 5), p03⟩) (u ⟨(2 : Fin 5), p23⟩)
  | ⟨4, _⟩ => fun u => fw (u ⟨(3 : Fin 5), p34⟩)

theorem solves_mk (fx fy fw) (v : State G₀) :
    Solves G₀ (mk fx fy fw) v ↔
      v (2 : Fin 5) = fx (v (1 : Fin 5)) ∧
      v (3 : Fin 5) = fy (v (0 : Fin 5)) (v (2 : Fin 5)) ∧
      v (4 : Fin 5) = fw (v (3 : Fin 5)) := by
  constructor
  · intro h
    exact ⟨h (2 : Fin 5) (by decide), h (3 : Fin 5) (by decide), h (4 : Fin 5) (by decide)⟩
  · rintro ⟨h2, h3, h4⟩ j hj
    match j, hj with
    | ⟨0, _⟩, hj => exact absurd mA0 hj
    | ⟨1, _⟩, hj => exact absurd mA1 hj
    | ⟨2, _⟩, _ => exact h2
    | ⟨3, _⟩, _ => exact h3
    | ⟨4, _⟩, _ => exact h4

/-- Every response function acts like one coming from Boolean functions. -/
theorem exists_mk (r : Resp G₀) : ∃ fx fy fw, ∀ v, Solves G₀ r v ↔ Solves G₀ (mk fx fy fw) v := by
  refine ⟨fun b => r (2 : Fin 5) (fun _ => b),
    fun a x => r (3 : Fin 5) (fun i => if i.1 = (0 : Fin 5) then a else x),
    fun y => r (4 : Fin 5) (fun _ => y), fun v => ?_⟩
  have e2 : (fun i : {i // i ∈ G₀.pa (2 : Fin 5)} => v i) = fun _ => v (1 : Fin 5) := by
    funext ⟨i, hi⟩
    have : i = (1 : Fin 5) := e2' i hi
    simp [this]
  have e3 : (fun i : {i // i ∈ G₀.pa (3 : Fin 5)} => v i) =
      fun i => if i.1 = (0 : Fin 5) then v (0 : Fin 5) else v (2 : Fin 5) := by
    funext ⟨i, hi⟩
    have : i = (0 : Fin 5) ∨ i = (2 : Fin 5) := e3' i hi
    rcases this with h | h <;> subst h
    · rfl
    · rfl
  have e4 : (fun i : {i // i ∈ G₀.pa (4 : Fin 5)} => v i) = fun _ => v (3 : Fin 5) := by
    funext ⟨i, hi⟩
    have : i = (3 : Fin 5) := e4' i hi
    simp [this]
  rw [solves_mk]
  constructor
  · intro h
    have h2 := h (2 : Fin 5) (by decide)
    have h3 := h (3 : Fin 5) (by decide)
    have h4 := h (4 : Fin 5) (by decide)
    rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
    exact ⟨h2, h3, h4⟩
  · rintro ⟨h2, h3, h4⟩ j hj
    match j, hj with
    | ⟨0, _⟩, hj => exact absurd mA0 hj
    | ⟨1, _⟩, hj => exact absurd mA1 hj
    | ⟨2, _⟩, _ => exact h2.trans (congrArg _ e2.symm)
    | ⟨3, _⟩, _ => exact h3.trans (congrArg _ e3.symm)
    | ⟨4, _⟩, _ => exact h4.trans (congrArg _ e4.symm)

/-- The solution of the structural equations. -/
def sol (fx : Bool → Bool) (fy : Bool → Bool → Bool) (fw : Bool → Bool) (a b : Bool) : State G₀ :=
  st a b (fx b) (fy a (fx b)) (fw (fy a (fx b)))

theorem state_eta (v : State G₀) :
    v = st (v (0 : Fin 5)) (v (1 : Fin 5)) (v (2 : Fin 5)) (v (3 : Fin 5)) (v (4 : Fin 5)) := by
  funext j
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl

theorem solves_iff (fx fy fw) (v : State G₀) :
    Solves G₀ (mk fx fy fw) v ↔ v = sol fx fy fw (v (0 : Fin 5)) (v (1 : Fin 5)) := by
  rw [solves_mk]
  constructor
  · rintro ⟨h2, h3, h4⟩
    conv_lhs => rw [state_eta v]
    unfold sol
    rw [h4, h3, h2]
  · intro h
    rw [h]
    exact ⟨rfl, rfl, rfl⟩

/-- Contexts are pairs of Booleans. -/
def ctx (a b : Bool) : Ctx G₀ := fun i => if i.1 = (0 : Fin 5) then a else b

def ctxEquiv : Bool × Bool ≃ Ctx G₀ where
  toFun t := ctx t.1 t.2
  invFun z := (z ⟨(0 : Fin 5), mA0⟩, z ⟨(1 : Fin 5), mA1⟩)
  left_inv t := rfl
  right_inv z := by
    funext ⟨i, hi⟩
    have : i = (0 : Fin 5) ∨ i = (1 : Fin 5) := eA i hi
    rcases this with h | h <;> subst h <;> rfl

theorem sum_ctx (f : Ctx G₀ → ℝ) : ∑ z, f z =
    f (ctx false false) + f (ctx false true) + f (ctx true false) + f (ctx true true) := by
  rw [← ctxEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change f (ctx true true) + f (ctx true false) + (f (ctx false true) + f (ctx false false)) = _
  ring

/-- The hyperarc of a response function. -/
def arc (fx : Bool → Bool) (fy : Bool → Bool → Bool) (fw : Bool → Bool) : Ctx G₀ → State G₀ :=
  fun z => sol fx fy fw (z ⟨(0 : Fin 5), mA0⟩) (z ⟨(1 : Fin 5), mA1⟩)

theorem arc_inRh (fx fy fw) : InRh G₀ (arc fx fy fw) (mk fx fy fw) := fun _ =>
  (solves_iff _ _ _ _).2 rfl

theorem arc_valid (fx fy fw) : Valid G₀ (arc fx fy fw) := by
  refine ⟨fun z ⟨i, hi⟩ => ?_, _, arc_inRh fx fy fw⟩
  have : i = (0 : Fin 5) ∨ i = (1 : Fin 5) := eA i hi
  rcases this with h | h <;> subst h <;> rfl

theorem valid_eq_arc {h : Ctx G₀ → State G₀} (hv : Valid G₀ h) : ∃ fx fy fw, h = arc fx fy fw := by
  obtain ⟨ha, r, hr⟩ := hv
  obtain ⟨fx, fy, fw, hf⟩ := exists_mk r
  refine ⟨fx, fy, fw, funext fun z => ?_⟩
  have h1 := (solves_iff _ _ _ _).1 ((hf _).1 (hr z))
  rw [h1]
  have e0 : h z (0 : Fin 5) = _ := ha z ⟨(0 : Fin 5), mA0⟩
  have e1 : h z (1 : Fin 5) = _ := ha z ⟨(1 : Fin 5), mA1⟩
  rw [e0, e1]
  rfl

/-- The hyperarc reveals `Y(Z₀ = 1, X = 0) = 1`. -/
def hit (fx : Bool → Bool) (fy : Bool → Bool → Bool) : Bool :=
  (!fx false || !fx true) && fy true false

theorem hit_spec {fx fy} (h : hit fx fy = true) :
    ∃ b, fx b = false ∧ fy true false = true := by
  revert h; unfold hit
  cases h0 : fx false <;> cases h1 : fx true <;> cases h2 : fy true false <;>
    first
    | exact fun _ => ⟨false, h0, rfl⟩
    | exact fun _ => ⟨true, h1, rfl⟩
    | exact fun h => absurd h (by decide)

/-- On a hit, every `r ∈ R_h` has `Y = 1` under the intervention, and no other value. -/
theorem hit_RQ {fx fy fw} (h : hit fx fy = true) (r : Resp G₀) (hr : InRh G₀ (arc fx fy fw) r) :
    InRQ G₀ (Q₀ true) r ∧ ¬ InRQ G₀ (Q₀ false) r := by
  obtain ⟨b, hb, hy⟩ := hit_spec h
  have hs := hr (ctx true b)
  have ev : arc fx fy fw (ctx true b) = st true b false true (fw true) := by
    change sol fx fy fw true b = _
    simp [sol, hb, hy]
  rw [ev] at hs
  have h3 := hs (3 : Fin 5) (by decide)
  have key : ∀ v : State G₀, v (0 : Fin 5) = true → v (2 : Fin 5) = false →
      r (3 : Fin 5) (fun i => v i) = true := by
    intro v h0 h2
    refine Eq.trans (congrArg _ ?_) h3.symm
    funext ⟨i, hi⟩
    have : i = (0 : Fin 5) ∨ i = (2 : Fin 5) := e3' i hi
    rcases this with h | h <;> subst h
    · exact h0
    · exact h2
  constructor
  · -- the solution of the mutilated model
    let w := r (4 : Fin 5) (fun _ => true)
    refine ⟨st true true false true w, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have : i = (0 : Fin 5) ∨ i = (1 : Fin 5) := eA i hi
      rcases this with h | h <;> subst h <;> rfl
    · intro i hi
      have : i = (2 : Fin 5) := Finset.mem_singleton.1 hi
      subst this; rfl
    · intro j hj hj'
      match j, hj, hj' with
      | ⟨0, _⟩, hj, _ => exact absurd mA0 hj
      | ⟨1, _⟩, hj, _ => exact absurd mA1 hj
      | ⟨2, _⟩, _, hj' => exact absurd (Finset.mem_singleton_self _) hj'
      | ⟨3, _⟩, _, _ => exact (key _ rfl rfl).symm
      | ⟨4, _⟩, _, _ =>
        refine congrArg (r (4 : Fin 5)) ?_
        funext ⟨i, hi⟩
        have : i = (3 : Fin 5) := e4' i hi
        subst this; rfl
    · intro i hi
      have : i = (3 : Fin 5) := Finset.mem_singleton.1 hi
      subst this; rfl
  · rintro ⟨v, hA, hI, hB, hO⟩
    have h0 : v (0 : Fin 5) = true := hA (0 : Fin 5) (by decide)
    have h2 : v (2 : Fin 5) = false := hI (2 : Fin 5) (by decide)
    have h3' : v (3 : Fin 5) = false := hO (3 : Fin 5) (by decide)
    have := hB (3 : Fin 5) (by decide) (by decide)
    rw [key v h0 h2, h3'] at this
    exact Bool.noConfusion this

/-- If `fy true false = false`, the response function itself lies outside `R_Q` for `Y = 1`
and inside `R_Q` for `Y = 0`. -/
theorem miss_RQ {fx fy fw} (h : fy true false = false) :
    ¬ InRQ G₀ (Q₀ true) (mk fx fy fw) ∧ InRQ G₀ (Q₀ false) (mk fx fy fw) := by
  constructor
  · rintro ⟨v, hA, hI, hB, hO⟩
    have h0 : v (0 : Fin 5) = true := hA (0 : Fin 5) (by decide)
    have h2 : v (2 : Fin 5) = false := hI (2 : Fin 5) (by decide)
    have h3' : v (3 : Fin 5) = true := hO (3 : Fin 5) (by decide)
    have h3 : v (3 : Fin 5) = fy (v (0 : Fin 5)) (v (2 : Fin 5)) :=
      hB (3 : Fin 5) (by decide) (by decide)
    rw [h0, h2, h3', h] at h3
    exact Bool.noConfusion h3
  · refine ⟨st true true false false (fw false), ?_, ?_, ?_, ?_⟩
    · intro i hi
      have : i = (0 : Fin 5) ∨ i = (1 : Fin 5) := eA i hi
      rcases this with h | h <;> subst h <;> rfl
    · intro i hi
      have : i = (2 : Fin 5) := Finset.mem_singleton.1 hi
      subst this; rfl
    · intro j hj hj'
      match j, hj, hj' with
      | ⟨0, _⟩, hj, _ => exact absurd mA0 hj
      | ⟨1, _⟩, hj, _ => exact absurd mA1 hj
      | ⟨2, _⟩, _, hj' => exact absurd (Finset.mem_singleton_self _) hj'
      | ⟨3, _⟩, _, _ => exact h.symm
      | ⟨4, _⟩, _, _ => rfl
    · intro i hi
      have : i = (3 : Fin 5) := Finset.mem_singleton.1 hi
      subst this; rfl

theorem cL_hit {fx fy fw} (h : hit fx fy = true) : cL G₀ (Q₀ true) (arc fx fy fw) = 1 :=
  ite_eq_left fun r hr => (hit_RQ h r hr).1

theorem cU_hit {fx fy fw} (h : hit fx fy = true) : cU G₀ (Q₀ false) (arc fx fy fw) = 0 :=
  ite_eq_right fun ⟨r, hr, hq⟩ => (hit_RQ h r hr).2 hq

theorem cL_miss {fx fy fw} (h : fy true false = false) : cL G₀ (Q₀ true) (arc fx fy fw) = 0 :=
  ite_eq_right fun H => (miss_RQ h).1 (H _ (arc_inRh fx fy fw))

theorem cU_miss {fx fy fw} (h : fy true false = false) : cU G₀ (Q₀ false) (arc fx fy fw) = 1 :=
  ite_eq_left ⟨_, arc_inRh fx fy fw, (miss_RQ h).2⟩

theorem cL_nonneg (h) : 0 ≤ cL G₀ (Q₀ true) h := by unfold cL; split_ifs <;> norm_num

theorem cU_le_one (h) : cU G₀ (Q₀ false) h ≤ 1 := by unfold cU; split_ifs <;> norm_num

theorem sum_arc (l : State G₀ → ℝ) (fx fy fw) : ∑ z, l (arc fx fy fw z) =
    l (sol fx fy fw false false) + l (sol fx fy fw false true) +
    l (sol fx fy fw true false) + l (sol fx fy fw true true) := by
  rw [sum_ctx]; rfl

/-! ### The half-integral dual solution -/

/-- Twice the dual solution, as a function of `z₀ z₁ x y w`. -/
def lam2 : Bool → Bool → Bool → Bool → Bool → ℤ
  | false, false, false, false, true => 1
  | false, false, false, true, true => 1
  | false, true, false, false, false => 1
  | true, false, false, false, true => -1
  | true, false, false, true, false => 1
  | true, false, true, false, false => 1
  | true, true, false, false, false => -2
  | true, true, true, false, false => -1
  | true, true, true, true, true => -1
  | _, _, _, _, _ => 0

noncomputable def lamL (v : State G₀) : ℝ :=
  (lam2 (v (0 : Fin 5)) (v (1 : Fin 5)) (v (2 : Fin 5)) (v (3 : Fin 5)) (v (4 : Fin 5)) : ℝ) / 2

/-- The dual solution for the upper bound: `1` on the context `(0,0)`, minus `lamL`. -/
noncomputable def lamU (v : State G₀) : ℝ :=
  (if v (0 : Fin 5) = false ∧ v (1 : Fin 5) = false then 1 else 0) - lamL v

/-- Twice the left side of a dual constraint. -/
def S2 (fx : Bool → Bool) (fy : Bool → Bool → Bool) (fw : Bool → Bool) : ℤ :=
  lam2 false false (fx false) (fy false (fx false)) (fw (fy false (fx false))) +
  lam2 false true (fx true) (fy false (fx true)) (fw (fy false (fx true))) +
  lam2 true false (fx false) (fy true (fx false)) (fw (fy true (fx false))) +
  lam2 true true (fx true) (fy true (fx true)) (fw (fy true (fx true)))

set_option maxRecDepth 100000 in
theorem S2_cond : ∀ x0 x1 y00 y01 y10 y11 w0 w1 : Bool,
    S2 (fun b => cond b x1 x0) (fun a x => cond a (cond x y11 y10) (cond x y01 y00))
      (fun y => cond y w1 w0) ≤
      if hit (fun b => cond b x1 x0) (fun a x => cond a (cond x y11 y10) (cond x y01 y00)) = true
        then 2 else 0 := by
  decide

theorem S2_le (fx fy fw) : S2 fx fy fw ≤ if hit fx fy = true then 2 else 0 := by
  have h := S2_cond (fx false) (fx true) (fy false false) (fy false true) (fy true false)
    (fy true true) (fw false) (fw true)
  have ex : (fun b => cond b (fx true) (fx false)) = fx := by funext b; cases b <;> rfl
  have ey : (fun a x => cond a (cond x (fy true true) (fy true false))
      (cond x (fy false true) (fy false false))) = fy := by
    funext a x; cases a <;> cases x <;> rfl
  have ew : (fun y => cond y (fw true) (fw false)) = fw := by funext b; cases b <;> rfl
  rwa [ex, ey, ew] at h

theorem lam_arc (fx fy fw) : ∑ z, lamL (arc fx fy fw z) ≤ if hit fx fy = true then 1 else 0 := by
  have h := S2_le fx fy fw
  unfold S2 at h
  rw [sum_arc]
  have h' : ((lam2 false false (fx false) (fy false (fx false)) (fw (fy false (fx false))) +
      lam2 false true (fx true) (fy false (fx true)) (fw (fy false (fx true))) +
      lam2 true false (fx false) (fy true (fx false)) (fw (fy true (fx false))) +
      lam2 true true (fx true) (fy true (fx true)) (fw (fy true (fx true))) : ℤ) : ℝ) ≤
      ((if hit fx fy = true then 2 else 0 : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  change (lam2 false false (fx false) (fy false (fx false)) (fw (fy false (fx false))) : ℝ) / 2 +
      (lam2 false true (fx true) (fy false (fx true)) (fw (fy false (fx true))) : ℝ) / 2 +
      (lam2 true false (fx false) (fy true (fx false)) (fw (fy true (fx false))) : ℝ) / 2 +
      (lam2 true true (fx true) (fy true (fx true)) (fw (fy true (fx true))) : ℝ) / 2 ≤ _
  split_ifs at h' ⊢ <;> linarith

theorem feasL_lamL : FeasL G₀ (Q₀ true) lamL := by
  intro h hv
  obtain ⟨fx, fy, fw, rfl⟩ := valid_eq_arc hv
  have := lam_arc fx fy fw
  by_cases hh : hit fx fy = true
  · rw [cL_hit hh]; simpa [hh] using this
  · rw [ite_eq_right hh] at this; exact this.trans (cL_nonneg _)

theorem feasU_lamU : FeasU G₀ (Q₀ false) lamU := by
  intro h hv
  obtain ⟨fx, fy, fw, rfl⟩ := valid_eq_arc hv
  have := lam_arc fx fy fw
  have e : ∑ z, lamU (arc fx fy fw z) = 1 - ∑ z, lamL (arc fx fy fw z) := by
    rw [sum_arc, sum_arc]
    simp [lamU, sol, st]
    ring
  rw [e]
  by_cases hh : hit fx fy = true
  · rw [cU_hit hh]; rw [ite_eq_left hh] at this; linarith
  · rw [ite_eq_right hh] at this; linarith [cU_le_one (arc fx fy fw)]

/-! ### The distribution: eight response functions, each with probability 1/8 -/

def FX : Fin 8 → Bool → Bool :=
  ![fun _ => false, id, id, id, id, id, not, fun _ => true]
def FY : Fin 8 → Bool → Bool → Bool :=
  ![fun a _ => a, fun _ _ => false, fun a x => a && x, fun a _ => a, fun a _ => !a, fun a _ => !a,
    fun a x => a && !x, fun _ _ => false]
def FW : Fin 8 → Bool → Bool :=
  ![fun _ => false, fun _ => true, fun _ => false, not, id, fun _ => true, fun _ => false,
    fun _ => false]

def R (k : Fin 8) : Resp G₀ := mk (FX k) (FY k) (FW k)

open Classical in
noncomputable def P₀ (r : Resp G₀) : ℝ := ∑ k, if r = R k then 1 / 8 else 0

theorem P₀_isDist : IsDist P₀ := by
  constructor
  · intro r; exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
  · unfold P₀; rw [Finset.sum_comm]; simp

theorem condProb_P₀ (v : State G₀) :
    condProb G₀ P₀ v = ∑ k, 1 / 8 *
      if v = arc (FX k) (FY k) (FW k) (ctx (v (0 : Fin 5)) (v (1 : Fin 5))) then (1 : ℝ) else 0 := by
  classical
  unfold condProb P₀
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (R k)]
  · rw [ite_eq_left rfl]
    congr 1
    exact if_congr (solves_iff _ _ _ _) rfl rfl
  · intro r _ hr; rw [ite_eq_right hr, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The objective is the average over the eight hyperarcs. -/
theorem obj_P₀ (l : State G₀ → ℝ) :
    obj G₀ (condProb G₀ P₀) l = ∑ k, 1 / 8 * ∑ z, l (arc (FX k) (FY k) (FW k) z) := by
  classical
  unfold obj
  simp_rw [condProb_P₀, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun z _ => arc (FX k) (FY k) (FW k) z) ?_ ?_ ?_ ?_
  · intro z _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    congr 1
    exact (ctxEquiv.right_inv z).symm
  · intro z _ z' _ h
    rw [← ctxEquiv.right_inv z, ← ctxEquiv.right_inv z']
    have h0 := congrFun h (0 : Fin 5)
    have h1 := congrFun h (1 : Fin 5)
    exact congrArg ctxEquiv (Prod.ext h0 h1)
  · intro v hv
    exact ⟨_, Finset.mem_univ _, (Finset.mem_filter.1 hv).2.symm⟩
  · intro z _; rfl

theorem weakL {m} (h : FeasL G₀ (Q₀ true) m) : obj G₀ (condProb G₀ P₀) m ≤ 3 / 8 := by
  have b := fun k => h _ (arc_valid (FX k) (FY k) (FW k))
  have h0 := (b 0).trans_eq (cL_hit (by decide))
  have h1 := (b 1).trans_eq (cL_miss (by decide))
  have h2 := (b 2).trans_eq (cL_miss (by decide))
  have h3 := (b 3).trans_eq (cL_hit (by decide))
  have h4 := (b 4).trans_eq (cL_miss (by decide))
  have h5 := (b 5).trans_eq (cL_miss (by decide))
  have h6 := (b 6).trans_eq (cL_hit (by decide))
  have h7 := (b 7).trans_eq (cL_miss (by decide))
  rw [obj_P₀, Fin.sum_univ_eight]
  linarith

theorem weakU {m} (h : FeasU G₀ (Q₀ false) m) : 5 / 8 ≤ obj G₀ (condProb G₀ P₀) m := by
  have b := fun k => h _ (arc_valid (FX k) (FY k) (FW k))
  have h0 := (cU_hit (by decide)).symm.trans_le (b 0)
  have h1 := (cU_miss (by decide)).symm.trans_le (b 1)
  have h2 := (cU_miss (by decide)).symm.trans_le (b 2)
  have h3 := (cU_hit (by decide)).symm.trans_le (b 3)
  have h4 := (cU_miss (by decide)).symm.trans_le (b 4)
  have h5 := (cU_miss (by decide)).symm.trans_le (b 5)
  have h6 := (cU_hit (by decide)).symm.trans_le (b 6)
  have h7 := (cU_miss (by decide)).symm.trans_le (b 7)
  rw [obj_P₀, Fin.sum_univ_eight]
  linarith

/-- The objective as a quarter of a sum of sixteen values. -/
theorem obj_expand (l : State G₀ → ℝ) : obj G₀ (condProb G₀ P₀) l = 1 / 4 * (
    l (st false false false false false) + l (st false false false false true) +
    l (st false false false true true) + l (st false false true false false) +
    l (st false true false false false) + l (st false true true false false) +
    l (st false true true false true) + l (st false true true true true) +
    l (st true false false false false) + l (st true false false false true) +
    l (st true false false true false) + l (st true false true false false) +
    l (st true true false true false) + l (st true true true false false) +
    l (st true true true false true) + l (st true true true true false)) := by
  rw [obj_P₀, Fin.sum_univ_eight]
  simp only [sum_arc]
  simp [sol, FX, FY, FW]
  ring

theorem obj_lamL : obj G₀ (condProb G₀ P₀) lamL = 3 / 8 := by
  rw [obj_expand]; simp [lamL, st, lam2]; norm_num

theorem obj_lamU : obj G₀ (condProb G₀ P₀) lamU = 5 / 8 := by
  rw [obj_expand]; simp [lamU, lamL, st, lam2]; norm_num

/-- The exact lower bound of the causal query is `3/8`. -/
theorem optL_lamL : OptL G₀ (Q₀ true) (condProb G₀ P₀) lamL :=
  ⟨feasL_lamL, fun _ hm => (weakL hm).trans_eq obj_lamL.symm⟩

/-- The exact upper bound of the complementary query is `5/8`. -/
theorem optU_lamU : OptU G₀ (Q₀ false) (condProb G₀ P₀) lamU :=
  ⟨feasU_lamU, fun _ hm => obj_lamU.trans_le (weakU hm)⟩

theorem obj_int {l : State G₀ → ℝ} (hl : ∀ v, ∃ n : ℤ, l v = n) :
    ∃ n : ℤ, obj G₀ (condProb G₀ P₀) l = n / 4 := by
  choose f hf using hl
  rw [obj_expand]
  simp only [hf]
  refine ⟨f (st false false false false false) + f (st false false false false true) +
    f (st false false false true true) + f (st false false true false false) +
    f (st false true false false false) + f (st false true true false false) +
    f (st false true true false true) + f (st false true true true true) +
    f (st true false false false false) + f (st true false false false true) +
    f (st true false false true false) + f (st true false true false false) +
    f (st true true false true false) + f (st true true true false false) +
    f (st true true true false true) + f (st true true true true false), ?_⟩
  push_cast; ring

/-- No feasible integer-valued solution does better than `1/4` in the lower bound dual. -/
theorem int_le_quarter {l} (h : FeasL G₀ (Q₀ true) l) (hl : ∀ v, ∃ n : ℤ, l v = n) :
    obj G₀ (condProb G₀ P₀) l ≤ 1 / 4 := by
  obtain ⟨n, hn⟩ := obj_int hl
  have := weakL h
  rw [hn] at this ⊢
  have h2 : (n : ℝ) < 2 := by linarith
  have h3 : n ≤ 1 := by have : n < 2 := by exact_mod_cast h2
                        omega
  have : (n : ℝ) ≤ 1 := by exact_mod_cast h3
  linarith

/-- No feasible integer-valued solution does better than `3/4` in the upper bound dual. -/
theorem int_ge_three_quarters {l} (h : FeasU G₀ (Q₀ false) l) (hl : ∀ v, ∃ n : ℤ, l v = n) :
    3 / 4 ≤ obj G₀ (condProb G₀ P₀) l := by
  obtain ⟨n, hn⟩ := obj_int hl
  have := weakU h
  rw [hn] at this ⊢
  have h2 : (2 : ℝ) < n := by linarith
  have h3 : 3 ≤ n := by have : 2 < n := by exact_mod_cast h2
                        omega
  have : (3 : ℝ) ≤ n := by exact_mod_cast h3
  linarith

theorem int_of_three {G : CausalGraph} {l : State G → ℝ}
    (h : ∀ v, l v = -1 ∨ l v = 0 ∨ l v = 1) : ∀ v, ∃ n : ℤ, l v = n := by
  intro v
  rcases h v with h | h | h
  · exact ⟨-1, by simp [h]⟩
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩

/-- The lower bound half of the Dual Integrality conjecture is false. -/
theorem not_conjectureL : ¬ ConjectureL := by
  intro H
  obtain ⟨l, ⟨hf, ho⟩, hi⟩ := H G₀ (Q₀ true) P₀ P₀_isDist
  have h1 := int_le_quarter hf (int_of_three hi)
  have h2 := ho _ feasL_lamL
  rw [obj_lamL] at h2
  linarith

/-- The upper bound half of the Dual Integrality conjecture is false. -/
theorem not_conjectureU : ¬ ConjectureU := by
  intro H
  obtain ⟨l, ⟨hf, ho⟩, hi⟩ := H G₀ (Q₀ false) P₀ P₀_isDist
  have h1 := int_ge_three_quarters hf (int_of_three hi)
  have h2 := ho _ feasU_lamU
  rw [obj_lamU] at h2
  linarith

end DualIntegrality

#print axioms DualIntegrality.not_conjectureL
#print axioms DualIntegrality.not_conjectureU
