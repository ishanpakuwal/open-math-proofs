import Mathlib

/-!
# Characterization: when is restriction to open sets order continuous?

For any topological space `X`, let `tY X` be the weak topology on `X` induced by all
continuous real functions (`C(tY X) = C(X)`, and `tY X` is completely regular).
We prove: there are an open set `A`, a family `F ⊆ C(X)` with supremum `f` in `C(X)` such
that the restrictions `F|A` do not have supremum `f|A` in `C(A)`, iff some nonempty open set
`W ⊆ X` is nowhere dense in `tY X`. In the backward direction the family is directed upward.
-/

open Set Topology

namespace KVChar

variable {X : Type*} [tX : TopologicalSpace X]

/-- The weak topology induced by `C(X)`. -/
def tY (X : Type*) [TopologicalSpace X] : TopologicalSpace X :=
  ⨅ f : {f : X → ℝ // Continuous f}, TopologicalSpace.induced f.1 inferInstance

theorem tY_completelyRegular : @CompletelyRegularSpace X (tY X) :=
  completelyRegularSpace_iInf (fun _ => completelyRegularSpace_induced inferInstance _)

theorem contY {f : X → ℝ} (hf : Continuous f) : Continuous[tY X, _] f :=
  continuous_iInf_dom (i := ⟨f, hf⟩) continuous_induced_dom

theorem le_tY : tX ≤ tY X := le_iInf fun f => f.2.le_induced

theorem cont_of_contY {f : X → ℝ} (hf : Continuous[tY X, _] f) : Continuous f :=
  continuous_le_dom le_tY hf

theorem isClosedY_le {φ ψ : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (c : ℝ) :
    IsClosed[tY X] {x | φ x ≤ ψ x - c} := by
  have h1 := contY hφ
  have h2 := contY hψ
  let _ : TopologicalSpace X := tY X
  exact isClosed_le h1 (h2.sub continuous_const)

theorem isClosedY_ge {k : X → ℝ} (hk : Continuous k) : IsClosed[tY X] {x | 1 ≤ k x} := by
  have h1 := contY hk
  let _ : TopologicalSpace X := tY X
  exact isClosed_le continuous_const h1

/-- Urysohn bump for `tY`-open sets, as an element of `C(X)`. -/
theorem bump {V : Set X} (hV : IsOpen[tY X] V) {v : X} (hv : v ∈ V) :
    ∃ ψ : X → ℝ, Continuous ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ ψ v = 1 ∧ ∀ x ∉ V, ψ x = 0 := by
  obtain ⟨g, hg, hgv, hgV⟩ :=
    @CompletelyRegularSpace.completely_regular_isOpen X (tY X) tY_completelyRegular v V hV hv
  refine ⟨fun x => 1 - (g x : ℝ), cont_of_contY ?_, fun x => ⟨?_, ?_⟩, ?_, ?_⟩
  · let _ : TopologicalSpace X := tY X
    exact continuous_const.sub (continuous_subtype_val.comp hg)
  · linarith [(g x).2.2]
  · linarith [(g x).2.1]
  · simp [hgv]
  · intro x hx
    have h := hgV (show x ∈ Vᶜ from hx)
    simp only [Pi.one_apply] at h
    simp [h]

abbrev CX (X : Type*) [TopologicalSpace X] := {f : X → ℝ // Continuous f}
abbrev CA (A : Set X) := {g : A → ℝ // Continuous g}

def restr (A : Set X) (f : CX X) : CA A := ⟨f.1 ∘ Subtype.val, f.2.comp continuous_subtype_val⟩

/-- Failure of order continuity forces a nonempty open set that is nowhere dense in `tY`. -/
theorem nowhereDense_of_fail {A : Set X} {F : Set (CX X)} {f : CX X} (hA : IsOpen A)
    (hlub : IsLUB F f) (hnot : ¬ IsLUB (restr A '' F) (restr A f)) :
    ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ @interior X (tY X) (@closure X (tY X) W) = ∅ := by
  have hub : restr A f ∈ upperBounds (restr A '' F) := by
    rintro _ ⟨φ, hφ, rfl⟩ x
    exact hlub.1 hφ x.1
  obtain ⟨g, hg, hfg⟩ : ∃ g ∈ upperBounds (restr A '' F), ¬ (restr A f ≤ g) := by
    by_contra h
    push Not at h
    exact hnot ⟨hub, fun g hg => h g hg⟩
  obtain ⟨a, ha⟩ : ∃ a : A, g.1 a < f.1 a.1 := by
    by_contra h
    push Not at h
    exact hfg (fun a => h a)
  set ε := (f.1 a.1 - g.1 a) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  let W : Set X := Subtype.val '' {y : A | g.1 y < f.1 y.1 - ε}
  have hWo : IsOpen W := hA.isOpenMap_subtype_val _
    (isOpen_lt g.2 ((f.2.comp continuous_subtype_val).sub continuous_const))
  have hWne : W.Nonempty := ⟨a.1, a, by simp only [mem_ofPred_eq]; rw [hε]; linarith, rfl⟩
  refine ⟨W, hWo, hWne, ?_⟩
  let Z : Set X := ⋂ φ ∈ F, {x | φ.1 x ≤ f.1 x - ε}
  have hZ : IsClosed[tY X] Z :=
    @isClosed_biInter X _ (tY X) _ _ (fun φ _ => isClosedY_le φ.2 f.2 ε)
  have hWZ : W ⊆ Z := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [Z, mem_iInter, mem_ofPred_eq]
    intro φ hφ
    have := hg ⟨φ, hφ, rfl⟩ y
    change φ.1 y.1 ≤ g.1 y at this
    simp only [mem_ofPred_eq] at hy
    linarith
  have hCZ : @closure X (tY X) W ⊆ Z := @closure_minimal X (tY X) _ _ hWZ hZ
  apply eq_empty_iff_forall_notMem.2
  intro v hv
  obtain ⟨ψ, hψc, hψb, hψv, hψV⟩ := bump (@isOpen_interior X (tY X) _) hv
  let k : CX X := ⟨fun x => f.1 x - ε * ψ x, f.2.sub (continuous_const.mul hψc)⟩
  have hk : k ∈ upperBounds F := by
    intro φ hφ x
    change φ.1 x ≤ f.1 x - ε * ψ x
    by_cases hx : x ∈ @interior X (tY X) (@closure X (tY X) W)
    · have hxZ := hCZ (@interior_subset X (tY X) _ x hx)
      simp only [Z, mem_iInter, mem_ofPred_eq] at hxZ
      have h1 := hxZ φ hφ
      have : ε * ψ x ≤ ε := mul_le_of_le_one_right hεpos.le (hψb x).2
      linarith
    · rw [hψV x hx, mul_zero, sub_zero]
      exact hlub.1 hφ x
  have := hlub.2 hk v
  change f.1 v ≤ f.1 v - ε * ψ v at this
  rw [hψv] at this
  linarith

/-- Conversely, a nonempty open set that is nowhere dense in `tY` gives a failure, with an
upward-directed family and `A = W`. -/
theorem fail_of_nowhereDense {W : Set X} (hW : IsOpen W) (hne : W.Nonempty)
    (hint : @interior X (tY X) (@closure X (tY X) W) = ∅) :
    ∃ (F : Set (CX X)) (f : CX X), DirectedOn (· ≤ ·) F ∧ IsLUB F f ∧
      ¬ IsLUB (restr W '' F) (restr W f) := by
  let F : Set (CX X) := {φ | (∀ x, 0 ≤ φ.1 x ∧ φ.1 x ≤ 1) ∧ ∀ x ∈ W, φ.1 x = 0}
  let one : CX X := ⟨fun _ => 1, continuous_const⟩
  refine ⟨F, one, ?_, ⟨fun φ hφ x => (hφ.1 x).2, fun k hk x => ?_⟩, ?_⟩
  · intro φ hφ ψ hψ
    refine ⟨⟨fun x => max (φ.1 x) (ψ.1 x), φ.2.max ψ.2⟩,
      ⟨fun x => ⟨le_max_of_le_left (hφ.1 x).1, max_le (hφ.1 x).2 (hψ.1 x).2⟩,
       fun x hx => by simp [hφ.2 x hx, hψ.2 x hx]⟩, fun x => le_max_left _ _,
       fun x => le_max_right _ _⟩
  · change 1 ≤ k.1 x
    set C := @closure X (tY X) W
    have hCo : IsOpen[tY X] Cᶜ := (@isClosed_closure X (tY X) W).isOpen_compl
    have hdense : @Dense X (tY X) Cᶜ := (@interior_eq_empty_iff_dense_compl X (tY X) C).1 hint
    have hsub : Cᶜ ⊆ {x | 1 ≤ k.1 x} := by
      intro y hy
      obtain ⟨ψ, hψc, hψb, hψy, hψV⟩ := bump hCo hy
      have hψF : (⟨ψ, hψc⟩ : CX X) ∈ F :=
        ⟨hψb, fun z hz => hψV z (fun h => h (@subset_closure X (tY X) W z hz))⟩
      have := hk hψF y
      change ψ y ≤ k.1 y at this
      simp only [mem_ofPred_eq]
      linarith
    have hcl := @closure_minimal X (tY X) _ _ hsub (isClosedY_ge k.2)
    rw [@Dense.closure_eq X (tY X) _ hdense] at hcl
    exact hcl (mem_univ x)
  · intro h
    obtain ⟨w, hw⟩ := hne
    let zero : CA W := ⟨fun _ => 0, continuous_const⟩
    have hz : zero ∈ upperBounds (restr W '' F) := by
      rintro _ ⟨φ, hφ, rfl⟩ y
      change φ.1 y.1 ≤ 0
      rw [hφ.2 y.1 y.2]
    have := h.2 hz ⟨w, hw⟩
    change (1 : ℝ) ≤ 0 at this
    linarith

/-- **Characterization.** Restriction to some open set fails to preserve a supremum iff some
nonempty open subset of `X` is nowhere dense in the weak topology induced by `C(X)`. -/
theorem fail_iff :
    (∃ (A : Set X) (F : Set (CX X)) (f : CX X), IsOpen A ∧ IsLUB F f ∧
        ¬ IsLUB (restr A '' F) (restr A f)) ↔
      ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ @interior X (tY X) (@closure X (tY X) W) = ∅ := by
  constructor
  · rintro ⟨A, F, f, hA, hlub, hnot⟩
    exact nowhereDense_of_fail hA hlub hnot
  · rintro ⟨W, hW, hne, hint⟩
    obtain ⟨F, f, -, hlub, hnot⟩ := fail_of_nowhereDense hW hne hint
    exact ⟨W, F, f, hW, hlub, hnot⟩

end KVChar
