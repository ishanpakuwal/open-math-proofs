import Mathlib

/-!
# Regular staged trees are balanced

Görgen–Leonelli–Marigliano, "The curved exponential family of a staged tree"
(EJS 2022, arXiv 2010.15515), Conjecture 1: every regular staged tree is balanced.
We prove it, together with the converse (their Proposition 3).
-/

open MvPolynomial

namespace STG

variable {σ : Type*} (d : σ → ℕ)

/-- A staged tree: a leaf, or a vertex in stage `s` with children indexed by `Fin (d s)`. -/
inductive Tree
  | leaf : Tree
  | node (s : σ) (c : Fin (d s) → Tree) : Tree

variable {d}

/-- Edge labels: stage `s`, edge position `j`. -/
abbrev L (d : σ → ℕ) := Σ s, Fin (d s)

/-- The interpolating polynomial. -/
noncomputable def t : Tree d → MvPolynomial (L d) ℤ
  | .leaf => 1
  | .node s c => ∑ j, X ⟨s, j⟩ * t (c j)

variable (κ : ∀ s, Fin (d s))

/-- The monomial of the downward-pointing path. -/
noncomputable def N : Tree d → MvPolynomial (L d) ℤ
  | .leaf => 1
  | .node s c => X ⟨s, κ s⟩ * N (c (κ s))

/-- `Sub v T`: `v` is a vertex (subtree) of `T`. -/
inductive Sub : Tree d → Tree d → Prop
  | refl (T : Tree d) : Sub T T
  | child {s : σ} {c : Fin (d s) → Tree d} (j : Fin (d s)) {v : Tree d} :
      Sub v (c j) → Sub v (.node s c)

theorem Sub.trans {u v w : Tree d} (h1 : Sub u v) (h2 : Sub v w) : Sub u w := by
  induction h2 with
  | refl => exact h1
  | child j _ ih => exact .child j (ih h1)

theorem Sub.of_node {s : σ} {c : Fin (d s) → Tree d} {T : Tree d}
    (h : Sub (.node s c) T) (j : Fin (d s)) : Sub (c j) T :=
  Sub.trans (.child j (.refl _)) h

/-- Regular (paper, eq. (6)): `N_{ij} N_{sκ} = N_{sj} N_{iκ}` for vertices in one stage. -/
def Regular (T : Tree d) : Prop :=
  ∀ (s : σ) (c c' : Fin (d s) → Tree d), Sub (.node s c) T → Sub (.node s c') T →
    ∀ j, N κ (c j) * N κ (c' (κ s)) = N κ (c' j) * N κ (c (κ s))

/-- Balanced: `t_{ij} t_{sκ} = t_{sj} t_{iκ}` for vertices in one stage. -/
def Balanced (T : Tree d) : Prop :=
  ∀ (s : σ) (c c' : Fin (d s) → Tree d), Sub (.node s c) T → Sub (.node s c') T →
    ∀ j, t (c j) * t (c' (κ s)) = t (c' j) * t (c (κ s))

/-- Height. -/
def height : Tree d → ℕ
  | .leaf => 0
  | .node _ c => (Finset.univ.sup fun j => height (c j)) + 1

theorem height_child {s : σ} (c : Fin (d s) → Tree d) (j : Fin (d s)) :
    height (c j) < height (.node s c) := by
  simp only [height]
  have := Finset.le_sup (f := fun j => height (c j)) (Finset.mem_univ j)
  omega

include κ in
/-- The evaluation of `t` at all labels equal to one is at least one. -/
theorem eval_t_pos (v : Tree d) : 1 ≤ eval (fun _ => (1 : ℤ)) (t v) := by
  induction v with
  | leaf => simp [t]
  | node s c ih =>
    simp only [t, map_sum, map_mul, eval_X, one_mul]
    calc (1 : ℤ) ≤ eval (fun _ => 1) (t (c (κ s))) := ih _
      _ ≤ ∑ j, eval (fun _ => (1 : ℤ)) (t (c j)) :=
        Finset.single_le_sum (f := fun j => eval (fun _ => (1 : ℤ)) (t (c j)))
          (fun j _ => le_trans zero_le_one (ih j)) (Finset.mem_univ _)

include κ in
theorem t_ne_zero (v : Tree d) : t v ≠ 0 := by
  intro h
  have := eval_t_pos κ v
  rw [h, map_zero] at this
  omega

/-- The fraction field. -/
abbrev K (d : σ → ℕ) := FractionRing (MvPolynomial (L d) ℤ)

noncomputable abbrev T' (v : Tree d) : K d := algebraMap _ (K d) (t v)

include κ in
theorem T'_ne_zero (v : Tree d) : T' v ≠ 0 := by
  simp only [T', ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ (K d))]
  exact t_ne_zero κ v

section main
variable (T : Tree d)

open Classical in
/-- For a stage occurring in `T`, a vertex of that stage of minimal height. -/
noncomputable def rep (s : σ) (h : ∃ c, Sub (.node s c) T) : Fin (d s) → Tree d :=
  Classical.choose (Nat.find_spec (p := fun n => ∃ c, Sub (.node s c) T ∧ height (.node s c) = n)
    (let ⟨c, hc⟩ := h; ⟨_, c, hc, rfl⟩))

open Classical in
theorem rep_spec (s : σ) (h : ∃ c, Sub (.node s c) T) :
    Sub (.node s (rep T s h)) T ∧
      ∀ c, Sub (.node s c) T → height (.node s (rep T s h)) ≤ height (.node s c) := by
  have hs := Classical.choose_spec (Nat.find_spec
    (p := fun n => ∃ c, Sub (.node s c) T ∧ height (.node s c) = n)
    (let ⟨c, hc⟩ := h; ⟨_, c, hc, rfl⟩))
  refine ⟨hs.1, fun c hc => ?_⟩
  rw [rep, hs.2]
  exact Nat.find_min' _ ⟨c, hc, rfl⟩

open Classical in
/-- The multiplicative map on labels: `F(θ_S) = t_w / t_{wκ}` for the chosen `w`. -/
noncomputable def F (ℓ : L d) : K d :=
  if h : ∃ c, Sub (.node ℓ.1 c) T then
    T' (.node ℓ.1 (rep T ℓ.1 h)) / T' (rep T ℓ.1 h (κ ℓ.1))
  else 1

/-- Key lemma: in a regular tree, `t_v = F(N_v)` for every vertex `v`. -/
theorem key (hR : Regular κ T) :
    ∀ n, ∀ v, Sub v T → height v ≤ n → T' v = aeval (F κ T) (N κ v) := by
  intro n
  induction n with
  | zero =>
    intro v _ hv
    cases v with
    | leaf => simp [T', t, N]
    | node s c => simp [height] at hv
  | succ n ih =>
    intro v hv hh
    cases v with
    | leaf => simp [T', t, N]
    | node s c =>
      have hex : ∃ c, Sub (.node s c) T := ⟨c, hv⟩
      obtain ⟨hw, hmin⟩ := rep_spec T s hex
      set c₀ := rep T s hex with hc₀
      have hwh : height (.node s c₀) ≤ n + 1 := le_trans (hmin c hv) hh
      have ihc : ∀ j, T' (c j) = aeval (F κ T) (N κ (c j)) := fun j =>
        ih _ (hv.of_node j) (by have := height_child c j; omega)
      have ihc₀ : ∀ j, T' (c₀ j) = aeval (F κ T) (N κ (c₀ j)) := fun j =>
        ih _ (hw.of_node j) (by have := height_child c₀ j; omega)
      -- regularity, pushed through `F`
      have hrel : ∀ j, T' (c j) * T' (c₀ (κ s)) = T' (c₀ j) * T' (c (κ s)) := by
        intro j
        rw [ihc, ihc, ihc₀, ihc₀, ← map_mul, ← map_mul, hR s c c₀ hv hw j]
      have h0 := T'_ne_zero κ (c₀ (κ s))
      have hcj : ∀ j, T' (c j) = T' (c₀ j) * T' (c (κ s)) / T' (c₀ (κ s)) := by
        intro j; rw [eq_div_iff h0, hrel]
      have hF : F κ T ⟨s, κ s⟩ = T' (.node s c₀) / T' (c₀ (κ s)) := by
        simp [F, hex, hc₀]
      have htv : T' (.node s c) = ∑ j, algebraMap (MvPolynomial (L d) ℤ) (K d) (X (⟨s, j⟩ : L d)) * T' (c j) := by
        simp [T', t, map_sum, map_mul]
      have htw : T' (.node s c₀) = ∑ j, algebraMap (MvPolynomial (L d) ℤ) (K d) (X (⟨s, j⟩ : L d)) * T' (c₀ j) := by
        simp [T', t, map_sum, map_mul]
      rw [N, map_mul, aeval_X, hF, ← ihc, htv, htw]
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcj j]
      ring

/-- **Conjecture 1 of Görgen–Leonelli–Marigliano: every regular staged tree is balanced.** -/
theorem balanced_of_regular (hR : Regular κ T) : Balanced κ T := by
  intro s c c' hc hc' j
  have inj := IsFractionRing.injective (MvPolynomial (L d) ℤ) (K d)
  apply inj
  have k := key κ T hR
  have e : ∀ v, Sub v T → T' v = aeval (F κ T) (N κ v) := fun v hv => k _ v hv le_rfl
  have h := congrArg id (show T' (c j) * T' (c' (κ s)) = T' (c' j) * T' (c (κ s)) by
    rw [e _ (hc.of_node j), e _ (hc'.of_node _), e _ (hc'.of_node j), e _ (hc.of_node _),
      ← map_mul, ← map_mul, hR s c c' hc hc' j])
  simpa [T', map_mul] using h

/-- Setting every non-downward label to zero turns `t` into `N`. -/
noncomputable def φ : MvPolynomial (L d) ℤ →ₐ[ℤ] MvPolynomial (L d) ℤ :=
  aeval fun ℓ => if ℓ.2 = κ ℓ.1 then X ℓ else 0

theorem φ_t (v : Tree d) : φ κ (t v) = N κ v := by
  induction v with
  | leaf => simp [t, N]
  | node s c ih =>
    simp only [t, N, map_sum, map_mul, φ, aeval_X]
    rw [Finset.sum_eq_single (κ s)]
    · simp only [ite_true]; rw [← ih]; rfl
    · intro j _ hj; simp [hj]
    · simp

/-- The converse (Proposition 3 of the paper): balanced staged trees are regular. -/
theorem regular_of_balanced (hB : Balanced κ T) : Regular κ T := by
  intro s c c' hc hc' j
  have := congrArg (φ κ) (hB s c c' hc hc' j)
  simpa [map_mul, φ_t] using this

theorem regular_iff_balanced : Regular κ T ↔ Balanced κ T :=
  ⟨balanced_of_regular κ T, regular_of_balanced κ T⟩

end main
end STG
