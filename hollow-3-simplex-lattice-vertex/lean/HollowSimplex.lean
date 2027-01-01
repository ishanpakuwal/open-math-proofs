import Mathlib

/-!
# A rational hollow 3-simplex with a lattice vertex and lattice width 25/8

Answers the question in G. Codenotti and F. Santos, "Hollow polytopes of large width",
Proc. AMS 148 (2020), §4 (arXiv 1812.00916): "We do not know whether [a rational hollow simplex
with the origin as a vertex and of width larger than its dimension] exists in dimension three."

`S = conv{0, v₁, v₂, v₃}` with `v₁ = (-9,-26,4)/8`, `v₂ = (9,-13,-3)/8`, `v₃ = (16,-14,23)/8`.

AI-assisted proof (Claude).
-/

namespace HollowSimplex

open Set

abbrev V := Fin 3 → ℝ

noncomputable def v0 : V := ![0, 0, 0]
noncomputable def v1 : V := ![-9/8, -26/8, 4/8]
noncomputable def v2 : V := ![9/8, -13/8, -3/8]
noncomputable def v3 : V := ![16/8, -14/8, 23/8]

/-- The simplex. -/
noncomputable def S : Set V := convexHull ℝ {v0, v1, v2, v3}

/-- An integer point of `ℝ³`. -/
def pt (z : Fin 3 → ℤ) : V := fun i => (z i : ℝ)

/-- The linear functional given by an integer vector. -/
def lf (f : Fin 3 → ℤ) (x : V) : ℝ := ∑ i, (f i : ℝ) * x i

/-- Width of a set in direction `f`: `sup f - inf f`. -/
noncomputable def widthIn (K : Set V) (f : Fin 3 → ℤ) : ℝ :=
  sSup (lf f '' K) - sInf (lf f '' K)

/-- Lattice width: infimum over nonzero integer functionals. -/
noncomputable def latticeWidth (K : Set V) : ℝ :=
  sInf {w | ∃ f : Fin 3 → ℤ, f ≠ 0 ∧ w = widthIn K f}

/-! ### Facet functionals -/

def l1 (x : V) : ℝ := -(341 * x 0 + 255 * x 1 - 82 * x 2)
def l2 (x : V) : ℝ := 2 * x 0 - x 1 - 2 * x 2
def l3 (x : V) : ℝ := 130 * x 0 + 9 * x 1 + 351 * x 2
def l0 (x : V) : ℝ := 10027 - 2648 * x 0 + 4136 * x 1 + 872 * x 2

def P : Set V := {x | 0 ≤ l0 x ∧ 0 ≤ l1 x ∧ 0 ≤ l2 x ∧ 0 ≤ l3 x}

lemma P_convex : Convex ℝ P := by
  intro x hx y hy a b ha hb hab
  simp only [P, mem_ofPred_eq, l0, l1, l2, l3, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  obtain ⟨h0, h1, h2, h3⟩ := hx
  obtain ⟨k0, k1, k2, k3⟩ := hy
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg ha h0, mul_nonneg hb k0, mul_nonneg ha h1,
    mul_nonneg hb k1, mul_nonneg ha h2, mul_nonneg hb k2, mul_nonneg ha h3, mul_nonneg hb k3]

lemma S_sub_P : S ⊆ P := by
  apply convexHull_min _ P_convex
  intro x hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp [P, l0, l1, l2, l3, v0, v1, v2, v3] <;> norm_num

/-- If `x` is in the interior of `S` and a facet functional `ℓ = c + L` is `≥ 0` on `S` with
`L w > 0`, then `ℓ x > 0`. -/
lemma pos_of_interior {x w : V} (hx : x ∈ interior S) (ℓ : V → ℝ)
    (hℓ : ∀ y ∈ S, 0 ≤ ℓ y) (hlin : ∀ t : ℝ, ℓ (x - t • w) = ℓ x - t * ℓ' ) (hpos : 0 < ℓ') :
    0 < ℓ x := by
  have hS : S ∈ nhds x := mem_interior_iff_mem_nhds.mp hx
  have hc : Filter.Tendsto (fun t : ℝ => x - t • w) (nhdsWithin 0 (Ioi 0)) (nhds x) := by
    have : Continuous (fun t : ℝ => x - t • w) := by continuity
    have h2 := this.tendsto 0
    simp at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, htpos⟩ := ((hc.eventually hS).and self_mem_nhdsWithin).exists
  have := hℓ _ ht
  rw [hlin] at this
  have : 0 < t * ℓ' := mul_pos htpos hpos
  linarith

/-- **Hollowness**: no integer point lies in the (topological) interior of `S`. -/
theorem hollow (z : Fin 3 → ℤ) : pt z ∉ interior S := by
  intro hz
  have hP : ∀ y ∈ S, y ∈ P := fun y hy => S_sub_P hy
  have e0 := pos_of_interior hz l0 (fun y hy => (hP y hy).1) (w := ![-1, 0, 0]) (ℓ' := 2648)
    (by intro t; simp [l0]; ring) (by norm_num)
  have e1 := pos_of_interior hz l1 (fun y hy => (hP y hy).2.1) (w := ![-1, 0, 0]) (ℓ' := 341)
    (by intro t; simp [l1]; ring) (by norm_num)
  have e2 := pos_of_interior hz l2 (fun y hy => (hP y hy).2.2.1) (w := ![1, 0, 0]) (ℓ' := 2)
    (by intro t; simp [l2]; ring) (by norm_num)
  have e3 := pos_of_interior hz l3 (fun y hy => (hP y hy).2.2.2) (w := ![1, 0, 0]) (ℓ' := 130)
    (by intro t; simp [l3]; ring) (by norm_num)
  simp only [l0, l1, l2, l3, pt] at e0 e1 e2 e3
  have i0 : (0 : ℤ) < 10027 - 2648 * z 0 + 4136 * z 1 + 872 * z 2 := by exact_mod_cast e0
  have i1 : (0 : ℤ) < -(341 * z 0 + 255 * z 1 - 82 * z 2) := by exact_mod_cast e1
  have i2 : (0 : ℤ) < 2 * z 0 - z 1 - 2 * z 2 := by exact_mod_cast e2
  have i3 : (0 : ℤ) < 130 * z 0 + 9 * z 1 + 351 * z 2 := by exact_mod_cast e3
  have b1 : -2 < z 0 := by linarith
  have b2 : z 0 < 2 := by linarith
  have b3 : -4 < z 1 := by linarith
  have b4 : z 1 < 0 := by linarith
  have b5 : -1 < z 2 := by linarith
  have b6 : z 2 < 3 := by linarith
  clear e0 e1 e2 e3 hz hP
  generalize z 0 = a at *
  generalize z 1 = b at *
  generalize z 2 = c at *
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

/-! ### Lattice width -/

lemma lf_apply (f : Fin 3 → ℤ) (x : V) :
    lf f x = (f 0 : ℝ) * x 0 + (f 1 : ℝ) * x 1 + (f 2 : ℝ) * x 2 := by
  simp [lf, Fin.sum_univ_three]

lemma S_compact : IsCompact S := by
  unfold S; exact (Set.toFinite ({v0, v1, v2, v3} : Set V)).isCompact_convexHull (𝕜 := ℝ)

lemma lf_cont (f : Fin 3 → ℤ) : Continuous (lf f) := by
  unfold lf; fun_prop

lemma bdd (f : Fin 3 → ℤ) : BddAbove (lf f '' S) ∧ BddBelow (lf f '' S) :=
  ⟨(S_compact.image (lf_cont f)).bddAbove, (S_compact.image (lf_cont f)).bddBelow⟩

lemma le_conv (f : Fin 3 → ℤ) (M : ℝ) : Convex ℝ {x : V | lf f x ≤ M} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, lf_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  have e : (f 0 : ℝ) * (a * x 0 + b * y 0) + (f 1 : ℝ) * (a * x 1 + b * y 1) + (f 2 : ℝ) * (a * x 2 + b * y 2)
      = a * ((f 0 : ℝ) * x 0 + (f 1 : ℝ) * x 1 + (f 2 : ℝ) * x 2)
        + b * ((f 0 : ℝ) * y 0 + (f 1 : ℝ) * y 1 + (f 2 : ℝ) * y 2) := by ring
  rw [e]
  have hM : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

lemma ge_conv (f : Fin 3 → ℤ) (M : ℝ) : Convex ℝ {x : V | M ≤ lf f x} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, lf_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  have e : (f 0 : ℝ) * (a * x 0 + b * y 0) + (f 1 : ℝ) * (a * x 1 + b * y 1) + (f 2 : ℝ) * (a * x 2 + b * y 2)
      = a * ((f 0 : ℝ) * x 0 + (f 1 : ℝ) * x 1 + (f 2 : ℝ) * x 2)
        + b * ((f 0 : ℝ) * y 0 + (f 1 : ℝ) * y 1 + (f 2 : ℝ) * y 2) := by ring
  rw [e]
  have hM : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

lemma verts_sub : ({v0, v1, v2, v3} : Set V) ⊆ S := subset_convexHull ℝ _

/-- Integer core: for a nonzero `(p,q,r)`, some two of the values
`0, A, B, C` (which are `8 f·vᵢ`) differ by at least 25. -/
lemma int_core (p q r : ℤ) (h : ¬(p = 0 ∧ q = 0 ∧ r = 0)) :
    let A := -9*p - 26*q + 4*r; let B := 9*p - 13*q - 3*r; let C := 16*p - 14*q + 23*r
    25 ≤ A ∨ 25 ≤ -A ∨ 25 ≤ B ∨ 25 ≤ -B ∨ 25 ≤ C ∨ 25 ≤ -C ∨ 25 ≤ A - B ∨ 25 ≤ B - A ∨
    25 ≤ A - C ∨ 25 ≤ C - A ∨ 25 ≤ B - C ∨ 25 ≤ C - B := by
  intro A B C
  by_contra hc
  simp only [not_or, not_le] at hc
  obtain ⟨a1, a2, b1, b2, c1, c2, _, _, _, _, _, _⟩ := hc
  simp only [A, B, C] at *
  have hp1 : -3 ≤ p := by omega
  have hp2 : p ≤ 3 := by omega
  have hq1 : -2 ≤ q := by omega
  have hq2 : q ≤ 2 := by omega
  have hr1 : -3 ≤ r := by omega
  have hr2 : r ≤ 3 := by omega
  interval_cases p <;> interval_cases q <;> interval_cases r <;> omega

lemma val0 (f : Fin 3 → ℤ) : lf f v0 = 0 := by simp [lf_apply, v0]
lemma val1 (f : Fin 3 → ℤ) : 8 * lf f v1 = ((-9 * f 0 - 26 * f 1 + 4 * f 2 : ℤ) : ℝ) := by
  simp [lf_apply, v1]; ring
lemma val2 (f : Fin 3 → ℤ) : 8 * lf f v2 = ((9 * f 0 - 13 * f 1 - 3 * f 2 : ℤ) : ℝ) := by
  simp [lf_apply, v2]; ring
lemma val3 (f : Fin 3 → ℤ) : 8 * lf f v3 = ((16 * f 0 - 14 * f 1 + 23 * f 2 : ℤ) : ℝ) := by
  simp [lf_apply, v3]; ring

lemma width_of_pair (f : Fin 3 → ℤ) (s t : V) (hs : s ∈ S) (ht : t ∈ S)
    (h : 25 / 8 ≤ lf f s - lf f t) : 25 / 8 ≤ widthIn S f := by
  have h1 : lf f s ≤ sSup (lf f '' S) := le_csSup (bdd f).1 ⟨s, hs, rfl⟩
  have h2 : sInf (lf f '' S) ≤ lf f t := csInf_le (bdd f).2 ⟨t, ht, rfl⟩
  unfold widthIn; linarith

/-- **Width lower bound**: every nonzero integer functional has width at least `25/8` on `S`. -/
theorem width_ge (f : Fin 3 → ℤ) (hf : f ≠ 0) : 25 / 8 ≤ widthIn S f := by
  have hnz : ¬(f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0) := by
    rintro ⟨h0, h1, h2⟩; apply hf; funext i; fin_cases i <;> simp [h0, h1, h2]
  have m0 : v0 ∈ S := verts_sub (by simp)
  have m1 : v1 ∈ S := verts_sub (by simp)
  have m2 : v2 ∈ S := verts_sub (by simp)
  have m3 : v3 ∈ S := verts_sub (by simp)
  have e0 := val0 f; have e1 := val1 f; have e2 := val2 f; have e3 := val3 f
  rcases int_core (f 0) (f 1) (f 2) hnz with h | h | h | h | h | h | h | h | h | h | h | h
  · have : (25 : ℝ) ≤ ((-9 * f 0 - 26 * f 1 + 4 * f 2 : ℤ) : ℝ) := by exact_mod_cast h
    exact width_of_pair f v1 v0 m1 m0 (by linarith)
  · have : (25 : ℝ) ≤ -((-9 * f 0 - 26 * f 1 + 4 * f 2 : ℤ) : ℝ) := by exact_mod_cast h
    exact width_of_pair f v0 v1 m0 m1 (by linarith)
  · have : (25 : ℝ) ≤ ((9 * f 0 - 13 * f 1 - 3 * f 2 : ℤ) : ℝ) := by exact_mod_cast h
    exact width_of_pair f v2 v0 m2 m0 (by linarith)
  · have : (25 : ℝ) ≤ -((9 * f 0 - 13 * f 1 - 3 * f 2 : ℤ) : ℝ) := by exact_mod_cast h
    exact width_of_pair f v0 v2 m0 m2 (by linarith)
  · have : (25 : ℝ) ≤ ((16 * f 0 - 14 * f 1 + 23 * f 2 : ℤ) : ℝ) := by exact_mod_cast h
    exact width_of_pair f v3 v0 m3 m0 (by linarith)
  · have : (25 : ℝ) ≤ -((16 * f 0 - 14 * f 1 + 23 * f 2 : ℤ) : ℝ) := by exact_mod_cast h
    exact width_of_pair f v0 v3 m0 m3 (by linarith)
  · have : (25 : ℝ) ≤ ((-9 * f 0 - 26 * f 1 + 4 * f 2 : ℤ) : ℝ) - ((9 * f 0 - 13 * f 1 - 3 * f 2 : ℤ) : ℝ) := by
      exact_mod_cast h
    exact width_of_pair f v1 v2 m1 m2 (by linarith)
  · have : (25 : ℝ) ≤ ((9 * f 0 - 13 * f 1 - 3 * f 2 : ℤ) : ℝ) - ((-9 * f 0 - 26 * f 1 + 4 * f 2 : ℤ) : ℝ) := by
      exact_mod_cast h
    exact width_of_pair f v2 v1 m2 m1 (by linarith)
  · have : (25 : ℝ) ≤ ((-9 * f 0 - 26 * f 1 + 4 * f 2 : ℤ) : ℝ) - ((16 * f 0 - 14 * f 1 + 23 * f 2 : ℤ) : ℝ) := by
      exact_mod_cast h
    exact width_of_pair f v1 v3 m1 m3 (by linarith)
  · have : (25 : ℝ) ≤ ((16 * f 0 - 14 * f 1 + 23 * f 2 : ℤ) : ℝ) - ((-9 * f 0 - 26 * f 1 + 4 * f 2 : ℤ) : ℝ) := by
      exact_mod_cast h
    exact width_of_pair f v3 v1 m3 m1 (by linarith)
  · have : (25 : ℝ) ≤ ((9 * f 0 - 13 * f 1 - 3 * f 2 : ℤ) : ℝ) - ((16 * f 0 - 14 * f 1 + 23 * f 2 : ℤ) : ℝ) := by
      exact_mod_cast h
    exact width_of_pair f v2 v3 m2 m3 (by linarith)
  · have : (25 : ℝ) ≤ ((16 * f 0 - 14 * f 1 + 23 * f 2 : ℤ) : ℝ) - ((9 * f 0 - 13 * f 1 - 3 * f 2 : ℤ) : ℝ) := by
      exact_mod_cast h
    exact width_of_pair f v3 v2 m3 m2 (by linarith)

/-- The direction `(1,-1,-1)`. -/
def f₀ : Fin 3 → ℤ := ![1, -1, -1]

theorem width_f₀ : widthIn S f₀ ≤ 25 / 8 := by
  have hup : S ⊆ {x | lf f₀ x ≤ 25 / 8} := by
    apply convexHull_min _ (le_conv f₀ _)
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [lf_apply, f₀, v0, v1, v2, v3] <;> norm_num
  have hlo : S ⊆ {x | 0 ≤ lf f₀ x} := by
    apply convexHull_min _ (ge_conv f₀ _)
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [lf_apply, f₀, v0, v1, v2, v3] <;> norm_num
  have hne : (lf f₀ '' S).Nonempty := ⟨_, v0, verts_sub (by simp), rfl⟩
  have h1 : sSup (lf f₀ '' S) ≤ 25 / 8 := csSup_le hne (by rintro _ ⟨x, hx, rfl⟩; exact hup hx)
  have h2 : 0 ≤ sInf (lf f₀ '' S) := le_csInf hne (by rintro _ ⟨x, hx, rfl⟩; exact hlo hx)
  unfold widthIn; linarith

/-- **Main theorem.** `S` is the convex hull of the origin and three rational points, it has no
integer point in its interior, and its lattice width is exactly `25/8 > 3`. -/
theorem main : (∀ z : Fin 3 → ℤ, pt z ∉ interior S) ∧ latticeWidth S = 25 / 8 ∧
    (3 : ℝ) < latticeWidth S := by
  have hlw : latticeWidth S = 25 / 8 := by
    have hf0 : f₀ ≠ 0 := by intro h; have := congrFun h 0; simp [f₀] at this
    unfold latticeWidth
    set W : Set ℝ := {w | ∃ f : Fin 3 → ℤ, f ≠ 0 ∧ w = widthIn S f} with hW
    have hmem : widthIn S f₀ ∈ W := ⟨f₀, hf0, rfl⟩
    have hlb : ∀ w ∈ W, 25 / 8 ≤ w := by
      rintro _ ⟨f, hf, rfl⟩; exact width_ge f hf
    apply le_antisymm
    · exact le_trans (csInf_le ⟨25 / 8, hlb⟩ hmem) width_f₀
    · exact le_csInf ⟨_, hmem⟩ hlb
  exact ⟨hollow, hlw, by rw [hlw]; norm_num⟩

end HollowSimplex
