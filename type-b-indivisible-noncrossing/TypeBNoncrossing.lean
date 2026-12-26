import Mathlib

/-!
# Type B k-indivisible noncrossing partitions (Mühle–Nadeau–Williams, Conjectures 8.2 and 8.3)

AI-assisted proof (Claude)

The hyperoctahedral group `B_N`, `N = k n`, is realised as the permutations of `ℤ/2N` commuting with
`nu : a ↦ a + N`; the Coxeter element is `cc : a ↦ a + 1`, and `tt` is the factorization
`t = (s₀⋯s_{k-1})(s_k⋯s_{2k-1})⋯`. `Orb` is the Hurwitz orbit of `t`, `Pref` the set of prefixes, `leT` the absolute
order, `Chains` the multichains.

The main theorem is `TypeB.main`. Its only hypothesis from the literature is `KrattenthalerMuller N`
(Krattenthaler and Müller, Trans. AMS 362 (2010), Theorem 7(i), the type `B` decomposition numbers).
Everything else, including transitivity of the Hurwitz action (`TypeB.transitive`), is proved here.
-/

section Part1
open Equiv Finset

namespace TypeB
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Fixed spaces: `ell σ` is the number of points minus the number of cycles -/

def Fx (σ : Perm V) : Submodule ℚ (V → ℚ) where
  carrier := {φ | ∀ z, φ (σ z) = φ z}
  add_mem' := fun {a b} ha hb z => by simp only [Pi.add_apply]; rw [ha z, hb z]
  zero_mem' := fun _ => rfl
  smul_mem' := fun c a ha z => by simp only [Pi.smul_apply]; rw [ha z]

lemma mem_Fx {σ : Perm V} {φ : V → ℚ} : φ ∈ Fx σ ↔ ∀ z, φ (σ z) = φ z := Iff.rfl

noncomputable def ell (σ : Perm V) : ℕ := Fintype.card V - Module.finrank ℚ (Fx σ)

lemma ell_add (σ : Perm V) : Module.finrank ℚ (Fx σ) + ell σ = Fintype.card V := by
  have h := Submodule.finrank_le (Fx σ)
  rw [Module.finrank_fintype_fun_eq_card] at h
  unfold ell; omega

lemma inf_le_mul (σ τ : Perm V) : Fx σ ⊓ Fx τ ≤ Fx (σ * τ) := by
  rintro φ ⟨h1, h2⟩ z
  rw [Perm.mul_apply, h1, h2]

lemma inf_dim (σ τ : Perm V) : Fintype.card V ≤ Module.finrank ℚ ↥(Fx σ ⊓ Fx τ) + ell σ + ell τ := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Fx σ) (Fx τ)
  have h2 := Submodule.finrank_le (Fx σ ⊔ Fx τ)
  rw [Module.finrank_fintype_fun_eq_card] at h2
  have := ell_add σ; have := ell_add τ
  omega

lemma ell_mul (σ τ : Perm V) : ell (σ * τ) ≤ ell σ + ell τ := by
  have h := inf_dim σ τ
  have h2 := Submodule.finrank_mono (inf_le_mul σ τ)
  have := ell_add (σ * τ)
  omega

/-- if lengths add up, every invariant set of the product is invariant under the factors -/
lemma inv_of_add {σ τ : Perm V} (h : ell σ + ell τ ≤ ell (σ * τ)) {I : Set V} (hI : ∀ z, (σ * τ) z ∈ I ↔ z ∈ I) :
    (∀ z, σ z ∈ I ↔ z ∈ I) ∧ (∀ z, τ z ∈ I ↔ z ∈ I) := by
  classical
  have h1 := inf_dim σ τ
  have h2 := ell_add (σ * τ)
  have e : Fx σ ⊓ Fx τ = Fx (σ * τ) := Submodule.eq_of_le_of_finrank_le (inf_le_mul σ τ) (by omega)
  have hφ : (fun z => if z ∈ I then (1 : ℚ) else 0) ∈ Fx (σ * τ) := fun z => by simp only [hI z]
  rw [← e] at hφ
  constructor
  · intro z
    have := hφ.1 z
    simp only at this
    by_cases a : σ z ∈ I <;> by_cases b : z ∈ I <;> simp_all
  · intro z
    have := hφ.2 z
    simp only at this
    by_cases a : τ z ∈ I <;> by_cases b : z ∈ I <;> simp_all

lemma ell_one : ell (1 : Perm V) = 0 := by
  have : Fx (1 : Perm V) = ⊤ := by ext φ; simp [mem_Fx]
  unfold ell; rw [this, finrank_top, Module.finrank_fintype_fun_eq_card, Nat.sub_self]

lemma ell_conj_le (g σ : Perm V) : ell (g * σ * g⁻¹) ≤ ell σ := by
  let f : (V → ℚ) →ₗ[ℚ] (V → ℚ) := LinearMap.funLeft ℚ ℚ (⇑(g⁻¹))
  have hf : Function.Injective f := LinearMap.funLeft_injective_of_surjective _ _ _ (g⁻¹).surjective
  have h1 : (Fx σ).map f ≤ Fx (g * σ * g⁻¹) := by
    rintro _ ⟨φ, hφ, rfl⟩ z
    have e : g⁻¹ ((g * σ * g⁻¹) z) = σ (g⁻¹ z) := by simp [Perm.mul_apply]
    change φ (g⁻¹ ((g * σ * g⁻¹) z)) = φ (g⁻¹ z)
    rw [e]; exact hφ _
  have h2 := Submodule.finrank_mono h1
  rw [← (Submodule.equivMapOfInjective f hf (Fx σ)).finrank_eq] at h2
  have := ell_add σ; have := ell_add (g * σ * g⁻¹)
  omega

lemma ell_conj (g σ : Perm V) : ell (g * σ * g⁻¹) = ell σ := by
  refine le_antisymm (ell_conj_le g σ) ?_
  have := ell_conj_le g⁻¹ (g * σ * g⁻¹)
  rwa [show g⁻¹ * (g * σ * g⁻¹) * g⁻¹⁻¹ = σ by group] at this

lemma ell_swap (x y : V) : ell (swap x y) ≤ 1 := by
  let f : (V → ℚ) →ₗ[ℚ] ℚ := (LinearMap.proj x : (V → ℚ) →ₗ[ℚ] ℚ) - LinearMap.proj y
  have h1 : LinearMap.ker f ≤ Fx (swap x y) := by
    intro φ hφ z
    have : φ x = φ y := sub_eq_zero.1 hφ
    rcases eq_or_ne z x with rfl | h
    · rw [swap_apply_left, this]
    rcases eq_or_ne z y with rfl | h'
    · rw [swap_apply_right, this]
    rw [swap_apply_of_ne_of_ne h h']
  have h2 := Submodule.finrank_mono h1
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  have h4 := Submodule.finrank_le (LinearMap.range f)
  rw [Module.finrank_fintype_fun_eq_card] at h3
  rw [Module.finrank_self] at h4
  have := ell_add (swap x y)
  omega

/-! ### Cycles given by lists -/

lemma ell_formPerm (l : List V) : ell l.formPerm ≤ l.length - 1 := by
  induction l with
  | nil => simp [ell_one]
  | cons a t ih =>
    cases t with
    | nil => simp [ell_one]
    | cons b t =>
      rw [List.formPerm_cons_cons]
      refine (ell_mul _ _).trans ?_
      have := ell_swap a b
      simp only [List.length_cons] at ih ⊢
      omega

lemma chain_inv {I : Set V} : ∀ (l : List V), l.length - 1 ≤ ell l.formPerm → (∀ z, l.formPerm z ∈ I ↔ z ∈ I) →
    ∀ a ∈ l, ∀ b ∈ l, a ∈ I ↔ b ∈ I
  | [], _, _ => by simp
  | [a], _, _ => by simp
  | a :: b :: t, h, hI => by
    rw [List.formPerm_cons_cons] at h hI
    have h1 := ell_swap a b
    have h2 := ell_formPerm (b :: t)
    have h3 := ell_mul (swap a b) (b :: t).formPerm
    simp only [List.length_cons] at h h2
    obtain ⟨i1, i2⟩ := inv_of_add (by omega) hI
    have ih := chain_inv (b :: t) (by simp only [List.length_cons]; omega) i2
    have hab : a ∈ I ↔ b ∈ I := by have := i1 b; rwa [swap_apply_right] at this
    have key : ∀ z ∈ a :: b :: t, z ∈ I ↔ b ∈ I := by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hab
      · exact ih z hz b (by simp)
    intro x hx y hy
    rw [key x hx, key y hy]

lemma formPerm_snoc (l : List V) (x y : V) : (l ++ [x, y]).formPerm = (l ++ [x]).formPerm * swap x y := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      simp only [List.cons_append, List.formPerm_cons_cons] at ih ⊢
      rw [ih, mul_assoc]

lemma formPerm_conj (g : Perm V) (l : List V) : (l.map g).formPerm = g * l.formPerm * g⁻¹ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      simp only [List.map_cons, List.formPerm_cons_cons] at ih ⊢
      have : swap (g a) (g b) = g * swap a b * g⁻¹ := Equiv.swap_apply_apply g a b
      rw [ih, this]; group

/-- a cycle together with its negative -/
def pr (ν : Perm V) (l : List V) : Perm V := l.formPerm * (l.map ν).formPerm

def Paired (ν : Perm V) (k : ℕ) (f : Perm V) : Prop :=
  ∃ l : List V, l.length = k + 1 ∧ (l ++ l.map ν).Nodup ∧ f = pr ν l

def Bal (ν : Perm V) (k : ℕ) (f : Perm V) : Prop :=
  ∃ l : List V, l.length = k ∧ (l ++ l.map ν).Nodup ∧ f = (l ++ l.map ν).formPerm

lemma ell_pr (ν : Perm V) (l : List V) : ell (pr ν l) ≤ 2 * (l.length - 1) := by
  have h1 := ell_formPerm l
  have h2 := ell_formPerm (l.map ν)
  rw [List.length_map] at h2
  have := ell_mul l.formPerm (l.map ν).formPerm
  unfold pr; omega

lemma ell_bal {ν : Perm V} {k : ℕ} {f : Perm V} (h : Bal ν k f) : ell f ≤ 2 * k - 1 := by
  obtain ⟨l, h1, _, rfl⟩ := h
  have := ell_formPerm (l ++ l.map ν)
  simp only [List.length_append, List.length_map, h1] at this
  omega

lemma formPerm_comm {l l' : List V} (h : l.Disjoint l') : l.formPerm * l'.formPerm = l'.formPerm * l.formPerm := by
  have : Perm.Disjoint l.formPerm l'.formPerm := by
    intro z
    by_cases hz : z ∈ l
    · exact .inr (List.formPerm_apply_of_notMem (h hz))
    · exact .inl (List.formPerm_apply_of_notMem hz)
  exact this.commute

lemma pr_neg {ν : Perm V} (hν : ν * ν = 1) {l : List V} (h : (l ++ l.map ν).Nodup) : pr ν (l.map ν) = pr ν l := by
  have hh : (l.map ν).map ν = l := by
    rw [List.map_map]
    have : (ν ∘ ν : V → V) = id := by funext z; exact congrArg (fun g : Perm V => g z) hν
    rw [this, List.map_id]
  unfold pr
  rw [hh, formPerm_comm]
  exact (List.nodup_append'.1 h).2.2.symm

/-! ### Hurwitz moves -/

section Hurwitz
variable {G : Type*} [Group G]

inductive Step : List G → List G → Prop
  | mk (l₁ : List G) (a b : G) (l₂ : List G) : Step (l₁ ++ a :: b :: l₂) (l₁ ++ b :: (b⁻¹ * a * b) :: l₂)

/-- Hurwitz equivalence: generated by `(…, a, b, …) ↦ (…, b, b⁻¹ab, …)` and its inverse -/
def Hur : List G → List G → Prop := Relation.EqvGen Step

lemma Hur.refl (l : List G) : Hur l l := Relation.EqvGen.refl l
lemma Hur.symm {l l' : List G} (h : Hur l l') : Hur l' l := Relation.EqvGen.symm _ _ h
lemma Hur.trans {l l' l'' : List G} (h : Hur l l') (h' : Hur l' l'') : Hur l l'' := Relation.EqvGen.trans _ _ _ h h'

/-- a property of lists kept by both kinds of moves is constant on orbits -/
lemma Hur.invariant {p : List G → Prop} (hp : ∀ l₁ a b l₂, p (l₁ ++ a :: b :: l₂) ↔ p (l₁ ++ b :: (b⁻¹ * a * b) :: l₂))
    {l l' : List G} (h : Hur l l') : p l ↔ p l' := by
  induction h with
  | rel _ _ h => obtain ⟨l₁, a, b, l₂⟩ := h; exact hp _ _ _ _
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2

lemma Hur.prod_eq {l l' : List G} (h : Hur l l') : l.prod = l'.prod :=
  ((Hur.invariant (p := fun x => x.prod = l.prod) (fun l₁ a b l₂ => by
    simp only [List.prod_append, List.prod_cons]
    rw [show b * (b⁻¹ * a * b * l₂.prod) = a * (b * l₂.prod) by group]) h).1 rfl).symm

lemma Hur.append_left (m : List G) {l l' : List G} (h : Hur l l') : Hur (m ++ l) (m ++ l') := by
  induction h with
  | rel _ _ h => obtain ⟨l₁, a, b, l₂⟩ := h; rw [← List.append_assoc, ← List.append_assoc]; exact Relation.EqvGen.rel _ _ ⟨_, _, _, _⟩
  | refl => exact Hur.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2

lemma Hur.append_right (m : List G) {l l' : List G} (h : Hur l l') : Hur (l ++ m) (l' ++ m) := by
  induction h with
  | rel _ _ h => obtain ⟨l₁, a, b, l₂⟩ := h; simp only [List.append_assoc, List.cons_append]; exact Relation.EqvGen.rel _ _ ⟨_, _, _, _⟩
  | refl => exact Hur.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2

/-- moving a factor to the end unchanged -/
lemma move_end (f : G) (l : List G) : Hur (f :: l) (l.map (fun b => f * b * f⁻¹) ++ [f]) := by
  induction l with
  | nil => exact Hur.refl _
  | cons b t ih =>
    have h1 : Hur (f :: b :: t) ((f * b * f⁻¹) :: f :: t) := by
      have := Step.mk [] (f * b * f⁻¹) f t
      rw [show f⁻¹ * (f * b * f⁻¹) * f = b by group] at this
      exact Hur.symm (Relation.EqvGen.rel _ _ this)
    exact h1.trans (ih.append_left [f * b * f⁻¹])

lemma move_end' (f : G) (l : List G) : Hur (f :: l) (l ++ [l.prod⁻¹ * f * l.prod]) := by
  induction l generalizing f with
  | nil => simpa using Hur.refl [f]
  | cons b t ih =>
    have h1 : Hur (f :: b :: t) (b :: (b⁻¹ * f * b) :: t) := Relation.EqvGen.rel _ _ (Step.mk [] f b t)
    refine h1.trans ?_
    have := (ih (b⁻¹ * f * b)).append_left [b]
    simpa [mul_assoc] using this

lemma rotate_aux (l₁ l₂ : List G) : Hur (l₁ ++ l₂) (l₂ ++ l₁.map (fun a => (l₁ ++ l₂).prod⁻¹ * a * (l₁ ++ l₂).prod)) := by
  induction l₁ generalizing l₂ with
  | nil => simpa using Hur.refl l₂
  | cons a t ih =>
    have h1 := move_end' a (t ++ l₂)
    have e : (t ++ l₂).prod⁻¹ * a * (t ++ l₂).prod = (a :: t ++ l₂).prod⁻¹ * a * (a :: t ++ l₂).prod := by
      simp only [List.cons_append, List.prod_cons]; group
    have h2 := ih (l₂ ++ [(t ++ l₂).prod⁻¹ * a * (t ++ l₂).prod])
    have e2 : (t ++ (l₂ ++ [(t ++ l₂).prod⁻¹ * a * (t ++ l₂).prod])).prod = (a :: t ++ l₂).prod := by
      rw [← List.append_assoc]; exact (h1.prod_eq).symm
    rw [e2] at h2
    rw [List.append_assoc] at h1
    refine h1.trans (h2.trans ?_)
    rw [e]
    simpa using Hur.refl _

lemma rotate (l : List G) : Hur l (l.map (fun a => l.prod⁻¹ * a * l.prod)) := by
  simpa using rotate_aux l []

end Hurwitz
end TypeB
end Part1

section Part2
open Equiv Finset

namespace TypeB
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `c` is one cycle of `2m` points, listed by `P : ℤ → V`, `ν` is the half turn, and `c` fixes all other points -/
structure Cyc (ν c : Perm V) (m : ℕ) (P : ℤ → V) : Prop where
  pos : 0 < m
  inv : ν * ν = 1
  comm : ν * c = c * ν
  inj : ∀ i j, P i = P j ↔ (2 * m : ℤ) ∣ i - j
  step : ∀ i, c (P i) = P (i + 1)
  neg : ∀ i, ν (P i) = P (i + m)
  fix : ∀ z, (∀ i, z ≠ P i) → c z = z

/-- a permutation mapping a finite set to itself keeps it invariant -/
lemma inv_of_maps {σ : Perm V} {I : Set V} (h : ∀ z ∈ I, σ z ∈ I) (z : V) : σ z ∈ I ↔ z ∈ I := by
  refine ⟨fun hz => ?_, h z⟩
  have h1 : σ '' I = I := Set.eq_of_subset_of_ncard_le (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)
    (by rw [Set.ncard_image_of_injective _ σ.injective]) (Set.toFinite _)
  obtain ⟨y, hy, e⟩ := h1.symm ▸ hz
  exact σ.injective e ▸ hy

/-- the last edge `x → x'` of the cycle is cut off: the other points stay together -/
lemma cut {ν Y : Perm V} {l : List V} {x x' : V} (hn : ((l ++ [x, x']) ++ (l ++ [x, x']).map ν).Nodup)
    (ht : ell Y + 2 * (l.length + 1) ≤ ell (Y * pr ν (l ++ [x, x']))) {I : Set V}
    (hI : ∀ z, (Y * pr ν (l ++ [x, x']) * (swap x x' * swap (ν x) (ν x'))) z ∈ I ↔ z ∈ I) :
    (∀ z ∈ l, z ∈ I ↔ x ∈ I) ∧ (∀ z ∈ l, ν z ∈ I ↔ ν x ∈ I) := by
  have hd := (List.nodup_append'.1 hn)
  have hxx : x ≠ x' := by
    have := (List.nodup_append'.1 hd.1).2.1
    simpa using this
  have hxx' : ν x ≠ ν x' := fun h => hxx (ν.injective h)
  have hdis := hd.2.2
  have e1 : pr ν (l ++ [x, x']) = pr ν (l ++ [x]) * (swap x x' * swap (ν x) (ν x')) := by
    unfold pr
    rw [formPerm_snoc]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [formPerm_snoc]
    have : swap x x' * (l.map ν ++ [ν x]).formPerm = (l.map ν ++ [ν x]).formPerm * swap x x' := by
      have h : ([x, x'] : List V).Disjoint (l.map ν ++ [ν x]) := by
        intro z hz hz'
        refine hdis (a := z) ?_ ?_
        · simp only [List.mem_append]; exact .inr hz
        · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_cons] at hz' ⊢; tauto
      have := formPerm_comm h
      simpa using this
    calc _ = (l ++ [x]).formPerm * (swap x x' * (l.map ν ++ [ν x]).formPerm) * swap (ν x) (ν x') := by simp only [mul_assoc]
      _ = _ := by rw [this]; simp only [mul_assoc]
  have e2 : (swap x x' * swap (ν x) (ν x')) * (swap x x' * swap (ν x) (ν x')) = 1 := by
    have h : ([x, x'] : List V).Disjoint [ν x, ν x'] := by
      intro z hz hz'
      refine hdis (a := z) ?_ ?_
      · simp only [List.mem_append]; exact .inr hz
      · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil]; exact .inr hz'
    have := formPerm_comm h
    simp only [List.formPerm_pair] at this
    calc _ = swap x x' * (swap (ν x) (ν x') * swap x x') * swap (ν x) (ν x') := by simp only [mul_assoc]
      _ = _ := by rw [← this, ← mul_assoc, swap_mul_self, one_mul, swap_mul_self]
  have e3 : Y * pr ν (l ++ [x, x']) * (swap x x' * swap (ν x) (ν x')) = Y * pr ν (l ++ [x]) := by
    rw [e1, mul_assoc, mul_assoc, e2, mul_one]
  rw [e3] at hI
  have l1 : ell (Y * pr ν (l ++ [x, x'])) ≤ ell (Y * pr ν (l ++ [x])) + 2 := by
    rw [e1, ← mul_assoc]
    refine (ell_mul _ _).trans ?_
    have := ell_mul (swap x x') (swap (ν x) (ν x'))
    have := ell_swap x x'; have := ell_swap (ν x) (ν x')
    omega
  have l2 := ell_pr ν (l ++ [x])
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at l2
  have l3 := ell_mul Y (pr ν (l ++ [x]))
  obtain ⟨_, i2⟩ := inv_of_add (by omega) hI
  have l4 := ell_formPerm (l ++ [x])
  have l5 := ell_formPerm ((l ++ [x]).map ν)
  have l6 := ell_mul (l ++ [x]).formPerm ((l ++ [x]).map ν).formPerm
  have l7 : 2 * l.length ≤ ell (pr ν (l ++ [x])) := by omega
  unfold pr at l7 i2
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.length_map] at l4 l5
  obtain ⟨i3, i4⟩ := inv_of_add (by omega) i2
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · exact chain_inv _ (by simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]; omega) i3 _ (by simp [hz]) _ (by simp)
  · exact chain_inv _ (by simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.length_map]; omega) i4 _
      (List.mem_map_of_mem (by simp [hz])) _ (List.mem_map_of_mem (by simp))

namespace Cyc
variable {ν c : Perm V} {m : ℕ} {P : ℤ → V} (C : Cyc ν c m P)
include C

lemma nn (z : V) : ν (ν z) = z := congrArg (fun g : Perm V => g z) C.inv

lemma inj_of {i j : ℤ} (h : P i = P j) (h1 : i - j < 2 * m) (h2 : j - i < 2 * m) : i = j := by
  obtain ⟨t, ht⟩ := (C.inj i j).1 h
  have hm : (0 : ℤ) < m := by exact_mod_cast C.pos
  have : t = 0 := by
    rcases lt_trichotomy t 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  subst this; linarith

lemma ell_c : 2 * m - 1 ≤ ell c := by
  classical
  let S : Finset V := (univ : Finset V) \ ((range (2 * m - 1)).image fun i : ℕ => P ((i : ℤ) + 1))
  have hm := C.pos
  have hc : S.card = Fintype.card V - (2 * m - 1) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_image_of_injOn, card_range]
    intro i hi j hj h
    have hi' := mem_range.1 (mem_coe.1 hi); have hj' := mem_range.1 (mem_coe.1 hj)
    have := C.inj_of h (by omega) (by omega)
    omega
  have hle : ((range (2 * m - 1)).image fun i : ℕ => P ((i : ℤ) + 1)).card ≤ Fintype.card V := card_le_univ _
  rw [card_image_of_injOn, card_range] at hle
  swap
  · intro i hi j hj h
    have hi' := mem_range.1 (mem_coe.1 hi); have hj' := mem_range.1 (mem_coe.1 hj)
    have := C.inj_of h (by omega) (by omega)
    omega
  let f : (Fx c) →ₗ[ℚ] (S → ℚ) := (LinearMap.funLeft ℚ ℚ (Subtype.val : S → V)).comp (Fx c).subtype
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨φ, hφ⟩ h
    have h1 : ∀ z ∈ S, φ z = 0 := fun z hz => congrFun h ⟨z, hz⟩
    have h0 : φ (P 0) = 0 := h1 _ (by
      simp only [S, mem_sdiff, mem_univ, true_and, mem_image, mem_range, not_exists, not_and]
      intro i hi h
      have := C.inj_of h (by omega) (by omega)
      omega)
    have h2 : ∀ i : ℕ, φ (P i) = 0 := by
      intro i
      induction i with
      | zero => exact_mod_cast h0
      | succ i ih => rw [← ih, ← hφ (P i), C.step]; push_cast; rfl
    ext z
    change φ z = 0
    by_cases hz : z ∈ S
    · exact h1 z hz
    · simp only [S, mem_sdiff, mem_univ, true_and, not_not, mem_image] at hz
      obtain ⟨i, _, rfl⟩ := hz
      exact_mod_cast h2 (i + 1)
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hc] at h
  have := ell_add c
  omega

lemma invc (z : V) : ν (c z) = c (ν z) := congrArg (fun g : Perm V => g z) C.comm

section edge
variable {Y : Perm V} {l : List V} {p q : ℤ}

lemma swaps_fix {i p q : ℤ} (h1 : P i ≠ P p) (h2 : P i ≠ P q) (h3 : P i ≠ P (p + m)) (h4 : P i ≠ P (q + m)) :
    (swap (P p) (P q) * swap (ν (P p)) (ν (P q))) (P i) = P i := by
  rw [Perm.mul_apply, C.neg, C.neg, swap_apply_of_ne_of_ne h3 h4, swap_apply_of_ne_of_ne h1 h2]

lemma ne_of {i j : ℤ} (h : i ≠ j) (h1 : i - j < 2 * m) (h2 : j - i < 2 * m) : P i ≠ P j := fun e => h (C.inj_of e h1 h2)

/-- upward edge `P p → P q`: no other point of the cycle or of its negative lies between -/
lemma asc (hY : Y * pr ν (l ++ [P p, P q]) = c) (hn : ((l ++ [P p, P q]) ++ (l ++ [P p, P q]).map ν).Nodup)
    (ht : ell Y + 2 * (l.length + 1) ≤ ell c) (h1 : p < q) (h2 : q < p + m) :
    (∀ z ∈ l ++ [P p], ∀ i, p < i → i ≤ q → z ≠ P i) ∧ (∀ z ∈ l ++ [P p], ∀ i, p < i → i ≤ q → ν z ≠ P i) := by
  let I : Set V := {z | ∃ i, p < i ∧ i ≤ q ∧ z = P i}
  have hI : ∀ z, (c * (swap (P p) (P q) * swap (ν (P p)) (ν (P q)))) z ∈ I ↔ z ∈ I := by
    apply inv_of_maps
    rintro _ ⟨i, a, b, rfl⟩
    rw [Perm.mul_apply]
    rcases eq_or_lt_of_le b with rfl | b
    · rw [Perm.mul_apply, C.neg, C.neg, swap_apply_of_ne_of_ne (C.ne_of (by omega) (by omega) (by omega)) (C.ne_of (by omega) (by omega) (by omega)),
        swap_apply_right, C.step]
      exact ⟨p + 1, by omega, by omega, rfl⟩
    · rw [C.swaps_fix (C.ne_of (by omega) (by omega) (by omega)) (C.ne_of (by omega) (by omega) (by omega))
        (C.ne_of (by omega) (by omega) (by omega)) (C.ne_of (by omega) (by omega) (by omega)), C.step]
      exact ⟨i + 1, by omega, by omega, rfl⟩
  obtain ⟨c1, c2⟩ := cut hn (by rw [hY]; exact ht) (I := I) (by rw [hY]; exact hI)
  have n1 : P p ∉ I := by
    rintro ⟨i, a, b, e⟩; exact C.ne_of (by omega) (by omega) (by omega) e
  have n2 : ν (P p) ∉ I := by
    rintro ⟨i, a, b, e⟩; rw [C.neg] at e; exact C.ne_of (by omega) (by omega) (by omega) e
  constructor
  · intro z hz i a b e
    have : z ∈ I := ⟨i, a, b, e⟩
    rcases List.mem_append.1 hz with hz | hz
    · exact n1 ((c1 z hz).1 this)
    · rw [List.mem_singleton.1 hz] at this; exact n1 this
  · intro z hz i a b e
    have : ν z ∈ I := ⟨i, a, b, e⟩
    rcases List.mem_append.1 hz with hz | hz
    · exact n2 ((c2 z hz).1 this)
    · rw [List.mem_singleton.1 hz] at this; exact n2 this

/-- downward edge `P p → P q`: all other points of the cycle lie between -/
lemma desc (hY : Y * pr ν (l ++ [P p, P q]) = c) (hn : ((l ++ [P p, P q]) ++ (l ++ [P p, P q]).map ν).Nodup)
    (ht : ell Y + 2 * (l.length + 1) ≤ ell c) (h1 : q < p) (h2 : p < q + m) :
    ∀ z ∈ l ++ [P p], ∃ i, q < i ∧ i ≤ p ∧ z = P i := by
  let I : Set V := {z | ∃ i, q < i ∧ i ≤ p ∧ z = P i}
  have hI : ∀ z, (c * (swap (P p) (P q) * swap (ν (P p)) (ν (P q)))) z ∈ I ↔ z ∈ I := by
    apply inv_of_maps
    rintro _ ⟨i, a, b, rfl⟩
    rw [Perm.mul_apply]
    rcases eq_or_lt_of_le b with rfl | b
    · rw [Perm.mul_apply, C.neg, C.neg, swap_apply_of_ne_of_ne (C.ne_of (by omega) (by omega) (by omega)) (C.ne_of (by omega) (by omega) (by omega)),
        swap_apply_left, C.step]
      exact ⟨q + 1, by omega, by omega, rfl⟩
    · rw [C.swaps_fix (C.ne_of (by omega) (by omega) (by omega)) (C.ne_of (by omega) (by omega) (by omega))
        (C.ne_of (by omega) (by omega) (by omega)) (C.ne_of (by omega) (by omega) (by omega)), C.step]
      exact ⟨i + 1, by omega, by omega, rfl⟩
  obtain ⟨c1, _⟩ := cut hn (by rw [hY]; exact ht) (I := I) (by rw [hY]; exact hI)
  have n1 : P p ∈ I := ⟨p, h1, le_rfl, rfl⟩
  intro z hz
  rcases List.mem_append.1 hz with hz | hz
  · exact (c1 z hz).2 n1
  · rw [List.mem_singleton.1 hz]; exact n1

end edge
end Cyc
end TypeB
end Part2

section Part3
open Equiv Finset

namespace TypeB
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma nodup_rot {ν : Perm V} {l l' : List V} (h : l ~r l') (hn : (l ++ l.map ν).Nodup) : (l' ++ l'.map ν).Nodup :=
  ((h.perm.append (h.perm.map ν)).nodup_iff).1 hn

lemma pr_rot {ν : Perm V} {l l' : List V} (h : l ~r l') (hn : (l ++ l.map ν).Nodup) : pr ν l' = pr ν l := by
  have h1 := List.nodup_append'.1 hn
  unfold pr
  rw [List.formPerm_eq_of_isRotated h1.1 h, List.formPerm_eq_of_isRotated h1.2.1 (h.map ν)]

lemma exists_rot {l : List V} (hl : 2 ≤ l.length) {x : V} (hx : x ∈ l) : ∃ l0 x', l ~r l0 ++ [x, x'] := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  have h1 : s ++ x :: t ~r (x :: t) ++ s := List.isRotated_append
  obtain ⟨x', w, hw⟩ : ∃ x' w, t ++ s = x' :: w := by
    cases h : t ++ s with
    | nil => simp only [List.append_eq_nil_iff] at h; simp [h.1, h.2] at hl
    | cons a b => exact ⟨a, b, rfl⟩
  refine ⟨w, x', h1.trans ?_⟩
  rw [List.cons_append, hw]
  exact List.isRotated_append (l := [x, x']) (l' := w)

lemma exists_map {α β : Type*} {f : α → β} {R : α → Prop} : ∀ {L : List β}, (∀ z ∈ L, ∃ i, R i ∧ z = f i) →
    ∃ js : List α, js.map f = L ∧ ∀ i ∈ js, R i
  | [], _ => ⟨[], rfl, by simp⟩
  | z :: L, h => by
    obtain ⟨i, hi, rfl⟩ := h z (by simp)
    obtain ⟨js, rfl, h2⟩ := exists_map (L := L) fun z hz => h z (by simp [hz])
    exact ⟨i :: js, rfl, by simpa using ⟨hi, h2⟩⟩

namespace Cyc
variable {ν c : Perm V} {m : ℕ} {P : ℤ → V} (C : Cyc ν c m P)
include C

section win
variable {Y : Perm V} {l : List V}

lemma in_range (hY : Y * pr ν l = c) (hn : (l ++ l.map ν).Nodup) (hl : 2 ≤ l.length)
    (ht : ell Y + 2 * (l.length - 1) ≤ ell c) {z : V} (hz : z ∈ l) : ∃ i, z = P i := by
  by_contra hc
  push Not at hc
  have h1 : ∀ w, (Y * pr ν l) w ∈ ({z} : Set V) ↔ w ∈ ({z} : Set V) := by
    apply inv_of_maps; rintro _ rfl; rw [hY]; exact C.fix _ hc
  have a1 := ell_pr ν l
  have a2 := ell_mul Y (pr ν l)
  rw [hY] at a2
  obtain ⟨_, h2⟩ := inv_of_add (by rw [hY]; omega) h1
  have a3 := ell_formPerm l
  have a4 := ell_formPerm (l.map ν)
  rw [List.length_map] at a4
  have a5 := ell_mul l.formPerm (l.map ν).formPerm
  unfold pr at a2 h2
  obtain ⟨h3, _⟩ := inv_of_add (by omega) h2
  have h4 := chain_inv l (by omega) h3
  have hn1 := (List.nodup_append'.1 hn).1
  match l, hl, hn1, hz, h4 with
  | a :: b :: t, _, hn1, hz, h4 =>
    have ha := (h4 a (by simp) z hz).2 rfl
    have hb := (h4 b (by simp) z hz).2 rfl
    rw [Set.mem_singleton_iff] at ha hb
    subst ha
    simp [hb] at hn1

lemma edge (hY : Y * pr ν l = c) (hn : (l ++ l.map ν).Nodup) (hl : 2 ≤ l.length)
    (ht : ell Y + 2 * (l.length - 1) ≤ ell c) {p : ℤ} (hz : P p ∈ l) :
    ∃ l0 q, l ~r l0 ++ [P p, P q] ∧ ((p < q ∧ q < p + m) ∨ (q < p ∧ p < q + m)) := by
  obtain ⟨l0, x', h⟩ := exists_rot hl hz
  have hx' : x' ∈ l := h.mem_iff.2 (by simp)
  obtain ⟨q0, rfl⟩ := C.in_range hY hn hl ht hx'
  have hn' := nodup_rot h hn
  have hm : (0 : ℤ) < m := by exact_mod_cast C.pos
  let q := p - m + (q0 - p + m) % (2 * m)
  have hq : P q0 = P q := (C.inj _ _).2 ⟨(q0 - p + m) / (2 * m), by
    have := Int.emod_add_mul_ediv (q0 - p + m) (2 * m); simp only [q]; linarith⟩
  have b1 := Int.emod_nonneg (q0 - p + m) (show (2 * m : ℤ) ≠ 0 by omega)
  have b2 := Int.emod_lt_of_pos (q0 - p + m) (show (0 : ℤ) < 2 * m by omega)
  have b3 : p - m ≤ q := by simp only [q]; omega
  have b4 : q < p + m := by simp only [q]; omega
  rw [hq] at h hn'
  have n1 : q ≠ p := by
    rintro e; rw [e] at hn'
    have := (List.nodup_append'.1 (List.nodup_append'.1 hn').1).2.1
    simp at this
  have n2 : q ≠ p - m := by
    rintro e
    have h1 : P p = ν (P q) := by rw [C.neg, e]; congr 1; ring
    have hdis := (List.nodup_append'.1 hn').2.2
    refine hdis (a := P p) (by simp) ?_
    rw [h1]; exact List.mem_map_of_mem (by simp)
  exact ⟨l0, q, h, by omega⟩

lemma tight_rot {l' : List V} (h : l ~r l') (hY : Y * pr ν l = c) (hn : (l ++ l.map ν).Nodup) (ht : ell Y + 2 * (l.length - 1) ≤ ell c) :
    Y * pr ν l' = c ∧ (l' ++ l'.map ν).Nodup ∧ ell Y + 2 * (l'.length - 1) ≤ ell c :=
  ⟨by rw [pr_rot h hn]; exact hY, nodup_rot h hn, by rw [← h.perm.length_eq]; exact ht⟩

lemma exists_desc (hY : Y * pr ν l = c) (hn : (l ++ l.map ν).Nodup) (hl : 2 ≤ l.length)
    (ht : ell Y + 2 * (l.length - 1) ≤ ell c) : ∃ l0 p q, l ~r l0 ++ [P p, P q] ∧ q < p ∧ p < q + m := by
  by_contra hc
  push Not at hc
  obtain ⟨z, hz⟩ : ∃ z, z ∈ l := List.exists_mem_of_length_pos (by omega)
  obtain ⟨p0, rfl⟩ := C.in_range hY hn hl ht hz
  have key : ∀ n : ℕ, ∃ p, P p ∈ l ∧ p0 + n ≤ p ∧ p < p0 + m := by
    intro n
    induction n with
    | zero => exact ⟨p0, hz, by simp, by have := C.pos; omega⟩
    | succ n ih =>
      obtain ⟨p, h1, h2, h3⟩ := ih
      obtain ⟨l0, q, h, h4 | h4⟩ := C.edge hY hn hl ht h1
      swap
      · exact absurd h4.2 (not_lt.2 (hc l0 p q h h4.1))
      obtain ⟨t1, t2, t3⟩ := C.tight_rot h hY hn ht
      obtain ⟨_, h5⟩ := C.asc t1 t2 (by simpa using t3) h4.1 h4.2
      refine ⟨q, h.mem_iff.2 (by simp), by push_cast; omega, ?_⟩
      by_contra h6
      have h7 : P p0 ∈ l0 ++ [P p] := by
        have : P p0 ∈ l0 ++ [P p, P q] := h.mem_iff.1 hz
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with h | h | h
        · exact .inl h
        · exact .inr h
        · exact absurd h (C.ne_of (by omega) (by omega) (by omega))
      exact h5 _ h7 (p0 + m) h3 (by omega) (C.neg p0)
  obtain ⟨p, _, h1, h2⟩ := key m
  omega

/-- a cycle of a factor is increasing: it is listed by increasing integers in a window shorter than `m` -/
lemma window (hY : Y * pr ν l = c) (hn : (l ++ l.map ν).Nodup) (hl : 2 ≤ l.length)
    (ht : ell Y + 2 * (l.length - 1) ≤ ell c) :
    ∃ js : List ℤ, js.Pairwise (· < ·) ∧ l ~r js.map P ∧ ∀ i ∈ js, ∀ j ∈ js, i < j + m := by
  obtain ⟨l0, p, q, h, h1, h2⟩ := C.exists_desc hY hn hl ht
  obtain ⟨t1, t2, t3⟩ := C.tight_rot h hY hn ht
  have h3 := C.desc t1 t2 (by simpa using t3) h1 h2
  obtain ⟨js, e, hj⟩ := exists_map (f := P) (R := fun i => q < i ∧ i ≤ p) (fun z hz => by
    obtain ⟨i, a, b, c⟩ := h3 z hz; exact ⟨i, ⟨a, b⟩, c⟩)
  have hr : l ~r (q :: js).map P := by
    refine h.trans ?_
    have : (l0 ++ [P p, P q]) ~r [P q] ++ (l0 ++ [P p]) := by
      rw [show l0 ++ [P p, P q] = (l0 ++ [P p]) ++ [P q] by simp]
      exact List.isRotated_append
    rw [List.map_cons, e]; exact this
  have hw : ∀ i ∈ q :: js, q ≤ i ∧ i ≤ p := by
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · omega
    · have := hj i hi; omega
  refine ⟨q :: js, ?_, hr, fun i hi j hj => by have := hw i hi; have := hw j hj; omega⟩
  rw [← List.isChain_iff_pairwise, List.isChain_iff_forall_rel_of_append_cons_cons]
  intro i j a b hab
  by_contra hij
  have hi := hw i (by rw [hab]; simp)
  have hj' := hw j (by rw [hab]; simp)
  have hnd := (List.nodup_append'.1 (nodup_rot hr hn)).1
  have hne : i ≠ j := by
    rintro rfl
    rw [hab] at hnd
    have := List.nodup_append'.1 (by simpa using hnd : (a.map P ++ P i :: P i :: b.map P).Nodup)
    simp at this
  have hr2 : l ~r (b.map P ++ a.map P) ++ [P i, P j] := by
    refine hr.trans ?_
    rw [hab, List.append_assoc]
    have h1 : (a ++ i :: j :: b).map P = (a.map P ++ [P i, P j]) ++ b.map P := by simp
    rw [h1]; exact List.isRotated_append
  obtain ⟨u1, u2, u3⟩ := C.tight_rot hr2 hY hn ht
  have h4 := C.desc u1 u2 (by simpa [add_assoc] using u3) (by omega) (by omega)
  cases a with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hab
    have := hj j (by rw [hab.2]; simp)
    omega
  | cons a0 a =>
    simp only [List.cons_append, List.cons.injEq] at hab
    obtain ⟨i', a1, a2, a3⟩ := h4 (P q) (by simp [hab.1])
    have := C.inj_of a3 (by omega) (by omega)
    omega

end win
end Cyc
end TypeB
end Part3

section Part4
open Equiv Finset

namespace TypeB
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Exact lengths -/

lemma ell_ge {σ : Perm V} (T : Finset V) (h : ∀ φ ∈ Fx σ, (∀ z ∉ T, φ z = 0) → φ = 0) : T.card ≤ ell σ := by
  classical
  let S : Finset V := univ \ T
  let f : (Fx σ) →ₗ[ℚ] (S → ℚ) := (LinearMap.funLeft ℚ ℚ (Subtype.val : S → V)).comp (Fx σ).subtype
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨φ, hφ⟩ h0
    exact Subtype.ext (h φ hφ fun z hz => congrFun h0 ⟨z, by simp [S, hz]⟩)
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_sdiff_of_subset (subset_univ _), card_univ] at h1
  have := ell_add σ
  have : T.card ≤ Fintype.card V := card_le_univ _
  omega

lemma zero_on {σ : Perm V} {l : List V} (hs : ∀ i (h : i + 1 < l.length), σ l[i] = l[i + 1]) {φ : V → ℚ} (hφ : φ ∈ Fx σ)
    (h0 : ∀ h : 0 < l.length, φ l[0] = 0) : ∀ z ∈ l, φ z = 0 := by
  have : ∀ i (h : i < l.length), φ l[i] = 0 := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih => intro h; rw [← hs i h, hφ]; exact ih (by omega)
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  exact this i hi

lemma head_notMem_tail {l : List V} (hn : l.Nodup) (h : 0 < l.length) : l[0] ∉ l.tail := by
  cases l with
  | nil => simp at h
  | cons a t => simpa using (List.nodup_cons.1 hn).1

lemma mem_tail_or {l : List V} {z : V} (h : z ∈ l) : z ∈ l.tail ∨ ∃ h : 0 < l.length, z = l[0] := by
  cases l with
  | nil => simp at h
  | cons a t => rcases List.mem_cons.1 h with rfl | h; exacts [.inr ⟨by simp, rfl⟩, .inl h]

lemma ell_formPerm_eq {l : List V} (hn : l.Nodup) : ell l.formPerm = l.length - 1 := by
  refine le_antisymm (ell_formPerm l) ?_
  rw [← List.length_tail, ← List.toFinset_card_of_nodup (hn.sublist (List.tail_sublist l))]
  refine ell_ge _ fun φ hφ h0 => ?_
  have h1 := zero_on (l := l) (fun i h => List.formPerm_apply_lt_getElem l hn i h) hφ fun h => h0 _ (by
    simpa using head_notMem_tail hn h)
  funext z
  by_cases hz : z ∈ l
  · exact h1 z hz
  · exact h0 z (by simpa using fun h => hz (List.mem_of_mem_tail h))

lemma pr_left {ν : Perm V} {l : List V} (hn : (l ++ l.map ν).Nodup) {z : V} (hz : z ∈ l) : pr ν l z = l.formPerm z := by
  have hd := (List.nodup_append'.1 hn).2.2
  unfold pr
  rw [Perm.mul_apply, List.formPerm_apply_of_notMem (hd hz)]

lemma pr_right {ν : Perm V} {l : List V} (hn : (l ++ l.map ν).Nodup) {z : V} (hz : z ∈ l.map ν) : pr ν l z = (l.map ν).formPerm z := by
  have hd := (List.nodup_append'.1 hn).2.2
  unfold pr
  rw [formPerm_comm hd, Perm.mul_apply, List.formPerm_apply_of_notMem (hd.symm hz)]

lemma pr_out {ν : Perm V} {l : List V} {z : V} (h1 : z ∉ l) (h2 : z ∉ l.map ν) : pr ν l z = z := by
  unfold pr
  rw [Perm.mul_apply, List.formPerm_apply_of_notMem h2, List.formPerm_apply_of_notMem h1]

lemma ell_pr_eq {ν : Perm V} {l : List V} (hn : (l ++ l.map ν).Nodup) : ell (pr ν l) = 2 * (l.length - 1) := by
  refine le_antisymm (ell_pr ν l) ?_
  obtain ⟨n1, n2, n3⟩ := List.nodup_append'.1 hn
  have hT : (l.tail ++ (l.map ν).tail).Nodup :=
    List.nodup_append'.2 ⟨n1.sublist (List.tail_sublist l), n2.sublist (List.tail_sublist _),
      fun z hz hz' => n3 (List.mem_of_mem_tail hz) (List.mem_of_mem_tail hz')⟩
  have e : 2 * (l.length - 1) = (l.tail ++ (l.map ν).tail).toFinset.card := by
    rw [List.toFinset_card_of_nodup hT]; simp; omega
  rw [e]
  refine ell_ge _ fun φ hφ h0 => ?_
  have h1 := zero_on (l := l) (fun i h => by rw [pr_left hn (List.getElem_mem _)]; exact List.formPerm_apply_lt_getElem l n1 i h) hφ
    fun h => h0 _ (by
      simp only [List.mem_toFinset, List.mem_append, not_or]
      exact ⟨head_notMem_tail n1 h, fun h' => n3 (List.getElem_mem h) (List.mem_of_mem_tail h')⟩)
  have h2 := zero_on (l := l.map ν) (fun i h => by rw [pr_right hn (List.getElem_mem _)]; exact List.formPerm_apply_lt_getElem _ n2 i h) hφ
    fun h => h0 _ (by
      simp only [List.mem_toFinset, List.mem_append, not_or]
      exact ⟨fun h' => n3 (List.mem_of_mem_tail h') (List.getElem_mem h), head_notMem_tail n2 h⟩)
  funext z
  by_cases hz : z ∈ l
  · exact h1 z hz
  by_cases hz' : z ∈ l.map ν
  · exact h2 z hz'
  exact h0 z (by
    simp only [List.mem_toFinset, List.mem_append, not_or]
    exact ⟨fun h => hz (List.mem_of_mem_tail h), fun h => hz' (List.mem_of_mem_tail h)⟩)

/-! ### Atoms -/

def Atom (ν : Perm V) (k : ℕ) (f : Perm V) : Prop := Paired ν k f ∨ Bal ν k f

lemma conj_list {ν g : Perm V} (hg : ν * g = g * ν) (l : List V) : (l.map g).map ν = (l.map ν).map g := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun z _ => congrArg (fun h : Perm V => h z) hg

lemma pr_conj {ν g : Perm V} (hg : ν * g = g * ν) (l : List V) : pr ν (l.map g) = g * pr ν l * g⁻¹ := by
  unfold pr
  rw [conj_list hg, formPerm_conj, formPerm_conj]; group

lemma nodup_conj {ν g : Perm V} (hg : ν * g = g * ν) {l : List V} (hn : (l ++ l.map ν).Nodup) : (l.map g ++ (l.map g).map ν).Nodup := by
  rw [conj_list hg, ← List.map_append]; exact hn.map g.injective

lemma Atom.conj {ν g : Perm V} (hg : ν * g = g * ν) {k : ℕ} {f : Perm V} (h : Atom ν k f) : Atom ν k (g * f * g⁻¹) := by
  rcases h with ⟨l, h1, h2, rfl⟩ | ⟨l, h1, h2, rfl⟩
  · exact .inl ⟨l.map g, by simpa using h1, nodup_conj hg h2, (pr_conj hg l).symm⟩
  · exact .inr ⟨l.map g, by simpa using h1, nodup_conj hg h2, by
      rw [conj_list hg, ← List.map_append, formPerm_conj]⟩

lemma pr_comm {ν : Perm V} (hν : ν * ν = 1) {l : List V} (hn : (l ++ l.map ν).Nodup) : ν * pr ν l = pr ν l * ν := by
  have h := pr_conj (ν := ν) (g := ν) rfl l
  rw [pr_neg hν hn] at h
  nth_rewrite 2 [h]
  group

lemma Atom.comm {ν : Perm V} (hν : ν * ν = 1) {k : ℕ} {f : Perm V} (h : Atom ν k f) : ν * f = f * ν := by
  rcases h with ⟨l, _, h2, rfl⟩ | ⟨l, _, h2, rfl⟩
  · exact pr_comm hν h2
  · have h := formPerm_conj ν (l ++ l.map ν)
    have hh : (l.map ν).map ν = l := by
      rw [List.map_map]
      have : (ν ∘ ν : V → V) = id := by funext z; exact congrArg (fun g : Perm V => g z) hν
      rw [this, List.map_id]
    rw [List.map_append, hh, ← List.formPerm_eq_of_isRotated h2 List.isRotated_append] at h
    nth_rewrite 2 [h]
    group

/-- lists of `n` atoms with product `c` and additive length -/
def AL (ν : Perm V) (k n : ℕ) (c : Perm V) (l : List (Perm V)) : Prop :=
  l.length = n ∧ (∀ f ∈ l, Atom ν k f) ∧ l.prod = c ∧ (l.map ell).sum ≤ 2 * (k * n) - 1

lemma AL.hur {ν : Perm V} (hν : ν * ν = 1) {k n : ℕ} {c : Perm V} {l l' : List (Perm V)} (h : AL ν k n c l) (hh : Hur l l') : AL ν k n c l' := by
  have h1 : (l.length = n ∧ (∀ f ∈ l, Atom ν k f) ∧ (l.map ell).sum ≤ 2 * (k * n) - 1) ↔
      (l'.length = n ∧ (∀ f ∈ l', Atom ν k f) ∧ (l'.map ell).sum ≤ 2 * (k * n) - 1) := by
    refine Hur.invariant (p := fun l => l.length = n ∧ (∀ f ∈ l, Atom ν k f) ∧ (l.map ell).sum ≤ 2 * (k * n) - 1) ?_ hh
    intro l₁ a b l₂
    have e : ell (b⁻¹ * a * b) = ell a := by simpa using ell_conj b⁻¹ a
    refine and_congr (by simp) (and_congr ⟨fun H f hf => ?_, fun H f hf => ?_⟩ ?_)
    · have hb := H b (by simp)
      have hc : ν * b⁻¹ = b⁻¹ * ν := by
        have := hb.comm hν; rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← this]; group
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with hf | rfl | rfl | hf
      · exact H f (by simp [hf])
      · exact hb
      · have := (H a (by simp)).conj hc; rwa [inv_inv] at this
      · exact H f (by simp [hf])
    · have hb := H b (by simp)
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with hf | rfl | rfl | hf
      · exact H f (by simp [hf])
      · have := (H (b⁻¹ * f * b) (by simp)).conj (hb.comm hν)
        rwa [show b * (b⁻¹ * f * b) * b⁻¹ = f by group] at this
      · exact hb
      · exact H f (by simp [hf])
    · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, e]
      rw [show ell a + (ell b + (l₂.map ell).sum) = ell b + (ell a + (l₂.map ell).sum) by ring]
  obtain ⟨a, b, c', d⟩ := h
  obtain ⟨a', b', d'⟩ := h1.1 ⟨a, b, d⟩
  exact ⟨a', b', hh.prod_eq.symm.trans c', d'⟩

lemma ell_prod_le (L : List (Perm V)) : ell L.prod ≤ (L.map ell).sum := by
  induction L with
  | nil => simp [ell_one]
  | cons a t ih => simp only [List.prod_cons, List.map_cons, List.sum_cons]; exact (ell_mul _ _).trans (by omega)

lemma list_inv {I : Set V} : ∀ {L : List (Perm V)}, (L.map ell).sum ≤ ell L.prod → (∀ z, L.prod z ∈ I ↔ z ∈ I) →
    ∀ g ∈ L, ∀ z, g z ∈ I ↔ z ∈ I
  | [], _, _ => by simp
  | a :: t, h, hI => by
    simp only [List.prod_cons, List.map_cons, List.sum_cons] at h hI
    have h1 := ell_mul a t.prod
    have h2 := ell_prod_le t
    obtain ⟨i1, i2⟩ := inv_of_add (by omega) hI
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact i1
    · exact list_inv (by omega) i2 g hg

lemma prod_fix {I : Set V} : ∀ {L : List (Perm V)}, (∀ g ∈ L, ∀ z ∈ I, g z = z) → ∀ z ∈ I, L.prod z = z
  | [], _ => by simp
  | a :: t, h => by
    intro z hz
    rw [List.prod_cons, Perm.mul_apply, prod_fix (L := t) (fun g hg => h g (by simp [hg])) z hz]
    exact h a (by simp) z hz

lemma consec : ∀ (js : List ℤ) (a : ℤ), (a :: js).IsChain (fun i j => j = i + 1) →
    a :: js = (List.range (js.length + 1)).map (fun i : ℕ => a + i)
  | [], a, _ => by simp
  | b :: js, a, h => by
    obtain ⟨rfl, h2⟩ := List.isChain_cons_cons.1 h
    have h3 := consec js _ h2
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, h3]
    simp only [Nat.cast_zero, add_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, Nat.succ_eq_add_one]; push_cast; ring

namespace Cyc
variable {ν c : Perm V} {m : ℕ} {P : ℤ → V} (C : Cyc ν c m P)
include C

/-- some equivalent list ends with a "consecutive" paired atom -/
lemma leaf {k n : ℕ} (hk : 1 ≤ k) (hm : m = k * n) (hn : 2 ≤ n) {l : List (Perm V)} (hl : AL ν k n c l) :
    ∃ L a, Hur l (L ++ [pr ν ((List.range (k + 1)).map fun i : ℕ => P (a + i))]) := by
  classical
  have hc := C.ell_c
  let Q : ℕ → Prop := fun d => ∃ (L : List (Perm V)) (js : List ℤ), Hur l (L ++ [pr ν (js.map P)]) ∧ js.Pairwise (· < ·) ∧
    js.length = k + 1 ∧ (js.map P ++ (js.map P).map ν).Nodup ∧ (∀ i ∈ js, ∀ j ∈ js, i < j + m) ∧ ∀ i ∈ js, ∀ j ∈ js, j - i ≤ d
  -- a paired atom can be moved to the end and listed in a window
  have tail : ∀ (L₁ L₂ : List (Perm V)) (l2 : List V), Hur l (L₁ ++ pr ν l2 :: L₂) → l2.length = k + 1 → (l2 ++ l2.map ν).Nodup →
      ∃ (L : List (Perm V)) (js : List ℤ), Hur l (L ++ [pr ν (js.map P)]) ∧ js.Pairwise (· < ·) ∧ js.length = k + 1 ∧
        (js.map P ++ (js.map P).map ν).Nodup ∧ (∀ i ∈ js, ∀ j ∈ js, i < j + m) ∧ l2 ~r js.map P := by
    intro L₁ L₂ l2 h1 h2 h3
    have h4 := h1.trans ((move_end (pr ν l2) L₂).append_left L₁)
    rw [← List.append_assoc] at h4
    obtain ⟨_, _, a3, a4⟩ := hl.hur C.inv h4
    rw [List.prod_append, List.prod_singleton] at a3
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_singleton] at a4
    have a5 := ell_prod_le (L₁ ++ L₂.map fun b => pr ν l2 * b * (pr ν l2)⁻¹)
    rw [List.map_append, List.sum_append] at a5
    have a6 := ell_pr_eq h3
    obtain ⟨js, b1, b2, b3⟩ := C.window a3 h3 (by omega) (by rw [hm] at hc; omega)
    refine ⟨L₁ ++ L₂.map (fun b => pr ν l2 * b * (pr ν l2)⁻¹), js, ?_, b1, ?_, nodup_rot b2 h3, b3, b2⟩
    · rw [pr_rot b2 h3]; exact h4
    · have := b2.perm.length_eq; rw [List.length_map] at this; omega
  have hex : ∃ d, Q d := by
    obtain ⟨f, hf, l2, e1, e2, rfl⟩ : ∃ f ∈ l, Paired ν k f := by
      by_contra hno
      push Not at hno
      have h1 : ∀ f ∈ l, ell f ≤ 2 * k - 1 := fun f hf => ell_bal ((hl.2.1 f hf).resolve_left (hno f hf))
      have h2 : (l.map ell).sum ≤ l.length * (2 * k - 1) := by
        have := List.sum_le_card_nsmul (l.map ell) (2 * k - 1) (by simpa using h1)
        simpa using this
      have h3 := ell_prod_le l
      rw [hl.2.2.1] at h3
      rw [hl.1] at h2
      have h4 : n * (2 * k - 1) + n = 2 * (k * n) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [show 2 * (1 + k) - 1 = 2 * k + 1 by omega]; ring
      rw [hm] at hc
      omega
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hf
    obtain ⟨L, js, b1, b2, b3, b4, b5, _⟩ := tail L₁ L₂ l2 (Hur.refl _) e1 e2
    exact ⟨m, L, js, b1, b2, b3, b4, b5, fun i hi j hj => by have := b5 j hj i hi; omega⟩
  obtain ⟨L, js, b1, b2, b3, b4, b5, b6⟩ := Nat.find_spec hex
  set d := Nat.find hex with hd
  have hmin : ∀ d' < d, ¬ Q d' := fun d' h => Nat.find_min hex h
  obtain ⟨_, a2, a3, a4⟩ := hl.hur C.inv b1
  rw [List.prod_append, List.prod_singleton] at a3
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_singleton] at a4
  have hchain : js.IsChain (fun i j => j = i + 1) := by
    rw [List.isChain_iff_forall_rel_of_append_cons_cons]
    intro p q a b hab
    by_contra hpq
    have hsp : (a ++ p :: q :: b).Pairwise (· < ·) := hab ▸ b2
    have hlt : p < q := by
      have := (List.pairwise_append.1 hsp).2.1
      exact List.rel_of_pairwise_cons this (by simp)
    have hp : p ∈ js := by rw [hab]; simp
    have hq : q ∈ js := by rw [hab]; simp
    have hqm := b5 q hq p hp
    have hbetween : ∀ i, p < i → i < q → i ∉ js := by
      intro i h1 h2 hi
      rw [hab] at hi
      have h3 := List.pairwise_append.1 hsp
      simp only [List.mem_append, List.mem_cons] at hi
      rcases hi with hi | rfl | rfl | hi
      · have := h3.2.2 i hi p (by simp); omega
      · omega
      · omega
      · have := List.rel_of_pairwise_cons (List.pairwise_cons.1 h3.2.1).2 hi; omega
    let I : Set V := {z | ∃ i, p < i ∧ i ≤ q ∧ z = P i}
    have hnd := (List.nodup_append'.1 b4).1
    have hfp : pr ν (js.map P) (P p) = P q := by
      rw [pr_left b4 (List.mem_map_of_mem hp)]
      have e : js.map P = a.map P ++ P p :: P q :: b.map P := by rw [hab]; simp
      have h1 : (a.map P).length + 1 < (js.map P).length := by rw [e]; simp
      have h2 := List.formPerm_apply_lt_getElem _ hnd (a.map P).length h1
      have h3 : (js.map P)[(a.map P).length]'(by omega) = P p := by simp [hab]
      have h4 : (js.map P)[(a.map P).length + 1]'h1 = P q := by simp [hab, List.getElem_append]
      rwa [h3, h4] at h2
    have hfi : ∀ i, p < i → i < q → pr ν (js.map P) (P i) = P i := by
      intro i h1 h2
      refine pr_out ?_ ?_
      · intro h
        obtain ⟨j, hj, e⟩ := List.mem_map.1 h
        have t1 := b5 j hj p hp
        have t2 := b5 q hq j hj
        have := C.inj_of e (by omega) (by omega)
        exact hbetween i h1 h2 (this ▸ hj)
      · intro h
        obtain ⟨_, h', e⟩ := List.mem_map.1 h
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h'
        rw [C.neg] at e
        have t1 := b5 j hj p hp
        have t2 := b5 q hq j hj
        have t3 := b5 j hj q hq
        have t4 := b5 p hp j hj
        rcases le_or_gt j p with h | h
        · have := C.inj_of e (by omega) (by omega)
          omega
        · have h5 : ν (P (j + m)) = ν (P i) := by rw [e]
          rw [← C.neg, C.nn] at h5
          rw [C.neg] at h5
          have := C.inj_of h5 (by omega) (by omega)
          omega
    have hY : ∀ z, L.prod (pr ν (js.map P) z) = c z := fun z => by rw [← a3]; rfl
    have hYi : ∀ i, p < i → i < q → L.prod (P i) = P (i + 1) := by
      intro i h1 h2
      have := hY (P i); rwa [hfi i h1 h2, C.step] at this
    have hYq : L.prod (P q) = P (p + 1) := by
      have := hY (P p); rwa [hfp, C.step] at this
    have hI : ∀ z, L.prod z ∈ I ↔ z ∈ I := by
      apply inv_of_maps
      rintro _ ⟨i, h1, h2, rfl⟩
      rcases eq_or_lt_of_le h2 with rfl | h2
      · rw [hYq]; exact ⟨p + 1, by omega, by omega, rfl⟩
      · rw [hYi i h1 h2]; exact ⟨i + 1, by omega, by omega, rfl⟩
    have a5 := ell_mul L.prod (pr ν (js.map P))
    rw [a3] at a5
    have hinv := list_inv (L := L) (by rw [hm] at hc; omega) hI
    obtain ⟨g, hg, z, hz, hgz⟩ : ∃ g ∈ L, ∃ z ∈ I, g z ≠ z := by
      by_contra hno
      push Not at hno
      have h1 := prod_fix hno (P (p + 1)) ⟨p + 1, by omega, by omega, rfl⟩
      rw [hYi (p + 1) (by omega) (by omega)] at h1
      have := C.inj_of h1 (by have := C.pos; omega) (by have := C.pos; omega)
      omega
    have hgI := hinv g hg
    obtain ⟨l2, c1, c2, rfl, c4⟩ : ∃ l2 : List V, l2.length = k + 1 ∧ (l2 ++ l2.map ν).Nodup ∧ g = pr ν l2 ∧ ∀ w ∈ l2, w ∈ I := by
      have key : ∀ l2 : List V, l2.length = k + 1 → (l2 ++ l2.map ν).Nodup → g = pr ν l2 → z ∈ l2 → ∀ w ∈ l2, w ∈ I := by
        rintro l2 c1 c2 rfl hz2 w hw
        have e1 := ell_pr_eq c2
        have e2 := ell_formPerm l2
        have e3 := ell_formPerm (l2.map ν)
        rw [List.length_map] at e3
        have e4 := ell_mul l2.formPerm (l2.map ν).formPerm
        unfold pr at e1 hgI
        obtain ⟨i1, _⟩ := inv_of_add (by omega) hgI
        exact (chain_inv l2 (by omega) i1 z hz2 w hw).1 hz
      rcases a2 g (by simp [hg]) with ⟨l2, c1, c2, c3⟩ | ⟨l2, c1, c2, c3⟩
      · by_cases h1 : z ∈ l2
        · exact ⟨l2, c1, c2, c3, key l2 c1 c2 c3 h1⟩
        by_cases h2 : z ∈ l2.map ν
        · have c2' := nodup_conj (g := ν) rfl c2
          have c3' := c3.trans (pr_neg C.inv c2).symm
          exact ⟨l2.map ν, by simpa using c1, c2', c3', key _ (by simpa using c1) c2' c3' h2⟩
        · exact absurd (by rw [c3]; exact pr_out h1 h2) hgz
      · exfalso
        have h1 : z ∈ l2 ++ l2.map ν := by
          by_contra h; exact hgz (by rw [c3]; exact List.formPerm_apply_of_notMem h)
        have h2 : ν z ∈ l2 ++ l2.map ν := by
          rcases List.mem_append.1 h1 with h | h
          · exact List.mem_append_right _ (List.mem_map_of_mem h)
          · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
            rw [C.nn]; exact List.mem_append_left _ hw
        rw [c3] at hgI
        obtain ⟨j, t1, t2, t3⟩ := (chain_inv _ (ell_formPerm_eq c2).ge hgI z h1 _ h2).1 hz
        obtain ⟨i, s1, s2, rfl⟩ := hz
        rw [C.neg] at t3
        have := C.inj_of t3 (by omega) (by omega)
        omega
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hg
    obtain ⟨L', js', d1, d2, d3, d4, d5, d6⟩ := tail L₁ (L₂ ++ [pr ν (js.map P)]) l2 (by simpa using b1) c1 c2
    have hq2 := b6 p hp q hq
    refine hmin (q - p - 1).toNat (by omega) ⟨L', js', d1, d2, d3, d4, d5, fun i hi j hj => ?_⟩
    obtain ⟨i', r1, r2, r3⟩ := c4 (P i) (d6.mem_iff.2 (List.mem_map_of_mem hi))
    obtain ⟨j', s1, s2, s3⟩ := c4 (P j) (d6.mem_iff.2 (List.mem_map_of_mem hj))
    have u1 := d5 i hi j hj
    have u2 := d5 j hj i hi
    have : P (j - i + i') = P j' := by
      rw [← s3, C.inj]
      have := (C.inj _ _).1 r3
      rw [← dvd_neg]; convert this using 1; ring
    have := C.inj_of this (by omega) (by omega)
    omega
  cases js with
  | nil => simp at b3
  | cons a js =>
    refine ⟨L, a, ?_⟩
    have := consec js a hchain
    rw [this] at b1
    simp only [List.length_cons] at b3
    rw [b3, List.map_map] at b1
    exact b1

end Cyc
end TypeB
end Part4

section Part5
open Equiv Finset

namespace TypeB
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- the points `P a, P (a+1), …, P (a+k)` -/
def runL (P : ℤ → V) (k : ℕ) (a : ℤ) : List V := (List.range (k + 1)).map fun i : ℕ => P (a + i)

namespace Cyc
variable {ν c : Perm V} {m : ℕ} {P : ℤ → V} (C : Cyc ν c m P)
include C

lemma run_nodup {k : ℕ} (hk : k < m) (a : ℤ) : (runL P k a ++ (runL P k a).map ν).Nodup := by
  have h1 : (runL P k a).Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj h
    have := List.mem_range.1 hi; have := List.mem_range.1 hj
    have := C.inj_of h (by omega) (by omega); omega
  refine List.nodup_append'.2 ⟨h1, h1.map ν.injective, ?_⟩
  intro z hz hz'
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
  obtain ⟨_, h, e⟩ := List.mem_map.1 hz'
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  have := List.mem_range.1 hi; have := List.mem_range.1 hj
  rw [C.neg] at e
  have := C.inj_of e (by omega) (by omega); omega

lemma run_step {k : ℕ} (hk : k < m) (a : ℤ) {i : ℕ} (hi : i < k) : pr ν (runL P k a) (P (a + i)) = P (a + i + 1) := by
  have hn := C.run_nodup hk a
  rw [pr_left hn (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)]
  have h1 : i + 1 < (runL P k a).length := by simp [runL]; omega
  have := List.formPerm_apply_lt_getElem _ (List.nodup_append'.1 hn).1 i h1
  simp only [runL, List.getElem_map, List.getElem_range] at this ⊢
  rw [this]; congr 1; push_cast; ring

lemma run_last {k : ℕ} (hk : k < m) (a : ℤ) : pr ν (runL P k a) (P (a + k)) = P a := by
  have hn := C.run_nodup hk a
  rw [pr_left hn (List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩)]
  have h1 : runL P k a = P a :: (List.range k).map fun i : ℕ => P (a + (i + 1 : ℕ)) := by
    unfold runL
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]; simp [Function.comp_def]
  cases k with
  | zero => simp [runL]
  | succ k =>
    have h2 : runL P (k + 1) a = P a :: ((List.range k).map (fun i : ℕ => P (a + (i + 1 : ℕ))) ++ [P (a + (k + 1 : ℕ))]) := by
      rw [h1, List.range_succ, List.map_append]; rfl
    rw [h2]
    have := List.formPerm_apply_getLast (P a) ((List.range k).map (fun i : ℕ => P (a + (i + 1 : ℕ))) ++ [P (a + (k + 1 : ℕ))])
    simpa using this

lemma run_out {k : ℕ} (a : ℤ) {z : V} (h : ∀ i : ℕ, i ≤ k → z ≠ P (a + i) ∧ z ≠ P (a + i + m)) : pr ν (runL P k a) z = z := by
  refine pr_out ?_ ?_
  · intro hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    exact (h i (by have := List.mem_range.1 hi; omega)).1 rfl
  · intro hz
    obtain ⟨w, hw, e⟩ := List.mem_map.1 hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    exact (h i (by have := List.mem_range.1 hi; omega)).2 (e.symm.trans (C.neg _))

lemma period (j q : ℤ) : P (j + 2 * m * q) = P j := (C.inj _ _).2 ⟨q, by ring⟩

lemma shift {r : Perm V} (hr : ν * r = r * ν) {j j' : ℤ} (h : r (P j) = P j') (q : ℤ) : r (P (j + m * q)) = P (j' + m * q) := by
  rcases Int.even_or_odd' q with ⟨t, rfl | rfl⟩
  · rw [show j + m * (2 * t) = j + 2 * m * t by ring, show j' + m * (2 * t) = j' + 2 * m * t by ring, C.period, C.period, h]
  · rw [show j + m * (2 * t + 1) = (j + m) + 2 * m * t by ring, show j' + m * (2 * t + 1) = (j' + m) + 2 * m * t by ring, C.period, C.period,
      ← C.neg, ← C.neg, ← h]
    exact (congrArg (fun g : Perm V => g (P j)) hr).symm

/-- removing a consecutive atom leaves a cycle on fewer points -/
lemma shrink {k m' : ℕ} (hk : 1 ≤ k) (hm' : 0 < m') (hm : m = m' + k) :
    Cyc ν (c * (pr ν (runL P k (m' - 1)))⁻¹) m' (fun i => P (i + k * (i / m'))) := by
  set r := pr ν (runL P k (m' - 1)) with hr
  have hkm : k < m := by omega
  have hrc : ν * r = r * ν := pr_comm C.inv (C.run_nodup hkm _)
  have hc' : ∀ z, (c * r⁻¹) (r z) = c z := fun z => by simp [Perm.mul_apply]
  have hM : (m : ℤ) = m' + k := by exact_mod_cast hm
  have hm0 : (0 : ℤ) < m' := by exact_mod_cast hm'
  -- write `i = m' q + ρ`
  have hdiv : ∀ i : ℤ, ∃ q ρ : ℤ, i = m' * q + ρ ∧ 0 ≤ ρ ∧ ρ < m' := fun i =>
    ⟨i / m', i % m', by have := Int.emod_add_mul_ediv i m'; linarith, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm0⟩
  have hP : ∀ q ρ : ℤ, 0 ≤ ρ → ρ < m' → P ((m' * q + ρ) + k * ((m' * q + ρ) / m')) = P (ρ + m * q) := by
    intro q ρ h1 h2
    have : (m' * q + ρ) / m' = q := by
      rw [Int.mul_add_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt h1 h2, add_zero]
    rw [this]; congr 1; rw [hM]; ring
  have r1 : ∀ i : ℕ, i < k → ∀ q : ℤ, r (P (m' - 1 + i + m * q)) = P (m' + i + m * q) := by
    intro i hi q
    refine C.shift hrc ?_ q
    rw [hr, C.run_step hkm _ hi]; congr 1; ring
  have r2 : ∀ q : ℤ, r (P (m - 1 + m * q)) = P (m' - 1 + m * q) := by
    intro q
    refine C.shift hrc ?_ q
    rw [hr, show (m : ℤ) - 1 = m' - 1 + k by omega, C.run_last hkm]
  have r3 : ∀ ρ : ℤ, 0 ≤ ρ → ρ < m' - 1 → ∀ q : ℤ, r (P (ρ + m * q)) = P (ρ + m * q) := by
    intro ρ h1 h2 q
    refine C.shift hrc ?_ q
    refine C.run_out _ fun i hi => ⟨C.ne_of (by omega) (by omega) (by omega), C.ne_of (by omega) (by omega) (by omega)⟩
  refine ⟨hm', C.inv, ?_, ?_, ?_, ?_, ?_⟩
  · have : ν * r⁻¹ = r⁻¹ * ν := by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hrc]; group
    rw [← mul_assoc, C.comm, mul_assoc, this, mul_assoc]
  · intro i j
    obtain ⟨q, ρ, rfl, h1, h2⟩ := hdiv i
    obtain ⟨q', ρ', rfl, h1', h2'⟩ := hdiv j
    rw [hP q ρ h1 h2, hP q' ρ' h1' h2', C.inj]
    constructor
    · rintro ⟨t, ht⟩
      have h3 : ρ - ρ' = m * (2 * t - (q - q')) := by linear_combination ht
      have h4 : 2 * t - (q - q') = 0 := by
        rcases lt_trichotomy (2 * t - (q - q')) 0 with h | h | h
        · nlinarith
        · exact h
        · nlinarith
      rw [h4] at h3
      exact ⟨t, by linear_combination h3 - (m' : ℤ) * h4⟩
    · rintro ⟨t, ht⟩
      have h3 : ρ - ρ' = m' * (2 * t - (q - q')) := by linear_combination ht
      have h4 : 2 * t - (q - q') = 0 := by
        rcases lt_trichotomy (2 * t - (q - q')) 0 with h | h | h
        · nlinarith
        · exact h
        · nlinarith
      rw [h4] at h3
      exact ⟨t, by linear_combination h3 - (m : ℤ) * h4⟩
  · intro i
    obtain ⟨q, ρ, rfl, h1, h2⟩ := hdiv i
    rw [hP q ρ h1 h2]
    rcases lt_or_eq_of_le (show ρ ≤ m' - 1 by omega) with h | h
    · rw [show (m' : ℤ) * q + ρ + 1 = m' * q + (ρ + 1) by ring, hP q (ρ + 1) (by omega) (by omega)]
      conv_lhs => rw [← r3 ρ h1 h q]
      rw [hc', C.step]; congr 1; ring
    · rw [show (m' : ℤ) * q + ρ + 1 = m' * (q + 1) + 0 by rw [h]; ring, hP (q + 1) 0 le_rfl hm0, h, ← r2, hc', C.step]
      congr 1; ring
  · intro i
    obtain ⟨q, ρ, rfl, h1, h2⟩ := hdiv i
    rw [hP q ρ h1 h2, show (m' : ℤ) * q + ρ + m' = m' * (q + 1) + ρ by ring, hP (q + 1) ρ h1 h2, C.neg]
    congr 1; ring
  · intro z hz
    by_cases h : ∃ j, z = P j
    · obtain ⟨j, rfl⟩ := h
      have hm1 : (0 : ℤ) < m := by omega
      have e := Int.emod_add_mul_ediv j m
      have b1 := Int.emod_nonneg j (show (m : ℤ) ≠ 0 by omega)
      have b2 := Int.emod_lt_of_pos j hm1
      set s := j % m
      set q := j / m
      by_cases hs : s < m'
      · exact absurd (by rw [hP q s b1 hs, e]) (hz (m' * q + s))
      · obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = s - m' := ⟨(s - m').toNat, by omega⟩
        have h1 := r1 i (by omega) q
        rw [show (m' : ℤ) + i + m * q = j by omega] at h1
        rw [← h1, hc', C.step]
        rw [h1]; congr 1; omega
    · push Not at h
      have h1 : r z = z := C.run_out _ fun i _ => ⟨h _, h _⟩
      conv_lhs => rw [← h1]
      rw [hc']; exact C.fix z h

/-- turning by `c` -/
lemma run_conj {k : ℕ} (a : ℤ) : c⁻¹ * pr ν (runL P k a) * c = pr ν (runL P k (a - 1)) := by
  have hc : ν * c⁻¹ = c⁻¹ * ν := by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← C.comm]; group
  have h := pr_conj hc (runL P k a)
  rw [inv_inv] at h
  rw [← h]
  congr 1
  unfold runL
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp]
  rw [Perm.inv_eq_iff_eq, C.step]; congr 1; ring

lemma leaf_at {k n : ℕ} (hk : 1 ≤ k) (hm : m = k * n) (hn : 2 ≤ n) {l : List (Perm V)} (hl : AL ν k n c l) (b : ℤ) :
    ∃ L, Hur l (L ++ [pr ν (runL P k b)]) := by
  obtain ⟨L, a, h⟩ := C.leaf hk hm hn hl
  have key : ∀ t : ℕ, ∃ L, Hur l (L ++ [pr ν (runL P k (a - t))]) := by
    intro t
    induction t with
    | zero => exact ⟨L, by simpa [runL] using h⟩
    | succ t ih =>
      obtain ⟨L', h'⟩ := ih
      have h1 := rotate (L' ++ [pr ν (runL P k (a - t))])
      have h2 : (L' ++ [pr ν (runL P k (a - t))]).prod = c := h'.prod_eq.symm.trans hl.2.2.1
      rw [h2, List.map_append, List.map_singleton, C.run_conj] at h1
      refine ⟨_, h'.trans (by rw [show a - ((t + 1 : ℕ) : ℤ) = a - t - 1 by push_cast; ring]; exact h1)⟩
  have hm0 := C.pos
  obtain ⟨L', h'⟩ := key (a - b + 2 * m * |a - b|).toNat
  have e : ((a - b + 2 * m * |a - b|).toNat : ℤ) = a - b + 2 * m * |a - b| := by
    refine Int.toNat_of_nonneg ?_
    have := neg_abs_le (a - b); have := abs_nonneg (a - b)
    have : (1 : ℤ) ≤ m := by exact_mod_cast hm0
    nlinarith
  refine ⟨L', ?_⟩
  rw [e] at h'
  have : runL P k (a - (a - b + 2 * m * |a - b|)) = runL P k b := by
    unfold runL
    refine List.map_congr_left fun i _ => ?_
    rw [show a - (a - b + 2 * m * |a - b|) + i = (b + i) + 2 * m * (-|a - b|) by ring, C.period]
  rwa [this] at h'

end Cyc

/-- **Hurwitz transitivity.** Any two factorizations of the cycle `c` into `n` atoms of rank `k`,
additive in length, are Hurwitz equivalent. -/
theorem transitive {ν : Perm V} {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (hn : 1 ≤ n) : ∀ (c : Perm V) (m : ℕ) (P : ℤ → V), m = k * n →
    Cyc ν c m P → ∀ l l', AL ν k n c l → AL ν k n c l' → Hur l l' := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro c m P _ _ l l' h h'
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.1 h.1
    obtain ⟨f', rfl⟩ := List.length_eq_one_iff.1 h'.1
    have h1 := h.2.2.1; have h2 := h'.2.2.1
    rw [List.prod_singleton] at h1 h2
    rw [h1, h2]; exact Hur.refl _
  | succ n hn ih =>
    intro c m P hm C l l' h h'
    have hkn : 1 ≤ k * n := Nat.mul_pos hk hn
    have hm2 : m = k * n + k := by rw [hm]; ring
    have C' := C.shrink hk hkn hm2
    set r := pr ν (runL P k (((k * n : ℕ) : ℤ) - 1)) with hr
    have key : ∀ l, AL ν k (n + 1) c l → ∃ L, Hur l (L ++ [r]) ∧ AL ν k n (c * r⁻¹) L := by
      intro l h
      obtain ⟨L, hL⟩ := C.leaf_at hk hm (by omega) h (((k * n : ℕ) : ℤ) - 1)
      obtain ⟨a1, a2, a3, a4⟩ := h.hur C.inv hL
      refine ⟨L, hL, by simpa using a1, fun f hf => a2 f (by simp [hf]), ?_, ?_⟩
      · rw [List.prod_append, List.prod_singleton] at a3
        rw [← a3, ← hr, mul_inv_cancel_right]
      · have := ell_pr_eq (C.run_nodup (k := k) (by omega) (((k * n : ℕ) : ℤ) - 1))
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_singleton] at a4
        rw [this] at a4
        simp only [runL, List.length_map, List.length_range, Nat.add_sub_cancel] at a4
        have : k * (n + 1) = k * n + k := by ring
        omega
    obtain ⟨L, h1, h2⟩ := key l h
    obtain ⟨L', h1', h2'⟩ := key l' h'
    exact h1.trans (((ih _ _ _ rfl C' L L' h2 h2').append_right [r]).trans h1'.symm)

end TypeB
end Part5

section Part6
open Equiv Finset

namespace TypeB
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Splitting cycles -/

lemma insert_after {A B : List V} {y x : V} (hn : (A ++ y :: x :: B).Nodup) :
    (A ++ y :: B).formPerm * swap y x = (A ++ y :: x :: B).formPerm := by
  have hn' : (A ++ y :: B).Nodup := hn.sublist (by simp)
  have h1 : (A ++ y :: B) ~r (B ++ A) ++ [y] := by
    have : (A ++ [y]) ++ B ~r B ++ (A ++ [y]) := List.isRotated_append
    simpa using this
  have h2 : (A ++ y :: x :: B) ~r (B ++ A) ++ [y, x] := by
    have : (A ++ [y, x]) ++ B ~r B ++ (A ++ [y, x]) := List.isRotated_append
    simpa using this
  rw [List.formPerm_eq_of_isRotated hn' h1, List.formPerm_eq_of_isRotated hn h2, formPerm_snoc]

/-- the reflection exchanging `x, y` and `-x, -y` -/
def refl2 (ν : Perm V) (y x : V) : Perm V := swap y x * swap (ν y) (ν x)

/-- a balanced cycle -/
def bl (ν : Perm V) (l : List V) : Perm V := (l ++ l.map ν).formPerm

lemma pr_snoc {ν : Perm V} {l : List V} {y x : V} (hn : ((l ++ [y, x]) ++ (l ++ [y, x]).map ν).Nodup) :
    pr ν (l ++ [y, x]) = pr ν (l ++ [y]) * refl2 ν y x := by
  have hdis := (List.nodup_append'.1 hn).2.2
  unfold pr refl2
  rw [formPerm_snoc]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [formPerm_snoc]
  have : swap y x * (l.map ν ++ [ν y]).formPerm = (l.map ν ++ [ν y]).formPerm * swap y x := by
    have h : ([y, x] : List V).Disjoint (l.map ν ++ [ν y]) := by
      intro z hz hz'
      refine hdis (a := z) ?_ ?_
      · simp only [List.mem_append]; exact .inr hz
      · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_cons] at hz' ⊢; tauto
    simpa using formPerm_comm h
  calc _ = (l ++ [y]).formPerm * (swap y x * (l.map ν ++ [ν y]).formPerm) * swap (ν y) (ν x) := by simp only [mul_assoc]
    _ = _ := by rw [this]; simp only [mul_assoc]

lemma bl_snoc {ν : Perm V} {l : List V} {y x : V} (hn : ((l ++ [y, x]) ++ (l ++ [y, x]).map ν).Nodup) :
    bl ν (l ++ [y, x]) = bl ν (l ++ [y]) * refl2 ν y x := by
  unfold bl refl2
  have h1 : (l ++ [y, x]) ++ (l ++ [y, x]).map ν = (l ++ y :: x :: l.map ν) ++ ν y :: ν x :: [] := by simp
  have h2 : (l ++ [y]) ++ (l ++ [y]).map ν = (l ++ y :: l.map ν) ++ ν y :: [] := by simp
  rw [h1] at hn ⊢
  rw [h2, ← insert_after hn]
  have hn2 : (l ++ y :: x :: (l.map ν ++ [ν y])).Nodup := by
    refine hn.sublist ?_
    rw [show (l ++ y :: x :: l.map ν) ++ ν y :: ν x :: [] = (l ++ y :: x :: (l.map ν ++ [ν y])) ++ [ν x] by simp]
    exact List.sublist_append_left _ _
  have e1 : (l ++ y :: x :: l.map ν) ++ ν y :: [] = l ++ y :: x :: (l.map ν ++ [ν y]) := by simp
  have e2 : (l ++ y :: l.map ν) ++ ν y :: [] = l ++ y :: (l.map ν ++ [ν y]) := by simp
  rw [e1, e2, ← insert_after hn2, mul_assoc]

lemma nodup_left {ν : Perm V} {l w : List V} (hn : ((l ++ w) ++ (l ++ w).map ν).Nodup) : (l ++ l.map ν).Nodup := by
  refine hn.sublist ?_
  rw [List.map_append]
  exact (List.sublist_append_left _ _).append (List.sublist_append_left _ _)

lemma nodup_right {ν : Perm V} {l w : List V} (hn : ((l ++ w) ++ (l ++ w).map ν).Nodup) : (w ++ w.map ν).Nodup := by
  refine hn.sublist ?_
  rw [List.map_append]
  exact (List.sublist_append_right _ _).append (List.sublist_append_right _ _)

lemma split_aux {ν : Perm V} {F : List V → Perm V}
    (hF : ∀ l y x, ((l ++ [y, x]) ++ (l ++ [y, x]).map ν).Nodup → F (l ++ [y, x]) = F (l ++ [y]) * refl2 ν y x)
    (l : List V) (y : V) (w : List V) (hn : ((l ++ y :: w) ++ (l ++ y :: w).map ν).Nodup) :
    F (l ++ y :: w) = F (l ++ [y]) * pr ν (y :: w) := by
  induction w using List.reverseRecOn with
  | nil => simp [pr]
  | append_singleton w x ih =>
    obtain ⟨u, z, hz⟩ : ∃ u z, y :: w = u ++ [z] := ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil y w)).symm⟩
    have e1 : l ++ y :: (w ++ [x]) = (l ++ u) ++ [z, x] := by
      rw [← List.cons_append, hz]; simp
    have e2 : y :: (w ++ [x]) = u ++ [z, x] := by rw [← List.cons_append, hz]; simp
    have hn2 : ((l ++ y :: w) ++ (l ++ y :: w).map ν).Nodup := by
      have : l ++ y :: (w ++ [x]) = (l ++ y :: w) ++ [x] := by simp
      rw [this] at hn; exact nodup_left hn
    have hn3 : ((u ++ [z, x]) ++ (u ++ [z, x]).map ν).Nodup := by
      rw [e2] at hn; exact nodup_right hn
    have ih' := ih hn2
    rw [e1] at hn ⊢
    rw [e2, pr_snoc hn3, hF _ _ _ hn, List.append_assoc, ← hz, ih', mul_assoc]

lemma pr_split {ν : Perm V} (l : List V) (y : V) (w : List V) (hn : ((l ++ y :: w) ++ (l ++ y :: w).map ν).Nodup) :
    pr ν (l ++ y :: w) = pr ν (l ++ [y]) * pr ν (y :: w) := split_aux (fun _ _ _ h => pr_snoc h) l y w hn

lemma bl_split {ν : Perm V} (l : List V) (y : V) (w : List V) (hn : ((l ++ y :: w) ++ (l ++ y :: w).map ν).Nodup) :
    bl ν (l ++ y :: w) = bl ν (l ++ [y]) * pr ν (y :: w) := split_aux (fun _ _ _ h => bl_snoc h) l y w hn

/-- a pair of cycles of length `1 + k a` is a product of `a` atoms -/
lemma pr_atoms {ν : Perm V} {k : ℕ} (hk : 1 ≤ k) : ∀ (a : ℕ) (l : List V), l.length = 1 + k * a → (l ++ l.map ν).Nodup →
    ∃ L : List (Perm V), L.length = a ∧ (∀ f ∈ L, Paired ν k f) ∧ L.prod = pr ν l
  | 0, l, h, _ => by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (by simpa using h)
    exact ⟨[], rfl, by simp, by simp [pr]⟩
  | a + 1, l, h, hn => by
    have h1 : 1 + k * a < l.length := by rw [h]; have : k * (a + 1) = k * a + k := by ring
                                         omega
    obtain ⟨l1, w, h2, h3⟩ : ∃ l1 w, l = l1 ++ w ∧ l1.length = k * a := ⟨l.take (k * a), l.drop (k * a), (List.take_append_drop _ _).symm, by simp; omega⟩
    have h4 : w.length = k + 1 := by
      have := congrArg List.length h2; rw [List.length_append, h, h3] at this
      have : k * (a + 1) = k * a + k := by ring
      omega
    obtain ⟨y, w, rfl⟩ := List.exists_cons_of_length_eq_add_one h4
    subst h2
    have hn1 : ((l1 ++ [y]) ++ (l1 ++ [y]).map ν).Nodup := by
      have : l1 ++ y :: w = (l1 ++ [y]) ++ w := by simp
      rw [this] at hn; exact nodup_left hn
    obtain ⟨L, b1, b2, b3⟩ := pr_atoms hk a (l1 ++ [y]) (by simp [h3]; omega) hn1
    refine ⟨L ++ [pr ν (y :: w)], by simp [b1], ?_, by rw [List.prod_append, b3, List.prod_singleton, pr_split _ _ _ hn]⟩
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact b2 f hf
    · rw [List.mem_singleton.1 hf]; exact ⟨_, h4, nodup_right hn, rfl⟩

/-- a balanced cycle of half-length `k b`, `b ≥ 1`, is a product of `b` atoms -/
lemma bl_atoms {ν : Perm V} {k : ℕ} (hk : 1 ≤ k) {b : ℕ} (hb : 1 ≤ b) {l : List V} (h : l.length = k * b) (hn : (l ++ l.map ν).Nodup) :
    ∃ L : List (Perm V), L.length = b ∧ (∀ f ∈ L, Atom ν k f) ∧ L.prod = bl ν l := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
  have e : k * (1 + b) = k + k * b := by ring
  obtain ⟨l1, y, w, h2, h3⟩ : ∃ l1 y w, l = l1 ++ y :: w ∧ l1.length + 1 = k := by
    have h1 : k - 1 < l.length := by omega
    refine ⟨l.take (k - 1), l[k - 1], l.drop (k - 1 + 1), ?_, by simp; omega⟩
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  subst h2
  have h4 : (y :: w).length = 1 + k * b := by simp at h ⊢; omega
  obtain ⟨L, b1, b2, b3⟩ := pr_atoms hk b (y :: w) h4 (nodup_right hn)
  have hn1 : ((l1 ++ [y]) ++ (l1 ++ [y]).map ν).Nodup := by
    have : l1 ++ y :: w = (l1 ++ [y]) ++ w := by simp
    rw [this] at hn; exact nodup_left hn
  refine ⟨bl ν (l1 ++ [y]) :: L, by simp [b1]; ring, ?_, by rw [List.prod_cons, b3, bl_split _ _ _ hn]⟩
  intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · exact .inr ⟨_, by simpa using h3, hn1, rfl⟩
  · exact .inl (b2 f hf)

/-! ### Simple reflections and the factorization `t` -/

lemma runL_succ (P : ℤ → V) (k : ℕ) (a : ℤ) : runL P (k + 1) a = runL P k a ++ [P (a + (k + 1 : ℕ))] := by
  unfold runL; rw [List.range_succ, List.map_append]; rfl

lemma runL_snoc (P : ℤ → V) (k : ℕ) (a : ℤ) : ∃ u, runL P k a = u ++ [P (a + k)] := by
  unfold runL; rw [List.range_succ, List.map_append]; exact ⟨_, rfl⟩

namespace Cyc
variable {ν c : Perm V} {m : ℕ} {P : ℤ → V} (C : Cyc ν c m P)
include C

/-- simple reflections: `s₀` and `sᵢ` -/
def _root_.TypeB.simp (ν : Perm V) (P : ℤ → V) (i : ℕ) : Perm V :=
  if i = 0 then swap (P 0) (ν (P 0)) else refl2 ν (P (i - 1)) (P i)

lemma run_prod {k : ℕ} (hk : k < m) (a : ℕ) :
    ((List.range k).map fun l => simp ν P (a + 1 + l)).prod = pr ν (runL P k a) := by
  induction k with
  | zero => simp [runL, pr]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih (by omega)]
    obtain ⟨u, hu⟩ := runL_snoc P k a
    have hn := C.run_nodup (k := k + 1) (by omega) a
    rw [runL_succ, hu, List.append_assoc u, List.singleton_append] at hn
    rw [runL_succ, hu, List.append_assoc, List.singleton_append, pr_snoc hn]
    simp only [List.map_cons, List.map_nil, List.prod_singleton, simp]
    rw [if_neg (by omega)]
    congr 3 <;> push_cast <;> ring

lemma bal_prod {k : ℕ} (hk : k < m) : ((List.range (k + 1)).map fun l => simp ν P l).prod = bl ν (runL P k 0) := by
  induction k with
  | zero => simp [runL, bl, simp]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih (by omega)]
    obtain ⟨u, hu⟩ := runL_snoc P k 0
    have hn := C.run_nodup (k := k + 1) (by omega) 0
    rw [runL_succ, hu, List.append_assoc u, List.singleton_append] at hn
    rw [runL_succ, hu, List.append_assoc, List.singleton_append, bl_snoc hn]
    simp only [List.map_cons, List.map_nil, List.prod_singleton, simp]
    rw [if_neg (by omega)]
    congr 3 <;> push_cast <;> ring

lemma c_eq : c = bl ν (runL P (m - 1) 0) := by
  have hm := C.pos
  have e : runL P (m - 1) 0 ++ (runL P (m - 1) 0).map ν = (List.range (2 * m)).map fun i : ℕ => P i := by
    unfold runL
    rw [Nat.sub_add_cancel hm, two_mul, List.range_add, List.map_append, List.map_map, List.map_map]
    congr 1
    · simp
    · refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp, C.neg]; congr 1; push_cast; ring
  have hn := C.run_nodup (k := m - 1) (by omega) 0
  unfold bl
  rw [e] at hn ⊢
  have hP : ∀ i, ∃ j : ℕ, j < 2 * m ∧ P i = P j := by
    intro i
    have b1 := Int.emod_nonneg i (show (2 * m : ℤ) ≠ 0 by omega)
    have b2 := Int.emod_lt_of_pos i (show (0 : ℤ) < 2 * m by omega)
    refine ⟨(i % (2 * m)).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg b1, C.inj]
    exact ⟨i / (2 * m), by have := Int.emod_add_mul_ediv i (2 * m); linarith⟩
  ext1 z
  by_cases hz : ∃ i, z = P i
  · obtain ⟨i, rfl⟩ := hz
    obtain ⟨j, hj, e⟩ := hP i
    rw [e, C.step]
    rcases Nat.lt_or_ge (j + 1) (2 * m) with h | h
    · have := List.formPerm_apply_lt_getElem _ hn j (by simpa using h)
      simp only [List.getElem_map, List.getElem_range] at this
      rw [this]; push_cast; rfl
    · obtain rfl : j = 2 * m - 1 := by omega
      have := List.formPerm_apply_getLast (P (0 : ℕ)) ((List.range (2 * m - 1)).map fun i : ℕ => P (i + 1 : ℕ))
      have e2 : P (0 : ℕ) :: ((List.range (2 * m - 1)).map fun i : ℕ => P (i + 1 : ℕ)) = (List.range (2 * m)).map fun i : ℕ => P i := by
        conv_rhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
        rfl
      simp only [e2] at this
      rw [List.getLast_eq_getElem] at this
      simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range] at this
      rw [this, C.inj]
      exact ⟨1, by push_cast [Nat.cast_sub (show 1 ≤ 2 * m by omega)]; ring⟩
  · push Not at hz
    rw [C.fix z hz, List.formPerm_apply_of_notMem]
    intro h
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 h
    exact hz _ rfl

/-- the factorization `t = (s₀⋯s_{k-1}) · (s_k⋯s_{2k-1}) ⋯` as a list -/
def _root_.TypeB.tt (ν : Perm V) (P : ℤ → V) (k n : ℕ) : List (Perm V) :=
  (List.range n).map fun j => ((List.range k).map fun l => simp ν P (j * k + l)).prod

lemma tt_prod (k n : ℕ) : (tt ν P k n).prod = ((List.range (k * n)).map fun l => simp ν P l).prod := by
  induction n with
  | zero => simp [tt]
  | succ n ih =>
    unfold tt at ih ⊢
    rw [List.range_succ, List.map_append, List.prod_append, ih, Nat.mul_succ, List.range_add, List.map_append, List.prod_append, List.map_map]
    simp [Function.comp_def, mul_comm]

lemma tt_AL {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hm : m = k * n) : AL ν k n c (tt ν P k n) := by
  have hat : ∀ j < n, (((List.range k).map fun l => simp ν P (j * k + l)).prod = bl ν (runL P (k - 1) 0) ∧ j = 0) ∨
      (((List.range k).map fun l => simp ν P (j * k + l)).prod = pr ν (runL P k ((j * k - 1 : ℕ) : ℤ)) ∧ 1 ≤ j) := by
    intro j hj
    have hkm : k ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_right k hn
    rcases Nat.eq_zero_or_pos j with rfl | h
    · left; refine ⟨?_, rfl⟩
      have := C.bal_prod (k := k - 1) (by omega)
      rw [Nat.sub_add_cancel hk] at this
      simpa using this
    · right; refine ⟨?_, h⟩
      have h1 : k < m := by
        rw [hm]; exact lt_of_lt_of_le (by omega : k < k * 2) (Nat.mul_le_mul_left k (by omega))
      rw [← C.run_prod h1]
      have : 1 ≤ j * k := Nat.mul_pos h hk
      rw [Nat.sub_add_cancel this]
  refine ⟨by simp [tt], ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
    have hkm : k ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_right k hn
    rcases hat j (List.mem_range.1 hj) with ⟨h, _⟩ | ⟨h, h'⟩
    · rw [h]; exact .inr ⟨_, by simp [runL]; omega, C.run_nodup (by omega) 0, rfl⟩
    · have h1 : k < m := by
        rw [hm]; exact lt_of_lt_of_le (by omega : k < k * 2) (Nat.mul_le_mul_left k (by have := List.mem_range.1 hj; omega))
      rw [h]; exact .inl ⟨_, by simp [runL], C.run_nodup h1 _, rfl⟩
  · rw [C.tt_prod, ← hm]
    have := C.bal_prod (k := m - 1) (by have := C.pos; omega)
    rw [Nat.sub_add_cancel C.pos] at this
    rw [this]; exact C.c_eq.symm
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
    unfold tt
    rw [Nat.add_comm 1 n, List.range_succ_eq_map, List.map_cons, List.map_cons, List.sum_cons, List.map_map, List.map_map]
    have h0 : ell ((List.range k).map fun l => simp ν P (0 * k + l)).prod ≤ 2 * k - 1 := by
      rcases hat 0 (by omega) with ⟨h, _⟩ | ⟨_, h⟩
      · rw [h]
        have hkm : k ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_right k (by omega)
        exact ell_bal ⟨_, by simp [runL]; omega, C.run_nodup (by omega) 0, rfl⟩
      · omega
    have h1 := List.sum_le_card_nsmul ((List.range n).map ((ell ∘ fun j => ((List.range k).map fun l => simp ν P (j * k + l)).prod) ∘ Nat.succ)) (2 * k) (by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      have := List.mem_range.1 hj
      rcases hat (j + 1) (by omega) with ⟨_, h⟩ | ⟨h, _⟩
      · omega
      · simp only [Function.comp, Nat.succ_eq_add_one]
        rw [h]; refine (ell_pr _ _).trans ?_; simp [runL])
    simp only [List.length_map, List.length_range, smul_eq_mul] at h1
    have : 2 * (k * (n + 1)) = 2 * k + n * (2 * k) := by ring
    omega

end Cyc
end TypeB
end Part6

section Part7
open Equiv Finset

namespace TypeB
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Disjoint factors -/

lemma ell_disjoint {σ τ : Perm V} (h : σ.Disjoint τ) : ell (σ * τ) = ell σ + ell τ := by
  classical
  have e1 : Fx (σ * τ) ≤ Fx σ ⊓ Fx τ := by
    intro φ hφ
    have h1 : ∀ z, φ (σ z) = φ z ∧ φ (τ z) = φ z := by
      intro z
      have := hφ z
      rw [Perm.mul_apply] at this
      rcases h z with hz | hz
      · refine ⟨by rw [hz], ?_⟩
        rcases h (τ z) with h' | h'
        · rwa [h'] at this
        · have : τ z = z := τ.injective h'
          rw [this]
      · exact ⟨by rwa [hz] at this, by rw [hz]⟩
    exact ⟨fun z => (h1 z).1, fun z => (h1 z).2⟩
  have e2 : Fx σ ⊓ Fx τ = Fx (σ * τ) := le_antisymm (inf_le_mul σ τ) e1
  have e3 : Fx σ ⊔ Fx τ = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    have h1 : (fun z => if τ z = z then 0 else φ z) ∈ Fx σ := by
      intro z
      rcases h z with hz | hz
      · simp only [hz]
      · have : τ (σ z) = σ z := by
          rcases h (σ z) with h' | h'
          · rw [σ.injective h', hz]
          · exact h'
        simp only [hz, this, if_true]
    have h2 : (fun z => if τ z = z then φ z else 0) ∈ Fx τ := by
      intro z
      by_cases hz : τ z = z
      · simp only [hz]
      · have : ¬ τ (τ z) = τ z := fun h => hz (τ.injective h)
        simp only [hz, this, if_false]
    have : φ = (fun z => if τ z = z then 0 else φ z) + (fun z => if τ z = z then φ z else 0) := by
      funext z; simp only [Pi.add_apply]; split_ifs <;> simp
    rw [this]
    exact Submodule.add_mem_sup h1 h2
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Fx σ) (Fx τ)
  rw [e3, e2, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  have := ell_add σ; have := ell_add τ; have := ell_add (σ * τ)
  omega

/-! ### Cycle data: `(true, l)` is the balanced cycle `l, -l`, `(false, l)` is the pair of cycles `l` and `-l` -/

abbrev Item (V : Type*) := Bool × List V

def FF (ν : Perm V) (e : Item V) : Perm V := if e.1 then bl ν e.2 else pr ν e.2
def Pts (ν : Perm V) (e : Item V) : List V := e.2 ++ e.2.map ν

lemma FF_out {ν : Perm V} {e : Item V} {z : V} (h : z ∉ Pts ν e) : FF ν e z = z := by
  unfold FF Pts at *
  split_ifs
  · exact List.formPerm_apply_of_notMem h
  · rw [List.mem_append, not_or] at h; exact pr_out h.1 h.2

lemma FF_disj {ν : Perm V} {e e' : Item V} (h : (Pts ν e).Disjoint (Pts ν e')) : (FF ν e).Disjoint (FF ν e') := by
  intro z
  by_cases hz : z ∈ Pts ν e
  · exact .inr (FF_out (h hz))
  · exact .inl (FF_out hz)

/-- `v` is the product of the disjoint cycles listed in `Ls` -/
def Rep (ν v : Perm V) (Ls : List (Item V)) : Prop :=
  (Ls.flatMap (Pts ν)).Nodup ∧ v = (Ls.map (FF ν)).prod

lemma Rep.perm {ν v : Perm V} {Ls Ls' : List (Item V)} (h : Rep ν v Ls) (hp : Ls.Perm Ls') : Rep ν v Ls' := by
  refine ⟨((hp.flatMap_right (Pts ν)).nodup_iff).1 h.1, h.2.trans ?_⟩
  refine (hp.map (FF ν)).prod_eq' ?_
  rw [List.pairwise_map]
  exact (List.nodup_flatMap.1 h.1).2.imp fun h => (FF_disj h).commute

lemma Rep.cons {ν v : Perm V} {e : Item V} {Ls : List (Item V)} (h : Rep ν v (e :: Ls)) :
    ∃ w, Rep ν w Ls ∧ v = FF ν e * w ∧ (Pts ν e).Nodup ∧ (∀ z ∈ Pts ν e, w z = z) ∧ (FF ν e).Disjoint w := by
  obtain ⟨h1, h2⟩ := h
  rw [List.flatMap_cons, List.nodup_append'] at h1
  have key : ∀ (Ls : List (Item V)) (z : V), z ∉ Ls.flatMap (Pts ν) → (Ls.map (FF ν)).prod z = z := by
    intro Ls z
    induction Ls with
    | nil => simp
    | cons a t ih =>
      intro h
      rw [List.flatMap_cons, List.mem_append, not_or] at h
      rw [List.map_cons, List.prod_cons, Perm.mul_apply, ih h.2, FF_out h.1]
  refine ⟨_, ⟨h1.2.1, rfl⟩, by rw [h2, List.map_cons, List.prod_cons], h1.1, fun z hz => key Ls z (h1.2.2 hz), ?_⟩
  intro z
  by_cases hz : z ∈ Pts ν e
  · exact .inr (key Ls z (h1.2.2 hz))
  · exact .inl (FF_out hz)

/-- length of a cycle item -/
def el (e : Item V) : ℕ := if e.1 then 2 * e.2.length - 1 else 2 * (e.2.length - 1)

lemma ell_FF {ν : Perm V} {e : Item V} (h : (Pts ν e).Nodup) : ell (FF ν e) = el e := by
  unfold FF el Pts at *
  split_ifs
  · unfold bl; rw [ell_formPerm_eq h, List.length_append, List.length_map]; omega
  · exact ell_pr_eq h

lemma Rep.ell {ν : Perm V} : ∀ {Ls : List (Item V)} {v : Perm V}, Rep ν v Ls → TypeB.ell v = (Ls.map el).sum
  | [], v, h => by rw [h.2]; simp [ell_one]
  | e :: Ls, v, h => by
    obtain ⟨w, h1, h2, h3, _, h5⟩ := h.cons
    rw [h2, ell_disjoint h5, ell_FF h3, h1.ell, List.map_cons, List.sum_cons]

lemma Rep.act {ν v : Perm V} {Ls : List (Item V)} (h : Rep ν v Ls) {e : Item V} (he : e ∈ Ls) {z : V} (hz : z ∈ Pts ν e) :
    v z = FF ν e z := by
  obtain ⟨Ls', hp⟩ : ∃ Ls', Ls.Perm (e :: Ls') := ⟨_, List.perm_cons_erase he⟩
  obtain ⟨w, _, h2, _, h4, _⟩ := (h.perm hp).cons
  rw [h2, Perm.mul_apply, h4 z hz]

lemma Rep.out {ν v : Perm V} {Ls : List (Item V)} (h : Rep ν v Ls) {z : V} (hz : z ∉ Ls.flatMap (Pts ν)) : v z = z := by
  rw [h.2]
  clear h
  induction Ls with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.mem_append, not_or] at hz
    rw [List.map_cons, List.prod_cons, Perm.mul_apply, ih hz.2, FF_out hz.1]

/-- rotating the item so that a given point comes last -/
lemma item_end {ν : Perm V} (hν : ν * ν = 1) {e : Item V} (hn : (Pts ν e).Nodup) {y : V} (hy : y ∈ Pts ν e) :
    ∃ l, (Pts ν e).Perm (Pts ν (e.1, l ++ [y])) ∧ FF ν (e.1, l ++ [y]) = FF ν e ∧ (l ++ [y]).length = e.2.length := by
  have hh : ∀ l : List V, (l.map ν).map ν = l := fun l => by
    rw [List.map_map]
    have : (ν ∘ ν : V → V) = id := by funext z; exact congrArg (fun g : Perm V => g z) hν
    rw [this, List.map_id]
  obtain ⟨b, l0⟩ := e
  have key : ∀ l0 : List V, (Pts ν (b, l0)).Nodup → y ∈ l0 →
      ∃ l, (Pts ν (b, l0)).Perm (Pts ν (b, l ++ [y])) ∧ FF ν (b, l ++ [y]) = FF ν (b, l0) ∧ (l ++ [y]).length = l0.length := by
    intro l0 hn hy
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hy
    cases b with
    | false =>
      have hr : s ++ y :: t ~r (t ++ s) ++ [y] := by
        have : (s ++ [y]) ++ t ~r t ++ (s ++ [y]) := List.isRotated_append
        simpa using this
      refine ⟨t ++ s, hr.perm.append (hr.perm.map ν), ?_, hr.perm.length_eq.symm⟩
      exact pr_rot hr hn
    | true =>
      have hr : ((s ++ [y]) ++ (t ++ ((s ++ [y]) ++ t).map ν)) ~r (t.map ν ++ s ++ [y]) ++ (t.map ν ++ s ++ [y]).map ν := by
        have : ((s ++ [y]) ++ t ++ (s ++ [y]).map ν) ++ t.map ν ~r t.map ν ++ ((s ++ [y]) ++ t ++ (s ++ [y]).map ν) := List.isRotated_append
        have e1 : (t.map ν ++ s ++ [y]) ++ (t.map ν ++ s ++ [y]).map ν = t.map ν ++ ((s ++ [y]) ++ t ++ (s ++ [y]).map ν) := by
          simp only [List.map_append, hh, List.append_assoc]
        rw [e1]
        simpa using this
      have e0 : (s ++ y :: t) ++ (s ++ y :: t).map ν = (s ++ [y]) ++ (t ++ ((s ++ [y]) ++ t).map ν) := by simp
      refine ⟨t.map ν ++ s, ?_, ?_, by simp; omega⟩
      · unfold Pts; simp only; rw [e0]; exact hr.perm
      · unfold FF bl Pts at *
        simp only [if_true] at hn ⊢
        rw [e0] at hn ⊢
        exact (List.formPerm_eq_of_isRotated hn hr).symm
  by_cases h : y ∈ l0
  · exact key l0 hn h
  · have hy' : y ∈ l0.map ν := (List.mem_append.1 hy).resolve_left h
    have hp : (Pts ν (b, l0)).Perm (Pts ν (b, l0.map ν)) := by
      unfold Pts; simp only [hh]; exact List.perm_append_comm
    have hn' := (hp.nodup_iff).1 hn
    obtain ⟨l, h1, h2, h3⟩ := key (l0.map ν) hn' hy'
    refine ⟨l, hp.trans h1, h2.trans ?_, by simpa using h3⟩
    cases b with
    | false => exact pr_neg hν hn
    | true =>
      unfold FF bl; simp only [if_true, hh]
      exact (List.formPerm_eq_of_isRotated hn List.isRotated_append).symm

def Good (e : Item V) : Prop := if e.1 then 1 ≤ e.2.length else 2 ≤ e.2.length

lemma refl2_mul_self {ν : Perm V} {y x : V} (h : ([y, x] ++ [y, x].map ν).Nodup) : refl2 ν y x * refl2 ν y x = 1 := by
  have h1 := formPerm_comm (List.nodup_append'.1 h).2.2
  simp only [List.map_cons, List.map_nil, List.formPerm_pair] at h1
  unfold refl2
  calc _ = swap y x * (swap (ν y) (ν x) * swap y x) * swap (ν y) (ν x) := by simp only [mul_assoc]
    _ = _ := by rw [← h1, ← mul_assoc, swap_mul_self, one_mul, swap_mul_self]

lemma Rep.moves {ν v : Perm V} (hν : ν * ν = 1) {Ls : List (Item V)} (h2 : Rep ν v Ls) (h3 : ∀ e ∈ Ls, Good e) {z : V} (hz : v z = z) :
    z ∉ Ls.flatMap (Pts ν) := by
  intro hmem
  obtain ⟨e, he, hze⟩ := List.mem_flatMap.1 hmem
  have := h2.act he hze
  have hne := (List.nodup_flatMap.1 h2.1).1 e he
  obtain ⟨l, p1, p2, p3⟩ := item_end hν hne hze
  have hn' : ((l ++ [z]) ++ (l ++ [z]).map ν).Nodup := p1.nodup_iff.1 hne
  rw [← p2, hz] at this
  have hg := h3 e he
  obtain ⟨b, l0⟩ := e
  have key : ∀ w : List V, w.Nodup → (h : l.length + 1 < w.length) → w[l.length] = z → z = w.formPerm z → False := by
    intro w hw h h7 h8
    have h5 := List.formPerm_apply_lt_getElem _ hw l.length h
    rw [h7, ← h8] at h5
    have := (List.Nodup.getElem_inj_iff hw (hi := by omega) (hj := h)).1 (h7.trans h5)
    omega
  cases b
  · simp only [Good, Bool.false_eq_true, if_false] at hg
    simp only [FF, Bool.false_eq_true, if_false] at this
    rw [pr_left hn' (by simp)] at this
    cases l with
    | nil => simp at p3; omega
    | cons a l =>
      have h5 := List.formPerm_apply_getLast a (l ++ [z])
      have h6 : (a :: (l ++ [z])).getLast (List.cons_ne_nil _ _) = z := by simp
      rw [h6] at h5
      have h7 : z = a := this.trans h5
      have := (List.nodup_append'.1 hn').1
      rw [h7] at this
      simp at this
  · simp only [FF, if_true, bl] at this
    exact key _ hn' (by simp) (by simp [List.getElem_append]) this

/-- every permutation commuting with `ν` is a product of disjoint items -/
lemma exists_rep {ν : Perm V} (hν : ν * ν = 1) (hfix : ∀ z, ν z ≠ z) (v : Perm V) (hv : ν * v = v * ν) :
    ∃ Ls, Rep ν v Ls ∧ ∀ e ∈ Ls, Good e := by
  classical
  have nn : ∀ z, ν (ν z) = z := fun z => congrArg (fun g : Perm V => g z) hν
  induction hN : v.support.card using Nat.strong_induction_on generalizing v with
  | _ N ih =>
  have hc : ∀ z, v (ν z) = ν (v z) := fun z => (congrArg (fun g : Perm V => g z) hv).symm
  by_cases h1 : v = 1
  · exact ⟨[], ⟨by simp, by simpa using h1⟩, by simp⟩
  obtain ⟨y, hy⟩ : ∃ y, v y ≠ y := by
    by_contra h; push Not at h; exact h1 (Equiv.ext h)
  obtain ⟨x, hx⟩ : ∃ x, x = v y := ⟨_, rfl⟩
  have hxy : x ≠ y := hx ▸ hy
  have hxs : v x ≠ x := fun h => hxy (v.injective (h.trans hx))
  by_cases hb : x = ν y
  · -- balanced 2-cycle
    have hvx : v x = y := by rw [hb, hc, ← hx, hb, nn]
    set v' := v * swap y x with hv'
    have e1 : ν * swap y x * ν⁻¹ = swap y x := by
      rw [← swap_apply_apply, hb, nn, swap_comm]
    have hv'c : ν * v' = v' * ν := by
      have : ν * swap y x = swap y x * ν := mul_inv_eq_iff_eq_mul.1 e1
      rw [hv', ← mul_assoc, hv, mul_assoc, this, mul_assoc]
    have fy : v' y = y := by rw [hv', Perm.mul_apply, swap_apply_left, hvx]
    have fx : v' x = x := by rw [hv', Perm.mul_apply, swap_apply_right, ← hx]
    have fz : ∀ z, z ≠ y → z ≠ x → v' z = v z := fun z a b => by rw [hv', Perm.mul_apply, swap_apply_of_ne_of_ne a b]
    have hss : v'.support ⊂ v.support := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨y, Perm.mem_support.2 hy, by rw [Perm.mem_support, not_not]; exact fy⟩
      · intro z hz
        rw [Perm.mem_support] at hz ⊢
        by_cases a : z = y; · exact a ▸ hy
        by_cases b : z = x; · exact b ▸ hxs
        rwa [fz z a b] at hz
    obtain ⟨Ls, h2, h3⟩ := ih _ (hN ▸ card_lt_card hss) v' hv'c rfl
    have hout := fun z => h2.moves hν h3 (z := z)
    refine ⟨(true, [y]) :: Ls, ⟨?_, ?_⟩, ?_⟩
    · rw [List.flatMap_cons, List.nodup_append']
      refine ⟨by simp [Pts, (hfix y).symm], h2.1, ?_⟩
      intro z hz
      have : z = y ∨ z = x := by simpa [Pts, ← hb] using hz
      rcases this with rfl | rfl
      · exact hout _ fy
      · exact hout _ fx
    · rw [List.map_cons, List.prod_cons, ← h2.2]
      have : FF ν (true, [y]) = swap y x := by simp [FF, bl, hb]
      rw [this]
      have hd : (swap y x).Disjoint v' := by
        intro z
        by_cases a : z = y; · right; rw [a]; exact fy
        by_cases b : z = x; · right; rw [b]; exact fx
        left; exact swap_apply_of_ne_of_ne a b
      rw [hd.commute.eq, hv', mul_assoc, swap_mul_self, mul_one]
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · simp [Good]
      · exact h3 e he
  · -- cut `x` out of its cycle
    have hn4 : ([y, x] ++ [y, x].map ν).Nodup := by
      have a1 : y ≠ ν x := fun h => hb (by rw [h, nn])
      have a2 : ν y ≠ ν x := fun h => hxy (ν.injective h).symm
      have a3 := (hfix y).symm; have a4 := (hfix x).symm
      have a5 := hxy.symm
      have a6 : x ≠ ν y := hb
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨a5, a3, a1⟩, ⟨a6, a4⟩, a2⟩
    have hr2 := refl2_mul_self hn4
    have hn4' := hn4
    set v' := v * refl2 ν y x with hv'
    have hrc : ν * refl2 ν y x = refl2 ν y x * ν := by
      have := pr_comm hν hn4
      simpa [pr, refl2] using this
    have hv'c : ν * v' = v' * ν := by rw [hv', ← mul_assoc, hv, mul_assoc, hrc, mul_assoc]
    have hvv : v = v' * refl2 ν y x := by rw [hv', mul_assoc, hr2, mul_one]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn4
    obtain ⟨⟨_, n1, n2⟩, ⟨n3, n4⟩, n5, _⟩ := hn4
    have fx : v' x = x := by
      rw [hv', Perm.mul_apply, refl2, Perm.mul_apply, swap_apply_of_ne_of_ne n3 n4, swap_apply_right, ← hx]
    have fx' : v' (ν x) = ν x := by
      have := congrArg (fun g : Perm V => g x) hv'c
      simp only [Perm.mul_apply] at this
      rw [← this, fx]
    have fz : ∀ z, z ≠ y → z ≠ x → z ≠ ν y → z ≠ ν x → v' z = v z := fun z a b c d => by
      rw [hv', Perm.mul_apply, refl2, Perm.mul_apply, swap_apply_of_ne_of_ne c d, swap_apply_of_ne_of_ne a b]
    have hss : v'.support ⊂ v.support := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨x, Perm.mem_support.2 hxs, by rw [Perm.mem_support, not_not]; exact fx⟩
      · intro z hz
        rw [Perm.mem_support] at hz ⊢
        by_cases a : z = y; · exact a ▸ hy
        by_cases b : z = x; · exact b ▸ hxs
        by_cases c : z = ν y; · rw [c, hc]; exact fun h => hy (ν.injective h)
        by_cases d : z = ν x; · rw [d, hc]; exact fun h => hxs (ν.injective h)
        rwa [fz z a b c d] at hz
    obtain ⟨Ls, h2, h3⟩ := ih _ (hN ▸ card_lt_card hss) v' hv'c rfl
    have hx1 := h2.moves hν h3 fx
    have hx2 := h2.moves hν h3 fx'
    have hxν : x ≠ ν x := (hfix x).symm
    have hcount : ∀ (F l : List V), (F ++ ((l ++ [y, x]) ++ (l ++ [y, x]).map ν)).Perm (x :: ν x :: (F ++ ((l ++ [y]) ++ (l ++ [y]).map ν))) := by
      intro F l
      rw [← Multiset.coe_eq_coe]
      simp only [List.map_append, List.map_cons, List.map_nil, ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add]
      abel
    by_cases hmem : y ∈ Ls.flatMap (Pts ν)
    · obtain ⟨e, he, hye⟩ := List.mem_flatMap.1 hmem
      have hp : Ls.Perm (Ls.erase e ++ [e]) := (List.perm_cons_erase he).trans (List.perm_append_singleton _ _).symm
      have h4 := h2.perm hp
      have hne := (List.nodup_flatMap.1 h2.1).1 e he
      obtain ⟨l, p1, p2, p3⟩ := item_end hν hne hye
      have hnd : ((Ls.erase e).flatMap (Pts ν) ++ ((l ++ [y, x]) ++ (l ++ [y, x]).map ν)).Nodup := by
        have h5 : ((Ls.erase e).flatMap (Pts ν) ++ ((l ++ [y]) ++ (l ++ [y]).map ν)).Perm (Ls.flatMap (Pts ν)) := by
          refine List.Perm.trans ?_ (hp.flatMap_right (Pts ν)).symm
          rw [List.flatMap_append, List.flatMap_singleton]
          exact p1.symm.append_left _
        rw [(hcount _ _).nodup_iff, List.nodup_cons, List.nodup_cons, List.mem_cons, h5.mem_iff, h5.mem_iff, h5.nodup_iff]
        exact ⟨not_or.2 ⟨hxν, hx1⟩, hx2, h2.1⟩
      refine ⟨Ls.erase e ++ [(e.1, l ++ [y, x])], ⟨by rw [List.flatMap_append, List.flatMap_singleton]; exact hnd, ?_⟩, ?_⟩
      · have h6 := h4.2
        rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ← p2] at h6
        have h7 : FF ν (e.1, l ++ [y, x]) = FF ν (e.1, l ++ [y]) * refl2 ν y x := by
          have := (List.nodup_append'.1 hnd).2.1
          unfold FF; simp only; split_ifs
          · exact bl_snoc this
          · exact pr_snoc this
        rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, h7, ← mul_assoc, ← h6]; exact hvv
      · intro e' he'
        rcases List.mem_append.1 he' with he' | he'
        · exact h3 e' (List.mem_of_mem_erase he')
        · rw [List.mem_singleton.1 he']
          unfold Good; simp
    · have h5 : v' y = y := h2.out hmem
      have h6 : v' (ν y) = ν y := by
        have := congrArg (fun g : Perm V => g y) hv'c
        simp only [Perm.mul_apply] at this
        rw [← this, h5]
      have hy2 := h2.moves hν h3 h6
      refine ⟨Ls ++ [(false, [y, x])], ⟨?_, ?_⟩, ?_⟩
      · rw [List.flatMap_append, List.flatMap_singleton, List.nodup_append']
        refine ⟨h2.1, hn4', ?_⟩
        intro z hz hz'
        have : z = y ∨ z = x ∨ z = ν y ∨ z = ν x := by simpa [Pts] using hz'
        rcases this with rfl | rfl | rfl | rfl
        · exact hmem hz
        · exact hx1 hz
        · exact hy2 hz
        · exact hx2 hz
      · rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ← h2.2, hvv]
        congr 1
        
      · intro e' he'
        rcases List.mem_append.1 he' with he' | he'
        · exact h3 e' he'
        · rw [List.mem_singleton.1 he']; simp [Good]

end TypeB
end Part7

section Part8
open Equiv Finset

namespace TypeB

/-! ### Reflections -/
section
variable {V : Type*} [Fintype V] [DecidableEq V]

def Rp (ν w : Perm V) : Prop := ∃ y x, ([y, x] ++ [y, x].map ν).Nodup ∧ w = refl2 ν y x
def Rb (ν w : Perm V) : Prop := ∃ y, w = swap y (ν y)

lemma pr_refl {ν : Perm V} (l : List V) : (l ++ l.map ν).Nodup →
    ∃ R : List (Perm V), R.length = l.length - 1 ∧ (∀ f ∈ R, Rp ν f) ∧ R.prod = pr ν l := by
  induction l using List.reverseRecOn with
  | nil => exact fun _ => ⟨[], by simp, by simp, by simp [pr]⟩
  | append_singleton l x ih =>
    intro hn
    rcases List.eq_nil_or_concat l with rfl | ⟨u, y, rfl⟩
    · exact ⟨[], by simp, by simp, by simp [pr]⟩
    · rw [List.concat_eq_append] at ih hn ⊢
      rw [List.append_assoc u, List.singleton_append] at hn ⊢
      have h1 : ((u ++ [y]) ++ (u ++ [y]).map ν).Nodup := by
        have : u ++ [y, x] = (u ++ [y]) ++ [x] := by simp
        rw [this] at hn; exact nodup_left hn
      obtain ⟨R, a, b, c⟩ := ih h1
      refine ⟨R ++ [refl2 ν y x], by simp at a ⊢; omega, ?_, by rw [List.prod_append, c, List.prod_singleton, pr_snoc hn]⟩
      intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · exact b f hf
      · exact ⟨y, x, nodup_right hn, List.mem_singleton.1 hf⟩

lemma bl_refl {ν : Perm V} (l : List V) : l ≠ [] → (l ++ l.map ν).Nodup →
    ∃ (y : V) (R : List (Perm V)), R.length = l.length - 1 ∧ (∀ f ∈ R, Rp ν f) ∧ (swap y (ν y) :: R).prod = bl ν l := by
  induction l using List.reverseRecOn with
  | nil => exact fun h => absurd rfl h
  | append_singleton l x ih =>
    intro _ hn
    rcases List.eq_nil_or_concat l with rfl | ⟨u, y, rfl⟩
    · exact ⟨x, [], by simp, by simp, by simp [bl]⟩
    · rw [List.concat_eq_append] at ih hn ⊢
      rw [List.append_assoc u, List.singleton_append] at hn ⊢
      have h1 : ((u ++ [y]) ++ (u ++ [y]).map ν).Nodup := by
        have : u ++ [y, x] = (u ++ [y]) ++ [x] := by simp
        rw [this] at hn; exact nodup_left hn
      obtain ⟨z, R, a, b, c⟩ := ih (by simp) h1
      refine ⟨z, R ++ [refl2 ν y x], by simp at a ⊢; omega, ?_, by
        rw [← List.cons_append, List.prod_append, c, List.prod_singleton, bl_snoc hn]⟩
      intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · exact b f hf
      · exact ⟨y, x, nodup_right hn, List.mem_singleton.1 hf⟩

/-- lists of `r` reflections, `b` of them balanced -/
inductive RL (ν : Perm V) : List (Perm V) → ℕ → ℕ → Prop
  | nil : RL ν [] 0 0
  | p {f L r b} : Rp ν f → RL ν L r b → RL ν (f :: L) (r + 1) b
  | b {f L r b} : Rb ν f → RL ν L r b → RL ν (f :: L) (r + 1) (b + 1)

lemma RL.append {ν : Perm V} {L L' : List (Perm V)} {r r' b b' : ℕ} (h : RL ν L r b) (h' : RL ν L' r' b') : RL ν (L ++ L') (r + r') (b + b') := by
  induction h with
  | nil => simpa using h'
  | p hf _ ih => have := RL.p hf ih; rw [List.cons_append, Nat.add_right_comm]; exact this
  | b hf _ ih => have := RL.b hf ih; rw [List.cons_append, Nat.add_right_comm, Nat.add_right_comm _ 1 b']; exact this

lemma RL.of_p {ν : Perm V} : ∀ {R : List (Perm V)}, (∀ f ∈ R, Rp ν f) → RL ν R R.length 0
  | [], _ => .nil
  | f :: R, h => .p (h f (by simp)) (RL.of_p fun g hg => h g (by simp [hg]))

lemma RL.length {ν : Perm V} {L : List (Perm V)} {r b : ℕ} (h : RL ν L r b) : L.length = r := by
  induction h with
  | nil => rfl
  | p _ _ ih => simp [ih]
  | b _ _ ih => simp [ih]

def wt (e : Item V) : ℕ := if e.1 then e.2.length else e.2.length - 1
def bt (e : Item V) : ℕ := if e.1 then 1 else 0

lemma FF_refl {ν : Perm V} {e : Item V} (hg : Good e) (hn : (Pts ν e).Nodup) : ∃ R, RL ν R (wt e) (bt e) ∧ R.prod = FF ν e := by
  obtain ⟨b, l⟩ := e
  cases b
  · obtain ⟨R, a, b, c⟩ := pr_refl l hn
    refine ⟨R, ?_, by simpa [FF] using c⟩
    have := RL.of_p b; simpa [wt, bt, a] using this
  · have hl : 1 ≤ l.length := by simpa [Good] using hg
    obtain ⟨y, R, a, b, c⟩ := bl_refl l (List.ne_nil_of_length_pos hl) hn
    refine ⟨swap y (ν y) :: R, ?_, by simpa [FF] using c⟩
    have := RL.b (f := swap y (ν y)) ⟨y, rfl⟩ (RL.of_p b)
    simp only [wt, bt, if_true]
    have h2 : l.length = R.length + 1 := by omega
    rw [h2]; exact this

lemma Rep.refl {ν : Perm V} : ∀ {Ls : List (Item V)} {v : Perm V}, Rep ν v Ls → (∀ e ∈ Ls, Good e) →
    ∃ R, RL ν R (Ls.map wt).sum (Ls.map bt).sum ∧ R.prod = v
  | [], v, h, _ => ⟨[], .nil, by rw [h.2]; simp⟩
  | e :: Ls, v, h, hg => by
    obtain ⟨w, h1, h2, h3, _⟩ := h.cons
    obtain ⟨R, a, b⟩ := FF_refl (hg e (by simp)) h3
    obtain ⟨R', a', b'⟩ := h1.refl fun e he => hg e (by simp [he])
    exact ⟨R ++ R', by simpa using a.append a', by rw [List.prod_append, b, b', h2]⟩

lemma wt_el {e : Item V} (hg : Good e) : 2 * wt e = el e + bt e := by
  unfold wt el bt Good at *
  split_ifs at * <;> omega

lemma RL.conj {ν g : Perm V} (hg : ν * g = g * ν) {L : List (Perm V)} {r b : ℕ} (h : RL ν L r b) : RL ν (L.map fun f => g * f * g⁻¹) r b := by
  have hc : ∀ z, ν (g z) = g (ν z) := fun z => congrArg (fun h : Perm V => h z) hg
  induction h with
  | nil => exact .nil
  | p hf _ ih =>
    refine .p ?_ ih
    obtain ⟨y, x, a, rfl⟩ := hf
    refine ⟨g y, g x, ?_, ?_⟩
    · have := nodup_conj hg a; simpa using this
    · unfold refl2
      rw [hc, hc]; simp only [swap_apply_apply]; group
  | b hf _ ih =>
    refine .b ?_ ih
    obtain ⟨y, rfl⟩ := hf
    exact ⟨g y, by rw [hc, swap_apply_apply]⟩

lemma conj_prod {G : Type*} [Group G] (g : G) (L : List G) : (L.map fun f => g * f * g⁻¹).prod = g * L.prod * g⁻¹ := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.prod_cons, ih]; group

lemma sign_RL {ν : Perm V} (hfix : ∀ z, ν z ≠ z) {L : List (Perm V)} {r b : ℕ} (h : RL ν L r b) : Perm.sign L.prod = (-1) ^ b := by
  induction h with
  | nil => simp
  | p hf _ ih =>
    obtain ⟨y, x, a, rfl⟩ := hf
    have h1 : y ≠ x := by rintro rfl; simp at a
    rw [List.prod_cons, map_mul, ih, refl2, map_mul, Perm.sign_swap h1, Perm.sign_swap (ν.injective.ne h1)]; simp
  | b hf _ ih =>
    obtain ⟨y, rfl⟩ := hf
    rw [List.prod_cons, map_mul, ih, Perm.sign_swap (hfix y).symm, pow_succ, mul_comm]

end

/-! ### The concrete setting: `ℤ/2N`, `ν = +N`, `c = +1` -/
section
variable {N : ℕ} [NeZero N]

abbrev Z2 (N : ℕ) := ZMod (2 * N)

def nu (N : ℕ) : Perm (Z2 N) := Equiv.addRight (N : Z2 N)
def cc (N : ℕ) : Perm (Z2 N) := Equiv.addRight 1

instance : NeZero (2 * N) := ⟨by have := NeZero.ne N; omega⟩

lemma cast_two : ((2 * N : ℕ) : Z2 N) = 0 := ZMod.natCast_self _

lemma cyc : Cyc (nu N) (cc N) N (fun i : ℤ => (i : Z2 N)) := by
  have h : (N : Z2 N) + N = 0 := by have := cast_two (N := N); push_cast at this; linear_combination this
  refine ⟨Nat.pos_of_ne_zero (NeZero.ne N), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext1 z; simp [nu, add_assoc, h]
  · ext1 z; simp [nu, cc, add_right_comm]
  · intro i j
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← dvd_neg]; push_cast; rw [neg_sub]
  · intro i; simp [cc]
  · intro i; simp [nu]
  · intro z hz; exact absurd (ZMod.intCast_zmod_cast z).symm (hz _)

lemma nu_ne (z : Z2 N) : nu N z ≠ z := by
  have C := cyc (N := N)
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, z = i := ⟨_, (ZMod.intCast_zmod_cast z).symm⟩
  have := C.neg i
  rw [this]
  have hN := C.pos
  exact C.ne_of (P := fun i : ℤ => (i : Z2 N)) (by omega) (by omega) (by omega)

/-- signed displacement, in `(-N, N]` -/
def Dd (w : Perm (Z2 N)) (a : Z2 N) : ℤ := (w a - a).valMinAbs

lemma Dd_mem (w : Perm (Z2 N)) (a : Z2 N) : -(N : ℤ) < Dd w a ∧ Dd w a ≤ N := by
  have := ZMod.valMinAbs_mem_Ioc (w a - a)
  simp only [Set.mem_Ioc] at this; push_cast at this
  unfold Dd; omega

lemma Dd_cast (w : Perm (Z2 N)) (a : Z2 N) : ((Dd w a : ℤ) : Z2 N) = w a - a := ZMod.coe_valMinAbs _

lemma Dd_eq {w : Perm (Z2 N)} {a : Z2 N} {x : ℤ} (h : (x : Z2 N) = w a - a) (h1 : -(N : ℤ) < x) (h2 : x ≤ N) : Dd w a = x := by
  unfold Dd
  rw [ZMod.valMinAbs_spec]
  exact ⟨h.symm, by simp only [Set.mem_Ioc]; push_cast; omega⟩

def ps (x : ℤ) : ℤ := if 0 < x then 1 else 0

lemma sum_p {w : Perm (Z2 N)} (h : Rp (nu N) w) : ∑ a, Dd w a = 0 ∧ ∑ a, ps (Dd w a) = 2 := by
  obtain ⟨y, x, hn, rfl⟩ := h
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6, _⟩ := hn
  set g := Dd (refl2 (nu N) y x) y with hg
  have v1 : refl2 (nu N) y x y = x := by
    rw [refl2, Perm.mul_apply, swap_apply_of_ne_of_ne a2 a3, swap_apply_left]
  have v2 : refl2 (nu N) y x x = y := by
    rw [refl2, Perm.mul_apply, swap_apply_of_ne_of_ne a4 a5, swap_apply_right]
  have v3 : refl2 (nu N) y x (nu N y) = nu N x := by
    rw [refl2, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm a3) (Ne.symm a5)]
  have v4 : refl2 (nu N) y x (nu N x) = nu N y := by
    rw [refl2, Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne (Ne.symm a2) (Ne.symm a4)]
  have gm := Dd_mem (refl2 (nu N) y x) y
  have gc := Dd_cast (refl2 (nu N) y x) y
  rw [v1] at gc
  rw [← hg] at gm gc
  have g0 : g ≠ 0 := by intro h; rw [h] at gc; push_cast at gc; exact a1 (sub_eq_zero.1 gc.symm).symm
  have gN : g ≠ N := by
    intro h; rw [h] at gc; push_cast at gc
    exact a4 (by simp only [nu, Equiv.coe_addRight]; rw [gc]; ring)
  have d2 : Dd (refl2 (nu N) y x) x = -g := Dd_eq (by rw [v2]; push_cast; rw [gc]; ring) (by omega) (by omega)
  have d3 : Dd (refl2 (nu N) y x) (nu N y) = g := Dd_eq (by rw [v3, gc]; simp [nu]) (by omega) (by omega)
  have d4 : Dd (refl2 (nu N) y x) (nu N x) = -g := Dd_eq (by rw [v4]; push_cast; rw [gc]; simp [nu]) (by omega) (by omega)
  have hS : ∀ F : ℤ → ℤ, F 0 = 0 → ∑ a, F (Dd (refl2 (nu N) y x) a) = F g + F (-g) + F g + F (-g) := by
    intro F hF
    rw [← sum_subset (subset_univ {y, x, nu N y, nu N x})]
    · rw [sum_insert (by simp [a1, a2, a3]), sum_insert (by simp [a4, a5]), sum_insert (by simpa using a6), sum_singleton, d2, d3, d4, ← hg]; ring
    · intro z _ hz
      simp only [mem_insert, mem_singleton, not_or] at hz
      have : refl2 (nu N) y x z = z := by
        rw [refl2, Perm.mul_apply, swap_apply_of_ne_of_ne hz.2.2.1 hz.2.2.2, swap_apply_of_ne_of_ne hz.1 hz.2.1]
      rw [Dd, this, sub_self, ZMod.valMinAbs_zero, hF]
  refine ⟨by have := hS id rfl; simp only [id] at this; rw [this]; ring, ?_⟩
  rw [hS ps (by simp [ps])]
  unfold ps
  rcases lt_or_gt_of_ne g0 with h | h
  · rw [if_neg (by omega), if_pos (by omega)]; norm_num
  · rw [if_pos (by omega), if_neg (by omega)]; norm_num

lemma sum_b {w : Perm (Z2 N)} (h : Rb (nu N) w) : ∑ a, Dd w a = 2 * N ∧ ∑ a, ps (Dd w a) = 2 := by
  obtain ⟨y, rfl⟩ := h
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have a1 := (nu_ne y).symm
  have h : (N : Z2 N) + N = 0 := by have := cast_two (N := N); push_cast at this; linear_combination this
  have d1 : Dd (swap y (nu N y)) y = N := Dd_eq (by rw [swap_apply_left]; simp [nu]) (by omega) (by omega)
  have d2 : Dd (swap y (nu N y)) (nu N y) = N := Dd_eq (by rw [swap_apply_right]; simp only [nu, Equiv.coe_addRight]; push_cast; linear_combination h) (by omega) (by omega)
  have hS : ∀ F : ℤ → ℤ, F 0 = 0 → ∑ a, F (Dd (swap y (nu N y)) a) = F N + F N := by
    intro F hF
    rw [← sum_subset (subset_univ {y, nu N y})]
    · rw [sum_insert (by simpa using a1), sum_singleton, d1, d2]
    · intro z _ hz
      simp only [mem_insert, mem_singleton, not_or] at hz
      rw [Dd, swap_apply_of_ne_of_ne hz.1 hz.2, sub_self, ZMod.valMinAbs_zero, hF]
  refine ⟨by have := hS id rfl; simp only [id] at this; rw [this]; ring, ?_⟩
  rw [hS ps (by simp [ps])]
  unfold ps; rw [if_pos (by omega)]; norm_num

/-- total displacement and number of ascents along the trajectory of `a` -/
def SS : List (Perm (Z2 N)) → Z2 N → ℤ
  | [], _ => 0
  | f :: L, a => SS L a + Dd f (L.prod a)
def AA : List (Perm (Z2 N)) → Z2 N → ℤ
  | [], _ => 0
  | f :: L, a => AA L a + ps (Dd f (L.prod a))

lemma SS_append (L L' : List (Perm (Z2 N))) (a : Z2 N) : SS (L ++ L') a = SS L' a + SS L (L'.prod a) := by
  induction L with
  | nil => simp [SS]
  | cons f L ih => simp only [List.cons_append, SS, ih, List.prod_append, Perm.mul_apply]; ring

lemma AA_append (L L' : List (Perm (Z2 N))) (a : Z2 N) : AA (L ++ L') a = AA L' a + AA L (L'.prod a) := by
  induction L with
  | nil => simp [AA]
  | cons f L ih => simp only [List.cons_append, AA, ih, List.prod_append, Perm.mul_apply]; ring

lemma SS_cast (L : List (Perm (Z2 N))) (a : Z2 N) : ((SS L a : ℤ) : Z2 N) = L.prod a - a := by
  induction L with
  | nil => simp [SS]
  | cons f L ih => simp only [SS, Int.cast_add, ih, Dd_cast, List.prod_cons, Perm.mul_apply]; ring

lemma ps_nonneg (x : ℤ) : 0 ≤ ps x := by unfold ps; split_ifs <;> simp

lemma AA_nonneg (L : List (Perm (Z2 N))) (a : Z2 N) : 0 ≤ AA L a := by
  induction L with
  | nil => simp [AA]
  | cons f L ih => simp only [AA]; have := ps_nonneg (Dd f (L.prod a)); omega

lemma SS_le (L : List (Perm (Z2 N))) (a : Z2 N) : SS L a ≤ N * AA L a := by
  induction L with
  | nil => simp [SS, AA]
  | cons f L ih =>
    simp only [SS, AA]
    have h : Dd f (L.prod a) ≤ N * ps (Dd f (L.prod a)) := by
      have := Dd_mem f (L.prod a)
      unfold ps; split_ifs <;> simp <;> omega
    rw [mul_add]; omega

lemma sums {L : List (Perm (Z2 N))} {r b : ℕ} (h : RL (nu N) L r b) : ∑ a, SS L a = 2 * N * b ∧ ∑ a, AA L a = 2 * r := by
  induction h with
  | nil => simp [SS, AA]
  | @p f L r b hf _ ih =>
    simp only [SS, AA, sum_add_distrib, ih.1, ih.2]
    rw [Equiv.sum_comp L.prod (fun a => Dd f a), Equiv.sum_comp L.prod (fun a => ps (Dd f a)), (sum_p hf).1, (sum_p hf).2]
    push_cast; constructor <;> ring
  | @b f L r b hf _ ih =>
    simp only [SS, AA, sum_add_distrib, ih.1, ih.2]
    rw [Equiv.sum_comp L.prod (fun a => Dd f a), Equiv.sum_comp L.prod (fun a => ps (Dd f a)), (sum_b hf).1, (sum_b hf).2]
    push_cast; constructor <;> ring

lemma sign_cc : Perm.sign (cc N) = -1 := by
  have C := cyc (N := N)
  have h := C.c_eq
  have hn := C.run_nodup (k := N - 1) (by have := C.pos; omega) 0
  obtain ⟨y, R, _, b, c⟩ := bl_refl _ (by simp [runL]) hn
  rw [h, ← c, sign_RL nu_ne (RL.b ⟨y, rfl⟩ (RL.of_p b))]; simp

/-- **Key count.** A product of `r` reflections equal to `c`, `b` of them balanced, has `r ≥ N + b - 1`
and `b` odd; if `r ≤ N` then every trajectory `a ↦ a + 1` makes exactly one step up. -/
theorem key {L : List (Perm (Z2 N))} {r b : ℕ} (h : RL (nu N) L r b) (hc : L.prod = cc N) :
    N + b ≤ r + 1 ∧ 1 ≤ b ∧ (r ≤ N → ∀ a, SS L a = 1 ∧ AA L a = 1) := by
  have hN : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨h1, h2⟩ := sums h
  have hb : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with rfl | h'
    · have := sign_RL nu_ne h
      rw [hc, sign_cc] at this; simp at this
    · exact h'
  have hj : ∀ a, ∃ j : ℤ, SS L a = 1 + 2 * N * j := by
    intro a
    have : ((SS L a : ℤ) : Z2 N) = ((1 : ℤ) : Z2 N) := by rw [SS_cast, hc]; simp [cc]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at this
    obtain ⟨t, ht⟩ := this
    exact ⟨-t, by push_cast at ht; linarith⟩
  choose j hj using hj
  have hA : ∀ a, 2 * j a + 1 ≤ AA L a := by
    intro a
    have s1 := SS_le L a
    have s2 := AA_nonneg L a
    rcases lt_or_ge (j a) 0 with h | h
    · omega
    · rw [hj] at s1
      by_contra hc
      have : N * AA L a ≤ N * (2 * j a) := mul_le_mul_of_nonneg_left (by omega) hN.le
      nlinarith
  have hcard : (∑ _a : Z2 N, (1 : ℤ)) = 2 * N := by simp [ZMod.card]
  have e1 : ∑ a, j a = b - 1 := by
    have : ∑ a, SS L a = 2 * N + 2 * N * ∑ a, j a := by
      rw [sum_congr rfl fun a _ => hj a, sum_add_distrib, hcard, mul_sum]
    rw [h1] at this
    have h3 : (2 * N : ℤ) * (b - 1 - ∑ a, j a) = 0 := by linear_combination this
    rcases mul_eq_zero.1 h3 with h | h
    · omega
    · linarith
  have e2 : ∑ a, (2 * j a + 1) = 2 * (b - 1) + 2 * N := by rw [sum_add_distrib, ← mul_sum, e1, hcard]
  have e3 := sum_le_sum fun a (_ : a ∈ (univ : Finset (Z2 N))) => hA a
  rw [e2, h2] at e3
  refine ⟨by omega, hb, fun hr => ?_⟩
  have e4 : ∑ a, (AA L a - (2 * j a + 1)) = 0 := by
    apply le_antisymm
    · rw [sum_sub_distrib, e2, h2]; omega
    · exact sum_nonneg fun a _ => by linarith [hA a]
  have e5 := (sum_eq_zero_iff_of_nonneg fun a _ => by linarith [hA a]).1 e4
  have hb1 : b = 1 := by omega
  have hj0 : ∀ a, 0 ≤ j a := fun a => by have := e5 a (mem_univ a); have := AA_nonneg L a; omega
  have e6 : ∑ a, j a = 0 := by rw [e1, hb1]; norm_num
  have e7 := (sum_eq_zero_iff_of_nonneg fun a _ => hj0 a).1 e6
  intro a
  have := e5 a (mem_univ a); have h8 := e7 a (mem_univ a)
  rw [hj, h8]; constructor
  · ring
  · omega

/-- a contiguous piece `B` of such a product: its displacement is the trajectory sum -/
lemma piece {A B C' : List (Perm (Z2 N))} (h : ∀ a, SS (A ++ (B ++ C')) a = 1 ∧ AA (A ++ (B ++ C')) a = 1) (a : Z2 N) :
    Dd B.prod a = SS B a ∧ ps (Dd B.prod a) = AA B a := by
  obtain ⟨h1, h2⟩ := h (C'.prod⁻¹ a)
  rw [SS_append, SS_append] at h1
  rw [AA_append, AA_append] at h2
  have e : C'.prod (C'.prod⁻¹ a) = a := by simp
  rw [e] at h1 h2
  have a1 := SS_le C' (C'.prod⁻¹ a); have a2 := SS_le B a; have a3 := SS_le A ((B ++ C').prod (C'.prod⁻¹ a))
  have b1 := AA_nonneg C' (C'.prod⁻¹ a); have b2 := AA_nonneg B a; have b3 := AA_nonneg A ((B ++ C').prod (C'.prod⁻¹ a))
  have hN : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hc : ((SS B a : ℤ) : Z2 N) = B.prod a - a := SS_cast B a
  generalize SS A _ = s1 at *; generalize AA A _ = t1 at *
  generalize SS C' _ = s2 at *; generalize AA C' _ = t2 at *
  rcases (by omega : (AA B a = 1 ∧ t1 = 0 ∧ t2 = 0) ∨ (AA B a = 0 ∧ t1 = 1 ∧ t2 = 0) ∨ (AA B a = 0 ∧ t1 = 0 ∧ t2 = 1)) with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ <;>
    rw [x] at a2 <;> simp only [mul_zero, mul_one] at a1 a2 a3 <;> have hD := Dd_eq hc (by omega) (by omega) <;> refine ⟨hD, ?_⟩ <;> rw [hD, x] <;> unfold ps
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]
  · rw [if_neg (by omega)]

end
end TypeB
end Part8

section Part9
open Equiv Finset

namespace TypeB
section
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma RL.ell {ν : Perm V} {L : List (Perm V)} {r b : ℕ} (h : RL ν L r b) : TypeB.ell L.prod + b ≤ 2 * r := by
  induction h with
  | nil => simp [ell_one]
  | @p f L r b hf _ ih =>
    obtain ⟨y, x, a, rfl⟩ := hf
    rw [List.prod_cons]
    have h1 := ell_mul (refl2 ν y x) L.prod
    have h2 := ell_mul (swap y x) (swap (ν y) (ν x))
    have h3 := ell_swap y x
    have h4 := ell_swap (ν y) (ν x)
    unfold refl2 at h1 ⊢; omega
  | @b f L r b hf _ ih =>
    obtain ⟨y, rfl⟩ := hf
    rw [List.prod_cons]
    have h1 := ell_mul (swap y (ν y)) L.prod
    have h3 := ell_swap y (ν y)
    omega

lemma atom_RL {ν : Perm V} {k : ℕ} (hk : 1 ≤ k) {f : Perm V} (h : Atom ν k f) : ∃ R b, RL ν R k b ∧ R.prod = f := by
  rcases h with ⟨l, h1, h2, rfl⟩ | ⟨l, h1, h2, rfl⟩
  · obtain ⟨R, a, b⟩ := FF_refl (ν := ν) (e := (false, l)) (by simp [Good]; omega) h2
    exact ⟨R, 0, by simpa [wt, bt, h1] using a, by simpa [FF] using b⟩
  · obtain ⟨R, a, b⟩ := FF_refl (ν := ν) (e := (true, l)) (by simp [Good]; omega) h2
    exact ⟨R, 1, by simpa [wt, bt, h1] using a, by simpa [FF, bl] using b⟩

lemma atoms_RL {ν : Perm V} {k : ℕ} (hk : 1 ≤ k) : ∀ {L : List (Perm V)}, (∀ f ∈ L, Atom ν k f) →
    ∃ R b, RL ν R (k * L.length) b ∧ R.prod = L.prod ∧ (L.map ell).sum + b ≤ 2 * (k * L.length)
  | [], _ => ⟨[], 0, .nil, rfl, by simp⟩
  | f :: L, h => by
    obtain ⟨R, b, h1, h2, h3⟩ := atoms_RL hk (L := L) fun g hg => h g (by simp [hg])
    obtain ⟨R', b', h1', h2'⟩ := atom_RL hk (h f (by simp))
    have e : k * (f :: L).length = k + k * L.length := by simp; ring
    refine ⟨R' ++ R, b' + b, by rw [e]; exact h1'.append h1, by simp [h2, h2'], ?_⟩
    have := h1'.ell
    rw [h2'] at this
    rw [e, List.map_cons, List.sum_cons]; omega

/-- all paired cycles have length `≡ 1`, all balanced cycles half-length `≡ 0` mod `k` -/
def One (ν : Perm V) (k : ℕ) (w : Perm V) : Prop :=
  ∃ Ls, Rep ν w Ls ∧ (∀ e ∈ Ls, Good e) ∧ ∀ e ∈ Ls, k ∣ wt e

lemma one_atoms {ν : Perm V} {k : ℕ} (hk : 1 ≤ k) : ∀ {Ls : List (Item V)} {w : Perm V}, Rep ν w Ls → (∀ e ∈ Ls, Good e) →
    (∀ e ∈ Ls, k ∣ wt e) → ∃ L : List (Perm V), (∀ f ∈ L, Atom ν k f) ∧ L.prod = w ∧ k * L.length = (Ls.map wt).sum
  | [], w, h, _, _ => ⟨[], by simp, by rw [h.2]; simp, by simp⟩
  | e :: Ls, w, h, hg, hd => by
    obtain ⟨w', h1, h2, h3, _⟩ := h.cons
    obtain ⟨L, a1, a2, a3⟩ := one_atoms hk h1 (fun e he => hg e (by simp [he])) (fun e he => hd e (by simp [he]))
    obtain ⟨L', b1, b2, b3⟩ : ∃ L' : List (Perm V), (∀ f ∈ L', Atom ν k f) ∧ L'.prod = FF ν e ∧ k * L'.length = wt e := by
      have g := hg e (by simp)
      obtain ⟨t, ht⟩ := hd e (by simp)
      obtain ⟨b, l⟩ := e
      cases b
      · simp only [Good, wt, Bool.false_eq_true, if_false] at g ht
        obtain ⟨L, c1, c2, c3⟩ := pr_atoms (ν := ν) hk t l (by omega) h3
        exact ⟨L, fun f hf => .inl (c2 f hf), by simpa [FF] using c3, by simp [wt, c1, ht]⟩
      · simp only [Good, wt, if_true] at g ht
        have : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with rfl | h
          · omega
          · exact h
        obtain ⟨L, c1, c2, c3⟩ := bl_atoms (ν := ν) hk this ht h3
        exact ⟨L, c2, by simpa [FF] using c3, by simp [wt, c1, ht]⟩
    refine ⟨L' ++ L, ?_, by rw [List.prod_append, b2, a2, h2], by simp [mul_add, a3, b3]⟩
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact b1 f hf
    · exact a1 f hf

lemma Rep.comm {ν : Perm V} (hν : ν * ν = 1) : ∀ {Ls : List (Item V)} {w : Perm V}, Rep ν w Ls → ν * w = w * ν
  | [], w, h => by rw [h.2]; simp
  | e :: Ls, w, h => by
    obtain ⟨w', h1, h2, h3, _⟩ := h.cons
    have a := h1.comm hν
    have b : ν * FF ν e = FF ν e * ν := by
      obtain ⟨b, l⟩ := e
      cases b
      · simpa [FF] using pr_comm hν h3
      · simpa [FF, bl] using (Atom.comm hν (.inr ⟨l, rfl, h3, rfl⟩ : Atom ν l.length _))
    rw [h2, ← mul_assoc, b, mul_assoc, a, mul_assoc]

end

section
variable {N : ℕ} [NeZero N]

lemma nu_nu : nu N * nu N = 1 := (cyc (N := N)).inv

/-- the canonical reflection list of a factor is as short as any that fits -/
lemma fit_rep {A L C : List (Perm (Z2 N))} {rA bA r b rC bC : ℕ} (hA : RL (nu N) A rA bA) (hL : RL (nu N) L r b)
    (hC : RL (nu N) C rC bC) (hc : A.prod * (L.prod * C.prod) = cc N) (hr : rA + (r + rC) = N)
    {Ls : List (Item (Z2 N))} (h : Rep (nu N) L.prod Ls) (hg : ∀ e ∈ Ls, Good e) :
    (Ls.map wt).sum = r ∧ (Ls.map bt).sum = b := by
  obtain ⟨R, h1, h2⟩ := h.refl hg
  have k1 := (key (hA.append (hL.append hC)) (by simpa using hc)).1
  have k1' := (key (hA.append (hL.append hC)) (by simpa using hc)).2.1
  have k2 := (key (hA.append (h1.append hC)) (by simpa [h2] using hc)).1
  have k2' := (key (hA.append (h1.append hC)) (by simpa [h2] using hc)).2.1
  have e1 := hL.ell
  have e2 := h.ell
  have e3 : 2 * (Ls.map wt).sum = (Ls.map el).sum + (Ls.map bt).sum := by
    clear h h1 h2 k2 k2' e2
    induction Ls with
    | nil => simp
    | cons e Ls ih =>
      have := ih fun e he => hg e (by simp [he])
      have := wt_el (hg e (by simp))
      simp only [List.map_cons, List.sum_cons]; omega
  omega

lemma Dd_nu {w : Perm (Z2 N)} (hw : nu N * w = w * nu N) (a : Z2 N) : Dd w (nu N a) = Dd w a := by
  have h : nu N (w a) = w (nu N a) := congrArg (fun g : Perm (Z2 N) => g a) hw
  unfold Dd; rw [← h]; simp [nu]

lemma Dd_fix {w : Perm (Z2 N)} {a : Z2 N} (h : w a = a) : Dd w a = 0 := by simp [Dd, h]

/-- displacement and number of ascents of one cycle (up to sign) -/
lemma fit_item {A L C : List (Perm (Z2 N))} {rA bA r b rC bC : ℕ} (hA : RL (nu N) A rA bA) (hL : RL (nu N) L r b)
    (hC : RL (nu N) C rC bC) (hc : A.prod * (L.prod * C.prod) = cc N) (hr : rA + (r + rC) = N)
    {Ls : List (Item (Z2 N))} (h : Rep (nu N) L.prod Ls) (hg : ∀ e ∈ Ls, Good e) {e : Item (Z2 N)} (he : e ∈ Ls) :
    ∑ a ∈ e.2.toFinset, Dd L.prod a = N * bt e ∧ ∑ a ∈ e.2.toFinset, ps (Dd L.prod a) = wt e := by
  have h0 := h.comm nu_nu
  have h' := h.perm (List.perm_cons_erase he)
  have hg' : ∀ e' ∈ e :: Ls.erase e, Good e' := fun e' he' => hg e' ((List.perm_cons_erase he).mem_iff.2 he')
  have hw := (fit_rep hA hL hC hc hr h' hg').1
  obtain ⟨w', h1, h2, h3, _⟩ := h'.cons
  obtain ⟨R, a1, a2⟩ := FF_refl (hg' e (by simp)) h3
  obtain ⟨R', b1, b2⟩ := h1.refl fun e' he' => hg' e' (by simp [he'])
  simp only [List.map_cons, List.sum_cons] at hw
  have k := (key (hA.append (a1.append (b1.append hC))) (by simp only [List.prod_append, a2, b2]; rw [← hc, h2, mul_assoc])).2.2 (by omega)
  have p := fun a => piece k a
  obtain ⟨s1, s2⟩ := sums a1
  have q1 : ∀ a ∈ (Pts (nu N) e), Dd L.prod a = SS R a ∧ ps (Dd L.prod a) = AA R a := by
    intro a ha
    have := h.act he ha
    have h5 : Dd L.prod a = Dd R.prod a := by unfold Dd; rw [this, a2]
    rw [h5]; exact p a
  have q2 : ∀ a ∉ (Pts (nu N) e), SS R a = 0 ∧ AA R a = 0 := by
    intro a ha
    have h5 : Dd R.prod a = 0 := Dd_fix (by rw [a2]; exact FF_out ha)
    have := p a
    rw [h5] at this
    exact ⟨this.1.symm, by rw [← this.2]; simp [ps]⟩
  have half : ∀ F : ℤ → ℤ, 2 * ∑ a ∈ e.2.toFinset, F (Dd L.prod a) = ∑ a ∈ (Pts (nu N) e).toFinset, F (Dd L.prod a) := by
    intro F
    have hd := List.nodup_append'.1 h3
    unfold Pts
    rw [List.toFinset_append, sum_union (by rw [Finset.disjoint_left]; intro a x1 x2; exact hd.2.2 (List.mem_toFinset.1 x1) (List.mem_toFinset.1 x2))]
    have : (e.2.map (nu N)).toFinset = e.2.toFinset.image (nu N) := by ext; simp
    rw [this, sum_image (by intro a _ b _ h; exact (nu N).injective h), two_mul]
    congr 1
    exact sum_congr rfl fun a _ => by rw [Dd_nu h0]
  constructor
  · have := half id
    simp only [id] at this
    rw [sum_congr rfl fun a ha => (q1 a (List.mem_toFinset.1 ha)).1,
      sum_subset (subset_univ _) fun a _ ha => (q2 a (fun h => ha (List.mem_toFinset.2 h))).1, s1] at this
    linarith
  · have := half ps
    rw [sum_congr rfl fun a ha => (q1 a (List.mem_toFinset.1 ha)).2,
      sum_subset (subset_univ _) fun a _ ha => (q2 a (fun h => ha (List.mem_toFinset.2 h))).2, s2] at this
    linarith

/-- every step is `≡ 1` mod `k` if it goes up and `≡ 0` otherwise -/
def GC (k : ℕ) (w : Perm (Z2 N)) : Prop := ∀ a, (k : ℤ) ∣ Dd w a - ps (Dd w a)

lemma GC.one {k : ℕ} (hk : k ∣ N) {A L C : List (Perm (Z2 N))} {rA bA r b rC bC : ℕ} (hA : RL (nu N) A rA bA) (hL : RL (nu N) L r b)
    (hC : RL (nu N) C rC bC) (hc : A.prod * (L.prod * C.prod) = cc N) (hr : rA + (r + rC) = N)
    {Ls : List (Item (Z2 N))} (h : Rep (nu N) L.prod Ls) (hg : ∀ e ∈ Ls, Good e) (hG : GC k L.prod) : ∀ e ∈ Ls, k ∣ wt e := by
  intro e he
  obtain ⟨h1, h2⟩ := fit_item hA hL hC hc hr h hg he
  have h3 : (k : ℤ) ∣ ∑ a ∈ e.2.toFinset, (Dd L.prod a - ps (Dd L.prod a)) := dvd_sum fun a _ => hG a
  rw [sum_sub_distrib, h1, h2] at h3
  have h4 : (k : ℤ) ∣ N * bt e := Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 hk) _
  exact Int.natCast_dvd_natCast.1 ((dvd_sub_right h4).1 h3)

/-- additivity along a product that fits -/
lemma fit_mul {A X Y C : List (Perm (Z2 N))} {rA bA rX bX rY bY rC bC : ℕ} (hA : RL (nu N) A rA bA) (hX : RL (nu N) X rX bX)
    (hY : RL (nu N) Y rY bY) (hC : RL (nu N) C rC bC) (hc : A.prod * (X.prod * (Y.prod * C.prod)) = cc N)
    (hr : rA + (rX + (rY + rC)) = N) (a : Z2 N) :
    Dd (X.prod * Y.prod) a = Dd Y.prod a + Dd X.prod (Y.prod a) ∧
    ps (Dd (X.prod * Y.prod) a) = ps (Dd Y.prod a) + ps (Dd X.prod (Y.prod a)) := by
  have k := (key (hA.append (hX.append (hY.append hC))) (by simpa using hc)).2.2 (by omega)
  have p1 := fun a => piece k a
  have k2 : ∀ a, SS ((A ++ X) ++ (Y ++ C)) a = 1 ∧ AA ((A ++ X) ++ (Y ++ C)) a = 1 := by simpa using k
  have k3 : ∀ a, SS (A ++ ((X ++ Y) ++ C)) a = 1 ∧ AA (A ++ ((X ++ Y) ++ C)) a = 1 := by simpa using k
  have p2 := fun a => piece k2 a
  have p3 := piece k3 a
  rw [SS_append, AA_append, List.prod_append] at p3
  exact ⟨p3.1.trans (by rw [(p1 _).1, (p2 _).1]), p3.2.trans (by rw [(p1 _).2, (p2 _).2])⟩

lemma GC.mul {k : ℕ} {x y : Perm (Z2 N)} (h : ∀ a, Dd (x * y) a = Dd y a + Dd x (y a) ∧ ps (Dd (x * y) a) = ps (Dd y a) + ps (Dd x (y a)))
    (hx : GC k x) (hy : GC k y) : GC k (x * y) := by
  intro a
  rw [(h a).2, (h a).1]
  have := dvd_add (hy a) (hx (y a)); convert this using 1; ring

lemma GC.right {k : ℕ} {x y : Perm (Z2 N)} (h : ∀ a, Dd (x * y) a = Dd y a + Dd x (y a) ∧ ps (Dd (x * y) a) = ps (Dd y a) + ps (Dd x (y a)))
    (hx : GC k x) (hxy : GC k (x * y)) : GC k y := by
  intro a
  have h1 := hxy a
  rw [(h a).2, (h a).1] at h1
  have := dvd_sub h1 (hx (y a)); convert this using 1; ring

lemma GC.left {k : ℕ} {x y : Perm (Z2 N)} (h : ∀ a, Dd (x * y) a = Dd y a + Dd x (y a) ∧ ps (Dd (x * y) a) = ps (Dd y a) + ps (Dd x (y a)))
    (hy : GC k y) (hxy : GC k (x * y)) : GC k x := by
  intro a
  have h1 := hxy (y⁻¹ a)
  rw [(h _).2, (h _).1] at h1
  have := dvd_sub h1 (hy (y⁻¹ a))
  have e : y (y⁻¹ a) = a := by simp
  rw [e] at this
  convert this using 1; ring

lemma GC_cc (k : ℕ) : GC k (cc N) := by
  intro a
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [Dd_eq (x := 1) (by simp [cc]) (by omega) (by omega)]; simp [ps]

/-- atoms in a tight list: additivity -/
lemma AL.fit {k n : ℕ} (hk : 1 ≤ k) (hN : N = k * n) {l₁ l₂ m₁ m₂ : List (Perm (Z2 N))}
    (h : AL (nu N) k n (cc N) (l₁ ++ (m₁ ++ (m₂ ++ l₂)))) (a : Z2 N) :
    Dd (m₁.prod * m₂.prod) a = Dd m₂.prod a + Dd m₁.prod (m₂.prod a) ∧
    ps (Dd (m₁.prod * m₂.prod) a) = ps (Dd m₂.prod a) + ps (Dd m₁.prod (m₂.prod a)) := by
  obtain ⟨h1, h2, h3, _⟩ := h
  obtain ⟨R1, b1, a1, c1, _⟩ := atoms_RL hk (L := l₁) fun f hf => h2 f (by simp [hf])
  obtain ⟨R2, b2, a2, c2, _⟩ := atoms_RL hk (L := m₁) fun f hf => h2 f (by simp [hf])
  obtain ⟨R3, b3, a3, c3, _⟩ := atoms_RL hk (L := m₂) fun f hf => h2 f (by simp [hf])
  obtain ⟨R4, b4, a4, c4, _⟩ := atoms_RL hk (L := l₂) fun f hf => h2 f (by simp [hf])
  rw [← c2, ← c3]
  refine fit_mul a1 a2 a3 a4 (by rw [c1, c2, c3, c4, ← h3]; simp) ?_ a
  refine Eq.trans ?_ hN.symm
  rw [← h1]; simp only [List.length_append]; ring

lemma GC_nil (k : ℕ) : GC k (1 : Perm (Z2 N)) := fun a => by rw [Dd_fix (by simp)]; simp [ps]

lemma AL.prod_GC {k n : ℕ} (hk : 1 ≤ k) (hN : N = k * n) : ∀ {m l₁ l₂ : List (Perm (Z2 N))},
    AL (nu N) k n (cc N) (l₁ ++ (m ++ l₂)) → (∀ f ∈ m, GC k f) → GC k m.prod
  | [], _, _, _, _ => by simpa using GC_nil k
  | f :: m, l₁, l₂, h, hG => by
    have h1 : GC k m.prod := AL.prod_GC hk hN (m := m) (l₁ := l₁ ++ [f]) (l₂ := l₂) (by simpa using h) fun g hg => hG g (by simp [hg])
    rw [List.prod_cons]
    have := AL.fit hk hN (l₁ := l₁) (m₁ := [f]) (m₂ := m) (l₂ := l₂) (by simpa using h)
    simp only [List.prod_singleton] at this
    exact GC.mul this (hG f (by simp)) h1

/-- the gap property is invariant under Hurwitz moves -/
lemma GC_hur {k n : ℕ} (hk : 1 ≤ k) (hN : N = k * n) {l l' : List (Perm (Z2 N))} (hh : Hur l l') (h : AL (nu N) k n (cc N) l)
    (hG : ∀ f ∈ l, GC k f) : ∀ f ∈ l', GC k f := by
  have key : (AL (nu N) k n (cc N) l ∧ ∀ f ∈ l, GC k f) ↔ (AL (nu N) k n (cc N) l' ∧ ∀ f ∈ l', GC k f) := by
    refine hh.invariant (p := fun l => AL (nu N) k n (cc N) l ∧ ∀ f ∈ l, GC k f) ?_
    intro l₁ a b l₂
    have hs : Hur (l₁ ++ a :: b :: l₂) (l₁ ++ b :: (b⁻¹ * a * b) :: l₂) := Relation.EqvGen.rel _ _ (Step.mk _ _ _ _)
    have e : b * (b⁻¹ * a * b) = a * b := by group
    constructor
    · rintro ⟨h, hG⟩
      have h' := h.hur nu_nu hs
      refine ⟨h', ?_⟩
      have f1 := AL.fit hk hN (l₁ := l₁) (m₁ := [a]) (m₂ := [b]) (l₂ := l₂) (by simpa using h)
      have f2 := AL.fit hk hN (l₁ := l₁) (m₁ := [b]) (m₂ := [b⁻¹ * a * b]) (l₂ := l₂) (by simpa using h')
      simp only [List.prod_singleton] at f1 f2
      have g1 := GC.mul f1 (hG a (by simp)) (hG b (by simp))
      have g2 := GC.right f2 (hG b (by simp)) (by rw [e]; exact g1)
      intro f hf
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with hf | rfl | rfl | hf
      · exact hG f (by simp [hf])
      · exact hG f (by simp)
      · exact g2
      · exact hG f (by simp [hf])
    · rintro ⟨h', hG⟩
      have h := h'.hur nu_nu hs.symm
      refine ⟨h, ?_⟩
      have f1 := AL.fit hk hN (l₁ := l₁) (m₁ := [a]) (m₂ := [b]) (l₂ := l₂) (by simpa using h)
      have f2 := AL.fit hk hN (l₁ := l₁) (m₁ := [b]) (m₂ := [b⁻¹ * a * b]) (l₂ := l₂) (by simpa using h')
      simp only [List.prod_singleton] at f1 f2
      have g1 := GC.mul f2 (hG b (by simp)) (hG _ (by simp))
      have g2 := GC.left f1 (hG b (by simp)) (by rw [← e]; exact g1)
      intro f hf
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with hf | rfl | rfl | hf
      · exact hG f (by simp [hf])
      · exact g2
      · exact hG f (by simp)
      · exact hG f (by simp [hf])
  exact (key.1 ⟨h, hG⟩).2

def PP (N : ℕ) : ℤ → Z2 N := fun i => (i : Z2 N)

lemma run_GC {k : ℕ} (hk1 : 1 ≤ k) (hk : k < N) (a : ℤ) : GC k (pr (nu N) (runL (PP N) k a)) := by
  have C : Cyc (nu N) (cc N) N (PP N) := cyc
  have hc := pr_comm nu_nu (C.run_nodup hk a)
  have main : ∀ i : ℕ, i ≤ k → (k : ℤ) ∣ Dd (pr (nu N) (runL (PP N) k a)) (PP N (a + i)) - ps (Dd (pr (nu N) (runL (PP N) k a)) (PP N (a + i))) := by
    intro i hi
    rcases Nat.lt_or_ge i k with h | h
    · rw [Dd_eq (x := 1) (by rw [C.run_step hk a h]; simp [PP]) (by omega) (by omega)]; simp [ps]
    · obtain rfl : i = k := le_antisymm hi h
      rw [Dd_eq (x := -i) (by rw [C.run_last hk a]; simp [PP]) (by omega) (by omega)]
      rw [ps, if_neg (by omega)]; simp
  intro z
  by_cases h : ∀ i : ℕ, i ≤ k → z ≠ PP N (a + i) ∧ z ≠ PP N (a + i + N)
  · rw [Dd_fix (C.run_out a h)]; simp [ps]
  · push Not at h
    obtain ⟨i, hi, h⟩ := h
    by_cases h1 : z = PP N (a + i)
    · rw [h1]; exact main i hi
    · rw [h h1, ← C.neg, Dd_nu hc]; exact main i hi

lemma tt_GC {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hN : N = k * n) : ∀ f ∈ tt (nu N) (PP N) k n, GC k f := by
  have C : Cyc (nu N) (cc N) N (PP N) := cyc
  have hA := C.tt_AL hk hn hN
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm] at hA hN ⊢
  have e : ∃ f0 L, tt (nu N) (PP N) k (n + 1) = f0 :: L ∧ ∀ f ∈ L, GC k f := by
    unfold tt
    rw [List.range_succ_eq_map, List.map_cons]
    refine ⟨_, _, rfl, ?_⟩
    intro f hf
    simp only [List.mem_map, List.mem_range] at hf
    obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := hf
    have h1 : k < N := by
      rw [hN]; exact lt_of_lt_of_le (by omega : k < k * 2) (Nat.mul_le_mul_left k (by omega))
    have h2 : 1 ≤ (j + 1) * k := Nat.mul_pos (by omega) hk
    have := C.run_prod h1 ((j + 1) * k - 1)
    rw [Nat.sub_add_cancel h2] at this
    simp only [Nat.succ_eq_add_one]
    rw [this]; exact run_GC hk h1 _
  obtain ⟨f0, L, e1, e2⟩ := e
  rw [e1] at hA ⊢
  have g1 := AL.prod_GC hk hN (m := L) (l₁ := [f0]) (l₂ := []) (by simpa using hA) e2
  have f1 := AL.fit hk hN (l₁ := []) (m₁ := [f0]) (m₂ := L) (l₂ := []) (by simpa using hA)
  simp only [List.prod_singleton] at f1
  have g2 := GC.left f1 g1 (by have := hA.2.2.1; rw [List.prod_cons] at this; rw [this]; exact GC_cc k)
  intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · exact g2
  · exact e2 f hf

end
end TypeB
end Part9

section Part10
open Equiv Finset

namespace TypeB
section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- the reflections of the hyperoctahedral group of permutations commuting with `ν` -/
def IsRefl (ν f : Perm V) : Prop := Rp ν f ∨ Rb ν f

/-- reflection length -/
noncomputable def lT (ν w : Perm V) : ℕ := sInf {r | ∃ L : List (Perm V), L.length = r ∧ (∀ f ∈ L, IsRefl ν f) ∧ L.prod = w}

/-- the absolute order -/
def leT (ν x y : Perm V) : Prop := lT ν x + lT ν (x⁻¹ * y) = lT ν y

lemma RL.refl {ν : Perm V} {L : List (Perm V)} {r b : ℕ} (h : RL ν L r b) : ∀ f ∈ L, IsRefl ν f := by
  induction h with
  | nil => simp
  | p hf _ ih => intro g hg; rcases List.mem_cons.1 hg with rfl | hg; exacts [.inl hf, ih g hg]
  | b hf _ ih => intro g hg; rcases List.mem_cons.1 hg with rfl | hg; exacts [.inr hf, ih g hg]

lemma RL_of {ν : Perm V} : ∀ {L : List (Perm V)}, (∀ f ∈ L, IsRefl ν f) → ∃ b, RL ν L L.length b
  | [], _ => ⟨0, .nil⟩
  | f :: L, h => by
    obtain ⟨b, hb⟩ := RL_of (L := L) fun g hg => h g (by simp [hg])
    rcases h f (by simp) with h | h
    exacts [⟨b, .p h hb⟩, ⟨b + 1, .b h hb⟩]

lemma lT_le {ν : Perm V} {L : List (Perm V)} {r b : ℕ} (h : RL ν L r b) : lT ν L.prod ≤ r :=
  Nat.sInf_le ⟨L, h.length, h.refl, rfl⟩

lemma lT_spec {ν : Perm V} (hν : ν * ν = 1) (hfix : ∀ z, ν z ≠ z) {w : Perm V} (hw : ν * w = w * ν) :
    ∃ L b, RL ν L (lT ν w) b ∧ L.prod = w := by
  obtain ⟨Ls, h1, h2⟩ := exists_rep hν hfix w hw
  obtain ⟨R, a, b⟩ := h1.refl h2
  have : (lT ν w) ∈ {r | ∃ L : List (Perm V), L.length = r ∧ (∀ f ∈ L, IsRefl ν f) ∧ L.prod = w} :=
    Nat.sInf_mem ⟨_, R, a.length, a.refl, b⟩
  obtain ⟨L, c1, c2, c3⟩ := this
  obtain ⟨b, hb⟩ := RL_of c2
  exact ⟨L, b, c1 ▸ hb, c3⟩

lemma lT_one {ν : Perm V} : lT ν 1 = 0 := Nat.le_zero.1 (lT_le (ν := ν) (L := []) .nil)

lemma One.comm {ν : Perm V} (hν : ν * ν = 1) {k : ℕ} {w : Perm V} (h : One ν k w) : ν * w = w * ν := by
  obtain ⟨Ls, h, _⟩ := h; exact h.comm hν

end

section
variable {N : ℕ} [NeZero N]

/-- commuting with the half turn: the hyperoctahedral group -/
def HB (w : Perm (Z2 N)) : Prop := nu N * w = w * nu N

lemma HB.one : HB (1 : Perm (Z2 N)) := by simp [HB]
lemma HB.mul {x y : Perm (Z2 N)} (hx : HB x) (hy : HB y) : HB (x * y) := by
  unfold HB at *; rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
lemma HB.inv {x : Perm (Z2 N)} (hx : HB x) : HB x⁻¹ := by
  unfold HB at *; rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hx]; simp
lemma HB.prod : ∀ {L : List (Perm (Z2 N))}, (∀ f ∈ L, HB f) → HB L.prod
  | [], _ => by simpa using HB.one
  | f :: L, h => by rw [List.prod_cons]; exact (h f (by simp)).mul (HB.prod fun g hg => h g (by simp [hg]))
lemma HB.cc : HB (cc N) := (cyc (N := N)).comm

local notation "ℓ" => lT (nu N)

lemma spec {w : Perm (Z2 N)} (hw : HB w) : ∃ L b, RL (nu N) L (ℓ w) b ∧ L.prod = w := lT_spec nu_nu nu_ne hw

lemma lT_mul {x y : Perm (Z2 N)} (hx : HB x) (hy : HB y) : ℓ (x * y) ≤ ℓ x + ℓ y := by
  obtain ⟨L, b, h, rfl⟩ := spec hx
  obtain ⟨L', b', h', rfl⟩ := spec hy
  rw [← List.prod_append]; exact lT_le (h.append h')

lemma specs : ∀ {vs : List (Perm (Z2 N))}, (∀ v ∈ vs, HB v) → ∃ L b, RL (nu N) L (vs.map ℓ).sum b ∧ L.prod = vs.prod
  | [], _ => ⟨[], 0, .nil, rfl⟩
  | v :: vs, h => by
    obtain ⟨L, b, h1, h2⟩ := specs (vs := vs) fun v hv => h v (by simp [hv])
    obtain ⟨L', b', h1', h2'⟩ := spec (h v (by simp))
    exact ⟨L' ++ L, b' + b, by simpa using h1'.append h1, by simp [h2, h2']⟩

lemma lT_prod {vs : List (Perm (Z2 N))} (h : ∀ v ∈ vs, HB v) : ℓ vs.prod ≤ (vs.map ℓ).sum := by
  obtain ⟨L, b, h1, h2⟩ := specs h
  rw [← h2]; exact lT_le h1

lemma lT_ge {x y : Perm (Z2 N)} (hx : HB x) (hy : HB y) (h : x * y = cc N) : N ≤ ℓ x + ℓ y := by
  obtain ⟨L, b, h1, h2⟩ := spec hx
  obtain ⟨L', b', h1', h2'⟩ := spec hy
  have := key (h1.append h1') (by rw [List.prod_append, h2, h2', h])
  omega

/-- in a tight factorization any cycle decomposition has the right rank -/
lemma wt_eq {A C : List (Perm (Z2 N))} {v : Perm (Z2 N)} (h : ∀ w ∈ A ++ v :: C, HB w) (hc : (A ++ v :: C).prod = cc N)
    (hs : ((A ++ v :: C).map ℓ).sum = N) {Ls : List (Item (Z2 N))} (hL : Rep (nu N) v Ls) (hg : ∀ e ∈ Ls, Good e) :
    (Ls.map wt).sum = ℓ v ∧ (Ls.map bt).sum ≤ 1 := by
  obtain ⟨RA, bA, a1, a2⟩ := specs (vs := A) fun w hw => h w (by simp [hw])
  obtain ⟨RC, bC, c1, c2⟩ := specs (vs := C) fun w hw => h w (by simp [hw])
  obtain ⟨R, b, b1, rfl⟩ := spec (h v (by simp))
  have e1 : RA.prod * (R.prod * RC.prod) = cc N := by rw [a2, c2, ← hc]; simp
  have e2 : (A.map ℓ).sum + (ℓ R.prod + (C.map ℓ).sum) = N := by refine Eq.trans ?_ hs; simp
  have := fit_rep a1 b1 c1 e1 e2 hL hg
  have k := (key (a1.append (b1.append c1)) (by simpa using e1)).1
  exact ⟨this.1, by omega⟩

/-- factors that are all `1` mod `k`, split into atoms, give an element of the Hurwitz orbit of `t` -/
lemma tuple_orbit {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hN : N = k * n) {vs : List (Perm (Z2 N))} (h1 : ∀ v ∈ vs, One (nu N) k v)
    (h2 : vs.prod = cc N) (h3 : (vs.map ℓ).sum = N) :
    ∃ φ : Perm (Z2 N) → List (Perm (Z2 N)), (∀ v ∈ vs, (φ v).prod = v) ∧ Hur (tt (nu N) (PP N) k n) (vs.flatMap φ) := by
  classical
  have hB : ∀ v ∈ vs, HB v := fun v hv => (h1 v hv).comm nu_nu
  have h4 : ∀ v ∈ vs, ∃ L : List (Perm (Z2 N)), (∀ f ∈ L, Atom (nu N) k f) ∧ L.prod = v ∧ k * L.length = ℓ v := by
    intro v hv
    obtain ⟨A, C, rfl⟩ := List.append_of_mem hv
    obtain ⟨Ls, a, b, c⟩ := h1 v hv
    obtain ⟨L, d1, d2, d3⟩ := one_atoms hk a b c
    exact ⟨L, d1, d2, d3.trans (wt_eq hB h2 h3 a b).1⟩
  choose! φ p1 p2 p3 using h4
  refine ⟨φ, p2, ?_⟩
  have e1 : ∀ (ws : List (Perm (Z2 N))), (∀ v ∈ ws, v ∈ vs) → (ws.flatMap φ).prod = ws.prod ∧ k * (ws.flatMap φ).length = (ws.map ℓ).sum := by
    intro ws
    induction ws with
    | nil => simp
    | cons w ws ih =>
      intro h
      obtain ⟨a, b⟩ := ih fun v hv => h v (by simp [hv])
      have hw := h w (by simp)
      rw [List.flatMap_cons]
      exact ⟨by rw [List.prod_append, a, p2 w hw, List.prod_cons], by rw [List.length_append, mul_add, b, p3 w hw]; simp⟩
  obtain ⟨e2, e3⟩ := e1 vs fun v h => h
  have e4 : ∀ f ∈ vs.flatMap φ, Atom (nu N) k f := by
    intro f hf
    obtain ⟨v, hv, hf⟩ := List.mem_flatMap.1 hf
    exact p1 v hv f hf
  obtain ⟨R, b, q1, q2, q3⟩ := atoms_RL hk e4
  have q4 := (key q1 (by rw [q2, e2, h2])).2.1
  have e5 : k * (vs.flatMap φ).length = k * n := by rw [e3, h3, ← hN]
  have C : Cyc (nu N) (cc N) N (PP N) := cyc
  refine transitive hk n hn (cc N) N (PP N) hN C _ _ (C.tt_AL hk hn hN) ⟨Nat.eq_of_mul_eq_mul_left hk e5, e4, by rw [e2, h2], ?_⟩
  rw [e5] at q3; omega

/-- the Hurwitz orbit of `t` -/
def Orb (N k n : ℕ) [NeZero N] : Set (List (Perm (Z2 N))) := {l | Hur (tt (nu N) (PP N) k n) l}

/-- the type `B` `k`-indivisible noncrossing partitions: prefixes of the factorizations in the orbit -/
def Pref (N k n : ℕ) [NeZero N] : Set (Perm (Z2 N)) := {w | ∃ l₁ l₂, l₁ ++ l₂ ∈ Orb N k n ∧ l₁.prod = w}

lemma atom_HB {k : ℕ} {f : Perm (Z2 N)} (h : Atom (nu N) k f) : HB f := h.comm nu_nu

lemma pref_facts {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hN : N = k * n) {w : Perm (Z2 N)} (h : w ∈ Pref N k n) :
    HB w ∧ GC k w ∧ ℓ w + ℓ (w⁻¹ * cc N) = N := by
  obtain ⟨l₁, l₂, h1, rfl⟩ := h
  have C : Cyc (nu N) (cc N) N (PP N) := cyc
  have h2 := (C.tt_AL hk hn hN).hur nu_nu h1
  have h3 := GC_hur hk hN h1 (C.tt_AL hk hn hN) (tt_GC hk hn hN)
  have a1 : HB l₁.prod := HB.prod fun f hf => atom_HB (h2.2.1 f (by simp [hf]))
  have a2 : HB l₂.prod := HB.prod fun f hf => atom_HB (h2.2.1 f (by simp [hf]))
  have e : l₁.prod * l₂.prod = cc N := by rw [← List.prod_append]; exact h2.2.2.1
  refine ⟨a1, AL.prod_GC hk hN (l₁ := []) (l₂ := l₂) (by simpa using h2) fun f hf => h3 f (by simp [hf]), ?_⟩
  rw [← e, inv_mul_cancel_left]
  obtain ⟨R1, b1, c1, d1, _⟩ := atoms_RL hk (L := l₁) fun f hf => h2.2.1 f (by simp [hf])
  obtain ⟨R2, b2, c2, d2, _⟩ := atoms_RL hk (L := l₂) fun f hf => h2.2.1 f (by simp [hf])
  have f1 := lT_le c1
  have f2 := lT_le c2
  have f3 := lT_ge a1 a2 e
  rw [d1] at f1; rw [d2] at f2
  have f4 : k * l₁.length + k * l₂.length = N := by
    have := h2.1; rw [List.length_append] at this; exact (by rw [← mul_add, this] : _ = k * n).trans hN.symm
  omega

/-- tight tuples with all factors `1` mod `k` -/
def TT (N k q : ℕ) [NeZero N] : Set (Fin q → Perm (Z2 N)) :=
  {v | (List.ofFn v).prod = cc N ∧ ∑ i, lT (nu N) (v i) = N ∧ ∀ i, One (nu N) k (v i)}

/-- `p`-multichains in the absolute order restricted to the prefixes -/
def Chains (N k n p : ℕ) [NeZero N] : Set (Fin p → Perm (Z2 N)) :=
  {x | (∀ i, x i ∈ Pref N k n) ∧ ∀ i j, i ≤ j → leT (nu N) (x i) (x j)}

lemma one_mem {k n : ℕ} : (1 : Perm (Z2 N)) ∈ Pref N k n := ⟨[], _, Hur.refl _, rfl⟩
lemma cc_mem {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hN : N = k * n) : cc N ∈ Pref N k n :=
  ⟨tt (nu N) (PP N) k n, [], by rw [List.append_nil]; exact Hur.refl _, ((cyc (N := N)).tt_AL hk hn hN).2.2.1⟩

lemma lT_cc {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hN : N = k * n) : ℓ (cc N) = N := by
  have := (pref_facts hk hn hN (cc_mem hk hn hN)).2.2
  rwa [inv_mul_cancel, lT_one, add_zero] at this

lemma take_facts {k n q : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hN : N = k * n) {v : Fin q → Perm (Z2 N)} (hv : v ∈ TT N k q) (j : ℕ) :
    ((List.ofFn v).take j).prod ∈ Pref N k n ∧ ℓ ((List.ofFn v).take j).prod = (((List.ofFn v).take j).map ℓ).sum := by
  obtain ⟨h1, h2, h3⟩ := hv
  have g1 : ∀ w ∈ List.ofFn v, One (nu N) k w := by simpa [List.forall_mem_ofFn_iff] using h3
  have gB := fun w hw => (g1 w hw).comm nu_nu
  have g3 : ((List.ofFn v).map ℓ).sum = N := by rw [List.map_ofFn, List.sum_ofFn]; exact h2
  constructor
  · obtain ⟨φ, p1, p2⟩ := tuple_orbit hk hn hN g1 h1 g3
    refine ⟨((List.ofFn v).take j).flatMap φ, ((List.ofFn v).drop j).flatMap φ, ?_, ?_⟩
    · rw [← List.flatMap_append, List.take_append_drop]; exact p2
    · have : ∀ ws : List (Perm (Z2 N)), (∀ w ∈ ws, w ∈ List.ofFn v) → (ws.flatMap φ).prod = ws.prod := by
        intro ws
        induction ws with
        | nil => simp
        | cons w ws ih =>
          intro h
          rw [List.flatMap_cons, List.prod_append, ih fun v hv => h v (by simp [hv]), p1 w (h w (by simp)), List.prod_cons]
      exact this _ fun w hw => List.mem_of_mem_take hw
  · have a1 : ∀ w ∈ (List.ofFn v).take j, HB w := fun w hw => gB w (List.mem_of_mem_take hw)
    have a2 : ∀ w ∈ (List.ofFn v).drop j, HB w := fun w hw => gB w (List.mem_of_mem_drop hw)
    have b1 := lT_prod a1
    have b2 := lT_prod a2
    have b3 := lT_ge (HB.prod a1) (HB.prod a2) (by rw [← List.prod_append, List.take_append_drop, h1])
    have b4 : (((List.ofFn v).take j).map ℓ).sum + (((List.ofFn v).drop j).map ℓ).sum = N := by
      rw [← List.sum_append, ← List.map_append, List.take_append_drop, g3]
    omega

lemma pprod {q : ℕ} (v : Fin q → Perm (Z2 N)) (j : Fin (q + 1)) : Fin.partialProd v j = ((List.ofFn v).take j).prod := rfl

/-- multichains are the same as tight tuples -/
theorem chains_card {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hN : N = k * n) (p : ℕ) : (Chains N k n p).ncard = (TT N k (p + 1)).ncard := by
  symm
  refine Set.ncard_congr (fun v _ i => Fin.partialProd v i.castSucc.succ) ?_ ?_ ?_
  · intro v hv
    refine ⟨fun i => by show Fin.partialProd v _ ∈ _; rw [pprod]; exact (take_facts hk hn hN hv _).1, fun i j hij => ?_⟩
    unfold leT
    simp only [pprod]
    set a := ((i.castSucc.succ : Fin (p + 2)) : ℕ)
    set b := ((j.castSucc.succ : Fin (p + 2)) : ℕ)
    have hab : a ≤ b := by simp [a, b]; exact hij
    have h1 := (take_facts hk hn hN hv a).2
    have h2 := (take_facts hk hn hN hv b).2
    have hB : ∀ w ∈ List.ofFn v, HB w := List.forall_mem_ofFn_iff.2 fun i => (hv.2.2 i).comm nu_nu
    have e : (List.ofFn v).take b = (List.ofFn v).take a ++ ((List.ofFn v).take b).drop a := by
      conv_lhs => rw [← List.take_append_drop a ((List.ofFn v).take b), List.take_take, min_eq_left hab]
    have h3 : ((List.ofFn v).take a).prod⁻¹ * ((List.ofFn v).take b).prod = (((List.ofFn v).take b).drop a).prod := by
      conv_lhs => rw [e]
      rw [List.prod_append, inv_mul_cancel_left]
    have m1 : ∀ w ∈ (List.ofFn v).take a, HB w := fun w hw => hB w (List.mem_of_mem_take hw)
    have m2 : ∀ w ∈ ((List.ofFn v).take b).drop a, HB w := fun w hw => hB w (List.mem_of_mem_take (List.mem_of_mem_drop hw))
    have h4 := lT_prod m2
    have h5 := lT_mul (HB.prod m1) (HB.prod m2)
    have h6 : ((List.ofFn v).take a).prod * (((List.ofFn v).take b).drop a).prod = ((List.ofFn v).take b).prod := by
      rw [← List.prod_append, ← e]
    have h7 : (((List.ofFn v).take b).map ℓ).sum = (((List.ofFn v).take a).map ℓ).sum + ((((List.ofFn v).take b).drop a).map ℓ).sum := by
      conv_lhs => rw [e]
      rw [List.map_append, List.sum_append]
    rw [h6] at h5
    rw [h3]; omega
  · intro v w hv hw h
    have e : ∀ j, Fin.partialProd v j = Fin.partialProd w j := by
      intro j
      induction j using Fin.cases with
      | zero => simp
      | succ j =>
        induction j using Fin.lastCases with
        | last =>
          rw [pprod, pprod, List.take_of_length_le (by simp), List.take_of_length_le (by simp), hv.1, hw.1]
        | cast j => exact congrFun h j
    funext i
    have h1 := Fin.partialProd_succ v i
    have h2 := Fin.partialProd_succ w i
    rw [e, e, h2] at h1
    exact (mul_left_cancel h1).symm
  · intro x hx
    set y : Fin (p + 2) → Perm (Z2 N) := Fin.cons 1 (Fin.snoc x (cc N)) with hy
    have y0 : y 0 = 1 := rfl
    have yl : y (Fin.last (p + 1)) = cc N := by
      rw [← Fin.succ_last, hy, Fin.cons_succ, Fin.snoc_last]
    have ym : ∀ i : Fin p, y i.castSucc.succ = x i := by intro i; rw [hy, Fin.cons_succ, Fin.snoc_castSucc]
    have yP : ∀ j, y j ∈ Pref N k n := by
      intro j
      induction j using Fin.cases with
      | zero => exact one_mem
      | succ j =>
        induction j using Fin.lastCases with
        | last => rw [Fin.succ_last, yl]; exact cc_mem hk hn hN
        | cast j => rw [ym]; exact hx.1 j
    have yL : ∀ i : Fin (p + 1), leT (nu N) (y i.castSucc) (y i.succ) := by
      intro i
      induction i using Fin.cases with
      | zero => rw [Fin.castSucc_zero, y0]; unfold leT; rw [lT_one, zero_add, inv_one, one_mul]
      | succ i =>
        obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := i.2; omega⟩
        induction i using Fin.lastCases with
        | last =>
          rw [Fin.succ_last, Fin.succ_last, yl]
          unfold leT; rw [(pref_facts hk hn hN (yP _)).2.2, lT_cc hk hn hN]
        | cast i =>
          have e1 : (i.castSucc.succ : Fin (p + 2)).castSucc = (i.castSucc : Fin (p + 1)).castSucc.succ := rfl
          have e2 : (i.castSucc.succ : Fin (p + 2)).succ = (i.succ : Fin (p + 1)).castSucc.succ := rfl
          rw [e1, e2, ym, ym]
          exact hx.2 _ _ (Fin.castSucc_lt_succ).le
    set v : Fin (p + 1) → Perm (Z2 N) := fun i => (y i.castSucc)⁻¹ * y i.succ with hv
    have pv : ∀ j, Fin.partialProd v j = y j := by
      intro j
      induction j using Fin.induction with
      | zero => rw [Fin.partialProd_zero, y0]
      | succ j ih => rw [Fin.partialProd_succ, ih, hv]; simp
    refine ⟨v, ⟨?_, ?_, ?_⟩, ?_⟩
    · have := pv (Fin.last _)
      rw [pprod, List.take_of_length_le (by simp), yl] at this; exact this
    · have : ∀ j : Fin (p + 2), ∑ i : Fin (p + 1), (if i.castSucc < j then ℓ (v i) else 0) = ℓ (y j) := by
        intro j
        induction j using Fin.induction with
        | zero => rw [y0, lT_one]; simp
        | succ j ih =>
          have h1 := yL j
          unfold leT at h1
          rw [← h1, ← ih]
          have : ∀ i : Fin (p + 1), (if i.castSucc < j.succ then ℓ (v i) else 0) = (if i.castSucc < j.castSucc then ℓ (v i) else 0) + if i = j then ℓ (v i) else 0 := by
            intro i
            simp only [Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
            split_ifs <;> first | omega | simp
          rw [sum_congr rfl fun i _ => this i, sum_add_distrib, sum_ite_eq' univ j]; simp [hv]
      have := this (Fin.last _)
      rw [yl, lT_cc hk hn hN] at this
      refine Eq.trans ?_ this
      exact sum_congr rfl fun i _ => by rw [if_pos (Fin.castSucc_lt_last i)]
    · intro i
      obtain ⟨a1, a2, a3⟩ := pref_facts hk hn hN (yP i.castSucc)
      obtain ⟨b1, b2, b3⟩ := pref_facts hk hn hN (yP i.succ)
      have h1 := yL i
      unfold leT at h1
      have hvi : HB (v i) := a1.inv.mul b1
      have hz : HB ((y i.succ)⁻¹ * cc N) := b1.inv.mul HB.cc
      obtain ⟨X, bX, c1, c2⟩ := spec a1
      obtain ⟨Y, bY, d1, d2⟩ := spec hvi
      obtain ⟨Z, bZ, e1, e2⟩ := spec hz
      have hc : X.prod * (Y.prod * Z.prod) = cc N := by rw [c2, d2, e2, hv]; group
      have hr : ℓ (y i.castSucc) + (ℓ (v i) + ℓ ((y i.succ)⁻¹ * cc N)) = N := by rw [← add_assoc, h1, b3]
      have f := fit_mul (A := []) .nil c1 d1 e1 (by simpa using hc) (by simpa using hr)
      rw [c2, d2] at f
      have g : GC k (v i) := GC.right f a2 (by rw [hv]; simpa using b2)
      obtain ⟨Ls, l1, l2⟩ := exists_rep nu_nu nu_ne (v i) hvi
      rw [← d2] at g l1
      exact ⟨Ls, d2 ▸ l1, l2, GC.one (hN ▸ Dvd.intro n rfl) c1 d1 e1 hc hr l1 l2 g⟩
    · funext i
      rw [pv, ym]

end
end TypeB
end Part10

section Part11
open Finset

namespace TypeB

/-! ### The Rothe–Hagen (Raney) convolution -/

/-- `s (s-kr+1)⋯(s-kr+r-1) / r!` -/
def Ra (k : ℕ) : ℕ → ℤ → ℚ
  | 0, _ => 1
  | r + 1, s => (s : ℚ) * ∏ i ∈ range r, ((s : ℚ) - k * (r + 1) + 1 + i) / (i + 2)

lemma Ra_zero (k r : ℕ) : Ra k (r + 1) 0 = 0 := by simp [Ra]

lemma Ra_rec (k r : ℕ) (s : ℤ) : Ra k (r + 1) (s + 1) = Ra k (r + 1) s + Ra k r (s + 1 - k) := by
  cases r with
  | zero => simp [Ra]
  | succ r =>
    have e : ∀ (r : ℕ) (g : ℕ → ℚ), ∏ i ∈ range r, g i / ((i : ℚ) + 2) = (∏ i ∈ range r, g i) / ∏ i ∈ range r, ((i : ℚ) + 2) := fun r g => prod_div_distrib _ _
    simp only [Ra, e]
    set u : ℚ := s + 1 - k * (r + 2) with hu
    have a1 : ∏ i ∈ range (r + 1), (((s + 1 : ℤ) : ℚ) - k * ((r + 1 : ℕ) + 1) + 1 + i) = (∏ i ∈ range r, (u + 1 + i)) * (u + 1 + r) := by
      rw [prod_range_succ]; congr 1
      · exact prod_congr rfl fun i _ => by rw [hu]; push_cast; ring
      · rw [hu]; push_cast; ring
    have a2 : ∏ i ∈ range (r + 1), ((s : ℚ) - k * ((r + 1 : ℕ) + 1) + 1 + i) = u * ∏ i ∈ range r, (u + 1 + i) := by
      rw [prod_range_succ']; rw [mul_comm]; congr 1
      · rw [hu]; push_cast; ring
      · exact prod_congr rfl fun i _ => by rw [hu]; push_cast; ring
    have a3 : ∏ i ∈ range r, (((s + 1 - k : ℤ) : ℚ) - k * (r + 1) + 1 + i) = ∏ i ∈ range r, (u + 1 + i) :=
      prod_congr rfl fun i _ => by rw [hu]; push_cast; ring
    rw [a1, a2, a3, prod_range_succ]
    have h1 : (∏ i ∈ range r, ((i : ℚ) + 2)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by positivity
    have h2 : (r : ℚ) + 2 ≠ 0 := by positivity
    field_simp
    push_cast
    rw [hu]; ring

lemma Ra_conv (k : ℕ) : ∀ (r : ℕ) (s t : ℤ), ∑ p ∈ antidiagonal r, Ra k p.1 s * Ra k p.2 t = Ra k r (s + t)
  | 0, s, t => by simp [Ra]
  | r + 1, s, t => by
    have key : ∀ s : ℤ, ∑ p ∈ antidiagonal (r + 1), Ra k p.1 (s + 1) * Ra k p.2 t =
        ∑ p ∈ antidiagonal (r + 1), Ra k p.1 s * Ra k p.2 t + Ra k r (s + 1 - k + t) := by
      intro s
      rw [← Ra_conv k r, Nat.antidiagonal_succ, sum_cons, sum_cons, sum_map, sum_map]
      rw [add_assoc, ← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun p _ => by
        show Ra k (p.1 + 1) (s + 1) * Ra k p.2 t = Ra k (p.1 + 1) s * Ra k p.2 t + _
        rw [Ra_rec]; ring
    induction s using Int.induction_on with
    | zero =>
      rw [Nat.antidiagonal_succ, sum_cons, sum_map, sum_eq_zero]
      · simp [Ra]
      · intro p _; show Ra k (p.1 + 1) 0 * _ = 0; rw [Ra_zero, zero_mul]
    | succ i ih =>
      rw [key, ih, show (i : ℤ) + 1 + t = (i + t) + 1 by ring, Ra_rec]; congr 2; ring
    | pred i ih =>
      have h := key (-i - 1)
      rw [show (-i - 1 : ℤ) + 1 = -i by ring, ih] at h
      have h2 := Ra_rec k r (-i - 1 + t)
      rw [show (-i - 1 + t : ℤ) + 1 = -i + t by ring, h] at h2
      rw [show (-i : ℤ) - k + t = -i + t - k by ring] at h2
      linarith

lemma Ra_prod (k : ℕ) (s : ℤ) (q n : ℕ) : ∑ ρ ∈ finsuppAntidiag (univ : Finset (Fin q)) n, ∏ i, Ra k (ρ i) s = Ra k n (q * s) := by
  have h : ∀ q : ℕ, (PowerSeries.mk fun r => Ra k r s) ^ q = PowerSeries.mk fun r => Ra k r (q * s) := by
    intro q
    induction q with
    | zero =>
      ext n; rw [pow_zero, PowerSeries.coeff_one, PowerSeries.coeff_mk]
      cases n with
      | zero => simp [Ra]
      | succ n => simp [Ra]
    | succ q ih =>
      rw [pow_succ, ih]; ext n
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
      simp only [PowerSeries.coeff_mk]
      rw [Ra_conv]; congr 1; push_cast; ring
  have := congrArg (PowerSeries.coeff n) (h q)
  rw [PowerSeries.coeff_mk] at this
  rw [← this]
  have e : (PowerSeries.mk fun r => Ra k r s) ^ q = ∏ _i : Fin q, (PowerSeries.mk fun r => Ra k r s) := by simp
  rw [e, PowerSeries.coeff_prod]; simp

lemma Ra_choose (k n m : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : Ra k n ((k * n * (m + 1) : ℕ) : ℤ) = k * ((m + 1) * (k * n * m + n - 1).choose (n - 1) : ℕ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 n, Ra, Nat.add_sub_cancel, show k * (n + 1) * m + (n + 1) - 1 = k * (n + 1) * m + n by omega]
  set M := k * (n + 1) * m with hM
  have h1 : ∀ n : ℕ, ∏ i ∈ range n, ((M : ℚ) + 1 + i) = (M + n).factorial / M.factorial := by
    intro n
    induction n with
    | zero => simp [Nat.factorial_ne_zero]
    | succ n ih => rw [prod_range_succ, ih, ← Nat.add_assoc, Nat.factorial_succ]; push_cast; ring
  have h2 : ∀ n : ℕ, ∏ i ∈ range n, ((i : ℚ) + 2) = (n + 1).factorial := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [prod_range_succ, ih, Nat.factorial_succ (n + 1)]; push_cast; ring
  rw [prod_div_distrib, h2]
  have h3 : ∏ i ∈ range n, ((((k * (n + 1) * (m + 1) : ℕ) : ℤ) : ℚ) - k * (n + 1) + 1 + i) = (M + n).factorial / M.factorial := by
    rw [← h1]; exact prod_congr rfl fun i _ => by rw [hM]; push_cast; ring
  rw [h3, Nat.cast_mul (m + 1), Nat.cast_choose ℚ (Nat.le_add_left n M), Nat.add_sub_cancel, Nat.factorial_succ]
  have := Nat.factorial_ne_zero M; have := Nat.factorial_ne_zero n
  push_cast; field_simp

/-- `N` times the number `R` is a Raney number -/
lemma Ra_fact (k r M : ℕ) : Ra k r ((M + k * r : ℕ) : ℤ) = ((M + k * r : ℕ) : ℚ) * ((M + r - 1).factorial / (r.factorial * M.factorial)) ∨ (M = 0 ∧ r = 0) := by
  cases r with
  | zero =>
    rcases Nat.eq_zero_or_pos M with rfl | h
    · right; simp
    · left
      obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [Ra, Nat.mul_zero, Nat.add_zero, Nat.factorial_zero, add_comm 1 M, Nat.add_sub_cancel, Nat.factorial_succ]
      have := Nat.factorial_ne_zero M
      push_cast; field_simp
  | succ r =>
    left
    have h1 : ∀ n : ℕ, ∏ i ∈ range n, ((M : ℚ) + 1 + i) = (M + n).factorial / M.factorial := by
      intro n
      induction n with
      | zero => simp [Nat.factorial_ne_zero]
      | succ n ih => rw [prod_range_succ, ih, ← Nat.add_assoc, Nat.factorial_succ]; push_cast; ring
    have h2 : ∀ n : ℕ, ∏ i ∈ range n, ((i : ℚ) + 2) = (n + 1).factorial := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [prod_range_succ, ih, Nat.factorial_succ (n + 1)]; push_cast; ring
    rw [Ra, prod_div_distrib, h2]
    have h3 : ∏ i ∈ range r, ((((M + k * (r + 1) : ℕ) : ℤ) : ℚ) - k * (r + 1) + 1 + i) = (M + r).factorial / M.factorial := by
      rw [← h1]; exact prod_congr rfl fun i _ => by push_cast; ring
    rw [h3, ← Nat.add_assoc, Nat.add_sub_cancel]
    have := Nat.factorial_ne_zero M; have := Nat.factorial_ne_zero (r + 1)
    push_cast; field_simp

/-! ### Summing multinomial coefficients over types -/

/-- `M! / (m₁! m₂! ⋯ (M - m₁ - m₂ - ⋯)!)`, where `m_r` is the multiplicity of `r` in `μ` -/
def pl (M : ℕ) (μ : Multiset ℕ) : ℚ :=
  if μ.card ≤ M then (M.factorial : ℚ) / ((M - μ.card).factorial * ∏ r ∈ μ.toFinset, (μ.count r).factorial) else 0

lemma pl_map {k : ℕ} (hk : 1 ≤ k) (M : ℕ) (μ : Multiset ℕ) : pl M (μ.map (k * ·)) = pl M μ := by
  have hi : Function.Injective (k * · : ℕ → ℕ) := fun a b h => Nat.eq_of_mul_eq_mul_left hk h
  unfold pl
  rw [Multiset.card_map, Multiset.toFinset_map, prod_image fun a _ b _ h => hi h]
  simp only [Multiset.count_map_eq_count' _ _ hi]

lemma cnt {M : ℕ} (f : Fin M → ℕ) :
    (univ.image fun σ : Equiv.Perm (Fin M) => f ∘ σ).card * ∏ r ∈ (univ.val.map f).toFinset, ((univ.val.map f).count r).factorial = M.factorial := by
  classical
  have h1 := DomMulAct.stabilizer_card' f
  have h2 : ∏ i ∈ univ.image f, (Fintype.card {a // f a = i}).factorial = ∏ r ∈ (univ.val.map f).toFinset, ((univ.val.map f).count r).factorial := by
    refine prod_congr rfl fun i _ => ?_
    rw [Multiset.count_map, Fintype.card_subtype, card_def, filter_val]
    congr 3; ext; exact eq_comm
  rw [← h2, ← h1]
  have h3 := card_eq_sum_card_image (fun σ : Equiv.Perm (Fin M) => f ∘ σ) univ
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h3
  rw [h3, sum_const_nat (m := Fintype.card {g : Equiv.Perm (Fin M) // f ∘ g = f})]
  intro g hg
  obtain ⟨σ, _, rfl⟩ := mem_image.1 hg
  rw [Fintype.card_subtype]
  refine card_nbij' (fun τ => τ * σ⁻¹) (fun τ => τ * σ) ?_ ?_ ?_ ?_
  · intro τ hτ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hτ ⊢
    funext x
    have := congrFun hτ (σ⁻¹ x)
    simpa using this
  · intro τ hτ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hτ ⊢
    funext x
    exact congrFun hτ (σ x)
  · intro τ _; simp
  · intro τ _; simp

lemma perm_iff {M : ℕ} (g f : Fin M → ℕ) : univ.val.map g = univ.val.map f ↔ ∃ σ : Equiv.Perm (Fin M), g = f ∘ σ := by
  constructor
  · intro h
    have e : ∀ (f : Fin M → ℕ) (σ : Equiv.Perm (Fin M)), ((List.ofFn (f ∘ σ) : List ℕ) : Multiset ℕ) = univ.val.map f := by
      intro f σ
      rw [← Fin.univ_val_map, ← Multiset.map_map, Multiset.map_univ_val_equiv]
    have h1 : List.ofFn (g ∘ Tuple.sort g) = List.ofFn (f ∘ Tuple.sort f) := by
      refine List.Perm.eq_of_sortedLE ?_ ?_ (Multiset.coe_eq_coe.1 (by rw [e, e, h]))
      · exact List.sortedLE_ofFn_iff.2 (Tuple.monotone_sort g)
      · exact List.sortedLE_ofFn_iff.2 (Tuple.monotone_sort f)
    have h2 := List.ofFn_injective h1
    refine ⟨Tuple.sort f * (Tuple.sort g)⁻¹, ?_⟩
    funext x
    have := congrFun h2 ((Tuple.sort g)⁻¹ x)
    simpa using this
  · rintro ⟨σ, rfl⟩
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

lemma pl_eq (M : ℕ) (μ : Multiset ℕ) (h0 : 0 ∉ μ) (S : Finset (Fin M → ℕ))
    (hS : ∀ g, g ∈ S ↔ (univ.val.map g).filter (· ≠ 0) = μ) : pl M μ = S.card := by
  unfold pl
  split_ifs with h
  · set m := μ + Multiset.replicate (M - μ.card) 0 with hm
    have hc : m.card = M := by simp [hm]; omega
    obtain ⟨f, hf⟩ : ∃ f : Fin M → ℕ, univ.val.map f = m := by
      refine ⟨fun i => m.toList.get (i.cast (by simp [hc])), ?_⟩
      have h1 : (univ.val.map fun i : Fin m.toList.length => m.toList.get i) = m := by
        rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
      have hl : M = m.toList.length := by simp [hc]
      conv_rhs => rw [← h1]
      clear_value m
      subst hl; rfl
    have e : S = univ.image fun σ : Equiv.Perm (Fin M) => f ∘ σ := by
      ext g
      rw [hS, mem_image]
      have key : (univ.val.map g).filter (· ≠ 0) = μ ↔ univ.val.map g = m := by
        constructor
        · intro hg
          have h2 := Multiset.filter_add_not (· ≠ 0) (univ.val.map g)
          have h3 : (univ.val.map g).filter (fun a => ¬ a ≠ 0) = Multiset.replicate (M - μ.card) 0 := by
            rw [Multiset.eq_replicate]
            constructor
            · have := congrArg Multiset.card h2
              rw [Multiset.card_add, hg] at this
              simp only [Multiset.card_map, card_val, card_univ, Fintype.card_fin] at this
              omega
            · intro b hb; simpa using (Multiset.mem_filter.1 hb).2
          rw [← h2, hg, h3]
        · intro hg
          have q1 : μ.filter (· ≠ 0) = μ := Multiset.filter_eq_self.2 fun a ha h => h0 (by rw [← h]; exact ha)
          have q2 : (Multiset.replicate (M - μ.card) 0).filter (· ≠ 0) = 0 := Multiset.filter_eq_nil.2 fun a ha => by simp [Multiset.eq_of_mem_replicate ha]
          rw [hg, hm, Multiset.filter_add, q1, q2, add_zero]
      rw [key, ← hf, perm_iff]
      constructor
      · rintro ⟨σ, h⟩; exact ⟨σ, mem_univ _, h.symm⟩
      · rintro ⟨σ, _, h⟩; exact ⟨σ, h.symm⟩
    have h1 := cnt f
    rw [hf] at h1
    have h2 : ∏ r ∈ m.toFinset, (m.count r).factorial = (M - μ.card).factorial * ∏ r ∈ μ.toFinset, (μ.count r).factorial := by
      have a1 : ∏ r ∈ m.toFinset, (m.count r).factorial = ∏ r ∈ insert 0 μ.toFinset, (m.count r).factorial := by
        refine prod_subset ?_ ?_
        · intro r hr
          rw [Multiset.mem_toFinset, hm, Multiset.mem_add] at hr
          rcases hr with hr | hr
          · simp [hr]
          · simp [Multiset.eq_of_mem_replicate hr]
        · intro r _ hr
          rw [Multiset.mem_toFinset] at hr
          rw [Multiset.count_eq_zero_of_notMem hr]; rfl
      rw [a1, prod_insert (by simpa using h0)]
      congr 1
      · rw [hm, Multiset.count_add, Multiset.count_eq_zero_of_notMem h0, Multiset.count_replicate_self, zero_add]
      · refine prod_congr rfl fun r hr => ?_
        have : r ≠ 0 := by rintro rfl; exact h0 (Multiset.mem_toFinset.1 hr)
        rw [hm, Multiset.count_add, Multiset.count_replicate, if_neg (Ne.symm this), add_zero]
    rw [h2, ← e] at h1
    have h3 : ((M - μ.card).factorial * ∏ r ∈ μ.toFinset, (μ.count r).factorial : ℕ) ≠ 0 :=
      mul_ne_zero (Nat.factorial_ne_zero _) (prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _)
    rw [← h1, div_eq_iff (by exact_mod_cast h3)]; push_cast; ring
  · have : S = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro g hg
      have h1 := (hS g).1 hg
      have := Multiset.card_le_card (Multiset.filter_le (· ≠ 0) (univ.val.map g))
      rw [h1] at this; simp at this; exact h this
    simp [this]

lemma pl_sum (M r : ℕ) : ∑ p : Nat.Partition r, pl M p.parts = ((M + r - 1).choose r : ℚ) := by
  classical
  set A : Finset (Fin M → ℕ) := (finsuppAntidiag univ r).image (fun f : Fin M →₀ ℕ => (f : Fin M → ℕ)) with hA
  have hAc : A.card = (M + r - 1).choose r := by
    rw [hA, card_image_of_injective _ DFunLike.coe_injective, card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin]
  have hAm : ∀ g, g ∈ A ↔ ∑ i, g i = r := by
    intro g
    rw [hA, mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩; exact (mem_finsuppAntidiag.1 hf).1
    · intro h; exact ⟨Finsupp.equivFunOnFinite.symm g, by simp [mem_finsuppAntidiag, h], rfl⟩
  have hsum : ∀ g : Fin M → ℕ, ((univ.val.map g).filter (· ≠ 0)).sum = ∑ i, g i := by
    intro g
    have h2 := congrArg Multiset.sum (Multiset.filter_add_not (· ≠ 0) (univ.val.map g))
    rw [Multiset.sum_add, Multiset.sum_eq_zero (s := Multiset.filter (fun a => ¬ a ≠ 0) _) (fun b hb => by simpa using (Multiset.mem_filter.1 hb).2), add_zero] at h2
    exact h2
  rw [← hAc]
  have h1 : ∀ p : Nat.Partition r, pl M p.parts = ((A.filter fun g => (univ.val.map g).filter (· ≠ 0) = p.parts).card : ℚ) := by
    intro p
    refine pl_eq M _ (fun h => absurd (p.parts_pos h) (lt_irrefl _)) _ fun g => ?_
    rw [mem_filter, hAm]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [← hsum, h, p.parts_sum]
  rw [sum_congr rfl fun p _ => h1 p, ← Nat.cast_sum]
  congr 1
  have h2 : ∀ g ∈ A, ∃ p : Nat.Partition r, (univ.val.map g).filter (· ≠ 0) = p.parts := by
    intro g hg
    refine ⟨⟨(univ.val.map g).filter (· ≠ 0), fun {i} hi => Nat.pos_of_ne_zero (Multiset.mem_filter.1 hi).2, ?_⟩, rfl⟩
    rw [hsum]; exact (hAm g).1 hg
  rw [← card_biUnion]
  · congr 1; ext g
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨fun ⟨p, h, _⟩ => h, fun h => by obtain ⟨p, hp⟩ := h2 g h; exact ⟨p, h, hp⟩⟩
  · intro p _ p' _ hpp
    rw [Function.onFun, disjoint_left]
    intro g h1 h2
    exact hpp (Nat.Partition.ext ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2))

lemma hockey (M r : ℕ) : ∑ a ∈ Icc 1 r, ((M + (r - a) - 1).choose (r - a) : ℚ) = r * ((M + r - 1).factorial / (r.factorial * M.factorial)) := by
  cases r with
  | zero => simp
  | succ r =>
    have h1 : ∑ a ∈ Icc 1 (r + 1), ((M + (r + 1 - a) - 1).choose (r + 1 - a) : ℚ) = ∑ b ∈ range (r + 1), ((M + b - 1).choose b : ℚ) := by
      refine sum_nbij' (fun a => r + 1 - a) (fun b => r + 1 - b) ?_ ?_ ?_ ?_ ?_ <;> intro a ha <;> simp only [mem_Icc, mem_range] at * <;> omega
    have h2 : ∀ r : ℕ, ∑ b ∈ range (r + 1), (M + b - 1).choose b = (M + r).choose r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [sum_range_succ, ih, ← Nat.add_assoc, Nat.add_sub_cancel, Nat.choose_succ_succ]
    rw [h1, ← Nat.cast_sum, h2, ← Nat.add_assoc, Nat.add_sub_cancel, Nat.cast_choose ℚ (Nat.le_add_left r M), Nat.add_sub_cancel, Nat.factorial_succ r]
    have := Nat.factorial_ne_zero M; have := Nat.factorial_ne_zero r
    push_cast; field_simp

end TypeB
end Part11

section Part12
open Equiv Finset

namespace TypeB
section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- a combinatorial type: half-length of the balanced cycle (`0` if there is none), and the ranks
(length minus one) of the pairs of cycles, without fixed points -/
abbrev Typ := ℕ × Multiset ℕ

def bal (Ls : List (Item V)) : List ℕ := (Ls.filter (·.1)).map (·.2.length)
def par (Ls : List (Item V)) : List ℕ := (Ls.filter (!·.1)).map (·.2.length - 1)

/-- `w` is a product of disjoint cycles: one balanced cycle of half-length `T.1` if `T.1 ≠ 0`, none otherwise,
and pairs of cycles with ranks `T.2` -/
def HasTyp (ν w : Perm V) (T : Typ) : Prop :=
  ∃ Ls, Rep ν w Ls ∧ (∀ e ∈ Ls, Good e) ∧ bal Ls = (if T.1 = 0 then [] else [T.1]) ∧ (par Ls : Multiset ℕ) = T.2

lemma wt_sum (Ls : List (Item V)) : (Ls.map wt).sum = (bal Ls).sum + (par Ls).sum ∧ (Ls.map bt).sum = (bal Ls).length := by
  induction Ls with
  | nil => simp [bal, par]
  | cons e Ls ih =>
    obtain ⟨b, l⟩ := e
    unfold bal par at *
    cases b <;> simp [wt, bt, ih] <;> omega

lemma ct {ν : Perm V} : ∀ {Ls : List (Item V)} {w : Perm V}, Rep ν w Ls → (∀ e ∈ Ls, Good e) →
    w.cycleType = ((bal Ls).map (2 * ·) : Multiset ℕ) + ((par Ls).map (· + 1) : Multiset ℕ) + ((par Ls).map (· + 1) : Multiset ℕ)
  | [], w, h, _ => by rw [h.2]; simp [bal, par]
  | e :: Ls, w, h, hg => by
    obtain ⟨w', h1, h2, h3, _, h5⟩ := h.cons
    have ih := ct h1 fun e he => hg e (by simp [he])
    rw [h2, h5.cycleType_mul, ih]
    have g := hg e (by simp)
    obtain ⟨b, l⟩ := e
    have hf : ∀ l : List V, 2 ≤ l.length → l.Nodup → l.formPerm.cycleType = {l.length} := by
      intro l h1 h2
      rw [(List.isCycle_formPerm h2 h1).cycleType, List.support_formPerm_of_nodup _ h2, List.toFinset_card_of_nodup h2]
      rintro x rfl; simp at h1
    cases b
    · simp only [Good, Bool.false_eq_true, if_false] at g
      have h4 := List.nodup_append'.1 h3
      have hd : l.formPerm.Disjoint (l.map ν).formPerm := by
        intro z
        by_cases hz : z ∈ l
        · right; exact List.formPerm_apply_of_notMem fun h => h4.2.2 hz h
        · left; exact List.formPerm_apply_of_notMem hz
      have : (FF ν (false, l)).cycleType = {l.length} + {l.length} := by
        simp only [FF, Bool.false_eq_true, if_false, pr]
        rw [hd.cycleType_mul, hf _ g h4.1, hf _ (by simpa using g) h4.2.1, List.length_map]
      rw [this]
      have e1 : par ((false, l) :: Ls) = (l.length - 1) :: par Ls := by simp [par]
      have e2 : bal ((false, l) :: Ls) = bal Ls := by simp [bal]
      rw [e1, e2, List.map_cons, Nat.sub_add_cancel (by omega), ← Multiset.cons_coe, ← Multiset.singleton_add]
      abel
    · simp only [Good, if_true] at g
      have : (FF ν (true, l)).cycleType = {2 * l.length} := by
        simp only [FF, if_true, bl]
        rw [hf (l ++ l.map ν) (by simp; omega) h3, List.length_append, List.length_map, two_mul]
      rw [this]
      have e1 : par ((true, l) :: Ls) = par Ls := by simp [par]
      have e2 : bal ((true, l) :: Ls) = l.length :: bal Ls := by simp [bal]
      rw [e1, e2, List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]
      abel

lemma HasTyp.unique {ν w : Perm V} {T T' : Typ} (h : HasTyp ν w T) (h' : HasTyp ν w T') : T = T' := by
  obtain ⟨Ls, a, b, c, d⟩ := h
  obtain ⟨Ls', a', b', c', d'⟩ := h'
  have h1 := (ct a b).symm.trans (ct a' b')
  obtain ⟨α, μ⟩ := T
  obtain ⟨α', μ'⟩ := T'
  simp only at c d c' d'
  rw [c, c', ← Multiset.map_coe _ (par Ls), ← Multiset.map_coe _ (par Ls'), d, d'] at h1
  have h2 := fun x => congrArg (Multiset.count x) h1
  simp only [Multiset.count_add] at h2
  have h3 : α = α' := by
    have p1 := h2 (2 * α)
    have p2 := h2 (2 * α')
    split_ifs at p1 p2 with q1 q2 q2
    · omega
    · simp only [List.map_nil, List.map_cons, Multiset.coe_nil, Multiset.count_zero, Multiset.coe_singleton, Multiset.count_singleton_self] at p2; omega
    · simp only [List.map_nil, List.map_cons, Multiset.coe_nil, Multiset.count_zero, Multiset.coe_singleton, Multiset.count_singleton_self] at p1; omega
    · by_contra hne
      simp only [List.map_nil, List.map_cons, Multiset.coe_singleton, Multiset.count_singleton_self] at p1
      rw [Multiset.count_singleton, if_neg (by omega)] at p1; omega
  subst h3
  have h4 : μ.map (· + 1) = μ'.map (· + 1) := by
    ext x
    have := h2 x; omega
  rw [Multiset.map_injective (add_left_injective 1) h4]

end

section
variable {N : ℕ} [NeZero N]

def rkT (T : Typ) : ℕ := T.1 + T.2.sum

/-- minimal factorizations of `c` into `d` factors of the types `T i` -/
def Fac (N : ℕ) [NeZero N] {d : ℕ} (T : Fin d → Typ) : Set (Fin d → Perm (Z2 N)) :=
  {v | (List.ofFn v).prod = cc N ∧ ∑ i, lT (nu N) (v i) = N ∧ ∀ i, HasTyp (nu N) (v i) (T i)}

/-- **Krattenthaler–Müller, Theorem 7(i)** (type `B` decomposition numbers), as a statement about `N` -/
def KrattenthalerMuller (N : ℕ) [NeZero N] : Prop :=
  ∀ (d : ℕ) (T : Fin d → Typ) (j : Fin d), (∀ i, 0 ∉ (T i).2) → (T j).1 ≠ 0 → (∀ i, i ≠ j → (T i).1 = 0) → ∑ i, rkT (T i) = N →
    ((Fac N T).ncard : ℚ) = N ^ (d - 1) * pl (N - rkT (T j)) (T j).2 *
      ∏ i ∈ univ.erase j, (1 / ((N - rkT (T i) : ℕ) : ℚ) * pl (N - rkT (T i)) (T i).2)

/-- exactly one balanced cycle in a tight tuple -/
lemma one_bal : ∀ {vs : List (Perm (Z2 N))} (R : Perm (Z2 N) → List (Item (Z2 N))), (∀ v ∈ vs, Rep (nu N) v (R v) ∧ ∀ e ∈ R v, Good e) →
    vs.prod = cc N → (vs.map fun v => ((R v).map wt).sum).sum = N → (vs.map fun v => ((R v).map bt).sum).sum = 1 := by
  intro vs R h hc hs
  have : ∀ vs : List (Perm (Z2 N)), (∀ v ∈ vs, Rep (nu N) v (R v) ∧ ∀ e ∈ R v, Good e) → ∃ L, RL (nu N) L (vs.map fun v => ((R v).map wt).sum).sum
      (vs.map fun v => ((R v).map bt).sum).sum ∧ L.prod = vs.prod := by
    intro vs
    induction vs with
    | nil => intro _; exact ⟨[], .nil, rfl⟩
    | cons v vs ih =>
      intro h
      obtain ⟨L, a, b⟩ := ih fun v hv => h v (by simp [hv])
      obtain ⟨h1, h2⟩ := h v (by simp)
      obtain ⟨L', a', b'⟩ := h1.refl h2
      exact ⟨L' ++ L, by simpa using a'.append a, by simp [b, b']⟩
  obtain ⟨L, a, b⟩ := this vs h
  have := key a (by rw [b, hc])
  omega

/-- tight tuples, all factors `1` mod `k`, with prescribed ranks `k ρ i` -/
def TR (N k : ℕ) [NeZero N] {q : ℕ} (ρ : Fin q → ℕ) : Set (Fin q → Perm (Z2 N)) :=
  {v | v ∈ TT N k q ∧ ∀ i, lT (nu N) (v i) = k * ρ i}

/-- types without balanced cycle, all ranks divisible by `k`, total `k r` -/
def S0 (k r : ℕ) : Finset Typ := (univ : Finset (Nat.Partition r)).image fun p => (0, p.parts.map (k * ·))
/-- the same with a balanced cycle -/
def S1 (k r : ℕ) : Finset Typ := (Icc 1 r).biUnion fun a => (univ : Finset (Nat.Partition (r - a))).image fun p => (k * a, p.parts.map (k * ·))

def Fam (k : ℕ) {q : ℕ} (ρ : Fin q → ℕ) (j : Fin q) : Finset (Fin q → Typ) :=
  Fintype.piFinset fun i => if i = j then S1 k (ρ i) else S0 k (ρ i)

lemma part_of {k r : ℕ} (hk : 1 ≤ k) {μ : Multiset ℕ} (h0 : 0 ∉ μ) (hd : ∀ x ∈ μ, k ∣ x) (hs : μ.sum = k * r) :
    ∃ p : Nat.Partition r, p.parts.map (k * ·) = μ := by
  have e : (μ.map (· / k)).map (k * ·) = μ := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id μ]
    exact Multiset.map_congr rfl fun x hx => Nat.mul_div_cancel' (hd x hx)
  refine ⟨⟨μ.map (· / k), fun {i} hi => ?_, ?_⟩, e⟩
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hi
    have : x ≠ 0 := by rintro rfl; exact h0 hx
    exact Nat.div_pos (Nat.le_of_dvd (by omega) (hd x hx)) hk
  · have h1 := congrArg Multiset.sum e
    rw [Multiset.sum_map_mul_left, Multiset.map_id', hs] at h1
    exact Nat.eq_of_mul_eq_mul_left hk h1

lemma part_facts {k r : ℕ} (hk : 1 ≤ k) (p : Nat.Partition r) : 0 ∉ p.parts.map (k * ·) ∧ (p.parts.map (k * ·)).sum = k * r ∧ ∀ x ∈ p.parts.map (k * ·), k ∣ x := by
  refine ⟨?_, by rw [Multiset.sum_map_mul_left, Multiset.map_id', p.parts_sum], ?_⟩
  · intro h
    obtain ⟨x, hx, h⟩ := Multiset.mem_map.1 h
    have := p.parts_pos hx
    rcases Nat.mul_eq_zero.1 h with h | h <;> omega
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hx; exact Nat.dvd_mul_right _ _

lemma S0_facts {k r : ℕ} (hk : 1 ≤ k) {T : Typ} (h : T ∈ S0 k r) : T.1 = 0 ∧ 0 ∉ T.2 ∧ rkT T = k * r ∧ ∀ x ∈ T.2, k ∣ x := by
  obtain ⟨p, _, rfl⟩ := mem_image.1 h
  obtain ⟨a, b, c⟩ := part_facts hk p
  exact ⟨rfl, a, by simp only [rkT]; rw [b, zero_add], c⟩

lemma S1_facts {k r : ℕ} (hk : 1 ≤ k) {T : Typ} (h : T ∈ S1 k r) : T.1 ≠ 0 ∧ k ∣ T.1 ∧ 0 ∉ T.2 ∧ rkT T = k * r ∧ ∀ x ∈ T.2, k ∣ x := by
  obtain ⟨a, ha, h⟩ := mem_biUnion.1 h
  obtain ⟨p, _, rfl⟩ := mem_image.1 h
  obtain ⟨x, y, z⟩ := part_facts hk p
  rw [mem_Icc] at ha
  refine ⟨(Nat.mul_pos hk ha.1).ne', Nat.dvd_mul_right _ _, x, ?_, z⟩
  simp only [rkT]; rw [y, ← mul_add, Nat.add_sub_cancel' ha.2]

lemma typ_div {k : ℕ} {w : Perm (Z2 N)} {T : Typ} (h : HasTyp (nu N) w T) (h1 : k ∣ T.1) (h2 : ∀ x ∈ T.2, k ∣ x) : One (nu N) k w := by
  obtain ⟨Ls, a, b, c, d⟩ := h
  refine ⟨Ls, a, b, ?_⟩
  rintro ⟨s, l⟩ he
  cases s
  · refine h2 _ ?_
    rw [← d, Multiset.mem_coe, par]
    exact List.mem_map.2 ⟨(false, l), List.mem_filter.2 ⟨he, rfl⟩, rfl⟩
  · have : l.length ∈ bal Ls := List.mem_map.2 ⟨(true, l), List.mem_filter.2 ⟨he, rfl⟩, rfl⟩
    rw [c] at this
    simp only [wt, if_true]
    split_ifs at this
    · simp at this
    · rw [List.mem_singleton.1 this]; exact h1

lemma typ_rk {w : Perm (Z2 N)} {T : Typ} {Ls : List (Item (Z2 N))} (c : bal Ls = (if T.1 = 0 then [] else [T.1])) (d : (par Ls : Multiset ℕ) = T.2) :
    (Ls.map wt).sum = rkT T ∧ (Ls.map bt).sum = if T.1 = 0 then 0 else 1 := by
  obtain ⟨a, b⟩ := wt_sum Ls
  rw [a, b, c, rkT, ← d, Multiset.sum_coe]
  split_ifs with h
  · simp [h]
  · simp

lemma tight_wt {k q : ℕ} {v : Fin q → Perm (Z2 N)} (hc : (List.ofFn v).prod = cc N) (hs : ∑ i, lT (nu N) (v i) = N) (hB : ∀ i, HB (v i)) (i : Fin q)
    {Ls : List (Item (Z2 N))} (hL : Rep (nu N) (v i) Ls) (hg : ∀ e ∈ Ls, Good e) : (Ls.map wt).sum = lT (nu N) (v i) ∧ (Ls.map bt).sum ≤ 1 := by
  obtain ⟨A, C, e⟩ := List.append_of_mem ((List.mem_ofFn' v (v i)).2 ⟨i, rfl⟩)
  have h1 : ∀ w ∈ A ++ v i :: C, HB w := by rw [← e]; exact List.forall_mem_ofFn_iff.2 hB
  refine wt_eq h1 (by rw [← e, hc]) ?_ hL hg
  rw [← e, List.map_ofFn, List.sum_ofFn]; exact hs

lemma mem_TR {k n q : ℕ} (hk : 1 ≤ k) (hN : N = k * n) (ρ : Fin q → ℕ) (hρ : ∑ i, ρ i = n) (v : Fin q → Perm (Z2 N)) :
    v ∈ TR N k ρ ↔ ∃ j, ∃ T ∈ Fam k ρ j, v ∈ Fac N T := by
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    have hB := fun i => (h3 i).comm nu_nu
    have hex : ∀ w : Perm (Z2 N), ∃ Ls, One (nu N) k w → Rep (nu N) w Ls ∧ (∀ e ∈ Ls, Good e) ∧ ∀ e ∈ Ls, k ∣ wt e := by
      intro w
      by_cases h : One (nu N) k w
      · obtain ⟨Ls, h⟩ := h; exact ⟨Ls, fun _ => h⟩
      · exact ⟨[], fun h' => absurd h' h⟩
    choose R hR using hex
    have hw := fun i => tight_wt (k := k) h1 h2 hB i (hR _ (h3 i)).1 (hR _ (h3 i)).2.1
    have hb := one_bal (vs := List.ofFn v) R (List.forall_mem_ofFn_iff.2 fun i => ⟨(hR _ (h3 i)).1, (hR _ (h3 i)).2.1⟩) h1
      (by rw [List.map_ofFn, List.sum_ofFn]; refine Eq.trans ?_ h2; exact sum_congr rfl fun i _ => (hw i).1)
    rw [List.map_ofFn, List.sum_ofFn] at hb
    change ∑ i, ((R (v i)).map bt).sum = 1 at hb
    obtain ⟨j, hj⟩ : ∃ j, ((R (v j)).map bt).sum ≠ 0 := by
      by_contra h; push Not at h; rw [sum_eq_zero fun i _ => h i] at hb; omega
    have hj' : ∀ i, i ≠ j → ((R (v i)).map bt).sum = 0 := by
      intro i hi
      have := add_sum_erase univ (fun i => ((R (v i)).map bt).sum) (mem_univ j)
      have h5 := single_le_sum (f := fun i => ((R (v i)).map bt).sum) (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨hi, mem_univ i⟩)
      omega
    have hpar0 : ∀ i, 0 ∉ (par (R (v i)) : Multiset ℕ) := by
      intro i h
      rw [Multiset.mem_coe, par] at h
      obtain ⟨⟨s, l⟩, h5, h6⟩ := List.mem_map.1 h
      obtain ⟨h7, h8⟩ := List.mem_filter.1 h5
      have := (hR _ (h3 i)).2.1 _ h7
      cases s
      · simp [Good] at this; simp at h6; omega
      · simp at h8
    have hpard : ∀ i, ∀ x ∈ (par (R (v i)) : Multiset ℕ), k ∣ x := by
      intro i x h
      rw [Multiset.mem_coe, par] at h
      obtain ⟨⟨s, l⟩, h5, h6⟩ := List.mem_map.1 h
      obtain ⟨h7, h8⟩ := List.mem_filter.1 h5
      have := (hR _ (h3 i)).2.2 _ h7
      cases s
      · simp [wt] at this; rw [← h6]; exact this
      · simp at h8
    have hrk : ∀ i, (bal (R (v i))).sum + (par (R (v i)) : Multiset ℕ).sum = k * ρ i := by
      intro i; rw [Multiset.sum_coe, ← (wt_sum _).1, (hw i).1, h4]
    have hlen := fun i => (wt_sum (R (v i))).2
    refine ⟨j, fun i => ((bal (R (v i))).sum, (par (R (v i)) : Multiset ℕ)), ?_, h1, h2, ?_⟩
    · rw [Fam, Fintype.mem_piFinset]
      intro i
      split_ifs with h
      · subst h
        obtain ⟨α, hα⟩ : ∃ α, bal (R (v i)) = [α] := List.length_eq_one_iff.1 (by have := (hw i).2; have := hlen i; omega)
        have hαk : k ∣ α ∧ 1 ≤ α := by
          have : α ∈ bal (R (v i)) := by rw [hα]; simp
          obtain ⟨⟨s, l⟩, h5, h6⟩ := List.mem_map.1 this
          obtain ⟨h7, h8⟩ := List.mem_filter.1 h5
          have h9 := (hR _ (h3 i)).2.2 _ h7
          have h10 := (hR _ (h3 i)).2.1 _ h7
          cases s
          · simp at h8
          · simp [wt] at h9; simp [Good] at h10; simp at h6; rw [← h6]; exact ⟨h9, h10⟩
        obtain ⟨⟨a, rfl⟩, h6⟩ := hαk
        have h7 := hrk i
        rw [hα, List.sum_singleton] at h7
        have ha : a ≤ ρ i := Nat.le_of_mul_le_mul_left (by omega) hk
        have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; omega)
        obtain ⟨p, hp⟩ := part_of (r := ρ i - a) hk (hpar0 i) (hpard i) (by rw [Nat.mul_sub]; omega)
        refine mem_biUnion.2 ⟨a, mem_Icc.2 ⟨ha1, ha⟩, mem_image.2 ⟨p, mem_univ _, ?_⟩⟩
        rw [hp, hα, List.sum_singleton]
      · have h5 : bal (R (v i)) = [] := List.length_eq_zero_iff.1 (by rw [← hlen]; exact hj' i h)
        have h7 := hrk i
        rw [h5, List.sum_nil, zero_add] at h7
        obtain ⟨p, hp⟩ := part_of hk (hpar0 i) (hpard i) h7
        exact mem_image.2 ⟨p, mem_univ _, by rw [hp, h5, List.sum_nil]⟩
    · intro i
      refine ⟨R (v i), (hR _ (h3 i)).1, (hR _ (h3 i)).2.1, ?_, rfl⟩
      have h5 := (hw i).2
      rw [hlen] at h5
      rcases Nat.lt_or_ge 0 (bal (R (v i))).length with h | h
      · obtain ⟨α, hα⟩ := List.length_eq_one_iff.1 (by omega : (bal (R (v i))).length = 1)
        have : α ≠ 0 := by
          have : α ∈ bal (R (v i)) := by rw [hα]; simp
          obtain ⟨⟨s, l⟩, h5, h6⟩ := List.mem_map.1 this
          obtain ⟨h7, h8⟩ := List.mem_filter.1 h5
          have h10 := (hR _ (h3 i)).2.1 _ h7
          cases s
          · simp at h8
          · simp [Good] at h10; simp at h6; omega
        simp only [hα, List.sum_singleton]; rw [if_neg this]
      · have h6 := List.length_eq_zero_iff.1 (by omega : (bal (R (v i))).length = 0)
        simp only [h6, List.sum_nil, if_true]
  · rintro ⟨j, T, hT, h1, h2, h3⟩
    rw [Fam, Fintype.mem_piFinset] at hT
    have hB : ∀ i, HB (v i) := fun i => by obtain ⟨Ls, h, _⟩ := h3 i; exact h.comm nu_nu
    have hf : ∀ i, k ∣ (T i).1 ∧ rkT (T i) = k * ρ i ∧ ∀ x ∈ (T i).2, k ∣ x := by
      intro i
      have := hT i
      split_ifs at this
      · have := S1_facts hk this; exact ⟨this.2.1, this.2.2.2.1, this.2.2.2.2⟩
      · have := S0_facts hk this; exact ⟨this.1 ▸ dvd_zero k, this.2.2.1, this.2.2.2⟩
    refine ⟨⟨h1, h2, fun i => typ_div (h3 i) (hf i).1 (hf i).2.2⟩, fun i => ?_⟩
    obtain ⟨Ls, a, b, c, d⟩ := h3 i
    rw [← (tight_wt (k := k) h1 h2 hB i a b).1, (typ_rk (w := v i) c d).1, (hf i).2.1]

end
end TypeB
end Part12

section Part13
open Equiv Finset

namespace TypeB
variable {N : ℕ} [NeZero N]

def Rr (M r : ℕ) : ℚ := (M + r - 1).factorial / (r.factorial * M.factorial)

lemma map_inj {k r : ℕ} (hk : 1 ≤ k) {p p' : Nat.Partition r} (h : p.parts.map (k * ·) = p'.parts.map (k * ·)) : p = p' :=
  Nat.Partition.ext (Multiset.map_injective (fun a b h => Nat.eq_of_mul_eq_mul_left hk h) h)

lemma S0_sum {k r M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) : ∑ t ∈ S0 k r, (1 / (M : ℚ) * pl M t.2) = Rr M r := by
  rw [S0, sum_image fun p _ p' _ h => map_inj hk (Prod.ext_iff.1 h).2]
  simp only [pl_map hk]
  rw [← mul_sum, pl_sum, Rr, Nat.cast_choose ℚ (by omega : r ≤ M + r - 1)]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [show 1 + M + r - 1 - r = M by omega, add_comm 1 M, Nat.factorial_succ M]
  have := Nat.factorial_ne_zero M; have := Nat.factorial_ne_zero r
  push_cast; field_simp

lemma S1_sum {k r M : ℕ} (hk : 1 ≤ k) : ∑ t ∈ S1 k r, pl M t.2 = r * Rr M r := by
  rw [S1, sum_biUnion]
  · rw [Rr, ← hockey]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_image fun p _ p' _ h => map_inj hk (Prod.ext_iff.1 h).2]
    simp only [pl_map hk]
    rw [pl_sum]
  · intro a _ a' _ haa
    rw [Function.onFun, disjoint_left]
    intro t h h'
    obtain ⟨p, _, rfl⟩ := mem_image.1 h
    obtain ⟨p', _, h⟩ := mem_image.1 h'
    exact haa (Nat.eq_of_mul_eq_mul_left hk (Prod.ext_iff.1 h).1).symm

lemma ncard_bU {α ι : Type*} [Finite α] (S : Finset ι) (F : ι → Set α) (A : Set α) (hA : ∀ x, x ∈ A ↔ ∃ i ∈ S, x ∈ F i)
    (hd : ∀ i ∈ S, ∀ j ∈ S, ∀ x, x ∈ F i → x ∈ F j → i = j) : A.ncard = ∑ i ∈ S, (F i).ncard := by
  classical
  have e : ∀ A : Set α, A.ncard = A.toFinite.toFinset.card := fun A => Set.ncard_eq_toFinset_card A
  rw [e]
  simp only [e]
  rw [← card_biUnion]
  · congr 1; ext x; simp [hA]
  · intro i hi j hj hij
    rw [Function.onFun, disjoint_left]
    intro x h1 h2
    exact hij (hd i hi j hj x (by simpa using h1) (by simpa using h2))

lemma TR_card {k n q : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hN : N = k * n) (KM : KrattenthalerMuller N) (ρ : Fin q → ℕ) (hρ : ∑ i, ρ i = n) :
    ((TR N k ρ).ncard : ℚ) = N ^ (q - 1) * n * ∏ i, Rr (N - k * ρ i) (ρ i) := by
  classical
  have hdj : ∀ j j' : Fin q, ∀ T, T ∈ Fam k ρ j → T ∈ Fam k ρ j' → j = j' := by
    intro j j' T h h'
    by_contra hne
    rw [Fam, Fintype.mem_piFinset] at h h'
    have h1 := h j; have h2 := h' j
    rw [if_pos rfl] at h1; rw [if_neg hne] at h2
    exact (S1_facts hk h1).1 (S0_facts hk h2).1
  have h1 : (TR N k ρ).ncard = ∑ T ∈ univ.biUnion (Fam k ρ), (Fac N T).ncard := by
    refine ncard_bU _ _ _ (fun v => ?_) ?_
    · rw [mem_TR hk hN ρ hρ]; simp only [mem_biUnion, mem_univ, true_and]
      exact ⟨fun ⟨j, T, a, b⟩ => ⟨T, ⟨j, a⟩, b⟩, fun ⟨T, ⟨j, a⟩, b⟩ => ⟨j, T, a, b⟩⟩
    · intro T _ T' _ v h h'
      funext i; exact (h.2.2 i).unique (h'.2.2 i)
  rw [h1, sum_biUnion fun j _ j' _ hne => by
    rw [Function.onFun, disjoint_left]; intro T h h'; exact hne (hdj j j' T h h')]
  push_cast
  have h2 : ∀ j, ∑ T ∈ Fam k ρ j, ((Fac N T).ncard : ℚ) = N ^ (q - 1) * (ρ j * ∏ i, Rr (N - k * ρ i) (ρ i)) := by
    intro j
    set g : Fin q → Typ → ℚ := fun i t => if i = j then pl (N - k * ρ i) t.2 else 1 / ((N - k * ρ i : ℕ) : ℚ) * pl (N - k * ρ i) t.2 with hg
    have h3 : ∀ T ∈ Fam k ρ j, ((Fac N T).ncard : ℚ) = N ^ (q - 1) * ∏ i, g i (T i) := by
      intro T hT
      rw [Fam, Fintype.mem_piFinset] at hT
      have hj := hT j
      rw [if_pos rfl] at hj
      have hj := S1_facts hk hj
      have hi : ∀ i, i ≠ j → _ := fun i hi => S0_facts hk (by have := hT i; rwa [if_neg hi] at this)
      have hrk : ∀ i, rkT (T i) = k * ρ i := by
        intro i; by_cases h : i = j
        · rw [h]; exact hj.2.2.2.1
        · exact (hi i h).2.2.1
      rw [KM q T j ?_ hj.1 (fun i h => (hi i h).1) ?_, ← mul_prod_erase univ _ (mem_univ j), mul_assoc]
      · congr 2
        · simp only [hg, if_true]; rw [hrk]
        · refine prod_congr rfl fun i h => ?_
          simp only [hg]; rw [if_neg (ne_of_mem_erase h), hrk]
      · intro i; by_cases h : i = j
        · rw [h]; exact hj.2.2.1
        · exact (hi i h).2.1
      · rw [sum_congr rfl fun i _ => hrk i, ← mul_sum, hρ]; exact hN.symm
    rw [sum_congr rfl h3, ← mul_sum, Fam, ← prod_univ_sum]
    congr 1
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ (fun i => Rr (N - k * ρ i) (ρ i)) (mem_univ j), ← mul_assoc]
    have e1 : ∑ t ∈ (if j = j then S1 k (ρ j) else S0 k (ρ j)), g j t = ρ j * Rr (N - k * ρ j) (ρ j) := by
      rw [if_pos rfl, ← S1_sum hk]; exact sum_congr rfl fun t _ => by simp [hg]
    rw [e1]
    rcases Nat.eq_zero_or_pos (ρ j) with h0 | h0
    · simp [h0]
    · congr 1
      refine prod_congr rfl fun i hi => ?_
      have hne := ne_of_mem_erase hi
      have h4 : ρ i + ρ j ≤ n := by
        rw [← hρ, ← sum_pair hne]; exact sum_le_sum_of_subset (subset_univ _)
      have h5 : k * ρ i < N := by rw [hN]; exact Nat.mul_lt_mul_of_pos_left (by omega) hk
      rw [if_neg hne, ← S0_sum hk (by omega : 1 ≤ N - k * ρ i)]
      exact sum_congr rfl fun t _ => by simp only [hg]; rw [if_neg hne]
  rw [sum_congr rfl fun j _ => h2 j, ← mul_sum, ← sum_mul, ← Nat.cast_sum, hρ, mul_assoc]

lemma TT_card {k n m : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hN : N = k * n) (KM : KrattenthalerMuller N) :
    (TT N k (m + 1)).ncard = (m + 1) * (k * n * m + n - 1).choose (n - 1) := by
  classical
  have h1 : (TT N k (m + 1)).ncard = ∑ ρ ∈ finsuppAntidiag (univ : Finset (Fin (m + 1))) n, (TR N k ρ).ncard := by
    refine ncard_bU _ (fun ρ : Fin (m + 1) →₀ ℕ => TR N k (ρ : Fin (m + 1) → ℕ)) _ (fun v => ?_) ?_
    · constructor
      · intro hv
        have hd : ∀ i, k ∣ lT (nu N) (v i) := by
          intro i
          obtain ⟨Ls, a, b, c⟩ := hv.2.2 i
          rw [← (tight_wt (k := k) hv.1 hv.2.1 (fun i => (hv.2.2 i).comm nu_nu) i a b).1]
          exact List.dvd_sum fun x hx => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact c e he
        refine ⟨Finsupp.equivFunOnFinite.symm fun i => lT (nu N) (v i) / k, ?_, hv, fun i => (Nat.mul_div_cancel' (hd i)).symm⟩
        rw [mem_finsuppAntidiag]
        refine ⟨?_, subset_univ _⟩
        refine Nat.eq_of_mul_eq_mul_left hk ?_
        rw [← hN, mul_sum]
        refine Eq.trans ?_ hv.2.1
        exact sum_congr rfl fun i _ => Nat.mul_div_cancel' (hd i)
      · rintro ⟨ρ, _, h, _⟩; exact h
    · intro ρ _ ρ' _ v h h'
      ext i
      exact Nat.eq_of_mul_eq_mul_left hk ((h.2 i).symm.trans (h'.2 i))
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have h2 : ∀ ρ ∈ finsuppAntidiag (univ : Finset (Fin (m + 1))) n, ((TR N k ρ).ncard : ℚ) = (1 / k) * ∏ i, Ra k (ρ i) N := by
    intro ρ hρ
    have hs := (mem_finsuppAntidiag.1 hρ).1
    rw [TR_card hk hn hN KM ρ hs]
    have h3 : ∀ i, Ra k (ρ i) N = N * Rr (N - k * ρ i) (ρ i) := by
      intro i
      have h4 : ρ i ≤ n := by rw [← hs]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      have h5 : k * ρ i ≤ N := hN ▸ Nat.mul_le_mul_left k h4
      rcases Ra_fact k (ρ i) (N - k * ρ i) with h | ⟨h, h'⟩
      · rw [Nat.sub_add_cancel h5] at h; exact h
      · rw [h'] at h; have := NeZero.ne N; omega
    rw [prod_congr rfl fun i _ => h3 i, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Nat.add_sub_cancel, pow_succ]
    have : (N : ℚ) = k * n := by exact_mod_cast hN
    have h6 : (n : ℚ) = 1 / k * N := by rw [this]; field_simp
    rw [h6]; ring
  have h3 : ((TT N k (m + 1)).ncard : ℚ) = ((m + 1) * (k * n * m + n - 1).choose (n - 1) : ℕ) := by
    rw [h1, Nat.cast_sum, sum_congr rfl h2, ← mul_sum, Ra_prod]
    have := Ra_choose k n m hn hk
    rw [← hN] at this
    rw [show (((m + 1 : ℕ) : ℤ) * (N : ℤ)) = ((N * (m + 1) : ℕ) : ℤ) by push_cast; ring, this]
    rw [← hN]; field_simp
  exact_mod_cast h3

/-- the orbit consists of the tight tuples of atoms -/
lemma orb_card {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hN : N = k * n) : (Orb N k n).ncard = (TR N k (fun _ : Fin n => 1)).ncard := by
  have C : Cyc (nu N) (cc N) N (PP N) := cyc
  symm
  refine Set.ncard_congr (fun v _ => List.ofFn v) ?_ ?_ ?_
  · rintro v ⟨⟨h1, h2, h3⟩, h4⟩
    have hB := fun i => (h3 i).comm nu_nu
    have hat : ∀ f ∈ List.ofFn v, Atom (nu N) k f := by
      refine List.forall_mem_ofFn_iff.2 fun i => ?_
      obtain ⟨Ls, a, b, c⟩ := h3 i
      obtain ⟨L, d1, d2, d3⟩ := one_atoms hk a b c
      rw [(tight_wt (k := k) h1 h2 hB i a b).1, h4] at d3
      obtain ⟨f, rfl⟩ := List.length_eq_one_iff.1 (Nat.eq_of_mul_eq_mul_left hk d3)
      rw [← d2, List.prod_singleton]; exact d1 f (by simp)
    refine transitive hk n hn (cc N) N (PP N) hN C _ _ (C.tt_AL hk hn hN) ⟨by simp, hat, h1, ?_⟩
    obtain ⟨R, b, q1, q2, q3⟩ := atoms_RL hk hat
    have q4 := (key q1 (by rw [q2, h1])).2.1
    rw [List.length_ofFn] at q3; omega
  · intro v w _ _ h; exact List.ofFn_injective h
  · intro l hl
    have hA := (C.tt_AL hk hn hN).hur nu_nu hl
    obtain ⟨h1, h2, h3, _⟩ := hA
    subst h1
    refine ⟨l.get, ?_, List.ofFn_get l⟩
    have hat : ∀ i, Atom (nu N) k (l.get i) := fun i => h2 _ (List.get_mem l i)
    have hrep : ∀ f : Perm (Z2 N), Atom (nu N) k f → ∃ Ls, Rep (nu N) f Ls ∧ (∀ e ∈ Ls, Good e) ∧ (∀ e ∈ Ls, k ∣ wt e) ∧ (Ls.map wt).sum = k := by
      rintro f (⟨u, a, b, rfl⟩ | ⟨u, a, b, rfl⟩)
      · exact ⟨[(false, u)], ⟨by simpa [Pts] using b, by simp [FF]⟩, by simp [Good, a, hk], by simp [wt, a], by simp [wt, a]⟩
      · exact ⟨[(true, u)], ⟨by simpa [Pts] using b, by simp [FF, bl]⟩, by simp [Good, a, hk], by simp [wt, a], by simp [wt, a]⟩
    have hc : (List.ofFn l.get).prod = cc N := by rw [List.ofFn_get]; exact h3
    have hle : ∀ i, lT (nu N) (l.get i) ≤ k := by
      intro i; obtain ⟨R, b, x, y⟩ := atom_RL hk (hat i); rw [← y]; exact lT_le x
    have hB : ∀ i, HB (l.get i) := fun i => atom_HB (hat i)
    have hs : ∑ i, lT (nu N) (l.get i) = N := by
      apply le_antisymm
      · refine (sum_le_sum fun i _ => hle i).trans ?_
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]; exact hN.ge
      · obtain ⟨L, b, x, y⟩ := specs (vs := List.ofFn l.get) (List.forall_mem_ofFn_iff.2 hB)
        have := key x (by rw [y, hc])
        rw [List.map_ofFn, List.sum_ofFn] at this
        have h5 : ∑ i, lT (nu N) (l.get i) = ∑ i, (lT (nu N) ∘ l.get) i := rfl
        omega
    refine ⟨⟨hc, hs, fun i => ?_⟩, fun i => ?_⟩
    · obtain ⟨Ls, a, b, c, _⟩ := hrep _ (hat i); exact ⟨Ls, a, b, c⟩
    · obtain ⟨Ls, a, b, _, d⟩ := hrep _ (hat i)
      rw [← (tight_wt (k := k) hc hs hB i a b).1, d, mul_one]

/-- **Conjectures 8.2 and 8.3 of Mühle, Nadeau and Williams**, from the Krattenthaler–Müller theorem:
the Hurwitz orbit of `t` has `k^(n-1) n^n` elements, there are `2 C(nk+n-1, n-1)` type `B` `k`-indivisible noncrossing
partitions, and the number of multichains `x₁ ≤ ⋯ ≤ x_p` of them is `(p+1) C(nkp+n-1, n-1)`. -/
theorem main {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hN : N = k * n) (KM : KrattenthalerMuller N) :
    (Orb N k n).ncard = k ^ (n - 1) * n ^ n ∧
    (Pref N k n).ncard = 2 * (n * k + n - 1).choose (n - 1) ∧
    ∀ p, (Chains N k n p).ncard = (p + 1) * (n * k * p + n - 1).choose (n - 1) := by
  have h3 : ∀ p, (Chains N k n p).ncard = (p + 1) * (n * k * p + n - 1).choose (n - 1) := fun p => by
    rw [chains_card hk hn hN, TT_card hk hn hN KM, mul_comm n k]
  refine ⟨?_, ?_, h3⟩
  · have h1 := TR_card hk hn hN KM (fun _ : Fin n => 1) (by simp)
    have h2 : ∀ M, Rr M 1 = 1 := by
      intro M; have := Nat.factorial_ne_zero M
      simp [Rr, this]
    simp only [h2, prod_const_one, mul_one] at h1
    rw [orb_card hk hn hN]
    have h4 : (TR N k (fun _ : Fin n => 1)).ncard = N ^ (n - 1) * n := by exact_mod_cast h1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [h4]
    have e : ∀ a : ℕ, a = N → a ^ (1 + n - 1) * (1 + n) = k ^ (1 + n - 1) * (1 + n) ^ (1 + n) := by
      rintro a rfl; rw [hN, add_comm 1 n, Nat.add_sub_cancel, mul_pow]; ring
    exact e N rfl
  · have h4 := h3 1
    rw [mul_one] at h4
    rw [← h4]
    refine Set.ncard_congr (fun w _ _ => w) ?_ ?_ ?_
    · intro w hw; exact ⟨fun _ => hw, fun _ _ _ => by unfold leT; rw [inv_mul_cancel, lT_one, add_zero]⟩
    · intro a b _ _ h; exact congrFun h 0
    · intro x hx; exact ⟨x 0, hx.1 0, by funext i; rw [Subsingleton.elim i 0]⟩

end TypeB
end Part13

#print axioms TypeB.main
#print axioms TypeB.transitive
#print axioms TypeB.chains_card
