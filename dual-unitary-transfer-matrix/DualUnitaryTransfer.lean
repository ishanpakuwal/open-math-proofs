import Mathlib
set_option linter.all false

/-!
# Reid–Bertini, "Entanglement barriers in dual-unitary circuits", arXiv:2103.12794, Conjecture 1

`N W a = Tr_odd [ (W†)^{⊗n} (a ⊗ Π) W^{⊗n} ]` is the matrix `𝒩_n` of (B16)–(B18).
* `eigenvalue_bound`, `eigenvalue_card`: for every unitary `W` the largest modulus of an eigenvalue
  of `𝒩_n` is exactly `d`.
* `trace_inequality_false`: the trace inequality (B21) fails for the swap gate for all `n, d ≥ 2`.
* `norm_gt`: the largest singular value of `𝒩_n` exceeds `d` as soon as `𝒩_n(1) ≠ d 1`.
* `M_kron`, `M_eigenvalue_bound`, `M_eigenvalue_card`: `ℳ_n = 𝒩_n ⊗ 𝒩_n^*` (on operators on two
  copies), and the largest modulus of an eigenvalue of `ℳ_n` is exactly `d²`.
-/

open Matrix Finset
open scoped Kronecker ComplexConjugate

namespace DualUnitary

section Defs
variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] {n : ℕ}

/-- `W^{⊗n}`, with the even sites collected in the first factor and the odd sites in the second. -/
def big (n : ℕ) (W : Matrix (X × D) (X × D) ℂ) :
    Matrix ((Fin n → X) × (Fin n → D)) ((Fin n → X) × (Fin n → D)) ℂ :=
  fun u s => ∏ i, W (u.1 i, u.2 i) (s.1 i, s.2 i)

/-- The periodic shift of `n` qudits. -/
def shift (n : ℕ) (D : Type) [Fintype D] [DecidableEq D] : Matrix (Fin n → D) (Fin n → D) ℂ :=
  fun p q => if q = fun i => p (finRotate n i) then 1 else 0

/-- `𝒩_n`, acting on un-vectorised states `a`. -/
def N (W : Matrix (X × D) (X × D) ℂ) (a : Matrix (Fin n → X) (Fin n → X) ℂ) :
    Matrix (Fin n → X) (Fin n → X) ℂ :=
  fun s t => ∑ o, ((big n W)ᴴ * (a ⊗ₖ shift n D) * big n W) (s, o) (t, o)

/-- The quadratic form (B18): `⟨a|𝒩_n|a⟩ = tr[(W†)^{⊗n} (a ⊗ Π) W^{⊗n} (a† ⊗ 1)]`. -/
theorem quadratic_form (W : Matrix (X × D) (X × D) ℂ) (a b : Matrix (Fin n → X) (Fin n → X) ℂ) :
    ((big n W)ᴴ * (a ⊗ₖ shift n D) * big n W * (bᴴ ⊗ₖ (1 : Matrix (Fin n → D) (Fin n → D) ℂ))).trace
      = (N W a * bᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := (big n W)ᴴ * (a ⊗ₖ shift n D) * big n W),
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [N, Finset.sum_mul]

end Defs

section Tower
variable {X K L : Type} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L] {n : ℕ}

/-- Site tensor. -/
def T (V : Matrix (X × K) (X × K) ℂ) (u v s t : X) : Matrix K K ℂ :=
  fun q p => ∑ o, V (v, q) (t, o) * star (V (u, p) (s, o))

/-- The ring sum. -/
def ring' (M : Fin n → Matrix K K ℂ) : ℂ := ∑ p : Fin n → K, ∏ i, M i (p (finRotate n i)) (p i)

/-- The same map as `N`, written as a ring of site tensors. -/
def P (V : Matrix (X × K) (X × K) ℂ) (a : Matrix (Fin n → X) (Fin n → X) ℂ) :
    Matrix (Fin n → X) (Fin n → X) ℂ :=
  fun s t => ∑ u, ∑ v, a u v * ring' fun i => T V (u i) (v i) (s i) (t i)

lemma N_eq_P (W : Matrix (X × K) (X × K) ℂ) (a : Matrix (Fin n → X) (Fin n → X) ℂ) :
    N W a = P W a := by
  ext s t
  have key : ∀ (u v : Fin n → X), ring' (fun i => T W (u i) (v i) (s i) (t i))
      = ∑ o : Fin n → K, ∑ p : Fin n → K,
        star (∏ i, W (u i, p i) (s i, o i)) * ∏ i, W (v i, p (finRotate n i)) (t i, o i) := by
    intro u v
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [T]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.prod_mul_distrib, star_prod, mul_comm]
  simp only [N, P, key]
  have e : ∀ o : Fin n → K, ((big n W)ᴴ * (a ⊗ₖ shift n K) * big n W) (s, o) (t, o)
      = ∑ u : Fin n → X, ∑ v : Fin n → X, ∑ p : Fin n → K, a u v * (star (∏ i, W (u i, p i) (s i, o i))
          * ∏ i, W (v i, p (finRotate n i)) (t i, o i)) := by
    intro o
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, shift, mul_ite, mul_one,
      mul_zero, conjTranspose_apply, big, Finset.sum_mul, ite_mul, zero_mul]
    have : ∀ v : Fin n → X, (∑ q : Fin n → K, ∑ u : Fin n → X, ∑ p : Fin n → K,
        if q = fun i => p (finRotate n i) then
          star (∏ i, W (u i, p i) (s i, o i)) * a u v * ∏ i, W (v i, q i) (t i, o i) else 0)
        = ∑ u : Fin n → X, ∑ p : Fin n → K, a u v * (star (∏ i, W (u i, p i) (s i, o i))
          * ∏ i, W (v i, p (finRotate n i)) (t i, o i)) := by
      intro v
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_ite_eq' Finset.univ (fun i => p (finRotate n i))]
      simp only [Finset.mem_univ, if_true]; ring
    simp only [this]
    rw [Finset.sum_comm]
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]

/-! ### Contractions -/

def IsC {m k : Type} [Fintype m] [Fintype k] (A : Matrix m k ℂ) : Prop :=
  ∀ x : k → ℂ, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ∑ j, ‖x j‖ ^ 2

lemma IsC.mul {A B : Matrix K K ℂ} (hA : IsC A) (hB : IsC B) : IsC (A * B) := by
  intro x; rw [← Matrix.mulVec_mulVec]; exact (hA _).trans (hB x)

lemma IsC.one : IsC (1 : Matrix K K ℂ) := by intro x; simp

lemma IsC.entry {A : Matrix K K ℂ} (hA : IsC A) (i j : K) : ‖A i j‖ ≤ 1 := by
  have h := hA (Pi.single j 1)
  have h1 : ∑ k, ‖(Pi.single j (1:ℂ) : K → ℂ) k‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single j] <;> simp +contextual [Pi.single_apply]
  rw [h1] at h
  have h2 : ‖A i j‖ ^ 2 ≤ 1 := by
    refine le_trans ?_ h
    have := Finset.single_le_sum (f := fun k => ‖(A *ᵥ Pi.single j 1) k‖ ^ 2)
      (fun k _ => by positivity) (Finset.mem_univ i)
    simpa using this
  nlinarith [norm_nonneg (A i j)]

lemma iso_norm {m : Type} [Fintype m] [DecidableEq m] {V : Matrix m m ℂ} (h : Vᴴ * V = 1) (x : m → ℂ) :
    ∑ i, ‖(V *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  have g : ∀ y : m → ℂ, ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) = star y ⬝ᵥ y := by
    intro y; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have : star (V *ᵥ x) ⬝ᵥ (V *ᵥ x) = star x ⬝ᵥ x := by
    rw [star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  exact_mod_cast (g _).trans (this.trans (g _).symm)

/-- Blocks of a unitary are contractions. -/
lemma block {V : Matrix (X × K) (X × K) ℂ} (h : Vᴴ * V = 1) (v t : X) :
    IsC (fun q o => V (v, q) (t, o) : Matrix K K ℂ) := by
  intro x
  have h1 := iso_norm h (fun z => if z.1 = t then x z.2 else 0)
  have h2 : ∑ i : X × K, ‖(if i.1 = t then x i.2 else 0 : ℂ)‖ ^ 2 = ∑ j, ‖x j‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t] <;> simp +contextual
  rw [h2] at h1
  rw [← h1, Fintype.sum_prod_type]
  have h3 : ∀ q, (V *ᵥ fun z => if z.1 = t then x z.2 else 0) (v, q)
      = ((fun q o => V (v, q) (t, o) : Matrix K K ℂ) *ᵥ x) q := by
    intro q
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t] <;> simp +contextual
  have := Finset.single_le_sum (f := fun w => ∑ q, ‖(V *ᵥ fun z => if z.1 = t then x z.2 else 0) (w, q)‖ ^ 2)
      (fun k _ => by positivity) (Finset.mem_univ v)
  simpa only [h3] using this

lemma T_isC {V : Matrix (X × K) (X × K) ℂ} (h : Vᴴ * V = 1) (u v s t : X) : IsC (T V u v s t) := by
  have h' : (Vᴴ)ᴴ * Vᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp h
  let A : Matrix K K ℂ := fun q o => V (v, q) (t, o)
  let B : Matrix K K ℂ := fun o p => Vᴴ (s, o) (u, p)
  have hA : IsC A := block h v t
  have hB : IsC B := block h' s u
  have e : T V u v s t = A * B := rfl
  rw [e]; exact IsC.mul hA hB

/-! ### The ring sum is the trace of a product -/

def chain : (m : ℕ) → (Fin m → Matrix K K ℂ) → Matrix K K ℂ
  | 0, _ => 1
  | m + 1, M => chain m (fun i => M i.succ) * M 0

lemma chain_isC : ∀ (m : ℕ) (M : Fin m → Matrix K K ℂ), (∀ i, IsC (M i)) → IsC (chain m M)
  | 0, _, _ => IsC.one
  | m + 1, M, h => (chain_isC m _ fun i => h i.succ).mul (h 0)

lemma chain_apply : ∀ (m : ℕ) (M : Fin (m + 1) → Matrix K K ℂ) (x y : K),
    chain (m + 1) M y x = ∑ p : Fin m → K, ∏ i, M i ((Fin.snoc p y : Fin (m + 1) → K) i)
      ((Fin.cons x p : Fin (m + 1) → K) i)
  | 0, M, x, y => by simp [chain, Fin.snoc]
  | m + 1, M, x, y => by
    rw [chain, Matrix.mul_apply, ← (Fin.consEquiv (fun _ : Fin (m + 1) => K)).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [chain_apply m, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fin.prod_univ_succ (n := m + 1), mul_comm]
    have e : (Fin.snoc (Fin.cons z p : Fin (m + 1) → K) y : Fin (m + 2) → K)
        = Fin.cons z (Fin.snoc p y : Fin (m + 1) → K) := (Fin.cons_snoc_eq_snoc_cons _ _ _).symm
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, e, Fin.cons_zero, Fin.cons_succ]

lemma ring_eq {m : ℕ} (M : Fin (m + 1) → Matrix K K ℂ) : ring' M = (chain (m + 1) M).trace := by
  rw [ring', ← (Fin.consEquiv (fun _ : Fin (m + 1) => K)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag, chain_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.snoc_eq_cons_rotate]; rfl

lemma ring_bound {m : ℕ} (M : Fin (m + 1) → Matrix K K ℂ) (h : ∀ i, IsC (M i)) :
    ‖ring' M‖ ≤ Fintype.card K := by
  rw [ring_eq, Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _i : K, (1 : ℝ) := Finset.sum_le_sum fun i _ => (chain_isC _ M h).entry i i
    _ = _ := by simp

lemma P_bound {m : ℕ} {V : Matrix (X × K) (X × K) ℂ} (h : Vᴴ * V = 1)
    (a : Matrix (Fin (m + 1) → X) (Fin (m + 1) → X) ℂ) (s t : Fin (m + 1) → X) :
    ‖P V a s t‖ ≤ (∑ u, ∑ v, ‖a u v‖) * Fintype.card K := by
  rw [P, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (ring_bound _ fun i => T_isC h _ _ _ _) (norm_nonneg _)

/-! ### Composition: powers of the map are the same map with a larger odd site -/

def E1 (V' : Matrix (X × L) (X × L) ℂ) : Matrix (X × (K × L)) (X × (K × L)) ℂ :=
  fun x y => if x.2.1 = y.2.1 then V' (x.1, x.2.2) (y.1, y.2.2) else 0
def E2 (V : Matrix (X × K) (X × K) ℂ) : Matrix (X × (K × L)) (X × (K × L)) ℂ :=
  fun x y => if x.2.2 = y.2.2 then V (x.1, x.2.1) (y.1, y.2.1) else 0

lemma E1_unitary {V : Matrix (X × L) (X × L) ℂ} (h : Vᴴ * V = 1) :
    (E1 V : Matrix (X × (K × L)) (X × (K × L)) ℂ)ᴴ * E1 V = 1 := by
  ext ⟨x, k, l⟩ ⟨y, k', l'⟩
  have := congrFun (congrFun h (x, l)) (y, l')
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, E1, Matrix.one_apply,
    Prod.mk.injEq] at this ⊢
  by_cases hk : k = k'
  · subst hk
    have e : ∀ z : X, (∑ j : K, ∑ j' : L, star (if j = k then V (z, j') (x, l) else 0) *
        (if j = k then V (z, j') (y, l') else 0)) = ∑ j' : L, star (V (z, j') (x, l)) * V (z, j') (y, l') := by
      intro z; rw [Finset.sum_eq_single k] <;> simp +contextual
    simp only [e]; simpa using this
  · rw [Finset.sum_eq_zero]
    · simp [hk]
    · intro z _; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
      by_cases h1 : j = k
      · subst h1; simp [hk]
      · simp [h1]

lemma E2_unitary {V : Matrix (X × K) (X × K) ℂ} (h : Vᴴ * V = 1) :
    (E2 V : Matrix (X × (K × L)) (X × (K × L)) ℂ)ᴴ * E2 V = 1 := by
  ext ⟨x, k, l⟩ ⟨y, k', l'⟩
  have := congrFun (congrFun h (x, k)) (y, k')
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, E2, Matrix.one_apply,
    Prod.mk.injEq] at this ⊢
  by_cases hk : l = l'
  · subst hk
    have e : ∀ (z : X) (j : K), (∑ j' : L, star (if j' = l then V (z, j) (x, k) else 0) *
        (if j' = l then V (z, j) (y, k') else 0)) = star (V (z, j) (x, k)) * V (z, j) (y, k') := by
      intro z j; rw [Finset.sum_eq_single l] <;> simp +contextual
    simp only [e]; simpa using this
  · rw [Finset.sum_eq_zero]
    · simp [hk]
    · intro z _; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
      by_cases h1 : j' = l
      · subst h1; simp [hk]
      · simp [h1]

def comp (V : Matrix (X × K) (X × K) ℂ) (V' : Matrix (X × L) (X × L) ℂ) :
    Matrix (X × (K × L)) (X × (K × L)) ℂ := E1 V' * E2 V

lemma comp_apply (V : Matrix (X × K) (X × K) ℂ) (V' : Matrix (X × L) (X × L) ℂ) (x y : X) (q o : K)
    (q' o' : L) : comp V V' (x, (q, q')) (y, (o, o')) = ∑ v, V' (x, q') (v, o') * V (v, q) (y, o) := by
  simp only [comp, Matrix.mul_apply, Fintype.sum_prod_type, E1, E2, ite_mul, zero_mul, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma comp_unitary {V : Matrix (X × K) (X × K) ℂ} {V' : Matrix (X × L) (X × L) ℂ} (h : Vᴴ * V = 1)
    (h' : V'ᴴ * V' = 1) : (comp V V')ᴴ * comp V V' = 1 := by
  rw [comp, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (E1 V'), E1_unitary h',
    Matrix.one_mul, E2_unitary h]

lemma T_comp (V : Matrix (X × K) (X × K) ℂ) (V' : Matrix (X × L) (X × L) ℂ) (u v s t : X) (q p : K)
    (q' p' : L) : T (comp V V') u v s t (q, q') (p, p')
      = ∑ w : X × X, T V' u v w.1 w.2 q' p' * T V w.1 w.2 s t q p := by
  simp only [T, Fintype.sum_prod_type, comp_apply, star_sum, star_mul', Finset.sum_mul_sum]
  -- both sides are sums over o, o', two intermediate indices
  have L1 : ∀ f : K → L → X → X → ℂ, (∑ o, ∑ o', ∑ x, ∑ y, f o o' x y)
      = ∑ y, ∑ x, ∑ o', ∑ o, f o o' x y := by
    intro f
    calc _ = ∑ o', ∑ o, ∑ x, ∑ y, f o o' x y := Finset.sum_comm
      _ = ∑ o', ∑ o, ∑ y, ∑ x, f o o' x y := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ o', ∑ y, ∑ o, ∑ x, f o o' x y := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y, ∑ o', ∑ o, ∑ x, f o o' x y := Finset.sum_comm
      _ = ∑ y, ∑ o', ∑ x, ∑ o, f o o' x y :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  first
  | (rw [L1]
     refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
       Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
     ring)
  | (rw [L1, Finset.sum_comm]
     refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
       Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
     ring)

lemma ring_comp (V : Matrix (X × K) (X × K) ℂ) (V' : Matrix (X × L) (X × L) ℂ) (u v s t : Fin n → X) :
    ring' (fun i => T (comp V V') (u i) (v i) (s i) (t i))
      = ∑ w : Fin n → X, ∑ z : Fin n → X, ring' (fun i => T V' (u i) (v i) (w i) (z i))
          * ring' (fun i => T V (w i) (z i) (s i) (t i)) := by
  simp only [ring']
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => K) (fun _ => L)).symm.sum_comp,
    Fintype.sum_prod_type]
  have e : ∀ (p : Fin n → K) (p' : Fin n → L),
      (∏ i, T (comp V V') (u i) (v i) (s i) (t i) (p (finRotate n i), p' (finRotate n i)) (p i, p' i))
      = ∑ w : Fin n → X, ∑ z : Fin n → X,
        (∏ i, T V' (u i) (v i) (w i) (z i) (p' (finRotate n i)) (p' i))
          * ∏ i, T V (w i) (z i) (s i) (t i) (p (finRotate n i)) (p i) := by
    intro p p'
    simp only [T_comp]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ,
      ← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => X)).symm.sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.prod_mul_distrib]; rfl
  have e' := fun p => fun p' => e p p'
  calc _ = ∑ p : Fin n → K, ∑ p' : Fin n → L, ∑ w : Fin n → X, ∑ z : Fin n → X,
        (∏ i, T V' (u i) (v i) (w i) (z i) (p' (finRotate n i)) (p' i))
          * ∏ i, T V (w i) (z i) (s i) (t i) (p (finRotate n i)) (p i) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => e p p'
    _ = ∑ p : Fin n → K, ∑ w : Fin n → X, ∑ p' : Fin n → L, ∑ z : Fin n → X,
        (∏ i, T V' (u i) (v i) (w i) (z i) (p' (finRotate n i)) (p' i))
          * ∏ i, T V (w i) (z i) (s i) (t i) (p (finRotate n i)) (p i) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ w : Fin n → X, ∑ p : Fin n → K, ∑ p' : Fin n → L, ∑ z : Fin n → X,
        (∏ i, T V' (u i) (v i) (w i) (z i) (p' (finRotate n i)) (p' i))
          * ∏ i, T V (w i) (z i) (s i) (t i) (p (finRotate n i)) (p i) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun w _ => ?_
      calc _ = ∑ p : Fin n → K, ∑ z : Fin n → X, ∑ p' : Fin n → L,
          (∏ i, T V' (u i) (v i) (w i) (z i) (p' (finRotate n i)) (p' i))
          * ∏ i, T V (w i) (z i) (s i) (t i) (p (finRotate n i)) (p i) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ z : Fin n → X, ∑ p : Fin n → K, ∑ p' : Fin n → L,
          (∏ i, T V' (u i) (v i) (w i) (z i) (p' (finRotate n i)) (p' i))
          * ∏ i, T V (w i) (z i) (s i) (t i) (p (finRotate n i)) (p i) := Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm, Finset.sum_mul_sum]

lemma P_comp (V : Matrix (X × K) (X × K) ℂ) (V' : Matrix (X × L) (X × L) ℂ)
    (a : Matrix (Fin n → X) (Fin n → X) ℂ) : P V (P V' a) = P (comp V V') a := by
  ext s t
  have sw : ∀ f : (Fin n → X) → (Fin n → X) → (Fin n → X) → (Fin n → X) → ℂ,
      ∑ w, ∑ z, ∑ u, ∑ v, f w z u v = ∑ u, ∑ v, ∑ w, ∑ z, f w z u v := by
    intro f
    calc _ = ∑ w, ∑ u, ∑ z, ∑ v, f w z u v := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u, ∑ w, ∑ z, ∑ v, f w z u v := Finset.sum_comm
      _ = ∑ u, ∑ w, ∑ v, ∑ z, f w z u v :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [P, ring_comp, Finset.sum_mul, Finset.mul_sum]
  rw [sw]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma tower {W : Matrix (X × K) (X × K) ℂ} (h : Wᴴ * W = 1) (x : ℕ) :
    ∃ (K' : Type) (_ : Fintype K') (_ : DecidableEq K') (V : Matrix (X × K') (X × K') ℂ),
      Vᴴ * V = 1 ∧ Fintype.card K' = Fintype.card K ^ (x + 1) ∧
      ∀ a : Matrix (Fin n → X) (Fin n → X) ℂ, (N W)^[x + 1] a = P V a := by
  induction x with
  | zero => exact ⟨K, inferInstance, inferInstance, W, h, by simp, fun a => by simp [N_eq_P]⟩
  | succ x ih =>
    obtain ⟨K', i1, i2, V, hV, hc, hP⟩ := ih
    refine ⟨K × K', inferInstance, inferInstance, comp W V, comp_unitary h hV, ?_, fun a => ?_⟩
    · rw [Fintype.card_prod, hc]; ring
    · rw [Function.iterate_succ_apply', hP, N_eq_P, P_comp]

/-- The trace is a left eigenvector: `tr 𝒩_n(a) = d tr a`. -/
lemma trace_N {m : ℕ} {W : Matrix (X × K) (X × K) ℂ} (h : Wᴴ * W = 1)
    (a : Matrix (Fin (m + 1) → X) (Fin (m + 1) → X) ℂ) :
    (N W a).trace = Fintype.card K * a.trace := by
  have h' : W * Wᴴ = 1 := mul_eq_one_comm.mp h
  have t1 : ∀ (u v : X) (q p : K), ∑ s, T W u v s s q p = if v = u ∧ q = p then 1 else 0 := by
    intro u v q p
    have := congrFun (congrFun h' (v, q)) (u, p)
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, T, Matrix.one_apply] using this
  have rot : ∀ p : Fin (m + 1) → K, (∀ i, p (finRotate _ i) = p i) ↔ ∃ k, p = fun _ => k := by
    intro p; constructor
    · intro hp
      refine ⟨p 0, funext fun i => ?_⟩
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => rw [← ih, ← hp i.castSucc]; congr 1; simp
    · rintro ⟨k, rfl⟩ i; rfl
  have t2 : ∀ u v : Fin (m + 1) → X, ∑ s : Fin (m + 1) → X, ring' (fun i => T W (u i) (v i) (s i) (s i))
      = if v = u then (Fintype.card K : ℂ) else 0 := by
    intro u v
    simp only [ring']
    rw [Finset.sum_comm]
    have : ∀ p : Fin (m + 1) → K, ∑ s : Fin (m + 1) → X, ∏ i, T W (u i) (v i) (s i) (s i)
        (p (finRotate _ i)) (p i) = if v = u ∧ ∃ k, p = fun _ => k then 1 else 0 := by
      intro p
      have := Finset.prod_univ_sum (fun _ : Fin (m + 1) => (Finset.univ : Finset X))
        (fun i s => T W (u i) (v i) s s (p (finRotate _ i)) (p i))
      rw [Fintype.piFinset_univ] at this
      rw [← this]
      simp only [t1]
      rw [Finset.prod_ite_zero]
      simp only [Finset.prod_const_one, Finset.mem_univ, true_implies, forall_and, rot, funext_iff]
    simp only [this]
    by_cases hv : v = u
    · simp only [hv, true_and, if_true]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have : (Finset.univ.filter fun p : Fin (m + 1) → K => ∃ k, p = fun _ => k)
          = Finset.univ.image (fun k : K => fun _ : Fin (m + 1) => k) := by
        ext p; simp [eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun a b hab => congrFun hab 0), Finset.card_univ]
    · simp [hv]
  rw [N_eq_P, Matrix.trace]
  simp only [Matrix.diag, P]
  rw [Finset.sum_comm]
  have : ∀ u : Fin (m + 1) → X, ∑ s : Fin (m + 1) → X, ∑ v, a u v * ring' (fun i => T W (u i) (v i) (s i) (s i))
      = Fintype.card K * a u u := by
    intro u
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, t2]
    simp [mul_comm]
  simp only [this, ← Finset.mul_sum]; rfl

end Tower

section Main
variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] {m : ℕ}

/-- `𝒩_n` as a linear map. -/
def Nlin (n : ℕ) (W : Matrix (X × D) (X × D) ℂ) :
    Matrix (Fin n → X) (Fin n → X) ℂ →ₗ[ℂ] Matrix (Fin n → X) (Fin n → X) ℂ where
  toFun := N W
  map_add' a b := by
    rw [N_eq_P, N_eq_P, N_eq_P]; ext s t; simp [P, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    rw [N_eq_P, N_eq_P]; ext s t; simp [P, Finset.mul_sum, mul_assoc]

/-- **Every eigenvalue of `𝒩_n` has modulus at most `d`**, for every unitary `W` and every `n ≥ 1`. -/
theorem eigenvalue_bound {W : Matrix (X × D) (X × D) ℂ} (h : Wᴴ * W = 1) (μ : ℂ)
    (hμ : Module.End.HasEigenvalue (Nlin (m + 1) W) μ) : ‖μ‖ ≤ Fintype.card D := by
  obtain ⟨a, ha⟩ := hμ.exists_hasEigenvector
  have hN : N W a = μ • a := ha.apply_eq_smul
  have hs : ∀ (c : ℂ) b, N W (c • b) = c • N W b := (Nlin (m + 1) W).map_smul
  have hit : ∀ x : ℕ, (N W)^[x] a = μ ^ x • a := by
    intro x; induction x with
    | zero => simp
    | succ x ih => rw [Function.iterate_succ_apply', ih, hs, hN, smul_smul, pow_succ]
  obtain ⟨s, t, hst⟩ : ∃ s t, a s t ≠ 0 := by
    by_contra hc; push Not at hc; exact ha.2 (by ext s t; simpa using hc s t)
  set C := ∑ u, ∑ v, ‖a u v‖
  have key : ∀ x : ℕ, ‖μ‖ ^ (x + 1) * ‖a s t‖ ≤ C * (Fintype.card D : ℝ) ^ (x + 1) := by
    intro x
    obtain ⟨K', i1, i2, V, hV, hc, hP⟩ := tower (n := m + 1) h x
    have := P_bound hV a s t
    rw [← hP, hit, hc] at this
    simpa using this
  by_contra hlt
  push Not at hlt
  have h0 : 0 < ‖a s t‖ := norm_pos_iff.mpr hst
  rcases Nat.eq_zero_or_pos (Fintype.card D) with hd | hd
  · have := key 0
    rw [hd] at this hlt
    simp at this hlt
    exact absurd this (not_le.mpr (mul_pos (norm_pos_iff.mpr hlt) h0))
  have hd' : (0 : ℝ) < Fintype.card D := by exact_mod_cast hd
  have h1 : 1 < ‖μ‖ / Fintype.card D := (one_lt_div hd').mpr hlt
  obtain ⟨x, hx⟩ := pow_unbounded_of_one_lt (C / ‖a s t‖) h1
  have h2 : (‖μ‖ / Fintype.card D) ^ x ≤ (‖μ‖ / Fintype.card D) ^ (x + 1) :=
    pow_le_pow_right₀ h1.le (Nat.le_succ x)
  have h3 := hx.trans_le h2
  rw [div_pow, div_lt_div_iff₀ h0 (by positivity)] at h3
  linarith [key x]

/-- **`d` is an eigenvalue of `𝒩_n`.** -/
theorem eigenvalue_card [Nonempty X] {W : Matrix (X × D) (X × D) ℂ} (h : Wᴴ * W = 1) :
    Module.End.HasEigenvalue (Nlin (m + 1) W) (Fintype.card D : ℂ) := by
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def]
  intro hk
  have inj := LinearMap.ker_eq_bot.mp hk
  have surj := LinearMap.injective_iff_surjective.mp inj
  obtain ⟨a, ha⟩ := surj 1
  have h1 := congrArg Matrix.trace ha
  have h2 : ((Nlin (m + 1) W - (Fintype.card D : ℂ) • (1 : Module.End ℂ (Matrix (Fin (m + 1) → X) (Fin (m + 1) → X) ℂ))) a).trace = 0 := by
    have : (Nlin (m + 1) W - (Fintype.card D : ℂ) • (1 : Module.End ℂ (Matrix (Fin (m + 1) → X) (Fin (m + 1) → X) ℂ))) a
        = N W a - (Fintype.card D : ℂ) • a := rfl
    rw [this, trace_sub, trace_N h, trace_smul, smul_eq_mul, sub_self]
  rw [h2, trace_one] at h1
  have : (Fintype.card (Fin (m + 1) → X) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact this h1.symm

/-- Squared Hilbert–Schmidt norm, i.e. the squared norm of the vectorised state. -/
noncomputable def hs {k : Type} [Fintype k] (a : Matrix k k ℂ) : ℝ := ∑ s, ∑ t, ‖a s t‖ ^ 2

/-- **The largest singular value exceeds `d` whenever `𝒩_n(1) ≠ d 1`.** -/
theorem norm_gt {W : Matrix (X × D) (X × D) ℂ} (h : Wᴴ * W = 1)
    (hne : N (n := m + 1) W 1 ≠ (Fintype.card D : ℂ) • 1) :
    ∃ a : Matrix (Fin (m + 1) → X) (Fin (m + 1) → X) ℂ, (Fintype.card D : ℝ) ^ 2 * hs a < hs (N W a) := by
  by_contra hc
  push Not at hc
  have h1 := hc 1
  apply hne
  set d : ℝ := (Fintype.card D : ℝ)
  set B := N (n := m + 1) W 1
  have tr := congrArg Complex.re (trace_N (m := m) h (1 : Matrix (Fin (m + 1) → X) (Fin (m + 1) → X) ℂ))
  have e : ∀ s t, ‖(B - (Fintype.card D : ℂ) • 1) s t‖ ^ 2 = ‖B s t‖ ^ 2
      - 2 * d * (if s = t then (B s t).re else 0) + d ^ 2 * ‖(1 : Matrix (Fin (m + 1) → X) (Fin (m + 1) → X) ℂ) s t‖ ^ 2 := by
    intro s t
    by_cases hst : s = t
    · subst hst
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, if_true, smul_eq_mul, mul_one,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im]
      ring
    · simp [hst]
  have s1 : ∑ s, ∑ t, ‖(B - (Fintype.card D : ℂ) • 1) s t‖ ^ 2 ≤ 0 := by
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have t1 : ∑ s, ∑ t, (if s = t then (B s t).re else 0) = d * hs (1 : Matrix (Fin (m + 1) → X) (Fin (m + 1) → X) ℂ) := by
      have : hs (1 : Matrix (Fin (m + 1) → X) (Fin (m + 1) → X) ℂ) = Fintype.card (Fin (m + 1) → X) := by
        simp only [hs, Matrix.one_apply]
        simp [apply_ite, ite_pow]
      rw [this]
      rw [trace_one] at tr
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum] at tr
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [tr, ← Nat.cast_mul, Complex.natCast_re]; push_cast; rfl
    rw [t1]
    have : hs B ≤ d ^ 2 * hs (1 : Matrix (Fin (m + 1) → X) (Fin (m + 1) → X) ℂ) := h1
    unfold hs at this ⊢
    nlinarith
  ext s t
  have p1 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => Finset.sum_nonneg fun t _ => by positivity)).mp
    (le_antisymm s1 (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => by positivity)) s (Finset.mem_univ s)
  have p2 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => by positivity)).mp p1 t (Finset.mem_univ t)
  have p3 : (B - (Fintype.card D : ℂ) • 1) s t = 0 := by simpa using p2
  exact sub_eq_zero.mp p3

/-- The swap gate. -/
def swap (D : Type) [DecidableEq D] : Matrix (D × D) (D × D) ℂ :=
  fun x y => if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0

lemma swap_unitary : (swap D)ᴴ * swap D = 1 := by
  ext ⟨x, y⟩ ⟨z, w⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, swap, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single y, Finset.sum_eq_single x] <;> simp +contextual [and_comm, eq_comm]

lemma big_swap (n : ℕ) (u s : (Fin n → D) × (Fin n → D)) :
    big n (swap D) u s = if u = (s.2, s.1) then 1 else 0 := by
  simp only [big, swap]
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const_one, Finset.mem_univ, true_implies, forall_and, Prod.ext_iff, funext_iff]

/-- For the swap gate `𝒩_n` has rank one. -/
theorem N_swap (n : ℕ) (a : Matrix (Fin n → D) (Fin n → D) ℂ) :
    N (swap D) a = a.trace • shift n D := by
  ext s t
  simp only [N, Matrix.mul_apply, conjTranspose_apply, big_swap, apply_ite star, star_one, star_zero,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Finset.sum_mul]

lemma shift_trace (m : ℕ) : (shift (m + 1) D).trace = Fintype.card D := by
  have := trace_N (m := m) (W := swap D) swap_unitary 1
  rw [N_swap, trace_smul, smul_eq_mul, mul_comm] at this
  rcases isEmpty_or_nonempty D with hD | hD
  · simp [Matrix.trace]
  · have h0 : (1 : Matrix (Fin (m + 1) → D) (Fin (m + 1) → D) ℂ).trace ≠ 0 := by
      rw [trace_one]; exact_mod_cast Fintype.card_ne_zero
    exact mul_right_cancel₀ h0 this

lemma shift_mul (n : ℕ) : shift n D * (shift n D)ᴴ = 1 := by
  ext p q
  simp only [Matrix.mul_apply, conjTranspose_apply, shift, apply_ite star, star_one, star_zero, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply]
  have : ((fun i => q (finRotate n i)) = fun i => p (finRotate n i)) ↔ p = q := by
    constructor
    · intro h; funext i
      have := congrFun h ((finRotate n).symm i)
      simp only [Equiv.apply_symm_apply] at this
      exact this.symm
    · rintro rfl; rfl
  simp only [this]

/-- The shift of the even sites is an eigenvector: `𝒩_n(Π) = d Π`. -/
theorem N_shift {W : Matrix (X × D) (X × D) ℂ} (h : Wᴴ * W = 1) :
    N W (shift (m + 1) X) = (Fintype.card D : ℂ) • shift (m + 1) X := by
  have rotinj : ∀ {Y : Type} (p q : Fin (m + 1) → Y),
      ((fun i => p (finRotate _ i)) = fun i => q (finRotate _ i)) ↔ p = q := by
    intro Y p q
    constructor
    · intro h; funext i
      have := congrFun h ((finRotate _).symm i)
      simp only [Equiv.apply_symm_apply] at this
      exact this
    · rintro rfl; rfl
  have uni : (big (m + 1) W)ᴴ * big (m + 1) W = 1 := by
    ext ⟨s, o⟩ ⟨t, o'⟩
    have e1 : ∀ x : (Fin (m + 1) → X) × (Fin (m + 1) → D),
        star (big (m + 1) W x (s, o)) * big (m + 1) W x (t, o')
        = ∏ i, (star (W (x.1 i, x.2 i) (s i, o i)) * W (x.1 i, x.2 i) (t i, o' i)) := by
      intro x; simp only [big, star_prod, Finset.prod_mul_distrib]
    simp only [Matrix.mul_apply, conjTranspose_apply, e1]
    rw [← (Equiv.arrowProdEquivProdArrow (Fin (m + 1)) (fun _ => X) (fun _ => D)).sum_comp]
    have := Finset.prod_univ_sum (fun _ : Fin (m + 1) => (Finset.univ : Finset (X × D)))
      (fun i z => star (W z (s i, o i)) * W z (t i, o' i))
    rw [Fintype.piFinset_univ] at this
    refine Eq.trans this.symm ?_
    have e2 : ∀ i, ∑ z, star (W z (s i, o i)) * W z (t i, o' i)
        = if s i = t i ∧ o i = o' i then 1 else 0 := by
      intro i
      have := congrFun (congrFun h (s i, o i)) (t i, o' i)
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    simp only [e2]
    rw [Finset.prod_ite_zero]
    simp only [Finset.prod_const_one, Finset.mem_univ, true_implies, forall_and, Matrix.one_apply,
      Prod.mk.injEq, funext_iff]
  have comm : (shift (m + 1) X ⊗ₖ shift (m + 1) D) * big (m + 1) W
      = big (m + 1) W * (shift (m + 1) X ⊗ₖ shift (m + 1) D) := by
    ext ⟨u, p⟩ ⟨s, o⟩
    have l : ((shift (m + 1) X ⊗ₖ shift (m + 1) D) * big (m + 1) W) (u, p) (s, o)
        = big (m + 1) W (fun i => u (finRotate _ i), fun i => p (finRotate _ i)) (s, o) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, shift, mul_ite, ite_mul,
        mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hs : ∀ {Y : Type} (z : Fin (m + 1) → Y), ∃ z' : Fin (m + 1) → Y, z = fun i => z' (finRotate _ i) :=
      fun z => ⟨fun i => z ((finRotate _).symm i), by funext i; simp only [Equiv.symm_apply_apply]⟩
    obtain ⟨s', rfl⟩ := hs s
    obtain ⟨o', rfl⟩ := hs o
    rw [l]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, shift, rotinj]
    simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, big]
    exact Equiv.prod_comp (finRotate (m + 1)) (fun i => W (u i, p i) (s' i, o' i))
  ext s t
  simp only [N]
  rw [Matrix.mul_assoc, comm, ← Matrix.mul_assoc, uni, Matrix.one_mul]
  simp only [kroneckerMap_apply, ← Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm]
  congr 1
  have := shift_trace (D := D) m
  simpa only [Matrix.trace, Matrix.diag] using this

/-- **The trace inequality (B21) is false**: for the swap gate and `a = 1 + Π` it fails for all
`n ≥ 2` and `d ≥ 2`. -/
theorem trace_inequality_false (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ∃ (W : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (a : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ),
      Wᴴ * W = 1 ∧ (a * aᴴ).trace.re * d <
        ‖((big n W)ᴴ * (a ⊗ₖ shift n (Fin d)) * big n W
          * (aᴴ ⊗ₖ (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ))).trace‖ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨swap (Fin d), 1 + shift (m + 1) (Fin d), swap_unitary, ?_⟩
  have t1 : (shift (m + 1) (Fin d)).trace = (d : ℂ) := by rw [shift_trace]; simp
  have t2 : ((shift (m + 1) (Fin d))ᴴ).trace = (d : ℂ) := by rw [trace_conjTranspose, t1]; simp
  have t0 : (1 : Matrix (Fin (m + 1) → Fin d) (Fin (m + 1) → Fin d) ℂ).trace = (d : ℂ) ^ (m + 1) := by
    rw [trace_one]; simp
  rw [quadratic_form, N_swap, Matrix.smul_mul, trace_smul, conjTranspose_add, conjTranspose_one,
    Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, shift_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, trace_add, t0, t1, t2, smul_eq_mul]
  have r1 : ((d : ℂ) ^ (m + 1) + d) * (d + (d : ℂ) ^ (m + 1)) = (((d : ℝ) ^ (m + 1) + d) ^ 2 : ℝ) := by
    push_cast; ring
  have r2 : ((d : ℂ) ^ (m + 1) + d + (d + (d : ℂ) ^ (m + 1))) = ((2 * ((d : ℝ) ^ (m + 1) + d)) : ℝ) := by
    push_cast; ring
  rw [r1, r2, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have : (d : ℝ) < (d : ℝ) ^ (m + 1) := by
    calc (d : ℝ) = (d : ℝ) ^ 1 := (pow_one _).symm
      _ < _ := pow_lt_pow_right₀ hd1 (by omega)
  have hp : 0 < (d : ℝ) ^ (m + 1) + d := by positivity
  nlinarith

end Main
end DualUnitary

namespace DualUnitary

section Doubled
variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] {m : ℕ}

/-- Matrix elements of the `x`-th power of `𝒩_n`: `Kx W x s t u v = (𝒩_n^x (|u⟩⟨v|))_{s t}`. -/
def Kx (W : Matrix (X × D) (X × D) ℂ) (x : ℕ) (s t u v : Fin (m + 1) → X) : ℂ :=
  ((N W)^[x] (single u v 1)) s t

lemma iter_lin (W : Matrix (X × D) (X × D) ℂ) (x : ℕ) (a : Matrix (Fin (m + 1) → X) (Fin (m + 1) → X) ℂ) :
    (N W)^[x] a = ((Nlin (m + 1) W) ^ x) a := by
  rw [Module.End.pow_apply]; rfl

/-- `𝒩_n^x` in matrix elements. -/
lemma iter_expand (W : Matrix (X × D) (X × D) ℂ) (x : ℕ) (a : Matrix (Fin (m + 1) → X) (Fin (m + 1) → X) ℂ)
    (s t : Fin (m + 1) → X) :
    (N W)^[x] a s t = ∑ u, ∑ v, a u v * Kx W x s t u v := by
  conv_lhs => rw [iter_lin, matrix_eq_sum_single a]
  simp only [map_sum, Matrix.sum_apply]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have : single u v (a u v) = a u v • single u v (1 : ℂ) := by rw [smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, Matrix.smul_apply, smul_eq_mul, Kx, iter_lin]

lemma Kx_succ (W : Matrix (X × D) (X × D) ℂ) (x : ℕ) (s t u v : Fin (m + 1) → X) :
    Kx W (x + 1) s t u v = ∑ p, ∑ q, Kx W x p q u v * Kx W 1 s t p q := by
  rw [Kx, Function.iterate_succ_apply']
  have := iter_expand W 1 ((N W)^[x] (single u v 1)) s t
  simpa [Kx] using this

lemma Kx_bound {W : Matrix (X × D) (X × D) ℂ} (h : Wᴴ * W = 1) (x : ℕ) (s t u v : Fin (m + 1) → X) :
    ‖Kx W x s t u v‖ ≤ (Fintype.card D : ℝ) ^ x := by
  rcases x with _ | x
  · simp only [Kx, Function.iterate_zero, id, single_apply, pow_zero]; split_ifs <;> simp
  · obtain ⟨K', i1, i2, V, hV, hc, hP⟩ := tower (n := m + 1) h x
    have := P_bound hV (single u v 1) s t
    rw [← hP, hc] at this
    have e : ∑ u', ∑ v', ‖(single u v (1 : ℂ)) u' v'‖ = 1 := by
      simp only [single_apply]
      rw [sum_eq_single u (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      rw [sum_eq_single v (fun b _ hb => by simp [Ne.symm hb]) (by simp)]; simp
    rw [e, one_mul] at this
    simpa [Kx] using this

/-- **`ℳ_n = 𝒩_n ⊗ 𝒩_n^*`**, acting on operators `b` on two copies of the `n` sites
(entries `b ((s, s'), (t, t'))`). -/
def M (W : Matrix (X × D) (X × D) ℂ)
    (b : Matrix ((Fin (m + 1) → X) × (Fin (m + 1) → X)) ((Fin (m + 1) → X) × (Fin (m + 1) → X)) ℂ) :
    Matrix ((Fin (m + 1) → X) × (Fin (m + 1) → X)) ((Fin (m + 1) → X) × (Fin (m + 1) → X)) ℂ :=
  fun st st' => ∑ u, ∑ u', ∑ v, ∑ v', b (u, u') (v, v') * (Kx W 1 st.1 st'.1 u v * star (Kx W 1 st.2 st'.2 u' v'))

/-- `ℳ_n (a ⊗ a'^*) = 𝒩_n(a) ⊗ 𝒩_n(a')^*`: `ℳ_n` is the tensor product of `𝒩_n` and its complex conjugate. -/
theorem M_kron (W : Matrix (X × D) (X × D) ℂ) (a a' : Matrix (Fin (m + 1) → X) (Fin (m + 1) → X) ℂ) :
    M W (a ⊗ₖ a'.map star) = N W a ⊗ₖ (N W a').map star := by
  ext ⟨s, s'⟩ ⟨t, t'⟩
  have e1 := iter_expand W 1 a s t
  have e2 := iter_expand W 1 a' s' t'
  simp only [Function.iterate_one] at e1 e2
  simp only [M, kroneckerMap_apply, map_apply, e1, e2, star_sum, star_mul', sum_mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun u' _ => sum_congr rfl fun v _ =>
    sum_congr rfl fun v' _ => by ring


abbrev S2 (X : Type) (m : ℕ) := (Fin (m + 1) → X) × (Fin (m + 1) → X)

/-- Vectorisation of an operator on two copies. -/
def vec (b : Matrix (S2 X m) (S2 X m) ℂ) : S2 X m × S2 X m → ℂ := fun i => b (i.1.1, i.2.1) (i.1.2, i.2.2)

/-- The matrix of `𝒩_n^x`. -/
def Km (W : Matrix (X × D) (X × D) ℂ) (x : ℕ) : Matrix (S2 X m) (S2 X m) ℂ :=
  Matrix.of fun st uv => Kx W x st.1 st.2 uv.1 uv.2

lemma Km_pow (W : Matrix (X × D) (X × D) ℂ) (x : ℕ) : (Km (m := m) W 1) ^ x = Km W x := by
  induction x with
  | zero =>
    ext ⟨s, t⟩ ⟨u, v⟩; rw [pow_zero, Matrix.one_apply]
    simp only [Km, Kx, of_apply, Function.iterate_zero, id, single_apply, Prod.mk.injEq]
    by_cases h1 : s = u <;> by_cases h2 : t = v <;> simp [h1, h2, eq_comm]
  | succ x ih =>
    rw [pow_succ', ih]; ext st uv
    rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp only [Km, of_apply]; rw [Kx_succ W x]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => mul_comm _ _

lemma M_vec (W : Matrix (X × D) (X × D) ℂ) (b : Matrix (S2 X m) (S2 X m) ℂ) :
    vec (M W b) = (Km W 1 ⊗ₖ (Km W 1).map star) *ᵥ vec b := by
  funext ⟨⟨s, t⟩, ⟨s', t'⟩⟩
  simp only [vec, M, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, map_apply, Km, of_apply]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u' _ => sum_congr rfl fun v' _ => by ring

lemma kron_pow {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (x : ℕ) : (A ⊗ₖ B) ^ x = (A ^ x) ⊗ₖ (B ^ x) := by
  induction x with
  | zero => simp [one_kronecker_one]
  | succ x ih => rw [pow_succ, ih, ← mul_kronecker_mul, pow_succ, pow_succ]

lemma map_star_pow {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (x : ℕ) :
    (A.map star) ^ x = (A ^ x).map star := by
  induction x with
  | zero => ext i j; by_cases h : i = j <;> simp [one_apply, h]
  | succ x ih =>
    rw [pow_succ, ih, pow_succ]; ext i j; simp [Matrix.mul_apply, star_sum]

lemma M_iter_vec (W : Matrix (X × D) (X × D) ℂ) (x : ℕ) (b : Matrix (S2 X m) (S2 X m) ℂ) :
    vec ((M W)^[x] b) = (Km W x ⊗ₖ (Km W x).map star) *ᵥ vec b := by
  rw [← Km_pow, ← map_star_pow, ← kron_pow]
  induction x with
  | zero => simp
  | succ x ih => rw [Function.iterate_succ_apply', M_vec, ih, mulVec_mulVec, ← pow_succ']

/-- `ℳ_n` as a linear map. -/
def Mlin (W : Matrix (X × D) (X × D) ℂ) : Module.End ℂ (Matrix (S2 X m) (S2 X m) ℂ) where
  toFun := M W
  map_add' a b := by ext i j; simp only [M, Matrix.add_apply, add_mul, sum_add_distrib]
  map_smul' c a := by ext i j; simp only [M, Matrix.smul_apply, smul_eq_mul, mul_sum, mul_assoc, RingHom.id_apply]

/-- **Every eigenvalue of `ℳ_n = 𝒩_n ⊗ 𝒩_n^*` has modulus at most `d²`.** -/
theorem M_eigenvalue_bound {W : Matrix (X × D) (X × D) ℂ} (h : Wᴴ * W = 1) (μ : ℂ)
    (hμ : Module.End.HasEigenvalue (Mlin (m := m) W) μ) : ‖μ‖ ≤ (Fintype.card D : ℝ) ^ 2 := by
  obtain ⟨b, hb⟩ := hμ.exists_hasEigenvector
  have hM : M W b = μ • b := hb.apply_eq_smul
  have hs : ∀ (c : ℂ) b', M W (c • b') = c • M W b' := (Mlin (m := m) W).map_smul
  have hit : ∀ x : ℕ, (M W)^[x] b = μ ^ x • b := by
    intro x; induction x with
    | zero => simp
    | succ x ih => rw [Function.iterate_succ_apply', ih, hs, hM, smul_smul, pow_succ]
  obtain ⟨i, hi⟩ : ∃ i, vec b i ≠ 0 := by
    by_contra hc; push Not at hc
    exact hb.2 (by ext ⟨s, s'⟩ ⟨t, t'⟩; simpa [vec] using hc ((s, t), (s', t')))
  set C := ∑ j, ‖vec b j‖
  set d : ℝ := (Fintype.card D : ℝ)
  have key : ∀ x : ℕ, ‖μ‖ ^ x * ‖vec b i‖ ≤ C * (d ^ 2) ^ x := by
    intro x
    have e := congrFun (M_iter_vec W x b) i
    rw [hit] at e
    have : vec (μ ^ x • b) i = μ ^ x * vec b i := rfl
    rw [this] at e
    rw [← norm_pow, ← norm_mul, e, mulVec, dotProduct, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simp only [kroneckerMap_apply, map_apply, Km, of_apply, norm_mul, norm_star]
    rw [← pow_mul, mul_comm 2 x, pow_mul, sq]
    exact mul_le_mul (Kx_bound h _ _ _ _ _) (Kx_bound h _ _ _ _ _) (norm_nonneg _) (by positivity)
  by_contra hlt
  push Not at hlt
  have h0 : 0 < ‖vec b i‖ := norm_pos_iff.mpr hi
  rcases (show (0:ℝ) ≤ d ^ 2 by positivity).eq_or_lt with hd0 | hd2
  · have := key 1
    rw [← hd0] at this hlt
    simp at this
    nlinarith [mul_pos hlt h0]
  have h1 : 1 < ‖μ‖ / d ^ 2 := (one_lt_div hd2).mpr hlt
  obtain ⟨x, hx⟩ := pow_unbounded_of_one_lt (C / ‖vec b i‖) h1
  rw [div_pow, div_lt_div_iff₀ h0 (by positivity)] at hx
  linarith [key x]

/-- **`d²` is an eigenvalue of `ℳ_n`**, with eigenvector `a ⊗ a^*` for an eigenvector `a` of `𝒩_n`. -/
theorem M_eigenvalue_card [Nonempty X] {W : Matrix (X × D) (X × D) ℂ} (h : Wᴴ * W = 1) :
    Module.End.HasEigenvalue (Mlin (m := m) W) ((Fintype.card D : ℂ) ^ 2) := by
  obtain ⟨a, ha⟩ := (eigenvalue_card (m := m) h).exists_hasEigenvector
  have hN : N W a = (Fintype.card D : ℂ) • a := ha.apply_eq_smul
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := a ⊗ₖ a.map star)
  refine ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    change M W _ = _
    rw [M_kron, hN]
    ext i j
    simp [kroneckerMap_apply, map_apply, Matrix.smul_apply, star_mul', sq]
    ring
  · obtain ⟨s, t, hst⟩ : ∃ s t, a s t ≠ 0 := by
      by_contra hc; push Not at hc; exact ha.2 (by ext s t; simpa using hc s t)
    intro h0
    have := congrFun (congrFun h0 (s, s)) (t, t)
    simp [kroneckerMap_apply, map_apply] at this
    exact hst this

end Doubled
end DualUnitary

#print axioms DualUnitary.eigenvalue_bound
#print axioms DualUnitary.eigenvalue_card
#print axioms DualUnitary.N_shift
#print axioms DualUnitary.norm_gt
#print axioms DualUnitary.trace_inequality_false
#print axioms DualUnitary.M_kron
#print axioms DualUnitary.M_eigenvalue_bound
#print axioms DualUnitary.M_eigenvalue_card
