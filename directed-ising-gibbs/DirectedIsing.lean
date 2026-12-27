import Mathlib
open Finset

namespace DirectedIsing

/-! ### Spins, flips and differences -/

/-- The value of a spin. -/
def val (s : ℤˣ) : ℝ := ((s : ℤ) : ℝ)
@[simp] lemma val_neg (s : ℤˣ) : val (-s) = - val s := by simp [val]
@[simp] lemma val_one : val 1 = 1 := by simp [val]

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Flip the spin at site `x`. -/
def flip (x : G) (σ : G → ℤˣ) : G → ℤˣ := Function.update σ x (-σ x)

omit [AddCommGroup G] [Fintype G] in
@[simp] lemma flip_same (x : G) (σ : G → ℤˣ) : flip x σ x = -σ x := by simp [flip]
omit [AddCommGroup G] [Fintype G] in
lemma flip_ne {x y : G} (h : y ≠ x) (σ : G → ℤˣ) : flip x σ y = σ y := by simp [flip, h]
omit [AddCommGroup G] [Fintype G] in
@[simp] lemma flip_flip (x : G) (σ : G → ℤˣ) : flip x (flip x σ) = σ := by
  ext y; by_cases h : y = x
  · subst h; simp
  · simp [flip_ne h]
omit [AddCommGroup G] [Fintype G] in
lemma flip_comm (x y : G) (σ : G → ℤˣ) : flip x (flip y σ) = flip y (flip x σ) := by
  by_cases hxy : x = y
  · subst hxy; rfl
  ext z
  by_cases h : z = x
  · subst h; simp [flip_ne hxy]
  · by_cases h' : z = y
    · subst h'; simp [flip_ne h]
    · simp [flip_ne h, flip_ne h']

/-- Difference under a flip. -/
def D (x : G) (f : (G → ℤˣ) → ℝ) : (G → ℤˣ) → ℝ := fun σ => f σ - f (flip x σ)

omit [AddCommGroup G] [Fintype G] in
lemma D_comm (x y : G) (f : (G → ℤˣ) → ℝ) : D x (D y f) = D y (D x f) := by
  ext σ; simp only [D, flip_comm x y]; ring
omit [AddCommGroup G] [Fintype G] in
@[simp] lemma D_zero (x : G) : D x (fun _ => (0:ℝ)) = fun _ => 0 := by ext; simp [D]
omit [AddCommGroup G] [Fintype G] in
lemma D_eq_zero {x : G} {f : (G → ℤˣ) → ℝ} (h : ∀ σ, f (flip x σ) = f σ) :
    D x f = fun _ => 0 := by ext σ; simp [D, h]

/-- Iterated difference. -/
def DD (l : List G) (f : (G → ℤˣ) → ℝ) : (G → ℤˣ) → ℝ := l.foldr D f

omit [AddCommGroup G] [Fintype G] in
lemma DD_zero (l : List G) : DD l (fun _ => (0:ℝ)) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [DD, List.foldr_cons] at ih ⊢; rw [ih]; simp
omit [AddCommGroup G] [Fintype G] in
lemma DD_D (l : List G) (x : G) (f : (G → ℤˣ) → ℝ) : DD l (D x f) = D x (DD l f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [DD, List.foldr_cons] at ih ⊢; rw [ih, D_comm]
omit [AddCommGroup G] [Fintype G] in
lemma DD_eq_zero {l : List G} {x : G} (hx : x ∈ l) {f : (G → ℤˣ) → ℝ}
    (h : ∀ σ, f (flip x σ) = f σ) : DD l f = fun _ => 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · change D x (DD l f) = _
      rw [← DD_D, D_eq_zero h, DD_zero]
    · change D a (DD l f) = _
      rw [ih hx]; simp
omit [AddCommGroup G] [Fintype G] in
lemma DD_sum {ι : Type*} (s : Finset ι) (l : List G) (f : ι → (G → ℤˣ) → ℝ) :
    DD l (fun σ => ∑ i ∈ s, f i σ) = fun σ => ∑ i ∈ s, DD l (f i) σ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change D a (DD l _) = _
    rw [ih]; ext σ; simp only [D, ← Finset.sum_sub_distrib]; rfl

/-! ### The model -/

/-- One bond factor of the balance equation. -/
noncomputable def E (K : ℝ) (a b : ℤˣ) : ℝ := Real.exp (-2 * K * val a * val b)
lemma E_pos (K : ℝ) (a b : ℤˣ) : 0 < E K a b := Real.exp_pos _
lemma E_neg_neg (K : ℝ) (a b : ℤˣ) : E K (-a) (-b) = E K a b := by simp [E]
lemma E_mul (K : ℝ) (a b : ℤˣ) : E K a b * E K (-a) b = 1 := by
  rw [E, E, ← Real.exp_add]; simp
lemma E_sub_ne {K : ℝ} (hK : K ≠ 0) (a b : ℤˣ) : E K a b - E K a (-b) ≠ 0 := by
  intro h
  have h := Real.exp_injective (sub_eq_zero.1 h)
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp at h <;> exact hK (by linarith)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Boltzmann weight of the Ising model with bonds `i, i + s v`, `v ∈ I`. -/
noncomputable def gibbs (K : ℝ) (s : I → G) (σ : G → ℤˣ) : ℝ :=
  Real.exp (K * ∑ i, ∑ v, val (σ i) * val (σ (i + s v)))

/-- The Gibbs measure is stationary for the directed dynamics in which the spin at `i` flips with
rate `w (σ i) (σ (i + s v))_v`: the master equation at stationarity. -/
def Stationary (K : ℝ) (s : I → G) (w : ℤˣ → (I → ℤˣ) → ℝ) : Prop :=
  ∀ σ : G → ℤˣ, ∑ i, (w (flip i σ i) (fun v => flip i σ (i + s v)) * gibbs K s (flip i σ)
    - w (σ i) (fun v => σ (i + s v)) * gibbs K s σ) = 0

omit [DecidableEq I] in
lemma gibbs_flip (K : ℝ) {s : I → G} (hs : ∀ v, s v ≠ 0) (i : G) (σ : G → ℤˣ) :
    gibbs K s (flip i σ) =
      gibbs K s σ * ((∏ v, E K (σ i) (σ (i + s v))) * ∏ v, E K (σ i) (σ (i - s v))) := by
  have key : ∀ v, ∑ j, val (flip i σ j) * val (flip i σ (j + s v)) =
      ∑ j, val (σ j) * val (σ (j + s v))
        + (-2 * val (σ i) * val (σ (i + s v)) + -2 * val (σ i) * val (σ (i - s v))) := by
    intro v
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    have hne : i ≠ i - s v := fun h => hs v (by simpa using h.symm)
    rw [← Finset.sum_subset (Finset.subset_univ {i, i - s v}), Finset.sum_pair hne]
    · have h1 : i + s v ≠ i := fun h => hs v (by simpa using h)
      rw [flip_same, flip_ne h1, sub_add_cancel, flip_same, flip_ne hne.symm]
      simp only [val_neg]; ring
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h2 : j + s v ≠ i := fun h => hj.2 (eq_sub_of_add_eq h)
      rw [flip_ne hj.1, flip_ne h2]; ring
  unfold gibbs E
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Finset.sum_comm, Finset.sum_congr rfl fun v _ => key v, Finset.sum_add_distrib,
    Finset.sum_comm, mul_add, ← Finset.sum_add_distrib, Finset.mul_sum (s := univ) (a := K)
      (f := fun v => -2 * val (σ i) * val (σ (i + s v)) + -2 * val (σ i) * val (σ (i - s v)))]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by ring

/-- `a(s,τ) = w(-s,τ) ∏ E(s,τ_v)`. -/
noncomputable def aa (K : ℝ) (w : ℤˣ → (I → ℤˣ) → ℝ) (t : ℤˣ) (τ : I → ℤˣ) : ℝ :=
  w (-t) τ * ∏ v, E K t (τ v)

omit [DecidableEq I] in
lemma balance {K : ℝ} {s : I → G} (hs : ∀ v, s v ≠ 0) {w : ℤˣ → (I → ℤˣ) → ℝ}
    (h : Stationary K s w) (σ : G → ℤˣ) :
    ∑ i, (aa K w (σ i) (fun v => σ (i + s v)) * ∏ v, E K (σ i) (σ (i - s v))
      - w (σ i) (fun v => σ (i + s v))) = 0 := by
  have h1 := h σ
  have hg : gibbs K s σ ≠ 0 := (Real.exp_pos _).ne'
  refine (mul_eq_zero.1 (?_ : gibbs K s σ * _ = 0)).resolve_left hg
  rw [Finset.mul_sum, ← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun v => flip i σ (i + s v)) = fun v => σ (i + s v) := by
    ext v; rw [flip_ne fun h => hs v (by simpa using h)]
  rw [e, flip_same, gibbs_flip K hs, aa]; ring

/-! ### Step 1: the rates are exponential -/

omit [DecidableEq I] in
lemma step1 {K : ℝ} (hK : K ≠ 0) {s : I → G} (hs : ∀ v, s v ≠ 0) (hinj : Function.Injective s)
    (hopp : ∀ v u, s v ≠ -s u)
    {w : ℤˣ → (I → ℤˣ) → ℝ} (h : Stationary K s w) (b : I)
    (star : ∀ c : G, c ≠ 0 → ∃ x ∈ [-s b, s b], x ≠ c ∧ (∀ v, x ≠ c + s v) ∧ ∀ v, x ≠ c - s v)
    (σ : G → ℤˣ) :
    aa K w (σ 0) (fun v => σ (s v)) = aa K w (σ 0) (fun v => flip (s b) σ (s v)) := by
  classical
  have hb := balance hs h
  set F : G → (G → ℤˣ) → ℝ := fun i σ =>
    aa K w (σ i) (fun v => σ (i + s v)) * ∏ v, E K (σ i) (σ (i - s v))
      - w (σ i) (fun v => σ (i + s v)) with hF
  have h0 : (fun σ => ∑ i, F i σ) = fun _ => 0 := funext hb
  have h1 := DD_sum univ [-s b, s b] F
  rw [h0, DD_zero] at h1
  have h2 : DD [-s b, s b] (F 0) σ = 0 := by
    have := congrFun h1 σ
    rw [Finset.sum_eq_single 0] at this
    · exact this.symm
    · intro c _ hc
      obtain ⟨x, hx, n1, n2, n3⟩ := star c hc
      rw [DD_eq_zero hx]
      intro ρ
      simp only [hF]
      rw [flip_ne n1.symm]
      simp only [flip_ne (n2 _).symm, flip_ne (n3 _).symm]
    · simp
  have e0 : ∀ ρ : G → ℤˣ, F 0 ρ = aa K w (ρ 0) (fun v => ρ (s v)) * ∏ v, E K (ρ 0) (ρ (-s v))
      - w (ρ 0) (fun v => ρ (s v)) := by intro ρ; simp [hF]
  simp only [DD, List.foldr_cons, List.foldr_nil, D] at h2
  have f0 : ∀ (x : G) (_ : x = s b ∨ x = -s b) (ρ : G → ℤˣ), flip x ρ 0 = ρ 0 := by
    intro x hx ρ
    refine flip_ne ?_ ρ
    rcases hx with rfl | rfl
    · exact (hs b).symm
    · exact fun h => hs b (by simpa using h.symm)
  have fp : ∀ (ρ : G → ℤˣ) v, flip (-s b) ρ (s v) = ρ (s v) := fun ρ v => flip_ne (hopp v b) ρ
  have fm : ∀ (ρ : G → ℤˣ) v, flip (s b) ρ (-s v) = ρ (-s v) := fun ρ v =>
    flip_ne (fun h => hopp b v h.symm) ρ
  have fq : ∀ v, flip (s b) (flip (-s b) σ) (s v) = flip (s b) σ (s v) := fun v => by
    rw [flip_comm, fp]
  simp only [e0, f0 _ (Or.inl rfl), f0 _ (Or.inr rfl), fq, fp, fm] at h2
  have hprod : ∏ v, E K (σ 0) (flip (-s b) σ (-s v))
      = E K (σ 0) (-σ (-s b)) * ∏ v ∈ univ.erase b, E K (σ 0) (σ (-s v)) := by
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ b), flip_same]
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [flip_ne]
    exact fun h => (Finset.ne_of_mem_erase hv) (hinj (neg_injective h))
  have hprod0 : ∏ v, E K (σ 0) (σ (-s v))
      = E K (σ 0) (σ (-s b)) * ∏ v ∈ univ.erase b, E K (σ 0) (σ (-s v)) :=
    (Finset.mul_prod_erase univ _ (Finset.mem_univ b)).symm
  rw [hprod, hprod0] at h2
  have hR : (∏ v ∈ univ.erase b, E K (σ 0) (σ (-s v))) ≠ 0 :=
    (Finset.prod_pos fun v _ => E_pos _ _ _).ne'
  have h3 : (aa K w (σ 0) (fun v => σ (s v)) - aa K w (σ 0) (fun v => flip (s b) σ (s v)))
      * ((E K (σ 0) (σ (-s b)) - E K (σ 0) (-σ (-s b)))
        * ∏ v ∈ univ.erase b, E K (σ 0) (σ (-s v))) = 0 := by linear_combination h2
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (mul_ne_zero (E_sub_ne hK _ _) hR))

omit [Fintype G] [DecidableEq G] in
/-- After step 1 the rate is `w(s,τ) = p(-s) ∏ E(s,τ_v)`. -/
lemma exponential {K : ℝ} {s : I → G} (hs : ∀ v, s v ≠ 0) (hinj : Function.Injective s)
    {w : ℤˣ → (I → ℤˣ) → ℝ} [DecidableEq G]
    (h1 : ∀ (b : I) (σ : G → ℤˣ),
      aa K w (σ 0) (fun v => σ (s v)) = aa K w (σ 0) (fun v => flip (s b) σ (s v))) :
    ∃ p : ℤˣ → ℝ, ∀ t τ, w t τ = p (-t) * ∏ v, E K t (τ v) := by
  classical
  have h2 : ∀ t (b : I) (τ : I → ℤˣ), aa K w t τ = aa K w t (Function.update τ b (-τ b)) := by
    intro t b τ
    let σ : G → ℤˣ := fun x => if h : ∃ v, s v = x then τ h.choose else t
    have e0 : σ 0 = t := dite_eq_right fun ⟨v, hv⟩ => hs v hv
    have e1 : ∀ v, σ (s v) = τ v := by
      intro v
      have hx : ∃ u, s u = s v := ⟨v, rfl⟩
      simp only [σ, hx, dite_true]
      exact congrArg τ (hinj hx.choose_spec)
    have := h1 b σ
    rw [e0] at this
    simp only [e1] at this
    rw [this]
    congr 1
    ext v
    by_cases hv : v = b
    · subst hv; simp [e1]
    · rw [flip_ne (fun h => hv (hinj h)), Function.update_of_ne hv, e1]
  have h3 : ∀ t (S : Finset I) (τ τ' : I → ℤˣ), (∀ v ∉ S, τ v = τ' v) → aa K w t τ = aa K w t τ' := by
    intro t S
    induction S using Finset.induction_on with
    | empty => intro τ τ' h; congr 1; ext v; rw [h v (by simp)]
    | insert b S _ ih =>
      intro τ τ' h
      by_cases hb : τ b = τ' b
      · refine ih τ τ' fun v hv => ?_
        by_cases e : v = b
        · rw [e, hb]
        · exact h v (by simp [e, hv])
      · rw [h2 t b τ]
        refine ih _ τ' fun v hv => ?_
        by_cases e : v = b
        · subst e
          rw [Function.update_self]
          rcases Int.units_eq_one_or (τ v) with a | a <;>
            rcases Int.units_eq_one_or (τ' v) with c | c <;> simp_all
        · rw [Function.update_of_ne e]; exact h v (by simp [e, hv])
  refine ⟨fun t => aa K w t 1, fun t τ => ?_⟩
  change w t τ = aa K w (-t) 1 * _
  rw [h3 (-t) univ 1 τ (by simp), aa, neg_neg, mul_assoc, ← Finset.prod_mul_distrib]
  have : ∀ v, E K (-t) (τ v) * E K t (τ v) = 1 := fun v => by rw [mul_comm, E_mul]
  simp [this]

/-! ### Step 2: exponential rates fail -/

omit [AddCommGroup G] [Fintype G] in
lemma prod_DD (K : ℝ) (z : G) {r : I → G} (hr : Function.Injective r) (hz : ∀ v, r v ≠ z)
    {l : List I} (hl : l.Nodup) (σ : G → ℤˣ) :
    DD (l.map r) (fun σ => ∏ v, E K (σ z) (σ (r v))) σ =
      ∏ v, if v ∈ l then E K (σ z) (σ (r v)) - E K (σ z) (-σ (r v)) else E K (σ z) (σ (r v)) := by
  induction l generalizing σ with
  | nil => simp [DD]
  | cons a l ih =>
    have hal : a ∉ l := (List.nodup_cons.1 hl).1
    change D (r a) (DD (l.map r) _) σ = _
    rw [D, ih (List.nodup_cons.1 hl).2, ih (List.nodup_cons.1 hl).2,
      ← Finset.mul_prod_erase univ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase univ (fun v => if v ∈ l then E K (flip (r a) σ z) (flip (r a) σ (r v))
        - E K (flip (r a) σ z) (-flip (r a) σ (r v)) else E K (flip (r a) σ z) (flip (r a) σ (r v)))
        (Finset.mem_univ a),
      ← Finset.mul_prod_erase univ (fun v => if v ∈ a :: l then _ else _) (Finset.mem_univ a)]
    have e : ∀ v ∈ univ.erase a, flip (r a) σ (r v) = σ (r v) := fun v hv =>
      flip_ne (fun h => Finset.ne_of_mem_erase hv (hr h)) σ
    have ez : flip (r a) σ z = σ z := flip_ne (hz a).symm σ
    have e4 : ∏ v ∈ univ.erase a, (if v ∈ l then E K (flip (r a) σ z) (flip (r a) σ (r v))
        - E K (flip (r a) σ z) (-flip (r a) σ (r v)) else E K (flip (r a) σ z) (flip (r a) σ (r v)))
        = ∏ v ∈ univ.erase a, (if v ∈ l then
          E K (σ z) (σ (r v)) - E K (σ z) (-σ (r v)) else E K (σ z) (σ (r v))) :=
      Finset.prod_congr rfl fun v hv => by rw [e v hv, ez]
    rw [e4]
    have e3 : ∏ v ∈ univ.erase a, (if v ∈ a :: l then E K (σ z) (σ (r v)) - E K (σ z) (-σ (r v))
        else E K (σ z) (σ (r v))) = ∏ v ∈ univ.erase a, (if v ∈ l then
          E K (σ z) (σ (r v)) - E K (σ z) (-σ (r v)) else E K (σ z) (σ (r v))) := by
      refine Finset.prod_congr rfl fun v hv => ?_
      simp [Finset.ne_of_mem_erase hv]
    rw [e3]
    simp only [hal, ite_false, List.mem_cons, true_or, ite_true, flip_same, ez]
    ring

omit [DecidableEq G] [DecidableEq I] in
/-- The two rate constants agree. -/
lemma p_eq {K : ℝ} {s : I → G} {p : ℤˣ → ℝ}
    (h : ∀ σ : G → ℤˣ, ∑ i, (p (σ i) * ∏ v, E K (σ i) (σ (i - s v))
      - p (-σ i) * ∏ v, E K (σ i) (σ (i + s v))) = 0) : p (-1) = p 1 := by
  have := h 1
  simp only [Pi.one_apply, ← sub_mul, Finset.sum_const, nsmul_eq_mul, mul_eq_zero] at this
  rcases this with h | h | h
  · exact absurd h (by simp)
  · linarith
  · exact absurd h (Finset.prod_pos fun v _ => E_pos _ _ _).ne'

/-- Sites on which the outgoing and the incoming factor at `c` depend. -/
def MissP (s : I → G) (c x : G) : Prop := x ≠ c ∧ ∀ v, x ≠ c + s v
def MissM (s : I → G) (c x : G) : Prop := x ≠ c ∧ ∀ v, x ≠ c - s v

omit [Fintype G] [DecidableEq I] in
lemma killP {K : ℝ} {s : I → G} {c x : G} (h : MissP s c x) {l : List G} (hx : x ∈ l) :
    DD l (fun σ => ∏ v, E K (σ c) (σ (c + s v))) = fun _ => 0 :=
  DD_eq_zero hx fun σ => by
    rw [flip_ne h.1.symm]; simp only [flip_ne (h.2 _).symm]
omit [Fintype G] [DecidableEq I] in
lemma killM {K : ℝ} {s : I → G} {c x : G} (h : MissM s c x) {l : List G} (hx : x ∈ l) :
    DD l (fun σ => ∏ v, E K (σ c) (σ (c - s v))) = fun _ => 0 :=
  DD_eq_zero hx fun σ => by
    rw [flip_ne h.1.symm]; simp only [flip_ne (h.2 _).symm]

omit [DecidableEq I] in
/-- The balance of exponential rates, after applying differences. -/
lemma balance_DD {K : ℝ} {s : I → G}
    (h : ∀ σ : G → ℤˣ, ∑ i, (∏ v, E K (σ i) (σ (i - s v)) - ∏ v, E K (σ i) (σ (i + s v))) = 0)
    (l : List G) (σ : G → ℤˣ) :
    ∑ i, DD l (fun σ => ∏ v, E K (σ i) (σ (i - s v))) σ =
      ∑ i, DD l (fun σ => ∏ v, E K (σ i) (σ (i + s v))) σ := by
  have h' : (fun σ : G → ℤˣ => ∑ i, ∏ v, E K (σ i) (σ (i - s v))) =
      fun σ => ∑ i, ∏ v, E K (σ i) (σ (i + s v)) := by
    ext σ; have := h σ; rw [Finset.sum_sub_distrib] at this; linarith
  have h2 := congrArg (fun f => DD l f σ) h'
  simpa only [DD_sum] using h2

lemma caseA [Nonempty I] {K : ℝ} (hK : K ≠ 0) {s : I → G} (hs : ∀ v, s v ≠ 0)
    (hinj : Function.Injective s) (hopp : ∀ v u, s v ≠ -s u)
    (star : ∀ c : G, c ≠ 0 → ∃ u, MissP s c (-s u) ∧ MissM s c (-s u)) :
    ¬ ∀ σ : G → ℤˣ, ∑ i, (∏ v, E K (σ i) (σ (i - s v)) - ∏ v, E K (σ i) (σ (i + s v))) = 0 := by
  intro h
  have h1 := balance_DD h ((univ : Finset I).toList.map fun v => -s v) 1
  have hmem : ∀ u, -s u ∈ (univ : Finset I).toList.map fun v => -s v := fun u =>
    List.mem_map.2 ⟨u, by simp, rfl⟩
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0] at h1
  · obtain ⟨u⟩ := ‹Nonempty I›
    have m0 : MissP s 0 (-s u) := ⟨by simpa using hs u, fun v hv => hopp v u (by simpa using hv.symm)⟩
    rw [killP m0 (hmem u)] at h1
    simp only [zero_sub] at h1
    rw [prod_DD K 0 (r := fun v => -s v) (fun a b hab => hinj (neg_injective hab))
      (fun v => by simpa using hs v) (Finset.nodup_toList _)] at h1
    simp only [Finset.mem_toList, Finset.mem_univ, ite_true] at h1
    exact Finset.prod_ne_zero_iff.2 (fun v _ => E_sub_ne hK _ _) h1
  · intro c _ hc
    obtain ⟨u, hu, _⟩ := star c hc
    rw [killP hu (hmem u)]
  · simp
  · intro c _ hc
    obtain ⟨u, _, hu⟩ := star c hc
    rw [killM hu (hmem u)]
  · simp

lemma prod_one (q q' : ℝ) {l : List I} (hl : l.Nodup) :
    ∏ v, (if v ∈ l then q else q') = q ^ l.length * q' ^ (Fintype.card I - l.length) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have e : (univ.filter fun v => v ∈ l) = l.toFinset := by ext; simp
  have e' : (univ.filter fun v => ¬ v ∈ l) = l.toFinsetᶜ := by ext; simp
  rw [e, e', Finset.card_compl, List.toFinset_card_of_nodup hl]

lemma caseB {K : ℝ} (hK : K ≠ 0) {s : I → G} (hs : ∀ v, s v ≠ 0)
    (hinj : Function.Injective s) {t : List I} (ht : t.Nodup) (ht3 : t.length = 3)
    (starM : ∀ c : G, c ≠ 0 → ∃ x ∈ (0 : G) :: t.map fun v => -s v, MissM s c x)
    (starP : (∀ c : G, ∃ x ∈ (0 : G) :: t.map fun v => -s v, MissP s c x) ∨
      ∃ g : I, ∃ j : List I, (g :: j).Nodup ∧ (j.map fun v => -s g + s v) = t.map (fun v => -s v) ∧
        ∀ c : G, c ≠ -s g → ∃ x ∈ (0 : G) :: t.map fun v => -s v, MissP s c x) :
    ¬ ∀ σ : G → ℤˣ, ∑ i, (∏ v, E K (σ i) (σ (i - s v)) - ∏ v, E K (σ i) (σ (i + s v))) = 0 := by
  intro h
  have h1 := balance_DD h ((0 : G) :: t.map fun v => -s v) 1
  set q := E K 1 1 with hq
  have hq0 : 0 < q := E_pos _ _ _
  have hqi : E K 1 (-1) = q⁻¹ := by
    rw [hq, E, E, ← Real.exp_neg]; simp
  have hqi' : E K (-1) 1 = q⁻¹ := by
    rw [hq, E, E, ← Real.exp_neg]; simp
  have hqq : E K (-1) (-1) = q := E_neg_neg K 1 1
  have hne : q - q⁻¹ ≠ 0 := by have := E_sub_ne hK 1 1; rwa [hqi] at this
  have hcard : 3 ≤ Fintype.card I := by
    have := Finset.card_le_univ t.toFinset
    rwa [List.toFinset_card_of_nodup ht, ht3] at this
  set n := Fintype.card I - 3 with hn
  -- the incoming factor at 0
  have hM : DD ((0 : G) :: t.map fun v => -s v) (fun σ => ∏ v, E K (σ 0) (σ (0 - s v))) 1
      = (q - q⁻¹)^3 * (q^n + (q⁻¹)^n) := by
    simp only [zero_sub]
    change D 0 (DD (t.map fun v => -s v) _) 1 = _
    have hr : Function.Injective fun v => -s v := fun a b hab => hinj (neg_injective hab)
    have hz : ∀ v, -s v ≠ 0 := fun v => by simpa using hs v
    rw [D, prod_DD K 0 hr hz ht, prod_DD K 0 hr hz ht]
    simp only [flip_same, Pi.one_apply, flip_ne (hz _), hqi, hqi', hqq, ← hq]
    rw [prod_one _ _ ht, prod_one _ _ ht, ht3, ← hn]
    ring
  rw [Finset.sum_eq_single 0, hM] at h1
  rotate_left
  · intro c _ hc
    obtain ⟨x, hx, hm⟩ := starM c hc
    rw [killM hm hx]
  · simp
  rcases starP with hP | ⟨g, j, hj, hjt, hP⟩
  · rw [Finset.sum_eq_zero] at h1
    · exact mul_ne_zero (pow_ne_zero _ hne) (by positivity) h1
    · intro c _
      obtain ⟨x, hx, hm⟩ := hP c
      rw [killP hm hx]
  · rw [Finset.sum_eq_single (-s g)] at h1
    · have hl : ((0 : G) :: t.map fun v => -s v) = (g :: j).map fun v => -s g + s v := by
        rw [List.map_cons, hjt]; simp
      have hj4 : (g :: j).length = 4 := by
        have := congrArg List.length hjt
        simp only [List.length_map, ht3] at this
        simp [this]
      rw [hl, prod_DD K (-s g) (r := fun v => -s g + s v) (fun a b hab => hinj (add_left_cancel hab))
        (fun v => by simpa using hs v) hj] at h1
      simp only [Pi.one_apply, hqi, ← hq] at h1
      rw [prod_one _ _ hj, hj4] at h1
      have h4 : 4 ≤ Fintype.card I := by
        have := Finset.card_le_univ (g :: j).toFinset
        rwa [List.toFinset_card_of_nodup hj, hj4] at this
      obtain ⟨m, hm⟩ : ∃ m, Fintype.card I = m + 4 := ⟨_, (Nat.sub_add_cancel h4).symm⟩
      have e1 : n = m + 1 := by omega
      rw [e1, hm, Nat.add_sub_cancel] at h1
      have h5 : (q - q⁻¹)^3 * ((q⁻¹)^(m+1) + q⁻¹ * q^m) = 0 := by
        have : (q - q⁻¹)^3 * ((q⁻¹)^(m+1) + q⁻¹ * q^m)
          = (q - q⁻¹)^3 * (q^(m+1) + (q⁻¹)^(m+1)) - (q - q⁻¹)^4 * q^m := by ring
        rw [this, h1, sub_self]
      exact mul_ne_zero (pow_ne_zero _ hne) (by positivity) h5
    · intro c _ hc
      obtain ⟨x, hx, hm⟩ := hP c hc
      rw [killP hm hx]
    · simp

/-- Conclusion of the algebra: if the exponential rates are not stationary, all rates vanish. -/
lemma vanish {K : ℝ} (hK : K ≠ 0) {s : I → G} (hs : ∀ v, s v ≠ 0) (hinj : Function.Injective s)
    (hopp : ∀ v u, s v ≠ -s u) {w : ℤˣ → (I → ℤˣ) → ℝ} (h : Stationary K s w)
    (star : ∀ b : I, ∀ c : G, c ≠ 0 →
      ∃ x ∈ [-s b, s b], x ≠ c ∧ (∀ v, x ≠ c + s v) ∧ ∀ v, x ≠ c - s v)
    (hexp : ¬ ∀ σ : G → ℤˣ,
      ∑ i, (∏ v, E K (σ i) (σ (i - s v)) - ∏ v, E K (σ i) (σ (i + s v))) = 0) :
    ∀ t τ, w t τ = 0 := by
  obtain ⟨p, hp⟩ := exponential hs hinj (fun b σ => step1 hK hs hinj hopp h b (star b) σ)
  have hb : ∀ σ : G → ℤˣ, ∑ i, (p (σ i) * ∏ v, E K (σ i) (σ (i - s v))
      - p (-σ i) * ∏ v, E K (σ i) (σ (i + s v))) = 0 := by
    intro σ
    rw [← balance hs h σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ∀ t (τ : I → ℤˣ), aa K w t τ = p t := by
      intro t τ
      rw [aa, hp, neg_neg, mul_assoc, ← Finset.prod_mul_distrib]
      have : ∀ v, E K (-t) (τ v) * E K t (τ v) = 1 := fun v => by rw [mul_comm, E_mul]
      simp [this]
    rw [e, hp]
  have hpe := p_eq hb
  have hpp : ∀ t, p t = p 1 := fun t => by
    rcases Int.units_eq_one_or t with rfl | rfl
    · rfl
    · exact hpe
  have h0 : p 1 = 0 := by
    by_contra hne
    refine hexp fun σ => ?_
    have := hb σ
    simp only [hpp, ← mul_sub, ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 this).resolve_left hne
  intro t τ
  rw [hp, hpp, h0, zero_mul]

/-! ### When exponential rates work -/

omit [DecidableEq I] in
lemma stationary_of_sum {K : ℝ} {s : I → G} (hs : ∀ v, s v ≠ 0)
    (h : ∀ σ : G → ℤˣ,
      ∑ i, (∏ v, E K (σ i) (σ (i - s v)) - ∏ v, E K (σ i) (σ (i + s v))) = 0) :
    Stationary K s (fun t τ => ∏ v, E K t (τ v)) := by
  intro σ
  have h1 : ∑ i, gibbs K s σ * (∏ v, E K (σ i) (σ (i - s v)) - ∏ v, E K (σ i) (σ (i + s v))) = 0 := by
    rw [← Finset.mul_sum, h, mul_zero]
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ v, flip i σ (i + s v) = σ (i + s v) := fun v =>
    flip_ne (fun h => hs v (by simpa using h)) σ
  simp only [e, flip_same]
  have h2 : (∏ v, E K (-σ i) (σ (i + s v))) * ∏ v, E K (σ i) (σ (i + s v)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ => by rw [mul_comm, E_mul]
  rw [gibbs_flip K hs]
  linear_combination (gibbs K s σ * ∏ v, E K (σ i) (σ (i - s v))) * h2

lemma E_lin (K : ℝ) (a b : ℤˣ) :
    E K a b = Real.cosh (2 * K) - Real.sinh (2 * K) * (val a * val b) := by
  rw [Real.cosh_eq, Real.sinh_eq, E]
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp <;> ring

lemma val_sq (a : ℤˣ) : val a ^ 2 = 1 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> simp

omit [DecidableEq G] in
lemma shift (f : G → ℝ) (a : G) : ∑ i, f (i + a) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight a) f

omit [DecidableEq G] in
lemma sum1 (K : ℝ) (a : G) (σ : G → ℤˣ) :
    ∑ i, E K (σ i) (σ (i - a)) = ∑ i, E K (σ i) (σ (i + a)) := by
  rw [← shift _ a]
  exact Finset.sum_congr rfl fun i _ => by rw [add_sub_cancel_right, E_lin, E_lin]; ring

omit [DecidableEq G] in
lemma sum2 (K : ℝ) (a b : G) (σ : G → ℤˣ) :
    ∑ i, E K (σ i) (σ (i - a)) * E K (σ i) (σ (i - b)) =
      ∑ i, E K (σ i) (σ (i + a)) * E K (σ i) (σ (i + b)) := by
  set C := Real.cosh (2 * K)
  set S := Real.sinh (2 * K)
  have ex : ∀ x y z : ℤˣ, E K x y * E K x z =
      C ^ 2 - C * S * (val x * val y) - C * S * (val x * val z) + S ^ 2 * (val y * val z) := by
    intro x y z
    rw [E_lin, E_lin]; linear_combination (S ^ 2 * val y * val z) * val_sq x
  simp only [ex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have q : ∀ c, ∑ i, val (σ i) * val (σ (i - c)) = ∑ i, val (σ i) * val (σ (i + c)) := by
    intro c
    rw [← shift _ c]
    exact Finset.sum_congr rfl fun i _ => by rw [add_sub_cancel_right]; ring
  have q2 : ∑ i, val (σ (i - a)) * val (σ (i - b)) = ∑ i, val (σ (i + a)) * val (σ (i + b)) := by
    rw [← shift _ (a + b)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show i + (a + b) - a = i + b by abel, show i + (a + b) - b = i + a by abel]; ring
  rw [q, q, q2]

omit [DecidableEq G] in
lemma sum3 (K : ℝ) (a b : G) (σ : G → ℤˣ) :
    ∑ i, E K (σ i) (σ (i - a)) * (E K (σ i) (σ (i - b)) * E K (σ i) (σ (i - (a + b)))) =
      ∑ i, E K (σ i) (σ (i + a)) * (E K (σ i) (σ (i + b)) * E K (σ i) (σ (i + (a + b)))) := by
  set C := Real.cosh (2 * K)
  set S := Real.sinh (2 * K)
  have ex : ∀ x y z u : ℤˣ, E K x y * (E K x z * E K x u) =
      C ^ 3 - C ^ 2 * S * (val x * val y) - C ^ 2 * S * (val x * val z)
        - C ^ 2 * S * (val x * val u) + C * S ^ 2 * (val y * val z) + C * S ^ 2 * (val y * val u)
        + C * S ^ 2 * (val z * val u) - S ^ 3 * (val x * val y * val z * val u) := by
    intro x y z u
    rw [E_lin, E_lin, E_lin]
    linear_combination (C * S ^ 2 * (val y * val z + val y * val u + val z * val u)
      - S ^ 3 * val x * val y * val z * val u) * val_sq x
  simp only [ex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have q : ∀ c, ∑ i, val (σ i) * val (σ (i - c)) = ∑ i, val (σ i) * val (σ (i + c)) := by
    intro c
    rw [← shift _ c]
    exact Finset.sum_congr rfl fun i _ => by rw [add_sub_cancel_right]; ring
  have q2 : ∀ c d, ∑ i, val (σ (i - c)) * val (σ (i - d)) =
      ∑ i, val (σ (i + c)) * val (σ (i + d)) := by
    intro c d
    rw [← shift _ (c + d)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show i + (c + d) - c = i + d by abel, show i + (c + d) - d = i + c by abel]; ring
  have q4 : ∑ i, val (σ i) * val (σ (i - a)) * val (σ (i - b)) * val (σ (i - (a + b))) =
      ∑ i, val (σ i) * val (σ (i + a)) * val (σ (i + b)) * val (σ (i + (a + b))) := by
    rw [← shift _ (a + b)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show i + (a + b) - a = i + b by abel, show i + (a + b) - b = i + a by abel,
      add_sub_cancel_right]; ring
  rw [q, q, q, q2, q2, q2, q4]

/-- With one or two vectors, or with `a, b, a + b`, the exponential rates leave the Gibbs measure
stationary. -/
lemma exponential_works {K : ℝ} {s : I → G} (hs : ∀ v, s v ≠ 0)
    (h : Fintype.card I ≤ 2 ∨ (Fintype.card I = 3 ∧ ∃ i j k, i ≠ j ∧ s i + s j = s k)) :
    Stationary K s (fun t τ => ∏ v, E K t (τ v)) := by
  refine stationary_of_sum hs fun σ => ?_
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  rcases h with h | ⟨h3, i, j, k, hij, hk⟩
  · have h' : Fintype.card I = 0 ∨ Fintype.card I = 1 ∨ Fintype.card I = 2 := by omega
    rcases h' with h | h | h
    · have := Fintype.card_eq_zero_iff.1 h
      simp
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (Finset.card_univ.trans h)
      simp only [hi, Finset.prod_singleton]
      exact sum1 K (s i) σ
    · obtain ⟨i, j, hij, hi⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans h)
      simp only [hi, Finset.prod_pair hij]
      exact sum2 K (s i) (s j) σ
  · have hik : i ≠ k := fun e => hs j (by simpa [e] using hk)
    have hjk : j ≠ k := fun e => hs i (by simpa [e] using hk)
    have hi : (univ : Finset I) = {i, j, k} := by
      refine (Finset.eq_univ_of_card _ ?_).symm
      rw [h3, Finset.card_eq_three]; exact ⟨i, j, k, hij, hik, hjk, rfl⟩
    have hp : ∀ f : I → ℝ, ∏ v, f v = f i * (f j * f k) := fun f => by
      rw [hi, Finset.prod_insert (by simp [hij, hik]), Finset.prod_pair hjk]
    simp only [hp, ← hk]
    exact sum3 K (s i) (s j) σ

/-! ### Lattice geometry -/

section Lattice

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

open scoped InnerProductSpace

/-- For a lattice `Λ` in a Euclidean space, scaled so that its nearest neighbour distance is `1`:
a choice `v` of half of its nearest neighbour vectors, one from each pair `± v`. -/
structure Half (Λ : AddSubgroup F) (I : Type*) where
  v : I → Λ
  inj : Function.Injective v
  norm_v : ∀ i, ‖(v i : F)‖ = 1
  opp : ∀ i j, v i ≠ -v j
  all : ∀ x : Λ, ‖(x : F)‖ = 1 → ∃ i, x = v i ∨ x = -v i

variable {Λ : AddSubgroup F}

omit [InnerProductSpace ℝ F] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
lemma lift_eq {φ : Λ →+ G} (hφ : ∀ x : Λ, φ x = 0 → ‖(x : F)‖ ≤ 4 → x = 0) {x y : Λ}
    (h : φ x = φ y) (hn : ‖((x - y : Λ) : F)‖ ≤ 4) : x = y :=
  sub_eq_zero.1 (hφ _ (by rw [map_sub, h, sub_self]) hn)

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
lemma star_lattice (H : Half Λ I) {φ : Λ →+ G} (hφ : ∀ x : Λ, φ x = 0 → ‖(x : F)‖ ≤ 4 → x = 0)
    (b : I) (c : G) (hc : c ≠ 0) :
    ∃ x ∈ [-φ (H.v b), φ (H.v b)], x ≠ c ∧ (∀ v, x ≠ c + φ (H.v v)) ∧ ∀ v, x ≠ c - φ (H.v v) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ x ∈ [-φ (H.v b), φ (H.v b)], ∃ e : Λ, ‖(e : F)‖ ≤ 1 ∧ x = c + φ e := by
    intro x hx
    by_cases h1 : x = c
    · exact ⟨0, by simp, by simp [h1]⟩
    by_cases h2 : ∃ v, x = c + φ (H.v v)
    · obtain ⟨v, hv⟩ := h2; exact ⟨H.v v, (H.norm_v v).le, hv⟩
    · obtain ⟨v, hv⟩ := hcon x hx h1 (by simpa using h2)
      exact ⟨-H.v v, by simp [H.norm_v v], by rw [hv, map_neg, sub_eq_add_neg]⟩
  obtain ⟨e1, n1, h1⟩ := key (-φ (H.v b)) (by simp)
  obtain ⟨e2, n2, h2⟩ := key (φ (H.v b)) (by simp)
  have hb := H.norm_v b
  have h3 : e2 - e1 = H.v b + H.v b := by
    refine lift_eq hφ ?_ ?_
    · rw [map_sub, map_add]
      have a1 : φ e1 = -φ (H.v b) - c := by rw [h1]; abel
      have a2 : φ e2 = φ (H.v b) - c := by rw [eq_sub_iff_add_eq, add_comm]; exact h2.symm
      rw [a1, a2]; abel
    · push_cast
      calc ‖(e2 : F) - e1 - (H.v b + H.v b)‖ ≤ ‖(e2 : F) - e1‖ + ‖(H.v b : F) + H.v b‖ := norm_sub_le _ _
        _ ≤ (‖(e2 : F)‖ + ‖(e1 : F)‖) + (‖(H.v b : F)‖ + ‖(H.v b : F)‖) :=
          add_le_add (norm_sub_le _ _) (norm_add_le _ _)
        _ ≤ 4 := by linarith
  have h3' : (e2 : F) - e1 = H.v b + H.v b := by exact_mod_cast congrArg Subtype.val h3
  have hpar := parallelogram_law_with_norm ℝ (e2 : F) e1
  have h4 : ‖(e2 : F) - e1‖ = 2 := by
    rw [h3', ← two_smul ℝ, norm_smul, hb]; norm_num
  have h5 : ‖(e2 : F) + e1‖ = 0 := by
    rw [h4] at hpar
    nlinarith [norm_nonneg ((e2 : F) + e1), norm_nonneg (e2 : F), norm_nonneg (e1 : F)]
  have h6 : (e1 : F) = -e2 := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact norm_eq_zero.1 h5
  have h7 : (e2 : F) = H.v b := by
    rw [h6, sub_neg_eq_add, ← two_smul ℝ, ← two_smul ℝ (H.v b : F)] at h3'
    exact smul_right_injective F (two_ne_zero : (2 : ℝ) ≠ 0) h3'
  have h8 : e2 = H.v b := Subtype.ext h7
  rw [h8] at h2
  exact hc (by simpa using h2.symm)

/-- `g` is a common neighbour vector: every `v i` is `g` or satisfies `2⟪v i, g⟫ = ‖g‖²`. -/
def Level (H : Half Λ I) (g : Λ) : Prop :=
  ∀ i, H.v i = g ∨ (H.v i ≠ g ∧ 2 * ⟪(H.v i : F), (g : F)⟫_ℝ = ‖(g : F)‖ ^ 2)

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
lemma exists_level [Nonempty I] (H : Half Λ I) {φ : Λ →+ G}
    (hφ : ∀ x : Λ, φ x = 0 → ‖(x : F)‖ ≤ 4 → x = 0) {c : G} (hc : c ≠ 0)
    (h : ¬ ∃ u, MissP (fun v => φ (H.v v)) c (-φ (H.v u)) ∧
      MissM (fun v => φ (H.v v)) c (-φ (H.v u))) :
    ∃ g : Λ, g ≠ 0 ∧ Level H g := by
  have key : ∀ u, ∃ e : Λ, (e = 0 ∨ ‖(e : F)‖ = 1) ∧ -φ (H.v u) = c + φ e := by
    intro u
    by_contra hcon
    push Not at hcon
    refine h ⟨u, ⟨?_, fun v hv => ?_⟩, ⟨?_, fun v hv => ?_⟩⟩
    · intro h1; exact hcon 0 (Or.inl rfl) (by simp [h1])
    · exact hcon (H.v v) (Or.inr (H.norm_v v)) hv
    · intro h1; exact hcon 0 (Or.inl rfl) (by simp [h1])
    · exact hcon (-H.v v) (Or.inr (by simp [H.norm_v v])) (by rw [hv, map_neg, sub_eq_add_neg])
  choose e he1 he2 using key
  have hen : ∀ u, ‖(e u : F)‖ ≤ 1 := fun u => by
    rcases he1 u with h | h
    · simp [h]
    · exact h.le
  obtain ⟨u0⟩ := ‹Nonempty I›
  have hcg : ∀ u, φ (H.v u + e u) = -c := by
    intro u
    have := he2 u
    rw [map_add, eq_neg_iff_add_eq_zero]
    have h1 : φ (e u) = -φ (H.v u) - c := by rw [this]; abel
    rw [h1]; abel
  have hg : ∀ u, H.v u + e u = H.v u0 + e u0 := by
    intro u
    refine lift_eq hφ (by rw [hcg, hcg]) ?_
    push_cast
    calc _ ≤ ‖(H.v u : F) + e u‖ + ‖(H.v u0 : F) + e u0‖ := norm_sub_le _ _
      _ ≤ (‖(H.v u : F)‖ + ‖(e u : F)‖) + (‖(H.v u0 : F)‖ + ‖(e u0 : F)‖) :=
        add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ 4 := by rw [H.norm_v, H.norm_v]; linarith [hen u, hen u0]
  refine ⟨H.v u0 + e u0, fun h0 => hc ?_, fun i => ?_⟩
  · have := hcg u0; rw [h0, map_zero] at this; simpa using this.symm
  · rw [← hg i]
    rcases he1 i with h | h
    · left; simp [h]
    · right
      refine ⟨fun h1 => ?_, ?_⟩
      · have : e i = 0 := by simpa using h1.symm
        simp [this] at h
      · push_cast
        have h1 := norm_add_sq_real (H.v i : F) (e i)
        rw [h1, inner_add_right, real_inner_self_eq_norm_sq, H.norm_v, h]; ring

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
lemma inner_v (H : Half Λ I) {g : Λ} (hl : Level H g) (i : I) :
    (H.v i = g ∧ ‖(g : F)‖ ^ 2 = 1 ∧ ⟪(H.v i : F), (g : F)⟫_ℝ = 1) ∨
      (H.v i ≠ g ∧ ⟪(H.v i : F), (g : F)⟫_ℝ = ‖(g : F)‖ ^ 2 / 2) := by
  rcases hl i with h | ⟨h, h'⟩
  · left
    have h1 : ‖(g : F)‖ = 1 := by rw [← h]; exact H.norm_v i
    refine ⟨h, by rw [h1]; norm_num, ?_⟩
    rw [h, real_inner_self_eq_norm_sq, h1]; norm_num
  · right; exact ⟨h, by linarith⟩

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
/-- The incoming stars: no star centred away from the origin contains `0` and `-t` for three
different `t`. -/
lemma starM_lattice (H : Half Λ I) {φ : Λ →+ G}
    (hφ : ∀ x : Λ, φ x = 0 → ‖(x : F)‖ ≤ 4 → x = 0) {g : Λ} (hg : g ≠ 0) (hl : Level H g)
    {a b : I} (hab : a ≠ b) {t : List I} (ha : a ∈ t) (hb : b ∈ t) (ht : ∀ i ∈ t, H.v i ≠ g)
    (c : G) (hc : c ≠ 0) :
    ∃ x ∈ (0 : G) :: t.map fun v => -φ (H.v v), MissM (fun v => φ (H.v v)) c x := by
  by_contra hcon
  have key : ∀ x ∈ (0 : G) :: t.map fun v => -φ (H.v v), x = c ∨ ∃ v, x = c - φ (H.v v) := by
    intro x hx
    by_contra h
    push Not at h
    exact hcon ⟨x, hx, h.1, h.2⟩
  obtain ⟨p, hp⟩ := (key 0 (by simp)).resolve_left (fun h => hc h.symm)
  have hp : c = φ (H.v p) := (sub_eq_zero.1 hp.symm)
  have h2 : ∀ i ∈ t, ∃ j, H.v p + H.v i = H.v j := by
    intro i hi
    rcases key (-φ (H.v i)) (by simp only [List.mem_cons, List.mem_map]; exact Or.inr ⟨i, hi, rfl⟩) with h | ⟨j, h⟩
    · exfalso
      refine H.opp p i (lift_eq hφ (by rw [map_neg, h, hp]) ?_)
      push_cast
      calc _ ≤ ‖(H.v p : F)‖ + ‖(-(H.v i : F))‖ := norm_sub_le _ _
        _ ≤ 4 := by rw [norm_neg, H.norm_v, H.norm_v]; norm_num
    · refine ⟨j, lift_eq hφ ?_ ?_⟩
      · rw [map_add, ← hp]
        have : φ (H.v j) = c + φ (H.v i) := by
          rw [eq_sub_iff_add_eq] at h; rw [← h]; abel
        rw [this]
      · push_cast
        calc _ ≤ ‖(H.v p : F) + H.v i‖ + ‖(H.v j : F)‖ := norm_sub_le _ _
          _ ≤ (‖(H.v p : F)‖ + ‖(H.v i : F)‖) + ‖(H.v j : F)‖ := by gcongr; exact norm_add_le _ _
          _ ≤ 4 := by rw [H.norm_v, H.norm_v, H.norm_v]; norm_num
  have hpos : 0 < ‖(g : F)‖ ^ 2 := by
    have : (g : F) ≠ 0 := fun h => hg (Subtype.ext h)
    positivity
  have h3 : ∀ i ∈ t, H.v p + H.v i = g := by
    intro i hi
    obtain ⟨j, hj⟩ := h2 i hi
    have e : ⟪(H.v p : F), (g : F)⟫_ℝ + ⟪(H.v i : F), (g : F)⟫_ℝ = ⟪(H.v j : F), (g : F)⟫_ℝ := by
      rw [← inner_add_left, ← hj]; rfl
    rcases inner_v H hl i with ⟨h, _⟩ | ⟨_, hi'⟩
    · exact absurd h (ht i hi)
    rcases inner_v H hl j with ⟨h, _⟩ | ⟨_, hj'⟩
    · rw [hj, h]
    · exfalso
      rcases inner_v H hl p with ⟨_, h1, h2⟩ | ⟨_, h2⟩ <;> rw [hi', hj', h2] at e <;> linarith
  exact hab (H.inj (add_left_cancel ((h3 a ha).trans (h3 b hb).symm)))

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
/-- The outgoing stars. -/
lemma starP_lattice (H : Half Λ I) {φ : Λ →+ G}
    (hφ : ∀ x : Λ, φ x = 0 → ‖(x : F)‖ ≤ 4 → x = 0) {g : Λ} (hg : g ≠ 0) (hl : Level H g)
    {a b : I} (hab : a ≠ b) {t : List I} (ha : a ∈ t) (hb : b ∈ t) (ht : ∀ i ∈ t, H.v i ≠ g)
    (c : G) (hc : ∀ i, H.v i = g → c ≠ -φ (H.v i)) :
    ∃ x ∈ (0 : G) :: t.map fun v => -φ (H.v v), MissP (fun v => φ (H.v v)) c x := by
  by_contra hcon
  have key : ∀ x ∈ (0 : G) :: t.map fun v => -φ (H.v v), x = c ∨ ∃ v, x = c + φ (H.v v) := by
    intro x hx
    by_contra h
    push Not at h
    exact hcon ⟨x, hx, h.1, h.2⟩
  have hmem : ∀ i ∈ t, -φ (H.v i) ∈ (0 : G) :: t.map fun v => -φ (H.v v) := fun i hi => by
    simp only [List.mem_cons, List.mem_map]; exact Or.inr ⟨i, hi, rfl⟩
  have hpos : 0 < ‖(g : F)‖ ^ 2 := by
    have : (g : F) ≠ 0 := fun h => hg (Subtype.ext h)
    positivity
  rcases key 0 (by simp) with h0 | ⟨p, hp⟩
  · rcases key _ (hmem a ha) with h | ⟨v, h⟩
    · have : H.v a = 0 := hφ _ (by rw [← neg_eq_zero, h, h0]) (by rw [H.norm_v]; norm_num)
      have h1 := H.norm_v a
      rw [this] at h1; simp at h1
    · refine H.opp v a (lift_eq hφ (by rw [map_neg, h, ← h0, zero_add]) ?_)
      push_cast
      calc _ ≤ ‖(H.v v : F)‖ + ‖(-(H.v a : F))‖ := norm_sub_le _ _
        _ ≤ 4 := by rw [norm_neg, H.norm_v, H.norm_v]; norm_num
  · have hp : c = -φ (H.v p) := eq_neg_of_add_eq_zero_left hp.symm
    have hpg : H.v p ≠ g := fun h => hc p h hp
    have h3 : ∀ i ∈ t, i = p := by
      intro i hi
      rcases key _ (hmem i hi) with h | ⟨v, h⟩
      · refine H.inj (lift_eq hφ (neg_injective (by rw [h, hp])) ?_)
        push_cast
        calc _ ≤ ‖(H.v i : F)‖ + ‖(H.v p : F)‖ := norm_sub_le _ _
          _ ≤ 4 := by rw [H.norm_v, H.norm_v]; norm_num
      · exfalso
        have e : H.v v + H.v i = H.v p := by
          refine lift_eq hφ ?_ ?_
          · rw [hp] at h
            rw [map_add]
            have : φ (H.v v) = φ (H.v p) - φ (H.v i) := by rw [sub_eq_add_neg, h]; abel
            rw [this]; abel
          · push_cast
            calc _ ≤ ‖(H.v v : F) + H.v i‖ + ‖(H.v p : F)‖ := norm_sub_le _ _
              _ ≤ (‖(H.v v : F)‖ + ‖(H.v i : F)‖) + ‖(H.v p : F)‖ := by
                gcongr; exact norm_add_le _ _
              _ ≤ 4 := by rw [H.norm_v, H.norm_v, H.norm_v]; norm_num
        have e' : ⟪(H.v v : F), (g : F)⟫_ℝ + ⟪(H.v i : F), (g : F)⟫_ℝ = ⟪(H.v p : F), (g : F)⟫_ℝ := by
          rw [← inner_add_left, ← e]; rfl
        rcases inner_v H hl i with ⟨h, _⟩ | ⟨_, hi'⟩
        · exact ht i hi h
        rcases inner_v H hl p with ⟨h, _⟩ | ⟨_, hp'⟩
        · exact hpg h
        rcases inner_v H hl v with ⟨_, h1, h2⟩ | ⟨_, h2⟩ <;> rw [hi', hp', h2] at e' <;> linarith
    exact hab ((h3 a ha).trans (h3 b hb).symm)

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
/-- If `g` is itself one of the vectors, then `v ↦ g - v` maps the other vectors to themselves. -/
lemma reflect (H : Half Λ I) {g : Λ} (hl : Level H g) {i0 : I} (h0 : H.v i0 = g) {i : I}
    (hi : H.v i ≠ g) : ∃ j, H.v j = g - H.v i := by
  have hn : ‖(g : F)‖ = 1 := by rw [← h0]; exact H.norm_v i0
  have hi' : ⟪(H.v i : F), (g : F)⟫_ℝ = 1 / 2 := by
    rcases inner_v H hl i with ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h hi
    · rw [h, hn]; norm_num
  have h1 : ‖((g - H.v i : Λ) : F)‖ = 1 := by
    have := norm_sub_sq_real (g : F) (H.v i)
    rw [real_inner_comm, hi', hn, H.norm_v] at this
    push_cast
    nlinarith [norm_nonneg ((g : F) - H.v i)]
  obtain ⟨j, h | h⟩ := H.all _ h1
  · exact ⟨j, h.symm⟩
  · exfalso
    have e : ⟪((g - H.v i : Λ) : F), (g : F)⟫_ℝ = -⟪(H.v j : F), (g : F)⟫_ℝ := by
      rw [h, ← inner_neg_left]; rfl
    push_cast at e
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hi', hn] at e
    rcases inner_v H hl j with ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> rw [h2] at e <;> [skip; rw [hn] at e] <;>
      norm_num at e

/-- **Main theorem, general form.** Let `Λ` be a lattice in a Euclidean space of any dimension with
nearest neighbour distance `1`, and let `v` be any half of its nearest neighbour vectors. Let `G` be a
finite periodic version of the lattice, large enough that no nonzero vector of length at most `4`
is wrapped to zero. If there are at least three vectors `v`, and they are not of the form
`a, b, a + b`, then the only rates `w (spin, the spins in the directions v)` for which the Gibbs
measure of the Ising model with coupling `K ≠ 0` is stationary are `w = 0`. -/
theorem no_directed_gibbs (H : Half Λ I) (φ : Λ →+ G)
    (hφ : ∀ x : Λ, φ x = 0 → ‖(x : F)‖ ≤ 4 → x = 0) {K : ℝ} (hK : K ≠ 0)
    (h3 : 3 ≤ Fintype.card I)
    (hbad : Fintype.card I = 3 → ∀ i j k, H.v i + H.v j ≠ H.v k)
    {w : ℤˣ → (I → ℤˣ) → ℝ} (h : Stationary K (fun i => φ (H.v i)) w) :
    ∀ t τ, w t τ = 0 := by
  have hs : ∀ v, φ (H.v v) ≠ 0 := by
    intro v hv
    have h0 := hφ _ hv (by rw [H.norm_v]; norm_num)
    have h1 := H.norm_v v
    rw [h0] at h1; simp at h1
  have hinj : Function.Injective fun i => φ (H.v i) := by
    intro i j hij
    refine H.inj (lift_eq hφ hij ?_)
    push_cast
    calc _ ≤ ‖(H.v i : F)‖ + ‖(H.v j : F)‖ := norm_sub_le _ _
      _ ≤ 4 := by rw [H.norm_v, H.norm_v]; norm_num
  have hopp : ∀ v u, φ (H.v v) ≠ -φ (H.v u) := by
    intro i j hij
    refine H.opp i j (lift_eq hφ (by rw [map_neg, hij]) ?_)
    push_cast
    calc _ ≤ ‖(H.v i : F)‖ + ‖(-(H.v j : F))‖ := norm_sub_le _ _
      _ ≤ 4 := by rw [norm_neg, H.norm_v, H.norm_v]; norm_num
  have : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  refine vanish hK hs hinj hopp h (star_lattice H hφ) ?_
  by_cases hA : ∀ c : G, c ≠ 0 → ∃ u, MissP (fun v => φ (H.v v)) c (-φ (H.v u)) ∧
      MissM (fun v => φ (H.v v)) c (-φ (H.v u))
  · exact caseA hK hs hinj hopp hA
  push Not at hA
  obtain ⟨c, hc, hcu⟩ := hA
  obtain ⟨g, hg, hl⟩ := exists_level H hφ hc (by rintro ⟨u, h1, h2⟩; exact hcu u h1 h2)
  classical
  -- three vectors different from g
  have hT : ∃ T : Finset I, T.card = 3 ∧ ∀ i ∈ T, H.v i ≠ g := by
    have hc1 : (univ.filter fun i => H.v i = g).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb => H.inj (by simp_all)
    have hc2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => H.v i = g)
    rw [Finset.card_univ] at hc2
    have h4 : 3 ≤ (univ.filter fun i => ¬ H.v i = g).card := by
      by_contra hlt
      have hcard : Fintype.card I = 3 := by omega
      have hpos : 0 < (univ.filter fun i => H.v i = g).card := by omega
      obtain ⟨i0, hi0⟩ := Finset.card_pos.1 hpos
      have hi0 : H.v i0 = g := by simpa using hi0
      have hpos' : 0 < (univ.filter fun i => ¬ H.v i = g).card := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos'
      have hi : H.v i ≠ g := by simpa using hi
      obtain ⟨j, hj⟩ := reflect H hl hi0 hi
      exact hbad hcard j i i0 (by rw [hj, hi0]; abel)
    obtain ⟨T, hT, hT3⟩ := Finset.exists_subset_card_eq h4
    exact ⟨T, hT3, fun i hi => by simpa using hT hi⟩
  obtain ⟨T, hT3, hTg⟩ := hT
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < T.card)
  have ha' : a ∈ T.toList := by simpa using ha
  have hb' : b ∈ T.toList := by simpa using hb
  have hTg' : ∀ i ∈ T.toList, H.v i ≠ g := fun i hi => hTg i (by simpa using hi)
  refine caseB hK hs hinj (Finset.nodup_toList T) (by rw [Finset.length_toList, hT3])
    (starM_lattice H hφ hg hl hab ha' hb' hTg') ?_
  by_cases hgv : ∃ i0, H.v i0 = g
  · right
    obtain ⟨i0, hi0⟩ := hgv
    have hf : ∀ i, ∃ j, H.v i ≠ g → H.v j = g - H.v i := by
      intro i
      by_cases hi : H.v i = g
      · exact ⟨i, fun h => absurd hi h⟩
      · obtain ⟨j, hj⟩ := reflect H hl hi0 hi
        exact ⟨j, fun _ => hj⟩
    choose f hf using hf
    refine ⟨i0, T.toList.map f, ?_, ?_, ?_⟩
    · rw [List.nodup_cons]
      constructor
      · intro hm
        obtain ⟨i, hi, hfi⟩ := List.mem_map.1 hm
        have h1 := hf i (hTg' i hi)
        rw [hfi, hi0] at h1
        have h2 : H.v i = 0 := by simpa using h1.symm
        have h1 := H.norm_v i
        rw [h2] at h1; simp at h1
      · refine List.Nodup.map_on (fun x hx y hy hxy => H.inj ?_) (Finset.nodup_toList T)
        have h1 := hf x (hTg' x hx)
        rw [hxy, hf y (hTg' y hy)] at h1
        exact (sub_right_injective h1).symm
    · rw [List.map_map]
      refine List.map_congr_left fun i hi => ?_
      simp only [Function.comp]
      rw [hf i (hTg' i hi), hi0, map_sub]; abel
    · intro c hc
      refine starP_lattice H hφ hg hl hab ha' hb' hTg' c fun i hi => ?_
      rw [H.inj (hi.trans hi0.symm)]; exact hc
  · left
    push Not at hgv
    exact fun c => starP_lattice H hφ hg hl hab ha' hb' hTg' c fun i hi => absurd hi (hgv i)

/-! ### The periodic lattice `Λ / nΛ`, and the conjecture -/

/-- The sublattice `n Λ` of periods. -/
def periods (Λ : AddSubgroup F) (n : ℕ) : AddSubgroup Λ := (nsmulAddMonoidHom (α := Λ) n).range

omit [InnerProductSpace ℝ F] in
/-- For `n ≥ 5` no nonzero vector of length at most `4` is a period. -/
lemma periods_large (hmin : ∀ x ∈ Λ, x ≠ 0 → 1 ≤ ‖x‖) [NormedSpace ℝ F] {n : ℕ} (hn : 5 ≤ n) (x : Λ)
    (hx : QuotientAddGroup.mk' (periods Λ n) x = 0) (hx4 : ‖(x : F)‖ ≤ 4) : x = 0 := by
  obtain ⟨y, rfl⟩ := (QuotientAddGroup.eq_zero_iff x).1 hx
  by_cases hy : y = 0
  · simp [hy]
  · exfalso
    have h1 := hmin y y.2 fun h => hy (Subtype.ext h)
    have h2 : ‖((nsmulAddMonoidHom n y : Λ) : F)‖ = n * ‖(y : F)‖ := by
      simp [← Nat.cast_smul_eq_nsmul ℝ, norm_smul]
    rw [h2] at hx4
    have : (5 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

omit [InnerProductSpace ℝ F] in
/-- A subgroup of a finite-dimensional space with nonzero vectors of length at least `1` is
finitely generated. -/
lemma fg_of_min [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hmin : ∀ x ∈ Λ, x ≠ 0 → 1 ≤ ‖x‖) :
    Module.Finite ℤ Λ := by
  have hd : DiscreteTopology Λ := by
    refine discreteTopology_of_isOpen_singleton_zero ?_
    rw [Metric.isOpen_singleton_iff]
    refine ⟨1, one_pos, fun y hy => ?_⟩
    by_contra h
    have := hmin y y.2 fun h' => h (Subtype.ext h')
    rw [dist_zero_right] at hy
    exact absurd hy (not_lt.2 this)
  have : DiscreteTopology (AddSubgroup.toIntSubmodule Λ) := hd
  exact instModuleFinite_of_discrete_submodule (AddSubgroup.toIntSubmodule Λ)

omit [InnerProductSpace ℝ F] in
/-- The periodic lattice is finite. -/
lemma finite_torus [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hmin : ∀ x ∈ Λ, x ≠ 0 → 1 ≤ ‖x‖)
    {n : ℕ} (hn : 5 ≤ n) : Finite (Λ ⧸ periods Λ n) := by
  have := fg_of_min hmin
  have hfg : AddGroup.FG Λ := Module.Finite.iff_addGroup_fg.1 this
  have : AddGroup.FG (Λ ⧸ periods Λ n) := inferInstance
  refine AddCommGroup.finite_of_fg_isAddTorsion _ fun x => ?_
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, by omega, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).2 ⟨y, rfl⟩

omit [InnerProductSpace ℝ F] [Fintype I] [DecidableEq I] in
/-- The coordination number is twice the number of chosen vectors. -/
lemma coordination [NormedSpace ℝ F] (H : Half Λ I) : Nat.card {x : Λ // ‖(x : F)‖ = 1} = 2 * Nat.card I := by
  let f : I ⊕ I → {x : Λ // ‖(x : F)‖ = 1} := Sum.elim (fun i => ⟨H.v i, H.norm_v i⟩)
    (fun i => ⟨-H.v i, by simp [H.norm_v i]⟩)
  have hf : Function.Bijective f := by
    constructor
    · rintro (i | i) (j | j) h
      · exact congrArg _ (H.inj (congrArg Subtype.val h))
      · exact absurd (congrArg Subtype.val h) (H.opp i j)
      · exact absurd (congrArg Subtype.val h).symm (H.opp j i)
      · exact congrArg _ (H.inj (neg_injective (congrArg Subtype.val h)))
    · rintro ⟨x, hx⟩
      obtain ⟨i, h | h⟩ := H.all x hx
      · exact ⟨Sum.inl i, Subtype.ext h.symm⟩
      · exact ⟨Sum.inr i, Subtype.ext h.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  by_cases h : Finite I
  · rw [Nat.card_sum]; ring
  · have := not_finite_iff_infinite.1 h
    simp

/-- `v` consists of three vectors `a, b, a + b`. -/
def IsTriangle (H : Half Λ I) : Prop := Fintype.card I = 3 ∧ ∃ i j k, H.v i + H.v j = H.v k

open scoped Classical in
omit [DecidableEq I] in
/-- **The conjecture of Godrèche and Bray.** On a lattice of coordination number at least `8`, in
any dimension, for every choice of half of the neighbours, every coupling and every period
`n ≥ 5`, no rates `w`, except `w = 0`, leave the Gibbs measure stationary. -/
theorem conjecture (hmin : ∀ x ∈ Λ, x ≠ 0 → 1 ≤ ‖x‖) (H : Half Λ I)
    (hz : 8 ≤ Nat.card {x : Λ // ‖(x : F)‖ = 1}) {K : ℝ} (hK : K ≠ 0) {n : ℕ} (hn : 5 ≤ n)
    [Fintype (Λ ⧸ periods Λ n)] {w : ℤˣ → (I → ℤˣ) → ℝ}
    (h : Stationary K (fun i => (H.v i : Λ ⧸ periods Λ n)) w) : ∀ t τ, w t τ = 0 := by
  classical
  rw [coordination H, Nat.card_eq_fintype_card] at hz
  exact no_directed_gibbs H (QuotientAddGroup.mk' (periods Λ n)) (periods_large hmin hn) hK
    (by omega) (by omega) h

open scoped Classical in
omit [DecidableEq I] in
/-- **Three and more dimensions.** If the chosen vectors span a space of dimension at least `3`,
whatever the coordination number, no nonzero rates leave the Gibbs measure stationary. -/
theorem three_dimensions (hmin : ∀ x ∈ Λ, x ≠ 0 → 1 ≤ ‖x‖) (H : Half Λ I)
    (hd : 3 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => (H.v i : F))))
    {K : ℝ} (hK : K ≠ 0) {n : ℕ} (hn : 5 ≤ n)
    [Fintype (Λ ⧸ periods Λ n)] {w : ℤˣ → (I → ℤˣ) → ℝ}
    (h : Stationary K (fun i => (H.v i : Λ ⧸ periods Λ n)) w) : ∀ t τ, w t τ = 0 := by
  classical
  refine no_directed_gibbs H (QuotientAddGroup.mk' (periods Λ n)) (periods_large hmin hn) hK
    (hd.trans (finrank_range_le_card _)) (fun h3 i j k hijk => ?_) h
  have hne : ∀ i, H.v i ≠ 0 := fun i h0 => by have := H.norm_v i; rw [h0] at this; simp at this
  have hik : i ≠ k := fun e => hne j (by simpa [e] using hijk)
  have hjk : j ≠ k := fun e => hne i (by simpa [e] using hijk)
  have hle : Submodule.span ℝ (Set.range fun i => (H.v i : F)) ≤
      Submodule.span ℝ (((univ.erase k).image fun i => (H.v i : F) : Finset F) : Set F) := by
    rw [Submodule.span_le]
    have hm : ∀ l, l ≠ k → (H.v l : F) ∈
        Submodule.span ℝ (((univ.erase k).image fun i => (H.v i : F) : Finset F) : Set F) :=
      fun l hl => Submodule.subset_span (by
        simp only [Finset.coe_image, Set.mem_image]; exact ⟨l, by simp [hl], rfl⟩)
    rintro _ ⟨l, rfl⟩
    by_cases hl : l = k
    · subst hl
      have : (H.v l : F) = H.v i + H.v j := by rw [← hijk]; rfl
      simp only [SetLike.mem_coe]
      rw [this]
      exact Submodule.add_mem _ (hm i hik) (hm j hjk)
    · exact hm l hl
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_span_finset_le_card (R := ℝ) ((univ.erase k).image fun i => (H.v i : F))
  have h4 : ((univ.erase k).image fun i => (H.v i : F)).card ≤ 2 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, h3]
  rw [Set.finrank] at h2
  omega

open scoped Classical in
omit [DecidableEq I] in
/-- **Classification.** Strictly positive rates that leave the Gibbs measure stationary exist
exactly when there are at most two vectors `v`, or three of the form `a, b, a + b` (the chain, the
square lattice and one kind of half of the triangular lattice). Otherwise not even nonzero real
rates exist. -/
theorem classification (hmin : ∀ x ∈ Λ, x ≠ 0 → 1 ≤ ‖x‖) (H : Half Λ I)
    {K : ℝ} (hK : K ≠ 0) {n : ℕ} (hn : 5 ≤ n) [Fintype (Λ ⧸ periods Λ n)] :
    ((∃ w : ℤˣ → (I → ℤˣ) → ℝ, (∀ t τ, 0 < w t τ) ∧
        Stationary K (fun i => (H.v i : Λ ⧸ periods Λ n)) w) ↔
      Fintype.card I ≤ 2 ∨ IsTriangle H) ∧
    ((∃ w : ℤˣ → (I → ℤˣ) → ℝ, (∃ t τ, w t τ ≠ 0) ∧
        Stationary K (fun i => (H.v i : Λ ⧸ periods Λ n)) w) ↔
      Fintype.card I ≤ 2 ∨ IsTriangle H) := by
  have hφ := periods_large hmin hn
  have A : (∃ w : ℤˣ → (I → ℤˣ) → ℝ, (∃ t τ, w t τ ≠ 0) ∧
        Stationary K (fun i => (H.v i : Λ ⧸ periods Λ n)) w) →
      Fintype.card I ≤ 2 ∨ IsTriangle H := by
    rintro ⟨w, ⟨t, τ, hw⟩, h⟩
    by_contra hcon
    push Not at hcon
    refine hw (no_directed_gibbs H (QuotientAddGroup.mk' (periods Λ n)) hφ hK (by omega)
      (fun h3 i j k hijk => hcon.2 ⟨h3, i, j, k, hijk⟩) h t τ)
  have B : Fintype.card I ≤ 2 ∨ IsTriangle H → ∃ w : ℤˣ → (I → ℤˣ) → ℝ, (∀ t τ, 0 < w t τ) ∧
        Stationary K (fun i => (H.v i : Λ ⧸ periods Λ n)) w := by
    intro h
    refine ⟨fun t τ => ∏ v, E K t (τ v), fun t τ => Finset.prod_pos fun v _ => E_pos _ _ _, ?_⟩
    refine exponential_works (fun v hv => ?_) (h.imp id ?_)
    · have h0 := hφ _ hv (by rw [H.norm_v]; norm_num)
      have h1 := H.norm_v v
      rw [h0] at h1; simp at h1
    · rintro ⟨h3, i, j, k, hijk⟩
      refine ⟨h3, i, j, k, ?_, ?_⟩
      · rintro rfl
        have h1 : ‖((H.v i + H.v i : Λ) : F)‖ = 1 := by rw [hijk, H.norm_v]
        push_cast at h1
        rw [← two_smul ℝ, norm_smul, H.norm_v] at h1
        norm_num at h1
      · rw [← hijk]; rfl
  exact ⟨⟨fun ⟨w, hw, h⟩ => A ⟨w, ⟨1, 1, (hw 1 1).ne'⟩, h⟩, B⟩,
    ⟨A, fun h => let ⟨w, hw, h'⟩ := B h; ⟨w, ⟨1, 1, (hw 1 1).ne'⟩, h'⟩⟩⟩

end Lattice

end DirectedIsing
#print axioms DirectedIsing.no_directed_gibbs
#print axioms DirectedIsing.conjecture
#print axioms DirectedIsing.three_dimensions
#print axioms DirectedIsing.classification
#print axioms DirectedIsing.finite_torus
