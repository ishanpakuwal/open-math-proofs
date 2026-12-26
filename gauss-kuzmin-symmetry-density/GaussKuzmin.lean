import Mathlib

/-! Singh–Zhang–Hildebrand, "An elementary characterization of the Gauss–Kuzmin measure"
(arXiv 2511.01992): Conjectures 4, 5(i) and 6. Almost no strings have a nontrivial Gauss–Kuzmin
symmetry. Everything is proved from the definition of the Gauss measure of a cylinder. -/

open MeasureTheory Filter

namespace GaussKuzmin

/-- The set of x ∈ (0,1) whose continued fraction begins with the given digits:
x starts with a, t when ⌊1/x⌋ = a and the fractional part of 1/x starts with t. -/
def Cyl : List ℕ → Set ℝ
  | [] => Set.Ioo 0 1
  | a :: t => {x | x ∈ Set.Ioo (0:ℝ) 1 ∧ ⌊1/x⌋ = a ∧ Int.fract (1/x) ∈ Cyl t}

/-- The Gauss–Kuzmin measure of that set. -/
noncomputable def PGK (l : List ℕ) : ℝ := (∫ x in Cyl l, 1/(1+x)) / Real.log 2

/-- convergent data (p, q, p', q') of a list, over any ring -/
def st {R : Type*} [Semiring R] : List R → R × R × R × R
  | [] => (0, 1, 1, 0)
  | a :: t => let s := st t; (s.2.1, a * s.2.1 + s.1, s.2.2.2, a * s.2.2.2 + s.2.2.1)

/-- χ = (p + q)(q' + q) -/
def chi {R : Type*} [Semiring R] (l : List R) : R :=
  ((st l).1 + (st l).2.1) * ((st l).2.2.2 + (st l).2.1)

/-! ### The measure of a cylinder -/

noncomputable def E (z : ℝ) : List ℕ → ℝ
  | [] => z
  | a :: t => 1/(a + E z t)

lemma E_mem {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) → 0 ≤ E z l ∧ E z l ≤ 1 := by
  intro l
  induction l with
  | nil => intro _; exact hz
  | cons a t ih =>
    intro h
    have h1 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha : (1:ℝ) ≤ a := by exact_mod_cast h a List.mem_cons_self
    simp only [E]
    refine ⟨by have := h1.1; positivity, ?_⟩
    rw [div_le_one (by linarith)]; linarith

lemma one_div_mem {a x u v : ℝ} (ha : 1 ≤ a) (hx : 0 < x) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u < 1/x - a ∧ 1/x - a < v) ↔ (1/(a+v) < x ∧ x < 1/(a+u)) := by
  have h1 : 0 < a + u := by linarith
  have h2 : 0 < a + v := by linarith
  rw [div_lt_iff₀ h2, lt_div_iff₀ h1, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hx, div_lt_iff₀ hx]
  constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> nlinarith

lemma Cyl_eq : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) →
    Cyl l = Set.Ioo (min (E 0 l) (E 1 l)) (max (E 0 l) (E 1 l)) := by
  intro l
  induction l with
  | nil => intro _; simp [Cyl, E]
  | cons a t ih =>
    intro h
    have ht := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h0 := E_mem (z := 0) (by norm_num) t ht
    have h1 := E_mem (z := 1) (by norm_num) t ht
    have ha : (1:ℝ) ≤ a := by exact_mod_cast h a List.mem_cons_self
    have hmin : 0 ≤ min (E 0 t) (E 1 t) := le_min h0.1 h1.1
    have hmax : max (E 0 t) (E 1 t) ≤ 1 := max_le h0.2 h1.2
    have hmax0 : 0 ≤ max (E 0 t) (E 1 t) := le_max_of_le_left h0.1
    have e1 : min (E 0 (a::t)) (E 1 (a::t)) = 1/(a + max (E 0 t) (E 1 t)) := by
      simp only [E]
      rcases le_total (E 0 t) (E 1 t) with h | h
      · rw [max_eq_right h, min_eq_right]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
      · rw [max_eq_left h, min_eq_left]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have e2 : max (E 0 (a::t)) (E 1 (a::t)) = 1/(a + min (E 0 t) (E 1 t)) := by
      simp only [E]
      rcases le_total (E 0 t) (E 1 t) with h | h
      · rw [min_eq_left h, max_eq_left]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
      · rw [min_eq_right h, max_eq_right]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
    rw [e1, e2]
    ext x
    simp only [Cyl, Set.mem_setOf_eq, ih ht, Set.mem_Ioo]
    constructor
    · rintro ⟨hx, hf, h3, h4⟩
      have : Int.fract (1/x) = 1/x - a := by rw [Int.fract, hf]; simp
      rw [this] at h3 h4
      exact (one_div_mem ha hx.1 hmin hmax0).mp ⟨h3, h4⟩
    · rintro ⟨h3, h4⟩
      have hx : 0 < x := lt_trans (by positivity) h3
      have h5 := (one_div_mem ha hx hmin hmax0).mpr ⟨h3, h4⟩
      have hf : ⌊1/x⌋ = a := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [h5.1, h5.2]
      have hfr : Int.fract (1/x) = 1/x - a := by rw [Int.fract, hf]; simp
      refine ⟨⟨hx, ?_⟩, hf, by rw [hfr]; exact h5.1, by rw [hfr]; exact h5.2⟩
      refine lt_of_lt_of_le h4 ?_
      rw [div_le_one (by linarith)]; linarith

lemma integral_Ioo {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ∫ x in Set.Ioo u v, 1/(1+x) = Real.log (1+v) - Real.log (1+u) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huv]
  rw [intervalIntegral.integral_comp_add_left (fun x => 1/x) 1, integral_one_div_of_pos (by linarith) (by linarith),
    Real.log_div (by linarith) (by linarith)]

lemma PGK_eq (l : List ℕ) (h : ∀ a ∈ l, 1 ≤ a) :
    PGK l = |Real.log ((1 + E 1 l)/(1 + E 0 l))| / Real.log 2 := by
  have h0 := E_mem (z := 0) (by norm_num) l h
  have h1 := E_mem (z := 1) (by norm_num) l h
  rw [PGK, Cyl_eq l h, integral_Ioo (le_min h0.1 h1.1) (min_le_max), Real.log_div (by linarith) (by linarith)]
  congr 1
  rcases le_total (E 0 l) (E 1 l) with hh | hh
  · rw [max_eq_right hh, min_eq_left hh, abs_of_nonneg]
    exact sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  · rw [max_eq_left hh, min_eq_right hh, abs_of_nonpos, neg_sub]
    exact sub_nonpos.mpr (Real.log_le_log (by linarith) (by linarith))

/-- real version of the list -/
def re (l : List ℕ) : List ℝ := l.map (fun a : ℕ => (a:ℝ))

lemma st_facts : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) →
    let s := st (re l)
    0 ≤ s.1 ∧ 1 ≤ s.2.1 ∧ 0 ≤ s.2.2.1 ∧ 0 ≤ s.2.2.2 ∧ 1 ≤ s.2.2.1 + s.2.2.2 ∧
    E 0 l = s.1 / s.2.1 ∧ E 1 l = (s.1 + s.2.2.1)/(s.2.1 + s.2.2.2) ∧
    s.2.2.1 * s.2.1 - s.2.2.2 * s.1 = (-1)^l.length := by
  intro l
  induction l with
  | nil => intro _; simp [re, st, E]
  | cons a t ih =>
    intro h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha : (1:ℝ) ≤ a := by exact_mod_cast h a List.mem_cons_self
    have hr : re (a::t) = (a:ℝ) :: re t := rfl
    simp only [hr, st, E]
    set s := st (re t)
    refine ⟨by linarith, by nlinarith, h4, by positivity, by nlinarith, ?_, ?_, ?_⟩
    · rw [h6]; field_simp
    · rw [h7]
      have : s.2.1 + s.2.2.2 ≠ 0 := by positivity
      field_simp; ring
    · rw [List.length_cons, pow_succ, ← h8]; ring

lemma ratio_eq (l : List ℕ) (h : ∀ a ∈ l, 1 ≤ a) :
    0 < chi (re l) ∧ 0 < (1 + E 1 l)/(1 + E 0 l) ∧
    (1 + E 1 l)/(1 + E 0 l) = 1 + (-1)^l.length / chi (re l) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := st_facts l h
  have h0' := E_mem (z := 0) (by norm_num) l h
  have h1' := E_mem (z := 1) (by norm_num) l h
  have hc : 0 < chi (re l) := by unfold chi; positivity
  refine ⟨hc, div_pos (by linarith) (by linarith), ?_⟩
  rw [h6, h7, ← h8]
  unfold chi at hc ⊢
  set s := st (re l)
  have a1 : s.2.1 + s.2.2.2 ≠ 0 := by positivity
  have a2 : s.2.1 ≠ 0 := by positivity
  have a3 : s.1 + s.2.1 ≠ 0 := by positivity
  have a4 : s.2.2.2 + s.2.1 ≠ 0 := by positivity
  have a5 : 1 + s.1 / s.2.1 ≠ 0 := by positivity
  rw [div_eq_iff a5]
  field_simp
  ring

/-- Lemmas 2.5 and 5.2 of the paper: for strings of the same length, equal measure means equal χ. -/
theorem chi_eq_of_PGK_eq (l m : List ℕ) (hl : ∀ a ∈ l, 1 ≤ a) (hm : ∀ a ∈ m, 1 ≤ a)
    (hlen : l.length = m.length) (h : PGK l = PGK m) : chi (re l) = chi (re m) := by
  rw [PGK_eq l hl, PGK_eq m hm, div_left_inj' (Real.log_pos (by norm_num)).ne'] at h
  obtain ⟨c1, p1, r1⟩ := ratio_eq l hl
  obtain ⟨c2, p2, r2⟩ := ratio_eq m hm
  rw [r1] at p1 h; rw [r2] at p2 h
  rw [← hlen] at p2 h
  have key : (1:ℝ) + (-1)^l.length / chi (re l) = 1 + (-1)^l.length / chi (re m) := by
    clear r1 r2
    have hs := neg_one_pow_eq_or ℝ l.length
    generalize chi (re l) = c at *
    generalize chi (re m) = d at *
    generalize (-1:ℝ)^l.length = s at *
    refine Real.log_injOn_pos (Set.mem_Ioi.mpr p1) (Set.mem_Ioi.mpr p2) ?_
    have q1 : 0 < 1 / c := by positivity
    have q2 : 0 < 1 / d := by positivity
    rcases hs with rfl | rfl
    · rwa [abs_of_nonneg (Real.log_nonneg (by linarith)),
        abs_of_nonneg (Real.log_nonneg (by linarith))] at h
    · have e1 : -1 / c = -(1 / c) := by ring
      have e2 : -1 / d = -(1 / d) := by ring
      rw [abs_of_nonpos (Real.log_nonpos p1.le (by linarith)),
        abs_of_nonpos (Real.log_nonpos p2.le (by linarith))] at h
      linarith
  have h2 : (-1:ℝ)^l.length / chi (re l) = (-1)^l.length / chi (re m) := by linarith
  have hne : (-1:ℝ)^l.length ≠ 0 := by positivity
  field_simp at h2
  linarith

/-! ### χ as a polynomial -/

lemma st_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (l : List R) :
    st (l.map f) = (f (st l).1, f (st l).2.1, f (st l).2.2.1, f (st l).2.2.2) := by
  induction l with
  | nil => simp [st]
  | cons a t ih => simp [st, ih]

lemma chi_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (l : List R) :
    chi (l.map f) = f (chi l) := by
  simp [chi, st_map]

open MvPolynomial in
/-- F_σ = χ(σ a) - χ(a), a polynomial in the digits. -/
noncomputable def F {n : ℕ} (σ : Equiv.Perm (Fin n)) : MvPolynomial (Fin n) ℤ :=
  chi (List.ofFn fun i => X (σ i)) - chi (List.ofFn fun i => (X i : MvPolynomial (Fin n) ℤ))

open MvPolynomial in
lemma st_deg {n : ℕ} : ∀ l : List (Fin n), let s := st (l.map fun i => (X i : MvPolynomial (Fin n) ℤ))
    s.1.totalDegree ≤ l.length ∧ s.2.1.totalDegree ≤ l.length ∧
    s.2.2.1.totalDegree ≤ l.length ∧ s.2.2.2.totalDegree ≤ l.length := by
  intro l
  induction l with
  | nil => simp [st]
  | cons a t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [List.map_cons, st, List.length_cons]
    have aux : ∀ p q : MvPolynomial (Fin n) ℤ, p.totalDegree ≤ t.length → q.totalDegree ≤ t.length →
        (X a * p + q).totalDegree ≤ t.length + 1 := by
      intro p q hp hq
      refine (totalDegree_add _ _).trans (max_le ?_ (by omega))
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]; omega
    exact ⟨by omega, aux _ _ h2 h1, by omega, aux _ _ h4 h3⟩

open MvPolynomial in
lemma F_deg {n : ℕ} (σ : Equiv.Perm (Fin n)) : (F σ).totalDegree ≤ 2 * n := by
  have key : ∀ l : List (Fin n), (chi (l.map fun i => (X i : MvPolynomial (Fin n) ℤ))).totalDegree ≤ 2 * l.length := by
    intro l
    obtain ⟨h1, h2, h3, h4⟩ := st_deg l
    refine (totalDegree_mul _ _).trans ?_
    have := (totalDegree_add _ _).trans (max_le h1 h2)
    have := (totalDegree_add _ _).trans (max_le h4 h2)
    omega
  have a := key (List.ofFn σ)
  have b := key (List.ofFn id)
  rw [List.map_ofFn, List.length_ofFn] at a b
  exact (totalDegree_sub _ _).trans (max_le a b)

lemma F_eval {n : ℕ} (σ : Equiv.Perm (Fin n)) {R : Type*} [CommRing R] (a : Fin n → R) :
    MvPolynomial.aeval a (F σ) = chi (List.ofFn (a ∘ σ)) - chi (List.ofFn a) := by
  have h : ∀ l : List (MvPolynomial (Fin n) ℤ), MvPolynomial.aeval a (chi l) = chi (l.map (MvPolynomial.aeval a)) := by
    intro l; exact (chi_map (MvPolynomial.aeval a : MvPolynomial (Fin n) ℤ →ₐ[ℤ] R).toRingHom l).symm
  rw [F, map_sub, h, h, List.map_ofFn, List.map_ofFn]
  congr 3 <;> funext i <;> simp

/-! ### The key lemma: F_σ ≠ 0 unless σ is the identity or the reversal

With a_i = 1/x_i the quantity χ(a) (x₁⋯xₙ)² becomes a polynomial χ' in the x_i, which can be
evaluated at points where all but two of the x_i vanish. -/

def st' : List ℝ → ℝ × ℝ × ℝ × ℝ
  | [] => (0, 1, 1, 0)
  | x :: t => let s := st' t; (x * s.2.1, s.2.1 + x * s.1, x * s.2.2.2, s.2.2.2 + x * s.2.2.1)

def chi' (l : List ℝ) : ℝ := ((st' l).1 + (st' l).2.1) * ((st' l).2.2.2 + (st' l).2.1)

lemma st'_eq (l : List ℝ) (h : ∀ x ∈ l, x ≠ 0) :
    st' l = (l.prod * (st (l.map (·⁻¹))).1, l.prod * (st (l.map (·⁻¹))).2.1,
      l.prod * (st (l.map (·⁻¹))).2.2.1, l.prod * (st (l.map (·⁻¹))).2.2.2) := by
  induction l with
  | nil => simp [st, st']
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    rw [st', ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp only [List.map_cons, st, List.prod_cons, Prod.mk.injEq]
    refine ⟨by ring, by field_simp, by ring, by field_simp⟩

lemma chi'_eq (l : List ℝ) (h : ∀ x ∈ l, x ≠ 0) : chi' l = l.prod^2 * chi (l.map (·⁻¹)) := by
  rw [chi', st'_eq l h, chi]; ring

lemma st'_cont (l : List (ℝ → ℝ)) (h : ∀ f ∈ l, Continuous f) :
    Continuous fun t => st' (l.map fun f => f t) := by
  induction l with
  | nil => simp only [List.map_nil]; exact continuous_const
  | cons f l ih =>
    have h1 := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    have h2 := h f List.mem_cons_self
    simp only [List.map_cons, st']
    fun_prop

lemma chi'_cont {n : ℕ} (f : Fin n → ℝ → ℝ) (h : ∀ i, Continuous (f i)) :
    Continuous fun t => chi' (List.ofFn fun i => f i t) := by
  have h1 := st'_cont (List.ofFn f) (by intro g hg; rw [List.mem_ofFn] at hg; obtain ⟨i, rfl⟩ := hg; exact h i)
  have e : ∀ t, (List.ofFn f).map (fun g => g t) = List.ofFn fun i => f i t := by
    intro t; rw [List.map_ofFn]; rfl
  simp only [e] at h1
  unfold chi'; fun_prop

/-- the point with x_j = x_k = 2 and all other coordinates 0 -/
def pt {n : ℕ} (j k : Fin n) (i : Fin n) : ℝ := if i = j ∨ i = k then 2 else 0

lemma chi'_invariant {n : ℕ} (σ : Equiv.Perm (Fin n)) (hF : F σ = 0) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    chi' (List.ofFn (x ∘ σ)) = chi' (List.ofFn x) := by
  let g : Fin n → ℝ → ℝ := fun i t => x i + t
  have hg : ∀ i, Continuous (g i) := fun i => by fun_prop
  have c1 := chi'_cont (fun i => g (σ i)) (fun i => hg _)
  have c2 := chi'_cont g hg
  have hpos : ∀ t : ℝ, 0 < t → chi' (List.ofFn fun i => g (σ i) t) = chi' (List.ofFn fun i => g i t) := by
    intro t ht
    have hne : ∀ i, g i t ≠ 0 := fun i => by have := hx i; simp only [g]; positivity
    rw [chi'_eq _ (by intro y hy; rw [List.mem_ofFn] at hy; obtain ⟨i, rfl⟩ := hy; exact hne _),
      chi'_eq _ (by intro y hy; rw [List.mem_ofFn] at hy; obtain ⟨i, rfl⟩ := hy; exact hne _)]
    have e1 : (List.ofFn fun i => g (σ i) t).prod = (List.ofFn fun i => g i t).prod := by
      rw [List.prod_ofFn, List.prod_ofFn]; exact Equiv.prod_comp σ (fun i => g i t)
    have e2 := F_eval σ (fun i => (g i t)⁻¹)
    rw [hF, map_zero] at e2
    rw [e1, List.map_ofFn, List.map_ofFn]
    congr 1
    exact (sub_eq_zero.mp e2.symm)
  have h1 := (c1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h2 := (c2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h3 := tendsto_nhds_unique (h1.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hpos t ht)) h2
  simpa [g, Function.comp_def] using h3

lemma st'_zeros (m : ℕ) (l : List ℝ) : st' (List.replicate (m+1) 0 ++ l) = (0, (st' l).2.1, 0, (st' l).2.2.2) := by
  induction m with
  | zero => simp [st']
  | succ m ih => rw [List.replicate_succ, List.cons_append, st', ih]; simp

lemma ofFn_pt {n : ℕ} (j k : Fin n) (h : j < k) : List.ofFn (pt j k) =
    List.replicate j 0 ++ (2 :: (List.replicate (k - j - 1) 0 ++ (2 :: List.replicate (n - k - 1) 0))) := by
  have hk := k.2
  have hjk : (j:ℕ) < k := h
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    rw [List.length_ofFn] at h1
    rw [List.getElem_ofFn]
    simp only [pt, Fin.ext_iff, List.getElem_append, List.getElem_cons, List.getElem_replicate, List.length_replicate]
    split_ifs <;> first | rfl | omega

/-- decoding adjacency: the value is at least 25 exactly for neighbouring positions -/
lemma chi'_pt {n : ℕ} (hn : 3 ≤ n) (j k : Fin n) (h : j < k) :
    25 ≤ chi' (List.ofFn (pt j k)) ↔ (k:ℕ) = j + 1 := by
  have hk := k.2
  have hjk : (j:ℕ) < k := h
  rw [ofFn_pt j k h]
  have hr : List.replicate (n - k - 1) (0:ℝ) = List.replicate (n - k - 1) 0 ++ [] := by simp
  rw [hr]
  obtain hj | ⟨a, hj⟩ : (j:ℕ) = 0 ∨ ∃ a, (j:ℕ) = a + 1 := by
    rcases Nat.eq_zero_or_pos (j:ℕ) with h | h
    · exact .inl h
    · exact .inr ⟨j-1, by omega⟩
  all_goals
    obtain hm | ⟨b, hm⟩ : (k:ℕ) - j - 1 = 0 ∨ ∃ b, (k:ℕ) - j - 1 = b + 1 := by
      rcases Nat.eq_zero_or_pos ((k:ℕ) - j - 1) with h | h
      · exact .inl h
      · exact .inr ⟨(k:ℕ)-j-1-1, by omega⟩
  all_goals
    obtain hc | ⟨c, hc⟩ : n - k - 1 = 0 ∨ ∃ c, n - k - 1 = c + 1 := by
      rcases Nat.eq_zero_or_pos (n - k - 1) with h | h
      · exact .inl h
      · exact .inr ⟨n-k-1-1, by omega⟩
  · omega
  all_goals
    unfold chi'
    rw [hm, hc, hj]
    simp only [List.replicate_zero, List.nil_append, st', st'_zeros]
    norm_num
    try omega

/-- A permutation of 0..n-1 that maps neighbours to neighbours is the identity or the reversal. -/
lemma path_auto {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : ∀ i k : Fin n, (k:ℕ) = i + 1 →
    ((σ k : ℕ) = σ i + 1 ∨ (σ i : ℕ) = σ k + 1)) : σ = 1 ∨ σ = Fin.revPerm := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · left; ext i; have := i.2; have := (σ i).2; simp; omega
  let s : ℕ → ℕ := fun i => if hi : i < n then σ ⟨i, hi⟩ else 0
  have hs : ∀ i (hi : i < n), s i = σ ⟨i, hi⟩ := fun i hi => by simp [s, hi]
  have hlt : ∀ i, i < n → s i < n := fun i hi => by rw [hs i hi]; exact (σ _).2
  have hstep : ∀ i, i + 1 < n → s (i+1) = s i + 1 ∨ s i = s (i+1) + 1 := by
    intro i hi; rw [hs i (by omega), hs (i+1) hi]; exact h ⟨i, _⟩ ⟨i+1, _⟩ rfl
  have hinj : ∀ i j, i < n → j < n → s i = s j → i = j := by
    intro i j hi hj he; rw [hs i hi, hs j hj] at he
    simpa using σ.injective (Fin.ext he)
  rcases hstep 0 (by omega) with h0 | h0
  · left
    have key : ∀ i, i + 1 < n → s (i+1) = s i + 1 := by
      intro i
      induction i with
      | zero => intro _; exact h0
      | succ i ih =>
        intro hi
        rcases hstep (i+1) hi with h1 | h1
        · exact h1
        · have := ih (by omega); have := hinj i (i+1+1) (by omega) hi (by omega); omega
    have key2 : ∀ i, i < n → s i = s 0 + i := by
      intro i; induction i with
      | zero => intro _; rfl
      | succ i ih => intro hi; rw [key i hi, ih (by omega)]; ring
    have h00 : s 0 = 0 := by have := key2 (n-1) (by omega); have := hlt (n-1) (by omega); omega
    ext i; have := key2 i i.2; rw [hs i i.2] at this; simp only [Fin.eta] at this; simp; omega
  · right
    have key : ∀ i, i + 1 < n → s i = s (i+1) + 1 := by
      intro i
      induction i with
      | zero => intro _; exact h0
      | succ i ih =>
        intro hi
        rcases hstep (i+1) hi with h1 | h1
        · have := ih (by omega); have := hinj i (i+1+1) (by omega) hi (by omega); omega
        · exact h1
    have key2 : ∀ i, i < n → s i + i = s 0 := by
      intro i; induction i with
      | zero => intro _; rfl
      | succ i ih => intro hi; have := key i hi; have := ih (by omega); omega
    have h00 : s 0 = n - 1 := by have := key2 (n-1) (by omega); have := hlt 0 (by omega); omega
    ext i; have := key2 i i.2; rw [hs i i.2] at this; simp only [Fin.eta] at this
    simp only [Fin.revPerm_apply, Fin.val_rev]; omega

theorem F_ne_zero {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (h1 : σ ≠ 1) (h2 : σ ≠ Fin.revPerm) :
    F σ ≠ 0 := by
  intro hF
  rcases path_auto σ.symm (by
    intro i k hik
    have hlt : i < k := by rw [Fin.lt_def]; omega
    have hv := chi'_invariant σ hF (pt i k) (fun a => by unfold pt; split_ifs <;> norm_num)
    have h25 := (chi'_pt hn i k hlt).mpr hik
    rw [← hv] at h25
    have hcomp : pt i k ∘ σ = pt (σ.symm i) (σ.symm k) := by
      funext a; simp only [pt, Function.comp, Equiv.eq_symm_apply]
    rw [hcomp] at h25
    rcases lt_or_gt_of_ne (fun h => hlt.ne (σ.symm.injective h) : σ.symm i ≠ σ.symm k) with h | h
    · exact .inl ((chi'_pt hn _ _ h).mp h25)
    · have hs : pt (σ.symm i) (σ.symm k) = pt (σ.symm k) (σ.symm i) := by
        funext a; simp only [pt, or_comm]
      rw [hs] at h25
      exact .inr ((chi'_pt hn _ _ h).mp h25)) with h | h
  · apply h1; rw [← Equiv.symm_symm σ, h]; rfl
  · apply h2; rw [← Equiv.symm_symm σ, h]; ext a; simp

/-! ### Counting -/

/-- a has a nontrivial symmetry: some rearrangement, different from a and from its reversal, has the
same Gauss–Kuzmin measure. -/
def HasSymmetry {n : ℕ} (a : Fin n → ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), a ∘ σ ≠ a ∧ a ∘ σ ≠ a ∘ Fin.rev ∧ PGK (List.ofFn (a ∘ σ)) = PGK (List.ofFn a)

open Classical in
/-- the strings in {1,…,N}ⁿ with a nontrivial symmetry -/
noncomputable def Sym (n N : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.Icc 1 N).filter HasSymmetry

lemma zeros_card {n : ℕ} (hn : 0 < n) (p : MvPolynomial (Fin n) ℤ) (hp : p ≠ 0) (N : ℕ) (hN : 0 < N) :
    ((Fintype.piFinset fun _ : Fin n => Finset.Icc 1 N).filter
      fun a => MvPolynomial.eval (fun i => (a i : ℤ)) p = 0).card ≤ p.totalDegree * N^(n-1) := by
  let S : Finset ℤ := (Finset.Icc 1 N).image (fun a : ℕ => (a:ℤ))
  have hS : S.card = N := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega
  have h := MvPolynomial.schwartz_zippel_totalDegree hp S
  rw [hS] at h
  have h2 : ((Fintype.piFinset fun _ : Fin n => Finset.Icc 1 N).filter
      fun a => MvPolynomial.eval (fun i => (a i : ℤ)) p = 0).card ≤
      ((Fintype.piFinset fun _ : Fin n => S).filter fun f => MvPolynomial.eval f p = 0).card := by
    apply Finset.card_le_card_of_injOn (fun a i => (a i : ℤ))
    · intro a ha
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Fintype.mem_piFinset] at ha ⊢
      exact ⟨fun i => Finset.mem_image_of_mem _ (ha.1 i), ha.2⟩
    · intro a _ b _ hab
      funext i; have := congrFun hab i; simpa using this
  refine h2.trans ?_
  have hNq : (0:ℚ≥0) < N := by exact_mod_cast hN
  rw [div_le_div_iff₀ (by positivity) hNq] at h
  have h3 : ((Fintype.piFinset fun _ : Fin n => S).filter fun f => MvPolynomial.eval f p = 0).card * N ≤
      p.totalDegree * N^n := by exact_mod_cast h
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  rw [pow_succ, ← mul_assoc] at h3
  exact Nat.le_of_mul_le_mul_right h3 hN

/-- The number of strings in {1,…,N}ⁿ with a nontrivial symmetry is at most n!·2n·N^(n-1). -/
theorem card_Sym_le {n : ℕ} (hn : 3 ≤ n) (N : ℕ) : (Sym n N).card ≤ n.factorial * (2 * n * N^(n-1)) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : Sym n 0 = ∅ := by
      rw [Sym, Finset.filter_eq_empty_iff]; intro a ha
      rw [Fintype.mem_piFinset] at ha; have := ha ⟨0, by omega⟩; simp at this
    rw [this]; simp
  let G := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => F σ ≠ 0
  have hsub : Sym n N ⊆ G.biUnion fun σ => (Fintype.piFinset fun _ : Fin n => Finset.Icc 1 N).filter
      fun a => MvPolynomial.eval (fun i => (a i : ℤ)) (F σ) = 0 := by
    intro a ha
    rw [Sym, Finset.mem_filter] at ha
    obtain ⟨hbox, σ, h1, h2, h3⟩ := ha
    have hge : ∀ i, 1 ≤ a i := fun i => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hbox i)).1
    have hne := F_ne_zero hn σ (by rintro rfl; exact h1 rfl) (by rintro rfl; exact h2 rfl)
    refine Finset.mem_biUnion.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, Finset.mem_filter.mpr ⟨hbox, ?_⟩⟩
    have hc := chi_eq_of_PGK_eq _ _ (by intro y hy; rw [List.mem_ofFn] at hy; obtain ⟨i, rfl⟩ := hy; exact hge _)
      (by intro y hy; rw [List.mem_ofFn] at hy; obtain ⟨i, rfl⟩ := hy; exact hge _) (by simp) h3
    have e1 := F_eval σ (fun i => (a i : ℤ))
    have e0 : MvPolynomial.eval (fun i => (a i : ℤ)) (F σ) = MvPolynomial.aeval (fun i => (a i : ℤ)) (F σ) := by
      rw [← MvPolynomial.coe_aeval_eq_eval]; rfl
    have m : ∀ b : Fin n → ℕ, chi (re (List.ofFn b)) = ((chi (List.ofFn fun i => (b i : ℤ)) : ℤ) : ℝ) := by
      intro b
      have := chi_map (Int.castRingHom ℝ) (List.ofFn fun i => (b i : ℤ))
      rw [List.map_ofFn] at this
      simpa [re, List.map_ofFn, Function.comp_def] using this
    rw [m, m] at hc
    have hc' := Int.cast_injective hc
    rw [e0, e1, sub_eq_zero]
    exact hc'
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  refine (Finset.sum_le_card_nsmul G _ (2 * n * N^(n-1)) ?_).trans ?_
  · intro σ hσ
    exact (zeros_card (by omega) _ (Finset.mem_filter.mp hσ).2 N hN).trans (Nat.mul_le_mul_right _ (F_deg σ))
  · rw [smul_eq_mul]
    apply Nat.mul_le_mul_right
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- **Conjecture 4** (for every n ≥ 3): the proportion of strings in {1,…,N}ⁿ with a nontrivial
symmetry tends to 0. -/
theorem conjecture_4 {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun N : ℕ => ((Sym n N).card : ℝ) / (N:ℝ)^n) atTop (nhds 0) := by
  have h0 : Tendsto (fun N : ℕ => ((n.factorial * (2*n) : ℕ) : ℝ) / N) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ h0
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h := card_Sym_le hn N
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  rw [div_le_div_iff₀ (by positivity) hNR]
  have h' : ((Sym n N).card : ℝ) ≤ n.factorial * (2 * n * N^(n-1)) := by exact_mod_cast h
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  rw [Nat.add_sub_cancel] at h'
  calc ((Sym (m+1) N).card : ℝ) * N ≤ ((m+1).factorial * (2 * ((m+1 : ℕ):ℝ) * N^m)) * N :=
        mul_le_mul_of_nonneg_right h' hNR.le
    _ = _ := by push_cast; ring

open Classical in
/-- the increasing tuples a₁ < ⋯ < aₙ ≤ N some permutation of which has a nontrivial symmetry;
f(N,n) is their number -/
noncomputable def Tup (n N : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.Icc 1 N).filter
    fun a => StrictMono a ∧ ∃ ρ : Equiv.Perm (Fin n), HasSymmetry (a ∘ ρ)

lemma card_Tup_le (n N : ℕ) : (Tup n N).card ≤ (Sym n N).card := by
  classical
  have h : ∀ a ∈ Tup n N, ∃ ρ : Equiv.Perm (Fin n), HasSymmetry (a ∘ ρ) := by
    intro a ha; rw [Tup, Finset.mem_filter] at ha; exact ha.2.2
  choose! ρ hρ using h
  apply Finset.card_le_card_of_injOn (fun a => a ∘ ρ a)
  · intro a ha
    have ha' := ha
    rw [Finset.mem_coe, Tup, Finset.mem_filter, Fintype.mem_piFinset] at ha'
    rw [Finset.mem_coe, Sym, Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i => ha'.1 _, hρ a ha⟩
  · intro a ha b hb hab
    rw [Finset.mem_coe, Tup, Finset.mem_filter] at ha hb
    have hr : Set.range a = Set.range b := by
      rw [← (ρ a).surjective.range_comp a, ← (ρ b).surjective.range_comp b]; exact congrArg Set.range hab
    exact (ha.2.1.range_inj_of_wellFoundedLT hb.2.1).mp hr

/-- **Conjecture 6** (for every n ≥ 3), and **Conjecture 5(i)** as the case n = 4:
δ(N,n) = f(N,n)/C(N,n) tends to 0. -/
theorem conjecture_6 {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun N : ℕ => ((Tup n N).card : ℝ) / (N.choose n : ℝ)) atTop (nhds 0) := by
  have h0 : Tendsto (fun N : ℕ => ((n.factorial * (2*n) * n.factorial * 2^n : ℕ) : ℝ) / N) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ h0
  filter_upwards [eventually_ge_atTop (2*n)] with N hN
  have h := (card_Tup_le n N).trans (card_Sym_le hn N)
  have hNR : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hch : 0 < N.choose n := Nat.choose_pos (by omega)
  have h2 : N^n ≤ 2^n * (n.factorial * N.choose n) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    have h3 := Nat.pow_sub_le_descFactorial N n
    calc N^n ≤ (2 * (N + 1 - n))^n := Nat.pow_le_pow_left (by omega) n
      _ = 2^n * (N+1-n)^n := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ h3
  rw [div_le_div_iff₀ (by exact_mod_cast hch) hNR]
  have h4 : (Tup n N).card * N ≤ n.factorial * (2*n) * n.factorial * 2^n * N.choose n := by
    calc (Tup n N).card * N ≤ n.factorial * (2 * n * N^(n-1)) * N := Nat.mul_le_mul_right _ h
      _ = n.factorial * (2*n) * N^n := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
          rw [Nat.add_sub_cancel, pow_succ]; ring
      _ ≤ n.factorial * (2*n) * (2^n * (n.factorial * N.choose n)) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  exact_mod_cast h4

end GaussKuzmin

#print axioms GaussKuzmin.conjecture_4
#print axioms GaussKuzmin.conjecture_6
