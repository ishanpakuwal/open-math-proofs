import Mathlib

/-!
# The stringy grid recursion of Bartsch–Kampf–Podivín–Stalknecht (arXiv 2508.20161)

AI-assisted proof (Claude).

The diagonal inverse stringy KLT kernel `m_n^{α'}(𝟙|𝟙)` is, by Mizera (arXiv 1610.04230 §2.2,
proved in arXiv 1706.08527 Lemma 1, as cited by the paper itself), the sum over all dissections of
the `n`-gon into cells with an odd number of vertices, a chord `ab` giving `u_{ab} = cot(πα'X_{ab})`
and a `(2p+1)`-gon cell giving the Catalan number `C_{p-1}`. That identification is cited, not
formalized here. Everything below it is proved:

* `mz` : Mizera's diagram sum, organised by the cell that contains the edge `f 0 — f (m-1)`.
* `mz_eq_mb` : it satisfies the cubic Berends–Giele type recursion `mb`.
* `check_m4`, `check_m5` : the paper's printed formulas (eq. invKLTex); `check_m6` : six points.
* `mb_pd` (derivative factorization), `mb_rot` (rotation), `vertex`, `interp`, `main_u`.
* `main_mz` : the conjectured recursion (End Matter, eq. trp-recursion-stringy) in the `u`.
* `main_X` : the same in the `X`, with `cot(πα'X)` and the shift `X_{2j} → X_{2j} − X_{2i}`.
-/
open MvPolynomial

namespace Stringy

abbrev Mv := MvPolynomial (ℕ × ℕ) ℂ

/-- the key of an unordered pair of labels -/
def key (a b : ℕ) : ℕ × ℕ := (min a b, max a b)

lemma key_comm (a b : ℕ) : key a b = key b a := by
  unfold key; rw [min_comm, max_comm]

lemma key_eq_iff {a b c d : ℕ} (h : key a b = key c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold key at h; simp only [Prod.mk.injEq] at h; omega

noncomputable def V (a b : ℕ) : Mv := X (key a b)

/-- The cubic (Berends–Giele type) recursion. A polygon is given by its number of
vertices `m` and its labels `f 0, …, f (m-1)` in cyclic order. -/
noncomputable def mb (m : ℕ) (f : ℕ → ℕ) : Mv :=
  if _h : m ≤ 3 then 1 else
      V (f 1) (f (m-1)) * mb (m-1) (fun i => f (i+1))
      + V (f 0) (f (m-2)) * mb (m-1) f
      + ∑ j ∈ (Finset.Ico 2 (m-2)).attach,
          (V (f 0) (f j.1) * V (f j.1) (f (m-1)) + 1)
            * mb (j.1+1) f * mb (m-j.1) (fun i => f (i+j.1))
termination_by m
decreasing_by
  all_goals simp_wf
  all_goals (try have := j.2; simp only [Finset.mem_Ico] at this)
  all_goals omega

lemma mb_small (m : ℕ) (f : ℕ → ℕ) (h : m ≤ 3) : mb m f = 1 := by
  rw [mb]; simp [h]

lemma mb_rec (m : ℕ) (f : ℕ → ℕ) (h : 4 ≤ m) : mb m f =
      V (f 1) (f (m-1)) * mb (m-1) (fun i => f (i+1))
      + V (f 0) (f (m-2)) * mb (m-1) f
      + ∑ j ∈ Finset.Ico 2 (m-2),
          (V (f 0) (f j) * V (f j) (f (m-1)) + 1)
            * mb (j+1) f * mb (m-j) (fun i => f (i+j)) := by
  rw [mb, dif_neg (by omega)]
  congr 1
  exact Finset.sum_attach (Finset.Ico 2 (m-2))
    (fun j => (V (f 0) (f j) * V (f j) (f (m-1)) + 1)
            * mb (j+1) f * mb (m-j) (fun i => f (i+j)))

/-- `mb` only depends on the labels of the polygon -/
lemma mb_congr (m : ℕ) (f g : ℕ → ℕ) (h : ∀ i < m, f i = g i) : mb m f = mb m g := by
  induction' m using Nat.strong_induction_on with m ih generalizing f g
  by_cases h3 : m ≤ 3
  · rw [mb_small _ _ h3, mb_small _ _ h3]
  rw [mb_rec m f (by omega), mb_rec m g (by omega)]
  have e1 : V (f 1) (f (m-1)) = V (g 1) (g (m-1)) := by rw [h 1 (by omega), h (m-1) (by omega)]
  have e2 : V (f 0) (f (m-2)) = V (g 0) (g (m-2)) := by rw [h 0 (by omega), h (m-2) (by omega)]
  have e4 := ih (m-1) (by omega) (fun i => f (i+1)) (fun i => g (i+1)) (fun i hi => h (i+1) (by omega))
  have e5 := ih (m-1) (by omega) f g (fun i hi => h i (by omega))
  rw [e1, e2]
  simp only [e4, e5]
  refine congrArg₂ (· + ·) rfl ?_
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Ico] at hj
  have e3 : V (f 0) (f j) * V (f j) (f (m-1)) + 1 = V (g 0) (g j) * V (g j) (g (m-1)) + 1 := by
    rw [h 0 (by omega), h j (by omega), h (m-1) (by omega)]
  have e6 := ih (j+1) (by omega) f g (fun i hi => h i (by omega))
  have e7 := ih (m-j) (by omega) (fun i => f (i+j)) (fun i => g (i+j)) (fun i hi => h (i+j) (by omega))
  rw [e3]
  simp only [e6, e7]

/-- `v` is the key of a chord of the polygon (non-adjacent vertices, not the closing edge) -/
def IsChord (m : ℕ) (f : ℕ → ℕ) (v : ℕ × ℕ) : Prop :=
  ∃ i j, i + 2 ≤ j ∧ j < m ∧ ¬(i = 0 ∧ j = m - 1) ∧ v = key (f i) (f j)

lemma vars_V (a b : ℕ) : (V a b).vars = {key a b} := by
  unfold V; exact vars_X

lemma vars_mb (m : ℕ) (f : ℕ → ℕ) : ∀ v ∈ (mb m f).vars, IsChord m f v := by
  induction' m using Nat.strong_induction_on with m ih generalizing f
  intro v hv
  by_cases h3 : m ≤ 3
  · rw [mb_small _ _ h3] at hv; simp at hv
  rw [mb_rec _ _ (by omega)] at hv
  have hA := vars_add_subset _ _ hv
  rcases Finset.mem_union.1 hA with hA | hA
  · rcases Finset.mem_union.1 (vars_add_subset _ _ hA) with hB | hB
    · rcases Finset.mem_union.1 (vars_mul _ _ hB) with hC | hC
      · rw [vars_V, Finset.mem_singleton] at hC
        exact ⟨1, m-1, by omega, by omega, by omega, hC⟩
      · obtain ⟨i, j, h1, h2, h3', h4'⟩ := ih (m-1) (by omega) _ v hC
        exact ⟨i+1, j+1, by omega, by omega, by omega, h4'⟩
    · rcases Finset.mem_union.1 (vars_mul _ _ hB) with hC | hC
      · rw [vars_V, Finset.mem_singleton] at hC
        exact ⟨0, m-2, by omega, by omega, by omega, hC⟩
      · obtain ⟨i, j, h1, h2, h3', h4'⟩ := ih (m-1) (by omega) f v hC
        exact ⟨i, j, by omega, by omega, by omega, h4'⟩
  · obtain ⟨j, hj, hj'⟩ := Finset.mem_biUnion.1 (vars_sum_subset _ _ hA)
    rw [Finset.mem_Ico] at hj
    rcases Finset.mem_union.1 (vars_mul _ _ hj') with hC | hC
    · rcases Finset.mem_union.1 (vars_mul _ _ hC) with hD | hD
      · rcases Finset.mem_union.1 (vars_add_subset _ _ hD) with hE | hE
        · rcases Finset.mem_union.1 (vars_mul _ _ hE) with hF | hF
          · rw [vars_V, Finset.mem_singleton] at hF
            exact ⟨0, j, by omega, by omega, by omega, hF⟩
          · rw [vars_V, Finset.mem_singleton] at hF
            exact ⟨j, m-1, by omega, by omega, by omega, hF⟩
        · simp at hE
      · obtain ⟨i, k, h1, h2, h3', h4'⟩ := ih (j+1) (by omega) f v hD
        exact ⟨i, k, by omega, by omega, by omega, h4'⟩
    · obtain ⟨i, k, h1, h2, h3', h4'⟩ := ih (m-j) (by omega) _ v hC
      exact ⟨i+j, k+j, by omega, by omega, by omega, h4'⟩


lemma mb_eq_of {m1 m2 : ℕ} {g1 g2 : ℕ → ℕ} (hm : m1 = m2) (h : ∀ i < m1, g1 i = g2 i) :
    mb m1 g1 = mb m2 g2 := by
  subst hm; exact mb_congr _ _ _ h

/-- labels pairwise distinct -/
def Inj (m : ℕ) (f : ℕ → ℕ) : Prop := ∀ i j, i < m → j < m → f i = f j → i = j

lemma key_idx {m : ℕ} {f : ℕ → ℕ} (hf : Inj m f) {a b i j : ℕ} (hab : a < b) (hb : b < m)
    (hij : i < j) (hj : j < m) (h : key (f a) (f b) = key (f i) (f j)) : a = i ∧ b = j := by
  rcases key_eq_iff h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨hf _ _ (by omega) (by omega) h1, hf _ _ (by omega) (by omega) h2⟩
  · have := hf _ _ (by omega) (by omega) h1; have := hf _ _ (by omega) (by omega) h2; omega

lemma pd_mul (e : ℕ × ℕ) (p q : Mv) : pderiv e (p * q) = p * pderiv e q + q * pderiv e p := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma pdV_self (a b : ℕ) : pderiv (key a b) (V a b) = 1 := by
  unfold V; exact pderiv_X_self _

lemma pdV_ne {a b c d : ℕ} (h : key c d ≠ key a b) : pderiv (key a b) (V c d) = 0 := by
  unfold V; exact pderiv_X_of_ne h

lemma pd_zero {m : ℕ} {f : ℕ → ℕ} {v : ℕ × ℕ} (h : ¬ IsChord m f v) : pderiv v (mb m f) = 0 :=
  pderiv_eq_zero_of_notMem_vars (fun hv => h (vars_mb m f v hv))

/-- the derivative vanishes when the pair `(a,b)` of `f` is not a chord of the sub-polygon
`g i = f (i + s)` -/
lemma pd_zero_sub {m m' s a b : ℕ} {f g : ℕ → ℕ} (hf : Inj m f) (hg : ∀ i < m', g i = f (i + s))
    (hm : s + m' ≤ m) (hab : a < b) (hb : b < m)
    (hn : ∀ i j, i + 2 ≤ j → j < m' → ¬(i = 0 ∧ j = m' - 1) → ¬(a = i + s ∧ b = j + s)) :
    pderiv (key (f a) (f b)) (mb m' g) = 0 := by
  apply pd_zero
  rintro ⟨i, j, h1, h2, h3, h4⟩
  rw [hg i (by omega), hg j (by omega)] at h4
  exact hn i j h1 h2 h3 (key_idx hf hab hb (by omega) (by omega) h4)

lemma Inj_sub {m m' s : ℕ} {f g : ℕ → ℕ} (hf : Inj m f) (hg : ∀ i < m', g i = f (i + s))
    (hm : s + m' ≤ m) : Inj m' g := by
  intro i j hi hj h; rw [hg i hi, hg j hj] at h; have := hf _ _ (by omega) (by omega) h; omega

/-- the outer polygon `f 0, …, f a, f b, …, f (m-1)` -/
def outer (f : ℕ → ℕ) (a b : ℕ) : ℕ → ℕ := fun i => if i ≤ a then f i else f (i + b - a - 1)

lemma Inj_outer {m : ℕ} {f : ℕ → ℕ} (hf : Inj m f) {a b : ℕ} (hab : a < b) (hb : b < m) :
    Inj (a + 1 + m - b) (outer f a b) := by
  intro i j hi hj h; unfold outer at h
  split_ifs at h with h1 h2 h2
  · exact hf _ _ (by omega) (by omega) h
  · have := hf _ _ (by omega) (by omega) h; omega
  · have := hf _ _ (by omega) (by omega) h; omega
  · have := hf _ _ (by omega) (by omega) h; omega

lemma pd_W {e : ℕ × ℕ} {x y z w : ℕ} (h1 : key x y ≠ e) (h2 : key z w ≠ e) :
    pderiv e (V x y * V z w + 1) = 0 := by
  unfold V
  rw [map_add, pd_mul, pderiv_X_of_ne h1, pderiv_X_of_ne h2]
  simp

lemma outer_le (f : ℕ → ℕ) {a b i : ℕ} (h : i ≤ a) : outer f a b i = f i := by
  unfold outer; rw [if_pos h]

lemma outer_gt (f : ℕ → ℕ) {a b i : ℕ} (h : a < i) : outer f a b i = f (i + b - a - 1) := by
  unfold outer; rw [if_neg (by omega)]

/-- pointwise goals about sub-polygons -/
macro "ptw" : tactic => `(tactic| (intro i hi; simp only [outer]; split_ifs <;> first | rfl | (congr 1; omega) | omega))

theorem mb_pd (m : ℕ) : ∀ (f : ℕ → ℕ), Inj m f → ∀ a b, a + 2 ≤ b → b < m →
    ¬(a = 0 ∧ b = m - 1) →
    pderiv (key (f a) (f b)) (mb m f)
      = mb (b + 1 - a) (fun i => f (i + a)) * mb (a + 1 + m - b) (outer f a b) := by
  induction' m using Nat.strong_induction_on with m ih
  intro f hf a b hab hb hne
  have hm4 : 4 ≤ m := by omega
  have NE : ∀ {i j : ℕ}, i < j → j < m → ¬(a = i ∧ b = j) → key (f i) (f j) ≠ key (f a) (f b) :=
    fun hij hj hn h => by have := key_idx hf hij hj (by omega) hb h; omega
  set Inn := mb (b + 1 - a) (fun i => f (i + a)) with hInn
  rw [mb_rec m f hm4]
  simp only [map_add, map_sum]
  by_cases ha0 : a = 0
  · -- case A : a = 0
    subst ha0
    have hInn : Inn = mb (b+1) f := mb_eq_of (by omega) (by intro i hi; rfl)
    have d1 : pderiv (key (f 0) (f b)) (V (f 1) (f (m-1)) * mb (m-1) (fun i => f (i+1))) = 0 := by
      rw [pd_mul, pdV_ne (NE (by omega) (by omega) (by omega)),
        pd_zero_sub (s := 1) hf (fun i _ => rfl) (by omega) (by omega) hb (by intros; omega)]
      ring
    have z : ∀ j ∈ Finset.Ico 2 b, pderiv (key (f 0) (f b)) ((V (f 0) (f j) * V (f j) (f (m-1)) + 1)
        * mb (j+1) f * mb (m-j) (fun i => f (i+j))) = 0 := by
      intro j hj; rw [Finset.mem_Ico] at hj
      rw [pd_mul, pd_mul, pd_W (NE (by omega) (by omega) (by omega)) (NE (by omega) (by omega) (by omega)),
        pd_zero_sub (s := 0) (g := f) hf (fun i _ => rfl) (by omega) (by omega) hb (by intros; omega),
        pd_zero_sub (s := j) hf (fun i _ => rfl) (by omega) (by omega) hb (by intros; omega)]
      ring
    rcases Nat.lt_or_ge b (m-2) with hbl | hbl
    · -- b ≤ m - 3
      have hm' : 4 ≤ 0 + 1 + m - b := by omega
      have d2 : pderiv (key (f 0) (f b)) (V (f 0) (f (m-2)) * mb (m-1) f)
          = V (f 0) (f (m-2)) * (Inn * mb (0 + 1 + m - b - 1) (outer f 0 b)) := by
        rw [pd_mul, pdV_ne (NE (by omega) (by omega) (by omega)), mul_zero, add_zero]
        have := ih (m-1) (by omega) f (Inj_sub (s := 0) hf (fun i _ => rfl) (by omega))
          0 b (by omega) (by omega) (by omega)
        rw [this]
        refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl (mb_eq_of (by omega) ?_))
        intro i hi; rfl
      have tb : pderiv (key (f 0) (f b)) ((V (f 0) (f b) * V (f b) (f (m-1)) + 1)
          * mb (b+1) f * mb (m-b) (fun i => f (i+b)))
          = V (f b) (f (m-1)) * mb (b+1) f * mb (m-b) (fun i => f (i+b)) := by
        rw [pd_mul, pd_mul, map_add, pd_mul, pdV_self, pdV_ne (NE (by omega) (by omega) (by omega)),
          pd_zero_sub (s := 0) (g := f) hf (fun i _ => rfl) (by omega) (by omega) hb (by intros; omega),
          pd_zero_sub (s := b) hf (fun i _ => rfl) (by omega) (by omega) hb (by intros; omega)]
        simp; ring
      have hO0 : outer f 0 b 0 = f 0 := outer_le f (by omega)
      have hO1 : outer f 0 b 1 = f b := by rw [outer_gt f (by omega)]; congr 1; omega
      have hOl : outer f 0 b (0 + 1 + m - b - 1) = f (m-1) := by
        rw [outer_gt f (by omega)]; congr 1; omega
      have hOl2 : outer f 0 b (0 + 1 + m - b - 2) = f (m-2) := by
        rw [outer_gt f (by omega)]; congr 1; omega
      set G : ℕ → Mv := fun k => (V (outer f 0 b 0) (outer f 0 b k) * V (outer f 0 b k)
          (outer f 0 b (0 + 1 + m - b - 1)) + 1) * mb (k+1) (outer f 0 b)
          * mb (0 + 1 + m - b - k) (fun i => outer f 0 b (i + k)) with hG
      have hR : (∑ k ∈ Finset.Ico 2 (0 + 1 + m - b - 2), G k)
          = ∑ j ∈ Finset.Ico (b+1) (m-2), G (j - (b - 1)) := by
        have := Finset.sum_Ico_add' (fun j => G (j - (b-1))) 2 (0 + 1 + m - b - 2) (b-1)
        simp only [Nat.add_sub_cancel] at this
        rw [this, show 2 + (b - 1) = b + 1 by omega, show 0 + 1 + m - b - 2 + (b - 1) = m - 2 by omega]
      have r3 : ∀ j ∈ Finset.Ico (b+1) (m-2), pderiv (key (f 0) (f b))
          ((V (f 0) (f j) * V (f j) (f (m-1)) + 1)
          * mb (j+1) f * mb (m-j) (fun i => f (i+j))) = Inn * G (j - (b-1)) := by
        intro j hj; rw [Finset.mem_Ico] at hj
        rw [pd_mul, pd_mul, pd_W (NE (by omega) (by omega) (by omega)) (NE (by omega) (by omega) (by omega)),
          pd_zero_sub (s := j) hf (fun i _ => rfl) (by omega) (by omega) hb (by intros; omega)]
        have := ih (j+1) (by omega) f (Inj_sub (s := 0) hf (fun i _ => rfl) (by omega))
          0 b (by omega) (by omega) (by omega)
        rw [this, hG]; dsimp only
        rw [hO0, outer_gt f (show 0 < j - (b-1) by omega), hOl, show j - (b - 1) + b - 0 - 1 = j by omega]
        rw [mb_eq_of (m1 := 0 + 1 + (j + 1) - b) (m2 := j - (b-1) + 1) (g2 := outer f 0 b) (by omega)
          (by intro i hi; rfl)]
        rw [mb_eq_of (m1 := m - j) (m2 := 0 + 1 + m - b - (j - (b-1))) (g1 := fun i => f (i + j))
          (g2 := fun i => outer f 0 b (i + (j - (b-1)))) (by omega) (by ptw)]
        ring
      rw [mb_rec _ (outer f 0 b) hm', hO0, hO1, hOl, hOl2, d1, d2]
      rw [← Finset.sum_Ico_consecutive _ (by omega : 2 ≤ b) (by omega : b ≤ m-2),
        Finset.sum_congr rfl z, ← Finset.add_sum_erase _ _ (show b ∈ Finset.Ico b (m-2) by
          simp only [Finset.mem_Ico]; omega), tb, show (Finset.Ico b (m-2)).erase b = Finset.Ico (b+1) (m-2) by
          ext x; simp only [Finset.mem_erase, Finset.mem_Ico]; omega, Finset.sum_congr rfl r3]
      have hR' := hR
      simp only [hG] at hR'
      rw [hO0, hOl] at hR'
      rw [hR', Finset.sum_const_zero, ← Finset.mul_sum, hInn]
      rw [mb_eq_of (m1 := 0 + 1 + m - b - 1) (m2 := m - b) (g1 := fun i => outer f 0 b (i + 1))
          (g2 := fun i => f (i + b)) (by omega) (by ptw)]
      simp only [hG, hO0, hOl]
      ring
    · -- b = m - 2
      have hb2 : b = m - 2 := by omega
      subst hb2
      have d2 : pderiv (key (f 0) (f (m-2))) (V (f 0) (f (m-2)) * mb (m-1) f) = Inn := by
        rw [pd_mul, pdV_self,
          pd_zero_sub (s := 0) (g := f) hf (fun i _ => rfl) (by omega) (by omega) hb (by intros; omega),
          hInn]
        rw [mb_eq_of (m1 := m - 2 + 1) (m2 := m - 1) (g2 := f) (by omega) (by intro i hi; rfl)]
        ring
      rw [d1, d2, Finset.sum_congr rfl z, Finset.sum_const_zero,
        mb_small _ _ (by omega : 0 + 1 + m - (m-2) ≤ 3)]
      ring
  by_cases hbm : b = m - 1
  · -- case B : b = m - 1
    subst hbm
    have hInn : Inn = mb (m-a) (fun i => f (i + a)) := mb_eq_of (by omega) (by intro i hi; rfl)
    have d2 : pderiv (key (f a) (f (m-1))) (V (f 0) (f (m-2)) * mb (m-1) f) = 0 := by
      rw [pd_mul, pdV_ne (NE (by omega) (by omega) (by omega)),
        pd_zero_sub (s := 0) (g := f) hf (fun i _ => rfl) (by omega) (by omega) hb (by intros; omega)]
      ring
    have z : ∀ j ∈ Finset.Ico (a+1) (m-2), pderiv (key (f a) (f (m-1)))
        ((V (f 0) (f j) * V (f j) (f (m-1)) + 1)
        * mb (j+1) f * mb (m-j) (fun i => f (i+j))) = 0 := by
      intro j hj; rw [Finset.mem_Ico] at hj
      rw [pd_mul, pd_mul, pd_W (NE (by omega) (by omega) (by omega)) (NE (by omega) (by omega) (by omega)),
        pd_zero_sub (s := 0) (g := f) hf (fun i _ => rfl) (by omega) (by omega) hb (by intros; omega),
        pd_zero_sub (s := j) hf (fun i _ => rfl) (by omega) (by omega) hb (by intros; omega)]
      ring
    rcases Nat.lt_or_ge 1 a with ha1 | ha1
    · -- a ≥ 2
      have hm' : 4 ≤ a + 1 + m - (m-1) := by omega
      have d1 : pderiv (key (f a) (f (m-1))) (V (f 1) (f (m-1)) * mb (m-1) (fun i => f (i+1)))
          = V (f 1) (f (m-1)) * (Inn * mb (a + 1 + m - (m-1) - 1) (fun i => outer f a (m-1) (i+1))) := by
        rw [pd_mul, pdV_ne (NE (by omega) (by omega) (by omega)), mul_zero, add_zero]
        have := ih (m-1) (by omega) (fun i => f (i+1)) (Inj_sub hf (fun i _ => rfl) (by omega))
          (a-1) (m-2) (by omega) (by omega) (by omega)
        try dsimp only at this
        rw [show a - 1 + 1 = a by omega, show m - 2 + 1 = m - 1 by omega] at this
        rw [this]
        refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) (mb_eq_of (by omega) ?_) (mb_eq_of (by omega) ?_))
        · intro i hi; (try dsimp only); congr 1; omega
        · ptw
      have ta : pderiv (key (f a) (f (m-1))) ((V (f 0) (f a) * V (f a) (f (m-1)) + 1)
          * mb (a+1) f * mb (m-a) (fun i => f (i+a)))
          = V (f 0) (f a) * mb (a+1) f * mb (m-a) (fun i => f (i+a)) := by
        rw [pd_mul, pd_mul, map_add, pd_mul, pdV_self, pdV_ne (NE (by omega) (by omega) (by omega)),
          pd_zero_sub (s := 0) (g := f) hf (fun i _ => rfl) (by omega) (by omega) hb (by intros; omega),
          pd_zero_sub (s := a) hf (fun i _ => rfl) (by omega) (by omega) hb (by intros; omega)]
        simp; ring
      have hO0 : outer f a (m-1) 0 = f 0 := outer_le f (by omega)
      have hO1 : outer f a (m-1) 1 = f 1 := outer_le f (by omega)
      have hOl : outer f a (m-1) (a + 1 + m - (m-1) - 1) = f (m-1) := by
        rw [outer_gt f (by omega)]; congr 1; omega
      have hOl2 : outer f a (m-1) (a + 1 + m - (m-1) - 2) = f a := by
        rw [outer_le f (by omega)]; congr 1; omega
      have r1 : ∀ j ∈ Finset.Ico 2 a, pderiv (key (f a) (f (m-1)))
          ((V (f 0) (f j) * V (f j) (f (m-1)) + 1)
          * mb (j+1) f * mb (m-j) (fun i => f (i+j))) = Inn * ((V (outer f a (m-1) 0) (outer f a (m-1) j)
            * V (outer f a (m-1) j) (outer f a (m-1) (a + 1 + m - (m-1) - 1)) + 1)
            * mb (j+1) (outer f a (m-1)) * mb (a + 1 + m - (m-1) - j) (fun i => outer f a (m-1) (i + j))) := by
        intro j hj; rw [Finset.mem_Ico] at hj
        rw [pd_mul, pd_mul, pd_W (NE (by omega) (by omega) (by omega)) (NE (by omega) (by omega) (by omega)),
          pd_zero_sub (s := 0) (g := f) hf (fun i _ => rfl) (by omega) (by omega) hb (by intros; omega)]
        have := ih (m-j) (by omega) (fun i => f (i+j)) (Inj_sub hf (fun i _ => rfl) (by omega))
          (a-j) (m-1-j) (by omega) (by omega) (by omega)
        try dsimp only at this
        rw [show a - j + j = a by omega, show m - 1 - j + j = m - 1 by omega] at this
        rw [this, hO0, outer_le f (show j ≤ a by omega), hOl]
        rw [mb_eq_of (m2 := j+1) (g2 := outer f a (m-1)) rfl (by ptw)]
        rw [mb_eq_of (m1 := m - 1 - j + 1 - (a - j)) (m2 := m - 1 + 1 - a) (g2 := fun i => f (i + a))
          (by omega) (by intro i hi; (try dsimp only); congr 1; omega)]
        rw [mb_eq_of (m1 := a - j + 1 + (m - j) - (m - 1 - j)) (m2 := a + 1 + m - (m-1) - j)
          (g2 := fun i => outer f a (m-1) (i + j)) (by omega) (by ptw)]
        ring
      rw [mb_rec _ (outer f a (m-1)) hm', hO0, hO1, hOl, hOl2, d1, d2]
      rw [← Finset.sum_Ico_consecutive _ (by omega : 2 ≤ a) (by omega : a ≤ m-2),
        ← Finset.add_sum_erase (Finset.Ico a (m-2)) _ (show a ∈ Finset.Ico a (m-2) by
          simp only [Finset.mem_Ico]; omega), ta, show (Finset.Ico a (m-2)).erase a = Finset.Ico (a+1) (m-2) by
          ext x; simp only [Finset.mem_erase, Finset.mem_Ico]; omega,
        Finset.sum_congr rfl z, Finset.sum_congr rfl r1, Finset.sum_const_zero, ← Finset.mul_sum, hInn]
      rw [mb_eq_of (m1 := a + 1 + m - (m-1) - 1) (m2 := a + 1) (g1 := outer f a (m-1))
          (g2 := f) (by omega) (by ptw)]
      rw [show a + 1 + m - (m - 1) - 2 = a by omega]
      simp only [hO0, hOl]
      ring
    · -- a = 1
      have ha : a = 1 := by omega
      subst ha
      have d1 : pderiv (key (f 1) (f (m-1))) (V (f 1) (f (m-1)) * mb (m-1) (fun i => f (i+1))) = Inn := by
        rw [pd_mul, pdV_self,
          pd_zero_sub (s := 1) hf (fun i _ => rfl) (by omega) (by omega) hb (by intros; omega), hInn]
        rw [mb_eq_of (m1 := m - 1) (m2 := m - 1) (g2 := fun i => f (i + 1)) rfl (by intro i hi; rfl)]
        ring
      have z1 : ∀ j ∈ Finset.Ico 2 (m-2), pderiv (key (f 1) (f (m-1)))
          ((V (f 0) (f j) * V (f j) (f (m-1)) + 1)
          * mb (j+1) f * mb (m-j) (fun i => f (i+j))) = 0 := fun j hj => z j (by
            simp only [Finset.mem_Ico] at hj ⊢; omega)
      rw [d1, d2, Finset.sum_congr rfl z1, Finset.sum_const_zero,
        mb_small _ _ (by omega : 1 + 1 + m - (m-1) ≤ 3)]
      ring
  -- case C : 1 ≤ a, b ≤ m - 2
  have hm' : 4 ≤ a + 1 + m - b := by omega
  -- first term
  have d1 : pderiv (key (f a) (f b)) (V (f 1) (f (m-1)) * mb (m-1) (fun i => f (i+1)))
      = V (f 1) (f (m-1)) * (Inn * mb (a + 1 + m - b - 1) (fun i => outer f a b (i+1))) := by
    rw [pd_mul, pdV_ne (NE (by omega) (by omega) (by omega)), mul_zero, add_zero]
    have := ih (m-1) (by omega) (fun i => f (i+1)) (Inj_sub hf (fun i _ => rfl) (by omega))
      (a-1) (b-1) (by omega) (by omega) (by omega)
    try dsimp only at this
    rw [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega] at this
    rw [this]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) (mb_eq_of (by omega) ?_) (mb_eq_of (by omega) ?_))
    · intro i hi; (try dsimp only); congr 1; omega
    · ptw
  have d2 : pderiv (key (f a) (f b)) (V (f 0) (f (m-2)) * mb (m-1) f)
      = V (f 0) (f (m-2)) * (Inn * mb (a + 1 + m - b - 1) (outer f a b)) := by
    rw [pd_mul, pdV_ne (NE (by omega) (by omega) (by omega)), mul_zero, add_zero]
    have := ih (m-1) (by omega) f (Inj_sub (s := 0) hf (fun i _ => rfl) (by omega))
      a b (by omega) (by omega) (by omega)
    rw [this]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl (mb_eq_of (by omega) ?_))
    intro i hi; rfl
  have hO0 : outer f a b 0 = f 0 := outer_le f (by omega)
  have hOl : outer f a b (a + 1 + m - b - 1) = f (m-1) := by
    rw [outer_gt f (by omega)]; congr 1; omega
  have hOl2 : outer f a b (a + 1 + m - b - 2) = f (m-2) := by
    rw [outer_gt f (by omega)]; congr 1; omega
  have hO1 : outer f a b 1 = f 1 := outer_le f (by omega)
  set c := b - a - 1 with hc
  set G : ℕ → Mv := fun k => (V (outer f a b 0) (outer f a b k) * V (outer f a b k)
      (outer f a b (a + 1 + m - b - 1)) + 1) * mb (k+1) (outer f a b)
      * mb (a + 1 + m - b - k) (fun i => outer f a b (i + k)) with hG
  have hR : (∑ k ∈ Finset.Ico 2 (a + 1 + m - b - 2), G k)
      = (∑ k ∈ Finset.Ico 2 (a+1), G k) + ∑ j ∈ Finset.Ico b (m-2), G (j - c) := by
    rw [← Finset.sum_Ico_consecutive _ (by omega : 2 ≤ a+1) (by omega : a+1 ≤ a + 1 + m - b - 2)]
    refine congrArg₂ (· + ·) rfl ?_
    have := Finset.sum_Ico_add' (fun j => G (j - c)) (a+1) (a + 1 + m - b - 2) c
    simp only [Nat.add_sub_cancel] at this
    rw [this, show a + 1 + c = b by omega, show a + 1 + m - b - 2 + c = m - 2 by omega]
  have r1 : ∀ j ∈ Finset.Ico 2 (a+1), pderiv (key (f a) (f b)) ((V (f 0) (f j) * V (f j) (f (m-1)) + 1)
      * mb (j+1) f * mb (m-j) (fun i => f (i+j))) = Inn * G j := by
    intro j hj; rw [Finset.mem_Ico] at hj
    rw [pd_mul, pd_mul, pd_W (NE (by omega) (by omega) (by omega)) (NE (by omega) (by omega) (by omega)),
      pd_zero_sub (s := 0) (g := f) hf (fun i _ => rfl) (by omega) (by omega) hb (by intros; omega)]
    have := ih (m-j) (by omega) (fun i => f (i+j)) (Inj_sub hf (fun i _ => rfl) (by omega))
      (a-j) (b-j) (by omega) (by omega) (by omega)
    try dsimp only at this
    rw [show a - j + j = a by omega, show b - j + j = b by omega] at this
    rw [this, hG]; dsimp only
    rw [hO0, outer_le f (show j ≤ a by omega), hOl]
    rw [mb_eq_of (m2 := j+1) (g2 := outer f a b) rfl (by ptw)]
    rw [mb_eq_of (m1 := b - j + 1 - (a - j)) (m2 := b + 1 - a) (g2 := fun i => f (i + a)) (by omega)
      (by intro i hi; (try dsimp only); congr 1; omega)]
    rw [mb_eq_of (m1 := a - j + 1 + (m - j) - (b - j)) (m2 := a + 1 + m - b - j)
      (g2 := fun i => outer f a b (i + j)) (by omega) (by ptw)]
    ring
  have r2 : ∀ j ∈ Finset.Ico (a+1) b, pderiv (key (f a) (f b)) ((V (f 0) (f j) * V (f j) (f (m-1)) + 1)
      * mb (j+1) f * mb (m-j) (fun i => f (i+j))) = 0 := by
    intro j hj; rw [Finset.mem_Ico] at hj
    rw [pd_mul, pd_mul, pd_W (NE (by omega) (by omega) (by omega)) (NE (by omega) (by omega) (by omega)),
      pd_zero_sub (s := 0) (g := f) hf (fun i _ => rfl) (by omega) (by omega) hb (by intros; omega),
      pd_zero_sub (s := j) hf (fun i _ => rfl) (by omega) (by omega) hb (by intros; omega)]
    ring
  have r3 : ∀ j ∈ Finset.Ico b (m-2), pderiv (key (f a) (f b)) ((V (f 0) (f j) * V (f j) (f (m-1)) + 1)
      * mb (j+1) f * mb (m-j) (fun i => f (i+j))) = Inn * G (j - c) := by
    intro j hj; rw [Finset.mem_Ico] at hj
    rw [pd_mul, pd_mul, pd_W (NE (by omega) (by omega) (by omega)) (NE (by omega) (by omega) (by omega)),
      pd_zero_sub (s := j) hf (fun i _ => rfl) (by omega) (by omega) hb (by intros; omega)]
    have := ih (j+1) (by omega) f (Inj_sub (s := 0) hf (fun i _ => rfl) (by omega))
      a b (by omega) (by omega) (by omega)
    rw [this, hG]; dsimp only
    rw [hO0, outer_gt f (show a < j - c by omega), hOl, show j - c + b - a - 1 = j by omega]
    rw [mb_eq_of (m1 := a + 1 + (j + 1) - b) (m2 := j - c + 1) (g2 := outer f a b) (by omega) (by intro i hi; rfl)]
    rw [mb_eq_of (m1 := m - j) (m2 := a + 1 + m - b - (j - c)) (g1 := fun i => f (i + j))
      (g2 := fun i => outer f a b (i + (j - c))) (by omega) (by ptw)]
    ring
  rw [mb_rec _ (outer f a b) hm', hO0, hO1, hOl, hOl2, d1, d2]
  rw [← Finset.sum_Ico_consecutive _ (by omega : 2 ≤ a+1) (by omega : a+1 ≤ m-2),
    ← Finset.sum_Ico_consecutive _ (by omega : a+1 ≤ b) (by omega : b ≤ m-2),
    Finset.sum_congr rfl r1, Finset.sum_congr rfl r2, Finset.sum_congr rfl r3]
  have hR' := hR
  simp only [hG] at hR'
  rw [hO0, hOl] at hR'
  rw [hR', Finset.sum_const_zero, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [hG, hO0, hOl]
  rw [show a + 1 + m - b - 1 = a + 1 + m - b - 1 from rfl]
  ring

/-! ## Rotation invariance -/

lemma eq_of_pderiv (p q : Mv) (h : ∀ v, pderiv v p = pderiv v q)
    (h0 : constantCoeff p = constantCoeff q) : p = q := by
  rw [← sub_eq_zero]
  ext s
  show (p - q).coeff s = 0
  by_cases hs : s = 0
  · subst hs; rw [← constantCoeff_eq, map_sub, h0, sub_self]
  · obtain ⟨i, hi⟩ : ∃ i, i ∈ s.support := by
      by_contra hc; push_neg at hc
      exact hs (Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem hc))
    have hsi : 1 ≤ s i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    set t : ℕ × ℕ →₀ ℕ := s - Finsupp.single i 1 with ht
    have key := coeff_pderiv (i := i) (p - q) t
    rw [map_sub, h i, sub_self] at key
    have hs' : t + Finsupp.single i 1 = s := by
      ext k; by_cases hk : k = i
      · subst hk; simp [ht]; omega
      · simp [ht, Finsupp.single_apply, Ne.symm hk]
    rw [hs'] at key
    have hne : ((t i : ℕ) : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero (t i)
    have key2 : (p - q).coeff s * ((t i : ℕ) + 1 : ℂ) = 0 := by rw [← key]; rfl
    exact (mul_eq_zero.1 key2).resolve_right hne

lemma cc_mb (m : ℕ) (f g : ℕ → ℕ) : constantCoeff (mb m f) = constantCoeff (mb m g) := by
  induction' m using Nat.strong_induction_on with m ih generalizing f g
  by_cases h3 : m ≤ 3
  · rw [mb_small _ _ h3, mb_small _ _ h3]
  rw [mb_rec m f (by omega), mb_rec m g (by omega)]
  simp only [map_add, map_mul, map_sum, V, constantCoeff_X, map_one, zero_mul, zero_add]
  apply Finset.sum_congr rfl
  intro j hj; rw [Finset.mem_Ico] at hj
  rw [ih (j+1) (by omega) f g, ih (m-j) (by omega) (fun i => f (i+j)) (fun i => g (i+j))]

/-- rotation of the labels by one step -/
def rot (m : ℕ) (f : ℕ → ℕ) : ℕ → ℕ := fun i => if i + 1 < m then f (i+1) else f 0

lemma Inj_rot {m : ℕ} {f : ℕ → ℕ} (hf : Inj m f) : Inj m (rot m f) := by
  intro i j hi hj h; unfold rot at h
  split_ifs at h with h1 h2 h2
  · have := hf _ _ h1 h2 h; omega
  · have := hf _ _ h1 (by omega) h; omega
  · have := hf _ _ (by omega) h2 h; omega
  · omega

lemma chord_of_rot {m : ℕ} {f : ℕ → ℕ} {v : ℕ × ℕ} (h : IsChord m (rot m f) v) : IsChord m f v := by
  obtain ⟨i, j, h1, h2, h3, h4⟩ := h
  unfold rot at h4
  rw [if_pos (show i + 1 < m by omega)] at h4
  by_cases hj : j + 1 < m
  · rw [if_pos hj] at h4
    exact ⟨i+1, j+1, by omega, hj, by omega, h4⟩
  · rw [if_neg hj, key_comm] at h4
    exact ⟨0, i+1, by omega, by omega, by omega, h4⟩

theorem mb_rot (m : ℕ) : ∀ f : ℕ → ℕ, Inj m f → mb m (rot m f) = mb m f := by
  induction' m using Nat.strong_induction_on with m ih
  intro f hf
  apply eq_of_pderiv _ _ _ (cc_mb _ _ _)
  intro v
  by_cases hv : IsChord m f v
  · obtain ⟨i, j, h1, h2, h3, rfl⟩ := hv
    by_cases hi : i = 0
    · subst hi
      have e1 : key (f 0) (f j) = key (rot m f (j-1)) (rot m f (m-1)) := by
        unfold rot; rw [if_pos (by omega), if_neg (by omega), key_comm, show j - 1 + 1 = j by omega]
      rw [e1, mb_pd m (rot m f) (Inj_rot hf) (j-1) (m-1) (by omega) (by omega) (by omega)]
      rw [← e1, mb_pd m f hf 0 j (by omega) (by omega) (by omega), mul_comm]
      have IH1 := ih (0 + 1 + m - j) (by omega) (outer f 0 j) (Inj_outer hf (by omega) (by omega))
      have IH2 := ih (j + 1 - 0) (by omega) (fun t => f (t + 0)) (Inj_sub hf (fun _ _ => rfl) (by omega))
      rw [← IH1, ← IH2]
      refine congrArg₂ (· * ·) (mb_eq_of (by omega) ?_) (mb_eq_of (by omega) ?_)
      · intro t ht; simp only [rot, outer]; split_ifs <;> first | rfl | (congr 1; omega) | omega
      · intro t ht; simp only [rot, outer]; split_ifs <;> first | rfl | (congr 1; omega) | omega
    · have e1 : key (f i) (f j) = key (rot m f (i-1)) (rot m f (j-1)) := by
        unfold rot; rw [if_pos (by omega), if_pos (by omega), show i - 1 + 1 = i by omega,
          show j - 1 + 1 = j by omega]
      rw [e1, mb_pd m (rot m f) (Inj_rot hf) (i-1) (j-1) (by omega) (by omega) (by omega)]
      rw [← e1, mb_pd m f hf i j (by omega) (by omega) (by omega)]
      have IH1 := ih (i + 1 + m - j) (by omega) (outer f i j) (Inj_outer hf (by omega) (by omega))
      rw [← IH1]
      refine congrArg₂ (· * ·) (mb_eq_of (by omega) ?_) (mb_eq_of (by omega) ?_)
      · intro t ht; simp only [rot]; split_ifs <;> first | rfl | (congr 1; omega) | omega
      · intro t ht; simp only [rot, outer]; split_ifs <;> first | rfl | (congr 1; omega) | omega
  · rw [pd_zero hv, pd_zero (fun h => hv (chord_of_rot h))]

/-! ## The vertex lemma -/

/-- the polygon with vertex `f 1` removed -/
def dv (f : ℕ → ℕ) : ℕ → ℕ := fun i => if i = 0 then f 0 else f (i+1)

lemma eval_V (z : ℕ × ℕ → ℂ) (a b : ℕ) : eval z (V a b) = z (key a b) := by
  unfold V; rw [eval_X]

lemma Inj_dv {m : ℕ} {f : ℕ → ℕ} (hf : Inj m f) : Inj (m-1) (dv f) := by
  intro i j hi hj h; unfold dv at h
  split_ifs at h with h1 h2 h2
  · omega
  · have := hf _ _ (by omega) (by omega) h; omega
  · have := hf _ _ (by omega) (by omega) h; omega
  · have := hf _ _ (by omega) (by omega) h; omega

theorem vertex (m : ℕ) : ∀ (f : ℕ → ℕ), Inj m f → 4 ≤ m → ∀ (σ : ℂ), σ ^ 2 = -1 →
    ∀ (z : ℕ × ℕ → ℂ), (∀ k, 3 ≤ k → k < m → z (key (f 1) (f k)) = -σ) →
    eval z (mb m f) = (z (key (f 0) (f 2)) - σ) * eval z (mb (m-1) (dv f)) := by
  induction' m using Nat.strong_induction_on with m ih
  intro f hf hm σ hσ z hz
  rcases Nat.lt_or_ge m 5 with h5 | h5
  · have hm4 : m = 4 := by omega
    subst hm4
    have h3 : ∀ g, mb 3 g = 1 := fun g => mb_small 3 g le_rfl
    rw [mb_rec 4 f (by omega)]
    simp only [show Finset.Ico 2 (4-2) = ∅ from rfl, Finset.sum_empty, map_add, map_mul, eval_V,
      show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl, h3, map_one, map_zero]
    rw [hz 3 (by omega) (by omega)]
    ring
  -- m ≥ 5
  have hsig : σ * σ = -1 := by rw [← hσ]; ring
  -- first term, by rotation and induction
  set g : ℕ → ℕ := fun i => if i = 0 then f (m-1) else f i with hg
  have hgi : Inj (m-1) g := by
    intro i j hi hj h; simp only [hg] at h
    split_ifs at h with h1 h2 h2
    · omega
    · have := hf _ _ (by omega) (by omega) h; omega
    · have := hf _ _ (by omega) (by omega) h; omega
    · exact hf _ _ (by omega) (by omega) h
  have E1 : mb (m-1) (fun i => f (i+1)) = mb (m-1) g := by
    rw [← mb_rot (m-1) g hgi]
    apply mb_eq_of rfl; intro i hi; simp only [rot, hg]
    by_cases h : i + 1 < m - 1
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h]; simp only [if_true]; congr 1; omega
  have E2 : mb (m-1-1) (dv g) = mb (m-2) (fun i => f (i+2)) := by
    rw [← mb_rot (m-1-1) (dv g) (Inj_dv hgi)]
    apply mb_eq_of (by omega); intro i hi; simp only [rot, dv, hg]
    by_cases h : i + 1 < m - 1 - 1
    · rw [if_pos h, if_neg (by omega), if_neg (by omega)]
    · rw [if_neg h]; simp only [if_true]; congr 1; omega
  have T1 : eval z (mb (m-1) (fun i => f (i+1)))
      = (z (key (f 2) (f (m-1))) - σ) * eval z (mb (m-2) (fun i => f (i+2))) := by
    rw [E1, ih (m-1) (by omega) g hgi (by omega) σ hσ z (by
      intro k hk1 hk2; simp only [hg]; rw [if_neg (by omega), if_neg (by omega)]; exact hz k hk1 (by omega)),
      E2]
    simp only [hg, if_pos rfl, if_neg (show (2:ℕ) ≠ 0 by omega), key_comm (f (m-1))]
  have T2 : eval z (mb (m-1) f) = (z (key (f 0) (f 2)) - σ) * eval z (mb (m-1-1) (dv f)) :=
    ih (m-1) (by omega) f (Inj_sub (s := 0) hf (fun _ _ => rfl) (by omega)) (by omega) σ hσ z
      (fun k hk1 hk2 => hz k hk1 (by omega))
  have T3 : ∀ j ∈ Finset.Ico 3 (m-2), eval z (mb (j+1) f)
      = (z (key (f 0) (f 2)) - σ) * eval z (mb j (dv f)) := by
    intro j hj; rw [Finset.mem_Ico] at hj
    have := ih (j+1) (by omega) f (Inj_sub (s := 0) hf (fun _ _ => rfl) (by omega)) (by omega) σ hσ z
      (fun k hk1 hk2 => hz k hk1 (by omega))
    rw [this, show j + 1 - 1 = j by omega]
  -- expand both sides
  rw [mb_rec m f (by omega), mb_rec (m-1) (dv f) (by omega)]
  simp only [map_add, map_mul, map_sum, eval_V, map_one]
  rw [T1, T2]
  have hd0 : dv f 0 = f 0 := rfl
  have hd1 : dv f 1 = f 2 := rfl
  have hdl : dv f (m-1-1) = f (m-1) := by simp only [dv]; rw [if_neg (by omega)]; congr 1; omega
  have hdl2 : dv f (m-1-2) = f (m-2) := by simp only [dv]; rw [if_neg (by omega)]; congr 1; omega
  rw [hd0, hd1, hdl, hdl2, hz (m-1) (by omega) (by omega)]
  rw [mb_eq_of (m1 := m-1-1) (m2 := m-2) (g1 := fun i => dv f (i+1)) (g2 := fun i => f (i+2))
    (by omega) (by intro i hi; rfl)]
  rw [show m - 1 - 1 = m - 2 by omega]
  -- split off j = 2 on the left and reindex the right
  rw [← Finset.add_sum_erase (Finset.Ico 2 (m-2)) _ (show 2 ∈ Finset.Ico 2 (m-2) by
      simp only [Finset.mem_Ico]; omega),
    show (Finset.Ico 2 (m-2)).erase 2 = Finset.Ico 3 (m-2) by
      ext x; simp only [Finset.mem_erase, Finset.mem_Ico]; omega,
    mb_small (2+1) f (by omega)]
  have hR : ∑ k ∈ Finset.Ico 2 (m - 1 - 2), (z (key (f 0) (dv f k)) * z (key (dv f k) (f (m-1))) + 1)
      * eval z (mb (k+1) (dv f)) * eval z (mb (m - 1 - k) (fun i => dv f (i + k)))
      = ∑ j ∈ Finset.Ico 3 (m-2), (z (key (f 0) (f j)) * z (key (f j) (f (m-1))) + 1)
      * eval z (mb j (dv f)) * eval z (mb (m - j) (fun i => f (i + j))) := by
    have := Finset.sum_Ico_add' (fun j => (z (key (f 0) (f j)) * z (key (f j) (f (m-1))) + 1)
      * eval z (mb j (dv f)) * eval z (mb (m - j) (fun i => f (i + j)))) 2 (m-1-2) 1
    rw [show 2 + 1 = 3 by rfl, show m - 1 - 2 + 1 = m - 2 by omega] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro k hk; rw [Finset.mem_Ico] at hk
    have e1 : dv f k = f (k+1) := by simp only [dv]; rw [if_neg (by omega)]
    rw [e1, mb_eq_of (m1 := m - 1 - k) (m2 := m - (k+1)) (g1 := fun i => dv f (i + k))
      (g2 := fun i => f (i + (k+1))) (by omega) (by
        intro i hi; simp only [dv]; rw [if_neg (by omega)]; (try congr 1); (try omega))]
  rw [hR]
  rw [Finset.sum_congr rfl (fun j hj => by rw [T3 j hj])]
  have hS : ∀ j ∈ Finset.Ico 3 (m-2), (z (key (f 0) (f j)) * z (key (f j) (f (m-1))) + 1)
      * ((z (key (f 0) (f 2)) - σ) * eval z (mb j (dv f))) * eval z (mb (m - j) (fun i => f (i + j)))
      = (z (key (f 0) (f 2)) - σ) * ((z (key (f 0) (f j)) * z (key (f j) (f (m-1))) + 1)
      * eval z (mb j (dv f)) * eval z (mb (m - j) (fun i => f (i + j)))) := fun j _ => by ring
  rw [Finset.sum_congr rfl hS, ← Finset.mul_sum]
  simp only [map_one, mul_one]
  linear_combination (eval z (mb (m-2) (fun i => f (i+2)))) * hsig

/-! ## Interpolation lemma -/

lemma notMem_vars_of_pderiv (Q : Mv) (v : ℕ × ℕ) (h : pderiv v Q = 0) : v ∉ Q.vars := by
  intro hv
  obtain ⟨s, hs, hvs⟩ := (mem_vars_iff_mem_support v).1 hv
  set t : ℕ × ℕ →₀ ℕ := s - Finsupp.single v 1 with ht
  have hsv : 1 ≤ s v := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hvs)
  have key := coeff_pderiv (i := v) Q t
  rw [h] at key
  have hs' : t + Finsupp.single v 1 = s := by
    ext k; by_cases hk : k = v
    · subst hk; simp [ht]; omega
    · simp [ht, Ne.symm hk]
  rw [hs'] at key
  have hne : ((t v : ℕ) : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero (t v)
  have key2 : Q.coeff s * ((t v : ℕ) + 1 : ℂ) = 0 := by rw [← key]; rfl
  exact (Finsupp.mem_support_iff.1 hs) ((mul_eq_zero.1 key2).resolve_right hne)

lemma eval_eq_of (Q : Mv) (x y : ℕ × ℕ → ℂ) (h : ∀ v, x v ≠ y v → pderiv v Q = 0) :
    eval x Q = eval y Q := by
  show eval₂Hom (RingHom.id ℂ) x Q = eval₂Hom (RingHom.id ℂ) y Q
  apply eval₂Hom_congr' rfl _ rfl
  intro i hi _
  by_contra hne
  exact notMem_vars_of_pderiv Q i (h i hne) hi

/-- all variables of `T` set to `σ` -/
def zs (T : Finset (ℕ × ℕ)) (σ : ℂ) (z : ℕ × ℕ → ℂ) : ℕ × ℕ → ℂ := fun v => if v ∈ T then σ else z v

/-- the shift `X_v → X_v - X_w` for `v ∈ T`, in cotangent variables -/
noncomputable def sh (T : Finset (ℕ × ℕ)) (z : ℕ × ℕ → ℂ) (w : ℕ × ℕ) : ℕ × ℕ → ℂ :=
  fun v => if v ∈ T ∧ v ≠ w then (z v * z w + 1) / (z w - z v) else z v

lemma cot_sub_sub {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hc : c ^ 2 + 1 ≠ 0) :
    (((a * c + 1) / (c - a)) * ((b * c + 1) / (c - b)) + 1) / ((b * c + 1) / (c - b) - (a * c + 1) / (c - a))
      = (a * b + 1) / (b - a) := by
  have h1 : c - a ≠ 0 := sub_ne_zero.2 (Ne.symm hac)
  have h2 : c - b ≠ 0 := sub_ne_zero.2 (Ne.symm hbc)
  have h3 : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have h4 : (b * c + 1) / (c - b) - (a * c + 1) / (c - a) = (b - a) * (c ^ 2 + 1) / ((c - b) * (c - a)) := by
    field_simp; ring
  rw [h4]
  have h5 : (b - a) * (c ^ 2 + 1) / ((c - b) * (c - a)) ≠ 0 := by
    apply div_ne_zero (mul_ne_zero h3 hc) (mul_ne_zero h2 h1)
  rw [div_eq_div_iff h5 h3]
  field_simp; ring

theorem interp (σ : ℂ) (hσ : σ ^ 2 = -1) (T : Finset (ℕ × ℕ)) :
    ∀ P : Mv, (∀ u ∈ T, pderiv u (pderiv u P) = 0) → ∀ z : ℕ × ℕ → ℂ, Set.InjOn z T →
    (∀ v ∈ T, z v ^ 2 + 1 ≠ 0) →
    eval z P = eval (zs T σ z) P + ∑ w ∈ T, (z w - σ) * eval (sh T z w) (pderiv w P) := by
  induction T using Finset.induction_on with
  | empty =>
    intro P _ z _ _
    simp only [Finset.sum_empty, add_zero]
    rw [show zs ∅ σ z = z from funext (fun v => by simp [zs])]
  | @insert u T hu ih =>
    intro P hP z hz hz2
    have hPu := hP u (Finset.mem_insert_self u T)
    set A := pderiv u P with hA
    set B := P - X u * A with hB
    have hPAB : P = X u * A + B := by rw [hB]; ring
    have hAu : pderiv u A = 0 := hPu
    have hBu : pderiv u B = 0 := by
      rw [hB, map_sub, pd_mul, hAu, pderiv_X_self]; simp [hA]
    have hcomm : ∀ (i j : ℕ × ℕ) (Q : Mv), pderiv i (pderiv j Q) = pderiv j (pderiv i Q) :=
      fun i j Q => pderiv_comm i j Q
    have hAT : ∀ w ∈ T, pderiv w (pderiv w A) = 0 := by
      intro w hw; rw [hA, hcomm w u, hcomm w u, hP w (Finset.mem_insert_of_mem hw), map_zero]
    have hwu : ∀ w ∈ T, w ≠ u := fun w hw h => hu (h ▸ hw)
    have hdX : ∀ w ∈ T, ∀ Q : Mv, pderiv w (X u * Q) = X u * pderiv w Q := by
      intro w hw Q; rw [pd_mul, pderiv_X_of_ne (hwu w hw).symm]; ring
    have hBT : ∀ w ∈ T, pderiv w (pderiv w B) = 0 := by
      intro w hw
      rw [hB, map_sub, map_sub, hdX w hw, hdX w hw, hP w (Finset.mem_insert_of_mem hw)]
      rw [hA, hcomm w u, hcomm w u, hP w (Finset.mem_insert_of_mem hw)]; simp
    have hz' : Set.InjOn z T := hz.mono (Finset.coe_subset.2 (Finset.subset_insert u T))
    have hz2' : ∀ v ∈ T, z v ^ 2 + 1 ≠ 0 := fun v hv => hz2 v (Finset.mem_insert_of_mem hv)
    have hzu2 := hz2 u (Finset.mem_insert_self u T)
    have hne : ∀ w ∈ T, z w ≠ z u := fun w hw h =>
      hwu w hw (hz (Finset.mem_insert_of_mem hw) (Finset.mem_insert_self u T) h)
    have IA := ih A hAT z hz' hz2'
    have IB := ih B hBT z hz' hz2'
    -- the shifted point sh (insert u T) z u, restricted to T
    set zu := sh (insert u T) z u with hzu
    have hzuv : ∀ v ∈ T, zu v = (z v * z u + 1) / (z u - z v) := by
      intro v hv; simp only [hzu, sh]; rw [if_pos ⟨Finset.mem_insert_of_mem hv, hwu v hv⟩]
    have hzu_inj : Set.InjOn zu T := by
      intro v hv w hw h
      simp only [Finset.mem_coe] at hv hw
      rw [hzuv v hv, hzuv w hw] at h
      have h1 : z u - z v ≠ 0 := sub_ne_zero.2 (Ne.symm (hne v hv))
      have h2 : z u - z w ≠ 0 := sub_ne_zero.2 (Ne.symm (hne w hw))
      rw [div_eq_div_iff h1 h2] at h
      have : (z v - z w) * (z u ^ 2 + 1) = 0 := by linear_combination h
      exact hz' hv hw (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hzu2))
    have hzu2' : ∀ v ∈ T, zu v ^ 2 + 1 ≠ 0 := by
      intro v hv; rw [hzuv v hv]
      have h1 : z u - z v ≠ 0 := sub_ne_zero.2 (Ne.symm (hne v hv))
      have : ((z v * z u + 1) / (z u - z v)) ^ 2 + 1 = (z v ^ 2 + 1) * (z u ^ 2 + 1) / (z u - z v) ^ 2 := by
        field_simp; ring
      rw [this]; exact div_ne_zero (mul_ne_zero (hz2' v hv) hzu2) (pow_ne_zero 2 h1)
    have IAu := ih A hAT zu hzu_inj hzu2'
    -- facts
    have F1 : eval z P = z u * eval z A + eval z B := by
      rw [hPAB]; simp only [map_add, map_mul, eval_X]
    have Ezs : zs T σ zu = zs T σ z := by
      funext v; simp only [zs, hzu, sh]
      by_cases hv : v ∈ T
      · simp [hv]
      · rw [if_neg hv, if_neg hv]
        by_cases hvu : v = u
        · rw [if_neg (by tauto)]
        · rw [if_neg (by simp [hv, hvu])]
    have F2 : eval (zs (insert u T) σ z) P = σ * eval (zs T σ z) A + eval (zs T σ z) B := by
      rw [hPAB]; simp only [map_add, map_mul, eval_X]
      have e1 : zs (insert u T) σ z u = σ := by simp [zs]
      rw [e1]
      have dA : ∀ v, zs (insert u T) σ z v ≠ zs T σ z v → v = u := by
        intro v hv; by_contra h; apply hv; simp [zs, h]
      rw [eval_eq_of A _ (zs T σ z) (fun v hv => by rw [dA v hv]; exact hAu),
        eval_eq_of B _ (zs T σ z) (fun v hv => by rw [dA v hv]; exact hBu)]
    have F3 : ∀ w ∈ T, eval (sh (insert u T) z w) (pderiv w P)
        = (z u * z w + 1) / (z w - z u) * eval (sh T z w) (pderiv w A)
          + eval (sh T z w) (pderiv w B) := by
      intro w hw
      have e1 : sh (insert u T) z w u = (z u * z w + 1) / (z w - z u) := by
        simp only [sh]; rw [if_pos ⟨Finset.mem_insert_self u T, (hwu w hw).symm⟩]
      have dA : ∀ v, sh (insert u T) z w v ≠ sh T z w v → v = u := by
        intro v hv; by_contra h; apply hv; simp only [sh, Finset.mem_insert, h, false_or]
      rw [hPAB, map_add, hdX w hw]
      simp only [map_add, map_mul, eval_X]
      rw [e1, eval_eq_of (pderiv w A) _ (sh T z w) (fun v hv => by
          rw [dA v hv, hcomm, hAu, map_zero]),
        eval_eq_of (pderiv w B) _ (sh T z w) (fun v hv => by
          rw [dA v hv, hcomm, hBu, map_zero])]
    have hzuu : zu u = z u := by simp [hzu, sh]
    have hzu_off : ∀ v, v ∉ T → v ≠ u → zu v = z v := by
      intro v hv hvu; simp only [hzu, sh]; rw [if_neg (by simp [hv, hvu])]
    clear_value zu
    have F5 : ∀ w ∈ T, eval (sh T zu w) (pderiv w A) = eval (sh T z w) (pderiv w A) := by
      intro w hw
      apply eval_eq_of
      intro v hv
      by_contra hpd
      apply hv
      by_cases hvT : v ∈ T
      · by_cases hvw : v = w
        · subst hvw; exact absurd (hAT v hw) hpd
        · simp only [sh, hvT, hvw, ne_eq, not_false_eq_true, and_self, if_true]
          rw [hzuv v hvT, hzuv w hw]
          exact cot_sub_sub (hz'.ne hvT hw hvw) (hne v hvT) (hne w hw) hzu2
      · simp only [sh, hvT, false_and, if_false]
        by_cases hvu : v = u
        · subst hvu; exact hzuu
        · rw [hzu_off v hvT hvu]
    -- assemble
    rw [Finset.sum_insert hu, ← hA, ← hzu, F1, F2, IA, IB, IAu, Ezs]
    have hT3 : ∑ x ∈ T, (z x - σ) * eval (sh (insert u T) z x) (pderiv x P)
        = ∑ x ∈ T, (z x - σ) * ((z u * z x + 1) / (z x - z u) * eval (sh T z x) (pderiv x A)
          + eval (sh T z x) (pderiv x B)) := Finset.sum_congr rfl (fun w hw => by rw [F3 w hw])
    have hT5 : ∑ w ∈ T, (zu w - σ) * eval (sh T zu w) (pderiv w A)
        = ∑ w ∈ T, (zu w - σ) * eval (sh T z w) (pderiv w A) :=
      Finset.sum_congr rfl (fun w hw => by rw [F5 w hw])
    rw [hT3, hT5]
    have hsum : z u * ∑ w ∈ T, (z w - σ) * eval (sh T z w) (pderiv w A)
        = (z u - σ) * ∑ w ∈ T, (zu w - σ) * eval (sh T z w) (pderiv w A)
          + ∑ w ∈ T, (z w - σ) * ((z u * z w + 1) / (z w - z u) * eval (sh T z w) (pderiv w A)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w hw
      rw [hzuv w hw]
      have hd : z w - z u ≠ 0 := sub_ne_zero.2 (hne w hw)
      have e1 : (z w * z u + 1) / (z u - z w) = -((z u * z w + 1) / (z w - z u)) := by
        rw [show z u - z w = -(z w - z u) by ring, div_neg, mul_comm (z w)]
      rw [e1]
      set r := (z u * z w + 1) / (z w - z u)
      have hr : r * (z w - z u) = z u * z w + 1 := div_mul_cancel₀ _ hd
      linear_combination (-(eval (sh T z w) (pderiv w A))) * hr
        + (-(eval (sh T z w) (pderiv w A))) * hσ
    have hS4 : ∑ w ∈ T, (z w - σ) * ((z u * z w + 1) / (z w - z u) * eval (sh T z w) (pderiv w A)
        + eval (sh T z w) (pderiv w B))
        = ∑ w ∈ T, (z w - σ) * ((z u * z w + 1) / (z w - z u) * eval (sh T z w) (pderiv w A))
          + ∑ w ∈ T, (z w - σ) * eval (sh T z w) (pderiv w B) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro w _; ring
    rw [hS4]
    linear_combination hsum

/-! ## The main theorem -/

lemma pd_pd_zero {m : ℕ} {f : ℕ → ℕ} (hf : Inj m f) {a b : ℕ} (hab : a + 2 ≤ b) (hb : b < m)
    (hne : ¬(a = 0 ∧ b = m - 1)) :
    pderiv (key (f a) (f b)) (pderiv (key (f a) (f b)) (mb m f)) = 0 := by
  rw [mb_pd m f hf a b hab hb hne, pd_mul,
    pd_zero_sub (s := a) (g := fun i => f (i + a)) hf (fun i _ => rfl) (by omega) (by omega) hb
      (by intros; omega)]
  rw [pd_zero (m := a + 1 + m - b) (f := outer f a b)]
  · ring
  rintro ⟨i, k, h1, h2, h3, h4⟩
  unfold outer at h4
  split_ifs at h4 with hi hk hk
  · have := key_idx hf (by omega : a < b) hb (show i < k by omega) (by omega) h4; omega
  · rcases key_eq_iff h4 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have := hf _ _ (by omega) (by omega) e1; have := hf _ _ (by omega) (by omega) e2; omega
    · have := hf _ _ (by omega) (by omega) e1; have := hf _ _ (by omega) (by omega) e2; omega
  · omega
  · rcases key_eq_iff h4 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have := hf _ _ (by omega) (by omega) e1; have := hf _ _ (by omega) (by omega) e2; omega
    · have := hf _ _ (by omega) (by omega) e1; have := hf _ _ (by omega) (by omega) e2; omega

/-- the shifted variables `u_{2j}`, `4 ≤ j ≤ n` -/
def Tset (n : ℕ) : Finset (ℕ × ℕ) := (Finset.Icc 4 n).image (key 2)

lemma key2_inj {j k : ℕ} (hj : 4 ≤ j) (hk : 4 ≤ k) (h : key 2 j = key 2 k) : j = k := by
  rcases key_eq_iff h with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · omega

/-- the polygon `1, 2, …, n` -/
def lab : ℕ → ℕ := fun i => i + 1

lemma Inj_lab (n : ℕ) : Inj n lab := by intro i j _ _ h; simp only [lab] at h; omega

/-- the polygon `1, 2, 3, i` -/
def quad (i : ℕ) : ℕ → ℕ := fun t => if t < 3 then t + 1 else i

/-- the polygon `i, i+1, …, n, 1, 2` -/
def rpoly (n i : ℕ) : ℕ → ℕ := fun t => if t ≤ n - i then i + t else t - (n - i)

lemma eval_quad (z : ℕ × ℕ → ℂ) (i : ℕ) :
    eval z (mb 4 (quad i)) = z (key 1 3) + z (key 2 i) := by
  rw [mb_rec 4 _ le_rfl]
  simp only [show Finset.Ico 2 (4-2) = ∅ from rfl, Finset.sum_empty, add_zero,
    mb_small 3 _ le_rfl, mul_one, map_add, eval_V, quad]
  norm_num
  ring

/-- **Main theorem, in the variables `u_{ab} = cot(πα'X_{ab})`.** For `n ≥ 4` and any values
`z` of the chord variables with the `u_{2j}` (`4 ≤ j ≤ n`) pairwise distinct and `u_{2j}² ≠ -1`,
the stringy recursion of Bartsch–Kampf–Podivín–Stalknecht holds:
`m(1,…,n) = ∑_{i=4}^n m(1,2,3,i) [m(2,…,i) m(i,…,n,1,2)]_{u_{2j} → (u_{2j}u_{2i}+1)/(u_{2i}-u_{2j})}`. -/
theorem main_u (n : ℕ) (hn : 4 ≤ n) (z : ℕ × ℕ → ℂ)
    (hinj : ∀ j k, 4 ≤ j → j ≤ n → 4 ≤ k → k ≤ n → z (key 2 j) = z (key 2 k) → j = k)
    (hi : ∀ j, 4 ≤ j → j ≤ n → z (key 2 j) ^ 2 + 1 ≠ 0) :
    eval z (mb n lab) = ∑ i ∈ Finset.Icc 4 n, eval z (mb 4 (quad i)) *
      (eval (sh (Tset n) z (key 2 i)) (mb (i - 1) (fun t => t + 2))
        * eval (sh (Tset n) z (key 2 i)) (mb (n - i + 3) (rpoly n i))) := by
  have hT : ∀ v ∈ Tset n, ∃ j, 4 ≤ j ∧ j ≤ n ∧ v = key 2 j := by
    intro v hv; simp only [Tset, Finset.mem_image, Finset.mem_Icc] at hv
    obtain ⟨j, ⟨h1, h2⟩, rfl⟩ := hv; exact ⟨j, h1, h2, rfl⟩
  have hkT : ∀ j, 4 ≤ j → j ≤ n → key 2 j ∈ Tset n := by
    intro j h1 h2; simp only [Tset, Finset.mem_image, Finset.mem_Icc]; exact ⟨j, ⟨h1, h2⟩, rfl⟩
  have hkey : ∀ j, 4 ≤ j → j ≤ n → key 2 j = key (lab 1) (lab (j-1)) := by
    intro j h1 h2; simp only [lab]; congr 1; omega
  have hAff : ∀ u ∈ Tset n, pderiv u (pderiv u (mb n lab)) = 0 := by
    intro u hu; obtain ⟨j, h1, h2, rfl⟩ := hT u hu
    rw [hkey j h1 h2]; exact pd_pd_zero (Inj_lab n) (by omega) (by omega) (by omega)
  have hzinj : Set.InjOn z (Tset n) := by
    intro v hv w hw h
    obtain ⟨j, h1, h2, rfl⟩ := hT v hv; obtain ⟨k, h3, h4, rfl⟩ := hT w hw
    rw [hinj j k h1 h2 h3 h4 h]
  have hz2 : ∀ v ∈ Tset n, z v ^ 2 + 1 ≠ 0 := by
    intro v hv; obtain ⟨j, h1, h2, rfl⟩ := hT v hv; exact hi j h1 h2
  -- the value at all u_{2j} = σ, by the vertex lemma
  set M := eval z (mb (n-1) (dv lab)) with hM
  have hvert : ∀ σ : ℂ, σ ^ 2 = -1 → eval (zs (Tset n) σ z) (mb n lab) = (z (key 1 3) + σ) * M := by
    intro σ hσ
    have hσ' : (-σ) ^ 2 = -1 := by rw [neg_sq]; exact hσ
    rw [vertex n lab (Inj_lab n) hn (-σ) hσ' (zs (Tset n) σ z) (by
      intro k hk1 hk2
      have : key (lab 1) (lab k) = key 2 (k+1) := by simp only [lab]
      rw [this]; simp only [zs]; rw [if_pos (hkT (k+1) (by omega) (by omega))]; ring)]
    have h13 : key (lab 0) (lab 2) = key 1 3 := rfl
    have h13T : key 1 3 ∉ Tset n := by
      intro h; obtain ⟨j, h1, h2, hj⟩ := hT _ h
      rcases key_eq_iff hj with ⟨e1, _⟩ | ⟨e1, _⟩ <;> omega
    rw [h13]; simp only [zs]; rw [if_neg h13T]
    rw [hM, eval_eq_of (mb (n-1) (dv lab)) (zs (Tset n) σ z) z]
    · ring
    intro v hv
    have hvT : v ∈ Tset n := by by_contra h; apply hv; simp only [zs]; rw [if_neg h]
    obtain ⟨j, h1, h2, rfl⟩ := hT v hvT
    apply pd_zero
    rintro ⟨i, k, e1, e2, e3, e4⟩
    simp only [dv, lab] at e4
    rcases key_eq_iff e4 with ⟨f1, _⟩ | ⟨f1, _⟩ <;> split_ifs at f1 <;> omega
  -- the derivative terms
  set E : ℕ × ℕ → ℂ := fun w => eval (sh (Tset n) z w) (pderiv w (mb n lab)) with hE
  have I1 := interp Complex.I Complex.I_sq (Tset n) (mb n lab) hAff z hzinj hz2
  have hIm : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  have I2 := interp (-Complex.I) hIm (Tset n) (mb n lab) hAff z hzinj hz2
  rw [hvert _ Complex.I_sq] at I1
  rw [hvert _ hIm] at I2
  have hsumM : M = ∑ w ∈ Tset n, E w := by
    have h : (2 * Complex.I) * (M - ∑ w ∈ Tset n, E w) = 0 := by
      have e : ∑ w ∈ Tset n, (z w - Complex.I) * E w - ∑ w ∈ Tset n, (z w - -Complex.I) * E w
          = -(2 * Complex.I) * ∑ w ∈ Tset n, E w := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w _; ring
      simp only [hE] at e
      linear_combination I2 - I1 - e
    have h2I : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left h2I)
  have hmain : eval z (mb n lab) = ∑ w ∈ Tset n, (z (key 1 3) + z w) * E w := by
    rw [I1]
    simp only [hE] at hsumM
    rw [hsumM, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro w _; ring
  rw [hmain, Tset, Finset.sum_image (fun j hj k hk h => key2_inj (Finset.mem_Icc.1 hj).1
    (Finset.mem_Icc.1 hk).1 h)]
  apply Finset.sum_congr rfl
  intro i hi4
  rw [Finset.mem_Icc] at hi4
  rw [eval_quad, hE]; dsimp only
  rw [hkey i hi4.1 hi4.2, mb_pd n lab (Inj_lab n) 1 (i-1) (by omega) (by omega) (by omega), map_mul]
  rw [← hkey i hi4.1 hi4.2]
  rw [mb_eq_of (m1 := i - 1 + 1 - 1) (m2 := i - 1) (g1 := fun t => lab (t + 1)) (g2 := fun t => t + 2)
    (by omega) (by intro t _; simp only [lab])]
  -- the outer polygon 1, 2, i, …, n is a rotation of i, …, n, 1, 2
  have hR : mb (n - i + 3) (rpoly n i) = mb (1 + 1 + n - (i - 1)) (outer lab 1 (i - 1)) := by
    have hI := Inj_outer (Inj_lab n) (show 1 < i - 1 by omega) (show i - 1 < n by omega)
    rw [← mb_rot _ _ hI, ← mb_rot _ _ (Inj_rot hI)]
    apply mb_eq_of (by omega)
    intro t ht
    simp only [rpoly, rot, outer, lab]
    split_ifs <;> omega
  rw [hR]
  rfl

/-! ## Mizera's diagram sum

A dissection of a polygon into cells is described by the cell `R` that contains the closing edge
`f 0 — f (m-1)`: its vertices `0 = i₀ < i₁ < ⋯ < i_k = m-1` (a path of `k` gaps) and, inside each
gap with `i_{r+1} - i_r ≥ 2`, the chord `f i_r — f i_{r+1}` (factor `u`) and a dissection of the
pocket polygon `f i_r, …, f i_{r+1}`. The cell `R` has `k+1` vertices and weight `wt (k+1)`:
Catalan `C_{p-1}` for a `(2p+1)`-gon, `0` for an even polygon (Mizera's rule). -/

/-- Mizera's vertex weight for a cell with `s` vertices -/
noncomputable def wt (s : ℕ) : ℂ := if s % 2 = 1 ∧ 3 ≤ s then (catalan ((s - 3) / 2) : ℂ) else 0

/-- one gap of the root cell, of length `t`, starting at `f 0` -/
noncomputable def gapG (G : ℕ → (ℕ → ℕ) → Mv) (t : ℕ) (f : ℕ → ℕ) : Mv :=
  if t = 1 then 1 else V (f 0) (f t) * G (t + 1) f

/-- sum over paths `0 = i₀ < ⋯ < i_k = m-1` of the product of the gap factors -/
noncomputable def pathG (G : ℕ → (ℕ → ℕ) → Mv) : ℕ → ℕ → (ℕ → ℕ) → Mv
  | 0, m, _ => if m = 1 then 1 else 0
  | k + 1, m, f => ∑ t ∈ Finset.Ico 1 m, gapG G t f * pathG G k (m - t) (fun i => f (i + t))

/-- **Mizera's diagram sum** `m(f 0, …, f (m-1))`: the sum over all dissections of the polygon into
cells with an odd number of vertices, each chord `ab` giving `u_{ab}` and each `(2p+1)`-gon
cell giving the Catalan number `C_{p-1}`, organised by the cell containing the closing edge. -/
noncomputable def mz (m : ℕ) (f : ℕ → ℕ) : Mv :=
  if m ≤ 2 then 1 else
    ∑ k ∈ Finset.Ico 2 m, C (wt (k + 1)) * pathG (fun s g => if _h : s < m then mz s g else 0) k m f
termination_by m

lemma mz_small (m : ℕ) (f : ℕ → ℕ) (h : m ≤ 2) : mz m f = 1 := by
  rw [mz]; simp [h]

lemma mz_eq (m : ℕ) (f : ℕ → ℕ) (h : 3 ≤ m) : mz m f =
    ∑ k ∈ Finset.Ico 2 m, C (wt (k + 1)) * pathG (fun s g => if s < m then mz s g else 0) k m f := by
  rw [mz, if_neg (by omega)]
  rfl

lemma pathG_zero (G : ℕ → (ℕ → ℕ) → Mv) (m : ℕ) (f : ℕ → ℕ) :
    pathG G 0 m f = if m = 1 then 1 else 0 := rfl

lemma pathG_succ (G : ℕ → (ℕ → ℕ) → Mv) (k m : ℕ) (f : ℕ → ℕ) :
    pathG G (k+1) m f = ∑ t ∈ Finset.Ico 1 m, gapG G t f * pathG G k (m - t) (fun i => f (i + t)) := rfl

lemma pathG_large (G : ℕ → (ℕ → ℕ) → Mv) (k : ℕ) : ∀ M g, M ≤ k → pathG G k M g = 0 := by
  induction k with
  | zero => intro M g h; rw [pathG_zero, if_neg (by omega)]
  | succ k ih =>
    intro M g h; rw [pathG_succ]
    apply Finset.sum_eq_zero; intro t ht; rw [Finset.mem_Ico] at ht
    rw [ih _ _ (by omega), mul_zero]

lemma pathG_one (G : ℕ → (ℕ → ℕ) → Mv) (M : ℕ) (f : ℕ → ℕ) (h : 2 ≤ M) :
    pathG G 1 M f = gapG G (M - 1) f := by
  rw [pathG_succ, Finset.sum_eq_single (M - 1)]
  · rw [pathG_zero, if_pos (by omega), mul_one]
  · intro t ht hne; rw [Finset.mem_Ico] at ht; rw [pathG_zero, if_neg (by omega), mul_zero]
  · intro hn; exfalso; apply hn; rw [Finset.mem_Ico]; omega

lemma pathG_congr (G G' : ℕ → (ℕ → ℕ) → Mv) (k : ℕ) : ∀ M f,
    (∀ s ≤ M, ∀ g, G s g = G' s g) → pathG G k M f = pathG G' k M f := by
  induction k with
  | zero => intro M f _; rfl
  | succ k ih =>
    intro M f h; rw [pathG_succ, pathG_succ]
    apply Finset.sum_congr rfl; intro t ht; rw [Finset.mem_Ico] at ht
    rw [ih _ _ (fun s hs g => h s (by omega) g)]
    unfold gapG; rw [h (t+1) (by omega) f]

lemma pathG_top (G : ℕ → (ℕ → ℕ) → Mv) (k M : ℕ) (f : ℕ → ℕ) (hk : 1 ≤ k) :
    pathG G (k+1) M f = ∑ t ∈ Finset.Ico 1 (M - 1), gapG G t f * pathG G k (M - t) (fun i => f (i + t)) := by
  rw [pathG_succ]
  rcases Nat.lt_or_ge M 2 with hM | hM
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro t ht; simp at ht; omega
    · intro t ht; rw [Finset.mem_Ico] at ht; omega
  rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ M - 1 by omega) (show M - 1 ≤ M by omega),
    Finset.sum_eq_zero (s := Finset.Ico (M-1) M), add_zero]
  intro t ht; rw [Finset.mem_Ico] at ht
  rw [pathG_large G k _ _ (by omega), mul_zero]

lemma pathG_congr_top (G G' : ℕ → (ℕ → ℕ) → Mv) (k M : ℕ) (f : ℕ → ℕ) (hk : 2 ≤ k)
    (h : ∀ s < M, ∀ g, G s g = G' s g) : pathG G k M f = pathG G' k M f := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [pathG_top G k' M f (by omega), pathG_top G' k' M f (by omega)]
  apply Finset.sum_congr rfl; intro t ht; rw [Finset.mem_Ico] at ht
  rw [pathG_congr G G' k' _ _ (fun s hs g => h s (by omega) g)]
  unfold gapG; rw [h (t+1) (by omega) f]

lemma pathG_shift0 (G : ℕ → (ℕ → ℕ) → Mv) (k M : ℕ) (f : ℕ → ℕ) :
    pathG G k M (fun i => f (i + 0)) = pathG G k M f := by simp

lemma pathG_concat (G : ℕ → (ℕ → ℕ) → Mv) (k1 : ℕ) : ∀ k2 M f,
    pathG G (k1 + k2) M f = ∑ j ∈ Finset.range M,
      pathG G k1 (j + 1) f * pathG G k2 (M - j) (fun i => f (i + j)) := by
  induction k1 with
  | zero =>
    intro k2 M f
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; simp only [Finset.range_zero, Finset.sum_empty]
      exact pathG_large G _ _ _ (by omega)
    rw [Finset.sum_eq_single 0]
    · rw [pathG_zero, if_pos rfl, one_mul, zero_add, pathG_shift0, Nat.sub_zero]
    · intro j _ hj; rw [pathG_zero, if_neg (by omega), zero_mul]
    · intro h; exfalso; exact h (Finset.mem_range.2 hM)
  | succ k1 ih =>
    intro k2 M f
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by ring, pathG_succ]
    have L : ∀ t ∈ Finset.Ico 1 M, gapG G t f * pathG G (k1 + k2) (M - t) (fun i => f (i + t))
        = ∑ j ∈ Finset.Ico t M, gapG G t f * pathG G k1 (j - t + 1) (fun i => f (i + t))
          * pathG G k2 (M - j) (fun i => f (i + j)) := by
      intro t ht; rw [Finset.mem_Ico] at ht
      rw [ih, Finset.mul_sum, Finset.range_eq_Ico]
      have := Finset.sum_Ico_add' (fun j => gapG G t f * pathG G k1 (j - t + 1) (fun i => f (i + t))
          * pathG G k2 (M - j) (fun i => f (i + j))) 0 (M - t) t
      rw [show 0 + t = t by ring, show M - t + t = M by omega] at this
      rw [← this]
      apply Finset.sum_congr rfl; intro j hj
      rw [show j + t - t = j by omega, show M - (j + t) = M - t - j by omega, mul_assoc]
      congr 3
      funext i; congr 1; ring
    rw [Finset.sum_congr rfl L]
    rw [Finset.sum_comm' (t' := Finset.range M) (s' := fun j => Finset.Ico 1 (j + 1))]
    · apply Finset.sum_congr rfl; intro j hj
      rw [pathG_succ, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t ht; rw [Finset.mem_Ico] at ht
      rw [show j + 1 - t = j - t + 1 by omega]
    · intro t j; simp only [Finset.mem_Ico, Finset.mem_range]; omega

lemma catalan_range (p : ℕ) (hp : 1 ≤ p) :
    (catalan p : ℂ) = ∑ a ∈ Finset.range p, (catalan a : ℂ) * (catalan (p - 1 - a) : ℂ) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => catalan x * catalan y) q]
  push_cast
  apply Finset.sum_congr rfl; intro a _; congr 3

lemma wt_conv (k : ℕ) (hk : 3 ≤ k) :
    ∑ r ∈ Finset.range (k + 1), wt (r + 1) * wt (k - r + 1) = wt (k + 1) := by
  rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
  · -- k = 2p + 2
    obtain ⟨p, hp⟩ : ∃ p, k = 2 * p + 2 := ⟨q - 1, by omega⟩
    have hp1 : 1 ≤ p := by omega
    have hR : wt (k + 1) = (catalan p : ℂ) := by
      unfold wt; rw [if_pos (by omega)]; congr 2; omega
    rw [hR, catalan_range p hp1]
    have hsub : (Finset.range p).image (fun a => 2 * a + 2) ⊆ Finset.range (k + 1) := by
      intro r hr; simp only [Finset.mem_image, Finset.mem_range] at hr ⊢; omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h => by omega)]
      apply Finset.sum_congr rfl; intro a ha; rw [Finset.mem_range] at ha
      unfold wt; rw [if_pos (by omega), if_pos (by omega)]
      congr 3 <;> omega
    · intro r hr hn
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hr hn
      unfold wt
      split_ifs with h1 h2
      · exfalso; exact hn ((r - 2) / 2) (by omega) (by omega)
      · ring
      · ring
      · ring
  · -- k odd: everything vanishes
    have hR : wt (k + 1) = 0 := by unfold wt; rw [if_neg (by omega)]
    rw [hR]
    apply Finset.sum_eq_zero; intro r hr; rw [Finset.mem_range] at hr
    unfold wt; split_ifs with h1 h2
    · exfalso; omega
    all_goals ring

lemma wt_small (s : ℕ) (h : s ≤ 2) : wt s = 0 := by unfold wt; rw [if_neg (by omega)]

lemma wt_three : wt 3 = 1 := by unfold wt; rw [if_pos (by omega)]; simp

/-- truncated generating sum `∑_{r<N} wt(r+1) · pathG r` -/
noncomputable def SG (G : ℕ → (ℕ → ℕ) → Mv) (N M : ℕ) (g : ℕ → ℕ) : Mv :=
  ∑ r ∈ Finset.range N, C (wt (r + 1)) * pathG G r M g

lemma SG_eq (G : ℕ → (ℕ → ℕ) → Mv) (N M : ℕ) (g : ℕ → ℕ) (h : M ≤ N) :
    SG G N M g = ∑ r ∈ Finset.Ico 2 M, C (wt (r + 1)) * pathG G r M g := by
  unfold SG; symm
  apply Finset.sum_subset
  · intro r hr; simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega
  · intro r _ hr; simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hr
    rcases hr with hr | hr
    · rw [wt_small _ (by omega), map_zero, zero_mul]
    · rw [pathG_large G r M g hr, mul_zero]

lemma root_split (G : ℕ → (ℕ → ℕ) → Mv) (M : ℕ) (f : ℕ → ℕ) (hM : 4 ≤ M) :
    ∑ k ∈ Finset.Ico 2 M, C (wt (k + 1)) * pathG G k M f =
      pathG G 2 M f + ∑ j ∈ Finset.Ico 2 (M - 2),
        SG G M (j + 1) f * SG G M (M - j) (fun i => f (i + j)) := by
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), wt_three, map_one, one_mul]
  congr 1
  set H : ℕ → ℕ → Mv := fun r s => C (wt (r + 1)) * C (wt (s + 1)) * pathG G (r + s) M f with hH
  -- step A
  have hA : ∑ k ∈ Finset.Ico 3 M, C (wt (k + 1)) * pathG G k M f
      = ∑ k ∈ Finset.range M, ∑ r ∈ Finset.range (k + 1), H r (k - r) := by
    rw [← Finset.sum_range_add_sum_Ico _ (show 3 ≤ M by omega)]
    rw [Finset.sum_eq_zero (s := Finset.range 3), zero_add]
    · apply Finset.sum_congr rfl; intro k hk; rw [Finset.mem_Ico] at hk
      have e : ∀ r ∈ Finset.range (k + 1), H r (k - r) =
          C (wt (r + 1) * wt (k - r + 1)) * pathG G k M f := by
        intro r hr; rw [Finset.mem_range] at hr
        simp only [hH, map_mul, show r + (k - r) = k by omega]
      rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← map_sum, wt_conv k hk.1]
    · intro k hk; rw [Finset.mem_range] at hk
      apply Finset.sum_eq_zero; intro r hr; rw [Finset.mem_range] at hr
      simp only [hH]
      rcases Nat.lt_or_ge r 2 with h | h
      · rw [wt_small (r+1) (by omega), map_zero, zero_mul, zero_mul]
      · rw [wt_small (k - r + 1) (by omega), map_zero, mul_zero, zero_mul]
  -- step B
  have hB : ∑ k ∈ Finset.range M, ∑ r ∈ Finset.range (k + 1), H r (k - r)
      = ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M, H r s := by
    have e : ∀ r ∈ Finset.range M, ∑ s ∈ Finset.range M, H r s
        = ∑ k ∈ Finset.Ico r M, H r (k - r) := by
      intro r hr; rw [Finset.mem_range] at hr
      rw [← Finset.sum_subset (s₁ := Finset.range (M - r))]
      · rw [Finset.range_eq_Ico]
        have := Finset.sum_Ico_add' (fun k => H r (k - r)) 0 (M - r) r
        rw [show 0 + r = r by ring, show M - r + r = M by omega] at this
        rw [← this]
        apply Finset.sum_congr rfl; intro s _; rw [show s + r - r = s by omega]
      · intro s hs; simp only [Finset.mem_range] at hs ⊢; omega
      · intro s _ hs; simp only [Finset.mem_range, not_lt] at hs
        simp only [hH]; rw [pathG_large G _ M f (by omega), mul_zero]
    rw [Finset.sum_congr rfl e]
    exact (Finset.sum_comm' (s := Finset.range M) (t := fun r => Finset.Ico r M) (t' := Finset.range M)
      (s' := fun k => Finset.range (k + 1)) (f := fun r k => H r (k - r))
      (fun r k => by simp only [Finset.mem_Ico, Finset.mem_range]; omega)).symm
  rw [hA, hB]
  -- steps C, D, E
  have hC : ∀ r ∈ Finset.range M, ∀ s ∈ Finset.range M, H r s = ∑ j ∈ Finset.range M,
      (C (wt (r + 1)) * pathG G r (j + 1) f) * (C (wt (s + 1)) * pathG G s (M - j) (fun i => f (i + j))) := by
    intro r _ s _
    simp only [hH]; rw [pathG_concat, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [Finset.sum_congr rfl (fun r hr => Finset.sum_congr rfl (hC r hr))]
  rw [Finset.sum_congr rfl (fun r _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  have hD : ∀ j ∈ Finset.range M, ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
      (C (wt (r + 1)) * pathG G r (j + 1) f) * (C (wt (s + 1)) * pathG G s (M - j) (fun i => f (i + j)))
      = SG G M (j + 1) f * SG G M (M - j) (fun i => f (i + j)) := by
    intro j _; unfold SG; rw [Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl hD]
  symm
  apply Finset.sum_subset
  · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
  · intro j hj hn; simp only [Finset.mem_Ico, Finset.mem_range, not_and_or, not_le, not_lt] at hj hn
    rcases hn with hn | hn
    · rw [SG_eq _ _ _ _ (by omega), Finset.Ico_eq_empty (by omega), Finset.sum_empty, zero_mul]
    · rw [SG_eq G M (M - j) _ (by omega), Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero]

lemma pathG_two (G : ℕ → (ℕ → ℕ) → Mv) (M : ℕ) (f : ℕ → ℕ) (hM : 4 ≤ M) :
    pathG G 2 M f = gapG G 1 f * gapG G (M - 2) (fun i => f (i + 1))
      + gapG G (M - 2) f * gapG G 1 (fun i => f (i + (M - 2)))
      + ∑ j ∈ Finset.Ico 2 (M - 2), gapG G j f * gapG G (M - 1 - j) (fun i => f (i + j)) := by
  rw [pathG_top G 1 M f le_rfl]
  have e : ∀ t ∈ Finset.Ico 1 (M - 1), gapG G t f * pathG G 1 (M - t) (fun i => f (i + t))
      = gapG G t f * gapG G (M - 1 - t) (fun i => f (i + t)) := by
    intro t ht; rw [Finset.mem_Ico] at ht
    rw [pathG_one G _ _ (by omega), show M - t - 1 = M - 1 - t by omega]
  rw [Finset.sum_congr rfl e, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    show M - 1 = (M - 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
  rw [show M - 2 + 1 - 1 = M - 2 by omega, show M - 2 + 1 - (M - 2) = 1 by omega,
    show (1 : ℕ) + 1 = 2 by rfl]
  ring

lemma gapG_one (G : ℕ → (ℕ → ℕ) → Mv) (f : ℕ → ℕ) : gapG G 1 f = 1 := by unfold gapG; simp

lemma gapG_ne (G : ℕ → (ℕ → ℕ) → Mv) (t : ℕ) (f : ℕ → ℕ) (h : t ≠ 1) :
    gapG G t f = V (f 0) (f t) * G (t + 1) f := by unfold gapG; rw [if_neg h]

/-- the gap sums with `mb` inserted satisfy the BG recursion -/
lemma pathG_two_mb (M : ℕ) (f : ℕ → ℕ) (hM : 4 ≤ M) :
    pathG (fun s g => mb s g) 2 M f + ∑ j ∈ Finset.Ico 2 (M - 2), mb (j + 1) f * mb (M - j) (fun i => f (i + j))
      = mb M f := by
  rw [mb_rec M f hM, pathG_two _ M f hM, gapG_one, gapG_one, gapG_ne _ _ _ (by omega),
    gapG_ne _ _ _ (by omega)]
  have e : ∀ j ∈ Finset.Ico 2 (M - 2), gapG (fun s g => mb s g) j f
      * gapG (fun s g => mb s g) (M - 1 - j) (fun i => f (i + j))
      = V (f 0) (f j) * V (f j) (f (M - 1)) * mb (j + 1) f * mb (M - j) (fun i => f (i + j)) := by
    intro j hj; rw [Finset.mem_Ico] at hj
    rw [gapG_ne _ _ _ (by omega), gapG_ne _ _ _ (by omega)]
    simp only [zero_add, show M - 1 - j + j = M - 1 by omega, show M - 1 - j + 1 = M - j by omega]
    ring
  rw [Finset.sum_congr rfl e]
  simp only [zero_add, show M - 2 + 1 = M - 1 by omega]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · ring
  · apply Finset.sum_congr rfl; intro j _; ring

lemma mz_eq_Gb (M : ℕ) (g : ℕ → ℕ) (hM : 3 ≤ M) (ih : ∀ s < M, ∀ g, mz s g = mb s g) :
    mz M g = ∑ r ∈ Finset.Ico 2 M, C (wt (r + 1)) * pathG (fun s g => mb s g) r M g := by
  rw [mz_eq M g hM]
  apply Finset.sum_congr rfl; intro r hr; rw [Finset.mem_Ico] at hr
  rw [pathG_congr_top _ _ r M g hr.1 (fun s hs g' => by simp only [if_pos hs]; exact ih s hs g')]

/-- **Mizera's diagram sum satisfies the BG recursion, hence equals `mb`.** -/
theorem mz_eq_mb (M : ℕ) : ∀ f, mz M f = mb M f := by
  induction' M using Nat.strong_induction_on with M ih
  intro f
  rcases Nat.lt_or_ge M 3 with h2 | h3
  · rw [mz_small _ _ (by omega), mb_small _ _ (by omega)]
  rcases Nat.lt_or_ge M 4 with h3' | h4
  · obtain rfl : M = 3 := by omega
    rw [mb_small _ _ le_rfl, mz_eq_Gb 3 f le_rfl ih]
    rw [show Finset.Ico 2 3 = {2} by rfl, Finset.sum_singleton, wt_three, map_one, one_mul,
      pathG_top _ 1 3 f le_rfl, show Finset.Ico 1 (3 - 1) = {1} by rfl, Finset.sum_singleton,
      pathG_one _ _ _ (by norm_num), gapG_one, show 3 - 1 - 1 = 1 by rfl, gapG_one, one_mul]
  rw [mz_eq_Gb M f h3 ih, root_split _ M f h4, ← pathG_two_mb M f h4]
  congr 1
  apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_Ico] at hj
  rw [SG_eq _ _ _ _ (by omega), SG_eq _ _ _ _ (by omega),
    ← mz_eq_Gb (j + 1) f (by omega) (fun s hs g => ih s (by omega) g),
    ← mz_eq_Gb (M - j) _ (by omega) (fun s hs g => ih s (by omega) g),
    ih _ (by omega), ih _ (by omega)]

/-! ### Checks against the paper's printed formulas (`u_{ab} = cot(πα'X_{ab})`, labels `1, …, n`) -/

lemma V_comm (a b : ℕ) : V a b = V b a := by unfold V; rw [key_comm]

lemma mb_four (f : ℕ → ℕ) : mb 4 f = V (f 1) (f 3) + V (f 0) (f 2) := by
  rw [mb_rec 4 f le_rfl, mb_small _ _ (by norm_num), mb_small _ _ (by norm_num)]
  simp

lemma mb_five (f : ℕ → ℕ) : mb 5 f = V (f 1) (f 4) * (V (f 2) (f 4) + V (f 1) (f 3))
    + V (f 0) (f 3) * (V (f 1) (f 3) + V (f 0) (f 2)) + (V (f 0) (f 2) * V (f 2) (f 4) + 1) := by
  rw [mb_rec 5 f (by norm_num), mb_four, mb_four,
    show Finset.Ico 2 (5 - 2) = {2} by rfl, Finset.sum_singleton,
    mb_small _ _ (by norm_num), mb_small _ _ (by norm_num)]
  simp

/-- paper eq. (invKLTex), four points: `m₄ = u₁₃ + u₂₄` -/
theorem check_m4 : mz 4 lab = V 1 3 + V 2 4 := by
  rw [mz_eq_mb, mb_four]; simp only [lab]; ring

/-- paper eq. (invKLTex), five points: `m₅ = (u₁₃u₁₄ + cyc.) + 1` -/
theorem check_m5 : mz 5 lab = V 1 3 * V 1 4 + V 2 4 * V 2 5 + V 3 5 * V 1 3 + V 1 4 * V 2 4
    + V 2 5 * V 3 5 + 1 := by
  rw [mz_eq_mb, mb_five]; simp only [lab]; norm_num; ring

/-- six points (not printed in the paper): Mizera's rule gives the 14 triangulations plus the
6 dissections into a pentagon (weight `C₁ = 1`) and a triangle -/
theorem check_m6 : mz 6 lab =
    V 1 3 * V 1 4 * V 1 5 + V 1 3 * V 1 4 * V 4 6 + V 1 3 * V 1 5 * V 3 5 + V 1 3 * V 3 5 * V 3 6
    + V 1 3 * V 3 6 * V 4 6 + V 1 4 * V 1 5 * V 2 4 + V 1 4 * V 2 4 * V 4 6 + V 1 5 * V 2 4 * V 2 5
    + V 1 5 * V 2 5 * V 3 5 + V 2 4 * V 2 5 * V 2 6 + V 2 4 * V 2 6 * V 4 6 + V 2 5 * V 2 6 * V 3 5
    + V 2 6 * V 3 5 * V 3 6 + V 2 6 * V 3 6 * V 4 6
    + V 1 3 + V 1 5 + V 2 4 + V 2 6 + V 3 5 + V 4 6 := by
  rw [mz_eq_mb, mb_rec 6 lab (by norm_num), mb_five, mb_five,
    show Finset.Ico 2 (6 - 2) = {2, 3} by rfl,
    Finset.sum_insert (show (2:ℕ) ∉ ({3} : Finset ℕ) by decide), Finset.sum_singleton,
    mb_small 3 _ le_rfl, mb_four, mb_four, mb_small 3 _ le_rfl]
  simp only [lab]; norm_num
  try simp only [V_comm 6 2, V_comm 5 2, V_comm 4 2, V_comm 6 3, V_comm 5 3, V_comm 6 4, V_comm 4 1,
    V_comm 3 1, V_comm 5 1, V_comm 6 1]
  ring

/-! ## The final theorem, for Mizera's diagram sum -/

/-- **Main theorem in the variables `u`** (over `ℂ`), for the paper's object: Mizera's diagram sum. -/
theorem main_mz (n : ℕ) (hn : 4 ≤ n) (z : ℕ × ℕ → ℂ)
    (hinj : ∀ j k, 4 ≤ j → j ≤ n → 4 ≤ k → k ≤ n → z (key 2 j) = z (key 2 k) → j = k)
    (hi : ∀ j, 4 ≤ j → j ≤ n → z (key 2 j) ^ 2 + 1 ≠ 0) :
    eval z (mz n lab) = ∑ i ∈ Finset.Icc 4 n, eval z (mz 4 (quad i)) *
      (eval (sh (Tset n) z (key 2 i)) (mz (i - 1) (fun t => t + 2))
        * eval (sh (Tset n) z (key 2 i)) (mz (n - i + 3) (rpoly n i))) := by
  simp only [mz_eq_mb]
  exact main_u n hn z hinj hi

/-- `u_e = cot(π α' X_e)` -/
noncomputable def U (α : ℂ) (X : ℕ × ℕ → ℂ) : ℕ × ℕ → ℂ :=
  fun e => Complex.cot (Real.pi * α * X e)

/-- the paper's shift `X_{2j} → X_{2j} − X_{2i}` (`j ≠ i`, `4 ≤ j ≤ n`), all other `X` kept -/
noncomputable def Xs (n : ℕ) (X : ℕ × ℕ → ℂ) (i : ℕ) : ℕ × ℕ → ℂ :=
  fun e => if e ∈ Tset n ∧ e ≠ key 2 i then X e - X (key 2 i) else X e

lemma cot_sq_add_one {w : ℂ} (h : Complex.sin w ≠ 0) : Complex.cot w ^ 2 + 1 ≠ 0 := by
  rw [Complex.cot_eq_cos_div_sin]
  have : (Complex.cos w / Complex.sin w) ^ 2 + 1 = 1 / Complex.sin w ^ 2 := by
    field_simp; rw [add_comm]; exact Complex.sin_sq_add_cos_sq w
  rw [this]; exact one_div_ne_zero (pow_ne_zero 2 h)

lemma cot_sub' {a b : ℂ} (ha : Complex.sin a ≠ 0) (hb : Complex.sin b ≠ 0)
    (hab : Complex.sin (a - b) ≠ 0) :
    Complex.cot (a - b) = (Complex.cot a * Complex.cot b + 1) / (Complex.cot b - Complex.cot a) := by
  simp only [Complex.cot_eq_cos_div_sin]
  rw [Complex.sin_sub] at hab
  have h2 : Complex.cos b / Complex.sin b - Complex.cos a / Complex.sin a
      = (Complex.sin a * Complex.cos b - Complex.cos a * Complex.sin b) / (Complex.sin a * Complex.sin b) := by
    field_simp
  rw [h2, Complex.sin_sub, Complex.cos_sub]
  field_simp

lemma cot_inj {a b : ℂ} (ha : Complex.sin a ≠ 0) (hb : Complex.sin b ≠ 0)
    (h : Complex.cot a = Complex.cot b) : Complex.sin (a - b) = 0 := by
  simp only [Complex.cot_eq_cos_div_sin] at h
  rw [div_eq_div_iff ha hb] at h
  rw [Complex.sin_sub]; linear_combination -h

/-- **Main theorem in the variables `X`**: with `u_{ab} = cot(πα'X_{ab})`,
`m(1,…,n) = ∑_{i=4}^n m(1,2,3,i) · [m(2,…,i) · m(i,…,n,1,2)]|_{X_{2j} → X_{2j} − X_{2i}}`,
assuming `sin(πα'X_{2j}) ≠ 0` and `sin(πα'(X_{2j} − X_{2k})) ≠ 0` for `4 ≤ j ≠ k ≤ n`.
`m` is Mizera's diagram sum `mz`, evaluated at `u = U α' X`. -/
theorem main_X (n : ℕ) (hn : 4 ≤ n) (α : ℂ) (X : ℕ × ℕ → ℂ)
    (hs : ∀ j, 4 ≤ j → j ≤ n → Complex.sin (Real.pi * α * X (key 2 j)) ≠ 0)
    (hd : ∀ j k, 4 ≤ j → j ≤ n → 4 ≤ k → k ≤ n → j ≠ k →
      Complex.sin (Real.pi * α * (X (key 2 j) - X (key 2 k))) ≠ 0) :
    eval (U α X) (mz n lab) = ∑ i ∈ Finset.Icc 4 n, eval (U α X) (mz 4 (quad i)) *
      (eval (U α (Xs n X i)) (mz (i - 1) (fun t => t + 2))
        * eval (U α (Xs n X i)) (mz (n - i + 3) (rpoly n i))) := by
  have hinj : ∀ j k, 4 ≤ j → j ≤ n → 4 ≤ k → k ≤ n → U α X (key 2 j) = U α X (key 2 k) → j = k := by
    intro j k hj hj' hk hk' h
    by_contra hne
    apply hd j k hj hj' hk hk' hne
    rw [mul_sub]; exact cot_inj (hs j hj hj') (hs k hk hk') h
  have hi : ∀ j, 4 ≤ j → j ≤ n → U α X (key 2 j) ^ 2 + 1 ≠ 0 :=
    fun j hj hj' => cot_sq_add_one (hs j hj hj')
  rw [main_mz n hn (U α X) hinj hi]
  apply Finset.sum_congr rfl; intro i hi'; rw [Finset.mem_Icc] at hi'
  have e : U α (Xs n X i) = sh (Tset n) (U α X) (key 2 i) := by
    funext v
    simp only [U, Xs, sh]
    split_ifs with hv
    · obtain ⟨hvT, hvi⟩ := hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hvT
      rw [Finset.mem_Icc] at hj
      have hji : j ≠ i := fun h => hvi (h ▸ rfl)
      rw [mul_sub]
      exact cot_sub' (hs j hj.1 hj.2) (hs i hi'.1 hi'.2) (by rw [← mul_sub]; exact hd j i hj.1 hj.2 hi'.1 hi'.2 hji)
    · rfl
  rw [e]

end Stringy
