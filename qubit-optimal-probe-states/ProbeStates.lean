import Mathlib

/-!
# Optimal probe states for one-qubit detector tomography

Xiao, Wang, Dong and Zhang (arXiv:2106.09255), Appendix B, conjecture that sets of `M` optimal probe
states for one qubit exist if and only if `M = 4, 6, 8, 12, 20`. We prove that they exist if and only
if `M = 4` or `M ≥ 6`.
-/

open Finset Real

namespace ProbeStates

/-- Equations (B.3)-(B.6) of the paper for `M` one-qubit probe states. `φ j` holds the coordinates of
the `j`-th state in the basis `σ_x/√2, σ_y/√2, σ_z/√2`, so its Bloch vector is `√2 φ j`. -/
structure IsOPS {ι : Type} [Fintype ι] (φ : ι → Fin 3 → ℝ) : Prop where
  pure : ∀ j, ∑ a, φ j a ^ 2 = 1 / 2
  centred : ∀ a, ∑ j, φ j a = 0
  balanced : ∀ a b, ∑ j, φ j a * φ j b = if a = b then (Fintype.card ι : ℝ) / 6 else 0

/-! ### Existence: two parallel rings -/

/-- angle of the `j`-th point of a regular `k`-gon -/
noncomputable def ang (k : ℕ) (j : Fin k) : ℝ := 2 * π * j / k

lemma sum_exp {k : ℕ} (l : ℕ) (hl : 0 < l) (hk : l < k) :
    ∑ j : Fin k, Complex.exp ((l * ang k j : ℝ) * Complex.I) = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hz := Complex.isPrimitiveRoot_exp k hk0
  set z := Complex.exp (2 * π * Complex.I / k) with hzdef
  have h1 : ∀ j : Fin k, Complex.exp ((l * ang k j : ℝ) * Complex.I) = (z ^ l) ^ (j : ℕ) := by
    intro j
    rw [hzdef, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ang]
    congr 1; push_cast; ring
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun j => (z ^ l) ^ j) k]
  have hne : z ^ l ≠ 1 := hz.pow_ne_one_of_pos_of_lt hl.ne' hk
  have h2 : (z ^ l) ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have := mul_geom_sum (z ^ l) k
  rw [h2, sub_self] at this
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)

lemma sum_cos {k : ℕ} (l : ℕ) (hl : 0 < l) (hk : l < k) : ∑ j : Fin k, cos (l * ang k j) = 0 := by
  have := congrArg Complex.re (sum_exp l hl hk)
  simpa only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] using this

lemma sum_sin {k : ℕ} (l : ℕ) (hl : 0 < l) (hk : l < k) : ∑ j : Fin k, sin (l * ang k j) = 0 := by
  have := congrArg Complex.im (sum_exp l hl hk)
  simpa only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.zero_im] using this

/-- `k` states whose Bloch vectors form a horizontal ring of radius `r` at height `z`. -/
noncomputable def ring (k : ℕ) (r z : ℝ) (j : Fin k) : Fin 3 → ℝ :=
  ![r * cos (ang k j) / √2, r * sin (ang k j) / √2, z / √2]

lemma sq2 : (√2 : ℝ) * √2 = 2 := mul_self_sqrt (by norm_num)

lemma div_sq2 (x y : ℝ) : x / √2 * (y / √2) = x * y / 2 := by
  rw [div_mul_div_comm, sq2]

lemma ring_sum {k : ℕ} {r : ℝ} (z : ℝ) (h : 3 ≤ k ∨ r = 0) (a : Fin 3) :
    ∑ j, ring k r z j a = if a = 2 then k * (z / √2) else 0 := by
  have hc : r * ∑ j : Fin k, cos (ang k j) = 0 := by
    rcases h with h | h
    · have := sum_cos (k := k) 1 one_pos (by omega)
      simp only [Nat.cast_one, one_mul] at this; rw [this, mul_zero]
    · rw [h, zero_mul]
  have hs : r * ∑ j : Fin k, sin (ang k j) = 0 := by
    rcases h with h | h
    · have := sum_sin (k := k) 1 one_pos (by omega)
      simp only [Nat.cast_one, one_mul] at this; rw [this, mul_zero]
    · rw [h, zero_mul]
  fin_cases a
  · simp [ring, ← sum_div, ← mul_sum, hc]
  · simp [ring, ← sum_div, ← mul_sum, hs]
  · simp [ring]

lemma ring_mul {k : ℕ} {r : ℝ} (z : ℝ) (h : 3 ≤ k ∨ r = 0) (a b : Fin 3) :
    ∑ j, ring k r z j a * ring k r z j b
      = if a = b then (if a = 2 then k * z ^ 2 / 2 else k * r ^ 2 / 4) else 0 := by
  have hc : r * ∑ j : Fin k, cos (ang k j) = 0 := by
    rcases h with h | h
    · have := sum_cos (k := k) 1 one_pos (by omega)
      simp only [Nat.cast_one, one_mul] at this; rw [this, mul_zero]
    · rw [h, zero_mul]
  have hs : r * ∑ j : Fin k, sin (ang k j) = 0 := by
    rcases h with h | h
    · have := sum_sin (k := k) 1 one_pos (by omega)
      simp only [Nat.cast_one, one_mul] at this; rw [this, mul_zero]
    · rw [h, zero_mul]
  have hc2 : r ^ 2 * ∑ j : Fin k, cos (2 * ang k j) = 0 := by
    rcases h with h | h
    · have := sum_cos (k := k) 2 two_pos (by omega)
      simp only [Nat.cast_ofNat] at this; rw [this, mul_zero]
    · rw [h]; simp
  have hs2 : r ^ 2 * ∑ j : Fin k, sin (2 * ang k j) = 0 := by
    rcases h with h | h
    · have := sum_sin (k := k) 2 two_pos (by omega)
      simp only [Nat.cast_ofNat] at this; rw [this, mul_zero]
    · rw [h]; simp
  have hcc : ∑ j : Fin k, r * cos (ang k j) * (r * cos (ang k j)) / 2 = k * r ^ 2 / 4 := by
    have : ∀ j : Fin k, r * cos (ang k j) * (r * cos (ang k j)) / 2
        = r ^ 2 / 4 + r ^ 2 * cos (2 * ang k j) / 4 := fun j => by rw [cos_two_mul]; ring
    simp only [this, sum_add_distrib, ← sum_div, ← mul_sum, hc2]; simp
  have hss : ∑ j : Fin k, r * sin (ang k j) * (r * sin (ang k j)) / 2 = k * r ^ 2 / 4 := by
    have : ∀ j : Fin k, r * sin (ang k j) * (r * sin (ang k j)) / 2
        = r ^ 2 / 4 - r ^ 2 * cos (2 * ang k j) / 4 := fun j => by
      rw [cos_two_mul, cos_sq']; ring
    simp only [this, sum_sub_distrib, ← sum_div, ← mul_sum, hc2]; simp
  have hcs : ∑ j : Fin k, r * cos (ang k j) * (r * sin (ang k j)) / 2 = 0 := by
    have : ∀ j : Fin k, r * cos (ang k j) * (r * sin (ang k j)) / 2
        = r ^ 2 * sin (2 * ang k j) / 4 := fun j => by rw [sin_two_mul]; ring
    simp only [this, ← sum_div, ← mul_sum, hs2]; simp
  have hsc : ∑ j : Fin k, r * sin (ang k j) * (r * cos (ang k j)) / 2 = 0 := by
    rw [← hcs]; exact sum_congr rfl fun _ _ => by ring
  have hcz : ∑ j : Fin k, r * cos (ang k j) * z / 2 = 0 := by
    rw [← sum_div, ← sum_mul, ← mul_sum, hc]; simp
  have hsz : ∑ j : Fin k, r * sin (ang k j) * z / 2 = 0 := by
    rw [← sum_div, ← sum_mul, ← mul_sum, hs]; simp
  have hzc : ∑ j : Fin k, z * (r * cos (ang k j)) / 2 = 0 := by
    rw [← hcz]; exact sum_congr rfl fun _ _ => by ring
  have hzs : ∑ j : Fin k, z * (r * sin (ang k j)) / 2 = 0 := by
    rw [← hsz]; exact sum_congr rfl fun _ _ => by ring
  fin_cases a <;> fin_cases b <;> simp [ring, div_sq2] <;>
    first | exact hcc | exact hss | exact hcs | exact hsc | exact hcz | exact hsz | exact hzc | exact hzs | ring

lemma ring_pure {k : ℕ} {r z : ℝ} (h : r ^ 2 + z ^ 2 = 1) (j : Fin k) :
    ∑ a, ring k r z j a ^ 2 = 1 / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have h3 := sin_sq_add_cos_sq (ang k j)
  simp only [ring, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    div_pow, h2]
  linear_combination h / 2 + r ^ 2 / 2 * h3

lemma ring_inj {k : ℕ} {r : ℝ} (z : ℝ) (h : r ≠ 0 ∨ k ≤ 1) : Function.Injective (ring k r z) := by
  intro i j hij
  rcases h with hr | hk
  · have h2 : (√2 : ℝ) ≠ 0 := by positivity
    have hc : cos (ang k i) = cos (ang k j) := by
      have := congrFun hij 0
      simp only [ring, Matrix.cons_val_zero] at this
      field_simp at this; exact this
    have hs : sin (ang k i) = sin (ang k j) := by
      have := congrFun hij 1
      simp only [ring, Matrix.cons_val_one, Matrix.cons_val_zero] at this
      field_simp at this; exact this
    have hk : (0:ℝ) < k := by exact_mod_cast i.pos
    have hrange : ∀ i : Fin k, 0 ≤ ang k i ∧ ang k i < 2 * π := by
      intro i
      have hi : ((i : ℕ) : ℝ) < k := by exact_mod_cast i.2
      refine ⟨by unfold ang; positivity, ?_⟩
      unfold ang
      rw [div_lt_iff₀ hk]
      exact mul_lt_mul_of_pos_left hi (by positivity)
    have hd : cos (ang k i - ang k j) = 1 := by
      rw [cos_sub, hc, hs]; nlinarith [sin_sq_add_cos_sq (ang k j)]
    have h0 := (cos_eq_one_iff_of_lt_of_lt (by linarith [(hrange i).1, (hrange j).2])
      (by linarith [(hrange i).2, (hrange j).1])).1 hd
    have h1 : ang k i = ang k j := by linarith
    unfold ang at h1
    have : ((i : ℕ) : ℝ) = (j : ℕ) := by field_simp at h1; exact h1
    exact Fin.ext (by exact_mod_cast this)
  · exact Fin.ext (by omega)

/-- Two rings of `k` and `m` states. For `m = 1`, `k = 3` this is the tetrahedron. -/
theorem two_rings {k m : ℕ} (hk : 3 ≤ k) (h1 : m < 3 * k)
    (h2 : (3 ≤ m ∧ k < 3 * m) ∨ (m = 1 ∧ k = 3)) :
    ∃ φ : Fin k ⊕ Fin m → Fin 3 → ℝ, Function.Injective φ ∧ IsOPS φ := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set s : ℝ := √(1 / (3 * k * m)) with hs
  have hsp : 0 < s := sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 1 / (3 * k * m) := sq_sqrt (by positivity)
  have hs3 : 3 * k * m * s ^ 2 = 1 := by rw [hs2]; field_simp
  have ha : (m * s) ^ 2 < 1 := by
    have : (m:ℝ) < 3 * k := by exact_mod_cast h1
    calc (m * s) ^ 2 = m * (m * s ^ 2) := by ring
      _ < 3 * k * (m * s ^ 2) := by gcongr
      _ = 1 := by rw [← hs3]; ring
  have hb : (-(k * s)) ^ 2 ≤ 1 := by
    have : (k:ℝ) ≤ 3 * m := by exact_mod_cast (by omega : k ≤ 3 * m)
    calc (-(k * s)) ^ 2 = k * (k * s ^ 2) := by ring
      _ ≤ 3 * m * (k * s ^ 2) := by gcongr
      _ = 1 := by rw [← hs3]; ring
  obtain ⟨r₁, hr1, e1⟩ : ∃ r : ℝ, r ≠ 0 ∧ r ^ 2 + (m * s) ^ 2 = 1 :=
    ⟨√(1 - (m * s) ^ 2), (sqrt_pos.2 (by linarith)).ne', by rw [sq_sqrt (by linarith)]; ring⟩
  obtain ⟨r₂, e2⟩ : ∃ r : ℝ, r ^ 2 + (-(k * s)) ^ 2 = 1 :=
    ⟨√(1 - (-(k * s)) ^ 2), by rw [sq_sqrt (by linarith)]; ring⟩
  have hm' : 3 ≤ m ∨ r₂ = 0 := by
    rcases h2 with h | ⟨rfl, rfl⟩
    · exact Or.inl h.1
    · right
      have : r₂ ^ 2 = 0 := by push_cast at *; linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have hinj2 : r₂ ≠ 0 ∨ m ≤ 1 := by
    rcases h2 with h | ⟨rfl, rfl⟩
    · left
      rintro rfl
      have h3 : (k:ℝ) < 3 * m := by exact_mod_cast h.2
      have h4 : k * (k * s ^ 2) < 3 * m * (k * s ^ 2) := by gcongr
      nlinarith
    · right; exact le_rfl
  refine ⟨Sum.elim (ring k r₁ (m * s)) (ring m r₂ (-(k * s))),
    Function.Injective.sumElim (ring_inj _ (Or.inl hr1)) (ring_inj _ hinj2) ?_, ?_, ?_, ?_⟩
  · intro i j h
    have h3 := congrFun h 2
    simp only [ring, Matrix.cons_val] at h3
    have h4 : (√2 : ℝ) ≠ 0 := by positivity
    have h5 : m * s = -(k * s) := by field_simp at h3; linarith
    have : 0 < m * s := by positivity
    have : 0 < k * s := by positivity
    linarith
  · rintro (j | j)
    · exact ring_pure e1 j
    · exact ring_pure e2 j
  · intro a
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [ring_sum _ (Or.inl hk), ring_sum _ hm']
    split_ifs <;> ring
  · intro a b
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [ring_mul _ (Or.inl hk), ring_mul _ hm']
    simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast
    have z1 : (k:ℝ) * (m * s) ^ 2 / 2 + m * (-(k * s)) ^ 2 / 2 = (k + m) / 6 := by
      linear_combination (k + m) / 6 * hs3
    have z2 : (k:ℝ) * r₁ ^ 2 / 4 + m * r₂ ^ 2 / 4 = (k + m) / 6 := by
      linear_combination k / 4 * e1 + m / 4 * e2 - z1 / 2
    split_ifs
    · exact z1
    · exact z2
    · ring

/-- Relabelling the states. -/
lemma IsOPS.comp {ι κ : Type} [Fintype ι] [Fintype κ] {φ : ι → Fin 3 → ℝ} (h : IsOPS φ) (e : κ ≃ ι) :
    IsOPS (φ ∘ e) :=
  ⟨fun j => h.pure _, fun a => by rw [← h.centred a]; exact e.sum_comp fun j => φ j a,
    fun a b => by
      rw [Fintype.card_congr e, ← h.balanced a b]; exact e.sum_comp fun j => φ j a * φ j b⟩

theorem exists_ops {M : ℕ} (hM : M = 4 ∨ 6 ≤ M) :
    ∃ φ : Fin M → Fin 3 → ℝ, Function.Injective φ ∧ IsOPS φ := by
  obtain ⟨k, m, hkm, h0, h1, h2⟩ : ∃ k m, M = k + m ∧ 3 ≤ k ∧ m < 3 * k ∧
      ((3 ≤ m ∧ k < 3 * m) ∨ (m = 1 ∧ k = 3)) := by
    rcases hM with rfl | h
    · exact ⟨3, 1, by norm_num, le_rfl, by norm_num, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨M / 2, M - M / 2, by omega, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
  subst hkm
  obtain ⟨φ, hi, hφ⟩ := two_rings h0 h1 h2
  exact ⟨φ ∘ finSumFinEquiv.symm, hi.comp finSumFinEquiv.symm.injective, hφ.comp _⟩

/-! ### Non-existence for `M ≤ 3` and `M = 5` -/

/-- `1 - (Gram matrix)`; a projection of trace `M - 4`. -/
noncomputable def P {M : ℕ} (φ : Fin M → Fin 3 → ℝ) (i j : Fin M) : ℝ :=
  (if i = j then 1 else 0) - 1 / M - 6 / M * ∑ a, φ i a * φ j a

section
variable {M : ℕ} {φ : Fin M → Fin 3 → ℝ}

lemma P_symm (i j : Fin M) : P φ i j = P φ j i := by
  unfold P; simp only [eq_comm (a := i), mul_comm (φ i _)]

lemma P_row (hM : 0 < M) (h : IsOPS φ) (i : Fin M) : ∑ j, P φ i j = 0 := by
  have hM' : (M:ℝ) ≠ 0 := by positivity
  have h1 : ∑ j, ∑ a, φ i a * φ j a = 0 := by
    rw [sum_comm]; simp only [← mul_sum, h.centred, mul_zero, sum_const_zero]
  unfold P
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, h1]
  simp [hM']

lemma P_diag (h : IsOPS φ) (i : Fin M) : P φ i i = 1 - 4 / M := by
  have := h.pure i
  simp only [pow_two] at this
  rw [P, ite_eq_left rfl, this]; ring

lemma P_idem (hM : 0 < M) (h : IsOPS φ) (i k : Fin M) : ∑ j, P φ i j * P φ j k = P φ i k := by
  have hM' : (M:ℝ) ≠ 0 := by positivity
  have h1 : ∑ j, (∑ a, φ i a * φ j a) * P φ j k = 0 := by
    have e : ∀ a, ∑ j, φ j a * P φ j k = 0 := by
      intro a
      have e2 : ∑ j, φ j a * ∑ b, φ j b * φ k b = M / 6 * φ k a := by
        simp only [mul_sum, ← mul_assoc]
        rw [sum_comm]
        simp only [← sum_mul, h.balanced, Fintype.card_fin, ite_mul, zero_mul]
        simp
      unfold P
      simp only [mul_sub, sum_sub_distrib]
      have e3 : ∑ j, φ j a * (6 / M * ∑ b, φ j b * φ k b) = φ k a := by
        rw [show ∑ j, φ j a * (6 / M * ∑ b, φ j b * φ k b)
          = 6 / M * ∑ j, φ j a * ∑ b, φ j b * φ k b by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring, e2]
        field_simp
      rw [e3, ← sum_mul, h.centred]; simp
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    have : ∀ j, φ i a * φ j a * P φ j k = φ i a * (φ j a * P φ j k) := fun j => by ring
    simp only [this, ← mul_sum, e, mul_zero]
  have h2 : ∑ j, P φ j k = 0 := by simp only [P_symm _ k]; exact P_row hM h k
  have h3 : ∀ j, P φ i j * P φ j k = (if i = j then P φ j k else 0) - 1 / M * P φ j k
      - 6 / M * ((∑ a, φ i a * φ j a) * P φ j k) := by
    intro j; conv_lhs => rw [P]
    split_ifs <;> ring
  simp only [h3, sum_sub_distrib, ← mul_sum, h1, h2]
  simp

lemma P_sq (hM : 0 < M) (h : IsOPS φ) (i : Fin M) : ∑ j, P φ i j ^ 2 = 1 - 4 / M := by
  rw [← P_diag h i, ← P_idem hM h i i]
  exact sum_congr rfl fun j _ => by rw [P_symm j i, pow_two]

theorem no_ops (hM : 0 < M) (h : IsOPS φ) : M = 4 ∨ 6 ≤ M := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have i : Fin M := ⟨0, hM⟩
  have h4 : 4 ≤ M := by
    have h1 : (0:ℝ) ≤ 1 - 4 / M := by rw [← P_sq hM h i]; positivity
    have : (4:ℝ) / M ≤ 1 := by linarith
    rw [div_le_one hMr] at this
    exact_mod_cast this
  by_contra hc
  have h5 : M = 5 := by omega
  subst h5
  have hs : ∀ i, ∑ j, P φ i j ^ 2 = 1 / 5 := fun i => by rw [P_sq hM h i]; norm_num
  have hle : ∀ i j, P φ i j ^ 2 ≤ 1 / 25 := by
    intro i j
    rw [← P_idem hM h i j]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have : ∑ k, P φ k j ^ 2 = 1 / 5 := by simp only [P_symm _ j]; exact hs j
    rw [hs, this]; norm_num
  have heq : ∀ j, P φ i j ^ 2 = 1 / 25 := by
    have h1 : ∑ j, (1 / 25 - P φ i j ^ 2) = 0 := by rw [sum_sub_distrib, hs]; norm_num
    intro j
    have := (sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hle i j)).1 h1 j (mem_univ j)
    linarith
  have hpm : ∀ j, P φ i j = 1 / 5 ∨ P φ i j = -(1 / 5) := fun j =>
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [heq]; norm_num)
  have hrow := P_row hM h i
  rw [Fin.sum_univ_five] at hrow
  rcases hpm 0 with a | a <;> rcases hpm 1 with b | b <;> rcases hpm 2 with c | c <;>
    rcases hpm 3 with d | d <;> rcases hpm 4 with e | e <;>
    rw [a, b, c, d, e] at hrow <;> norm_num at hrow

end

/-- **Main theorem.** For `M ≥ 1`, a set of `M` distinct optimal one-qubit probe states exists if and
only if `M = 4` or `M ≥ 6`. -/
theorem ops_iff {M : ℕ} (hM : 0 < M) :
    (∃ φ : Fin M → Fin 3 → ℝ, Function.Injective φ ∧ IsOPS φ) ↔ M = 4 ∨ 6 ≤ M :=
  ⟨fun ⟨_, _, h⟩ => no_ops hM h, exists_ops⟩

/-- The conjecture that optimal probe states exist exactly for `M = 4, 6, 8, 12, 20` is false. -/
theorem conjecture_false :
    ¬ ∀ M : ℕ, 0 < M → ((∃ φ : Fin M → Fin 3 → ℝ, IsOPS φ) ↔ M ∈ ({4, 6, 8, 12, 20} : Finset ℕ)) := by
  intro h
  obtain ⟨φ, _, hφ⟩ := exists_ops (M := 7) (by norm_num)
  exact absurd ((h 7 (by norm_num)).1 ⟨φ, hφ⟩) (by decide)

end ProbeStates

#print axioms ProbeStates.ops_iff
#print axioms ProbeStates.conjecture_false
