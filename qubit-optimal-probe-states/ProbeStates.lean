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


open Finset Real Matrix
open scoped ComplexOrder

namespace ProbeStates

/-! ### Qubit states and their coordinates (Section 2 of the paper) -/

/-- Pauli matrices `σ_x, σ_y, σ_z`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | 2 => !![1, 0; 0, -1]

/-- The orthonormal basis `Ω` of Hermitian `2 × 2` matrices: `I/√2, σ_x/√2, σ_y/√2, σ_z/√2`. -/
noncomputable def Ω : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  Fin.cons (((√2)⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) fun b => ((√2)⁻¹ : ℝ) • pauli b

/-- A qubit state: a positive semidefinite `2 × 2` matrix of trace `1`. -/
def IsState (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- Coordinates `φ_b = Tr(ρ Ω_b)` of a state in the basis `Ω` (a real number, since both are Hermitian). -/
noncomputable def coef (ρ : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 4) : ℝ := (ρ * Ω b).trace.re

/-- Bloch vector `v_a = Tr(ρ σ_a)`. -/
noncomputable def bloch (ρ : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 3) : ℝ := (ρ * pauli a).trace.re

lemma coef_zero (ρ : Matrix (Fin 2) (Fin 2) ℂ) (h : ρ.trace = 1) : coef ρ 0 = (√2)⁻¹ := by
  simp only [coef, Ω, Fin.cons_zero, mul_smul_comm, mul_one, trace_smul, h]
  simp [Complex.real_smul]
  have := sq2
  field_simp
  linarith

lemma coef_succ (ρ : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 3) : coef ρ a.succ = bloch ρ a / √2 := by
  simp only [coef, Ω, Fin.cons_succ, mul_smul_comm, trace_smul, bloch]
  rw [Complex.real_smul, Complex.re_ofReal_mul]; ring

lemma bloch_entries (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    bloch ρ 0 = (ρ 0 1 + ρ 1 0).re ∧ bloch ρ 1 = (ρ 1 0 - ρ 0 1).im ∧ bloch ρ 2 = (ρ 0 0 - ρ 1 1).re := by
  rw [Matrix.eta_fin_two ρ]
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [bloch, pauli, trace_fin_two, Matrix.mul_fin_two] <;> ring

/-- The Bloch vector of a state has length at most `1`. -/
lemma bloch_le (ρ : Matrix (Fin 2) (Fin 2) ℂ) (h : IsState ρ) : ∑ a, bloch ρ a ^ 2 ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := bloch_entries ρ
  have hd := h.1.det_nonneg
  have hH := h.1.isHermitian
  have e01 : ρ 1 0 = star (ρ 0 1) := by
    have := congrFun (congrFun hH 1) 0; simpa [conjTranspose_apply] using this.symm
  have e00 : (ρ 0 0).im = 0 := by
    have := congrFun (congrFun hH 0) 0
    simp only [conjTranspose_apply, RCLike.star_def] at this
    have := congrArg Complex.im this; simp at this; linarith
  have e11 : (ρ 1 1).im = 0 := by
    have := congrFun (congrFun hH 1) 1
    simp only [conjTranspose_apply, RCLike.star_def] at this
    have := congrArg Complex.im this; simp at this; linarith
  have tr := congrArg Complex.re h.2
  simp only [trace_fin_two, Complex.add_re, Complex.one_re] at tr
  rw [det_fin_two, e01] at hd
  have hd' := (Complex.nonneg_iff.1 hd).1
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.zero_re, e00, e11] at hd'
  rw [Fin.sum_univ_three, h1, h2, h3, e01]
  simp only [Complex.add_re, Complex.sub_im, Complex.sub_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  nlinarith

/-- The state with a given Bloch vector of length `1`. -/
noncomputable def pureState (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 + v 2) / 2 : ℝ), ((v 0 : ℂ) - v 1 * Complex.I) / 2; ((v 0 : ℂ) + v 1 * Complex.I) / 2, ((1 - v 2) / 2 : ℝ)]

lemma pureState_bloch (v : Fin 3 → ℝ) (a : Fin 3) : bloch (pureState v) a = v a := by
  obtain ⟨h1, h2, h3⟩ := bloch_entries (pureState v)
  fin_cases a
  · show bloch (pureState v) 0 = v 0
    rw [h1]; simp [pureState]; try ring
  · show bloch (pureState v) 1 = v 1
    rw [h2]; simp [pureState]; try ring
  · show bloch (pureState v) 2 = v 2
    rw [h3]; simp [pureState]; try ring

lemma pureState_state (v : Fin 3 → ℝ) (hv : ∑ a, v a ^ 2 = 1) : IsState (pureState v) := by
  rw [Fin.sum_univ_three] at hv
  refine ⟨?_, ?_⟩
  · by_cases h2 : v 2 = -1
    · have h0 : v 0 = 0 := by nlinarith
      have h1 : v 1 = 0 := by nlinarith
      have : pureState v = vecMulVec ![0, 1] (star ![0, 1]) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pureState, vecMulVec, h0, h1, h2] <;> norm_num
      rw [this]; exact posSemidef_vecMulVec_self_star _
    · have hp : 0 < 1 + v 2 := by
        have : v 2 ^ 2 ≤ 1 := by nlinarith
        have : -1 ≤ v 2 := by nlinarith
        exact lt_of_le_of_ne (by linarith) (fun h => h2 (by linarith))
      set u : Fin 2 → ℂ := ![((1 + v 2 : ℝ) : ℂ), (v 0 : ℂ) + v 1 * Complex.I]
      have : pureState v = ((2 * (1 + v 2))⁻¹ : ℝ) • vecMulVec u (star u) := by
        have hne : (1 + v 2 : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
        have hc : (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 = 1 - (v 2 : ℂ) ^ 2 := by
          have := congrArg (fun x : ℝ => (x : ℂ)) hv; push_cast at this; linear_combination this
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [pureState, vecMulVec, u, Complex.real_smul] <;> field_simp <;>
          first | ring1 | linear_combination (-1 : ℂ) * hc + (v 1 : ℂ) ^ 2 * Complex.I_sq
      rw [this]; exact (posSemidef_vecMulVec_self_star u).smul (by positivity)
  · simp [pureState, trace_fin_two]; push_cast; ring

lemma state_eq (ρ : Matrix (Fin 2) (Fin 2) ℂ) (h : IsState ρ) : ρ = pureState (bloch ρ) := by
  obtain ⟨h1, h2, h3⟩ := bloch_entries ρ
  have hH := h.1.isHermitian
  have e01 : ρ 1 0 = star (ρ 0 1) := by
    have := congrFun (congrFun hH 1) 0; simpa [conjTranspose_apply] using this.symm
  have e00 : (ρ 0 0).im = 0 := by
    have := congrFun (congrFun hH 0) 0
    simp only [conjTranspose_apply, RCLike.star_def] at this
    have := congrArg Complex.im this; simp at this; linarith
  have e11 : (ρ 1 1).im = 0 := by
    have := congrFun (congrFun hH 1) 1
    simp only [conjTranspose_apply, RCLike.star_def] at this
    have := congrArg Complex.im this; simp at this; linarith
  have tr := congrArg Complex.re h.2
  simp only [trace_fin_two, Complex.add_re, Complex.one_re] at tr
  rw [e01] at h1 h2
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pureState, h1, h2, h3, e00, e11, e01] <;> linarith

variable {M : ℕ}

/-- The parameterization matrix `X` of the paper: row `j` holds the coordinates of the `j`-th probe state. -/
noncomputable def Xm (ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin M) (Fin 4) ℝ :=
  Matrix.of fun j b => coef (ρ j) b

/-- `Xᵀ X`. -/
noncomputable def Gm (ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ := (Xm ρ)ᵀ * Xm ρ

/-- The UMSE index `M Tr (Xᵀ X)⁻¹` (up to the factor `(n-1)/(4N)`). -/
noncomputable def umse (ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) : ℝ := M * (Gm ρ)⁻¹.trace

/-- `‖X x‖²`. -/
noncomputable def qf (ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ j, (∑ b, Xm ρ j b * x b) ^ 2

/-- Unit vectors. -/
def unitV : Set (Fin 4 → ℝ) := {x | ∑ b, x b ^ 2 = 1}

/-- Squares of the largest and smallest singular values of `X`. -/
noncomputable def smax (ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) : ℝ := sSup (qf ρ '' unitV)
noncomputable def smin (ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) : ℝ := sInf (qf ρ '' unitV)

/-- The condition number `σ_max(X) / σ_min(X)`. -/
noncomputable def cond (ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) : ℝ := √(smax ρ / smin ρ)

/-- **Optimal probe states** (Section 3.2): `M` qubit states for which `Xᵀ X` is invertible and both indices
take the minimum values of Theorem 1 for `d = 2`, namely `M Tr(XᵀX)⁻¹ = d⁴ + d³ - d² = 20` and
`cond(X) = √(d + 1) = √3`. That these are lower bounds is `umse_ge` and `cond_ge`. -/
def IsOptimal (ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ j, IsState (ρ j)) ∧ (Gm ρ).det ≠ 0 ∧ umse ρ = 20 ∧ cond ρ = √3

/-- The coordinates of the states in the basis `σ/√2`, as in `IsOPS`. -/
noncomputable def phi (ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin M) (a : Fin 3) : ℝ := coef (ρ j) a.succ

section entries
variable (ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) (hρ : ∀ j, IsState (ρ j))
include hρ

lemma Xm_zero (j : Fin M) : Xm ρ j 0 = (√2)⁻¹ := coef_zero _ (hρ j).2

lemma G00 : Gm ρ 0 0 = M / 2 := by
  rw [Gm, Matrix.mul_apply]; simp only [transpose_apply, Xm_zero ρ hρ]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_inv, sq2]; ring

lemma G0s (a : Fin 3) : Gm ρ 0 a.succ = (√2)⁻¹ * ∑ j, phi ρ j a := by
  rw [Gm, Matrix.mul_apply, mul_sum]; simp only [transpose_apply, Xm_zero ρ hρ]; rfl

lemma Gs0 (a : Fin 3) : Gm ρ a.succ 0 = (√2)⁻¹ * ∑ j, phi ρ j a := by
  rw [Gm, Matrix.mul_apply, mul_sum]; simp only [transpose_apply, Xm_zero ρ hρ]
  exact sum_congr rfl fun j _ => mul_comm (coef (ρ j) a.succ) _

lemma Gss (a b : Fin 3) : Gm ρ a.succ b.succ = ∑ j, phi ρ j a * phi ρ j b := by
  rw [Gm, Matrix.mul_apply]; rfl

lemma phi_le (j : Fin M) : ∑ a, phi ρ j a ^ 2 ≤ 1 / 2 := by
  have h := bloch_le _ (hρ j)
  simp only [phi, coef_succ, div_pow, sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  rw [← sum_div]; linarith

end entries

/-- Frobenius inner product. -/
def frob {m : ℕ} (P Q : Matrix (Fin m) (Fin 4) ℝ) : ℝ := (Pᵀ * Q).trace

lemma frob_eq {m : ℕ} (P Q : Matrix (Fin m) (Fin 4) ℝ) :
    frob P Q = ∑ p : Fin 4 × Fin m, P p.2 p.1 * Q p.2 p.1 := by
  simp [frob, trace, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type]

lemma frob_cs {m : ℕ} (P Q : Matrix (Fin m) (Fin 4) ℝ) : frob P Q ^ 2 ≤ frob P P * frob Q Q := by
  rw [frob_eq, frob_eq, frob_eq]
  have := sum_mul_sq_le_sq_mul_sq univ (fun p : Fin 4 × Fin m => P p.2 p.1) (fun p => Q p.2 p.1)
  simpa [sq] using this

lemma frob_nonneg {m : ℕ} (P : Matrix (Fin m) (Fin 4) ℝ) : 0 ≤ frob P P := by
  rw [frob_eq]; exact sum_nonneg fun p _ => mul_self_nonneg _

lemma frob_zero {m : ℕ} (P : Matrix (Fin m) (Fin 4) ℝ) (h : frob P P = 0) : P = 0 := by
  rw [frob_eq] at h
  have := (sum_eq_zero_iff_of_nonneg fun p _ => mul_self_nonneg (P p.2 p.1)).1 h
  ext j b; simpa using this (b, j) (mem_univ _)

lemma frob_sub {m : ℕ} (P Q : Matrix (Fin m) (Fin 4) ℝ) (t : ℝ) :
    frob (P - t • Q) (P - t • Q) = frob P P - 2 * t * frob P Q + t ^ 2 * frob Q Q := by
  have : frob Q P = frob P Q := by
    unfold frob; rw [← trace_transpose, transpose_mul, transpose_transpose]
  unfold frob at this ⊢
  simp only [transpose_sub, transpose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul, smul_smul, this]
  ring

/-- The weights `1, 3, 3, 3`. -/
noncomputable def Aw : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, 3, 3, 3]

section bounds
variable (ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) (hρ : ∀ j, IsState (ρ j))
include hρ

lemma G_symm : (Gm ρ)ᵀ = Gm ρ := by simp [Gm, transpose_mul]

lemma sumsq_le : ∑ a, ∑ j, phi ρ j a ^ 2 ≤ M / 2 := by
  rw [sum_comm]
  calc ∑ j, ∑ a, phi ρ j a ^ 2 ≤ ∑ _j : Fin M, (1 / 2 : ℝ) := sum_le_sum fun j _ => phi_le ρ hρ j
    _ = M / 2 := by simp; ring

lemma frobQ : frob (Xm ρ * Aw) (Xm ρ * Aw) = M / 2 + 9 * ∑ a, ∑ j, phi ρ j a ^ 2 := by
  unfold frob
  rw [transpose_mul, show Awᵀ = Aw by simp [Aw], Matrix.mul_assoc, ← Matrix.mul_assoc (Xm ρ)ᵀ,
    ← Gm, ← Matrix.mul_assoc]
  simp only [trace, Aw, diagonal_mul, mul_diagonal, diag_apply, Fin.sum_univ_four]
  have h0 := G00 ρ hρ
  have h1 := Gss ρ hρ 0 0; have h2 := Gss ρ hρ 1 1; have h3 := Gss ρ hρ 2 2
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h1 h2 h3
  have h3' : Gm ρ 3 3 = ∑ j, phi ρ j 2 * phi ρ j 2 := h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Fin.sum_univ_three, sq]
  rw [h0, h1, h2, h3']; simp [Matrix.vecHead, Matrix.vecTail]; ring

/-- **Theorem 1 of the paper, first half, for `d = 2`.** `M Tr(XᵀX)⁻¹ ≥ 20`. -/
theorem umse_ge (hdet : (Gm ρ).det ≠ 0) : 20 ≤ umse ρ := by
  have hu : IsUnit (Gm ρ).det := isUnit_iff_ne_zero.2 hdet
  set Gi := (Gm ρ)⁻¹
  have hGi : Gm ρ * Gi = 1 := mul_nonsing_inv _ hu
  have hGi' : Gi * Gm ρ = 1 := nonsing_inv_mul _ hu
  have hsym : Giᵀ = Gi := by rw [transpose_nonsing_inv, G_symm ρ hρ]
  have hPQ : frob (Xm ρ * Gi) (Xm ρ * Aw) = 10 := by
    unfold frob
    rw [transpose_mul, hsym, Matrix.mul_assoc, ← Matrix.mul_assoc (Xm ρ)ᵀ, ← Gm, ← Matrix.mul_assoc, hGi',
      Matrix.one_mul]
    simp [Aw, trace, Fin.sum_univ_four]; norm_num
  have hPP : frob (Xm ρ * Gi) (Xm ρ * Gi) = Gi.trace := by
    unfold frob
    rw [transpose_mul, hsym, Matrix.mul_assoc, ← Matrix.mul_assoc (Xm ρ)ᵀ, ← Gm, ← Matrix.mul_assoc, hGi',
      Matrix.one_mul]
  have cs := frob_cs (Xm ρ * Gi) (Xm ρ * Aw)
  rw [hPQ, hPP, frobQ ρ hρ] at cs
  have h1 := sumsq_le ρ hρ
  have h2 : 0 ≤ Gi.trace := hPP ▸ frob_nonneg _
  unfold umse
  nlinarith

/-- **Theorem 1 of the paper, equality case, for `d = 2`.** If `M Tr(XᵀX)⁻¹ = 20`, the states satisfy
equations (B.3)-(B.6). -/
theorem isOPS_of_umse (hdet : (Gm ρ).det ≠ 0) (h20 : umse ρ = 20) : IsOPS (phi ρ) := by
  have hu : IsUnit (Gm ρ).det := isUnit_iff_ne_zero.2 hdet
  set Gi := (Gm ρ)⁻¹
  have hGi : Gm ρ * Gi = 1 := mul_nonsing_inv _ hu
  have hGi' : Gi * Gm ρ = 1 := nonsing_inv_mul _ hu
  have hsym : Giᵀ = Gi := by rw [transpose_nonsing_inv, G_symm ρ hρ]
  have hPQ : frob (Xm ρ * Gi) (Xm ρ * Aw) = 10 := by
    unfold frob
    rw [transpose_mul, hsym, Matrix.mul_assoc, ← Matrix.mul_assoc (Xm ρ)ᵀ, ← Gm, ← Matrix.mul_assoc, hGi',
      Matrix.one_mul]
    simp [Aw, trace, Fin.sum_univ_four]; norm_num
  have hPP : frob (Xm ρ * Gi) (Xm ρ * Gi) = Gi.trace := by
    unfold frob
    rw [transpose_mul, hsym, Matrix.mul_assoc, ← Matrix.mul_assoc (Xm ρ)ᵀ, ← Gm, ← Matrix.mul_assoc, hGi',
      Matrix.one_mul]
  have cs := frob_cs (Xm ρ * Gi) (Xm ρ * Aw)
  have hQ := frobQ ρ hρ
  rw [hPQ, hPP, hQ] at cs
  have h1 := sumsq_le ρ hρ
  have hM : (0 : ℝ) < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · exfalso; unfold umse at h20
      have h' : (M : ℝ) = 0 := by exact_mod_cast h
      rw [h', zero_mul] at h20; norm_num at h20
    · exact_mod_cast h
  have htr : Gi.trace = 20 / M := by unfold umse at h20; field_simp; linarith
  -- the purity sum is maximal
  have hS : ∑ a, ∑ j, phi ρ j a ^ 2 = M / 2 := by
    rw [htr] at cs
    have : 100 ≤ 20 / M * (M / 2 + 9 * ∑ a, ∑ j, phi ρ j a ^ 2) := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hM] at this
    linarith
  -- equality in Cauchy-Schwarz
  have hz := frob_sub (Xm ρ * Gi) (Xm ρ * Aw) (2 / M)
  rw [hPQ, hPP, hQ, hS, htr] at hz
  have hz' : frob (Xm ρ * Gi - (2 / M : ℝ) • (Xm ρ * Aw)) (Xm ρ * Gi - (2 / M : ℝ) • (Xm ρ * Aw)) = 0 := by
    rw [hz]; field_simp; ring
  have hP := sub_eq_zero.1 (frob_zero _ hz')
  have hGA : (1 : Matrix (Fin 4) (Fin 4) ℝ) = (2 / M : ℝ) • (Gm ρ * Aw) := by
    have := congrArg (fun Y => (Xm ρ)ᵀ * Y) hP
    simp only [Matrix.mul_smul, ← Matrix.mul_assoc] at this
    change Gm ρ * Gi = _ • (Gm ρ * Aw) at this
    rw [hGi] at this; exact this
  have ent : ∀ i k, (if i = k then (1 : ℝ) else 0) = 2 / M * (Gm ρ i k * Aw k k) := by
    intro i k
    have := congrFun (congrFun hGA i) k
    simpa [Matrix.one_apply, Aw, mul_diagonal] using this
  have off : ∀ i k, i ≠ k → Gm ρ i k = 0 := by
    intro i k hik
    have := ent i k
    rw [if_neg hik] at this
    have hA : Aw k k ≠ 0 := by fin_cases k <;> simp [Aw]
    have : Gm ρ i k * Aw k k = 0 := by
      rcases mul_eq_zero.1 this.symm with h | h
      · exact absurd h (by positivity)
      · exact h
    exact (mul_eq_zero.1 this).resolve_right hA
  have dg : ∀ a : Fin 3, Gm ρ a.succ a.succ = M / 6 := by
    intro a
    have := ent a.succ a.succ
    rw [if_pos rfl] at this
    have hA : Aw a.succ a.succ = 3 := by fin_cases a <;> simp [Aw]
    rw [hA] at this; field_simp at this; linarith
  refine ⟨fun j => ?_, fun a => ?_, fun a b => ?_⟩
  · have hle := fun j (_ : j ∈ univ) => phi_le ρ hρ j
    have hsum : ∑ j, ∑ a, phi ρ j a ^ 2 = ∑ _j : Fin M, (1 / 2 : ℝ) := by
      rw [← sum_comm, hS]; simp; ring
    exact (sum_eq_sum_iff_of_le hle).1 hsum j (mem_univ _)
  · have := off 0 a.succ (Fin.succ_ne_zero a).symm
    rw [G0s ρ hρ] at this
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  · rw [← Gss ρ hρ, Fintype.card_fin]
    split_ifs with hab
    · subst hab; exact dg a
    · exact off _ _ (fun h => hab (Fin.succ_injective _ h))

end bounds

lemma qf_eq (ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 4 → ℝ) :
    qf ρ x = ∑ b, ∑ c, Gm ρ b c * x b * x c := by
  have e1 : qf ρ x = ∑ j, ∑ b, ∑ c, Xm ρ j b * x b * (Xm ρ j c * x c) := by
    unfold qf; simp only [sq, sum_mul_sum]
  have e2 : ∀ b c, Gm ρ b c * x b * x c = ∑ j, Xm ρ j b * x b * (Xm ρ j c * x c) := by
    intro b c
    rw [Gm, Matrix.mul_apply, sum_mul, sum_mul]
    exact sum_congr rfl fun j _ => by rw [transpose_apply]; ring
  simp only [e2, e1]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_comm

lemma qf_single (ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 4) : qf ρ (Pi.single b 1) = Gm ρ b b := by
  rw [qf_eq]
  simp [Pi.single_apply]

lemma single_unit (b : Fin 4) : (Pi.single b 1 : Fin 4 → ℝ) ∈ unitV := by
  simp [unitV, Pi.single_apply]

lemma qf_bdd (ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) : BddAbove (qf ρ '' unitV) := by
  refine ⟨∑ j, ∑ b, Xm ρ j b ^ 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  unfold qf
  refine sum_le_sum fun j _ => ?_
  have := sum_mul_sq_le_sq_mul_sq univ (fun b => Xm ρ j b) x
  simp only [unitV, Set.mem_setOf_eq] at hx
  rw [hx, mul_one] at this; exact this

lemma qf_nonneg (ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) : BddBelow (qf ρ '' unitV) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, -, rfl⟩
  exact sum_nonneg fun j _ => sq_nonneg _

/-- **Theorem 1 of the paper, second half, for `d = 2`.** `cond(X) ≥ √3`, in the form
`σ_max² ≥ 3 σ_min²`. -/
theorem cond_ge (ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) (hρ : ∀ j, IsState (ρ j)) : 3 * smin ρ ≤ smax ρ := by
  have h1 : M / 2 ≤ smax ρ := by
    rw [← G00 ρ hρ, ← qf_single]
    exact le_csSup (qf_bdd ρ) ⟨_, single_unit 0, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin 3, ∑ j, phi ρ j a ^ 2 ≤ M / 6 := by
    by_contra h
    push_neg at h
    have := sumsq_le ρ hρ
    rw [Fin.sum_univ_three] at this
    linarith [h 0, h 1, h 2]
  have h2 : smin ρ ≤ M / 6 := by
    have : smin ρ ≤ qf ρ (Pi.single a.succ 1) := csInf_le (qf_nonneg ρ) ⟨_, single_unit _, rfl⟩
    rw [qf_single, Gss ρ hρ] at this
    simpa [sq] using this.trans (by simpa [sq] using ha)
  linarith

section converse
variable (ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) (hρ : ∀ j, IsState (ρ j)) (hO : IsOPS (phi ρ))
include hρ hO

lemma G_diag : Gm ρ = diagonal ![(M : ℝ) / 2, M / 6, M / 6, M / 6] := by
  have hc : ∀ a, ∑ j, phi ρ j a = 0 := hO.centred
  have hb := hO.balanced
  rw [Fintype.card_fin] at hb
  ext i k
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) k
  · rw [G00 ρ hρ]; simp
  · rw [G0s ρ hρ, hc]; simp [diagonal, (Fin.succ_ne_zero b).symm]
  · rw [Gs0 ρ hρ, hc]; simp [diagonal, Fin.succ_ne_zero a]
  · rw [Gss ρ hρ, hb]
    by_cases hab : a = b
    · subst hab; fin_cases a <;> simp [diagonal]
    · rw [if_neg hab]; simp [diagonal, hab]

lemma umse_of (hM : 0 < M) : (Gm ρ).det ≠ 0 ∧ umse ρ = 20 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [umse, G_diag ρ hρ hO, det_diagonal]
  refine ⟨by simp [Fin.prod_univ_four]; positivity, ?_⟩
  rw [Matrix.inv_eq_right_inv (B := diagonal ![2 / (M : ℝ), 6 / M, 6 / M, 6 / M])]
  · simp [trace, Fin.sum_univ_four]; field_simp; ring
  · rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1
    funext i; fin_cases i <;> simp <;> field_simp

lemma cond_of (hM : 0 < M) : cond ρ = √3 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hq : ∀ x, qf ρ x = M / 2 * x 0 ^ 2 + M / 6 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    intro x; rw [qf_eq, G_diag ρ hρ hO]
    simp [diagonal, Fin.sum_univ_four]; ring
  have hU : ∀ x ∈ unitV, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
    intro x hx; simpa [unitV, Fin.sum_univ_four] using hx
  have hmax : smax ρ = M / 2 := by
    refine IsGreatest.csSup_eq ⟨⟨_, single_unit 0, by rw [hq]; simp⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := hU x hx; rw [hq]; nlinarith [sq_nonneg (x 0)]
  have hmin : smin ρ = M / 6 := by
    refine IsLeast.csInf_eq ⟨⟨_, single_unit 1, by rw [hq]; simp⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := hU x hx; rw [hq]; nlinarith [sq_nonneg (x 0)]
  rw [cond, hmax, hmin]; congr 1; field_simp; ring

end converse

/-- Optimality, from its definition, is exactly the system (B.3)-(B.6). -/
theorem isOptimal_iff (hM : 0 < M) (ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ) :
    IsOptimal ρ ↔ (∀ j, IsState (ρ j)) ∧ IsOPS (phi ρ) := by
  constructor
  · rintro ⟨hρ, hdet, h20, -⟩
    exact ⟨hρ, isOPS_of_umse ρ hρ hdet h20⟩
  · rintro ⟨hρ, hO⟩
    obtain ⟨h1, h2⟩ := umse_of ρ hρ hO hM
    exact ⟨hρ, h1, h2, cond_of ρ hρ hO hM⟩

lemma phi_pure (φ : Fin M → Fin 3 → ℝ) :
    phi (fun j => pureState fun a => √2 * φ j a) = φ := by
  funext j a
  simp only [phi, coef_succ, pureState_bloch]
  field_simp

/-- **Main theorem, from the definition of optimal probe states.** For `M ≥ 1`, a set of `M` distinct optimal
one-qubit probe states exists if and only if `M = 4` or `M ≥ 6`. -/
theorem optimal_iff (hM : 0 < M) :
    (∃ ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ, Function.Injective ρ ∧ IsOptimal ρ) ↔ M = 4 ∨ 6 ≤ M := by
  rw [← ops_iff hM]
  constructor
  · rintro ⟨ρ, hinj, hopt⟩
    obtain ⟨hρ, hO⟩ := (isOptimal_iff hM ρ).1 hopt
    refine ⟨phi ρ, fun i j hij => hinj ?_, hO⟩
    rw [state_eq _ (hρ i), state_eq _ (hρ j)]
    congr 1; funext a
    have := congrFun hij a
    simp only [phi, coef_succ] at this
    field_simp at this; exact this
  · rintro ⟨φ, hinj, hO⟩
    set ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ := fun j => pureState fun a => √2 * φ j a
    have hρ : ∀ j, IsState (ρ j) := by
      intro j
      apply pureState_state
      have := hO.pure j
      simp only [mul_pow, sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), ← mul_sum, this]; norm_num
    refine ⟨ρ, fun i j hij => hinj ?_, (isOptimal_iff hM ρ).2 ⟨hρ, by rw [phi_pure]; exact hO⟩⟩
    rw [← phi_pure φ]; funext a; simp only [phi]; simp only [ρ] at hij; rw [hij]

/-- The conjecture that optimal probe states exist exactly for `M = 4, 6, 8, 12, 20` is false, with optimal
probe states defined as in the paper. -/
theorem conjecture_false_from_definition :
    ¬ ∀ M : ℕ, 0 < M → ((∃ ρ : Fin M → Matrix (Fin 2) (Fin 2) ℂ, IsOptimal ρ) ↔
      M ∈ ({4, 6, 8, 12, 20} : Finset ℕ)) := by
  intro h
  obtain ⟨ρ, -, hρ⟩ := (optimal_iff (M := 7) (by norm_num)).2 (by norm_num)
  exact absurd ((h 7 (by norm_num)).1 ⟨ρ, hρ⟩) (by decide)

end ProbeStates

#print axioms ProbeStates.ops_iff
#print axioms ProbeStates.conjecture_false
#print axioms ProbeStates.optimal_iff
#print axioms ProbeStates.conjecture_false_from_definition
#print axioms ProbeStates.umse_ge
#print axioms ProbeStates.cond_ge
