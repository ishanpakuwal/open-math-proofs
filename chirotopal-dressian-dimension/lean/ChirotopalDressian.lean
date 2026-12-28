/-
AI-assisted proof (Claude).

Conjecture 13.6 of F. Cachazo, N. Early and Y. Zhang, "Color-Dressed Generalized Biadjoint Scalar
Amplitudes: Local Planarity", SIGMA 20 (2024), 016 (arXiv:2212.11243), first two claims: FALSE for
every n >= 11.

Lean 4.36.0, Mathlib v4.36.0.
-/
import Mathlib
open Matrix Finset
noncomputable section
namespace Chiro

/-! ## 1. Chirotopes, the chirotopal Dressian, and the configurations -/

/-- Three-element subsets of `{0, ..., n-1}`: the index set of the Plücker coordinates of `G(3,n)`. -/
abbrev Tri (n : ℕ) := {J : Finset (Fin n) // J.card = 3}

/-- The coordinate `π_{abc}` for labels in any order (`0` if two labels agree). -/
def val {n : ℕ} (π : Tri n → ℝ) (a b c : Fin n) : ℝ :=
  if h : ({a, b, c} : Finset (Fin n)).card = 3 then π ⟨{a, b, c}, h⟩ else 0

/-- The minor of a configuration of `n` vectors in `ℝ³`. -/
def dt {n : ℕ} (v : Fin n → Fin 3 → ℝ) (a b c : Fin n) : ℝ :=
  (Matrix.of ![v a, v b, v c]).det

/-- The chirotope of a configuration of vectors. -/
def chi {n : ℕ} (v : Fin n → Fin 3 → ℝ) (a b c : Fin n) : SignType :=
  SignType.sign (dt v a b c)

/-- The configuration is uniform: no three vectors are dependent. -/
def Uniform {n : ℕ} (v : Fin n → Fin 3 → ℝ) : Prop :=
  ∀ a b c : Fin n, [a, b, c].Nodup → dt v a b c ≠ 0

/-- The chirotopal (chirotropical) Dressian of the chirotope of `v`. -/
def DrChi {n : ℕ} (v : Fin n → Fin 3 → ℝ) : Set (Tri n → ℝ) :=
  {π | ∀ L a b c d : Fin n, [L, a, b, c, d].Nodup →
    chi v L a b * chi v L c d = chi v L a c * chi v L b d →
    chi v L a d * chi v L b c = chi v L a c * chi v L b d →
    val π L a c + val π L b d
      = min (val π L a b + val π L c d) (val π L a d + val π L b c)}

theorem dt_eq {n : ℕ} (v : Fin n → Fin 3 → ℝ) (a b c : Fin n) :
    dt v a b c = v a 0 * v b 1 * v c 2 - v a 0 * v b 2 * v c 1 - v a 1 * v b 0 * v c 2
      + v a 1 * v b 2 * v c 0 + v a 2 * v b 0 * v c 1 - v a 2 * v b 1 * v c 0 := by
  simp [dt, Matrix.det_fin_three]

theorem plucker {n : ℕ} (v : Fin n → Fin 3 → ℝ) (L a b c d : Fin n) :
    dt v L a c * dt v L b d = dt v L a b * dt v L c d + dt v L a d * dt v L b c := by
  simp only [dt_eq]; ring

/-- Points on a cubic curve; three of them are dependent iff the angles add up to a multiple of `π`. -/
def cub (θ : ℝ) : Fin 3 → ℝ := ![Real.cos θ, Real.sin θ, Real.sin (3 * θ)]

theorem dt_cub {n : ℕ} (θ : Fin n → ℝ) (a b c : Fin n) :
    dt (fun i => cub (θ i)) a b c = -4 * (Real.sin (θ a - θ b) * Real.sin (θ b - θ c)
      * Real.sin (θ c - θ a)) * Real.sin (θ a + θ b + θ c) := by
  rw [dt_eq]
  simp only [cub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.sin_three_mul,
    Real.sin_sub, Real.sin_add, Real.cos_add]
  have h1 := Real.sin_sq_add_cos_sq (θ a)
  have h2 := Real.sin_sq_add_cos_sq (θ b)
  have h3 := Real.sin_sq_add_cos_sq (θ c)
  set ca := Real.cos (θ a); set sa := Real.sin (θ a)
  set cb := Real.cos (θ b); set sb := Real.sin (θ b)
  set cc := Real.cos (θ c); set sc := Real.sin (θ c)
  linear_combination (4*ca*cb^2*sb*sc^3 - 4*ca*cc^2*sb^3*sc - 4*cb^3*sa*sc^3 - 4*cb*sa*sb^2*sc^3 + 4*cc^3*sa*sb^3 + 4*cc*sa*sb^3*sc^2) * h1 + (4*ca*sb*sc^3 + 4*cb*cc^2*sa^3*sc + 4*cb*sa^3*sc^3 - 4*cb*sa*sc^3 - 4*cc^3*sa^3*sb - 4*cc*sa^3*sb*sc^2) * h2 + (-4*ca*sb^3*sc + 4*cb*sa^3*sc - 4*cc*sa^3*sb + 4*cc*sa*sb^3) * h3

/-- Moving the argument by half a step does not change the sign of `sin (π m / n)` when `n ∤ m`. -/
theorem sin_shift {n : ℕ} (hn : 0 < n) (m : ℤ) (hm : ¬ (n : ℤ) ∣ m) :
    0 < Real.sin (Real.pi * m / n) * Real.sin (Real.pi * (m - 1 / 2) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  set q := m / (n : ℤ)
  set r := m % (n : ℤ)
  have hr0 : 0 < r := lt_of_le_of_ne (Int.emod_nonneg _ hnz.ne')
    (fun h => hm (Int.dvd_of_emod_eq_zero h.symm))
  have hr1 : r < n := Int.emod_lt_of_pos _ hnz
  have hmq : m = r + n * q := (Int.emod_add_mul_ediv m n).symm
  have e1 : Real.pi * m / n = Real.pi * r / n + q * Real.pi := by
    rw [hmq]; push_cast; field_simp
  have e2 : Real.pi * (m - 1 / 2) / n = Real.pi * (r - 1 / 2) / n + q * Real.pi := by
    rw [hmq]; push_cast; field_simp; ring
  rw [e1, e2, Real.sin_add_int_mul_pi, Real.sin_add_int_mul_pi]
  have hr0' : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hr1' : (r : ℝ) < n := by exact_mod_cast hr1
  have p1 : 0 < Real.sin (Real.pi * r / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have := Real.pi_pos; positivity
    · rw [div_lt_iff₀ hn']; exact mul_lt_mul_of_pos_left hr1' Real.pi_pos
  have p2 : 0 < Real.sin (Real.pi * (r - 1 / 2) / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have := Real.pi_pos
      have : (0 : ℝ) < r - 1 / 2 := by linarith
      positivity
    · rw [div_lt_iff₀ hn']; exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
  have h3 : ((-1 : ℝ) ^ q) * ((-1 : ℝ) ^ q) = 1 := by
    rw [← mul_zpow]; simp
  calc (0 : ℝ) < Real.sin (Real.pi * r / n) * Real.sin (Real.pi * (r - 1 / 2) / n) := mul_pos p1 p2
    _ = _ := by linear_combination (-(Real.sin (Real.pi * r / n) * Real.sin (Real.pi * (r - 1 / 2) / n))) * h3

theorem sin_half_ne {n : ℕ} (hn : 0 < n) (m : ℤ) : Real.sin (Real.pi * (m - 1 / 2) / n) ≠ 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  intro h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
  have : (k : ℝ) * n = m - 1 / 2 := by
    have := Real.pi_pos
    field_simp at hk ⊢
    nlinarith [hk]
  have h2 : (2 * (k * n) : ℤ) = 2 * m - 1 := by
    have : (2 * ((k : ℝ) * n)) = 2 * m - 1 := by linarith
    exact_mod_cast this
  omega

/-- Angles of the degenerate (`t = 0`) and shifted (`t = 1/2`) configurations. -/
def ang (n c : ℕ) (t : ℝ) (i : Fin n) : ℝ := Real.pi * ((i : ℝ) - (c + t) / 3) / n

def cfg (n c : ℕ) (t : ℝ) (i : Fin n) : Fin 3 → ℝ := cub (ang n c t i)

theorem dt_cfg {n : ℕ} (c : ℕ) (t : ℝ) (i j k : Fin n) :
    dt (cfg n c t) i j k = -4 * (Real.sin (Real.pi * ((i:ℝ) - j) / n)
      * Real.sin (Real.pi * ((j:ℝ) - k) / n) * Real.sin (Real.pi * ((k:ℝ) - i) / n))
      * Real.sin (Real.pi * ((((i:ℕ) + (j:ℕ) + (k:ℕ) : ℤ) - c : ℤ) - t) / n) := by
  have e1 : ∀ a b : Fin n, ang n c t a - ang n c t b = Real.pi * ((a:ℝ) - b) / n := by
    intro a b; unfold ang; ring
  have e2 : ang n c t i + ang n c t j + ang n c t k
      = Real.pi * ((((i:ℕ) + (j:ℕ) + (k:ℕ) : ℤ) - c : ℤ) - t) / n := by
    unfold ang; push_cast; ring
  rw [← e1, ← e1, ← e1, ← e2]
  exact dt_cub (ang n c t) i j k

theorem sin_diff_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) : Real.sin (Real.pi * ((i:ℝ) - j) / n) ≠ 0 := by
  have hn : 0 < n := i.pos
  have := sin_shift hn ((i:ℕ) - (j:ℕ) : ℤ) (by
    intro hd
    have h1 := i.isLt; have h2 := j.isLt
    have : ((i:ℕ) - (j:ℕ) : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega)
    exact h (Fin.ext (by omega)))
  push_cast at this
  exact left_ne_zero_of_mul this.ne'

theorem uniform_cfg {n : ℕ} (c : ℕ) : Uniform (cfg n c (1/2)) := by
  intro i j k h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_iff,
    List.nodup_nil, and_true] at h
  rw [dt_cfg]
  refine mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)) ?_
  · exact sin_diff_ne h.1.1
  · exact sin_diff_ne h.2
  · exact sin_diff_ne (Ne.symm h.1.2)
  · exact sin_half_ne i.pos _

/-- `i + j + k ≡ c (mod n)`. -/
def Sp (n c : ℕ) (i j k : Fin n) : Prop := (n : ℤ) ∣ ((i:ℕ) + (j:ℕ) + (k:ℕ) : ℤ) - c

theorem dt_zero {n : ℕ} {c : ℕ} {i j k : Fin n} (h : Sp n c i j k) : dt (cfg n c 0) i j k = 0 := by
  rw [dt_cfg]
  obtain ⟨q, hq⟩ := h
  have hn' : (n : ℝ) ≠ 0 := by have := i.pos; positivity
  rw [hq]
  have : Real.pi * (((n * q : ℤ) : ℝ) - 0) / n = q * Real.pi := by push_cast; field_simp; ring
  rw [this, Real.sin_int_mul_pi, mul_zero]

/-- Away from the special triples the degenerate configuration has the same signs. -/
theorem dt_sign {n : ℕ} {c : ℕ} {i j k : Fin n} (hd : [i, j, k].Nodup) (h : ¬ Sp n c i j k) :
    0 < dt (cfg n c 0) i j k * dt (cfg n c (1/2)) i j k := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_iff,
    List.nodup_nil, and_true] at hd
  rw [dt_cfg, dt_cfg]
  have h1 := sin_diff_ne hd.1.1
  have h2 := sin_diff_ne hd.2
  have h3 := sin_diff_ne (Ne.symm hd.1.2)
  have h4 := sin_shift i.pos _ h
  rw [sub_zero]
  set A := Real.sin (Real.pi * ((i:ℝ) - j) / n)
  set B := Real.sin (Real.pi * ((j:ℝ) - k) / n)
  set C := Real.sin (Real.pi * ((k:ℝ) - i) / n)
  have : 0 < (4 * (A * B * C)) ^ 2 := by positivity
  nlinarith [mul_pos this h4]

/-- If the term `ac·bd` contains a special triple, then the sign condition fails. -/
theorem no_unique {n c : ℕ} {L a b x d : Fin n} (hd : [L, a, b, x, d].Nodup)
    (hS : Sp n c L a x ∨ Sp n c L b d)
    (h1 : chi (cfg n c (1/2)) L a b * chi (cfg n c (1/2)) L x d
      = chi (cfg n c (1/2)) L a x * chi (cfg n c (1/2)) L b d)
    (h2 : chi (cfg n c (1/2)) L a d * chi (cfg n c (1/2)) L b x
      = chi (cfg n c (1/2)) L a x * chi (cfg n c (1/2)) L b d)
    (n1 : ¬ Sp n c L a b) (n2 : ¬ Sp n c L x d) (n3 : ¬ Sp n c L a d) (n4 : ¬ Sp n c L b x) :
    False := by
  have hz : dt (cfg n c 0) L a x * dt (cfg n c 0) L b d = 0 := by
    rcases hS with h | h
    · rw [dt_zero h, zero_mul]
    · rw [dt_zero h, mul_zero]
  have hp := plucker (cfg n c 0) L a b x d
  rw [hz] at hp
  have h12 := h1.trans h2.symm
  simp only [chi, ← sign_mul] at h12
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_iff,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7⟩, ⟨a8, a9⟩, a10⟩ := hd
  have g1 := dt_sign (c := c) (i := L) (j := a) (k := b) (by simp [*]) n1
  have g2 := dt_sign (c := c) (i := L) (j := x) (k := d) (by simp [*]) n2
  have g3 := dt_sign (c := c) (i := L) (j := a) (k := d) (by simp [*]) n3
  have g4 := dt_sign (c := c) (i := L) (j := b) (k := x) (by simp [*]) n4
  have e1 := mul_pos g1 g2
  have e2 := mul_pos g3 g4
  set p := dt (cfg n c 0) L a b * dt (cfg n c 0) L x d with hpd
  set q := dt (cfg n c 0) L a d * dt (cfg n c 0) L b x with hqd
  set P := dt (cfg n c (1/2)) L a b * dt (cfg n c (1/2)) L x d with hPd
  set Q := dt (cfg n c (1/2)) L a d * dt (cfg n c (1/2)) L b x with hQd
  have e1' : 0 < p * P := by rw [hpd, hPd]; linarith
  have e2' : 0 < q * Q := by rw [hqd, hQd]; linarith
  have hq : q = -p := by linarith
  rw [hq] at e2'
  rcases lt_trichotomy P 0 with h | h | h
  · rw [sign_neg h] at h12
    have := sign_eq_neg_one_iff.1 h12.symm
    nlinarith
  · rw [h] at e1'; simp at e1'
  · rw [sign_pos h] at h12
    have := sign_eq_one_iff.1 h12.symm
    nlinarith

theorem sp_unique {n c : ℕ} {i j k l : Fin n} (h1 : Sp n c i j k) (h2 : Sp n c i j l) : k = l := by
  have := dvd_sub h1 h2
  have hk := k.isLt; have hl := l.isLt
  have : ((k:ℕ) - (l:ℕ) : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd (m := (n:ℤ)) (by convert this using 1; ring)
    (by rw [abs_lt]; omega)
  exact Fin.ext (by omega)

theorem sp_comm12 {n c : ℕ} {i j k : Fin n} : Sp n c i j k ↔ Sp n c j i k := by
  unfold Sp; rw [show ((i:ℕ) + (j:ℕ) + (k:ℕ) : ℤ) = (j:ℕ) + (i:ℕ) + (k:ℕ) by ring]
theorem sp_comm23 {n c : ℕ} {i j k : Fin n} : Sp n c i j k ↔ Sp n c i k j := by
  unfold Sp; rw [show ((i:ℕ) + (j:ℕ) + (k:ℕ) : ℤ) = (i:ℕ) + (k:ℕ) + (j:ℕ) by ring]

/-- Weights on the special triples plus a lineality vector give a point of the Dressian. -/
theorem mem_DrChi {n c : ℕ} (π : Tri n → ℝ) (w : Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (hw0 : ∀ i j k, 0 ≤ w i j k) (hw : ∀ i j k, ¬ Sp n c i j k → w i j k = 0)
    (hπ : ∀ i j k : Fin n, [i, j, k].Nodup → val π i j k = w i j k + (x i + x j + x k)) :
    π ∈ DrChi (cfg n c (1/2)) := by
  intro L a b e d hd h1 h2
  have hd' := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_iff,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7⟩, ⟨a8, a9⟩, a10⟩ := hd
  rw [hπ L a e (by simp [*]), hπ L b d (by simp [*]), hπ L a b (by simp [*]), hπ L e d (by simp [*]),
    hπ L a d (by simp [*]), hπ L b e (by simp [*])]
  have key : w L a e + w L b d = min (w L a b + w L e d) (w L a d + w L b e) := by
    by_cases s1 : Sp n c L a b ∨ Sp n c L e d
    · have m1 : ¬ Sp n c L a e := by
        rcases s1 with s | s
        · exact fun h => a8 (sp_unique s h)
        · exact fun h => a7 (sp_unique (sp_comm23.1 h) s)
      have m2 : ¬ Sp n c L b d := by
        rcases s1 with s | s
        · exact fun h => a7 (sp_unique (sp_comm23.1 s) h)
        · exact fun h => a8 (sp_unique (sp_comm23.1 h) (sp_comm23.1 s))
      have m3 : ¬ Sp n c L a d := by
        rcases s1 with s | s
        · exact fun h => a9 (sp_unique s h)
        · exact fun h => a6 (sp_unique (sp_comm23.1 h) (sp_comm23.1 s))
      have m4 : ¬ Sp n c L b e := by
        rcases s1 with s | s
        · exact fun h => a6 (sp_unique (sp_comm23.1 s) h)
        · exact fun h => a9 (sp_unique (sp_comm23.1 h) s)
      rw [hw _ _ _ m1, hw _ _ _ m2, hw _ _ _ m3, hw _ _ _ m4, add_zero,
        min_eq_right (add_nonneg (hw0 _ _ _) (hw0 _ _ _))]
    · by_cases s2 : Sp n c L a d ∨ Sp n c L b e
      · push Not at s1
        have m1 : ¬ Sp n c L a e := by
          rcases s2 with s | s
          · exact fun h => a10 (sp_unique h s)
          · exact fun h => a5 (sp_unique (sp_comm23.1 h) (sp_comm23.1 s))
        have m2 : ¬ Sp n c L b d := by
          rcases s2 with s | s
          · exact fun h => a5 (sp_unique (sp_comm23.1 s) (sp_comm23.1 h))
          · exact fun h => a10 (sp_unique s h)
        rw [hw _ _ _ m1, hw _ _ _ m2, hw _ _ _ s1.1, hw _ _ _ s1.2, add_zero,
          min_eq_left (add_nonneg (hw0 _ _ _) (hw0 _ _ _))]
      · push Not at s1 s2
        have m : ¬ (Sp n c L a e ∨ Sp n c L b d) := fun h =>
          no_unique hd' h h1 h2 s1.1 s1.2 s2.1 s2.2
        push Not at m
        rw [hw _ _ _ m.1, hw _ _ _ m.2, hw _ _ _ s1.1, hw _ _ _ s1.2, hw _ _ _ s2.1, hw _ _ _ s2.2]
        simp
  have e1 : w L a b + (x L + x a + x b) + (w L e d + (x L + x e + x d))
      = (w L a b + w L e d) + (2 * x L + x a + x b + x e + x d) := by ring
  have e2 : w L a d + (x L + x a + x d) + (w L b e + (x L + x b + x e))
      = (w L a d + w L b e) + (2 * x L + x a + x b + x e + x d) := by ring
  rw [e1, e2, min_add_add_right, ← key]; ring

/-! ## 2. The Plücker ideal and relations among many minors -/

/-- The generic `3 × n` matrix. -/
abbrev Rg (n : ℕ) := MvPolynomial (Fin 3 × Fin n) ℤ

/-- The maximal minor of a `3 × n` matrix with columns `J`, in increasing order. -/
def minor {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin n) R) (J : Tri n) : R :=
  (M.submatrix id (J.1.orderEmbOfFin J.2)).det

def gen (n : ℕ) : Matrix (Fin 3) (Fin n) (Rg n) := Matrix.of fun i j => MvPolynomial.X (i, j)

/-- The Plücker ideal: all polynomial relations over `ℤ` among the maximal minors. -/
def pluckerIdeal (n : ℕ) : Ideal (MvPolynomial (Tri n) ℤ) :=
  RingHom.ker (MvPolynomial.aeval (R := ℤ) (minor (gen n))).toRingHom

theorem minor_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Matrix (Fin 3) (Fin n) R) (J : Tri n) : φ (minor M J) = minor (M.map φ) J := by
  unfold minor; rw [RingHom.map_det]; rfl

abbrev Vr (n : ℕ) := Option (Fin 3 × {j : Fin n // 3 ≤ j.val})

theorem card_Vr (n : ℕ) (hn : 3 ≤ n) : Fintype.card (Vr n) = 3 * n - 8 := by
  have : Fintype.card {j : Fin n // 3 ≤ j.val} = n - 3 := by
    have e : {j : Fin n // 3 ≤ j.val} ≃ Fin (n - 3) :=
      { toFun := fun j => ⟨j.1.val - 3, by have := j.1.isLt; have := j.2; omega⟩
        invFun := fun j => ⟨⟨j.val + 3, by omega⟩, by simp⟩
        left_inv := fun j => by apply Subtype.ext; apply Fin.ext; have := j.2; simp; omega
        right_inv := fun j => by apply Fin.ext; simp }
    rw [Fintype.card_congr e, Fintype.card_fin]
  rw [Fintype.card_option, Fintype.card_prod, this, Fintype.card_fin]; omega

/-- `[I | Y]` with `Y` generic. -/
def norm (n : ℕ) : Matrix (Fin 3) (Fin n) (MvPolynomial (Vr n) ℤ) := Matrix.of fun i j =>
  if h : 3 ≤ j.val then MvPolynomial.X (some (i, ⟨j, h⟩)) else if i.val = j.val then 1 else 0

theorem relation_lift {n : ℕ} (hn : 3 ≤ n) (f : MvPolynomial (Tri n) ℤ)
    (hf : MvPolynomial.aeval (fun J => MvPolynomial.X none * minor (norm n) J) f
      = (0 : MvPolynomial (Vr n) ℤ)) : f ∈ pluckerIdeal n := by
  let K := FractionRing (Rg n)
  let ι : Rg n →+* K := algebraMap _ _
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let X : Matrix (Fin 3) (Fin n) K := (gen n).map ι
  let A : Matrix (Fin 3) (Fin 3) K := X.submatrix id (Fin.castLE hn)
  have hA : A.det ≠ 0 := by
    have : A.det = ι ((gen n).submatrix id (Fin.castLE hn)).det := by
      rw [RingHom.map_det]; rfl
    rw [this]
    intro h0
    have h1 : ((gen n).submatrix id (Fin.castLE hn)).det = 0 := hι (by rw [h0, map_zero])
    have h2 := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom ℤ)
      (fun p : Fin 3 × Fin n => if p.1.val = p.2.val then (1:ℤ) else 0)) h1
    rw [RingHom.map_det, map_zero] at h2
    have h3 : (RingHom.mapMatrix (MvPolynomial.eval₂Hom (Int.castRingHom ℤ)
      (fun p : Fin 3 × Fin n => if p.1.val = p.2.val then (1:ℤ) else 0)))
      ((gen n).submatrix id (Fin.castLE hn)) = (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
      ext i j
      simp [gen, Matrix.one_apply, Fin.ext_iff]
    rw [h3, Matrix.det_one] at h2
    exact one_ne_zero h2
  let Y : Matrix (Fin 3) (Fin n) K := A⁻¹ * X
  let ψ : MvPolynomial (Vr n) ℤ →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K)
    (fun o => o.elim A.det (fun p => Y p.1 p.2.1))
  have hψ : (norm n).map ψ = Y := by
    ext i j
    by_cases h : 3 ≤ j.val
    · simp [norm, h, ψ]
    · have hj : j = Fin.castLE hn ⟨j.val, by omega⟩ := Fin.ext rfl
      have : Y i j = (A⁻¹ * A) i ⟨j.val, by omega⟩ := by
        change ∑ k, A⁻¹ i k * X k j = ∑ k, A⁻¹ i k * A k ⟨j.val, by omega⟩
        rfl
      rw [this, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA)]
      simp only [norm, Matrix.map_apply, Matrix.of_apply, dite_eq_right h, Matrix.one_apply, Fin.ext_iff]
      split_ifs <;> simp
  have hJ : ∀ J, ψ (MvPolynomial.X none * minor (norm n) J) = ι (minor (gen n) J) := by
    intro J
    rw [map_mul, minor_map, hψ, minor_map]
    have : ψ (MvPolynomial.X none) = A.det := by simp [ψ]
    rw [this]
    change A.det * ((A⁻¹ * X).submatrix id _).det = (X.submatrix id _).det
    rw [Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.det_mul,
      ← mul_assoc, Matrix.submatrix_id_id, ← Matrix.det_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA),
      Matrix.det_one, one_mul]
  have := congrArg ψ hf
  rw [map_zero] at this
  apply hι
  rw [map_zero, ← this]
  change ι (MvPolynomial.aeval _ f) = _
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext_int _ _
  · funext J; exact (hJ J).symm

/-- More than `3n - 8` minors satisfy a nontrivial polynomial relation. -/
theorem exists_relation {n : ℕ} (hn : 3 ≤ n) {β : Type} [Fintype β] (g : β → Tri n)
    (hβ : 3 * n - 8 < Fintype.card β) :
    ∃ f : MvPolynomial β ℤ, f ≠ 0 ∧ MvPolynomial.rename g f ∈ pluckerIdeal n := by
  have h : ¬ AlgebraicIndependent ℤ
      (fun b => (MvPolynomial.X none * minor (norm n) (g b) : MvPolynomial (Vr n) ℤ)) := by
    intro h
    have h1 := h.cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype, Cardinal.mk_fintype, card_Vr n hn] at h1
    have : Fintype.card β ≤ 3 * n - 8 := by simpa using h1
    omega
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨f, hf, hf0⟩ := h
  refine ⟨f, hf0, relation_lift hn _ ?_⟩
  rw [MvPolynomial.aeval_rename]; exact hf

/-! ## 3. The cone and the main theorem -/

/-- A point with positive coordinates off finitely many hyperplanes. -/
theorem avoid {ι : Type} [Fintype ι] (F : Finset ((ι → ℝ) →ₗ[ℝ] ℝ)) (hF : ∀ f ∈ F, f ≠ 0) :
    ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ f ∈ F, f p ≠ 0 := by
  classical
  let e := Fintype.equivFin ι
  let pol : ((ι → ℝ) →ₗ[ℝ] ℝ) → Polynomial ℝ := fun f =>
    ∑ i, Polynomial.monomial (e i).val (f (Pi.single i 1))
  have hev : ∀ f t, (pol f).eval t = f (fun i => t ^ (e i).val) := by
    intro f t
    have : (fun i => t ^ (e i).val) = ∑ i, (t ^ (e i).val) • (Pi.single i (1:ℝ) : ι → ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [this, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_monomial, map_smul, smul_eq_mul, mul_comm]
  have hne : ∀ f ∈ F, pol f ≠ 0 := by
    intro f hf h0
    apply hF f hf
    apply LinearMap.pi_ext'
    intro i
    apply LinearMap.ext_ring
    have h1 := congrArg (fun q : Polynomial ℝ => q.coeff (e i).val) h0
    simp only [pol, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at h1
    rw [Finset.sum_eq_single i] at h1
    · simpa using h1
    · intro j _ hj
      rw [Finsupp.single_apply, ite_eq_right]; intro h; exact hj (e.injective (Fin.ext h))
    · simp
  have hprod : (∏ f ∈ F, pol f) ≠ 0 := Finset.prod_ne_zero_iff.2 hne
  obtain ⟨t, ht, ht'⟩ := (Set.Ioi_infinite (0:ℝ)).exists_notMem_finset (∏ f ∈ F, pol f).roots.toFinset
  refine ⟨fun i => t ^ (e i).val, fun i => pow_pos ht _, fun f hf => ?_⟩
  rw [← hev]
  intro h0
  apply ht'
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hprod, Polynomial.IsRoot, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hf h0

/-- The special triples: `i + j + k ≡ c (mod n)`. -/
def SS (n c : ℕ) : Finset (Tri n) := Finset.univ.filter fun J => (n:ℤ) ∣ (∑ i ∈ J.1, ((i:ℕ):ℤ)) - c

abbrev Ix (n c : ℕ) := {J // J ∈ SS n c} ⊕ Fin n

/-- Coordinates of the cone: one per special triple, and `n` for the lineality space. -/
def Phi (n c : ℕ) : (Ix n c → ℝ) →ₗ[ℝ] (Tri n → ℝ) where
  toFun p J := (if h : J ∈ SS n c then p (Sum.inl ⟨J, h⟩) else 0) + ∑ i ∈ J.1, p (Sum.inr i)
  map_add' p q := by
    funext J
    by_cases h : J ∈ SS n c <;> simp [h, Finset.sum_add_distrib] ; ring
  map_smul' r p := by
    funext J
    by_cases h : J ∈ SS n c <;> simp [h, Finset.mul_sum, mul_add]

theorem card_trip {n : ℕ} {i j k : Fin n} (h : [i, j, k].Nodup) : ({i, j, k} : Finset (Fin n)).card = 3 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_iff,
    List.nodup_nil, and_true] at h
  exact Finset.card_eq_three.2 ⟨i, j, k, h.1.1, h.1.2, h.2, rfl⟩

theorem sum_trip {n : ℕ} {i j k : Fin n} (h : [i, j, k].Nodup) {M : Type*} [AddCommMonoid M]
    (f : Fin n → M) : ∑ x ∈ ({i, j, k} : Finset (Fin n)), f x = f i + f j + f k := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_iff,
    List.nodup_nil, and_true] at h
  rw [Finset.sum_insert (by simp [h.1.1, h.1.2]), Finset.sum_insert (by simp [h.2]),
    Finset.sum_singleton, add_assoc]

theorem mem_SS {n c : ℕ} {i j k : Fin n} (h : [i, j, k].Nodup) :
    (⟨{i, j, k}, card_trip h⟩ : Tri n) ∈ SS n c ↔ Sp n c i j k := by
  unfold SS Sp; rw [Finset.mem_filter, sum_trip h]; simp

theorem cone_mem {n c : ℕ} (p : Ix n c → ℝ) (hp : ∀ i, 0 ≤ p i) :
    Phi n c p ∈ DrChi (cfg n c (1/2)) := by
  classical
  apply mem_DrChi (Phi n c p)
    (fun i j k => if h : [i, j, k].Nodup then
      (if h' : (⟨{i, j, k}, card_trip h⟩ : Tri n) ∈ SS n c then p (Sum.inl ⟨_, h'⟩) else 0) else 0)
    (fun i => p (Sum.inr i))
  · intro i j k; split_ifs <;> first | exact hp _ | exact le_rfl
  · intro i j k h
    split_ifs with h1 h2
    · exact absurd ((mem_SS h1).1 h2) h
    · rfl
    · rfl
  · intro i j k h
    rw [val, dite_eq_left (card_trip h), dite_eq_left h]
    change _ + ∑ x ∈ ({i, j, k} : Finset (Fin n)), p (Sum.inr x) = _
    rw [sum_trip h]

theorem Phi_inj {n c : ℕ} (hn : 6 ≤ n) : Function.Injective (Phi n c) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hz : ∀ i j k : Fin n, [i, j, k].Nodup → ¬ Sp n c i j k →
      p (Sum.inr i) + p (Sum.inr j) + p (Sum.inr k) = 0 := by
    intro i j k h hs
    have := congrFun hp ⟨{i, j, k}, card_trip h⟩
    change (if h : _ then _ else _) + ∑ x ∈ ({i, j, k} : Finset (Fin n)), p (Sum.inr x) = 0 at this
    rw [dite_eq_right (fun h' => hs ((mem_SS h).1 h')), sum_trip h, zero_add] at this
    exact this
  -- a common pair completing both `a` and `b`
  have hpair : ∀ a b : Fin n, a ≠ b → ∃ k l : Fin n, [k, l, a].Nodup ∧ [k, l, b].Nodup ∧
      ¬ Sp n c k l a ∧ ¬ Sp n c k l b := by
    intro a b hab
    obtain ⟨k, hk⟩ : ∃ k : Fin n, k ∉ ({a, b} : Finset (Fin n)) := by
      by_contra h; push Not at h
      have : Finset.univ ⊆ ({a, b} : Finset (Fin n)) := fun x _ => h x
      have := Finset.card_le_card this
      have h2 := Finset.card_le_two (a := a) (b := b)
      simp at this; omega
    have u : ∀ z : Fin n, (Finset.univ.filter fun l : Fin n => Sp n c k l z).card ≤ 1 := by
      intro z
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact sp_unique (sp_comm23.1 hx) (sp_comm23.1 hy)
    obtain ⟨l, hl⟩ : ∃ l : Fin n, l ∉ ({a, b, k} : Finset (Fin n)) ∪
        ((Finset.univ.filter fun l : Fin n => Sp n c k l a) ∪
         (Finset.univ.filter fun l : Fin n => Sp n c k l b)) := by
      by_contra h; push Not at h
      have h1 := Finset.card_le_card (fun x _ => h x : Finset.univ ⊆ _)
      have h2 := Finset.card_union_le ({a, b, k} : Finset (Fin n))
        ((Finset.univ.filter fun l : Fin n => Sp n c k l a) ∪
         (Finset.univ.filter fun l : Fin n => Sp n c k l b))
      have h3 := Finset.card_union_le (Finset.univ.filter fun l : Fin n => Sp n c k l a)
         (Finset.univ.filter fun l : Fin n => Sp n c k l b)
      have h4 := Finset.card_le_three (a := a) (b := b) (c := k)
      have h5 := u a
      have h6 := u b
      rw [Finset.card_univ, Fintype.card_fin] at h1
      omega
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, not_or] at hl hk
    obtain ⟨⟨l1, l2, l3⟩, l4, l5⟩ := hl
    refine ⟨k, l, ?_, ?_, l4, l5⟩ <;> simp [*, Ne.symm l3]
  have heq : ∀ a b : Fin n, p (Sum.inr a) = p (Sum.inr b) := by
    intro a b
    by_cases hab : a = b
    · rw [hab]
    obtain ⟨k, l, h1, h2, h3, h4⟩ := hpair a b hab
    have := hz _ _ _ h1 h3
    have := hz _ _ _ h2 h4
    linarith
  have hx : ∀ a : Fin n, p (Sum.inr a) = 0 := by
    intro a
    obtain ⟨b, hb⟩ : ∃ b : Fin n, a ≠ b := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
      obtain ⟨b, hb⟩ := exists_ne a
      exact ⟨b, hb.symm⟩
    obtain ⟨k, l, h1, _, h3, _⟩ := hpair a b hb
    have := hz _ _ _ h1 h3
    rw [heq k a, heq l a] at this
    linarith
  funext i
  rcases i with ⟨J, hJ⟩ | i
  · have := congrFun hp J
    change (if h : _ then _ else _) + ∑ x ∈ J.1, p (Sum.inr x) = 0 at this
    rw [dite_eq_left hJ, Finset.sum_eq_zero (fun x _ => hx x), add_zero] at this
    exact this
  · exact hx i

theorem card_Tri (n : ℕ) : Fintype.card (Tri n) = n.choose 3 := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

/-- Pigeonhole: some residue has at least `C(n,3)/n` special triples. -/
theorem exists_c {n : ℕ} (hn : 0 < n) : ∃ c, n.choose 3 ≤ n * (SS n c).card := by
  classical
  by_contra h
  push Not at h
  have h1 : (Finset.univ : Finset (Tri n)) ⊆ (Finset.range n).biUnion (SS n) := by
    intro J _
    have hn' : (n:ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Finset.mem_biUnion]
    refine ⟨((∑ i ∈ J.1, ((i:ℕ):ℤ)) % n).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]
      have := Int.emod_lt_of_pos (∑ i ∈ J.1, ((i:ℕ):ℤ)) (by exact_mod_cast hn : (0:ℤ) < n)
      omega
    · unfold SS
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn')]
      exact Int.dvd_self_sub_emod
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  rw [Finset.card_univ, card_Tri] at h2
  have h3 : ∑ c ∈ Finset.range n, n * (SS n c).card < ∑ c ∈ Finset.range n, n.choose 3 :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hn⟩ (fun c _ => h c)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul] at h3
  exact absurd (Nat.mul_le_mul_left n h2) (by omega)

theorem choose3 (n : ℕ) (hn : 2 ≤ n) : 6 * n.choose 3 = n * ((n - 1) * (n - 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := Nat.descFactorial_eq_factorial_mul_choose (2 + m) 3
  simp only [Nat.descFactorial, Nat.factorial] at h
  have e1 : 2 + m - 1 = m + 1 := by omega
  have e2 : 2 + m - 2 = m := by omega
  rw [e1, e2] at h ⊢
  simp only [Nat.sub_zero] at h
  norm_num at h
  linarith [h]

/-- The weight of an exponent vector at `π`. -/
def wt {n : ℕ} (π : Tri n → ℝ) (m : Tri n →₀ ℕ) : ℝ := m.sum fun J e => (e:ℝ) * π J

/-- The tropical Grassmannian: at `π`, no nonzero element of the Plücker ideal has a
unique minimal term. -/
def TropG (n : ℕ) : Set (Tri n → ℝ) :=
  {π | ∀ f ∈ pluckerIdeal n, f ≠ 0 → ∃ m ∈ f.support, ∃ m' ∈ f.support, m ≠ m' ∧
    wt π m = wt π m' ∧ ∀ k ∈ f.support, wt π m ≤ wt π k}

/-- The chirotope on a triple, with its elements in increasing order. -/
def chiT {n : ℕ} (v : Fin n → Fin 3 → ℝ) (J : Tri n) : SignType :=
  chi v (J.1.orderEmbOfFin J.2 0) (J.1.orderEmbOfFin J.2 1) (J.1.orderEmbOfFin J.2 2)

/-- The sign of the term `m` of `f` when each `p_J` has the sign `χ_J`. -/
def sgnTerm {n : ℕ} (v : Fin n → Fin 3 → ℝ) (f : MvPolynomial (Tri n) ℤ) (m : Tri n →₀ ℕ) : SignType :=
  SignType.sign (f.coeff m) * m.prod fun J e => chiT v J ^ e

/-- The chirotropical Grassmannian as defined by Antolini and Early (arXiv:2411.07293, Def. 2.4): for every nonzero element of the Plücker ideal, the minimum
over the terms of positive sign equals the minimum over the terms of negative sign. -/
def TropSigned {n : ℕ} (v : Fin n → Fin 3 → ℝ) : Set (Tri n → ℝ) :=
  {π | ∀ f ∈ pluckerIdeal n, f ≠ 0 → ∃ m ∈ f.support, ∃ m' ∈ f.support,
    sgnTerm v f m = 1 ∧ sgnTerm v f m' = -1 ∧
    wt π m = wt π m' ∧ ∀ k ∈ f.support, wt π m ≤ wt π k}

/-- The `χ`-tropical Grassmannian as defined by Cachazo, Early and Zhang (Def. 13.3): the
intersection of the chirotopal Dressian with the tropical Grassmannian. -/
def TropChi {n : ℕ} (v : Fin n → Fin 3 → ℝ) : Set (Tri n → ℝ) := DrChi v ∩ TropG n

theorem TropSigned_subset {n : ℕ} (v : Fin n → Fin 3 → ℝ) : TropSigned v ⊆ TropG n := by
  intro π h f hf hf0
  obtain ⟨m, hm, m', hm', h1, h2, h3, h4⟩ := h f hf hf0
  refine ⟨m, hm, m', hm', ?_, h3, h4⟩
  rintro rfl
  rw [h1] at h2; exact absurd h2 (by decide)

/-- A cone spanning more than `3n - 8` dimensions leaves the tropical Grassmannian. -/
theorem exists_not_mem {n : ℕ} (hn : 3 ≤ n) {ι : Type} [Fintype ι]
    (Φ : (ι → ℝ) →ₗ[ℝ] (Tri n → ℝ)) (hΦ : Function.Injective Φ) (hd : 3 * n - 8 < Fintype.card ι) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ Φ p ∉ TropG n := by
  classical
  let φ : Tri n → Module.Dual ℝ (ι → ℝ) := fun J => (LinearMap.proj J).comp Φ
  have hspan : Submodule.span ℝ (Set.range φ) = ⊤ := by
    by_contra hne
    obtain ⟨x, hx, hx0⟩ : ∃ x : ι → ℝ, x ≠ 0 ∧ ∀ f ∈ Submodule.span ℝ (Set.range φ), f x = 0 := by
      have hbot : (Submodule.span ℝ (Set.range φ)).dualCoannihilator ≠ ⊥ := by
        intro h
        apply hne
        rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℝ (Set.range φ)), h]
        simp
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      exact ⟨x, hx0, fun f hf => (Submodule.mem_dualCoannihilator _).1 hx f hf⟩
    apply hx
    apply hΦ
    rw [map_zero]
    funext J
    exact hx0 (φ J) (Submodule.subset_span ⟨J, rfl⟩)
  obtain ⟨b, hbs, hb1, hb2⟩ := exists_linearIndependent ℝ (Set.range φ)
  have hbf : b.Finite := (Set.finite_range φ).subset hbs
  have : Fintype b := hbf.fintype
  have hcard : Fintype.card b = Fintype.card ι := by
    have h1 := finrank_span_eq_card hb2
    rw [Subtype.range_coe, hb1, hspan, finrank_top, Subspace.dual_finrank_eq,
      Module.finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  choose g hg using fun x : b => hbs x.2
  have hgi : Function.Injective g := fun x y h => Subtype.ext (by rw [← hg x, ← hg y, h])
  obtain ⟨f, hf0, hf⟩ := exists_relation hn g (by rw [hcard]; exact hd)
  -- weights of monomials as functionals
  let W : (b →₀ ℕ) → ((ι → ℝ) →ₗ[ℝ] ℝ) := fun m => ∑ x, (m x : ℝ) • φ (g x)
  have hW : ∀ m m', W m = W m' → m = m' := by
    intro m m' h
    have h0 : ∑ x : b, ((m x : ℝ) - m' x) • (x : Module.Dual ℝ (ι → ℝ)) = 0 := by
      have : W m - W m' = 0 := sub_eq_zero.2 h
      rw [← this]
      simp only [W, ← Finset.sum_sub_distrib, hg]
      exact Finset.sum_congr rfl fun x _ => LinearMap.ext fun y => by
        simp [sub_mul]
    ext x
    have := Fintype.linearIndependent_iff.1 hb2 _ h0 x
    exact_mod_cast sub_eq_zero.1 this
  obtain ⟨p, hp0, hp⟩ := avoid ((f.support ×ˢ f.support).filter (fun q => q.1 ≠ q.2) |>.image
    (fun q => W q.1 - W q.2)) (by
      intro u hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hu
      exact sub_ne_zero.2 fun h => (Finset.mem_filter.1 hq).2 (hW _ _ h))
  refine ⟨p, fun i => (hp0 i).le, fun hT => ?_⟩
  have hf0' : MvPolynomial.rename g f ≠ 0 := fun h =>
    hf0 (MvPolynomial.rename_injective g hgi (by rw [h, map_zero]))
  have hwt : ∀ m : b →₀ ℕ, wt (Φ p) (Finsupp.mapDomain g m) = W m p := by
    intro m
    unfold wt
    rw [Finsupp.sum_mapDomain_index_inj hgi, Finsupp.sum_fintype _ _ (by simp)]
    simp [W, φ, LinearMap.sum_apply]
  obtain ⟨m, hm, m', hm', hne, he, _⟩ := hT _ hf hf0'
  rw [MvPolynomial.support_rename_of_injective hgi, Finset.mem_image] at hm hm'
  obtain ⟨a, ha, rfl⟩ := hm
  obtain ⟨a', ha', rfl⟩ := hm'
  rw [hwt, hwt] at he
  refine hp (W a - W a') (Finset.mem_image.2 ⟨(a, a'), Finset.mem_filter.2
    ⟨Finset.mem_product.2 ⟨ha, ha'⟩, fun h => hne (by rw [show a = a' from h])⟩, rfl⟩) ?_
  rw [LinearMap.sub_apply, he, sub_self]

/-- A cone spanning more than `d` dimensions is in no finite union of `d`-dimensional subspaces. -/
theorem not_covered {n d : ℕ} {ι : Type} [Fintype ι]
    (Φ : (ι → ℝ) →ₗ[ℝ] (Tri n → ℝ)) (hΦ : Function.Injective Φ) (hd : d < Fintype.card ι)
    (𝒲 : Finset (Submodule ℝ (Tri n → ℝ))) (h𝒲 : ∀ U ∈ 𝒲, Module.finrank ℝ U ≤ d) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ ∀ U ∈ 𝒲, Φ p ∉ U := by
  classical
  have h : ∀ U : 𝒲, ∃ f : (ι → ℝ) →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ x, Φ x ∈ U.1 → f x = 0 := by
    intro U
    have hlt : U.1.comap Φ < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro ht
      have h1 : LinearMap.range Φ ≤ U.1 := by
        rintro _ ⟨x, rfl⟩
        have : x ∈ U.1.comap Φ := by rw [ht]; trivial
        exact this
      have h2 := Submodule.finrank_mono h1
      rw [LinearMap.finrank_range_of_inj hΦ, Module.finrank_fintype_fun_eq_card] at h2
      have := h𝒲 U.1 U.2
      omega
    obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    exact ⟨f, hf, fun x hx => hf' hx⟩
  choose F hF hF' using h
  obtain ⟨p, hp0, hp⟩ := avoid (Finset.univ.image F) (by
    intro f hf; obtain ⟨U, _, rfl⟩ := Finset.mem_image.1 hf; exact hF U)
  exact ⟨p, fun i => (hp0 i).le, fun U hU hm => hp (F ⟨U, hU⟩)
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (hF' ⟨U, hU⟩ p hm)⟩

/-- **Main theorem.** For every `n ≥ 11` there is a realizable uniform chirotope for which
Conjecture 13.6 of Cachazo, Early and Zhang fails. Its chirotopal Dressian contains a cone of
dimension `n + s` with `6 s ≥ (n-1)(n-2)`, more than the conjectured `n + 2(n-4) = 3n - 8`; it is
not in any finite union of subspaces of dimension at most `3n - 8`; and it differs from the
chirotopal tropical Grassmannian, for both definitions in the literature. (Dimensions here include
the `n`-dimensional lineality space, which the paper divides out.) -/
theorem conjecture_13_6_false (n : ℕ) (hn : 11 ≤ n) :
    ∃ v : Fin n → Fin 3 → ℝ, Uniform v ∧
      (∃ s : ℕ, (n - 1) * (n - 2) ≤ 6 * s ∧ 2 * (n - 4) < s ∧
        ∃ Φ : (Fin (s + n) → ℝ) →ₗ[ℝ] (Tri n → ℝ), Function.Injective Φ ∧
          ∀ p, (∀ i, 0 ≤ p i) → Φ p ∈ DrChi v) ∧
      (¬ ∃ 𝒲 : Finset (Submodule ℝ (Tri n → ℝ)),
        (∀ U ∈ 𝒲, Module.finrank ℝ U ≤ 2 * (n - 4) + n) ∧ ∀ π ∈ DrChi v, ∃ U ∈ 𝒲, π ∈ U) ∧
      TropChi v ≠ DrChi v ∧
      TropSigned v ≠ DrChi v := by
  obtain ⟨c, hc⟩ := exists_c (n := n) (by omega)
  have h1 : (n - 1) * (n - 2) ≤ 6 * (SS n c).card := by
    have := choose3 n (by omega)
    have h2 : n * ((n - 1) * (n - 2)) ≤ n * (6 * (SS n c).card) := by
      rw [← this]; nlinarith
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have h2 : 2 * (n - 4) < (SS n c).card := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have e1 : 11 + m - 1 = m + 10 := by omega
    have e2 : 11 + m - 2 = m + 9 := by omega
    have e3 : 11 + m - 4 = m + 7 := by omega
    rw [e1, e2] at h1; rw [e3]
    nlinarith
  have hinj := Phi_inj (n := n) (c := c) (by omega)
  have hcard : Fintype.card (Ix n c) = (SS n c).card + n := by simp
  have hT : ¬ DrChi (cfg n c (1/2)) ⊆ TropG n := by
    intro h
    obtain ⟨p, hp, hp'⟩ := exists_not_mem (by omega) (Phi n c) hinj (by rw [hcard]; omega)
    exact hp' (h (cone_mem p hp))
  refine ⟨cfg n c (1/2), uniform_cfg c, ⟨(SS n c).card, h1, h2, ?_⟩, ?_, ?_, ?_⟩
  · let e : Ix n c ≃ Fin ((SS n c).card + n) := Fintype.equivFinOfCardEq hcard
    refine ⟨(Phi n c).comp (LinearMap.funLeft ℝ ℝ e), ?_, fun p hp => cone_mem _ fun i => hp _⟩
    exact hinj.comp (LinearMap.funLeft_injective_of_surjective ℝ ℝ e e.surjective)
  · rintro ⟨𝒲, h𝒲, hcov⟩
    obtain ⟨p, hp, hp'⟩ := not_covered (Phi n c) hinj
      (d := 2 * (n - 4) + n) (by rw [hcard]; omega) 𝒲 h𝒲
    obtain ⟨U, hU, hm⟩ := hcov _ (cone_mem p hp)
    exact hp' U hU hm
  · intro h
    exact hT (Set.inter_eq_left.1 h)
  · intro h
    exact hT (h ▸ TropSigned_subset _)

end Chiro

#print axioms Chiro.conjecture_13_6_false
