import Mathlib

/-! # Extremal vertex operator algebras with c = 24k, 2 ≤ k ≤ 8, have no Monster symmetry: the parts of
the proof that need no vertex algebra theory. -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Extremal
open PowerSeries Finset

noncomputable section

/-- The coefficients of the infinite product `∏_{m ≥ 1} (1 + ε q^m)^r`. (Factors with `m > n` do not change
the coefficient of `q^n`, see `coeff_prod`.) -/
def P (ε : ℤ) (r : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun n => coeff n (∏ m ∈ Icc 1 n, (1 + C ε * X ^ m) ^ r)

theorem coeff_prod (ε : ℤ) (r n N : ℕ) (h : n ≤ N) :
    coeff n (∏ m ∈ Icc 1 N, (1 + C ε * X ^ m : ℤ⟦X⟧) ^ r) = coeff n (P ε r) := by
  rw [P, coeff_mk]
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← ih]
    obtain ⟨g, hg⟩ : ∃ g : ℤ⟦X⟧, (1 + C ε * X ^ (N+1) : ℤ⟦X⟧) ^ r = 1 + X ^ (N+1) * g := by
      have := sub_dvd_pow_sub_pow (1 + C ε * X ^ (N+1) : ℤ⟦X⟧) 1 r
      obtain ⟨u, hu⟩ := this
      refine ⟨C ε * u, ?_⟩
      rw [one_pow] at hu
      linear_combination hu
    rw [hg, mul_add, mul_one, map_add, mul_left_comm, coeff_X_pow_mul', if_neg (by omega), add_zero]

/-- `S ε n = - ∑_{d ∣ n} d (-ε)^{n/d}`. -/
def S (ε : ℤ) (n : ℕ) : ℤ := - ∑ d ∈ n.divisors, (d:ℤ) * (-ε) ^ (n / d)

/-- `q d/dq` on power series -/
def th (f : ℤ⟦X⟧) : ℤ⟦X⟧ := X * d⁄dX f

theorem coeff_th (f : ℤ⟦X⟧) (n : ℕ) : coeff n (th f) = n * coeff n f := by
  cases n with
  | zero => simp [th]
  | succ n => rw [th, coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem th_mul (f g : ℤ⟦X⟧) : th (f * g) = th f * g + f * th g := by
  simp only [th, Derivation.leibniz, smul_eq_mul]; ring

def Q (ε : ℤ) (m : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun n => if m ∣ n ∧ n ≠ 0 then -(-ε) ^ (n / m) else 0

theorem Q_mul (ε : ℤ) (m : ℕ) (hm : 1 ≤ m) : (1 + C ε * X ^ m) * Q ε m = C ε * X ^ m := by
  ext n
  rw [add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, Q, coeff_mk]
  by_cases h : m ≤ n
  · rw [if_pos h, coeff_mk]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    by_cases ht : t = 0
    · subst ht; simp [Nat.div_self hm, show m ≠ 0 by omega]
    · by_cases hd : m ∣ t
      · obtain ⟨u, rfl⟩ := hd
        have : (m + m * u) / m = u + 1 := by
          rw [show m + m * u = m * (u+1) by ring]; exact Nat.mul_div_cancel_left _ hm
        have hu : (m * u) / m = u := Nat.mul_div_cancel_left _ hm
        have h1 : m ∣ m + m * u := ⟨u+1, by ring⟩
        rw [if_pos ⟨h1, by omega⟩, if_pos ⟨⟨u, rfl⟩, ht⟩, if_neg (by omega), this, hu]; ring
      · have h1 : ¬ m ∣ m + t := by rwa [Nat.dvd_add_right (dvd_refl m)]
        rw [if_neg (by tauto), if_neg (by tauto), if_neg (by rintro h2; exact ht (by omega))]; ring
  · rw [if_neg h, if_neg (by rintro ⟨h1, h2⟩; exact h (Nat.le_of_dvd (by omega) h1)), if_neg (by omega)]; ring

theorem th_factor (ε : ℤ) (r m : ℕ) (hm : 1 ≤ m) :
    th ((1 + C ε * X ^ m) ^ r) = C (r * m : ℤ) * Q ε m * (1 + C ε * X ^ m) ^ r := by
  have h0 : th (1 + C ε * X ^ m) = C (m:ℤ) * (C ε * X ^ m) := by
    ext n; rw [coeff_th, coeff_C_mul, map_add, coeff_C_mul, coeff_X_pow, coeff_one]
    split_ifs <;> subst_vars <;> first | omega | simp_all
  induction r with
  | zero =>
    ext n; rw [coeff_th]; simp [coeff_one]
  | succ r ih =>
    have hQ := Q_mul ε m hm
    rw [pow_succ, th_mul, ih, h0]; push_cast; simp only [map_mul, map_add, map_one]
    linear_combination (-(C (m:ℤ)) * (1 + C ε * X ^ m) ^ r) * hQ

theorem th_prod (ε : ℤ) (r N : ℕ) : th (∏ m ∈ Icc 1 N, (1 + C ε * X ^ m : ℤ⟦X⟧) ^ r)
    = (∑ m ∈ Icc 1 N, C (r * m : ℤ) * Q ε m) * ∏ m ∈ Icc 1 N, (1 + C ε * X ^ m : ℤ⟦X⟧) ^ r := by
  induction N with
  | zero => ext n; rw [coeff_th]; simp [coeff_one]
  | succ N ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), th_mul, ih,
      th_factor ε r (N+1) (by omega)]; ring

/-- the logarithmic derivative -/
def LD (ε : ℤ) (r : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun n => r * S ε n

theorem th_P (ε : ℤ) (r : ℕ) : th (P ε r) = LD ε r * P ε r := by
  ext n
  have h1 : coeff n (th (P ε r)) = coeff n (th (∏ m ∈ Icc 1 n, (1 + C ε * X ^ m : ℤ⟦X⟧) ^ r)) := by
    rw [coeff_th, coeff_th, coeff_prod ε r n n le_rfl]
  rw [h1, th_prod, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [coeff_prod ε r x.2 n (by omega)]
  congr 1
  rw [LD, coeff_mk, map_sum, S, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  simp only [Q, coeff_C_mul, coeff_mk]
  symm
  by_cases h0 : x.1 = 0
  · simp [h0]
  refine Finset.sum_subset_zero_on_sdiff (fun d hd => ?_) (fun d hd => ?_) (fun d hd => ?_)
  · have := Nat.mem_divisors.1 hd
    have h2 := Nat.le_of_dvd (by omega) this.1
    have h3 := Nat.pos_of_dvd_of_pos this.1 (by omega)
    exact Finset.mem_Icc.2 ⟨h3, by omega⟩
  · rw [Finset.mem_sdiff, Nat.mem_divisors] at hd
    rw [if_neg (by tauto), mul_zero]
  · have := Nat.mem_divisors.1 hd
    rw [if_pos this]; ring

theorem P_zero (ε : ℤ) (r : ℕ) : coeff 0 (P ε r) = 1 := by simp [P]

/-- recursion for the coefficients -/
theorem P_rec (ε : ℤ) (r n : ℕ) :
    ((n:ℤ)+1) * coeff (n+1) (P ε r) = ∑ j ∈ range (n+1), r * S ε (j+1) * coeff (n-j) (P ε r) := by
  have h := congrArg (coeff (n+1)) (th_P ε r)
  rw [coeff_th, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at h
  push_cast at h
  rw [h]
  have : coeff 0 (LD ε r) = 0 := by simp [LD, S]
  rw [this, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [LD, coeff_mk]

/-- For `ε = 1`, `S 1 n` is the sum of the odd divisors of `n`. -/
theorem S_one (n : ℕ) : S 1 n = ∑ d ∈ n.divisors with ¬ 2 ∣ d, (d:ℤ) := by
  by_cases hn : n = 0
  · simp [hn, S]
  have key : ∑ d ∈ n.divisors with 2 ∣ n / d, (2 * d : ℤ) = ∑ d ∈ n.divisors with 2 ∣ d, (d:ℤ) := by
    refine Finset.sum_bij (fun d _ => 2 * d) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨⟨c, rfl⟩, h0⟩, h2⟩ := hd
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at h0)
      rw [Nat.mul_div_cancel_left _ hd0] at h2
      obtain ⟨u, rfl⟩ := h2
      exact ⟨⟨⟨u, by ring⟩, h0⟩, ⟨d, rfl⟩⟩
    · intro a _ b _ h; simpa using h
    · intro b hb
      simp only [Finset.mem_filter, Nat.mem_divisors] at hb
      obtain ⟨⟨⟨c, rfl⟩, h0⟩, ⟨u, rfl⟩⟩ := hb
      have hu : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at h0)
      refine ⟨u, ?_, rfl⟩
      simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨⟨2 * c, by ring⟩, h0⟩, ?_⟩
      rw [show 2 * u * c = u * (2 * c) by ring, Nat.mul_div_cancel_left _ hu]; exact ⟨c, rfl⟩
    · intro d _; push_cast; ring
  have h1 : S 1 n = ∑ d ∈ n.divisors, (d:ℤ) - ∑ d ∈ n.divisors with 2 ∣ n / d, (2 * d : ℤ) := by
    rw [S, Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with h
    · rw [Even.neg_one_pow (even_iff_two_dvd.2 h)]; ring
    · rw [Odd.neg_one_pow (Nat.not_even_iff_odd.1 (by rwa [even_iff_two_dvd]))]; ring
  rw [h1, key, ← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => 2 ∣ d)]; ring

theorem S_one_pos (n : ℕ) (hn : n ≠ 0) : 1 ≤ S 1 n := by
  rw [S_one]
  have : ((1:ℕ):ℤ) ≤ ∑ d ∈ n.divisors with ¬ 2 ∣ d, (d:ℤ) :=
    Finset.single_le_sum (f := fun d : ℕ => (d:ℤ)) (fun _ _ => by positivity)
      (by simp [hn])
  simpa using this

theorem P_nonneg (r n : ℕ) : 0 ≤ coeff n (P 1 r) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [P_zero]; norm_num
    | succ n =>
      have h := P_rec 1 r n
      have : 0 ≤ ((n:ℤ)+1) * coeff (n+1) (P 1 r) := by
        rw [h]; refine Finset.sum_nonneg fun j _ => ?_
        have h1 := S_one_pos (j+1) (by omega)
        have h2 := ih (n-j) (by omega)
        positivity
      exact nonneg_of_mul_nonneg_right this (by positivity)


/-! ## Laurent series in `q` over `ℚ` -/

abbrev L := LaurentSeries ℚ

/-- power series with integer coefficients as Laurent series over `ℚ` -/
def emb : ℤ⟦X⟧ →+* L := (HahnSeries.ofPowerSeries ℤ ℚ).comp (PowerSeries.map (Int.castRingHom ℚ))

theorem emb_coeff (f : ℤ⟦X⟧) (n : ℕ) : (emb f).coeff (n:ℤ) = coeff n f := by
  change (((PowerSeries.map (Int.castRingHom ℚ) f : ℚ⟦X⟧) : L)).coeff (n:ℤ) = _
  rw [LaurentSeries.coeff_coe_powerSeries, coeff_map]; rfl

theorem emb_coeff_neg (f : ℤ⟦X⟧) (n : ℤ) (hn : n < 0) : (emb f).coeff n = 0 := by
  change (((PowerSeries.map (Int.castRingHom ℚ) f : ℚ⟦X⟧) : L)).coeff n = _
  rw [PowerSeries.coeff_coe, if_pos hn]

theorem emb_X : emb X = HahnSeries.single 1 1 := by
  change (((PowerSeries.map (Int.castRingHom ℚ) X : ℚ⟦X⟧) : L)) = _
  rw [map_X, PowerSeries.coe_X]

theorem emb_inj {f g : ℤ⟦X⟧} (h : emb f = emb g) : f = g := by
  ext n
  have := congrArg (fun z : L => z.coeff (n:ℤ)) h
  simp only [emb_coeff] at this
  exact_mod_cast this

theorem emb_ne {f : ℤ⟦X⟧} (h : f ≠ 0) : emb f ≠ 0 := fun h0 => h (emb_inj (by rw [h0, map_zero]))

/-- `q d/dq` on Laurent series -/
def Dfun (f : L) : L where
  coeff n := n * f.coeff n
  isPWO_support' := f.isPWO_support.mono fun n hn => by
    simp only [Function.mem_support, HahnSeries.mem_support] at hn ⊢
    exact fun h => hn (by rw [h, mul_zero])

theorem Dfun_coeff (f : L) (n : ℤ) : (Dfun f).coeff n = n * f.coeff n := rfl

theorem Dfun_supp (f : L) : (Dfun f).support ⊆ f.support := fun n hn => by
  simp only [HahnSeries.mem_support, Dfun_coeff] at hn ⊢
  exact fun h => hn (by rw [h, mul_zero])

theorem zs (c : ℤ) (f : L) (n : ℤ) : ((c:L) * f).coeff n = c * f.coeff n := by
  have := map_zsmul (HahnSeries.coeff.addMonoidHom (R := ℚ) n) c f
  rw [zsmul_eq_mul, zsmul_eq_mul] at this
  exact this

def D (f : L) : L := Dfun f

theorem D_one : D 1 = 0 := by
  refine HahnSeries.ext (funext fun n => ?_)
  rw [D, Dfun_coeff, HahnSeries.coeff_one]; split_ifs with h <;> simp [h]

theorem D_mul (f g : L) : D (f * g) = D f * g + f * D g := by
  refine HahnSeries.ext (funext fun n => ?_)
  rw [D, D, D, Dfun_coeff, HahnSeries.coeff_add, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_right' g.isPWO_support (Dfun_supp g),
    HahnSeries.coeff_mul_left' f.isPWO_support (Dfun_supp f), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij h => ?_
  have := (Finset.mem_addAntidiagonal.1 h).2.2
  rw [Dfun_coeff, Dfun_coeff, ← this]; push_cast; ring

theorem D_inv (F : L) (hF : F ≠ 0) : D F⁻¹ = - (F⁻¹ * (D F * F⁻¹)) := by
  have h := D_mul F F⁻¹
  rw [mul_inv_cancel₀ hF, D_one] at h
  have h2 : F * D F⁻¹ = - (D F * F⁻¹) := by linear_combination -h
  calc D F⁻¹ = F⁻¹ * (F * D F⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hF, one_mul]
    _ = _ := by rw [h2]; ring

theorem D_pow (F : L) (hF : F ≠ 0) (n : ℕ) : D (F ^ n) = ((n:ℤ):L) * (F ^ n * (D F * F⁻¹)) := by
  induction n with
  | zero => simp [D_one]
  | succ n ih =>
    rw [pow_succ, D_mul, ih]; push_cast
    have : F⁻¹ * F = 1 := inv_mul_cancel₀ hF
    linear_combination (- F ^ n * D F) * this

theorem D_zpow (F : L) (hF : F ≠ 0) (i : ℤ) : D (F ^ i) = (i:L) * (F ^ i * (D F * F⁻¹)) := by
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · rw [zpow_natCast, D_pow F hF]
  · have h := pow_ne_zero n hF
    have h2 : (F ^ n)⁻¹ * F ^ n = 1 := inv_mul_cancel₀ h
    rw [zpow_neg, zpow_natCast, D_inv _ h, D_pow F hF]; push_cast
    linear_combination (- (F ^ n)⁻¹ * (n:L) * (D F * F⁻¹)) * h2

theorem D_coeff (f : L) (n : ℤ) : (D f).coeff n = n * f.coeff n := rfl

theorem D_emb (f : ℤ⟦X⟧) : D (emb f) = emb (th f) := by
  ext n
  rw [D_coeff]
  rcases lt_or_ge n 0 with h | h
  · rw [emb_coeff_neg _ _ h, emb_coeff_neg _ _ h, mul_zero]
  · lift n to ℕ using h
    rw [emb_coeff, emb_coeff, coeff_th]; push_cast; ring

/-- coefficients of a product with a power series -/
theorem coeff_mul_emb (Z : L) (M : ℤ) (hZ : ∀ n < -M, Z.coeff n = 0) (g : ℤ⟦X⟧) (r : ℤ) (N : ℕ)
    (hN : r + M ≤ N) : (Z * emb g).coeff r = ∑ j ∈ range (N+1), Z.coeff (r - j) * ((coeff j g : ℤ) : ℚ) := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_bij_ne_zero (fun ij _ _ => ij.2.toNat) ?_ ?_ ?_ ?_
  · intro ij h h0
    have hs := (Finset.mem_addAntidiagonal.1 h).2.2
    have h1 : ¬ ij.2 < 0 := fun hl => h0 (by rw [emb_coeff_neg _ _ hl, mul_zero])
    have h2 : ¬ ij.1 < -M := fun hl => h0 (by rw [hZ _ hl, zero_mul])
    rw [Finset.mem_range]; omega
  · intro a ha ha0 b hb hb0 hab
    have hs := (Finset.mem_addAntidiagonal.1 ha).2.2
    have hs' := (Finset.mem_addAntidiagonal.1 hb).2.2
    have h1 : ¬ a.2 < 0 := fun hl => ha0 (by rw [emb_coeff_neg _ _ hl, mul_zero])
    have h2 : ¬ b.2 < 0 := fun hl => hb0 (by rw [emb_coeff_neg _ _ hl, mul_zero])
    ext <;> omega
  · intro j hj hj0
    have h1 : Z.coeff (r-j) ≠ 0 := left_ne_zero_of_mul hj0
    have h2 : (emb g).coeff (j:ℤ) ≠ 0 := by rw [emb_coeff]; exact right_ne_zero_of_mul hj0
    refine ⟨(r - j, (j:ℤ)), Finset.mem_addAntidiagonal.2 ⟨h1, h2, by ring⟩, mul_ne_zero h1 h2, by simp⟩
  · intro ij h h0
    have hs := (Finset.mem_addAntidiagonal.1 h).2.2
    have h1 : ¬ ij.2 < 0 := fun hl => h0 (by rw [emb_coeff_neg _ _ hl, mul_zero])
    obtain ⟨a, b⟩ := ij
    dsimp only at *
    lift b to ℕ using by omega
    rw [emb_coeff, Int.toNat_natCast, show r - b = a by omega]

/-- residues of powers -/
theorem res_zpow (F : L) (hF : F ≠ 0) (i : ℤ) (hi : i ≠ 0) : (F ^ i * (D F * F⁻¹)).coeff 0 = 0 := by
  have h2 : (D (F ^ i)).coeff 0 = 0 := by rw [D_coeff]; simp
  rw [D_zpow F hF, zs] at h2
  exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast hi)

/-! ## The Hauptmodul `t = (η(τ)/η(2τ))^24 = q⁻¹ ∏ (1+q^m)^(-24)` -/

/-- `1/t = q ∏ (1+q^m)^24` -/
def u : ℤ⟦X⟧ := X * P 1 24
def T : L := (emb u)⁻¹
/-- `E = - q t'/t`, the weight two Eisenstein series `1 + 24 ∑ s(n) q^n` -/
def E : ℤ⟦X⟧ := 1 + LD 1 24

theorem u_ne : u ≠ 0 := by
  intro h
  have := congrArg (coeff 1) h
  rw [u, show (1:ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, P_zero] at this
  simp at this

theorem T_ne : T ≠ 0 := inv_ne_zero (emb_ne u_ne)

theorem th_u : th u = E * u := by
  have hX : th X = X := by simp [th]
  rw [u, th_mul, th_P, hX, E]; ring

theorem D_T : D T * T⁻¹ = - emb E := by
  have h := emb_ne u_ne
  rw [T, D_inv _ h, D_emb, th_u, map_mul, inv_inv]
  field_simp

theorem res_T (i : ℤ) : (T ^ i * emb E).coeff 0 = if i = 0 then 1 else 0 := by
  split_ifs with h
  · rw [h, zpow_zero, one_mul]
    have := emb_coeff E 0
    rw [Nat.cast_zero] at this
    rw [this]; simp [E, LD, S]
  · have := res_zpow T T_ne i h
    rw [D_T, mul_neg, HahnSeries.coeff_neg, neg_eq_zero] at this
    exact this

/-- a Laurent polynomial in `t` -/
def polyT (p : ℤ →₀ ℚ) : L := p.sum fun i a => a • T ^ i
/-- its transform under `τ ↦ -1/τ`, a series in `s = q^(1/2)`: `t` becomes `4096/t(s)` -/
def polyT' (p : ℤ →₀ ℚ) : L := p.sum fun i a => (a * 4096 ^ i) • T ^ (-i)

theorem polyT_res (p : ℤ →₀ ℚ) (m : ℤ) : (polyT p * T ^ m * emb E).coeff 0 = p (-m) := by
  rw [polyT, Finsupp.sum, Finset.sum_mul, Finset.sum_mul, HahnSeries.coeff_sum]
  have : ∀ i ∈ p.support, ((p i • T ^ i) * T ^ m * emb E).coeff 0 = if i = -m then p i else 0 := by
    intro i _
    rw [smul_mul_assoc, smul_mul_assoc, ← zpow_add₀ T_ne, HahnSeries.coeff_smul, res_T]
    by_cases h : i = -m
    · rw [if_pos h, if_pos (by omega)]; simp
    · rw [if_neg h, if_neg (by omega)]; simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

theorem polyT'_res (p : ℤ →₀ ℚ) (m : ℤ) : (polyT' p * T ^ m * emb E).coeff 0 = p m * 4096 ^ m := by
  rw [polyT', Finsupp.sum, Finset.sum_mul, Finset.sum_mul, HahnSeries.coeff_sum]
  have : ∀ i ∈ p.support, (((p i * 4096 ^ i) • T ^ (-i)) * T ^ m * emb E).coeff 0
      = if i = m then p i * 4096 ^ i else 0 := by
    intro i _
    rw [smul_mul_assoc, smul_mul_assoc, ← zpow_add₀ T_ne, HahnSeries.coeff_smul, res_T]
    by_cases h : i = m
    · rw [if_pos h, if_pos (by omega)]; simp
    · rw [if_neg h, if_neg (by omega)]; simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_mul]

/-- `∏ (1+q^m)^(-r)` -/
def R (r : ℕ) : ℤ⟦X⟧ := invOfUnit (P 1 r) 1

theorem P_mul_R (r : ℕ) : P 1 r * R r = 1 := mul_invOfUnit _ _ (by
  rw [← coeff_zero_eq_constantCoeff_apply, P_zero]; rfl)

theorem th_R (r : ℕ) : th (R r) = - LD 1 r * R r := by
  have h := P_mul_R r
  have h1 : th (P 1 r) * R r + P 1 r * th (R r) = 0 := by
    rw [← th_mul, h]; ext n; rw [coeff_th]; simp [coeff_one]
  rw [th_P] at h1
  linear_combination (R r) * h1 - (LD 1 r * R r + th (R r)) * h

theorem R_zero (r : ℕ) : coeff 0 (R r) = 1 := by
  have h := congrArg (coeff 0) (P_mul_R r)
  rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, P_zero, one_mul] at h
  rw [h]; simp

theorem R_rec (r n : ℕ) :
    ((n:ℤ)+1) * coeff (n+1) (R r) = - ∑ j ∈ range (n+1), r * S 1 (j+1) * coeff (n-j) (R r) := by
  have h := congrArg (coeff (n+1)) (th_R r)
  rw [coeff_th, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at h
  push_cast at h
  rw [h]
  have : coeff 0 (LD 1 r) = 0 := by simp [LD, S]
  rw [map_neg, this, neg_zero, zero_mul, add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_neg, LD, coeff_mk]; ring

/-- **The dimension formula at weight k.** Holds for every Laurent polynomial in `t`. -/
theorem formula_n (p : ℤ →₀ ℚ) (k M : ℕ) (hZ : ∀ n < -(k:ℤ), (polyT p).coeff n = 0)
    (hW : ∀ n < -(M:ℤ), (polyT' p).coeff n = 0) :
    ∑ J ∈ range (M+1), (polyT' p).coeff (-J) * ((coeff J E : ℤ) : ℚ)
      = ∑ j ∈ range (k+1), (polyT p).coeff (-j) * ((coeff j E : ℤ) : ℚ) := by
  have h1 := polyT_res p 0
  have h2 := polyT'_res p 0
  rw [zpow_zero, mul_one] at h1 h2
  rw [neg_zero] at h1
  rw [zpow_zero, mul_one, ← h1, coeff_mul_emb _ M hW E 0 M (by simp),
    coeff_mul_emb _ k hZ E 0 k (by simp)] at h2
  simpa using h2

/-- **The trace formula at weight k+1.** -/
theorem formula_f (p : ℤ →₀ ℚ) (k M : ℕ) (hZ : ∀ n < -(k:ℤ), (polyT p).coeff n = 0)
    (hW : ∀ n < -(M:ℤ), (polyT' p).coeff n = 0) :
    ∑ j ∈ range (k+2), (polyT p).coeff (1-j) * ((coeff j (R 24 * E) : ℤ) : ℚ)
      = 4096 * ∑ J ∈ range (M+1), (polyT' p).coeff (-J) * ((coeff J (th u) : ℤ) : ℚ) := by
  have h1 := polyT_res p 1
  have h2 := polyT'_res p (-1)
  have hTi : T ^ (-1:ℤ) = emb u := by rw [zpow_neg_one, T, inv_inv]
  rw [hTi, mul_assoc, ← map_mul, mul_comm u, ← th_u, coeff_mul_emb _ M hW _ 0 M (by simp)] at h2
  have hTX : T * emb X = emb (R 24) := by
    have h := emb_ne u_ne
    have h3 : emb u * emb (R 24) = emb X := by
      rw [← map_mul, u, mul_assoc, P_mul_R, mul_one]
    rw [T, ← h3, ← mul_assoc, inv_mul_cancel₀ h, one_mul]
  have h4 : (polyT p * emb (R 24 * E)).coeff 1 = p (-1) := by
    have : polyT p * emb (R 24 * E) = (polyT p * T ^ (1:ℤ) * emb E) * emb X := by
      rw [map_mul, ← hTX, zpow_one]; ring
    rw [this, emb_X, ← h1]
    have := HahnSeries.coeff_mul_single_add (r := (1:ℚ)) (x := polyT p * T ^ (1:ℤ) * emb E) (a := (0:ℤ)) (b := 1)
    rw [zero_add, mul_one] at this
    exact this
  rw [coeff_mul_emb _ k hZ _ 1 (k+1) (by push_cast; omega)] at h4
  rw [h4]
  simp only [zero_sub] at h2
  rw [h2, zpow_neg_one]; ring


/-! ## The square root `(1 + 64/t)^(1/2)` for the case χ(e) = -1 -/

/-- coefficients of the solution `G` of `G + G² = 16 u` with `G(0) = 0` -/
def gc (n : ℕ) : ℤ := 16 * coeff n u - ∑ i : Fin n, if h : (i:ℕ) = 0 then 0 else gc i * gc (n - i)
termination_by n
decreasing_by all_goals omega

def root : ℤ⟦X⟧ := 1 + 2 * PowerSeries.mk gc

theorem gc_zero : gc 0 = 0 := by rw [gc]; simp [u]

theorem root_sq : root ^ 2 = 1 + 64 * u := by
  have h : PowerSeries.mk gc + (PowerSeries.mk gc) ^ 2 = 16 * u := by
    ext n
    have h16 : coeff n (16 * u) = 16 * coeff n u := by
      rw [show (16 : ℤ⟦X⟧) = C (16:ℤ) by simp, coeff_C_mul]
    rw [h16, map_add, coeff_mk, sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]
    simp only [coeff_mk, Nat.sub_self, gc_zero, mul_zero, add_zero]
    conv_lhs => rw [gc]
    rw [Finset.sum_range, sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_zero, add_zero]
    intro i _
    split_ifs with h0
    · rw [h0, gc_zero]; ring
    · ring
  rw [root]; linear_combination 4 * h

theorem root_zero : coeff 0 root = 1 := by
  have h2 : (2 : ℤ⟦X⟧) = C (2:ℤ) := by simp
  rw [root, map_add, h2, coeff_C_mul, coeff_mk, gc_zero]; simp

/-- `(1 + 64/t)^(-1/2)` -/
def rootInv : ℤ⟦X⟧ := invOfUnit root 1

theorem root_mul_inv : root * rootInv = 1 := mul_invOfUnit _ _ (by
  rw [← coeff_zero_eq_constantCoeff_apply, root_zero]; rfl)

theorem rootInv_zero : coeff 0 rootInv = 1 := by
  have h := congrArg (coeff 0) root_mul_inv
  rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, root_zero, one_mul] at h
  rw [h]; simp

theorem th_const (n : ℤ) : th (C n) = 0 := by
  ext m; rw [coeff_th, coeff_C]; split_ifs with h <;> simp [h]

theorem th_add (f g : ℤ⟦X⟧) : th (f + g) = th f + th g := by simp only [th, map_add]; ring

theorem th_rootInv : (1 + 64 * u) * th rootInv = - (32 * th u * rootInv) := by
  have h1 : th (root ^ 2) = 64 * th u := by
    rw [root_sq, th_add, show (1 : ℤ⟦X⟧) = C (1:ℤ) by simp, th_const, th_mul,
      show (64 : ℤ⟦X⟧) = C (64:ℤ) by simp, th_const]; ring
  have h2 : th (root * rootInv) = 0 := by
    rw [root_mul_inv, show (1 : ℤ⟦X⟧) = C (1:ℤ) by simp, th_const]
  rw [sq, th_mul] at h1
  rw [th_mul] at h2
  have h3 := root_mul_inv
  have h4 : (2:ℤ⟦X⟧) * ((1 + 64 * u) * th rootInv) = 2 * (- (32 * th u * rootInv)) := by
    rw [← root_sq]; linear_combination 2 * root * h2 - rootInv * h1
  have h5 : (2:ℤ⟦X⟧) ≠ 0 := by
    intro h; have := congrArg (coeff 0) h; rw [show (2 : ℤ⟦X⟧) = C (2:ℤ) by simp, coeff_C] at this; simp at this
  exact mul_left_cancel₀ h5 h4

theorem rootInv_rec (n : ℕ) : ((n:ℤ)+1) * coeff (n+1) rootInv
    = - ∑ j ∈ range (n+1), coeff j (P 1 24) * (64 * ((n:ℤ)-j) + 32 * (j+1)) * coeff (n-j) rootInv := by
  have h := congrArg (coeff (n+1)) th_rootInv
  have e64 : (64 : ℤ⟦X⟧) = C (64:ℤ) := by simp
  have e32 : (32 : ℤ⟦X⟧) = C (32:ℤ) := by simp
  have hu : ∀ j, coeff (j+1) u = coeff j (P 1 24) := fun j => by rw [u, coeff_succ_X_mul]
  have hu0 : coeff 0 u = 0 := by simp [u]
  rw [add_mul, one_mul, map_add, coeff_th, map_neg, e64, e32, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul,
    coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ', Finset.sum_range_succ' (n := n+1)] at h
  simp only [coeff_th, hu, hu0, mul_zero, zero_mul, add_zero, Nat.cast_zero, Nat.add_sub_add_right] at h
  rw [Finset.mul_sum, Finset.mul_sum] at h
  push_cast at h
  have h9 : ∀ a b c : ℤ, a + b = -c → a = -(b + c) := fun a b c h => by linarith
  rw [h9 _ _ _ h, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have : ((n - j : ℕ):ℤ) = n - j := by have := Finset.mem_range.1 hj; push_cast [show j ≤ n by omega]; ring
  rw [this]; ring

/-- **The case χ(e) = -1**: the constant `p 0` is the constant term of `P`; integrality of the twisted
multiplicities makes it divisible by 8. -/
theorem anomalous (p : ℤ →₀ ℚ) (k : ℕ)
    (hZ : ∀ n < -(k:ℤ), (polyT p * emb root).coeff n = 0) (w : L) (hw : ∀ n, ∃ m : ℤ, w.coeff n = m)
    (hW : (8:L) * w = polyT' p * emb root * emb (R 12)) :
    ∃ m : ℤ, ∑ j ∈ range (k+1), (polyT p * emb root).coeff (-j) * ((coeff j (rootInv * E) : ℤ) : ℚ) = 8 * m := by
  have h1 := polyT_res p 0
  have h2 := polyT'_res p 0
  rw [zpow_zero, mul_one] at h1 h2
  rw [neg_zero] at h1
  have hr : emb root * emb rootInv = 1 := by rw [← map_mul, root_mul_inv, map_one]
  have hP : emb (P 1 12) * emb (R 12) = 1 := by rw [← map_mul, P_mul_R, map_one]
  have e1 : polyT p * emb E = polyT p * emb root * emb (rootInv * E) := by
    rw [map_mul]; linear_combination (- polyT p * emb E) * hr
  have e2 : polyT' p * emb E = ((8:ℤ):L) * (w * emb (rootInv * P 1 12 * E)) := by
    rw [map_mul, map_mul]; push_cast
    linear_combination (- polyT' p * emb E * emb root * emb rootInv) * hP - polyT' p * emb E * hr
      - emb rootInv * emb (P 1 12) * emb E * hW
  rw [e1, coeff_mul_emb _ k hZ _ 0 k (by simp)] at h1
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ n < -(M:ℤ), w.coeff n = 0 := by
    refine ⟨(-w.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩
  rw [e2, zs, coeff_mul_emb _ M hM _ 0 M (by simp)] at h2
  choose m hm using hw
  refine ⟨∑ j ∈ range (M+1), m (0 - j) * coeff j (rootInv * P 1 12 * E), ?_⟩
  simp only [zero_sub, zpow_zero, mul_one] at h1 h2 ⊢
  rw [h1, ← h2]; push_cast
  simp only [hm]

/-! ## The partition function: polynomials in `j` -/

def E4 : ℤ⟦X⟧ := PowerSeries.mk fun n => if n = 0 then 1 else 240 * ∑ d ∈ n.divisors, (d:ℤ) ^ 3
/-- `∏ (1 - q^m)^(-24)` -/
def Rm : ℤ⟦X⟧ := invOfUnit (P (-1) 24) 1
/-- `q j(q)` -/
def Nj : ℤ⟦X⟧ := E4 ^ 3 * Rm
/-- `j = E₄³ / Δ`, `Δ = q ∏ (1 - q^m)^24` -/
def j : L := emb (E4 ^ 3) * (emb (X * P (-1) 24))⁻¹

theorem Pm_mul_Rm : P (-1) 24 * Rm = 1 := mul_invOfUnit _ _ (by
  rw [← coeff_zero_eq_constantCoeff_apply, P_zero]; rfl)

theorem Rm_zero : coeff 0 Rm = 1 := by
  have h := congrArg (coeff 0) Pm_mul_Rm
  rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, P_zero, one_mul] at h
  rw [h]; simp

theorem Rm_rec (n : ℕ) :
    ((n:ℤ)+1) * coeff (n+1) Rm = - ∑ j ∈ range (n+1), 24 * S (-1) (j+1) * coeff (n-j) Rm := by
  have h := Pm_mul_Rm
  have h1 : th (P (-1) 24) * Rm + P (-1) 24 * th Rm = 0 := by
    rw [← th_mul, h, show (1 : ℤ⟦X⟧) = C (1:ℤ) by simp, th_const]
  rw [th_P] at h1
  have h2 : th Rm = - LD (-1) 24 * Rm := by
    linear_combination Rm * h1 - (LD (-1) 24 * Rm + th Rm) * h
  have h := congrArg (coeff (n+1)) h2
  rw [coeff_th, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at h
  push_cast at h
  rw [h]
  have : coeff 0 (LD (-1) 24) = 0 := by simp [LD, S]
  rw [map_neg, this, neg_zero, zero_mul, add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_neg, LD, coeff_mk]; push_cast; ring

theorem j_mul_X : j * emb X = emb Nj := by
  have h0 : (X * P (-1) 24 : ℤ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (coeff 1) h
    rw [show (1:ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, P_zero] at this
    simp at this
  have h := emb_ne h0
  have h3 : emb (X * P (-1) 24) * emb Rm = emb X := by
    rw [← map_mul, mul_assoc, Pm_mul_Rm, mul_one]
  rw [j, ← h3, Nj, map_mul (f := emb) (E4 ^ 3) Rm]
  field_simp

/-- a polynomial in `j` -/
def polyJ (a : ℕ →₀ ℚ) : L := a.sum fun i c => c • j ^ i

theorem polyJ_res (a : ℕ →₀ ℚ) : (polyJ a * D j).coeff 0 = 0 := by
  rw [polyJ, Finsupp.sum, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_mul_assoc, HahnSeries.coeff_smul]
  have hj : j ≠ 0 := by
    intro h
    have h1 := j_mul_X
    rw [h, zero_mul] at h1
    have h2 := emb_coeff Nj 0
    rw [← h1, HahnSeries.coeff_zero, Nj, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Rm_zero] at h2
    have h5 : coeff 0 (E4 ^ 3) = 1 := by
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, E4, coeff_mk,
        if_pos rfl, one_pow]
    rw [h5] at h2; norm_num at h2
  have h := D_pow j hj (i+1)
  have h1 : j ^ (i+1) * (D j * j⁻¹) = j ^ i * D j := by
    have : j * j⁻¹ = 1 := mul_inv_cancel₀ hj
    linear_combination (j ^ i * D j) * this
  rw [h1] at h
  have h2 := congrArg (fun z : L => z.coeff 0) h
  simp only [zs, D_coeff] at h2
  have h3 : ((i:ℚ)+1) * (j ^ i * D j).coeff 0 = 0 := by push_cast at h2; linarith
  have h4 : (i:ℚ) + 1 ≠ 0 := by positivity
  rw [(mul_eq_zero.1 h3).resolve_left h4, smul_zero]

/-- **The dimension of the weight k+1 space.** -/
theorem formula_D (a : ℕ →₀ ℚ) (k : ℕ) (hZ : ∀ n < -(k:ℤ), (polyJ a).coeff n = 0) :
    ∑ i ∈ range (k+2), (polyJ a).coeff (1-i) * (((i:ℤ) - 1) * coeff i Nj : ℤ) = 0 := by
  have h := polyJ_res a
  have h1 : D j * emb X = emb (th Nj - Nj) := by
    have h2 := D_mul j (emb X)
    have hX : th X = X := by simp [th]
    rw [j_mul_X, D_emb, D_emb, hX, j_mul_X] at h2
    rw [map_sub]; linear_combination -h2
  have h4 : (polyJ a * emb (th Nj - Nj)).coeff 1 = 0 := by
    rw [← h1, ← mul_assoc, emb_X, ← h]
    have := HahnSeries.coeff_mul_single_add (r := (1:ℚ)) (x := polyJ a * D j) (a := (0:ℤ)) (b := 1)
    rw [zero_add, mul_one] at this
    exact this
  rw [coeff_mul_emb _ k hZ _ 1 (k+1) (by push_cast; omega)] at h4
  rw [← h4]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, coeff_th]; push_cast; ring


/-! ## Coefficients (all computed from the recursions) -/

theorem S1_1 : S 1 1 = 1 := by decide +kernel
theorem S1_2 : S 1 2 = 1 := by decide +kernel
theorem S1_3 : S 1 3 = 4 := by decide +kernel
theorem S1_4 : S 1 4 = 1 := by decide +kernel
theorem S1_5 : S 1 5 = 6 := by decide +kernel
theorem S1_6 : S 1 6 = 4 := by decide +kernel
theorem S1_7 : S 1 7 = 8 := by decide +kernel
theorem S1_8 : S 1 8 = 1 := by decide +kernel
theorem S1_9 : S 1 9 = 13 := by decide +kernel
theorem S1_10 : S 1 10 = 6 := by decide +kernel
theorem S1_11 : S 1 11 = 12 := by decide +kernel
theorem S1_12 : S 1 12 = 4 := by decide +kernel
theorem S1_13 : S 1 13 = 14 := by decide +kernel
theorem S1_14 : S 1 14 = 8 := by decide +kernel
theorem S1_15 : S 1 15 = 24 := by decide +kernel
theorem S1_16 : S 1 16 = 1 := by decide +kernel
theorem Sm_1 : S (-1) 1 = (-1) := by decide +kernel
theorem Sm_2 : S (-1) 2 = (-3) := by decide +kernel
theorem Sm_3 : S (-1) 3 = (-4) := by decide +kernel
theorem Sm_4 : S (-1) 4 = (-7) := by decide +kernel
theorem Sm_5 : S (-1) 5 = (-6) := by decide +kernel
theorem Sm_6 : S (-1) 6 = (-12) := by decide +kernel
theorem Sm_7 : S (-1) 7 = (-8) := by decide +kernel
theorem Sm_8 : S (-1) 8 = (-15) := by decide +kernel
theorem Sm_9 : S (-1) 9 = (-13) := by decide +kernel
theorem e_0 : coeff 0 (P 1 24) = 1 := P_zero 1 24
theorem e_1 : coeff 1 (P 1 24) = 24 := by
  have h := P_rec 1 24 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, e_0,S1_1] at h
  push_cast at h
  linarith
theorem e_2 : coeff 2 (P 1 24) = 300 := by
  have h := P_rec 1 24 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, e_0,e_1,S1_1,S1_2] at h
  push_cast at h
  linarith
theorem e_3 : coeff 3 (P 1 24) = 2624 := by
  have h := P_rec 1 24 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, e_0,e_1,e_2,S1_1,S1_2,S1_3] at h
  push_cast at h
  linarith
theorem e_4 : coeff 4 (P 1 24) = 18126 := by
  have h := P_rec 1 24 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, e_0,e_1,e_2,e_3,S1_1,S1_2,S1_3,S1_4] at h
  push_cast at h
  linarith
theorem e_5 : coeff 5 (P 1 24) = 105504 := by
  have h := P_rec 1 24 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, e_0,e_1,e_2,e_3,e_4,S1_1,S1_2,S1_3,S1_4,S1_5] at h
  push_cast at h
  linarith
theorem e_6 : coeff 6 (P 1 24) = 538296 := by
  have h := P_rec 1 24 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, e_0,e_1,e_2,e_3,e_4,e_5,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6] at h
  push_cast at h
  linarith
theorem e_7 : coeff 7 (P 1 24) = 2471424 := by
  have h := P_rec 1 24 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, e_0,e_1,e_2,e_3,e_4,e_5,e_6,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6,S1_7] at h
  push_cast at h
  linarith
theorem e_8 : coeff 8 (P 1 24) = 10400997 := by
  have h := P_rec 1 24 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, e_0,e_1,e_2,e_3,e_4,e_5,e_6,e_7,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6,S1_7,S1_8] at h
  push_cast at h
  linarith
theorem e_9 : coeff 9 (P 1 24) = 40674128 := by
  have h := P_rec 1 24 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, e_0,e_1,e_2,e_3,e_4,e_5,e_6,e_7,e_8,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6,S1_7,S1_8,S1_9] at h
  push_cast at h
  linarith
theorem e_10 : coeff 10 (P 1 24) = 149343012 := by
  have h := P_rec 1 24 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, e_0,e_1,e_2,e_3,e_4,e_5,e_6,e_7,e_8,e_9,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6,S1_7,S1_8,S1_9,S1_10] at h
  push_cast at h
  linarith
theorem e_11 : coeff 11 (P 1 24) = 519045888 := by
  have h := P_rec 1 24 10
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, e_0,e_1,e_2,e_3,e_4,e_5,e_6,e_7,e_8,e_9,e_10,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6,S1_7,S1_8,S1_9,S1_10,S1_11] at h
  push_cast at h
  linarith
theorem e_12 : coeff 12 (P 1 24) = 1718732998 := by
  have h := P_rec 1 24 11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, e_0,e_1,e_2,e_3,e_4,e_5,e_6,e_7,e_8,e_9,e_10,e_11,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6,S1_7,S1_8,S1_9,S1_10,S1_11,S1_12] at h
  push_cast at h
  linarith
theorem e_13 : coeff 13 (P 1 24) = 5451292992 := by
  have h := P_rec 1 24 12
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, e_0,e_1,e_2,e_3,e_4,e_5,e_6,e_7,e_8,e_9,e_10,e_11,e_12,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6,S1_7,S1_8,S1_9,S1_10,S1_11,S1_12,S1_13] at h
  push_cast at h
  linarith
theorem e_14 : coeff 14 (P 1 24) = 16633756008 := by
  have h := P_rec 1 24 13
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, e_0,e_1,e_2,e_3,e_4,e_5,e_6,e_7,e_8,e_9,e_10,e_11,e_12,e_13,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6,S1_7,S1_8,S1_9,S1_10,S1_11,S1_12,S1_13,S1_14] at h
  push_cast at h
  linarith
theorem e_15 : coeff 15 (P 1 24) = 49010118656 := by
  have h := P_rec 1 24 14
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, e_0,e_1,e_2,e_3,e_4,e_5,e_6,e_7,e_8,e_9,e_10,e_11,e_12,e_13,e_14,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6,S1_7,S1_8,S1_9,S1_10,S1_11,S1_12,S1_13,S1_14,S1_15] at h
  push_cast at h
  linarith
theorem r_0 : coeff 0 (R 24) = 1 := R_zero 24
theorem r_1 : coeff 1 (R 24) = (-24) := by
  have h := R_rec 24 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, r_0,S1_1] at h
  push_cast at h
  linarith
theorem r_2 : coeff 2 (R 24) = 276 := by
  have h := R_rec 24 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, r_0,r_1,S1_1,S1_2] at h
  push_cast at h
  linarith
theorem r_3 : coeff 3 (R 24) = (-2048) := by
  have h := R_rec 24 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, r_0,r_1,r_2,S1_1,S1_2,S1_3] at h
  push_cast at h
  linarith
theorem r_4 : coeff 4 (R 24) = 11202 := by
  have h := R_rec 24 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, r_0,r_1,r_2,r_3,S1_1,S1_2,S1_3,S1_4] at h
  push_cast at h
  linarith
theorem r_5 : coeff 5 (R 24) = (-49152) := by
  have h := R_rec 24 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, r_0,r_1,r_2,r_3,r_4,S1_1,S1_2,S1_3,S1_4,S1_5] at h
  push_cast at h
  linarith
theorem r_6 : coeff 6 (R 24) = 184024 := by
  have h := R_rec 24 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, r_0,r_1,r_2,r_3,r_4,r_5,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6] at h
  push_cast at h
  linarith
theorem r_7 : coeff 7 (R 24) = (-614400) := by
  have h := R_rec 24 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, r_0,r_1,r_2,r_3,r_4,r_5,r_6,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6,S1_7] at h
  push_cast at h
  linarith
theorem r_8 : coeff 8 (R 24) = 1881471 := by
  have h := R_rec 24 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, r_0,r_1,r_2,r_3,r_4,r_5,r_6,r_7,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6,S1_7,S1_8] at h
  push_cast at h
  linarith
theorem r_9 : coeff 9 (R 24) = (-5373952) := by
  have h := R_rec 24 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, r_0,r_1,r_2,r_3,r_4,r_5,r_6,r_7,r_8,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6,S1_7,S1_8,S1_9] at h
  push_cast at h
  linarith
theorem m_0 : coeff 0 Rm = 1 := Rm_zero
theorem m_1 : coeff 1 Rm = 24 := by
  have h := Rm_rec 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, m_0,Sm_1] at h
  push_cast at h
  linarith
theorem m_2 : coeff 2 Rm = 324 := by
  have h := Rm_rec 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, m_0,m_1,Sm_1,Sm_2] at h
  push_cast at h
  linarith
theorem m_3 : coeff 3 Rm = 3200 := by
  have h := Rm_rec 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, m_0,m_1,m_2,Sm_1,Sm_2,Sm_3] at h
  push_cast at h
  linarith
theorem m_4 : coeff 4 Rm = 25650 := by
  have h := Rm_rec 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, m_0,m_1,m_2,m_3,Sm_1,Sm_2,Sm_3,Sm_4] at h
  push_cast at h
  linarith
theorem m_5 : coeff 5 Rm = 176256 := by
  have h := Rm_rec 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, m_0,m_1,m_2,m_3,m_4,Sm_1,Sm_2,Sm_3,Sm_4,Sm_5] at h
  push_cast at h
  linarith
theorem m_6 : coeff 6 Rm = 1073720 := by
  have h := Rm_rec 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, m_0,m_1,m_2,m_3,m_4,m_5,Sm_1,Sm_2,Sm_3,Sm_4,Sm_5,Sm_6] at h
  push_cast at h
  linarith
theorem m_7 : coeff 7 Rm = 5930496 := by
  have h := Rm_rec 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, m_0,m_1,m_2,m_3,m_4,m_5,m_6,Sm_1,Sm_2,Sm_3,Sm_4,Sm_5,Sm_6,Sm_7] at h
  push_cast at h
  linarith
theorem m_8 : coeff 8 Rm = 30178575 := by
  have h := Rm_rec 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, m_0,m_1,m_2,m_3,m_4,m_5,m_6,m_7,Sm_1,Sm_2,Sm_3,Sm_4,Sm_5,Sm_6,Sm_7,Sm_8] at h
  push_cast at h
  linarith
theorem m_9 : coeff 9 Rm = 143184000 := by
  have h := Rm_rec 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, m_0,m_1,m_2,m_3,m_4,m_5,m_6,m_7,m_8,Sm_1,Sm_2,Sm_3,Sm_4,Sm_5,Sm_6,Sm_7,Sm_8,Sm_9] at h
  push_cast at h
  linarith
theorem v_0 : coeff 0 rootInv = 1 := rootInv_zero
theorem v_1 : coeff 1 rootInv = (-32) := by
  have h := rootInv_rec 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, v_0,e_0] at h
  push_cast at h
  linarith
theorem v_2 : coeff 2 rootInv = 768 := by
  have h := rootInv_rec 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, v_0,v_1,e_0,e_1] at h
  push_cast at h
  linarith
theorem v_3 : coeff 3 rootInv = (-17792) := by
  have h := rootInv_rec 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, v_0,v_1,v_2,e_0,e_1,e_2] at h
  push_cast at h
  linarith
theorem v_4 : coeff 4 rootInv = 411648 := by
  have h := rootInv_rec 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, v_0,v_1,v_2,v_3,e_0,e_1,e_2,e_3] at h
  push_cast at h
  linarith
theorem v_5 : coeff 5 rootInv = (-9525696) := by
  have h := rootInv_rec 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, v_0,v_1,v_2,v_3,v_4,e_0,e_1,e_2,e_3,e_4] at h
  push_cast at h
  linarith
theorem v_6 : coeff 6 rootInv = 220431360 := by
  have h := rootInv_rec 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, v_0,v_1,v_2,v_3,v_4,v_5,e_0,e_1,e_2,e_3,e_4,e_5] at h
  push_cast at h
  linarith
theorem v_7 : coeff 7 rootInv = (-5100934912) := by
  have h := rootInv_rec 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, v_0,v_1,v_2,v_3,v_4,v_5,v_6,e_0,e_1,e_2,e_3,e_4,e_5,e_6] at h
  push_cast at h
  linarith
theorem v_8 : coeff 8 rootInv = 118039166976 := by
  have h := rootInv_rec 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, v_0,v_1,v_2,v_3,v_4,v_5,v_6,v_7,e_0,e_1,e_2,e_3,e_4,e_5,e_6,e_7] at h
  push_cast at h
  linarith
theorem E_0 : coeff 0 E = 1 := by simp [E, LD, S]
theorem E_succ (n : ℕ) : coeff (n+1) E = 24 * S 1 (n+1) := by
  rw [E, map_add, LD, coeff_mk, coeff_one, if_neg (by omega)]; push_cast; ring
theorem E_1 : coeff 1 E = 24 := by rw [E_succ 0, S1_1]; norm_num
theorem E_2 : coeff 2 E = 24 := by rw [E_succ 1, S1_2]; norm_num
theorem E_3 : coeff 3 E = 96 := by rw [E_succ 2, S1_3]; norm_num
theorem E_4 : coeff 4 E = 24 := by rw [E_succ 3, S1_4]; norm_num
theorem E_5 : coeff 5 E = 144 := by rw [E_succ 4, S1_5]; norm_num
theorem E_6 : coeff 6 E = 96 := by rw [E_succ 5, S1_6]; norm_num
theorem E_7 : coeff 7 E = 192 := by rw [E_succ 6, S1_7]; norm_num
theorem E_8 : coeff 8 E = 24 := by rw [E_succ 7, S1_8]; norm_num
theorem E_9 : coeff 9 E = 312 := by rw [E_succ 8, S1_9]; norm_num
theorem E_10 : coeff 10 E = 144 := by rw [E_succ 9, S1_10]; norm_num
theorem E_11 : coeff 11 E = 288 := by rw [E_succ 10, S1_11]; norm_num
theorem E_12 : coeff 12 E = 96 := by rw [E_succ 11, S1_12]; norm_num
theorem E_13 : coeff 13 E = 336 := by rw [E_succ 12, S1_13]; norm_num
theorem E_14 : coeff 14 E = 192 := by rw [E_succ 13, S1_14]; norm_num
theorem E_15 : coeff 15 E = 576 := by rw [E_succ 14, S1_15]; norm_num
theorem E_16 : coeff 16 E = 24 := by rw [E_succ 15, S1_16]; norm_num
theorem thu (n : ℕ) : coeff (n+1) (th u) = (n+1) * coeff n (P 1 24) := by
  rw [coeff_th, u, coeff_succ_X_mul]; push_cast; ring
theorem U_0 : coeff 0 (th u) = 0 := by rw [coeff_th]; simp
theorem U_1 : coeff 1 (th u) = 1 := by rw [thu 0, e_0]; norm_num
theorem U_2 : coeff 2 (th u) = 48 := by rw [thu 1, e_1]; norm_num
theorem U_3 : coeff 3 (th u) = 900 := by rw [thu 2, e_2]; norm_num
theorem U_4 : coeff 4 (th u) = 10496 := by rw [thu 3, e_3]; norm_num
theorem U_5 : coeff 5 (th u) = 90630 := by rw [thu 4, e_4]; norm_num
theorem U_6 : coeff 6 (th u) = 633024 := by rw [thu 5, e_5]; norm_num
theorem U_7 : coeff 7 (th u) = 3768072 := by rw [thu 6, e_6]; norm_num
theorem U_8 : coeff 8 (th u) = 19771392 := by rw [thu 7, e_7]; norm_num
theorem U_9 : coeff 9 (th u) = 93608973 := by rw [thu 8, e_8]; norm_num
theorem U_10 : coeff 10 (th u) = 406741280 := by rw [thu 9, e_9]; norm_num
theorem U_11 : coeff 11 (th u) = 1642773132 := by rw [thu 10, e_10]; norm_num
theorem U_12 : coeff 12 (th u) = 6228550656 := by rw [thu 11, e_11]; norm_num
theorem U_13 : coeff 13 (th u) = 22343528974 := by rw [thu 12, e_12]; norm_num
theorem U_14 : coeff 14 (th u) = 76318101888 := by rw [thu 13, e_13]; norm_num
theorem U_15 : coeff 15 (th u) = 249506340120 := by rw [thu 14, e_14]; norm_num
theorem U_16 : coeff 16 (th u) = 784161898496 := by rw [thu 15, e_15]; norm_num
theorem RE (n : ℕ) : coeff n (R 24 * E) = (1 - n) * coeff n (R 24) := by
  have : R 24 * E = R 24 - th (R 24) := by rw [th_R, E]; ring
  rw [this, map_sub, coeff_th]; ring
theorem vE_0 : coeff 0 (rootInv * E) = 1 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, v_0,E_0]; norm_num
theorem vE_1 : coeff 1 (rootInv * E) = (-8) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, v_0,v_1,E_0,E_1]; norm_num
theorem vE_2 : coeff 2 (rootInv * E) = 24 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, v_0,v_1,v_2,E_0,E_1,E_2]; norm_num
theorem vE_3 : coeff 3 (rootInv * E) = (-32) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, v_0,v_1,v_2,v_3,E_0,E_1,E_2,E_3]; norm_num
theorem vE_4 : coeff 4 (rootInv * E) = 24 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, v_0,v_1,v_2,v_3,v_4,E_0,E_1,E_2,E_3,E_4]; norm_num
theorem vE_5 : coeff 5 (rootInv * E) = (-48) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, v_0,v_1,v_2,v_3,v_4,v_5,E_0,E_1,E_2,E_3,E_4,E_5]; norm_num
theorem vE_6 : coeff 6 (rootInv * E) = 96 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, v_0,v_1,v_2,v_3,v_4,v_5,v_6,E_0,E_1,E_2,E_3,E_4,E_5,E_6]; norm_num
theorem vE_7 : coeff 7 (rootInv * E) = (-64) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, v_0,v_1,v_2,v_3,v_4,v_5,v_6,v_7,E_0,E_1,E_2,E_3,E_4,E_5,E_6,E_7]; norm_num
theorem vE_8 : coeff 8 (rootInv * E) = 24 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, v_0,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,E_0,E_1,E_2,E_3,E_4,E_5,E_6,E_7,E_8]; norm_num
theorem f4_0 : coeff 0 E4 = 1 := by simp [E4]
theorem f4_1 : coeff 1 E4 = 240 := by
  rw [E4, coeff_mk, if_neg (by norm_num), show ∑ d ∈ Nat.divisors 1, (d:ℤ) ^ 3 = 1 by decide +kernel]; norm_num
theorem f4_2 : coeff 2 E4 = 2160 := by
  rw [E4, coeff_mk, if_neg (by norm_num), show ∑ d ∈ Nat.divisors 2, (d:ℤ) ^ 3 = 9 by decide +kernel]; norm_num
theorem f4_3 : coeff 3 E4 = 6720 := by
  rw [E4, coeff_mk, if_neg (by norm_num), show ∑ d ∈ Nat.divisors 3, (d:ℤ) ^ 3 = 28 by decide +kernel]; norm_num
theorem f4_4 : coeff 4 E4 = 17520 := by
  rw [E4, coeff_mk, if_neg (by norm_num), show ∑ d ∈ Nat.divisors 4, (d:ℤ) ^ 3 = 73 by decide +kernel]; norm_num
theorem f4_5 : coeff 5 E4 = 30240 := by
  rw [E4, coeff_mk, if_neg (by norm_num), show ∑ d ∈ Nat.divisors 5, (d:ℤ) ^ 3 = 126 by decide +kernel]; norm_num
theorem f4_6 : coeff 6 E4 = 60480 := by
  rw [E4, coeff_mk, if_neg (by norm_num), show ∑ d ∈ Nat.divisors 6, (d:ℤ) ^ 3 = 252 by decide +kernel]; norm_num
theorem f4_7 : coeff 7 E4 = 82560 := by
  rw [E4, coeff_mk, if_neg (by norm_num), show ∑ d ∈ Nat.divisors 7, (d:ℤ) ^ 3 = 344 by decide +kernel]; norm_num
theorem f4_8 : coeff 8 E4 = 140400 := by
  rw [E4, coeff_mk, if_neg (by norm_num), show ∑ d ∈ Nat.divisors 8, (d:ℤ) ^ 3 = 585 by decide +kernel]; norm_num
theorem f4_9 : coeff 9 E4 = 181680 := by
  rw [E4, coeff_mk, if_neg (by norm_num), show ∑ d ∈ Nat.divisors 9, (d:ℤ) ^ 3 = 757 by decide +kernel]; norm_num
theorem f8_0 : coeff 0 (E4 * E4) = 1 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f4_0,f4_0]; norm_num
theorem f8_1 : coeff 1 (E4 * E4) = 480 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f4_0,f4_1,f4_0,f4_1]; norm_num
theorem f8_2 : coeff 2 (E4 * E4) = 61920 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f4_0,f4_1,f4_2,f4_0,f4_1,f4_2]; norm_num
theorem f8_3 : coeff 3 (E4 * E4) = 1050240 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f4_0,f4_1,f4_2,f4_3,f4_0,f4_1,f4_2,f4_3]; norm_num
theorem f8_4 : coeff 4 (E4 * E4) = 7926240 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f4_0,f4_1,f4_2,f4_3,f4_4,f4_0,f4_1,f4_2,f4_3,f4_4]; norm_num
theorem f8_5 : coeff 5 (E4 * E4) = 37500480 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f4_0,f4_1,f4_2,f4_3,f4_4,f4_5,f4_0,f4_1,f4_2,f4_3,f4_4,f4_5]; norm_num
theorem f8_6 : coeff 6 (E4 * E4) = 135480960 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f4_0,f4_1,f4_2,f4_3,f4_4,f4_5,f4_6,f4_0,f4_1,f4_2,f4_3,f4_4,f4_5,f4_6]; norm_num
theorem f8_7 : coeff 7 (E4 * E4) = 395301120 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f4_0,f4_1,f4_2,f4_3,f4_4,f4_5,f4_6,f4_7,f4_0,f4_1,f4_2,f4_3,f4_4,f4_5,f4_6,f4_7]; norm_num
theorem f8_8 : coeff 8 (E4 * E4) = 1014559200 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f4_0,f4_1,f4_2,f4_3,f4_4,f4_5,f4_6,f4_7,f4_8,f4_0,f4_1,f4_2,f4_3,f4_4,f4_5,f4_6,f4_7,f4_8]; norm_num
theorem f8_9 : coeff 9 (E4 * E4) = 2296875360 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f4_0,f4_1,f4_2,f4_3,f4_4,f4_5,f4_6,f4_7,f4_8,f4_9,f4_0,f4_1,f4_2,f4_3,f4_4,f4_5,f4_6,f4_7,f4_8,f4_9]; norm_num
theorem f12_0 : coeff 0 ((E4 * E4) * E4) = 1 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f8_0,f4_0]; norm_num
theorem f12_1 : coeff 1 ((E4 * E4) * E4) = 720 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f8_0,f8_1,f4_0,f4_1]; norm_num
theorem f12_2 : coeff 2 ((E4 * E4) * E4) = 179280 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f8_0,f8_1,f8_2,f4_0,f4_1,f4_2]; norm_num
theorem f12_3 : coeff 3 ((E4 * E4) * E4) = 16954560 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f8_0,f8_1,f8_2,f8_3,f4_0,f4_1,f4_2,f4_3]; norm_num
theorem f12_4 : coeff 4 ((E4 * E4) * E4) = 396974160 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f8_0,f8_1,f8_2,f8_3,f8_4,f4_0,f4_1,f4_2,f4_3,f4_4]; norm_num
theorem f12_5 : coeff 5 ((E4 * E4) * E4) = 4632858720 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f8_0,f8_1,f8_2,f8_3,f8_4,f8_5,f4_0,f4_1,f4_2,f4_3,f4_4,f4_5]; norm_num
theorem f12_6 : coeff 6 ((E4 * E4) * E4) = 34413301440 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f8_0,f8_1,f8_2,f8_3,f8_4,f8_5,f8_6,f4_0,f4_1,f4_2,f4_3,f4_4,f4_5,f4_6]; norm_num
theorem f12_7 : coeff 7 ((E4 * E4) * E4) = 187477879680 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f8_0,f8_1,f8_2,f8_3,f8_4,f8_5,f8_6,f8_7,f4_0,f4_1,f4_2,f4_3,f4_4,f4_5,f4_6,f4_7]; norm_num
theorem f12_8 : coeff 8 ((E4 * E4) * E4) = 814940600400 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f8_0,f8_1,f8_2,f8_3,f8_4,f8_5,f8_6,f8_7,f8_8,f4_0,f4_1,f4_2,f4_3,f4_4,f4_5,f4_6,f4_7,f4_8]; norm_num
theorem f12_9 : coeff 9 ((E4 * E4) * E4) = 2975469665040 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f8_0,f8_1,f8_2,f8_3,f8_4,f8_5,f8_6,f8_7,f8_8,f8_9,f4_0,f4_1,f4_2,f4_3,f4_4,f4_5,f4_6,f4_7,f4_8,f4_9]; norm_num
theorem nj'_0 : coeff 0 ((E4 * E4 * E4) * Rm) = 1 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f12_0,m_0]; norm_num
theorem nj'_1 : coeff 1 ((E4 * E4 * E4) * Rm) = 744 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f12_0,f12_1,m_0,m_1]; norm_num
theorem nj'_2 : coeff 2 ((E4 * E4 * E4) * Rm) = 196884 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f12_0,f12_1,f12_2,m_0,m_1,m_2]; norm_num
theorem nj'_3 : coeff 3 ((E4 * E4 * E4) * Rm) = 21493760 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f12_0,f12_1,f12_2,f12_3,m_0,m_1,m_2,m_3]; norm_num
theorem nj'_4 : coeff 4 ((E4 * E4 * E4) * Rm) = 864299970 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f12_0,f12_1,f12_2,f12_3,f12_4,m_0,m_1,m_2,m_3,m_4]; norm_num
theorem nj'_5 : coeff 5 ((E4 * E4 * E4) * Rm) = 20245856256 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f12_0,f12_1,f12_2,f12_3,f12_4,f12_5,m_0,m_1,m_2,m_3,m_4,m_5]; norm_num
theorem nj'_6 : coeff 6 ((E4 * E4 * E4) * Rm) = 333202640600 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f12_0,f12_1,f12_2,f12_3,f12_4,f12_5,f12_6,m_0,m_1,m_2,m_3,m_4,m_5,m_6]; norm_num
theorem nj'_7 : coeff 7 ((E4 * E4 * E4) * Rm) = 4252023300096 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f12_0,f12_1,f12_2,f12_3,f12_4,f12_5,f12_6,f12_7,m_0,m_1,m_2,m_3,m_4,m_5,m_6,m_7]; norm_num
theorem nj'_8 : coeff 8 ((E4 * E4 * E4) * Rm) = 44656994071935 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f12_0,f12_1,f12_2,f12_3,f12_4,f12_5,f12_6,f12_7,f12_8,m_0,m_1,m_2,m_3,m_4,m_5,m_6,m_7,m_8]; norm_num
theorem nj'_9 : coeff 9 ((E4 * E4 * E4) * Rm) = 401490886656000 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, f12_0,f12_1,f12_2,f12_3,f12_4,f12_5,f12_6,f12_7,f12_8,f12_9,m_0,m_1,m_2,m_3,m_4,m_5,m_6,m_7,m_8,m_9]; norm_num
theorem nj_0 : coeff 0 Nj = 1 := by rw [Nj, show E4 ^ 3 = E4 * E4 * E4 by ring, nj'_0]
theorem nj_1 : coeff 1 Nj = 744 := by rw [Nj, show E4 ^ 3 = E4 * E4 * E4 by ring, nj'_1]
theorem nj_2 : coeff 2 Nj = 196884 := by rw [Nj, show E4 ^ 3 = E4 * E4 * E4 by ring, nj'_2]
theorem nj_3 : coeff 3 Nj = 21493760 := by rw [Nj, show E4 ^ 3 = E4 * E4 * E4 by ring, nj'_3]
theorem nj_4 : coeff 4 Nj = 864299970 := by rw [Nj, show E4 ^ 3 = E4 * E4 * E4 by ring, nj'_4]
theorem nj_5 : coeff 5 Nj = 20245856256 := by rw [Nj, show E4 ^ 3 = E4 * E4 * E4 by ring, nj'_5]
theorem nj_6 : coeff 6 Nj = 333202640600 := by rw [Nj, show E4 ^ 3 = E4 * E4 * E4 by ring, nj'_6]
theorem nj_7 : coeff 7 Nj = 4252023300096 := by rw [Nj, show E4 ^ 3 = E4 * E4 * E4 by ring, nj'_7]
theorem nj_8 : coeff 8 Nj = 44656994071935 := by rw [Nj, show E4 ^ 3 = E4 * E4 * E4 by ring, nj'_8]
theorem nj_9 : coeff 9 Nj = 401490886656000 := by rw [Nj, show E4 ^ 3 = E4 * E4 * E4 by ring, nj'_9]

/-! ## Crossing symmetry: the invariants of `S₃` -/

theorem cross_1 (a : ℕ → ℂ) (N : Polynomial ℂ) (hd : N.natDegree ≤ 4)
    (hG : ∀ i ≤ 2, N.coeff i = ∑ j ∈ range (i+1), (-1) ^ j * (Nat.choose 2 j : ℂ) * a (i-j))
    (h1 : N.comp (1 - Polynomial.X) = N) (h2 : ∀ i ≤ 4, N.coeff i = N.coeff (4 - i)) :
    a 2 = (2) * a 0 := by
  have ev : ∀ x : ℂ, ∑ i ∈ range 5, N.coeff i * x ^ i = ∑ i ∈ range 5, N.coeff i * (1-x) ^ i := by
    intro x
    rw [← Polynomial.eval_eq_sum_range' (by omega), ← Polynomial.eval_eq_sum_range' (by omega)]
    conv_lhs => rw [← h1]
    simp [Polynomial.eval_comp]
  have n0 := hG 0 (by norm_num)
  have n1 := hG 1 (by norm_num)
  have n2 := hG 2 (by norm_num)
  have s0 := h2 0 (by norm_num)
  have s1 := h2 1 (by norm_num)
  have v1 := ev 1
  have v2 := ev 2
  have v3 := ev 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.choose, Nat.reduceAdd] at n0 n1 n2 s0 s1 v1 v2 v3
  push_cast at n0 n1 n2 s0 s1 v1 v2 v3
  linear_combination (-1) * n0 + (-2) * n1 + (-1) * n2 + (1) * s0 + (1) * s1 + (1) * v1

theorem cross_2 (a : ℕ → ℂ) (N : Polynomial ℂ) (hd : N.natDegree ≤ 8)
    (hG : ∀ i ≤ 4, N.coeff i = ∑ j ∈ range (i+1), (-1) ^ j * (Nat.choose 4 j : ℂ) * a (i-j))
    (h1 : N.comp (1 - Polynomial.X) = N) (h2 : ∀ i ≤ 8, N.coeff i = N.coeff (8 - i)) :
    a 4 = (2) * a 0 + (2) * a 2 := by
  have ev : ∀ x : ℂ, ∑ i ∈ range 9, N.coeff i * x ^ i = ∑ i ∈ range 9, N.coeff i * (1-x) ^ i := by
    intro x
    rw [← Polynomial.eval_eq_sum_range' (by omega), ← Polynomial.eval_eq_sum_range' (by omega)]
    conv_lhs => rw [← h1]
    simp [Polynomial.eval_comp]
  have n0 := hG 0 (by norm_num)
  have n1 := hG 1 (by norm_num)
  have n2 := hG 2 (by norm_num)
  have n3 := hG 3 (by norm_num)
  have n4 := hG 4 (by norm_num)
  have s0 := h2 0 (by norm_num)
  have s1 := h2 1 (by norm_num)
  have s2 := h2 2 (by norm_num)
  have s3 := h2 3 (by norm_num)
  have v1 := ev 1
  have v2 := ev 2
  have v3 := ev 3
  have v4 := ev 4
  have v5 := ev 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.choose, Nat.reduceAdd] at n0 n1 n2 n3 n4 s0 s1 s2 s3 v1 v2 v3 v4 v5
  push_cast at n0 n1 n2 n3 n4 s0 s1 s2 s3 v1 v2 v3 v4 v5
  linear_combination (-13) * n0 + (-12) * n1 + (-8) * n2 + (-4) * n3 + (-1) * n4 + (13) * s0 + (157/11) * s1 + (113/11) * s2 + (51/11) * s3 + (-211/66) * v1 + (43/132) * v2 + (-7/660) * v3

theorem cross_3 (a : ℕ → ℂ) (N : Polynomial ℂ) (hd : N.natDegree ≤ 12)
    (hG : ∀ i ≤ 6, N.coeff i = ∑ j ∈ range (i+1), (-1) ^ j * (Nat.choose 6 j : ℂ) * a (i-j))
    (h1 : N.comp (1 - Polynomial.X) = N) (h2 : ∀ i ≤ 12, N.coeff i = N.coeff (12 - i)) :
    a 6 = (2) * a 0 + (1) * a 2 + (3) * a 4 := by
  have ev : ∀ x : ℂ, ∑ i ∈ range 13, N.coeff i * x ^ i = ∑ i ∈ range 13, N.coeff i * (1-x) ^ i := by
    intro x
    rw [← Polynomial.eval_eq_sum_range' (by omega), ← Polynomial.eval_eq_sum_range' (by omega)]
    conv_lhs => rw [← h1]
    simp [Polynomial.eval_comp]
  have n0 := hG 0 (by norm_num)
  have n1 := hG 1 (by norm_num)
  have n2 := hG 2 (by norm_num)
  have n3 := hG 3 (by norm_num)
  have n4 := hG 4 (by norm_num)
  have n5 := hG 5 (by norm_num)
  have n6 := hG 6 (by norm_num)
  have s0 := h2 0 (by norm_num)
  have s1 := h2 1 (by norm_num)
  have s2 := h2 2 (by norm_num)
  have s3 := h2 3 (by norm_num)
  have s4 := h2 4 (by norm_num)
  have s5 := h2 5 (by norm_num)
  have v1 := ev 1
  have v2 := ev 2
  have v3 := ev 3
  have v4 := ev 4
  have v5 := ev 5
  have v6 := ev 6
  have v7 := ev 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.choose, Nat.reduceAdd] at n0 n1 n2 n3 n4 n5 n6 s0 s1 s2 s3 s4 s5 v1 v2 v3 v4 v5 v6 v7
  push_cast at n0 n1 n2 n3 n4 n5 n6 s0 s1 s2 s3 s4 s5 v1 v2 v3 v4 v5 v6 v7
  linear_combination (-61) * n0 + (-78) * n1 + (-62) * n2 + (-38) * n3 + (-18) * n4 + (-6) * n5 + (-1) * n6 + (61) * s0 + (1145939/13195) * s1 + (934819/13195) * s2 + (6637/145) * s3 + (65179/2639) * s4 + (128971/13195) * s5 + (-2456/261) * v1 + (279/1450) * v2 + (-257/91350) * v3 + (4/84825) * v4

theorem cross_4 (a : ℕ → ℂ) (N : Polynomial ℂ) (hd : N.natDegree ≤ 16)
    (hG : ∀ i ≤ 6, N.coeff i = ∑ j ∈ range (i+1), (-1) ^ j * (Nat.choose 8 j : ℂ) * a (i-j))
    (h1 : N.comp (1 - Polynomial.X) = N) (h2 : ∀ i ≤ 16, N.coeff i = N.coeff (16 - i)) :
    a 6 = (0) * a 0 + (-4) * a 2 + (5) * a 4 := by
  have ev : ∀ x : ℂ, ∑ i ∈ range 17, N.coeff i * x ^ i = ∑ i ∈ range 17, N.coeff i * (1-x) ^ i := by
    intro x
    rw [← Polynomial.eval_eq_sum_range' (by omega), ← Polynomial.eval_eq_sum_range' (by omega)]
    conv_lhs => rw [← h1]
    simp [Polynomial.eval_comp]
  have n0 := hG 0 (by norm_num)
  have n1 := hG 1 (by norm_num)
  have n2 := hG 2 (by norm_num)
  have n3 := hG 3 (by norm_num)
  have n4 := hG 4 (by norm_num)
  have n5 := hG 5 (by norm_num)
  have n6 := hG 6 (by norm_num)
  have s0 := h2 0 (by norm_num)
  have s1 := h2 1 (by norm_num)
  have s2 := h2 2 (by norm_num)
  have s3 := h2 3 (by norm_num)
  have s4 := h2 4 (by norm_num)
  have s5 := h2 5 (by norm_num)
  have s6 := h2 6 (by norm_num)
  have s7 := h2 7 (by norm_num)
  have v1 := ev 1
  have v2 := ev 2
  have v3 := ev 3
  have v4 := ev 4
  have v5 := ev 5
  have v6 := ev 6
  have v7 := ev 7
  have v8 := ev 8
  have v9 := ev 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.choose, Nat.reduceAdd] at n0 n1 n2 n3 n4 n5 n6 s0 s1 s2 s3 s4 s5 s6 s7 v1 v2 v3 v4 v5 v6 v7 v8 v9
  push_cast at n0 n1 n2 n3 n4 n5 n6 s0 s1 s2 s3 s4 s5 s6 s7 v1 v2 v3 v4 v5 v6 v7 v8 v9
  linear_combination (-210) * n0 + (-224) * n1 + (-154) * n2 + (-80) * n3 + (-31) * n4 + (-8) * n5 + (-1) * n6 + (210) * s0 + (480821891906/2201749165) * s1 + (326699450356/2201749165) * s2 + (14932524363/200159015) * s3 + (11371962951/440349833) * s4 + (5102999901/1506459955) * s5 + (-7048926239/2602067195) * s6 + (-12849661408/5724547829) * s7 + (18654848129/3250702800) * v1 + (-8902543889/212379249600) * v2 + (28930031261/26031628022400) * v3 + (-17438129869/399485368497600) * v4 + (438820027/247300466212800) * v5 + (-476218859/10386619580937600) * v6

/-! ## The Virasoro vacuum block -/

/-- What Step 4 of the proof uses. `U` is a module of the Virasoro algebra of central charge `c` with vacuum
`vac` and invariant bilinear form `B`. `psi n` is the weight `n` part of the product `σσ` of a primary vector
`σ` of weight `h`, for `n ≤ k`. The four-point function of `σ` is `x^(-2h) ∑ a n x^n` with
`a n = B (psi n) (psi n)`, and `N` is `(∑ a n x^n) (1-x)^(2h)`. -/
structure Block (c : ℂ) (h k : ℕ) where
  U : Type
  [i1 : AddCommGroup U]
  [i2 : Module ℂ U]
  Vir : ℤ → U →ₗ[ℂ] U
  vac : U
  B : U →ₗ[ℂ] U →ₗ[ℂ] ℂ
  /-- the Virasoro relations -/
  comm : ∀ m n x, Vir m (Vir n x) = Vir n (Vir m x) + ((m - n : ℤ) : ℂ) • Vir (m+n) x
    + (if m + n = 0 then c * ((m:ℂ)^3 - m) / 12 else 0) • x
  vac_ann : ∀ m, -1 ≤ m → Vir m vac = 0
  /-- invariance of the form -/
  adj : ∀ m x y, B (Vir m x) y = B x (Vir (-m) y)
  B_vac : B vac vac = 1
  psi : ℕ → U
  psi_zero : psi 0 = vac
  /-- in weights `n ≤ k` there are only Virasoro descendants of the vacuum -/
  psi_mem : ∀ n ≤ k, psi n ∈ Submodule.span ℂ {x | ∃ l : List ℕ, l.sum = n ∧ (∀ p ∈ l, 2 ≤ p) ∧
    l.Pairwise (· ≥ ·) ∧ x = l.foldr (fun p y => Vir (-(p:ℤ)) y) vac}
  /-- `σ` is primary of weight `h` -/
  psi_act : ∀ n ≤ k, ∀ r : ℕ, 1 ≤ r → r ≤ n → Vir r (psi n) = (((n:ℂ) - r) + h * (r - 1)) • psi (n - r)
  N : Polynomial ℂ
  N_deg : N.natDegree ≤ 4 * h
  N_eq : ∀ i ≤ k, N.coeff i = ∑ j ∈ range (i+1), (-1) ^ j * (Nat.choose (2*h) j : ℂ) * B (psi (i-j)) (psi (i-j))
  /-- symmetry under the exchange of 0 and 1 -/
  N_one_sub : N.comp (1 - Polynomial.X) = N
  /-- symmetry under the exchange of 0 and ∞ -/
  N_rev : ∀ i ≤ 4 * h, N.coeff i = N.coeff (4 * h - i)

attribute [instance] Block.i1 Block.i2


theorem parts2 (l : List ℕ) (h1 : l.sum = 2) (h2 : ∀ p ∈ l, 2 ≤ p) (h3 : l.Pairwise (· ≥ ·)) : l = [2] := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp at h1 h2 h3 ⊢ <;> omega
theorem parts4 (l : List ℕ) (h1 : l.sum = 4) (h2 : ∀ p ∈ l, 2 ≤ p) (h3 : l.Pairwise (· ≥ ·)) :
    l = [4] ∨ l = [2,2] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> simp at h1 h2 h3 ⊢ <;> omega
theorem parts6 (l : List ℕ) (h1 : l.sum = 6) (h2 : ∀ p ∈ l, 2 ≤ p) (h3 : l.Pairwise (· ≥ ·)) :
    l = [6] ∨ l = [4,2] ∨ l = [3,3] ∨ l = [2,2,2] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩ <;> simp at h1 h2 h3 ⊢ <;> omega

namespace Block
variable {c : ℂ} {h k : ℕ} (b : Block c h k)

theorem cm (m n : ℤ) (_hm : -1 ≤ m) (_hn : n ≤ -2) (x : b.U) : b.Vir m (b.Vir n x) =
    b.Vir n (b.Vir m x) + ((m - n : ℤ) : ℂ) • b.Vir (m+n) x
    + (if m + n = 0 then c * ((m:ℂ)^3 - m) / 12 else 0) • x := b.comm m n x

theorem zero_mode (n : ℤ) (x : b.U) (w : ℂ) (hx : b.Vir 0 x = w • x) :
    b.Vir 0 (b.Vir n x) = (w - n) • b.Vir n x := by
  rw [b.comm, hx, map_smul]; simp only [zero_add]
  split_ifs with h
  · subst h; module
  · push_cast; module

theorem g2_2 : b.Vir 2 (b.Vir (-2) (b.vac)) = ((1/2)*c^1) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g4_4 : b.Vir 4 (b.Vir (-4) (b.vac)) = ((5)*c^1) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g4_22 : b.Vir 4 (b.Vir (-2) (b.Vir (-2) (b.vac))) = ((3)*c^1) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g22_4 : b.Vir 2 (b.Vir 2 (b.Vir (-4) (b.vac))) = ((3)*c^1) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g22_22 : b.Vir 2 (b.Vir 2 (b.Vir (-2) (b.Vir (-2) (b.vac)))) = ((4)*c^1 + (1/2)*c^2) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g6_6 : b.Vir 6 (b.Vir (-6) (b.vac)) = ((35/2)*c^1) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g6_42 : b.Vir 6 (b.Vir (-4) (b.Vir (-2) (b.vac))) = ((5)*c^1) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g6_33 : b.Vir 6 (b.Vir (-3) (b.Vir (-3) (b.vac))) = ((18)*c^1) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g6_222 : b.Vir 6 (b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac)))) = ((24)*c^1) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g42_6 : b.Vir 2 (b.Vir 4 (b.Vir (-6) (b.vac))) = ((5)*c^1) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g42_42 : b.Vir 2 (b.Vir 4 (b.Vir (-4) (b.Vir (-2) (b.vac)))) = ((8)*c^1 + (5/2)*c^2) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g42_33 : b.Vir 2 (b.Vir 4 (b.Vir (-3) (b.Vir (-3) (b.vac)))) = ((14)*c^1) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g42_222 : b.Vir 2 (b.Vir 4 (b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac))))) = ((24)*c^1 + (9/2)*c^2) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g33_6 : b.Vir 3 (b.Vir 3 (b.Vir (-6) (b.vac))) = ((18)*c^1) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g33_42 : b.Vir 3 (b.Vir 3 (b.Vir (-4) (b.Vir (-2) (b.vac)))) = ((14)*c^1) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g33_33 : b.Vir 3 (b.Vir 3 (b.Vir (-3) (b.Vir (-3) (b.vac)))) = ((36)*c^1 + (8)*c^2) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g33_222 : b.Vir 3 (b.Vir 3 (b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac))))) = ((30)*c^1) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g222_6 : b.Vir 2 (b.Vir 2 (b.Vir 2 (b.Vir (-6) (b.vac)))) = ((24)*c^1) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g222_42 : b.Vir 2 (b.Vir 2 (b.Vir 2 (b.Vir (-4) (b.Vir (-2) (b.vac))))) = ((24)*c^1 + (9/2)*c^2) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g222_33 : b.Vir 2 (b.Vir 2 (b.Vir 2 (b.Vir (-3) (b.Vir (-3) (b.vac))))) = ((30)*c^1) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem g222_222 : b.Vir 2 (b.Vir 2 (b.Vir 2 (b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac)))))) = ((96)*c^1 + (18)*c^2 + (3/4)*c^3) • b.vac := by
  simp (discharger := norm_num) only [b.cm, b.vac_ann, map_add, map_smul, map_zero, Int.reduceAdd, Int.reduceSub, Int.reduceNeg, Int.reduceEq, if_true, if_false, reduceIte, smul_zero, zero_smul, add_zero, zero_add]
  push_cast
  module
theorem w2 (hk : 2 ≤ k) : b.B (b.Vir (-2) (b.vac)) (b.psi 2) = (((2:ℂ) - 2) + h * (2 - 1)) := by
  have a0 := b.psi_act 2 (by omega) 2 (by norm_num) (by norm_num)
  simp only [Nat.reduceSub, b.psi_zero] at a0
  push_cast at a0
  rw [b.adj]
  simp only [neg_neg, a0, map_smul, b.B_vac, smul_eq_mul]
  ring
theorem B2_2 : b.B (b.Vir (-2) (b.vac)) (b.Vir (-2) (b.vac)) = (1/2)*c^1 := by
  rw [b.adj]
  simp only [neg_neg]
  rw [b.g2_2, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem w4 (hk : 4 ≤ k) : b.B (b.Vir (-4) (b.vac)) (b.psi 4) = (((4:ℂ) - 4) + h * (4 - 1)) := by
  have a0 := b.psi_act 4 (by omega) 4 (by norm_num) (by norm_num)
  simp only [Nat.reduceSub, b.psi_zero] at a0
  push_cast at a0
  rw [b.adj]
  simp only [neg_neg, a0, map_smul, b.B_vac, smul_eq_mul]
  ring
theorem B4_4 : b.B (b.Vir (-4) (b.vac)) (b.Vir (-4) (b.vac)) = (5)*c^1 := by
  rw [b.adj]
  simp only [neg_neg]
  rw [b.g4_4, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem B4_22 : b.B (b.Vir (-4) (b.vac)) (b.Vir (-2) (b.Vir (-2) (b.vac))) = (3)*c^1 := by
  rw [b.adj]
  simp only [neg_neg]
  rw [b.g4_22, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem w22 (hk : 4 ≤ k) : b.B (b.Vir (-2) (b.Vir (-2) (b.vac))) (b.psi 4) = (((4:ℂ) - 2) + h * (2 - 1)) * (((2:ℂ) - 2) + h * (2 - 1)) := by
  have a0 := b.psi_act 4 (by omega) 2 (by norm_num) (by norm_num)
  have a1 := b.psi_act 2 (by omega) 2 (by norm_num) (by norm_num)
  simp only [Nat.reduceSub, b.psi_zero] at a0 a1
  push_cast at a0 a1
  rw [b.adj, b.adj]
  simp only [neg_neg, a0, a1, map_smul, b.B_vac, smul_eq_mul]
  ring
theorem B22_4 : b.B (b.Vir (-2) (b.Vir (-2) (b.vac))) (b.Vir (-4) (b.vac)) = (3)*c^1 := by
  rw [b.adj, b.adj]
  simp only [neg_neg]
  rw [b.g22_4, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem B22_22 : b.B (b.Vir (-2) (b.Vir (-2) (b.vac))) (b.Vir (-2) (b.Vir (-2) (b.vac))) = (4)*c^1 + (1/2)*c^2 := by
  rw [b.adj, b.adj]
  simp only [neg_neg]
  rw [b.g22_22, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem w6 (hk : 6 ≤ k) : b.B (b.Vir (-6) (b.vac)) (b.psi 6) = (((6:ℂ) - 6) + h * (6 - 1)) := by
  have a0 := b.psi_act 6 (by omega) 6 (by norm_num) (by norm_num)
  simp only [Nat.reduceSub, b.psi_zero] at a0
  push_cast at a0
  rw [b.adj]
  simp only [neg_neg, a0, map_smul, b.B_vac, smul_eq_mul]
  ring
theorem B6_6 : b.B (b.Vir (-6) (b.vac)) (b.Vir (-6) (b.vac)) = (35/2)*c^1 := by
  rw [b.adj]
  simp only [neg_neg]
  rw [b.g6_6, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem B6_42 : b.B (b.Vir (-6) (b.vac)) (b.Vir (-4) (b.Vir (-2) (b.vac))) = (5)*c^1 := by
  rw [b.adj]
  simp only [neg_neg]
  rw [b.g6_42, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem B6_33 : b.B (b.Vir (-6) (b.vac)) (b.Vir (-3) (b.Vir (-3) (b.vac))) = (18)*c^1 := by
  rw [b.adj]
  simp only [neg_neg]
  rw [b.g6_33, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem B6_222 : b.B (b.Vir (-6) (b.vac)) (b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac)))) = (24)*c^1 := by
  rw [b.adj]
  simp only [neg_neg]
  rw [b.g6_222, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem w42 (hk : 6 ≤ k) : b.B (b.Vir (-4) (b.Vir (-2) (b.vac))) (b.psi 6) = (((6:ℂ) - 4) + h * (4 - 1)) * (((2:ℂ) - 2) + h * (2 - 1)) := by
  have a0 := b.psi_act 6 (by omega) 4 (by norm_num) (by norm_num)
  have a1 := b.psi_act 2 (by omega) 2 (by norm_num) (by norm_num)
  simp only [Nat.reduceSub, b.psi_zero] at a0 a1
  push_cast at a0 a1
  rw [b.adj, b.adj]
  simp only [neg_neg, a0, a1, map_smul, b.B_vac, smul_eq_mul]
  ring
theorem B42_6 : b.B (b.Vir (-4) (b.Vir (-2) (b.vac))) (b.Vir (-6) (b.vac)) = (5)*c^1 := by
  rw [b.adj, b.adj]
  simp only [neg_neg]
  rw [b.g42_6, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem B42_42 : b.B (b.Vir (-4) (b.Vir (-2) (b.vac))) (b.Vir (-4) (b.Vir (-2) (b.vac))) = (8)*c^1 + (5/2)*c^2 := by
  rw [b.adj, b.adj]
  simp only [neg_neg]
  rw [b.g42_42, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem B42_33 : b.B (b.Vir (-4) (b.Vir (-2) (b.vac))) (b.Vir (-3) (b.Vir (-3) (b.vac))) = (14)*c^1 := by
  rw [b.adj, b.adj]
  simp only [neg_neg]
  rw [b.g42_33, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem B42_222 : b.B (b.Vir (-4) (b.Vir (-2) (b.vac))) (b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac)))) = (24)*c^1 + (9/2)*c^2 := by
  rw [b.adj, b.adj]
  simp only [neg_neg]
  rw [b.g42_222, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem w33 (hk : 6 ≤ k) : b.B (b.Vir (-3) (b.Vir (-3) (b.vac))) (b.psi 6) = (((6:ℂ) - 3) + h * (3 - 1)) * (((3:ℂ) - 3) + h * (3 - 1)) := by
  have a0 := b.psi_act 6 (by omega) 3 (by norm_num) (by norm_num)
  have a1 := b.psi_act 3 (by omega) 3 (by norm_num) (by norm_num)
  simp only [Nat.reduceSub, b.psi_zero] at a0 a1
  push_cast at a0 a1
  rw [b.adj, b.adj]
  simp only [neg_neg, a0, a1, map_smul, b.B_vac, smul_eq_mul]
  ring
theorem B33_6 : b.B (b.Vir (-3) (b.Vir (-3) (b.vac))) (b.Vir (-6) (b.vac)) = (18)*c^1 := by
  rw [b.adj, b.adj]
  simp only [neg_neg]
  rw [b.g33_6, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem B33_42 : b.B (b.Vir (-3) (b.Vir (-3) (b.vac))) (b.Vir (-4) (b.Vir (-2) (b.vac))) = (14)*c^1 := by
  rw [b.adj, b.adj]
  simp only [neg_neg]
  rw [b.g33_42, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem B33_33 : b.B (b.Vir (-3) (b.Vir (-3) (b.vac))) (b.Vir (-3) (b.Vir (-3) (b.vac))) = (36)*c^1 + (8)*c^2 := by
  rw [b.adj, b.adj]
  simp only [neg_neg]
  rw [b.g33_33, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem B33_222 : b.B (b.Vir (-3) (b.Vir (-3) (b.vac))) (b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac)))) = (30)*c^1 := by
  rw [b.adj, b.adj]
  simp only [neg_neg]
  rw [b.g33_222, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem w222 (hk : 6 ≤ k) : b.B (b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac)))) (b.psi 6) = (((6:ℂ) - 2) + h * (2 - 1)) * (((4:ℂ) - 2) + h * (2 - 1)) * (((2:ℂ) - 2) + h * (2 - 1)) := by
  have a0 := b.psi_act 6 (by omega) 2 (by norm_num) (by norm_num)
  have a1 := b.psi_act 4 (by omega) 2 (by norm_num) (by norm_num)
  have a2 := b.psi_act 2 (by omega) 2 (by norm_num) (by norm_num)
  simp only [Nat.reduceSub, b.psi_zero] at a0 a1 a2
  push_cast at a0 a1 a2
  rw [b.adj, b.adj, b.adj]
  simp only [neg_neg, a0, a1, a2, map_smul, b.B_vac, smul_eq_mul]
  ring
theorem B222_6 : b.B (b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac)))) (b.Vir (-6) (b.vac)) = (24)*c^1 := by
  rw [b.adj, b.adj, b.adj]
  simp only [neg_neg]
  rw [b.g222_6, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem B222_42 : b.B (b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac)))) (b.Vir (-4) (b.Vir (-2) (b.vac))) = (24)*c^1 + (9/2)*c^2 := by
  rw [b.adj, b.adj, b.adj]
  simp only [neg_neg]
  rw [b.g222_42, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem B222_33 : b.B (b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac)))) (b.Vir (-3) (b.Vir (-3) (b.vac))) = (30)*c^1 := by
  rw [b.adj, b.adj, b.adj]
  simp only [neg_neg]
  rw [b.g222_33, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem B222_222 : b.B (b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac)))) (b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac)))) = (96)*c^1 + (18)*c^2 + (3/4)*c^3 := by
  rw [b.adj, b.adj, b.adj]
  simp only [neg_neg]
  rw [b.g222_222, map_smul, b.B_vac, smul_eq_mul, mul_one]
theorem mem2 (hk : 2 ≤ k) : ∃ x : ℂ, b.psi 2 = x • b.Vir (-2) (b.vac) := by
  have hm := b.psi_mem 2 hk
  suffices hs : b.psi 2 ∈ Submodule.span ℂ (Set.range ![b.Vir (-2) (b.vac)]) by
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hs
    refine ⟨f 0, ?_⟩
    rw [← hf]; simp [Fin.sum_univ_succ, add_assoc]
  refine (Submodule.span_le.2 ?_) hm
  rintro x ⟨l, h1, h2, h3, rfl⟩
  obtain rfl := parts2 l h1 h2 h3
  · exact Submodule.subset_span ⟨0, rfl⟩
theorem mem4 (hk : 4 ≤ k) : ∃ x y : ℂ, b.psi 4 = x • b.Vir (-4) (b.vac) + y • b.Vir (-2) (b.Vir (-2) (b.vac)) := by
  have hm := b.psi_mem 4 hk
  suffices hs : b.psi 4 ∈ Submodule.span ℂ (Set.range ![b.Vir (-4) (b.vac), b.Vir (-2) (b.Vir (-2) (b.vac))]) by
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hs
    refine ⟨f 0, f 1, ?_⟩
    rw [← hf]; simp [Fin.sum_univ_succ, add_assoc]
  refine (Submodule.span_le.2 ?_) hm
  rintro x ⟨l, h1, h2, h3, rfl⟩
  obtain rfl | rfl := parts4 l h1 h2 h3
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨1, rfl⟩
theorem mem6 (hk : 6 ≤ k) : ∃ x y z t : ℂ, b.psi 6 = x • b.Vir (-6) (b.vac) + y • b.Vir (-4) (b.Vir (-2) (b.vac)) + z • b.Vir (-3) (b.Vir (-3) (b.vac)) + t • b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac))) := by
  have hm := b.psi_mem 6 hk
  suffices hs : b.psi 6 ∈ Submodule.span ℂ (Set.range ![b.Vir (-6) (b.vac), b.Vir (-4) (b.Vir (-2) (b.vac)), b.Vir (-3) (b.Vir (-3) (b.vac)), b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac)))]) by
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hs
    refine ⟨f 0, f 1, f 2, f 3, ?_⟩
    rw [← hf]; simp [Fin.sum_univ_succ, add_assoc]
  refine (Submodule.span_le.2 ?_) hm
  rintro x ⟨l, h1, h2, h3, rfl⟩
  obtain rfl | rfl | rfl | rfl := parts6 l h1 h2 h3
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨1, rfl⟩
  · exact Submodule.subset_span ⟨2, rfl⟩
  · exact Submodule.subset_span ⟨3, rfl⟩
end Block

theorem no_block_1_2 (b : Block 48 1 2) : False := by
  have hc := cross_1 (fun n => b.B (b.psi n) (b.psi n)) b.N b.N_deg (fun i hi => b.N_eq i (by omega)) b.N_one_sub b.N_rev
  have h0 : b.B (b.psi 0) (b.psi 0) = 1 := by rw [b.psi_zero, b.B_vac]
  have h2 : b.B (b.psi 2) (b.psi 2) = (1/24) := by
    obtain ⟨x, hx⟩ := b.mem2 (by norm_num)
    have e0 := b.w2 (by norm_num)
    have e : b.B (b.psi 2) (b.psi 2) = x * b.B (b.Vir (-2) (b.vac)) (b.psi 2) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0] at e
    rw [hx] at e0
    simp only [map_add, map_smul, smul_eq_mul, b.B2_2] at e0
    push_cast at e0 e
    linear_combination e + (1/24) * e0
  simp only [h0, h2] at hc
  norm_num at hc

theorem no_block_1_3 (b : Block 72 1 3) : False := by
  have hc := cross_1 (fun n => b.B (b.psi n) (b.psi n)) b.N b.N_deg (fun i hi => b.N_eq i (by omega)) b.N_one_sub b.N_rev
  have h0 : b.B (b.psi 0) (b.psi 0) = 1 := by rw [b.psi_zero, b.B_vac]
  have h2 : b.B (b.psi 2) (b.psi 2) = (1/36) := by
    obtain ⟨x, hx⟩ := b.mem2 (by norm_num)
    have e0 := b.w2 (by norm_num)
    have e : b.B (b.psi 2) (b.psi 2) = x * b.B (b.Vir (-2) (b.vac)) (b.psi 2) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0] at e
    rw [hx] at e0
    simp only [map_add, map_smul, smul_eq_mul, b.B2_2] at e0
    push_cast at e0 e
    linear_combination e + (1/36) * e0
  simp only [h0, h2] at hc
  norm_num at hc

theorem no_block_1_4 (b : Block 96 1 4) : False := by
  have hc := cross_1 (fun n => b.B (b.psi n) (b.psi n)) b.N b.N_deg (fun i hi => b.N_eq i (by omega)) b.N_one_sub b.N_rev
  have h0 : b.B (b.psi 0) (b.psi 0) = 1 := by rw [b.psi_zero, b.B_vac]
  have h2 : b.B (b.psi 2) (b.psi 2) = (1/48) := by
    obtain ⟨x, hx⟩ := b.mem2 (by norm_num)
    have e0 := b.w2 (by norm_num)
    have e : b.B (b.psi 2) (b.psi 2) = x * b.B (b.Vir (-2) (b.vac)) (b.psi 2) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0] at e
    rw [hx] at e0
    simp only [map_add, map_smul, smul_eq_mul, b.B2_2] at e0
    push_cast at e0 e
    linear_combination e + (1/48) * e0
  simp only [h0, h2] at hc
  norm_num at hc

theorem no_block_1_5 (b : Block 120 1 5) : False := by
  have hc := cross_1 (fun n => b.B (b.psi n) (b.psi n)) b.N b.N_deg (fun i hi => b.N_eq i (by omega)) b.N_one_sub b.N_rev
  have h0 : b.B (b.psi 0) (b.psi 0) = 1 := by rw [b.psi_zero, b.B_vac]
  have h2 : b.B (b.psi 2) (b.psi 2) = (1/60) := by
    obtain ⟨x, hx⟩ := b.mem2 (by norm_num)
    have e0 := b.w2 (by norm_num)
    have e : b.B (b.psi 2) (b.psi 2) = x * b.B (b.Vir (-2) (b.vac)) (b.psi 2) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0] at e
    rw [hx] at e0
    simp only [map_add, map_smul, smul_eq_mul, b.B2_2] at e0
    push_cast at e0 e
    linear_combination e + (1/60) * e0
  simp only [h0, h2] at hc
  norm_num at hc

theorem no_block_1_6 (b : Block 144 1 6) : False := by
  have hc := cross_1 (fun n => b.B (b.psi n) (b.psi n)) b.N b.N_deg (fun i hi => b.N_eq i (by omega)) b.N_one_sub b.N_rev
  have h0 : b.B (b.psi 0) (b.psi 0) = 1 := by rw [b.psi_zero, b.B_vac]
  have h2 : b.B (b.psi 2) (b.psi 2) = (1/72) := by
    obtain ⟨x, hx⟩ := b.mem2 (by norm_num)
    have e0 := b.w2 (by norm_num)
    have e : b.B (b.psi 2) (b.psi 2) = x * b.B (b.Vir (-2) (b.vac)) (b.psi 2) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0] at e
    rw [hx] at e0
    simp only [map_add, map_smul, smul_eq_mul, b.B2_2] at e0
    push_cast at e0 e
    linear_combination e + (1/72) * e0
  simp only [h0, h2] at hc
  norm_num at hc

theorem no_block_1_7 (b : Block 168 1 7) : False := by
  have hc := cross_1 (fun n => b.B (b.psi n) (b.psi n)) b.N b.N_deg (fun i hi => b.N_eq i (by omega)) b.N_one_sub b.N_rev
  have h0 : b.B (b.psi 0) (b.psi 0) = 1 := by rw [b.psi_zero, b.B_vac]
  have h2 : b.B (b.psi 2) (b.psi 2) = (1/84) := by
    obtain ⟨x, hx⟩ := b.mem2 (by norm_num)
    have e0 := b.w2 (by norm_num)
    have e : b.B (b.psi 2) (b.psi 2) = x * b.B (b.Vir (-2) (b.vac)) (b.psi 2) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0] at e
    rw [hx] at e0
    simp only [map_add, map_smul, smul_eq_mul, b.B2_2] at e0
    push_cast at e0 e
    linear_combination e + (1/84) * e0
  simp only [h0, h2] at hc
  norm_num at hc

theorem no_block_1_8 (b : Block 192 1 8) : False := by
  have hc := cross_1 (fun n => b.B (b.psi n) (b.psi n)) b.N b.N_deg (fun i hi => b.N_eq i (by omega)) b.N_one_sub b.N_rev
  have h0 : b.B (b.psi 0) (b.psi 0) = 1 := by rw [b.psi_zero, b.B_vac]
  have h2 : b.B (b.psi 2) (b.psi 2) = (1/96) := by
    obtain ⟨x, hx⟩ := b.mem2 (by norm_num)
    have e0 := b.w2 (by norm_num)
    have e : b.B (b.psi 2) (b.psi 2) = x * b.B (b.Vir (-2) (b.vac)) (b.psi 2) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0] at e
    rw [hx] at e0
    simp only [map_add, map_smul, smul_eq_mul, b.B2_2] at e0
    push_cast at e0 e
    linear_combination e + (1/96) * e0
  simp only [h0, h2] at hc
  norm_num at hc

theorem no_block_2_4 (b : Block 96 2 4) : False := by
  have hc := cross_2 (fun n => b.B (b.psi n) (b.psi n)) b.N b.N_deg (fun i hi => b.N_eq i (by omega)) b.N_one_sub b.N_rev
  have h0 : b.B (b.psi 0) (b.psi 0) = 1 := by rw [b.psi_zero, b.B_vac]
  have h2 : b.B (b.psi 2) (b.psi 2) = (1/12) := by
    obtain ⟨x, hx⟩ := b.mem2 (by norm_num)
    have e0 := b.w2 (by norm_num)
    have e : b.B (b.psi 2) (b.psi 2) = x * b.B (b.Vir (-2) (b.vac)) (b.psi 2) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0] at e
    rw [hx] at e0
    simp only [map_add, map_smul, smul_eq_mul, b.B2_2] at e0
    push_cast at e0 e
    linear_combination e + (1/24) * e0
  have h4 : b.B (b.psi 4) (b.psi 4) = (119/1506) := by
    obtain ⟨x, y, hx⟩ := b.mem4 (by norm_num)
    have e0 := b.w4 (by norm_num)
    have e1 := b.w22 (by norm_num)
    have e : b.B (b.psi 4) (b.psi 4) = x * b.B (b.Vir (-4) (b.vac)) (b.psi 4) + y * b.B (b.Vir (-2) (b.Vir (-2) (b.vac))) (b.psi 4) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0, e1] at e
    rw [hx] at e0 e1
    simp only [map_add, map_smul, smul_eq_mul, b.B4_4,b.B4_22,b.B22_4,b.B22_22] at e0 e1
    push_cast at e0 e1 e
    linear_combination e + (3/251) * e0 + (11/12048) * e1
  simp only [h0, h2, h4] at hc
  norm_num at hc

theorem no_block_2_5 (b : Block 120 2 5) : False := by
  have hc := cross_2 (fun n => b.B (b.psi n) (b.psi n)) b.N b.N_deg (fun i hi => b.N_eq i (by omega)) b.N_one_sub b.N_rev
  have h0 : b.B (b.psi 0) (b.psi 0) = 1 := by rw [b.psi_zero, b.B_vac]
  have h2 : b.B (b.psi 2) (b.psi 2) = (1/15) := by
    obtain ⟨x, hx⟩ := b.mem2 (by norm_num)
    have e0 := b.w2 (by norm_num)
    have e : b.B (b.psi 2) (b.psi 2) = x * b.B (b.Vir (-2) (b.vac)) (b.psi 2) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0] at e
    rw [hx] at e0
    simp only [map_add, map_smul, smul_eq_mul, b.B2_2] at e0
    push_cast at e0 e
    linear_combination e + (1/30) * e0
  have h4 : b.B (b.psi 4) (b.psi 4) = (292/4665) := by
    obtain ⟨x, y, hx⟩ := b.mem4 (by norm_num)
    have e0 := b.w4 (by norm_num)
    have e1 := b.w22 (by norm_num)
    have e : b.B (b.psi 4) (b.psi 4) = x * b.B (b.Vir (-4) (b.vac)) (b.psi 4) + y * b.B (b.Vir (-2) (b.Vir (-2) (b.vac))) (b.psi 4) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0, e1] at e
    rw [hx] at e0 e1
    simp only [map_add, map_smul, smul_eq_mul, b.B4_4,b.B4_22,b.B22_4,b.B22_22] at e0 e1
    push_cast at e0 e1 e
    linear_combination e + (3/311) * e0 + (11/18660) * e1
  simp only [h0, h2, h4] at hc
  norm_num at hc

theorem no_block_2_6 (b : Block 144 2 6) : False := by
  have hc := cross_2 (fun n => b.B (b.psi n) (b.psi n)) b.N b.N_deg (fun i hi => b.N_eq i (by omega)) b.N_one_sub b.N_rev
  have h0 : b.B (b.psi 0) (b.psi 0) = 1 := by rw [b.psi_zero, b.B_vac]
  have h2 : b.B (b.psi 2) (b.psi 2) = (1/18) := by
    obtain ⟨x, hx⟩ := b.mem2 (by norm_num)
    have e0 := b.w2 (by norm_num)
    have e : b.B (b.psi 2) (b.psi 2) = x * b.B (b.Vir (-2) (b.vac)) (b.psi 2) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0] at e
    rw [hx] at e0
    simp only [map_add, map_smul, smul_eq_mul, b.B2_2] at e0
    push_cast at e0 e
    linear_combination e + (1/36) * e0
  have h4 : b.B (b.psi 4) (b.psi 4) = (173/3339) := by
    obtain ⟨x, y, hx⟩ := b.mem4 (by norm_num)
    have e0 := b.w4 (by norm_num)
    have e1 := b.w22 (by norm_num)
    have e : b.B (b.psi 4) (b.psi 4) = x * b.B (b.Vir (-4) (b.vac)) (b.psi 4) + y * b.B (b.Vir (-2) (b.Vir (-2) (b.vac))) (b.psi 4) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0, e1] at e
    rw [hx] at e0 e1
    simp only [map_add, map_smul, smul_eq_mul, b.B4_4,b.B4_22,b.B22_4,b.B22_22] at e0 e1
    push_cast at e0 e1 e
    linear_combination e + (3/371) * e0 + (11/26712) * e1
  simp only [h0, h2, h4] at hc
  norm_num at hc

theorem no_block_2_7 (b : Block 168 2 7) : False := by
  have hc := cross_2 (fun n => b.B (b.psi n) (b.psi n)) b.N b.N_deg (fun i hi => b.N_eq i (by omega)) b.N_one_sub b.N_rev
  have h0 : b.B (b.psi 0) (b.psi 0) = 1 := by rw [b.psi_zero, b.B_vac]
  have h2 : b.B (b.psi 2) (b.psi 2) = (1/21) := by
    obtain ⟨x, hx⟩ := b.mem2 (by norm_num)
    have e0 := b.w2 (by norm_num)
    have e : b.B (b.psi 2) (b.psi 2) = x * b.B (b.Vir (-2) (b.vac)) (b.psi 2) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0] at e
    rw [hx] at e0
    simp only [map_add, map_smul, smul_eq_mul, b.B2_2] at e0
    push_cast at e0 e
    linear_combination e + (1/42) * e0
  have h4 : b.B (b.psi 4) (b.psi 4) = (400/9051) := by
    obtain ⟨x, y, hx⟩ := b.mem4 (by norm_num)
    have e0 := b.w4 (by norm_num)
    have e1 := b.w22 (by norm_num)
    have e : b.B (b.psi 4) (b.psi 4) = x * b.B (b.Vir (-4) (b.vac)) (b.psi 4) + y * b.B (b.Vir (-2) (b.Vir (-2) (b.vac))) (b.psi 4) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0, e1] at e
    rw [hx] at e0 e1
    simp only [map_add, map_smul, smul_eq_mul, b.B4_4,b.B4_22,b.B22_4,b.B22_22] at e0 e1
    push_cast at e0 e1 e
    linear_combination e + (3/431) * e0 + (11/36204) * e1
  simp only [h0, h2, h4] at hc
  norm_num at hc

theorem no_block_2_8 (b : Block 192 2 8) : False := by
  have hc := cross_2 (fun n => b.B (b.psi n) (b.psi n)) b.N b.N_deg (fun i hi => b.N_eq i (by omega)) b.N_one_sub b.N_rev
  have h0 : b.B (b.psi 0) (b.psi 0) = 1 := by rw [b.psi_zero, b.B_vac]
  have h2 : b.B (b.psi 2) (b.psi 2) = (1/24) := by
    obtain ⟨x, hx⟩ := b.mem2 (by norm_num)
    have e0 := b.w2 (by norm_num)
    have e : b.B (b.psi 2) (b.psi 2) = x * b.B (b.Vir (-2) (b.vac)) (b.psi 2) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0] at e
    rw [hx] at e0
    simp only [map_add, map_smul, smul_eq_mul, b.B2_2] at e0
    push_cast at e0 e
    linear_combination e + (1/48) * e0
  have h4 : b.B (b.psi 4) (b.psi 4) = (227/5892) := by
    obtain ⟨x, y, hx⟩ := b.mem4 (by norm_num)
    have e0 := b.w4 (by norm_num)
    have e1 := b.w22 (by norm_num)
    have e : b.B (b.psi 4) (b.psi 4) = x * b.B (b.Vir (-4) (b.vac)) (b.psi 4) + y * b.B (b.Vir (-2) (b.Vir (-2) (b.vac))) (b.psi 4) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0, e1] at e
    rw [hx] at e0 e1
    simp only [map_add, map_smul, smul_eq_mul, b.B4_4,b.B4_22,b.B22_4,b.B22_22] at e0 e1
    push_cast at e0 e1 e
    linear_combination e + (3/491) * e0 + (11/47136) * e1
  simp only [h0, h2, h4] at hc
  norm_num at hc

theorem no_block_3_6 (b : Block 144 3 6) : False := by
  have hc := cross_3 (fun n => b.B (b.psi n) (b.psi n)) b.N b.N_deg (fun i hi => b.N_eq i (by omega)) b.N_one_sub b.N_rev
  have h0 : b.B (b.psi 0) (b.psi 0) = 1 := by rw [b.psi_zero, b.B_vac]
  have h2 : b.B (b.psi 2) (b.psi 2) = (1/8) := by
    obtain ⟨x, hx⟩ := b.mem2 (by norm_num)
    have e0 := b.w2 (by norm_num)
    have e : b.B (b.psi 2) (b.psi 2) = x * b.B (b.Vir (-2) (b.vac)) (b.psi 2) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0] at e
    rw [hx] at e0
    simp only [map_add, map_smul, smul_eq_mul, b.B2_2] at e0
    push_cast at e0 e
    linear_combination e + (1/24) * e0
  have h4 : b.B (b.psi 4) (b.psi 4) = (719/5936) := by
    obtain ⟨x, y, hx⟩ := b.mem4 (by norm_num)
    have e0 := b.w4 (by norm_num)
    have e1 := b.w22 (by norm_num)
    have e : b.B (b.psi 4) (b.psi 4) = x * b.B (b.Vir (-4) (b.vac)) (b.psi 4) + y * b.B (b.Vir (-2) (b.Vir (-2) (b.vac))) (b.psi 4) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0, e1] at e
    rw [hx] at e0 e1
    simp only [map_add, map_smul, smul_eq_mul, b.B4_4,b.B4_22,b.B22_4,b.B22_22] at e0 e1
    push_cast at e0 e1 e
    linear_combination e + (71/5936) * e0 + (1/1113) * e1
  have h6 : b.B (b.psi 6) (b.psi 6) = (156541795/1374831024) := by
    obtain ⟨x, y, z, t, hx⟩ := b.mem6 (by norm_num)
    have e0 := b.w6 (by norm_num)
    have e1 := b.w42 (by norm_num)
    have e2 := b.w33 (by norm_num)
    have e3 := b.w222 (by norm_num)
    have e : b.B (b.psi 6) (b.psi 6) = x * b.B (b.Vir (-6) (b.vac)) (b.psi 6) + y * b.B (b.Vir (-4) (b.Vir (-2) (b.vac))) (b.psi 6) + z * b.B (b.Vir (-3) (b.Vir (-3) (b.vac))) (b.psi 6) + t * b.B (b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac)))) (b.psi 6) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0, e1, e2, e3] at e
    rw [hx] at e0 e1 e2 e3
    simp only [map_add, map_smul, smul_eq_mul, b.B6_6,b.B6_42,b.B6_33,b.B6_222,b.B42_6,b.B42_42,b.B42_33,b.B42_222,b.B33_6,b.B33_42,b.B33_33,b.B33_222,b.B222_6,b.B222_42,b.B222_33,b.B222_222] at e0 e1 e2 e3
    push_cast at e0 e1 e2 e3 e
    linear_combination e + (477377/85926939) * e0 + (88387/171853878) * e1 + (618901/2749662048) * e2 + (13763/1031123268) * e3
  simp only [h0, h2, h4, h6] at hc
  norm_num at hc

theorem no_block_3_7 (b : Block 168 3 7) : False := by
  have hc := cross_3 (fun n => b.B (b.psi n) (b.psi n)) b.N b.N_deg (fun i hi => b.N_eq i (by omega)) b.N_one_sub b.N_rev
  have h0 : b.B (b.psi 0) (b.psi 0) = 1 := by rw [b.psi_zero, b.B_vac]
  have h2 : b.B (b.psi 2) (b.psi 2) = (3/28) := by
    obtain ⟨x, hx⟩ := b.mem2 (by norm_num)
    have e0 := b.w2 (by norm_num)
    have e : b.B (b.psi 2) (b.psi 2) = x * b.B (b.Vir (-2) (b.vac)) (b.psi 2) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0] at e
    rw [hx] at e0
    simp only [map_add, map_smul, smul_eq_mul, b.B2_2] at e0
    push_cast at e0 e
    linear_combination e + (1/28) * e0
  have h4 : b.B (b.psi 4) (b.psi 4) = (2481/24136) := by
    obtain ⟨x, y, hx⟩ := b.mem4 (by norm_num)
    have e0 := b.w4 (by norm_num)
    have e1 := b.w22 (by norm_num)
    have e : b.B (b.psi 4) (b.psi 4) = x * b.B (b.Vir (-4) (b.vac)) (b.psi 4) + y * b.B (b.Vir (-2) (b.Vir (-2) (b.vac))) (b.psi 4) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0, e1] at e
    rw [hx] at e0 e1
    simp only [map_add, map_smul, smul_eq_mul, b.B4_4,b.B4_22,b.B22_4,b.B22_22] at e0 e1
    push_cast at e0 e1 e
    linear_combination e + (249/24136) * e0 + (2/3017) * e1
  have h6 : b.B (b.psi 6) (b.psi 6) = (47586377/502921832) := by
    obtain ⟨x, y, z, t, hx⟩ := b.mem6 (by norm_num)
    have e0 := b.w6 (by norm_num)
    have e1 := b.w42 (by norm_num)
    have e2 := b.w33 (by norm_num)
    have e3 := b.w222 (by norm_num)
    have e : b.B (b.psi 6) (b.psi 6) = x * b.B (b.Vir (-6) (b.vac)) (b.psi 6) + y * b.B (b.Vir (-4) (b.Vir (-2) (b.vac))) (b.psi 6) + z * b.B (b.Vir (-3) (b.Vir (-3) (b.vac))) (b.psi 6) + t * b.B (b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac)))) (b.psi 6) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0, e1, e2, e3] at e
    rw [hx] at e0 e1 e2 e3
    simp only [map_add, map_smul, smul_eq_mul, b.B6_6,b.B6_42,b.B6_33,b.B6_222,b.B42_6,b.B42_42,b.B42_33,b.B42_222,b.B33_6,b.B33_42,b.B33_33,b.B33_222,b.B222_6,b.B222_42,b.B222_33,b.B222_222] at e0 e1 e2 e3
    push_cast at e0 e1 e2 e3 e
    linear_combination e + (302408/62865229) * e0 + (24002/62865229) * e1 + (167087/1005843664) * e2 + (3211/377191374) * e3
  simp only [h0, h2, h4, h6] at hc
  norm_num at hc

theorem no_block_3_8 (b : Block 192 3 8) : False := by
  have hc := cross_3 (fun n => b.B (b.psi n) (b.psi n)) b.N b.N_deg (fun i hi => b.N_eq i (by omega)) b.N_one_sub b.N_rev
  have h0 : b.B (b.psi 0) (b.psi 0) = 1 := by rw [b.psi_zero, b.B_vac]
  have h2 : b.B (b.psi 2) (b.psi 2) = (3/32) := by
    obtain ⟨x, hx⟩ := b.mem2 (by norm_num)
    have e0 := b.w2 (by norm_num)
    have e : b.B (b.psi 2) (b.psi 2) = x * b.B (b.Vir (-2) (b.vac)) (b.psi 2) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0] at e
    rw [hx] at e0
    simp only [map_add, map_smul, smul_eq_mul, b.B2_2] at e0
    push_cast at e0 e
    linear_combination e + (1/32) * e0
  have h4 : b.B (b.psi 4) (b.psi 4) = (2805/31424) := by
    obtain ⟨x, y, hx⟩ := b.mem4 (by norm_num)
    have e0 := b.w4 (by norm_num)
    have e1 := b.w22 (by norm_num)
    have e : b.B (b.psi 4) (b.psi 4) = x * b.B (b.Vir (-4) (b.vac)) (b.psi 4) + y * b.B (b.Vir (-2) (b.Vir (-2) (b.vac))) (b.psi 4) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0, e1] at e
    rw [hx] at e0 e1
    simp only [map_add, map_smul, smul_eq_mul, b.B4_4,b.B4_22,b.B22_4,b.B22_22] at e0 e1
    push_cast at e0 e1 e
    linear_combination e + (285/31424) * e0 + (1/1964) * e1
  have h6 : b.B (b.psi 6) (b.psi 6) = (343415911/4248493376) := by
    obtain ⟨x, y, z, t, hx⟩ := b.mem6 (by norm_num)
    have e0 := b.w6 (by norm_num)
    have e1 := b.w42 (by norm_num)
    have e2 := b.w33 (by norm_num)
    have e3 := b.w222 (by norm_num)
    have e : b.B (b.psi 6) (b.psi 6) = x * b.B (b.Vir (-6) (b.vac)) (b.psi 6) + y * b.B (b.Vir (-4) (b.Vir (-2) (b.vac))) (b.psi 6) + z * b.B (b.Vir (-3) (b.Vir (-3) (b.vac))) (b.psi 6) + t * b.B (b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac)))) (b.psi 6) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0, e1, e2, e3] at e
    rw [hx] at e0 e1 e2 e3
    simp only [map_add, map_smul, smul_eq_mul, b.B6_6,b.B6_42,b.B6_33,b.B6_222,b.B42_6,b.B42_42,b.B42_33,b.B42_222,b.B33_6,b.B33_42,b.B33_33,b.B33_222,b.B222_6,b.B222_42,b.B222_33,b.B222_222] at e0 e1 e2 e3
    push_cast at e0 e1 e2 e3 e
    linear_combination e + (1126103/265530836) * e0 + (156457/531061672) * e1 + (1084369/8496986752) * e2 + (18347/3186370032) * e3
  simp only [h0, h2, h4, h6] at hc
  norm_num at hc

theorem no_block_4_7 (b : Block 168 4 7) : False := by
  have hc := cross_4 (fun n => b.B (b.psi n) (b.psi n)) b.N b.N_deg (fun i hi => b.N_eq i (by omega)) b.N_one_sub b.N_rev
  have h0 : b.B (b.psi 0) (b.psi 0) = 1 := by rw [b.psi_zero, b.B_vac]
  have h2 : b.B (b.psi 2) (b.psi 2) = (4/21) := by
    obtain ⟨x, hx⟩ := b.mem2 (by norm_num)
    have e0 := b.w2 (by norm_num)
    have e : b.B (b.psi 2) (b.psi 2) = x * b.B (b.Vir (-2) (b.vac)) (b.psi 2) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0] at e
    rw [hx] at e0
    simp only [map_add, map_smul, smul_eq_mul, b.B2_2] at e0
    push_cast at e0 e
    linear_combination e + (1/21) * e0
  have h4 : b.B (b.psi 4) (b.psi 4) = (576/3017) := by
    obtain ⟨x, y, hx⟩ := b.mem4 (by norm_num)
    have e0 := b.w4 (by norm_num)
    have e1 := b.w22 (by norm_num)
    have e : b.B (b.psi 4) (b.psi 4) = x * b.B (b.Vir (-4) (b.vac)) (b.psi 4) + y * b.B (b.Vir (-2) (b.Vir (-2) (b.vac))) (b.psi 4) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0, e1] at e
    rw [hx] at e0 e1
    simp only [map_add, map_smul, smul_eq_mul, b.B4_4,b.B4_22,b.B22_4,b.B22_22] at e0 e1
    push_cast at e0 e1 e
    linear_combination e + (41/3017) * e0 + (1/862) * e1
  have h6 : b.B (b.psi 6) (b.psi 6) = (181083172/942978435) := by
    obtain ⟨x, y, z, t, hx⟩ := b.mem6 (by norm_num)
    have e0 := b.w6 (by norm_num)
    have e1 := b.w42 (by norm_num)
    have e2 := b.w33 (by norm_num)
    have e3 := b.w222 (by norm_num)
    have e : b.B (b.psi 6) (b.psi 6) = x * b.B (b.Vir (-6) (b.vac)) (b.psi 6) + y * b.B (b.Vir (-4) (b.Vir (-2) (b.vac))) (b.psi 6) + z * b.B (b.Vir (-3) (b.Vir (-3) (b.vac))) (b.psi 6) + t * b.B (b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac)))) (b.psi 6) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0, e1, e2, e3] at e
    rw [hx] at e0 e1 e2 e3
    simp only [map_add, map_smul, smul_eq_mul, b.B6_6,b.B6_42,b.B6_33,b.B6_222,b.B42_6,b.B42_42,b.B42_33,b.B42_222,b.B33_6,b.B33_42,b.B33_33,b.B33_222,b.B222_6,b.B222_42,b.B222_33,b.B222_222] at e0 e1 e2 e3
    push_cast at e0 e1 e2 e3 e
    linear_combination e + (5930203/942978435) * e0 + (623069/942978435) * e1 + (273862/942978435) * e2 + (12109/628652290) * e3
  simp only [h0, h2, h4, h6] at hc
  norm_num at hc

theorem no_block_4_8 (b : Block 192 4 8) : False := by
  have hc := cross_4 (fun n => b.B (b.psi n) (b.psi n)) b.N b.N_deg (fun i hi => b.N_eq i (by omega)) b.N_one_sub b.N_rev
  have h0 : b.B (b.psi 0) (b.psi 0) = 1 := by rw [b.psi_zero, b.B_vac]
  have h2 : b.B (b.psi 2) (b.psi 2) = (1/6) := by
    obtain ⟨x, hx⟩ := b.mem2 (by norm_num)
    have e0 := b.w2 (by norm_num)
    have e : b.B (b.psi 2) (b.psi 2) = x * b.B (b.Vir (-2) (b.vac)) (b.psi 2) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0] at e
    rw [hx] at e0
    simp only [map_add, map_smul, smul_eq_mul, b.B2_2] at e0
    push_cast at e0 e
    linear_combination e + (1/24) * e0
  have h4 : b.B (b.psi 4) (b.psi 4) = (81/491) := by
    obtain ⟨x, y, hx⟩ := b.mem4 (by norm_num)
    have e0 := b.w4 (by norm_num)
    have e1 := b.w22 (by norm_num)
    have e : b.B (b.psi 4) (b.psi 4) = x * b.B (b.Vir (-4) (b.vac)) (b.psi 4) + y * b.B (b.Vir (-2) (b.Vir (-2) (b.vac))) (b.psi 4) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0, e1] at e
    rw [hx] at e0 e1
    simp only [map_add, map_smul, smul_eq_mul, b.B4_4,b.B4_22,b.B22_4,b.B22_22] at e0 e1
    push_cast at e0 e1 e
    linear_combination e + (47/3928) * e0 + (7/7856) * e1
  have h6 : b.B (b.psi 6) (b.psi 6) = (64488991/398296254) := by
    obtain ⟨x, y, z, t, hx⟩ := b.mem6 (by norm_num)
    have e0 := b.w6 (by norm_num)
    have e1 := b.w42 (by norm_num)
    have e2 := b.w33 (by norm_num)
    have e3 := b.w222 (by norm_num)
    have e : b.B (b.psi 6) (b.psi 6) = x * b.B (b.Vir (-6) (b.vac)) (b.psi 6) + y * b.B (b.Vir (-4) (b.Vir (-2) (b.vac))) (b.psi 6) + z * b.B (b.Vir (-3) (b.Vir (-3) (b.vac))) (b.psi 6) + t * b.B (b.Vir (-2) (b.Vir (-2) (b.Vir (-2) (b.vac)))) (b.psi 6) := by
      nth_rewrite 1 [hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [e0, e1, e2, e3] at e
    rw [hx] at e0 e1 e2 e3
    simp only [map_add, map_smul, smul_eq_mul, b.B6_6,b.B6_42,b.B6_33,b.B6_222,b.B42_6,b.B42_42,b.B42_33,b.B42_222,b.B33_6,b.B33_42,b.B33_33,b.B33_222,b.B222_6,b.B222_42,b.B222_33,b.B222_222] at e0 e1 e2 e3
    push_cast at e0 e1 e2 e3 e
    linear_combination e + (8856739/1593185016) * e0 + (203375/398296254) * e1 + (44432/199148127) * e2 + (13837/1062123344) * e3
  simp only [h0, h2, h4, h6] at hc
  norm_num at hc


/-! ## The theorem -/

/-- number of partitions of `n` into parts `i` with `2 ≤ i ≤ m` (sum over the multiplicity of `m`) -/
def parts : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | 1, n => if n = 0 then 1 else 0
  | m+2, n => ∑ i ∈ range (n / (m+2) + 1), parts (m+1) (n - i * (m+2))

/-- number of partitions of `n` into parts `≥ 2`: the dimension of the weight `n` part of the Virasoro
vacuum module at central charge `24k` -/
def vacDim (n : ℕ) : ℕ := parts n n

/-- Degrees of the irreducible characters of the Monster that are at most 3239272571639060 (the dimension of the
weight 9 space for k = 8), with their values on the class 2A. From the ATLAS. -/
def table : List (ℕ × ℤ) := [(1, 1), (196883, 4371), (21296876, 91884), (842609326, 1139374), (18538750076, 8507516), (19360062527, 9362495), (293553734298, 53981850), (3879214937598, 337044990), (36173193327999, 1354188159), (125510727015275, 3215883115), (190292345709543, 2814161895), (222879856734249, 3864186921), (1044868466775133, 9223504989), (1109944460516150, 9697078070), (2374124840062976, 22509162496)]

/-- The numerical part of the input: graded dimensions and traces with their modular properties, for an
automorphism `g` of order two of an extremal `V` with `c = 24k`. (For k = 1 the Moonshine module with `g` of
class 2B gives an example, see `numerical_one`.) -/
structure Numerical (k : ℕ) where
  /-- `dimV n` is the dimension of `V_(k+n)` -/
  dimV : ℤ → ℕ
  /-- the partition function is a polynomial in `j` (Zhu) -/
  a : ℕ →₀ ℚ
  part : ∀ n, (polyJ a).coeff n = dimV n
  dim_low : ∀ n < -(k:ℤ), dimV n = 0
  /-- extremality -/
  dim_vac : ∀ i ≤ k, dimV ((i:ℤ) - k) = vacDim i
  /-- `tr n` is the trace of `g` on `V_(k+n)`; `g` fixes the Virasoro descendants of the vacuum -/
  tr : ℤ → ℤ
  tr_low : ∀ n < -(k:ℤ), tr n = 0
  tr_vac : ∀ i ≤ k, tr ((i:ℤ) - k) = vacDim i
  /-- `tw m` is the dimension of the weight `k + m/2` space of the twisted module `V(g)` -/
  tw : ℤ → ℕ
  /-- modularity (Dong–Li–Mason; van Ekeren–Möller–Scheithauer for the constant 1): the trace function is
  a Laurent polynomial in `t` and its transform is the character of `V(g)`, or it has the character
  χ(e) = -1; then `s^(1/2)` times the character of `V(g)` is a series `w` in `s = q^(1/2)` -/
  modular : (∃ p : ℤ →₀ ℚ, (∀ n, (polyT p).coeff n = tr n) ∧ ∀ m, (polyT' p).coeff m = tw m) ∨
    ∃ (p : ℤ →₀ ℚ) (w : L), (∀ n, (polyT p * emb root).coeff n = tr n) ∧ (∀ n, ∃ m : ℕ, w.coeff n = (m:ℚ)) ∧
      (8:L) * w = polyT' p * emb root * emb (R 12)
  /-- injectivity of `L(-1)` on `V(g)` (Li) -/
  mono : ∀ m, tw m ≤ tw (m+2)

/-- What the proof takes from the literature, for an extremal `V` with `c = 24k` on which the Monster acts,
and `g` of class 2A. -/
structure Input (k : ℕ) extends Numerical k where
  /-- `V_(k+1)` is a representation of the Monster -/
  mult : ℕ → ℕ
  dim_one : (dimV 1 : ℤ) = ∑ i ∈ range table.length, (mult i : ℤ) * ((table.getD i (0,0)).1 : ℤ)
  tr_one : tr 1 = ∑ i ∈ range table.length, (mult i : ℤ) * (table.getD i (0,0)).2
  /-- the centraliser `2.B` of `g`, a perfect group; `z` is `g` as an element of it -/
  C : Type
  [grp : Group C]
  perfect : commutator C = ⊤
  z : C
  /-- the weight spaces of `V(g)` and the projective action of `2.B` on `V(g)` -/
  W : ℤ → Type
  [w1 : ∀ m, AddCommGroup (W m)]
  [w2 : ∀ m, Module ℂ (W m)]
  W_dim : ∀ m, Module.finrank ℂ (W m) = tw m
  phi : ∀ m, C → W m →ₗ[ℂ] W m
  coc : C → C → ℂ
  coc_ne : ∀ x y, coc x y ≠ 0
  phi_mul : ∀ m x y, phi m x ∘ₗ phi m y = coc x y • phi m (x * y)
  /-- `g` acts on `V(g)` as a constant times `e^(2πi L₀)` -/
  mu : ℂ
  mu_ne : mu ≠ 0
  phi_z : ∀ m, phi m z = (mu * (-1) ^ m) • LinearMap.id
  /-- projective representations of `2.B` of dimension less than 4371 are given by scalars (ATLAS) -/
  small : ∀ m, tw m < 4371 → ∀ x, ∃ b : ℂ, b ≠ 0 ∧ phi m x = b • LinearMap.id
  /-- crossing symmetry: if `h` is the lowest weight of `V(g)` and is an integer with `1 ≤ h < k`, then
  `V^g ⊕ W^(1,0)` is a vertex operator algebra and a lowest weight vector gives a `Block` -/
  crossing : ∀ h : ℕ, 1 ≤ h → h < k → 0 < tw (-(2 * ((k:ℤ) - h))) →
    (∀ m < -(2 * ((k:ℤ) - h)), tw m = 0) → Nonempty (Block (24 * k) h k)

attribute [instance] Input.grp Input.w1 Input.w2

/-- Step 2: half-integral and integral weight spaces of small dimension do not coexist. -/
theorem Input.odd_zero {k : ℕ} (I : Input k) (h0 : 0 < I.tw 0) (h0' : I.tw 0 < 4371) (m : ℤ)
    (hm : I.tw m < 4371) (hodd : Odd m) : I.tw m = 0 := by
  by_contra hne
  choose b0 hb0 e0 using I.small 0 h0'
  choose b hb e using I.small m hm
  have scal : ∀ (r : ℤ), 0 < I.tw r → ∀ x y : ℂ, x • (LinearMap.id : I.W r →ₗ[ℂ] I.W r) = y • LinearMap.id → x = y := by
    intro r hr x y hxy
    have : Nontrivial (I.W r) := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [I.W_dim]; exact hr)
    obtain ⟨v, hv⟩ := exists_ne (0 : I.W r)
    have := congrArg (fun f => f v) hxy
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at this
    exact smul_left_injective ℂ hv this
  have mul : ∀ (r : ℤ), 0 < I.tw r → ∀ d : I.C → ℂ, (∀ x, I.phi r x = d x • LinearMap.id) →
      ∀ x y, d x * d y = I.coc x y * d (x * y) := by
    intro r hr d hd x y
    apply scal r hr
    have := I.phi_mul r x y
    rw [hd, hd, hd, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.id_comp, smul_smul, smul_smul] at this
    rw [mul_comm (d x), this]
  have m0 := mul 0 h0 b0 e0
  have m1 := mul m (Nat.pos_of_ne_zero hne) b e
  let q : I.C →* ℂˣ := MonoidHom.mk' (fun x => Units.mk0 (b x / b0 x) (div_ne_zero (hb x) (hb0 x))) (by
    intro x y
    ext
    simp only [Units.val_mk0, Units.val_mul]
    have h1 := m0 x y
    have h2 := m1 x y
    have := I.coc_ne x y
    have := hb0 x; have := hb0 y; have := hb0 (x*y)
    rw [div_mul_div_comm, h1, h2, mul_div_mul_left _ _ (I.coc_ne x y)])
  have hq : q I.z = 1 := by
    have h1 : commutator I.C ≤ q.ker := Abelianization.commutator_subset_ker q
    rw [I.perfect] at h1
    exact h1 (Subgroup.mem_top _)
  have hz : b I.z = b0 I.z := by
    have := congrArg Units.val hq
    simp only [q, MonoidHom.mk'_apply, Units.val_mk0, Units.val_one] at this
    rwa [div_eq_one_iff_eq (hb0 _)] at this
  have z0 := scal 0 h0 _ _ ((I.phi_z 0).symm.trans (e0 I.z))
  have z1 := scal m (Nat.pos_of_ne_zero hne) _ _ ((I.phi_z m).symm.trans (e I.z))
  rw [zpow_zero, mul_one] at z0
  rw [hodd.neg_one_zpow, hz, ← z0] at z1
  have : I.mu = 0 := by linear_combination (-1/2) * z1
  exact I.mu_ne this

theorem E_ge (J : ℕ) (hJ : J ≠ 0) : 24 ≤ coeff J E := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ
  rw [Nat.succ_eq_add_one, E_succ]; have := S_one_pos (n+1) (by omega); omega
theorem E_nonneg (J : ℕ) : 0 ≤ coeff J E := by
  by_cases h : J = 0
  · rw [h, E_0]; norm_num
  · have := E_ge J h; omega
theorem U_nonneg (J : ℕ) : 0 ≤ coeff J (th u) := by
  cases J with
  | zero => rw [U_0]
  | succ n => rw [thu]; have := P_nonneg 24 n; positivity

theorem exists_bound (w : L) : ∃ M : ℕ, 17 ≤ M ∧ ∀ n < -(M:ℤ), w.coeff n = 0 :=
  ⟨(-w.order).toNat + 17, by omega, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

theorem vd_0 : vacDim 0 = 1 := by decide +kernel
theorem vd_1 : vacDim 1 = 0 := by decide +kernel
theorem vd_2 : vacDim 2 = 1 := by decide +kernel
theorem vd_3 : vacDim 3 = 1 := by decide +kernel
theorem vd_4 : vacDim 4 = 2 := by decide +kernel
theorem vd_5 : vacDim 5 = 2 := by decide +kernel
theorem vd_6 : vacDim 6 = 4 := by decide +kernel
theorem vd_7 : vacDim 7 = 4 := by decide +kernel
theorem vd_8 : vacDim 8 = 7 := by decide +kernel
theorem vd_9 : vacDim 9 = 8 := by decide +kernel

/-- The consequences of modularity in terms of integers. -/
theorem Input.formulas {k : ℕ} (I : Input k)
    (han : ¬ ∃ m : ℤ, ∑ j ∈ range (k+1), (vacDim (k-j) : ℤ) * coeff j (rootInv * E) = 8 * m) :
    ∃ M : ℕ, 17 ≤ M ∧ (∀ J : ℕ, M < J → I.tw (-J) = 0) ∧
    ∑ J ∈ range (M+1), (I.tw (-J) : ℤ) * coeff J E = ∑ j ∈ range (k+1), (vacDim (k-j) : ℤ) * coeff j E ∧
    I.tr 1 + ∑ j ∈ range (k+1), (vacDim (k-j) : ℤ) * coeff (j+1) (R 24 * E)
      = 4096 * ∑ J ∈ range (M+1), (I.tw (-J) : ℤ) * coeff J (th u) := by
  have tv : ∀ j ∈ range (k+1), I.tr (-(j:ℤ)) = vacDim (k-j) := fun j hj => by
    have := Finset.mem_range.1 hj
    rw [← I.tr_vac (k-j) (by omega)]; congr 1; push_cast [show j ≤ k by omega]; ring
  rcases I.modular with ⟨p, h1, h2⟩ | ⟨p, w, h1, h2, h3⟩
  · obtain ⟨M, hM17, hM⟩ := exists_bound (polyT' p)
    have hZ : ∀ n < -(k:ℤ), (polyT p).coeff n = 0 := fun n hn => by rw [h1, I.tr_low n hn]; simp
    refine ⟨M, hM17, fun J hJ => ?_, ?_, ?_⟩
    · have := hM (-J) (by omega)
      rw [h2] at this; exact_mod_cast this
    · have := formula_n p k M hZ hM
      simp only [h1, h2] at this
      have h4 : ∑ J ∈ range (M+1), (I.tw (-J) : ℤ) * coeff J E = ∑ j ∈ range (k+1), I.tr (-j) * coeff j E := by
        exact_mod_cast this
      rw [h4]; exact Finset.sum_congr rfl fun j hj => by rw [tv j hj]
    · have := formula_f p k M hZ hM
      simp only [h1, h2] at this
      have h4 : ∑ j ∈ range (k+2), I.tr (1-j) * coeff j (R 24 * E)
          = 4096 * ∑ J ∈ range (M+1), (I.tw (-J) : ℤ) * coeff J (th u) := by exact_mod_cast this
      have h5 : ∑ j ∈ range (k+1), I.tr (1-((j+1:ℕ):ℤ)) * coeff (j+1) (R 24 * E)
          = ∑ j ∈ range (k+1), (vacDim (k-j) : ℤ) * coeff (j+1) (R 24 * E) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← tv j hj, show 1 - ((j+1:ℕ):ℤ) = -(j:ℤ) by push_cast; ring]
      have h6 : coeff 0 (R 24 * E) = 1 := by rw [RE, r_0]; simp
      have h7 := Finset.sum_range_succ' (fun j : ℕ => I.tr (1-(j:ℤ)) * coeff j (R 24 * E)) (k+1)
      rw [h5, h6, Nat.cast_zero, sub_zero, mul_one] at h7
      rw [← h4, h7]; ring
  · exfalso
    apply han
    obtain ⟨m, hm⟩ := anomalous p k (fun n hn => by rw [h1, I.tr_low n hn]; simp) w
      (fun n => by obtain ⟨m, hm⟩ := h2 n; exact ⟨m, by rw [hm]; simp⟩) h3
    refine ⟨m, ?_⟩
    simp only [h1] at hm
    have h4 : ∑ j ∈ range (k+1), I.tr (-j) * coeff j (rootInv * E) = 8 * m := by exact_mod_cast hm
    rw [← h4]; exact Finset.sum_congr rfl fun j hj => by rw [tv j hj]

theorem Input.dim_formula {k : ℕ} (I : Input k) :
    (I.dimV 1 : ℤ) = ∑ j ∈ range (k+1), (vacDim (k-j) : ℤ) * (j * coeff (j+1) Nj) := by
  have h := formula_D I.a k (fun n hn => by rw [I.part, I.dim_low n hn]; simp)
  simp only [I.part] at h
  have h4 : ∑ i ∈ range (k+2), (I.dimV (1-i) : ℤ) * (((i:ℤ) - 1) * coeff i Nj) = 0 := by exact_mod_cast h
  rw [Finset.sum_range_succ', nj_0] at h4
  simp only [Nat.cast_zero, sub_zero, zero_sub, mul_one, mul_neg] at h4
  have : ∑ j ∈ range (k+1), (I.dimV (1-((j+1 : ℕ):ℤ)) : ℤ) * ((((j+1:ℕ):ℤ) - 1) * coeff (j+1) Nj)
      = ∑ j ∈ range (k+1), (vacDim (k-j) : ℤ) * (j * coeff (j+1) Nj) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [← I.dim_vac (k-j) (by omega)]
    have e : 1 - ((j+1 : ℕ):ℤ) = ((k-j : ℕ):ℤ) - k := by push_cast [show j ≤ k by omega]; ring
    rw [e]; push_cast; ring
  linarith

/-- downward vanishing -/
theorem Input.zero_from {k : ℕ} (I : Input k) (r : ℕ) (h : I.tw (-(r:ℤ)) = 0) (i : ℕ) :
    I.tw (-((r + 2 * i : ℕ):ℤ)) = 0 := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have := I.mono (-((r + 2 * (i+1) : ℕ):ℤ))
    rw [show -((r + 2 * (i+1) : ℕ):ℤ) + 2 = -((r + 2 * i : ℕ):ℤ) by push_cast; ring, ih] at this
    omega

/-- Step 4: the lowest weight is not `h` if there is no `Block`. -/
theorem Input.step {k : ℕ} (I : Input k) (hodd : ∀ J : ℕ, Odd J → I.tw (-(J:ℤ)) = 0) (h : ℕ) (h1 : 1 ≤ h)
    (h2 : h < k) (hz : I.tw (-((2 * (k - h) + 2 : ℕ):ℤ)) = 0) (nb : Block (24 * k) h k → False) :
    I.tw (-((2 * (k - h) : ℕ):ℤ)) = 0 := by
  by_contra hne
  have e : -(2 * ((k:ℤ) - h)) = -((2 * (k - h) : ℕ):ℤ) := by push_cast [h2.le]; ring
  obtain ⟨b⟩ := I.crossing h h1 h2 (by rw [e]; omega) (fun m hm => by
    rw [e] at hm
    obtain ⟨J, rfl⟩ : ∃ J : ℕ, m = -(J:ℤ) := ⟨m.natAbs, by omega⟩
    rcases Nat.even_or_odd J with hJ | hJ
    · obtain ⟨i, hi⟩ := hJ
      have := I.zero_from _ hz (i - (k-h) - 1)
      rwa [show 2 * (k - h) + 2 + 2 * (i - (k-h) - 1) = J by omega] at this
    · exact hodd J hJ)
  exact nb b

set_option maxHeartbeats 1000000 in
theorem no_monster_2 (I : Input 2) : False := by
  obtain ⟨M, hM, hM0, F1, F2⟩ := I.formulas (by
    rintro ⟨m, hm⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2, vE_0,vE_1,vE_2] at hm
    norm_num at hm; omega)
  have hD := I.dim_formula
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2, nj_0,nj_1,nj_2,nj_3] at hD
  have hr : ∑ j ∈ range (2+1), (vacDim (2-j) : ℤ) * coeff j E = 25 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2, E_0,E_1,E_2]; norm_num
  have hK : ∑ j ∈ range (2+1), (vacDim (2-j) : ℤ) * coeff (j+1) (R 24 * E) = 4096 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2, RE, r_0,r_1,r_2,r_3]; norm_num
  rw [hr] at F1
  rw [hK] at F2
  have hD : (I.dimV 1 : ℤ) = 42987520 := by rw [hD]; norm_num
  have T1 := I.dim_one
  have T2 := I.tr_one
  simp only [table, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, List.getD_cons_zero, List.getD_cons_succ] at T1 T2
  push_cast at T1 T2
  rw [hD] at T1
  have m0 : (0:ℤ) ≤ I.mult 0 := Int.natCast_nonneg _; have m1 : (0:ℤ) ≤ I.mult 1 := Int.natCast_nonneg _; have m2 : (0:ℤ) ≤ I.mult 2 := Int.natCast_nonneg _; have m3 : (0:ℤ) ≤ I.mult 3 := Int.natCast_nonneg _; have m4 : (0:ℤ) ≤ I.mult 4 := Int.natCast_nonneg _; have m5 : (0:ℤ) ≤ I.mult 5 := Int.natCast_nonneg _; have m6 : (0:ℤ) ≤ I.mult 6 := Int.natCast_nonneg _; have m7 : (0:ℤ) ≤ I.mult 7 := Int.natCast_nonneg _; have m8 : (0:ℤ) ≤ I.mult 8 := Int.natCast_nonneg _; have m9 : (0:ℤ) ≤ I.mult 9 := Int.natCast_nonneg _; have m10 : (0:ℤ) ≤ I.mult 10 := Int.natCast_nonneg _; have m11 : (0:ℤ) ≤ I.mult 11 := Int.natCast_nonneg _; have m12 : (0:ℤ) ≤ I.mult 12 := Int.natCast_nonneg _; have m13 : (0:ℤ) ≤ I.mult 13 := Int.natCast_nonneg _; have m14 : (0:ℤ) ≤ I.mult 14 := Int.natCast_nonneg _
  have u3 : (I.mult 3 : ℤ) < 1 := by linarith
  have u4 : (I.mult 4 : ℤ) < 1 := by linarith
  have u5 : (I.mult 5 : ℤ) < 1 := by linarith
  have u6 : (I.mult 6 : ℤ) < 1 := by linarith
  have u7 : (I.mult 7 : ℤ) < 1 := by linarith
  have u8 : (I.mult 8 : ℤ) < 1 := by linarith
  have u9 : (I.mult 9 : ℤ) < 1 := by linarith
  have u10 : (I.mult 10 : ℤ) < 1 := by linarith
  have u11 : (I.mult 11 : ℤ) < 1 := by linarith
  have u12 : (I.mult 12 : ℤ) < 1 := by linarith
  have u13 : (I.mult 13 : ℤ) < 1 := by linarith
  have u14 : (I.mult 14 : ℤ) < 1 := by linarith
  have u3' : (I.mult 3 : ℤ) ≤ 0 := by omega
  have u4' : (I.mult 4 : ℤ) ≤ 0 := by omega
  have u5' : (I.mult 5 : ℤ) ≤ 0 := by omega
  have u6' : (I.mult 6 : ℤ) ≤ 0 := by omega
  have u7' : (I.mult 7 : ℤ) ≤ 0 := by omega
  have u8' : (I.mult 8 : ℤ) ≤ 0 := by omega
  have u9' : (I.mult 9 : ℤ) ≤ 0 := by omega
  have u10' : (I.mult 10 : ℤ) ≤ 0 := by omega
  have u11' : (I.mult 11 : ℤ) ≤ 0 := by omega
  have u12' : (I.mult 12 : ℤ) ≤ 0 := by omega
  have u13' : (I.mult 13 : ℤ) ≤ 0 := by omega
  have u14' : (I.mult 14 : ℤ) ≤ 0 := by omega
  -- bounds for the trace from the character table
  have low : 3949865287680 ≤ 21296876 * I.tr 1 := by linarith
  have up : I.tr 1 ≤ 42987520 := by linarith
  clear T1 T2 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 u3 u3' u4 u4' u5 u5' u6 u6' u7 u7' u8 u8' u9 u9' u10 u10' u11 u11' u12 u12' u13 u13' u14 u14'
  -- each count is at most 1
  have hle : ∀ J : ℕ, J ≠ 0 → 24 * (I.tw (-(J:ℤ)) : ℤ) ≤ 25 := by
    intro J hJ
    by_cases hJM : M < J
    · rw [hM0 J hJM]; norm_num
    have h1 := Finset.single_le_sum (f := fun J : ℕ => (I.tw (-(J:ℤ)) : ℤ) * coeff J E)
      (fun i _ => mul_nonneg (Int.natCast_nonneg _) (E_nonneg i)) (Finset.mem_range.2 (by omega : J < M+1))
    rw [F1] at h1
    have := E_ge J hJ
    nlinarith [Int.natCast_nonneg (I.tw (-(J:ℤ)))]
  have h0 : (I.tw 0 : ℤ) ≤ 25 ∧ ∃ q : ℤ, (I.tw 0 : ℤ) + 24 * q = 25 := by
    have F1' := F1
    rw [Finset.sum_range_succ'] at F1'
    simp only [E_0, mul_one, Nat.cast_zero, neg_zero] at F1'
    have e : ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * coeff (J+1) E
        = 24 * ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ => by rw [E_succ]; ring
    rw [e] at F1'
    have : 0 ≤ ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1) :=
      Finset.sum_nonneg fun J _ => mul_nonneg (Int.natCast_nonneg _) (by have := S_one_pos (J+1) (by omega); omega)
    exact ⟨by linarith, ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1), by linarith⟩
  obtain ⟨h0a, q, h0b⟩ := h0
  have hodd : ∀ J : ℕ, Odd J → I.tw (-(J:ℤ)) = 0 := by
    intro J hJ
    have hJ0 : J ≠ 0 := by rintro rfl; simp at hJ
    have := hle J hJ0
    exact I.odd_zero (by omega) (by omega) _ (by omega) (by
      obtain ⟨i, rfl⟩ := hJ; exact ⟨-i-1, by push_cast; ring⟩)
  have G1 : ∑ J ∈ range 5, (I.tw (-(J:ℤ)) : ℤ) * coeff J E ≤ 25 := by
    rw [← F1]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ => mul_nonneg (Int.natCast_nonneg _) (E_nonneg i)
  have G2 : ∑ J ∈ range 5, (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) ≤ ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ => mul_nonneg (Int.natCast_nonneg _) (U_nonneg i)
  obtain ⟨sg, hsg⟩ : ∃ s, s = ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) := ⟨_, rfl⟩
  have F3 := F2
  rw [← hsg] at G2 F3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, E_0,E_1,E_2,E_3,E_4] at G1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, U_0,U_1,U_2,U_3,U_4] at G2
  push_cast at G1 G2
  have z1 := hodd 1 (by decide)
  have z3 := hodd 3 (by decide)
  have q4 : I.tw (-4) ≤ I.tw (-2) := by simpa using I.mono (-4)
  push_cast at z1 z3
  simp only [z1,z3] at G1 G2
  push_cast at G1 G2
  have p4 : I.tw (-((4 : ℕ):ℤ)) = 0 := by
    push_cast
    by_contra hne
    have w4 : (1:ℤ) ≤ I.tw (-4) := by omega
    have w2 : (1:ℤ) ≤ I.tw (-2) := by have := q4; omega
    have w0 : (0:ℤ) ≤ I.tw 0 := Int.natCast_nonneg _
    linarith
  have p2 : I.tw (-((2 : ℕ):ℤ)) = 0 := I.step hodd 1 (by norm_num) (by norm_num) p4 (fun b => no_block_1_2 (by norm_num at b; exact b))
  have van : ∀ J : ℕ, 0 < J → I.tw (-(J:ℤ)) = 0 := by
    intro J hJ
    rcases Nat.even_or_odd J with ⟨i, hi⟩ | hJ'
    · have := I.zero_from _ p2 (i - 1)
      rwa [show 2 + 2 * (i - 1) = J by omega] at this
    · exact hodd J hJ'
  have cut : ∀ g : ℕ → ℤ, ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * g J = ∑ J ∈ range 1, (I.tw (-(J:ℤ)) : ℤ) * g J := by
    intro g
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun J _ hJ => ?_).symm
    rw [van J (by rw [Finset.mem_range] at hJ; omega)]; simp
  rw [cut] at F1 F2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, E_0] at F1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, U_0] at F2
  push_cast at F1 F2
  have w0 : (0:ℤ) ≤ I.tw 0 := Int.natCast_nonneg _
  linarith

set_option maxHeartbeats 1000000 in
theorem no_monster_3 (I : Input 3) : False := by
  obtain ⟨M, hM, hM0, F1, F2⟩ := I.formulas (by
    rintro ⟨m, hm⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3, vE_0,vE_1,vE_2,vE_3] at hm
    norm_num at hm; omega)
  have hD := I.dim_formula
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3, nj_0,nj_1,nj_2,nj_3,nj_4] at hD
  have hr : ∑ j ∈ range (3+1), (vacDim (3-j) : ℤ) * coeff j E = 121 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3, E_0,E_1,E_2,E_3]; norm_num
  have hK : ∑ j ∈ range (3+1), (vacDim (3-j) : ℤ) * coeff (j+1) (R 24 * E) = -33882 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3, RE, r_0,r_1,r_2,r_3,r_4]; norm_num
  rw [hr] at F1
  rw [hK] at F2
  have hD : (I.dimV 1 : ℤ) = 2593096794 := by rw [hD]; norm_num
  have T1 := I.dim_one
  have T2 := I.tr_one
  simp only [table, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, List.getD_cons_zero, List.getD_cons_succ] at T1 T2
  push_cast at T1 T2
  rw [hD] at T1
  have m0 : (0:ℤ) ≤ I.mult 0 := Int.natCast_nonneg _; have m1 : (0:ℤ) ≤ I.mult 1 := Int.natCast_nonneg _; have m2 : (0:ℤ) ≤ I.mult 2 := Int.natCast_nonneg _; have m3 : (0:ℤ) ≤ I.mult 3 := Int.natCast_nonneg _; have m4 : (0:ℤ) ≤ I.mult 4 := Int.natCast_nonneg _; have m5 : (0:ℤ) ≤ I.mult 5 := Int.natCast_nonneg _; have m6 : (0:ℤ) ≤ I.mult 6 := Int.natCast_nonneg _; have m7 : (0:ℤ) ≤ I.mult 7 := Int.natCast_nonneg _; have m8 : (0:ℤ) ≤ I.mult 8 := Int.natCast_nonneg _; have m9 : (0:ℤ) ≤ I.mult 9 := Int.natCast_nonneg _; have m10 : (0:ℤ) ≤ I.mult 10 := Int.natCast_nonneg _; have m11 : (0:ℤ) ≤ I.mult 11 := Int.natCast_nonneg _; have m12 : (0:ℤ) ≤ I.mult 12 := Int.natCast_nonneg _; have m13 : (0:ℤ) ≤ I.mult 13 := Int.natCast_nonneg _; have m14 : (0:ℤ) ≤ I.mult 14 := Int.natCast_nonneg _
  have u4 : (I.mult 4 : ℤ) < 1 := by linarith
  have u5 : (I.mult 5 : ℤ) < 1 := by linarith
  have u6 : (I.mult 6 : ℤ) < 1 := by linarith
  have u7 : (I.mult 7 : ℤ) < 1 := by linarith
  have u8 : (I.mult 8 : ℤ) < 1 := by linarith
  have u9 : (I.mult 9 : ℤ) < 1 := by linarith
  have u10 : (I.mult 10 : ℤ) < 1 := by linarith
  have u11 : (I.mult 11 : ℤ) < 1 := by linarith
  have u12 : (I.mult 12 : ℤ) < 1 := by linarith
  have u13 : (I.mult 13 : ℤ) < 1 := by linarith
  have u14 : (I.mult 14 : ℤ) < 1 := by linarith
  have u4' : (I.mult 4 : ℤ) ≤ 0 := by omega
  have u5' : (I.mult 5 : ℤ) ≤ 0 := by omega
  have u6' : (I.mult 6 : ℤ) ≤ 0 := by omega
  have u7' : (I.mult 7 : ℤ) ≤ 0 := by omega
  have u8' : (I.mult 8 : ℤ) ≤ 0 := by omega
  have u9' : (I.mult 9 : ℤ) ≤ 0 := by omega
  have u10' : (I.mult 10 : ℤ) ≤ 0 := by omega
  have u11' : (I.mult 11 : ℤ) ≤ 0 := by omega
  have u12' : (I.mult 12 : ℤ) ≤ 0 := by omega
  have u13' : (I.mult 13 : ℤ) ≤ 0 := by omega
  have u14' : (I.mult 14 : ℤ) ≤ 0 := by omega
  -- bounds for the trace from the character table
  have low : 2954507066566956 ≤ 842609326 * I.tr 1 := by linarith
  have up : I.tr 1 ≤ 2593096794 := by linarith
  clear T1 T2 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 u4 u4' u5 u5' u6 u6' u7 u7' u8 u8' u9 u9' u10 u10' u11 u11' u12 u12' u13 u13' u14 u14'
  -- each count is at most 5
  have hle : ∀ J : ℕ, J ≠ 0 → 24 * (I.tw (-(J:ℤ)) : ℤ) ≤ 121 := by
    intro J hJ
    by_cases hJM : M < J
    · rw [hM0 J hJM]; norm_num
    have h1 := Finset.single_le_sum (f := fun J : ℕ => (I.tw (-(J:ℤ)) : ℤ) * coeff J E)
      (fun i _ => mul_nonneg (Int.natCast_nonneg _) (E_nonneg i)) (Finset.mem_range.2 (by omega : J < M+1))
    rw [F1] at h1
    have := E_ge J hJ
    nlinarith [Int.natCast_nonneg (I.tw (-(J:ℤ)))]
  have h0 : (I.tw 0 : ℤ) ≤ 121 ∧ ∃ q : ℤ, (I.tw 0 : ℤ) + 24 * q = 121 := by
    have F1' := F1
    rw [Finset.sum_range_succ'] at F1'
    simp only [E_0, mul_one, Nat.cast_zero, neg_zero] at F1'
    have e : ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * coeff (J+1) E
        = 24 * ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ => by rw [E_succ]; ring
    rw [e] at F1'
    have : 0 ≤ ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1) :=
      Finset.sum_nonneg fun J _ => mul_nonneg (Int.natCast_nonneg _) (by have := S_one_pos (J+1) (by omega); omega)
    exact ⟨by linarith, ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1), by linarith⟩
  obtain ⟨h0a, q, h0b⟩ := h0
  have hodd : ∀ J : ℕ, Odd J → I.tw (-(J:ℤ)) = 0 := by
    intro J hJ
    have hJ0 : J ≠ 0 := by rintro rfl; simp at hJ
    have := hle J hJ0
    exact I.odd_zero (by omega) (by omega) _ (by omega) (by
      obtain ⟨i, rfl⟩ := hJ; exact ⟨-i-1, by push_cast; ring⟩)
  have G1 : ∑ J ∈ range 7, (I.tw (-(J:ℤ)) : ℤ) * coeff J E ≤ 121 := by
    rw [← F1]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ => mul_nonneg (Int.natCast_nonneg _) (E_nonneg i)
  have G2 : ∑ J ∈ range 7, (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) ≤ ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ => mul_nonneg (Int.natCast_nonneg _) (U_nonneg i)
  obtain ⟨sg, hsg⟩ : ∃ s, s = ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) := ⟨_, rfl⟩
  have F3 := F2
  rw [← hsg] at G2 F3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, E_0,E_1,E_2,E_3,E_4,E_5,E_6] at G1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, U_0,U_1,U_2,U_3,U_4,U_5,U_6] at G2
  push_cast at G1 G2
  have z1 := hodd 1 (by decide)
  have z3 := hodd 3 (by decide)
  have z5 := hodd 5 (by decide)
  have q4 : I.tw (-4) ≤ I.tw (-2) := by simpa using I.mono (-4)
  have q6 : I.tw (-6) ≤ I.tw (-4) := by simpa using I.mono (-6)
  push_cast at z1 z3 z5
  simp only [z1,z3,z5] at G1 G2
  push_cast at G1 G2
  have p6 : I.tw (-((6 : ℕ):ℤ)) = 0 := by
    push_cast
    by_contra hne
    have w6 : (1:ℤ) ≤ I.tw (-6) := by omega
    have w4 : (1:ℤ) ≤ I.tw (-4) := by have := q6; omega
    have w2 : (1:ℤ) ≤ I.tw (-2) := by have := q4; omega
    have w0 : (0:ℤ) ≤ I.tw 0 := Int.natCast_nonneg _
    linarith
  have p4 : I.tw (-((4 : ℕ):ℤ)) = 0 := I.step hodd 1 (by norm_num) (by norm_num) p6 (fun b => no_block_1_3 (by norm_num at b; exact b))
  have van : ∀ J : ℕ, 2 < J → I.tw (-(J:ℤ)) = 0 := by
    intro J hJ
    rcases Nat.even_or_odd J with ⟨i, hi⟩ | hJ'
    · have := I.zero_from _ p4 (i - 2)
      rwa [show 4 + 2 * (i - 2) = J by omega] at this
    · exact hodd J hJ'
  have cut : ∀ g : ℕ → ℤ, ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * g J = ∑ J ∈ range 3, (I.tw (-(J:ℤ)) : ℤ) * g J := by
    intro g
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun J _ hJ => ?_).symm
    rw [van J (by rw [Finset.mem_range] at hJ; omega)]; simp
  rw [cut] at F1 F2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, E_0,E_1,E_2] at F1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, U_0,U_1,U_2] at F2
  push_cast at F1 F2
  simp only [z1] at F1 F2
  push_cast at F1 F2
  have w0 : (0:ℤ) ≤ I.tw 0 := Int.natCast_nonneg _
  have w2 : (0:ℤ) ≤ I.tw (-2) := Int.natCast_nonneg _
  linarith

set_option maxHeartbeats 1000000 in
theorem no_monster_4 (I : Input 4) : False := by
  obtain ⟨M, hM, hM0, F1, F2⟩ := I.formulas (by
    rintro ⟨m, hm⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4, vE_0,vE_1,vE_2,vE_3,vE_4] at hm
    norm_num at hm; omega)
  have hD := I.dim_formula
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4, nj_0,nj_1,nj_2,nj_3,nj_4,nj_5] at hD
  have hr : ∑ j ∈ range (4+1), (vacDim (4-j) : ℤ) * coeff j E = 74 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4, E_0,E_1,E_2,E_3,E_4]; norm_num
  have hK : ∑ j ∈ range (4+1), (vacDim (4-j) : ℤ) * coeff (j+1) (R 24 * E) = 200428 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4, RE, r_0,r_1,r_2,r_3,r_4,r_5]; norm_num
  rw [hr] at F1
  rw [hK] at F2
  have hD : (I.dimV 1 : ℤ) = 81026609428 := by rw [hD]; norm_num
  have T1 := I.dim_one
  have T2 := I.tr_one
  simp only [table, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, List.getD_cons_zero, List.getD_cons_succ] at T1 T2
  push_cast at T1 T2
  rw [hD] at T1
  have m0 : (0:ℤ) ≤ I.mult 0 := Int.natCast_nonneg _; have m1 : (0:ℤ) ≤ I.mult 1 := Int.natCast_nonneg _; have m2 : (0:ℤ) ≤ I.mult 2 := Int.natCast_nonneg _; have m3 : (0:ℤ) ≤ I.mult 3 := Int.natCast_nonneg _; have m4 : (0:ℤ) ≤ I.mult 4 := Int.natCast_nonneg _; have m5 : (0:ℤ) ≤ I.mult 5 := Int.natCast_nonneg _; have m6 : (0:ℤ) ≤ I.mult 6 := Int.natCast_nonneg _; have m7 : (0:ℤ) ≤ I.mult 7 := Int.natCast_nonneg _; have m8 : (0:ℤ) ≤ I.mult 8 := Int.natCast_nonneg _; have m9 : (0:ℤ) ≤ I.mult 9 := Int.natCast_nonneg _; have m10 : (0:ℤ) ≤ I.mult 10 := Int.natCast_nonneg _; have m11 : (0:ℤ) ≤ I.mult 11 := Int.natCast_nonneg _; have m12 : (0:ℤ) ≤ I.mult 12 := Int.natCast_nonneg _; have m13 : (0:ℤ) ≤ I.mult 13 := Int.natCast_nonneg _; have m14 : (0:ℤ) ≤ I.mult 14 := Int.natCast_nonneg _
  have u6 : (I.mult 6 : ℤ) < 1 := by linarith
  have u7 : (I.mult 7 : ℤ) < 1 := by linarith
  have u8 : (I.mult 8 : ℤ) < 1 := by linarith
  have u9 : (I.mult 9 : ℤ) < 1 := by linarith
  have u10 : (I.mult 10 : ℤ) < 1 := by linarith
  have u11 : (I.mult 11 : ℤ) < 1 := by linarith
  have u12 : (I.mult 12 : ℤ) < 1 := by linarith
  have u13 : (I.mult 13 : ℤ) < 1 := by linarith
  have u14 : (I.mult 14 : ℤ) < 1 := by linarith
  have u6' : (I.mult 6 : ℤ) ≤ 0 := by omega
  have u7' : (I.mult 7 : ℤ) ≤ 0 := by omega
  have u8' : (I.mult 8 : ℤ) ≤ 0 := by omega
  have u9' : (I.mult 9 : ℤ) ≤ 0 := by omega
  have u10' : (I.mult 10 : ℤ) ≤ 0 := by omega
  have u11' : (I.mult 11 : ℤ) ≤ 0 := by omega
  have u12' : (I.mult 12 : ℤ) ≤ 0 := by omega
  have u13' : (I.mult 13 : ℤ) ≤ 0 := by omega
  have u14' : (I.mult 14 : ℤ) ≤ 0 := by omega
  -- bounds for the trace from the character table
  have low : 689335176134460848 ≤ 18538750076 * I.tr 1 := by linarith
  have up : I.tr 1 ≤ 81026609428 := by linarith
  clear T1 T2 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 u6 u6' u7 u7' u8 u8' u9 u9' u10 u10' u11 u11' u12 u12' u13 u13' u14 u14'
  -- each count is at most 3
  have hle : ∀ J : ℕ, J ≠ 0 → 24 * (I.tw (-(J:ℤ)) : ℤ) ≤ 74 := by
    intro J hJ
    by_cases hJM : M < J
    · rw [hM0 J hJM]; norm_num
    have h1 := Finset.single_le_sum (f := fun J : ℕ => (I.tw (-(J:ℤ)) : ℤ) * coeff J E)
      (fun i _ => mul_nonneg (Int.natCast_nonneg _) (E_nonneg i)) (Finset.mem_range.2 (by omega : J < M+1))
    rw [F1] at h1
    have := E_ge J hJ
    nlinarith [Int.natCast_nonneg (I.tw (-(J:ℤ)))]
  have h0 : (I.tw 0 : ℤ) ≤ 74 ∧ ∃ q : ℤ, (I.tw 0 : ℤ) + 24 * q = 74 := by
    have F1' := F1
    rw [Finset.sum_range_succ'] at F1'
    simp only [E_0, mul_one, Nat.cast_zero, neg_zero] at F1'
    have e : ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * coeff (J+1) E
        = 24 * ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ => by rw [E_succ]; ring
    rw [e] at F1'
    have : 0 ≤ ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1) :=
      Finset.sum_nonneg fun J _ => mul_nonneg (Int.natCast_nonneg _) (by have := S_one_pos (J+1) (by omega); omega)
    exact ⟨by linarith, ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1), by linarith⟩
  obtain ⟨h0a, q, h0b⟩ := h0
  have hodd : ∀ J : ℕ, Odd J → I.tw (-(J:ℤ)) = 0 := by
    intro J hJ
    have hJ0 : J ≠ 0 := by rintro rfl; simp at hJ
    have := hle J hJ0
    exact I.odd_zero (by omega) (by omega) _ (by omega) (by
      obtain ⟨i, rfl⟩ := hJ; exact ⟨-i-1, by push_cast; ring⟩)
  have G1 : ∑ J ∈ range 9, (I.tw (-(J:ℤ)) : ℤ) * coeff J E ≤ 74 := by
    rw [← F1]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ => mul_nonneg (Int.natCast_nonneg _) (E_nonneg i)
  have G2 : ∑ J ∈ range 9, (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) ≤ ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ => mul_nonneg (Int.natCast_nonneg _) (U_nonneg i)
  obtain ⟨sg, hsg⟩ : ∃ s, s = ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) := ⟨_, rfl⟩
  have F3 := F2
  rw [← hsg] at G2 F3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, E_0,E_1,E_2,E_3,E_4,E_5,E_6,E_7,E_8] at G1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, U_0,U_1,U_2,U_3,U_4,U_5,U_6,U_7,U_8] at G2
  push_cast at G1 G2
  have z1 := hodd 1 (by decide)
  have z3 := hodd 3 (by decide)
  have z5 := hodd 5 (by decide)
  have z7 := hodd 7 (by decide)
  have q4 : I.tw (-4) ≤ I.tw (-2) := by simpa using I.mono (-4)
  have q6 : I.tw (-6) ≤ I.tw (-4) := by simpa using I.mono (-6)
  have q8 : I.tw (-8) ≤ I.tw (-6) := by simpa using I.mono (-8)
  push_cast at z1 z3 z5 z7
  simp only [z1,z3,z5,z7] at G1 G2
  push_cast at G1 G2
  have p8 : I.tw (-((8 : ℕ):ℤ)) = 0 := by
    push_cast
    by_contra hne
    have w8 : (1:ℤ) ≤ I.tw (-8) := by omega
    have w6 : (1:ℤ) ≤ I.tw (-6) := by have := q8; omega
    have w4 : (1:ℤ) ≤ I.tw (-4) := by have := q6; omega
    have w2 : (1:ℤ) ≤ I.tw (-2) := by have := q4; omega
    have w0 : (0:ℤ) ≤ I.tw 0 := Int.natCast_nonneg _
    linarith
  have p6 : I.tw (-((6 : ℕ):ℤ)) = 0 := I.step hodd 1 (by norm_num) (by norm_num) p8 (fun b => no_block_1_4 (by norm_num at b; exact b))
  have p4 : I.tw (-((4 : ℕ):ℤ)) = 0 := I.step hodd 2 (by norm_num) (by norm_num) p6 (fun b => no_block_2_4 (by norm_num at b; exact b))
  have van : ∀ J : ℕ, 2 < J → I.tw (-(J:ℤ)) = 0 := by
    intro J hJ
    rcases Nat.even_or_odd J with ⟨i, hi⟩ | hJ'
    · have := I.zero_from _ p4 (i - 2)
      rwa [show 4 + 2 * (i - 2) = J by omega] at this
    · exact hodd J hJ'
  have cut : ∀ g : ℕ → ℤ, ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * g J = ∑ J ∈ range 3, (I.tw (-(J:ℤ)) : ℤ) * g J := by
    intro g
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun J _ hJ => ?_).symm
    rw [van J (by rw [Finset.mem_range] at hJ; omega)]; simp
  rw [cut] at F1 F2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, E_0,E_1,E_2] at F1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, U_0,U_1,U_2] at F2
  push_cast at F1 F2
  simp only [z1] at F1 F2
  push_cast at F1 F2
  have w0 : (0:ℤ) ≤ I.tw 0 := Int.natCast_nonneg _
  have w2 : (0:ℤ) ≤ I.tw (-2) := Int.natCast_nonneg _
  linarith

set_option maxHeartbeats 1000000 in
theorem no_monster_5 (I : Input 5) : False := by
  obtain ⟨M, hM, hM0, F1, F2⟩ := I.formulas (by
    rintro ⟨m, hm⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4,vd_5, vE_0,vE_1,vE_2,vE_3,vE_4,vE_5] at hm
    norm_num at hm; omega)
  have hD := I.dim_formula
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4,vd_5, nj_0,nj_1,nj_2,nj_3,nj_4,nj_5,nj_6] at hD
  have hr : ∑ j ∈ range (5+1), (vacDim (5-j) : ℤ) * coeff j E = 314 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4,vd_5, E_0,E_1,E_2,E_3,E_4,E_5]; norm_num
  have hK : ∑ j ∈ range (5+1), (vacDim (5-j) : ℤ) * coeff (j+1) (R 24 * E) = -950182 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4,vd_5, RE, r_0,r_1,r_2,r_3,r_4,r_5,r_6]; norm_num
  rw [hr] at F1
  rw [hK] at F2
  have hD : (I.dimV 1 : ℤ) = 1668649484198 := by rw [hD]; norm_num
  have T1 := I.dim_one
  have T2 := I.tr_one
  simp only [table, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, List.getD_cons_zero, List.getD_cons_succ] at T1 T2
  push_cast at T1 T2
  rw [hD] at T1
  have m0 : (0:ℤ) ≤ I.mult 0 := Int.natCast_nonneg _; have m1 : (0:ℤ) ≤ I.mult 1 := Int.natCast_nonneg _; have m2 : (0:ℤ) ≤ I.mult 2 := Int.natCast_nonneg _; have m3 : (0:ℤ) ≤ I.mult 3 := Int.natCast_nonneg _; have m4 : (0:ℤ) ≤ I.mult 4 := Int.natCast_nonneg _; have m5 : (0:ℤ) ≤ I.mult 5 := Int.natCast_nonneg _; have m6 : (0:ℤ) ≤ I.mult 6 := Int.natCast_nonneg _; have m7 : (0:ℤ) ≤ I.mult 7 := Int.natCast_nonneg _; have m8 : (0:ℤ) ≤ I.mult 8 := Int.natCast_nonneg _; have m9 : (0:ℤ) ≤ I.mult 9 := Int.natCast_nonneg _; have m10 : (0:ℤ) ≤ I.mult 10 := Int.natCast_nonneg _; have m11 : (0:ℤ) ≤ I.mult 11 := Int.natCast_nonneg _; have m12 : (0:ℤ) ≤ I.mult 12 := Int.natCast_nonneg _; have m13 : (0:ℤ) ≤ I.mult 13 := Int.natCast_nonneg _; have m14 : (0:ℤ) ≤ I.mult 14 := Int.natCast_nonneg _
  have u7 : (I.mult 7 : ℤ) < 1 := by linarith
  have u8 : (I.mult 8 : ℤ) < 1 := by linarith
  have u9 : (I.mult 9 : ℤ) < 1 := by linarith
  have u10 : (I.mult 10 : ℤ) < 1 := by linarith
  have u11 : (I.mult 11 : ℤ) < 1 := by linarith
  have u12 : (I.mult 12 : ℤ) < 1 := by linarith
  have u13 : (I.mult 13 : ℤ) < 1 := by linarith
  have u14 : (I.mult 14 : ℤ) < 1 := by linarith
  have u7' : (I.mult 7 : ℤ) ≤ 0 := by omega
  have u8' : (I.mult 8 : ℤ) ≤ 0 := by omega
  have u9' : (I.mult 9 : ℤ) ≤ 0 := by omega
  have u10' : (I.mult 10 : ℤ) ≤ 0 := by omega
  have u11' : (I.mult 11 : ℤ) ≤ 0 := by omega
  have u12' : (I.mult 12 : ℤ) ≤ 0 := by omega
  have u13' : (I.mult 13 : ℤ) ≤ 0 := by omega
  have u14' : (I.mult 14 : ℤ) ≤ 0 := by omega
  -- bounds for the trace from the character table
  have low : 90076786158553806300 ≤ 293553734298 * I.tr 1 := by linarith
  have up : I.tr 1 ≤ 1668649484198 := by linarith
  clear T1 T2 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 u7 u7' u8 u8' u9 u9' u10 u10' u11 u11' u12 u12' u13 u13' u14 u14'
  -- each count is at most 13
  have hle : ∀ J : ℕ, J ≠ 0 → 24 * (I.tw (-(J:ℤ)) : ℤ) ≤ 314 := by
    intro J hJ
    by_cases hJM : M < J
    · rw [hM0 J hJM]; norm_num
    have h1 := Finset.single_le_sum (f := fun J : ℕ => (I.tw (-(J:ℤ)) : ℤ) * coeff J E)
      (fun i _ => mul_nonneg (Int.natCast_nonneg _) (E_nonneg i)) (Finset.mem_range.2 (by omega : J < M+1))
    rw [F1] at h1
    have := E_ge J hJ
    nlinarith [Int.natCast_nonneg (I.tw (-(J:ℤ)))]
  have h0 : (I.tw 0 : ℤ) ≤ 314 ∧ ∃ q : ℤ, (I.tw 0 : ℤ) + 24 * q = 314 := by
    have F1' := F1
    rw [Finset.sum_range_succ'] at F1'
    simp only [E_0, mul_one, Nat.cast_zero, neg_zero] at F1'
    have e : ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * coeff (J+1) E
        = 24 * ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ => by rw [E_succ]; ring
    rw [e] at F1'
    have : 0 ≤ ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1) :=
      Finset.sum_nonneg fun J _ => mul_nonneg (Int.natCast_nonneg _) (by have := S_one_pos (J+1) (by omega); omega)
    exact ⟨by linarith, ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1), by linarith⟩
  obtain ⟨h0a, q, h0b⟩ := h0
  have hodd : ∀ J : ℕ, Odd J → I.tw (-(J:ℤ)) = 0 := by
    intro J hJ
    have hJ0 : J ≠ 0 := by rintro rfl; simp at hJ
    have := hle J hJ0
    exact I.odd_zero (by omega) (by omega) _ (by omega) (by
      obtain ⟨i, rfl⟩ := hJ; exact ⟨-i-1, by push_cast; ring⟩)
  have G1 : ∑ J ∈ range 11, (I.tw (-(J:ℤ)) : ℤ) * coeff J E ≤ 314 := by
    rw [← F1]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ => mul_nonneg (Int.natCast_nonneg _) (E_nonneg i)
  have G2 : ∑ J ∈ range 11, (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) ≤ ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ => mul_nonneg (Int.natCast_nonneg _) (U_nonneg i)
  obtain ⟨sg, hsg⟩ : ∃ s, s = ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) := ⟨_, rfl⟩
  have F3 := F2
  rw [← hsg] at G2 F3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, E_0,E_1,E_2,E_3,E_4,E_5,E_6,E_7,E_8,E_9,E_10] at G1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, U_0,U_1,U_2,U_3,U_4,U_5,U_6,U_7,U_8,U_9,U_10] at G2
  push_cast at G1 G2
  have z1 := hodd 1 (by decide)
  have z3 := hodd 3 (by decide)
  have z5 := hodd 5 (by decide)
  have z7 := hodd 7 (by decide)
  have z9 := hodd 9 (by decide)
  have q4 : I.tw (-4) ≤ I.tw (-2) := by simpa using I.mono (-4)
  have q6 : I.tw (-6) ≤ I.tw (-4) := by simpa using I.mono (-6)
  have q8 : I.tw (-8) ≤ I.tw (-6) := by simpa using I.mono (-8)
  have q10 : I.tw (-10) ≤ I.tw (-8) := by simpa using I.mono (-10)
  push_cast at z1 z3 z5 z7 z9
  simp only [z1,z3,z5,z7,z9] at G1 G2
  push_cast at G1 G2
  have p10 : I.tw (-((10 : ℕ):ℤ)) = 0 := by
    push_cast
    by_contra hne
    have w10 : (1:ℤ) ≤ I.tw (-10) := by omega
    have w8 : (1:ℤ) ≤ I.tw (-8) := by have := q10; omega
    have w6 : (1:ℤ) ≤ I.tw (-6) := by have := q8; omega
    have w4 : (1:ℤ) ≤ I.tw (-4) := by have := q6; omega
    have w2 : (1:ℤ) ≤ I.tw (-2) := by have := q4; omega
    have w0 : (0:ℤ) ≤ I.tw 0 := Int.natCast_nonneg _
    linarith
  have p8 : I.tw (-((8 : ℕ):ℤ)) = 0 := I.step hodd 1 (by norm_num) (by norm_num) p10 (fun b => no_block_1_5 (by norm_num at b; exact b))
  have p6 : I.tw (-((6 : ℕ):ℤ)) = 0 := I.step hodd 2 (by norm_num) (by norm_num) p8 (fun b => no_block_2_5 (by norm_num at b; exact b))
  have van : ∀ J : ℕ, 4 < J → I.tw (-(J:ℤ)) = 0 := by
    intro J hJ
    rcases Nat.even_or_odd J with ⟨i, hi⟩ | hJ'
    · have := I.zero_from _ p6 (i - 3)
      rwa [show 6 + 2 * (i - 3) = J by omega] at this
    · exact hodd J hJ'
  have cut : ∀ g : ℕ → ℤ, ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * g J = ∑ J ∈ range 5, (I.tw (-(J:ℤ)) : ℤ) * g J := by
    intro g
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun J _ hJ => ?_).symm
    rw [van J (by rw [Finset.mem_range] at hJ; omega)]; simp
  rw [cut] at F1 F2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, E_0,E_1,E_2,E_3,E_4] at F1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, U_0,U_1,U_2,U_3,U_4] at F2
  push_cast at F1 F2
  simp only [z1,z3] at F1 F2
  push_cast at F1 F2
  have w0 : (0:ℤ) ≤ I.tw 0 := Int.natCast_nonneg _
  have w2 : (0:ℤ) ≤ I.tw (-2) := Int.natCast_nonneg _
  have w4 : (0:ℤ) ≤ I.tw (-4) := Int.natCast_nonneg _
  have q4' : (I.tw (-4) : ℤ) ≤ I.tw (-2) := by exact_mod_cast q4
  linarith

set_option maxHeartbeats 1000000 in
theorem no_monster_6 (I : Input 6) : False := by
  obtain ⟨M, hM, hM0, F1, F2⟩ := I.formulas (by
    rintro ⟨m, hm⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4,vd_5,vd_6, vE_0,vE_1,vE_2,vE_3,vE_4,vE_5,vE_6] at hm
    norm_num at hm; omega)
  have hD := I.dim_formula
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4,vd_5,vd_6, nj_0,nj_1,nj_2,nj_3,nj_4,nj_5,nj_6,nj_7] at hD
  have hr : ∑ j ∈ range (6+1), (vacDim (6-j) : ℤ) * coeff j E = 316 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4,vd_5,vd_6, E_0,E_1,E_2,E_3,E_4,E_5,E_6]; norm_num
  have hK : ∑ j ∈ range (6+1), (vacDim (6-j) : ℤ) * coeff (j+1) (R 24 * E) = 3857042 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4,vd_5,vd_6, RE, r_0,r_1,r_2,r_3,r_4,r_5,r_6,r_7]; norm_num
  rw [hr] at F1
  rw [hK] at F2
  have hD : (I.dimV 1 : ℤ) = 25595802494318 := by rw [hD]; norm_num
  have T1 := I.dim_one
  have T2 := I.tr_one
  simp only [table, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, List.getD_cons_zero, List.getD_cons_succ] at T1 T2
  push_cast at T1 T2
  rw [hD] at T1
  have m0 : (0:ℤ) ≤ I.mult 0 := Int.natCast_nonneg _; have m1 : (0:ℤ) ≤ I.mult 1 := Int.natCast_nonneg _; have m2 : (0:ℤ) ≤ I.mult 2 := Int.natCast_nonneg _; have m3 : (0:ℤ) ≤ I.mult 3 := Int.natCast_nonneg _; have m4 : (0:ℤ) ≤ I.mult 4 := Int.natCast_nonneg _; have m5 : (0:ℤ) ≤ I.mult 5 := Int.natCast_nonneg _; have m6 : (0:ℤ) ≤ I.mult 6 := Int.natCast_nonneg _; have m7 : (0:ℤ) ≤ I.mult 7 := Int.natCast_nonneg _; have m8 : (0:ℤ) ≤ I.mult 8 := Int.natCast_nonneg _; have m9 : (0:ℤ) ≤ I.mult 9 := Int.natCast_nonneg _; have m10 : (0:ℤ) ≤ I.mult 10 := Int.natCast_nonneg _; have m11 : (0:ℤ) ≤ I.mult 11 := Int.natCast_nonneg _; have m12 : (0:ℤ) ≤ I.mult 12 := Int.natCast_nonneg _; have m13 : (0:ℤ) ≤ I.mult 13 := Int.natCast_nonneg _; have m14 : (0:ℤ) ≤ I.mult 14 := Int.natCast_nonneg _
  have u8 : (I.mult 8 : ℤ) < 1 := by linarith
  have u9 : (I.mult 9 : ℤ) < 1 := by linarith
  have u10 : (I.mult 10 : ℤ) < 1 := by linarith
  have u11 : (I.mult 11 : ℤ) < 1 := by linarith
  have u12 : (I.mult 12 : ℤ) < 1 := by linarith
  have u13 : (I.mult 13 : ℤ) < 1 := by linarith
  have u14 : (I.mult 14 : ℤ) < 1 := by linarith
  have u8' : (I.mult 8 : ℤ) ≤ 0 := by omega
  have u9' : (I.mult 9 : ℤ) ≤ 0 := by omega
  have u10' : (I.mult 10 : ℤ) ≤ 0 := by omega
  have u11' : (I.mult 11 : ℤ) ≤ 0 := by omega
  have u12' : (I.mult 12 : ℤ) ≤ 0 := by omega
  have u13' : (I.mult 13 : ℤ) ≤ 0 := by omega
  have u14' : (I.mult 14 : ℤ) ≤ 0 := by omega
  -- bounds for the trace from the character table
  have low : 8626936995739385366820 ≤ 3879214937598 * I.tr 1 := by linarith
  have up : I.tr 1 ≤ 25595802494318 := by linarith
  clear T1 T2 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 u8 u8' u9 u9' u10 u10' u11 u11' u12 u12' u13 u13' u14 u14'
  -- each count is at most 13
  have hle : ∀ J : ℕ, J ≠ 0 → 24 * (I.tw (-(J:ℤ)) : ℤ) ≤ 316 := by
    intro J hJ
    by_cases hJM : M < J
    · rw [hM0 J hJM]; norm_num
    have h1 := Finset.single_le_sum (f := fun J : ℕ => (I.tw (-(J:ℤ)) : ℤ) * coeff J E)
      (fun i _ => mul_nonneg (Int.natCast_nonneg _) (E_nonneg i)) (Finset.mem_range.2 (by omega : J < M+1))
    rw [F1] at h1
    have := E_ge J hJ
    nlinarith [Int.natCast_nonneg (I.tw (-(J:ℤ)))]
  have h0 : (I.tw 0 : ℤ) ≤ 316 ∧ ∃ q : ℤ, (I.tw 0 : ℤ) + 24 * q = 316 := by
    have F1' := F1
    rw [Finset.sum_range_succ'] at F1'
    simp only [E_0, mul_one, Nat.cast_zero, neg_zero] at F1'
    have e : ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * coeff (J+1) E
        = 24 * ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ => by rw [E_succ]; ring
    rw [e] at F1'
    have : 0 ≤ ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1) :=
      Finset.sum_nonneg fun J _ => mul_nonneg (Int.natCast_nonneg _) (by have := S_one_pos (J+1) (by omega); omega)
    exact ⟨by linarith, ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1), by linarith⟩
  obtain ⟨h0a, q, h0b⟩ := h0
  have hodd : ∀ J : ℕ, Odd J → I.tw (-(J:ℤ)) = 0 := by
    intro J hJ
    have hJ0 : J ≠ 0 := by rintro rfl; simp at hJ
    have := hle J hJ0
    exact I.odd_zero (by omega) (by omega) _ (by omega) (by
      obtain ⟨i, rfl⟩ := hJ; exact ⟨-i-1, by push_cast; ring⟩)
  have G1 : ∑ J ∈ range 13, (I.tw (-(J:ℤ)) : ℤ) * coeff J E ≤ 316 := by
    rw [← F1]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ => mul_nonneg (Int.natCast_nonneg _) (E_nonneg i)
  have G2 : ∑ J ∈ range 13, (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) ≤ ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ => mul_nonneg (Int.natCast_nonneg _) (U_nonneg i)
  obtain ⟨sg, hsg⟩ : ∃ s, s = ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) := ⟨_, rfl⟩
  have F3 := F2
  rw [← hsg] at G2 F3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, E_0,E_1,E_2,E_3,E_4,E_5,E_6,E_7,E_8,E_9,E_10,E_11,E_12] at G1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, U_0,U_1,U_2,U_3,U_4,U_5,U_6,U_7,U_8,U_9,U_10,U_11,U_12] at G2
  push_cast at G1 G2
  have z1 := hodd 1 (by decide)
  have z3 := hodd 3 (by decide)
  have z5 := hodd 5 (by decide)
  have z7 := hodd 7 (by decide)
  have z9 := hodd 9 (by decide)
  have z11 := hodd 11 (by decide)
  have q4 : I.tw (-4) ≤ I.tw (-2) := by simpa using I.mono (-4)
  have q6 : I.tw (-6) ≤ I.tw (-4) := by simpa using I.mono (-6)
  have q8 : I.tw (-8) ≤ I.tw (-6) := by simpa using I.mono (-8)
  have q10 : I.tw (-10) ≤ I.tw (-8) := by simpa using I.mono (-10)
  have q12 : I.tw (-12) ≤ I.tw (-10) := by simpa using I.mono (-12)
  push_cast at z1 z3 z5 z7 z9 z11
  simp only [z1,z3,z5,z7,z9,z11] at G1 G2
  push_cast at G1 G2
  have p12 : I.tw (-((12 : ℕ):ℤ)) = 0 := by
    push_cast
    by_contra hne
    have w12 : (1:ℤ) ≤ I.tw (-12) := by omega
    have w10 : (1:ℤ) ≤ I.tw (-10) := by have := q12; omega
    have w8 : (1:ℤ) ≤ I.tw (-8) := by have := q10; omega
    have w6 : (1:ℤ) ≤ I.tw (-6) := by have := q8; omega
    have w4 : (1:ℤ) ≤ I.tw (-4) := by have := q6; omega
    have w2 : (1:ℤ) ≤ I.tw (-2) := by have := q4; omega
    have w0 : (0:ℤ) ≤ I.tw 0 := Int.natCast_nonneg _
    linarith
  have p10 : I.tw (-((10 : ℕ):ℤ)) = 0 := I.step hodd 1 (by norm_num) (by norm_num) p12 (fun b => no_block_1_6 (by norm_num at b; exact b))
  have p8 : I.tw (-((8 : ℕ):ℤ)) = 0 := I.step hodd 2 (by norm_num) (by norm_num) p10 (fun b => no_block_2_6 (by norm_num at b; exact b))
  have p6 : I.tw (-((6 : ℕ):ℤ)) = 0 := I.step hodd 3 (by norm_num) (by norm_num) p8 (fun b => no_block_3_6 (by norm_num at b; exact b))
  have van : ∀ J : ℕ, 4 < J → I.tw (-(J:ℤ)) = 0 := by
    intro J hJ
    rcases Nat.even_or_odd J with ⟨i, hi⟩ | hJ'
    · have := I.zero_from _ p6 (i - 3)
      rwa [show 6 + 2 * (i - 3) = J by omega] at this
    · exact hodd J hJ'
  have cut : ∀ g : ℕ → ℤ, ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * g J = ∑ J ∈ range 5, (I.tw (-(J:ℤ)) : ℤ) * g J := by
    intro g
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun J _ hJ => ?_).symm
    rw [van J (by rw [Finset.mem_range] at hJ; omega)]; simp
  rw [cut] at F1 F2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, E_0,E_1,E_2,E_3,E_4] at F1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, U_0,U_1,U_2,U_3,U_4] at F2
  push_cast at F1 F2
  simp only [z1,z3] at F1 F2
  push_cast at F1 F2
  have w0 : (0:ℤ) ≤ I.tw 0 := Int.natCast_nonneg _
  have w2 : (0:ℤ) ≤ I.tw (-2) := Int.natCast_nonneg _
  have w4 : (0:ℤ) ≤ I.tw (-4) := Int.natCast_nonneg _
  have q4' : (I.tw (-4) : ℤ) ≤ I.tw (-2) := by exact_mod_cast q4
  linarith

set_option maxHeartbeats 1000000 in
theorem no_monster_7 (I : Input 7) : False := by
  obtain ⟨M, hM, hM0, F1, F2⟩ := I.formulas (by
    rintro ⟨m, hm⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4,vd_5,vd_6,vd_7, vE_0,vE_1,vE_2,vE_3,vE_4,vE_5,vE_6,vE_7] at hm
    norm_num at hm; omega)
  have hD := I.dim_formula
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4,vd_5,vd_6,vd_7, nj_0,nj_1,nj_2,nj_3,nj_4,nj_5,nj_6,nj_7,nj_8] at hD
  have hr : ∑ j ∈ range (7+1), (vacDim (7-j) : ℤ) * coeff j E = 700 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4,vd_5,vd_6,vd_7, E_0,E_1,E_2,E_3,E_4,E_5,E_6,E_7]; norm_num
  have hK : ∑ j ∈ range (7+1), (vacDim (7-j) : ℤ) * coeff (j+1) (R 24 * E) = -13953933 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4,vd_5,vd_6,vd_7, RE, r_0,r_1,r_2,r_3,r_4,r_5,r_6,r_7,r_8]; norm_num
  rw [hr] at F1
  rw [hK] at F2
  have hD : (I.dimV 1 : ℤ) = 314351227693965 := by rw [hD]; norm_num
  have T1 := I.dim_one
  have T2 := I.tr_one
  simp only [table, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, List.getD_cons_zero, List.getD_cons_succ] at T1 T2
  push_cast at T1 T2
  rw [hD] at T1
  have m0 : (0:ℤ) ≤ I.mult 0 := Int.natCast_nonneg _; have m1 : (0:ℤ) ≤ I.mult 1 := Int.natCast_nonneg _; have m2 : (0:ℤ) ≤ I.mult 2 := Int.natCast_nonneg _; have m3 : (0:ℤ) ≤ I.mult 3 := Int.natCast_nonneg _; have m4 : (0:ℤ) ≤ I.mult 4 := Int.natCast_nonneg _; have m5 : (0:ℤ) ≤ I.mult 5 := Int.natCast_nonneg _; have m6 : (0:ℤ) ≤ I.mult 6 := Int.natCast_nonneg _; have m7 : (0:ℤ) ≤ I.mult 7 := Int.natCast_nonneg _; have m8 : (0:ℤ) ≤ I.mult 8 := Int.natCast_nonneg _; have m9 : (0:ℤ) ≤ I.mult 9 := Int.natCast_nonneg _; have m10 : (0:ℤ) ≤ I.mult 10 := Int.natCast_nonneg _; have m11 : (0:ℤ) ≤ I.mult 11 := Int.natCast_nonneg _; have m12 : (0:ℤ) ≤ I.mult 12 := Int.natCast_nonneg _; have m13 : (0:ℤ) ≤ I.mult 13 := Int.natCast_nonneg _; have m14 : (0:ℤ) ≤ I.mult 14 := Int.natCast_nonneg _
  have u12 : (I.mult 12 : ℤ) < 1 := by linarith
  have u13 : (I.mult 13 : ℤ) < 1 := by linarith
  have u14 : (I.mult 14 : ℤ) < 1 := by linarith
  have u12' : (I.mult 12 : ℤ) ≤ 0 := by omega
  have u13' : (I.mult 13 : ℤ) ≤ 0 := by omega
  have u14' : (I.mult 14 : ℤ) ≤ 0 := by omega
  -- bounds for the trace from the character table
  have low : 884635246622825024463675 ≤ 190292345709543 * I.tr 1 := by linarith
  have up : I.tr 1 ≤ 314351227693965 := by linarith
  clear T1 T2 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 u12 u12' u13 u13' u14 u14'
  -- each count is at most 29
  have hle : ∀ J : ℕ, J ≠ 0 → 24 * (I.tw (-(J:ℤ)) : ℤ) ≤ 700 := by
    intro J hJ
    by_cases hJM : M < J
    · rw [hM0 J hJM]; norm_num
    have h1 := Finset.single_le_sum (f := fun J : ℕ => (I.tw (-(J:ℤ)) : ℤ) * coeff J E)
      (fun i _ => mul_nonneg (Int.natCast_nonneg _) (E_nonneg i)) (Finset.mem_range.2 (by omega : J < M+1))
    rw [F1] at h1
    have := E_ge J hJ
    nlinarith [Int.natCast_nonneg (I.tw (-(J:ℤ)))]
  have h0 : (I.tw 0 : ℤ) ≤ 700 ∧ ∃ q : ℤ, (I.tw 0 : ℤ) + 24 * q = 700 := by
    have F1' := F1
    rw [Finset.sum_range_succ'] at F1'
    simp only [E_0, mul_one, Nat.cast_zero, neg_zero] at F1'
    have e : ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * coeff (J+1) E
        = 24 * ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ => by rw [E_succ]; ring
    rw [e] at F1'
    have : 0 ≤ ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1) :=
      Finset.sum_nonneg fun J _ => mul_nonneg (Int.natCast_nonneg _) (by have := S_one_pos (J+1) (by omega); omega)
    exact ⟨by linarith, ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1), by linarith⟩
  obtain ⟨h0a, q, h0b⟩ := h0
  have hodd : ∀ J : ℕ, Odd J → I.tw (-(J:ℤ)) = 0 := by
    intro J hJ
    have hJ0 : J ≠ 0 := by rintro rfl; simp at hJ
    have := hle J hJ0
    exact I.odd_zero (by omega) (by omega) _ (by omega) (by
      obtain ⟨i, rfl⟩ := hJ; exact ⟨-i-1, by push_cast; ring⟩)
  have G1 : ∑ J ∈ range 15, (I.tw (-(J:ℤ)) : ℤ) * coeff J E ≤ 700 := by
    rw [← F1]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ => mul_nonneg (Int.natCast_nonneg _) (E_nonneg i)
  have G2 : ∑ J ∈ range 15, (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) ≤ ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ => mul_nonneg (Int.natCast_nonneg _) (U_nonneg i)
  obtain ⟨sg, hsg⟩ : ∃ s, s = ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) := ⟨_, rfl⟩
  have F3 := F2
  rw [← hsg] at G2 F3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, E_0,E_1,E_2,E_3,E_4,E_5,E_6,E_7,E_8,E_9,E_10,E_11,E_12,E_13,E_14] at G1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, U_0,U_1,U_2,U_3,U_4,U_5,U_6,U_7,U_8,U_9,U_10,U_11,U_12,U_13,U_14] at G2
  push_cast at G1 G2
  have z1 := hodd 1 (by decide)
  have z3 := hodd 3 (by decide)
  have z5 := hodd 5 (by decide)
  have z7 := hodd 7 (by decide)
  have z9 := hodd 9 (by decide)
  have z11 := hodd 11 (by decide)
  have z13 := hodd 13 (by decide)
  have q4 : I.tw (-4) ≤ I.tw (-2) := by simpa using I.mono (-4)
  have q6 : I.tw (-6) ≤ I.tw (-4) := by simpa using I.mono (-6)
  have q8 : I.tw (-8) ≤ I.tw (-6) := by simpa using I.mono (-8)
  have q10 : I.tw (-10) ≤ I.tw (-8) := by simpa using I.mono (-10)
  have q12 : I.tw (-12) ≤ I.tw (-10) := by simpa using I.mono (-12)
  have q14 : I.tw (-14) ≤ I.tw (-12) := by simpa using I.mono (-14)
  push_cast at z1 z3 z5 z7 z9 z11 z13
  simp only [z1,z3,z5,z7,z9,z11,z13] at G1 G2
  push_cast at G1 G2
  have p14 : I.tw (-((14 : ℕ):ℤ)) = 0 := by
    push_cast
    by_contra hne
    have w14 : (1:ℤ) ≤ I.tw (-14) := by omega
    have w12 : (1:ℤ) ≤ I.tw (-12) := by have := q14; omega
    have w10 : (1:ℤ) ≤ I.tw (-10) := by have := q12; omega
    have w8 : (1:ℤ) ≤ I.tw (-8) := by have := q10; omega
    have w6 : (1:ℤ) ≤ I.tw (-6) := by have := q8; omega
    have w4 : (1:ℤ) ≤ I.tw (-4) := by have := q6; omega
    have w2 : (1:ℤ) ≤ I.tw (-2) := by have := q4; omega
    have w0 : (0:ℤ) ≤ I.tw 0 := Int.natCast_nonneg _
    linarith
  have p12 : I.tw (-((12 : ℕ):ℤ)) = 0 := I.step hodd 1 (by norm_num) (by norm_num) p14 (fun b => no_block_1_7 (by norm_num at b; exact b))
  have p10 : I.tw (-((10 : ℕ):ℤ)) = 0 := I.step hodd 2 (by norm_num) (by norm_num) p12 (fun b => no_block_2_7 (by norm_num at b; exact b))
  have p8 : I.tw (-((8 : ℕ):ℤ)) = 0 := I.step hodd 3 (by norm_num) (by norm_num) p10 (fun b => no_block_3_7 (by norm_num at b; exact b))
  have p6 : I.tw (-((6 : ℕ):ℤ)) = 0 := I.step hodd 4 (by norm_num) (by norm_num) p8 (fun b => no_block_4_7 (by norm_num at b; exact b))
  have van : ∀ J : ℕ, 4 < J → I.tw (-(J:ℤ)) = 0 := by
    intro J hJ
    rcases Nat.even_or_odd J with ⟨i, hi⟩ | hJ'
    · have := I.zero_from _ p6 (i - 3)
      rwa [show 6 + 2 * (i - 3) = J by omega] at this
    · exact hodd J hJ'
  have cut : ∀ g : ℕ → ℤ, ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * g J = ∑ J ∈ range 5, (I.tw (-(J:ℤ)) : ℤ) * g J := by
    intro g
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun J _ hJ => ?_).symm
    rw [van J (by rw [Finset.mem_range] at hJ; omega)]; simp
  rw [cut] at F1 F2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, E_0,E_1,E_2,E_3,E_4] at F1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, U_0,U_1,U_2,U_3,U_4] at F2
  push_cast at F1 F2
  simp only [z1,z3] at F1 F2
  push_cast at F1 F2
  have w0 : (0:ℤ) ≤ I.tw 0 := Int.natCast_nonneg _
  have w2 : (0:ℤ) ≤ I.tw (-2) := Int.natCast_nonneg _
  have w4 : (0:ℤ) ≤ I.tw (-4) := Int.natCast_nonneg _
  have q4' : (I.tw (-4) : ℤ) ≤ I.tw (-2) := by exact_mod_cast q4
  linarith

set_option maxHeartbeats 1000000 in
theorem no_monster_8 (I : Input 8) : False := by
  obtain ⟨M, hM, hM0, F1, F2⟩ := I.formulas (by
    rintro ⟨m, hm⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4,vd_5,vd_6,vd_7,vd_8, vE_0,vE_1,vE_2,vE_3,vE_4,vE_5,vE_6,vE_7,vE_8] at hm
    norm_num at hm; omega)
  have hD := I.dim_formula
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4,vd_5,vd_6,vd_7,vd_8, nj_0,nj_1,nj_2,nj_3,nj_4,nj_5,nj_6,nj_7,nj_8,nj_9] at hD
  have hr : ∑ j ∈ range (8+1), (vacDim (8-j) : ℤ) * coeff j E = 703 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4,vd_5,vd_6,vd_7,vd_8, E_0,E_1,E_2,E_3,E_4,E_5,E_6,E_7,E_8]; norm_num
  have hK : ∑ j ∈ range (8+1), (vacDim (8-j) : ℤ) * coeff (j+1) (R 24 * E) = 46099180 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, vd_0,vd_1,vd_2,vd_3,vd_4,vd_5,vd_6,vd_7,vd_8, RE, r_0,r_1,r_2,r_3,r_4,r_5,r_6,r_7,r_8,r_9]; norm_num
  rw [hr] at F1
  rw [hK] at F2
  have hD : (I.dimV 1 : ℤ) = 3239272571639060 := by rw [hD]; norm_num
  have T1 := I.dim_one
  have T2 := I.tr_one
  simp only [table, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, List.getD_cons_zero, List.getD_cons_succ] at T1 T2
  push_cast at T1 T2
  rw [hD] at T1
  have m0 : (0:ℤ) ≤ I.mult 0 := Int.natCast_nonneg _; have m1 : (0:ℤ) ≤ I.mult 1 := Int.natCast_nonneg _; have m2 : (0:ℤ) ≤ I.mult 2 := Int.natCast_nonneg _; have m3 : (0:ℤ) ≤ I.mult 3 := Int.natCast_nonneg _; have m4 : (0:ℤ) ≤ I.mult 4 := Int.natCast_nonneg _; have m5 : (0:ℤ) ≤ I.mult 5 := Int.natCast_nonneg _; have m6 : (0:ℤ) ≤ I.mult 6 := Int.natCast_nonneg _; have m7 : (0:ℤ) ≤ I.mult 7 := Int.natCast_nonneg _; have m8 : (0:ℤ) ≤ I.mult 8 := Int.natCast_nonneg _; have m9 : (0:ℤ) ≤ I.mult 9 := Int.natCast_nonneg _; have m10 : (0:ℤ) ≤ I.mult 10 := Int.natCast_nonneg _; have m11 : (0:ℤ) ≤ I.mult 11 := Int.natCast_nonneg _; have m12 : (0:ℤ) ≤ I.mult 12 := Int.natCast_nonneg _; have m13 : (0:ℤ) ≤ I.mult 13 := Int.natCast_nonneg _; have m14 : (0:ℤ) ≤ I.mult 14 := Int.natCast_nonneg _
  -- bounds for the trace from the character table
  have low : 31411479017193632681414200 ≤ 1109944460516150 * I.tr 1 := by linarith
  have up : I.tr 1 ≤ 3239272571639060 := by linarith
  clear T1 T2 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 
  -- each count is at most 29
  have hle : ∀ J : ℕ, J ≠ 0 → 24 * (I.tw (-(J:ℤ)) : ℤ) ≤ 703 := by
    intro J hJ
    by_cases hJM : M < J
    · rw [hM0 J hJM]; norm_num
    have h1 := Finset.single_le_sum (f := fun J : ℕ => (I.tw (-(J:ℤ)) : ℤ) * coeff J E)
      (fun i _ => mul_nonneg (Int.natCast_nonneg _) (E_nonneg i)) (Finset.mem_range.2 (by omega : J < M+1))
    rw [F1] at h1
    have := E_ge J hJ
    nlinarith [Int.natCast_nonneg (I.tw (-(J:ℤ)))]
  have h0 : (I.tw 0 : ℤ) ≤ 703 ∧ ∃ q : ℤ, (I.tw 0 : ℤ) + 24 * q = 703 := by
    have F1' := F1
    rw [Finset.sum_range_succ'] at F1'
    simp only [E_0, mul_one, Nat.cast_zero, neg_zero] at F1'
    have e : ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * coeff (J+1) E
        = 24 * ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ => by rw [E_succ]; ring
    rw [e] at F1'
    have : 0 ≤ ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1) :=
      Finset.sum_nonneg fun J _ => mul_nonneg (Int.natCast_nonneg _) (by have := S_one_pos (J+1) (by omega); omega)
    exact ⟨by linarith, ∑ J ∈ range M, (I.tw (-((J+1:ℕ):ℤ)) : ℤ) * S 1 (J+1), by linarith⟩
  obtain ⟨h0a, q, h0b⟩ := h0
  have hodd : ∀ J : ℕ, Odd J → I.tw (-(J:ℤ)) = 0 := by
    intro J hJ
    have hJ0 : J ≠ 0 := by rintro rfl; simp at hJ
    have := hle J hJ0
    exact I.odd_zero (by omega) (by omega) _ (by omega) (by
      obtain ⟨i, rfl⟩ := hJ; exact ⟨-i-1, by push_cast; ring⟩)
  have G1 : ∑ J ∈ range 17, (I.tw (-(J:ℤ)) : ℤ) * coeff J E ≤ 703 := by
    rw [← F1]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ => mul_nonneg (Int.natCast_nonneg _) (E_nonneg i)
  have G2 : ∑ J ∈ range 17, (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) ≤ ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ => mul_nonneg (Int.natCast_nonneg _) (U_nonneg i)
  obtain ⟨sg, hsg⟩ : ∃ s, s = ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * coeff J (th u) := ⟨_, rfl⟩
  have F3 := F2
  rw [← hsg] at G2 F3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, E_0,E_1,E_2,E_3,E_4,E_5,E_6,E_7,E_8,E_9,E_10,E_11,E_12,E_13,E_14,E_15,E_16] at G1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, U_0,U_1,U_2,U_3,U_4,U_5,U_6,U_7,U_8,U_9,U_10,U_11,U_12,U_13,U_14,U_15,U_16] at G2
  push_cast at G1 G2
  have z1 := hodd 1 (by decide)
  have z3 := hodd 3 (by decide)
  have z5 := hodd 5 (by decide)
  have z7 := hodd 7 (by decide)
  have z9 := hodd 9 (by decide)
  have z11 := hodd 11 (by decide)
  have z13 := hodd 13 (by decide)
  have z15 := hodd 15 (by decide)
  have q4 : I.tw (-4) ≤ I.tw (-2) := by simpa using I.mono (-4)
  have q6 : I.tw (-6) ≤ I.tw (-4) := by simpa using I.mono (-6)
  have q8 : I.tw (-8) ≤ I.tw (-6) := by simpa using I.mono (-8)
  have q10 : I.tw (-10) ≤ I.tw (-8) := by simpa using I.mono (-10)
  have q12 : I.tw (-12) ≤ I.tw (-10) := by simpa using I.mono (-12)
  have q14 : I.tw (-14) ≤ I.tw (-12) := by simpa using I.mono (-14)
  have q16 : I.tw (-16) ≤ I.tw (-14) := by simpa using I.mono (-16)
  push_cast at z1 z3 z5 z7 z9 z11 z13 z15
  simp only [z1,z3,z5,z7,z9,z11,z13,z15] at G1 G2
  push_cast at G1 G2
  have p16 : I.tw (-((16 : ℕ):ℤ)) = 0 := by
    push_cast
    by_contra hne
    have w16 : (1:ℤ) ≤ I.tw (-16) := by omega
    have w14 : (1:ℤ) ≤ I.tw (-14) := by have := q16; omega
    have w12 : (1:ℤ) ≤ I.tw (-12) := by have := q14; omega
    have w10 : (1:ℤ) ≤ I.tw (-10) := by have := q12; omega
    have w8 : (1:ℤ) ≤ I.tw (-8) := by have := q10; omega
    have w6 : (1:ℤ) ≤ I.tw (-6) := by have := q8; omega
    have w4 : (1:ℤ) ≤ I.tw (-4) := by have := q6; omega
    have w2 : (1:ℤ) ≤ I.tw (-2) := by have := q4; omega
    have w0 : (0:ℤ) ≤ I.tw 0 := Int.natCast_nonneg _
    linarith
  have p14 : I.tw (-((14 : ℕ):ℤ)) = 0 := I.step hodd 1 (by norm_num) (by norm_num) p16 (fun b => no_block_1_8 (by norm_num at b; exact b))
  have p12 : I.tw (-((12 : ℕ):ℤ)) = 0 := I.step hodd 2 (by norm_num) (by norm_num) p14 (fun b => no_block_2_8 (by norm_num at b; exact b))
  have p10 : I.tw (-((10 : ℕ):ℤ)) = 0 := I.step hodd 3 (by norm_num) (by norm_num) p12 (fun b => no_block_3_8 (by norm_num at b; exact b))
  have p8 : I.tw (-((8 : ℕ):ℤ)) = 0 := I.step hodd 4 (by norm_num) (by norm_num) p10 (fun b => no_block_4_8 (by norm_num at b; exact b))
  have van : ∀ J : ℕ, 6 < J → I.tw (-(J:ℤ)) = 0 := by
    intro J hJ
    rcases Nat.even_or_odd J with ⟨i, hi⟩ | hJ'
    · have := I.zero_from _ p8 (i - 4)
      rwa [show 8 + 2 * (i - 4) = J by omega] at this
    · exact hodd J hJ'
  have cut : ∀ g : ℕ → ℤ, ∑ J ∈ range (M+1), (I.tw (-(J:ℤ)) : ℤ) * g J = ∑ J ∈ range 7, (I.tw (-(J:ℤ)) : ℤ) * g J := by
    intro g
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun J _ hJ => ?_).symm
    rw [van J (by rw [Finset.mem_range] at hJ; omega)]; simp
  rw [cut] at F1 F2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, E_0,E_1,E_2,E_3,E_4,E_5,E_6] at F1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, U_0,U_1,U_2,U_3,U_4,U_5,U_6] at F2
  push_cast at F1 F2
  simp only [z1,z3,z5] at F1 F2
  push_cast at F1 F2
  have w0 : (0:ℤ) ≤ I.tw 0 := Int.natCast_nonneg _
  have w2 : (0:ℤ) ≤ I.tw (-2) := Int.natCast_nonneg _
  have w4 : (0:ℤ) ≤ I.tw (-4) := Int.natCast_nonneg _
  have w6 : (0:ℤ) ≤ I.tw (-6) := Int.natCast_nonneg _
  have q4' : (I.tw (-4) : ℤ) ≤ I.tw (-2) := by exact_mod_cast q4
  have q6' : (I.tw (-6) : ℤ) ≤ I.tw (-4) := by exact_mod_cast q6
  linarith

/-- **Theorem A.** For `2 ≤ k ≤ 8` the data of an extremal vertex operator algebra of central charge `24k` with an
action of the Monster do not exist. -/
theorem no_monster (k : ℕ) (h2 : 2 ≤ k) (h8 : k ≤ 8) (I : Input k) : False := by
  interval_cases k
  · exact no_monster_2 I
  · exact no_monster_3 I
  · exact no_monster_4 I
  · exact no_monster_5 I
  · exact no_monster_6 I
  · exact no_monster_7 I
  · exact no_monster_8 I



/-! ## The numerical assumptions are consistent at k = 1 -/

/-- `∏ (1+q^m)^24` has nondecreasing coefficients: `(1 - q) ∏ (1+q^m)^24` has logarithmic derivative
`∑ (24 s(n) - 1) q^n`. -/
theorem P_mono (n : ℕ) : coeff n (P 1 24) ≤ coeff (n+1) (P 1 24) := by
  let A : ℤ⟦X⟧ := (1 - X) * P 1 24
  let B : ℤ⟦X⟧ := PowerSeries.mk fun n => if n = 0 then 0 else 24 * S 1 n - 1
  let O : ℤ⟦X⟧ := PowerSeries.mk fun n => if n = 0 then 0 else 1
  have hO : (1 - X) * O = X := by
    ext m; rw [sub_mul, one_mul, map_sub]
    rcases m with _ | _ | m
    · simp [O]
    · rw [coeff_succ_X_mul]; simp [O]
    · rw [coeff_succ_X_mul, coeff_X]; simp [O]
  have hB : B = LD 1 24 - O := by
    ext m; rw [map_sub]; simp only [B, O, LD, coeff_mk]
    split_ifs with h
    · rw [h]; simp [S]
    · push_cast; ring
  have hX : th (1 - X) = - X := by
    ext m; rw [coeff_th, map_sub, map_neg, coeff_X, coeff_one]
    split_ifs <;> simp_all
  have hA : th A = B * A := by
    simp only [A]; rw [th_mul, th_P, hX, hB]; linear_combination (P 1 24) * hO
  have hA0 : ∀ m, 0 ≤ coeff m A := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      cases m with
      | zero =>
        have : coeff 0 A = 1 := by
          simp only [A]; rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, P_zero]; simp
        rw [this]; norm_num
      | succ m =>
        have h := congrArg (coeff (m+1)) hA
        rw [coeff_th, coeff_mul (φ := B), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at h
        have h0 : coeff 0 B = 0 := by simp [B]
        rw [h0, zero_mul, add_zero] at h
        have h1 : 0 ≤ ((m+1 : ℕ):ℤ) * coeff (m+1) A := by
          rw [h]; refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (ih _ (by omega))
          have := S_one_pos (i+1) (by omega)
          simp only [B, coeff_mk]; rw [if_neg (by omega)]; omega
        exact nonneg_of_mul_nonneg_right h1 (by positivity)
  have := hA0 (n+1)
  simp only [A] at this
  rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul] at this
  omega

theorem Rm_nonneg (n : ℕ) : 0 ≤ coeff n Rm := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [Rm_zero]; norm_num
    | succ n =>
      have h := Rm_rec n
      have : 0 ≤ ((n:ℤ)+1) * coeff (n+1) Rm := by
        rw [h, ← Finset.sum_neg_distrib]; refine Finset.sum_nonneg fun i _ => ?_
        have h1 : 0 ≤ - S (-1) (i+1) := by
          rw [S, neg_neg]; exact Finset.sum_nonneg fun d _ => by simp
        have h2 := ih (n-i) (by omega)
        have := mul_nonneg h1 h2
        linarith
      exact nonneg_of_mul_nonneg_right this (by positivity)

theorem mul_nn {f g : ℤ⟦X⟧} (hf : ∀ n, 0 ≤ coeff n f) (hg : ∀ n, 0 ≤ coeff n g) (n : ℕ) :
    0 ≤ coeff n (f * g) := by
  rw [coeff_mul]; exact Finset.sum_nonneg fun x _ => mul_nonneg (hf _) (hg _)

theorem Nj_nonneg (n : ℕ) : 0 ≤ coeff n Nj := by
  have h4 : ∀ n, 0 ≤ coeff n E4 := fun n => by
    rw [E4, coeff_mk]; split_ifs
    · norm_num
    · positivity
  rw [Nj, show E4 ^ 3 = E4 * E4 * E4 by ring]
  exact mul_nn (mul_nn (mul_nn h4 h4) h4) Rm_nonneg n

/-- coefficients of a series with a simple pole -/
theorem coeff_pole (F : L) (f : ℤ⟦X⟧) (h : F * emb X = emb f) (n : ℤ) : F.coeff n = (emb f).coeff (n+1) := by
  rw [← h, emb_X]
  have := HahnSeries.coeff_mul_single_add (r := (1:ℚ)) (x := F) (a := n) (b := 1)
  rw [mul_one] at this; exact this.symm

theorem T_mul_X : T * emb X = emb (R 24) := by
  have h := emb_ne u_ne
  have h3 : emb u * emb (R 24) = emb X := by
    rw [← map_mul, u, mul_assoc, P_mul_R, mul_one]
  rw [T, ← h3, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

theorem emb_int (f : ℤ⟦X⟧) (n : ℤ) : (emb f).coeff n = ((if n < 0 then 0 else coeff n.toNat f : ℤ) : ℚ) := by
  split_ifs with h
  · rw [emb_coeff_neg _ _ h]; simp
  · lift n to ℕ using by omega
    rw [emb_coeff]; simp

theorem const_coeff (c : ℚ) (n : ℤ) : (c • (1:L)).coeff n = if n = 0 then c else 0 := by
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_one]; split_ifs <;> simp

/-- The Moonshine module with an involution of class 2B: partition function `j - 744`, trace function
`t + 24 = q⁻¹ + 276 q - 2048 q² + …`, twisted module with character `24 + 4096 (s + 24 s² + …)`. -/
def numerical_one : Numerical 1 where
  dimV n := ((if n + 1 < 0 then 0 else coeff (n+1).toNat Nj) - (if n = 0 then 744 else 0)).toNat
  a := Finsupp.single 1 1 + Finsupp.single 0 (-744)
  part n := by
    have h1 : polyJ (Finsupp.single 1 1 + Finsupp.single 0 (-744)) = j + (-744:ℚ) • (1:L) := by
      rw [polyJ, Finsupp.sum_add_index' (by simp) (by intros; rw [add_smul]), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp)]; simp
    have hnn : 0 ≤ (if n + 1 < 0 then 0 else coeff (n+1).toNat Nj) - (if n = 0 then 744 else 0) := by
      split_ifs with h h2 h2
      · omega
      · norm_num
      · rw [h2]; norm_num; rw [nj_1]
      · have := Nj_nonneg (n+1).toNat; omega
    rw [h1, HahnSeries.coeff_add, coeff_pole j Nj j_mul_X, emb_int, const_coeff]
    have := Int.toNat_of_nonneg hnn
    rw [← Int.cast_natCast, this]; push_cast; split_ifs <;> norm_num <;> ring
  dim_low n hn := by
    push_cast at hn
    rw [if_pos (by omega), if_neg (by omega)]; rfl
  dim_vac i hi := by
    interval_cases i
    · norm_num [nj_0, vd_0]
    · norm_num [nj_1, vd_1]
  tr n := (if n + 1 < 0 then 0 else coeff (n+1).toNat (R 24)) + (if n = 0 then 24 else 0)
  tr_low n hn := by
    push_cast at hn
    rw [if_pos (by omega), if_neg (by omega)]; rfl
  tr_vac i hi := by
    interval_cases i
    · norm_num [r_0, vd_0]
    · norm_num [r_1, vd_1]
  tw m := ((if m < 0 then 0 else 4096 * coeff m.toNat u) + (if m = 0 then 24 else 0)).toNat
  modular := by
    left
    refine ⟨Finsupp.single 1 1 + Finsupp.single 0 24, fun n => ?_, fun m => ?_⟩
    · have h1 : polyT (Finsupp.single 1 1 + Finsupp.single 0 24) = T + (24:ℚ) • (1:L) := by
        rw [polyT, Finsupp.sum_add_index' (by simp) (by intros; rw [add_smul]), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp)]; simp
      rw [h1, HahnSeries.coeff_add, coeff_pole T _ T_mul_X, emb_int, const_coeff]
      push_cast; split_ifs <;> norm_num
    · have h1 : polyT' (Finsupp.single 1 1 + Finsupp.single 0 24) = (4096:ℚ) • emb u + (24:ℚ) • (1:L) := by
        rw [polyT', Finsupp.sum_add_index' (by simp) (by intros; rw [add_mul, add_smul]),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]; simp [T]
      have hu : ∀ n, 0 ≤ coeff n u := fun n => by
        cases n with
        | zero => simp [u]
        | succ n => rw [u, coeff_succ_X_mul]; exact P_nonneg 24 n
      have hnn : 0 ≤ (if m < 0 then 0 else 4096 * coeff m.toNat u) + (if m = 0 then 24 else 0) := by
        have := hu m.toNat
        split_ifs <;> omega
      rw [h1, HahnSeries.coeff_add, HahnSeries.coeff_smul, emb_int, const_coeff]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]; push_cast; split_ifs <;> norm_num
  mono m := by
    have hu : ∀ n, 0 ≤ coeff n u := fun n => by
      cases n with
      | zero => simp [u]
      | succ n => rw [u, coeff_succ_X_mul]; exact P_nonneg 24 n
    apply Int.toNat_le_toNat
    rcases lt_or_ge m 0 with h | h
    · rw [if_pos h, if_neg (by omega)]
      have := hu (m+2).toNat
      split_ifs <;> omega
    · lift m to ℕ using h
      rcases m with _ | m
      · have e2 : coeff 2 u = 24 := by
          rw [show (2:ℕ) = 1+1 from rfl, u, coeff_succ_X_mul, e_1]
        have e0 : coeff 0 u = 0 := by simp [u]
        norm_num [e2, e0]
      · have h1 := P_mono m
        have h2 := P_mono (m+1)
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [show ((m+1:ℕ):ℤ).toNat = m+1 by omega, show (((m+1:ℕ):ℤ)+2).toNat = (m+2)+1 by omega, u,
          coeff_succ_X_mul, coeff_succ_X_mul]
        rw [show m + 1 + 1 = m + 2 by ring] at h2
        omega

/-- The numerical hypotheses of the theorem are consistent with each other (at k = 1). -/
theorem numerical_consistent : Nonempty (Numerical 1) := ⟨numerical_one⟩

end

end Extremal

#print axioms Extremal.no_monster
#print axioms Extremal.numerical_consistent
