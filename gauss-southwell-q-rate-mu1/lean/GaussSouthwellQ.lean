import Mathlib

open Finset Function

namespace GSQ

variable {n : ℕ}

/-- Coordinate descent lemma from partial derivatives and coordinate-wise Lipschitz partials. -/
theorem descent (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → Fin n → ℝ) (L : ℝ)
    (hpart : ∀ x i, HasDerivAt (fun t => f (update x i t)) (g x i) (x i))
    (hlip : ∀ x i t, |g (update x i (x i + t)) i - g x i| ≤ L * |t|)
    (y : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    f (update y i (y i + t)) ≤ f y + g y i * t + L / 2 * t ^ 2 := by
  let ψ : ℝ → ℝ := fun s => f (update y i (y i + s)) - g y i * s - L / 2 * s ^ 2
  have hψ : ∀ s, HasDerivAt ψ (g (update y i (y i + s)) i - g y i - L * s) s := by
    intro s
    have h0 := hpart (update y i (y i + s)) i
    simp only [update_self, update_idem] at h0
    have h1 : HasDerivAt (fun s : ℝ => y i + s) 1 s := by
      simpa using (hasDerivAt_id s).const_add (y i)
    have h2 := h0.comp s h1
    have h3 : HasDerivAt (fun s : ℝ => g y i * s) (g y i) s := by
      simpa using (hasDerivAt_id s).const_mul (g y i)
    have h4 : HasDerivAt (fun s : ℝ => L / 2 * s ^ 2) (L * s) s := by
      have := (hasDerivAt_pow 2 s).const_mul (L / 2)
      convert this using 1; push_cast; ring
    have := (h2.sub h3).sub h4
    convert this using 1
    · funext u; simp [ψ, Function.comp_def]
    · ring
  have hψ0 : ψ 0 = f y := by simp [ψ]
  have key : ψ t ≤ ψ 0 := by
    rcases lt_trichotomy t 0 with ht | ht | ht
    · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope ψ _ ht
        (fun s _ => (hψ s).continuousAt.continuousWithinAt) (fun s _ => hψ s)
      have hl := hlip y i c
      have hpos : 0 ≤ g (update y i (y i + c)) i - g y i - L * c := by
        rw [abs_of_neg hc.2] at hl
        have := neg_abs_le (g (update y i (y i + c)) i - g y i)
        nlinarith
      rw [hcd] at hpos
      have hden : 0 < 0 - t := by linarith
      rw [le_div_iff₀ hden] at hpos
      linarith
    · simp [ht]
    · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope ψ _ ht
        (fun s _ => (hψ s).continuousAt.continuousWithinAt) (fun s _ => hψ s)
      have hl := hlip y i c
      have hneg : g (update y i (y i + c)) i - g y i - L * c ≤ 0 := by
        rw [abs_of_pos hc.1] at hl
        have := le_abs_self (g (update y i (y i + c)) i - g y i)
        nlinarith
      rw [hcd] at hneg
      rw [div_le_iff₀ (by linarith)] at hneg
      linarith
  rw [hψ0] at key
  simp only [ψ] at key
  linarith


theorem sum_upd (φ : Fin n → ℝ → ℝ) (S : Fin n → ℝ) (i : Fin n) (v : ℝ) :
    ∑ j, φ j (update S i v j) = ∑ j, φ j (S j) - φ i (S i) + φ i v := by
  have : ∑ j, φ j (update S i v j) - ∑ j, φ j (S j) = φ i v - φ i (S i) := by
    rw [← sum_sub_distrib, sum_eq_single i]
    · simp
    · intro j _ hj; simp [update_of_ne hj]
    · simp
  linarith

/-- Expected value of `f` when each coordinate `i ∈ l` is set to `x i + z i` with weight
`(1 + d i / z i) / 2` and to `x i - z i` with weight `(1 - d i / z i) / 2`. -/
noncomputable def Ex (f : (Fin n → ℝ) → ℝ) (x d z : Fin n → ℝ) : List (Fin n) → (Fin n → ℝ) → ℝ
  | [], y => f y
  | i :: l, y => (1 + d i / z i) / 2 * Ex f x d z l (update y i (x i + z i))
      + (1 - d i / z i) / 2 * Ex f x d z l (update y i (x i - z i))

/-- Coordinates in `l` moved to `x + d`. -/
def setL (x d : Fin n → ℝ) (l : List (Fin n)) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun j => if j ∈ l then x j + d j else y j

theorem setL_update (x d : Fin n → ℝ) (l : List (Fin n)) (y : Fin n → ℝ) (i : Fin n)
    (hi : i ∉ l) (v : ℝ) : setL x d l (update y i v) = update (setL x d l y) i v := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [setL, hi]
  · simp [setL, update_of_ne hj]

theorem Ex_upper (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → Fin n → ℝ) (L : ℝ)
    (hpart : ∀ x i, HasDerivAt (fun t => f (update x i t)) (g x i) (x i))
    (hlip : ∀ x i t, |g (update x i (x i + t)) i - g x i| ≤ L * |t|)
    (x d z : Fin n → ℝ) (hz : ∀ i, |d i| ≤ z i) (hz0 : ∀ i, 0 < z i) :
    ∀ l : List (Fin n), l.Nodup → ∀ y,
      Ex f x d z l y ≤ f (setL x d l y) + L / 2 * ∑ i ∈ l.toFinset, (z i ^ 2 - d i ^ 2) := by
  intro l
  induction l with
  | nil =>
    intro _ y
    have : setL x d [] y = y := by funext j; simp [setL]
    simp [Ex, this]
  | cons i l ih =>
    intro hnd y
    have hi : i ∉ l := (List.nodup_cons.1 hnd).1
    have hl := (List.nodup_cons.1 hnd).2
    set w := setL x d (i :: l) y with hw
    have hwi : w i = x i + d i := by simp [hw, setL]
    have hsw : ∀ v, update (setL x d l y) i v = update w i v := by
      intro v; funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hw, setL, hj]
    have e1 : ∀ s, f (setL x d l (update y i (x i + s))) = f (update w i (w i + (s - d i))) := by
      intro s; rw [setL_update x d l y i hi, hsw, hwi]; ring_nf
    have hp : 0 ≤ (1 + d i / z i) / 2 ∧ 0 ≤ (1 - d i / z i) / 2 := by
      have h1 := hz i; have h2 := hz0 i
      have : |d i / z i| ≤ 1 := by
        rw [abs_div, abs_of_pos h2, div_le_one h2]; exact h1
      constructor <;> [linarith [neg_abs_le (d i / z i)]; linarith [le_abs_self (d i / z i)]]
    have A := ih hl (update y i (x i + z i))
    have B := ih hl (update y i (x i - z i))
    have e2 : update y i (x i - z i) = update y i (x i + (-z i)) := by ring_nf
    rw [e1] at A
    rw [e2, e1] at B
    have DA := descent f g L hpart hlip w i (z i - d i)
    have DB := descent f g L hpart hlip w i (-z i - d i)
    simp only [Ex]
    rw [List.toFinset_cons, sum_insert (by simpa using hi)]
    set S := ∑ i ∈ l.toFinset, (z i ^ 2 - d i ^ 2)
    have hzz : (1 + d i / z i) / 2 * (z i - d i) + (1 - d i / z i) / 2 * (-z i - d i) = 0 := by
      field_simp [(hz0 i).ne']; ring
    have hzz2 : (1 + d i / z i) / 2 * (z i - d i) ^ 2 + (1 - d i / z i) / 2 * (-z i - d i) ^ 2
        = z i ^ 2 - d i ^ 2 := by
      field_simp [(hz0 i).ne']; ring
    have hsum : (1 + d i / z i) / 2 + (1 - d i / z i) / 2 = 1 := by ring
    calc (1 + d i / z i) / 2 * Ex f x d z l (update y i (x i + z i))
          + (1 - d i / z i) / 2 * Ex f x d z l (update y i (x i - z i))
        ≤ (1 + d i / z i) / 2 * (f w + g w i * (z i - d i) + L / 2 * (z i - d i) ^ 2 + L / 2 * S)
          + (1 - d i / z i) / 2 * (f w + g w i * (-z i - d i) + L / 2 * (-z i - d i) ^ 2 + L / 2 * S) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (by linarith) hp.1
          · rw [e2]; exact mul_le_mul_of_nonneg_left (by linarith) hp.2
      _ = f w + L / 2 * (z i ^ 2 - d i ^ 2 + S) := by
          linear_combination (f w + L / 2 * S) * hsum + g w i * hzz + L / 2 * hzz2


theorem setL_cons (x d : Fin n → ℝ) (l : List (Fin n)) (y : Fin n → ℝ) (i : Fin n) :
    setL x d (i :: l) y = update (setL x d l y) i (x i + d i) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [setL]
  · simp [setL, hj, update_of_ne hj]

theorem Ex_lower (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → Fin n → ℝ) (μ : ℝ)
    (hsc : ∀ x y, f x + ∑ j, g x j * (y j - x j) + μ / 2 * (∑ j, |y j - x j|) ^ 2 ≤ f y)
    (x d z : Fin n → ℝ) (hz : ∀ i, |d i| ≤ z i) (hz0 : ∀ i, 0 < z i) :
    ∀ l : List (Fin n), l.Nodup → ∀ y,
      f x + ∑ j, g x j * (setL x d l y j - x j)
        + μ / 2 * (∑ j, (if j ∈ l then z j else |y j - x j|)) ^ 2 ≤ Ex f x d z l y := by
  intro l
  induction l with
  | nil =>
    intro _ y
    have : setL x d [] y = y := by funext j; simp [setL]
    simpa [Ex, this] using hsc x y
  | cons i l ih =>
    intro hnd y
    have hi : i ∉ l := (List.nodup_cons.1 hnd).1
    have hl := (List.nodup_cons.1 hnd).2
    set S := setL x d l y
    have hP : ∀ s, |s| = z i → ∑ j, (if j ∈ l then z j else |update y i (x i + s) j - x j|)
        = ∑ j, (if j ∈ i :: l then z j else |y j - x j|) := by
      intro s hs
      apply sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst hj; simp [hi, hs]
      · simp [update_of_ne hj, hj]
    have hlin : ∀ v, ∑ j, g x j * (setL x d l (update y i v) j - x j)
        = ∑ j, g x j * (S j - x j) - g x i * (S i - x i) + g x i * (v - x i) := by
      intro v
      rw [setL_update x d l y i hi]
      exact sum_upd (fun j u => g x j * (u - x j)) S i v
    have hlin2 : ∑ j, g x j * (setL x d (i :: l) y j - x j)
        = ∑ j, g x j * (S j - x j) - g x i * (S i - x i) + g x i * (x i + d i - x i) := by
      rw [setL_cons]; exact sum_upd (fun j u => g x j * (u - x j)) S i _
    have A := ih hl (update y i (x i + z i))
    have B := ih hl (update y i (x i + (-z i)))
    rw [hP _ (abs_of_pos (hz0 i)), hlin] at A
    rw [hP _ (by rw [abs_neg, abs_of_pos (hz0 i)]), hlin] at B
    have e2 : x i - z i = x i + (-z i) := by ring
    have hp : 0 ≤ (1 + d i / z i) / 2 ∧ 0 ≤ (1 - d i / z i) / 2 := by
      have h1 := hz i; have h2 := hz0 i
      have : |d i / z i| ≤ 1 := by
        rw [abs_div, abs_of_pos h2, div_le_one h2]; exact h1
      constructor <;> [linarith [neg_abs_le (d i / z i)]; linarith [le_abs_self (d i / z i)]]
    simp only [Ex]
    rw [hlin2, e2]
    set Q := ∑ j, (if j ∈ i :: l then z j else |y j - x j|)
    set R := ∑ j, g x j * (S j - x j) - g x i * (S i - x i)
    have hzz : (1 + d i / z i) / 2 * (x i + z i - x i) + (1 - d i / z i) / 2 * (x i + -z i - x i)
        = x i + d i - x i := by field_simp [(hz0 i).ne']; ring
    have hsum : (1 + d i / z i) / 2 + (1 - d i / z i) / 2 = 1 := by ring
    have := add_le_add (mul_le_mul_of_nonneg_left A hp.1) (mul_le_mul_of_nonneg_left B hp.2)
    have hzi : z i * (z i)⁻¹ = 1 := mul_inv_cancel₀ (hz0 i).ne'
    linear_combination this + (f x + R + μ / 2 * Q ^ 2) * hsum + g x i * hzz - 2 * g x i * d i * hzi

/-- The randomised lower bound on the Bregman gap (the one probabilistic step, as a finite average). -/
theorem gap_lower (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → Fin n → ℝ) (L μ : ℝ)
    (hpart : ∀ x i, HasDerivAt (fun t => f (update x i t)) (g x i) (x i))
    (hlip : ∀ x i t, |g (update x i (x i + t)) i - g x i| ≤ L * |t|)
    (hsc : ∀ x y, f x + ∑ j, g x j * (y j - x j) + μ / 2 * (∑ j, |y j - x j|) ^ 2 ≤ f y)
    (x d z : Fin n → ℝ) (hz : ∀ i, |d i| ≤ z i) (hz0 : ∀ i, 0 < z i) :
    μ / 2 * (∑ j, z j) ^ 2 ≤ f (x + d) - f x - ∑ j, g x j * d j + L / 2 * ∑ j, (z j ^ 2 - d j ^ 2) := by
  have hnd := List.nodup_finRange n
  have U := Ex_upper f g L hpart hlip x d z hz hz0 _ hnd x
  have V := Ex_lower f g μ hsc x d z hz hz0 _ hnd x
  have hs : setL x d (List.finRange n) x = x + d := by funext j; simp [setL]
  rw [hs] at U V
  simp only [List.mem_finRange, if_true, Pi.add_apply, add_sub_cancel_left] at V
  have ht : (List.finRange n).toFinset = univ := by ext; simp
  rw [ht] at U
  linarith


/-- The composite objective `F = f + ∑ G i`. -/
def Fobj (f : (Fin n → ℝ) → ℝ) (G : Fin n → ℝ → ℝ) (v : Fin n → ℝ) : ℝ := f v + ∑ i, G i (v i)

/-- `μ₁ ≤ L / n`: the `d = 0` case of the randomised bound. -/
theorem mu_le (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → Fin n → ℝ) (L μ : ℝ)
    (hpart : ∀ x i, HasDerivAt (fun t => f (update x i t)) (g x i) (x i))
    (hlip : ∀ x i t, |g (update x i (x i + t)) i - g x i| ≤ L * |t|)
    (hsc : ∀ x y, f x + ∑ j, g x j * (y j - x j) + μ / 2 * (∑ j, |y j - x j|) ^ 2 ≤ f y)
    (hn : 0 < n) : μ * n ≤ L := by
  have := gap_lower f g L μ hpart hlip hsc 0 0 (fun _ => 1) (by simp) (by simp)
  simp at this
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  nlinarith

/-- **Main theorem.** One step of proximal coordinate descent with the GS-q rule contracts the
gap to any feasible point by the factor `1 - μ₁ / L`. -/
theorem gsq_step (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → Fin n → ℝ) (L μ : ℝ)
    (hL : 0 < L) (hμ : 0 < μ)
    (hpart : ∀ x i, HasDerivAt (fun t => f (update x i t)) (g x i) (x i))
    (hlip : ∀ x i t, |g (update x i (x i + t)) i - g x i| ≤ L * |t|)
    (hsc : ∀ x y, f x + ∑ j, g x j * (y j - x j) + μ / 2 * (∑ j, |y j - x j|) ^ 2 ≤ f y)
    (C : Fin n → Set ℝ) (hC : ∀ i, Convex ℝ (C i)) (G : Fin n → ℝ → ℝ)
    (hG : ∀ i, ConvexOn ℝ (C i) (G i))
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ C i) (i0 : Fin n) (t0 : ℝ)
    (hgsq : ∀ j s, x j + s ∈ C j →
      g x i0 * t0 + L / 2 * t0 ^ 2 + G i0 (x i0 + t0) - G i0 (x i0)
        ≤ g x j * s + L / 2 * s ^ 2 + G j (x j + s) - G j (x j))
    (y : Fin n → ℝ) (hy : ∀ i, y i ∈ C i) :
    Fobj f G (update x i0 (x i0 + t0)) - Fobj f G y ≤ (1 - μ / L) * (Fobj f G x - Fobj f G y) := by
  have hn : 0 < n := Fin.pos i0
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hmu := mu_le f g L μ hpart hlip hsc hn
  set Q := g x i0 * t0 + L / 2 * t0 ^ 2 + G i0 (x i0 + t0) - G i0 (x i0) with hQ
  have hQ0 : Q ≤ 0 := by simpa using hgsq i0 0 (by simpa using hx i0)
  set ρ := μ / L with hρ
  have hρpos : 0 < ρ := div_pos hμ hL
  have hnρ : n * ρ ≤ 1 := by rw [hρ, mul_div_assoc', div_le_one hL]; linarith
  have hρ1 : ρ ≤ 1 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hLρ : L * ρ = μ := by rw [hρ]; field_simp
  -- descent
  have hdesc : Fobj f G (update x i0 (x i0 + t0)) ≤ Fobj f G x + Q := by
    have h1 := descent f g L hpart hlip x i0 t0
    have h2 := sum_upd (fun j v => G j v) x i0 (x i0 + t0)
    simp only [Fobj, hQ]
    linarith
  set h := Fobj f G x - Fobj f G y with hh
  set d : Fin n → ℝ := fun i => y i - x i with hd
  set D := ∑ i, |d i| with hD
  -- key claim: ρ * h ≤ -Q
  suffices key : ρ * h ≤ -Q by nlinarith
  by_cases hD0 : D = 0
  · have hd0 : ∀ i, d i = 0 := by
      intro i
      have := (sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (d j))).1 hD0 i (mem_univ _)
      exact abs_eq_zero.1 this
    have hyx : y = x := by funext i; have := hd0 i; simp [hd] at this; linarith
    have : h = 0 := by simp [hh, hyx]
    rw [this]; linarith
  have hDpos : 0 < D := lt_of_le_of_ne (sum_nonneg fun j _ => abs_nonneg _) (Ne.symm hD0)
  -- choose T
  set φ : ℝ → ℝ := fun T => ∑ i, max ρ (|d i| / T) with hφ
  have hDle : D ≤ D / ρ := by rw [le_div_iff₀ hρpos]; nlinarith
  have hcont : ContinuousOn φ (Set.Icc D (D / ρ)) := by
    apply continuousOn_finsetSum
    intro i _
    apply ContinuousOn.sup continuousOn_const
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro T hT; exact (lt_of_lt_of_le hDpos hT.1).ne'
  have hφD : 1 ≤ φ D := by
    have : ∑ i, |d i| / D ≤ φ D := sum_le_sum fun i _ => le_max_right _ _
    rw [← sum_div, ← hD, div_self hD0] at this; exact this
  have hφD' : φ (D / ρ) ≤ 1 := by
    have : ∀ i, max ρ (|d i| / (D / ρ)) = ρ := by
      intro i; apply max_eq_left
      rw [div_div_eq_mul_div, div_le_iff₀ hDpos]
      have : |d i| ≤ D := single_le_sum (f := fun j => |d j|) (fun j _ => abs_nonneg _) (mem_univ i)
      nlinarith
    simp only [hφ, this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith
  obtain ⟨T, hT, hφT⟩ := intermediate_value_Icc' hDle hcont ⟨hφD', hφD⟩
  have hTpos : 0 < T := lt_of_lt_of_le hDpos hT.1
  set w : Fin n → ℝ := fun i => max ρ (|d i| / T) with hw
  have hwsum : ∑ i, w i = 1 := hφT
  have hwρ : ∀ i, ρ ≤ w i := fun i => le_max_left _ _
  have hwpos : ∀ i, 0 < w i := fun i => lt_of_lt_of_le hρpos (hwρ i)
  set z : Fin n → ℝ := fun i => T * w i with hz
  have hzd : ∀ i, |d i| ≤ z i := by
    intro i
    have : |d i| / T ≤ w i := le_max_right _ _
    rw [div_le_iff₀ hTpos] at this; simp only [hz]; linarith
  have hzpos : ∀ i, 0 < z i := fun i => mul_pos hTpos (hwpos i)
  have hgap := gap_lower f g L μ hpart hlip hsc x d z hzd hzpos
  have hzsum : ∑ j, z j = T := by simp only [hz]; rw [← mul_sum, hwsum, mul_one]
  have hterm : ∀ i, L * (z i ^ 2 - d i ^ 2) = μ * (T ^ 2 * w i) - μ * (d i ^ 2 / w i) := by
    intro i
    have hwi := (hwpos i).ne'
    by_cases hc : ρ ≤ |d i| / T
    · have hwe : w i = |d i| / T := max_eq_right hc
      have hze : z i = |d i| := by simp only [hz, hwe]; field_simp
      have : z i ^ 2 = d i ^ 2 := by rw [hze, sq_abs]
      have e : T ^ 2 * w i = d i ^ 2 / w i := by
        rw [eq_div_iff hwi]; rw [← this]; simp only [hz]; ring
      rw [this, e]; ring
    · have hwe : w i = ρ := max_eq_left (le_of_lt (not_le.1 hc))
      simp only [hz]; rw [hwe]; rw [← hLρ]; field_simp
  have hB : μ / 2 * ∑ i, d i ^ 2 / w i ≤ f (x + d) - f x - ∑ j, g x j * d j := by
    have e1 : L / 2 * ∑ j, (z j ^ 2 - d j ^ 2) = μ / 2 * T ^ 2 - μ / 2 * ∑ i, d i ^ 2 / w i := by
      rw [mul_sum]
      have : ∀ j, L / 2 * (z j ^ 2 - d j ^ 2) = (μ / 2) * (T ^ 2 * w j) - μ / 2 * (d j ^ 2 / w j) := by
        intro j; have := hterm j; linarith
      rw [sum_congr rfl fun j _ => this j, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hwsum,
        mul_sum]
      ring
    rw [hzsum] at hgap; linarith
  -- per-coordinate bound
  have hcoord : ∀ i, -(g x i * d i + G i (y i) - G i (x i)) ≤ w i * (-Q) / ρ + μ * d i ^ 2 / (2 * w i) := by
    intro i
    set β := ρ / w i with hβ
    have hβpos : 0 < β := div_pos hρpos (hwpos i)
    have hβ1 : β ≤ 1 := by rw [hβ, div_le_one (hwpos i)]; exact hwρ i
    have hmem : x i + β * d i ∈ C i := by
      have := (hC i) (hx i) (hy i) (by linarith : (0:ℝ) ≤ 1 - β) hβpos.le (by ring)
      convert this using 1; simp only [hd, smul_eq_mul]; ring
    have hconv : G i (x i + β * d i) ≤ (1 - β) * G i (x i) + β * G i (y i) := by
      have := (hG i).2 (hx i) (hy i) (by linarith : (0:ℝ) ≤ 1 - β) hβpos.le (by ring)
      simp only [smul_eq_mul] at this
      convert this using 2; simp only [hd]; ring
    have hq := hgsq i (β * d i) hmem
    -- β θ ≤ -Q + L/2 β² d²
    have h1 : β * (-(g x i * d i + G i (y i) - G i (x i))) ≤ -Q + L / 2 * (β * d i) ^ 2 := by
      nlinarith
    have hwi := (hwpos i).ne'
    have e : w i * (-Q) / ρ + μ * d i ^ 2 / (2 * w i) = (-Q + L / 2 * (β * d i) ^ 2) / β := by
      rw [hβ]; rw [← hLρ]; field_simp
    rw [e, le_div_iff₀ hβpos]; linarith
  have hsumθ : ∑ i, -(g x i * d i + G i (y i) - G i (x i)) ≤ (-Q) / ρ + μ / 2 * ∑ i, d i ^ 2 / w i := by
    calc _ ≤ ∑ i, (w i * (-Q) / ρ + μ * d i ^ 2 / (2 * w i)) := sum_le_sum fun i _ => hcoord i
      _ = (∑ i, w i) * (-Q) / ρ + μ / 2 * ∑ i, d i ^ 2 / w i := by
          rw [sum_add_distrib, sum_mul, sum_div, mul_sum]
          congr 1; apply sum_congr rfl; intro i _; field_simp
      _ = _ := by rw [hwsum, one_mul]
  have hxd : x + d = y := by funext i; simp [hd]
  rw [hxd] at hB
  have hhθ : h = ∑ i, -(g x i * d i + G i (y i) - G i (x i)) - (f y - f x - ∑ j, g x j * d j) := by
    simp only [hh, Fobj]
    rw [show ∑ i, -(g x i * d i + G i (y i) - G i (x i))
        = -∑ i, g x i * d i - ∑ i, G i (y i) + ∑ i, G i (x i) by
      rw [← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl; intro i _; ring]
    ring
  have : h ≤ (-Q) / ρ := by linarith
  rw [div_eq_mul_inv] at this
  have := mul_le_mul_of_nonneg_left this hρpos.le
  rw [show ρ * (-Q * ρ⁻¹) = -Q by field_simp] at this
  linarith


/-- **Corollary (k steps).** Every sequence of GS-q steps satisfies
`F(x_k) - F(y) ≤ (1 - μ₁/L)^k (F(x_0) - F(y))` for every feasible `y`, in particular `y = x*`. -/
theorem gsq_rate (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → Fin n → ℝ) (L μ : ℝ)
    (hL : 0 < L) (hμ : 0 < μ)
    (hpart : ∀ x i, HasDerivAt (fun t => f (update x i t)) (g x i) (x i))
    (hlip : ∀ x i t, |g (update x i (x i + t)) i - g x i| ≤ L * |t|)
    (hsc : ∀ x y, f x + ∑ j, g x j * (y j - x j) + μ / 2 * (∑ j, |y j - x j|) ^ 2 ≤ f y)
    (C : Fin n → Set ℝ) (hC : ∀ i, Convex ℝ (C i)) (G : Fin n → ℝ → ℝ)
    (hG : ∀ i, ConvexOn ℝ (C i) (G i))
    (xs : ℕ → Fin n → ℝ) (hx0 : ∀ i, xs 0 i ∈ C i)
    (hstep : ∀ k, ∃ i0 t0, xs (k + 1) = update (xs k) i0 (xs k i0 + t0) ∧ xs k i0 + t0 ∈ C i0 ∧
      ∀ j s, xs k j + s ∈ C j →
        g (xs k) i0 * t0 + L / 2 * t0 ^ 2 + G i0 (xs k i0 + t0) - G i0 (xs k i0)
          ≤ g (xs k) j * s + L / 2 * s ^ 2 + G j (xs k j + s) - G j (xs k j))
    (y : Fin n → ℝ) (hy : ∀ i, y i ∈ C i) (k : ℕ) :
    Fobj f G (xs k) - Fobj f G y ≤ (1 - μ / L) ^ k * (Fobj f G (xs 0) - Fobj f G y) := by
  have hfeas : ∀ k i, xs k i ∈ C i := by
    intro k
    induction k with
    | zero => exact hx0
    | succ k ih =>
      intro i
      obtain ⟨i0, t0, he, hm, _⟩ := hstep k
      rw [he]
      by_cases hi : i = i0
      · subst hi; simpa using hm
      · rw [update_of_ne hi]; exact ih i
  have hρ : 0 ≤ 1 - μ / L := by
    obtain ⟨i0, -, -, -, -⟩ := hstep 0
    have hn : 0 < n := Fin.pos i0
    have := mu_le f g L μ hpart hlip hsc hn
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [sub_nonneg, div_le_one hL]; nlinarith
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨i0, t0, he, hm, hq⟩ := hstep k
    have := gsq_step f g L μ hL hμ hpart hlip hsc C hC G hG (xs k) (hfeas k) i0 t0 hq y hy
    rw [← he] at this
    calc _ ≤ (1 - μ / L) * (Fobj f G (xs k) - Fobj f G y) := this
      _ ≤ (1 - μ / L) * ((1 - μ / L) ^ k * (Fobj f G (xs 0) - Fobj f G y)) :=
          mul_le_mul_of_nonneg_left ih hρ
      _ = _ := by ring

end GSQ

#print axioms GSQ.gsq_step
#print axioms GSQ.gsq_rate
