/-
# Signs and integrality of the h-coefficients of Ψ_n
(Martin–Morin–Wagner, arXiv:math/0609339, Conjectures 6 and 7)

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0.

Main theorems: `MMW.conjecture6`, `MMW.conjecture7`, `MMW.conjecture7_strong`, and the link
`MMW.Link.xi_unique`. Nothing is assumed.

## How Ψ_n is represented

The ring of symmetric functions over ℚ is the polynomial ring in h_1, h_2, … (the h_i are
algebraically independent generators), so writing Ψ_n in the h-basis means writing it as a
polynomial in independent variables h_i. Here `R = MvPolynomial ℕ ℚ` with `h_i = X i`.
The power sums are then the unique polynomials in the h_i satisfying Newton's identities
`r h_r = Σ_{i=1}^r p_i h_{r-i}`; they are defined by `Σ_r p_r u^{r-1} = H'(u)/H(u)` with
`H(u) = Σ h_i u^i`, and `MMW.newton` checks Newton's identities. With these `p_r`,
`Ψc n a b = Σ_{λ ⊢ n} ψ(λ, a, b) p_λ / z_λ` is the coefficient of `x^a y^b` in Ψ_n, with `ψ`,
`z_λ` and `p_λ` written exactly as in the paper (`MMW.ψ`, `MMW.zz`, `MMW.pp`; partitions are
Mathlib's `Nat.Partition`). `ξ n μ i j` is the coefficient of `h_μ = ∏_k h_{μ_k}` in it
(zero when `i = 0`, since Ψ_n only has terms with `i > 0`). The link with the paper's
definition in symmetric functions is proved in the last section (`MMW.Link`), with Mathlib's
symmetric polynomials in `N` variables: the `p_r` evaluate to Mathlib's power sums `psum`
(`ev_p`), so `Σ_λ ψ(λ,i,j) p_λ/z_λ = Σ_μ ξ n μ i j h_μ` there (`psi_h_expansion`), and for
`N ≥ n` the `h_μ` (`μ ⊢ n`) are linearly independent (`hsymmPart_indep`), so `ξ` are exactly the
h-coefficients of Ψ_n (`xi_unique`).

## Proof outline (as in the write-up)

* Step 1 (`step1`): removing one part from a partition gives a recursion, and it matches the
  derivative of `G_a H L^d / d!`, so `[x^a y^b] Ψ_n = (-1)^{a+b} [u^n] G_a H L^d/d!`.
* Step 2 (`claim`): the ring map `h_i ↦ (-1)^{i+1} h_i` together with `u ↦ -u` sends `H` to
  `1 - A` and `L` to `-Λ`, where `Λ = -log(1 - A)` (defined by substitution).
* Step 3 (`NN_ΓQ`, `conjecture6`): `Γ_a (1 - A)` has nonnegative coefficients (expansion over
  tuples, averaging over the position of one entry, a binomial inequality).
* Step 4 (`EIs_Q`, `conjecture7_strong`): `e! [h^e]` of every factor is an integer
  (`A^k/k!` by the multinomial theorem; `Λ^d/d!` from the integrality of `(-log(1-x))^d/d!`).
-/
import Mathlib

section CC1
open Finset

namespace MMW

/-! ### Partitions as multisets, `z_λ`, and the recursion that removes one part -/

/-- The partitions of `n`, as multisets of parts. -/
noncomputable def Pt (n : ℕ) : Finset (Multiset ℕ) :=
  (univ : Finset (Nat.Partition n)).image Nat.Partition.parts

lemma mem_Pt {n : ℕ} {m : Multiset ℕ} : m ∈ Pt n ↔ (∀ i ∈ m, 0 < i) ∧ m.sum = n := by
  constructor
  · intro h; obtain ⟨l, -, rfl⟩ := mem_image.1 h
    exact ⟨fun i hi => l.parts_pos hi, l.parts_sum⟩
  · rintro ⟨h1, h2⟩; exact mem_image.2 ⟨⟨m, fun hi => h1 _ hi, h2⟩, mem_univ _, rfl⟩

lemma sum_partition {M : Type*} [AddCommMonoid M] (n : ℕ) (F : Multiset ℕ → M) :
    ∑ l : Nat.Partition n, F l.parts = ∑ m ∈ Pt n, F m := by
  unfold Pt
  rw [sum_image]; intro x _ y _ h; exact Nat.Partition.ext h

/-- `z_λ = ∏_k k^{m_k} m_k!`. -/
def zz (m : Multiset ℕ) : ℕ := ∏ k ∈ m.toFinset, k ^ m.count k * (m.count k).factorial

lemma zz_pos {m : Multiset ℕ} (h : ∀ i ∈ m, 0 < i) : 0 < zz m := by
  unfold zz
  refine prod_pos fun k hk => Nat.mul_pos (pow_pos (h k (Multiset.mem_toFinset.1 hk)) _)
    (Nat.factorial_pos _)

lemma zz_cons {m : Multiset ℕ} {r : ℕ} :
    zz (r ::ₘ m) = r * (m.count r + 1) * zz m := by
  unfold zz
  by_cases hr : r ∈ m
  · have ht : (r ::ₘ m).toFinset = m.toFinset := by
      ext x; simp only [Multiset.mem_toFinset, Multiset.mem_cons]; constructor
      · rintro (rfl | h) <;> assumption
      · exact Or.inr
    rw [ht, ← mul_prod_erase _ _ (Multiset.mem_toFinset.2 hr),
      ← mul_prod_erase _ _ (Multiset.mem_toFinset.2 hr)]
    rw [prod_congr rfl (g := fun k => k ^ m.count k * (m.count k).factorial)]
    · rw [Multiset.count_cons_self, pow_succ, Nat.factorial_succ]; ring
    · intro k hk
      rw [Multiset.count_cons_of_ne (ne_of_mem_erase hk)]
  · have ht : (r ::ₘ m).toFinset = insert r m.toFinset := by
      ext x; simp
    rw [ht, prod_insert (by simpa using hr), Multiset.count_cons_self,
      Multiset.count_eq_zero.2 hr]
    rw [prod_congr rfl (g := fun k => k ^ m.count k * (m.count k).factorial)]
    · simp
    · intro k hk
      have : k ≠ r := fun h => hr (h ▸ Multiset.mem_toFinset.1 hk)
      rw [Multiset.count_cons_of_ne this]

variable {S : Type*} [CommRing S] [Algebra ℚ S]

/-- `p_λ = ∏ p_{λ_k}`. -/
def pp (p : ℕ → S) (m : Multiset ℕ) : S := (m.map p).prod

/-- **Removing one part.** For any weight `W`,
`n · Σ_{λ ⊢ n} W(λ) p_λ / z_λ = Σ_{r=1}^{n} p_r Σ_{μ ⊢ n-r} W(μ ∪ {r}) p_μ / z_μ`. -/
lemma part_rec (p : ℕ → S) (W : Multiset ℕ → S) (n : ℕ) :
    (n : ℚ) • ∑ m ∈ Pt n, ((zz m : ℚ)⁻¹) • (W m * pp p m) =
      ∑ r ∈ Icc 1 n, p r * ∑ μ ∈ Pt (n - r), ((zz μ : ℚ)⁻¹) • (W (r ::ₘ μ) * pp p μ) := by
  -- right side: reindex `μ ↦ r ::ₘ μ`
  have hR : ∀ r ∈ Icc 1 n, ∑ μ ∈ Pt (n - r), ((zz μ : ℚ)⁻¹) • (W (r ::ₘ μ) * pp p μ) =
      ∑ m ∈ (Pt n).filter (fun m => r ∈ m),
        ((zz (m.erase r) : ℚ)⁻¹) • (W m * pp p (m.erase r)) := by
    intro r hr
    rw [mem_Icc] at hr
    refine sum_nbij' (fun μ => r ::ₘ μ) (fun m => m.erase r) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [mem_Pt] at hμ
      simp only [mem_filter, mem_Pt, Multiset.mem_cons, Multiset.sum_cons]
      refine ⟨⟨fun i hi => ?_, by omega⟩, Or.inl trivial⟩
      rcases hi with rfl | hi
      · omega
      · exact hμ.1 i hi
    · intro m hm
      simp only [mem_filter, mem_Pt] at hm
      rw [mem_Pt]
      refine ⟨fun i hi => hm.1.1 i (Multiset.mem_of_mem_erase hi), ?_⟩
      have := Multiset.sum_erase hm.2
      omega
    · intro μ _; simp
    · intro m hm
      simp only [mem_filter] at hm
      exact Multiset.cons_erase hm.2
    · intro μ _; simp
  -- left side: split `n = Σ_r r · m_r`
  have hL : ∀ m ∈ Pt n, (n : ℚ) • (((zz m : ℚ)⁻¹) • (W m * pp p m)) =
      ∑ r ∈ m.toFinset, p r * (((zz (m.erase r) : ℚ)⁻¹) • (W m * pp p (m.erase r))) := by
    intro m hm
    rw [mem_Pt] at hm
    have hn : (n : ℚ) = ∑ r ∈ m.toFinset, (m.count r : ℚ) * r := by
      rw [← hm.2, Finset.sum_multiset_count]; push_cast; simp [nsmul_eq_mul]
    rw [hn, sum_smul]
    refine sum_congr rfl fun r hr => ?_
    rw [Multiset.mem_toFinset] at hr
    have hm' := Multiset.cons_erase hr
    have hz : zz m = r * m.count r * zz (m.erase r) := by
      conv_lhs => rw [← hm']
      rw [zz_cons]
      congr 2
      have := Multiset.count_cons_self r (m.erase r); rw [hm'] at this; omega
    have hp : pp p m = p r * pp p (m.erase r) := by
      conv_lhs => rw [← hm']
      simp [pp]
    have hzpos : 0 < zz (m.erase r) := zz_pos fun i hi => hm.1 i (Multiset.mem_of_mem_erase hi)
    have hr0 : 0 < r := hm.1 r hr
    have hc : 0 < m.count r := Multiset.count_pos.2 hr
    rw [smul_smul, hz, hp]
    push_cast
    rw [show ((m.count r : ℚ) * r * ((r : ℚ) * m.count r * zz (m.erase r))⁻¹) =
      ((zz (m.erase r) : ℚ))⁻¹ by field_simp]
    rw [mul_smul_comm]; ring_nf
  rw [smul_sum, sum_congr rfl hL]
  rw [show (∑ r ∈ Icc 1 n, p r * ∑ μ ∈ Pt (n - r), ((zz μ : ℚ)⁻¹) • (W (r ::ₘ μ) * pp p μ)) =
    ∑ r ∈ Icc 1 n, ∑ m ∈ (Pt n).filter (fun m => r ∈ m),
      p r * (((zz (m.erase r) : ℚ)⁻¹) • (W m * pp p (m.erase r))) from
    sum_congr rfl fun r hr => by rw [hR r hr, mul_sum]]
  refine sum_comm' ?_
  · intro m r
    simp only [Multiset.mem_toFinset, mem_filter, mem_Icc, mem_Pt]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, h2⟩, h1.1 r h2, ?_⟩
      rw [← h1.2]; exact Multiset.le_sum_of_mem h2
    · rintro ⟨h1, -⟩; exact h1

end MMW
end CC1

section CC2
open Finset PowerSeries

namespace MMW

/-- The `h_i` are treated as independent variables: `R = ℚ[h_1, h_2, …]`. -/
abbrev R := MvPolynomial ℕ ℚ

/-- `h_0 = 1`, `h_i = X i`. -/
noncomputable def hh (i : ℕ) : R := if i = 0 then 1 else MvPolynomial.X i

/-- `H(u) = Σ h_i u^i`. -/
noncomputable def H : R⟦X⟧ := mk hh

lemma constantCoeff_H : constantCoeff H = ((1 : Rˣ) : R) := by
  simp [H, hh]

/-- `H'(u)/H(u) = Σ_r p_r u^{r-1}`. -/
noncomputable def Pd : R⟦X⟧ := d⁄dX H * invOfUnit H 1

lemma H_mul_inv : H * invOfUnit H 1 = 1 := mul_invOfUnit H 1 constantCoeff_H

lemma dH : d⁄dX H = Pd * H := by
  rw [Pd, mul_assoc, mul_comm (invOfUnit H 1), H_mul_inv, mul_one]

/-- The power sums `p_r` (written in the `h_i`): defined by `Σ_r p_r u^{r-1} = H'/H`,
i.e. by Newton's identities (`newton`). -/
noncomputable def p (r : ℕ) : R := if r = 0 then 0 else coeff (r - 1) Pd

lemma coeff_Pd (i : ℕ) : coeff i Pd = p (i + 1) := by simp [p]

lemma sum_Pd (X : R⟦X⟧) (n : ℕ) (hn : 1 ≤ n) :
    coeff (n - 1) (Pd * X) = ∑ r ∈ Icc 1 n, p r * coeff (n - r) X := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i Pd * coeff j X)]
  rw [Nat.succ_eq_add_one, show n - 1 + 1 = n by omega]
  refine sum_nbij' (fun i => i + 1) (fun r => r - 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_coe, mem_range, mem_Icc] at hi ⊢; omega
  · intro r hr; simp only [mem_coe, mem_range, mem_Icc] at hr ⊢; omega
  · intro i _; simp
  · intro r hr; simp only [mem_coe, mem_Icc] at hr; show r - 1 + 1 = r; omega
  · intro i hi; simp only [mem_coe, mem_range] at hi
    rw [coeff_Pd, show n - 1 - i = n - (i + 1) by omega]

/-- **Newton's identities** `r h_r = Σ_{i=1}^{r} p_i h_{r-i}`. -/
lemma newton (r : ℕ) (hr : 1 ≤ r) : (r : ℚ) • hh r = ∑ i ∈ Icc 1 r, p i * hh (r - i) := by
  have := congrArg (coeff (r - 1)) dH
  rw [coeff_derivative, sum_Pd _ _ hr, show r - 1 + 1 = r by omega] at this
  simp only [H, coeff_mk] at this
  rw [← this, Algebra.smul_def]; simp [mul_comm]; left; norm_cast; omega

lemma mul_cast (x : R) (k : ℕ) : x * (k : R) = (k : ℚ) • x := by
  rw [Algebra.smul_def, mul_comm, map_natCast]

/-- `L(u) = Σ_r p_r u^r / r` (so `L = log H`). -/
noncomputable def L : R⟦X⟧ := mk fun r => ((r : ℚ)⁻¹) • p r

lemma dL : d⁄dX L = Pd := by
  ext1 n
  rw [coeff_derivative, L, coeff_mk, coeff_Pd, show ((n : R) + 1) = ((n + 1 : ℕ) : R) by push_cast; ring,
    mul_cast, smul_smul]
  rw [show ((n + 1 : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ)⁻¹ = 1 from mul_inv_cancel₀ (by positivity), one_smul]

/-- `G_g(u) = Σ_r g(r) p_r u^r / r`. -/
noncomputable def Gs (g : ℕ → ℚ) : R⟦X⟧ := mk fun r => (g r) • coeff r L

lemma dG (g : ℕ → ℚ) (i : ℕ) : coeff i (d⁄dX (Gs g)) = (g (i + 1)) • p (i + 1) := by
  rw [coeff_derivative, Gs, coeff_mk, L, coeff_mk, smul_smul,
    show ((i : R) + 1) = ((i + 1 : ℕ) : R) by push_cast; ring, mul_cast, smul_smul]
  congr 1
  rw [mul_comm, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

noncomputable def fr (d : ℕ) : R⟦X⟧ := C (algebraMap ℚ R ((d.factorial : ℚ)⁻¹))

lemma dfr (d : ℕ) : d⁄dX (fr d) = 0 := derivative_C

lemma fr_succ (d : ℕ) : ((d + 1 : ℕ) : R⟦X⟧) * fr (d + 1) = fr d := by
  rw [fr, fr, ← map_natCast (C (R := R)), ← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul]
  congr 2
  rw [Nat.factorial_succ]; push_cast; field_simp

lemma fr_zero : fr 0 = 1 := by simp [fr]

/-- `β_d = H L^d / d!`. -/
noncomputable def β (d : ℕ) : R⟦X⟧ := fr d * H * L ^ d

lemma dβ0 : d⁄dX (β 0) = Pd * β 0 := by
  simp [β, fr_zero, dH]

lemma dβ (d : ℕ) : d⁄dX (β (d + 1)) = Pd * (β (d + 1) + β d) := by
  simp only [β, Derivation.leibniz, derivative_pow, dL, dH, dfr, smul_eq_mul, Nat.add_sub_cancel]
  rw [← fr_succ d]; ring

end MMW
end CC2

section CC3
open Finset PowerSeries

namespace MMW

lemma sum_shift (Q Y : R⟦X⟧) (n : ℕ) (hn : 1 ≤ n) :
    coeff (n - 1) (Q * Y) = ∑ r ∈ Icc 1 n, coeff (r - 1) Q * coeff (n - r) Y := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i Q * coeff j Y)]
  rw [Nat.succ_eq_add_one, show n - 1 + 1 = n by omega]
  refine sum_nbij' (fun i => i + 1) (fun r => r - 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_coe, mem_range, mem_Icc] at hi ⊢; omega
  · intro r hr; simp only [mem_coe, mem_range, mem_Icc] at hr ⊢; omega
  · intro i _; simp
  · intro r hr; simp only [mem_coe, mem_Icc] at hr; show r - 1 + 1 = r; omega
  · intro i hi; simp only [mem_coe, mem_range] at hi
    rw [show n - 1 - i = n - (i + 1) by omega, Nat.add_sub_cancel]

lemma Pt_zero : Pt 0 = {0} := by
  ext m; rw [mem_Pt, mem_singleton]; constructor
  · rintro ⟨h1, h2⟩
    exact Multiset.eq_zero_of_forall_notMem fun x hx => by
      have := h1 x hx; have := Multiset.le_sum_of_mem hx; omega
  · rintro rfl; simp

lemma coeff0_L : coeff 0 L = 0 := by simp [L, p]

lemma coeff0_β (d : ℕ) : coeff 0 (β d) = if d = 0 then 1 else 0 := by
  have hL : constantCoeff L = 0 := by rw [← coeff_zero_eq_constantCoeff_apply, coeff0_L]
  rw [coeff_zero_eq_constantCoeff_apply, β, map_mul, map_mul, map_pow, hL]
  cases d with
  | zero => simp [fr, H, hh]
  | succ d => simp

/-- `B_d(n) = Σ_{λ ⊢ n} C(ℓ(λ), d) p_λ / z_λ`. -/
noncomputable def B (d n : ℕ) : R :=
  ∑ m ∈ Pt n, ((zz m : ℚ)⁻¹) • (algebraMap ℚ R (Nat.choose (Multiset.card m) d) * pp p m)

lemma B_zero (d : ℕ) : B d 0 = if d = 0 then 1 else 0 := by
  rw [B, Pt_zero, sum_singleton]
  cases d <;> simp [zz, pp]

lemma smul_cancel {x y : R} {n : ℕ} (hn : 1 ≤ n) (h : (n : ℚ) • x = (n : ℚ) • y) : x = y := by
  have : (n : ℚ) ≠ 0 := by positivity
  exact smul_right_injective R this h

lemma rec_coeff (F : R⟦X⟧) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℚ) • coeff n F = coeff (n - 1) (d⁄dX F) := by
  rw [coeff_derivative, show n - 1 + 1 = n by omega, show ((n - 1 : ℕ) : R) + 1 = (n : R) by
    rw [Nat.cast_sub hn]; push_cast; ring, mul_cast]

lemma B_rec (d n : ℕ) :
    (n : ℚ) • B d n = ∑ r ∈ Icc 1 n, p r *
      (B d (n - r) + if d = 0 then 0 else B (d - 1) (n - r)) := by
  rw [B, part_rec]
  refine sum_congr rfl fun r _ => ?_
  congr 1
  rw [B]
  split_ifs with hd
  · subst hd; simp
  · rw [B, ← sum_add_distrib]
    refine sum_congr rfl fun μ _ => ?_
    rw [← smul_add, ← add_mul, ← map_add]
    congr 3
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [Multiset.card_cons, Nat.choose_succ_succ]; push_cast; simp; ring

lemma coeff_β (n : ℕ) : ∀ d, coeff n (β d) = B d n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coeff0_β, B_zero]
  apply smul_cancel hn
  rw [rec_coeff _ _ hn, B_rec]
  cases d with
  | zero =>
    rw [dβ0, sum_shift _ _ _ hn]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_Icc] at hr
    rw [coeff_Pd, show r - 1 + 1 = r by omega, ih _ (by omega)]; simp
  | succ d =>
    rw [dβ, sum_shift _ _ _ hn]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_Icc] at hr
    rw [coeff_Pd, show r - 1 + 1 = r by omega, map_add, ih _ (by omega), ih _ (by omega)]; simp

end MMW
end CC3

section CC4
open Finset PowerSeries

namespace MMW

/-- `T_d(n) = Σ_{λ ⊢ n} C(ℓ(λ) - 1, d) (Σ_k g(λ_k)) p_λ / z_λ`. -/
noncomputable def T (g : ℕ → ℚ) (d n : ℕ) : R :=
  ∑ m ∈ Pt n, ((zz m : ℚ)⁻¹) •
    (algebraMap ℚ R (Nat.choose (Multiset.card m - 1) d * (m.map g).sum) * pp p m)

noncomputable def U (g : ℕ → ℚ) (d n : ℕ) : R :=
  ∑ m ∈ Pt n, ((zz m : ℚ)⁻¹) •
    (algebraMap ℚ R (Nat.choose (Multiset.card m) d * (m.map g).sum) * pp p m)

lemma U_eq (g : ℕ → ℚ) (d n : ℕ) :
    U g d n = T g d n + if d = 0 then 0 else T g (d - 1) n := by
  split_ifs with hd
  · subst hd; simp [U, T]
  · rw [U, T, T, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [← smul_add, ← add_mul, ← map_add]
    congr 3
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rcases Nat.eq_zero_or_pos (Multiset.card m) with h0 | h0
    · rw [Multiset.card_eq_zero.1 h0]; simp
    · obtain ⟨k, hk⟩ : ∃ k, Multiset.card m = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
      rw [hk, Nat.choose_succ_succ]; push_cast; simp; ring

lemma T_zero (g : ℕ → ℚ) (d : ℕ) : T g d 0 = 0 := by
  rw [T, Pt_zero, sum_singleton]; simp

lemma T_rec (g : ℕ → ℚ) (d n : ℕ) :
    (n : ℚ) • T g d n = ∑ r ∈ Icc 1 n, p r * (U g d (n - r) + (g r) • B d (n - r)) := by
  rw [T, part_rec]
  refine sum_congr rfl fun r _ => ?_
  congr 1
  rw [U, B, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun μ _ => ?_
  rw [smul_comm, ← smul_add, Algebra.smul_def (g r), ← mul_assoc, ← map_mul, ← add_mul, ← map_add]
  congr 3
  rw [Multiset.card_cons, Nat.add_sub_cancel, Multiset.map_cons, Multiset.sum_cons]; ring

/-- `τ_d = G_g H L^d / d!`. -/
noncomputable def τ (g : ℕ → ℚ) (d : ℕ) : R⟦X⟧ := Gs g * β d

lemma coeff0_Gs (g : ℕ → ℚ) : coeff 0 (Gs g) = 0 := by simp [Gs, coeff0_L]

lemma coeff_τ (g : ℕ → ℚ) (n : ℕ) : ∀ d, coeff n (τ g d) = T g d n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [T_zero, τ, coeff_mul, Nat.antidiagonal_zero, sum_singleton]; simp [coeff0_Gs]
  apply smul_cancel hn
  have hd : d⁄dX (β d) = Pd * (β d + if d = 0 then 0 else β (d - 1)) := by
    cases d with
    | zero => simp [dβ0]
    | succ d => simp [dβ]
  rw [rec_coeff _ _ hn, T_rec, τ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, hd,
    show Gs g * (Pd * (β d + if d = 0 then 0 else β (d - 1))) =
    Pd * (Gs g * β d + if d = 0 then 0 else Gs g * β (d - 1)) by split_ifs <;> ring,
    mul_comm (β d), sum_shift _ _ _ hn, sum_shift _ _ _ hn, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_Icc] at hr
  rw [dG, coeff_Pd, show r - 1 + 1 = r by omega, coeff_β, U_eq]
  rw [map_add]
  split_ifs with h0
  · rw [← τ, ih _ (by omega)]; simp [Algebra.smul_def]; ring
  · rw [← τ, ← τ, ih _ (by omega), ih _ (by omega)]; simp [Algebra.smul_def]; ring

end MMW
end CC4

section CC5
open Finset PowerSeries

namespace MMW

/-- The binomial coefficient `C(m, k)` for an integer `k` (zero when `k < 0`). -/
def bz (m : ℕ) (k : ℤ) : ℕ := if k < 0 then 0 else m.choose k.toNat

/-- The paper's coefficient
`ψ(λ, a, b) = (-1)^{a+b} C(ℓ-1, ℓ-n+a+b) Σ_k C(λ_k - 1, a)`, `ℓ = ℓ(λ)`. -/
noncomputable def ψ (n : ℕ) (l : Multiset ℕ) (a b : ℕ) : ℚ :=
  (-1) ^ (a + b) * bz (Multiset.card l - 1) ((Multiset.card l : ℤ) - n + a + b) *
    (l.map fun k => ((k - 1).choose a : ℚ)).sum

/-- The coefficient of `x^a y^b` in `Ψ_n`, i.e. `Σ_{λ ⊢ n} ψ(λ, a, b) p_λ / z_λ`, written in the
`h_i` (each `p_r` is the polynomial in the `h_i` given by Newton's identities). -/
noncomputable def Ψc (n a b : ℕ) : R :=
  ∑ l : Nat.Partition n, ((zz l.parts : ℚ)⁻¹) • (algebraMap ℚ R (ψ n l.parts a b) * pp p l.parts)

/-- **The h-coefficients** `ξ(μ, i, j)` of `Ψ_n`: the coefficient of
`x^i y^j h_μ` (`h_μ = ∏_k h_{μ_k}` is the monomial with exponents the multiplicities of `μ`).
`Ψ_n` only has terms with `i > 0`. -/
noncomputable def ξ (n : ℕ) (μ : Nat.Partition n) (i j : ℕ) : ℚ :=
  if i = 0 then 0 else (Ψc n i j).coeff (Multiset.toFinsupp μ.parts)

noncomputable def ga (a : ℕ) : ℕ → ℚ := fun r => ((r - 1).choose a : ℚ)

lemma bz_eq {l n a b : ℕ} (hl : 1 ≤ l) (h : a + b + 1 ≤ n) :
    bz (l - 1) ((l : ℤ) - n + a + b) = (l - 1).choose (n - 1 - a - b) := by
  unfold bz
  by_cases hk : n - 1 - a - b ≤ l - 1
  · rw [if_neg (by omega), show ((l : ℤ) - n + a + b).toNat = l - 1 - (n - 1 - a - b) by omega,
      Nat.choose_symm hk]
  · rw [if_pos (by omega), Nat.choose_eq_zero_of_lt (by omega)]

lemma bz_zero {l n a b : ℕ} (hl : 1 ≤ l) (h : n ≤ a + b) : bz (l - 1) ((l : ℤ) - n + a + b) = 0 := by
  unfold bz; rw [if_neg (by omega), Nat.choose_eq_zero_of_lt (show l - 1 < ((l : ℤ) - n + a + b).toNat by omega)]

lemma card_pos_of_Pt {n : ℕ} (hn : 1 ≤ n) {m : Multiset ℕ} (hm : m ∈ Pt n) :
    1 ≤ Multiset.card m := by
  rw [mem_Pt] at hm
  rcases Nat.eq_zero_or_pos (Multiset.card m) with h | h
  · rw [Multiset.card_eq_zero.1 h] at hm; simp at hm; omega
  · exact h

/-- **Step 1.** `[x^a y^b] Ψ_n = (-1)^{a+b} [u^n] G_a(u) H(u) L(u)^d / d!` with `d = n-1-a-b`,
`G_a = Σ_r C(r-1, a) p_r u^r / r`; and it is zero when `a + b ≥ n`. -/
theorem step1 {n a b : ℕ} (hn : 1 ≤ n) (h : a + b + 1 ≤ n) :
    Ψc n a b = ((-1 : ℚ) ^ (a + b)) • coeff n (τ (ga a) (n - 1 - a - b)) := by
  rw [coeff_τ, T, Ψc, sum_partition _ (fun m => ((zz m : ℚ)⁻¹) • (algebraMap ℚ R (ψ n m a b) * pp p m)),
    smul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [ψ, bz_eq (card_pos_of_Pt hn hm) h, smul_comm, Algebra.smul_def ((-1 : ℚ) ^ (a + b)),
    ← mul_assoc, ← map_mul]
  congr 3
  rw [show ga a = fun k => ((k - 1).choose a : ℚ) from rfl]; ring

theorem step1_zero {n a b : ℕ} (h : n ≤ a + b) : Ψc n a b = 0 := by
  rw [Ψc]; refine sum_eq_zero fun l _ => ?_
  rcases Nat.eq_zero_or_pos (Multiset.card l.parts) with h0 | h0
  · rw [ψ, Multiset.card_eq_zero.1 h0]; simp
  · rw [ψ, bz_zero h0 h]; simp

end MMW
end CC5

section CC6
open Finset PowerSeries

namespace MMW

/-- The sign change `h_i ↦ (-1)^{i+1} h_i`. -/
noncomputable def σ : R →ₐ[ℚ] R := MvPolynomial.aeval fun i => ((-1 : ℚ) ^ (i + 1)) • MvPolynomial.X i

/-- `σ` on coefficients, followed by `u ↦ -u`. -/
noncomputable def σt : R⟦X⟧ →+* R⟦X⟧ := (rescale (-1 : R)).comp (map σ.toRingHom)

lemma coeff_σt (F : R⟦X⟧) (n : ℕ) : coeff n (σt F) = (-1) ^ n * σ (coeff n F) := by
  simp [σt, coeff_rescale]

lemma σ_alg (q : ℚ) : σ (algebraMap ℚ R q) = algebraMap ℚ R q := σ.commutes q

lemma σ_cast (k : ℕ) : σ (k : R) = k := map_natCast σ k

lemma deriv_ext {F G : R⟦X⟧} (hD : d⁄dX F = d⁄dX G) (h0 : coeff 0 F = coeff 0 G) : F = G := by
  ext1 n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact h0
  · apply smul_cancel hn
    rw [rec_coeff _ _ hn, rec_coeff _ _ hn, hD]

lemma dσt (F : R⟦X⟧) : d⁄dX (σt F) = - σt (d⁄dX F) := by
  ext1 n
  rw [coeff_derivative, coeff_σt, map_neg, coeff_σt, coeff_derivative, map_mul, map_add, σ_cast,
    map_one, pow_succ]
  ring

/-- `A(v) = Σ_{i ≥ 1} h_i v^i`. -/
noncomputable def A : R⟦X⟧ := mk fun i => if i = 0 then 0 else MvPolynomial.X i

lemma σt_H : σt H = 1 - A := by
  ext1 n
  rw [coeff_σt, H, coeff_mk, map_sub, A, coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hh]
  · simp only [hh, if_neg hn.ne', σ, MvPolynomial.aeval_X, sub_zero, zero_sub]
    rw [Algebra.smul_def, ← mul_assoc, map_pow, map_neg, map_one, ← pow_add,
      show n + (n + 1) = 2 * n + 1 by ring, pow_succ, pow_mul]
    simp

end MMW
end CC6

section CC7
open Finset PowerSeries

namespace MMW

/-- `-log(1 - x) = Σ_{m ≥ 1} x^m / m`. -/
noncomputable def Fl : R⟦X⟧ := mk fun m => algebraMap ℚ R ((m : ℚ)⁻¹)

lemma constA : constantCoeff A = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, A, coeff_mk]; simp

lemma hsA : HasSubst A := HasSubst.of_constantCoeff_zero' constA

/-- `Λ(v) = -log(1 - A(v))`. -/
noncomputable def Λ : R⟦X⟧ := Fl.subst A

lemma coeff_A_pow (r m : ℕ) (h : r < m) : coeff r (A ^ m) = 0 := by
  apply coeff_of_lt_order
  have : (m : ℕ∞) ≤ (A ^ m).order := le_order_pow_of_constantCoeff_eq_zero m constA
  exact lt_of_lt_of_le (by exact_mod_cast h) this

lemma coeff_subst_A (f : R⟦X⟧) (r : ℕ) :
    coeff r (f.subst A) = ∑ m ∈ range (r + 1), coeff m f * coeff r (A ^ m) := by
  rw [coeff_subst' hsA]
  rw [finsum_eq_sum_of_support_subset _ (s := range (r + 1))]
  · rfl
  · intro m hm
    rw [Function.mem_support] at hm
    rw [coe_range, Set.mem_Iio]
    by_contra hc
    exact hm (by rw [coeff_A_pow r m (by omega), smul_zero])

lemma coeff_Λ (r : ℕ) : coeff r Λ = ∑ m ∈ range (r + 1), ((m : ℚ)⁻¹) • coeff r (A ^ m) := by
  rw [Λ, coeff_subst_A]
  refine sum_congr rfl fun m _ => ?_
  rw [Fl, coeff_mk, Algebra.smul_def]

lemma dFl : d⁄dX Fl * (1 - X) = 1 := by
  have h1 : d⁄dX Fl = mk fun _ => 1 := by
    ext1 n
    rw [coeff_derivative, Fl, coeff_mk, coeff_mk, show ((n : R) + 1) = ((n + 1 : ℕ) : R) by
      push_cast; ring, mul_cast, Algebra.smul_def, ← map_mul,
      mul_inv_cancel₀ (by positivity), map_one]
  rw [h1]
  ext1 n
  rw [mul_sub, mul_one, map_sub, coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [coeff_succ_mul_X, coeff_mk]; simp

/-- `(1 - A) Λ' = A'`. -/
lemma dΛ : (1 - A) * d⁄dX Λ = d⁄dX A := by
  rw [Λ, derivative_subst hsA, ← mul_assoc, mul_comm (1 - A)]
  have : (d⁄dX Fl).subst A * (1 - A) = 1 := by
    have := congrArg (subst A) dFl
    have h1 : subst A (1 : R⟦X⟧) = 1 := by rw [← coe_substAlgHom hsA, map_one]
    rw [subst_mul hsA, subst_sub hsA, subst_X hsA, h1] at this
    exact this
  rw [this, one_mul]

lemma coeff0_Λ : coeff 0 Λ = 0 := by
  rw [coeff_Λ]; simp

lemma one_sub_A_ne : (1 : R⟦X⟧) - A ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [map_sub, map_one, constA, map_zero] at this
  exact (one_ne_zero : (1 : R) ≠ 0) (by simpa using this)

/-- **Step 2, the substitution**: `σ̃(L) = -Λ`. -/
lemma σt_L : σt L = -Λ := by
  apply deriv_ext
  · have h1 : d⁄dX (σt H) = - σt (Pd * H) := by rw [dσt, dH]
    rw [σt_H, map_mul, σt_H, map_sub, derivative_one, zero_sub] at h1
    have h2 : (1 - A) * d⁄dX (σt L) = - d⁄dX A := by
      rw [dσt, dL, mul_neg, mul_comm, ← neg_neg (d⁄dX A), ← h1]; simp
    have h3 : (1 - A) * (d⁄dX (σt L) - d⁄dX (-Λ)) = 0 := by
      rw [mul_sub, h2, map_neg, mul_neg, dΛ]; ring
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h one_sub_A_ne
    · exact sub_eq_zero.1 h
  · rw [coeff_σt, map_neg, coeff0_Λ, L, coeff_mk]; simp [p]

/-- `Γ_g(v) = Σ_r g(r) λ_r v^r`. -/
noncomputable def Γ (g : ℕ → ℚ) : R⟦X⟧ := mk fun r => (g r) • coeff r Λ

lemma σt_G (g : ℕ → ℚ) : σt (Gs g) = - Γ g := by
  ext1 n
  rw [coeff_σt, Gs, coeff_mk, map_neg, Γ, coeff_mk, map_smul, mul_smul_comm, ← coeff_σt, σt_L,
    map_neg, smul_neg]

end MMW
end CC7

section CC8
open Finset PowerSeries

namespace MMW

/-- Sign exponent of a monomial: `Σ_i e_i (i+1)`. -/
def sgnE (e : ℕ →₀ ℕ) : ℕ := e.sum fun i k => k * (i + 1)

lemma σ_monomial (e : ℕ →₀ ℕ) (c : ℚ) :
    σ (MvPolynomial.monomial e c) = ((-1 : ℚ) ^ sgnE e) • MvPolynomial.monomial e c := by
  rw [σ, MvPolynomial.aeval_monomial]
  simp only [smul_pow]
  simp only [Algebra.smul_def, Finsupp.prod, prod_mul_distrib, ← map_prod, ← pow_mul]
  rw [prod_pow_eq_pow_sum, MvPolynomial.monomial_eq, Finsupp.prod, MvPolynomial.algebraMap_eq]
  simp only [sgnE, Finsupp.sum, mul_comm (e _)]
  ring

lemma coeff_σ (F : R) (e : ℕ →₀ ℕ) : (σ F).coeff e = (-1 : ℚ) ^ sgnE e * F.coeff e := by
  induction F using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [σ_monomial, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    split_ifs with h
    · rw [h]
    · simp
  | add F G hF hG => rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hF, hG]; ring

lemma sgnE_part {n : ℕ} (μ : Nat.Partition n) :
    sgnE (Multiset.toFinsupp μ.parts) = n + Multiset.card μ.parts := by
  rw [sgnE, Finsupp.sum, Multiset.toFinsupp_support]
  simp only [Multiset.toFinsupp_apply]
  have h1 := Finset.sum_multiset_map_count μ.parts (fun i => i + 1)
  simp only [smul_eq_mul] at h1
  rw [← h1, Multiset.sum_map_add]; simp [μ.parts_sum]

lemma σt_fr (d : ℕ) : σt (fr d) = fr d := by
  ext1 n
  rw [coeff_σt, fr, coeff_C]
  split_ifs with h
  · subst h; simp [σ_alg]
  · simp

/-- `Q = Γ_a (1 - A) Λ^d / d!`. -/
noncomputable def Q (a d : ℕ) : R⟦X⟧ := Γ (ga a) * (1 - A) * Λ ^ d * fr d

/-- **Step 2 (the Claim).** `(-1)^{n - ℓ(μ)} ξ(μ, a, b)` is the coefficient of `h_μ` in
`[v^n] Γ_a (1 - A) Λ^d / d!`, `d = n - 1 - a - b`. -/
theorem claim {n a b : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (h : a + b + 1 ≤ n) (μ : Nat.Partition n) :
    (-1 : ℚ) ^ (n + Multiset.card μ.parts) * ξ n μ a b =
      (coeff n (Q a (n - 1 - a - b))).coeff (Multiset.toFinsupp μ.parts) := by
  set d := n - 1 - a - b
  set e := Multiset.toFinsupp μ.parts
  have hτ : σt (τ (ga a) d) = (-1) ^ (d + 1) * Q a d := by
    rw [τ, β, map_mul, map_mul, map_mul, map_pow, σt_G, σt_fr, σt_H, σt_L, Q]; ring
  have hs : ∀ (k : ℕ) (Y : R), (-1 : R) ^ k * Y = ((-1 : ℚ) ^ k) • Y := by
    intro k Y; rw [Algebra.smul_def]; simp
  have h1 : σ (coeff n (τ (ga a) d)) = ((-1 : ℚ) ^ (n + d + 1)) • coeff n (Q a d) := by
    have := coeff_σt (τ (ga a) d) n
    rw [hτ, show ((-1 : R⟦X⟧)) ^ (d + 1) = C ((-1 : R) ^ (d + 1)) by simp, coeff_C_mul] at this
    have h2 : ((-1 : R) ^ n) * ((-1 : R) ^ (d + 1) * coeff n (Q a d)) = σ (coeff n (τ (ga a) d)) := by
      rw [this, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
    rw [← h2, ← mul_assoc, ← pow_add, hs, add_assoc]
  have h3 := coeff_σ (coeff n (τ (ga a) d)) e
  rw [h1, MvPolynomial.coeff_smul, smul_eq_mul, sgnE_part] at h3
  rw [ξ, if_neg (by omega), step1 hn h, MvPolynomial.coeff_smul, smul_eq_mul]
  have h4 : (-1 : ℚ) ^ (n + Multiset.card μ.parts) * (-1 : ℚ) ^ (n + Multiset.card μ.parts) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have h5 : (coeff n (τ (ga a) d)).coeff e =
      (-1 : ℚ) ^ (n + Multiset.card μ.parts) * ((-1) ^ (n + d + 1) * (coeff n (Q a d)).coeff e) := by
    rw [h3, ← mul_assoc, h4, one_mul]
  rw [h5]
  have h6 : (-1 : ℚ) ^ (a + b) * (-1) ^ (n + d + 1) = 1 := by
    rw [← pow_add, show a + b + (n + d + 1) = 2 * n by omega, pow_mul]; simp
  have key : ∀ s1 s2 s3 c : ℚ, s1 * (s2 * (s1 * (s3 * c))) = (s1 * s1) * (s2 * s3) * c := by
    intros; ring
  rw [key, h4, h6]; ring

end MMW
end CC8

section CC9
open Finset PowerSeries

namespace MMW

/-- `a(k) = [v^k] A`. -/
noncomputable def aa (k : ℕ) : R := if k = 0 then 0 else MvPolynomial.X k

lemma coeff_A (k : ℕ) : coeff k A = aa k := by simp [A, aa]

/-- Splitting off the first entry of a tuple. -/
lemma sum_cons {M : Type*} [AddCommMonoid M] (m r : ℕ) (F : ℕ → (Fin m → ℕ) → M) :
    ∑ x ∈ antidiagonal r, ∑ β ∈ Nat.antidiagonalTuple m x.2, F x.1 β =
      ∑ α ∈ Nat.antidiagonalTuple (m + 1) r, F (α 0) (Fin.tail α) := by
  rw [sum_sigma']
  refine sum_bij' (fun x _ => Fin.cons x.1.1 x.2) (fun α _ => ⟨(α 0, r - α 0), Fin.tail α⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, β⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, Nat.mem_antidiagonalTuple] at h ⊢
    rw [Fin.sum_cons, h.2, h.1]
  · intro α h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, Nat.mem_antidiagonalTuple] at h ⊢
    rw [Fin.sum_univ_succ] at h
    refine ⟨by omega, ?_⟩
    simp only [Fin.tail]; omega
  · rintro ⟨⟨i, j⟩, β⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, Nat.mem_antidiagonalTuple] at h
    simp only [Fin.cons_zero, Fin.tail_cons, Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, and_true,
      true_and]
    omega
  · intro α _; simp
  · intro x _; simp

lemma coeff_A_pow_tuple (m r : ℕ) :
    coeff r (A ^ m) = ∑ α ∈ Nat.antidiagonalTuple m r, ∏ i, aa (α i) := by
  induction m generalizing r with
  | zero =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      simp [Nat.antidiagonalTuple_zero_succ, coeff_one]
  | succ m ih =>
    have hR : ∑ α ∈ Nat.antidiagonalTuple (m + 1) r, ∏ i, aa (α i) =
        ∑ α ∈ Nat.antidiagonalTuple (m + 1) r, (fun i (β : Fin m → ℕ) => aa i * ∏ j, aa (β j))
          (α 0) (Fin.tail α) :=
      sum_congr rfl fun α _ => by rw [Fin.prod_univ_succ]; rfl
    rw [hR, pow_succ', coeff_mul]
    refine Eq.trans (sum_congr rfl fun x _ => ?_) (sum_cons m r (fun i (β : Fin m → ℕ) => aa i * ∏ j, aa (β j)))
    rw [coeff_A, ih, mul_sum]

end MMW
end CC9

section CC10
open Finset PowerSeries

namespace MMW

/-- Nonnegative coefficients. -/
def NN (F : R) : Prop := ∀ e, 0 ≤ F.coeff e

lemma NN_add {F G : R} (hF : NN F) (hG : NN G) : NN (F + G) := fun e => by
  rw [MvPolynomial.coeff_add]; exact add_nonneg (hF e) (hG e)

lemma NN_mul {F G : R} (hF : NN F) (hG : NN G) : NN (F * G) := fun e => by
  classical
  rw [MvPolynomial.coeff_mul]; exact sum_nonneg fun x _ => mul_nonneg (hF _) (hG _)

lemma NN_smul {F : R} {c : ℚ} (hc : 0 ≤ c) (hF : NN F) : NN (c • F) := fun e => by
  rw [MvPolynomial.coeff_smul, smul_eq_mul]; exact mul_nonneg hc (hF e)

lemma NN_sum {ι : Type*} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, NN (f i)) : NN (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro e; simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact NN_add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma NN_prod {ι : Type*} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, NN (f i)) : NN (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro e; rw [prod_empty, MvPolynomial.coeff_one]; split_ifs <;> norm_num
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact NN_mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma NN_aa (k : ℕ) : NN (aa k) := fun e => by
  unfold aa; split_ifs
  · simp
  · rw [MvPolynomial.coeff_X']; split_ifs <;> norm_num

lemma NN_alg {c : ℚ} (hc : 0 ≤ c) : NN (algebraMap ℚ R c) := fun e => by
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]; split_ifs <;> simp [hc]

/-- A permutation of the entries does not change a sum over tuples with a given sum. -/
lemma sum_perm {M : Type*} [AddCommMonoid M] (L r : ℕ) (τ : Equiv.Perm (Fin L))
    (F : (Fin L → ℕ) → M) :
    ∑ α ∈ Nat.antidiagonalTuple L r, F (α ∘ τ) = ∑ α ∈ Nat.antidiagonalTuple L r, F α := by
  refine sum_nbij' (fun α => α ∘ τ) (fun α => α ∘ τ.symm) ?_ ?_ ?_ ?_ ?_
  · intro α hα; simp only [mem_coe, Nat.mem_antidiagonalTuple] at hα ⊢
    rw [← hα]; exact Equiv.sum_comp τ α
  · intro α hα; simp only [mem_coe, Nat.mem_antidiagonalTuple] at hα ⊢
    rw [← hα]; exact Equiv.sum_comp τ.symm α
  · intro α _; funext i; simp
  · intro α _; funext i; simp
  · intro α _; rfl

/-- Averaging over the position of the distinguished entry. -/
lemma sum_avg (m r : ℕ) (φ : ℕ → ℚ) :
    ∑ α ∈ Nat.antidiagonalTuple (m + 1) r, (φ (α 0)) • ∏ i, aa (α i) =
      ∑ α ∈ Nat.antidiagonalTuple (m + 1) r,
        (((m + 1 : ℕ) : ℚ)⁻¹ * ∑ j, φ (α j)) • ∏ i, aa (α i) := by
  have hj : ∀ j : Fin (m + 1), ∑ α ∈ Nat.antidiagonalTuple (m + 1) r, (φ (α j)) • ∏ i, aa (α i) =
      ∑ α ∈ Nat.antidiagonalTuple (m + 1) r, (φ (α 0)) • ∏ i, aa (α i) := by
    intro j
    rw [← sum_perm (m + 1) r (Equiv.swap 0 j)]
    refine sum_congr rfl fun α _ => ?_
    simp only [Function.comp]
    congr 1
    · rw [Equiv.swap_apply_right]
    · exact Equiv.prod_comp (Equiv.swap 0 j) (fun i => aa (α i))
  have : ((m + 1 : ℕ) : ℚ) • ∑ α ∈ Nat.antidiagonalTuple (m + 1) r, (φ (α 0)) • ∏ i, aa (α i) =
      ∑ j : Fin (m + 1), ∑ α ∈ Nat.antidiagonalTuple (m + 1) r, (φ (α j)) • ∏ i, aa (α i) := by
    rw [sum_congr rfl fun j _ => hj j, sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rw [sum_comm] at this
  have h2 : ∀ α : Fin (m + 1) → ℕ, ∑ j, (φ (α j)) • ∏ i, aa (α i) = (∑ j, φ (α j)) • ∏ i, aa (α i) :=
    fun α => (sum_smul ..).symm
  simp only [h2] at this
  have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  calc _ = (((m + 1 : ℕ) : ℚ)⁻¹ * ((m + 1 : ℕ) : ℚ)) •
        ∑ α ∈ Nat.antidiagonalTuple (m + 1) r, (φ (α 0)) • ∏ i, aa (α i) := by
          rw [inv_mul_cancel₀ hne, one_smul]
    _ = _ := by rw [mul_smul, this, smul_sum]; simp_rw [smul_smul]

end MMW
end CC10

section CC11
open Finset PowerSeries

namespace MMW

lemma binom_ineq0 {k M a : ℕ} (hk : k ≤ M) (ha : 1 ≤ a) : M * k.choose a ≤ k * M.choose a := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have e1 := Nat.add_one_mul_choose_eq k' a'
  have e2 := Nat.add_one_mul_choose_eq M' a'
  have hm : k'.choose a' ≤ M'.choose a' := Nat.choose_le_choose a' (by omega)
  apply Nat.le_of_mul_le_mul_right (c := a' + 1) _ (by omega)
  calc (M' + 1) * (k' + 1).choose (a' + 1) * (a' + 1) = (M' + 1) * ((k' + 1) * k'.choose a') := by
        rw [mul_assoc, ← e1]
    _ ≤ (M' + 1) * ((k' + 1) * M'.choose a') := by gcongr
    _ = (k' + 1) * ((M' + 1) * M'.choose a') := by ring
    _ = (k' + 1) * (M' + 1).choose (a' + 1) * (a' + 1) := by rw [e2]; ring

/-- The inequality of Step 3: `Σ_j C(r - α_j - 1, a) ≤ (L - 1) C(r - 1, a)`. -/
lemma binom_ineq {m r a : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) (α : Fin (m + 1) → ℕ)
    (hα : ∀ j, 1 ≤ α j) (hs : ∑ j, α j = r) :
    ∑ j, (r - α j - 1).choose a ≤ m * (r - 1).choose a := by
  have hle : ∀ j, α j + m ≤ r := by
    intro j
    rw [← hs, ← Finset.add_sum_erase _ _ (mem_univ j)]
    have : m ≤ ∑ i ∈ univ.erase j, α i := by
      calc m = ∑ i ∈ univ.erase j, 1 := by simp
        _ ≤ _ := sum_le_sum fun i _ => hα i
    omega
  have hr : m + 1 ≤ r := by have := hle 0; have := hα 0; omega
  have hk : ∀ j, (r - α j - 1) + α j + 1 = r := fun j => by have := hle j; omega
  have hsum : ∑ j, (r - α j - 1) + r + (m + 1) = (m + 1) * r := by
    have e : ∑ j, ((r - α j - 1) + α j + 1) = (m + 1) * r := by
      rw [sum_congr rfl (fun j _ => hk j)]; simp
    rw [sum_add_distrib, sum_add_distrib, hs] at e
    simp at e; omega
  have h1 : (r - 1) * ∑ j, (r - α j - 1).choose a ≤ (∑ j, (r - α j - 1)) * (r - 1).choose a := by
    rw [mul_sum, sum_mul]
    exact sum_le_sum fun j _ => binom_ineq0 (by have := hle j; omega) ha
  have h2 : ∑ j, (r - α j - 1) ≤ m * (r - 1) := by
    have : (m + 1) * r = m * r + r := by ring
    have : m * (r - 1) = m * r - m := Nat.mul_sub_one m r
    have : m ≤ m * r := Nat.le_mul_of_pos_right m (by omega)
    omega
  have h3 : (r - 1) * ∑ j, (r - α j - 1).choose a ≤ (r - 1) * (m * (r - 1).choose a) := by
    calc _ ≤ _ := h1
      _ ≤ m * (r - 1) * (r - 1).choose a := Nat.mul_le_mul_right _ h2
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h3 (by omega)

end MMW
end CC11

section CC12
open Finset PowerSeries

namespace MMW

lemma coeff_Λ_ext (k N : ℕ) (h : k ≤ N) :
    coeff k Λ = ∑ m ∈ range (N + 1), ((m : ℚ)⁻¹) • coeff k (A ^ m) := by
  rw [coeff_Λ]
  refine sum_subset (range_subset_range.2 (by omega)) fun m hm hm' => ?_
  rw [mem_range] at hm'
  rw [coeff_A_pow k m (by omega), smul_zero]

lemma coeff_Γ (g : ℕ → ℚ) (r : ℕ) : coeff r (Γ g) =
    ∑ m ∈ range (r + 1), (((m + 1 : ℕ) : ℚ)⁻¹ * g r) •
      ∑ α ∈ Nat.antidiagonalTuple (m + 1) r, ∏ i, aa (α i) := by
  rw [Γ, coeff_mk, coeff_Λ_ext r (r + 1) (by omega), sum_range_succ', smul_add, smul_sum]
  simp only [CharP.cast_eq_zero, inv_zero, zero_smul, smul_zero, add_zero]
  refine sum_congr rfl fun m _ => ?_
  rw [smul_smul, coeff_A_pow_tuple, mul_comm]

lemma coeff_ΓA (g : ℕ → ℚ) (r : ℕ) : coeff r (Γ g * A) =
    ∑ m ∈ range (r + 1), ∑ α ∈ Nat.antidiagonalTuple (m + 1) r,
      (((m : ℚ)⁻¹) * g (r - α 0)) • ∏ i, aa (α i) := by
  rw [mul_comm, coeff_mul]
  have h1 : ∀ x ∈ antidiagonal r, coeff x.1 A * coeff x.2 (Γ g) =
      ∑ m ∈ range (r + 1), ∑ β ∈ Nat.antidiagonalTuple m x.2,
        (((m : ℚ)⁻¹) * g (r - x.1)) • (aa x.1 * ∏ i, aa (β i)) := by
    intro x hx
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_A, Γ, coeff_mk, coeff_Λ_ext x.2 r (by omega), smul_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [coeff_A_pow_tuple, smul_sum, smul_sum, mul_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [show r - x.1 = x.2 by omega, smul_smul, mul_smul_comm, mul_comm (g x.2)]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun m _ => ?_
  refine (sum_cons m r (fun j (β : Fin m → ℕ) => (((m : ℚ)⁻¹) * g (r - j)) •
    (aa j * ∏ i, aa (β i)))).trans (sum_congr rfl fun α _ => ?_)
  rw [Fin.prod_univ_succ]; rfl

lemma coeff_ΓQ (g : ℕ → ℚ) (r : ℕ) : coeff r (Γ g * (1 - A)) =
    ∑ m ∈ range (r + 1), ∑ α ∈ Nat.antidiagonalTuple (m + 1) r,
      ((((m + 1 : ℕ) : ℚ)⁻¹ * g r) - ((m : ℚ)⁻¹) * g (r - α 0)) • ∏ i, aa (α i) := by
  rw [mul_sub, mul_one, map_sub, coeff_Γ, coeff_ΓA, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun α _ => ?_
  rw [sub_smul]

/-- **Step 3, the key point**: `Γ_a (1 - A)` has nonnegative coefficients. -/
lemma NN_ΓQ {a : ℕ} (ha : 1 ≤ a) (r : ℕ) : NN (coeff r (Γ (ga a) * (1 - A))) := by
  rw [coeff_ΓQ]
  refine NN_sum _ _ fun m _ => ?_
  -- average over the position of the distinguished entry
  have := sum_avg m r (fun k => ((m : ℚ)⁻¹) * ga a (r - k))
  rw [show (∑ α ∈ Nat.antidiagonalTuple (m + 1) r,
      ((((m + 1 : ℕ) : ℚ)⁻¹ * ga a r) - ((m : ℚ)⁻¹) * ga a (r - α 0)) • ∏ i, aa (α i)) =
      ∑ α ∈ Nat.antidiagonalTuple (m + 1) r, ((((m + 1 : ℕ) : ℚ)⁻¹ * ga a r)) • ∏ i, aa (α i) -
      ∑ α ∈ Nat.antidiagonalTuple (m + 1) r, (((m : ℚ)⁻¹) * ga a (r - α 0)) • ∏ i, aa (α i) by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun α _ => sub_smul _ _ _, this, ← sum_sub_distrib]
  refine NN_sum _ _ fun α hα => ?_
  rw [← sub_smul]
  by_cases h0 : ∃ j, α j = 0
  · obtain ⟨j, hj⟩ := h0
    rw [Finset.prod_eq_zero (mem_univ j) (by rw [hj]; simp [aa]), smul_zero]
    intro e; simp
  · push_neg at h0
    refine NN_smul ?_ (NN_prod _ _ fun i _ => NN_aa _)
    rw [Nat.mem_antidiagonalTuple] at hα
    rw [← mul_sum, ← mul_assoc, show ∀ x y z w : ℚ, x * y - x * z * w = x * (y - z * w) by
      intros; ring]
    refine mul_nonneg (by positivity) ?_
    have hg : ∀ k, ga a k = ((k - 1).choose a : ℚ) := fun _ => rfl
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hg]
    · rw [sub_nonneg]
      have hb := binom_ineq ha hm α (fun j => Nat.one_le_iff_ne_zero.2 (h0 j)) hα
      have hb' : (∑ j, ga a (r - α j)) ≤ m * ga a r := by
        simp only [hg]; exact_mod_cast hb
      have hmq : (0 : ℚ) < m := by exact_mod_cast hm
      calc (m : ℚ)⁻¹ * ∑ j, ga a (r - α j) ≤ (m : ℚ)⁻¹ * (m * ga a r) := by gcongr
        _ = _ := by field_simp

end MMW
end CC12

section CC13
open Finset PowerSeries

namespace MMW

def NNs (F : R⟦X⟧) : Prop := ∀ n, NN (coeff n F)

lemma NNs_mul {F G : R⟦X⟧} (hF : NNs F) (hG : NNs G) : NNs (F * G) := fun n => by
  rw [coeff_mul]; exact NN_sum _ _ fun x _ => NN_mul (hF _) (hG _)

lemma NNs_pow {F : R⟦X⟧} (hF : NNs F) (d : ℕ) : NNs (F ^ d) := by
  induction d with
  | zero => intro n; rw [pow_zero, coeff_one]; split_ifs
            · exact NN_alg (c := 1) (by norm_num) |> fun h => by simpa using h
            · intro e; simp
  | succ d ih => rw [pow_succ]; exact NNs_mul ih hF

lemma NNs_A_pow (m : ℕ) : NNs (A ^ m) := fun r => by
  rw [coeff_A_pow_tuple]; exact NN_sum _ _ fun α _ => NN_prod _ _ fun i _ => NN_aa _

lemma NNs_Λ : NNs Λ := fun r => by
  rw [coeff_Λ]; exact NN_sum _ _ fun m _ => NN_smul (by positivity) (NNs_A_pow m r)

lemma NNs_fr (d : ℕ) : NNs (fr d) := fun n => by
  rw [fr, coeff_C]; split_ifs
  · exact NN_alg (by positivity)
  · intro e; simp

lemma NNs_Q {a : ℕ} (ha : 1 ≤ a) (d : ℕ) : NNs (Q a d) := by
  unfold Q
  exact NNs_mul (NNs_mul (fun r => NN_ΓQ ha r) (NNs_pow NNs_Λ d)) (NNs_fr d)

lemma sign_parity (m : Multiset ℕ) :
    (-1 : ℚ) ^ (m.sum + Multiset.card m) = (-1) ^ Multiset.card (m.filter Even) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons k m ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, show k + m.sum + (Multiset.card m + 1) =
      (k + 1) + (m.sum + Multiset.card m) by ring, pow_add, ih]
    by_cases hk : Even k
    · rw [Multiset.filter_cons_of_pos m hk, Multiset.card_cons, pow_succ, pow_succ, hk.neg_one_pow]
      ring
    · rw [Multiset.filter_cons_of_neg m hk, (Nat.even_add_one.2 hk).neg_one_pow, one_mul]

/-- **Conjecture 6 (Positivity).** `(-1)^{ε(μ)} ξ(μ, i, j) ≥ 0`, where `ε(μ)` is the number of
even parts of `μ`. -/
theorem conjecture6 (n : ℕ) (μ : Nat.Partition n) (i j : ℕ) :
    0 ≤ (-1 : ℚ) ^ Multiset.card (μ.parts.filter Even) * ξ n μ i j := by
  by_cases hi : i = 0
  · simp [ξ, hi]
  by_cases hij : n ≤ i + j
  · simp [ξ, hi, step1_zero hij]
  rw [← sign_parity, μ.parts_sum, claim (by omega) (by omega) (by omega) μ]
  exact NNs_Q (by omega) _ _ _

end MMW
end CC13

section CC14
open Finset PowerSeries

namespace MMW

/-- `e! = ∏_k (e_k)!` for an exponent vector `e`. -/
def efac (e : ℕ →₀ ℕ) : ℕ := e.prod fun _ k => k.factorial

/-- "EGF-integral": `e! · [h^e] F` is an integer for every monomial `h^e`. -/
def EI (F : R) : Prop := ∀ e, ∃ z : ℤ, (efac e : ℚ) * F.coeff e = z

lemma EI_zero : EI 0 := fun e => ⟨0, by simp⟩

lemma EI_add {F G : R} (hF : EI F) (hG : EI G) : EI (F + G) := fun e => by
  obtain ⟨a, ha⟩ := hF e; obtain ⟨b, hb⟩ := hG e
  exact ⟨a + b, by rw [MvPolynomial.coeff_add, mul_add, ha, hb]; push_cast; ring⟩

lemma EI_zsmul {F : R} (hF : EI F) (c : ℤ) : EI ((c : ℚ) • F) := fun e => by
  obtain ⟨a, ha⟩ := hF e
  exact ⟨c * a, by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_left_comm, ha]; push_cast; ring⟩

lemma EI_neg {F : R} (hF : EI F) : EI (-F) := by
  have := EI_zsmul hF (-1); simpa using this

lemma EI_sub {F G : R} (hF : EI F) (hG : EI G) : EI (F - G) := by
  rw [sub_eq_add_neg]; exact EI_add hF (EI_neg hG)

lemma EI_sum {ι : Type*} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, EI (f i)) : EI (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EI_zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact EI_add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma efac_add (e1 e2 : ℕ →₀ ℕ) :
    ∃ c : ℕ, efac (e1 + e2) = efac e1 * efac e2 * c := by
  classical
  set S := (e1 + e2).support
  have h1 : e1.support ⊆ S := fun i hi => by
    simp only [S, Finsupp.mem_support_iff, Finsupp.add_apply] at hi ⊢; omega
  have h2 : e2.support ⊆ S := fun i hi => by
    simp only [S, Finsupp.mem_support_iff, Finsupp.add_apply] at hi ⊢; omega
  refine ⟨∏ i ∈ S, (e1 i + e2 i).choose (e1 i), ?_⟩
  rw [efac, efac, efac, Finsupp.prod_of_support_subset _ h1 _ (by simp),
    Finsupp.prod_of_support_subset _ h2 _ (by simp), Finsupp.prod, ← prod_mul_distrib,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Finsupp.add_apply, ← Nat.add_choose_mul_factorial_mul_factorial (e1 i) (e2 i),
    Nat.choose_symm_add]; ring

lemma EI_mul {F G : R} (hF : EI F) (hG : EI G) : EI (F * G) := fun e => by
  classical
  rw [MvPolynomial.coeff_mul, mul_sum]
  have : ∀ x ∈ antidiagonal e, ∃ z : ℤ, (efac e : ℚ) * (F.coeff x.1 * G.coeff x.2) = z := by
    intro x hx
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    obtain ⟨c, hc⟩ := efac_add x.1 x.2
    obtain ⟨a, ha⟩ := hF x.1; obtain ⟨b, hb⟩ := hG x.2
    refine ⟨c * a * b, ?_⟩
    rw [← hx, hc]; push_cast
    rw [← ha, ← hb]; ring
  choose! z hz using this
  exact ⟨∑ x ∈ antidiagonal e, z x, by push_cast; exact sum_congr rfl fun x hx => hz x hx⟩

lemma EI_one : EI 1 := fun e => by
  rw [MvPolynomial.coeff_one]
  split_ifs with h
  · subst h; exact ⟨1, by simp [efac]⟩
  · exact ⟨0, by simp⟩

lemma EI_X (k : ℕ) : EI (MvPolynomial.X k) := fun e => by
  rw [MvPolynomial.coeff_X']
  split_ifs with h
  · subst h; exact ⟨1, by simp [efac]⟩
  · exact ⟨0, by simp⟩

lemma EI_aa (k : ℕ) : EI (aa k) := by
  unfold aa; split_ifs
  · exact EI_zero
  · exact EI_X k

lemma EI_intcast (c : ℤ) : EI (algebraMap ℚ R c) := by
  have := EI_zsmul EI_one c
  rwa [Algebra.smul_def, mul_one] at this

/-- Coefficientwise version for power series. -/
def EIs (F : R⟦X⟧) : Prop := ∀ n, EI (coeff n F)

lemma EIs_mul {F G : R⟦X⟧} (hF : EIs F) (hG : EIs G) : EIs (F * G) := fun n => by
  rw [coeff_mul]; exact EI_sum _ _ fun x _ => EI_mul (hF _) (hG _)

end MMW
end CC14

section CC15
open Finset PowerSeries

namespace MMW

lemma agree_mul {F F' G G' : R⟦X⟧} {r : ℕ} (hF : ∀ j ≤ r, coeff j F = coeff j F')
    (hG : ∀ j ≤ r, coeff j G = coeff j G') : ∀ j ≤ r, coeff j (F * G) = coeff j (F' * G') := by
  intro j hj
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  rw [hF _ (by omega), hG _ (by omega)]

lemma agree_pow {F F' : R⟦X⟧} {r : ℕ} (hF : ∀ j ≤ r, coeff j F = coeff j F') (k : ℕ) :
    ∀ j ≤ r, coeff j (F ^ k) = coeff j (F' ^ k) := by
  induction k with
  | zero => intro j _; rfl
  | succ k ih => rw [pow_succ, pow_succ]; exact agree_mul ih hF

/-- The truncation `A_r = Σ_{i=1}^{r} h_i v^i`. -/
noncomputable def Ar (r : ℕ) : R⟦X⟧ := ∑ i ∈ Icc 1 r, C (MvPolynomial.X i) * X ^ i

lemma Ar_agree (r : ℕ) : ∀ j ≤ r, coeff j A = coeff j (Ar r) := by
  intro j hj
  rw [Ar, map_sum, coeff_A]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  unfold aa
  by_cases h0 : j = 0
  · simp [h0]
  · rw [if_neg h0, if_pos (by rw [mem_Icc]; omega)]

lemma monomial_of_fun (s : Finset ℕ) (κ : ℕ → ℕ) :
    ∏ i ∈ s, (MvPolynomial.X i : R) ^ κ i =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (κ i)) 1 := by
  rw [MvPolynomial.monomial_sum_one]
  exact prod_congr rfl fun i _ => MvPolynomial.X_pow_eq_monomial

lemma efac_fun (s : Finset ℕ) (κ : ℕ → ℕ) :
    efac (∑ i ∈ s, Finsupp.single i (κ i)) = ∏ i ∈ s, (κ i).factorial := by
  classical
  have hval : ∀ j, (∑ i ∈ s, Finsupp.single i (κ i)) j = if j ∈ s then κ j else 0 := by
    intro j
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [sum_ite_eq']
  have hsupp : (∑ i ∈ s, Finsupp.single i (κ i)).support ⊆ s := by
    intro j hj
    rw [Finsupp.mem_support_iff, hval] at hj
    by_contra hc; exact hj (if_neg hc)
  rw [efac, Finsupp.prod_of_support_subset _ hsupp _ (by simp)]
  refine prod_congr rfl fun i hi => ?_
  rw [hval, if_pos hi]

/-- `[v^r] A^k / k!` is EGF-integral (multinomial theorem). -/
lemma EI_A_pow (k r : ℕ) : EI (((k.factorial : ℚ))⁻¹ • coeff r (A ^ k)) := by
  classical
  rw [agree_pow (Ar_agree r) k r le_rfl, Ar, sum_pow_eq_sum_piAntidiag, map_sum, smul_sum]
  refine EI_sum _ _ fun κ hκ => ?_
  rw [mem_piAntidiag] at hκ
  have hp : ∏ i ∈ Icc 1 r, (C (MvPolynomial.X i) * X ^ i : R⟦X⟧) ^ κ i =
      C (∏ i ∈ Icc 1 r, (MvPolynomial.X i : R) ^ κ i) * X ^ (∑ i ∈ Icc 1 r, i * κ i) := by
    rw [map_prod, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [mul_pow, map_pow, ← pow_mul, mul_comm i]
  rw [hp, ← mul_assoc, show ((Nat.multinomial (Icc 1 r) κ : ℕ) : R⟦X⟧) =
    C ((Nat.multinomial (Icc 1 r) κ : ℕ) : R) by simp, ← map_mul, coeff_C_mul_X_pow]
  split_ifs
  · rw [monomial_of_fun]
    intro e
    rw [MvPolynomial.coeff_smul, ← map_natCast (MvPolynomial.C (σ := ℕ) (R := ℚ)),
      MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
    split_ifs with he
    · refine ⟨1, ?_⟩
      rw [← he, efac_fun, smul_eq_mul]
      have hspec := Nat.multinomial_spec (Icc 1 r) κ
      rw [hκ.1] at hspec
      have : ((k.factorial : ℕ) : ℚ) = (∏ i ∈ Icc 1 r, (κ i).factorial : ℕ) *
          (Nat.multinomial (Icc 1 r) κ : ℕ) := by rw [← hspec]; push_cast; ring
      rw [this]
      have h1 : ((∏ i ∈ Icc 1 r, (κ i).factorial : ℕ) : ℚ) ≠ 0 := by positivity
      have h2 : ((Nat.multinomial (Icc 1 r) κ : ℕ) : ℚ) ≠ 0 := by
        have := Nat.multinomial_pos (Icc 1 r) κ; positivity
      field_simp
      simp
    · exact ⟨0, by simp⟩
  · rw [smul_zero]; exact EI_zero

end MMW
end CC15

section CC16
open Finset PowerSeries

namespace MMW

lemma dFl' : d⁄dX Fl = mk fun _ => 1 := by
  ext1 n
  rw [coeff_derivative, Fl, coeff_mk, coeff_mk, show ((n : R) + 1) = ((n + 1 : ℕ) : R) by
    push_cast; ring, mul_cast, Algebra.smul_def, ← map_mul,
    mul_inv_cancel₀ (by positivity), map_one]

/-- `G_d = F^d / d!` with `F = -log(1-x)`. -/
noncomputable def Gd (d : ℕ) : R⟦X⟧ := Fl ^ d * fr d

lemma dGd (d : ℕ) : d⁄dX (Gd (d + 1)) = (mk fun _ => 1) * Gd d := by
  simp only [Gd, Derivation.leibniz, derivative_pow, dFl', dfr, smul_eq_mul, Nat.add_sub_cancel,
    mul_zero, zero_add]
  rw [← fr_succ d]; ring

lemma coeff0_Fl : coeff 0 Fl = 0 := by simp [Fl]

/-- The coefficients of `F^d/d!` are integers divided by `k!`. -/
lemma Gd_int (d k : ℕ) : ∃ c : ℤ, coeff k (Gd d) = algebraMap ℚ R ((c : ℚ) / k.factorial) := by
  induction d generalizing k with
  | zero =>
    refine ⟨if k = 0 then 1 else 0, ?_⟩
    rw [Gd, pow_zero, one_mul, fr_zero, coeff_one]
    split_ifs with h <;> simp [h]
  | succ d ih =>
    cases k with
    | zero =>
      refine ⟨0, ?_⟩
      rw [Gd, coeff_zero_eq_constantCoeff_apply, map_mul, map_pow,
        ← coeff_zero_eq_constantCoeff_apply, coeff0_Fl]; simp
    | succ k =>
      choose c hc using ih
      refine ⟨∑ i ∈ range (k + 1), c i * ((k.factorial / i.factorial : ℕ) : ℤ), ?_⟩
      have h1 := coeff_derivative (Gd (d + 1)) k
      rw [dGd, coeff_mul, show ((k : R) + 1) = ((k + 1 : ℕ) : R) by push_cast; ring, mul_cast] at h1
      have h2 : ∑ x ∈ antidiagonal k, coeff x.1 (mk fun _ => (1 : R)) * coeff x.2 (Gd d) =
          algebraMap ℚ R (∑ i ∈ range (k + 1), (c i : ℚ) / i.factorial) := by
        rw [map_sum, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          coeff i (mk fun _ => (1 : R)) * coeff j (Gd d))]
        rw [← sum_range_reflect]
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [coeff_mk, one_mul, show k - (k + 1 - 1 - i) = i by omega, hc]
      rw [h2] at h1
      have h3 : coeff (k + 1) (Gd (d + 1)) =
          ((k + 1 : ℕ) : ℚ)⁻¹ • algebraMap ℚ R (∑ i ∈ range (k + 1), (c i : ℚ) / i.factorial) := by
        rw [h1, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      rw [h3, Algebra.smul_def, ← map_mul]
      congr 1
      rw [Int.cast_sum, mul_sum, sum_div]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have hd : i.factorial ∣ k.factorial := Nat.factorial_dvd_factorial (by omega)
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hd (by positivity), Nat.factorial_succ]
      have : (i.factorial : ℚ) ≠ 0 := by positivity
      have : (k.factorial : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp

lemma subst_fr (d : ℕ) : (fr d).subst A = fr d := by
  rw [fr, subst_C]; rfl

lemma Λ_pow (d : ℕ) : Λ ^ d * fr d = (Gd d).subst A := by
  rw [Gd, subst_mul hsA, subst_pow hsA, subst_fr, Λ]

lemma EIs_Λpow (d : ℕ) : EIs (Λ ^ d * fr d) := fun r => by
  rw [Λ_pow, coeff_subst_A]
  refine EI_sum _ _ fun k _ => ?_
  obtain ⟨c, hc⟩ := Gd_int d k
  rw [hc, div_eq_mul_inv, map_mul, mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def]
  exact EI_zsmul (EI_A_pow k r) c

lemma EIs_Λ : EIs Λ := by
  have := EIs_Λpow 1
  rwa [pow_one, fr, Nat.factorial_one, Nat.cast_one, inv_one, map_one, map_one, mul_one] at this

lemma EIs_Γ (a : ℕ) : EIs (Γ (ga a)) := fun r => by
  rw [Γ, coeff_mk]
  have := EI_zsmul (EIs_Λ r) ((r - 1).choose a)
  simpa [ga] using this

lemma EIs_one_sub_A : EIs (1 - A) := fun n => by
  rw [map_sub, coeff_A, coeff_one]
  refine EI_sub ?_ (EI_aa n)
  split_ifs
  · exact EI_one
  · exact EI_zero

lemma EIs_Q (a d : ℕ) : EIs (Q a d) := by
  unfold Q
  rw [mul_assoc]
  exact EIs_mul (EIs_mul (EIs_Γ a) EIs_one_sub_A) (EIs_Λpow d)

end MMW
end CC16

section CC17
open Finset PowerSeries

namespace MMW

lemma efac_parts (m : Multiset ℕ) :
    efac (Multiset.toFinsupp m) = ∏ k ∈ m.toFinset, (m.count k).factorial := by
  rw [efac, Finsupp.prod, Multiset.toFinsupp_support]; rfl

/-- **Conjecture 7, stronger form.** `ξ(μ, i, j) · ∏_k m_k(μ)!` is an integer. -/
theorem conjecture7_strong (n : ℕ) (μ : Nat.Partition n) (i j : ℕ) :
    ∃ z : ℤ, ξ n μ i j * (∏ k ∈ μ.parts.toFinset, (μ.parts.count k).factorial : ℕ) = z := by
  by_cases hi : i = 0
  · exact ⟨0, by simp [ξ, hi]⟩
  by_cases hij : n ≤ i + j
  · exact ⟨0, by simp [ξ, hi, step1_zero hij]⟩
  have hc := claim (n := n) (a := i) (b := j) (by omega) (by omega) (by omega) μ
  obtain ⟨z, hz⟩ := EIs_Q i (n - 1 - i - j) n (Multiset.toFinsupp μ.parts)
  rw [efac_parts, ← hc] at hz
  refine ⟨(-1) ^ (n + Multiset.card μ.parts) * z, ?_⟩
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← hz]
  have : (-1 : ℚ) ^ (n + Multiset.card μ.parts) * (-1) ^ (n + Multiset.card μ.parts) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  linear_combination (-(ξ n μ i j * (∏ k ∈ μ.parts.toFinset, (μ.parts.count k).factorial : ℕ))) * this

/-- **Conjecture 7 (z-integrality).** `ξ(μ, i, j) · z_μ` is an integer. -/
theorem conjecture7 (n : ℕ) (μ : Nat.Partition n) (i j : ℕ) :
    ∃ z : ℤ, ξ n μ i j * zz μ.parts = z := by
  obtain ⟨z, hz⟩ := conjecture7_strong n μ i j
  refine ⟨z * ∏ k ∈ μ.parts.toFinset, (k ^ μ.parts.count k : ℕ), ?_⟩
  rw [zz, prod_mul_distrib]
  push_cast
  rw [← hz]; push_cast; ring

end MMW
end CC17


/-! ## Link with Mathlib's symmetric polynomials

In `N` variables (`MvPolynomial (Fin N) ℚ`), with Mathlib's `hsymm` and `psum`: the generating
function of the `h_k` is `∏ 1/(1 - x_j t)`, its logarithmic derivative gives the `p_r`, so the `p_r`
defined here from Newton's identities evaluate to Mathlib's `psum` (`ev_p`), and the paper's `Ψ_n`
has h-coefficients `ξ` (`psi_h_expansion`). The `h_μ` with `μ ⊢ n` are linearly independent once
`N ≥ n` (`hsymmPart_indep`, via `e`-Newton, the involution `h ↔ e` and Mathlib's fundamental
theorem `esymmAlgHom_fin_injective`), so these coefficients are unique (`xi_unique`). -/

section Link
open Finset PowerSeries

namespace MMW
namespace Link

variable (N : ℕ)

/-- Symmetric polynomials in `N` variables. -/
abbrev S := MvPolynomial (Fin N) ℚ

/-- `1 / (1 - x_j t) = Σ_k x_j^k t^k`. -/
noncomputable def Gj (j : Fin N) : (S N)⟦X⟧ := mk fun k => MvPolynomial.X j ^ k

/-- `Π_j 1/(1 - x_j t)`. -/
noncomputable def HN : (S N)⟦X⟧ := ∏ j, Gj N j

lemma coeff_HN (k : ℕ) : coeff k (HN N) = MvPolynomial.hsymm (Fin N) ℚ k := by
  classical
  rw [HN, coeff_prod]
  simp only [Gj, coeff_mk]
  rw [MvPolynomial.hsymm]
  symm
  refine sum_bij' (fun s _ => Multiset.toFinsupp s.1) (fun l hl => ⟨Finsupp.toMultiset l, by
      rw [mem_finsuppAntidiag] at hl; simp [Finsupp.card_toMultiset, Finsupp.sum_fintype, hl.1]⟩)
    (fun s _ => ?_) (fun l _ => mem_univ _) (fun s _ => ?_) (fun l _ => ?_) (fun s _ => ?_)
  · rw [mem_finsuppAntidiag]; refine ⟨?_, subset_univ _⟩
    have h2 : Multiset.card s.1 = k := s.2
    have h3 : ∀ i, (Multiset.toFinsupp s.1) i = s.1.count i := fun i => Multiset.toFinsupp_apply _ _
    show univ.sum (fun i => (Multiset.toFinsupp s.1) i) = k
    simp only [h3]; refine Eq.trans ?_ h2; rw [← Multiset.toFinset_sum_count_eq]
    exact (sum_subset (subset_univ _) fun i _ hi => by simpa using hi).symm
  · ext1; simp
  · simp
  · rw [Finset.prod_multiset_map_count]
    refine (prod_subset (subset_univ _) fun i _ hi => ?_).trans (prod_congr rfl fun i _ => ?_)
    · rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hi
      rw [hi, pow_zero]
    · simp

/-- `Σ_r p_{r+1} t^r`. -/
noncomputable def PN : (S N)⟦X⟧ := mk fun r => MvPolynomial.psum (Fin N) ℚ (r + 1)

lemma dGj (j : Fin N) : d⁄dX (Gj N j) = C (MvPolynomial.X j) * Gj N j ^ 2 := by
  ext k
  rw [coeff_derivative, coeff_C_mul, sq, coeff_mul]
  simp only [Gj, coeff_mk, ← pow_add]
  rw [sum_congr rfl fun x hx => by rw [mem_antidiagonal.1 hx], sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast; ring

lemma d_prod (s : Finset (Fin N)) :
    d⁄dX (∏ j ∈ s, Gj N j) = (∏ j ∈ s, Gj N j) * ∑ j ∈ s, C (MvPolynomial.X j) * Gj N j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, Derivation.leibniz, ih, dGj, smul_eq_mul, smul_eq_mul]
    ring

lemma sum_eq_PN : ∑ j, C (MvPolynomial.X j) * Gj N j = PN N := by
  ext r
  simp [Gj, PN, map_sum, coeff_C_mul, MvPolynomial.psum, pow_succ]
  exact sum_congr rfl fun j _ => by ring

lemma dHN : d⁄dX (HN N) = HN N * PN N := by
  rw [HN, d_prod, sum_eq_PN]

lemma constantCoeff_HN : constantCoeff (HN N) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_HN, MvPolynomial.hsymm_zero]

/-- Evaluation `h_i ↦ h_i(x_1, …, x_N)`. -/
noncomputable def ev : R →ₐ[ℚ] S N := MvPolynomial.aeval fun i => MvPolynomial.hsymm (Fin N) ℚ i

lemma ev_hh (i : ℕ) : ev N (hh i) = MvPolynomial.hsymm (Fin N) ℚ i := by
  unfold hh; split_ifs with h
  · subst h; simp [MvPolynomial.hsymm_zero]
  · simp [ev]

lemma map_H : map (ev N).toRingHom H = HN N := by
  ext1 k; rw [coeff_map, H, coeff_mk, coeff_HN]; exact ev_hh N k

lemma d_map (f : R →+* S N) (F : R⟦X⟧) : d⁄dX (map f F) = map f (d⁄dX F) := by
  ext n; simp [coeff_derivative, coeff_map, map_mul, map_natCast]

lemma map_Pd : map (ev N).toRingHom Pd = PN N := by
  have h1 := congrArg (map (ev N).toRingHom) dH
  rw [← d_map, map_mul, map_H, dHN] at h1
  have hu : IsUnit (HN N) := by
    rw [isUnit_iff_constantCoeff, constantCoeff_HN]; exact isUnit_one
  have : (PN N - map (ev N).toRingHom Pd) * HN N = 0 := by rw [sub_mul, ← h1]; ring
  exact (sub_eq_zero.1 ((hu.mul_left_eq_zero).1 this)).symm

/-- **Newton's identities, through Mathlib's symmetric polynomials.** The `p_r` of the main file evaluate
to the power sums. -/
theorem ev_p (r : ℕ) (hr : 1 ≤ r) : ev N (p r) = MvPolynomial.psum (Fin N) ℚ r := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have := congrArg (coeff r) (map_Pd N)
  rw [coeff_map, coeff_Pd] at this
  simpa [PN] using this

/-! ### `Ψ_n` is homogeneous: its monomials are the `h_μ` with `μ ⊢ n` -/

/-- weight `i` for `h_i` -/
def w1 : ℕ → ℕ := fun i => i
/-- weight that detects `h_0` -/
def w0 : ℕ → ℕ := fun i => if i = 0 then 1 else 0

/-- homogeneous of weighted degree `r`, with no `X 0` -/
def Hom (q : R) (r : ℕ) : Prop := MvPolynomial.IsWeightedHomogeneous w1 q r ∧ MvPolynomial.IsWeightedHomogeneous w0 q 0

lemma Hom.mul {q q' : R} {r r' : ℕ} (h : Hom q r) (h' : Hom q' r') : Hom (q * q') (r + r') :=
  ⟨h.1.mul h'.1, by simpa using h.2.mul h'.2⟩

lemma Hom.add {q q' : R} {r : ℕ} (h : Hom q r) (h' : Hom q' r) : Hom (q + q') r := ⟨h.1.add h'.1, h.2.add h'.2⟩
lemma Hom.sub {q q' : R} {r : ℕ} (h : Hom q r) (h' : Hom q' r) : Hom (q - q') r := ⟨h.1.sub h'.1, h.2.sub h'.2⟩
lemma Hom.smul {q : R} {r : ℕ} (h : Hom q r) (c : ℚ) : Hom (c • q) r := by
  rw [MvPolynomial.smul_eq_C_mul]; exact ⟨h.1.C_mul c, h.2.C_mul c⟩
lemma Hom.sum {ι : Type*} (s : Finset ι) (f : ι → R) {r : ℕ} (h : ∀ i ∈ s, Hom (f i) r) : Hom (∑ i ∈ s, f i) r :=
  ⟨MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => (h i hi).1,
    MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => (h i hi).2⟩
lemma hom_one : Hom (1 : R) 0 := ⟨MvPolynomial.isWeightedHomogeneous_one _ _, MvPolynomial.isWeightedHomogeneous_one _ _⟩

lemma hom_hh {i : ℕ} (hi : 1 ≤ i) : Hom (hh i) i := by
  unfold hh; rw [if_neg (by omega)]
  refine ⟨?_, ?_⟩
  · have := MvPolynomial.isWeightedHomogeneous_X ℚ w1 i; simpa [w1] using this
  · have := MvPolynomial.isWeightedHomogeneous_X ℚ w0 i; simpa [w0, show i ≠ 0 by omega] using this

lemma p_rec (r : ℕ) (hr : 1 ≤ r) : p r = (r : ℚ) • hh r - ∑ i ∈ Ico 1 r, p i * hh (r - i) := by
  rw [newton r hr, Icc_eq_cons_Ico hr, Finset.sum_cons, Nat.sub_self, hh, if_pos rfl, mul_one]
  ring

lemma hom_p (r : ℕ) (hr : 1 ≤ r) : Hom (p r) r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rw [p_rec r hr]
    refine (hom_hh hr).smul _ |>.sub (Hom.sum _ _ fun i hi => ?_)
    rw [mem_Ico] at hi
    have := (ih i hi.2 hi.1).mul (hom_hh (i := r - i) (by omega))
    rwa [show i + (r - i) = r by omega] at this

lemma hom_pp (m : Multiset ℕ) (hm : ∀ i ∈ m, 1 ≤ i) : Hom (pp p m) m.sum := by
  induction m using Multiset.induction_on with
  | empty => simpa [pp] using hom_one
  | cons a m ih =>
    simp only [pp, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] at ih ⊢
    exact (hom_p a (hm a (Multiset.mem_cons_self _ _))).mul (ih fun i hi => hm i (Multiset.mem_cons_of_mem hi))

lemma hom_Ψc (n a b : ℕ) : Hom (Ψc n a b) n := by
  unfold Ψc
  refine Hom.sum _ _ fun l _ => Hom.smul ?_ _
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Hom.smul ?_ _
  have := hom_pp l.parts fun i hi => l.parts_pos hi
  rwa [l.parts_sum] at this

lemma weight_w0 (m : ℕ →₀ ℕ) : Finsupp.weight w0 m = m 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [w0, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']; split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

lemma sum_toMultiset (m : ℕ →₀ ℕ) : (Finsupp.toMultiset m).sum = Finsupp.weight w1 m := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, Multiset.sum_add, hf, hg]
  | single a b => simp [w1, Finsupp.weight_apply, Finsupp.sum_single_index, Multiset.sum_nsmul]

lemma Ψc_eq (n a b : ℕ) : Ψc n a b = ∑ μ : Nat.Partition n,
    MvPolynomial.monomial (Multiset.toFinsupp μ.parts) ((Ψc n a b).coeff (Multiset.toFinsupp μ.parts)) := by
  classical
  have hinj : Function.Injective fun μ : Nat.Partition n => Multiset.toFinsupp μ.parts := by
    intro μ ν h; exact Nat.Partition.ext (Multiset.toFinsupp.injective h)
  rw [← sum_image (f := fun m => MvPolynomial.monomial m ((Ψc n a b).coeff m)) (fun x _ y _ h => hinj h)]
  conv_lhs => rw [(Ψc n a b).as_sum]
  refine sum_subset (fun m hm => ?_) (fun m _ hm => ?_)
  · have hc := MvPolynomial.mem_support_iff.1 hm
    have h1 := (hom_Ψc n a b).1 hc
    have h0 := (hom_Ψc n a b).2 hc
    rw [weight_w0] at h0
    refine mem_image.2 ⟨⟨Finsupp.toMultiset m, fun {i} hi => ?_, by rw [sum_toMultiset, h1]⟩, mem_univ _, ?_⟩
    · rw [Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at hi
      exact Nat.pos_of_ne_zero fun h => hi (h ▸ h0)
    · exact Finsupp.toMultiset_toFinsupp m |>.symm ▸ rfl
  · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]

lemma ev_monomial (μ : Nat.Partition n) (c : ℚ) :
    ev N (MvPolynomial.monomial (Multiset.toFinsupp μ.parts) c) = c • MvPolynomial.hsymmPart (Fin N) ℚ μ := by
  classical
  rw [ev, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  congr 1
  rw [MvPolynomial.hsymmPart, Finset.prod_multiset_map_count, Finsupp.prod]
  rw [Multiset.toFinsupp_support]
  exact prod_congr rfl fun i _ => by rw [Multiset.toFinsupp_apply]

lemma ev_pp (m : Multiset ℕ) (hm : ∀ i ∈ m, 1 ≤ i) :
    ev N (pp p m) = (m.map (MvPolynomial.psum (Fin N) ℚ)).prod := by
  rw [pp, map_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun i hi => ev_p N i (hm i hi)

/-- **`ξ(μ, i, j)` are the coefficients of `Ψ_n` in the basis `h_μ`** (existence). In `N` variables, for
any `N`, `Σ_{λ ⊢ n} ψ(λ, i, j) p_λ / z_λ = Σ_{μ ⊢ n} ξ(μ, i, j) h_μ`, where `p_λ` and `h_μ` are Mathlib's
power sums and complete homogeneous symmetric polynomials (`psumPart`, `hsymmPart`). -/
theorem psi_h_expansion (n i j : ℕ) (hi : i ≠ 0) :
    ∑ l : Nat.Partition n, ((zz l.parts : ℚ)⁻¹ * ψ n l.parts i j) • MvPolynomial.psumPart (Fin N) ℚ l =
      ∑ μ : Nat.Partition n, ξ n μ i j • MvPolynomial.hsymmPart (Fin N) ℚ μ := by
  have h1 := congrArg (ev N) (Ψc_eq n i j)
  rw [map_sum] at h1
  simp only [ev_monomial] at h1
  have h2 : ev N (Ψc n i j) = ∑ l : Nat.Partition n,
      ((zz l.parts : ℚ)⁻¹ * ψ n l.parts i j) • MvPolynomial.psumPart (Fin N) ℚ l := by
    unfold Ψc
    rw [map_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [map_smul, map_mul, AlgHom.commutes, ev_pp N _ fun k hk => l.parts_pos hk, MvPolynomial.psumPart,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]
  rw [← h2, h1]
  exact sum_congr rfl fun μ _ => by simp [ξ, hi]

/-! ### The `h_μ` with `μ ⊢ n` are linearly independent in `N ≥ n` variables -/

/-- `Σ_k (-1)^k e_k t^k`. -/
noncomputable def EN : (S N)⟦X⟧ := mk fun k => (-1) ^ k * MvPolynomial.esymm (Fin N) ℚ k

lemma dEN : d⁄dX (EN N) = -(EN N * PN N) := by
  ext1 n
  rw [coeff_derivative, map_neg, coeff_mul]
  simp only [EN, PN, coeff_mk]
  have hN := MvPolynomial.mul_esymm_eq_sum (Fin N) ℚ (n + 1)
  rw [sum_filter, Finset.Nat.sum_antidiagonal_succ'] at hN
  simp only [lt_irrefl, if_false, zero_add] at hN
  rw [sum_congr rfl fun x hx => if_pos (by have := (mem_antidiagonal.1 hx); omega)] at hN
  have e1 : (-1 : S N) ^ (n + 1) * (-1) ^ (n + 1 + 1) = -1 := by
    rw [← pow_add]; exact (show Odd (n + 1 + (n + 1 + 1)) by exact ⟨n + 1, by ring⟩).neg_one_pow
  calc (-1) ^ (n + 1) * MvPolynomial.esymm (Fin N) ℚ (n + 1) * ((n : S N) + 1)
      = (-1) ^ (n + 1) * (((n + 1 : ℕ) : S N) * MvPolynomial.esymm (Fin N) ℚ (n + 1)) := by push_cast; ring
    _ = _ := by
      rw [hN, ← mul_assoc, e1, neg_one_mul]

lemma deriv_zero_const {F : (S N)⟦X⟧} (h : d⁄dX F = 0) : F = C (constantCoeff F) := by
  ext1 n
  rcases n with _ | n
  · simp
  · have := congrArg (coeff n) h
    rw [coeff_derivative, map_zero] at this
    have hne : ((n : S N) + 1) ≠ 0 := by
      have : ((n + 1 : ℕ) : S N) ≠ 0 := by
        rw [← map_natCast (MvPolynomial.C : ℚ →+* S N)]; exact (MvPolynomial.C_ne_zero).2 (by positivity)
      simpa using this
    rw [coeff_C, if_neg (by omega)]
    exact (mul_eq_zero.1 this).resolve_right hne

lemma HN_EN : HN N * EN N = 1 := by
  have hd : d⁄dX (HN N * EN N) = 0 := by
    rw [Derivation.leibniz, dHN, dEN, smul_eq_mul, smul_eq_mul]; ring
  rw [deriv_zero_const N hd, map_mul, constantCoeff_HN]
  simp [EN, ← coeff_zero_eq_constantCoeff_apply, MvPolynomial.esymm_zero]

/-- `Σ_i (-1)^i Y_i t^i` with `Y_0 = 1`. -/
noncomputable def AQ : R⟦X⟧ := mk fun i => if i = 0 then 1 else (-1 : R) ^ i * MvPolynomial.X i

lemma constantCoeff_AQ : constantCoeff AQ = ((1 : Rˣ) : R) := by
  simp [AQ, ← coeff_zero_eq_constantCoeff_apply]

/-- `1 / AQ`. -/
noncomputable def QS : R⟦X⟧ := invOfUnit AQ 1

lemma QS_AQ : QS * AQ = 1 := by rw [mul_comm]; exact mul_invOfUnit AQ 1 constantCoeff_AQ

/-- `Q_k`: `h_k` written in the `e_i`. -/
noncomputable def Q (k : ℕ) : R := coeff k QS

/-- Evaluation `Y_i ↦ e_i(x_1, …, x_N)`. -/
noncomputable def evE : R →ₐ[ℚ] S N := MvPolynomial.aeval fun i => MvPolynomial.esymm (Fin N) ℚ i

lemma map_AQ : map (evE N).toRingHom AQ = EN N := by
  ext1 k; rw [coeff_map, AQ, EN, coeff_mk, coeff_mk]
  split_ifs with h
  · subst h; simp [MvPolynomial.esymm_zero]
  · simp [evE]

lemma evE_Q (k : ℕ) : evE N (Q k) = MvPolynomial.hsymm (Fin N) ℚ k := by
  have h1 := congrArg (map (evE N).toRingHom) QS_AQ
  rw [map_mul, map_AQ, map_one] at h1
  have h2 : map (evE N).toRingHom QS = HN N := by
    calc _ = map (evE N).toRingHom QS * (HN N * EN N) := by rw [HN_EN, mul_one]
      _ = HN N * (map (evE N).toRingHom QS * EN N) := by ring
      _ = HN N := by rw [h1, mul_one]
  have := congrArg (coeff k) h2
  rwa [coeff_map, coeff_HN] at this

/-- The involution `Y_i ↦ Q_i` (keeping `Y_0`). -/
noncomputable def φ : R →ₐ[ℚ] R := MvPolynomial.aeval fun i => if i = 0 then MvPolynomial.X 0 else Q i

lemma Q_zero : Q 0 = 1 := by
  rw [Q, QS, coeff_zero_eq_constantCoeff_apply, constantCoeff_invOfUnit]; simp

/-- `Σ_i Y_i t^i` with `Y_0 = 1`. -/
noncomputable def YS : R⟦X⟧ := mk fun i => if i = 0 then 1 else MvPolynomial.X i

lemma rescale_AQ : rescale (-1 : R) AQ = YS := by
  ext1 i; rw [coeff_rescale, AQ, YS, coeff_mk, coeff_mk]
  split_ifs with h
  · subst h; simp
  · rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp

lemma map_φ_AQ : map φ.toRingHom AQ = rescale (-1 : R) QS := by
  ext1 i; rw [coeff_map, coeff_rescale, AQ, coeff_mk]
  split_ifs with h
  · subst h; simp only [pow_zero, one_mul, map_one]; rw [← Q, Q_zero]
  · simp [φ, h]; rfl

lemma φ_Q (k : ℕ) (hk : k ≠ 0) : φ (Q k) = MvPolynomial.X k := by
  have h1 := congrArg (map φ.toRingHom) QS_AQ
  rw [map_mul, map_φ_AQ, map_one] at h1
  have h2 := congrArg (rescale (-1 : R)) QS_AQ
  rw [map_mul, rescale_AQ, map_one] at h2
  have hu : IsUnit (rescale (-1 : R) QS) := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, ← Q, Q_zero]; simp
  have h3 : map φ.toRingHom QS = YS := by
    have : (map φ.toRingHom QS - YS) * rescale (-1 : R) QS = 0 := by
      rw [sub_mul, h1, mul_comm YS, h2, sub_self]
    exact sub_eq_zero.1 ((hu.mul_left_eq_zero).1 this)
  have := congrArg (coeff k) h3
  rw [coeff_map, YS, coeff_mk, if_neg hk] at this
  exact this

lemma φ_φ : φ.comp φ = AlgHom.id ℚ R := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i = 0
  · subst hi; simp [φ]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply]
    rw [show φ (MvPolynomial.X i) = Q i by simp [φ, hi], φ_Q i hi]

lemma hom_Q (k : ℕ) : Hom (Q k) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | n
    · rw [Q_zero]; exact hom_one
    · have h := congrArg (coeff (n + 1)) QS_AQ
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ', coeff_one, if_neg (by omega)] at h
      simp only [AQ, coeff_mk, if_pos rfl, mul_one, Nat.succ_ne_zero, if_false, if_true] at h
      change Q (n + 1) + ∑ x ∈ antidiagonal n, Q x.1 * ((-1) ^ (x.2 + 1) * MvPolynomial.X (x.2 + 1)) = 0 at h
      rw [eq_neg_of_add_eq_zero_left h]
      refine Hom.sub (by simpa using Hom.sum (r := n + 1) (∅ : Finset ℕ) (fun _ => (0 : R)) (by simp))
        (Hom.sum _ _ fun x hx => ?_) |> fun h => by simpa using h
      have hx' := mem_antidiagonal.1 hx
      have h1 := ih x.1 (by omega)
      have h2 : Hom ((-1 : R) ^ (x.2 + 1) * MvPolynomial.X (x.2 + 1)) (x.2 + 1) := by
        have := (hom_hh (i := x.2 + 1) (by omega)).smul ((-1 : ℚ) ^ (x.2 + 1))
        rw [hh, if_neg (by omega), MvPolynomial.smul_eq_C_mul] at this
        simpa using this
      have := h1.mul h2
      rwa [show x.1 + (x.2 + 1) = n + 1 by omega] at this

lemma vars_of_hom {q : R} {r : ℕ} (h : Hom q r) {x : ℕ} (hx : x ∈ q.vars) : 1 ≤ x ∧ x ≤ r := by
  classical
  obtain ⟨d, hd, hxd⟩ := (MvPolynomial.mem_vars_iff_mem_support x).1 hx
  have hc := MvPolynomial.mem_support_iff.1 hd
  have h1 := h.1 hc
  have h0 := h.2 hc
  rw [weight_w0] at h0
  have hdx : d x ≠ 0 := Finsupp.mem_support_iff.1 hxd
  refine ⟨Nat.pos_of_ne_zero fun h => hdx (h ▸ h0), ?_⟩
  rw [← h1, Finsupp.weight_apply, Finsupp.sum]
  calc x ≤ d x • w1 x := by simp [w1]; exact Nat.le_mul_of_pos_left x (Nat.pos_of_ne_zero hdx)
    _ ≤ _ := single_le_sum (f := fun i => d i • w1 i) (fun i _ => Nat.zero_le _) hxd

/-- `ev = evE ∘ φ`. -/
lemma ev_eq : ev N = (evE N).comp φ := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i = 0
  · subst hi; simp [ev, evE, φ, MvPolynomial.hsymm_zero, MvPolynomial.esymm_zero]
  · simp only [AlgHom.comp_apply]
    rw [show φ (MvPolynomial.X i) = Q i by simp [φ, hi], evE_Q]; simp [ev]

/-- **The `h_μ`, `μ ⊢ n`, are linearly independent in `N ≥ n` variables**, so the coefficients in
`psi_h_expansion` are unique. -/
theorem hsymmPart_indep (n : ℕ) (hn : n ≤ N) (c c' : Nat.Partition n → ℚ)
    (h : ∑ μ, c μ • MvPolynomial.hsymmPart (Fin N) ℚ μ = ∑ μ, c' μ • MvPolynomial.hsymmPart (Fin N) ℚ μ) :
    c = c' := by
  classical
  set d := c - c'
  set F : R := ∑ μ : Nat.Partition n, MvPolynomial.monomial (Multiset.toFinsupp μ.parts) (d μ)
  have hF : ev N F = 0 := by
    simp only [F, map_sum, ev_monomial, d, Pi.sub_apply, sub_smul, sum_sub_distrib, h, sub_self]
  rw [ev_eq, AlgHom.comp_apply] at hF
  -- `φ F` only involves the variables `1, …, n`
  have hvars : ∀ x ∈ (φ F).vars, 1 ≤ x ∧ x ≤ n := by
    intro x hx
    rw [φ, MvPolynomial.aeval_eq_bind₁] at hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.1 (MvPolynomial.vars_bind₁ _ _ hx)
    have hiF : 1 ≤ i ∧ i ≤ n := by
      obtain ⟨m, hm, him⟩ := (MvPolynomial.mem_vars_iff_mem_support i).1 hi
      have hm' := MvPolynomial.mem_support_iff.1 hm
      simp only [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hm'
      obtain ⟨μ, -, hμ⟩ := exists_ne_zero_of_sum_ne_zero hm'
      rw [ite_ne_right_iff] at hμ
      rw [← hμ.1, Multiset.toFinsupp_support, Multiset.mem_toFinset] at him
      exact ⟨μ.parts_pos him, μ.parts_sum ▸ Multiset.le_sum_of_mem him⟩
    have hi0 : i ≠ 0 := by omega
    simp only [hi0, if_false] at hxi
    have := vars_of_hom (hom_Q i) hxi
    omega
  obtain ⟨G, hG⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range (φ F) (fun j : Fin N => (j : ℕ) + 1)
    (fun a b hab => Fin.ext (by simpa using hab)) (fun x hx => by
      have := hvars x hx
      exact ⟨⟨x - 1, by omega⟩, by simp; omega⟩)
  have hG0 : G = 0 := by
    apply MvPolynomial.esymmAlgHom_fin_injective (n := N) (m := N) ℚ le_rfl
    rw [map_zero]
    apply Subtype.ext
    rw [MvPolynomial.esymmAlgHom_apply]
    have : evE N (MvPolynomial.rename (fun j : Fin N => (j : ℕ) + 1) G) = 0 := by rw [hG]; exact hF
    rw [evE, MvPolynomial.aeval_rename] at this
    exact this
  have hF0 : F = 0 := by
    have := congrArg φ hG
    rw [hG0, map_zero, map_zero] at this
    have h2 : φ (φ F) = F := by rw [← AlgHom.comp_apply, φ_φ]; rfl
    rw [h2] at this; exact this.symm
  funext ν
  have := congrArg (fun p : R => p.coeff (Multiset.toFinsupp ν.parts)) hF0
  simp only [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at this
  rw [sum_eq_single ν (fun μ _ hμ => if_neg fun h => hμ (Nat.Partition.ext
    (by simpa using congrArg Finsupp.toMultiset h))) (by simp), if_pos rfl] at this
  exact sub_eq_zero.1 this

/-- **The link.** In `N ≥ n` variables, the numbers `ξ n μ i j` are the one and only coefficients
of `Ψ_n` (the paper's power-sum formula, in Mathlib's `psum`) in the complete homogeneous basis
(Mathlib's `hsymm`). -/
theorem xi_unique (n i j : ℕ) (hi : i ≠ 0) (hn : n ≤ N) (c : Nat.Partition n → ℚ)
    (h : ∑ l : Nat.Partition n, ((zz l.parts : ℚ)⁻¹ * ψ n l.parts i j) • MvPolynomial.psumPart (Fin N) ℚ l
      = ∑ μ, c μ • MvPolynomial.hsymmPart (Fin N) ℚ μ) :
    c = fun μ => ξ n μ i j :=
  hsymmPart_indep N n hn _ _ (h.symm.trans (psi_h_expansion N n i j hi))

end Link


end MMW

end Link

#print axioms MMW.conjecture6
#print axioms MMW.conjecture7
#print axioms MMW.conjecture7_strong
#print axioms MMW.newton
#print axioms MMW.Link.ev_p
#print axioms MMW.Link.psi_h_expansion
#print axioms MMW.Link.hsymmPart_indep
#print axioms MMW.Link.xi_unique
