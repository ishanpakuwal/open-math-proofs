import Mathlib

/-!
# Permutations with order coprime to m: eventual monotonicity
(Bamberg, Glasby, Harper and Praeger, Question 5)

AI-assisted proof (Claude)

`CopPerm.rho n m` is the proportion of permutations in Sym(n) whose order is coprime to `m`, and
`CopPerm.ff n m = rho n m * (n/m)^(1 - φ(m)/m)`.
Main results: `CopPerm.eventually_strict` (every squarefree m ≥ 2, every b: eventually strictly
monotone along n = am+b) and `CopPerm.question5` (one a₀ for all residues b, every squarefree m).
Nothing is assumed.
-/

section
open Finset Function Equiv
noncomputable section
namespace CopPerm

/-- number of permutations of `Fin n` whose order is coprime to `m` -/
def cnt (m n : ℕ) : ℕ := Fintype.card {σ : Perm (Fin n) // Nat.Coprime (orderOf σ) m}
/-- proportion of permutations in `Sym(n)` whose order is coprime to `m` -/
def rho (n m : ℕ) : ℝ := cnt m n / (n.factorial : ℝ)

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- all cycles have length coprime to `m` -/
def AllC (m : ℕ) (σ : Perm α) : Prop := ∀ x, Nat.Coprime (minimalPeriod σ x) m
def Cyc (σ : Perm α) (i x : α) : Prop := ∃ k : ℕ, σ^[k] i = x
def OffC (m : ℕ) (i : α) (j : ℕ) (σ : Perm α) : Prop :=
  minimalPeriod σ i = j ∧ ∀ x, ¬ Cyc σ i x → Nat.Coprime (minimalPeriod σ x) m

lemma per_pos (σ : Perm α) (x : α) : 0 < minimalPeriod σ x := by
  refine minimalPeriod_pos_of_mem_periodicPts ⟨orderOf σ, orderOf_pos σ, ?_⟩
  unfold IsPeriodicPt IsFixedPt
  rw [← Perm.coe_pow, pow_orderOf_eq_one]; rfl

lemma order_iff (m : ℕ) (σ : Perm α) : Nat.Coprime (orderOf σ) m ↔ AllC m σ := by
  constructor
  · intro h x
    refine Nat.Coprime.coprime_dvd_left (IsPeriodicPt.minimalPeriod_dvd ?_) h
    unfold IsPeriodicPt IsFixedPt
    rw [← Perm.coe_pow, pow_orderOf_eq_one]; rfl
  · intro h
    refine Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one (n := ∏ x, minimalPeriod σ x) ?_) (Nat.Coprime.prod_left fun x _ => h x)
    ext x
    rw [Perm.coe_pow]
    exact (isPeriodicPt_minimalPeriod σ x).trans_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ x))

lemma per_cyc (σ : Perm α) (i x : α) (h : Cyc σ i x) : minimalPeriod σ x = minimalPeriod σ i := by
  obtain ⟨k, rfl⟩ := h
  exact minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.1 (per_pos σ i)) k

def nA (m : ℕ) (α : Type*) [Fintype α] [DecidableEq α] : ℕ := Nat.card {σ : Perm α // AllC m σ}
def nO (m : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (i : α) (j : ℕ) : ℕ := Nat.card {σ : Perm α // OffC m i j σ}

lemma per_congr (e : α ≃ β) (σ : Perm α) (x : α) : minimalPeriod (e.permCongr σ) (e x) = minimalPeriod σ x := by
  have h : ∀ k, (e.permCongr σ)^[k] (e x) = e (σ^[k] x) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', ih, iterate_succ_apply']; simp
  refine Nat.dvd_antisymm (IsPeriodicPt.minimalPeriod_dvd ?_) (IsPeriodicPt.minimalPeriod_dvd ?_)
  · unfold IsPeriodicPt IsFixedPt; rw [h, iterate_minimalPeriod]
  · unfold IsPeriodicPt IsFixedPt; apply e.injective; rw [← h, iterate_minimalPeriod]

lemma cyc_congr (e : α ≃ β) (σ : Perm α) (i x : α) : Cyc (e.permCongr σ) (e i) (e x) ↔ Cyc σ i x := by
  have h : ∀ k, (e.permCongr σ)^[k] (e i) = e (σ^[k] i) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', ih, iterate_succ_apply']; simp
  simp [Cyc, h]

lemma nO_congr (m : ℕ) (e : α ≃ β) (i : α) (j : ℕ) : nO m (e i) j = nO m i j := by
  symm
  refine Nat.card_congr (e.permCongr.subtypeEquiv fun σ => ?_)
  unfold OffC
  rw [per_congr]
  refine and_congr Iff.rfl ⟨fun h y hy => ?_, fun h x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [cyc_congr] at hy; rw [per_congr]; exact h x hy
  · have := h (e x) (by rwa [cyc_congr]); rwa [per_congr] at this

lemma nA_congr (m : ℕ) (e : α ≃ β) : nA m β = nA m α := by
  symm
  refine Nat.card_congr (e.permCongr.subtypeEquiv fun σ => ?_)
  refine ⟨fun h y => ?_, fun h x => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y; rw [per_congr]; exact h x
  · have := h (e x); rwa [per_congr] at this

lemma cnt_eq (m n : ℕ) : cnt m n = nA m (Fin n) := by
  unfold cnt nA; rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun σ => order_iff m σ)

/-- insert `none` before `i` -/
def ins (i : α) (σ : Perm α) : Perm (Option α) := swap none (some i) * optionCongr σ

lemma ins_none (i : α) (σ : Perm α) : ins i σ none = some i := by simp [ins]
lemma ins_some (i : α) (σ : Perm α) (y : α) : ins i σ (some y) = if σ y = i then none else some (σ y) := by
  simp only [ins, Perm.mul_apply, optionCongr_apply, Option.map_some]
  split_ifs with h
  · rw [h, swap_apply_right]
  · rw [swap_apply_of_ne_of_ne (by simp) (by simpa using h)]

lemma ins_iter (i : α) (σ : Perm α) (k : ℕ) (hk : k < minimalPeriod σ i) : (ins i σ)^[k + 1] none = some (σ^[k] i) := by
  induction k with
  | zero => simp [ins_none]
  | succ k ih =>
    rw [iterate_succ_apply', ih (by omega), ins_some, if_neg, iterate_succ_apply']
    rw [← iterate_succ_apply' (f := σ)]
    intro h
    exact absurd (IsPeriodicPt.minimalPeriod_le (Nat.succ_pos k) h) (not_le.2 hk)

lemma ins_last (i : α) (σ : Perm α) : (ins i σ)^[minimalPeriod σ i + 1] none = none := by
  have hp := per_pos σ i
  obtain ⟨r, hr⟩ : ∃ r, minimalPeriod σ i = r + 1 := ⟨minimalPeriod σ i - 1, by omega⟩
  rw [hr, iterate_succ_apply', ins_iter i σ r (by omega), ins_some, if_pos]
  rw [← iterate_succ_apply' (f := σ), Nat.succ_eq_add_one, ← hr]; exact iterate_minimalPeriod

lemma ins_per (i : α) (σ : Perm α) : minimalPeriod (ins i σ) none = minimalPeriod σ i + 1 := by
  refine le_antisymm (IsPeriodicPt.minimalPeriod_le (Nat.succ_pos _) (ins_last i σ)) ?_
  by_contra h
  have hp := per_pos (ins i σ) none
  obtain ⟨r, hr⟩ : ∃ r, minimalPeriod (ins i σ) none = r + 1 := ⟨minimalPeriod (ins i σ) none - 1, by omega⟩
  have := ins_iter i σ r (by omega)
  rw [← hr, iterate_minimalPeriod] at this
  exact absurd this (by simp)

lemma cyc_lt (σ : Perm α) (i x : α) (h : Cyc σ i x) : ∃ k < minimalPeriod σ i, σ^[k] i = x := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k % minimalPeriod σ i, Nat.mod_lt _ (per_pos σ i), iterate_mod_minimalPeriod_eq⟩

lemma cyc_iter (σ : Perm α) (i y : α) (k : ℕ) (h : Cyc σ i (σ^[k] y)) : Cyc σ i y := by
  obtain ⟨l, hl⟩ := h
  -- go round the cycle of `y`
  have hp := per_pos σ y
  refine ⟨(k * minimalPeriod σ y - k) + l, ?_⟩
  rw [iterate_add_apply, hl, ← iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_right k hp)]
  exact (isPeriodicPt_minimalPeriod σ y).const_mul k

lemma ins_off (i : α) (σ : Perm α) (y : α) (h : ¬ Cyc σ i y) (k : ℕ) : (ins i σ)^[k] (some y) = some (σ^[k] y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih, ins_some, if_neg, iterate_succ_apply']
    rw [← iterate_succ_apply' (f := σ)]
    intro h'
    exact h (cyc_iter σ i y (k + 1) ⟨0, h'.symm⟩)

lemma ins_cyc (i : α) (σ : Perm α) (y : α) : Cyc (ins i σ) none (some y) ↔ Cyc σ i y := by
  constructor
  · intro h
    obtain ⟨k, hk, h⟩ := cyc_lt _ _ _ h
    rw [ins_per] at hk
    rcases k with _ | k
    · simp at h
    · rw [ins_iter i σ k (by omega)] at h; exact ⟨k, Option.some.inj h⟩
  · intro h
    obtain ⟨k, hk, h⟩ := cyc_lt _ _ _ h
    exact ⟨k + 1, by rw [ins_iter i σ k hk, h]⟩

lemma ins_off_per (i : α) (σ : Perm α) (y : α) (h : ¬ Cyc σ i y) : minimalPeriod (ins i σ) (some y) = minimalPeriod σ y := by
  refine Nat.dvd_antisymm (IsPeriodicPt.minimalPeriod_dvd ?_) (IsPeriodicPt.minimalPeriod_dvd ?_)
  · unfold IsPeriodicPt IsFixedPt; rw [ins_off i σ y h, iterate_minimalPeriod]
  · unfold IsPeriodicPt IsFixedPt; apply Option.some_injective; rw [← ins_off i σ y h, iterate_minimalPeriod]

lemma ins_OffC (m : ℕ) (i : α) (j : ℕ) (σ : Perm α) : OffC m none (j + 1) (ins i σ) ↔ OffC m i j σ := by
  unfold OffC
  rw [ins_per]
  refine and_congr (by omega) ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have := h (some x) (by rwa [ins_cyc]); rwa [ins_off_per i σ x hx] at this
  · rcases x with _ | x
    · exact absurd ⟨0, rfl⟩ hx
    · rw [ins_cyc] at hx; rw [ins_off_per i σ x hx]; exact h x hx

lemma oc_iter (σ : Perm α) (k : ℕ) (y : α) : (optionCongr σ)^[k] (some y) = some (σ^[k] y) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih, iterate_succ_apply']; simp

lemma oc_none (σ : Perm α) (k : ℕ) : (optionCongr σ)^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih]; simp

lemma oc_OffC (m j : ℕ) (σ : Perm α) : OffC m none j (optionCongr σ) ↔ j = 1 ∧ AllC m σ := by
  have h1 : minimalPeriod (optionCongr σ) none = 1 := minimalPeriod_eq_one_iff_isFixedPt.2 (oc_none σ 1)
  have h2 : ∀ y, minimalPeriod (optionCongr σ) (some y) = minimalPeriod σ y := by
    intro y
    refine Nat.dvd_antisymm (IsPeriodicPt.minimalPeriod_dvd ?_) (IsPeriodicPt.minimalPeriod_dvd ?_)
    · unfold IsPeriodicPt IsFixedPt; rw [oc_iter, iterate_minimalPeriod]
    · unfold IsPeriodicPt IsFixedPt; apply Option.some_injective; rw [← oc_iter, iterate_minimalPeriod]
  unfold OffC AllC
  rw [h1]
  refine and_congr eq_comm ⟨fun h x => ?_, fun h x hx => ?_⟩
  · have := h (some x) (by rintro ⟨k, hk⟩; rw [oc_none] at hk; simp at hk)
    rwa [h2] at this
  · rcases x with _ | x
    · exact absurd ⟨0, rfl⟩ hx
    · rw [h2]; exact h x

lemma nO_option (m j : ℕ) : nO m (none : Option α) j = (if j = 1 then nA m α else 0) + ∑ i : α, Nat.card {σ : Perm α // OffC m none j (ins i σ)} := by
  unfold nO
  have e : {σ : Perm (Option α) // OffC m none j σ} ≃ {x : Option α × Perm α // OffC m none j (Perm.decomposeOption.symm x)} :=
    Perm.decomposeOption.subtypeEquiv fun σ => by rw [Equiv.symm_apply_apply]
  rw [Nat.card_congr e]
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product, Fintype.sum_option]
  congr 1
  · have : ∀ σ : Perm α, Perm.decomposeOption.symm (none, σ) = optionCongr σ := by
      intro σ; ext x; simp
    simp only [this, oc_OffC]
    unfold nA
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    split_ifs with h <;> simp [h]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
    have : ∀ σ : Perm α, Perm.decomposeOption.symm (some i, σ) = ins i σ := fun σ => by simp [ins]
    simp only [this]

lemma nO_zero (m : ℕ) (i : α) : nO m i 0 = 0 := by
  unfold nO
  rw [Nat.card_eq_zero]; left
  exact ⟨fun σ => absurd σ.2.1 (per_pos σ.1 i).ne'⟩

lemma nO_formula (m n : ℕ) (j : ℕ) (i : Fin (n + 1)) : nO m i (j + 1) = n.descFactorial j * cnt m (n - j) := by
  induction j generalizing n with
  | zero =>
    let e : Option (Fin n) ≃ Fin (n + 1) := (finSuccEquiv' i).symm
    have he : e none = i := by simp [e]
    rw [← he, nO_congr m e, nO_option, if_pos rfl]
    have : ∀ k : Fin n, Nat.card {σ : Perm (Fin n) // OffC m none (0 + 1) (ins k σ)} = 0 := by
      intro k
      exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => ins_OffC m k 0 σ)).trans (nO_zero m k)
    simp [this, cnt_eq]
  | succ j ih =>
    let e : Option (Fin n) ≃ Fin (n + 1) := (finSuccEquiv' i).symm
    have he : e none = i := by simp [e]
    rw [← he, nO_congr m e, nO_option, if_neg (by omega), zero_add]
    have : ∀ k : Fin n, Nat.card {σ : Perm (Fin n) // OffC m none (j + 1 + 1) (ins k σ)} = nO m k (j + 1) := by
      intro k; exact Nat.card_congr (Equiv.subtypeEquivRight fun σ => ins_OffC m k (j + 1) σ)
    simp only [this]
    rcases n with _ | n
    · simp
    · simp only [ih n]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.succ_descFactorial_succ, Nat.succ_sub_succ]; ring

lemma nA_split (m n : ℕ) : nA m (Fin (n + 1)) = ∑ j ∈ (range (n + 1)).filter (fun j => Nat.Coprime (j + 1) m), nO m (0 : Fin (n + 1)) (j + 1) := by
  classical
  unfold nA nO
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_biUnion]
  · congr 1; ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro h
      have hp := per_pos σ 0
      have hle : minimalPeriod σ (0 : Fin (n + 1)) ≤ n + 1 := by
        have := minimalPeriod_le_card (f := σ) (x := (0 : Fin (n + 1)))
        simpa using this
      refine ⟨minimalPeriod σ 0 - 1, ⟨by omega, ?_⟩, ?_, fun x _ => h x⟩
      · rw [Nat.sub_add_cancel hp]; exact h 0
      · omega
    · rintro ⟨j, ⟨_, hj⟩, h1, h2⟩ x
      by_cases hx : Cyc σ 0 x
      · rw [per_cyc σ 0 x hx, h1]; exact hj
      · exact h2 x hx
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hab (by have := h1.2.1; have := h2.2.1; omega)

/-- `(n+1) ρ(n+1) = Σ ρ(n+1-k)` over `k ≤ n+1` coprime to `m` -/
lemma rho_rec (m n : ℕ) : ((n : ℝ) + 1) * rho (n + 1) m = ∑ j ∈ (range (n + 1)).filter (fun j => Nat.Coprime (j + 1) m), rho (n - j) m := by
  unfold rho
  rw [cnt_eq, nA_split]
  simp only [nO_formula]
  rw [Nat.factorial_succ]; push_cast
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ n := by have := (Finset.mem_filter.1 hj).1; simp at this; omega
  have h := Nat.factorial_mul_descFactorial hj
  have h' : ((n - j).factorial : ℝ) * (n.descFactorial j : ℝ) = n.factorial := by exact_mod_cast h
  have : ((n - j).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (n.descFactorial j : ℝ) ≠ 0 := by
    intro h3; rw [h3, mul_zero] at h'; exact absurd h'.symm (by positivity)
  rw [← h']; field_simp

lemma rho_zero (m : ℕ) : rho 0 m = 1 := by
  unfold rho
  rw [cnt_eq]
  have : nA m (Fin 0) = 1 := by
    unfold nA; rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨1, fun x => x.elim0⟩⟩⟩
  rw [this]; simp

end CopPerm
end
end

section
open Finset PowerSeries Filter Topology
noncomputable section
namespace CopPerm

/-- `[x^n] (1-x)^s` -/
def bn (s : ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, ((i : ℝ) - s) / (i + 1)
/-- `(1 - w x)^s` -/
def Bp (s : ℝ) (w : ℂ) : ℂ⟦X⟧ := PowerSeries.mk fun n => (bn s n : ℂ) * w ^ n
def geo (w : ℂ) : ℂ⟦X⟧ := PowerSeries.mk fun n => if n = 0 then 0 else w ^ n

lemma bn_zero (s) : bn s 0 = 1 := by simp [bn]
lemma bn_succ (s : ℝ) (n : ℕ) : bn s (n + 1) = bn s n * ((n - s) / (n + 1)) := by unfold bn; rw [Finset.prod_range_succ]

lemma bn_sum (s : ℝ) (n : ℕ) : (n : ℝ) * bn s n = -s * ∑ k ∈ range n, bn s k := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ← ih, bn_succ]; push_cast; field_simp; ring

/-- logarithmic derivative equation -/
def LD (F Q : ℂ⟦X⟧) : Prop := X * derivative F = F * Q

lemma LD_coeff {F Q : ℂ⟦X⟧} (h : LD F Q) (n : ℕ) : (n : ℂ) * coeff n F = ∑ p ∈ antidiagonal n, coeff p.1 F * coeff p.2 Q := by
  unfold LD at h
  have := congrArg (coeff n) h
  rw [coeff_mul n F Q] at this
  rw [← this]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

lemma LD_uniq {F G Q : ℂ⟦X⟧} (hF : LD F Q) (hG : LD G Q) (h0 : coeff 0 F = coeff 0 G) (hQ : coeff 0 Q = 0) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h0
    · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      apply mul_left_cancel₀ hn'
      rw [LD_coeff hF, LD_coeff hG]
      refine Finset.sum_congr rfl fun p hp => ?_
      have := mem_antidiagonal.1 hp
      by_cases h : p.2 = 0
      · rw [h, hQ]; simp
      · rw [ih p.1 (by omega)]

lemma LD_mul {F G Q R : ℂ⟦X⟧} (hF : LD F Q) (hG : LD G R) : LD (F * G) (Q + R) := by
  unfold LD at *
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination G * hF + F * hG

lemma LD_one : LD 1 0 := by unfold LD; simp

lemma LD_prod {ι : Type*} (s : Finset ι) (F Q : ι → ℂ⟦X⟧) (h : ∀ i ∈ s, LD (F i) (Q i)) : LD (∏ i ∈ s, F i) (∑ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LD_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact LD_mul (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

lemma LD_of_coeff {F Q : ℂ⟦X⟧} (h : ∀ n : ℕ, (n : ℂ) * coeff n F = ∑ p ∈ antidiagonal n, coeff p.1 F * coeff p.2 Q) : LD F Q := by
  unfold LD; ext n
  rw [coeff_mul n F Q, ← h]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

lemma LD_Bp (s : ℝ) (w : ℂ) : LD (Bp s w) (C (-(s : ℂ)) * geo w) := by
  refine LD_of_coeff fun n => ?_
  simp only [Bp, geo, coeff_mk, coeff_C_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (bn s a : ℂ) * w ^ a * (-(s : ℂ) * if b = 0 then 0 else w ^ b)), Finset.sum_range_succ]
  have h := congrArg (fun x : ℝ => (x : ℂ)) (bn_sum s n)
  push_cast at h
  rw [← mul_assoc, h, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  simp only [Nat.sub_self, if_true, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  rw [if_neg (by omega)]
  have : w ^ n = w ^ k * w ^ (n - k) := by rw [← pow_add]; congr 1; omega
  rw [this]; ring

lemma geo0 (w) : coeff 0 (geo w) = 0 := by simp [geo]
lemma Bp0 (s w) : coeff 0 (Bp s w) = 1 := by simp [Bp, bn_zero]

lemma Bp_add (s t : ℝ) (w : ℂ) : Bp (s + t) w = Bp s w * Bp t w := by
  refine LD_uniq (Q := C (-((s + t : ℝ) : ℂ)) * geo w) (LD_Bp _ _) ?_ ?_ (by rw [coeff_C_mul, geo0, mul_zero])
  · have := LD_mul (LD_Bp s w) (LD_Bp t w)
    rwa [show C (-(s : ℂ)) * geo w + C (-(t : ℂ)) * geo w = C (-((s + t : ℝ) : ℂ)) * geo w by
      rw [← add_mul, ← map_add]; push_cast; ring_nf] at this
  · rw [Bp0, coeff_mul]; simp [Bp0]

lemma Bp_nat (k : ℕ) (w : ℂ) : Bp k w = (1 - C w * X) ^ k := by
  have h0 : Bp 0 w = 1 := by
    ext n; rcases n with _ | n
    · simp [Bp0]
    · simp [Bp, bn, Finset.prod_range_succ', coeff_one]
  have h1 : Bp 1 w = 1 - C w * X := by
    ext n; rcases n with _ | _ | n
    · simp [Bp0]
    · simp [Bp, bn, coeff_one, coeff_X]
    · rw [map_sub, coeff_C_mul, coeff_X, coeff_one]
      simp [Bp, bn, Finset.prod_range_succ']
  induction k with
  | zero => simpa using h0
  | succ k ih => push_cast; rw [Bp_add, ih, h1, pow_succ]

/-! ### size of the coefficients -/

lemma bn_lim (s : ℝ) (hs : ∀ k : ℕ, s ≠ k) : ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun n : ℕ => bn s n * (n : ℝ) ^ (s + 1)) atTop (𝓝 c) := by
  have hG : Real.Gamma (-s) ≠ 0 := Real.Gamma_ne_zero fun k h => hs k (by linarith)
  refine ⟨(Real.Gamma (-s))⁻¹, inv_ne_zero hG, ?_⟩
  have h1 := (Real.GammaSeq_tendsto_Gamma (-s)).inv₀ hG
  rw [← tendsto_add_atTop_iff_nat 1]
  have h2 : Tendsto (fun n : ℕ => ((1 : ℝ) + 1 / n) ^ s) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using this.rpow_const (p := s) (Or.inl one_ne_zero)
  have h3 := h1.mul h2
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : bn s (n + 1) = (∏ i ∈ range (n + 1), (-s + (i : ℝ))) / (n + 1).factorial := by
    unfold bn; rw [Finset.prod_div_distrib]
    congr 1
    · exact Finset.prod_congr rfl fun _ _ => by ring
    · rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
  have e2 : ((1 : ℝ) + 1 / n) ^ s = ((n : ℝ) + 1) ^ s / (n : ℝ) ^ s := by
    rw [← Real.div_rpow (by positivity) hn0.le]; congr 1; field_simp
  rw [e1, e2, Real.GammaSeq, Nat.factorial_succ, Real.rpow_neg hn0.le]
  push_cast
  rw [Real.rpow_add (by positivity), Real.rpow_one]
  have : (n : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hn0 s).ne'
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma bn_nat_zero (k n : ℕ) (h : k < n) : bn k n = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 h) (by simp)

/-- `F` has coefficients `O(n^{-L})` -/
def Dc (L : ℕ) (F : ℂ⟦X⟧) : Prop := ∃ c : ℝ, 0 ≤ c ∧ ∀ n, ‖coeff n F‖ * ((n : ℝ) + 1) ^ L ≤ c

lemma bdd_of_ev {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {c : ℝ} (h : ∀ᶠ n in atTop, u n ≤ c) : ∃ c', 0 ≤ c' ∧ ∀ n, u n ≤ c' := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨|c| + ∑ i ∈ range N, u i, add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => hu i), fun n => ?_⟩
  by_cases hn : n < N
  · have := Finset.single_le_sum (fun i _ => hu i) (Finset.mem_range.2 hn)
    have := abs_nonneg c; linarith
  · have := hN n (not_lt.1 hn); have := le_abs_self c
    have := Finset.sum_nonneg (s := range N) fun i _ => hu i
    linarith

lemma bn_bd (s : ℝ) (L : ℕ) (hL : (L : ℝ) ≤ s + 1) : ∃ c, 0 ≤ c ∧ ∀ n : ℕ, |bn s n| * ((n : ℝ) + 1) ^ L ≤ c := by
  by_cases hs : ∃ k : ℕ, s = k
  · obtain ⟨k, rfl⟩ := hs
    refine bdd_of_ev (fun n => by positivity) (c := 0) ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [bn_nat_zero k n hn]; simp
  · push_neg at hs
    obtain ⟨c, _, hc⟩ := bn_lim s hs
    refine bdd_of_ev (fun n => by positivity) (c := (|c| + 1) * 2 ^ L) ?_
    filter_upwards [hc.abs.eventually (gt_mem_nhds (lt_add_one |c|)), eventually_ge_atTop 1] with n h1 hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : ((n : ℝ) + 1) ^ L ≤ 2 ^ L * (n : ℝ) ^ (s + 1) := by
      calc _ ≤ (2 * (n : ℝ)) ^ L := pow_le_pow_left₀ (by positivity) (by linarith) L
        _ = 2 ^ L * (n : ℝ) ^ (L : ℝ) := by rw [mul_pow, Real.rpow_natCast]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hL) (by positivity)
    have h3 : |bn s n| * (n : ℝ) ^ (s + 1) ≤ |c| + 1 := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at h1; exact h1.le
    calc _ ≤ |bn s n| * (2 ^ L * (n : ℝ) ^ (s + 1)) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = (|bn s n| * (n : ℝ) ^ (s + 1)) * 2 ^ L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

lemma Dc_Bp (s : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1) (L : ℕ) (hL : (L : ℝ) ≤ s + 1) : Dc L (Bp s w) := by
  obtain ⟨c, h0, hc⟩ := bn_bd s L hL
  refine ⟨c, h0, fun n => le_trans ?_ (hc n)⟩
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [Bp, coeff_mk, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)

lemma Dc_add {L F G} (hF : Dc L F) (hG : Dc L G) : Dc L (F + G) := by
  obtain ⟨a, a0, ha⟩ := hF; obtain ⟨b, b0, hb⟩ := hG
  refine ⟨a + b, by positivity, fun n => ?_⟩
  rw [map_add]
  calc _ ≤ (‖coeff n F‖ + ‖coeff n G‖) * ((n : ℝ) + 1) ^ L := mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
    _ ≤ _ := by rw [add_mul]; exact add_le_add (ha n) (hb n)

lemma Dc_mono {L M F} (h : Dc L F) (hM : M ≤ L) : Dc M F := by
  obtain ⟨a, a0, ha⟩ := h
  refine ⟨a, a0, fun n => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ?_ hM) (norm_nonneg _)) (ha n)⟩
  have : (0 : ℝ) ≤ n := by positivity
  linarith

lemma Dc_poly (p : Polynomial ℂ) (L : ℕ) : Dc L (p : ℂ⟦X⟧) := by
  obtain ⟨c, h0, h⟩ := bdd_of_ev (u := fun n => ‖coeff n (p : ℂ⟦X⟧)‖ * ((n : ℝ) + 1) ^ L) (fun n => by positivity) (c := 0) (by
    filter_upwards [eventually_gt_atTop p.natDegree] with n hn
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hn]; simp)
  exact ⟨c, h0, h⟩

lemma sum_sq_inv (n : ℕ) : ∑ i ∈ range (n + 1), (((i : ℝ) + 1) ^ 2)⁻¹ ≤ 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have : ((((n + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ ≤ 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ n := by positivity
      nlinarith
    linarith

lemma sum_sq_inv' (n : ℕ) : ∑ i ∈ range (n + 1), (((i : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
  have := sum_sq_inv n
  have : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

lemma two_term (L : ℕ) {u v x y N a b : ℝ} (z1 : 0 ≤ u) (z2 : 0 ≤ v) (x1 : 0 ≤ x) (y1 : 0 ≤ y) (hN : N ≤ x + y) (N0 : 0 ≤ N)
    (hx : u * x ^ L ≤ a) (hy : v * y ^ L ≤ b) (sx : u ≤ a * (x ^ 2)⁻¹) (sy : v ≤ b * (y ^ 2)⁻¹) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    u * v * N ^ L ≤ 2 ^ L * (a * (b * (y ^ 2)⁻¹) + b * (a * (x ^ 2)⁻¹)) := by
  have hxy : N ^ L ≤ 2 ^ L * (x ^ L + y ^ L) := by
    have hn : N ≤ 2 * max x y := by
      have := le_max_left x y; have := le_max_right x y; linarith
    refine (pow_le_pow_left₀ N0 hn L).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := pow_nonneg x1 L; have := pow_nonneg y1 L
    rcases max_choice x y with h | h <;> rw [h] <;> linarith
  calc _ ≤ u * v * (2 ^ L * (x ^ L + y ^ L)) := mul_le_mul_of_nonneg_left hxy (by positivity)
    _ = 2 ^ L * ((u * x ^ L) * v + (v * y ^ L) * u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hx sy z2 a0) (mul_le_mul hy sx z1 b0)) (by positivity)

lemma Dc_mul {L F G} (hL : 2 ≤ L) (hF : Dc L F) (hG : Dc L G) : Dc L (F * G) := by
  obtain ⟨a, a0, ha⟩ := hF; obtain ⟨b, b0, hb⟩ := hG
  refine ⟨2 ^ L * (a * b * 2 + a * b * 2), by positivity, fun n => ?_⟩
  have small : ∀ (z c x : ℝ), 0 ≤ z → 1 ≤ x → z * x ^ L ≤ c → z ≤ c * (x ^ 2)⁻¹ := by
    intro z c x hz hx h
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hL) hz).trans h
  have term : ∀ p ∈ antidiagonal n, ‖coeff p.1 F * coeff p.2 G‖ * ((n : ℝ) + 1) ^ L ≤
      2 ^ L * (a * (b * (((p.2 : ℝ) + 1) ^ 2)⁻¹) + b * (a * (((p.1 : ℝ) + 1) ^ 2)⁻¹)) := by
    intro p hp
    have hp : (p.1 : ℝ) + p.2 = n := by exact_mod_cast mem_antidiagonal.1 hp
    have x1 : (1 : ℝ) ≤ (p.1 : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have y1 : (1 : ℝ) ≤ (p.2 : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hx := ha p.1; have hy := hb p.2
    have sx := small _ _ _ (norm_nonneg _) x1 hx
    have sy := small _ _ _ (norm_nonneg _) y1 hy
    rw [norm_mul]
    exact two_term L (norm_nonneg _) (norm_nonneg _) (by linarith) (by linarith) (by linarith) (by positivity) hx hy sx sy a0 b0
  rw [coeff_mul]
  calc _ ≤ (∑ p ∈ antidiagonal n, ‖coeff p.1 F * coeff p.2 G‖) * ((n : ℝ) + 1) ^ L := mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ p ∈ antidiagonal n, 2 ^ L * (a * (b * (((p.2 : ℝ) + 1) ^ 2)⁻¹) + b * (a * (((p.1 : ℝ) + 1) ^ 2)⁻¹)) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum term
    _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        have h1 : ∑ p ∈ antidiagonal n, (((p.1 : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ => (((a : ℝ) + 1) ^ 2)⁻¹)]; exact sum_sq_inv' n
        have h2 : ∑ p ∈ antidiagonal n, (((p.2 : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
          rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => (((p.2 : ℝ) + 1) ^ 2)⁻¹)]; exact h1
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
        · rw [← mul_assoc, mul_comm b a]; exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma Dc_prod {ι : Type*} (s : Finset ι) (F : ι → ℂ⟦X⟧) {L} (hL : 2 ≤ L) (h : ∀ i ∈ s, Dc L (F i)) : Dc L (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Dc_poly 1 L
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact Dc_mul hL (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

lemma Dc_neg {L F} (h : Dc L F) : Dc L (-F) := by
  obtain ⟨a, a0, ha⟩ := h; exact ⟨a, a0, fun n => by simpa using ha n⟩
lemma Dc_sub {L F G} (hF : Dc L F) (hG : Dc L G) : Dc L (F - G) := by rw [sub_eq_add_neg]; exact Dc_add hF (Dc_neg hG)

lemma Dc_deriv {L F} (h : Dc (L + 1) F) : Dc L (derivative F) := by
  obtain ⟨a, a0, ha⟩ := h
  refine ⟨a, a0, fun n => ?_⟩
  rw [PowerSeries.coeff_derivative, norm_mul]
  have h1 : ‖(n : ℂ) + 1‖ = n + 1 := by
    rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]; push_cast; ring
  have h2 := ha (n + 1)
  push_cast at h2
  refine le_trans ?_ h2
  rw [h1, mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)

/-! ### evaluation at 1 and Taylor expansion there -/
lemma Dc_summable {F} (h : Dc 2 F) : Summable fun n => ‖coeff n F‖ := by
  obtain ⟨a, a0, ha⟩ := h
  refine summable_of_sum_range_le (c := a * 2) (fun _ => norm_nonneg _) fun n => ?_
  calc _ ≤ ∑ i ∈ range (n + 1), a * (((i : ℝ) + 1) ^ 2)⁻¹ := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n)) fun _ _ _ => norm_nonneg _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact ha i
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_sq_inv' n) a0

def ev (F : ℂ⟦X⟧) : ℂ := ∑' n, coeff n F

lemma ev_mul {F G} (hF : Dc 2 F) (hG : Dc 2 G) : ev (F * G) = ev F * ev G := by
  unfold ev
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (Dc_summable hF) (Dc_summable hG)]
  exact tsum_congr fun n => coeff_mul _ _ _
lemma ev_add {F G} (hF : Dc 2 F) (hG : Dc 2 G) : ev (F + G) = ev F + ev G := by
  unfold ev; simp only [map_add]; exact (Dc_summable hF).of_norm.tsum_add (Dc_summable hG).of_norm
lemma ev_poly (p : Polynomial ℂ) : ev (p : ℂ⟦X⟧) = p.eval 1 := by
  unfold ev
  rw [tsum_eq_sum (s := range (p.natDegree + 1)), Polynomial.eval_eq_sum_range]
  · simp
  · intro n hn
    rw [Polynomial.coeff_coe]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hn; omega)

lemma tail_bd (n : ℕ) (K : ℕ) : ∑ k ∈ range K, (((n : ℝ) + k + 2) ^ 2)⁻¹ ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have : (((n : ℝ) + K + 2) ^ 2)⁻¹ ≤ 1 / ((n : ℝ) + K + 1) - 1 / ((n : ℝ) + ((K + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ n := by positivity
      have : (0 : ℝ) ≤ K := by positivity
      nlinarith
    linarith

/-- first-order Taylor step at `1` -/
lemma taylor1 {L F} (h : Dc (L + 2) F) : ∃ G, Dc (L + 1) G ∧ F = C (ev F) + (1 - X) * G := by
  have hs := (Dc_summable (Dc_mono h (by omega : 2 ≤ L + 2))).of_norm
  obtain ⟨a, a0, ha⟩ := h
  refine ⟨PowerSeries.mk fun n => -∑' k, coeff (k + (n + 1)) F, ⟨a, a0, fun n => ?_⟩, ?_⟩
  · rw [coeff_mk, norm_neg]
    have hb : ∀ k : ℕ, ‖coeff (k + (n + 1)) F‖ ≤ a * (((n : ℝ) + 1) ^ L)⁻¹ * (((n : ℝ) + k + 2) ^ 2)⁻¹ := by
      intro k
      have h1 := ha (k + (n + 1))
      push_cast at h1
      rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) h1
      rw [pow_add, show (k : ℝ) + (n + 1) + 1 = n + k + 2 by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) _) (by positivity)
    have hsum : ∀ K, ∑ k ∈ range K, ‖coeff (k + (n + 1)) F‖ ≤ a * (((n : ℝ) + 1) ^ L)⁻¹ * (1 / ((n : ℝ) + 1)) := by
      intro K
      refine (Finset.sum_le_sum fun k _ => hb k).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((tail_bd n K).trans ?_) (by positivity)
      have : 0 ≤ 1 / ((n : ℝ) + K + 1) := by positivity
      linarith
    have hsm : Summable fun k => ‖coeff (k + (n + 1)) F‖ := summable_of_sum_range_le (fun _ => norm_nonneg _) hsum
    have h2 := (norm_tsum_le_tsum_norm hsm).trans (hsm.tsum_le_of_sum_range_le hsum)
    calc _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = a := by field_simp; ring
  · ext n
    rw [map_add, sub_mul, one_mul, map_sub, coeff_C]
    rcases n with _ | n
    · simp only [if_true, coeff_mk, coeff_zero_X_mul, sub_zero]
      unfold ev
      rw [hs.tsum_eq_zero_add]; simp
    · rw [if_neg (by omega), coeff_succ_X_mul, coeff_mk, coeff_mk]
      have := ((summable_nat_add_iff (f := fun n => coeff n F) (n + 1)).2 hs).tsum_eq_zero_add
      simp only [zero_add] at this
      rw [this]
      have : ∀ k, k + 1 + (n + 1) = k + (n + 1 + 1) := fun k => by ring
      simp only [this]; ring

lemma ev_y {F} (h : Dc 2 F) : ev ((1 - X) * F) = 0 := by
  have : (1 - X : ℂ⟦X⟧) = ((1 - Polynomial.X : Polynomial ℂ) : ℂ⟦X⟧) := by simp
  rw [this, ev_mul (Dc_poly _ _) h, ev_poly]; simp

/-- Taylor expansion of order `N` at `1` -/
lemma taylorN (N : ℕ) : ∀ {L F}, Dc (L + N + 1) F → ∃ (c : ℕ → ℂ) (G : ℂ⟦X⟧), Dc (L + 1) G ∧
    F = ∑ k ∈ range N, C (c k) * (1 - X) ^ k + (1 - X) ^ N * G := by
  induction N with
  | zero => intro L F h; exact ⟨fun _ => 0, F, h, by simp⟩
  | succ N ih =>
    intro L F h
    obtain ⟨G, hG, e⟩ := taylor1 (L := L + N) (F := F) h
    obtain ⟨c, H, hH, e'⟩ := ih hG
    refine ⟨fun k => if k = 0 then ev F else c (k - 1), H, hH, ?_⟩
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, pow_zero, mul_one]
    conv_lhs => rw [e, e']
    rw [mul_add, Finset.mul_sum]
    have : ∑ k ∈ range N, (1 - X) * (C (c k) * (1 - X) ^ k) = ∑ k ∈ range N, C (c k) * (1 - X : ℂ⟦X⟧) ^ (k + 1) := Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; ring

end CopPerm
end
end

section
open Finset PowerSeries
noncomputable section
namespace CopPerm

variable (m : ℕ)
def zt : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
/-- exponent at the root of unity `zt^j` -/
def aa (j : ℕ) : ℝ := (1 / m) * ∑ r ∈ (range m).filter (fun r => Nat.Coprime r m), Real.cos (2 * Real.pi * j * r / m)

variable {m}
lemma zt_prim (hm : m ≠ 0) : IsPrimitiveRoot (zt m) m := Complex.isPrimitiveRoot_exp m hm

lemma sum_root (hm : m ≠ 0) (n : ℕ) : ∑ j ∈ range m, zt m ^ (j * n) = if m ∣ n then (m : ℂ) else 0 := by
  have h := zt_prim hm
  split_ifs with hd
  · have : ∀ j ∈ range m, zt m ^ (j * n) = 1 := fun j _ => (h.pow_eq_one_iff_dvd _).2 (hd.mul_left j)
    rw [Finset.sum_congr rfl this]; simp
  · have h1 : zt m ^ n ≠ 1 := fun e => hd ((h.pow_eq_one_iff_dvd _).1 e)
    have h2 := geom_sum_mul (zt m ^ n) m
    rw [← pow_mul, mul_comm n m, pow_mul, h.pow_eq_one, one_pow, sub_self] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 h1)
    rw [← h3]; exact Finset.sum_congr rfl fun j _ => by rw [← pow_mul, mul_comm]

lemma cos_eq (hm : m ≠ 0) (j r : ℕ) (hr : r ≤ m) : ((Real.cos (2 * Real.pi * j * r / m) : ℝ) : ℂ) = (zt m ^ (j * r) + zt m ^ (j * (m - r))) / 2 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have e1 : zt m ^ (j * r) = Complex.exp ((2 * Real.pi * j * r / m : ℂ) * Complex.I) := by
    unfold zt; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : zt m ^ (j * (m - r)) = Complex.exp (-(2 * Real.pi * j * r / m : ℂ) * Complex.I) := by
    have : zt m ^ (j * r) * zt m ^ (j * (m - r)) = 1 := by
      rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hr, mul_comm, pow_mul, (zt_prim hm).pow_eq_one, one_pow]
    rw [neg_mul, Complex.exp_neg, ← e1]; exact eq_inv_of_mul_eq_one_right this
  rw [Complex.ofReal_cos, Complex.cos, e1, e2]; push_cast; rfl

lemma aa_sum (hm : m ≠ 0) (k : ℕ) : ∑ j ∈ range m, (aa m j : ℂ) * zt m ^ (j * k) = if Nat.Coprime k m then 1 else 0 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hpos : 0 < m := Nat.pos_of_ne_zero hm
  have e1 : ∀ j ∈ range m, (aa m j : ℂ) * zt m ^ (j * k) = ∑ r ∈ (range m).filter (fun r => Nat.Coprime r m), (1 / (2 * m)) * (zt m ^ (j * (r + k)) + zt m ^ (j * (m - r + k))) := by
    intro j _
    unfold aa; push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    have := cos_eq hm j r (Finset.mem_range.1 (Finset.mem_filter.1 hr).1).le
    push_cast at this
    rw [this, mul_add j r k, mul_add j (m - r) k, pow_add, pow_add]; field_simp
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, sum_root hm]
  have s1 : ∑ r ∈ (range m).filter (fun r => Nat.Coprime r m), (if m ∣ r + k then (m : ℂ) else 0) = if Nat.Coprime k m then (m : ℂ) else 0 := by
    rw [Finset.sum_filter, Finset.sum_eq_single ((m - k % m) % m)]
    · have hd : m ∣ (m - k % m) % m + k := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have := Nat.mod_add_div k m; have := (Nat.mod_lt k hpos).le
        rw [show m - k % m + k = m * (k / m + 1) by rw [mul_add]; omega]; simp
      have hc : Nat.Coprime ((m - k % m) % m) m ↔ Nat.Coprime k m := by
        have h2 := (Nat.mod_lt k hpos).le
        rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm m, Nat.gcd_comm k m, Nat.gcd_rec m k]
        have : (m - k % m).gcd m = (k % m).gcd m := by
          obtain ⟨c, hc⟩ : ∃ c, m = k % m + c := ⟨m - k % m, by omega⟩
          generalize k % m = a at hc
          subst hc; simp [Nat.gcd_comm]
        rw [this]
      simp only [hd, hc, if_true]
    · intro r hr hne
      by_cases h : m ∣ r + k
      · exfalso; apply hne
        have h1 := Finset.mem_range.1 hr
        have h2 := Nat.mod_add_div k m; have h3 := Nat.mod_lt k hpos
        obtain ⟨q, hq⟩ := h
        have : m ∣ r + k % m := by
          have : r + k % m = r + k - m * (k / m) := by omega
          rw [this]; exact Nat.dvd_sub ⟨q, hq⟩ (dvd_mul_right _ _)
        obtain ⟨q, hq⟩ := this
        have hq2 : q < 2 := by by_contra hh; have : m * 2 ≤ m * q := Nat.mul_le_mul_left _ (by omega); omega
        interval_cases q
        · have : r = 0 := by omega
          have : k % m = 0 := by omega
          subst r; rw [this]; simp
        · rcases Nat.eq_zero_or_pos (k % m) with h5 | h5
          · omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp [h]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.mod_lt _ hpos)) h
  have s2 : ∑ r ∈ (range m).filter (fun r => Nat.Coprime r m), (if m ∣ m - r + k then (m : ℂ) else 0) = if Nat.Coprime k m then (m : ℂ) else 0 := by
    rw [Finset.sum_filter, Finset.sum_eq_single (k % m)]
    · have hd : m ∣ m - k % m + k := by
        have := Nat.mod_add_div k m; have := (Nat.mod_lt k hpos).le
        exact ⟨k / m + 1, by rw [mul_add]; omega⟩
      have hc : Nat.Coprime (k % m) m ↔ Nat.Coprime k m := by
        rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
      simp only [hd, hc, if_true]
    · intro r hr hne
      have h1 := Finset.mem_range.1 hr
      by_cases h : m ∣ m - r + k
      · exfalso; apply hne
        have h2 : r ≡ m + k [MOD m] := (Nat.modEq_iff_dvd' (show r ≤ m + k by omega)).2 (by rwa [show m + k - r = m - r + k by omega])
        have : r % m = (m + k) % m := h2
        rw [Nat.mod_eq_of_lt h1, Nat.add_mod_left] at this; exact this
      · simp [h]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.mod_lt _ hpos)) h
  rw [s1, s2]
  split_ifs
  · field_simp; norm_num
  · simp

lemma aa_le (j : ℕ) : aa m j ≤ 1 := by
  unfold aa
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have : ∑ r ∈ (range m).filter (fun r => Nat.Coprime r m), Real.cos (2 * Real.pi * j * r / m) ≤ m := by
      calc _ ≤ ∑ r ∈ (range m).filter (fun r => Nat.Coprime r m), (1 : ℝ) := Finset.sum_le_sum fun _ _ => Real.cos_le_one _
        _ ≤ ∑ r ∈ range m, (1 : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le_one
        _ = m := by simp
    rw [one_div, inv_mul_le_iff₀ hm']; linarith

variable (m) in
/-- generating function of the proportions -/
def Cr : ℂ⟦X⟧ := PowerSeries.mk fun n => (rho n m : ℂ)
variable (m) in
def Qc : ℂ⟦X⟧ := PowerSeries.mk fun n => if n = 0 then 0 else if Nat.Coprime n m then 1 else 0

lemma LD_Cr : LD (Cr m) (Qc m) := by
  refine LD_of_coeff fun n => ?_
  rcases n with _ | n
  · simp [Qc]
  · simp only [Cr, Qc, coeff_mk]
    have h := congrArg (fun x : ℝ => (x : ℂ)) (rho_rec m n)
    push_cast at h ⊢
    have h2 := Finset.Nat.sum_antidiagonal_swap (n := n + 1) (f := fun p : ℕ × ℕ => (rho p.1 m : ℂ) * if p.2 = 0 then 0 else if Nat.Coprime p.2 m then 1 else 0)
    simp only [Prod.fst_swap, Prod.snd_swap] at h2
    rw [h, ← h2,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (rho b m : ℂ) * if a = 0 then 0 else if Nat.Coprime a m then 1 else 0),
      Finset.sum_range_succ', Finset.sum_filter]
    simp

lemma Cr_eq (hm : m ≠ 0) : Cr m = ∏ j ∈ range m, Bp (-aa m j) (zt m ^ j) := by
  have h := LD_prod (range m) (fun j => Bp (-aa m j) (zt m ^ j)) _ fun j _ => LD_Bp _ _
  have hQ : ∑ j ∈ range m, C (-((-aa m j : ℝ) : ℂ)) * geo (zt m ^ j) = Qc m := by
    ext n
    rw [map_sum]
    simp only [coeff_C_mul, geo, Qc, coeff_mk]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, if_false]
      rw [← aa_sum hm n]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; rw [neg_neg, pow_mul]
  rw [hQ] at h
  refine LD_uniq LD_Cr h ?_ (by simp [Qc])
  rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_prod]
  have : ∀ j ∈ range m, constantCoeff (Bp (-aa m j) (zt m ^ j)) = 1 := fun j _ => by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact Bp0 _ _
  rw [Finset.prod_congr rfl this, ← coeff_zero_eq_constantCoeff_apply]
  simp [Cr, rho_zero]

/-! ### partial fractions -/
def ln (j : ℕ) : Polynomial ℂ := 1 - Polynomial.C (zt m ^ j) * Polynomial.X

lemma ln_coe (j : ℕ) (k : ℕ) : (((ln (m := m) j) ^ k : Polynomial ℂ) : ℂ⟦X⟧) = Bp k (zt m ^ j) := by
  rw [Bp_nat]; simp [ln]

lemma nz (hm : m ≠ 0) (j : ℕ) : ‖zt m ^ j‖ = 1 := by
  rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one (zt_prim hm).pow_eq_one hm, one_pow]

lemma pf (hm : m ≠ 0) : ∃ μ : ℕ → Polynomial ℂ, ∑ j ∈ range m, μ j * ∏ i ∈ range m \ {j}, (ln (m := m) i) ^ 10 = 1 := by
  refine (exists_sum_eq_one_iff_pairwise_coprime ⟨0, Finset.mem_range.2 (Nat.pos_of_ne_zero hm)⟩).2 ?_
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hi := Finset.mem_range.1 hi; have hj := Finset.mem_range.1 hj
  have hne : zt m ^ j - zt m ^ i ≠ 0 := by
    refine sub_ne_zero.2 fun e => hij (Subtype.ext ?_)
    exact ((zt_prim hm).pow_inj hj hi e).symm
  refine IsCoprime.pow ⟨Polynomial.C ((zt m ^ j - zt m ^ i)⁻¹ * zt m ^ j), Polynomial.C (-(zt m ^ j - zt m ^ i)⁻¹ * zt m ^ i), ?_⟩
  unfold ln
  have : (zt m ^ j - zt m ^ i)⁻¹ * (zt m ^ j - zt m ^ i) = 1 := inv_mul_cancel₀ hne
  have h2 := congrArg (Polynomial.C : ℂ → Polynomial ℂ) this
  simp only [Polynomial.C_mul, Polynomial.C_sub, Polynomial.C_neg, Polynomial.C_1] at h2 ⊢
  linear_combination h2

variable (m) in
/-- the smooth cofactor -/
def Wf (j : ℕ) : ℂ⟦X⟧ := ∏ i ∈ range m \ {j}, Bp (10 - aa m i) (zt m ^ i)

lemma Wf_eq (hm : m ≠ 0) (j : ℕ) (hj : j < m) : (∏ i ∈ range m \ {j}, (ln (m := m) i) ^ 10 : Polynomial ℂ) * Cr m = Bp (-aa m j) (zt m ^ j) * Wf m j := by
  have h1 : Cr m = Bp (-aa m j) (zt m ^ j) * ∏ i ∈ range m \ {j}, Bp (-aa m i) (zt m ^ i) := by
    rw [Cr_eq hm, Finset.sdiff_singleton_eq_erase, Finset.mul_prod_erase _ (fun j => Bp (-aa m j) (zt m ^ j)) (Finset.mem_range.2 hj)]
  have h2 : ((∏ i ∈ range m \ {j}, (ln (m := m) i) ^ 10 : Polynomial ℂ) : ℂ⟦X⟧) = ∏ i ∈ range m \ {j}, Bp 10 (zt m ^ i) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, ln_coe]; norm_num
  rw [h1, h2, mul_left_comm, ← Finset.prod_mul_distrib, Wf]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Bp_add, sub_eq_add_neg]

lemma Dc_Wf (hm : m ≠ 0) (j : ℕ) : Dc 10 (Wf m j) :=
  Dc_prod _ _ (by norm_num) fun i _ => Dc_Bp _ _ (nz hm i).le 10 (by have := aa_le (m := m) i; push_cast; linarith)

lemma Dc_resc {L F} (w : ℂ) (hw : ‖w‖ = 1) (h : Dc L F) : Dc L (rescale w F) := by
  obtain ⟨a, a0, ha⟩ := h
  refine ⟨a, a0, fun n => ?_⟩
  rw [coeff_rescale, norm_mul, norm_pow, hw, one_pow, one_mul]; exact ha n

lemma taylorw (w : ℂ) (hw : ‖w‖ = 1) {F} (h : Dc 10 F) : ∃ (c : ℕ → ℂ) (G : ℂ⟦X⟧), Dc 5 G ∧
    F = ∑ k ∈ range 5, C (c k) * (1 - C w * X) ^ k + (1 - C w * X) ^ 5 * G := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  obtain ⟨c, G, hG, e⟩ := taylorN 5 (L := 4) (Dc_resc w⁻¹ (by simp [hw]) h)
  refine ⟨c, rescale w G, Dc_resc w hw hG, ?_⟩
  have := congrArg (rescale w) e
  rw [rescale_rescale, inv_mul_cancel₀ hw0, rescale_one] at this
  simp only [RingHom.id_apply] at this
  rw [this]
  have hX : rescale w (1 - X) = 1 - C w * X := by rw [map_sub, map_one, rescale_X]
  have hC : ∀ a : ℂ, rescale w (C a) = C a := by
    intro a; ext n; rw [coeff_rescale, coeff_C]; split_ifs with h <;> simp [h]
  simp only [map_add, map_sum, map_mul, map_pow, hX, hC]

lemma Dc_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ⟦X⟧) {L} (h : ∀ i ∈ s, Dc L (F i)) : Dc L (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Dc_poly 0 L
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact Dc_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

lemma term_eq (hm : m ≠ 0) (j : ℕ) (hj : j < m) (μ : Polynomial ℂ) (c : ℕ → ℂ) (G : ℂ⟦X⟧)
    (hE : (μ : ℂ⟦X⟧) * Wf m j = ∑ k ∈ range 5, C (c k) * (1 - C (zt m ^ j) * X) ^ k + (1 - C (zt m ^ j) * X) ^ 5 * G) :
    ((μ * ∏ i ∈ range m \ {j}, (ln (m := m) i) ^ 10 : Polynomial ℂ) : ℂ⟦X⟧) * Cr m =
      ∑ k ∈ range 5, C (c k) * Bp (k - aa m j) (zt m ^ j) + Bp (5 - aa m j) (zt m ^ j) * G := by
  rw [Polynomial.coe_mul, mul_assoc, Wf_eq hm j hj, mul_left_comm, hE, mul_add, Finset.mul_sum]
  have h : ∀ k : ℕ, Bp (-aa m j) (zt m ^ j) * (1 - C (zt m ^ j) * X) ^ k = Bp (k - aa m j) (zt m ^ j) := by
    intro k; rw [← Bp_nat, ← Bp_add, neg_add_eq_sub]
  have h5 : Bp (-aa m j) (zt m ^ j) * (1 - C (zt m ^ j) * X) ^ 5 = Bp (5 - aa m j) (zt m ^ j) := by
    have := h 5; rwa [show ((5 : ℕ) : ℝ) = 5 by norm_num] at this
  have e1 : ∑ k ∈ range 5, Bp (-aa m j) (zt m ^ j) * (C (c k) * (1 - C (zt m ^ j) * X) ^ k) = ∑ k ∈ range 5, C (c k) * Bp (k - aa m j) (zt m ^ j) :=
    Finset.sum_congr rfl fun k _ => by rw [mul_left_comm, h]
  rw [e1, ← mul_assoc, h5]

/-- the expansion of the generating function -/
theorem expansion (hm : m ≠ 0) : ∃ (μ : ℕ → Polynomial ℂ) (c : ℕ → ℕ → ℂ) (R : ℂ⟦X⟧) (G : ℂ⟦X⟧),
    (∑ j ∈ range m, μ j * ∏ i ∈ range m \ {j}, (ln (m := m) i) ^ 10 = 1) ∧ Dc 5 R ∧ Dc 5 G ∧
    Cr m = ∑ j ∈ range m, ∑ k ∈ range 5, C (c j k) * Bp (k - aa m j) (zt m ^ j) + R ∧
    (μ 0 : ℂ⟦X⟧) * Wf m 0 = ∑ k ∈ range 5, C (c 0 k) * (1 - X) ^ k + (1 - X) ^ 5 * G := by
  obtain ⟨μ, hμ⟩ := pf hm
  have hT : ∀ j, ∃ (c : ℕ → ℂ) (G : ℂ⟦X⟧), Dc 5 G ∧
    (μ j : ℂ⟦X⟧) * Wf m j = ∑ k ∈ range 5, C (c k) * (1 - C (zt m ^ j) * X) ^ k + (1 - C (zt m ^ j) * X) ^ 5 * G :=
    fun j => taylorw _ (nz hm j) (Dc_mul (by norm_num) (Dc_poly _ _) (Dc_Wf hm j))
  choose c G hG hE using hT
  refine ⟨μ, c, ∑ j ∈ range m, Bp (5 - aa m j) (zt m ^ j) * G j, G 0, hμ, ?_, hG 0, ?_, by simpa using hE 0⟩
  · refine Dc_sum _ _ fun a _ => Dc_mul (by norm_num) ?_ (hG a)
    exact Dc_Bp _ _ (nz hm a).le 5 (by have := aa_le (m := m) a; push_cast; linarith)
  · have h1 := congrArg (fun p : Polynomial ℂ => (p : ℂ⟦X⟧) * Cr m) hμ
    simp only [Polynomial.coe_one, one_mul] at h1
    rw [← h1, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => term_eq hm j (Finset.mem_range.1 hj) (μ j) (c j) (G j) (hE j)

end CopPerm
end
end

section
open Finset ArithmeticFunction
noncomputable section
namespace CopPerm
variable {m : ℕ}

lemma mob_ind (hm : m ≠ 0) (r : ℕ) : (if Nat.Coprime r m then (1 : ℝ) else 0) = ∑ d ∈ m.divisors, if d ∣ r then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd r m)) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h2 := congrArg (fun z : ℤ => (z : ℝ)) h
  push_cast at h2
  have : (Nat.gcd r m).divisors = m.divisors.filter (fun d => d ∣ r) := by
    ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    have : Nat.gcd r m ≠ 0 := fun h => hm (Nat.eq_zero_of_gcd_eq_zero_right h)
    tauto
  rw [this, Finset.sum_filter] at h2
  rw [h2]

lemma mob_sum (hm : 2 ≤ m) (f : ℕ → ℝ) : ∑ r ∈ (range m).filter (fun r => Nat.Coprime r m), f r =
    ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ∑ k ∈ range (m / d), f (d * (k + 1)) := by
  have e1 : ∑ r ∈ (range m).filter (fun r => Nat.Coprime r m), f r = ∑ r ∈ range m, (if Nat.Coprime (r + 1) m then (1 : ℝ) else 0) * f (r + 1) := by
    have h1 := Finset.sum_range_succ (fun r => (if Nat.Coprime r m then (1 : ℝ) else 0) * f r) m
    have h2 := Finset.sum_range_succ' (fun r => (if Nat.Coprime r m then (1 : ℝ) else 0) * f r) m
    have a : ¬ Nat.Coprime m m := by rw [Nat.coprime_self]; omega
    have b : ¬ Nat.Coprime 0 m := by rw [Nat.coprime_zero_left]; omega
    simp only [a, b, if_false, zero_mul, add_zero] at h1 h2
    rw [← h2, h1, Finset.sum_filter]
    exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  rw [e1]
  simp only [mob_ind (by omega : m ≠ 0), Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdm := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
  obtain ⟨q, rfl⟩ := hdm
  rw [Nat.mul_div_cancel_left _ hd0, Finset.mul_sum]
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun k => d * (k + 1) - 1) (fun r => (r + 1) / d - 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have := Finset.mem_range.1 hk
    have h1 : d * (k + 1) ≤ d * q := Nat.mul_le_mul_left _ (by omega)
    have h2 : 0 < d * (k + 1) := by positivity
    rw [Finset.mem_filter, Finset.mem_range, Nat.sub_add_cancel h2]
    exact ⟨by omega, dvd_mul_right _ _⟩
  · intro r hr
    obtain ⟨h1, c, hc⟩ := Finset.mem_filter.1 hr
    have h1 := Finset.mem_range.1 h1
    rw [hc, Nat.mul_div_cancel_left _ hd0, Finset.mem_range]
    have : d * c ≤ d * q := by omega
    have := Nat.le_of_mul_le_mul_left this hd0
    have : c ≠ 0 := by rintro rfl; omega
    omega
  · intro k _
    have h2 : 0 < d * (k + 1) := by positivity
    simp only [Nat.sub_add_cancel h2, Nat.mul_div_cancel_left _ hd0]; omega
  · intro r hr
    obtain ⟨h1, c, hc⟩ := Finset.mem_filter.1 hr
    have : c ≠ 0 := by rintro rfl; omega
    simp only [hc, Nat.mul_div_cancel_left _ hd0]
    rw [Nat.sub_add_cancel (by omega), ← hc]; omega
  · intro k _
    have h2 : 0 < d * (k + 1) := by positivity
    simp only [Nat.sub_add_cancel h2]

variable (m) in
/-- `Σ_{d ∣ m} μ(d) d` -/
def BB : ℝ := ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * d

lemma mob_zero (hm : 2 ≤ m) : ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) = 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [if_neg (by omega)] at h
  exact_mod_cast h

lemma BB_ne (hm : Squarefree m) : BB m ≠ 0 := by
  have h := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree (R := ℤ)
    (f := ((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)) ArithmeticFunction.isMultiplicative_id.natCast hm
  have h2 : BB m = ((∏ p ∈ m.primeFactors, (1 - (p : ℤ)) : ℤ) : ℝ) := by
    unfold BB
    have : ∏ p ∈ m.primeFactors, (1 - (p : ℤ)) = ∑ d ∈ m.divisors, ArithmeticFunction.moebius d * (d : ℤ) := by simpa using h
    rw [this]; push_cast; rfl
  rw [h2]
  have : ∏ p ∈ m.primeFactors, (1 - (p : ℤ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  exact_mod_cast this

lemma sum1 (q : ℕ) : ∑ k ∈ range q, ((k : ℝ) + 1) = (q : ℝ) * (q + 1) / 2 := by
  induction q with
  | zero => simp
  | succ q ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
lemma sum2 (q : ℕ) : ∑ k ∈ range q, ((k : ℝ) + 1) ^ 2 = (q : ℝ) * (q + 1) * (2 * q + 1) / 6 := by
  induction q with
  | zero => simp
  | succ q ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

variable (m) in
def Co : Finset ℕ := (range m).filter (fun r => Nat.Coprime r m)

lemma T0 (hm : 2 ≤ m) : ((Co m).card : ℝ) = m * ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / d := by
  have h := mob_sum hm (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range] at h
  rw [Co, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by have := Nat.pos_of_mem_divisors hd; positivity)]; ring

lemma T1 (hm : 2 ≤ m) : ∑ r ∈ Co m, (r : ℝ) = m * (Co m).card / 2 := by
  rw [Co, mob_sum hm (fun r => (r : ℝ)), ← Co, T0 hm]
  have : ∀ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ∑ k ∈ range (m / d), ((d * (k + 1) : ℕ) : ℝ) =
      (m : ℝ) ^ 2 / 2 * (((ArithmeticFunction.moebius d : ℤ) : ℝ) / d) + m / 2 * ((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
    intro d hd
    have hd0 : (d : ℝ) ≠ 0 := by have := Nat.pos_of_mem_divisors hd; positivity
    push_cast
    rw [← Finset.mul_sum, sum1, Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0]; field_simp
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mob_zero hm]; ring

lemma T2 (hm : 2 ≤ m) : ∑ r ∈ Co m, (r : ℝ) ^ 2 = m ^ 2 * (Co m).card / 3 + m * BB m / 6 := by
  rw [Co, mob_sum hm (fun r => (r : ℝ) ^ 2), ← Co, T0 hm]
  have : ∀ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ∑ k ∈ range (m / d), ((d * (k + 1) : ℕ) : ℝ) ^ 2 =
      (m : ℝ) ^ 3 / 3 * (((ArithmeticFunction.moebius d : ℤ) : ℝ) / d) + m ^ 2 / 2 * ((ArithmeticFunction.moebius d : ℤ) : ℝ)
        + m / 6 * (((ArithmeticFunction.moebius d : ℤ) : ℝ) * d) := by
    intro d hd
    have hd0 : (d : ℝ) ≠ 0 := by have := Nat.pos_of_mem_divisors hd; positivity
    push_cast
    simp only [mul_pow]
    rw [← Finset.mul_sum, sum2, Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0]; field_simp; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, mob_zero hm, BB]; ring

end CopPerm
end
end

section
open Finset PowerSeries
noncomputable section
namespace CopPerm
variable {m : ℕ}
attribute [local irreducible] Bp

abbrev yy : ℂ⟦X⟧ := 1 - X

/-- `Σ a_r X^{e_r}` to second order at `1` -/
lemma mono_taylor (s : Finset ℕ) (a : ℕ → ℂ) (e : ℕ → ℕ) : ∃ q : Polynomial ℂ, ∑ r ∈ s, C (a r) * (X : ℂ⟦X⟧) ^ (e r) =
    C (∑ r ∈ s, a r) - C (∑ r ∈ s, a r * e r) * yy + C (∑ r ∈ s, a r * (e r * (e r - 1) / 2)) * yy ^ 2 + yy ^ 3 * q := by
  classical
  have one : ∀ n : ℕ, ∃ q : Polynomial ℂ, (X : ℂ⟦X⟧) ^ n = 1 - C (n : ℂ) * yy + C ((n : ℂ) * (n - 1) / 2) * yy ^ 2 + yy ^ 3 * q := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨Polynomial.X * q - Polynomial.C ((n : ℂ) * (n - 1) / 2), ?_⟩
      have h2 : C ((((n + 1 : ℕ) : ℂ)) * (((n + 1 : ℕ) : ℂ) - 1) / 2) = C ((n : ℂ) * (n - 1) / 2) + C (n : ℂ) := by
        rw [← map_add]; congr 1; push_cast; ring
      have h1 : C (((n + 1 : ℕ) : ℂ)) = C (n : ℂ) + 1 := by push_cast; simp
      rw [pow_succ, hq, h1, h2]
      simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_C]
      ring
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert b s hb ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨p, hp⟩ := one (e b)
    refine ⟨Polynomial.C (a b) * p + q, ?_⟩
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Finset.sum_insert hb, Finset.sum_insert hb, hq, hp]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, map_add, map_mul]
    ring

variable (m) in
def Gm : Polynomial ℂ := ∑ r ∈ range m, Polynomial.X ^ r

lemma Gm_coe : (Gm m : ℂ⟦X⟧) = ∑ r ∈ range m, X ^ r := by
  rw [Gm, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]; simp

lemma yy_Gm : yy * (Gm m : ℂ⟦X⟧) = 1 - X ^ m := by
  rw [Gm_coe]; exact mul_neg_geom_sum X m

lemma yy_ne : (yy : ℂ⟦X⟧) ≠ 0 := by
  intro h; have := congrArg (coeff 0) h; simp [yy] at this

lemma yy_coe : (yy : ℂ⟦X⟧) = ((1 - Polynomial.X : Polynomial ℂ) : ℂ⟦X⟧) := by simp

lemma prod_ln (hm : m ≠ 0) : ∏ j ∈ range m, ln (m := m) j = 1 - Polynomial.X ^ m := by
  have h := LD_prod (range m) (fun j => Bp 1 (zt m ^ j)) _ fun j _ => LD_Bp _ _
  apply Polynomial.coe_injective
  have e1 : ((∏ j ∈ range m, ln (m := m) j : Polynomial ℂ) : ℂ⟦X⟧) = ∏ j ∈ range m, Bp 1 (zt m ^ j) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := ln_coe (m := m) i 1
    simpa using this
  rw [e1]
  refine LD_uniq h ?_ ?_ ?_
  · refine LD_of_coeff fun n => ?_
    have hc : ∀ i : ℕ, coeff i (∑ j ∈ range m, C (-((1 : ℝ) : ℂ)) * geo (zt m ^ j)) = if i ≠ 0 ∧ m ∣ i then -(m : ℂ) else 0 := by
      intro i
      rw [map_sum]; simp only [coeff_C_mul, geo, coeff_mk]
      by_cases h0 : i = 0
      · simp [h0]
      · simp only [h0, if_false, ← pow_mul]
        rw [← Finset.mul_sum, sum_root hm]; split_ifs <;> simp_all
    simp only [hc]
    simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X, map_sub, coeff_one, coeff_X_pow]
    have h2 : ∀ p ∈ antidiagonal n, ((if p.1 = 0 then (1 : ℂ) else 0) - if p.1 = m then 1 else 0) * (if p.2 ≠ 0 ∧ m ∣ p.2 then -(m : ℂ) else 0) =
        (if p.1 = 0 then (if p.2 ≠ 0 ∧ m ∣ p.2 then -(m : ℂ) else 0) else 0) - (if p.1 = m then (if p.2 ≠ 0 ∧ m ∣ p.2 then -(m : ℂ) else 0) else 0) := by
      intro p _; split_ifs <;> simp
    rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => if a = 0 then (if b ≠ 0 ∧ m ∣ b then -(m : ℂ) else 0) else 0),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => if a = m then (if b ≠ 0 ∧ m ∣ b then -(m : ℂ) else 0) else 0),
      Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (Nat.succ_pos n)), Nat.sub_zero]
    by_cases h0 : n = 0
    · subst h0; simp [hm]
    · by_cases h1 : n = m
      · subst h1; simp [hm]
      · rw [if_neg h0, if_neg h1]
        by_cases h3 : m ∣ n
        · have h4 : m ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h3
          rw [if_pos ⟨h0, h3⟩, if_pos (Finset.mem_range.2 (by omega)), if_pos ⟨by omega, Nat.dvd_sub h3 dvd_rfl⟩]; simp
        · rw [if_neg (fun h => h3 h.2)]
          split_ifs with h4 h5
          · exfalso; apply h3
            have := Finset.mem_range.1 h4
            have := (Nat.dvd_add_right (dvd_refl m)).2 h5.2
            rwa [show m + (n - m) = n by omega] at this
          · simp
          · simp
  · rw [coeff_zero_eq_constantCoeff_apply, map_prod]
    have : ∀ j ∈ range m, constantCoeff (Bp 1 (zt m ^ j)) = 1 := fun j _ => by
      rw [← coeff_zero_eq_constantCoeff_apply]; exact Bp0 _ _
    rw [Finset.prod_congr rfl this]
    simp [coeff_one, coeff_X_pow, hm]
  · rw [map_sum]; exact Finset.sum_eq_zero fun j _ => by rw [coeff_C_mul, geo0, mul_zero]

lemma prod_ln' (hm : m ≠ 0) : ∏ j ∈ range m \ {0}, ln (m := m) j = Gm m := by
  have h := prod_ln hm
  rw [← Finset.mul_prod_erase _ (fun j => ln (m := m) j) (Finset.mem_range.2 (Nat.pos_of_ne_zero hm)), ← Finset.sdiff_singleton_eq_erase] at h
  have h0 : ln (m := m) 0 = 1 - Polynomial.X := by simp [ln]
  simp only [h0] at h
  have h1 : (1 - Polynomial.X : Polynomial ℂ) * Gm m = 1 - Polynomial.X ^ m := mul_neg_geom_sum _ _
  have h2 : (1 - Polynomial.X : Polynomial ℂ) ≠ 0 := fun h => by have := congrArg (Polynomial.eval 0) h; simp at this
  exact mul_left_cancel₀ h2 (h.trans h1.symm)

lemma Gm_one : (Gm m).eval 1 = m := by simp [Gm, Polynomial.eval_finsetSum]

lemma aa_ge (hm : m ≠ 0) (j : ℕ) : -1 ≤ aa m j := by
  unfold aa
  have hm' : (0 : ℝ) < m := by have := Nat.pos_of_ne_zero hm; exact_mod_cast this
  have : -(m : ℝ) ≤ ∑ r ∈ (range m).filter (fun r => Nat.Coprime r m), Real.cos (2 * Real.pi * j * r / m) := by
    calc -(m : ℝ) = ∑ r ∈ range m, (-1 : ℝ) := by simp
      _ ≤ ∑ r ∈ (range m).filter (fun r => Nat.Coprime r m), (-1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonpos (Finset.filter_subset _ _) fun _ _ _ => by norm_num
      _ ≤ _ := Finset.sum_le_sum fun _ _ => Real.neg_one_le_cos _
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hm']; linarith

lemma aa_zero : aa m 0 = (Co m).card / m := by unfold aa Co; simp; ring

variable (m) in
def Wg : ℂ⟦X⟧ := ∏ i ∈ range m \ {0}, Bp (10 + aa m i) (zt m ^ i)

lemma Dc_Wg (hm : m ≠ 0) : Dc 10 (Wg m) :=
  Dc_prod _ _ (by norm_num) fun i _ => Dc_Bp _ _ (nz hm i).le 10 (by have := aa_ge hm i; push_cast; linarith)

lemma ln_pow (i : ℕ) : (((ln (m := m) i) ^ 20 : Polynomial ℂ) : ℂ⟦X⟧) = Bp (10 - aa m i) (zt m ^ i) * Bp (10 + aa m i) (zt m ^ i) := by
  rw [ln_coe, ← Bp_add]; congr 1; norm_num

lemma Wfg (hm : m ≠ 0) : Wf m 0 * Wg m = ((Gm m ^ 20 : Polynomial ℂ) : ℂ⟦X⟧) := by
  unfold Wf Wg
  rw [← Finset.prod_mul_distrib, ← prod_ln' hm, ← Finset.prod_pow, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  exact Finset.prod_congr rfl fun i _ => (ln_pow i).symm

lemma Wf_split (hm : m ≠ 0) : Wf m 0 = Bp (aa m 0) 1 * ((Gm m : ℂ⟦X⟧) ^ 10 * Cr m) := by
  have h := Wf_eq hm 0 (Nat.pos_of_ne_zero hm)
  rw [Finset.prod_pow, prod_ln' hm, Polynomial.coe_pow, pow_zero] at h
  have h0 : Bp (aa m 0) 1 * Bp (-aa m 0) 1 = 1 := by
    rw [← Bp_add, add_neg_cancel]
    have := Bp_nat 0 1
    rwa [Nat.cast_zero, pow_zero] at this
  rw [h, ← mul_assoc, h0, one_mul]

lemma real_Bp (s : ℝ) : Bp s 1 = PowerSeries.map Complex.ofRealHom (PowerSeries.mk (bn s)) := by
  ext n; simp [Bp]
lemma real_Gm : (Gm m : ℂ⟦X⟧) = PowerSeries.map Complex.ofRealHom (∑ r ∈ range m, X ^ r) := by
  rw [Gm_coe]; simp
lemma real_Cr : Cr m = PowerSeries.map Complex.ofRealHom (PowerSeries.mk fun n => rho n m) := by
  ext n; simp [Cr]

lemma real_Wf (hm : m ≠ 0) : ∃ F : ℝ⟦X⟧, Wf m 0 = PowerSeries.map Complex.ofRealHom F := by
  rw [Wf_split hm, real_Bp, real_Gm, real_Cr, ← map_pow, ← map_mul, ← map_mul]
  exact ⟨_, rfl⟩

lemma ev_real (F : ℝ⟦X⟧) : ev (PowerSeries.map Complex.ofRealHom F) = ((∑' n, coeff n F : ℝ) : ℂ) := by
  unfold ev
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun n => by rw [PowerSeries.coeff_map]; rfl

/-- the value of the cofactor at `1` is a nonzero real number -/
lemma ev_W (hm : m ≠ 0) : ∃ v : ℝ, v ≠ 0 ∧ ev (Wf m 0) = v := by
  obtain ⟨F, hF⟩ := real_Wf hm
  have h2 := ev_mul (Dc_mono (Dc_Wf hm 0) (by norm_num : 2 ≤ 10)) (Dc_mono (Dc_Wg hm) (by norm_num : 2 ≤ 10))
  rw [Wfg hm, ev_poly, Polynomial.eval_pow, Gm_one] at h2
  refine ⟨∑' n, coeff n F, fun h0 => ?_, by rw [hF, ev_real]⟩
  rw [hF, ev_real, h0, Complex.ofReal_zero, zero_mul] at h2
  exact absurd h2 (pow_ne_zero _ (by exact_mod_cast hm))

/-- the differential equation of the cofactor -/
lemma ode (hm : 2 ≤ m) (S P1 : ℂ⟦X⟧) (hS : S = ∑ r ∈ Co m, X ^ r) (hP : S - C (aa m 0 : ℂ) * X * (Gm m : ℂ⟦X⟧) = yy * P1) :
    X * (Gm m : ℂ⟦X⟧) * derivative (Wf m 0) = P1 * Wf m 0 + 10 * X * derivative (Gm m : ℂ⟦X⟧) * Wf m 0 := by
  have hm0 : m ≠ 0 := by omega
  have hW := Wf_eq hm0 0 (by omega)
  rw [Finset.prod_pow, prod_ln' hm0, Polynomial.coe_pow, pow_zero] at hW
  have hR := LD_Bp (-aa m 0) 1
  have hC := LD_Cr (m := m)
  have hg : yy * geo 1 = X := by
    ext n
    rw [sub_mul, one_mul, map_sub]
    rcases n with _ | _ | n
    · simp [geo]
    · rw [coeff_succ_X_mul]; simp [geo, coeff_X]
    · rw [coeff_succ_X_mul]; simp [geo, coeff_X]
  have hQ : (1 - X ^ m) * Qc m = S := by
    rw [hS]; ext n
    rw [sub_mul, one_mul, map_sub, map_sum, coeff_X_pow_mul']
    simp only [coeff_X_pow, Qc, coeff_mk]
    have e : ∑ r ∈ Co m, (if n = r then (1 : ℂ) else 0) = if n < m ∧ Nat.Coprime n m then 1 else 0 := by
      rw [Finset.sum_ite_eq]; simp [Co]
    rw [e]
    have c0 : ¬ Nat.Coprime 0 m := by rw [Nat.coprime_zero_left]; omega
    by_cases h1 : m ≤ n
    · rw [if_pos h1, if_neg (by omega : ¬ (n < m ∧ _))]
      have hc : Nat.Coprime (n - m) m ↔ Nat.Coprime n m := by
        conv_rhs => rw [show n = (n - m) + m by omega]
        rw [Nat.coprime_add_self_left]
      rw [if_neg (by omega : n ≠ 0)]
      by_cases h2 : n - m = 0
      · rw [h2] at hc
        have : ¬ Nat.Coprime n m := fun h => c0 (hc.2 h)
        simp [h2, this]
      · simp [h2, hc]
    · rw [if_neg h1, sub_zero]
      by_cases h2 : n = 0
      · subst h2; simp [c0]
      · simp [h2, not_le.1 h1]
  have hΓ := yy_Gm (m := m)
  have hD := congrArg (fun F : ℂ⟦X⟧ => derivative F) hW
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at hD
  norm_num at hD
  unfold LD at hR hC
  push_cast at hR
  simp only [neg_neg] at hR
  have hRne : Bp (-aa m 0) 1 ≠ 0 := by
    intro h; have := Bp0 (-aa m 0) 1; rw [h] at this; simp at this
  generalize Bp (-aa m 0) 1 = R at *
  generalize Wf m 0 = W at *
  generalize (Gm m : ℂ⟦X⟧) = G at *
  generalize derivative G = G' at *
  have key : R * yy * (X * G * derivative W - (P1 * W + 10 * X * G' * W)) = 0 := by
    generalize derivative W = W' at *
    generalize derivative R = R' at *
    generalize derivative (Cr m) = K' at *
    generalize Cr m = K at *
    generalize Qc m = Q at *
    generalize C (aa m 0 : ℂ) = θ at *
    linear_combination (-(yy * G * X)) * hD + 10 * yy * X * G' * hW + yy * G ^ 11 * hC + G ^ 10 * K * Q * hΓ + G ^ 10 * K * hQ + S * hW
      - yy * G * W * hR - G * W * R * θ * hg + R * W * hP
  have := (mul_eq_zero.1 key).resolve_left (mul_ne_zero hRne yy_ne)
  exact sub_eq_zero.1 this

end CopPerm
end
end

section
open Finset PowerSeries
noncomputable section
namespace CopPerm
variable {m : ℕ}

lemma cop0 (hm : 2 ≤ m) : 0 ∉ Co m := by simp [Co]; omega

lemma real_sum (s : Finset ℕ) (g : ℕ → ℝ) : (∑ r ∈ s, ((g r : ℝ) : ℂ)) = ((∑ r ∈ s, g r : ℝ) : ℂ) := by push_cast; rfl

/-- coefficient bookkeeping for `P1` -/
lemma P1_exists (hm : 2 ≤ m) : ∃ (q q' : Polynomial ℂ) (g1 p0 p1 : ℝ),
    (∑ r ∈ Co m, X ^ r : ℂ⟦X⟧) - C (aa m 0 : ℂ) * X * (Gm m : ℂ⟦X⟧) = yy * (C (p0 : ℂ) + C (p1 : ℂ) * yy + yy ^ 2 * (q : ℂ⟦X⟧)) ∧
    X * (Gm m : ℂ⟦X⟧) = C (m : ℂ) + C (g1 : ℂ) * yy + yy ^ 2 * (q' : ℂ⟦X⟧) ∧
    g1 = -(m * (m + 1) / 2) ∧ p0 = aa m 0 * m / 2 ∧ p1 = m * BB m / 12 - aa m 0 * m ^ 2 / 4 + aa m 0 * m / 6 := by
  obtain ⟨q1, h1⟩ := mono_taylor (Co m) (fun _ => 1) (fun r => r)
  obtain ⟨q2, h2⟩ := mono_taylor (range m) (fun _ => 1) (fun r => r + 1)
  have hm0 : (m : ℝ) ≠ 0 := by have : m ≠ 0 := by omega
                               exact_mod_cast this
  have hφ : ((Co m).card : ℝ) = aa m 0 * m := by rw [aa_zero]; field_simp
  have a1 : ∑ r ∈ Co m, (1 : ℂ) = ((aa m 0 * m : ℝ) : ℂ) := by rw [← hφ]; simp
  have a2 : ∑ r ∈ Co m, (1 : ℂ) * r = ((aa m 0 * m ^ 2 / 2 : ℝ) : ℂ) := by
    have := T1 hm; rw [hφ] at this
    rw [show aa m 0 * m ^ 2 / 2 = m * (aa m 0 * m) / 2 by ring, ← this]; push_cast; simp
  have a3 : ∑ r ∈ Co m, (1 : ℂ) * ((r : ℂ) * (r - 1) / 2) = (((m ^ 2 * (aa m 0 * m) / 3 + m * BB m / 6 - aa m 0 * m ^ 2 / 2) / 2 : ℝ) : ℂ) := by
    have t1 := T1 hm; have t2 := T2 hm; rw [hφ] at t1 t2
    rw [show aa m 0 * m ^ 2 / 2 = m * (aa m 0 * m) / 2 by ring, ← t1, ← t2, ← Finset.sum_sub_distrib, Finset.sum_div]; push_cast
    exact Finset.sum_congr rfl fun r _ => by ring
  have b1 : ∑ r ∈ range m, (1 : ℂ) = ((m : ℝ) : ℂ) := by simp
  have b2 : ∑ r ∈ range m, (1 : ℂ) * ((r + 1 : ℕ) : ℂ) = ((m * (m + 1) / 2 : ℝ) : ℂ) := by
    rw [← sum1]; push_cast; simp
  have b3 : ∑ r ∈ range m, (1 : ℂ) * (((r + 1 : ℕ) : ℂ) * (((r + 1 : ℕ) : ℂ) - 1) / 2) = (((m * (m + 1) * (2 * m + 1) / 6 - m * (m + 1) / 2) / 2 : ℝ) : ℂ) := by
    rw [← sum1, ← sum2, ← Finset.sum_sub_distrib, Finset.sum_div]; push_cast
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [a1, a2, a3] at h1
  rw [b1, b2, b3] at h2
  have e2 : X * (Gm m : ℂ⟦X⟧) = ∑ r ∈ range m, C (1 : ℂ) * (X : ℂ⟦X⟧) ^ (r + 1) := by
    rw [Gm_coe, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by simp; ring
  have e1 : (∑ r ∈ Co m, X ^ r : ℂ⟦X⟧) = ∑ r ∈ Co m, C (1 : ℂ) * (X : ℂ⟦X⟧) ^ r := by simp
  refine ⟨q1 - Polynomial.C (aa m 0 : ℂ) * q2, Polynomial.C (((m * (m + 1) * (2 * m + 1) / 6 - m * (m + 1) / 2) / 2 : ℝ) : ℂ) + (1 - Polynomial.X) * q2,
    -(m * (m + 1) / 2), aa m 0 * m / 2, m * BB m / 12 - aa m 0 * m ^ 2 / 4 + aa m 0 * m / 6, ?_, ?_, rfl, rfl, rfl⟩
  · rw [mul_assoc, e2, h2, e1, h1]
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C]
    have c0 : C ((aa m 0 * m : ℝ) : ℂ) = C (aa m 0 : ℂ) * C ((m : ℝ) : ℂ) := by rw [← map_mul]; push_cast; rfl
    have c1 : C ((aa m 0 * m / 2 : ℝ) : ℂ) = - C ((aa m 0 * m ^ 2 / 2 : ℝ) : ℂ) + C (aa m 0 : ℂ) * C ((m * (m + 1) / 2 : ℝ) : ℂ) := by
      rw [← map_mul, ← map_neg, ← map_add]; congr 1; push_cast; ring
    have c2 : C ((m * BB m / 12 - aa m 0 * m ^ 2 / 4 + aa m 0 * m / 6 : ℝ) : ℂ) = C (((m ^ 2 * (aa m 0 * m) / 3 + m * BB m / 6 - aa m 0 * m ^ 2 / 2) / 2 : ℝ) : ℂ)
       - C (aa m 0 : ℂ) * C (((m * (m + 1) * (2 * m + 1) / 6 - m * (m + 1) / 2) / 2 : ℝ) : ℂ) := by
      rw [← map_mul, ← map_sub]; congr 1; push_cast; ring
    rw [c0, c1, c2]; ring
  · rw [e2, h2]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    have c0 : C ((-(m * (m + 1) / 2) : ℝ) : ℂ) = - C ((m * (m + 1) / 2 : ℝ) : ℂ) := by rw [← map_neg, ← Complex.ofReal_neg]
    rw [c0]; push_cast; ring

lemma Dc_C (a : ℂ) (L : ℕ) : Dc L (C a : ℂ⟦X⟧) := by have := Dc_poly (Polynomial.C a) L; simpa using this
lemma Dc_yy (k L : ℕ) : Dc L (yy ^ k) := by have := Dc_poly ((1 - Polynomial.X) ^ k) L; simpa using this
lemma ev_C (a : ℂ) : ev (C a) = a := by have := ev_poly (Polynomial.C a); simpa using this
lemma ev_yk {F} (k : ℕ) (h : Dc 2 F) : ev (yy ^ (k + 1) * F) = 0 := by
  rw [pow_succ', mul_assoc]; exact ev_y (Dc_mul le_rfl (Dc_yy k 2) h)

lemma step0 {E K H : ℂ⟦X⟧} (hE : Dc 2 E) (hE0 : ev E ≠ 0) (hK : Dc 2 K) (hH : Dc 2 H) (A : ℂ) (n : ℕ)
    (h : E * (C A + yy * H) = yy ^ (n + 1) * K) : A = 0 := by
  have h1 := congrArg ev h
  have hy : Dc 2 (yy * H) := by have := Dc_mul le_rfl (Dc_yy 1 2) hH; rwa [pow_one] at this
  rw [ev_mul hE (Dc_add (Dc_C _ _) hy), ev_add (Dc_C _ _) hy, ev_C, ev_y hH, ev_yk n hK, add_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left hE0

lemma coef_rel (hm : 2 ≤ m) (μ : ℕ → Polynomial ℂ) (c : ℕ → ℂ) (G : ℂ⟦X⟧)
    (hμ : ∑ j ∈ range m, μ j * ∏ i ∈ range m \ {j}, (ln (m := m) i) ^ 10 = 1) (hG : Dc 5 G)
    (hV : (μ 0 : ℂ⟦X⟧) * Wf m 0 = ∑ k ∈ range 5, C (c k) * (1 - X) ^ k + (1 - X) ^ 5 * G) :
    ∃ v : ℝ, v ≠ 0 ∧ c 0 = v ∧ c 1 = ((-(aa m 0 / 2) * v : ℝ) : ℂ) ∧ c 2 = (((3 * aa m 0 ^ 2 - 5 * aa m 0 - BB m) / 24 * v : ℝ) : ℂ) := by
  have hm0 : m ≠ 0 := by omega
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
  obtain ⟨q, q', g1, p0, p1, hP, hXG, eg1, ep0, ep1⟩ := P1_exists hm
  -- Bezout relation
  obtain ⟨Z, hZ⟩ : ∃ Z : Polynomial ℂ, μ 0 * Gm m ^ 10 + (1 - Polynomial.X) ^ 10 * Z = 1 := by
    have hd : (1 - Polynomial.X : Polynomial ℂ) ^ 10 ∣ ∑ j ∈ range m \ {0}, μ j * ∏ i ∈ range m \ {j}, (ln (m := m) i) ^ 10 := by
      refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_left ?_ _
      have h0 : ln (m := m) 0 = 1 - Polynomial.X := by simp [ln]
      rw [← h0]
      refine Finset.dvd_prod_of_mem (fun i => (ln (m := m) i) ^ 10) ?_
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hj ⊢
      exact ⟨by omega, fun h => hj.2 h.symm⟩
    obtain ⟨Z, hZ⟩ := hd
    refine ⟨Z, ?_⟩
    rw [← hZ, ← hμ, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : 0 < m)), Finset.sdiff_singleton_eq_erase 0 (range m)]
    congr 2
    rw [← prod_ln' hm0, Finset.prod_pow, Finset.sdiff_singleton_eq_erase 0 (range m)]
  -- value of c 0
  obtain ⟨w, hw0, hw⟩ := ev_W hm0
  have hW2 : Dc 2 (Wf m 0) := Dc_mono (Dc_Wf hm0 0) (by norm_num)
  have hW4 : Dc 4 (Wf m 0) := Dc_mono (Dc_Wf hm0 0) (by norm_num)
  have hμ0 : (μ 0).eval 1 = ((m : ℂ) ^ 10)⁻¹ := by
    have := congrArg (Polynomial.eval 1) hZ
    simp [Gm_one] at this
    exact eq_inv_of_mul_eq_one_left this
  have hG2 : Dc 2 G := Dc_mono hG (by norm_num)
  set G3 : ℂ⟦X⟧ := C (c 3) + C (c 4) * yy + yy ^ 2 * G with hG3
  have hG3D : Dc 5 G3 := by
    have a := Dc_mul (by norm_num) (Dc_C (c 4) 5) (Dc_yy 1 5); rw [pow_one] at a
    exact Dc_add (Dc_add (Dc_C _ _) a) (Dc_mul (by norm_num) (Dc_yy 2 5) hG)
  have hV' : (μ 0 : ℂ⟦X⟧) * Wf m 0 = C (c 0) + C (c 1) * yy + C (c 2) * yy ^ 2 + yy ^ 3 * G3 := by
    rw [hV, hG3]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  have hc0 : c 0 = ((((m : ℝ) ^ 10)⁻¹ * w : ℝ) : ℂ) := by
    have h1 := congrArg ev hV
    rw [ev_mul (Dc_poly _ _) hW2, ev_poly, hμ0, hw] at h1
    have h2 : (∑ k ∈ range 5, C (c k) * (1 - X) ^ k + (1 - X) ^ 5 * G : ℂ⟦X⟧) = C (c 0) + yy * (C (c 1) + yy * (C (c 2) + yy * G3)) := by
      rw [hG3]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
    have d1 : ∀ {F : ℂ⟦X⟧}, Dc 2 F → Dc 2 (yy * F) := fun h => by have := Dc_mul le_rfl (Dc_yy 1 2) h; rwa [pow_one] at this
    have d3 : Dc 2 (C (c 1) + yy * (C (c 2) + yy * G3)) := Dc_add (Dc_C _ _) (d1 (Dc_add (Dc_C _ _) (d1 (Dc_mono hG3D (by norm_num)))))
    rw [h2, ev_add (Dc_C _ _) (d1 d3), ev_C, ev_y d3, add_zero] at h1
    rw [← h1]; push_cast; ring
  -- differentiate
  have hO := ode hm _ _ rfl hP
  have hZ' := congrArg (fun p : Polynomial ℂ => (p : ℂ⟦X⟧)) hZ
  simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X] at hZ'
  have hZd := congrArg (fun F : ℂ⟦X⟧ => derivative F) hZ'
  have hVd := congrArg (fun F : ℂ⟦X⟧ => derivative F) hV'
  have dX : derivative (X : ℂ⟦X⟧) = 1 := PowerSeries.derivative_X
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, dX, PowerSeries.derivative_C] at hZd hVd
  norm_num at hZd hVd
  have hgd : Dc 4 (derivative G3) := Dc_deriv hG3D
  have hGe : ev ((Gm m : ℂ⟦X⟧) ^ 9) ≠ 0 := by
    have := ev_poly (Gm m ^ 9)
    rw [Polynomial.coe_pow] at this
    rw [this, Polynomial.eval_pow, Gm_one]; exact pow_ne_zero _ hmC
  have hGD : Dc 2 ((Gm m : ℂ⟦X⟧) ^ 9) := by have := Dc_poly (Gm m ^ 9) 2; rwa [Polynomial.coe_pow] at this
  have hKD : Dc 2 (X * Wf m 0 * (10 * (Z : ℂ⟦X⟧) - yy * derivative (Z : ℂ⟦X⟧))) := by
    have h1 : (10 * (Z : ℂ⟦X⟧) - yy * derivative (Z : ℂ⟦X⟧)) = ((10 * Z - (1 - Polynomial.X) * Polynomial.derivative Z : Polynomial ℂ) : ℂ⟦X⟧) := by
      rw [PowerSeries.derivative_coe]
      have : ((10 : Polynomial ℂ) : ℂ⟦X⟧) = 10 := by
        exact map_ofNat (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) 10
      simp [this]
    rw [h1]
    have hx : Dc 2 (X : ℂ⟦X⟧) := by have := Dc_poly Polynomial.X 2; simpa using this
    exact Dc_mul le_rfl (Dc_mul le_rfl hx hW2) (Dc_poly _ _)
  have q2 : Dc 2 (q : ℂ⟦X⟧) := Dc_poly _ _
  have q'2 : Dc 2 (q' : ℂ⟦X⟧) := Dc_poly _ _
  have g2 : Dc 2 G3 := Dc_mono hG3D (by norm_num)
  have g2' : Dc 2 (derivative G3) := Dc_mono hgd (by norm_num)
  generalize derivative G3 = G3' at *
  generalize derivative (Z : ℂ⟦X⟧) = Z' at *
  generalize (Z : ℂ⟦X⟧) = z at *
  generalize derivative (μ 0 : ℂ⟦X⟧) = u' at *
  generalize (μ 0 : ℂ⟦X⟧) = u at *
  generalize derivative (Wf m 0) = W' at *
  generalize Wf m 0 = W at *
  generalize derivative (Gm m : ℂ⟦X⟧) = g' at *
  generalize (Gm m : ℂ⟦X⟧) = g at *
  generalize (q : ℂ⟦X⟧) = Q at *
  generalize (q' : ℂ⟦X⟧) = Q' at *
  have key : g ^ 9 * (X * g * (u * W' + W * u') - (u * W) * (C (p0 : ℂ) + C (p1 : ℂ) * yy + yy ^ 2 * Q)) = yy ^ 9 * (X * W * (10 * z - yy * Z')) := by
    linear_combination g ^ 9 * u * hO + X * W * hZd
  set A0 : ℂ := -m * c 1 - p0 * c 0 with hA0
  set A1 : ℂ := -g1 * c 1 - 2 * m * c 2 - p0 * c 1 - p1 * c 0 with hA1
  have cA0 : C A0 = -C (m : ℂ) * C (c 1) - C (p0 : ℂ) * C (c 0) := by
    rw [hA0, map_sub, map_mul, map_mul, map_neg]
  have cA1 : C A1 = -C (g1 : ℂ) * C (c 1) - 2 * C (m : ℂ) * C (c 2) - C (p0 : ℂ) * C (c 1) - C (p1 : ℂ) * C (c 0) := by
    have : C (2 : ℂ) = (2 : ℂ⟦X⟧) := map_ofNat C 2
    rw [hA1, map_sub, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, map_neg, this]
  set U : ℂ⟦X⟧ := yy * G3' - C 3 * G3 with hU
  have c3 : C (3 : ℂ) = (3 : ℂ⟦X⟧) := map_ofNat C 3
  set H : ℂ⟦X⟧ := C (m : ℂ) * U + C (g1 : ℂ) * (yy * U - C (2 * c 2)) + Q' * (yy ^ 2 * U - C (2 * c 2) * yy - C (c 1))
    - C (p0 : ℂ) * (C (c 2) + yy * G3) - C (p1 : ℂ) * (C (c 1) + C (c 2) * yy + yy ^ 2 * G3)
    - Q * (C (c 0) + C (c 1) * yy + C (c 2) * yy ^ 2 + yy ^ 3 * G3) with hH
  have y1 : Dc 2 yy := by have := Dc_yy 1 2; rwa [pow_one] at this
  have mu : ∀ {A B : ℂ⟦X⟧}, Dc 2 A → Dc 2 B → Dc 2 (A * B) := fun a b => Dc_mul le_rfl a b
  have cc : ∀ a : ℂ, Dc 2 (C a : ℂ⟦X⟧) := fun a => Dc_C a 2
  have yk : ∀ k : ℕ, Dc 2 (yy ^ k) := fun k => Dc_yy k 2
  have dU : Dc 2 U := Dc_sub (mu y1 g2') (mu (cc _) g2)
  have dH : Dc 2 H := by
    refine Dc_sub (Dc_sub (Dc_sub (Dc_add (Dc_add ?_ ?_) ?_) ?_) ?_) ?_
    · exact mu (cc _) dU
    · exact mu (cc _) (Dc_sub (mu y1 dU) (cc _))
    · exact mu q'2 (Dc_sub (Dc_sub (mu (yk 2) dU) (mu (cc _) y1)) (cc _))
    · exact mu (cc _) (Dc_add (cc _) (mu y1 g2))
    · exact mu (cc _) (Dc_add (Dc_add (cc _) (mu (cc _) y1)) (mu (yk 2) g2))
    · exact mu q2 (Dc_add (Dc_add (Dc_add (cc _) (mu (cc _) y1)) (mu (cc _) (yk 2))) (mu (yk 3) g2))
  have hY : X * g * (u * W' + W * u') - (u * W) * (C (p0 : ℂ) + C (p1 : ℂ) * yy + yy ^ 2 * Q) = C A0 + yy * (C A1 + yy * H) := by
    have c2c : C (2 * c 2) = (2 : ℂ⟦X⟧) * C (c 2) := by rw [map_mul]; congr 1
    rw [hXG, hVd, hV', cA0, cA1, hH, hU, c2c, c3]
    ring
  rw [hY] at key
  have z0 := step0 hGD hGe hKD (Dc_add (cc _) (mu y1 dH)) A0 8 key
  have key2 : g ^ 9 * (C A1 + yy * H) = yy ^ (7 + 1) * (X * W * (10 * z - yy * Z')) := by
    rw [z0, map_zero, zero_add] at key
    exact mul_left_cancel₀ yy_ne (by linear_combination key)
  have z1 := step0 hGD hGe hKD dH A1 7 key2
  set θ := aa m 0
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  have r1 : c 1 = ((-(θ / 2) * (((m : ℝ) ^ 10)⁻¹ * w) : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hmC
    rw [hA0, hc0, ep0] at z0
    push_cast at z0 ⊢
    linear_combination -z0
  refine ⟨((m : ℝ) ^ 10)⁻¹ * w, mul_ne_zero (inv_ne_zero (pow_ne_zero _ hmR)) hw0, hc0, r1, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hmC)
  rw [hA1, hc0, r1, ep0, ep1, eg1] at z1
  push_cast at z1 ⊢
  linear_combination -z1

end CopPerm
end
end

section
open Finset Filter Topology
noncomputable section
namespace CopPerm

/-! ### Taylor expansion of `(1-x)^t` -/
lemma mvstep {g g' : ℝ → ℝ} (hg : ∀ x, |x| ≤ 1 / 2 → HasDerivAt g (g' x) x) (h0 : g 0 = 0) {K : ℝ} (hK : 0 ≤ K) (k : ℕ)
    (hb : ∀ x, |x| ≤ 1 / 2 → |g' x| ≤ K * |x| ^ k) : ∀ x, |x| ≤ 1 / 2 → |g x| ≤ K * |x| ^ (k + 1) := by
  intro x hx
  have hs : ∀ y ∈ Metric.closedBall (0 : ℝ) |x|, |y| ≤ |x| := fun y hy => by simpa [Real.dist_eq] using hy
  have := (convex_closedBall (0 : ℝ) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g') (C := K * |x| ^ k) (x := 0) (y := x)
    (fun y hy => (hg y ((hs y hy).trans hx)).hasDerivWithinAt)
    (fun y hy => (hb y ((hs y hy).trans hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hs y hy) k) hK))
    (by simp) (by simp)
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
  rw [pow_succ, ← mul_assoc]; exact this

lemma dpow (s x : ℝ) (hx : |x| ≤ 1 / 2) : HasDerivAt (fun x : ℝ => (1 - x) ^ s) (-s * (1 - x) ^ (s - 1)) x := by
  have h1 : (1 : ℝ) - x ≠ 0 := by have := (abs_le.1 hx).2; linarith
  have := ((hasDerivAt_id x).const_sub 1).rpow_const (p := s) (Or.inl h1)
  exact this.congr_deriv (by simp)

lemma L0 (s : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, |x| ≤ 1 / 2 → |(1 - x) ^ s| ≤ K * |x| ^ 0 := by
  have hc : ContinuousOn (fun x : ℝ => (1 - x) ^ s) (Metric.closedBall 0 (1 / 2)) := fun x hx =>
    (dpow s x (by simpa [Real.dist_eq] using hx)).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℝ) (1 / 2)).exists_bound_of_continuousOn hc
  refine ⟨|K|, abs_nonneg _, fun x hx => ?_⟩
  rw [pow_zero, mul_one]; exact (hK x (by simpa [Real.dist_eq] using hx)).trans (le_abs_self _)

lemma L1 (s : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, |x| ≤ 1 / 2 → |(1 - x) ^ s - 1| ≤ K * |x| ^ 1 := by
  obtain ⟨K, hK, h⟩ := L0 (s - 1)
  refine ⟨|s| * K, by positivity, mvstep (fun x hx => (dpow s x hx).sub_const 1) (by simp) (by positivity) 0 fun x hx => ?_⟩
  rw [abs_mul, abs_neg, mul_assoc]; exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)

lemma L2 (s : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, |x| ≤ 1 / 2 → |(1 - x) ^ s - (1 - s * x)| ≤ K * |x| ^ 2 := by
  obtain ⟨K, hK, h⟩ := L1 (s - 1)
  refine ⟨|s| * K, by positivity, mvstep (g' := fun x => -s * ((1 - x) ^ (s - 1) - 1)) (fun x hx => ?_) (by simp) (by positivity) 1 fun x hx => ?_⟩
  · have := (dpow s x hx).sub (((hasDerivAt_id x).const_mul s).const_sub 1)
    exact this.congr_deriv (by simp; ring)
  · rw [abs_mul, abs_neg, mul_assoc]; exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)

lemma L3 (s : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, |x| ≤ 1 / 2 → |(1 - x) ^ s - (1 - s * x + s * (s - 1) / 2 * x ^ 2)| ≤ K * |x| ^ 3 := by
  obtain ⟨K, hK, h⟩ := L2 (s - 1)
  refine ⟨|s| * K, by positivity, mvstep (g' := fun x => -s * ((1 - x) ^ (s - 1) - (1 - (s - 1) * x))) (fun x hx => ?_) (by simp) (by positivity) 2 fun x hx => ?_⟩
  · have := (dpow s x hx).sub ((((hasDerivAt_id x).const_mul s).const_sub 1).add (((hasDerivAt_id x).pow 2).const_mul (s * (s - 1) / 2)))
    exact this.congr_deriv (by simp; ring)
  · rw [abs_mul, abs_neg, mul_assoc]; exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)

def p3 (s x : ℝ) : ℝ := 1 - s * x + s * (s - 1) / 2 * x ^ 2 - s * (s - 1) * (s - 2) / 6 * x ^ 3

lemma L4 (s : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, |x| ≤ 1 / 2 → |(1 - x) ^ s - p3 s x| ≤ K * |x| ^ 4 := by
  obtain ⟨K, hK, h⟩ := L3 (s - 1)
  refine ⟨|s| * K, by positivity, mvstep (g' := fun x => -s * ((1 - x) ^ (s - 1) - (1 - (s - 1) * x + (s - 1) * (s - 1 - 1) / 2 * x ^ 2))) (fun x hx => ?_) (by simp [p3]) (by positivity) 3 fun x hx => ?_⟩
  · have := (dpow s x hx).sub (((((hasDerivAt_id x).const_mul s).const_sub 1).add (((hasDerivAt_id x).pow 2).const_mul (s * (s - 1) / 2))).sub (((hasDerivAt_id x).pow 3).const_mul (s * (s - 1) * (s - 2) / 6)))
    exact this.congr_deriv (by simp; ring)
  · rw [abs_mul, abs_neg, mul_assoc]; exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)

/-! ### the normalised coefficients -/
/-- `b_s(n) n^t` -/
def uu (t s : ℝ) (n : ℕ) : ℝ := bn s n * (n : ℝ) ^ t

lemma uu_lim (t s : ℝ) (hs : ∀ k : ℕ, s ≠ k) : ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun n : ℕ => uu t s n * (n : ℝ) ^ (s + 1 - t)) atTop (𝓝 c) := by
  obtain ⟨c, hc, h⟩ := bn_lim s hs
  refine ⟨c, hc, h.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [uu, mul_assoc, ← Real.rpow_add hn0]; congr 2; ring

def Ph (t s z : ℝ) : ℝ := 1 - (1 - z) ^ t / (1 - (1 + s) * z)

lemma uu_diff (t s : ℝ) : ∀ᶠ n : ℕ in atTop, uu t s n - uu t s (n - 1) = uu t s n * Ph t s (1 / n) := by
  filter_upwards [eventually_gt_atTop 1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (1 + s)] with n hn hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 : bn s k = bn s (k + 1) / (1 - (1 + s) * (1 / ((k + 1 : ℕ) : ℝ))) := by
    rw [bn_succ]; push_cast at *
    have : (k : ℝ) - s ≠ 0 := by linarith
    have h2 : 1 - (1 + s) * (1 / ((k : ℝ) + 1)) = (k - s) / (k + 1) := by field_simp; ring
    rw [h2]; field_simp
  have h2 : (k : ℝ) ^ t = ((k + 1 : ℕ) : ℝ) ^ t * (1 - 1 / ((k + 1 : ℕ) : ℝ)) ^ t := by
    rw [← Real.mul_rpow hn0.le (by rw [sub_nonneg, div_le_one hn0]; exact hn1.le)]
    congr 1; field_simp; push_cast; ring
  unfold uu Ph
  rw [h1, h2]; ring

lemma one_div_tend : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact (by positivity : 1 / (n : ℝ) ≠ 0)

lemma Ph_lim (t s : ℝ) : Tendsto (fun z : ℝ => Ph t s z / z) (𝓝[≠] 0) (𝓝 (-(s + 1 - t))) := by
  have h : HasDerivAt (Ph t s) (-(s + 1 - t)) 0 := by
    have h1 := dpow t 0 (by simp)
    have h2 : HasDerivAt (fun z : ℝ => 1 - (1 + s) * z) (-(1 + s)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul (1 + s)).const_sub 1
      simpa using this
    have := (h1.div h2 (by simp)).const_sub 1
    exact this.congr_deriv (by simp; ring)
  have := hasDerivAt_iff_tendsto_slope_zero.1 h
  refine this.congr fun z => ?_
  simp [Ph]; ring

lemma diff_lim (t s : ℝ) (hs : ∀ k : ℕ, s ≠ k) (he : s + 1 - t ≠ 0) : ∃ c : ℝ, c ≠ 0 ∧
    Tendsto (fun n : ℕ => (uu t s n - uu t s (n - 1)) * (n : ℝ) ^ (s + 2 - t)) atTop (𝓝 c) := by
  obtain ⟨c, hc, h⟩ := uu_lim t s hs
  refine ⟨c * -(s + 1 - t), mul_ne_zero hc (neg_ne_zero.2 he), (h.mul ((Ph_lim t s).comp one_div_tend)).congr' ?_⟩
  filter_upwards [uu_diff t s, eventually_gt_atTop 0] with n h1 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [h1, show s + 2 - t = (s + 1 - t) + 1 by ring, Real.rpow_add hn0, Real.rpow_one]
  simp only [Function.comp]; field_simp

/-- from step one to step `m` -/
lemma shift_lim (u : ℕ → ℝ) (E c : ℝ) (h : Tendsto (fun n : ℕ => (u n - u (n - 1)) * (n : ℝ) ^ E) atTop (𝓝 c)) (m : ℕ) :
    Tendsto (fun n : ℕ => (u n - u (n - m)) * (n : ℝ) ^ E) atTop (𝓝 (m * c)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Tendsto (fun n : ℕ => n - m) atTop atTop := tendsto_sub_atTop_nat m
    have h2 := h.comp h1
    have h3 : Tendsto (fun n : ℕ => ((n : ℝ) / ((n - m : ℕ) : ℝ)) ^ E) atTop (𝓝 1) := by
      have h4 : Tendsto (fun n : ℕ => 1 - (m : ℝ) / n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ))
      have h5 : Tendsto (fun n : ℕ => (n : ℝ) / ((n - m : ℕ) : ℝ)) atTop (𝓝 1) := by
        have := h4.inv₀ one_ne_zero
        rw [inv_one] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop m] with n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have : (m : ℝ) < n := by exact_mod_cast hn
        rw [Nat.cast_sub hn.le]
        have : (n : ℝ) - m ≠ 0 := by linarith
        field_simp
      simpa using h5.rpow_const (p := E) (Or.inl one_ne_zero)
    have h6 := ih.add (h2.mul h3)
    rw [mul_one] at h6
    push_cast; rw [add_mul, one_mul]
    refine h6.congr' ?_
    filter_upwards [eventually_gt_atTop m] with n hn
    have hp : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m)
    simp only [Function.comp]
    rw [mul_assoc, ← Real.mul_rpow hp.le (by positivity), mul_div_cancel₀ _ hp.ne', show n - m - 1 = n - (m + 1) by omega]; ring

lemma bn_step (s : ℝ) (n : ℕ) (h : (n : ℝ) - 1 - s ≠ 0) (hn : 0 < n) : bn (s + 1) n = bn s n * ((-1 - s) / (n - 1 - s)) := by
  rw [mul_div_assoc', eq_div_iff h]
  clear h
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [bn_succ, bn_succ, bn_zero, bn_zero]; push_cast; ring
    · have := ih hn
      rw [bn_succ, bn_succ]; push_cast
      have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      linear_combination (n - s) * this

/-- the integer-exponent family gives a nonzero term of order `n^{-3}` -/
lemma main_group (t v B : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (hv : v ≠ 0) (hB : B ≠ 0) (x : ℕ → ℝ) (x0 : x 0 = v)
    (x1 : x 1 = -((1 - t) / 2) * v) (x2 : x 2 = (3 * (1 - t) ^ 2 - 5 * (1 - t) - B) / 24 * v) :
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun n : ℕ => (∑ k ∈ range 5, x k * (uu t (k - (1 - t)) n - uu t (k - (1 - t)) (n - 1))) * (n : ℝ) ^ (3 : ℝ)) atTop (𝓝 c) := by
  have nn : ∀ i k : ℕ, (i : ℝ) - (1 - t) ≠ k := by
    intro i k h
    have h1 : (k : ℝ) < i := by linarith
    have h2 : (i : ℝ) < k + 1 := by linarith
    have h1 : k < i := by exact_mod_cast h1
    have h2 : i < k + 1 := by exact_mod_cast h2
    omega
  -- small terms
  have small : ∀ i : ℕ, 3 ≤ i → Tendsto (fun n : ℕ => x i * (uu t (i - (1 - t)) n - uu t (i - (1 - t)) (n - 1)) * (n : ℝ) ^ (3 : ℝ)) atTop (𝓝 0) := by
    intro i hi
    have hi' : (3 : ℝ) ≤ i := by exact_mod_cast hi
    obtain ⟨c, _, h⟩ := diff_lim t (i - (1 - t)) (nn i) (by linarith)
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-((i : ℝ) - 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < (i : ℝ) - 2)).comp tendsto_natCast_atTop_atTop
    have h3 := (h.mul h2).const_mul (x i)
    rw [mul_zero, mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [mul_assoc, ← Real.rpow_add hn0, show (i : ℝ) - (1 - t) + 2 - t + -((i : ℝ) - 2) = 3 by ring]; ring
  obtain ⟨c, hc, hu⟩ := uu_lim t (0 - (1 - t)) (by simpa using nn 0)
  have hu : Tendsto (fun n : ℕ => uu t (0 - (1 - t)) n) atTop (𝓝 c) := by
    refine hu.congr fun n => ?_
    rw [show (0 : ℝ) - (1 - t) + 1 - t = 0 by ring, Real.rpow_zero, mul_one]
  -- the main function
  let Ψ : ℝ → ℝ := fun z => Ph t (0 - (1 - t)) z + (-((1 - t) / 2)) * (-t * z / (1 - t * z)) * Ph t (1 - (1 - t)) z
     + (3 * (1 - t) ^ 2 - 5 * (1 - t) - B) / 24 * (t * (1 + t) * z ^ 2 / ((1 - t * z) * (1 - (1 + t) * z))) * Ph t (2 - (1 - t)) z
  have hΨ : Tendsto (fun z => Ψ z / z ^ 3) (𝓝[≠] 0) (𝓝 (B * t * (t + 1) / 12)) := by
    obtain ⟨K, hK, hT⟩ := L4 t
    let Se : ℝ → ℝ := fun z => 1 / (1 - t * z) + (-((1 - t) / 2)) * (-t * z / (1 - t * z)) * (1 / (1 - (1 + t) * z))
      + (3 * (1 - t) ^ 2 - 5 * (1 - t) - B) / 24 * (t * (1 + t) * z ^ 2 / ((1 - t * z) * (1 - (1 + t) * z))) * (1 / (1 - (2 + t) * z))
    let N : ℝ → ℝ := fun z => (B * t * (t + 1) / 12 + (-t ^ 2 * (t - 1) * (-B * t - B + 3 * t ^ 3 + 18 * t ^ 2 + 37 * t + 46) / 48) * z
      + t * (t - 2) * (t - 1) * (-B * t ^ 2 - B * t + 3 * t ^ 4 + 14 * t ^ 3 + 33 * t ^ 2 + 46 * t + 48) / 144 * z ^ 2) / ((1 - t * z) * (1 - (1 + t) * z) * (1 - (2 + t) * z))
    have hN : Tendsto N (𝓝[≠] 0) (𝓝 (B * t * (t + 1) / 12)) := by
      have : ContinuousAt N 0 := by simp only [N]; fun_prop (disch := norm_num)
      have h := this.tendsto
      have e : N 0 = B * t * (t + 1) / 12 := by simp [N]
      rw [e] at h; exact h.mono_left nhdsWithin_le_nhds
    have hS : Tendsto Se (𝓝[≠] 0) (𝓝 (Se 0)) := by
      have : ContinuousAt Se 0 := by simp only [Se]; fun_prop (disch := norm_num)
      exact this.tendsto.mono_left nhdsWithin_le_nhds
    have hE : Tendsto (fun z : ℝ => ((1 - z) ^ t - p3 t z) / z ^ 3) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun z : ℝ => K * |z|) (𝓝[≠] 0) (𝓝 0) := by
        have : Continuous fun z : ℝ => K * |z| := by fun_prop
        have := this.tendsto 0; simp only [abs_zero, mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ h1
      have : ∀ᶠ z : ℝ in 𝓝 0, |z| ≤ 1 / 2 := by
        have := Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
        filter_upwards [this] with z hz; simpa [Real.dist_eq] using hz
      filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with z hz hz0
      have hz0 : 0 < |z| := abs_pos.2 hz0
      rw [Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ (by positivity)]
      exact (hT z hz).trans (le_of_eq (by ring))
    have h := hN.sub (hE.mul hS)
    rw [zero_mul, sub_zero] at h
    refine h.congr' ?_
    have nz : ∀ a : ℝ, ∀ᶠ z : ℝ in 𝓝[≠] 0, 1 - a * z ≠ 0 := by
      intro a
      have : ContinuousAt (fun z : ℝ => 1 - a * z) 0 := by fun_prop
      exact nhdsWithin_le_nhds (this.eventually_ne (by simp))
    filter_upwards [nz t, nz (1 + t), nz (2 + t), self_mem_nhdsWithin] with z h1 h2 h3 h4
    have h4 : z ≠ 0 := h4
    simp only [N, Se, Ψ, Ph, p3]
    rw [show 1 + (0 - (1 - t)) = t by ring, show 1 + (1 - (1 - t)) = 1 + t by ring, show 1 + (2 - (1 - t)) = 2 + t by ring]
    generalize (1 - z) ^ t = p
    obtain ⟨a, ha⟩ : ∃ a, a = 1 - t * z := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = 1 - (1 + t) * z := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, d = 1 - (2 + t) * z := ⟨_, rfl⟩
    rw [← ha] at h1; rw [← hb] at h2; rw [← hd] at h3
    rw [← ha, ← hb, ← hd]
    field_simp
    rw [ha, hb, hd]
    ring
  have hmain := (hu.mul (hΨ.comp one_div_tend)).const_mul v
  refine ⟨v * (c * (B * t * (t + 1) / 12)), mul_ne_zero hv (mul_ne_zero hc (by positivity)), ?_⟩
  have h := (hmain.add (small 3 le_rfl)).add (small 4 (by norm_num))
  rw [add_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [uu_diff t (0 - (1 - t)), uu_diff t (1 - (1 - t)), uu_diff t (2 - (1 - t)), eventually_gt_atTop 3] with n d0 d1 d2 hn
  have hn3 : (3 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have b1 : uu t (1 - (1 - t)) n = uu t (0 - (1 - t)) n * (-t * (1 / n) / (1 - t * (1 / n))) := by
    have := bn_step (0 - (1 - t)) n (by linarith) (by omega)
    rw [show (0 : ℝ) - (1 - t) + 1 = 1 - (1 - t) by ring] at this
    have hh : (n : ℝ) - t ≠ 0 := by linarith
    have e : (-1 - (0 - (1 - t))) / ((n : ℝ) - 1 - (0 - (1 - t))) = -t * (1 / n) / (1 - t * (1 / n)) := by
      rw [show (n : ℝ) - 1 - (0 - (1 - t)) = n - t by ring]; field_simp; ring
    unfold uu; rw [this, e]; ring
  have b2 : uu t (2 - (1 - t)) n = uu t (0 - (1 - t)) n * (t * (1 + t) * (1 / n) ^ 2 / ((1 - t * (1 / n)) * (1 - (1 + t) * (1 / n)))) := by
    have := bn_step (1 - (1 - t)) n (by linarith) (by omega)
    rw [show (1 : ℝ) - (1 - t) + 1 = 2 - (1 - t) by ring] at this
    have hh : (n : ℝ) - t ≠ 0 := by linarith
    have hh2 : (n : ℝ) - (1 + t) ≠ 0 := by linarith
    have e : uu t (2 - (1 - t)) n = uu t (1 - (1 - t)) n * ((-1 - (1 - (1 - t))) / (n - 1 - (1 - (1 - t)))) := by unfold uu; rw [this]; ring
    rw [e, b1, show (n : ℝ) - 1 - (1 - (1 - t)) = n - (1 + t) by ring]; field_simp; ring
  simp only [Function.comp, Ψ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add]
  rw [d0, d1, d2, b1, b2, x0, x1, x2, show (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast (n : ℝ) 3]
  generalize Ph t (0 - (1 - t)) (1 / n) = P0; generalize Ph t (1 - (1 - t)) (1 / n) = P1; generalize Ph t (2 - (1 - t)) (1 / n) = P2
  have e3 : ∀ w : ℝ, w / (1 / (n : ℝ)) ^ 3 = w * (n : ℝ) ^ 3 := by intro w; field_simp
  rw [e3]; ring

end CopPerm
end
end

section
open Finset Filter Topology
noncomputable section
namespace CopPerm

/-! ### prime `m` -/
def rr (p N : ℕ) : ℝ := ∏ i ∈ range N, (1 - 1 / (((i : ℝ) + 1) * p))

lemma rr_sum (p : ℕ) (hp : 0 < p) (N : ℕ) : (N : ℝ) * p * rr p N = (p - 1) * ∑ l ∈ range N, rr p l := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, rr, Finset.prod_range_succ, ← rr]; push_cast; field_simp; ring

/-- sum over a full block of residues that avoids the forbidden one -/
lemma block (p : ℕ) (hp : p.Prime) (N c : ℕ) (hc : c < p) (g : ℕ → ℝ) (hg : ∀ i, g i = rr p (i / p)) :
    ∑ i ∈ (range (N * p)).filter (fun i => ¬ i % p = c), g i = (p - 1) * ∑ l ∈ range N, rr p l := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, Finset.sum_filter, Finset.sum_filter, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    have : ∀ x ∈ range p, (if ¬ (N * p + x) % p = c then g (N * p + x) else 0) = rr p N - if x = c then rr p N else 0 := by
      intro x hx
      have hx := Finset.mem_range.1 hx
      have h1 : (N * p + x) % p = x := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx]
      have h2 : (N * p + x) / p = N := by rw [mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hx, add_zero]
      rw [h1, hg, h2]; split_ifs <;> simp_all
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hc)]
    simp; ring

lemma rho_prime (p : ℕ) (hp : p.Prime) (n : ℕ) : rho n p = rr p (n / p) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [rho_zero, rr]
    · have h := rho_rec p n
      have h1 : ∑ j ∈ (range (n + 1)).filter (fun j => Nat.Coprime (j + 1) p), rho (n - j) p =
          ∑ i ∈ (range (n + 1)).filter (fun i => ¬ i % p = (n + 1) % p), rr p (i / p) := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_range_reflect (fun j => if ¬ j % p = (n + 1) % p then rr p (j / p) else 0)]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj := Finset.mem_range.1 hj
        have e : n + 1 - 1 - j = n - j := by omega
        rw [e, ih (n - j) (by omega)]
        have : Nat.Coprime (j + 1) p ↔ ¬ (n - j) % p = (n + 1) % p := by
          rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
          refine not_congr ?_
          have := (Nat.modEq_iff_dvd' (n := p) (show n - j ≤ n + 1 by omega))
          rw [show n + 1 - (n - j) = j + 1 by omega] at this
          exact this.symm
        simp only [this]
      rw [h1] at h
      set N := (n + 1) / p with hN
      set c := (n + 1) % p with hc
      have hcp : c < p := Nat.mod_lt _ hp.pos
      have hn : n + 1 = N * p + c := by rw [hN, hc, mul_comm]; exact (Nat.div_add_mod _ _).symm
      have h2 : ∑ i ∈ (range (n + 1)).filter (fun i => ¬ i % p = c), rr p (i / p) = (p - 1) * ∑ l ∈ range N, rr p l + c * rr p N := by
        rw [← block p hp N c hcp (fun i => rr p (i / p)) (fun _ => rfl)]
        conv_lhs => rw [hn]
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_add]
        congr 1
        have : ∀ x ∈ range c, (if ¬ (N * p + x) % p = c then rr p ((N * p + x) / p) else 0) = rr p N := by
          intro x hx
          have hx := Finset.mem_range.1 hx
          have h1 : (N * p + x) % p = x := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : (N * p + x) / p = N := by rw [mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
          rw [h1, h2, if_pos (by omega)]
        rw [Finset.sum_congr rfl this]; simp
      rw [h2, ← rr_sum p hp.pos N] at h
      have h3 : (n : ℝ) + 1 = N * p + c := by exact_mod_cast hn
      rw [h3] at h
      have h4 : (N : ℝ) * p + c ≠ 0 := by rw [← h3]; positivity
      exact mul_left_cancel₀ h4 (by linarith)

lemma poly_sign (P : Polynomial ℝ) (hP : P ≠ 0) : (∀ᶠ a : ℕ in atTop, 0 < P.eval (a : ℝ)) ∨ ∀ᶠ a : ℕ in atTop, P.eval (a : ℝ) < 0 := by
  have key : ∀ P : Polynomial ℝ, 0 < P.leadingCoeff → ∀ᶠ a : ℕ in atTop, 0 < P.eval (a : ℝ) := by
    intro P h
    by_cases hd : P.degree ≤ 0
    · rw [Polynomial.eq_C_of_degree_le_zero hd] at h ⊢
      simp at h ⊢; exact ⟨0, fun _ _ => h⟩
    · exact ((P.tendsto_atTop_of_leadingCoeff_nonneg (not_le.1 hd) h.le).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  rcases lt_or_gt_of_ne (Polynomial.leadingCoeff_ne_zero.2 hP) with h | h
  · right
    have := key (-P) (by rw [Polynomial.leadingCoeff_neg]; linarith)
    filter_upwards [this] with a ha; simpa using ha
  · exact Or.inl (key P h)

/-- eventual sign of the step for prime `p` and residue `b < p` -/
lemma prime_step (p : ℕ) (hp : p.Prime) (b : ℕ) (hb : b < p) :
    let f : ℕ → ℝ := fun a => rr p a * (((a * p + b : ℕ) : ℝ) / p) ^ (1 / (p : ℝ))
    (∀ᶠ a : ℕ in atTop, f a < f (a + 1)) ∨ ∀ᶠ a : ℕ in atTop, f (a + 1) < f a := by
  intro f
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  set β : ℝ := b / p with hβ
  have hβ0 : 0 ≤ β := by positivity
  let P : Polynomial ℝ := ((Polynomial.X + 1) * Polynomial.C (p : ℝ) - 1) ^ p * (Polynomial.X + 1 + Polynomial.C β)
    - ((Polynomial.X + 1) * Polynomial.C (p : ℝ)) ^ p * (Polynomial.X + Polynomial.C β)
  have hPe : ∀ x : ℝ, P.eval x = ((x + 1) * p - 1) ^ p * (x + 1 + β) - ((x + 1) * p) ^ p * (x + β) := by
    intro x; simp [P]
  have hP : P ≠ 0 := by
    intro h
    by_cases h0 : β = 0
    · have := hPe 0
      rw [h, h0] at this; simp at this
      have : (0 : ℝ) < ((p : ℝ) - 1) ^ p := pow_pos (by linarith) _
      simp_all
    · have := hPe (-1)
      rw [h] at this
      simp [hp.ne_zero] at this
      exact h0 this
  have hr : ∀ a, 0 < rr p a := fun a => Finset.prod_pos fun i _ => by
    rw [sub_pos, div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ i := by positivity
    nlinarith
  have cmp : ∀ a : ℕ, ∃ K : ℝ, 0 < K ∧ (f (a + 1)) ^ p - (f a) ^ p = K * P.eval (a : ℝ) := by
    intro a
    have ha : (0 : ℝ) ≤ a := by positivity
    have pw : ∀ y : ℝ, 0 ≤ y → (y ^ (1 / (p : ℝ))) ^ p = y := by
      intro y hy; rw [← Real.rpow_natCast, ← Real.rpow_mul hy, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
    refine ⟨rr p a ^ p / (((a : ℝ) + 1) * p) ^ p, div_pos (pow_pos (hr a) p) (by positivity), ?_⟩
    have e1 : ((((a + 1) * p + b : ℕ) : ℝ)) / p = a + 1 + β := by push_cast; rw [hβ]; field_simp
    have e2 : (((a * p + b : ℕ) : ℝ)) / p = a + β := by push_cast; rw [hβ]; field_simp
    have e3 : rr p (a + 1) = rr p a * (((a + 1) * p - 1) / ((a + 1) * p)) := by
      rw [rr, Finset.prod_range_succ, ← rr]; congr 1; field_simp
    simp only [f]
    rw [e1, e2, e3, mul_pow, mul_pow, mul_pow, pw _ (by positivity), pw _ (by positivity), hPe, div_pow]
    have : (((a : ℝ) + 1) * p) ^ p ≠ 0 := by positivity
    field_simp
  have hf : ∀ a, 0 ≤ f a := fun a => mul_nonneg (hr a).le (by positivity)
  rcases poly_sign P hP with h | h
  · left; filter_upwards [h] with a ha
    obtain ⟨K, hK, e⟩ := cmp a
    exact lt_of_pow_lt_pow_left₀ p (hf _) (by have := mul_pos hK ha; linarith)
  · right; filter_upwards [h] with a ha
    obtain ⟨K, hK, e⟩ := cmp a
    exact lt_of_pow_lt_pow_left₀ p (hf _) (by have := mul_neg_of_pos_of_neg hK ha; linarith)

end CopPerm
end
end

section
open Finset Filter Topology PowerSeries
noncomputable section
namespace CopPerm
variable {m : ℕ}

/-! ### exponents at the other roots of unity -/
lemma cos_re (hm : m ≠ 0) (j r : ℕ) : Real.cos (2 * Real.pi * j * r / m) = (zt m ^ (j * r)).re := by
  have : zt m ^ (j * r) = Complex.exp (((2 * Real.pi * j * r / m : ℝ) : ℂ) * Complex.I) := by
    unfold zt; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

lemma cos_one (hm : m ≠ 0) (j r : ℕ) (h : Real.cos (2 * Real.pi * j * r / m) = 1) : m ∣ j * r := by
  rw [cos_re hm] at h
  rw [← (zt_prim hm).pow_eq_one_iff_dvd]
  have hn := nz hm (j * r)
  have h2 : (zt m ^ (j * r)).re ^ 2 + (zt m ^ (j * r)).im ^ 2 = 1 := by
    have := Complex.sq_norm (zt m ^ (j * r)); rw [hn, Complex.normSq_apply] at this; nlinarith
  refine Complex.ext (by simpa using h) ?_
  rw [h] at h2
  have : (zt m ^ (j * r)).im ^ 2 = 0 := by linarith
  simpa using this

lemma gap (hm : 2 ≤ m) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m) (j : ℕ) (hj0 : 0 < j) (hj : j < m) :
    0 < aa m 0 - aa m j ∧ aa m 0 - aa m j < 1 := by
  have hm0 : m ≠ 0 := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let g : ℕ → ℝ := fun r => 1 - Real.cos (2 * Real.pi * j * r / m)
  have hg : ∀ r, 0 ≤ g r := fun r => sub_nonneg.2 (Real.cos_le_one _)
  have hg0 : ∀ r, ¬ m ∣ j * r → 0 < g r := fun r h => lt_of_le_of_ne (hg r) fun e => h (cos_one hm0 j r (by simp only [g] at e; linarith))
  have e : aa m 0 - aa m j = (1 / m) * ∑ r ∈ Co m, g r := by
    unfold aa Co; rw [← mul_sub, ← Finset.sum_sub_distrib]; simp [g]
  have tot : ∑ r ∈ range m, g r = m := by
    have h1 : ∑ r ∈ range m, Real.cos (2 * Real.pi * j * r / m) = 0 := by
      have h := sum_root hm0 j
      rw [if_neg (Nat.not_dvd_of_pos_of_lt hj0 hj)] at h
      have := congrArg Complex.re h
      rw [Complex.re_sum] at this
      simp only [cos_re hm0, mul_comm j]; simpa using this
    simp only [g]; rw [Finset.sum_sub_distrib, h1]; simp
  have split := Finset.sum_filter_add_sum_filter_not (range m) (fun r => Nat.Coprime r m) g
  have one : 0 < ∑ r ∈ Co m, g r := by
    refine Finset.sum_pos' (fun r _ => hg r) ⟨1, by simp [Co]; omega, hg0 1 ?_⟩
    rw [mul_one]; exact Nat.not_dvd_of_pos_of_lt hj0 hj
  have two : 0 < ∑ r ∈ (range m).filter (fun r => ¬ Nat.Coprime r m), g r := by
    have hne : ¬ (m ∣ j * p ∧ m ∣ j * q) := by
      rintro ⟨h1, h2⟩
      have h3 := Nat.dvd_gcd h1 h2
      rw [Nat.gcd_mul_left, (Nat.coprime_primes hp hq).2 hpq, mul_one] at h3
      exact Nat.not_dvd_of_pos_of_lt hj0 hj h3
    have mem : ∀ p' q' : ℕ, p'.Prime → q'.Prime → p' ≠ q' → p' ∣ m → q' ∣ m → p' ∈ (range m).filter (fun r => ¬ Nat.Coprime r m) := by
      intro p' q' h1 h2 h3 h4 h5
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨lt_of_le_of_ne (Nat.le_of_dvd (by omega) h4) ?_, fun h => ?_⟩
      · rintro rfl; exact h3 ((Nat.prime_dvd_prime_iff_eq h2 h1).1 h5).symm
      · exact h1.one_lt.ne' (Nat.Coprime.eq_one_of_dvd h h4)
    by_cases h1 : m ∣ j * p
    · exact Finset.sum_pos' (fun r _ => hg r) ⟨q, mem q p hq hp hpq.symm hqm hpm, hg0 q fun h2 => hne ⟨h1, h2⟩⟩
    · exact Finset.sum_pos' (fun r _ => hg r) ⟨p, mem p q hp hq hpq hpm hqm, hg0 p h1⟩
  rw [e]
  constructor
  · positivity
  · rw [one_div, inv_mul_lt_iff₀ hmR, mul_one]
    change ∑ r ∈ Co m, g r + _ = _ at split
    linarith

/-! ### dominance -/
lemma tend_lower {f : ℕ → ℝ} {A E c : ℝ} (h : Tendsto (fun n : ℕ => f n * (n : ℝ) ^ A) atTop (𝓝 c)) (hE : E < A) :
    Tendsto (fun n : ℕ => f n * (n : ℝ) ^ E) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(A - E))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < A - E)).comp tendsto_natCast_atTop_atTop
  have h3 := h.mul h2
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; ring

lemma dominance (S : Finset ℝ) (D : ℝ → ℕ → ℝ) (Y E : ℝ → ℝ) (hEi : Function.Injective E)
    (hD : ∀ r ∈ S, (∀ᶠ n in atTop, D r n = 0) ∨ (E r ≠ 3 ∧ ∃ c, c ≠ 0 ∧ Tendsto (fun n : ℕ => D r n * (n : ℝ) ^ (E r)) atTop (𝓝 c)))
    (G W : ℕ → ℝ) {κ : ℝ} (hκ : κ ≠ 0) (hG : Tendsto (fun n : ℕ => G n * (n : ℝ) ^ (3 : ℝ)) atTop (𝓝 κ))
    (hW : Tendsto (fun n : ℕ => W n * (n : ℝ) ^ (3 : ℝ)) atTop (𝓝 0)) :
    ∃ A c : ℝ, c ≠ 0 ∧ Tendsto (fun n : ℕ => (G n + ∑ r ∈ S, Y r * D r n + W n) * (n : ℝ) ^ A) atTop (𝓝 c) := by
  classical
  have dist : ∀ A : ℝ, (fun n : ℕ => (G n + ∑ r ∈ S, Y r * D r n + W n) * (n : ℝ) ^ A) =
      fun n : ℕ => G n * (n : ℝ) ^ A + ∑ r ∈ S, Y r * (D r n * (n : ℝ) ^ A) + W n * (n : ℝ) ^ A := by
    intro A; ext n; rw [add_mul, add_mul, Finset.sum_mul]; simp only [mul_assoc]
  have ev0 : ∀ r A : ℝ, (∀ᶠ n in atTop, D r n = 0) → Tendsto (fun n : ℕ => D r n * (n : ℝ) ^ A) atTop (𝓝 0) := by
    intro r A h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with n hn; rw [hn, zero_mul]
  let S' := S.filter fun r => Y r ≠ 0 ∧ ¬ (∀ᶠ n in atTop, D r n = 0) ∧ E r < 3
  by_cases hS : S'.Nonempty
  · obtain ⟨r0, hr0, hmin⟩ := S'.exists_min_image E hS
    obtain ⟨hr0S, hY0, hne0, hlt⟩ := Finset.mem_filter.1 hr0
    obtain ⟨_, c, hc, hlim⟩ := (hD r0 hr0S).resolve_left hne0
    refine ⟨E r0, Y r0 * c, mul_ne_zero hY0 hc, ?_⟩
    rw [dist]
    have hsum : Tendsto (fun n : ℕ => ∑ r ∈ S, Y r * (D r n * (n : ℝ) ^ (E r0))) atTop (𝓝 (∑ r ∈ S, if r = r0 then Y r0 * c else 0)) := by
      refine tendsto_finsetSum _ fun r hr => ?_
      split_ifs with h
      · rw [h]; exact hlim.const_mul _
      · rw [show (0 : ℝ) = Y r * 0 by ring]
        by_cases hY : Y r = 0
        · simp only [hY, zero_mul]; exact tendsto_const_nhds
        · refine Tendsto.const_mul _ ?_
          rcases hD r hr with h1 | ⟨h1, c', _, h2⟩
          · exact ev0 r _ h1
          · by_cases h3 : ∀ᶠ n in atTop, D r n = 0
            · exact ev0 r _ h3
            · refine tend_lower h2 ?_
              by_cases h4 : E r < 3
              · exact lt_of_le_of_ne (hmin r (Finset.mem_filter.2 ⟨hr, hY, h3, h4⟩)) fun e => h (hEi e.symm)
              · exact hlt.trans_le (not_lt.1 h4)
    rw [Finset.sum_ite_eq' S r0, if_pos hr0S] at hsum
    have := ((tend_lower hG hlt).add hsum).add (tend_lower hW hlt)
    simpa using this
  · refine ⟨3, κ, hκ, ?_⟩
    rw [dist]
    have hsum : Tendsto (fun n : ℕ => ∑ r ∈ S, Y r * (D r n * (n : ℝ) ^ (3 : ℝ))) atTop (𝓝 (∑ r ∈ S, 0)) := by
      refine tendsto_finsetSum _ fun r hr => ?_
      rw [show (0 : ℝ) = Y r * 0 by ring]
      by_cases hY : Y r = 0
      · simp only [hY, zero_mul]; exact tendsto_const_nhds
      · refine Tendsto.const_mul _ ?_
        rcases hD r hr with h1 | ⟨h1, c', _, h2⟩
        · exact ev0 r _ h1
        · by_cases h3 : ∀ᶠ n in atTop, D r n = 0
          · exact ev0 r _ h3
          · refine tend_lower h2 (lt_of_le_of_ne (not_lt.1 fun h4 => hS ⟨r, Finset.mem_filter.2 ⟨hr, hY, h3, h4⟩⟩) h1.symm)
    have := (hG.add hsum).add hW
    simpa using this

/-! ### real expansion on a residue class -/
lemma real_expansion (hm : 2 ≤ m) (hsq : Squarefree m) (b : ℕ) : ∃ (x : ℕ → ℝ) (y : ℕ × ℕ → ℝ) (v M : ℝ), v ≠ 0 ∧ 0 ≤ M ∧
    x 0 = v ∧ x 1 = -(aa m 0 / 2) * v ∧ x 2 = (3 * aa m 0 ^ 2 - 5 * aa m 0 - BB m) / 24 * v ∧
    ∀ n, n % m = b % m → |rho n m - (∑ k ∈ range 5, x k * bn (k - aa m 0) n + ∑ i ∈ (range m).erase 0 ×ˢ range 5, y i * bn (i.2 - aa m i.1) n)| * ((n : ℝ) + 1) ^ 5 ≤ M := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨μ, c, R, G, h1, ⟨M, hM0, hM⟩, h3, h4, h5⟩ := expansion hm0
  obtain ⟨v, hv, c0, c1, c2⟩ := coef_rel hm μ (c 0) G h1 h3 h5
  refine ⟨fun k => (c 0 k).re, fun i => (c i.1 i.2 * zt m ^ (i.1 * b)).re, v, M, hv, hM0, by simp only [c0, Complex.ofReal_re], by simp only [c1, Complex.ofReal_re], by simp only [c2, Complex.ofReal_re], fun n hn => ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hM n)
  have h6 := congrArg (coeff n) h4
  have hz : ∀ j, (zt m ^ j) ^ n = zt m ^ (j * b) := by
    intro j
    rw [← pow_mul]
    have hh := (zt_prim hm0).pow_eq_one
    have e : ∀ k, zt m ^ (j * k) = (zt m ^ (k % m)) ^ j := by
      intro k; rw [← pow_mod_orderOf, ← (zt_prim hm0).eq_orderOf, Nat.mul_mod, ← pow_mul]
      conv_rhs => rw [← pow_mod_orderOf, ← (zt_prim hm0).eq_orderOf]
      rw [mul_comm (k % m) j, Nat.mul_mod j (k % m), Nat.mod_mod]
    rw [e n, e b, hn]
  have h7 : (rho n m : ℂ) = ∑ k ∈ range 5, c 0 k * (bn (k - aa m 0) n : ℂ) + ∑ i ∈ (range m).erase 0 ×ˢ range 5, c i.1 i.2 * zt m ^ (i.1 * b) * (bn (i.2 - aa m i.1) n : ℂ) + coeff n R := by
    rw [Finset.sum_product]
    have : coeff n (Cr m) = (rho n m : ℂ) := by simp [Cr]
    rw [← this, h6, map_add, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : 0 < m))]
    congr 2
    · rw [map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_C_mul, Bp, coeff_mk]; simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_C_mul, Bp, coeff_mk, hz]; ring
  have h8 := congrArg Complex.re h7
  rw [Complex.add_re, Complex.add_re, Complex.re_sum, Complex.re_sum] at h8
  simp only [Complex.re_mul_ofReal, Complex.ofReal_re] at h8
  rw [h8, add_sub_cancel_left]
  exact Complex.abs_re_le_norm _

/-- the normalised proportion -/
def ff (n m : ℕ) : ℝ := rho n m * ((n : ℝ) / m) ^ (1 - (Nat.totient m : ℝ) / m)

lemma aa_tot : aa m 0 = (Nat.totient m : ℝ) / m := by
  rw [aa_zero, Nat.totient_eq_card_coprime]
  congr 3; ext r; simp [Co, Nat.coprime_comm]

lemma tail_zero (w : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hw : ∀ n : ℕ, |w n| * ((n : ℝ) + 1) ^ 4 ≤ M) (m : ℕ) :
    Tendsto (fun n : ℕ => (w n - w (n - m)) * (n : ℝ) ^ (3 : ℝ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => 17 * M / (n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop (2 * m), eventually_gt_atTop 0] with n hn hn0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [show (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast (n : ℝ) 3, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 3), le_div_iff₀ hnR]
  have a1 : |w n| * (n : ℝ) ^ 4 ≤ M := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnR.le (by linarith) 4) (abs_nonneg _)).trans (hw n)
  have a2 : |w (n - m)| * (n : ℝ) ^ 4 ≤ 16 * M := by
    have h1 : (n : ℝ) ≤ 2 * (((n - m : ℕ) : ℝ) + 1) := by exact_mod_cast (by omega : n ≤ 2 * ((n - m) + 1))
    have h2 : (n : ℝ) ^ 4 ≤ 16 * (((n - m : ℕ) : ℝ) + 1) ^ 4 := by
      refine (pow_le_pow_left₀ hnR.le h1 4).trans (le_of_eq (by ring))
    have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (w (n - m)))
    have := hw (n - m); linarith
  have a3 : |w n - w (n - m)| ≤ |w n| + |w (n - m)| := abs_sub _ _
  calc _ = |w n - w (n - m)| * (n : ℝ) ^ 4 := by ring
    _ ≤ (|w n| + |w (n - m)|) * (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_right a3 (by positivity)
    _ ≤ _ := by rw [add_mul]; linarith

lemma composite_step (hm : 2 ≤ m) (hsq : Squarefree m) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m) (b : ℕ) :
    ∃ A c : ℝ, c ≠ 0 ∧ ∃ T : ℕ → ℝ, Tendsto (fun n : ℕ => T n * (n : ℝ) ^ A) atTop (𝓝 c) ∧
      ∀ n, m ≤ n → n % m = b % m → T n = rho n m * (n : ℝ) ^ (1 - aa m 0) - rho (n - m) m * ((n - m : ℕ) : ℝ) ^ (1 - aa m 0) := by
  classical
  obtain ⟨x, y, v, M, hv, hM, x0, x1, x2, H⟩ := real_expansion hm hsq b
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set t := 1 - aa m 0 with ht
  have hth : aa m 0 = 1 - t := by rw [ht]; ring
  have hθ1 : aa m 0 < 1 := by
    rw [aa_tot, div_lt_one hmR]; exact_mod_cast Nat.totient_lt m (by omega)
  have hθ0 : 0 < aa m 0 := by
    rw [aa_tot]; exact div_pos (by exact_mod_cast Nat.totient_pos.2 (by omega)) hmR
  obtain ⟨κ, hκ, hG⟩ := main_group t v (BB m) (by linarith) (by linarith) hv (BB_ne hsq) x x0 (by rw [x1, hth]) (by rw [x2, hth])
  let U : ℕ → ℝ := fun n => ∑ k ∈ range 5, x k * uu t (k - (1 - t)) n
  have hG' : Tendsto (fun n : ℕ => (U n - U (n - m)) * (n : ℝ) ^ (3 : ℝ)) atTop (𝓝 (m * κ)) := by
    refine shift_lim U 3 κ (hG.congr fun n => ?_) m
    simp only [U]; rw [← Finset.sum_sub_distrib]; simp only [mul_sub]
  let I := (range m).erase 0 ×ˢ range 5
  let s : ℕ × ℕ → ℝ := fun i => i.2 - aa m i.1
  let D : ℝ → ℕ → ℝ := fun r n => uu t r n - uu t r (n - m)
  let Y : ℝ → ℝ := fun r => ∑ i ∈ I.filter (fun i => s i = r), y i
  let w : ℕ → ℝ := fun n => if n % m = b % m then (rho n m - (∑ k ∈ range 5, x k * bn (k - aa m 0) n + ∑ i ∈ I, y i * bn (s i) n)) * (n : ℝ) ^ t else 0
  have hw : ∀ n : ℕ, |w n| * ((n : ℝ) + 1) ^ 4 ≤ M := by
    intro n
    simp only [w]
    split_ifs with h
    · have h1 : (n : ℝ) ^ t ≤ (n : ℝ) + 1 := by
        calc (n : ℝ) ^ t ≤ ((n : ℝ) + 1) ^ t := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
          _ ≤ ((n : ℝ) + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left n.cast_nonneg) (by linarith)
          _ = _ := Real.rpow_one _
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ t)]
      refine le_trans ?_ (H n h)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 4 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    · simpa using hM
  have hW := tail_zero w M hM hw m
  obtain ⟨A, c, hc, hlim⟩ := dominance (I.image s) D Y (fun r => r + 2 - t) (fun a b h => by simpa using h) (by
    intro r hr
    obtain ⟨⟨j, k⟩, hi, rfl⟩ := Finset.mem_image.1 hr
    have hj : j ≠ 0 ∧ j < m := by
      have := (Finset.mem_product.1 hi).1; simpa using this
    obtain ⟨g0, g1⟩ := gap hm hp hq hpq hpm hqm j (by omega) hj.2
    by_cases hs : ∃ l : ℕ, s (j, k) = l
    · left
      obtain ⟨l, hl⟩ := hs
      filter_upwards [eventually_gt_atTop (l + m)] with n hn
      simp only [D, uu]
      rw [hl, bn_nat_zero l n (by omega), bn_nat_zero l (n - m) (by omega)]; ring
    · right
      push_neg at hs
      have he : s (j, k) + 1 - t = k + (aa m 0 - aa m j) := by simp only [s]; rw [ht]; ring
      refine ⟨fun h => ?_, ?_⟩
      · have h1 : (k : ℝ) + (aa m 0 - aa m j) = 2 := by linarith
        have h2 : (k : ℝ) < 2 := by linarith
        have h3 : (1 : ℝ) < k := by linarith
        have h2 : k < 2 := by exact_mod_cast h2
        have h3 : 1 < k := by exact_mod_cast h3
        omega
      · obtain ⟨c, hc, h⟩ := diff_lim t (s (j, k)) hs (by rw [he]; positivity)
        exact ⟨m * c, mul_ne_zero hmR.ne' hc, shift_lim _ _ _ h m⟩)
    (fun n => U n - U (n - m)) (fun n => w n - w (n - m)) (mul_ne_zero hmR.ne' hκ) hG' hW
  refine ⟨A, c, hc, _, hlim, fun n hn hb => ?_⟩
  have fib : ∀ n, ∑ r ∈ I.image s, Y r * uu t r n = ∑ i ∈ I, y i * uu t (s i) n := by
    intro n
    simp only [Y, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (s := I) (t := I.image s) (g := s) (fun i hi => Finset.mem_image_of_mem s hi)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  have hw' : ∀ n, n % m = b % m → w n = rho n m * (n : ℝ) ^ t - (U n + ∑ i ∈ I, y i * uu t (s i) n) := by
    intro n h
    simp only [w, if_pos h, U, uu]
    rw [hth, sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul]; simp only [mul_assoc]
  have hb' : (n - m) % m = b % m := by rw [← hb]; conv_rhs => rw [show n = (n - m) + m by omega, Nat.add_mod_right]
  simp only [D, mul_sub]
  rw [Finset.sum_sub_distrib, fib, fib, hw' n hb, hw' _ hb']; ring

lemma ev_sign {T : ℕ → ℝ} {A c : ℝ} (hc : c ≠ 0) (h : Tendsto (fun n : ℕ => T n * (n : ℝ) ^ A) atTop (𝓝 c)) :
    (∀ᶠ n in atTop, 0 < T n) ∨ ∀ᶠ n in atTop, T n < 0 := by
  rcases lt_or_gt_of_ne hc with h0 | h0
  · right; filter_upwards [h.eventually (gt_mem_nhds h0)] with n hn
    by_contra hh; exact absurd hn (not_lt.2 (mul_nonneg (not_lt.1 hh) (by positivity)))
  · left; filter_upwards [h.eventually (lt_mem_nhds h0)] with n hn
    by_contra hh; exact absurd hn (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hh) (by positivity)))

/-- step signs for every squarefree `m ≥ 2` -/
lemma step (hm : 2 ≤ m) (hsq : Squarefree m) (b : ℕ) :
    (∀ᶠ a : ℕ in atTop, ff (a * m + b) m < ff ((a + 1) * m + b) m) ∨ ∀ᶠ a : ℕ in atTop, ff ((a + 1) * m + b) m < ff (a * m + b) m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  by_cases hp : m.Prime
  · have h := prime_step m hp (b % m) (Nat.mod_lt _ hp.pos)
    have e : ∀ a, ff (a * m + b) m = rr m (a + b / m) * ((((a + b / m) * m + b % m : ℕ) : ℝ) / m) ^ (1 / (m : ℝ)) := by
      intro a
      have h1 : a * m + b = (a + b / m) * m + b % m := by have := Nat.div_add_mod b m; rw [add_mul, mul_comm (b / m)]; omega
      have h2 : (a * m + b) / m = a + b / m := by rw [mul_comm, Nat.mul_add_div hp.pos]
      have h3 : 1 - (Nat.totient m : ℝ) / m = 1 / m := by
        rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le]; field_simp; push_cast; ring
      unfold ff; rw [rho_prime m hp, h2, h3, ← h1]
    have hs : Tendsto (fun a => a + b / m) atTop atTop := tendsto_add_atTop_nat _
    simp only [e]
    rcases h with h | h
    · left; filter_upwards [hs.eventually h] with a ha
      rw [show a + 1 + b / m = a + b / m + 1 by ring]; exact ha
    · right; filter_upwards [hs.eventually h] with a ha
      rw [show a + 1 + b / m = a + b / m + 1 by ring]; exact ha
  · obtain ⟨p, hpp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    obtain ⟨k, hk⟩ := hpm
    have hk1 : k ≠ 1 := by rintro rfl; rw [mul_one] at hk; exact hp (hk ▸ hpp)
    obtain ⟨q, hqq, hqk⟩ := Nat.exists_prime_and_dvd hk1
    have hpq : p ≠ q := by
      rintro rfl
      have : p * p ∣ m := by rw [hk]; exact Nat.mul_dvd_mul_left p hqk
      exact hpp.one_lt.ne' (Nat.isUnit_iff.1 (hsq p this))
    obtain ⟨A, c, hc, T, hT, hF⟩ := composite_step hm hsq hpp hqq hpq ⟨k, hk⟩ (hqk.trans ⟨p, by rw [hk, mul_comm]⟩) b
    have hs : Tendsto (fun a : ℕ => (a + 1) * m + b) atTop atTop := by
      refine tendsto_atTop_mono (fun a => ?_) tendsto_id
      have : a * 1 ≤ (a + 1) * m := Nat.mul_le_mul (by omega) (by omega)
      simp only [id]; omega
    have e : ∀ a, ff ((a + 1) * m + b) m - ff (a * m + b) m = ((m : ℝ) ^ (1 - aa m 0))⁻¹ * T ((a + 1) * m + b) := by
      intro a
      have h1 : (a + 1) * m + b - m = a * m + b := by rw [add_mul, one_mul]; omega
      rw [hF _ (by rw [add_mul, one_mul]; omega) (by rw [Nat.mul_add_mod_self_right]), h1]
      unfold ff
      rw [← aa_tot, Real.div_rpow (by positivity) hmR.le, Real.div_rpow (by positivity) hmR.le]; ring
    have hpos : 0 < ((m : ℝ) ^ (1 - aa m 0))⁻¹ := by positivity
    rcases ev_sign hc hT with h | h
    · left; filter_upwards [hs.eventually h] with a ha
      have := e a; have := mul_pos hpos ha; linarith
    · right; filter_upwards [hs.eventually h] with a ha
      have := e a; have := mul_neg_of_pos_of_neg hpos ha; linarith

/-- For every squarefree `m ≥ 2` and every `b`, the sequence `f(am+b, m)` is eventually strictly monotone. -/
theorem eventually_strict (m : ℕ) (hm : 2 ≤ m) (hsq : Squarefree m) (b : ℕ) :
    ∃ a₀, StrictMonoOn (fun a => ff (a * m + b) m) (Set.Ici a₀) ∨ StrictAntiOn (fun a => ff (a * m + b) m) (Set.Ici a₀) := by
  rcases step hm hsq b with h | h
  · obtain ⟨a₀, h⟩ := eventually_atTop.1 h
    refine ⟨a₀, Or.inl ?_⟩
    have : StrictMono fun u : ℕ => ff ((a₀ + u) * m + b) m := strictMono_nat_of_lt_succ fun u => h (a₀ + u) (by omega)
    intro x hx y hy hxy
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Set.mem_Ici.1 hx); obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (Set.mem_Ici.1 hy)
    exact this (by omega)
  · obtain ⟨a₀, h⟩ := eventually_atTop.1 h
    refine ⟨a₀, Or.inr ?_⟩
    have : StrictAnti fun u : ℕ => ff ((a₀ + u) * m + b) m := strictAnti_nat_of_succ_lt fun u => h (a₀ + u) (by omega)
    intro x hx y hy hxy
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Set.mem_Ici.1 hx); obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (Set.mem_Ici.1 hy)
    exact this (by omega)

/-- **Question 5 of Bamberg, Glasby, Harper and Praeger**: yes for every squarefree `m`, with one `a₀` for all `b`. -/
theorem question5 (m : ℕ) (hsq : Squarefree m) :
    ∃ a₀, ∀ b < m, MonotoneOn (fun a => ff (a * m + b) m) (Set.Ici a₀) ∨ AntitoneOn (fun a => ff (a * m + b) m) (Set.Ici a₀) := by
  by_cases hm : 2 ≤ m
  · choose g hg using eventually_strict m hm hsq
    refine ⟨∑ b ∈ range m, g b, fun b hb => ?_⟩
    have hle : g b ≤ ∑ b ∈ range m, g b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hb)
    rcases hg b with h | h
    · exact Or.inl (h.monotoneOn.mono (Set.Ici_subset_Ici.2 hle))
    · exact Or.inr (h.antitoneOn.mono (Set.Ici_subset_Ici.2 hle))
  · have hm1 : m = 1 := by have := hsq.ne_zero; omega
    subst hm1
    refine ⟨0, fun b _ => Or.inl fun x _ y _ _ => ?_⟩
    have : ∀ n, ff n 1 = 1 := by
      intro n
      have : cnt 1 n = n.factorial := by simp [cnt, Fintype.card_perm]
      simp [ff, rho, this, Nat.factorial_ne_zero]
    simp only [this, le_refl]

end CopPerm
end
end

#print axioms CopPerm.eventually_strict
#print axioms CopPerm.question5
