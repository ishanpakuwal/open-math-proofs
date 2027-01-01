import NB.Y

/-! The map T_{-β}(x) = ⌊βx⌋ + 1 − βx on (0,1], patterns, and the count c_n. -/

namespace NB
open Classical MeasureTheory

/-- Charlier–Steiner's (−β)-transformation on (0,1] -/
noncomputable def T (β x : ℝ) : ℝ := (⌊β * x⌋ : ℝ) + 1 - β * x

/-- the (−β)-expansion digits d_{−β,k+1}(x) = ⌊β T^k x⌋ ∈ {0,1} (for 1 < β < 2), true = 1 -/
noncomputable def itin (β x : ℝ) : Sq := fun k => decide (⌊β * (T β)^[k] x⌋ = 1)

/-- purely periodic with odd minimal period -/
def OddPer (a : Sq) : Prop :=
  ∃ p, Odd p ∧ (∀ k, a (k+p) = a k) ∧ ∀ p', 0 < p' → p' < p → ¬ ∀ k, a (k+p') = a k

/-- π ∈ A(T_{−β}): some x ∈ (0,1] has orbit x, Tx, …, T^{n−1}x ordered as π -/
def Allowed (n : ℕ) (β : ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ x, 0 < x ∧ x ≤ 1 ∧ ∀ i j : Fin n, (π i < π j ↔ (T β)^[i] x < (T β)^[j] x)

/-- B⁻(π) = inf {β > 1 : π ∈ A(T_{−β})} -/
noncomputable def Bminus (n : ℕ) (π : Equiv.Perm (Fin n)) : ℝ :=
  sInf {β : ℝ | 1 < β ∧ Allowed n β π}

/-- c_n = #{π ∈ S_n : B⁻(π) = 1} -/
noncomputable def cn (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => Bminus n π = 1)).card

section basic
variable {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
include hβ1 hβ2

lemma T_lo {x : ℝ} (h0 : 0 < x) (h1 : β * x < 1) : T β x = 1 - β * x := by
  have : ⌊β * x⌋ = 0 := Int.floor_eq_iff.2 ⟨by simp; positivity, by simpa using h1⟩
  simp [T, this]

lemma T_hi {x : ℝ} (h1 : 1 ≤ β * x) (hx : x ≤ 1) : T β x = 2 - β * x := by
  have : ⌊β * x⌋ = 1 := Int.floor_eq_iff.2 ⟨by simpa using h1, by push_cast; nlinarith⟩
  simp [T, this]; ring

lemma T_mem {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : 0 < T β x ∧ T β x ≤ 1 := by
  rcases lt_or_ge (β * x) 1 with h | h
  · rw [T_lo hβ1 hβ2 h0 h]; constructor <;> nlinarith
  · rw [T_hi hβ1 hβ2 h h1]; constructor <;> nlinarith

lemma orbit_mem {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (k : ℕ) :
    0 < (T β)^[k] x ∧ (T β)^[k] x ≤ 1 := by
  induction k with
  | zero => exact ⟨h0, h1⟩
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_mem hβ1 hβ2 ih.1 ih.2

lemma digit_iff {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : ⌊β * x⌋ = 1 ↔ 1 ≤ β * x := by
  constructor
  · intro h; have := Int.floor_le (β * x); rw [h] at this; simpa using this
  · intro h; exact Int.floor_eq_iff.2 ⟨by simpa using h, by push_cast; nlinarith⟩

lemma itin_iff {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (k : ℕ) :
    itin β x k = true ↔ 1 ≤ β * (T β)^[k] x := by
  have := orbit_mem hβ1 hβ2 h0 h1 k
  simp only [itin, decide_eq_true_eq]; exact digit_iff hβ1 hβ2 this.1 this.2

end basic

lemma itin_iter (β x : ℝ) (i : ℕ) : itin β ((T β)^[i] x) = sh i (itin β x) := by
  funext k; simp [itin, ← Function.iterate_add_apply]

lemma itin_eta (β x : ℝ) : itin β x = cons (itin β x 0) (itin β (T β x)) := by
  conv_lhs => rw [eta (itin β x)]
  have := itin_iter β x 1
  simp only [Function.iterate_one] at this
  rw [this]

/-- the coding is order preserving (alternating order) -/
lemma itin_order {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    ∀ k (x y : ℝ), 0 < x → x ≤ 1 → 0 < y → y ≤ 1 → ALtAt k (itin β x) (itin β y) → x < y := by
  intro k
  induction k with
  | zero =>
    intro x y hx0 hx1 hy0 hy1 h
    obtain ⟨-, h2, h3⟩ := h
    have hx : itin β x 0 = false := by simpa using h3
    have hy : itin β y 0 = true := by cases hy : itin β y 0 <;> simp_all
    have a := (itin_iff hβ1 hβ2 hx0 hx1 0).not.1 (by simp [hx])
    have b := (itin_iff hβ1 hβ2 hy0 hy1 0).1 hy
    simp at a b
    nlinarith
  | succ k ih =>
    intro x y hx0 hx1 hy0 hy1 h
    have h0 : itin β x 0 = itin β y 0 := h.1 0 (by omega)
    rw [itin_eta β x, itin_eta β y, h0, altAt_cons] at h
    have hT := ih _ _ (T_mem hβ1 hβ2 hy0 hy1).1 (T_mem hβ1 hβ2 hy0 hy1).2
      (T_mem hβ1 hβ2 hx0 hx1).1 (T_mem hβ1 hβ2 hx0 hx1).2 h
    have ex := itin_iff hβ1 hβ2 hx0 hx1 0
    have ey := itin_iff hβ1 hβ2 hy0 hy1 0
    simp only [Function.iterate_zero, id] at ex ey
    by_cases hd : itin β y 0 = true
    · have hx' := ex.1 (h0 ▸ hd); have hy' := ey.1 hd
      rw [T_hi hβ1 hβ2 hx' hx1, T_hi hβ1 hβ2 hy' hy1] at hT; nlinarith
    · have hx' : β * x < 1 := by
        by_contra hc; push Not at hc; exact hd (h0 ▸ ex.2 hc)
      have hy' : β * y < 1 := by
        by_contra hc; push Not at hc; exact hd (ey.2 hc)
      rw [T_lo hβ1 hβ2 hx0 hx', T_lo hβ1 hβ2 hy0 hy'] at hT; nlinarith

/-- Step 3: a pattern determines the digits, up to the words ∗1^{n−2} -/
lemma lemmaA {β : ℝ} (hβ1 : 1 < β) (hβφ : β * β < β + 1) {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) {n : ℕ}
    (hpat : ∀ i j, i < n → j < n → ((T β)^[i] x < (T β)^[j] x ↔ (T β)^[i] y < (T β)^[j] y))
    {p : ℕ} (hp : p + 2 ≤ n) (hxp : itin β x p = true) (hyp : itin β y p = false) :
    ∀ i, 1 ≤ i → i + 2 ≤ n → itin β x i = true := by
  have hβ2 : β < 2 := by nlinarith
  set xs := fun k => (T β)^[k] x with hxs
  set ys := fun k => (T β)^[k] y with hys
  have mx := orbit_mem hβ1 hβ2 hx0 hx1
  have my := orbit_mem hβ1 hβ2 hy0 hy1
  have ix := itin_iff hβ1 hβ2 hx0 hx1
  have iy := itin_iff hβ1 hβ2 hy0 hy1
  have sx : ∀ k, (T β)^[k+1] x = T β ((T β)^[k] x) := fun k => Function.iterate_succ_apply' _ _ _
  have sy : ∀ k, (T β)^[k+1] y = T β ((T β)^[k] y) := fun k => Function.iterate_succ_apply' _ _ _
  have hxp' := (ix p).1 hxp
  have hyp' : β * (T β)^[p] y < 1 := by
    by_contra hc; push Not at hc; rw [(iy p).2 hc] at hyp; exact Bool.noConfusion hyp
  have small : ∀ a, a + 2 ≤ n → itin β x a = false → β * (T β)^[a] x < β - 1 := by
    intro a ha hxa
    have hxa' : β * (T β)^[a] x < 1 := by
      by_contra hc; push Not at hc; rw [(ix a).2 hc] at hxa; exact Bool.noConfusion hxa
    have h1 : (T β)^[a] x < (T β)^[p] x := by nlinarith
    have h2 := (hpat a p (by omega) (by omega)).1 h1
    have h3 : β * (T β)^[a] y < 1 := by nlinarith
    have h4 : (T β)^[p+1] y < (T β)^[a+1] y := by
      rw [sy, sy, T_lo hβ1 hβ2 (my p).1 hyp', T_lo hβ1 hβ2 (my a).1 h3]; nlinarith
    have h5 := (hpat (p+1) (a+1) (by omega) (by omega)).2 h4
    rw [sx, sx, T_hi hβ1 hβ2 hxp' (mx p).2, T_lo hβ1 hβ2 (mx a).1 hxa'] at h5
    nlinarith [(mx p).2]
  intro i hi1 hi2
  by_contra hc
  have hc' : itin β x i = false := by simpa using hc
  have hs := small i hi2 hc'
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hge : 2 - β ≤ (T β)^[i'+1] x := by
    rw [sx]
    by_cases hd : itin β x i' = true
    · rw [T_hi hβ1 hβ2 ((ix i').1 hd) (mx i').2]; nlinarith [(mx i').2]
    · have := small i' (by omega) (by simpa using hd)
      rw [T_lo hβ1 hβ2 (mx i').1 (by linarith)]; nlinarith
  nlinarith

/-! ### Ranks -/

lemma exists_rank {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α)
    (hf : Function.Injective f) : ∃ π : Equiv.Perm (Fin n), ∀ i j, π i < π j ↔ f i < f j := by
  let r : Fin n → ℕ := fun i => (Finset.univ.filter (fun j => f j < f i)).card
  have hr_lt : ∀ i, r i < n := by
    intro i
    have : (Finset.univ.filter (fun j => f j < f i)) ⊆ Finset.univ.erase i := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl; exact lt_irrefl _ hj
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    have : 0 < n := Fin.pos i
    simp only [r]; omega
  have hmono : ∀ i j, f i < f j → r i < r j := by
    intro i j h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, by simp [h], by simp⟩
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.trans h
  have hiff : ∀ i j, r i < r j ↔ f i < f j := by
    intro i j
    refine ⟨fun h => ?_, hmono i j⟩
    rcases lt_trichotomy (f i) (f j) with h' | h' | h'
    · exact h'
    · rw [hf h'] at h; exact absurd h (lt_irrefl _)
    · exact absurd (hmono j i h') (by omega)
  let g : Fin n → Fin n := fun i => ⟨r i, hr_lt i⟩
  have ginj : Function.Injective g := by
    intro i j h
    simp only [g, Fin.mk.injEq] at h
    by_contra hne
    rcases lt_or_gt_of_ne (hf.ne hne) with h' | h'
    · have := hmono i j h'; omega
    · have := hmono j i h'; omega
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 ginj), fun i j => ?_⟩
  simp only [Equiv.ofBijective_apply, g, Fin.mk_lt_mk]
  exact hiff i j

end NB
