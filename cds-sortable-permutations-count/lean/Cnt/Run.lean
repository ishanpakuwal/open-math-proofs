import Cnt.Asm2

/-! Sets with one exit are runs `{e, Z⁻¹ e, …, Z^{-(a-1)} e}`. -/

open Equiv Finset Function

namespace Cnt

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The run of length `a` ending at `e`. -/
def run (Z : Perm α) (e : α) (a : ℕ) : Finset α := (range a).image fun i => (Z⁻¹ ^ i) e

/-- `e` is not fixed by `Z^t` for `1 ≤ t ≤ a`. -/
def Per (Z : Perm α) (e : α) (a : ℕ) : Prop := ∀ t, 1 ≤ t → t ≤ a → (Z ^ t) e ≠ e

variable {Z : Perm α} {e : α} {a : ℕ}

lemma inv_pow_sub {i j : ℕ} (hij : i ≤ j) (x : α) : (Z ^ i) ((Z⁻¹ ^ j) x) = (Z⁻¹ ^ (j - i)) x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left, pow_add, Perm.mul_apply, ← Perm.mul_apply (Z ^ i), inv_pow,
    mul_inv_cancel, Perm.one_apply]

lemma run_inj_lt (hp : Per Z e a) {i j : ℕ} (hj : j < a) (hlt : i < j)
    (h : (Z⁻¹ ^ i) e = (Z⁻¹ ^ j) e) : False := by
  have h1 := congrArg (Z ^ i) h
  rw [inv_pow_sub le_rfl, inv_pow_sub hlt.le, Nat.sub_self, pow_zero, Perm.one_apply] at h1
  have h2 : (Z ^ (j - i)) e = e := by
    conv_lhs => rw [h1]
    rw [inv_pow_sub le_rfl, Nat.sub_self, pow_zero, Perm.one_apply]
  exact hp (j - i) (by omega) (by omega) h2

lemma run_inj (hp : Per Z e a) {i j : ℕ} (hi : i < a) (hj : j < a)
    (h : (Z⁻¹ ^ i) e = (Z⁻¹ ^ j) e) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact run_inj_lt hp hj hlt h
  · exact run_inj_lt hp hi hlt h.symm

lemma card_run (hp : Per Z e a) : (run Z e a).card = a := by
  unfold run
  rw [card_image_of_injOn (fun i hi j hj h => run_inj hp (by simpa using hi) (by simpa using hj) h)]
  simp

lemma mem_run {v : α} : v ∈ run Z e a ↔ ∃ i < a, (Z⁻¹ ^ i) e = v := by simp [run]

lemma exits_run (hp : Per Z e a) (ha : 1 ≤ a) : exits Z (run Z e a) = {e} := by
  ext v
  simp only [exits, mem_filter, mem_singleton, mem_run]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hout⟩
    by_contra hne
    have hi0 : i ≠ 0 := by rintro rfl; exact hne (by simp)
    apply hout
    refine ⟨i - 1, by omega, ?_⟩
    rw [← inv_pow_sub (Z := Z) (i := 1) (by omega), pow_one]
  · rintro rfl
    refine ⟨⟨0, ha, by simp⟩, ?_⟩
    rintro ⟨i, hi, h⟩
    apply hp (i + 1) (by omega) (by omega)
    rw [pow_succ, Perm.mul_apply, ← h, inv_pow_sub le_rfl, Nat.sub_self, pow_zero]; rfl

/-- Uniqueness: a set with the single exit `e` and no closed orbit is a run ending at `e`. -/
lemma eq_run {A : Finset α} (he : exits Z A = {e})
    (hH : ∀ x ∈ A, ∃ k, (Z ^ k) x ∉ A) : A = run Z e A.card ∧ Per Z e A.card := by
  classical
  have heA : e ∈ A := by
    have : e ∈ exits Z A := by rw [he]; simp
    exact (mem_filter.1 this).1
  set P : ℕ → α := fun i => (Z⁻¹ ^ i) e with hP
  -- every point of `A` walks forward to `e` inside `A`
  have walk : ∀ x ∈ A, ∃ k, (Z ^ k) x = e ∧ ∀ j ≤ k, (Z ^ j) x ∈ A := by
    intro x hx
    have hex := hH x hx
    let k0 := Nat.find hex
    have hk0 : (Z ^ k0) x ∉ A := Nat.find_spec hex
    have hmin : ∀ j < k0, (Z ^ j) x ∈ A := fun j hj => by
      have := Nat.find_min hex hj; simpa using this
    have hk1 : 1 ≤ k0 := by
      by_contra h; have : k0 = 0 := by omega
      rw [this] at hk0; exact hk0 (by simpa using hx)
    refine ⟨k0 - 1, ?_, fun j hj => hmin j (by omega)⟩
    have hy : (Z ^ (k0 - 1)) x ∈ exits Z A := by
      refine mem_filter.2 ⟨hmin _ (by omega), ?_⟩
      rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hk1]; exact hk0
    rw [he] at hy; simpa using hy
  have Pk : ∀ x k, (Z ^ k) x = e → x = P k := by
    intro x k h; simp only [hP, ← h, inv_pow]; simp
  have Padd : ∀ i p, P p = e → P (i + p) = P i := by
    intro i p h; simp only [hP] at h ⊢; rw [pow_add, Perm.mul_apply, h]
  have Pmod : ∀ p, P p = e → ∀ t, P t = P (t % p) := by
    intro p h t
    conv_lhs => rw [← Nat.mod_add_div t p]
    induction t / p with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, Padd _ _ h, ih]
  have PZ : ∀ p, P p = e ↔ (Z ^ p) e = e := by
    intro p; constructor
    · intro h; conv_lhs => rw [← h]
      simp only [hP]; rw [inv_pow_sub le_rfl, Nat.sub_self, pow_zero]; rfl
    · intro h; exact (Pk e p h).symm
  have hLex : ∃ i, P i ∉ A := by
    by_contra hall; push_neg at hall
    obtain ⟨k, hk⟩ := hH e heA
    have hord := orderOf_pos Z
    have h1 : Z ^ k * Z ^ ((orderOf Z - 1) * k) = 1 := by
      rw [← pow_add, show k + (orderOf Z - 1) * k = orderOf Z * k by
        rw [Nat.sub_mul, one_mul]; have : k ≤ orderOf Z * k := Nat.le_mul_of_pos_left k hord
        omega, pow_mul, pow_orderOf_eq_one, one_pow]
    have h2 : Z ^ k = Z⁻¹ ^ ((orderOf Z - 1) * k) := by
      rw [inv_pow]; exact eq_inv_of_mul_eq_one_left h1
    apply hk; rw [h2]; exact hall _
  set L := Nat.find hLex with hL
  have hPL : P L ∉ A := Nat.find_spec hLex
  have hPlt : ∀ i < L, P i ∈ A := fun i hi => by
    have := Nat.find_min hLex hi; simpa using this
  have noper : ∀ p, 1 ≤ p → p ≤ L → P p ≠ e := by
    intro p hp1 hpL hpe
    apply hPL; rw [Pmod p hpe L]; exact hPlt _ (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hpL)
  have hper : Per Z e L := fun t h1 h2 h => noper t h1 h2 ((PZ t).2 h)
  have hArun : A = run Z e L := by
    ext x; rw [mem_run]
    constructor
    · intro hx
      obtain ⟨k, hk, hkA⟩ := walk x hx
      refine ⟨k, ?_, (Pk x k hk).symm⟩
      by_contra hkL; push_neg at hkL
      apply hPL
      have : P L = (Z ^ (k - L)) x := by
        rw [Pk x k hk]; simp only [hP]; rw [inv_pow_sub (Z := Z) (show k - L ≤ k by omega)]
        congr 2; omega
      rw [this]; exact hkA _ (by omega)
    · rintro ⟨i, hi, rfl⟩; exact hPlt i hi
  have hcard : A.card = L := by rw [hArun, card_run hper]
  rw [hcard]; exact ⟨hArun, hper⟩

/-- First return on a run of length `a ≥ 2` is an `a`-cycle. -/
lemma sign_fr_run (hp : Per Z e a) (ha : 2 ≤ a) :
    (Perm.sign (fr Z (run Z e a)) : ℤ) = -(-1) ^ a := by
  set R := run Z e a with hR
  set f := fr Z R
  have hex := exits_run hp (by omega : 1 ≤ a)
  have Pm : ∀ i < a, (Z⁻¹ ^ i) e ∈ R := fun i hi => mem_run.2 ⟨i, hi, rfl⟩
  have stepP : ∀ i, 1 ≤ i → i < a → f ((Z⁻¹ ^ i) e) = (Z⁻¹ ^ (i - 1)) e := by
    intro i h1 h2
    have hZ : Z ((Z⁻¹ ^ i) e) = (Z⁻¹ ^ (i - 1)) e := by
      have := inv_pow_sub (Z := Z) (i := 1) (j := i) (by omega) e; simpa using this
    rw [show f = fr Z R from rfl, fr_apply, K_one (Pm i h2) (by rw [hZ]; exact Pm _ (by omega)), hZ]
  have stepE : f e = (Z⁻¹ ^ (a - 1)) e := by
    have heR : e ∈ R := by simpa using Pm 0 (by omega)
    have hZe : Z e ∉ R := by
      intro h; have : e ∈ exits Z R := by rw [hex]; simp
      exact (mem_filter.1 this).2 h
    obtain ⟨b, hb, hfb⟩ := frf_prev heR (K_ge_two heR hZe)
    have hfR : f e ∈ R := frf_mem heR
    rw [show f e = frf Z R e from rfl, hfb] at hfR ⊢
    obtain ⟨i, hi, hiv⟩ := mem_run.1 hfR
    have hb' : b = (Z⁻¹ ^ (i + 1)) e := by
      rw [pow_succ', Perm.mul_apply, hiv]; simp
    have : a ≤ i + 1 := by
      by_contra h; exact hb (hb' ▸ Pm _ (by omega))
    have hi' : i = a - 1 := by omega
    rw [← hiv, hi']
  have hinj := fun i j hi hj h => run_inj (Z := Z) (e := e) (a := a) hp (i := i) (j := j) hi hj h
  have hsupp : f.support = R := by
    ext v; rw [Perm.mem_support]
    constructor
    · intro h; by_contra hv; exact h (fr_fix hv)
    · intro hv
      obtain ⟨i, hi, rfl⟩ := mem_run.1 hv
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [pow_zero, Perm.one_apply, stepE]; intro h
        have := hinj (a - 1) 0 (by omega) (by omega) (by simpa using h); omega
      · rw [stepP i hi0 hi]; intro h
        have := hinj (i - 1) i (by omega) hi h; omega
  have back : ∀ i < a, ∀ j ≤ i, (f ^ j) ((Z⁻¹ ^ i) e) = (Z⁻¹ ^ (i - j)) e := by
    intro i hi j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply, ih (by omega), stepP _ (by omega) (by omega),
        show i - j - 1 = i - (j + 1) by omega]
  have hcyc : f.IsCycle := by
    refine ⟨e, ?_, ?_⟩
    · rw [stepE]; intro h
      have := hinj (a - 1) 0 (by omega) (by omega) (by simpa using h); omega
    · intro y hy
      have hyR : y ∈ R := by rw [← hsupp]; exact Perm.mem_support.2 hy
      obtain ⟨i, hi, rfl⟩ := mem_run.1 hyR
      have := back i hi i le_rfl
      rw [Nat.sub_self, pow_zero, Perm.one_apply] at this
      exact ((sc_iff _ _ _).2 ⟨i, this⟩).symm
  rw [hcyc.sign, hsupp, card_run hp]; simp

end Cnt
