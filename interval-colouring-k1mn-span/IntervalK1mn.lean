import Mathlib

/-!
# Interval edge-colourings of `K(1,m,n)` (Grzesik–Khachatrian, Conjecture 2)
-/

open Finset

namespace IntervalK1mn

/-- A finite set of integers with no gaps. -/
def Intv (s : Finset ℕ) : Prop := ∀ x ∈ s, ∀ y ∈ s, ∀ k, x ≤ k → k ≤ y → k ∈ s

/-- An interval with `d ≥ 1` elements is `[L, L + d - 1]`, `L` its least element. -/
lemma intv_eq {s : Finset ℕ} (hs : Intv s) (hne : s.Nonempty) :
    s = Icc (s.min' hne) (s.min' hne + s.card - 1) := by
  set L := s.min' hne
  have hsub : s ⊆ Icc L (s.max' hne) := fun x hx => mem_Icc.2 ⟨s.min'_le x hx, s.le_max' x hx⟩
  have hsup : Icc L (s.max' hne) ⊆ s := fun k hk => by
    rw [mem_Icc] at hk; exact hs L (s.min'_mem hne) _ (s.max'_mem hne) k hk.1 hk.2
  have he : s = Icc L (s.max' hne) := Subset.antisymm hsub hsup
  set M := s.max' hne
  have hc : s.card = M + 1 - L := by
    have := congrArg Finset.card he; rw [Nat.card_Icc] at this; exact this
  have hle : L ≤ M := s.min'_le _ (s.max'_mem hne)
  rw [hc]; conv_lhs => rw [he]
  congr 1; omega

lemma intv_Icc (a b : ℕ) : Intv (Icc a b) := fun x hx y hy k h1 h2 => by
  rw [mem_Icc] at *; omega

variable {m n : ℕ}

/-- The data of an edge colouring of `K(1,m,n)`: `cw x` is the colour of the edge from the centre `w`
to `x ∈ A ⊕ B`, `cab i j` the colour of the edge `a_i b_j`. `IsIC m n t cw cab` says it is an interval
`t`-colouring. -/
structure IsIC (m n t : ℕ) (cw : Fin m ⊕ Fin n → ℕ) (cab : Fin m → Fin n → ℕ) : Prop where
  range_w : ∀ x, 1 ≤ cw x ∧ cw x ≤ t
  range_ab : ∀ i j, 1 ≤ cab i j ∧ cab i j ≤ t
  used : ∀ k, 1 ≤ k → k ≤ t → (∃ x, cw x = k) ∨ ∃ i j, cab i j = k
  inj_w : Function.Injective cw
  inj_a : ∀ i, Function.Injective (cab i)
  inj_b : ∀ j, Function.Injective fun i => cab i j
  ne_a : ∀ i j, cw (.inl i) ≠ cab i j
  ne_b : ∀ i j, cw (.inr j) ≠ cab i j
  int_w : Intv (univ.image cw)
  int_a : ∀ i, Intv (insert (cw (.inl i)) (univ.image (cab i)))
  int_b : ∀ j, Intv (insert (cw (.inr j)) (univ.image fun i => cab i j))

/-- spectra -/
def Sw (cw : Fin m ⊕ Fin n → ℕ) : Finset ℕ := univ.image cw
def Sa (cw : Fin m ⊕ Fin n → ℕ) (cab : Fin m → Fin n → ℕ) (i : Fin m) : Finset ℕ :=
  insert (cw (.inl i)) (univ.image (cab i))
def Sb (cw : Fin m ⊕ Fin n → ℕ) (cab : Fin m → Fin n → ℕ) (j : Fin n) : Finset ℕ :=
  insert (cw (.inr j)) (univ.image fun i => cab i j)

section
variable {t : ℕ} {cw : Fin m ⊕ Fin n → ℕ} {cab : Fin m → Fin n → ℕ} (h : IsIC m n t cw cab)
include h

lemma card_Sw : (Sw cw).card = m + n := by
  rw [Sw, card_image_of_injective _ h.inj_w]; simp
lemma card_Sa (i : Fin m) : (Sa cw cab i).card = n + 1 := by
  rw [Sa, card_insert_of_notMem, card_image_of_injective _ (h.inj_a i)]; · simp
  simp only [mem_image, mem_univ, true_and, not_exists]; exact fun j e => h.ne_a i j e.symm
lemma card_Sb (j : Fin n) : (Sb cw cab j).card = m + 1 := by
  rw [Sb, card_insert_of_notMem, card_image_of_injective _ (h.inj_b j)]; · simp
  simp only [mem_image, mem_univ, true_and, not_exists]; exact fun i e => h.ne_b i j e.symm

/-- **Double counting**: every edge colour is counted at both ends. -/
lemma double_count {M : Type*} [AddCommMonoid M] (φ : ℕ → M) :
    ∑ k ∈ Sw cw, φ k + ∑ i, ∑ k ∈ Sa cw cab i, φ k + ∑ j, ∑ k ∈ Sb cw cab j, φ k
      = 2 • (∑ x, φ (cw x) + ∑ i, ∑ j, φ (cab i j)) := by
  have e1 : ∑ k ∈ Sw cw, φ k = ∑ x, φ (cw x) := by
    rw [Sw, sum_image fun x _ y _ e => h.inj_w e]
  have e2 : ∀ i, ∑ k ∈ Sa cw cab i, φ k = φ (cw (.inl i)) + ∑ j, φ (cab i j) := by
    intro i; rw [Sa, sum_insert, sum_image fun x _ y _ e => h.inj_a i e]
    simp only [mem_image, mem_univ, true_and, not_exists]; exact fun j e => h.ne_a i j e.symm
  have e3 : ∀ j, ∑ k ∈ Sb cw cab j, φ k = φ (cw (.inr j)) + ∑ i, φ (cab i j) := by
    intro j; rw [Sb, sum_insert, sum_image fun x _ y _ e => h.inj_b j e]
    simp only [mem_image, mem_univ, true_and, not_exists]; exact fun i e => h.ne_b i j e.symm
  simp only [e1, e2, e3, sum_add_distrib, Fintype.sum_sum_type]
  rw [two_nsmul, Finset.sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin m)))]
  abel

end
end IntervalK1mn


open Finset

namespace IntervalK1mn
variable {m n t : ℕ} {cw : Fin m ⊕ Fin n → ℕ} {cab : Fin m → Fin n → ℕ}

lemma Sa_ne (i : Fin m) : (Sa cw cab i).Nonempty := insert_nonempty _ _
lemma Sb_ne (j : Fin n) : (Sb cw cab j).Nonempty := insert_nonempty _ _

/-- least colours at the vertices -/
noncomputable def al (cw : Fin m ⊕ Fin n → ℕ) (cab : Fin m → Fin n → ℕ) (i : Fin m) : ℕ := (Sa cw cab i).min' (Sa_ne i)
noncomputable def be (cw : Fin m ⊕ Fin n → ℕ) (cab : Fin m → Fin n → ℕ) (j : Fin n) : ℕ := (Sb cw cab j).min' (Sb_ne j)

section
variable (h : IsIC m n t cw cab)
include h

lemma Sa_eq (i : Fin m) : Sa cw cab i = Icc (al cw cab i) (al cw cab i + n) := by
  have := intv_eq (s := Sa cw cab i) (h.int_a i) (Sa_ne i)
  rw [card_Sa h] at this; simpa [al] using this
lemma Sb_eq (j : Fin n) : Sb cw cab j = Icc (be cw cab j) (be cw cab j + m) := by
  have := intv_eq (s := Sb cw cab j) (h.int_b j) (Sb_ne j)
  rw [card_Sb h] at this; simpa [be] using this
lemma Sw_eq (hne : (Sw cw).Nonempty) : Sw cw = Icc ((Sw cw).min' hne) ((Sw cw).min' hne + (m + n) - 1) := by
  have := intv_eq (s := Sw cw) h.int_w hne
  rw [card_Sw h] at this; simpa using this

lemma spec_range {k : ℕ} (hk : k ∈ Sw cw ∨ (∃ i, k ∈ Sa cw cab i) ∨ ∃ j, k ∈ Sb cw cab j) : 1 ≤ k ∧ k ≤ t := by
  rcases hk with hk | ⟨i, hk⟩ | ⟨j, hk⟩
  · obtain ⟨x, -, rfl⟩ := mem_image.1 hk; exact h.range_w x
  · rcases mem_insert.1 hk with rfl | hk
    · exact h.range_w _
    · obtain ⟨j, -, rfl⟩ := mem_image.1 hk; exact h.range_ab _ _
  · rcases mem_insert.1 hk with rfl | hk
    · exact h.range_w _
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hk; exact h.range_ab _ _

lemma al_bounds (i : Fin m) : 1 ≤ al cw cab i ∧ al cw cab i + n ≤ t := by
  have h1 := spec_range h (Or.inr (Or.inl ⟨i, (Sa_eq h i ▸ left_mem_Icc.2 (by omega) : al cw cab i ∈ Sa cw cab i)⟩))
  have h2 := spec_range h (Or.inr (Or.inl ⟨i, (Sa_eq h i ▸ right_mem_Icc.2 (by omega) : al cw cab i + n ∈ Sa cw cab i)⟩))
  omega
lemma be_bounds (j : Fin n) : 1 ≤ be cw cab j ∧ be cw cab j + m ≤ t := by
  have h1 := spec_range h (Or.inr (Or.inr ⟨j, (Sb_eq h j ▸ left_mem_Icc.2 (by omega) : be cw cab j ∈ Sb cw cab j)⟩))
  have h2 := spec_range h (Or.inr (Or.inr ⟨j, (Sb_eq h j ▸ right_mem_Icc.2 (by omega) : be cw cab j + m ∈ Sb cw cab j)⟩))
  omega

lemma cab_mem_a (i : Fin m) (j : Fin n) : cab i j ∈ Icc (al cw cab i) (al cw cab i + n) := by
  rw [← Sa_eq h]; exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
lemma cab_mem_b (i : Fin m) (j : Fin n) : cab i j ∈ Icc (be cw cab j) (be cw cab j + m) := by
  rw [← Sb_eq h]; exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
lemma cw_mem_a (i : Fin m) : cw (.inl i) ∈ Icc (al cw cab i) (al cw cab i + n) := by
  rw [← Sa_eq h]; exact mem_insert_self _ _
lemma cw_mem_b (j : Fin n) : cw (.inr j) ∈ Icc (be cw cab j) (be cw cab j + m) := by
  rw [← Sb_eq h]; exact mem_insert_self _ _

end

/-! ### Counting residues in intervals -/

lemma block_count (d b r : ℕ) (hd : 0 < d) (hr : r < d) :
    ((Ico b (b + d)).filter fun k => (k + 1) % d = r).card = 1 := by
  have hinj : Set.InjOn (fun k : ℕ => (k + 1) % d) (Ico b (b + d)) := by
    intro x hx y hy hxy
    simp only [coe_Ico, Set.mem_Ico] at hx hy
    have := Nat.ModEq.symm hxy
    have h2 : (x + 1) ≡ (y + 1) [MOD d] := hxy
    rcases le_total x y with hle | hle
    · have := (Nat.modEq_iff_dvd' (by omega)).1 h2
      have hlt : y + 1 - (x + 1) < d := by omega
      have := Nat.eq_zero_of_dvd_of_lt this hlt; omega
    · have := (Nat.modEq_iff_dvd' (by omega)).1 h2.symm
      have hlt : x + 1 - (y + 1) < d := by omega
      have := Nat.eq_zero_of_dvd_of_lt this hlt; omega
  have himg : (Ico b (b + d)).image (fun k : ℕ => (k + 1) % d) = range d := by
    apply eq_of_subset_of_card_le
    · intro x hx; obtain ⟨k, -, rfl⟩ := mem_image.1 hx; exact mem_range.2 (Nat.mod_lt _ hd)
    · rw [card_image_of_injOn hinj]; simp
  have : ((Ico b (b + d)).filter fun k => (k + 1) % d = r).image (fun k : ℕ => (k + 1) % d) = {r} := by
    ext x; simp only [mem_image, mem_filter, mem_singleton]
    constructor
    · rintro ⟨k, ⟨-, hk⟩, rfl⟩; exact hk
    · intro hx; subst hx
      have : x ∈ (Ico b (b + d)).image (fun k : ℕ => (k + 1) % d) := by rw [himg]; exact mem_range.2 hr
      obtain ⟨k, hk, e⟩ := mem_image.1 this; exact ⟨k, ⟨hk, e⟩, e⟩
  rw [← card_image_of_injOn (hinj.mono (by intro x hx; exact (mem_filter.1 hx).1)), this, card_singleton]

lemma blocks_count (d b r q : ℕ) (hd : 0 < d) (hr : r < d) :
    ((Ico b (b + d * q)).filter fun k => (k + 1) % d = r).card = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show b + d * (q + 1) = (b + d * q) + d by ring, ← Ico_union_Ico_eq_Ico (a := b) (b := b + d * q) (c := b + d * q + d) (by omega) (by omega),
      filter_union, card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
      ih, block_count d _ r hd hr]

end IntervalK1mn


open Finset

namespace IntervalK1mn
variable {m n t : ℕ} {cw : Fin m ⊕ Fin n → ℕ} {cab : Fin m → Fin n → ℕ}

lemma count_Icc (d a ℓ r : ℕ) (hd : 0 < d) (hr : r < d) (hdl : d ∣ ℓ + 1) :
    ((Icc a (a + ℓ)).filter fun k => (k + 1) % d = r).card = (ℓ + 1) / d := by
  obtain ⟨q, hq⟩ := hdl
  rw [show Icc a (a + ℓ) = Ico a (a + d * q) by ext x; simp; omega, blocks_count d a r q hd hr, hq,
    Nat.mul_div_cancel_left _ hd]

/-- **Grzesik–Khachatrian, Theorem 7**: if `gcd(m+1, n+1) > 1` there is no interval colouring. -/
theorem no_colouring (hmn : 1 ≤ m + n) (h : IsIC m n t cw cab) (hd : 1 < Nat.gcd (m + 1) (n + 1)) : False := by
  set d := Nat.gcd (m + 1) (n + 1)
  have hd0 : 0 < d := by omega
  have hne : (Sw cw).Nonempty := by
    rw [← card_pos, card_Sw h]; omega
  set L := (Sw cw).min' hne
  set P : ℕ → Prop := fun k => (k + 1) % d = L % d
  have hLd : L % d < d := Nat.mod_lt _ hd0
  obtain ⟨p, hp⟩ := Nat.gcd_dvd_left (m + 1) (n + 1)
  obtain ⟨r, hr⟩ := Nat.gcd_dvd_right (m + 1) (n + 1)
  rw [← show d = Nat.gcd (m + 1) (n + 1) from rfl] at hp hr
  have dc := double_count h (fun k => if P k then 1 else 0)
  simp only [← card_filter] at dc
  -- the centre
  have cw' : ((Sw cw).filter P).card = p + r - 1 := by
    rw [Sw_eq h hne]
    change ((Icc L (L + (m + n) - 1)).filter P).card = p + r - 1
    have e1 : Icc L (L + (m + n) - 1) ∪ Icc (L + (m + n)) (L + (m + n) + 1) = Ico L (L + d * (p + r)) := by
      have : d * (p + r) = m + n + 2 := by rw [mul_add]; omega
      ext x; simp only [mem_union, mem_Icc, mem_Ico]; omega
    have e2 := congrArg (fun s => (s.filter P).card) e1
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter (by
      rw [disjoint_left]; intro x h1 h2; simp only [mem_Icc] at h1 h2; omega)),
      blocks_count d L _ _ hd0 hLd] at e2
    have e3 : ((Icc (L + (m + n)) (L + (m + n) + 1)).filter P).card = 1 := by
      rw [card_eq_one]; refine ⟨L + (m + n) + 1, ?_⟩
      ext x; simp only [mem_filter, mem_Icc, mem_singleton, P]
      have key : L + (m + n) + 1 + 1 = L + d * (p + r) := by rw [mul_add]; omega
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_contra hx
        have hx' : x = L + (m + n) := by omega
        subst hx'
        have : (L + (m + n) + 1 + 1) % d = (L % d) := by rw [key]; simp [Nat.add_mul_mod_self_left]
        have h4 : (L + (m + n) + 1) ≡ (L + (m + n) + 1 + 1) [MOD d] := by
          rw [Nat.ModEq, this, h3]
        have h5 := (Nat.modEq_iff_dvd' (by omega)).1 h4
        rw [show L + (m + n) + 1 + 1 - (L + (m + n) + 1) = 1 by omega, Nat.dvd_one] at h5
        omega
      · rintro rfl; refine ⟨⟨by omega, le_refl _⟩, ?_⟩
        rw [key]; simp [Nat.add_mul_mod_self_left]
    omega
  have ca : ∀ i, ((Sa cw cab i).filter P).card = r := by
    intro i; rw [Sa_eq h, count_Icc d _ n _ hd0 hLd ⟨r, hr⟩, hr, Nat.mul_div_cancel_left _ hd0]
  have cb : ∀ j, ((Sb cw cab j).filter P).card = p := by
    intro j; rw [Sb_eq h, count_Icc d _ m _ hd0 hLd ⟨p, hp⟩, hp, Nat.mul_div_cancel_left _ hd0]
  simp only [cw', ca, cb, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at dc
  have hpr : 1 ≤ p + r := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0; omega
    · omega
  have : (p + r - 1) + m * r + n * p + 1 = 2 * (d * p * r) := by
    zify [hpr] at *
    have hm : (m : ℤ) = d * p - 1 := by linarith
    have hn : (n : ℤ) = d * r - 1 := by linarith
    rw [hm, hn]; ring
  omega

end IntervalK1mn


open Finset

namespace IntervalK1mn

/-! ### Grzesik–Khachatrian, Theorem 6: an interval `(m+n)`-colouring when `gcd(m+1, n+1) = 1`

We colour `a_i b_j` with `i + j + 1` and choose, for each edge at the centre, the colour below or
above the spectrum of its other end. The choice is explicit: with `N = m + n + 2` and
`κ x = x (n+1)⁻¹ mod N`, the edge `w a_i` gets `i + n + 1` iff `κ i < κ m`, and `w b_j` gets `j`
iff `2 ≤ κ j ≤ κ m + 1`. -/

section Construction
variable (m n : ℕ)

lemma cop_N (hc : Nat.Coprime (m + 1) (n + 1)) : Nat.Coprime (n + 1) (m + n + 2) := by
  rw [show m + n + 2 = (n + 1) + (m + 1) by omega, Nat.coprime_self_add_right]; exact hc.symm

/-- `κ x = x (n+1)⁻¹ mod N`, `N = m + n + 2` -/
def κ (x : ℕ) : ℕ := ((x : ZMod (m + n + 2)) * ((n + 1 : ℕ) : ZMod (m + n + 2))⁻¹).val

variable {m n} (hc : Nat.Coprime (m + 1) (n + 1))
include hc

lemma gi : ((n + 1 : ℕ) : ZMod (m + n + 2))⁻¹ * ((n + 1 : ℕ) : ZMod (m + n + 2)) = 1 := by
  rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one _ (cop_N m n hc)

omit hc in
lemma κ_lt (x : ℕ) : κ m n x < m + n + 2 := ZMod.val_lt _

lemma κ_inj {x y : ℕ} (hx : x < m + n + 2) (hy : y < m + n + 2) (h : κ m n x = κ m n y) : x = y := by
  unfold κ at h
  have h1 := ZMod.val_injective _ h
  have h2 : (x : ZMod (m + n + 2)) = y := by
    calc (x : ZMod (m + n + 2)) = x * (((n + 1 : ℕ) : ZMod (m + n + 2))⁻¹ * ((n + 1 : ℕ) : ZMod (m + n + 2))) := by
          rw [gi hc, mul_one]
      _ = (x * ((n + 1 : ℕ) : ZMod (m + n + 2))⁻¹) * ((n + 1 : ℕ) : ZMod (m + n + 2)) := by ring
      _ = (y * ((n + 1 : ℕ) : ZMod (m + n + 2))⁻¹) * ((n + 1 : ℕ) : ZMod (m + n + 2)) := by rw [h1]
      _ = y * (((n + 1 : ℕ) : ZMod (m + n + 2))⁻¹ * ((n + 1 : ℕ) : ZMod (m + n + 2))) := by ring
      _ = y := by rw [gi hc, mul_one]
  have := congrArg ZMod.val h2
  rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at this

omit hc in
lemma κ_zero : κ m n 0 = 0 := by simp [κ]

omit hc in
lemma κ_N : κ m n (m + n + 2) = 0 := by simp [κ]

omit hc in
lemma κ_add (x y : ℕ) : κ m n (x + y) = (κ m n x + κ m n y) % (m + n + 2) := by
  unfold κ; rw [Nat.cast_add, add_mul, ZMod.val_add]

lemma κ_np1 : κ m n (n + 1) = 1 := by
  unfold κ; rw [mul_comm, gi hc, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]

/-- adding `n + 1` raises `κ` by one -/
lemma κ_up (x : ℕ) : κ m n (x + (n + 1)) = (κ m n x + 1) % (m + n + 2) := by
  rw [κ_add, κ_np1 hc]

/-- `(m+1) ≡ -(n+1)`, so adding `m + 1` lowers `κ` by one. -/
lemma κ_down (x : ℕ) : (κ m n (x + (m + 1)) + 1) % (m + n + 2) = κ m n x := by
  have e := κ_up hc (x + (m + 1))
  rw [show x + (m + 1) + (n + 1) = x + (m + n + 2) by omega, κ_add, κ_N, add_zero,
    Nat.mod_eq_of_lt (κ_lt x)] at e
  exact e.symm

lemma κ_mod (x : ℕ) : κ m n x % (m + n + 2) = κ m n x := Nat.mod_eq_of_lt (κ_lt x)

/-- `T = κ m` -/
def TT (m n : ℕ) := κ m n m

lemma T_pos (hm : 1 ≤ m) : 0 < TT m n := by
  unfold TT; by_contra h0
  have := κ_inj hc (x := m) (y := 0) (by omega) (by omega) (by rw [κ_zero]; omega); omega

lemma κ_last (hn : 1 ≤ n) : κ m n (m + n + 1) = TT m n + 1 ∧ TT m n + 2 < m + n + 2 ∧ κ m n n = TT m n + 2 := by
  have e1 : κ m n (m + n + 1) = (TT m n + 1) % (m + n + 2) := by
    rw [show m + n + 1 = m + (n + 1) by ring, κ_up hc]; rfl
  have e2 : κ m n n = (κ m n (m + n + 1) + 1) % (m + n + 2) := by
    have := κ_up hc (m + n + 1)
    rw [show m + n + 1 + (n + 1) = n + (m + n + 2) by omega, κ_add, κ_N, add_zero, κ_mod hc] at this
    exact this
  have hT : TT m n < m + n + 2 := κ_lt m
  have h1 : TT m n + 1 < m + n + 2 := by
    by_contra hh
    have : (TT m n + 1) % (m + n + 2) = 0 := by
      rw [show TT m n + 1 = m + n + 2 by omega, Nat.mod_self]
    rw [this, ← κ_zero (m := m) (n := n)] at e1
    have := κ_inj hc (by omega) (by omega) e1; omega
  rw [Nat.mod_eq_of_lt h1] at e1
  have h2 : TT m n + 2 < m + n + 2 := by
    by_contra hh
    have : (TT m n + 1 + 1) % (m + n + 2) = 0 := by
      rw [show TT m n + 1 + 1 = m + n + 2 by omega, Nat.mod_self]
    rw [e1, this, ← κ_zero (m := m) (n := n)] at e2
    have := κ_inj hc (by omega) (by omega) e2
    omega
  refine ⟨e1, h2, ?_⟩
  rw [e2, e1, Nat.mod_eq_of_lt (by omega)]

/-- colour of `w a_i` -/
def cu (m n : ℕ) (i : ℕ) : ℕ := if κ m n i < TT m n then i + n + 1 else i
/-- colour of `w b_j` -/
def cv (m n : ℕ) (j : ℕ) : ℕ := if 2 ≤ κ m n j ∧ κ m n j ≤ TT m n + 1 then j else j + m + 1

/-- colours at the centre -/
def cwc (m n : ℕ) : Fin m ⊕ Fin n → ℕ
  | .inl i => cu m n i
  | .inr j => cv m n j

lemma cu_range (hm : 1 ≤ m) (i : ℕ) (hi : i < m) : 1 ≤ cu m n i ∧ cu m n i ≤ m + n := by
  unfold cu; split_ifs with h
  · omega
  · have : i ≠ 0 := by rintro rfl; rw [κ_zero] at h; have := T_pos hc hm; omega
    omega

lemma cv_range (j : ℕ) (hj : j < n) : 1 ≤ cv m n j ∧ cv m n j ≤ m + n := by
  unfold cv; split_ifs with h
  · have : j ≠ 0 := by rintro rfl; rw [κ_zero] at h; omega
    omega
  · omega

lemma cwc_inj (hm : 1 ≤ m) (hn : 1 ≤ n) : Function.Injective (cwc m n) := by
  obtain ⟨hL1, hL2, hL3⟩ := κ_last hc hn
  have hT := T_pos hc hm
  -- `κ` of a high colour of `a_i`
  have up : ∀ i, κ m n i < TT m n → κ m n (i + n + 1) = κ m n i + 1 := by
    intro i hi; rw [show i + n + 1 = i + (n + 1) by ring, κ_up hc, Nat.mod_eq_of_lt (by omega)]
  have down : ∀ j, κ m n (j + m + 1) + 1 = κ m n j ∨ (κ m n j = 0 ∧ κ m n (j + m + 1) = m + n + 1) := by
    intro j
    have e := κ_down hc j
    rw [show j + (m + 1) = j + m + 1 by ring] at e
    have hl := κ_lt (m := m) (n := n) (j + m + 1)
    by_cases h : κ m n (j + m + 1) + 1 < m + n + 2
    · left; rw [Nat.mod_eq_of_lt h] at e; exact e
    · right; rw [show κ m n (j + m + 1) + 1 = m + n + 2 by omega, Nat.mod_self] at e
      exact ⟨e.symm, by omega⟩
  have nm : ∀ i : ℕ, i < m → κ m n i ≠ TT m n := fun i hi e => by
    have := κ_inj hc (by omega) (by omega) e; omega
  have nT1 : ∀ x : ℕ, x < m + n + 1 → κ m n x ≠ TT m n + 1 := fun x hx e => by
    have := κ_inj hc (by omega) (by omega) (e.trans hL1.symm); omega
  have nT2 : ∀ j : ℕ, j < n → κ m n j ≠ TT m n + 2 := fun j hj e => by
    have := κ_inj hc (by omega) (by omega) (e.trans hL3.symm); omega
  have n1 : ∀ j : ℕ, j < n → κ m n j ≠ 1 := fun j hj e => by
    have := κ_inj hc (by omega) (by omega) (e.trans (κ_np1 hc).symm); omega
  have hκ := fun x => κ_lt (m := m) (n := n) x
  rintro (⟨i, hi⟩ | ⟨j, hj⟩) (⟨i', hi'⟩ | ⟨j', hj'⟩) e <;> simp only [cwc, cu, cv] at e
  · -- a, a
    congr 1; apply Fin.ext; simp only
    split_ifs at e with h1 h2 h2
    · omega
    · have := up i h1
      have e2 : κ m n (i + n + 1) = κ m n i' := by rw [e]
      have := nm i' hi'; omega
    · have := up i' h2
      have e2 : κ m n i = κ m n (i' + n + 1) := by rw [e]
      have := nm i hi; omega
    · exact e
  · -- a, b
    exfalso
    split_ifs at e with h1 h2 h2
    · omega
    · rcases down j' with d | ⟨d1, d2⟩
      · have e1 := up i h1
        have e2 : κ m n (i + n + 1) = κ m n (j' + m + 1) := by rw [e]
        have := nT1 j' (by omega); have := n1 j' hj'; omega
      · have e1 := up i h1
        have e2 : κ m n (i + n + 1) = κ m n (j' + m + 1) := by rw [e]
        omega
    · subst e
      have := nm i hi; have := nT1 i (by omega); omega
    · omega
  · -- b, a
    exfalso
    split_ifs at e with h1 h2 h2
    · omega
    · subst e; have := nm j hi'; have := nT1 j (by omega); omega
    · rcases down j with d | ⟨d1, d2⟩
      · have e1 := up i' h2
        have e2 : κ m n (i' + n + 1) = κ m n (j + m + 1) := by rw [e]
        have := nT1 j (by omega); have := n1 j hj; omega
      · have e1 := up i' h2
        have e2 : κ m n (i' + n + 1) = κ m n (j + m + 1) := by rw [e]
        omega
    · omega
  · -- b, b
    congr 1; apply Fin.ext; simp only
    split_ifs at e with h1 h2 h2
    · exact e
    · exfalso
      have e2 : κ m n j = κ m n (j' + m + 1) := by rw [e]
      rcases down j' with d | ⟨d1, d2⟩
      · have := nT2 j' hj'; omega
      · omega
    · exfalso
      have e2 : κ m n (j + m + 1) = κ m n j' := by rw [e]
      rcases down j with d | ⟨d1, d2⟩
      · have := nT2 j hj; omega
      · omega
    · omega

omit hc in
lemma img_a (i : ℕ) : (univ.image fun j : Fin n => i + j + 1) = Icc (i + 1) (i + n) := by
  ext k; simp only [mem_image, mem_univ, true_and, mem_Icc]
  constructor
  · rintro ⟨j, rfl⟩; omega
  · intro hk; exact ⟨⟨k - i - 1, by omega⟩, by simp only; omega⟩

omit hc in
lemma img_b (j : ℕ) : (univ.image fun i : Fin m => i + j + 1) = Icc (j + 1) (j + m) := by
  ext k; simp only [mem_image, mem_univ, true_and, mem_Icc]
  constructor
  · rintro ⟨i, rfl⟩; omega
  · intro hk; exact ⟨⟨k - j - 1, by omega⟩, by simp only; omega⟩

omit hc in
lemma intv_insert_lo (a b : ℕ) (hab : a ≤ b + 1) : Intv (insert a (Icc (a + 1) b)) := by
  have : insert a (Icc (a + 1) b) = Icc a b ∨ b < a := by
    by_cases h : a ≤ b
    · left; ext k; simp only [mem_insert, mem_Icc]; omega
    · right; omega
  rcases this with e | e
  · rw [e]; exact intv_Icc _ _
  · intro x hx y hy k h1 h2
    simp only [mem_insert, mem_Icc] at hx hy ⊢; omega

omit hc in
lemma intv_insert_hi (a b : ℕ) (hab : a ≤ b) : Intv (insert (b + 1) (Icc a b)) := by
  have : insert (b + 1) (Icc a b) = Icc a (b + 1) := by
    ext k; simp only [mem_insert, mem_Icc]; omega
  rw [this]; exact intv_Icc _ _

/-- **Theorem 6** (Grzesik–Khachatrian): an interval `(m+n)`-colouring of `K(1,m,n)`. -/
theorem construction (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsIC m n (m + n) (cwc m n) (fun i j => (i : ℕ) + j + 1) := by
  have hcw : ∀ x, 1 ≤ cwc m n x ∧ cwc m n x ≤ m + n := by
    rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact cu_range hc hm i hi
    · exact cv_range hc j hj
  have himg : univ.image (cwc m n) = Icc 1 (m + n) := by
    apply eq_of_subset_of_card_le
    · intro k hk; simp only [mem_image, mem_univ, true_and] at hk
      obtain ⟨x, rfl⟩ := hk; simp only [mem_Icc]; exact hcw x
    · rw [card_image_of_injective _ (cwc_inj hc hm hn)]; simp
  refine ⟨hcw, fun i j => by omega, ?_, cwc_inj hc hm hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h1 h2; left
    have : k ∈ univ.image (cwc m n) := by rw [himg]; simp only [mem_Icc]; omega
    simpa using this
  · intro i j j' e; apply Fin.ext; simp only at e; omega
  · intro j i i' e; apply Fin.ext; simp only at e; omega
  · rintro ⟨i, hi⟩ ⟨j, hj⟩; simp only [cwc, cu]; split_ifs <;> omega
  · rintro ⟨i, hi⟩ ⟨j, hj⟩; simp only [cwc, cv]; split_ifs <;> omega
  · rw [himg]; exact intv_Icc _ _
  · rintro ⟨i, hi⟩
    simp only [cwc]
    rw [img_a]
    unfold cu; split_ifs
    · rw [show i + n + 1 = (i + n) + 1 by ring]; exact intv_insert_hi _ _ (by omega)
    · exact intv_insert_lo _ _ (by omega)
  · rintro ⟨j, hj⟩
    simp only [cwc]
    rw [img_b]
    unfold cv; split_ifs
    · exact intv_insert_lo _ _ (by omega)
    · rw [show j + m + 1 = (j + m) + 1 by ring]; exact intv_insert_hi _ _ (by omega)

end Construction
end IntervalK1mn


open Finset Polynomial

namespace IntervalK1mn

/-! ### Polynomial lemmas over `GF(2)` -/

/-- `[d] = 1 + X + ⋯ + X^(d-1)` -/
noncomputable abbrev G (d : ℕ) : (ZMod 2)[X] := ∑ i ∈ range d, X ^ i

lemma G_add (a b : ℕ) : G (a + b) = G a + X ^ a * G b := by
  simp only [G, sum_range_add, mul_sum, pow_add]

lemma G_cop_X (a : ℕ) (ha : 1 ≤ a) : IsCoprime (G a) X := by
  obtain ⟨c, rfl⟩ : ∃ c, a = 1 + c := ⟨a - 1, by omega⟩
  rw [G_add]; refine ⟨1, -G c, ?_⟩; simp [G]; ring

lemma G_coprime : ∀ s a b : ℕ, a + b ≤ s → 1 ≤ a → 1 ≤ b → Nat.Coprime a b → IsCoprime (G a) (G b) := by
  intro s; induction s with
  | zero => intro a b h ha; omega
  | succ s ih =>
    intro a b hs ha hb hab
    rcases lt_trichotomy a b with h | h | h
    · obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
      rw [G_add]
      have hc : Nat.Coprime a c := Nat.coprime_self_add_right.mp hab
      have h1 : IsCoprime (G a) (X ^ a * G c) :=
        ((G_cop_X a ha).pow_right).mul_right (ih a c (by omega) ha (by omega) hc)
      have h2 := h1.add_mul_left_right 1; rwa [mul_one, add_comm] at h2
    · subst h
      have : a = 1 := by
        have := Nat.Coprime.gcd_eq_one hab; rwa [Nat.gcd_self] at this
      subst this; simp only [G, range_one, sum_singleton, pow_zero]; exact isCoprime_one_left
    · obtain ⟨c, rfl⟩ : ∃ c, a = b + c := ⟨a - b, by omega⟩
      rw [G_add]
      have hc : Nat.Coprime c b := Nat.coprime_self_add_left.mp hab
      have h1 : IsCoprime (X ^ b * G c) (G b) :=
        ((G_cop_X b hb).pow_right.symm).mul_left (ih c b (by omega) (by omega) hb hc)
      have h2 := h1.add_mul_left_left 1; rwa [mul_one, add_comm] at h2

lemma G_natDegree (d : ℕ) : (G (d + 1)).natDegree = d := by
  have e : G (d + 1) * (X - 1) = X ^ (d + 1) - 1 := geom_sum_mul X (d + 1)
  have h0 : G (d + 1) ≠ 0 := by
    intro h; rw [h, zero_mul] at e
    have := congrArg (fun p => p.natDegree) e
    simp only [natDegree_zero] at this
    rw [show (1 : (ZMod 2)[X]) = C 1 by simp, natDegree_X_pow_sub_C] at this; omega
  have := congrArg natDegree e
  rw [natDegree_mul h0 (by simpa using X_sub_C_ne_zero (1 : ZMod 2)), show (1 : (ZMod 2)[X]) = C 1 by simp,
    natDegree_X_pow_sub_C, natDegree_X_sub_C] at this
  omega

lemma G_eval_one (d : ℕ) : (G d).eval 1 = d := by simp [G, eval_finsetSum]

lemma sum_Icc_X (a d : ℕ) : ∑ k ∈ Icc a (a + d), (X ^ k : (ZMod 2)[X]) = X ^ a * G (d + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, G, mul_sum,
    show a + d + 1 - a = d + 1 by omega]
  simp only [pow_add]

end IntervalK1mn


open Finset Polynomial

namespace IntervalK1mn
variable {m n t : ℕ} {cw : Fin m ⊕ Fin n → ℕ} {cab : Fin m → Fin n → ℕ}

/-! ### Reversal `c ↦ t + 1 - c` -/

lemma intv_rev {s : Finset ℕ} (hs : Intv s) (hb : ∀ x ∈ s, 1 ≤ x ∧ x ≤ t) :
    Intv (s.image fun x => t + 1 - x) := by
  intro x hx y hy k h1 h2
  obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
  obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
  have := hb x' hx'; have := hb y' hy'
  refine mem_image.2 ⟨t + 1 - k, hs y' hy' x' hx' _ (by omega) (by omega), by omega⟩

lemma IsIC.rev (h : IsIC m n t cw cab) :
    IsIC m n t (fun x => t + 1 - cw x) (fun i j => t + 1 - cab i j) := by
  have rw' := h.range_w; have rab := h.range_ab
  refine ⟨fun x => by have := rw' x; omega, fun i j => by have := rab i j; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h1 h2
    rcases h.used (t + 1 - k) (by omega) (by omega) with ⟨x, hx⟩ | ⟨i, j, hx⟩
    · left; exact ⟨x, by omega⟩
    · right; exact ⟨i, j, by omega⟩
  · intro x y e; have := rw' x; have := rw' y; exact h.inj_w (by simp only at e; omega)
  · intro i j j' e; have := rab i j; have := rab i j'; exact h.inj_a i (by simp only at e; omega)
  · intro j i i' e; have := rab i j; have := rab i' j
    exact h.inj_b j (show cab i j = cab i' j by beta_reduce at e; omega)
  · intro i j e; have := rab i j; have := rw' (.inl i); exact h.ne_a i j (by omega)
  · intro i j e; have := rab i j; have := rw' (.inr j); exact h.ne_b i j (by omega)
  · have := intv_rev h.int_w (t := t) (fun x hx => spec_range h (Or.inl hx))
    rwa [image_image] at this
  · intro i
    have := intv_rev (h.int_a i) (t := t) (fun x hx => spec_range h (Or.inr (Or.inl ⟨i, hx⟩)))
    rwa [image_insert, image_image] at this
  · intro j
    have := intv_rev (h.int_b j) (t := t) (fun x hx => spec_range h (Or.inr (Or.inr ⟨j, hx⟩)))
    rwa [image_insert, image_image] at this

lemma two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)

section
variable (h : IsIC m n t cw cab)
include h

lemma t_ge : m + n ≤ t := by
  have := card_le_card (s := Sw cw) (t := Icc 1 t) (fun x hx => by
    have := spec_range h (Or.inl hx); simp only [mem_Icc]; omega)
  rw [card_Sw h, Nat.card_Icc] at this; omega

lemma Sw_of_one (h1 : 1 ∈ Sw cw) : Sw cw = Icc 1 (m + n) := by
  have hne : (Sw cw).Nonempty := ⟨1, h1⟩
  have e := Sw_eq h hne
  have hmin : (Sw cw).min' hne = 1 := by
    apply le_antisymm (min'_le _ _ h1)
    exact (spec_range h (Or.inl (min'_mem _ hne))).1
  rw [hmin] at e; rw [e]; congr 1; omega

lemma Sw_of_t (ht : t = m + n) (hmn : 1 ≤ m + n) : Sw cw = Icc 1 (m + n) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    have := spec_range h (Or.inl hx); simp only [mem_Icc]; omega
  · rw [card_Sw h, Nat.card_Icc]; omega

lemma edge_low {i j} (e : cab i j = 1) : al cw cab i = 1 ∧ be cw cab j = 1 := by
  have := cab_mem_a h i j; have := cab_mem_b h i j
  have := al_bounds h i; have := be_bounds h j
  simp only [mem_Icc] at *; omega

lemma edge_high {i j} (e : cab i j = t) : al cw cab i + n = t ∧ be cw cab j + m = t := by
  have := cab_mem_a h i j; have := cab_mem_b h i j
  have := al_bounds h i; have := be_bounds h j
  simp only [mem_Icc] at *; omega

/-- Step 1a: when `t > m + n`, colour `1` or colour `t` is at the centre. -/
lemma one_or_top (ht : m + n < t) : 1 ∈ Sw cw ∨ t ∈ Sw cw := by
  by_contra hc; push_neg at hc
  have hw : ∀ x, cw x ≠ 1 ∧ cw x ≠ t := fun x =>
    ⟨fun e => hc.1 (e ▸ mem_image_of_mem _ (mem_univ x)), fun e => hc.2 (e ▸ mem_image_of_mem _ (mem_univ x))⟩
  obtain ⟨i1, j1, e1⟩ : ∃ i j, cab i j = 1 := by
    rcases h.used 1 le_rfl (by omega) with ⟨x, hx⟩ | hh
    · exact absurd hx (hw x).1
    · exact hh
  obtain ⟨i2, j2, e2⟩ : ∃ i j, cab i j = t := by
    rcases h.used t (by omega) le_rfl with ⟨x, hx⟩ | hh
    · exact absurd hx (hw x).2
    · exact hh
  have l1 := edge_low h e1; have l2 := edge_high h e2
  have c1 := cab_mem_a h i2 j1; have c2 := cab_mem_b h i2 j1
  simp only [mem_Icc] at c1 c2
  have hsub : Sw cw ⊆ Icc 2 (t - 1) := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := mem_image.1 hx
    have := h.range_w y; have := hw y; simp only [mem_Icc]; omega
  have := card_le_card hsub
  rw [card_Sw h, Nat.card_Icc] at this
  have := i1.pos
  omega

/-- Step 1b: with `S(w) = [1, m+n]`, `t ≤ m + n + 1`. -/
lemma t_le (hmn : 1 ≤ m + n) (hS : Sw cw = Icc 1 (m + n)) (ht : m + n < t) : t = m + n + 1 := by
  obtain ⟨x, -, hx⟩ := mem_image.1 (show 1 ∈ Sw cw by rw [hS]; simp; omega)
  obtain ⟨i2, j2, e2⟩ : ∃ i j, cab i j = t := by
    rcases h.used t (by omega) le_rfl with ⟨y, hy⟩ | hh
    · have : cw y ∈ Sw cw := mem_image_of_mem _ (mem_univ y)
      rw [hS, mem_Icc] at this; omega
    · exact hh
  have l2 := edge_high h e2
  rcases x with i | j
  · have := cw_mem_a h i; have := al_bounds h i
    have c1 := cab_mem_a h i j2; have c2 := cab_mem_b h i j2
    simp only [mem_Icc] at *; omega
  · have := cw_mem_b h j; have := be_bounds h j
    have c1 := cab_mem_a h i2 j; have c2 := cab_mem_b h i2 j
    simp only [mem_Icc] at *; omega

/-- Step 2: with `S(w) = [1, m+n]` and `t = m + n + 1`, exactly one `a` starts at `m + 1`. -/
lemma A1_card (hmn : 1 ≤ m + n) (hS : Sw cw = Icc 1 (m + n)) (ht : t = m + n + 1) :
    (univ.filter fun i => al cw cab i = m + 1).card = 1 := by
  have hwle : ∀ y, cw y ≤ m + n := fun y => by
    have : cw y ∈ Sw cw := mem_image_of_mem _ (mem_univ y)
    rw [hS, mem_Icc] at this; omega
  apply le_antisymm
  · rw [card_le_one]
    intro i hi i' hi'
    simp only [mem_filter, mem_univ, true_and] at hi hi'
    obtain ⟨x, -, hx⟩ := mem_image.1 (show 1 ∈ Sw cw by rw [hS]; simp; omega)
    rcases x with i0 | j
    · have := cw_mem_a h i0; have := al_bounds h i0; simp only [mem_Icc] at *
      -- each `a ∈ A₁` has its top colour on an edge to some `b`
      have top : ∀ i, al cw cab i = m + 1 → ∃ j, cab i j = t ∧ cab i0 j = n + 1 := by
        intro i hi
        have : t ∈ Sa cw cab i := by rw [Sa_eq h i, mem_Icc]; omega
        rcases mem_insert.1 this with e | e
        · have := hwle (.inl i); omega
        · obtain ⟨j, -, hj⟩ := mem_image.1 e
          refine ⟨j, hj, ?_⟩
          have := edge_high h hj; have := be_bounds h j
          have c1 := cab_mem_a h i0 j; have c2 := cab_mem_b h i0 j
          simp only [mem_Icc] at *; omega
      obtain ⟨j, hj, hj0⟩ := top i hi
      obtain ⟨j', hj', hj0'⟩ := top i' hi'
      have : j = j' := h.inj_a i0 (hj0.trans hj0'.symm)
      subst this
      exact h.inj_b j (hj.trans hj'.symm)
    · have := cw_mem_b h j; have := be_bounds h j; simp only [mem_Icc] at *
      have mid : ∀ i, al cw cab i = m + 1 → cab i j = m + 1 := fun i hi => by
        have c1 := cab_mem_a h i j; have c2 := cab_mem_b h i j
        simp only [mem_Icc] at *; omega
      exact h.inj_b j ((mid i hi).trans (mid i' hi').symm)
  · rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, filter_eq_empty_iff]
    obtain ⟨i2, j2, e2⟩ : ∃ i j, cab i j = t := by
      rcases h.used t (by omega) le_rfl with ⟨y, hy⟩ | hh
      · have := hwle y; omega
      · exact hh
    have := edge_high h e2
    intro hall; exact hall (mem_univ i2) (by omega)

/-- Step 3: the parity identity in `GF(2)[X]`. -/
lemma parity (hS : Sw cw = Icc 1 (m + n)) (hmn : 1 ≤ m + n) :
    X * G (m + n) + (∑ i, X ^ al cw cab i) * G (n + 1) + (∑ j, X ^ be cw cab j) * G (m + 1) = 0 := by
  have e := double_count h (fun k => (X ^ k : (ZMod 2)[X]))
  rw [two_nsmul, ← two_mul, two_eq_zero, zero_mul] at e
  rw [← e, hS, show m + n = 1 + (m + n - 1) by omega, sum_Icc_X, pow_one,
    show 1 + (m + n - 1) = (m + n - 1) + 1 by omega, sum_mul, sum_mul]
  congr 1; congr 1
  · refine sum_congr rfl fun i _ => ?_; rw [Sa_eq h i, sum_Icc_X]
  · refine sum_congr rfl fun j _ => ?_; rw [Sb_eq h j, sum_Icc_X]

end
end IntervalK1mn


open Finset Polynomial

namespace IntervalK1mn
variable {m n t : ℕ}

lemma zmod2_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

lemma coeff_sumX (ι : Type*) [Fintype ι] (f : ι → ℕ) (k : ℕ) :
    (∑ i, (X ^ f i : (ZMod 2)[X])).coeff k = ((univ.filter fun i => f i = k).card : ZMod 2) := by
  rw [finsetSum_coeff]; simp only [coeff_X_pow]
  rw [sum_boole]; congr 2; ext i; simp [eq_comm]

lemma natDeg_sumX (ι : Type*) [Fintype ι] (f : ι → ℕ) (d : ℕ) (hf : ∀ i, f i ≤ d) :
    (∑ i, (X ^ f i : (ZMod 2)[X])).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_X_pow_le _).trans (hf i)

lemma eval_sumX (ι : Type*) [Fintype ι] (f : ι → ℕ) :
    (∑ i, (X ^ f i : (ZMod 2)[X])).eval 1 = Fintype.card ι := by
  simp [eval_finsetSum]

/-- Steps 1–4: when `gcd(m+1, n+1) = 1`, every interval colouring uses exactly `m + n` colours. -/
theorem span {cw : Fin m ⊕ Fin n → ℕ} {cab : Fin m → Fin n → ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hc : Nat.Coprime (m + 1) (n + 1)) (h : IsIC m n t cw cab) : t = m + n := by
  have hge := t_ge h
  by_contra hne
  have hlt : m + n < t := by omega
  -- Step 1: normalise so that `S(w) = [1, m+n]`
  obtain ⟨cw', cab', h', hS'⟩ : ∃ cw' cab', IsIC m n t cw' cab' ∧ Sw cw' = Icc 1 (m + n) := by
    rcases one_or_top h hlt with h1 | h1
    · exact ⟨cw, cab, h, Sw_of_one h h1⟩
    · refine ⟨_, _, h.rev, Sw_of_one h.rev ?_⟩
      obtain ⟨x, -, hx⟩ := mem_image.1 h1
      exact mem_image.2 ⟨x, mem_univ _, show t + 1 - cw x = 1 by omega⟩
  have ht := t_le h' (by omega) hS' hlt
  subst ht
  have hA := A1_card h' (by omega) hS' rfl
  -- the reference colouring of Theorem 6
  have h0 := construction hc hm hn
  have hS0 := Sw_of_t h0 rfl (by omega)
  have E1 := parity h' hS' (by omega)
  have E0 := parity h0 hS0 (by omega)
  set P := ∑ i, (X ^ al cw' cab' i : (ZMod 2)[X])
  set P0 := ∑ i, (X ^ al (cwc m n) (fun i j => (i : ℕ) + j + 1) i : (ZMod 2)[X])
  set Q := ∑ j, (X ^ be cw' cab' j : (ZMod 2)[X])
  set Q0 := ∑ j, (X ^ be (cwc m n) (fun i j => (i : ℕ) + j + 1) j : (ZMod 2)[X])
  have hal : ∀ i, 1 ≤ al cw' cab' i ∧ al cw' cab' i ≤ m + 1 := fun i => by
    have := al_bounds h' i; omega
  have hal0 : ∀ i, 1 ≤ al (cwc m n) (fun i j => (i : ℕ) + j + 1) i ∧
      al (cwc m n) (fun i j => (i : ℕ) + j + 1) i ≤ m := fun i => by
    have := al_bounds h0 i; omega
  have key : (P - P0) * G (n + 1) = (Q0 - Q) * G (m + 1) := by linear_combination E1 - E0
  -- `[m+1]` divides `P - P0`
  have hcop := G_coprime (m + 1 + (n + 1)) (m + 1) (n + 1) le_rfl (by omega) (by omega) hc
  have hdvd : G (m + 1) ∣ P - P0 :=
    hcop.dvd_of_dvd_mul_right ⟨Q0 - Q, by rw [key, mul_comm]⟩
  -- `P - P0 = X * D'`
  have hc0 : (P - P0).coeff 0 = 0 := by
    rw [coeff_sub, coeff_sumX, coeff_sumX]
    rw [filter_eq_empty_iff.2 (fun i _ => by have := hal i; omega),
      filter_eq_empty_iff.2 (fun i _ => by have := hal0 i; omega)]; simp
  obtain ⟨D', hD'⟩ := X_dvd_iff.2 hc0
  have hdvd' : G (m + 1) ∣ D' := (G_cop_X (m + 1) (by omega)).dvd_of_dvd_mul_left (hD' ▸ hdvd)
  obtain ⟨R, hR⟩ := hdvd'
  -- the top coefficient is the number of `a` with `α_a = m + 1`, which is `1`
  have htop : (P - P0).coeff (m + 1) = 1 := by
    rw [coeff_sub, coeff_sumX, coeff_sumX, hA,
      filter_eq_empty_iff.2 (fun i _ => by have := hal0 i; omega)]; simp
  have hD0 : D' ≠ 0 := by rintro rfl; rw [mul_zero] at hD'; rw [hD'] at htop; simp at htop
  have hR0 : R ≠ 0 := by rintro rfl; rw [mul_zero] at hR; exact hD0 hR
  have hG0 : G (m + 1) ≠ 0 := by intro h0; have := G_natDegree m; rw [h0] at this; simp at this; omega
  have hdeg : (P - P0).natDegree ≤ m + 1 :=
    (natDegree_sub_le _ _).trans (max_le (natDeg_sumX _ _ _ fun i => (hal i).2)
      (natDeg_sumX _ _ _ fun i => by have := hal0 i; omega))
  rw [hD', natDegree_X_mul hD0, hR, natDegree_mul hG0 hR0, G_natDegree] at hdeg
  have hR1 : R = 1 := by
    have h0' : R.natDegree = 0 := by omega
    have hc0 : R.coeff 0 ≠ 0 := fun hz => hR0 (by rw [eq_C_of_natDegree_eq_zero h0', hz, C_0])
    rw [eq_C_of_natDegree_eq_zero h0', zmod2_ne_zero hc0, C_1]
  rw [hR1, mul_one] at hR
  -- evaluate at `1`
  have ev1 := congrArg (eval 1) hD'
  rw [eval_sub, eval_sumX, eval_sumX, sub_self, eval_mul, eval_X, one_mul, hR, G_eval_one] at ev1
  have hD'' : P - P0 = X * G (m + 1) := by rw [hD', hR]
  rw [hD''] at key
  have hQ : Q0 - Q = X * G (n + 1) := by
    apply mul_right_cancel₀ hG0; rw [← key]; ring
  have ev2 := congrArg (eval 1) hQ
  rw [eval_sub, eval_sumX, eval_sumX, sub_self, eval_mul, eval_X, one_mul, G_eval_one] at ev2
  have d1 : 2 ∣ m + 1 := (ZMod.natCast_eq_zero_iff _ _).1 ev1.symm
  have d2 : 2 ∣ n + 1 := (ZMod.natCast_eq_zero_iff _ _).1 ev2.symm
  have := Nat.dvd_gcd d1 d2
  rw [hc.gcd_eq_one] at this; omega

/-- The main theorem in terms of the colour data. -/
theorem main_IsIC (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∃ cw cab, IsIC m n t cw cab) ↔ Nat.Coprime (m + 1) (n + 1) ∧ t = m + n := by
  constructor
  · rintro ⟨cw, cab, h⟩
    have hc : Nat.Coprime (m + 1) (n + 1) := by
      by_contra hc
      exact no_colouring (by omega) h (by
        have := Nat.gcd_pos_of_pos_left (n + 1) (show 0 < m + 1 by omega)
        unfold Nat.Coprime at hc; omega)
    exact ⟨hc, span hm hn hc h⟩
  · rintro ⟨hc, rfl⟩; exact ⟨_, _, construction hc hm hn⟩

end IntervalK1mn


open Finset

namespace IntervalK1mn

/-! ### The statement for an actual graph and an actual edge colouring -/

/-- The part of a vertex: `none` is the centre `w` (part of size 1), `some (inl i)` is `a_i`
(part of size `m`), `some (inr j)` is `b_j` (part of size `n`). -/
def part {m n : ℕ} : Option (Fin m ⊕ Fin n) → Fin 3
  | none => 0
  | some (Sum.inl _) => 1
  | some (Sum.inr _) => 2

/-- The complete tripartite graph `K(1,m,n)`: two vertices are adjacent iff they lie in
different parts. -/
def K1 (m n : ℕ) : SimpleGraph (Option (Fin m ⊕ Fin n)) where
  Adj u v := part u ≠ part v
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- An interval `t`-colouring of a graph `G`: a proper edge colouring with colours `1, …, t`,
all used, such that the colours at every vertex form a set of consecutive integers. -/
structure IsIntervalColouring {V : Type*} (G : SimpleGraph V) (c : G.edgeSet → ℕ) (t : ℕ) :
    Prop where
  range : ∀ e, 1 ≤ c e ∧ c e ≤ t
  used : ∀ k, 1 ≤ k → k ≤ t → ∃ e, c e = k
  proper : ∀ v (e e' : G.edgeSet), v ∈ e.1 → v ∈ e'.1 → c e = c e' → e = e'
  interval : ∀ v (e e' : G.edgeSet) k, v ∈ e.1 → v ∈ e'.1 → c e ≤ k → k ≤ c e' →
    ∃ e'' : G.edgeSet, v ∈ e''.1 ∧ c e'' = k

variable {m n : ℕ}

/-- the edge `w x` -/
def ew (x : Fin m ⊕ Fin n) : (K1 m n).edgeSet :=
  ⟨s(none, some x), by rcases x with i | j <;> simp [K1, part]⟩
/-- the edge `a_i b_j` -/
def eab (i : Fin m) (j : Fin n) : (K1 m n).edgeSet :=
  ⟨s(some (Sum.inl i), some (Sum.inr j)), by simp [K1, part]⟩

lemma edge_cases (e : (K1 m n).edgeSet) : (∃ x, e = ew x) ∨ ∃ i j, e = eab i j := by
  obtain ⟨e0, he⟩ := e
  induction e0 using Sym2.inductionOn with
  | hf u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    rcases u with _ | i | j <;> rcases v with _ | i' | j' <;> simp [K1, part] at he
    · exact Or.inl ⟨Sum.inl i', rfl⟩
    · exact Or.inl ⟨Sum.inr j', rfl⟩
    · exact Or.inl ⟨Sum.inl i, Subtype.ext Sym2.eq_swap⟩
    · exact Or.inr ⟨i, j', rfl⟩
    · exact Or.inl ⟨Sum.inr j, Subtype.ext Sym2.eq_swap⟩
    · exact Or.inr ⟨i', j, Subtype.ext Sym2.eq_swap⟩

lemma at_w (e : (K1 m n).edgeSet) (h : none ∈ e.1) : ∃ x, e = ew x := by
  rcases edge_cases e with ⟨x, rfl⟩ | ⟨i, j, rfl⟩
  · exact ⟨x, rfl⟩
  · simp [eab] at h

lemma at_a (i : Fin m) (e : (K1 m n).edgeSet) (h : some (Sum.inl i) ∈ e.1) :
    e = ew (Sum.inl i) ∨ ∃ j, e = eab i j := by
  rcases edge_cases e with ⟨x, rfl⟩ | ⟨i', j, rfl⟩
  · simp [ew] at h; exact Or.inl (by rw [h])
  · simp [eab] at h; subst h; exact Or.inr ⟨j, rfl⟩

lemma at_b (j : Fin n) (e : (K1 m n).edgeSet) (h : some (Sum.inr j) ∈ e.1) :
    e = ew (Sum.inr j) ∨ ∃ i, e = eab i j := by
  rcases edge_cases e with ⟨x, rfl⟩ | ⟨i, j', rfl⟩
  · simp [ew] at h; exact Or.inl (by rw [h])
  · simp [eab] at h; subst h; exact Or.inr ⟨i, rfl⟩

lemma ew_inj {x y : Fin m ⊕ Fin n} (h : ew x = ew y) : x = y := by
  have := congrArg Subtype.val h; simpa [ew] using this

lemma eab_inj {i i' : Fin m} {j j' : Fin n} (h : eab i j = eab i' j') : i = i' ∧ j = j' := by
  have := congrArg Subtype.val h; simpa [eab] using this

lemma ew_ne_eab (x : Fin m ⊕ Fin n) (i : Fin m) (j : Fin n) : ew x ≠ eab i j := by
  intro h; have := congrArg Subtype.val h; simp [ew, eab] at this

lemma mem_ew (x : Fin m ⊕ Fin n) : none ∈ (ew (m := m) (n := n) x).1 ∧
    some x ∈ (ew (m := m) (n := n) x).1 := by simp [ew]

lemma mem_eab (i : Fin m) (j : Fin n) : some (Sum.inl i) ∈ (eab (m := m) (n := n) i j).1 ∧
    some (Sum.inr j) ∈ (eab (m := m) (n := n) i j).1 := by simp [eab]

/-- From a colouring of the graph to the colour data. -/
lemma toIsIC {t : ℕ} {c : (K1 m n).edgeSet → ℕ} (h : IsIntervalColouring (K1 m n) c t) :
    IsIC m n t (fun x => c (ew x)) (fun i j => c (eab i j)) := by
  refine ⟨fun x => h.range _, fun i j => h.range _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h1 h2
    obtain ⟨e, rfl⟩ := h.used k h1 h2
    rcases edge_cases e with ⟨x, rfl⟩ | ⟨i, j, rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨i, j, rfl⟩
  · intro x y e; exact ew_inj (h.proper none _ _ (mem_ew x).1 (mem_ew y).1 e)
  · intro i j j' e; exact (eab_inj (h.proper _ _ _ (mem_eab i j).1 (mem_eab i j').1 e)).2
  · intro j i i' e; exact (eab_inj (h.proper _ _ _ (mem_eab i j).2 (mem_eab i' j).2 e)).1
  · intro i j e; exact ew_ne_eab _ i j (h.proper _ _ _ (mem_ew _).2 (mem_eab i j).1 e)
  · intro i j e; exact ew_ne_eab _ i j (h.proper _ _ _ (mem_ew _).2 (mem_eab i j).2 e)
  · intro a ha b hb k h1 h2
    obtain ⟨x, -, rfl⟩ := mem_image.1 ha
    obtain ⟨y, -, rfl⟩ := mem_image.1 hb
    obtain ⟨e, he, rfl⟩ := h.interval none _ _ k (mem_ew x).1 (mem_ew y).1 h1 h2
    obtain ⟨z, rfl⟩ := at_w e he
    exact mem_image_of_mem _ (mem_univ z)
  · intro i a ha b hb k h1 h2
    have col : ∀ a ∈ insert (c (ew (Sum.inl i))) (univ.image fun j => c (eab i j)),
        ∃ e : (K1 m n).edgeSet, some (Sum.inl i) ∈ e.1 ∧ c e = a := by
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact ⟨_, (mem_ew _).2, rfl⟩
      · obtain ⟨j, -, rfl⟩ := mem_image.1 ha; exact ⟨_, (mem_eab i j).1, rfl⟩
    obtain ⟨e1, he1, rfl⟩ := col a ha
    obtain ⟨e2, he2, rfl⟩ := col b hb
    obtain ⟨e, he, rfl⟩ := h.interval _ _ _ k he1 he2 h1 h2
    rcases at_a i e he with rfl | ⟨j, rfl⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))
  · intro j a ha b hb k h1 h2
    have col : ∀ a ∈ insert (c (ew (Sum.inr j))) (univ.image fun i => c (eab i j)),
        ∃ e : (K1 m n).edgeSet, some (Sum.inr j) ∈ e.1 ∧ c e = a := by
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact ⟨_, (mem_ew _).2, rfl⟩
      · obtain ⟨i, -, rfl⟩ := mem_image.1 ha; exact ⟨_, (mem_eab i j).2, rfl⟩
    obtain ⟨e1, he1, rfl⟩ := col a ha
    obtain ⟨e2, he2, rfl⟩ := col b hb
    obtain ⟨e, he, rfl⟩ := h.interval _ _ _ k he1 he2 h1 h2
    rcases at_b j e he with rfl | ⟨i, rfl⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))

/-- symmetric colour function on pairs of vertices -/
def fc (cw : Fin m ⊕ Fin n → ℕ) (cab : Fin m → Fin n → ℕ) :
    Option (Fin m ⊕ Fin n) → Option (Fin m ⊕ Fin n) → ℕ
  | none, some x => cw x
  | some x, none => cw x
  | some (Sum.inl i), some (Sum.inr j) => cab i j
  | some (Sum.inr j), some (Sum.inl i) => cab i j
  | _, _ => 0

lemma fc_symm (cw : Fin m ⊕ Fin n → ℕ) (cab : Fin m → Fin n → ℕ) (u v) :
    fc cw cab u v = fc cw cab v u := by
  rcases u with _ | i | j <;> rcases v with _ | i' | j' <;> rfl

/-- the edge colouring given by colour data -/
def ofData (cw : Fin m ⊕ Fin n → ℕ) (cab : Fin m → Fin n → ℕ) : (K1 m n).edgeSet → ℕ :=
  fun e => Sym2.lift ⟨fc cw cab, fc_symm cw cab⟩ e.1

/-- From colour data to a colouring of the graph. -/
lemma ofIsIC {t : ℕ} {cw : Fin m ⊕ Fin n → ℕ} {cab : Fin m → Fin n → ℕ} (h : IsIC m n t cw cab) :
    IsIntervalColouring (K1 m n) (ofData cw cab) t := by
  have cew : ∀ x, ofData cw cab (ew x) = cw x := fun x => rfl
  have ceab : ∀ i j, ofData cw cab (eab i j) = cab i j := fun i j => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    rcases edge_cases e with ⟨x, rfl⟩ | ⟨i, j, rfl⟩
    · exact h.range_w x
    · exact h.range_ab i j
  · intro k h1 h2
    rcases h.used k h1 h2 with ⟨x, rfl⟩ | ⟨i, j, rfl⟩
    · exact ⟨ew x, rfl⟩
    · exact ⟨eab i j, rfl⟩
  · intro v e e' hv hv' hc
    rcases v with _ | i | j
    · obtain ⟨x, rfl⟩ := at_w e hv
      obtain ⟨y, rfl⟩ := at_w e' hv'
      rw [h.inj_w hc]
    · rcases at_a i e hv with rfl | ⟨j, rfl⟩ <;> rcases at_a i e' hv' with rfl | ⟨j', rfl⟩
      · rfl
      · exact absurd hc (h.ne_a i j')
      · exact absurd hc.symm (h.ne_a i j)
      · rw [h.inj_a i hc]
    · rcases at_b j e hv with rfl | ⟨i, rfl⟩ <;> rcases at_b j e' hv' with rfl | ⟨i', rfl⟩
      · rfl
      · exact absurd hc (h.ne_b i' j)
      · exact absurd hc.symm (h.ne_b i j)
      · rw [show i = i' from h.inj_b j hc]
  · intro v e e' k hv hv' h1 h2
    rcases v with _ | i | j
    · obtain ⟨x, rfl⟩ := at_w e hv
      obtain ⟨y, rfl⟩ := at_w e' hv'
      obtain ⟨z, -, hz⟩ := mem_image.1 (h.int_w _ (mem_image_of_mem _ (mem_univ x)) _
        (mem_image_of_mem _ (mem_univ y)) k h1 h2)
      exact ⟨ew z, (mem_ew z).1, hz⟩
    · have col : ∀ e : (K1 m n).edgeSet, some (Sum.inl i) ∈ e.1 →
          ofData cw cab e ∈ insert (cw (Sum.inl i)) (univ.image (cab i)) := by
        intro e he
        rcases at_a i e he with rfl | ⟨j, rfl⟩
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))
      rcases mem_insert.1 (h.int_a i _ (col e hv) _ (col e' hv') k h1 h2) with hk | hk
      · exact ⟨ew (Sum.inl i), (mem_ew _).2, hk.symm⟩
      · obtain ⟨j, -, hj⟩ := mem_image.1 hk; exact ⟨eab i j, (mem_eab i j).1, hj⟩
    · have col : ∀ e : (K1 m n).edgeSet, some (Sum.inr j) ∈ e.1 →
          ofData cw cab e ∈ insert (cw (Sum.inr j)) (univ.image fun i => cab i j) := by
        intro e he
        rcases at_b j e he with rfl | ⟨i, rfl⟩
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
      rcases mem_insert.1 (h.int_b j _ (col e hv) _ (col e' hv') k h1 h2) with hk | hk
      · exact ⟨ew (Sum.inr j), (mem_ew _).2, hk.symm⟩
      · obtain ⟨i, -, hi⟩ := mem_image.1 hk; exact ⟨eab i j, (mem_eab i j).2, hi⟩

/-- **Grzesik–Khachatrian, Conjecture 2.** For `m, n ≥ 1`, the complete tripartite graph
`K(1,m,n)` has an interval `t`-colouring if and only if `gcd(m+1, n+1) = 1` and `t = m + n`. -/
theorem conjecture2 (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℕ) :
    (∃ c : (K1 m n).edgeSet → ℕ, IsIntervalColouring (K1 m n) c t) ↔
      Nat.Coprime (m + 1) (n + 1) ∧ t = m + n := by
  rw [← main_IsIC hm hn]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨_, _, toIsIC hc⟩
  · rintro ⟨cw, cab, h⟩; exact ⟨_, ofIsIC h⟩

/-- Grzesik–Khachatrian's theorem (`K(1,m,n)` is interval colourable iff `gcd(m+1,n+1) = 1`) follows. -/
theorem colourable_iff (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∃ t, ∃ c : (K1 m n).edgeSet → ℕ, IsIntervalColouring (K1 m n) c t) ↔
      Nat.Coprime (m + 1) (n + 1) := by
  simp only [conjecture2 hm hn]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

end IntervalK1mn

#print axioms IntervalK1mn.conjecture2
