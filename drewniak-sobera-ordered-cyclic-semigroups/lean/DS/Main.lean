import DS.Defs

/-!
# Drewniak–Sobera, Conjecture 1

For every `c, d, k, p ∈ ℕ` with `c ≤ k` satisfying (24), there is a partially ordered cyclic
semigroup `⟨a⟩` with `c(a) = c`, `d(a) = d`, `k(a) = k`, `p(a) = p`.
-/

namespace DS

open Finset

/-! ## Counting in `ℕ × ℕ` -/

section Count

variable (k d c : ℕ)

/-- Tail pairs of the order with parameters `J`, `y`. -/
def TS (J y : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 (k + d - 1)) ×ˢ (Icc 1 (k + d - 1))).filter (fun q =>
    c ≤ q.1 ∧ q.1 < q.2 ∧ q.2 < k ∧ d ∣ q.2 - q.1 ∧
      (J < q.2 - q.1 ∨ (q.2 - q.1 = J ∧ k ≤ q.2 + y)))

variable {k d c}

lemma TS_step (hc : 1 ≤ c) (J y : ℕ) (hJ : d ∣ J) (hJ1 : 1 ≤ J) (hy : c + J + y + 1 ≤ k) :
    (TS k d c J (y + 1)).card = (TS k d c J y).card + 1 := by
  have hins : TS k d c J (y + 1) = insert (k - y - 1 - J, k - y - 1) (TS k d c J y) := by
    ext ⟨n, m⟩
    simp only [TS, mem_filter, mem_product, mem_Icc, mem_insert, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5, h6, h7, h8, h9⟩
      rcases h9 with h | ⟨h, h'⟩
      · exact Or.inr ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5, h6, h7, h8, Or.inl h⟩
      · by_cases hm : k ≤ m + y
        · exact Or.inr ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5, h6, h7, h8, Or.inr ⟨h, hm⟩⟩
        · left; constructor <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5, h6, h7, h8, h9⟩)
      · refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, by omega, by omega,
          ?_, Or.inr ⟨by omega, by omega⟩⟩
        rw [show k - y - 1 - (k - y - 1 - J) = J by omega]
        exact hJ
      · refine ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5, h6, h7, h8, ?_⟩
        rcases h9 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.1, by omega⟩
  rw [hins, card_insert_of_notMem]
  simp only [TS, mem_filter, mem_product, mem_Icc]
  rintro ⟨_, _, _, _, _, h⟩
  rcases h with h | h <;> omega

lemma key (hd : 1 ≤ d) (j x : ℕ) (hj : 1 ≤ j) (hx : d ∣ x) : (j - 1) * d < x ↔ j * d ≤ x := by
  obtain ⟨q, rfl⟩ := hx
  rw [mul_comm d q]
  constructor
  · intro h
    have : j - 1 < q := Nat.lt_of_mul_lt_mul_right h
    exact Nat.mul_le_mul_right d (by omega)
  · intro h
    have : j ≤ q := Nat.le_of_mul_le_mul_right h (by omega)
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

lemma TS_switch (hd : 1 ≤ d) (j : ℕ) (hj : 1 ≤ j) (hjd : j * d ≤ k - c) :
    TS k d c ((j - 1) * d) 0 = TS k d c (j * d) (k - c - j * d) := by
  ext ⟨n, m⟩
  simp only [TS, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨hr, h5, h6, h7, h8, h9⟩
    have hk := key hd j (m - n) hj h8
    refine ⟨hr, h5, h6, h7, h8, ?_⟩
    rcases h9 with h | h
    · have := hk.mp h
      by_cases he : j * d = m - n
      · right; constructor <;> omega
      · left; omega
    · omega
  · rintro ⟨hr, h5, h6, h7, h8, h9⟩
    have hk := key hd j (m - n) hj h8
    refine ⟨hr, h5, h6, h7, h8, Or.inl ?_⟩
    apply hk.mpr
    rcases h9 with h | h <;> omega

lemma TS_base (hd : 1 ≤ d) : TS k d c ((k - c) / d * d) 0 = ∅ := by
  ext ⟨n, m⟩
  simp only [TS, mem_filter, mem_product, mem_Icc, Finset.notMem_empty, iff_false]
  rintro ⟨_, h5, h6, h7, h8, h9⟩
  have hmod := Nat.div_add_mod (k - c) d
  have hml := Nat.mod_lt (k - c) (show 0 < d by omega)
  obtain ⟨q, hq⟩ := h8
  rcases h9 with h | h
  · rw [hq, mul_comm d q] at h
    have h1 : (k - c) / d < q := Nat.lt_of_mul_lt_mul_right h
    have h2 : d * ((k - c) / d + 1) ≤ d * q := Nat.mul_le_mul_left d (by omega)
    rw [mul_add, mul_one] at h2
    omega
  · omega

/-- `s i = Σ_{x < i} (x d + β)`. -/
def s (d β i : ℕ) : ℕ := ∑ x ∈ range i, (x * d + β)

lemma TS_count (hd : 1 ≤ d) (hc : 1 ≤ c) (hck : c ≤ k) :
    ∀ i, i ≤ (k - c) / d →
      (TS k d c (((k - c) / d - i) * d) 0).card = s d ((k - c) % d) i ∧
      (i < (k - c) / d → ∀ y, y ≤ i * d + (k - c) % d →
        (TS k d c (((k - c) / d - i) * d) y).card = s d ((k - c) % d) i + y) := by
  set α := (k - c) / d with hα
  set β := (k - c) % d with hβ
  have hab : α * d + β = k - c := Nat.div_add_mod' (k - c) d
  -- part B from part A
  have hB : ∀ i, i < α → (TS k d c ((α - i) * d) 0).card = s d β i →
      ∀ y, y ≤ i * d + β → (TS k d c ((α - i) * d) y).card = s d β i + y := by
    intro i hi hA y
    induction y with
    | zero => intro _; simpa using hA
    | succ y ih =>
      intro hy
      have hsplit : (α - i) * d + i * d = α * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hi.le]
      have hpos : 1 ≤ (α - i) * d := by
        have := Nat.mul_le_mul (show 1 ≤ α - i by omega) hd; simpa using this
      rw [TS_step hc ((α - i) * d) y (dvd_mul_left _ _) hpos (by omega), ih (by omega)]
      ring
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨?_, fun h y hy => hB 0 h ?_ y hy⟩ <;>
    · simp only [Nat.sub_zero, s, range_zero, sum_empty]
      rw [hα, TS_base hd]; rfl
  | succ i ih =>
    intro hi
    have hA := (ih (by omega)).1
    have hB' := hB i (by omega) hA (i * d + β) le_rfl
    have hsplit : (α - i) * d + i * d = α * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hsw := TS_switch (k := k) (c := c) hd (α - i) (by omega)
      (by have := Nat.mul_le_mul_right d (show α - i ≤ α by omega); omega)
    have hA' : (TS k d c ((α - (i + 1)) * d) 0).card = s d β (i + 1) := by
      rw [show α - (i + 1) = α - i - 1 by omega, hsw,
        show k - c - (α - i) * d = i * d + β by omega, hB', s, s, sum_range_succ]
    exact ⟨hA', fun h y hy => hB (i + 1) h hA' y hy⟩

lemma cover (hd : 1 ≤ d) (hc : 1 ≤ c) (hck : c ≤ k) :
    ∀ i, i ≤ (k - c) / d → ∀ t, t ≤ s d ((k - c) % d) i →
      ∃ J y, (TS k d c J y).card = t := by
  intro i
  induction i with
  | zero =>
    intro hi t ht
    simp only [s, range_zero, sum_empty, Nat.le_zero] at ht
    subst ht
    exact ⟨_, _, (TS_count hd hc hck 0 hi).1⟩
  | succ i ih =>
    intro hi t ht
    by_cases h : t ≤ s d ((k - c) % d) i
    · exact ih (by omega) t h
    · have hs : s d ((k - c) % d) (i + 1) = s d ((k - c) % d) i + (i * d + (k - c) % d) := by
        simp only [s, sum_range_succ]
      refine ⟨((k - c) / d - i) * d, t - s d ((k - c) % d) i, ?_⟩
      rw [(TS_count hd hc hck i (by omega)).2 (by omega) _ (by omega)]
      omega

lemma s_formula (d β α : ℕ) : s d β α = α * (α - 1) * d / 2 + α * β := by
  simp only [s, sum_add_distrib, ← sum_mul, sum_const, card_range, smul_eq_mul]
  rw [← Finset.sum_range_id_mul_two, show (∑ x ∈ range α, x) * 2 * d = 2 * ((∑ x ∈ range α, x) * d)
    by ring, Nat.mul_div_cancel_left _ two_pos]

end Count

/-! ## Properties of the model -/

variable (Q : Par)

/-- The exponent of an element of the model. -/
def ev (x : Mdl Q) : ℕ := (x : Fin (Q.k + Q.d - 1)).val + 1

lemma ev_inj {x y : Mdl Q} (h : ev Q x = ev Q y) : x = y := Mdl.ext' Q h

lemma ev_lt (x : Mdl Q) : ev Q x ≤ Q.k + Q.d - 1 := by
  have := (x : Fin (Q.k + Q.d - 1)).isLt; unfold ev; omega

lemma ev_mul (x y : Mdl Q) : ev Q (x * y) = red Q.k Q.d (ev Q x + ev Q y) := Mdl.mul_val Q x y

lemma le_ev (x y : Mdl Q) : x ≤ y ↔ x = y ∨ Rn Q.k Q.d Q.c Q.J Q.y (ev Q x) (ev Q y) := Iff.rfl

lemma lt_ev (x y : Mdl Q) : x < y ↔ Rn Q.k Q.d Q.c Q.J Q.y (ev Q x) (ev Q y) := Mdl.lt_iff_R Q x y

/-- The generator `a`, i.e. exponent 1. -/
def a0 : Mdl Q := (⟨0, by have := Q.hk; have := Q.hd; omega⟩ : Fin (Q.k + Q.d - 1))

lemma ev_a0 : ev Q (a0 Q) = 1 := rfl

lemma ev_pw (n : ℕ) : ev Q (pw (a0 Q) n) = red Q.k Q.d (n + 1) := by
  induction n with
  | zero =>
    show ev Q (a0 Q) = _
    rw [ev_a0]
    have := Q.hk
    unfold red
    split_ifs with h
    · rfl
    · rw [show 0 + 1 - Q.k = 0 by omega, Nat.zero_mod]; omega
  | succ n ih =>
    show ev Q (pw (a0 Q) n * a0 Q) = _
    rw [ev_mul, ih, ev_a0, red_add]

lemma ev_P (e : ℕ) (he : 1 ≤ e) : ev Q (P (a0 Q) e) = red Q.k Q.d e := by
  unfold P; rw [ev_pw, Nat.sub_add_cancel he]

lemma red_k : red Q.k Q.d Q.k = Q.k := by
  rw [red_of_ge (lt_irrefl _), Nat.sub_self, Nat.zero_mod, Nat.add_zero]

lemma P_kd : P (a0 Q) (Q.k + Q.d) = P (a0 Q) Q.k := by
  have := Q.hk; have := Q.hd
  apply ev_inj
  rw [ev_P _ _ (by omega), ev_P _ _ (by omega), red_k,
    red_of_ge (by omega), show Q.k + Q.d - Q.k = Q.d by omega, Nat.mod_self, Nat.add_zero]

lemma red_ne_small {n m : ℕ} (hnk : n < Q.k) (hnm : n < m) : red Q.k Q.d m ≠ n := by
  by_cases hm : m < Q.k
  · rw [red_of_lt hm]; omega
  · have := red_ge (d := Q.d) (show Q.k ≤ m by omega); omega

theorem index : IsIndex (a0 Q) Q.k := by
  have := Q.hk; have := Q.hd
  refine ⟨Q.hk, ⟨Q.k + Q.d, by omega, P_kd Q⟩, ?_⟩
  intro n hn hnk m hnm heq
  have h := congrArg (ev Q) heq
  rw [ev_P _ _ (by omega), ev_P _ _ hn, red_of_lt hnk] at h
  exact red_ne_small Q hnk hnm h

theorem period : IsPeriod (a0 Q) Q.k Q.d := by
  have := Q.hk; have := Q.hd
  refine ⟨Q.hd, P_kd Q, ?_⟩
  intro e he hed heq
  have h := congrArg (ev Q) heq
  rw [ev_P _ _ (by omega), ev_P _ _ (by omega), red_k, red_of_ge (by omega),
    show Q.k + e - Q.k = e by omega, Nat.mod_eq_of_lt hed] at h
  omega

theorem compIndex (hc : 1 ≤ Q.c) (hck : Q.c ≤ Q.k) : IsCompIndex (a0 Q) Q.c := by
  have := Q.hk; have hd := Q.hd
  refine ⟨hc, ?_, ?_⟩
  · by_cases hlt : Q.c < Q.k
    · refine ⟨Q.c + Q.d * (Q.k - Q.c), ?_, Or.inr ?_⟩
      · have := Nat.le_mul_of_pos_left (Q.k - Q.c) (show 0 < Q.d by omega); omega
      · have hm : Q.k ≤ Q.c + Q.d * (Q.k - Q.c) := by
          have := Nat.le_mul_of_pos_left (Q.k - Q.c) (show 0 < Q.d by omega); omega
        rw [le_ev]
        right
        rw [ev_P _ _ hc, ev_P _ _ (by omega), red_of_lt hlt, red_of_ge (by omega)]
        refine ⟨le_rfl, hlt, by omega, ?_, Or.inl (by omega)⟩
        have h6 := Nat.mod_add_div (Q.c + Q.d * (Q.k - Q.c) - Q.k) Q.d
        have : Q.k + (Q.c + Q.d * (Q.k - Q.c) - Q.k) % Q.d - Q.c
            = Q.d * (Q.k - Q.c) - Q.d * ((Q.c + Q.d * (Q.k - Q.c) - Q.k) / Q.d) := by omega
        rw [this]
        exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
    · have hck' : Q.c = Q.k := by omega
      refine ⟨Q.k + Q.d, by omega, Or.inl ?_⟩
      rw [hck', P_kd]
  · intro n hn hnc m hnm
    have hnk : n < Q.k := by omega
    have hm1 : 1 ≤ m := by omega
    rintro (h | h) <;> rw [le_ev] at h <;> rcases h with h | h
    · have h' := congrArg (ev Q) h
      rw [ev_P Q m hm1, ev_P Q n hn, red_of_lt hnk] at h'
      exact red_ne_small Q hnk hnm h'
    · rw [ev_P Q m hm1, ev_P Q n hn, red_of_lt hnk] at h
      have := h.1; have := h.2.2.1; omega
    · have h' := congrArg (ev Q) h
      rw [ev_P Q m hm1, ev_P Q n hn, red_of_lt hnk] at h'
      exact red_ne_small Q hnk hnm h'.symm
    · rw [ev_P Q n hn, red_of_lt hnk] at h
      have := h.1; omega

/-! ## The comparability number of the model -/

/-- All strict pairs, as exponent pairs. -/
def RS : Finset (ℕ × ℕ) :=
  ((Icc 1 (Q.k + Q.d - 1)) ×ˢ (Icc 1 (Q.k + Q.d - 1))).filter
    (fun q => Q.c ≤ q.1 ∧ q.1 < Q.k ∧ q.1 < q.2 ∧ Q.d ∣ q.2 - q.1 ∧
      (Q.k ≤ q.2 ∨ Q.J < q.2 - q.1 ∨ (q.2 - q.1 = Q.J ∧ Q.k ≤ q.2 + Q.y)))

lemma range_pw : Set.range (pw (a0 Q)) = Set.univ := by
  have := Q.hd
  ext x
  simp only [Set.mem_range, Set.mem_univ, iff_true]
  refine ⟨(x : Fin (Q.k + Q.d - 1)).val, ev_inj Q ?_⟩
  rw [ev_pw]
  have := ev_lt Q x
  exact red_id Q.hd (by simp only [ev] at this; omega)

lemma compNum_eq : compNum (a0 Q) = (RS Q).card := by
  unfold compNum
  rw [range_pw]
  have hset : {xy : Mdl Q × Mdl Q | xy.1 ∈ Set.univ ∧ xy.2 ∈ Set.univ ∧ xy.1 < xy.2}
      = {xy | Rn Q.k Q.d Q.c Q.J Q.y (ev Q xy.1) (ev Q xy.2)} := by
    ext xy; simp [lt_ev]
  rw [hset]
  let f : Mdl Q × Mdl Q → ℕ × ℕ := fun xy => (ev Q xy.1, ev Q xy.2)
  have hf : Function.Injective f := by
    intro u v h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (ev_inj Q h.1) (ev_inj Q h.2)
  rw [← Set.ncard_image_of_injective _ hf, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨n, m⟩
  simp only [Set.mem_image, Set.mem_setOf_eq, RS, coe_filter, mem_product, mem_Icc, f,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, y⟩, h, rfl, rfl⟩
    have hx := ev_lt Q x; have hy := ev_lt Q y
    exact ⟨⟨⟨by simp only [ev]; omega, hx⟩, ⟨by simp only [ev]; omega, hy⟩⟩, h⟩
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h⟩
    refine ⟨⟨(⟨n - 1, by omega⟩ : Fin (Q.k + Q.d - 1)), (⟨m - 1, by omega⟩ : Fin (Q.k + Q.d - 1))⟩,
      ?_, ?_, ?_⟩
    · show Rn _ _ _ _ _ (n - 1 + 1) (m - 1 + 1)
      rwa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h3]
    · show n - 1 + 1 = n; omega
    · show m - 1 + 1 = m; omega

lemma card_RS_split :
    (RS Q).card = ((RS Q).filter (fun q => Q.k ≤ q.2)).card
      + ((RS Q).filter (fun q => ¬ Q.k ≤ q.2)).card :=
  (card_filter_add_card_filter_not _).symm

lemma tail_eq : (RS Q).filter (fun q => ¬ Q.k ≤ q.2) = TS Q.k Q.d Q.c Q.J Q.y := by
  ext ⟨n, m⟩
  simp only [RS, TS, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨hr, h1, h2, h3, h4, h5⟩, h6⟩
    refine ⟨hr, h1, h3, by omega, h4, ?_⟩
    rcases h5 with h | h
    · omega
    · exact h
  · rintro ⟨hr, h1, h3, h6, h4, h5⟩
    exact ⟨⟨hr, h1, by omega, h3, h4, Or.inr h5⟩, by omega⟩

lemma kernel_card (hc : 1 ≤ Q.c) (hck : Q.c ≤ Q.k) :
    ((RS Q).filter (fun q => Q.k ≤ q.2)).card = Q.k - Q.c := by
  have hd := Q.hd
  set κ : ℕ → ℕ := fun n => Q.k + (n + Q.d * Q.k - Q.k) % Q.d with hκ
  have hκmod : ∀ n, κ n % Q.d = n % Q.d := by
    intro n
    simp only [hκ]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show Q.k + (n + Q.d * Q.k - Q.k) = n + Q.d * Q.k by
      have := Nat.le_mul_of_pos_left Q.k (show 0 < Q.d by omega); omega,
      Nat.add_mul_mod_self_left]
  have hκlt : ∀ n, κ n < Q.k + Q.d := by
    intro n; have := Nat.mod_lt (n + Q.d * Q.k - Q.k) (show 0 < Q.d by omega); simp only [hκ]; omega
  have hκge : ∀ n, Q.k ≤ κ n := by intro n; simp only [hκ]; omega
  have huniq : ∀ x y, Q.k ≤ x → x < Q.k + Q.d → Q.k ≤ y → y < Q.k + Q.d → x % Q.d = y % Q.d →
      x = y := by
    intro x y hx hx' hy hy' h
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · have h1 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
      rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    · exact hxy
    · have h1 := Nat.sub_mod_eq_zero_of_mod_eq h
      rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
  have himg : (RS Q).filter (fun q => Q.k ≤ q.2) = (Ico Q.c Q.k).image (fun n => (n, κ n)) := by
    ext ⟨n, m⟩
    simp only [RS, mem_filter, mem_product, mem_Icc, mem_image, mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hr, h1, h2, h3, h4, h5⟩, h6⟩
      refine ⟨n, ⟨h1, h2⟩, rfl, ?_⟩
      apply huniq _ _ (hκge n) (hκlt n) h6 (by omega)
      rw [hκmod]
      exact (Nat.modEq_iff_dvd' h3.le).mpr h4
    · rintro ⟨n', ⟨h1, h2⟩, rfl, rfl⟩
      have hg := hκge n'; have hl := hκlt n'
      refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, h1, h2, by omega, ?_, Or.inl hg⟩,
        hg⟩
      exact (Nat.modEq_iff_dvd' (by omega)).mp (hκmod n').symm
  rw [himg, card_image_of_injective _ (fun u v h => (Prod.mk.inj h).1), Nat.card_Ico]

/-! ## Main theorem -/

/-- **Conjecture 1 of Drewniak–Sobera (2003).** With `k - c = α d + β`, `0 ≤ β < d`, every `p` with
`k - c ≤ p ≤ k - c + α(α-1)d/2 + αβ` is the comparability number of some partially ordered cyclic
semigroup `S = ⟨a⟩` with comparability index `c`, index `k` and period `d`. -/
theorem conjecture_1 (k d c p : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) (hc : 1 ≤ c) (hck : c ≤ k)
    (h1 : k - c ≤ p)
    (h2 : p ≤ k - c + (k - c) / d * ((k - c) / d - 1) * d / 2 + (k - c) / d * ((k - c) % d)) :
    ∃ (S : Type) (_ : Semigroup S) (_ : PartialOrder S) (a : S),
      Set.range (pw a) = Set.univ ∧ IsOrdered S ∧ IsIndex a k ∧ IsPeriod a k d ∧
        IsCompIndex a c ∧ compNum a = p := by
  obtain ⟨J, y, hJy⟩ := cover (k := k) (c := c) hd hc hck ((k - c) / d) le_rfl (p - (k - c))
    (by rw [s_formula]; omega)
  let Q : Par := ⟨k, d, c, J, y, hk, hd⟩
  refine ⟨Mdl Q, inferInstance, inferInstance, a0 Q, range_pw Q, Mdl.ordered Q, index Q, period Q,
    compIndex Q hc hck, ?_⟩
  rw [compNum_eq, card_RS_split, tail_eq, kernel_card Q hc hck]
  show k - c + (TS k d c J y).card = p
  omega

end DS
