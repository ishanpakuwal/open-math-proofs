import Mathlib

/-!
# Partially ordered cyclic semigroups (Drewniak–Sobera, Czech. Math. J. 53 (2003))

Definitions exactly as in the paper, for an element `a` of a partially ordered semigroup.
Powers are taken with positive exponents only: `P a e = a^e` for `e ≥ 1`.
-/

namespace DS

/-- `pw a n = a^(n+1)`. -/
def pw {S : Type*} [Semigroup S] (a : S) : ℕ → S
  | 0 => a
  | n + 1 => pw a n * a

/-- `P a e = a^e` (meaningful for `e ≥ 1`). -/
def P {S : Type*} [Semigroup S] (a : S) (e : ℕ) : S := pw a (e - 1)

/-- (1): the index `k(a) = min {n ∈ ℕ : ∃ m > n, a^m = a^n}`. -/
def IsIndex {S : Type*} [Semigroup S] (a : S) (k : ℕ) : Prop :=
  1 ≤ k ∧ (∃ m, k < m ∧ P a m = P a k) ∧
    ∀ n, 1 ≤ n → n < k → ∀ m, n < m → P a m ≠ P a n

/-- (2): the period `d(a) = min {n ∈ ℕ : a^(k+n) = a^k}`. -/
def IsPeriod {S : Type*} [Semigroup S] (a : S) (k d : ℕ) : Prop :=
  1 ≤ d ∧ P a (k + d) = P a k ∧ ∀ e, 1 ≤ e → e < d → P a (k + e) ≠ P a k

/-- (12): a partially ordered semigroup. -/
def IsOrdered (S : Type*) [Semigroup S] [PartialOrder S] : Prop :=
  ∀ a b c : S, a ≤ b → a * c ≤ b * c ∧ c * a ≤ c * b

/-- Definition 6 (17): the comparability index
`c(a) = min {n ∈ ℕ : ∃ m > n, a^m ≤ a^n or a^m ≥ a^n}`. -/
def IsCompIndex {S : Type*} [Semigroup S] [PartialOrder S] (a : S) (c : ℕ) : Prop :=
  1 ≤ c ∧ (∃ m, c < m ∧ (P a m ≤ P a c ∨ P a c ≤ P a m)) ∧
    ∀ n, 1 ≤ n → n < c → ∀ m, n < m → ¬ (P a m ≤ P a n ∨ P a n ≤ P a m)

/-- Definition 8 (22): the comparability number `p(a) = card (" < " ∩ (⟨a⟩ × ⟨a⟩))`. -/
noncomputable def compNum {S : Type*} [Semigroup S] [PartialOrder S] (a : S) : ℕ :=
  Set.ncard {xy : S × S | xy.1 ∈ Set.range (pw a) ∧ xy.2 ∈ Set.range (pw a) ∧ xy.1 < xy.2}

/-! ## The model: the cyclic semigroup of index `k` and period `d` -/

/-- Reduction of exponents. -/
def red (k d e : ℕ) : ℕ := if e < k then e else k + (e - k) % d

lemma red_add (k d e z : ℕ) : red k d (red k d e + z) = red k d (e + z) := by
  unfold red
  by_cases h : e < k
  · simp [h]
  · have h1 : ¬ (k + (e - k) % d + z < k) := by omega
    have h2 : ¬ (e + z < k) := by omega
    rw [if_neg h, if_neg h1, if_neg h2]
    have : k + (e - k) % d + z - k = (e - k) % d + z := by omega
    rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 2
    omega

lemma red_pos {k d e : ℕ} (hk : 1 ≤ k) (he : 1 ≤ e) : 1 ≤ red k d e := by
  unfold red; split_ifs <;> omega

lemma red_le {k d e : ℕ} (hd : 1 ≤ d) : red k d e ≤ max e (k + d - 1) := by
  unfold red
  split_ifs
  · omega
  · have := Nat.mod_lt (e - k) (show 0 < d by omega); omega

lemma red_lt {k d e : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (he : e < k + d) :
    red k d e < k + d := by
  unfold red
  split_ifs
  · omega
  · have := Nat.mod_lt (e - k) (show 0 < d by omega); omega

lemma red_ge {k d e : ℕ} (he : k ≤ e) : k ≤ red k d e := by
  unfold red; split_ifs <;> omega

lemma red_of_lt {k d e : ℕ} (he : e < k) : red k d e = e := by
  unfold red; simp [he]

lemma red_of_ge {k d e : ℕ} (he : ¬ e < k) : red k d e = k + (e - k) % d := by
  unfold red; simp [he]

lemma red_id {k d e : ℕ} (hd : 1 ≤ d) (he : e < k + d) : red k d e = e := by
  unfold red
  split_ifs with h
  · rfl
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

lemma red_mod {k d e : ℕ} (hd : 1 ≤ d) : red k d e % d = e % d := by
  unfold red
  split_ifs with h
  · rfl
  · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega

/-- Parameters of the construction. `J` and `y` select one order of the family. -/
structure Par where
  k : ℕ
  d : ℕ
  c : ℕ
  J : ℕ
  y : ℕ
  hk : 1 ≤ k
  hd : 1 ≤ d

/-- The strict relation on exponents. -/
def Rn (k d c J y n m : ℕ) : Prop :=
  c ≤ n ∧ n < k ∧ n < m ∧ d ∣ m - n ∧ (k ≤ m ∨ J < m - n ∨ (m - n = J ∧ k ≤ m + y))

/-- The carrier: `Fin (k+d-1)`, where `i` stands for `a^(i+1)`. -/
def Mdl (Q : Par) : Type := Fin (Q.k + Q.d - 1)

namespace Mdl

variable (Q : Par)

lemma mul_lt (i j : Mdl Q) :
    red Q.k Q.d ((i : Fin _).val + 1 + ((j : Fin _).val + 1)) - 1 < Q.k + Q.d - 1 := by
  have h1 := red_lt (k := Q.k) (d := Q.d) (e := (i : Fin _).val + 1 + ((j : Fin _).val + 1))
    Q.hk Q.hd
  have h2 := red_le (k := Q.k) (e := (i : Fin _).val + 1 + ((j : Fin _).val + 1)) Q.hd
  have hi := (i : Fin _).isLt
  have hj := (j : Fin _).isLt
  unfold red at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ with h
  · omega
  · have := Nat.mod_lt ((i : Fin _).val + 1 + ((j : Fin _).val + 1) - Q.k)
      (show 0 < Q.d by have := Q.hd; omega)
    omega

instance : Mul (Mdl Q) where
  mul i j := (⟨red Q.k Q.d ((i : Fin _).val + 1 + ((j : Fin _).val + 1)) - 1, mul_lt Q i j⟩ :
    Fin (Q.k + Q.d - 1))

lemma mul_val (i j : Mdl Q) :
    ((i * j : Mdl Q) : Fin _).val + 1 = red Q.k Q.d ((i : Fin _).val + 1 + ((j : Fin _).val + 1)) := by
  show red Q.k Q.d _ - 1 + 1 = _
  have := red_pos (d := Q.d) Q.hk (show 1 ≤ (i : Fin _).val + 1 + ((j : Fin _).val + 1) by omega)
  omega

lemma ext' {i j : Mdl Q} (h : (i : Fin _).val + 1 = (j : Fin _).val + 1) : i = j := by
  apply Fin.ext; omega

instance : Semigroup (Mdl Q) where
  mul_assoc x y z := by
    apply ext'
    rw [mul_val, mul_val, mul_val, mul_val, red_add]
    rw [show (x : Fin _).val + 1 + red Q.k Q.d ((y : Fin _).val + 1 + ((z : Fin _).val + 1))
        = red Q.k Q.d ((y : Fin _).val + 1 + ((z : Fin _).val + 1)) + ((x : Fin _).val + 1) by ring,
      red_add]
    congr 1; ring

lemma mul_comm' (x y : Mdl Q) : x * y = y * x := by
  apply ext'; rw [mul_val, mul_val]; congr 1; ring

/-- The order: `i ≤ j` iff `i = j` or the exponents are related. -/
instance : PartialOrder (Mdl Q) where
  le i j := i = j ∨ Rn Q.k Q.d Q.c Q.J Q.y ((i : Fin _).val + 1) ((j : Fin _).val + 1)
  le_refl i := Or.inl rfl
  le_trans i j l := by
    rintro (rfl | h1) (rfl | h2)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · right
      obtain ⟨a1, a2, a3, a4, a5⟩ := h1
      obtain ⟨b1, b2, b3, b4, b5⟩ := h2
      refine ⟨a1, a2, by omega, ?_, ?_⟩
      · have : (l : Fin _).val + 1 - ((i : Fin _).val + 1)
            = ((l : Fin _).val + 1 - ((j : Fin _).val + 1))
              + ((j : Fin _).val + 1 - ((i : Fin _).val + 1)) := by omega
        rw [this]; exact dvd_add b4 a4
      · by_cases hl : Q.k ≤ (l : Fin _).val + 1
        · exact Or.inl hl
        · right; left; rcases a5 with h | h | h <;> omega
  le_antisymm i j := by
    rintro (rfl | h1) (h2 | h2)
    · rfl
    · rfl
    · exact h2.symm
    · exact absurd (lt_trans h1.2.2.1 h2.2.2.1) (lt_irrefl _)

lemma le_def (i j : Mdl Q) :
    i ≤ j ↔ i = j ∨ Rn Q.k Q.d Q.c Q.J Q.y ((i : Fin _).val + 1) ((j : Fin _).val + 1) :=
  Iff.rfl

lemma lt_iff_R (i j : Mdl Q) :
    i < j ↔ Rn Q.k Q.d Q.c Q.J Q.y ((i : Fin _).val + 1) ((j : Fin _).val + 1) := by
  rw [lt_iff_le_and_ne, le_def]
  constructor
  · rintro ⟨h | h, hne⟩
    · exact absurd h hne
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rintro rfl
    exact lt_irrefl _ h.2.2.1

lemma mul_le_mul_right'' (i j z : Mdl Q) (h : i ≤ j) : i * z ≤ j * z := by
  rcases h with rfl | h
  · exact le_refl _
  rw [le_def, mul_val, mul_val]
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  set n := (i : Fin _).val + 1 with hn
  set m := (j : Fin _).val + 1 with hm
  set t := (z : Fin _).val + 1 with ht
  have hd := Q.hd
  have ht1 : 1 ≤ t := by omega
  obtain ⟨q, hq⟩ := h4
  by_cases hnt : n + t < Q.k
  · right
    rw [red_of_lt hnt]
    by_cases hmt : m + t < Q.k
    · rw [red_of_lt hmt]
      refine ⟨by omega, hnt, by omega, ?_, ?_⟩
      · rw [show m + t - (n + t) = m - n by omega, hq]; exact dvd_mul_right _ _
      · rcases h5 with h | h | h
        · omega
        · right; left; omega
        · right; right; omega
    · rw [red_of_ge hmt]
      refine ⟨by omega, hnt, by omega, ?_, Or.inl (by omega)⟩
      have h6 := Nat.mod_add_div (m + t - Q.k) Q.d
      have : Q.k + (m + t - Q.k) % Q.d - (n + t) = Q.d * q - Q.d * ((m + t - Q.k) / Q.d) := by
        omega
      rw [this]
      exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  · left
    apply ext'
    rw [mul_val, mul_val]
    have hmt : ¬ m + t < Q.k := by omega
    rw [red_of_ge hnt, red_of_ge hmt]
    congr 1
    rw [show m + t - Q.k = (n + t - Q.k) + Q.d * q by omega, Nat.add_mul_mod_self_left]

theorem ordered : IsOrdered (Mdl Q) := by
  intro a b c h
  refine ⟨mul_le_mul_right'' Q a b c h, ?_⟩
  rw [mul_comm' Q c a, mul_comm' Q c b]
  exact mul_le_mul_right'' Q a b c h

end Mdl

end DS
