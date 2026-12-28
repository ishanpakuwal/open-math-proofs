import Mathlib

/-!
Hinrichs–Wenzel, "On the non-equivalence of rearranged Walsh and trigonometric
systems in L_p" (Studia Math. 159 (2003); arXiv math/0308091), final remarks:
for a permutation σ of [2^n] = {0, …, 2^n − 1} let
  B_n^σ = {(k, l) ∈ [2^n]^2 : k + l ∈ [2^n], σ(k) ⊕ σ(l) = σ(k + l)},
where ⊕ is digitwise addition mod 2 (`^^^` on ℕ).  They conjecture
#B_n^σ ≤ 3^n for every permutation σ.  We show this fails for every n ≥ 5.
-/

namespace HW

/-- The set `B_n^σ` of the paper. -/
def B (n : ℕ) (σ : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)).filter
    (fun p => p.1 + p.2 < 2 ^ n ∧ σ p.1 ^^^ σ p.2 = σ (p.1 + p.2))

/-- `σ` is a permutation of `[2^n]`. -/
def IsPerm (n : ℕ) (σ : ℕ → ℕ) : Prop := Set.BijOn σ (Set.Iio (2 ^ n)) (Set.Iio (2 ^ n))

/-- The conjecture, as stated. -/
def Conjecture : Prop := ∀ n : ℕ, ∀ σ : ℕ → ℕ, IsPerm n σ → (B n σ).card ≤ 3 ^ n

def l5 : List ℕ := [0, 27, 26, 1, 21, 6, 29, 4, 7, 30, 5, 17, 31, 11, 16, 3, 10, 25, 2, 22,
  24, 12, 23, 14, 13, 20, 15, 28, 8, 19, 18, 9]

/-- The five-bit counterexample. -/
def σ5 (k : ℕ) : ℕ := l5.getD k 0

theorem card_B5 : (B 5 σ5).card = 249 := by decide +kernel

theorem σ5_lt : ∀ k < 32, σ5 k < 32 := by decide +kernel

theorem σ5_inj : ∀ a < 32, ∀ b < 32, σ5 a = σ5 b → a = b := by decide +kernel

theorem σ5_surj : ∀ y < 32, ∃ k < 32, σ5 k = y := by decide +kernel

theorem isPerm_σ5 : IsPerm 5 σ5 := by
  refine ⟨fun k hk => ?_, fun a ha b hb h => σ5_inj a ha b hb h, fun y hy => ?_⟩
  · exact σ5_lt k (by simpa using hk)
  · obtain ⟨k, hk, rfl⟩ := σ5_surj y (by simpa using hy)
    exact ⟨k, by simpa using hk, rfl⟩

/-- Extend by one more binary digit, on which the permutation is the identity. -/
def ext (n : ℕ) (σ : ℕ → ℕ) (x : ℕ) : ℕ := if x < 2 ^ n then σ x else σ (x - 2 ^ n) + 2 ^ n

/-- The counterexamples for all `n ≥ 5`: `τ m` acts on `[2^(m+5)]`. -/
def τ : ℕ → ℕ → ℕ
  | 0 => σ5
  | m + 1 => ext (m + 5) (τ m)

theorem two_pow_add_eq_xor {n x : ℕ} (hx : x < 2 ^ n) : 2 ^ n + x = x ^^^ 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rcases lt_trichotomy i n with h | rfl | h
  · rw [Nat.testBit_two_pow_add_gt h, Nat.testBit_xor, Nat.testBit_two_pow]
    simp [show n ≠ i by omega]
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_xor, Nat.testBit_two_pow_self,
      Nat.testBit_lt_two_pow hx]
    simp
  · have h1 : 2 ^ n + x < 2 ^ i := by
      have : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ] at this; omega
    have h2 : x < 2 ^ i := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) h.le)
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_xor, Nat.testBit_lt_two_pow h2,
      Nat.testBit_two_pow]
    simp [show n ≠ i by omega]

theorem add_two_pow_xor {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (a + 2 ^ n) ^^^ b = (a ^^^ b) + 2 ^ n := by
  rw [add_comm a, two_pow_add_eq_xor ha, add_comm _ (2 ^ n),
    two_pow_add_eq_xor (Nat.xor_lt_two_pow ha hb)]
  rw [Nat.xor_assoc, Nat.xor_comm (2 ^ n) b, ← Nat.xor_assoc]

theorem xor_add_two_pow {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    a ^^^ (b + 2 ^ n) = (a ^^^ b) + 2 ^ n := by
  rw [Nat.xor_comm, add_two_pow_xor hb ha, Nat.xor_comm]

theorem isPerm_ext {n : ℕ} {σ : ℕ → ℕ} (h : IsPerm n σ) : IsPerm (n + 1) (ext n σ) := by
  obtain ⟨hm, hi, hs⟩ := h
  have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  refine ⟨fun x hx => ?_, fun a ha b hb hab => ?_, fun y hy => ?_⟩
  · simp only [Set.mem_Iio] at hx ⊢
    unfold ext
    split_ifs with h1
    · have := hm (show x ∈ Set.Iio (2 ^ n) from h1); simp at this; omega
    · have := hm (show x - 2 ^ n ∈ Set.Iio (2 ^ n) by simp; omega); simp at this; omega
  · simp only [Set.mem_Iio] at ha hb
    unfold ext at hab
    split_ifs at hab with h1 h2 h2
    · exact hi h1 h2 hab
    · have := hm (show a ∈ Set.Iio (2 ^ n) from h1); simp at this; omega
    · have := hm (show b ∈ Set.Iio (2 ^ n) from h2); simp at this; omega
    · have := hi (show a - 2 ^ n ∈ Set.Iio (2 ^ n) by simp; omega)
        (show b - 2 ^ n ∈ Set.Iio (2 ^ n) by simp; omega) (by omega)
      omega
  · simp only [Set.mem_Iio] at hy
    by_cases h1 : y < 2 ^ n
    · obtain ⟨x, hx, rfl⟩ := hs (show y ∈ Set.Iio (2 ^ n) from h1)
      simp at hx
      exact ⟨x, by simp; omega, by simp [ext, hx]⟩
    · obtain ⟨x, hx, hxy⟩ := hs (show y - 2 ^ n ∈ Set.Iio (2 ^ n) by simp; omega)
      simp at hx
      refine ⟨x + 2 ^ n, by simp; omega, ?_⟩
      simp [ext, show ¬ (x + 2 ^ n < 2 ^ n) by omega, hxy]
      omega

/-- Three disjoint copies of `B_n^σ` inside `B_{n+1}^{ext σ}`. -/
theorem card_B_ext {n : ℕ} {σ : ℕ → ℕ} (h : IsPerm n σ) :
    3 * (B n σ).card ≤ (B (n + 1) (ext n σ)).card := by
  have hm := h.mapsTo
  have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  have lt : ∀ x < 2 ^ n, σ x < 2 ^ n := fun x hx => by
    have := hm (show x ∈ Set.Iio (2 ^ n) from hx); simpa using this
  let f0 : ℕ × ℕ ↪ ℕ × ℕ := ⟨fun p => p, fun _ _ h => h⟩
  let f1 : ℕ × ℕ ↪ ℕ × ℕ := ⟨fun p => (p.1 + 2 ^ n, p.2), fun p q h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2⟩
  let f2 : ℕ × ℕ ↪ ℕ × ℕ := ⟨fun p => (p.1, p.2 + 2 ^ n), fun p q h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)⟩
  have mem : ∀ p ∈ B n σ, p.1 < 2 ^ n ∧ p.2 < 2 ^ n ∧ p.1 + p.2 < 2 ^ n ∧
      σ p.1 ^^^ σ p.2 = σ (p.1 + p.2) := by
    intro p hp; simp [B] at hp; exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  have s0 : (B n σ).map f0 ⊆ B (n + 1) (ext n σ) := by
    intro q hq
    rw [Finset.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨h1, h2, h3, h4⟩ := mem p hp
    change p ∈ B (n + 1) (ext n σ)
    rw [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
    simp only [ext]
    rw [if_pos h1, if_pos h2, if_pos h3, h4]
  have s1 : (B n σ).map f1 ⊆ B (n + 1) (ext n σ) := by
    intro q hq
    rw [Finset.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨h1, h2, h3, h4⟩ := mem p hp
    change (p.1 + 2 ^ n, p.2) ∈ B (n + 1) (ext n σ)
    rw [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
    simp only [ext]
    rw [if_neg (by omega), if_pos h2, if_neg (by omega),
      show p.1 + 2 ^ n - 2 ^ n = p.1 by omega, show p.1 + 2 ^ n + p.2 - 2 ^ n = p.1 + p.2 by omega,
      add_two_pow_xor (lt _ h1) (lt _ h2), h4]
  have s2 : (B n σ).map f2 ⊆ B (n + 1) (ext n σ) := by
    intro q hq
    rw [Finset.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨h1, h2, h3, h4⟩ := mem p hp
    change (p.1, p.2 + 2 ^ n) ∈ B (n + 1) (ext n σ)
    rw [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
    simp only [ext]
    rw [if_pos h1, if_neg (by omega), if_neg (by omega),
      show p.2 + 2 ^ n - 2 ^ n = p.2 by omega, show p.1 + (p.2 + 2 ^ n) - 2 ^ n = p.1 + p.2 by omega,
      xor_add_two_pow (lt _ h1) (lt _ h2), h4]
  have d01 : Disjoint ((B n σ).map f0) ((B n σ).map f1) := by
    rw [Finset.disjoint_left]; intro q h0 h1'
    rw [Finset.mem_map] at h0 h1'
    obtain ⟨p, hp, rfl⟩ := h0; obtain ⟨p', hp', he⟩ := h1'
    have := (mem p hp).1; change (p'.1 + 2 ^ n, p'.2) = p at he; rw [Prod.ext_iff] at he; simp at he; omega
  have d02 : Disjoint ((B n σ).map f0) ((B n σ).map f2) := by
    rw [Finset.disjoint_left]; intro q h0 h1'
    rw [Finset.mem_map] at h0 h1'
    obtain ⟨p, hp, rfl⟩ := h0; obtain ⟨p', hp', he⟩ := h1'
    have := (mem p hp).2.1; change (p'.1, p'.2 + 2 ^ n) = p at he; rw [Prod.ext_iff] at he; simp at he; omega
  have d12 : Disjoint ((B n σ).map f1) ((B n σ).map f2) := by
    rw [Finset.disjoint_left]; intro q h0 h1'
    rw [Finset.mem_map] at h0 h1'
    obtain ⟨p, hp, rfl⟩ := h0; obtain ⟨p', hp', he⟩ := h1'
    have := (mem p' hp').1; change (p'.1, p'.2 + 2 ^ n) = (p.1 + 2 ^ n, p.2) at he; rw [Prod.ext_iff] at he; simp at he; omega
  have hu : ((B n σ).map f0 ∪ (B n σ).map f1) ∪ (B n σ).map f2 ⊆ B (n + 1) (ext n σ) :=
    Finset.union_subset (Finset.union_subset s0 s1) s2
  have := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d02, d12⟩),
    Finset.card_union_of_disjoint d01] at this
  simp only [Finset.card_map] at this
  omega

theorem isPerm_τ (m : ℕ) : IsPerm (m + 5) (τ m) := by
  induction m with
  | zero => exact isPerm_σ5
  | succ m ih => exact isPerm_ext ih

theorem card_τ (m : ℕ) : 249 * 3 ^ m ≤ (B (m + 5) (τ m)).card := by
  induction m with
  | zero => simp [τ, card_B5]
  | succ m ih =>
    have := card_B_ext (isPerm_τ m)
    simp only [τ]
    calc 249 * 3 ^ (m + 1) = 3 * (249 * 3 ^ m) := by ring
      _ ≤ 3 * (B (m + 5) (τ m)).card := by omega
      _ ≤ _ := this

/-- For every `n ≥ 5` there is a permutation `σ` of `[2^n]` with `#B_n^σ > 3^n`;
in fact `#B_n^σ ≥ 249 · 3^(n-5) = (249/243) · 3^n`. -/
theorem counterexample (n : ℕ) (hn : 5 ≤ n) :
    ∃ σ : ℕ → ℕ, IsPerm n σ ∧ 249 * 3 ^ (n - 5) ≤ (B n σ).card ∧ 3 ^ n < (B n σ).card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  refine ⟨τ m, isPerm_τ m, by simpa using card_τ m, ?_⟩
  have := card_τ m
  calc 3 ^ (m + 5) = 243 * 3 ^ m := by ring
    _ < 249 * 3 ^ m := by have : 0 < 3 ^ m := by positivity
                          omega
    _ ≤ _ := this

theorem not_conjecture : ¬ Conjecture := by
  intro h
  obtain ⟨σ, hσ, -, hlt⟩ := counterexample 5 le_rfl
  exact absurd (h 5 σ hσ) (not_le.2 hlt)

/-- A permutation of `[2^n]` extended by the identity is a permutation of `ℕ`, as in the
paper (σ is a permutation of `{0, 1, 2, …}`), and `B_n` only sees its values below `2^n`. -/
def extId (n : ℕ) (σ : ℕ → ℕ) (x : ℕ) : ℕ := if x < 2 ^ n then σ x else x

theorem extId_bijective {n : ℕ} {σ : ℕ → ℕ} (h : IsPerm n σ) :
    Function.Bijective (extId n σ) := by
  obtain ⟨hm, hi, hs⟩ := h
  have lt : ∀ x < 2 ^ n, σ x < 2 ^ n := fun x hx => by
    have := hm (show x ∈ Set.Iio (2 ^ n) from hx); simpa using this
  refine ⟨fun a b hab => ?_, fun y => ?_⟩
  · unfold extId at hab
    split_ifs at hab with h1 h2 h2
    · exact hi h1 h2 hab
    · have := lt a h1; omega
    · have := lt b h2; omega
    · exact hab
  · by_cases hy : y < 2 ^ n
    · obtain ⟨x, hx, rfl⟩ := hs (show y ∈ Set.Iio (2 ^ n) from hy)
      exact ⟨x, by simp only [extId]; rw [if_pos (by simpa using hx)]⟩
    · exact ⟨y, by simp only [extId]; rw [if_neg hy]⟩

theorem B_extId (n : ℕ) (σ : ℕ → ℕ) : B n (extId n σ) = B n σ := by
  apply Finset.filter_congr
  intro p hp
  simp only [Finset.mem_product, Finset.mem_range] at hp
  constructor
  · rintro ⟨h3, h4⟩; refine ⟨h3, ?_⟩; simpa [extId, hp.1, hp.2, h3] using h4
  · rintro ⟨h3, h4⟩; refine ⟨h3, ?_⟩; simpa [extId, hp.1, hp.2, h3] using h4

/-- The conjecture with σ a permutation of `ℕ = {0, 1, 2, …}`, as in the paper, fails for
every `n ≥ 5`. -/
theorem counterexample_perm (n : ℕ) (hn : 5 ≤ n) :
    ∃ σ : Equiv.Perm ℕ, 3 ^ n < (B n σ).card := by
  obtain ⟨σ, hσ, -, hlt⟩ := counterexample n hn
  refine ⟨Equiv.ofBijective _ (extId_bijective hσ), ?_⟩
  show 3 ^ n < (B n (extId n σ)).card
  rw [B_extId]; exact hlt

end HW
