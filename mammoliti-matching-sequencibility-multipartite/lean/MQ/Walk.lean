import Mathlib
open Finset

namespace MQ

section Walk
variable (S : Finset ℕ)

/-- number of pair steps among the first `p` steps of the walk -/
def lb : ℕ → ℕ
  | 0 => 0
  | p+1 => lb p + if p + lb p + 1 ∈ S then 1 else 0

/-- step `p` is a pair step -/
def IsPair (p : ℕ) : Prop := p + lb S p + 1 ∈ S

instance : DecidablePred (IsPair S) := fun p => by unfold IsPair; infer_instance

lemma lb_zero : lb S 0 = 0 := rfl

lemma lb_succ_pair {p : ℕ} (h : IsPair S p) : lb S (p+1) = lb S p + 1 := by
  have h' : p + lb S p + 1 ∈ S := h
  show lb S p + (if p + lb S p + 1 ∈ S then 1 else 0) = _
  simp [h']

lemma lb_succ_inf {p : ℕ} (h : ¬ IsPair S p) : lb S (p+1) = lb S p := by
  have h' : p + lb S p + 1 ∉ S := h
  show lb S p + (if p + lb S p + 1 ∈ S then 1 else 0) = _
  simp [h']

lemma lb_succ_le (p : ℕ) : lb S (p+1) ≤ lb S p + 1 := by
  by_cases h : IsPair S p
  · rw [lb_succ_pair S h]
  · rw [lb_succ_inf S h]; omega

lemma lb_mono {p q : ℕ} (h : p ≤ q) : lb S p ≤ lb S q := by
  have hm : Monotone (lb S) := monotone_nat_of_le_succ (fun m => by
    by_cases h : IsPair S m
    · rw [lb_succ_pair S h]; omega
    · rw [lb_succ_inf S h])
  exact hm h

lemma lb_le (p : ℕ) : lb S p ≤ p := by
  induction p with
  | zero => simp [lb_zero]
  | succ p ih => have := lb_succ_le S p; omega

lemma cnt_succ (x : ℕ) :
    (S.filter (· ≤ x+1)).card = (S.filter (· ≤ x)).card + if x+1 ∈ S then 1 else 0 := by
  split_ifs with h
  · have : S.filter (· ≤ x+1) = insert (x+1) (S.filter (· ≤ x)) := by
      ext y; simp only [mem_filter, mem_insert]; constructor
      · rintro ⟨hy, hle⟩; by_cases hyx : y = x+1
        · left; exact hyx
        · right; exact ⟨hy, by omega⟩
      · rintro (rfl | ⟨hy, hle⟩)
        · exact ⟨h, le_refl _⟩
        · exact ⟨hy, by omega⟩
    rw [this, card_insert_of_notMem]; simp
  · have : S.filter (· ≤ x+1) = S.filter (· ≤ x) := by
      ext y; simp only [mem_filter]; constructor
      · rintro ⟨hy, hle⟩
        refine ⟨hy, ?_⟩
        by_contra hc
        have : y = x+1 := by omega
        exact h (this ▸ hy)
      · rintro ⟨hy, hle⟩; exact ⟨hy, by omega⟩
    rw [this]; simp

variable {S}

/-- invariant of the walk -/
lemma invariant (h0 : 0 ∉ S) (hc : ∀ v ∈ S, v + 1 ∉ S) (p : ℕ) :
    p + lb S p ∉ S ∧ lb S p = (S.filter (· ≤ p + lb S p)).card := by
  induction p with
  | zero =>
    refine ⟨by simpa [lb_zero] using h0, ?_⟩
    simp only [lb_zero, add_zero]
    symm; rw [card_eq_zero, filter_eq_empty_iff]
    intro x hx hle
    have hx0 : x = 0 := by omega
    exact h0 (hx0 ▸ hx)
  | succ p ih =>
    obtain ⟨hnot, hcnt⟩ := ih
    by_cases hp : IsPair S p
    · rw [lb_succ_pair S hp]
      have hp' : p + lb S p + 1 ∈ S := hp
      have h2 : p + lb S p + 2 ∉ S := hc _ hp'
      refine ⟨by rw [show p + 1 + (lb S p + 1) = p + lb S p + 2 by omega]; exact h2, ?_⟩
      rw [show p + 1 + (lb S p + 1) = (p + lb S p + 1) + 1 by omega, cnt_succ, cnt_succ,
        if_pos hp', if_neg (by rw [show p + lb S p + 1 + 1 = p + lb S p + 2 by omega]; exact h2)]
      omega
    · rw [lb_succ_inf S hp]
      have hp' : p + lb S p + 1 ∉ S := hp
      refine ⟨by rw [show p + 1 + lb S p = p + lb S p + 1 by omega]; exact hp', ?_⟩
      rw [show p + 1 + lb S p = (p + lb S p) + 1 by omega, cnt_succ, if_neg hp']
      omega

/-- the value `c p = p + lb p` is strictly increasing -/
lemma c_succ (p : ℕ) : p + lb S p < (p+1) + lb S (p+1) := by
  have := lb_mono S (show p ≤ p + 1 by omega); omega

lemma c_strict {p q : ℕ} (h : p < q) : p + lb S p < q + lb S q := by
  have := lb_mono S h.le; omega

lemma card_le_filter_add (hsub : ∀ v ∈ S, v < d) (c : ℕ) (hcd : c + 1 ≤ d) :
    S.card ≤ (S.filter (· ≤ c)).card + (d - 1 - c) := by
  have hS : S ⊆ S.filter (· ≤ c) ∪ Ioc c (d-1) := by
    intro v hv; simp only [mem_union, mem_filter, mem_Ioc]
    have := hsub v hv
    by_cases h : v ≤ c
    · left; exact ⟨hv, h⟩
    · right; omega
  calc S.card ≤ (S.filter (· ≤ c) ∪ Ioc c (d-1)).card := card_le_card hS
    _ ≤ (S.filter (· ≤ c)).card + (Ioc c (d-1)).card := card_union_le _ _
    _ = _ := by rw [Nat.card_Ioc]

/-- end of the walk -/
lemma c_end (h0 : 0 ∉ S) (hc : ∀ v ∈ S, v + 1 ∉ S) (hsub : ∀ v ∈ S, v < d)
    (k : ℕ) (hcard : S.card + k = d) : k + lb S k = d := by
  obtain ⟨_, hcnt⟩ := invariant h0 hc k
  by_cases hlt : k + lb S k + 1 ≤ d
  · have := card_le_filter_add hsub (k + lb S k) hlt
    omega
  · have hall : S.filter (· ≤ k + lb S k) = S := by
      apply filter_true_of_mem; intro v hv; have := hsub v hv; omega
    rw [hall] at hcnt; omega

lemma lb_end (h0 : 0 ∉ S) (hc : ∀ v ∈ S, v + 1 ∉ S) (hsub : ∀ v ∈ S, v < d)
    (k : ℕ) (hcard : S.card + k = d) : lb S k = S.card := by
  have := c_end h0 hc hsub k hcard; omega

lemma c_lt (h0 : 0 ∉ S) (hc : ∀ v ∈ S, v + 1 ∉ S) (hsub : ∀ v ∈ S, v < d)
    (k : ℕ) (hcard : S.card + k = d) {p : ℕ} (hp : p < k) : p + lb S p < d := by
  have := c_end h0 hc hsub k hcard; have := c_strict (S := S) hp; omega

/-- every element of `S` is the value of a pair step -/
lemma cover_S (h0 : 0 ∉ S) (hc : ∀ v ∈ S, v + 1 ∉ S) (hsub : ∀ v ∈ S, v < d)
    (k : ℕ) (hcard : S.card + k = d) {v : ℕ} (hv : v ∈ S) :
    ∃ p < k, IsPair S p ∧ p + lb S p + 1 = v := by
  have hend := c_end h0 hc hsub k hcard
  have hvd := hsub v hv
  have hex : ∃ q, v ≤ q + lb S q := ⟨k, by omega⟩
  let q := Nat.find hex
  have hq : v ≤ q + lb S q := Nat.find_spec hex
  have hq0 : q ≠ 0 := by
    intro h; have := hq; rw [h, lb_zero] at this
    have : v = 0 := by omega
    exact h0 (this ▸ hv)
  obtain ⟨p, hpq⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have hpv : p + lb S p < v := by
    have := Nat.find_min hex (show p < q by omega); omega
  have hqk : q ≤ k := Nat.find_min' hex (by omega)
  refine ⟨p, by omega, ?_⟩
  have hinv := (invariant h0 hc (p+1)).1
  rw [← hpq] at hinv
  by_cases hp : IsPair S p
  · refine ⟨hp, ?_⟩
    have h1 := lb_succ_pair S hp
    rw [← hpq] at h1
    by_contra hne
    have : v = q + lb S q := by omega
    exact hinv (this ▸ hv)
  · exfalso
    have h1 := lb_succ_inf S hp
    rw [← hpq] at h1
    have : v = q + lb S q := by omega
    exact hinv (this ▸ hv)

lemma lb_le_add (p j : ℕ) : lb S (p + j) ≤ lb S p + j := by
  induction j with
  | zero => simp
  | succ j ih => have := lb_succ_le S (p + j); rw [← add_assoc]; omega

/-- infinity indices -/
lemma inf_idx_strict {p q : ℕ} (hp : ¬ IsPair S p) (hpq : p < q) :
    p - lb S p < q - lb S q := by
  have h1 := lb_succ_inf S hp
  have h2 := lb_le_add (S := S) (p+1) (q - (p+1))
  rw [show p + 1 + (q - (p+1)) = q by omega] at h2
  have h3 := lb_le S p
  have h4 := lb_le S q
  omega

lemma pair_idx_strict {p q : ℕ} (hp : IsPair S p) (hpq : p < q) :
    lb S p + 1 ≤ lb S q := by
  have h1 := lb_succ_pair S hp
  have h2 := lb_mono S (show p + 1 ≤ q by omega)
  omega

lemma cover_inf (k : ℕ) {a : ℕ} (ha : a + lb S k < k) :
    ∃ p < k, ¬ IsPair S p ∧ p - lb S p = a := by
  have hex : ∃ q, a < q - lb S q := ⟨k, by omega⟩
  let q := Nat.find hex
  have hq : a < q - lb S q := Nat.find_spec hex
  have hq0 : q ≠ 0 := by intro h; rw [h] at hq; simp [lb_zero] at hq
  obtain ⟨p, hpq⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have hpa : p - lb S p ≤ a := by
    have := Nat.find_min hex (show p < q by omega); omega
  have hqk : q ≤ k := Nat.find_min' hex (by omega)
  refine ⟨p, by omega, ?_⟩
  have hl := lb_le S p
  by_cases hp : IsPair S p
  · exfalso; have h1 := lb_succ_pair S hp
    have hq' := hq; rw [hpq, h1] at hq'; omega
  · have h1 := lb_succ_inf S hp
    have hq' := hq; rw [hpq, h1] at hq'
    exact ⟨hp, by omega⟩

end Walk
end MQ
