import Mathlib

/-!
# Turaev's questions on additive posets

V. Turaev, *Additive posets, CW-complexes, and graphs* (arXiv:1605.07798, European J. Combin. 2018),
Section 13, asks: "1. Are all finite additive posets plain?" and "Does every finite additive poset
have a rank?". We give a 16-element additive poset `P1` that is not plain and has no rank.
-/

namespace AddPoset

/-- the underlying group `(Z/2)^4` -/
abbrev A := Fin 4 → ZMod 2

/-- the vector with binary enc `n` -/
def v (n : ℕ) : A := fun i => if n.testBit i.val then 1 else 0

/-- binary enc of a vector -/
def enc (a : A) : ℕ := (a 0).val + 2 * (a 1).val + 4 * (a 2).val + 8 * (a 3).val

/-- Turaev's axioms (Section 2.1): a partial order with
(∗) b ≤ a, c ≤ a ⇒ b + c ≤ a and (∗∗) a ≤ b, a ≤ c ⇒ a ≤ a + b + c. -/
def IsAdditivePoset (le : A → A → Prop) : Prop :=
  (∀ a, le a a) ∧ (∀ a b, le a b → le b a → a = b) ∧ (∀ a b c, le a b → le b c → le a c) ∧
  (∀ a b c, le b a → le c a → le (b + c) a) ∧ (∀ a b c, le a b → le a c → le a (a + b + c))

/-- plain (Section 8.1): embeds in the additive powerset `2^I` of a finite set `I`
(a group monomorphism `φ` with `a ≤ b ↔ φ a ⊆ φ b`; addition in `2^I` is symmetric difference) -/
def Plain (le : A → A → Prop) : Prop :=
  ∃ (n : ℕ) (φ : A → Finset (Fin n)), (∀ a b, φ (a + b) = symmDiff (φ a) (φ b)) ∧
    Function.Injective φ ∧ ∀ a b, le a b ↔ φ a ⊆ φ b

/-- independence (Section 4.2): `a ≤ a + b` -/
def Indep (le : A → A → Prop) (a b : A) : Prop := le a (a + b)

/-- the alternating sum `∑_{∅ ≠ J ⊆ K} (-1)^(|J|+1) r(∑_{a∈J} a)` -/
def S (r : A → ℕ) (K : Finset A) : ℤ :=
  ∑ J ∈ K.powerset.filter (fun J => J.Nonempty), (-1 : ℤ) ^ (J.card + 1) * (r (∑ a ∈ J, a) : ℤ)

/-- a rank (Section 13, question 2) -/
def IsRank (le : A → A → Prop) (r : A → ℕ) : Prop :=
  (∀ a, r a = 0 ↔ a = 0) ∧ (∀ a b, Indep le a b → r (a + b) = r a + r b) ∧
    ∀ K : Finset A, K.Nonempty → 0 ≤ S r K ∧ (2 : ℤ) ^ (K.card - 1) ∣ S r K

/-! ## The example -/

def rel1 : List (ℕ × ℕ) := [(1, 14), (4, 12), (5, 3), (6, 3), (7, 13), (8, 12), (9, 2), (10, 13), (11, 2), (15, 14)]

/-- `P1`: five lines `{x, y, x+y}` of a spread of PG(3,2), each with `x, y < x + y` -/
def le1 (a b : A) : Prop := a = 0 ∨ a = b ∨ (enc a, enc b) ∈ rel1

instance : DecidableRel le1 := fun a b => by unfold le1; infer_instance

theorem additive1 : IsAdditivePoset le1 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem not_plain1 : ¬ Plain le1 := by
  rintro ⟨n, φ, hφ, hinj, hle⟩
  have h0 : φ 0 = ∅ := by
    have := hφ 0 0; simp only [add_zero, symmDiff_self] at this; exact this
  have hne : φ (v 1) ≠ ∅ := by
    intro h; exact absurd (hinj (h.trans h0.symm)) (by decide)
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  set g : A → Bool := fun x => decide (i ∈ φ x) with hg
  have hadd : ∀ x y, g (x + y) = xor (g x) (g y) := by
    intro x y; simp only [hg, hφ, Finset.mem_symmDiff]
    by_cases hx : i ∈ φ x <;> by_cases hy : i ∈ φ y <;> simp [hx, hy]
  have hord : ∀ x y, le1 x y → g x = true → g y = true := by
    intro x y hxy hx; simp only [hg, decide_eq_true_eq] at hx ⊢; exact (hle x y).1 hxy hx
  have g1 : g (v 1) = true := by simp [hg, hi]
  have h3 : g (v 3) = xor (g (v 1)) (g (v 2)) := by
    rw [show v 3 = v 1 + v 2 by decide]; exact hadd _ _
  have h5 : g (v 5) = xor (g (v 1)) (g (v 4)) := by
    rw [show v 5 = v 1 + v 4 by decide]; exact hadd _ _
  have h6 : g (v 6) = xor (g (v 2)) (g (v 4)) := by
    rw [show v 6 = v 2 + v 4 by decide]; exact hadd _ _
  have h7 : g (v 7) = xor (g (v 1)) (g (v 6)) := by
    rw [show v 7 = v 1 + v 6 by decide]; exact hadd _ _
  have h9 : g (v 9) = xor (g (v 1)) (g (v 8)) := by
    rw [show v 9 = v 1 + v 8 by decide]; exact hadd _ _
  have h10 : g (v 10) = xor (g (v 2)) (g (v 8)) := by
    rw [show v 10 = v 2 + v 8 by decide]; exact hadd _ _
  have h11 : g (v 11) = xor (g (v 1)) (g (v 10)) := by
    rw [show v 11 = v 1 + v 10 by decide]; exact hadd _ _
  have h12 : g (v 12) = xor (g (v 4)) (g (v 8)) := by
    rw [show v 12 = v 4 + v 8 by decide]; exact hadd _ _
  have h13 : g (v 13) = xor (g (v 1)) (g (v 12)) := by
    rw [show v 13 = v 1 + v 12 by decide]; exact hadd _ _
  have h14 : g (v 14) = xor (g (v 2)) (g (v 12)) := by
    rw [show v 14 = v 2 + v 12 by decide]; exact hadd _ _
  have h15 : g (v 15) = xor (g (v 1)) (g (v 14)) := by
    rw [show v 15 = v 1 + v 14 by decide]; exact hadd _ _
  have o1_14 := hord (v 1) (v 14) (by decide)
  have o4_12 := hord (v 4) (v 12) (by decide)
  have o5_3 := hord (v 5) (v 3) (by decide)
  have o6_3 := hord (v 6) (v 3) (by decide)
  have o7_13 := hord (v 7) (v 13) (by decide)
  have o8_12 := hord (v 8) (v 12) (by decide)
  have o9_2 := hord (v 9) (v 2) (by decide)
  have o10_13 := hord (v 10) (v 13) (by decide)
  have o11_2 := hord (v 11) (v 2) (by decide)
  have o15_14 := hord (v 15) (v 14) (by decide)
  clear_value g
  revert g1 h3 h5 h6 h7 h9 h10 h11 h12 h13 h14 h15 o1_14 o4_12 o5_3 o6_3 o7_13 o8_12 o9_2 o10_13
    o11_2 o15_14
  cases g (v 1) <;> cases g (v 2) <;> cases g (v 4) <;> cases g (v 8) <;> simp_all

/-- the alternating sum for a three-element set -/
theorem S_three (r : A → ℕ) (a b c : A) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    S r (insert a (insert b (insert c ∅))) = r a + r b + r c - r (a + b) - r (a + c) - r (b + c)
      + r (a + (b + c)) := by
  have ha : a ∉ insert b (insert c (∅ : Finset A)) := by simp [hab, hac]
  have hb : b ∉ insert c (∅ : Finset A) := by simp [hbc]
  have hc : c ∉ (∅ : Finset A) := by simp
  unfold S
  rw [Finset.sum_filter]
  simp only [Finset.sum_powerset_insert ha, Finset.sum_powerset_insert hb,
    Finset.sum_powerset_insert hc, Finset.powerset_empty, Finset.sum_singleton]
  have hab' : a ∉ insert b (∅ : Finset A) := by simp [hab]
  have hac' : a ∉ insert c (∅ : Finset A) := by simp [hac]
  simp [hb, hab', hac', Finset.card_insert_of_notMem]
  have ha2 : a ∉ ({b, c} : Finset A) := by simp [hab, hac]
  rw [Finset.sum_pair hbc, Finset.sum_pair hac, Finset.sum_pair hab, Finset.card_pair hbc,
    Finset.card_pair hac, Finset.card_pair hab, Finset.sum_insert ha2, Finset.sum_pair hbc,
    Finset.card_insert_of_notMem ha2, Finset.card_pair hbc]
  ring

theorem no_rank1 (r : A → ℕ) : ¬ IsRank le1 r := by
  rintro ⟨h0, hadd, hK⟩
  have pos : ∀ n : ℕ, v n ≠ 0 → (1 : ℤ) ≤ r (v n) := by
    intro n hn; have := (h0 (v n)).not.mpr hn; omega
  have add : ∀ x y, le1 (v x) (v x + v y) → (r (v x + v y) : ℤ) = r (v x) + r (v y) := by
    intro x y h; exact_mod_cast hadd _ _ h
  have K : ∀ x y z, v x ≠ v y → v x ≠ v z → v y ≠ v z →
      0 ≤ (r (v x) : ℤ) + r (v y) + r (v z) - r (v x + v y) - r (v x + v z) - r (v y + v z)
        + r (v x + (v y + v z)) := by
    intro x y z h1 h2 h3
    rw [← S_three r _ _ _ h1 h2 h3]; exact (hK _ (Finset.insert_nonempty _ _)).1
  have k1 := K 6 8 11 (by decide) (by decide) (by decide)
  have k2 := K 6 9 10 (by decide) (by decide) (by decide)
  have k3 := K 6 12 14 (by decide) (by decide) (by decide)
  have k4 := K 7 8 10 (by decide) (by decide) (by decide)
  have k5 := K 7 8 11 (by decide) (by decide) (by decide)
  have a1 := add 1 15 (by decide)
  have a2 := add 4 8 (by decide)
  have a3 := add 5 6 (by decide)
  have a4 := add 7 10 (by decide)
  have a5 := add 9 11 (by decide)
  rw [show v 6 + (v 12 + v 14) = v 4 by decide, show v 6 + (v 8 + v 11) = v 5 by decide, show v 6 + (v 9 + v 10) = v 5 by decide, show v 7 + (v 8 + v 10) = v 5 by decide, show v 7 + (v 8 + v 11) = v 4 by decide, show v 1 + v 15 = v 14 by decide, show v 12 + v 14 = v 2 by decide, show v 4 + v 8 = v 12 by decide, show v 5 + v 6 = v 3 by decide, show v 6 + v 10 = v 12 by decide, show v 6 + v 11 = v 13 by decide, show v 6 + v 12 = v 10 by decide, show v 6 + v 14 = v 8 by decide, show v 6 + v 8 = v 14 by decide, show v 6 + v 9 = v 15 by decide, show v 7 + v 10 = v 13 by decide, show v 7 + v 11 = v 12 by decide, show v 7 + v 8 = v 15 by decide, show v 8 + v 10 = v 2 by decide, show v 8 + v 11 = v 3 by decide, show v 9 + v 10 = v 3 by decide, show v 9 + v 11 = v 2 by decide] at *
  have p1 := pos 1 (by decide)
  have p2 := pos 2 (by decide)
  have p3 := pos 3 (by decide)
  have p4 := pos 4 (by decide)
  have p5 := pos 5 (by decide)
  have p6 := pos 6 (by decide)
  have p7 := pos 7 (by decide)
  have p8 := pos 8 (by decide)
  have p9 := pos 9 (by decide)
  have p10 := pos 10 (by decide)
  have p11 := pos 11 (by decide)
  have p12 := pos 12 (by decide)
  have p13 := pos 13 (by decide)
  have p14 := pos 14 (by decide)
  have p15 := pos 15 (by decide)
  linarith


/-! ## Ranks from linear forms -/

def dot (f x : A) : ZMod 2 := ∑ i, f i * x i
def ind (f : A) (x : A) : ℕ := if dot f x = 1 then 1 else 0
def chi (f : A) (x : A) : ℤ := if dot f x = 1 then -1 else 1

theorem dot_add (f x y : A) : dot f (x + y) = dot f x + dot f y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem chi_add (f x y : A) : chi f (x + y) = chi f x * chi f y := by
  unfold chi; rw [dot_add]
  generalize dot f x = s; generalize dot f y = t
  revert s t; decide

theorem chi_sum (f : A) (J : Finset A) : chi f (∑ a ∈ J, a) = ∏ a ∈ J, chi f a := by
  induction J using Finset.induction_on with
  | empty => simp [chi, dot]
  | insert a J ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

theorem two_ind (f x : A) : (2 : ℤ) * ind f x = 1 - chi f x := by
  unfold ind chi; split_ifs <;> norm_num

theorem S_ind (f : A) (K : Finset A) (hK : K.Nonempty) :
    2 * S (ind f) K = ∏ a ∈ K, (1 - chi f a) := by
  have hprod : ∏ a ∈ K, (1 - chi f a) = ∑ J ∈ K.powerset, (-1 : ℤ) ^ J.card * chi f (∑ a ∈ J, a) := by
    rw [show (fun a => 1 - chi f a) = (fun a => -chi f a + 1) from funext fun a => by ring,
      Finset.prod_add]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.prod_const_one, mul_one, chi_sum, Finset.prod_neg]
  have hzero : ∑ J ∈ K.powerset, (-1 : ℤ) ^ J.card = 0 := by
    rw [Finset.sum_powerset_neg_one_pow_card]; simp [hK.ne_empty]
  unfold S
  rw [Finset.sum_filter, Finset.mul_sum, hprod]
  have key : ∀ J ∈ K.powerset, (2 : ℤ) * (if J.Nonempty then (-1) ^ (J.card + 1) * (ind f (∑ a ∈ J, a) : ℤ) else 0)
      = (-1) ^ J.card * chi f (∑ a ∈ J, a) - (-1) ^ J.card := by
    intro J _
    split_ifs with hJ
    · rw [pow_succ]; have := two_ind f (∑ a ∈ J, a); linear_combination (-(-1 : ℤ) ^ J.card) * this
    · rw [Finset.not_nonempty_iff_eq_empty] at hJ; subst hJ; simp [chi, dot]
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, hzero, sub_zero]

theorem prod_val (f : A) (K : Finset A) :
    ∏ a ∈ K, (1 - chi f a) = if ∀ a ∈ K, dot f a = 1 then 2 ^ K.card else 0 := by
  split_ifs with h
  · rw [Finset.prod_congr rfl (fun a ha => by rw [show chi f a = -1 by simp [chi, h a ha]]),
      Finset.prod_const]; norm_num
  · push Not at h; obtain ⟨a, ha, hne⟩ := h
    exact Finset.prod_eq_zero ha (by simp [chi, hne])

/-- a sum of indicator functions of linear forms satisfies the alternating-sum conditions -/
theorem S_sum (F : List A) (K : Finset A) (hK : K.Nonempty) :
    0 ≤ S (fun x => (F.map (fun f => ind f x)).sum) K ∧
      (2 : ℤ) ^ (K.card - 1) ∣ S (fun x => (F.map (fun f => ind f x)).sum) K := by
  have lin : ∀ F : List A, S (fun x => (F.map (fun f => ind f x)).sum) K
      = (F.map (fun f => S (ind f) K)).sum := by
    intro F; induction F with
    | nil => simp [S]
    | cons f F ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [← ih]; unfold S; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_; push_cast; ring
  have one : ∀ f, 0 ≤ S (ind f) K ∧ (2 : ℤ) ^ (K.card - 1) ∣ S (ind f) K := by
    intro f
    have h2 := S_ind f K hK; rw [prod_val] at h2
    have hc : 1 ≤ K.card := Finset.card_pos.mpr hK
    split_ifs at h2
    · have : S (ind f) K = 2 ^ (K.card - 1) := by
        have e : (2 : ℤ) ^ K.card = 2 * 2 ^ (K.card - 1) := by
          rw [← pow_succ']; congr 1; omega
        linarith
      rw [this]; exact ⟨by positivity, dvd_refl _⟩
    · have : S (ind f) K = 0 := by linarith
      rw [this]; exact ⟨le_refl _, dvd_zero _⟩
  rw [lin]
  induction F with
  | nil => simp
  | cons f F ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ⟨add_nonneg (one f).1 ih.1, dvd_add (one f).2 ih.2⟩


/-! ## Second example: a rank but not plain -/

def rel2 : List (ℕ × ℕ) := [(1, 8), (4, 2), (6, 2), (7, 13), (9, 8), (10, 13)]

/-- `P2`: three lines `{x, y, x+y}` with `x, y < x + y` -/
def le2 (a b : A) : Prop := a = 0 ∨ a = b ∨ (enc a, enc b) ∈ rel2

instance : DecidableRel le2 := fun a b => by unfold le2; infer_instance

theorem additive2 : IsAdditivePoset le2 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- the six order-preserving linear forms of `P2` -/
def F2 : List A := [v 6, v 8, v 10, v 11, v 14, v 15]

def r2 (x : A) : ℕ := (F2.map (fun f => ind f x)).sum

theorem rank2 : IsRank le2 r2 := by
  refine ⟨by decide, ?_, fun K hK => S_sum F2 K hK⟩
  unfold Indep; decide

theorem not_plain2 : ¬ Plain le2 := by
  rintro ⟨n, φ, hφ, hinj, hle⟩
  have hns : ¬ φ (v 1) ⊆ φ (v 2) := fun h => absurd ((hle _ _).2 h) (by decide)
  obtain ⟨i, hi1, hi2⟩ := Finset.not_subset.mp hns
  set g : A → Bool := fun x => decide (i ∈ φ x) with hg
  have hadd : ∀ x y, g (x + y) = xor (g x) (g y) := by
    intro x y; simp only [hg, hφ, Finset.mem_symmDiff]
    by_cases hx : i ∈ φ x <;> by_cases hy : i ∈ φ y <;> simp [hx, hy]
  have hord : ∀ x y, le2 x y → g x = true → g y = true := by
    intro x y hxy hx; simp only [hg, decide_eq_true_eq] at hx ⊢; exact (hle x y).1 hxy hx
  have g1 : g (v 1) = true := by simp [hg, hi1]
  have g2 : g (v 2) = false := by simp [hg, hi2]
  have h3 : g (v 3) = xor (g (v 1)) (g (v 2)) := by
    rw [show v 3 = v 1 + v 2 by decide]; exact hadd _ _
  have h5 : g (v 5) = xor (g (v 1)) (g (v 4)) := by
    rw [show v 5 = v 1 + v 4 by decide]; exact hadd _ _
  have h6 : g (v 6) = xor (g (v 2)) (g (v 4)) := by
    rw [show v 6 = v 2 + v 4 by decide]; exact hadd _ _
  have h7 : g (v 7) = xor (g (v 1)) (g (v 6)) := by
    rw [show v 7 = v 1 + v 6 by decide]; exact hadd _ _
  have h9 : g (v 9) = xor (g (v 1)) (g (v 8)) := by
    rw [show v 9 = v 1 + v 8 by decide]; exact hadd _ _
  have h10 : g (v 10) = xor (g (v 2)) (g (v 8)) := by
    rw [show v 10 = v 2 + v 8 by decide]; exact hadd _ _
  have h11 : g (v 11) = xor (g (v 1)) (g (v 10)) := by
    rw [show v 11 = v 1 + v 10 by decide]; exact hadd _ _
  have h12 : g (v 12) = xor (g (v 4)) (g (v 8)) := by
    rw [show v 12 = v 4 + v 8 by decide]; exact hadd _ _
  have h13 : g (v 13) = xor (g (v 1)) (g (v 12)) := by
    rw [show v 13 = v 1 + v 12 by decide]; exact hadd _ _
  have h14 : g (v 14) = xor (g (v 2)) (g (v 12)) := by
    rw [show v 14 = v 2 + v 12 by decide]; exact hadd _ _
  have h15 : g (v 15) = xor (g (v 1)) (g (v 14)) := by
    rw [show v 15 = v 1 + v 14 by decide]; exact hadd _ _
  have o1_8 := hord (v 1) (v 8) (by decide)
  have o4_2 := hord (v 4) (v 2) (by decide)
  have o6_2 := hord (v 6) (v 2) (by decide)
  have o7_13 := hord (v 7) (v 13) (by decide)
  have o9_8 := hord (v 9) (v 8) (by decide)
  have o10_13 := hord (v 10) (v 13) (by decide)
  clear_value g
  revert g1 g2 h3 h5 h6 h7 h9 h10 h11 h12 h13 h14 h15 o1_8 o4_2 o6_2 o7_13 o9_8 o10_13
  cases g (v 1) <;> cases g (v 2) <;> cases g (v 4) <;> cases g (v 8) <;> simp_all

/-- Answers to Turaev's questions (Section 13): (1) a finite additive poset need not be plain;
(2) need not have a rank; (3) having a rank does not make it plain. -/
theorem answer :
    (IsAdditivePoset le1 ∧ ¬ Plain le1 ∧ ∀ r, ¬ IsRank le1 r) ∧
    (IsAdditivePoset le2 ∧ IsRank le2 r2 ∧ ¬ Plain le2) :=
  ⟨⟨additive1, not_plain1, no_rank1⟩, ⟨additive2, rank2, not_plain2⟩⟩

end AddPoset

#print axioms AddPoset.answer
