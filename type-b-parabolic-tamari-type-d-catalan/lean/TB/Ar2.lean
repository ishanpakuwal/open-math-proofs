import TB.Ar

namespace TB

open Finset

theorem sum_SB (m : ℕ) (f : Bool × ℕ × ℕ → ℕ) :
    ∑ d ∈ SB m, f d = ∑ p ∈ range (m+2) ×ˢ range (m+1), (f (true, p.1, p.2) + f (false, p.1, p.2)) := by
  unfold SB
  rw [Finset.sum_product, Fintype.sum_bool, ← Finset.sum_add_distrib]

theorem sum_boole' {s : Finset (ℕ × ℕ)} (g : ℕ × ℕ → ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ∑ p ∈ s, g p * (if P p then 1 else 0) = ∑ p ∈ s.filter P, g p := by
  rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp

/-- a sum over a filtered box equals a sum over a set `T` that contains it, when
`g` vanishes on the rest of `T` -/
theorem sum_filter_eq {s T : Finset (ℕ × ℕ)} (g : ℕ × ℕ → ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (h1 : ∀ p ∈ s, P p → p ∈ T) (h2 : ∀ p ∈ T, p ∉ s → g p = 0) (h3 : ∀ p ∈ T, p ∈ s → P p) :
    ∑ p ∈ s.filter P, g p = ∑ p ∈ T, g p := by
  apply Finset.sum_subset
  · intro p hp; simp only [Finset.mem_filter] at hp; exact h1 p hp.1 hp.2
  · intro p hpT hp
    by_cases hs : p ∈ s
    · exact absurd (Finset.mem_filter.mpr ⟨hs, h3 p hpT hs⟩) hp
    · exact h2 p hpT hs

macro "hTtac" : tactic => `(tactic| (
  rintro ⟨a, b⟩ hp
  simp only [Finset.mem_product, Finset.mem_range] at hp
  split_ifs <;> simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton, Finset.mem_range,
    Prod.mk.injEq, Finset.notMem_empty, iff_false, not_and, Bool.false_eq_true, false_and,
    true_and, Bool.true_eq_false, and_false, reduceCtorEq] <;>
  first | omega | (constructor <;> intro <;> omega) | (simp_all <;> omega) | skip))

theorem sum_ite_prod {X : Finset ℕ} {k : ℕ} {h : Prop} [Decidable h] (g : ℕ × ℕ → ℕ) :
    ∑ p ∈ (if h then X ×ˢ {k} else ∅), g p = if h then ∑ l ∈ X, g (l, k) else 0 := by
  split_ifs <;> simp [Finset.sum_product]

theorem sum_ite_pt {q : ℕ × ℕ} {h : Prop} [Decidable h] (g : ℕ × ℕ → ℕ) :
    ∑ p ∈ (if h then {q} else ∅), g p = if h then g q else 0 := by
  split_ifs <;> simp

theorem sum_term {m : ℕ} (g : ℕ × ℕ → ℕ)
    (hg : ∀ p, p ∉ range (m+2) ×ˢ range (m+1) → g p = 0) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (T : Finset (ℕ × ℕ)) (hT : ∀ p ∈ range (m+2) ×ˢ range (m+1), (P p ↔ p ∈ T)) :
    ∑ p ∈ range (m+2) ×ˢ range (m+1), g p * (if P p then 1 else 0) = ∑ p ∈ T, g p := by
  rw [sum_boole']
  apply sum_filter_eq
  · intro p hp hP; exact (hT p hp).mp hP
  · intro p _ hp; exact hg p hp
  · intro p hpT hp; exact (hT p hp).mpr hpT

theorem R_tt (t l c l' c' : ℕ) : R t (true, l, c) (true, l', c') =
    (if l' = l + 1 ∧ c' = c then 1 else 0) + (if 2 ≤ l' ∧ l' ≤ l ∧ c' = c + 1 then 1 else 0) := by
  simp [R]
theorem R_ft (t l c l' c' : ℕ) : R t (false, l, c) (true, l', c') = (if l' = 2 ∧ c' = c then 1 else 0) := by
  simp [R]
theorem R_tf (t l c l' c' : ℕ) : R t (true, l, c) (false, l', c') =
    (if t = 0 ∧ l' = 2 ∧ c' = c + 1 then 1 else 0) := by
  simp [R]
theorem R_ff (t l c l' c' : ℕ) : R t (false, l, c) (false, l', c') =
    (if 2 ≤ l' ∧ l' ≤ l ∧ c' = c then 1 else 0) + (if l' = l + 1 ∧ c' = c + 1 then 1 else 0) := by
  simp [R]

theorem supp_box {m : ℕ} {G : Bool × ℕ × ℕ → ℕ} (hG : ∀ d, G d ≠ 0 → d ∈ SB m) (y : Bool) :
    ∀ p, p ∉ range (m+2) ×ˢ range (m+1) → G (y, p.1, p.2) = 0 := by
  intro p hp
  by_contra h
  have := hG _ h
  simp only [SB, Finset.mem_product, Finset.mem_univ, true_and] at this hp
  exact hp this

theorem sumR_Y {m : ℕ} {G : Bool × ℕ × ℕ → ℕ} (hG : ∀ d, G d ≠ 0 → d ∈ SB m) (t l' c' : ℕ) :
    ∑ d ∈ SB m, G d * R t d (true, l', c') =
      (if 1 ≤ l' then G (true, l' - 1, c') else 0) +
      (if 2 ≤ l' ∧ 1 ≤ c' then ∑ l ∈ Ico l' (m+2), G (true, l, c' - 1) else 0) +
      (if l' = 2 then ∑ l ∈ range (m+2), G (false, l, c') else 0) := by
  rw [sum_SB]
  simp only [R_tt, R_ft, mul_add, Finset.sum_add_distrib]
  have h1 := supp_box hG true
  have h0 := supp_box hG false
  rw [sum_term (fun p => G (true, p.1, p.2)) h1 (fun p => l' = p.1 + 1 ∧ c' = p.2)
      (if 1 ≤ l' then {(l' - 1, c')} else ∅) (by hTtac),
    sum_term (fun p => G (true, p.1, p.2)) h1 (fun p => 2 ≤ l' ∧ l' ≤ p.1 ∧ c' = p.2 + 1)
      (if 2 ≤ l' ∧ 1 ≤ c' then Ico l' (m+2) ×ˢ {c' - 1} else ∅) (by hTtac),
    sum_term (fun p => G (false, p.1, p.2)) h0 (fun p => l' = 2 ∧ c' = p.2)
      (if l' = 2 then range (m+2) ×ˢ {c'} else ∅) (by hTtac)]
  rw [sum_ite_pt, sum_ite_prod, sum_ite_prod]

theorem sumR_X {m : ℕ} {G : Bool × ℕ × ℕ → ℕ} (hG : ∀ d, G d ≠ 0 → d ∈ SB m) (t l' c' : ℕ) :
    ∑ d ∈ SB m, G d * R t d (false, l', c') =
      (if t = 0 ∧ l' = 2 ∧ 1 ≤ c' then ∑ l ∈ range (m+2), G (true, l, c' - 1) else 0) +
      (if 2 ≤ l' then ∑ l ∈ Ico l' (m+2), G (false, l, c') else 0) +
      (if 1 ≤ l' ∧ 1 ≤ c' then G (false, l' - 1, c' - 1) else 0) := by
  rw [sum_SB]
  simp only [R_tf, R_ff, mul_add, Finset.sum_add_distrib]
  have h1 := supp_box hG true
  have h0 := supp_box hG false
  rw [sum_term (fun p => G (true, p.1, p.2)) h1 (fun p => t = 0 ∧ l' = 2 ∧ c' = p.2 + 1)
      (if t = 0 ∧ l' = 2 ∧ 1 ≤ c' then range (m+2) ×ˢ {c' - 1} else ∅) (by hTtac),
    sum_term (fun p => G (false, p.1, p.2)) h0 (fun p => 2 ≤ l' ∧ l' ≤ p.1 ∧ c' = p.2)
      (if 2 ≤ l' then Ico l' (m+2) ×ˢ {c'} else ∅) (by hTtac),
    sum_term (fun p => G (false, p.1, p.2)) h0 (fun p => l' = p.1 + 1 ∧ c' = p.2 + 1)
      (if 1 ≤ l' ∧ 1 ≤ c' then {(l' - 1, c' - 1)} else ∅) (by hTtac)]
  rw [sum_ite_pt, sum_ite_prod, sum_ite_prod]
  simp only [add_assoc]

theorem sum_root {m : ℕ} {G : Bool × ℕ × ℕ → ℕ} (hG : ∀ d, G d ≠ 0 → d ∈ SB m) (y' : Bool) (l' c' : ℕ) :
    ∑ d ∈ SB m, G d * (if rootv d = (y', l', c') then 1 else 0) =
      if y' = false ∧ l' = 1 then
        ∑ l ∈ range (m+2), G (false, l, c') +
          (if 1 ≤ c' then ∑ l ∈ range (m+2), G (true, l, c' - 1) else 0)
      else 0 := by
  rw [sum_SB]
  simp only [rootv, Finset.sum_add_distrib, Prod.mk.injEq, ite_true, ite_false, Bool.false_eq_true, add_zero, ↓reduceIte]
  have h1 := supp_box hG true
  have h0 := supp_box hG false
  rw [sum_term (fun p => G (true, p.1, p.2)) h1 (fun p => false = y' ∧ 1 = l' ∧ p.2 + 1 = c')
      (if y' = false ∧ l' = 1 ∧ 1 ≤ c' then range (m+2) ×ˢ {c' - 1} else ∅) (by cases y' <;> hTtac),
    sum_term (fun p => G (false, p.1, p.2)) h0 (fun p => false = y' ∧ 1 = l' ∧ p.2 = c')
      (if y' = false ∧ l' = 1 then range (m+2) ×ˢ {c'} else ∅) (by cases y' <;> hTtac)]
  rw [sum_ite_prod, sum_ite_prod]
  by_cases h : y' = false ∧ l' = 1
  · rw [if_pos h, if_pos h, add_comm]; congr 1
    by_cases hc : 1 ≤ c'
    · rw [if_pos ⟨h.1, h.2, hc⟩, if_pos hc]
    · rw [if_neg (fun h' => hc h'.2.2), if_neg hc]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg h]

/-! partial sums of the closed forms, by downward induction on the lower end -/

theorem ico_down (f S : ℕ → ℕ) (N g0 : ℕ) (hN : S N = 0)
    (hstep : ∀ g, g0 ≤ g → g < N → S g = f g + S (g+1)) :
    ∀ g, g0 ≤ g → g ≤ N → ∑ l ∈ Ico g N, f l = S g := by
  intro g hg hgN
  obtain ⟨k, hk⟩ : ∃ k, N = g + k := ⟨N - g, by omega⟩
  induction k generalizing g with
  | zero => subst hk; simp [hN]
  | succ k ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), ih (g+1) (by omega) (by omega) (by omega),
      hstep g hg (by omega)]

theorem pascal (n k : ℕ) : (n+1).choose (k+1) = n.choose k + n.choose (k+1) := Nat.choose_succ_succ' n k

/-- `Y` partial sums, `t ≥ 1` -/
theorem SYg {t a : ℕ} (ht : 1 ≤ t) (c : ℕ) : ∀ g, 2 ≤ g → g ≤ t + a + 2 →
    ∑ l ∈ Ico g (t + a + 2), FY (t + a) t l (c+1) =
      if g ≤ a + 1 then (a + 1 - g).choose (c+1) * (t + a + t).choose (c+1) else 0 := by
  apply ico_down _ _ _ 2
  · rw [if_neg (by omega)]
  · intro g hg hgN
    simp only [FY, if_neg (show t ≠ 0 by omega), if_pos (show t ≤ t + a by omega),
      show t + a - t = a by omega]
    split_ifs <;> (try omega) <;> (try simp_all) <;>
      first
      | (rw [show a + 1 - g = (a - g) + 1 by omega, pascal]
         (try rw [show a + 1 - (g+1) = a - g by omega]); ring)
      | (rw [show a + 1 - g = 0 by omega]; simp)
      | skip

theorem SYg0 {t a : ℕ} (ht : 1 ≤ t) : ∀ g, 0 ≤ g → g ≤ t + a + 2 →
    ∑ l ∈ Ico g (t + a + 2), FY (t + a) t l 0 = if 1 ≤ a ∧ g ≤ a + 1 then 1 else 0 := by
  apply ico_down _ _ _ 0
  · rw [if_neg (by omega)]
  · intro g _ hgN
    simp only [FY, if_neg (show t ≠ 0 by omega), if_pos (show t ≤ t + a by omega),
      show t + a - t = a by omega]
    split_ifs <;> omega

/-- `X` partial sums, `t ≥ 1` -/
theorem SXg {t a : ℕ} (ht : 1 ≤ t) (c : ℕ) : ∀ g, 1 ≤ g → g ≤ t + a + 2 →
    ∑ l ∈ Ico g (t + a + 2), FX (t + a) t l (c+1) =
      if 1 ≤ a ∧ g ≤ c + 2 then (a - 1).choose c * (t + a + t + 1 - g).choose (c + 2 - g) else 0 := by
  apply ico_down _ _ _ 1
  · by_cases h : 1 ≤ a ∧ t + a + 2 ≤ c + 2
    · rw [if_pos h, Nat.choose_eq_zero_of_lt (show a - 1 < c by omega), zero_mul]
    · rw [if_neg h]
  · intro g hg hgN
    simp only [FX, if_neg (show t ≠ 0 by omega), if_pos (show t ≤ t + a by omega),
      show t + a - t = a by omega]
    split_ifs <;> (try omega) <;> (try simp_all) <;>
      first
      | (rw [Nat.choose_eq_zero_of_lt (show a - 1 < c by omega)]; simp)
      | (rw [show t + a + t + 1 - g = (t + a + t - g) + 1 by omega,
            show c + 2 - g = (c + 1 - g) + 1 by omega, pascal]
         (try rw [show t + a + t + 1 - (g + 1) = t + a + t - g by omega])
         (try rw [show c + 2 - (g + 1) = c + 1 - g by omega]); ring)
      | (rw [show c + 2 - g = 0 by omega]; simp)
      | skip

theorem SXg0 {t a : ℕ} (ht : 1 ≤ t) : ∀ g, 2 ≤ g → g ≤ t + a + 2 →
    ∑ l ∈ Ico g (t + a + 2), FX (t + a) t l 0 = 0 := by
  apply ico_down _ _ _ 2 rfl
  intro g hg _
  simp only [FX, if_neg (show t ≠ 0 by omega), if_pos (show t ≤ t + a by omega)]
  split_ifs <;> omega

/-- `Y` partial sums, `t = 0` -/
theorem SY0g {m : ℕ} (c : ℕ) : ∀ g, 2 ≤ g → g ≤ m + 2 →
    ∑ l ∈ Ico g (m + 2), FY m 0 l (c+1) =
      if g ≤ m + 1 then (m + 1 - g).choose (c+1) * m.choose (c+1) else 0 := by
  apply ico_down _ _ _ 2
  · rw [if_neg (by omega)]
  · intro g hg hgN
    simp only [FY, if_pos rfl]
    split_ifs <;> (try omega) <;> (try simp_all) <;>
      first
      | (rw [show m + 1 - g = (m - g) + 1 by omega, pascal]
         (try rw [show m + 1 - (g+1) = m - g by omega]); ring)
      | (rw [show m + 1 - g = 0 by omega]; simp)
      | skip

theorem SY0g0 {m : ℕ} : ∀ g, 0 ≤ g → g ≤ m + 2 →
    ∑ l ∈ Ico g (m + 2), FY m 0 l 0 = if g ≤ m + 1 then 1 else 0 := by
  apply ico_down _ _ _ 0
  · rw [if_neg (by omega)]
  · intro g _ hgN
    simp only [FY, if_pos rfl]
    split_ifs <;> omega

/-- `X` partial sums, `t = 0` -/
theorem SX0g {m : ℕ} (c : ℕ) : ∀ g, 2 ≤ g → g ≤ m + 2 →
    ∑ l ∈ Ico g (m + 2), FX m 0 l (c+1) =
      (if g ≤ c + 2 ∧ c + 2 ≤ m then m.choose (c+1) * (m + 1 - g).choose (c + 2 - g) else 0) +
      (if g ≤ m + 1 ∧ c + 1 = m then 1 else 0) := by
  apply ico_down _ _ _ 2
  · rw [if_neg (by omega), if_neg (by omega)]
  · intro g hg hgN
    simp only [FX, if_pos rfl]
    split_ifs <;> (try omega) <;> (try simp_all) <;>
      first
      | (rw [show m + 1 - g = (m - g) + 1 by omega,
            show c + 2 - g = (c + 1 - g) + 1 by omega, pascal]
         (try rw [show m + 1 - (g + 1) = m - g by omega])
         (try rw [show c + 2 - (g + 1) = c + 1 - g by omega]); ring)
      | (rw [show c + 2 - g = 0 by omega]; simp)
      | exact Nat.choose_eq_zero_of_lt (by omega)
      | (rw [Nat.choose_eq_zero_of_lt (show m - g < c + 2 - g by omega)]; simp)
      | skip

theorem SX0g0 {m : ℕ} : ∀ g, 0 ≤ g → g ≤ m + 2 →
    ∑ l ∈ Ico g (m + 2), FX m 0 l 0 = 0 := by
  apply ico_down _ _ _ 0 rfl
  intro g _ _
  simp [FX]

/-! full sums over the label range -/

theorem range_split (f : ℕ → ℕ) (N : ℕ) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    ∑ l ∈ range (N + 2), f l = ∑ l ∈ Ico 2 (N + 2), f l := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.sum_eq_sum_Ico_succ_bot (by omega), h0, h1]; simp

theorem SYr {t a : ℕ} (ht : 1 ≤ t) (c : ℕ) :
    ∑ l ∈ range (t + a + 2), FY (t + a) t l c =
      if 1 ≤ a then (a - 1).choose c * (t + a + t).choose c else 0 := by
  rcases c with _ | c
  · rw [Finset.range_eq_Ico, SYg0 ht 0 (by omega) (by omega)]
    split_ifs <;> simp_all <;> omega
  · rw [range_split _ _ (by simp [FY] <;> omega) (by simp [FY] <;> omega), SYg ht c 2 le_rfl (by omega)]
    split_ifs <;> (try omega) <;> simp_all [show a + 1 - 2 = a - 1 by omega]
    try (rw [show a = 0 by omega]; simp)

theorem SXr {t a : ℕ} (ht : 1 ≤ t) (c : ℕ) :
    ∑ l ∈ range (t + a + 2), FX (t + a) t l c =
      match c with
      | 0 => if a = 0 then 1 else 0
      | c + 1 => if 1 ≤ a then (a - 1).choose c * (t + a + t).choose (c + 1) else 0 := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rcases c with _ | c
  · have h : ∑ l ∈ Ico (0 + 1) (t + a + 2), FX (t + a) t l 0 =
        FX (t + a) t 1 0 + ∑ l ∈ Ico 2 (t + a + 2), FX (t + a) t l 0 :=
      Finset.sum_eq_sum_Ico_succ_bot (show 1 < t + a + 2 by omega) _
    rw [h, SXg0 ht 2 le_rfl (by omega)]
    simp only [FX, if_neg (show t ≠ 0 by omega), if_pos (show t ≤ t + a by omega),
      show t + a - t = a by omega]
    clear h
    split_ifs <;> simp_all
  · rw [SXg ht c 1 le_rfl (by omega)]
    simp only [FX, if_neg (show t ≠ 0 by omega), if_pos (show t ≤ t + a by omega),
      show t + a - t = a by omega, show t + a + t + 1 - 1 = t + a + t by omega,
      show c + 2 - 1 = c + 1 by omega]
    split_ifs <;> simp_all <;> omega

theorem SY0r {m : ℕ} (hm : 1 ≤ m) (c : ℕ) :
    ∑ l ∈ range (m + 2), FY m 0 l c = (m - 1).choose c * m.choose c := by
  rcases c with _ | c
  · rw [Finset.range_eq_Ico, SY0g0 0 (by omega) (by omega)]; simp
  · rw [range_split _ _ (by simp [FY]) (by simp [FY] <;> omega), SY0g c 2 le_rfl (by omega),
      if_pos (by omega), show m + 1 - 2 = m - 1 by omega]

theorem SX0r {m : ℕ} (hm : 1 ≤ m) (c : ℕ) :
    ∑ l ∈ range (m + 2), FX m 0 l c =
      match c with
      | 0 => 0
      | c + 1 => (if c + 2 ≤ m then m.choose (c+1) * (m - 1).choose c else 0) +
          (if c + 1 = m then 1 else 0) := by
  rcases c with _ | c
  · rw [Finset.range_eq_Ico, SX0g0 0 (by omega) (by omega)]
  · rw [range_split _ _ (by simp [FX] <;> omega) (by simp [FX] <;> omega), SX0g c 2 le_rfl (by omega),
      show m + 1 - 2 = m - 1 by omega, show c + 2 - 2 = c by omega]
    split_ifs <;> simp_all <;> omega

theorem SYu {t a : ℕ} (ht : 1 ≤ t) (c : ℕ) {g : ℕ} (hg : 2 ≤ g) :
    ∑ l ∈ Ico g (t + a + 2), FY (t + a) t l c =
      if g ≤ a + 1 then (a + 1 - g).choose c * (t + a + t).choose c else 0 := by
  by_cases hgN : g ≤ t + a + 2
  · rcases c with _ | c
    · rw [SYg0 ht g (by omega) hgN]; split_ifs <;> simp_all <;> omega
    · rw [SYg ht c g hg hgN]
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, if_neg (by omega)]

/-- the `Y` identity, `1 ≤ t ≤ m` -/
theorem arithY_pos {t a : ℕ} (ht : 1 ≤ t) (s c' : ℕ) :
    FY (t + a + 1) t s c' =
      (if 1 ≤ s then FY (t + a) t (s - 1) c' else 0) +
      (if 2 ≤ s ∧ 1 ≤ c' then ∑ l ∈ Ico s (t + a + 2), FY (t + a) t l (c' - 1) else 0) +
      (if s = 2 then ∑ l ∈ range (t + a + 2), FX (t + a) t l c' else 0) := by
  rcases c' with _ | c
  · rw [SXr ht 0]
    simp only [FY, if_neg (show t ≠ 0 by omega), if_pos (show t ≤ t + a + 1 by omega),
      if_pos (show t ≤ t + a by omega), show t + a + 1 - t = a + 1 by omega,
      show t + a - t = a by omega]
    split_ifs <;> omega
  · have e2 : (if 2 ≤ s ∧ 1 ≤ c + 1 then ∑ l ∈ Ico s (t + a + 2), FY (t + a) t l (c + 1 - 1) else 0) =
        if 2 ≤ s ∧ s ≤ a + 1 then (a + 1 - s).choose c * (t + a + t).choose c else 0 := by
      by_cases hs : 2 ≤ s
      · rw [if_pos ⟨hs, by omega⟩, Nat.add_sub_cancel, SYu ht c hs]
        split_ifs <;> first | rfl | omega
      · rw [if_neg (by omega), if_neg (by omega)]
    rw [e2, SXr ht (c+1)]
    simp only [FY, if_neg (show t ≠ 0 by omega), if_pos (show t ≤ t + a + 1 by omega),
      if_pos (show t ≤ t + a by omega), show t + a + 1 - t = a + 1 by omega,
      show t + a - t = a by omega, show t + a + 1 + t = (t + a + t) + 1 by omega, pascal]
    split_ifs <;> (try omega) <;> (try simp_all) <;>
      first
      | (rw [show a - (s - 1) = a + 1 - s by omega]; ring)
      | (subst_vars; rw [show a + 1 - 2 = a - 1 by omega]; ring)
      | ring
      | skip

theorem rootval {t a : ℕ} (ht : 1 ≤ t) (c : ℕ) :
    ∑ l ∈ range (t + a + 2), FX (t + a) (t - 1) l (c + 1) +
      ∑ l ∈ range (t + a + 2), FY (t + a) (t - 1) l c = a.choose c * (t + a + t).choose (c + 1) := by
  rcases Nat.eq_or_lt_of_le ht with h1 | h1
  · subst h1
    rw [show 1 + a = a + 1 by omega, Nat.sub_self, SX0r (by omega), SY0r (by omega)]
    simp only [Nat.add_sub_cancel, show a + 1 + 1 = (a + 1) + 1 by rfl, pascal]
    split_ifs <;> (try omega) <;> (try simp_all) <;>
      first
      | ring
      | (rw [Nat.choose_eq_zero_of_lt (show a < c by omega)]; simp)
      | skip
    right; exact Nat.choose_eq_zero_of_lt (by omega)
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    have e : u + 1 + a = u + (a + 1) := by omega
    rw [e, Nat.add_sub_cancel, SXr (by omega) (c+1), SYr (by omega) c]
    have h := (show 1 ≤ a + 1 by omega)
    simp only [h, if_true, Nat.add_sub_cancel]
    rw [show u + (a + 1) + (u + 1) = (u + (a + 1) + u) + 1 by omega, pascal]
    ring

theorem rootval0 {t a : ℕ} (ht : 1 ≤ t) :
    ∑ l ∈ range (t + a + 2), FX (t + a) (t - 1) l 0 = 0 := by
  rcases Nat.eq_or_lt_of_le ht with h1 | h1
  · subst h1
    rw [show 1 + a = a + 1 by omega, Nat.sub_self, SX0r (by omega)]
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [show u + 1 + a = u + (a + 1) by omega, Nat.add_sub_cancel, SXr (by omega) 0]
    simp

theorem SXu {t a : ℕ} (ht : 1 ≤ t) (c : ℕ) {g : ℕ} (hg : 1 ≤ g) :
    ∑ l ∈ Ico g (t + a + 2), FX (t + a) t l (c+1) =
      if 1 ≤ a ∧ g ≤ c + 2 then (a - 1).choose c * (t + a + t + 1 - g).choose (c + 2 - g) else 0 := by
  by_cases hgN : g ≤ t + a + 2
  · exact SXg ht c g hg hgN
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    split_ifs with h
    · rw [Nat.choose_eq_zero_of_lt (show a - 1 < c by omega)]; simp
    · rfl

/-- the `X` identity, `1 ≤ t ≤ m` -/
theorem arithX_pos {t a : ℕ} (ht : 1 ≤ t) (s c' : ℕ) :
    FX (t + a + 1) t s c' =
      (if 2 ≤ s then ∑ l ∈ Ico s (t + a + 2), FX (t + a) t l c' else 0) +
      (if 1 ≤ s ∧ 1 ≤ c' then FX (t + a) t (s - 1) (c' - 1) else 0) +
      (if s = 1 then ∑ l ∈ range (t + a + 2), FX (t + a) (t - 1) l c' +
          (if 1 ≤ c' then ∑ l ∈ range (t + a + 2), FY (t + a) (t - 1) l (c' - 1) else 0) else 0) := by
  rcases c' with _ | c
  · have e2 : (if 2 ≤ s then ∑ l ∈ Ico s (t + a + 2), FX (t + a) t l 0 else 0) = 0 := by
      split_ifs with hs
      · by_cases hN : s ≤ t + a + 2
        · exact SXg0 ht s hs hN
        · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      · rfl
    rw [e2, rootval0 ht]
    simp only [FX, if_neg (show t ≠ 0 by omega), if_pos (show t ≤ t + a + 1 by omega),
      show t + a + 1 - t = a + 1 by omega]
    split_ifs <;> (try simp_all) <;> omega
  · have e2 : (if 2 ≤ s then ∑ l ∈ Ico s (t + a + 2), FX (t + a) t l (c + 1) else 0) =
        if 2 ≤ s ∧ 1 ≤ a ∧ s ≤ c + 2 then
          (a - 1).choose c * (t + a + t + 1 - s).choose (c + 2 - s) else 0 := by
      by_cases hs : 2 ≤ s
      · rw [if_pos hs, SXu ht c (by omega)]
        split_ifs <;> first | rfl | omega
      · rw [if_neg hs, if_neg (by omega)]
    have e3 : (if s = 1 then ∑ l ∈ range (t + a + 2), FX (t + a) (t - 1) l (c + 1) +
          (if 1 ≤ c + 1 then ∑ l ∈ range (t + a + 2), FY (t + a) (t - 1) l (c + 1 - 1) else 0) else 0) =
        if s = 1 then a.choose c * (t + a + t).choose (c + 1) else 0 := by
      rw [if_pos (show 1 ≤ c + 1 by omega), Nat.add_sub_cancel, rootval ht]
    rw [e2, e3]
    clear e2 e3
    simp only [Nat.add_sub_cancel, show 1 ≤ c + 1 from by omega, and_true]
    have hp : ∀ k, 1 ≤ a → a.choose (k+1) = (a-1).choose k + (a-1).choose (k+1) := by
      intro k ha; conv_lhs => rw [show a = (a-1)+1 by omega]
      exact pascal _ _
    rcases c with _ | c
    · simp only [FX, if_neg (show t ≠ 0 by omega), if_pos (show t ≤ t + a + 1 by omega),
        if_pos (show t ≤ t + a by omega), show t + a + 1 - t = a + 1 by omega,
        show t + a - t = a by omega]
      split_ifs <;> (try omega) <;> (try simp_all) <;>
        first
        | (subst_vars; simp)
        | skip
    · simp only [FX, if_neg (show t ≠ 0 by omega), if_pos (show t ≤ t + a + 1 by omega),
        if_pos (show t ≤ t + a by omega), show t + a + 1 - t = a + 1 by omega,
        show t + a - t = a by omega]
      split_ifs <;> (try omega) <;> (try simp_all) <;>
        first
        | (subst_vars; simp)
        | (left; rw [show a = 0 by omega]; simp)
        | (rw [show t + a + 1 + t - s = t + a + t + 1 - s by omega,
              show t + a + t - (s - 1) = t + a + t + 1 - s by omega,
              show c + 2 - (s - 1) = c + 1 + 2 - s by omega, hp (c+1) (by omega)]; ring)
        | (rw [show t + a + 1 + t - s = t + a + t + 1 - s by omega,
              show t + a + t - (s - 1) = t + a + t + 1 - s by omega,
              show c + 2 - (s - 1) = c + 1 + 2 - s by omega]; ring)
        | skip

theorem SY0u {m : ℕ} (c : ℕ) {g : ℕ} (hg : 2 ≤ g) :
    ∑ l ∈ Ico g (m + 2), FY m 0 l c = if g ≤ m + 1 then (m + 1 - g).choose c * m.choose c else 0 := by
  by_cases hgN : g ≤ m + 2
  · rcases c with _ | c
    · rw [SY0g0 g (by omega) hgN]; split_ifs <;> simp
    · rw [SY0g c g hg hgN]
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, if_neg (by omega)]

theorem SX0u {m : ℕ} (c : ℕ) {g : ℕ} (hg : 2 ≤ g) :
    ∑ l ∈ Ico g (m + 2), FX m 0 l (c+1) =
      (if g ≤ c + 2 ∧ c + 2 ≤ m then m.choose (c+1) * (m + 1 - g).choose (c + 2 - g) else 0) +
      (if g ≤ m + 1 ∧ c + 1 = m then 1 else 0) := by
  by_cases hgN : g ≤ m + 2
  · exact SX0g c g hg hgN
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, if_neg (by omega), if_neg (by omega)]
    rfl

theorem arithY0 {m : ℕ} (hm : 1 ≤ m) (s c' : ℕ) :
    FY (m + 1) 0 s c' =
      (if 1 ≤ s then FY m 0 (s - 1) c' else 0) +
      (if 2 ≤ s ∧ 1 ≤ c' then ∑ l ∈ Ico s (m + 2), FY m 0 l (c' - 1) else 0) +
      (if s = 2 then ∑ l ∈ range (m + 2), FX m 0 l c' else 0) := by
  rcases c' with _ | c
  · rw [SX0r hm 0]
    simp only [FY, if_pos rfl]
    split_ifs <;> (try simp_all) <;> omega
  · have e2 : (if 2 ≤ s ∧ 1 ≤ c + 1 then ∑ l ∈ Ico s (m + 2), FY m 0 l (c + 1 - 1) else 0) =
        if 2 ≤ s ∧ s ≤ m + 1 then (m + 1 - s).choose c * m.choose c else 0 := by
      by_cases hs : 2 ≤ s
      · rw [if_pos ⟨hs, by omega⟩, Nat.add_sub_cancel, SY0u c hs]
        split_ifs <;> first | rfl | omega
      · rw [if_neg (by omega), if_neg (by omega)]
    rw [e2, SX0r hm (c+1)]
    clear e2
    simp only [FY, if_pos rfl, pascal]
    split_ifs <;> (try omega) <;> (try simp_all) <;>
      first
      | (rw [show m - (s - 1) = m + 1 - s by omega]; ring)
      | (subst_vars; rw [show m + 1 - 2 = m - 1 by omega]; ring)
      | (rw [Nat.choose_eq_zero_of_lt (show m - 1 < c by omega)]; simp)
      | (rw [show m - 1 = c by omega, Nat.choose_self]; ring)
      | ring
      | skip

theorem arithX0 {m : ℕ} (hm : 1 ≤ m) (s c' : ℕ) :
    FX (m + 1) 0 s c' =
      (if 0 = 0 ∧ s = 2 ∧ 1 ≤ c' then ∑ l ∈ range (m + 2), FY m 0 l (c' - 1) else 0) +
      (if 2 ≤ s then ∑ l ∈ Ico s (m + 2), FX m 0 l c' else 0) +
      (if 1 ≤ s ∧ 1 ≤ c' then FX m 0 (s - 1) (c' - 1) else 0) := by
  rcases c' with _ | c
  · have e2 : (if 2 ≤ s then ∑ l ∈ Ico s (m + 2), FX m 0 l 0 else 0) = 0 := by
      split_ifs with hs
      · by_cases hN : s ≤ m + 2
        · exact SX0g0 s (by omega) hN
        · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      · rfl
    rw [e2]
    simp [FX]
  · have e2 : (if 2 ≤ s then ∑ l ∈ Ico s (m + 2), FX m 0 l (c + 1) else 0) =
        (if 2 ≤ s ∧ s ≤ c + 2 ∧ c + 2 ≤ m then m.choose (c+1) * (m + 1 - s).choose (c + 2 - s) else 0) +
        (if 2 ≤ s ∧ s ≤ m + 1 ∧ c + 1 = m then 1 else 0) := by
      by_cases hs : 2 ≤ s
      · rw [if_pos hs, SX0u c hs]
        congr 1
        · split_ifs <;> first | rfl | omega
        · split_ifs <;> first | rfl | omega
      · rw [if_neg hs, if_neg (by omega), if_neg (by omega)]
    rw [e2, Nat.add_sub_cancel, SY0r hm c]
    clear e2
    simp only [show 1 ≤ c + 1 from by omega, and_true, true_and]
    have hp : ∀ k, (m+1).choose (k+1) = m.choose k + m.choose (k+1) := fun k => pascal m k
    rcases c with _ | c
    · simp only [FX, if_pos rfl]
      split_ifs <;> (try omega) <;> (try simp_all) <;>
        first
        | (subst_vars; simp)
        | (rw [show m + 1 - 2 = m - 1 by omega]; ring)
        | skip
    · simp only [FX, if_pos rfl]
      split_ifs <;> (try omega) <;> (try simp_all) <;>
        first
        | (subst_vars; rw [show m + 1 - 2 = m - 1 by omega, show c + 1 + 2 - 2 = c + 1 by omega]; ring1)
        | (rw [show m - (s - 1) = m + 1 - s by omega, show c + 2 - (s - 1) = c + 1 + 2 - s by omega]; ring1)
        | (rw [Nat.choose_eq_zero_of_lt (show m < c + 1 + 1 by omega)]; ring1)
        | (rw [Nat.choose_eq_zero_of_lt (show m < c + 1 + 1 by omega),
              show m - (s - 1) = m + 1 - s by omega, show c + 2 - (s - 1) = c + 1 + 2 - s by omega]; ring1)
        | (have hm' : m = c + 1 + 1 := by omega
           subst hm'
           simp only [Nat.add_sub_cancel, Nat.choose_self, Nat.choose_succ_self_right]; ring1)
        | (have hm' : m = c + 1 + 1 := by omega
           subst hm'
           rw [show c + 1 + 1 + 1 - s = c + 1 + 2 - s by omega, Nat.choose_self,
             Nat.choose_succ_self_right]; ring1)
        | ring1
        | skip

theorem F_big {m t : ℕ} (h : m < t) (d : Bool × ℕ × ℕ) : F m t d = 0 := by
  obtain ⟨y, l, c⟩ := d
  cases y <;> simp only [F, FY, FX, if_neg (show t ≠ 0 by omega), if_neg (show ¬ t ≤ m by omega)]

theorem arith {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (e : Bool × ℕ × ℕ) :
    F (m + 1) t e = ∑ d ∈ SB m, F m t d * R t d e +
      (if 1 ≤ t then ∑ d ∈ SB m, F m (t - 1) d * (if rootv d = e then 1 else 0) else 0) := by
  obtain ⟨y', s, c'⟩ := e
  have hG : ∀ t d, F m t d ≠ 0 → d ∈ SB m := fun t d h => F_supp h
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    rw [if_neg (by omega), add_zero]
    cases y'
    · rw [sumR_X (hG 0)]; simp only [F]
      have h := arithX0 hm s c'; simp only [true_and] at h ⊢; exact h
    · rw [sumR_Y (hG 0)]; simp only [F]; exact arithY0 hm s c'
  rw [if_pos (show 1 ≤ t by omega), sum_root (hG (t-1))]
  rcases Nat.lt_or_ge m t with htm | htm
  · -- `t > m`: no parents at level `m` with block `t`
    have hz : ∑ d ∈ SB m, F m t d * R t d (y', s, c') = 0 :=
      Finset.sum_eq_zero (fun d _ => by rw [F_big htm, zero_mul])
    rw [hz, zero_add]
    rcases Nat.eq_or_lt_of_le htm with h1 | h1
    · -- `t = m + 1`: only roots
      subst h1
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      have e1 := SXr (t := m) (a := 0) hm
      have e2 := SYr (t := m) (a := 0) hm
      simp only [add_zero] at e1 e2
      cases y'
      · simp only [F, true_and]
        rcases c' with _ | c
        · rw [e1 0]; simp [FX]
        · rw [e1 (c+1), if_pos (show 1 ≤ c + 1 by omega), Nat.add_sub_cancel, e2 c]; simp [FX]
      · simp only [F, FY, Bool.true_eq_false, false_and, if_false]
        rcases c' with _ | c <;> simp <;> omega
    · rw [F_big (by omega)]
      have hz2 : ∀ d, F m (t - 1) d = 0 := F_big (by omega)
      simp only [hz2, Finset.sum_const_zero]
      split_ifs <;> rfl
  · obtain ⟨a, rfl⟩ : ∃ a, m = t + a := ⟨m - t, by omega⟩
    cases y'
    · rw [sumR_X (hG t), if_neg (show ¬ (t = 0 ∧ s = 2 ∧ 1 ≤ c') by omega), zero_add]
      simp only [F]
      rw [arithX_pos ht s c']
      simp
    · rw [sumR_Y (hG t)]
      simp only [F]
      rw [arithY_pos ht s c']
      simp

end TB
