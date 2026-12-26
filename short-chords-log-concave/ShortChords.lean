import Mathlib
open Finset

namespace ShortChords

/-- perfect matchings of `m` points on a line, as involutions without fixed points -/
def IsMatching {m : ℕ} (f : Fin m → Fin m) : Prop := ∀ i, f (f i) = i ∧ f i ≠ i

instance {m : ℕ} : DecidablePred (IsMatching (m := m)) := fun f => by unfold IsMatching; infer_instance

/-- the number of short chords `{i, i+1}` -/
def short {m : ℕ} (f : Fin m → Fin m) : ℕ := #{i | (f i : ℕ) = i + 1}

/-- the number of matchings of `2n` points with `s` short chords -/
def L (n s : ℕ) : ℕ := #{f : Fin (2 * n) → Fin (2 * n) | IsMatching f ∧ short f = s}

/-! ### The recurrence, by removing the chord at the last point -/

/-- insert a chord from a new last point to a new point at position `p` -/
def ins {m : ℕ} (p : Fin (m + 1)) (f : Fin m → Fin m) : Fin (m + 2) → Fin (m + 2) :=
  Fin.lastCases p.castSucc fun j =>
    Fin.succAboveCases (α := fun _ => Fin (m + 2)) p (Fin.last (m + 1)) (fun i => (p.succAbove (f i)).castSucc) j

lemma ins_last {m : ℕ} (p : Fin (m + 1)) (f : Fin m → Fin m) : ins p f (Fin.last (m + 1)) = p.castSucc := by
  simp [ins]

lemma ins_p {m : ℕ} (p : Fin (m + 1)) (f : Fin m → Fin m) : ins p f p.castSucc = Fin.last (m + 1) := by
  simp [ins]

lemma ins_other {m : ℕ} (p : Fin (m + 1)) (f : Fin m → Fin m) (i : Fin m) :
    ins p f (p.succAbove i).castSucc = (p.succAbove (f i)).castSucc := by
  simp [ins]

lemma cases3 {m : ℕ} (p : Fin (m + 1)) (x : Fin (m + 2)) :
    x = Fin.last (m + 1) ∨ x = p.castSucc ∨ ∃ i : Fin m, x = (p.succAbove i).castSucc := by
  refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr ?_) x
  rcases Fin.eq_self_or_eq_succAbove p j with h | ⟨i, h⟩
  · exact Or.inl (by rw [h])
  · exact Or.inr ⟨i, by rw [h]⟩

lemma ins_matching {m : ℕ} (p : Fin (m + 1)) {f : Fin m → Fin m} (hf : IsMatching f) : IsMatching (ins p f) := by
  intro x
  rcases cases3 p x with rfl | rfl | ⟨i, rfl⟩
  · rw [ins_last, ins_p]; exact ⟨rfl, (Fin.castSucc_lt_last p).ne⟩
  · rw [ins_p, ins_last]; exact ⟨rfl, (Fin.castSucc_lt_last p).ne'⟩
  · rw [ins_other, ins_other, (hf i).1]
    refine ⟨rfl, fun h => (hf i).2 ?_⟩
    exact Fin.succAbove_right_injective (Fin.castSucc_injective _ h)

lemma ins_inj {m : ℕ} {p q : Fin (m + 1)} {f g : Fin m → Fin m} (h : ins p f = ins q g) : p = q ∧ f = g := by
  have h1 := congrFun h (Fin.last (m + 1))
  rw [ins_last, ins_last] at h1
  have hp := Fin.castSucc_injective _ h1
  subst hp
  refine ⟨rfl, funext fun i => ?_⟩
  have h2 := congrFun h (p.succAbove i).castSucc
  rw [ins_other, ins_other] at h2
  exact Fin.succAbove_right_injective (Fin.castSucc_injective _ h2)

lemma ins_surj {m : ℕ} {g : Fin (m + 2) → Fin (m + 2)} (hg : IsMatching g) :
    ∃ (p : Fin (m + 1)) (f : Fin m → Fin m), IsMatching f ∧ ins p f = g := by
  obtain ⟨p, hp⟩ : ∃ p : Fin (m + 1), g (Fin.last (m + 1)) = p.castSucc := by
    rcases Fin.eq_castSucc_or_eq_last (g (Fin.last (m + 1))) with ⟨p, h⟩ | h
    · exact ⟨p, h⟩
    · exact absurd h (hg _).2
  have hp' : g p.castSucc = Fin.last (m + 1) := by rw [← hp]; exact (hg _).1
  have h : ∀ i : Fin m, ∃ j : Fin m, g (p.succAbove i).castSucc = (p.succAbove j).castSucc := by
    intro i
    rcases cases3 p (g (p.succAbove i).castSucc) with h | h | h
    · have := (hg (p.succAbove i).castSucc).1
      rw [h, hp] at this
      exact absurd (Fin.castSucc_injective _ this).symm (Fin.succAbove_ne p i)
    · have := (hg (p.succAbove i).castSucc).1
      rw [h, hp'] at this
      exact absurd this (Fin.castSucc_lt_last _).ne'
    · exact h
  choose f hf using h
  refine ⟨p, f, fun i => ⟨?_, fun h => ?_⟩, ?_⟩
  · have := (hg (p.succAbove i).castSucc).1
    rw [hf, hf] at this
    exact Fin.succAbove_right_injective (Fin.castSucc_injective _ this)
  · have := hf i
    rw [h] at this
    exact (hg _).2 this
  · funext x
    rcases cases3 p x with rfl | rfl | ⟨i, rfl⟩
    · rw [ins_last, hp]
    · rw [ins_p, hp']
    · rw [ins_other, hf]

/-- the effect on short chords -/
lemma short_ins {m : ℕ} (p : Fin (m + 1)) (f : Fin m → Fin m) :
    short (ins p f) = #{i | (f i : ℕ) = i + 1 ∧ (p : ℕ) ≠ i + 1} + if (p : ℕ) = m then 1 else 0 := by
  unfold short
  rw [card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_succAbove _ p, ins_last, ins_p, card_filter]
  have h1 : ¬ ((p.castSucc : Fin (m + 2)) : ℕ) = (Fin.last (m + 1) : ℕ) + 1 := by simp; omega
  have h2 : ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) = (p.castSucc : ℕ) + 1 ↔ (p : ℕ) = m := by simp; omega
  rw [if_neg h1, add_zero, add_comm]
  simp only [h2]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [ins_other]
  have : (((p.succAbove (f i)).castSucc : Fin (m + 2)) : ℕ) = ((p.succAbove i).castSucc : ℕ) + 1 ↔
      ((f i : ℕ) = i + 1 ∧ (p : ℕ) ≠ i + 1) := by
    simp only [Fin.val_castSucc, Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp <;> omega
  simp only [this]

lemma sum_ins {m : ℕ} {f : Fin m → Fin m} (hf : IsMatching f) (G : ℕ → ℚ) :
    ∑ p : Fin (m + 1), G (short (ins p f))
      = G (short f + 1) + (m - short f) * G (short f) + short f * G (short f - 1) := by
  have h1 : ∀ q : Fin m, short (ins q.castSucc f) = if ((f q : ℕ) + 1 = q) then short f - 1 else short f := by
    intro q
    rw [short_ins, if_neg (by simp; omega), add_zero]
    split_ifs with h
    · have : ({i | (f i : ℕ) = i + 1 ∧ ((q.castSucc : Fin (m + 1)) : ℕ) ≠ i + 1} : Finset (Fin m))
          = ({i | (f i : ℕ) = i + 1} : Finset (Fin m)).erase (f q) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_erase, Fin.val_castSucc]
        constructor
        · rintro ⟨a, b⟩; exact ⟨fun e => b (by rw [e]; omega), a⟩
        · rintro ⟨a, b⟩; exact ⟨b, fun e => a (Fin.ext (by omega))⟩
      rw [this, card_erase_of_mem, short]
      simp only [mem_filter, mem_univ, true_and, (hf q).1]; omega
    · unfold short; congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and, Fin.val_castSucc, and_iff_left_iff_imp]
      intro a b
      have : f i = q := Fin.ext (by omega)
      apply h; rw [← this, (hf i).1]; omega
  have h2 : short (ins (Fin.last m) f) = short f + 1 := by
    rw [short_ins, if_pos (by simp)]; unfold short; congr 2
    ext i
    simp only [mem_filter, mem_univ, true_and, Fin.val_last, and_iff_left_iff_imp]
    intro a; have := (f i).2; omega
  have h3 : #{q : Fin m | (f q : ℕ) + 1 = q} = short f := by
    unfold short
    refine card_bij (fun q _ => f q) ?_ ?_ ?_
    · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq ⊢; rw [(hf q).1]; omega
    · intro a _ b _ h; have := congrArg f h; rwa [(hf a).1, (hf b).1] at this
    · intro b hb; simp only [mem_filter, mem_univ, true_and] at hb
      exact ⟨f b, by simp only [mem_filter, mem_univ, true_and, (hf b).1]; omega, (hf b).1⟩
  rw [Fin.sum_univ_castSucc, h2]
  simp only [h1, apply_ite G]
  rw [sum_ite, sum_const, sum_const, h3, filter_not, card_sdiff_of_subset (filter_subset _ _), h3, card_univ, Fintype.card_fin]
  have h4 : short f ≤ m := by unfold short; simpa using card_filter_le (univ : Finset (Fin m)) fun i => (f i : ℕ) = i + 1
  simp only [nsmul_eq_mul]; push_cast [Nat.cast_sub h4]; ring

/-- number of matchings of `m` points with `s` short chords -/
def Lm (m s : ℕ) : ℕ := #{f : Fin m → Fin m | IsMatching f ∧ short f = s}

lemma sum_step (m : ℕ) (G : ℕ → ℚ) : ∑ g : Fin (m + 2) → Fin (m + 2) with IsMatching g, G (short g)
    = ∑ f : Fin m → Fin m with IsMatching f, (G (short f + 1) + (m - short f) * G (short f) + short f * G (short f - 1)) := by
  rw [← sum_congr rfl fun f hf => sum_ins (mem_filter.1 hf).2 G, ← sum_product']
  symm
  refine sum_bij (fun x _ => ins x.2 x.1) ?_ ?_ ?_ ?_
  · rintro ⟨f, p⟩ h
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at h ⊢
    exact ins_matching p h
  · rintro ⟨f, p⟩ _ ⟨g, q⟩ _ h
    obtain ⟨h1, h2⟩ := ins_inj h
    simp only at h1 h2; rw [h1, h2]
  · intro g hg
    obtain ⟨p, f, h1, h2⟩ := ins_surj (mem_filter.1 hg).2
    exact ⟨(f, p), by simp [h1], h2⟩
  · intro _ _; rfl

lemma Lm_eq (m s : ℕ) : (Lm m s : ℚ) = ∑ f : Fin m → Fin m with IsMatching f, if short f = s then 1 else 0 := by
  rw [Lm, ← filter_filter, card_filter]; push_cast; rfl

theorem recurrence (m s : ℕ) : (Lm (m + 2) s : ℚ) = (if s = 0 then 0 else (Lm m (s - 1) : ℚ)) + (m - s) * Lm m s + (s + 1) * Lm m (s + 1) := by
  rw [Lm_eq, sum_step m fun t => if t = s then 1 else 0, Lm_eq, Lm_eq, Lm_eq, mul_sum, mul_sum]
  have : (if s = 0 then 0 else ∑ f : Fin m → Fin m with IsMatching f, if short f = s - 1 then (1 : ℚ) else 0)
      = ∑ f : Fin m → Fin m with IsMatching f, if short f + 1 = s then (1 : ℚ) else 0 := by
    split_ifs with h
    · subst h; simp
    · exact sum_congr rfl fun f _ => by congr 1; exact propext (by omega)
  rw [this, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  generalize short f = t
  congr 1
  · congr 1
    split_ifs with h
    · rw [h]
    · simp
  · by_cases h : t = s + 1
    · subst h; simp
    · rw [if_neg h]
      by_cases h0 : t = 0
      · subst h0; simp
      · rw [if_neg (by omega)]; simp

/-! ### The closed form -/

/-- coefficients of `e^{-2x} (1 - x)^{-N}` -/
def c : ℕ → ℕ → ℚ
  | 0, r => (-2) ^ r / r.factorial
  | _ + 1, 0 => 1
  | N + 1, r + 1 => c (N + 1) r + c N (r + 1)

lemma c_rec (N : ℕ) : c N 0 = 1 ∧ c N 1 = N - 2 ∧
    ∀ r : ℕ, ((r : ℚ) + 2) * c N (r + 2) = (N + r - 1) * c N (r + 1) + 2 * c N r := by
  induction N with
  | zero =>
    refine ⟨by simp [c], by simp [c], fun r => ?_⟩
    simp only [c, Nat.factorial_succ]; push_cast
    have : (r.factorial : ℚ) ≠ 0 := by positivity
    field_simp; ring
  | succ N ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have a0 : c (N + 1) 0 = 1 := by simp [c]
    have a1 : c (N + 1) 1 = c (N + 1) 0 + c N 1 := by simp [c]
    refine ⟨a0, by rw [a1, a0, h1]; push_cast; ring, fun r => ?_⟩
    induction r with
    | zero =>
      have a2 : c (N + 1) 2 = c (N + 1) 1 + c N 2 := by simp [c]
      have := h2 0
      rw [zero_add, zero_add, h1, h0] at this
      rw [zero_add, zero_add, a2, a1, a0, h1]; push_cast at this ⊢; linarith
    | succ r ihr =>
      have a3 : c (N + 1) (r + 3) = c (N + 1) (r + 2) + c N (r + 3) := by rw [c]
      have a2 : c (N + 1) (r + 2) = c (N + 1) (r + 1) + c N (r + 2) := by rw [c]
      have a1 : c (N + 1) (r + 1) = c (N + 1) r + c N (r + 1) := by rw [c]
      have := h2 (r + 1)
      push_cast at this ihr ⊢
      rw [show r + 1 + 2 = r + 3 from rfl, show r + 1 + 1 = r + 2 from rfl] at this ⊢
      linear_combination this + ihr + ((r : ℚ) + 3) * a3 - (N + r) * a2 - 2 * a1

lemma contiguous (N q : ℕ) : (N : ℚ) * c (N + 1) (q + 2)
    = (N - q - 2) * c N (q + 2) + 2 * (N + q) * c N (q + 1) + 4 * c N q := by
  obtain ⟨h0, h1, h2⟩ := c_rec N
  have a : ∀ r, c (N + 1) (r + 1) = c (N + 1) r + c N (r + 1) := fun r => by rw [c]
  induction q with
  | zero =>
    have e := h2 0
    rw [zero_add, zero_add, h1, h0] at e
    have a0 : c (N + 1) 0 = 1 := by simp [c]
    rw [zero_add, zero_add, a 1, a 0, a0, zero_add, h1, h0]; push_cast at e ⊢
    linear_combination e
  | succ q ih =>
    have e1 := h2 q
    have e2 := h2 (q + 1)
    rw [show q + 1 + 2 = q + 3 from rfl, show q + 1 + 1 = q + 2 from rfl] at *
    rw [a (q + 2)]
    push_cast at e1 e2 ih ⊢
    linear_combination ih + e2 - 2 * e1

lemma closed_aux (n : ℕ) : ∀ s, (∀ r, s + r = n → (Lm (2 * n) s : ℚ) = n.factorial / s.factorial * (c (n + 1) r / 2 ^ r)) ∧
    (n < s → (Lm (2 * n) s : ℚ) = 0) := by
  induction n with
  | zero =>
    intro s
    constructor
    · intro r h
      obtain ⟨rfl, rfl⟩ : s = 0 ∧ r = 0 := by omega
      have : Lm (2 * 0) 0 = 1 := by decide
      rw [this]; simp [c]
    · intro h
      have : Lm (2 * 0) s = 0 := by
        rw [Lm, card_eq_zero, filter_eq_empty_iff]
        intro f _ h'
        have : short f = 0 := by simp [short]
        omega
      rw [this]; rfl
  | succ n ih =>
    intro s
    have hr := recurrence (2 * n) s
    rw [show 2 * n + 2 = 2 * (n + 1) by ring] at hr
    push_cast at hr
    obtain ⟨c0, c1, _⟩ := c_rec (n + 1)
    have hprev : ∀ r, s + r = n + 1 → (if s = 0 then 0 else (Lm (2 * n) (s - 1) : ℚ))
        = s * (n.factorial / s.factorial * (c (n + 1) r / 2 ^ r)) := by
      intro r h
      cases s with
      | zero => simp
      | succ t =>
        rw [if_neg (by omega), Nat.add_sub_cancel, (ih t).1 r (by omega), Nat.factorial_succ]
        have : (t.factorial : ℚ) ≠ 0 := by positivity
        push_cast; field_simp
    have hs : (s.factorial : ℚ) ≠ 0 := by positivity
    constructor
    · intro r h
      rw [hr, hprev r h]
      have hsn : (s : ℚ) + r = n + 1 := by exact_mod_cast h
      match r, h with
      | 0, h =>
        rw [(ih s).2 (by omega), (ih (s + 1)).2 (by omega), (c_rec (n + 1 + 1)).1, c0, Nat.factorial_succ]
        push_cast at hsn ⊢
        rw [show (s : ℚ) = n + 1 by linarith]; ring
      | 1, h =>
        rw [(ih s).1 0 (by omega), (ih (s + 1)).2 (by omega), (c_rec (n + 1 + 1)).2.1, c0, c1, Nat.factorial_succ]
        push_cast at hsn ⊢
        rw [show (s : ℚ) = n by linarith]; ring
      | q + 2, h =>
        rw [(ih s).1 (q + 1) (by omega), (ih (s + 1)).1 q (by omega), Nat.factorial_succ, Nat.factorial_succ]
        have hc := contiguous (n + 1) q
        push_cast at hsn hc ⊢
        have e : c (n + 1 + 1) (q + 2) = ((n + 1 - q - 2) * c (n + 1) (q + 2) + 2 * (n + 1 + q) * c (n + 1) (q + 1)
            + 4 * c (n + 1) q) / (n + 1) := by field_simp; linarith
        rw [e, show (s : ℚ) = n - q - 1 by linarith, pow_succ, pow_succ]
        have : (n : ℚ) - q - 1 + 1 ≠ 0 := by
          have : (0 : ℚ) ≤ s := Nat.cast_nonneg s
          linarith
        field_simp; ring
    · intro h
      rw [hr, if_neg (by omega), (ih (s - 1)).2 (by omega), (ih s).2 (by omega), (ih (s + 1)).2 (by omega)]; ring

/-- the closed form (1), with `r = n - s` -/
theorem closed (n s r : ℕ) (h : s + r = n) :
    (L n s : ℚ) = n.factorial / s.factorial * (c (n + 1) r / 2 ^ r) := (closed_aux n s).1 r h

/-! ### Log-concavity -/

/-- the invariant: for `u = c_{r-1}`, `v = c_r`, `a = N + r - 2` -/
lemma invariant (N : ℕ) (hN : 4 ≤ N) (r : ℕ) : 0 < c N r ∧ 0 < c N (r + 1) ∧
    (N + r - 1) * c N r * c N (r + 1) + 2 * c N r ^ 2 ≤ (r + 2) * c N (r + 1) ^ 2 ∧
    (r + 1) * c N (r + 1) ^ 2 ≤ (N + r - 2) * c N r * c N (r + 1) + 2 * c N r ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := c_rec N
  have hN' : (4 : ℚ) ≤ N := by exact_mod_cast hN
  induction r with
  | zero =>
    rw [zero_add, h0, h1]; push_cast
    refine ⟨by norm_num, by linarith, by nlinarith, by nlinarith⟩
  | succ r ih =>
    obtain ⟨hu, hv, i1, i2⟩ := ih
    have e := h2 r
    rw [show r + 1 + 1 = r + 2 from rfl]
    push_cast
    generalize c N r = u at *
    generalize c N (r + 1) = v at *
    generalize c N (r + 2) = w at *
    have hr : (0 : ℚ) ≤ r := Nat.cast_nonneg r
    obtain ⟨m, hm⟩ : ∃ m : ℚ, m = N - 3 := ⟨_, rfl⟩
    have hNm : (N : ℚ) = m + 3 := by linarith
    rw [hNm] at i1 i2 e ⊢
    have hm1 : 1 ≤ m := by linarith
    generalize (r : ℚ) = x at *
    have hw : w = ((m + 2 + x) * v + 2 * u) / (x + 2) := by field_simp; linarith
    have hw0 : 0 < w := by rw [hw]; positivity
    refine ⟨hv, hw0, ?_, ?_⟩
    · have key : 0 ≤ ((m + 2 + x) * m - 2 * (x + 2) ^ 2) * v ^ 2 + (2 * (m + 2 + x) * (x + 3) + 2 * m) * (u * v)
          + 4 * (x + 3) * u ^ 2 := by
        by_cases hK : 0 ≤ (m + 2 + x) * m - 2 * (x + 2) ^ 2
        · positivity
        · have h4 : 0 ≤ (2 * (x + 2) ^ 2 - (m + 2 + x) * m) * ((m + 1 + x) * (u * v) + 2 * u ^ 2 - (x + 1) * v ^ 2) :=
            mul_nonneg (by linarith) (by linarith)
          have h5 : 0 ≤ (m ^ 3 + m ^ 2 * (2 * (x + 1) + 1) + m * ((x + 1) ^ 2 + 3 * (x + 1) - 2) + 2 * (x + 1) * (x + 2)) * (u * v) := by
            refine mul_nonneg ?_ (mul_pos hu hv).le
            have : 0 ≤ (x + 1) ^ 2 + 3 * (x + 1) - 2 := by nlinarith
            positivity
          have h6 : 0 ≤ (2 * (m + 2 + x) * m - 4) * u ^ 2 := by
            refine mul_nonneg ?_ (sq_nonneg u); nlinarith
          have h7 : 0 ≤ (x + 1) * (((m + 2 + x) * m - 2 * (x + 2) ^ 2) * v ^ 2 + (2 * (m + 2 + x) * (x + 3) + 2 * m) * (u * v)
              + 4 * (x + 3) * u ^ 2) := by nlinarith
          exact nonneg_of_mul_nonneg_right h7 (by linarith)
      have h8 : (x + 1 + 2) * w ^ 2 - ((m + 3 + (x + 1) - 1) * v * w + 2 * v ^ 2)
          = (((m + 2 + x) * m - 2 * (x + 2) ^ 2) * v ^ 2 + (2 * (m + 2 + x) * (x + 3) + 2 * m) * (u * v)
          + 4 * (x + 3) * u ^ 2) / (x + 2) ^ 2 := by
        rw [hw]; field_simp; ring
      have h9 : 0 ≤ (x + 1 + 2) * w ^ 2 - ((m + 3 + (x + 1) - 1) * v * w + 2 * v ^ 2) := by
        rw [h8]; positivity
      linarith
    · have h3 : u * w ≤ v ^ 2 := by
        have : (x + 2) * (u * w) ≤ (x + 2) * v ^ 2 := by nlinarith
        exact le_of_mul_le_mul_left this (by linarith)
      nlinarith [mul_pos hv hw0]

lemma c_log_concave (N : ℕ) (hN : 4 ≤ N) (r : ℕ) : c N r * c N (r + 2) ≤ c N (r + 1) ^ 2 := by
  obtain ⟨hu, hv, i1, _⟩ := invariant N hN r
  have e := (c_rec N).2.2 r
  have hr : (0 : ℚ) ≤ r := Nat.cast_nonneg r
  have : (r + 2) * (c N r * c N (r + 2)) ≤ (r + 2) * c N (r + 1) ^ 2 := by nlinarith
  exact le_of_mul_le_mul_left this (by linarith)

/-- **Conjecture 1 of Cameron and Killpatrick.** -/
theorem log_concave (n s : ℕ) : L n s * L n (s + 2) ≤ L n (s + 1) ^ 2 := by
  by_cases hs : n < s + 2
  · have : (L n (s + 2) : ℚ) = 0 := (closed_aux n (s + 2)).2 hs
    have : L n (s + 2) = 0 := by exact_mod_cast this
    rw [this]; simp
  obtain ⟨r, hr⟩ : ∃ r, s + 2 + r = n := ⟨n - (s + 2), by omega⟩
  by_cases hn : n < 3
  · obtain ⟨rfl, rfl, rfl⟩ : s = 0 ∧ r = 0 ∧ n = 2 := by omega
    decide
  · have h1 := closed n s (r + 2) (by omega)
    have h2 := closed n (s + 1) (r + 1) (by omega)
    have h3 := closed n (s + 2) r hr
    have hc := c_log_concave (n + 1) (by omega) r
    obtain ⟨p0, p1, _⟩ := invariant (n + 1) (by omega) r
    obtain ⟨_, p2, _⟩ := invariant (n + 1) (by omega) (r + 1)
    have : (L n s : ℚ) * L n (s + 2) ≤ L n (s + 1) ^ 2 := by
      rw [h1, h2, h3, Nat.factorial_succ (s + 1), Nat.factorial_succ s]
      generalize c (n + 1) r = u at *
      generalize c (n + 1) (r + 1) = v at *
      rw [show r + 1 + 1 = r + 2 from rfl] at p2
      generalize c (n + 1) (r + 2) = w at *
      have hf : (0 : ℚ) < s.factorial := by positivity
      have hg : (0 : ℚ) < n.factorial := by positivity
      push_cast
      have e1 : (n.factorial : ℚ) / s.factorial * (w / 2 ^ (r + 2)) * (n.factorial / ((s + 1 + 1) * ((s + 1) * s.factorial)) * (u / 2 ^ r))
          = (n.factorial / ((s + 1) * s.factorial) / 2 ^ (r + 1)) ^ 2 * ((s + 1) / (s + 2) * (u * w)) := by
        field_simp; ring
      have e2 : ((n.factorial : ℚ) / ((s + 1) * s.factorial) * (v / 2 ^ (r + 1))) ^ 2
          = (n.factorial / ((s + 1) * s.factorial) / 2 ^ (r + 1)) ^ 2 * v ^ 2 := by ring
      rw [e1, e2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h4 : ((s : ℚ) + 1) / (s + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      calc _ ≤ 1 * (u * w) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ ≤ _ := by linarith
    exact_mod_cast this

end ShortChords
#print axioms ShortChords.closed
#print axioms ShortChords.log_concave
