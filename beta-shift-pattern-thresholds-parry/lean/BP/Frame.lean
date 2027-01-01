import BP.Basic

/-!
# The orbit of 1, the word `A`, and the general argument

`r β k = T_β^k(1)` and `c β k = ⌊β r β k⌋` (so `c` is the greedy β-expansion of 1).
`A` is the word `x · c`, where the prefix `x` has letters at most `D - 1` (`D = ⌊β⌋`) and
makes every boundary between digit classes crossed.
-/

namespace BP
open Finset

noncomputable def r (β : ℝ) (k : ℕ) : ℝ := orb β 1 k
noncomputable def c (β : ℝ) (k : ℕ) : ℕ := dig β (r β k)
noncomputable def D (β : ℝ) : ℕ := ⌊β⌋₊

/-- β is a Parry number: the orbit of 1 under the β-transformation is finite. -/
def IsParry (β : ℝ) : Prop := 1 < β ∧ (Set.range (orb β 1)).Finite

lemma V_congr (β : ℝ) (f g : ℕ → ℕ) :
    ∀ len s s' z, (∀ t < len, f (s + t) = g (s' + t)) → V β f s len z = V β g s' len z := by
  intro len
  induction len with
  | zero => intro s s' z _; rfl
  | succ len ih =>
    intro s s' z h
    rw [V_succ, V_succ, ih (s + 1) (s' + 1) z (fun t ht => by
      have := h (t + 1) (by omega)
      rw [show s + 1 + t = s + (t + 1) by omega, show s' + 1 + t = s' + (t + 1) by omega]
      exact this)]
    have := h 0 (by omega); simp only [add_zero] at this; rw [this]

section
variable {β : ℝ} (hβ : 1 < β)
include hβ

lemma r_nonneg (k : ℕ) : 0 ≤ r β k := orb_nonneg zero_le_one k

lemma r_lt_one {k : ℕ} (hk : 1 ≤ k) : r β k < 1 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold r; rw [orb_succ]; exact Int.fract_lt_one _

lemma r_le_one (k : ℕ) : r β k ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; exact le_rfl
  · exact (r_lt_one hβ h).le

lemma r_step (k : ℕ) : β * r β k = c β k + r β (k + 1) :=
  orb_step (by linarith) zero_le_one k

lemma r_V (s len : ℕ) : r β s = V β (c β) s len (r β (s + len)) :=
  V_orbit (by linarith) zero_le_one len s

omit hβ in
lemma r_shift {a b : ℕ} (h : r β a = r β b) (t : ℕ) : r β (a + t) = r β (b + t) := by
  unfold r at *; rw [orb_add, orb_add, h]

lemma D_pos : 1 ≤ D β := Nat.le_floor (by simpa using hβ.le)

lemma D_le : (D β : ℝ) ≤ β := Nat.floor_le (by linarith)

omit hβ in
lemma lt_D1 : β < D β + 1 := Nat.lt_floor_add_one β

omit hβ in
lemma c_zero : c β 0 = D β := by simp [c, r, orb_zero, dig, D]

lemma c_le (k : ℕ) : c β k ≤ D β := by
  have := dig_mono (β := β) (by linarith) (r_le_one hβ k)
  simpa [c, dig, D] using this

/-- Equal digit sequences from two points of the orbit of 1 force equal points. -/
lemma r_eq_of_c {a b : ℕ} (h : ∀ t, c β (a + t) = c β (b + t)) : r β a = r β b := by
  have hβ0 : 0 < β := by linarith
  by_contra hne
  have hd : 0 < |r β a - r β b| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (1 / |r β a - r β b|) hβ
  have ea := r_V hβ a t
  have eb := r_V hβ b t
  rw [V_affine hβ0] at ea eb
  have hv : V β (c β) a t 0 = V β (c β) b t 0 := V_congr β _ _ t a b 0 (fun s _ => h s)
  have hpos : 0 < β ^ t := pow_pos hβ0 t
  have hdiff : r β a - r β b = (r β (a + t) - r β (b + t)) / β ^ t := by
    rw [ea, eb, hv]; field_simp; ring
  have h1 : |r β (a + t) - r β (b + t)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [r_nonneg hβ (a + t), r_nonneg hβ (b + t),
      r_le_one hβ (a + t), r_le_one hβ (b + t)]
  have h2 : |r β a - r β b| ≤ 1 / β ^ t := by
    rw [hdiff, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right h1 hpos.le
  have h3 : 1 / β ^ t < |r β a - r β b| := by
    rw [div_lt_iff₀ hpos]; rw [div_lt_iff₀ hd] at ht; linarith
  linarith

end

/-! ## The word -/

def L0 (D : ℕ) : ℕ := 4 * (D - 1) + 1

def Pw (D k : ℕ) : ℕ :=
  if k < 2 * (D - 1) then (if k % 2 = 0 then k / 2 + 1 else 0)
  else if k < 4 * (D - 1) then (if k % 2 = 0 then (k - 2 * (D - 1)) / 2 else D - 1)
  else D - 1

noncomputable def A (β : ℝ) (k : ℕ) : ℕ :=
  if k < L0 (D β) then Pw (D β) k else c β (k - L0 (D β))

lemma A_pre {β : ℝ} {k : ℕ} (hk : k < L0 (D β)) : A β k ≤ D β - 1 := by
  unfold A; rw [if_pos hk]; unfold Pw; split_ifs <;> omega

lemma A_d (β : ℝ) (j : ℕ) : A β (L0 (D β) + j) = c β j := by
  unfold A; rw [if_neg (by omega)]; congr 1; omega

lemma A_le {β : ℝ} (hβ : 1 < β) (k : ℕ) : A β k ≤ D β := by
  by_cases hk : k < L0 (D β)
  · have := A_pre hk; omega
  · have := A_d β (k - L0 (D β)); rw [show L0 (D β) + (k - L0 (D β)) = k by omega] at this
    rw [this]; exact c_le hβ _

lemma A_last (β : ℝ) : A β (L0 (D β) - 1) = D β - 1 := by
  unfold A; rw [if_pos (by unfold L0; omega)]; unfold Pw L0; split_ifs <;> omega

lemma A_X {β : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ D β - 1) :
    A β (2 * (D β - 1) + 2 * (k - 1)) = k - 1 ∧ A β (2 * (D β - 1) + 2 * (k - 1) + 1) = D β - 1 := by
  unfold A L0
  constructor
  · rw [if_pos (by omega)]; unfold Pw; split_ifs <;> omega
  · rw [if_pos (by omega)]; unfold Pw; split_ifs <;> omega

lemma A_Y {β : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ D β - 1) :
    A β (2 * (k - 1)) = k ∧ A β (2 * (k - 1) + 1) = 0 := by
  unfold A L0
  constructor
  · rw [if_pos (by omega)]; unfold Pw; split_ifs <;> omega
  · rw [if_pos (by omega)]; unfold Pw; split_ifs <;> omega

/-- The prefix keeps values below 1: if the suffix starting at the end of the prefix has value
`< 1` then so do all suffixes inside the prefix. -/
lemma prefix_ok {β β' : ℝ} (hβ : 1 < β) (hbb : β < β') (N : ℕ) (hN : L0 (D β) ≤ N) {z : ℝ}
    (hz : 0 ≤ z) (h : V β' (A β) (L0 (D β)) (N - L0 (D β)) z < 1) :
    ∀ k ≤ L0 (D β), V β' (A β) k (N - k) z < 1 := by
  have hβ' : 0 < β' := by linarith
  have hD : (D β : ℝ) < β' := lt_of_le_of_lt (D_le hβ) hbb
  suffices ∀ t ≤ L0 (D β), V β' (A β) (L0 (D β) - t) (N - (L0 (D β) - t)) z < 1 by
    intro k hk; have := this (L0 (D β) - k) (by omega)
    rwa [show L0 (D β) - (L0 (D β) - k) = k by omega] at this
  intro t
  induction t with
  | zero => intro _; simpa using h
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    set k := L0 (D β) - (t + 1) with hk
    have e1 : L0 (D β) - t = k + 1 := by omega
    rw [e1] at ih'
    rw [show N - k = (N - (k + 1)) + 1 by omega, V_succ]
    have hA := A_pre (β := β) (k := k) (by omega)
    have hD1 := D_pos hβ
    have : ((A β k : ℕ) : ℝ) ≤ (D β : ℝ) - 1 := by
      have : (A β k : ℝ) ≤ ((D β - 1 : ℕ) : ℝ) := by exact_mod_cast hA
      rw [Nat.cast_sub hD1] at this; simpa using this
    rw [div_lt_one hβ']; linarith

/-! ## The general argument -/

/-- The framework: given the distinctness of the tails of `A` among the first `n` points
(except for one "special" pair), realisations at every `β' > β` with digits `A` on any window
and the special pair in order, and the case-specific lower-bound chain, some permutation has
`B(π) = β`. -/
theorem frame {β : ℝ} (hβ : 1 < β) (n : ℕ) (hn : L0 (D β) + 1 < n)
    (special : ℕ → ℕ → Prop) (hsp : ∀ i j, special i j → i < j ∧ j < n)
    (hdist : ∀ i j, i < j → j < n → ¬ special i j → ∃ t, A β (i + t) ≠ A β (j + t))
    (hexists : ∀ β', β < β' → ∀ W : ℕ, ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧
      (∀ k < W, dig β' (orb β' x k) = A β k) ∧ (∀ i j, special i j → orb β' x i < orb β' x j))
    (hchain : ∀ b, 1 < b → b ≤ β → ∀ x, 0 ≤ x → x < 1 →
      (∀ i, i + 1 < n → A β i ≤ dig b (orb b x i)) →
      (∀ i j, special i j → orb b x i < orb b x j) → False) :
    ∃ π : Equiv.Perm (Fin n), Bplus π = β := by
  classical
  -- first differences
  let fd : ℕ → ℕ → ℕ := fun i j =>
    if h : ∃ t, A β (i + t) ≠ A β (j + t) then Nat.find h else 0
  let F := ((Finset.range n) ×ˢ (Finset.range n)).sup (fun p => fd p.1 p.2)
  have hF : ∀ i j, i < n → j < n → fd i j ≤ F := by
    intro i j hi hj
    have hm : (i, j) ∈ (Finset.range n) ×ˢ (Finset.range n) :=
      Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hj⟩
    exact Finset.le_sup (f := fun p : ℕ × ℕ => fd p.1 p.2) hm
  set W := n + F + 1 with hW
  -- comparisons along a realisation with digits `A` on the window
  have cmp : ∀ (β' x : ℝ), 0 < β' → 0 ≤ x → (∀ k < W, dig β' (orb β' x k) = A β k) →
      ∀ i j, i < n → j < n → (h : ∃ t, A β (i + t) ≠ A β (j + t)) →
      (A β (i + Nat.find h) < A β (j + Nat.find h) → orb β' x i < orb β' x j) := by
    intro β' x hβ' hx hd i j hi hj h hlt
    have hfd : fd i j = Nat.find h := by simp only [fd, dif_pos h]
    have hb := hF i j hi hj
    rw [hfd] at hb
    apply lex_lt hβ' hx (Nat.find h) i j
    · intro s hs
      have := Nat.find_min h hs
      push Not at this
      rw [hd (i + s) (by omega), hd (j + s) (by omega)]; exact this
    · rw [hd _ (by omega), hd _ (by omega)]; exact hlt
  -- the order of two distinct non-special points is forced by A
  have hsymm : ∀ i j, (∃ t, A β (i + t) ≠ A β (j + t)) → (∃ t, A β (j + t) ≠ A β (i + t)) :=
    fun i j ⟨t, ht⟩ => ⟨t, Ne.symm ht⟩
  have findsymm : ∀ i j (h : ∃ t, A β (i + t) ≠ A β (j + t)),
      Nat.find (hsymm i j h) = Nat.find h := by
    intro i j h
    apply le_antisymm
    · exact Nat.find_min' _ (Ne.symm (Nat.find_spec h))
    · exact Nat.find_min' _ (Ne.symm (Nat.find_spec (hsymm i j h)))
  -- stability: any two good realisations have the same pattern
  have stable : ∀ (β₁ x₁ β₂ x₂ : ℝ), 0 < β₁ → 0 ≤ x₁ → (∀ k < W, dig β₁ (orb β₁ x₁ k) = A β k) →
      (∀ i j, special i j → orb β₁ x₁ i < orb β₁ x₁ j) →
      0 < β₂ → 0 ≤ x₂ → (∀ k < W, dig β₂ (orb β₂ x₂ k) = A β k) →
      (∀ i j, special i j → orb β₂ x₂ i < orb β₂ x₂ j) →
      ∀ i j, i < n → j < n → (orb β₁ x₁ i < orb β₁ x₁ j ↔ orb β₂ x₂ i < orb β₂ x₂ j) := by
    intro β₁ x₁ β₂ x₂ h1 hx1 hd1 hs1 h2 hx2 hd2 hs2
    -- key: for an ordered pair (i, j) the outcome in any good realisation
    have key : ∀ i j, i < j → j < n →
        ((orb β₁ x₁ i < orb β₁ x₁ j ∧ orb β₂ x₂ i < orb β₂ x₂ j) ∨
         (orb β₁ x₁ j < orb β₁ x₁ i ∧ orb β₂ x₂ j < orb β₂ x₂ i)) := by
      intro i j hij hj
      by_cases hs : special i j
      · exact Or.inl ⟨hs1 i j hs, hs2 i j hs⟩
      · have h := hdist i j hij hj hs
        have hne := Nat.find_spec h
        rcases lt_or_gt_of_ne hne with hl | hl
        · exact Or.inl ⟨cmp β₁ x₁ h1 hx1 hd1 i j (by omega) hj h hl,
            cmp β₂ x₂ h2 hx2 hd2 i j (by omega) hj h hl⟩
        · have h' := hsymm i j h
          have hl' : A β (j + Nat.find h') < A β (i + Nat.find h') := by
            rw [findsymm]; exact hl
          exact Or.inr ⟨cmp β₁ x₁ h1 hx1 hd1 j i hj (by omega) h' hl',
            cmp β₂ x₂ h2 hx2 hd2 j i hj (by omega) h' hl'⟩
    intro i j hi hj
    rcases lt_trichotomy i j with hij | rfl | hij
    · rcases key i j hij hj with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨fun _ => b, fun _ => a⟩
      · exact ⟨fun h => absurd h (not_lt.2 a.le), fun h => absurd h (not_lt.2 b.le)⟩
    · simp
    · rcases key j i hij hi with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨fun h => absurd h (not_lt.2 a.le), fun h => absurd h (not_lt.2 b.le)⟩
      · exact ⟨fun _ => b, fun _ => a⟩
  -- distinct points in a good realisation
  have distinct : ∀ (β₁ x₁ : ℝ), 0 < β₁ → 0 ≤ x₁ → (∀ k < W, dig β₁ (orb β₁ x₁ k) = A β k) →
      (∀ i j, special i j → orb β₁ x₁ i < orb β₁ x₁ j) →
      ∀ i j, i < n → j < n → i ≠ j → orb β₁ x₁ i ≠ orb β₁ x₁ j := by
    intro β₁ x₁ h1 hx1 hd1 hs1
    have key : ∀ i j, i < j → j < n → orb β₁ x₁ i ≠ orb β₁ x₁ j := by
      intro i j hij hj
      by_cases hs : special i j
      · exact ne_of_lt (hs1 i j hs)
      · have h := hdist i j hij hj hs
        rcases lt_or_gt_of_ne (Nat.find_spec h) with hl | hl
        · exact ne_of_lt (cmp β₁ x₁ h1 hx1 hd1 i j (by omega) hj h hl)
        · have h' := hsymm i j h
          have hl' : A β (j + Nat.find h') < A β (i + Nat.find h') := by rw [findsymm]; exact hl
          exact ne_of_gt (cmp β₁ x₁ h1 hx1 hd1 j i hj (by omega) h' hl')
    intro i j hi hj hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h hj
    · exact (key j i h hi).symm
  -- the reference realisation
  set β₁ : ℝ := (β + (D β + 1)) / 2 with hβ₁
  have hβ1a : β < β₁ := by have := lt_D1 (β := β); rw [hβ₁]; linarith
  have hβ1b : β₁ < D β + 1 := by have := lt_D1 (β := β); rw [hβ₁]; linarith
  have hβ1p : 0 < β₁ := by linarith
  obtain ⟨x₁, hx1, hx1', hd1, hs1⟩ := hexists β₁ hβ1a W
  set y := orb β₁ x₁ with hy
  have hinj : Function.Injective (fun i : Fin n => y i) := by
    intro i j hij
    by_contra hne
    exact distinct β₁ x₁ hβ1p hx1 hd1 hs1 i j i.2 j.2 (fun h => hne (Fin.ext h)) hij
  obtain ⟨π, hπ⟩ := exists_perm _ hinj
  refine ⟨π, Bplus_eq π hβ.le ?_ ?_⟩
  · -- lower bound
    intro b hb1 hbβ ⟨x₂, hx2, hx2', hall⟩
    have hb0 : 0 < b := by linarith
    have hsame : ∀ i j, i < n → j < n → (y i < y j ↔ orb b x₂ i < orb b x₂ j) := by
      intro i j hi hj
      have := hall ⟨i, hi⟩ ⟨j, hj⟩
      have h2 := hπ ⟨i, hi⟩ ⟨j, hj⟩
      simp only at this h2
      rw [this, h2]
    have hdl := digit_lower hβ1p hb0 hx1 hx2 hsame (D β)
      (fun i hi => by rw [hd1 i (by omega)]; exact A_le hβ i)
      (by
        intro k hk1 hkD
        by_cases hk : k ≤ D β - 1
        · refine ⟨2 * (D β - 1) + 2 * (k - 1), 2 * (k - 1), ?_, ?_, ?_, ?_, ?_⟩
          · unfold L0 at hn; omega
          · unfold L0 at hn; omega
          · rw [hd1 _ (by unfold L0 at hn; omega)]; exact (A_X hk1 hk).1
          · rw [hd1 _ (by unfold L0 at hn; omega)]; exact (A_Y hk1 hk).1
          · apply lt_of_dig_lt hβ1p.le
            rw [hd1 _ (by unfold L0 at hn; omega), hd1 _ (by unfold L0 at hn; omega),
              (A_X hk1 hk).2, (A_Y hk1 hk).2]
            omega
        · have hkD' : k = D β := by omega
          subst hkD'
          refine ⟨L0 (D β) - 1, L0 (D β), ?_, ?_, ?_, ?_, ?_⟩
          · unfold L0 at hn ⊢; omega
          · omega
          · rw [hd1 _ (by unfold L0 at hn ⊢; omega)]; exact A_last β
          · rw [hd1 _ (by omega)]
            have := A_d β 0; simp only [add_zero] at this; rw [this, c_zero]
          · rw [show L0 (D β) - 1 + 1 = L0 (D β) by unfold L0; omega]
            have e := orb_step hβ1p.le hx1 (L0 (D β))
            rw [hd1 _ (by omega)] at e
            have := A_d β 0; simp only [add_zero] at this; rw [this, c_zero] at e
            have h0 := orb_nonneg (β := β₁) hx1 (L0 (D β))
            have h1 := orb_lt_one (β := β₁) hx1' (L0 (D β))
            have : (β₁ - 1) * orb β₁ x₁ (L0 (D β)) ≤ β₁ - 1 := by
              have := mul_le_mul_of_nonneg_left h1.le (by linarith : (0 : ℝ) ≤ β₁ - 1)
              linarith
            nlinarith)
    apply hchain b hb1 hbβ x₂ hx2 hx2'
    · intro i hi; have := hdl i hi; rwa [hd1 i (by omega)] at this
    · intro i j hs
      obtain ⟨hij, hj⟩ := hsp i j hs
      exact (hsame i j (by omega) hj).1 (hs1 i j hs)
  · -- upper bound
    intro b hb
    obtain ⟨x, hx, hx', hd, hs⟩ := hexists b hb W
    refine ⟨x, hx, hx', fun i j => ?_⟩
    rw [hπ]
    exact (stable β₁ x₁ b x hβ1p hx1 hd1 hs1 (by linarith) hx hd hs i j i.2 j.2).symm

end BP
