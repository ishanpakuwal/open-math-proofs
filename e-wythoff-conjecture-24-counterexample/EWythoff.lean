import Mathlib

/-!
# Ho's Conjecture 24 for E-Wythoff is false

AI-assisted proof (Claude). N. B. Ho, *Two variants of Wythoff's game preserving its
P-positions*, arXiv:1202.3186, Section 3.

* `Move`, `G`          the moves of E-Wythoff and the Sprague–Grundy value (least value not reached
                       by a move), defined literally
* `G_mexF`             `G` is the least zero bit of a bit mask of the values reached, built from five
                       masks (one pile, other pile, both piles, and the two extra move types)
* `rows`, `G_rows`     a table computed row by row from these masks, proved equal to `G`
* `G_35_107`           `G_E(35, 107) = 56`, by kernel evaluation (`decide +kernel`, no `native_decide`)
* `not_conjecture24`   Conjecture 24 is false
* `conjecture24_below_35`   it holds for every `a` from 4 to 34
* `table2_correct`     the values agree with the paper's Table 2
-/

section WyA

namespace EW

/-- The moves of E-Wythoff from `(a, b)` to `(c, d)` (Ho, arXiv:1202.3186, Section 3): take
`k ≥ 1` from one pile, or `k` from both piles, or `k` from the smaller pile and `l` from the
other with `1 ≤ l < k` (if the piles are equal, either pile counts as the smaller one). -/
def Move (a b c d : ℕ) : Prop :=
  (∃ k, 1 ≤ k ∧ k ≤ a ∧ c = a - k ∧ d = b) ∨
  (∃ k, 1 ≤ k ∧ k ≤ b ∧ c = a ∧ d = b - k) ∨
  (∃ k, 1 ≤ k ∧ k ≤ a ∧ k ≤ b ∧ c = a - k ∧ d = b - k) ∨
  (a ≤ b ∧ ∃ k l, 1 ≤ l ∧ l < k ∧ k ≤ a ∧ l ≤ b ∧ c = a - k ∧ d = b - l) ∨
  (b ≤ a ∧ ∃ k l, 1 ≤ l ∧ l < k ∧ k ≤ b ∧ l ≤ a ∧ c = a - l ∧ d = b - k)

lemma Move.lt {a b c d : ℕ} (h : Move a b c d) : c + d < a + b := by
  rcases h with ⟨k, _, _, rfl, rfl⟩ | ⟨k, _, _, rfl, rfl⟩ | ⟨k, _, _, _, rfl, rfl⟩ |
    ⟨_, k, l, _, _, _, _, rfl, rfl⟩ | ⟨_, k, l, _, _, _, _, rfl, rfl⟩ <;> omega

/-- The Sprague–Grundy value: the least value that no move reaches. -/
noncomputable def G (a b : ℕ) : ℕ :=
  sInf {v | ¬ ∃ c d, ∃ h : Move a b c d, G c d = v}
termination_by a + b
decreasing_by exact h.lt

end EW

end WyA

section WyB

namespace EW

lemma G_unfold (a b : ℕ) : G a b = sInf {v | ¬ ∃ c d, ∃ h : Move a b c d, G c d = v} := by
  rw [G]

/-- `G(a, b) ≤ a + b` (the paper's Theorem 22). -/
lemma G_le : ∀ n a b, a + b = n → G a b ≤ a + b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn
  rw [G_unfold]
  apply Nat.sInf_le
  rintro ⟨c, d, h, e⟩
  have := ih _ (hn ▸ h.lt) c d rfl
  have := h.lt
  omega

lemma G_eq {a b v : ℕ} (h1 : ¬ ∃ c d, Move a b c d ∧ G c d = v)
    (h2 : ∀ u < v, ∃ c d, Move a b c d ∧ G c d = u) : G a b = v := by
  rw [G_unfold]
  set T := {v | ¬ ∃ c d, ∃ h : Move a b c d, G c d = v}
  have hv : v ∈ T := fun ⟨c, d, h, e⟩ => h1 ⟨c, d, h, e⟩
  have hs : sInf T ∈ T := Nat.sInf_mem ⟨v, hv⟩
  refine le_antisymm (Nat.sInf_le hv) (not_lt.1 fun hlt => ?_)
  obtain ⟨c, d, h, e⟩ := h2 _ hlt
  exact hs ⟨c, d, h, e⟩

/-! ### Bit masks of the values reached by each kind of move -/

noncomputable def Rs : ℕ → ℕ → ℕ
  | 0, _ => 0
  | a + 1, b => Rs a b ||| 2 ^ G a b

noncomputable def Cs (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => Cs a b ||| 2 ^ G a b

noncomputable def Es : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | a + 1, b + 1 => Es a b ||| 2 ^ G a b

noncomputable def Fs : ℕ → ℕ → ℕ
  | 0, _ => 0
  | a + 1, b => Fs a b ||| Es a b

noncomputable def F's (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => F's a b ||| Es a b

lemma bit_or_pow (m g u : ℕ) : (m ||| 2 ^ g).testBit u = (m.testBit u || decide (g = u)) := by
  rw [Nat.testBit_lor, Nat.testBit_two_pow]

lemma Rs_bit (a b u : ℕ) : (Rs a b).testBit u ↔ ∃ k, 1 ≤ k ∧ k ≤ a ∧ G (a - k) b = u := by
  induction a with
  | zero => simp [Rs]
  | succ a ih =>
    rw [Rs, bit_or_pow, Bool.or_eq_true, ih, decide_eq_true_iff]
    constructor
    · rintro (⟨k, h1, h2, h⟩ | h)
      · exact ⟨k + 1, by omega, by omega, by convert h using 2; omega⟩
      · exact ⟨1, le_rfl, by omega, by simpa using h⟩
    · rintro ⟨k, h1, h2, h⟩
      rcases Nat.lt_or_ge 1 k with hk | hk
      · exact Or.inl ⟨k - 1, by omega, by omega, by convert h using 2; omega⟩
      · exact Or.inr (by convert h using 2; omega)

lemma Cs_bit (a b u : ℕ) : (Cs a b).testBit u ↔ ∃ k, 1 ≤ k ∧ k ≤ b ∧ G a (b - k) = u := by
  induction b with
  | zero => simp [Cs]
  | succ b ih =>
    rw [Cs, bit_or_pow, Bool.or_eq_true, ih, decide_eq_true_iff]
    constructor
    · rintro (⟨k, h1, h2, h⟩ | h)
      · exact ⟨k + 1, by omega, by omega, by convert h using 2; omega⟩
      · exact ⟨1, le_rfl, by omega, by simpa using h⟩
    · rintro ⟨k, h1, h2, h⟩
      rcases Nat.lt_or_ge 1 k with hk | hk
      · exact Or.inl ⟨k - 1, by omega, by omega, by convert h using 2; omega⟩
      · exact Or.inr (by convert h using 2; omega)

lemma Es_bit (a b u : ℕ) :
    (Es a b).testBit u ↔ ∃ k, 1 ≤ k ∧ k ≤ a ∧ k ≤ b ∧ G (a - k) (b - k) = u := by
  induction a generalizing b with
  | zero => simp [Es]
  | succ a ih =>
    rcases b with _ | b
    · simp [Es]
    rw [Es, bit_or_pow, Bool.or_eq_true, ih, decide_eq_true_iff]
    constructor
    · rintro (⟨k, h1, h2, h3, h⟩ | h)
      · exact ⟨k + 1, by omega, by omega, by omega, by convert h using 2 <;> omega⟩
      · exact ⟨1, le_rfl, by omega, by omega, by simpa using h⟩
    · rintro ⟨k, h1, h2, h3, h⟩
      rcases Nat.lt_or_ge 1 k with hk | hk
      · exact Or.inl ⟨k - 1, by omega, by omega, by omega, by convert h using 2 <;> omega⟩
      · exact Or.inr (by convert h using 2 <;> omega)

lemma Fs_bit (a b u : ℕ) : (Fs a b).testBit u ↔
    ∃ k l, 1 ≤ l ∧ l < k ∧ k ≤ a ∧ l ≤ b ∧ G (a - k) (b - l) = u := by
  induction a with
  | zero => simp [Fs]
  | succ a ih =>
    rw [Fs, Nat.testBit_lor, Bool.or_eq_true, ih, Es_bit]
    constructor
    · rintro (⟨k, l, h1, h2, h3, h4, h⟩ | ⟨k, h1, h2, h3, h⟩)
      · exact ⟨k + 1, l, h1, by omega, by omega, h4, by convert h using 2; omega⟩
      · exact ⟨k + 1, k, h1, by omega, by omega, h3, by convert h using 2; omega⟩
    · rintro ⟨k, l, h1, h2, h3, h4, h⟩
      rcases Nat.lt_or_ge (l + 1) k with hk | hk
      · exact Or.inl ⟨k - 1, l, h1, by omega, by omega, h4, by convert h using 2; omega⟩
      · exact Or.inr ⟨l, h1, by omega, h4, by convert h using 2; omega⟩

lemma F's_bit (a b u : ℕ) : (F's a b).testBit u ↔
    ∃ k l, 1 ≤ l ∧ l < k ∧ k ≤ b ∧ l ≤ a ∧ G (a - l) (b - k) = u := by
  induction b with
  | zero => simp [F's]
  | succ b ih =>
    rw [F's, Nat.testBit_lor, Bool.or_eq_true, ih, Es_bit]
    constructor
    · rintro (⟨k, l, h1, h2, h3, h4, h⟩ | ⟨k, h1, h2, h3, h⟩)
      · exact ⟨k + 1, l, h1, by omega, by omega, h4, by convert h using 2; omega⟩
      · exact ⟨k + 1, k, h1, by omega, by omega, h2, by convert h using 2; omega⟩
    · rintro ⟨k, l, h1, h2, h3, h4, h⟩
      rcases Nat.lt_or_ge (l + 1) k with hk | hk
      · exact Or.inl ⟨k - 1, l, h1, by omega, by omega, h4, by convert h using 2; omega⟩
      · exact Or.inr ⟨l, h1, h4, by omega, by convert h using 2; omega⟩

/-- All values reached in one move from `(a, b)`, as a bit mask. -/
noncomputable def mask (a b : ℕ) : ℕ :=
  Rs a b ||| Cs a b ||| Es a b ||| (if a ≤ b then Fs a b else 0) ||| (if b ≤ a then F's a b else 0)

lemma mask_bit (a b u : ℕ) : (mask a b).testBit u ↔ ∃ c d, Move a b c d ∧ G c d = u := by
  simp only [mask, Nat.testBit_lor, Bool.or_eq_true, apply_ite (fun m => Nat.testBit m u),
    Nat.zero_testBit, Rs_bit, Cs_bit, Es_bit]
  constructor
  · rintro ((((⟨k, h1, h2, h⟩ | ⟨k, h1, h2, h⟩) | ⟨k, h1, h2, h3, h⟩) | h) | h)
    · exact ⟨_, _, Or.inl ⟨k, h1, h2, rfl, rfl⟩, h⟩
    · exact ⟨_, _, Or.inr (Or.inl ⟨k, h1, h2, rfl, rfl⟩), h⟩
    · exact ⟨_, _, Or.inr (Or.inr (Or.inl ⟨k, h1, h2, h3, rfl, rfl⟩)), h⟩
    · split_ifs at h with hab
      · obtain ⟨k, l, h1, h2, h3, h4, h⟩ := (Fs_bit _ _ _).1 h
        exact ⟨_, _, Or.inr (Or.inr (Or.inr (Or.inl ⟨hab, k, l, h1, h2, h3, h4, rfl, rfl⟩))), h⟩
    · split_ifs at h with hab
      · obtain ⟨k, l, h1, h2, h3, h4, h⟩ := (F's_bit _ _ _).1 h
        exact ⟨_, _, Or.inr (Or.inr (Or.inr (Or.inr ⟨hab, k, l, h1, h2, h3, h4, rfl, rfl⟩))), h⟩
  · rintro ⟨c, d, hm, h⟩
    rcases hm with ⟨k, h1, h2, rfl, rfl⟩ | ⟨k, h1, h2, rfl, rfl⟩ | ⟨k, h1, h2, h3, rfl, rfl⟩ |
      ⟨hab, k, l, h1, h2, h3, h4, rfl, rfl⟩ | ⟨hab, k, l, h1, h2, h3, h4, rfl, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨k, h1, h2, h⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, h1, h2, h⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨k, h1, h2, h3, h⟩))
    · refine Or.inl (Or.inr ?_)
      rw [if_pos hab]; exact (Fs_bit _ _ _).2 ⟨k, l, h1, h2, h3, h4, h⟩
    · refine Or.inr ?_
      rw [if_pos hab]; exact (F's_bit _ _ _).2 ⟨k, l, h1, h2, h3, h4, h⟩

lemma mask_bit_lt {a b u : ℕ} (h : (mask a b).testBit u) : u < a + b := by
  obtain ⟨c, d, hm, rfl⟩ := (mask_bit a b u).1 h
  have := G_le _ c d rfl
  have := hm.lt
  omega

/-! ### The computation -/

def mexGo (m : ℕ) : ℕ → ℕ → ℕ
  | i, 0 => i
  | i, n + 1 => if m.testBit i then mexGo m (i + 1) n else i

/-- The least zero bit of `m`, searched among the first 300 bits. -/
def mexF (m : ℕ) : ℕ := mexGo m 0 300

lemma mexGo_spec (m : ℕ) : ∀ n i, i ≤ mexGo m i n ∧
    (∀ u, i ≤ u → u < mexGo m i n → m.testBit u) ∧
    (mexGo m i n = i + n ∨ m.testBit (mexGo m i n) = false) := by
  intro n
  induction n with
  | zero => intro i; simp [mexGo]; intro u h1 h2; omega
  | succ n ih =>
    intro i
    by_cases hb : m.testBit i
    · simp only [mexGo, hb, if_true]
      obtain ⟨h1, h2, h3⟩ := ih (i + 1)
      refine ⟨by omega, fun u hu1 hu2 => ?_, by rcases h3 with h | h; (left; omega); (right; exact h)⟩
      rcases Nat.eq_or_lt_of_le hu1 with rfl | hu
      · exact hb
      · exact h2 u hu hu2
    · simp only [mexGo, hb, if_false, Bool.false_eq_true]
      refine ⟨le_rfl, fun u h1 h2 => by omega, Or.inr (by simpa using hb)⟩

lemma G_mexF (a b : ℕ) (h : a + b ≤ 300) : G a b = mexF (mask a b) := by
  obtain ⟨-, h2, h3⟩ := mexGo_spec (mask a b) 300 0
  have h4 : (mask a b).testBit (mexF (mask a b)) = false := by
    rcases h3 with h3 | h3
    · cases hb : (mask a b).testBit (mexF (mask a b))
      · rfl
      · have := mask_bit_lt hb; unfold mexF at this; omega
    · exact h3
  apply G_eq
  · intro hc; rw [← mask_bit, h4] at hc; exact absurd hc (by simp)
  · intro u hu; exact (mask_bit a b u).1 (h2 u (Nat.zero_le _) hu)

end EW

end WyB

section WyC

namespace EW

/-- One entry of the table: the value and the five masks at `(a, b)`. -/
structure En where
  g : ℕ
  R : ℕ
  C : ℕ
  E : ℕ
  F : ℕ
  F' : ℕ

def z : En := ⟨0, 0, 0, 0, 0, 0⟩

/-- New entry at `(a, b)` from `p = (a-1, b)`, `pp = (a-1, b-1)` and `np = (a, b-1)`. -/
def f (a b : ℕ) (p pp np : En) : En :=
  let R := if a = 0 then 0 else p.R ||| 2 ^ p.g
  let C := if b = 0 then 0 else np.C ||| 2 ^ np.g
  let E := if a = 0 ∨ b = 0 then 0 else pp.E ||| 2 ^ pp.g
  let F := if a = 0 then 0 else p.F ||| p.E
  let F' := if b = 0 then 0 else np.F' ||| np.E
  ⟨mexF (R ||| C ||| E ||| (if a ≤ b then F else 0) ||| (if b ≤ a then F' else 0)), R, C, E, F, F'⟩

/-- Row `a` from row `a - 1`, left to right. -/
def scan (a : ℕ) : ℕ → List En → En → En → List En
  | _, [], _, _ => []
  | b, p :: ps, pp, np => let n := f a b p pp np; n :: scan a (b + 1) ps p n

/-- Rows `0, …, a` of the table, columns `0, …, B`. -/
def rows (B : ℕ) : ℕ → List En
  | 0 => scan 0 0 (List.replicate (B + 1) z) z z
  | a + 1 => scan (a + 1) 0 (rows B a) z z

/-- The true entry. -/
noncomputable def Sp (a b : ℕ) : En := ⟨G a b, Rs a b, Cs a b, Es a b, Fs a b, F's a b⟩

lemma f_spec (a b : ℕ) (h : a + b ≤ 300) (p pp np : En) (hp : a ≠ 0 → p = Sp (a - 1) b)
    (hpp : a ≠ 0 → b ≠ 0 → pp = Sp (a - 1) (b - 1)) (hnp : b ≠ 0 → np = Sp a (b - 1)) :
    f a b p pp np = Sp a b := by
  have hR : (if a = 0 then 0 else p.R ||| 2 ^ p.g) = Rs a b := by
    rcases a with _ | a
    · simp [Rs]
    · rw [hp (by omega)]; simp [Sp, Rs]
  have hC : (if b = 0 then 0 else np.C ||| 2 ^ np.g) = Cs a b := by
    rcases b with _ | b
    · simp [Cs]
    · rw [hnp (by omega)]; simp [Sp, Cs]
  have hE : (if a = 0 ∨ b = 0 then 0 else pp.E ||| 2 ^ pp.g) = Es a b := by
    rcases a with _ | a
    · simp [Es]
    rcases b with _ | b
    · simp [Es]
    rw [hpp (by omega) (by omega)]; simp [Sp, Es]
  have hF : (if a = 0 then 0 else p.F ||| p.E) = Fs a b := by
    rcases a with _ | a
    · simp [Fs]
    · rw [hp (by omega)]; simp [Sp, Fs]
  have hF' : (if b = 0 then 0 else np.F' ||| np.E) = F's a b := by
    rcases b with _ | b
    · simp [F's]
    · rw [hnp (by omega)]; simp [Sp, F's]
  unfold f
  dsimp only
  rw [hR, hC, hE, hF, hF', show (Rs a b ||| Cs a b ||| Es a b ||| (if a ≤ b then Fs a b else 0) |||
    (if b ≤ a then F's a b else 0)) = mask a b from rfl, ← G_mexF a b h]
  rfl

lemma scan_eq (a : ℕ) : ∀ (ps : List En) (b0 : ℕ) (pp np : En), a + b0 + ps.length ≤ 301 →
    (a ≠ 0 → ps = (List.range' b0 ps.length).map (Sp (a - 1))) →
    (a ≠ 0 → b0 ≠ 0 → pp = Sp (a - 1) (b0 - 1)) → (b0 ≠ 0 → np = Sp a (b0 - 1)) →
    scan a b0 ps pp np = (List.range' b0 ps.length).map (Sp a) := by
  intro ps
  induction ps with
  | nil => intros; rfl
  | cons p ps ih =>
    intro b0 pp np hl hps hpp hnp
    rw [List.length_cons, List.range'_succ, List.map_cons] at hps ⊢
    have hp : a ≠ 0 → p = Sp (a - 1) b0 := fun ha => (List.cons.inj (hps ha)).1
    have hps' : a ≠ 0 → ps = (List.range' (b0 + 1) ps.length).map (Sp (a - 1)) :=
      fun ha => (List.cons.inj (hps ha)).2
    have e := f_spec a b0 (by simp at hl; omega) p pp np hp hpp hnp
    simp only [scan]
    rw [e]
    congr 1
    exact ih (b0 + 1) p (Sp a b0) (by simp at hl; omega) hps' (fun ha _ => by simpa using hp ha)
      (fun _ => by simp)

lemma rows_eq (B : ℕ) : ∀ a, a + B ≤ 300 → rows B a = (List.range' 0 (B + 1)).map (Sp a) := by
  intro a
  induction a with
  | zero =>
    intro h
    have := scan_eq 0 (List.replicate (B + 1) z) 0 z z (by simp; omega) (by simp) (by simp)
      (by simp)
    simpa [rows] using this
  | succ a ih =>
    intro h
    have hr := ih (by omega)
    have hl : (rows B a).length = B + 1 := by simp [hr]
    have := scan_eq (a + 1) (rows B a) 0 z z (by omega) (fun _ => by rw [hl]; simpa using hr)
      (by simp) (by simp)
    rw [hl] at this
    simpa [rows] using this

/-- The Sprague–Grundy values can be read off the computed table. -/
lemma G_rows (B a b : ℕ) (h : a + B ≤ 300) (hb : b ≤ B) : G a b = ((rows B a).getD b z).g := by
  rw [rows_eq B a h, List.getD_eq_getElem _ _ (by simp; omega)]
  simp [Sp]

end EW

end WyC

section WyD

namespace EW

/-- **Ho's Conjecture 24** (arXiv:1202.3186): `G_E(a, 3a + r) = 4a + r − 1` for `a ≥ 4` and
`2 ≤ r ≤ a + 1`. -/
def Conjecture24 : Prop :=
  ∀ a r : ℕ, 4 ≤ a → 2 ≤ r → r ≤ a + 1 → G a (3 * a + r) = 4 * a + r - 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- `G_E(35, 107) = 56`, by kernel evaluation of the table. -/
theorem G_35_107 : G 35 107 = 56 := by
  rw [G_rows 107 35 107 (by norm_num) le_rfl]
  decide +kernel

/-- **Conjecture 24 is false**: it predicts `G_E(35, 107) = 141`. -/
theorem not_conjecture24 : ¬ Conjecture24 := by
  intro h
  have := h 35 2 (by norm_num) (by norm_num) (by norm_num)
  rw [show 3 * 35 + 2 = 107 by rfl, G_35_107] at this
  norm_num at this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The conjecture holds for every `a` from 4 to 34, so `(35, 107)` is the smallest
counterexample in `a`. -/
theorem conjecture24_below_35 (a r : ℕ) (ha : 4 ≤ a) (ha' : a ≤ 34) (hr : 2 ≤ r) (hr' : r ≤ a + 1) :
    G a (3 * a + r) = 4 * a + r - 1 := by
  have key : ∀ a < 35, ∀ r < 36, 4 ≤ a → 2 ≤ r → r ≤ a + 1 →
      ((rows 137 a).getD (3 * a + r) z).g = 4 * a + r - 1 := by decide +kernel
  rw [G_rows 137 a _ (by omega) (by omega)]
  exact key a (by omega) r (by omega) ha hr hr'

/-- The paper's Table 2 of `G_E(a, b)` for `a, b ≤ 9` (row `a`, column `b`). -/
def table2 : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [1, 2, 0, 4, 5, 3, 7, 8, 6, 10],
   [2, 0, 3, 5, 1, 6, 8, 4, 9, 11], [3, 4, 5, 6, 7, 0, 1, 2, 10, 12],
   [4, 5, 1, 7, 8, 9, 10, 0, 11, 2], [5, 3, 6, 0, 9, 10, 11, 12, 13, 1],
   [6, 7, 8, 1, 10, 11, 12, 13, 14, 15], [7, 8, 4, 2, 0, 12, 13, 14, 15, 16],
   [8, 6, 9, 10, 11, 13, 14, 15, 16, 17], [9, 10, 11, 12, 2, 1, 15, 16, 17, 18]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table2_correct (a b : ℕ) (ha : a < 10) (hb : b < 10) :
    G a b = (table2.getD a []).getD b 0 := by
  have key : ∀ a < 10, ∀ b < 10, ((rows 9 a).getD b z).g = (table2.getD a []).getD b 0 := by
    decide +kernel
  rw [G_rows 9 a b (by omega) (by omega)]
  exact key a ha b hb

end EW


end WyD

#print axioms EW.G_35_107
#print axioms EW.not_conjecture24
#print axioms EW.conjecture24_below_35
#print axioms EW.table2_correct
