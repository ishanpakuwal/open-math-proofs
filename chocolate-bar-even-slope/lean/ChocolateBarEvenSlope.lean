import Mathlib

namespace ChocoEven

theorem add_eq_xor_add_and : ∀ a b : ℕ, a + b = (a ^^^ b) + 2 * (a &&& b) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    have h1 := ih (a / 2) (Nat.div_lt_self ha (by norm_num)) (b / 2)
    have hx : (a ^^^ b) = 2 * ((a / 2) ^^^ (b / 2)) + ((a % 2) ^^^ (b % 2)) := by
      have e1 : (a ^^^ b) / 2 ^ 1 = a / 2 ^ 1 ^^^ b / 2 ^ 1 := Nat.xor_div_two_pow
      have e2 : (a ^^^ b) % 2 ^ 1 = a % 2 ^ 1 ^^^ b % 2 ^ 1 := Nat.xor_mod_two_pow
      simp only [pow_one] at e1 e2
      have := Nat.div_add_mod (a ^^^ b) 2
      rw [e1, e2] at this; omega
    have hy : (a &&& b) = 2 * ((a / 2) &&& (b / 2)) + ((a % 2) &&& (b % 2)) := by
      have e1 : (a &&& b) / 2 ^ 1 = a / 2 ^ 1 &&& b / 2 ^ 1 := Nat.and_div_two_pow
      have e2 : (a &&& b) % 2 ^ 1 = a % 2 ^ 1 &&& b % 2 ^ 1 := Nat.and_mod_two_pow
      simp only [pow_one] at e1 e2
      have := Nat.div_add_mod (a &&& b) 2
      rw [e1, e2] at this; omega
    have hbit : (a % 2) + (b % 2) = ((a % 2) ^^^ (b % 2)) + 2 * ((a % 2) &&& (b % 2)) := by
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;> rw [h, h'] <;> decide
    have ea := Nat.div_add_mod a 2
    have eb := Nat.div_add_mod b 2
    omega

theorem and_xor_mask {a n : ℕ} (ha : a < 2 ^ n) : a &&& (a ^^^ (2 ^ n - 1)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
  by_cases hi : i < n
  · simp [hi]
  · have : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [this]

/-- If `a + b = 2^n - 1` then `a ^^^ b = 2^n - 1`. -/
theorem xor_of_add_eq {a b n : ℕ} (h : a + b = 2 ^ n - 1) : a ^^^ b = 2 ^ n - 1 := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have ha : a < 2 ^ n := by omega
  have key := add_eq_xor_add_and a (a ^^^ (2 ^ n - 1))
  rw [and_xor_mask ha, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at key
  have hb : b = a ^^^ (2 ^ n - 1) := by omega
  rw [hb, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem xor_pred_self_of_odd {j : ℕ} (hj : j % 2 = 1) : (j - 1) ^^^ j = 1 := by
  have : j ^^^ 1 = j - 1 := Nat.xor_one_of_odd (Nat.odd_iff.mpr hj)
  rw [← this, Nat.xor_comm j 1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem xor_one_eq (n : ℕ) : n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  split_ifs with h
  · exact Nat.xor_one_of_even (Nat.even_iff.mpr h)
  · exact Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))

/-- Nim decomposition. -/
theorem xor3_eq_zero_iff {b X Z xl y zl : ℕ} (hxl : xl < 2 ^ b) (hzl : zl < 2 ^ b)
    (hy : y < 2 ^ b) :
    (2 ^ b * X + xl) ^^^ y ^^^ (2 ^ b * Z + zl) = 0 ↔ X = Z ∧ xl ^^^ y ^^^ zl = 0 := by
  set n := (2 ^ b * X + xl) ^^^ y ^^^ (2 ^ b * Z + zl) with hn
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hdiv : n / 2 ^ b = X ^^^ Z := by
    rw [hn, Nat.xor_div_two_pow, Nat.xor_div_two_pow]
    have e1 : (2 ^ b * X + xl) / 2 ^ b = X := by
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hxl]; simp
    have e2 : (2 ^ b * Z + zl) / 2 ^ b = Z := by
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hzl]; simp
    rw [e1, e2, Nat.div_eq_of_lt hy, Nat.xor_zero]
  have hmod : n % 2 ^ b = xl ^^^ y ^^^ zl := by
    rw [hn, Nat.xor_mod_two_pow, Nat.xor_mod_two_pow]
    simp [Nat.mod_eq_of_lt hxl, Nat.mod_eq_of_lt hzl, Nat.mod_eq_of_lt hy]
  constructor
  · intro h0
    rw [h0] at hdiv hmod
    simp at hdiv
    exact ⟨Nat.xor_eq_zero_iff.mp hdiv.symm, hmod.symm⟩
  · rintro ⟨rfl, h2⟩
    have := Nat.div_add_mod n (2 ^ b)
    rw [hdiv, hmod, Nat.xor_self, h2] at this
    simpa using this.symm


section Core
variable {b q : ℕ}

theorem carry_le_one {xl zl : ℕ} (hxl : xl < 2 ^ b) (hzl : zl < 2 ^ b) :
    (xl + zl) / 2 ^ b ≤ 1 := by
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have : (xl + zl) / 2 ^ b < 2 := by
    rw [Nat.div_lt_iff_lt_mul hpos]; omega
  omega

theorem carry_cases {xl zl : ℕ} (hxl : xl < 2 ^ b) (hzl : zl < 2 ^ b) :
    (xl + zl) / 2 ^ b = 0 ∨ (xl + zl) / 2 ^ b = 1 := by
  exact Nat.le_one_iff_eq_zero_or_eq_one.mp (carry_le_one hxl hzl)

theorem carry_eq_one_iff {xl zl : ℕ} (hxl : xl < 2 ^ b) (hzl : zl < 2 ^ b) :
    (xl + zl) / 2 ^ b = 1 ↔ 2 ^ b ≤ xl + zl := by
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  constructor
  · intro h
    by_contra h'
    rw [Nat.div_eq_of_lt (by omega)] at h; omega
  · intro h
    have h1 := carry_le_one hxl hzl
    have : 1 ≤ (xl + zl) / 2 ^ b := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    omega

theorem carry_eq_zero_iff {xl zl : ℕ} (hxl : xl < 2 ^ b) (hzl : zl < 2 ^ b) :
    (xl + zl) / 2 ^ b = 0 ↔ xl + zl < 2 ^ b := by
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  rw [Nat.div_eq_zero_iff]; omega

theorem succ_div_le (n q : ℕ) : (n + 1) / q ≤ n / q + 1 := by
  rw [Nat.succ_div]; split_ifs <;> omega

theorem dvd_of_succ_div {n q : ℕ} (h : n / q < (n + 1) / q) : q ∣ n + 1 := by
  rw [Nat.succ_div] at h; split_ifs at h with hd
  · exact hd
  · omega

theorem xor_eq_of_xor3 {x y z : ℕ} (h : x ^^^ y ^^^ z = 0) : y = x ^^^ z := by
  have h1 : x ^^^ y = z := Nat.xor_eq_zero_iff.mp h
  rw [← h1, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem xor3_of_eq {x y z : ℕ} (h : y = x ^^^ z) : x ^^^ y ^^^ z = 0 := by
  rw [h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_self]

theorem xor_right_cancel {a b c : ℕ} (h : a ^^^ c = b ^^^ c) : a = b := by
  have := congrArg (· ^^^ c) h
  simpa [Nat.xor_assoc] using this

/-- Claim A, core: from a nim-zero position with equal high parts, a move of the first pile's
low part never reaches a nim-zero position. -/
theorem claimA_core (hb : 1 ≤ b) (hq : q % 2 = 1) {X xl zl ul y : ℕ}
    (hxl : xl < 2 ^ b) (hzl : zl < 2 ^ b) (hul : ul < xl)
    (hy : y ≤ (2 * X + (xl + zl) / 2 ^ b) / q) (h0 : xl ^^^ y ^^^ zl = 0) :
    ul ^^^ min ((2 * X + (ul + zl) / 2 ^ b) / q) y ^^^ zl ≠ 0 := by
  intro h1
  have hul' : ul < 2 ^ b := by omega
  set y' := min ((2 * X + (ul + zl) / 2 ^ b) / q) y with hy'
  have ey : y = xl ^^^ zl := xor_eq_of_xor3 h0
  have ey' : y' = ul ^^^ zl := xor_eq_of_xor3 h1
  have hne : y' ≠ y := by
    intro h; rw [ey, ey'] at h; have := xor_right_cancel h; omega
  have hlt : (2 * X + (ul + zl) / 2 ^ b) / q < y := by
    rcases le_total ((2 * X + (ul + zl) / 2 ^ b) / q) y with h | h
    · rw [hy', min_eq_left h] at hne; omega
    · rw [hy', min_eq_right h] at hne; exact absurd rfl hne
  have hy'v : y' = (2 * X + (ul + zl) / 2 ^ b) / q := by rw [hy']; exact min_eq_left hlt.le
  have c1 := carry_le_one hxl hzl
  have c2 := carry_le_one hul' hzl
  have hsum1 := carry_eq_one_iff hxl hzl
  have hsum0 := carry_eq_zero_iff hul' hzl
  generalize hcx : (xl + zl) / 2 ^ b = cx at *
  generalize hcu : (ul + zl) / 2 ^ b = cu at *
  have hmono : ∀ c d : ℕ, c ≤ d → (2 * X + c) / q ≤ (2 * X + d) / q :=
    fun c d h => Nat.div_le_div_right (by omega)
  have hc' : cu = 0 := by
    by_contra hc
    have : cu = 1 := by omega
    subst this
    have := hmono cx 1 c1
    omega
  have hc : cx = 1 := by
    by_contra hc
    have : cx = 0 := by omega
    subst this; subst hc'; omega
  subst hc hc'
  simp only [add_zero] at hlt hy'v
  have hs := succ_div_le (2 * X) q
  have hyv : y = (2 * X + 1) / q := by omega
  have hdvd := dvd_of_succ_div (show 2 * X / q < (2 * X + 1) / q by omega)
  have hmul : y * q = 2 * X + 1 := by rw [hyv]; exact Nat.div_mul_cancel hdvd
  have hyodd : y % 2 = 1 := by
    have h2 : (y * q) % 2 = (y % 2) * (q % 2) % 2 := Nat.mul_mod _ _ _
    rw [hmul, hq] at h2
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · rw [h] at h2; omega
    · exact h
  have hy'eq : y' = y - 1 := by omega
  have hx1 : ul ^^^ xl = 1 := by
    have : (ul ^^^ zl) ^^^ (xl ^^^ zl) = (y - 1) ^^^ y := by rw [← ey', ← ey, hy'eq]
    rw [xor_pred_self_of_odd hyodd] at this
    rw [← this]
    simp only [Nat.xor_assoc, Nat.xor_left_comm zl xl zl, Nat.xor_self, Nat.xor_zero]
  have hulx : ul = xl ^^^ 1 := by
    rw [← hx1, Nat.xor_comm ul xl, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  rw [xor_one_eq] at hulx
  split_ifs at hulx with hev
  · omega
  replace hsum1 := hsum1.mp rfl
  replace hsum0 := hsum0.mp rfl
  have hK : xl + zl = 2 ^ b := by omega
  have hpar : (xl ^^^ zl) % 2 = (xl + zl) % 2 := Nat.xor_mod_two_eq
  rw [← ey, hyodd, hK] at hpar
  have : 2 ^ b % 2 = 0 := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    simp [pow_succ]
  omega

theorem two_pow_mod_two (hb : 1 ≤ b) : 2 ^ b % 2 = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp [pow_succ]

theorem odd_of_mul_eq {y q n : ℕ} (hq : q % 2 = 1) (h : y * q = 2 * n + 1) : y % 2 = 1 := by
  have h2 : (y * q) % 2 = (y % 2) * (q % 2) % 2 := Nat.mul_mod _ _ _
  rw [h, hq] at h2
  rcases Nat.mod_two_eq_zero_or_one y with h' | h'
  · rw [h'] at h2; omega
  · exact h'

/-- Claim B, case of different high parts: the larger pile can always move to a nim-zero
position whose high part equals the other pile's, unless the other high part is maximal. -/
theorem highB_core (hb : 1 ≤ b) (hq : q % 2 = 1) {M Z zl y : ℕ}
    (hM : q * (2 ^ b - 1) = 2 * M + 1) (hzl : zl < 2 ^ b) (hy : y < 2 ^ b) (hZ : Z < M) :
    ∃ l < 2 ^ b, l ^^^ min ((2 * Z + (l + zl) / 2 ^ b) / q) y ^^^ zl = 0 := by
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hmono : ∀ c d : ℕ, c ≤ d → (2 * Z + c) / q ≤ (2 * Z + d) / q :=
    fun c d h => Nat.div_le_div_right (by omega)
  by_cases h1 : y ≤ (2 * Z + ((y ^^^ zl) + zl) / 2 ^ b) / q
  · refine ⟨y ^^^ zl, Nat.xor_lt_two_pow hy hzl, ?_⟩
    rw [min_eq_right h1]; apply xor3_of_eq
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  push Not at h1
  set h := 2 * Z / q with hh
  have hhy : h < y := lt_of_le_of_lt (hmono 0 _ (Nat.zero_le _)) h1
  have hhK : h < 2 ^ b := by omega
  have hsd := succ_div_le (2 * Z) q
  by_cases h2 : (2 * Z + ((h ^^^ zl) + zl) / 2 ^ b) / q = h
  · refine ⟨h ^^^ zl, Nat.xor_lt_two_pow hhK hzl, ?_⟩
    rw [h2, min_eq_left hhy.le]; apply xor3_of_eq
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hvK : h ^^^ zl < 2 ^ b := Nat.xor_lt_two_pow hhK hzl
  have c1 := carry_le_one hvK hzl
  have hc1 : ((h ^^^ zl) + zl) / 2 ^ b = 1 := by
    by_contra hc
    have := (carry_cases hvK hzl).resolve_right hc
    rw [this, add_zero] at h2; exact h2 rfl
  rw [hc1] at h2
  have hstep : (2 * Z + 1) / q = h + 1 := by
    have := hmono 0 1 (by norm_num); simp only [add_zero] at this; omega
  have hdvd := dvd_of_succ_div (show 2 * Z / q < (2 * Z + 1) / q by omega)
  have hmul : (h + 1) * q = 2 * Z + 1 := by rw [← hstep]; exact Nat.div_mul_cancel hdvd
  have hodd := odd_of_mul_eq hq hmul
  have hh1K : h + 1 < 2 ^ b := by omega
  have hwK : (h + 1) ^^^ zl < 2 ^ b := Nat.xor_lt_two_pow hh1K hzl
  have c2 := carry_le_one hwK hzl
  by_cases h3 : (((h + 1) ^^^ zl) + zl) / 2 ^ b = 1
  · refine ⟨(h + 1) ^^^ zl, hwK, ?_⟩
    rw [h3, hstep, min_eq_left (by omega)]; apply xor3_of_eq
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  exfalso
  have h3' := (carry_cases hwK hzl).resolve_right h3
  have hev : h % 2 = 0 := by omega
  have hh1 : h + 1 = h ^^^ 1 := (Nat.xor_one_of_even (Nat.even_iff.mpr hev)).symm
  set v := h ^^^ zl with hv
  have hw : (h + 1) ^^^ zl = v ^^^ 1 := by
    rw [hh1, hv, Nat.xor_assoc, Nat.xor_comm 1 zl, ← Nat.xor_assoc]
  rw [hw] at h3' hwK
  have s1 := (carry_eq_one_iff hvK hzl).mp hc1
  have s0 := (carry_eq_zero_iff hwK hzl).mp h3'
  rw [xor_one_eq] at s0
  split_ifs at s0 with hv2
  · omega
  have hsum : v + zl = 2 ^ b := by omega
  have hpar : (h ^^^ zl) % 2 = (h + zl) % 2 := Nat.xor_mod_two_eq
  rw [← hv] at hpar
  have hzodd : zl % 2 = 1 := by omega
  have hx := xor_of_add_eq (show v + (zl - 1) = 2 ^ b - 1 by omega)
  have hz1 : zl - 1 = zl ^^^ 1 := (Nat.xor_one_of_odd (Nat.odd_iff.mpr hzodd)).symm
  rw [hz1, hv, Nat.xor_assoc, ← Nat.xor_assoc zl zl, Nat.xor_self, Nat.zero_xor, ← hh1] at hx
  have : q * (h + 1) = 2 * M + 1 := by rw [hx]; exact hM
  have : 2 * Z + 1 = 2 * M + 1 := by rw [← hmul, mul_comm]; exact this
  omega

/-- Claim B, one pile move in the clamped case. -/
theorem pileB_core (hb : 1 ≤ b) {X p r y : ℕ} (hp : p < 2 ^ b) (hr : r < 2 ^ b)
    (hyodd : y % 2 = 1) (hyp : y < p ^^^ r) (hmove : y ^^^ r < p)
    (h1 : (2 * X + 1) / q = y) (h0 : 2 * X / q = y - 1) :
    ∃ ul < p, ul ^^^ min ((2 * X + (ul + r) / 2 ^ b) / q) y ^^^ r = 0 := by
  have hyK : y < 2 ^ b := lt_trans hyp (Nat.xor_lt_two_pow hp hr)
  set u := y ^^^ r with hu
  have huK : u < 2 ^ b := Nat.xor_lt_two_pow hyK hr
  have c1 := carry_le_one huK hr
  by_cases hc : (u + r) / 2 ^ b = 1
  · refine ⟨u, hmove, ?_⟩
    rw [hc, h1, min_self]; apply xor3_of_eq
    rw [hu, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hc0 := (carry_cases huK hr).resolve_right hc
  have hy1 : y - 1 = y ^^^ 1 := (Nat.xor_one_of_odd (Nat.odd_iff.mpr hyodd)).symm
  set u' := u ^^^ 1 with hu'
  have hu'eq : u' = (y - 1) ^^^ r := by
    rw [hu', hu, hy1, Nat.xor_assoc, Nat.xor_comm r 1, ← Nat.xor_assoc]
  have hu'K : u' < 2 ^ b := by rw [hu'eq]; exact Nat.xor_lt_two_pow (by omega) hr
  have hu'p : u' < p := by
    have hle : u' ≤ u + 1 := by rw [hu', xor_one_eq]; split_ifs <;> omega
    have hne : u' ≠ p := by
      intro he
      have : p ^^^ r = y - 1 := by
        rw [← he, hu'eq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      omega
    omega
  have c2 := carry_le_one hu'K hr
  by_cases hc' : (u' + r) / 2 ^ b = 0
  · refine ⟨u', hu'p, ?_⟩
    rw [hc', add_zero, h0, min_eq_left (by omega)]; apply xor3_of_eq
    rw [hu'eq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  exfalso
  have s1 := (carry_eq_one_iff hu'K hr).mp ((carry_cases hu'K hr).resolve_left hc')
  have s0 := (carry_eq_zero_iff huK hr).mp hc0
  rw [hu', xor_one_eq] at s1
  split_ifs at s1 with hev
  · have hx := xor_of_add_eq (show u + r = 2 ^ b - 1 by omega)
    rw [hu, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hx
    have := Nat.xor_lt_two_pow hp hr
    omega
  · omega

theorem nim3 {x y z : ℕ} (hs : x ^^^ y ^^^ z ≠ 0) :
    y ^^^ z < x ∨ x ^^^ z < y ∨ x ^^^ y < z := by
  rcases lt_trichotomy x (y ^^^ z) with h | h | h
  · rcases Nat.lt_xor_cases h with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
  · exfalso; apply hs; rw [h, Nat.xor_assoc, Nat.xor_assoc, Nat.xor_left_comm z y z,
      Nat.xor_self, Nat.xor_zero, Nat.xor_self]
  · exact Or.inl h

/-- Claim B, case of equal high parts. -/
theorem lowB_core (hb : 1 ≤ b) (hq : q % 2 = 1) {X xl zl y : ℕ}
    (hxl : xl < 2 ^ b) (hzl : zl < 2 ^ b)
    (hy : y ≤ (2 * X + (xl + zl) / 2 ^ b) / q) (hs : xl ^^^ y ^^^ zl ≠ 0) :
    xl ^^^ zl < y ∨
    (∃ ul < xl, ul ^^^ min ((2 * X + (ul + zl) / 2 ^ b) / q) y ^^^ zl = 0) ∨
    (∃ wl < zl, xl ^^^ min ((2 * X + (xl + wl) / 2 ^ b) / q) y ^^^ wl = 0) := by
  have hmono : ∀ c d : ℕ, c ≤ d → (2 * X + c) / q ≤ (2 * X + d) / q :=
    fun c d h => Nat.div_le_div_right (by omega)
  by_cases hy0 : y ≤ 2 * X / q
  · have hge : ∀ c, y ≤ (2 * X + c) / q := fun c => le_trans hy0 (by
      have := hmono 0 c (Nat.zero_le _); simpa using this)
    rcases nim3 hs with h | h | h
    · refine Or.inr (Or.inl ⟨y ^^^ zl, h, ?_⟩)
      rw [min_eq_right (hge _)]; apply xor3_of_eq
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · exact Or.inl h
    · refine Or.inr (Or.inr ⟨xl ^^^ y, h, ?_⟩)
      rw [min_eq_right (hge _)]; apply xor3_of_eq
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  push Not at hy0
  have hc : (xl + zl) / 2 ^ b = 1 := by
    rcases carry_cases hxl hzl with h | h
    · rw [h, add_zero] at hy; exact absurd hy (not_le.mpr hy0)
    · exact h
  rw [hc] at hy
  have hsd := succ_div_le (2 * X) q
  have h1 : (2 * X + 1) / q = y := by
    have := hmono 0 1 (by norm_num); simp only [add_zero] at this; omega
  have h0 : 2 * X / q = y - 1 :=
    Nat.eq_sub_of_add_eq (le_antisymm hy0 (h1 ▸ hsd))
  have hdvd := dvd_of_succ_div (show 2 * X / q < (2 * X + 1) / q by rw [h1]; exact hy0)
  have hmul : y * q = 2 * X + 1 := by rw [← h1]; exact Nat.div_mul_cancel hdvd
  have hyodd := odd_of_mul_eq hq hmul
  by_cases hlt : xl ^^^ zl < y
  · exact Or.inl hlt
  have hne : xl ^^^ zl ≠ y := by
    intro he; apply hs; exact xor3_of_eq he.symm
  have hgt : y < xl ^^^ zl := by omega
  rcases Nat.lt_xor_cases hgt with h | h
  · exact Or.inr (Or.inl (pileB_core hb hxl hzl hyodd hgt h h1 h0))
  · rw [Nat.xor_comm xl zl] at hgt
    obtain ⟨wl, hwl, hw⟩ := pileB_core hb hzl hxl hyodd hgt h h1 h0
    refine Or.inr (Or.inr ⟨wl, hwl, ?_⟩)
    rw [add_comm xl wl]
    have := xor_eq_of_xor3 hw
    apply xor3_of_eq; rw [this, Nat.xor_comm]

end Core


/-! ## The game, with definitions copied from Google DeepMind's `PaperLib` -/

section Game

variable {V : Type*}

/-- `PaperLib`'s `Digraph.IsPPosition`. -/
def IsPPosition (G : Digraph V) (hwf : WellFounded (flip G.Adj)) : V → Prop :=
  hwf.fix fun s f ↦ ∀ t : V, (h : G.Adj s t) → ¬ f t h

theorem isPPosition_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)} {s : V} :
    IsPPosition G hwf s ↔ ∀ t : V, G.Adj s t → ¬ IsPPosition G hwf t := by
  unfold IsPPosition; rw [WellFounded.fix_eq]

/-- `PaperLib`'s `Digraph.chocolateBarMoveSet`. -/
def chocolateBarMoveSet (f : ℕ → ℕ → ℕ) (p : ℕ × ℕ × ℕ) : Set (ℕ × ℕ × ℕ) :=
  { q | ∃ u < p.1, q = (u, min (f u p.2.2) p.2.1, p.2.2) } ∪
    { q | ∃ v < p.2.1, q = (p.1, v, p.2.2) } ∪
    { q | ∃ w < p.2.2, q = (p.1, min p.2.1 (f p.1 w), w) }

/-- `PaperLib`'s `Digraph.chocolateBarDigraph`. -/
def chocolateBarDigraph (f : ℕ → ℕ → ℕ) : Digraph (ℕ × ℕ × ℕ) where
  Adj p q := q ∈ chocolateBarMoveSet f p

theorem chocolateBarDigraph_adj_iff {f : ℕ → ℕ → ℕ} {p q : ℕ × ℕ × ℕ} :
    (chocolateBarDigraph f).Adj p q ↔
      (∃ u < p.1, q = (u, min (f u p.2.2) p.2.1, p.2.2)) ∨
        (∃ v < p.2.1, q = (p.1, v, p.2.2)) ∨
        (∃ w < p.2.2, q = (p.1, min p.2.1 (f p.1 w), w)) := by
  simp only [chocolateBarDigraph, chocolateBarMoveSet, Set.mem_union, Set.mem_setOf_eq, or_assoc]

theorem chocolateBarDigraph_wellFounded_flip (f : ℕ → ℕ → ℕ) :
    WellFounded (flip (chocolateBarDigraph f).Adj) := by
  apply Subrelation.wf (r := InvImage (· < ·) fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2)
  · rintro q ⟨x, y, z⟩ h
    simp only [flip] at h
    rcases chocolateBarDigraph_adj_iff.mp h with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩
    · simp only [InvImage] at hu ⊢; have := min_le_right (f u z) y; omega
    · simp only [InvImage] at hv ⊢; omega
    · simp only [InvImage] at hw ⊢; have := min_le_left y (f x w); omega
  · exact InvImage.wf _ Nat.lt_wfRel.wf

/-- A position set closed under moves, an invariant `Z`, (A) and (B) give the P-positions. -/
theorem isPPosition_iff_of_invariant {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (Valid Z : V → Prop) (hclosed : ∀ s t, Valid s → G.Adj s t → Valid t)
    (hA : ∀ s t, Valid s → Z s → G.Adj s t → ¬ Z t)
    (hB : ∀ s, Valid s → ¬ Z s → ∃ t, G.Adj s t ∧ Z t) :
    ∀ s, Valid s → (IsPPosition G hwf s ↔ Z s) := by
  intro s
  induction s using hwf.induction with
  | h s ih =>
    intro hs
    rw [isPPosition_iff]
    constructor
    · intro hP
      by_contra hZ
      obtain ⟨t, hst, hZt⟩ := hB s hs hZ
      exact hP t hst ((ih t hst (hclosed s t hs hst)).mpr hZt)
    · intro hZ t hst hPt
      exact hA s t hs hZ hst ((ih t hst (hclosed s t hs hst)).mp hPt)

end Game

section Assembly

variable {b q M : ℕ}

theorem fdec (hq : 0 < q) (X xl Z zl : ℕ) :
    (2 ^ b * X + xl + (2 ^ b * Z + zl)) / (2 ^ b * q) = (X + Z + (xl + zl) / 2 ^ b) / q := by
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  rw [← Nat.div_div_eq_div_mul]
  congr 1
  rw [show 2 ^ b * X + xl + (2 ^ b * Z + zl) = (xl + zl) + 2 ^ b * (X + Z) by ring,
    Nat.add_mul_div_left _ _ hpos]
  ring

theorem decomp (n : ℕ) : ∃ N l, l < 2 ^ b ∧ n = 2 ^ b * N + l :=
  ⟨n / 2 ^ b, n % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b), (Nat.div_add_mod n _).symm⟩

theorem high_le {N l : ℕ} (hl : l < 2 ^ b) (h : 2 ^ b * N + l ≤ 2 ^ b * M + (2 ^ b - 1)) :
    N ≤ M := by
  by_contra hN
  push Not at hN
  have : 2 ^ b * (M + 1) ≤ 2 ^ b * N := Nat.mul_le_mul_left _ hN
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  rw [mul_add] at this; omega

theorem lt_of_high_lt {N l N' l' : ℕ} (hl : l < 2 ^ b) (h : N < N') :
    2 ^ b * N + l < 2 ^ b * N' + l' := by
  have : 2 ^ b * (N + 1) ≤ 2 ^ b * N' := Nat.mul_le_mul_left _ h
  rw [mul_add] at this; omega

theorem high_eq_of_lt {N l N' l' : ℕ} (hl : l < 2 ^ b) (hl' : l' < 2 ^ b)
    (h : 2 ^ b * N + l < 2 ^ b * N' + l') : N ≤ N' := by
  by_contra hN; push Not at hN
  have := lt_of_high_lt (b := b) (l := l') (l' := l) hl' hN
  omega

/-- The bounded game, in the normalized parameters `K = 2^b`, `q` odd, `q (K-1) = 2M+1`. -/
theorem main_normalized (hb : 1 ≤ b) (hq : q % 2 = 1) (hM : q * (2 ^ b - 1) = 2 * M + 1)
    {k : ℕ} (hk : k = 2 ^ b * q)
    (x y z : ℕ) (hx : x ≤ 2 ^ b * M + (2 ^ b - 1)) (hz : z ≤ 2 ^ b * M + (2 ^ b - 1))
    (hy : y ≤ (x + z) / k) :
    IsPPosition (chocolateBarDigraph fun u w ↦ (u + w) / k)
      (chocolateBarDigraph_wellFounded_flip _) (x, y, z) ↔ x ^^^ y ^^^ z = 0 := by
  subst hk
  have hq0 : 0 < q := by omega
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  set B := 2 ^ b * M + (2 ^ b - 1) with hBdef
  set f : ℕ → ℕ → ℕ := fun u w ↦ (u + w) / (2 ^ b * q) with hf
  -- y-bound
  have hdivM : (2 * M + 1) / q = 2 ^ b - 1 := by
    rw [← hM, Nat.mul_div_cancel_left _ hq0]
  have ybound : ∀ x z y, x ≤ B → z ≤ B → y ≤ f x z → y < 2 ^ b := by
    intro x z y hx hz hy
    obtain ⟨X, xl, hxl, rfl⟩ := decomp (b := b) x
    obtain ⟨Z, zl, hzl, rfl⟩ := decomp (b := b) z
    have hX := high_le hxl hx
    have hZ := high_le hzl hz
    simp only [hf] at hy
    rw [fdec hq0] at hy
    have c := carry_le_one hxl hzl
    have : (X + Z + (xl + zl) / 2 ^ b) / q ≤ (2 * M + 1) / q :=
      Nat.div_le_div_right (by omega)
    exact lt_of_le_of_lt (hy.trans (this.trans hdivM.le)) (by omega)
  let Valid : ℕ × ℕ × ℕ → Prop := fun p ↦ p.1 ≤ B ∧ p.2.2 ≤ B ∧ p.2.1 ≤ f p.1 p.2.2
  let Zp : ℕ × ℕ × ℕ → Prop := fun p ↦ p.1 ^^^ p.2.1 ^^^ p.2.2 = 0
  have hclosed : ∀ s t, Valid s → (chocolateBarDigraph f).Adj s t → Valid t := by
    rintro ⟨x, y, z⟩ t ⟨hx, hz, hy⟩ h
    rcases chocolateBarDigraph_adj_iff.mp h with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩
    · exact ⟨le_trans hu.le hx, hz, min_le_left _ _⟩
    · exact ⟨hx, hz, le_trans hv.le hy⟩
    · exact ⟨hx, le_trans hw.le hz, min_le_right _ _⟩
  have hA : ∀ s t, Valid s → Zp s → (chocolateBarDigraph f).Adj s t → ¬ Zp t := by
    rintro ⟨x, y, z⟩ t ⟨hx, hz, hy⟩ hs h
    have hyK := ybound x z y hx hz hy
    obtain ⟨X, xl, hxl, rfl⟩ := decomp (b := b) x
    obtain ⟨Z, zl, hzl, rfl⟩ := decomp (b := b) z
    simp only [Zp] at hs
    obtain ⟨hXZ, hs0⟩ := (xor3_eq_zero_iff hxl hzl hyK).mp hs
    subst hXZ
    have hyc : y ≤ (2 * X + (xl + zl) / 2 ^ b) / q := by
      simp only [Valid, hf] at hy; rwa [fdec hq0, ← two_mul] at hy
    rcases chocolateBarDigraph_adj_iff.mp h with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩
    · simp only at hu ⊢
      intro ht
      obtain ⟨U, ul, hul, rfl⟩ := decomp (b := b) u
      have hy'K : min (f (2 ^ b * U + ul) (2 ^ b * X + zl)) y < 2 ^ b :=
        lt_of_le_of_lt (min_le_right _ _) hyK
      obtain ⟨hUX, ht0⟩ := (xor3_eq_zero_iff hul hzl hy'K).mp ht
      subst hUX
      have hul' : ul < xl := by omega
      simp only [hf] at ht0
      rw [fdec hq0, ← two_mul] at ht0
      exact claimA_core hb hq hxl hzl hul' hyc hs0 ht0
    · simp only at hv ⊢
      intro ht
      have e1 := xor_eq_of_xor3 hs
      have e2 := xor_eq_of_xor3 ht
      have := e2.trans e1.symm
      simp only at this
      exact absurd this hv.ne
    · simp only at hw ⊢
      intro ht
      obtain ⟨W, wl, hwl, rfl⟩ := decomp (b := b) w
      have hy'K : min y (f (2 ^ b * X + xl) (2 ^ b * W + wl)) < 2 ^ b :=
        lt_of_le_of_lt (min_le_left _ _) hyK
      obtain ⟨hXW, ht0⟩ := (xor3_eq_zero_iff hxl hwl hy'K).mp ht
      subst hXW
      have hwl' : wl < zl := by omega
      simp only [hf] at ht0
      rw [fdec hq0, ← two_mul] at ht0
      have hyc' : y ≤ (2 * X + (zl + xl) / 2 ^ b) / q := by rwa [add_comm zl xl]
      have hs0' : zl ^^^ y ^^^ xl = 0 := by
        apply xor3_of_eq; rw [xor_eq_of_xor3 hs0, Nat.xor_comm]
      apply claimA_core hb hq hzl hxl hwl' hyc' hs0'
      apply xor3_of_eq
      rw [min_comm, add_comm wl xl, xor_eq_of_xor3 ht0, Nat.xor_comm]
  have hB : ∀ s, Valid s → ¬ Zp s → ∃ t, (chocolateBarDigraph f).Adj s t ∧ Zp t := by
    rintro ⟨x, y, z⟩ ⟨hx, hz, hy⟩ hs
    have hyK := ybound x z y hx hz hy
    obtain ⟨X, xl, hxl, rfl⟩ := decomp (b := b) x
    obtain ⟨Z, zl, hzl, rfl⟩ := decomp (b := b) z
    have hXM := high_le hxl hx
    have hZM := high_le hzl hz
    simp only [Zp] at hs
    have hfd : ∀ U ul W wl, f (2 ^ b * U + ul) (2 ^ b * W + wl) =
        (U + W + (ul + wl) / 2 ^ b) / q := fun U ul W wl => by simp only [hf]; rw [fdec hq0]
    rcases lt_trichotomy X Z with hlt | heq | hgt
    · obtain ⟨l, hl, hl0⟩ := highB_core hb hq hM hxl hyK (lt_of_lt_of_le hlt hZM)
      refine ⟨(2 ^ b * X + xl, min y (f (2 ^ b * X + xl) (2 ^ b * X + l)), 2 ^ b * X + l), ?_, ?_⟩
      · exact chocolateBarDigraph_adj_iff.mpr (Or.inr (Or.inr
          ⟨2 ^ b * X + l, lt_of_high_lt hl hlt, rfl⟩))
      · simp only [Zp]
        have hy'K : min y (f (2 ^ b * X + xl) (2 ^ b * X + l)) < 2 ^ b :=
          lt_of_le_of_lt (min_le_left _ _) hyK
        refine (xor3_eq_zero_iff hxl hl hy'K).mpr ⟨rfl, ?_⟩
        rw [hfd, ← two_mul, min_comm, add_comm xl l]
        apply xor3_of_eq; rw [xor_eq_of_xor3 hl0, Nat.xor_comm]
    · subst heq
      have hyc : y ≤ (2 * X + (xl + zl) / 2 ^ b) / q := by rwa [hfd, ← two_mul] at hy
      have hs0 : xl ^^^ y ^^^ zl ≠ 0 := fun h0 => hs ((xor3_eq_zero_iff hxl hzl hyK).mpr ⟨rfl, h0⟩)
      rcases lowB_core hb hq hxl hzl hyc hs0 with h | ⟨ul, hul, h0⟩ | ⟨wl, hwl, h0⟩
      · have hxz : (2 ^ b * X + xl) ^^^ (2 ^ b * X + zl) = xl ^^^ zl := by
          have := (xor3_eq_zero_iff hxl hzl (Nat.xor_lt_two_pow hxl hzl) (X := X) (Z := X)).mpr
            ⟨rfl, xor3_of_eq rfl⟩
          exact (xor_eq_of_xor3 this).symm
        refine ⟨(2 ^ b * X + xl, (2 ^ b * X + xl) ^^^ (2 ^ b * X + zl), 2 ^ b * X + zl), ?_, ?_⟩
        · exact chocolateBarDigraph_adj_iff.mpr (Or.inr (Or.inl ⟨_, by rw [hxz]; exact h, rfl⟩))
        · exact xor3_of_eq rfl
      · refine ⟨(2 ^ b * X + ul, min (f (2 ^ b * X + ul) (2 ^ b * X + zl)) y, 2 ^ b * X + zl),
          ?_, ?_⟩
        · exact chocolateBarDigraph_adj_iff.mpr (Or.inl ⟨2 ^ b * X + ul, by omega, rfl⟩)
        · simp only [Zp]
          have hy'K : min (f (2 ^ b * X + ul) (2 ^ b * X + zl)) y < 2 ^ b :=
            lt_of_le_of_lt (min_le_right _ _) hyK
          refine (xor3_eq_zero_iff (by omega) hzl hy'K).mpr ⟨rfl, ?_⟩
          rwa [hfd, ← two_mul]
      · refine ⟨(2 ^ b * X + xl, min y (f (2 ^ b * X + xl) (2 ^ b * X + wl)), 2 ^ b * X + wl),
          ?_, ?_⟩
        · exact chocolateBarDigraph_adj_iff.mpr (Or.inr (Or.inr ⟨2 ^ b * X + wl, show 2 ^ b * X + wl < 2 ^ b * X + zl by omega, rfl⟩))
        · simp only [Zp]
          have hy'K : min y (f (2 ^ b * X + xl) (2 ^ b * X + wl)) < 2 ^ b :=
            lt_of_le_of_lt (min_le_left _ _) hyK
          refine (xor3_eq_zero_iff hxl (by omega) hy'K).mpr ⟨rfl, ?_⟩
          rwa [hfd, ← two_mul, min_comm]
    · obtain ⟨l, hl, hl0⟩ := highB_core hb hq hM hzl hyK (lt_of_lt_of_le hgt hXM)
      refine ⟨(2 ^ b * Z + l, min (f (2 ^ b * Z + l) (2 ^ b * Z + zl)) y, 2 ^ b * Z + zl), ?_, ?_⟩
      · exact chocolateBarDigraph_adj_iff.mpr (Or.inl ⟨2 ^ b * Z + l, lt_of_high_lt hl hgt, rfl⟩)
      · simp only [Zp]
        have hy'K : min (f (2 ^ b * Z + l) (2 ^ b * Z + zl)) y < 2 ^ b :=
          lt_of_le_of_lt (min_le_right _ _) hyK
        refine (xor3_eq_zero_iff hl hzl hy'K).mpr ⟨rfl, ?_⟩
        rwa [hfd, ← two_mul]
  exact isPPosition_iff_of_invariant _ Valid Zp hclosed hA hB (x, y, z) ⟨hx, hz, hy⟩

end Assembly

/-- **Miyadera–Manabe–Nakamura bounded even-slope conjecture**, exactly as stated in Google
DeepMind's `PaperLib` (`Digraph.ManabeEvenSlopeConjecture`). -/
def ManabeEvenSlopeConjecture : Prop :=
  ∀ a m x y z : ℕ,
    x ≤ (2 ^ (2 * a + 2) - 2 ^ (a + 1)) * m + 2 ^ (2 * a + 1) - 1 →
    z ≤ (2 ^ (2 * a + 2) - 2 ^ (a + 1)) * m + 2 ^ (2 * a + 1) - 1 →
    y ≤ (x + z) / (2 ^ (a + 2) * m + 2 ^ (a + 1)) →
    (IsPPosition (chocolateBarDigraph (fun u w ↦ (u + w) / (2 ^ (a + 2) * m + 2 ^ (a + 1))))
      (chocolateBarDigraph_wellFounded_flip _) (x, y, z) ↔ x ^^^ y ^^^ z = 0)

theorem manabeEvenSlopeConjecture : ManabeEvenSlopeConjecture := by
  intro a m x y z hx hz hy
  obtain ⟨s, hs⟩ : ∃ s, 2 ^ a = s + 1 :=
    ⟨2 ^ a - 1, by have := Nat.one_le_two_pow (n := a); omega⟩
  have p1 : 2 ^ (a + 1) = 2 * (s + 1) := by rw [pow_succ, hs]; ring
  have p2 : 2 ^ (a + 2) = 4 * (s + 1) := by rw [pow_succ, pow_succ, hs]; ring
  have p3 : 2 ^ (2 * a + 2) = 4 * (s + 1) ^ 2 := by
    rw [show 2 * a + 2 = a + a + 2 by ring, pow_add, pow_add, hs]; ring
  have p4 : 2 ^ (2 * a + 1) = 2 * (s + 1) ^ 2 := by
    rw [show 2 * a + 1 = a + a + 1 by ring, pow_add, pow_add, hs]; ring
  have e1 : 2 ^ (a + 2) * m + 2 ^ (a + 1) = 2 ^ (a + 1) * (2 * m + 1) := by
    rw [p1, p2]; ring
  have s1 : 2 ^ (a + 1) - 1 = 2 * s + 1 := by rw [p1]; omega
  have s2 : 2 ^ (2 * a + 2) - 2 ^ (a + 1) = 2 * (s + 1) * (2 * s + 1) := by
    rw [p3, p1]; apply Nat.sub_eq_of_eq_add; ring
  have s3 : (2 ^ (2 * a + 2) - 2 ^ (a + 1)) * m + 2 ^ (2 * a + 1) - 1 =
      2 ^ (a + 1) * ((2 * s + 1) * m + s) + (2 ^ (a + 1) - 1) := by
    rw [s2, s1, p4, p1]; apply Nat.sub_eq_of_eq_add; ring
  have hM : (2 * m + 1) * (2 ^ (a + 1) - 1) = 2 * ((2 * s + 1) * m + s) + 1 := by
    rw [s1]; ring
  rw [s3] at hx hz
  exact main_normalized (b := a + 1) (by omega) (by omega) hM e1 x y z hx hz hy

end ChocoEven

#print axioms ChocoEven.manabeEvenSlopeConjecture
