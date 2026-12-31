import KnuthLeaper.AutoCheck

/-! Soundness of the automaton: no consistent choice of options and A-edges avoids
every short cycle, for any even q ≥ 4. -/

namespace KL.Auto

set_option linter.unusedSimpArgs false

lemma outB_mk (b : ℕ → ℕ → Bool) (o f : Opt) (p : ℕ → ℕ → Bool) {t r : ℕ} (ht : t < 4) (hr : r < 2) :
    outB (mkSt b o f p) t r = b t r := by
  interval_cases t <;> interval_cases r <;> simp [mkSt, outB, Nat.testBit_bit_succ]

lemma pinB_mk (b : ℕ → ℕ → Bool) (o f : Opt) (p : ℕ → ℕ → Bool) {t r : ℕ} (ht : t < 3) (hr : r < 2) :
    pinB (mkSt b o f p) t r = p t r := by
  interval_cases t <;> interval_cases r <;> simp [mkSt, pinB, Nat.testBit_bit_succ]

lemma optOf_mk (b : ℕ → ℕ → Bool) (o f : Opt) (p : ℕ → ℕ → Bool) : optOf (mkSt b o f p) = o := by
  simp [mkSt, optOf, Nat.testBit_bit_succ]

lemma fstOf_mk (b : ℕ → ℕ → Bool) (o f : Opt) (p : ℕ → ℕ → Bool) : fstOf (mkSt b o f p) = f := by
  simp [mkSt, fstOf, Nat.testBit_bit_succ]

lemma mkSt_congr {b b' p p' : ℕ → ℕ → Bool} (o f : Opt)
    (hb : ∀ t r, t < 4 → r < 2 → b t r = b' t r) (hp : ∀ t r, t < 3 → r < 2 → p t r = p' t r) :
    mkSt b o f p = mkSt b' o f p' := by
  simp only [mkSt]
  rw [hb 0 0 (by omega) (by omega), hb 0 1 (by omega) (by omega), hb 1 0 (by omega) (by omega),
    hb 1 1 (by omega) (by omega), hb 2 0 (by omega) (by omega), hb 2 1 (by omega) (by omega),
    hb 3 0 (by omega) (by omega), hb 3 1 (by omega) (by omega), hp 0 0 (by omega) (by omega),
    hp 0 1 (by omega) (by omega), hp 1 0 (by omega) (by omega), hp 1 1 (by omega) (by omega),
    hp 2 0 (by omega) (by omega), hp 2 1 (by omega) (by omega)]

lemma cyc_congr {b b' : ℕ → ℕ → Bool} (oL oR : Opt) (sh : ℕ)
    (hb : ∀ t r, t < 4 → r < 2 → b t r = b' t r) : cyc oL oR b sh = cyc oL oR b' sh := by
  rcases oL with ⟨a1, a2, a3, a4⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;>
    simp [cyc, pieces, hb 0 0 (by omega) (by omega), hb 0 1 (by omega) (by omega),
      hb 1 0 (by omega) (by omega), hb 1 1 (by omega) (by omega), hb 2 0 (by omega) (by omega),
      hb 2 1 (by omega) (by omega), hb 3 0 (by omega) (by omega), hb 3 1 (by omega) (by omega)]

lemma bool_of_sum {x y : Bool} {d : ℕ} (h : x.toNat + y.toNat = d) :
    y = decide (d = x.toNat + 1) ∧ x.toNat ≤ d ∧ d ≤ x.toNat + 1 := by
  cases x <;> cases y <;> simp at h ⊢ <;> omega

def Tsel : ℕ → Tr
  | 0 => T0
  | 1 => T1
  | 2 => T2
  | c + 3 => if c % 4 = 0 then T3 else if c % 4 = 1 then T4 else if c % 4 = 2 then T5 else T6

lemma checkStep_sel (c : ℕ) : checkStep (Tsel c) (Tsel (c+1)) = true := by
  match c with
  | 0 => exact check1
  | 1 => exact check2
  | 2 => exact check3
  | c + 3 =>
    show checkStep (Tsel (c+3)) (Tsel ((c+1)+3)) = true
    simp only [Tsel]
    have : c % 4 < 4 := Nat.mod_lt _ (by omega)
    have h1 : (c + 1) % 4 = (c % 4 + 1) % 4 := by omega
    rw [h1]
    interval_cases (c % 4) <;> simp [check4, check5, check6, check7]

theorem no_config (q : ℕ) (hq4 : 4 ≤ q) (hqe : q % 2 = 0) (opt : ℕ → Opt)
    (hok : ∀ c, c < q → (opt c).ok = true) (bit : ℕ → ℕ → ℕ → Bool)
    (H0 : ∀ t r, t < 4 → r < 2 →
      (if t = 0 then false else bit (q-1) (t-1) (1-r)).toNat + (bit 0 t r).toNat = dem (opt 0) t r)
    (Hc : ∀ c, 1 ≤ c → c < q → ∀ t r, t < 4 → r < 2 →
      (bit (c-1) t (1-r)).toNat + (bit c t r).toNat = dem (opt c) t r)
    (Hlast : ∀ r, bit (q-1) 3 r = false)
    (Hcyc : ∀ c, c + 1 < q → cyc (opt c) (opt (c+1)) (bit c) 0 = false)
    (Hseam : cyc (opt (q-1)) (opt 0) (bit (q-1)) 1 = false) : False := by
  let st : ℕ → ℕ := fun c => mkSt (bit c) (opt c) (opt 0) (bit (q-1))
  let pc : ℕ := Nat.bit (bit (q-1) 0 0) <| Nat.bit (bit (q-1) 0 1) <| Nat.bit (bit (q-1) 1 0) <|
    Nat.bit (bit (q-1) 1 1) <| Nat.bit (bit (q-1) 2 0) <| Nat.bit (bit (q-1) 2 1) 0
  have hpc : ∀ t r, t < 3 → r < 2 → pc.testBit (2*t+r) = bit (q-1) t r := by
    intro t r ht hr
    interval_cases t <;> interval_cases r <;> simp [pc, Nat.testBit_bit_succ]
  -- initial state
  have hinit : (Tsel 0).mem (st 0) = true := by
    have hc := check0
    simp only [checkInit, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hc
    have hpc64 : pc < 64 := by
      simp only [pc, Nat.bit]
      cases bit (q-1) 0 0 <;> cases bit (q-1) 0 1 <;> cases bit (q-1) 1 0 <;> cases bit (q-1) 1 1 <;>
        cases bit (q-1) 2 0 <;> cases bit (q-1) 2 1 <;> simp
    have hincI : ∀ t r, t < 4 → r < 2 →
        incI pc t r = if t = 0 then false else bit (q-1) (t-1) (1-r) := by
      intro t r ht hr
      unfold incI
      split_ifs with h0
      · rfl
      · rw [hpc (t-1) (1-r) (by omega) (by omega)]
    rcases hc pc hpc64 (opt 0) (mem_allOpts (hok 0 (by omega))) with h | h
    · exfalso
      have : validI pc (opt 0) = true := by
        simp only [validI, cells, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          decide_eq_true_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · rw [hincI _ _ (by omega) (by omega)]
          exact (bool_of_sum (H0 _ _ (by omega) (by omega))).2
      rw [this] at h; exact absurd h (by decide)
    · have heq : initSt pc (opt 0) = st 0 := by
        simp only [initSt, st]
        apply mkSt_congr
        · intro t r ht hr
          rw [hincI t r ht hr]
          exact (bool_of_sum (H0 t r ht hr)).1.symm
        · intro t r ht hr; exact hpc t r ht hr
      simpa [Tsel, heq] using h
  -- induction
  have hstep : ∀ c, c + 1 < q → (Tsel c).mem (st c) = true → (Tsel (c+1)).mem (st (c+1)) = true := by
    intro c hc hmem
    have hs := checkStep_sel c
    simp only [checkStep, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
    rcases hs (st c) (Tr.mem_toList hmem) (opt (c+1)) (mem_allOpts (hok _ hc)) with h | h
    · exfalso
      have hb : ∀ t r, t < 4 → r < 2 → outB (st c) t r = bit c t r :=
        fun t r ht hr => outB_mk _ _ _ _ ht hr
      have hC : ∀ t r, t < 4 → r < 2 → (bit c t (1-r)).toNat ≤ dem (opt (c+1)) t r ∧
          dem (opt (c+1)) t r ≤ (bit c t (1-r)).toNat + 1 := by
        intro t r ht hr
        have := Hc (c+1) (by omega) hc t r ht hr
        simp only [Nat.add_sub_cancel] at this
        exact (bool_of_sum this).2
      have : valid (st c) (opt (c+1)) = true := by
        simp only [valid, cells, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          decide_eq_true_eq, Bool.not_eq_true']
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [st, optOf_mk]; rw [cyc_congr _ _ _ hb]; exact Hcyc c hc
        all_goals
          simp only [inc]
          rw [hb _ _ (by omega) (by omega)]
          exact hC _ _ (by omega) (by omega)
      rw [this] at h; exact absurd h (by decide)
    · have heq : next (st c) (opt (c+1)) = st (c+1) := by
        simp only [next, st, fstOf_mk]
        apply mkSt_congr
        · intro t r ht hr
          have h1 : inc (st c) t r = bit c t (1 - r) := outB_mk _ _ _ _ ht (by omega)
          have := (bool_of_sum (Hc (c+1) (by omega) hc t r ht hr)).1
          simp only [Nat.add_sub_cancel] at this
          simp only [st] at h1; simp only [h1, this]
        · intro t r ht hr; exact pinB_mk _ _ _ _ ht hr
      rw [heq] at h; exact h
  have hall : ∀ c, c < q → (Tsel c).mem (st c) = true := by
    intro c
    induction c with
    | zero => intro _; exact hinit
    | succ c ih => intro hc; exact hstep c hc (ih (by omega))
  have hlast := hall (q-1) (by omega)
  have hacc : checkAcc (Tsel (q-1)) = true := by
    obtain ⟨m, hm⟩ : ∃ m, q - 1 = m + 3 := ⟨q - 4, by omega⟩
    rw [hm]; simp only [Tsel]
    have : m % 4 = 0 ∨ m % 4 = 2 := by omega
    rcases this with h | h <;> simp [h, checkA3, checkA5]
  simp only [checkAcc, List.all_eq_true, Bool.not_eq_true'] at hacc
  have h1 := hacc _ (Tr.mem_toList hlast)
  have hb : ∀ t r, t < 4 → r < 2 → outB (st (q-1)) t r = bit (q-1) t r :=
    fun t r ht hr => outB_mk _ _ _ _ ht hr
  have : accept (st (q-1)) = true := by
    simp only [accept, Bool.and_eq_true, Bool.not_eq_true', List.all_cons, List.all_nil,
      Bool.and_true, beq_iff_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [hb 3 0 (by omega) (by omega)]; exact Hlast 0
    · rw [hb 3 1 (by omega) (by omega)]; exact Hlast 1
    · simp only [st, outB_mk _ _ _ _ (by omega : (0:ℕ) < 4) (by omega : (0:ℕ) < 2),
        outB_mk _ _ _ _ (by omega : (0:ℕ) < 4) (by omega : (1:ℕ) < 2),
        outB_mk _ _ _ _ (by omega : (1:ℕ) < 4) (by omega : (0:ℕ) < 2),
        outB_mk _ _ _ _ (by omega : (1:ℕ) < 4) (by omega : (1:ℕ) < 2),
        outB_mk _ _ _ _ (by omega : (2:ℕ) < 4) (by omega : (0:ℕ) < 2),
        outB_mk _ _ _ _ (by omega : (2:ℕ) < 4) (by omega : (1:ℕ) < 2),
        pinB_mk _ _ _ _ (by omega : (0:ℕ) < 3) (by omega : (0:ℕ) < 2),
        pinB_mk _ _ _ _ (by omega : (0:ℕ) < 3) (by omega : (1:ℕ) < 2),
        pinB_mk _ _ _ _ (by omega : (1:ℕ) < 3) (by omega : (0:ℕ) < 2),
        pinB_mk _ _ _ _ (by omega : (1:ℕ) < 3) (by omega : (1:ℕ) < 2),
        pinB_mk _ _ _ _ (by omega : (2:ℕ) < 3) (by omega : (0:ℕ) < 2),
        pinB_mk _ _ _ _ (by omega : (2:ℕ) < 3) (by omega : (1:ℕ) < 2), and_self]
    · simp only [st, optOf_mk, fstOf_mk]; rw [cyc_congr _ _ _ hb]; exact Hseam
  rw [this] at h1; exact absurd h1 (by decide)

end KL.Auto
