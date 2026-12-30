import Mathlib

/-!
# Joswig–Witte, Problem prob:C6 (arXiv math/0508180): the real variety is empty for small s

AI-assisted proof (Claude).
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace JW6

abbrev Term := ℕ × List ℕ

def PH : List Term := [(0, [0,0,0,0,0,0]), (8, [1,0,0,0,0,1]), (55, [1,0,1,0,0,0]), (124, [0,1,1,0,0,0]), (157, [1,1,1,0,0,1]), (197, [1,1,0,1,0,0]), (218, [0,1,0,1,0,1])]
def PF3 : List Term := [(0, [1,0,0,0,0,0]), (8, [0,1,0,0,1,0]), (35, [0,0,1,0,0,1]), (55, [0,0,0,1,1,1]), (89, [1,0,0,1,1,0]), (92, [1,1,0,0,0,1]), (124, [1,1,1,0,0,0]), (134, [0,0,1,1,1,0]), (185, [0,1,0,1,0,0]), (218, [1,0,1,1,0,1]), (311, [0,1,1,1,0,1]), (380, [1,1,1,1,1,1])]
def PF4 : List Term := [(0, [0,1,0,0,0,0]), (10, [0,0,1,0,1,0]), (39, [0,0,0,1,0,1]), (67, [1,1,0,0,1,0]), (81, [1,0,0,1,0,0]), (126, [0,0,1,1,0,0]), (193, [1,0,1,1,1,0]), (286, [0,1,1,1,1,0]), (364, [1,1,1,1,0,1])]
def PF5 : List Term := [(0, [0,0,1,0,0,0]), (12, [0,0,0,1,1,0]), (37, [0,1,0,0,0,1]), (57, [1,1,0,0,0,0]), (118, [1,0,0,1,0,1]), (163, [0,0,1,1,0,1]), (183, [1,0,1,1,0,0]), (276, [0,1,1,1,0,0]), (337, [1,1,1,1,1,0])]
def PF6 : List Term := [(0, [0,0,0,1,0,0]), (49, [0,0,1,0,1,1]), (106, [1,1,0,0,1,1]), (232, [1,0,1,1,1,1]), (325, [0,1,1,1,1,1]), (325, [1,1,1,1,0,0])]
def PA : List Term := [(0, [0,0,0,0,0,0]), (55, [1,0,1,0,0,0]), (149, [0,1,1,0,0,0]), (222, [1,1,0,1,0,0])]
def PG : List Term := [(4, [1,0,0,0,0,0]), (41, [0,1,0,0,0,1]), (122, [1,0,0,1,0,1]), (128, [1,1,1,0,0,0]), (167, [0,0,1,1,0,1]), (189, [0,1,0,1,0,0])]

def polys : List (List Term) := [PH, PF3, PF4, PF5, PF6, PA, PG]

/-! ## Semantics -/

noncomputable def tval (s : ℝ) (x : ℕ → ℝ) (t : Term) : ℝ :=
  s ^ t.1 * ∏ i ∈ Finset.range 6, x i ^ (t.2.getD i 0)

noncomputable def pval (s : ℝ) (x : ℕ → ℝ) (P : List Term) : ℝ := (P.map (tval s x)).sum

/-- sign code of a real number: 0 zero, 1 positive, 2 negative -/
noncomputable def code (v : ℝ) : ℕ := if v = 0 then 0 else if 0 < v then 1 else 2

/-! ## Computable checker -/

def live (pat : List ℕ) (t : Term) : Bool :=
  (List.range 6).all fun i => t.2.getD i 0 == 0 || pat.getD i 0 != 0

def negcnt (pat : List ℕ) (t : Term) : ℕ :=
  ((List.range 6).map fun i => if pat.getD i 0 = 2 then t.2.getD i 0 else 0).sum

def isPos (pat : List ℕ) (t : Term) : Bool := negcnt pat t % 2 == 0

def sysj (pat : List ℕ) (j : ℕ) : Bool :=
  decide (j < 5) || (j == 5 && pat.getD 5 0 != 0) || (j == 6 && pat.getD 4 0 != 0)

def liveL (pat : List ℕ) (j : ℕ) : List Term := (polys.getD j []).filter (live pat)
def posL (pat : List ℕ) (j : ℕ) : List Term := (liveL pat j).filter (isPos pat)
def negL (pat : List ℕ) (j : ℕ) : List Term := (liveL pat j).filter (fun t => !isPos pat t)

def row (t r : Term) : List ℤ :=
  ((t.1 : ℤ) - r.1) :: (List.range 6).map fun i => (t.2.getD i 0 : ℤ) - r.2.getD i 0

def comb (rows : List (List ℤ)) (y : List (ℕ × ℕ)) (j : ℕ) : ℤ :=
  (y.map fun c => (c.2 : ℤ) * (rows.getD c.1 []).getD j 0).sum

def leafOK (N : ℕ) (rows : List (List ℤ)) (y : List (ℕ × ℕ)) : Bool :=
  (List.range' 1 6).all (fun j => comb rows y j == 0) && decide (comb rows y 0 < 0) &&
    decide (((y.map (·.2)).sum : ℤ) < (N : ℤ) * -(comb rows y 0))

inductive Tree
  | leaf (y : List (ℕ × ℕ))
  | pn (j : ℕ) (ch : List Tree)
  | qn (k : ℕ) (ch : List Tree)

def check (N : ℕ) : ℕ → List ℕ → List (List ℤ) → List (ℕ × Term) → Tree → Bool
  | 0, _, _, _, _ => false
  | _ + 1, _, rows, _, .leaf y => leafOK N rows y
  | n + 1, pat, rows, pend, .pn j ch =>
      sysj pat j && !(liveL pat j).isEmpty && ch.length == (posL pat j).length &&
        ((posL pat j).zip ch).all fun pc =>
          check N n pat (rows ++ (liveL pat j).map (fun t => row t pc.1)) (pend ++ [(j, pc.1)]) pc.2
  | n + 1, pat, rows, pend, .qn k ch =>
      match pend[k]? with
      | none => false
      | some jp => ch.length == (negL pat jp.1).length &&
          ((negL pat jp.1).zip ch).all fun qc =>
            check N n pat (rows ++ [row jp.2 qc.1, row qc.1 jp.2]) (pend.eraseIdx k) qc.2

/-! ## Soundness -/

noncomputable def rowval (r : List ℤ) (w : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range 7, ((r.getD j 0 : ℤ) : ℝ) * w j

lemma rowval_nil (w : ℕ → ℝ) : rowval [] w = 0 := by simp [rowval]

lemma comb_sum (rows : List (List ℤ)) (w : ℕ → ℝ) (y : List (ℕ × ℕ)) :
    (y.map fun c => (c.2 : ℝ) * rowval (rows.getD c.1 []) w).sum =
      ∑ j ∈ Finset.range 7, (comb rows y j : ℝ) * w j := by
  induction y with
  | nil => simp [comb]
  | cons c y ih =>
    rw [List.map_cons, List.sum_cons, ih, rowval, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [comb, List.map_cons, List.sum_cons]; push_cast; ring

lemma leaf_sound (N : ℕ) (rows : List (List ℤ)) (y : List (ℕ × ℕ)) (w : ℕ → ℝ) (L : ℝ)
    (hL : 0 < L) (hw : w 0 ≤ -(N : ℝ) * L) (hrows : ∀ r ∈ rows, rowval r w ≤ L)
    (hok : leafOK N rows y = true) : False := by
  simp only [leafOK, Bool.and_eq_true, List.all_eq_true, List.mem_range'_1, beq_iff_eq,
    decide_eq_true_eq] at hok
  obtain ⟨⟨hz, hneg⟩, hN⟩ := hok
  have hgetD : ∀ i, rowval (rows.getD i []) w ≤ L := by
    intro i
    by_cases hi : i < rows.length
    · rw [List.getD_eq_getElem _ _ hi]; exact hrows _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega), rowval_nil]; exact hL.le
  have h1 : (y.map fun c => (c.2 : ℝ) * rowval (rows.getD c.1 []) w).sum ≤
      (y.map fun c => (c.2 : ℝ) * L).sum := by
    apply List.sum_le_sum
    intro c _
    exact mul_le_mul_of_nonneg_left (hgetD c.1) (by positivity)
  rw [comb_sum] at h1
  have h2 : ∑ j ∈ Finset.range 7, (comb rows y j : ℝ) * w j = (comb rows y 0 : ℝ) * w 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    have : ∀ j, 1 ≤ j → j < 7 → comb rows y j = 0 := fun j a b => hz j ⟨a, by omega⟩
    rw [this 1 (by norm_num) (by norm_num), this 2 (by norm_num) (by norm_num),
      this 3 (by norm_num) (by norm_num), this 4 (by norm_num) (by norm_num),
      this 5 (by norm_num) (by norm_num), this 6 (by norm_num) (by norm_num)]
    simp
  rw [h2] at h1
  have h3 : (y.map fun c => (c.2 : ℝ) * L).sum = (((y.map (·.2)).sum : ℕ) : ℝ) * L := by
    rw [List.sum_map_mul_right]
    congr 1
    rw [Nat.cast_list_sum, List.map_map]; rfl
  rw [h3] at h1
  set d : ℤ := -(comb rows y 0) with hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show (0 : ℤ) < d by omega)
  have hc : (comb rows y 0 : ℝ) = -(d : ℝ) := by rw [hd]; push_cast; ring
  rw [hc] at h1
  set Y : ℕ := (y.map (·.2)).sum with hY
  have hN' : ((Y : ℕ) : ℤ) < (N : ℤ) * d := by
    rw [hY, Nat.cast_list_sum, List.map_map]; exact hN
  have hNd : (((Y : ℤ)) : ℝ) < (((N : ℤ) * d : ℤ) : ℝ) := Int.cast_lt.mpr hN'
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hNd
  nlinarith

/-! ## Real-analysis lemmas -/

lemma extreme {α : Type*} (l : List α) (f : α → ℝ) (K : ℝ) (hsum : (l.map f).sum = 0)
    (hnz : ∀ a ∈ l, f a ≠ 0) (hne : l ≠ []) (hlen : (l.length : ℝ) ≤ K) :
    ∃ p ∈ l, 0 < f p ∧ (∀ t ∈ l, |f t| ≤ K * f p) ∧
      ∃ q ∈ l, f q < 0 ∧ f p ≤ K * -f q ∧ -f q ≤ K * f p := by
  classical
  have hne' : l.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hne
    exact ⟨a, List.mem_toFinset.mpr ha⟩
  obtain ⟨p, hp, hpmax⟩ := l.toFinset.exists_max_image f hne'
  obtain ⟨q, hq, hqmin⟩ := l.toFinset.exists_min_image f hne'
  rw [List.mem_toFinset] at hp hq
  simp only [List.mem_toFinset] at hpmax hqmin
  set Ps := (l.map fun a => max (f a) 0).sum with hPs
  set Ns := (l.map fun a => max (-f a) 0).sum with hNs
  have hPN : Ps = Ns := by
    have : Ps - Ns = (l.map f).sum := by
      rw [hPs, hNs]
      clear hsum hnz hne hlen hne' hp hq hpmax hqmin hPs hNs
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases le_total (f a) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; linarith
        · rw [max_eq_left h, max_eq_right (by linarith)]; linarith
    linarith
  have hsingleP : ∀ a ∈ l, max (f a) 0 ≤ Ps := fun a ha =>
    List.single_le_sum (fun x hx => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; exact le_max_right _ _) _
      (List.mem_map_of_mem ha)
  have hsingleN : ∀ a ∈ l, max (-f a) 0 ≤ Ns := fun a ha =>
    List.single_le_sum (fun x hx => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; exact le_max_right _ _) _
      (List.mem_map_of_mem ha)
  have hlen1 : (1 : ℝ) ≤ l.length := by
    have : 0 < l.length := List.length_pos_of_ne_nil hne
    exact_mod_cast this
  -- positivity of max and negativity of min
  have hfp : 0 < f p := by
    by_contra h; push Not at h
    have hP0 : Ps = 0 := by
      rw [hPs]; apply List.sum_eq_zero; intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact max_eq_right ((hpmax b hb).trans h)
    have := hsingleN p hp
    have hfp0 : f p < 0 := lt_of_le_of_ne h (hnz p hp)
    rw [max_eq_left (by linarith)] at this
    linarith
  have hfq : f q < 0 := by
    by_contra h; push Not at h
    have hN0 : Ns = 0 := by
      rw [hNs]; apply List.sum_eq_zero; intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact max_eq_right (by linarith [hqmin b hb])
    have := hsingleP q hq
    have hfq0 : 0 < f q := lt_of_le_of_ne h (hnz q hq).symm
    rw [max_eq_left (by linarith)] at this
    linarith
  have hPle : Ps ≤ l.length * f p := by
    have := List.sum_le_length_nsmul (l.map fun a => max (f a) 0) (f p) (by
      intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact max_le (hpmax b hb) hfp.le)
    rw [List.length_map, nsmul_eq_mul] at this; exact this
  have hNle : Ns ≤ l.length * -f q := by
    have := List.sum_le_length_nsmul (l.map fun a => max (-f a) 0) (-f q) (by
      intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact max_le (by linarith [hqmin b hb]) (by linarith))
    rw [List.length_map, nsmul_eq_mul] at this; exact this
  have h1 : f p ≤ K * -f q := by
    have a := hsingleP p hp; rw [max_eq_left hfp.le] at a
    nlinarith
  have h2 : -f q ≤ K * f p := by
    have a := hsingleN q hq; rw [max_eq_left (by linarith)] at a
    nlinarith
  refine ⟨p, hp, hfp, ?_, q, hq, hfq, h1, h2⟩
  intro t ht
  rcases le_total 0 (f t) with h | h
  · rw [abs_of_nonneg h]; nlinarith [hpmax t ht]
  · rw [abs_of_nonpos h]; nlinarith [hqmin t ht]

lemma mem_zip_of_mem {α β : Type*} {l1 : List α} {l2 : List β} (h : l1.length = l2.length)
    {a : α} (ha : a ∈ l1) : ∃ b, (a, b) ∈ l1.zip l2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  refine ⟨l2[i]'(h ▸ hi), ?_⟩
  rw [List.mem_iff_getElem]
  exact ⟨i, by simp [List.length_zip]; omega, by simp⟩

lemma code_ne_zero {v : ℝ} (h : code v ≠ 0) : v ≠ 0 := by
  intro hv; apply h; simp [code, hv]

lemma code_eq_zero {v : ℝ} (h : code v = 0) : v = 0 := by
  unfold code at h; split_ifs at h <;> simp_all

lemma code_two {v : ℝ} (h : code v = 2) : v < 0 := by
  unfold code at h; split_ifs at h with h1 h2 <;> simp_all
  exact lt_of_le_of_ne h2 h1

lemma code_ne_two_pos {v : ℝ} (h0 : code v ≠ 0) (h : code v ≠ 2) : 0 < v := by
  unfold code at h0 h; split_ifs at h0 h with h1 h2 <;> simp_all

section sem
variable (s : ℝ) (x : ℕ → ℝ) (pat : List ℕ)

noncomputable def wv : ℕ → ℝ := fun j => if j = 0 then Real.log s else Real.log |x (j - 1)|

lemma live_iff (t : Term) : live pat t = true ↔ ∀ i < 6, t.2.getD i 0 = 0 ∨ pat.getD i 0 ≠ 0 := by
  simp [live, List.all_eq_true, List.mem_range]

variable {s x pat}

lemma x_ne (hpat : ∀ i < 6, pat.getD i 0 = code (x i)) {t : Term} (hl : live pat t = true)
    {i : ℕ} (hi : i < 6) (hm : t.2.getD i 0 ≠ 0) : x i ≠ 0 := by
  rcases (live_iff pat t).mp hl i hi with h | h
  · exact absurd h hm
  · exact code_ne_zero (hpat i hi ▸ h)

lemma tval_dead (hpat : ∀ i < 6, pat.getD i 0 = code (x i)) {t : Term} (hl : live pat t = false) :
    tval s x t = 0 := by
  have : ¬ ∀ i < 6, t.2.getD i 0 = 0 ∨ pat.getD i 0 ≠ 0 := by
    rw [← live_iff]; simp [hl]
  push Not at this
  obtain ⟨i, hi, hm, hp⟩ := this
  have hx : x i = 0 := code_eq_zero (hpat i hi ▸ hp)
  unfold tval
  rw [Finset.prod_eq_zero (i := i) (Finset.mem_range.mpr hi) (by rw [hx]; exact zero_pow hm),
    mul_zero]

lemma absprod_pos (hpat : ∀ i < 6, pat.getD i 0 = code (x i)) {t : Term} (hl : live pat t = true) :
    0 < ∏ i ∈ Finset.range 6, |x i| ^ (t.2.getD i 0) := by
  apply Finset.prod_pos; intro i hi
  rw [Finset.mem_range] at hi
  by_cases hm : t.2.getD i 0 = 0
  · rw [hm, pow_zero]; norm_num
  · exact pow_pos (abs_pos.mpr (x_ne hpat hl hi hm)) _

lemma negcnt_eq (t : Term) :
    negcnt pat t = ∑ i ∈ Finset.range 6, (if pat.getD i 0 = 2 then t.2.getD i 0 else 0) := by
  simp [negcnt, Finset.sum_range_succ, List.range_succ]; ring

lemma tval_signed (hpat : ∀ i < 6, pat.getD i 0 = code (x i)) {t : Term} (hl : live pat t = true) :
    tval s x t = s ^ t.1 * ((-1) ^ negcnt pat t * ∏ i ∈ Finset.range 6, |x i| ^ (t.2.getD i 0)) := by
  unfold tval
  congr 1
  rw [negcnt_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases hm : t.2.getD i 0 = 0
  · simp only [hm, pow_zero, mul_one]; split_ifs <;> simp
  have hx := x_ne hpat hl hi hm
  by_cases h2 : pat.getD i 0 = 2
  · have hneg : x i < 0 := code_two (hpat i hi ▸ h2)
    rw [if_pos h2]
    conv_lhs => rw [show x i = (-1) * |x i| by rw [abs_of_neg hneg]; ring]
    rw [mul_pow]
  · have h0 : pat.getD i 0 ≠ 0 := by
      rcases (live_iff pat t).mp hl i hi with h | h
      · exact absurd h hm
      · exact h
    have hpos : 0 < x i := code_ne_two_pos (hpat i hi ▸ h0) (hpat i hi ▸ h2)
    rw [if_neg h2, abs_of_pos hpos]; simp

lemma tval_pos (hs : 0 < s) (hpat : ∀ i < 6, pat.getD i 0 = code (x i)) {t : Term}
    (hl : live pat t = true) (hp : isPos pat t = true) : 0 < tval s x t := by
  rw [tval_signed hpat hl]
  have : Even (negcnt pat t) := by
    simp only [isPos, beq_iff_eq] at hp; exact Nat.even_iff.mpr hp
  rw [this.neg_one_pow, one_mul]
  exact mul_pos (pow_pos hs _) (absprod_pos hpat hl)

lemma tval_neg (hs : 0 < s) (hpat : ∀ i < 6, pat.getD i 0 = code (x i)) {t : Term}
    (hl : live pat t = true) (hp : isPos pat t = false) : tval s x t < 0 := by
  rw [tval_signed hpat hl]
  have : Odd (negcnt pat t) := by
    simp only [isPos, beq_eq_false_iff_ne] at hp; exact Nat.odd_iff.mpr (by omega)
  rw [this.neg_one_pow, neg_one_mul]
  have := mul_pos (pow_pos hs t.1) (absprod_pos hpat hl)
  linarith [show s ^ t.1 * -∏ i ∈ Finset.range 6, |x i| ^ (t.2.getD i 0) =
    -(s ^ t.1 * ∏ i ∈ Finset.range 6, |x i| ^ (t.2.getD i 0)) by ring]

lemma logabs (hs : 0 < s) (hpat : ∀ i < 6, pat.getD i 0 = code (x i)) {t : Term}
    (hl : live pat t = true) :
    Real.log |tval s x t| = t.1 * Real.log s +
      ∑ i ∈ Finset.range 6, ((t.2.getD i 0 : ℕ) : ℝ) * Real.log |x i| := by
  unfold tval
  rw [abs_mul, abs_pow, abs_of_pos hs, Finset.abs_prod]
  simp only [abs_pow]
  rw [Real.log_mul (pow_ne_zero _ hs.ne') (absprod_pos hpat hl).ne', Real.log_pow,
    Real.log_prod]
  · congr 1; refine Finset.sum_congr rfl fun i _ => ?_; rw [Real.log_pow]
  · intro i hi
    rw [Finset.mem_range] at hi
    by_cases hm : t.2.getD i 0 = 0
    · rw [hm, pow_zero]; norm_num
    · exact pow_ne_zero _ (abs_pos.mpr (x_ne hpat hl hi hm)).ne'

lemma rowval_row (t r : Term) :
    rowval (row t r) (wv s x) = ((t.1 : ℝ) - r.1) * Real.log s +
      ∑ i ∈ Finset.range 6, (((t.2.getD i 0 : ℕ) : ℝ) - (r.2.getD i 0 : ℕ)) * Real.log |x i| := by
  unfold rowval
  rw [Finset.sum_range_succ']
  rw [add_comm]
  congr 1
  · simp [row, wv]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have : (row t r).getD (i + 1) 0 = (t.2.getD i 0 : ℤ) - r.2.getD i 0 := by
      simp [row, List.getD_eq_getElem?_getD, hi]
    rw [this]; simp [wv]

lemma row_bound (hs : 0 < s) (hpat : ∀ i < 6, pat.getD i 0 = code (x i)) {t r : Term}
    (ht : live pat t = true) (hr : live pat r = true)
    (h : |tval s x t| ≤ 12 * |tval s x r|) (hr0 : tval s x r ≠ 0) (ht0 : tval s x t ≠ 0) :
    rowval (row t r) (wv s x) ≤ Real.log 12 := by
  have key : Real.log |tval s x t| ≤ Real.log 12 + Real.log |tval s x r| := by
    rw [← Real.log_mul (by norm_num) (abs_pos.mpr hr0).ne']
    exact Real.log_le_log (abs_pos.mpr ht0) h
  rw [logabs hs hpat ht, logabs hs hpat hr] at key
  rw [rowval_row]
  have : (((t.1 : ℝ) - r.1) * Real.log s +
      ∑ i ∈ Finset.range 6, (((t.2.getD i 0 : ℕ) : ℝ) - (r.2.getD i 0 : ℕ)) * Real.log |x i|) =
      (t.1 * Real.log s + ∑ i ∈ Finset.range 6, ((t.2.getD i 0 : ℕ) : ℝ) * Real.log |x i|) -
      (r.1 * Real.log s + ∑ i ∈ Finset.range 6, ((r.2.getD i 0 : ℕ) : ℝ) * Real.log |x i|) := by
    simp only [sub_mul, Finset.sum_sub_distrib]; ring
  rw [this]; linarith

end sem

lemma sum_filter_eq {α : Type*} (P : List α) (c : α → Bool) (f : α → ℝ)
    (h : ∀ t ∈ P, c t = false → f t = 0) : ((P.filter c).map f).sum = (P.map f).sum := by
  induction P with
  | nil => simp
  | cons a P ih =>
    have ih' := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    by_cases hc : c a = true
    · simp [List.filter_cons, hc, ih']
    · have : f a = 0 := h a (List.mem_cons_self) (by simpa using hc)
      simp [List.filter_cons, hc, ih', this]

lemma polys_len (j : ℕ) : (polys.getD j []).length ≤ 12 := by
  rcases lt_or_ge j 7 with h | h
  · interval_cases j <;> decide
  · rw [List.getD_eq_default _ _ (by simpa [polys] using h)]; simp

section sem2
variable {s : ℝ} {x : ℕ → ℝ} {pat : List ℕ}

lemma tval_ne (hs : 0 < s) (hpat : ∀ i < 6, pat.getD i 0 = code (x i)) {t : Term}
    (hl : live pat t = true) : tval s x t ≠ 0 := by
  cases hp : isPos pat t
  · exact (tval_neg hs hpat hl hp).ne
  · exact (tval_pos hs hpat hl hp).ne'

lemma poly_choice (hs : 0 < s) (hpat : ∀ i < 6, pat.getD i 0 = code (x i)) (j : ℕ)
    (hP : pval s x (polys.getD j []) = 0) (hne : liveL pat j ≠ []) :
    ∃ p ∈ posL pat j, (∀ t ∈ liveL pat j, rowval (row t p) (wv s x) ≤ Real.log 12) ∧
      ∃ q ∈ negL pat j, rowval (row p q) (wv s x) ≤ Real.log 12 ∧
        rowval (row q p) (wv s x) ≤ Real.log 12 := by
  have hlive : ∀ t ∈ liveL pat j, live pat t = true := fun t ht =>
    (List.mem_filter.mp ht).2
  have hsum : ((liveL pat j).map (tval s x)).sum = 0 := by
    unfold liveL; rw [sum_filter_eq _ _ _ (fun t _ hc => tval_dead hpat hc)]; exact hP
  have hlen : ((liveL pat j).length : ℝ) ≤ 12 := by
    have := (List.length_filter_le (live pat) (polys.getD j [])).trans (polys_len j)
    unfold liveL; exact_mod_cast this
  obtain ⟨p, hp, hfp, hall, q, hq, hfq, h1, h2⟩ := extreme (liveL pat j) (tval s x) 12 hsum
    (fun a ha => tval_ne hs hpat (hlive a ha)) hne hlen
  have hpPos : isPos pat p = true := by
    by_contra h; simp only [Bool.not_eq_true] at h
    exact absurd (tval_neg hs hpat (hlive p hp) h) (not_lt.mpr hfp.le)
  have hqNeg : isPos pat q = false := by
    by_contra h; simp only [Bool.not_eq_false] at h
    exact absurd (tval_pos hs hpat (hlive q hq) h) (not_lt.mpr hfq.le)
  refine ⟨p, List.mem_filter.mpr ⟨hp, hpPos⟩, ?_, q, List.mem_filter.mpr ⟨hq, by simp [hqNeg]⟩, ?_, ?_⟩
  · intro t ht
    apply row_bound hs hpat (hlive t ht) (hlive p hp) _ hfp.ne' (tval_ne hs hpat (hlive t ht))
    rw [abs_of_pos hfp]; exact hall t ht
  · apply row_bound hs hpat (hlive p hp) (hlive q hq) _ hfq.ne hfp.ne'
    rw [abs_of_pos hfp, abs_of_neg hfq]; exact h1
  · apply row_bound hs hpat (hlive q hq) (hlive p hp) _ hfp.ne' hfq.ne
    rw [abs_of_pos hfp, abs_of_neg hfq]; exact h2

theorem check_sound (N : ℕ) (hs : 0 < s) (hpat : ∀ i < 6, pat.getD i 0 = code (x i))
    (hsmall : Real.log s ≤ -(N : ℝ) * Real.log 12)
    (hsol : ∀ j, sysj pat j = true → pval s x (polys.getD j []) = 0) :
    ∀ n rows pend t, check N n pat rows pend t = true →
      (∀ r ∈ rows, rowval r (wv s x) ≤ Real.log 12) →
      (∀ jp ∈ pend, ∃ q ∈ negL pat jp.1, rowval (row jp.2 q) (wv s x) ≤ Real.log 12 ∧
        rowval (row q jp.2) (wv s x) ≤ Real.log 12) → False := by
  intro n
  induction n with
  | zero => intro rows pend t h; simp [check] at h
  | succ n ih =>
    intro rows pend t h hrows hpend
    cases t with
    | leaf y =>
      exact leaf_sound N rows y (wv s x) (Real.log 12) (Real.log_pos (by norm_num))
        (by simpa [wv] using hsmall) hrows h
    | pn j ch =>
      simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨hsys, hne⟩, hlen⟩, hall⟩ := h
      obtain ⟨p, hp, hrowp, hq⟩ := poly_choice hs hpat j (hsol j hsys) hne
      obtain ⟨c, hc⟩ := mem_zip_of_mem hlen.symm hp
      refine ih _ _ c (hall (p, c) hc) ?_ ?_
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hrows r hr
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact hrowp t ht
      · intro jp hjp
        rcases List.mem_append.mp hjp with hjp | hjp
        · exact hpend jp hjp
        · simp only [List.mem_singleton] at hjp; subst hjp; exact hq
    | qn k ch =>
      cases hk : pend[k]? with
      | none => simp [check, hk] at h
      | some jp =>
        simp only [check, hk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        obtain ⟨hlen, hall⟩ := h
        have hmem : jp ∈ pend := List.mem_of_getElem? hk
        obtain ⟨q, hq, h1, h2⟩ := hpend jp hmem
        obtain ⟨c, hc⟩ := mem_zip_of_mem hlen.symm hq
        refine ih _ _ c (hall (q, c) hc) ?_ ?_
        · intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · exact hrows r hr
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact h1
            · exact h2
        · intro jp' hjp'
          exact hpend jp' (List.mem_of_mem_eraseIdx hjp')

end sem2
