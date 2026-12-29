import Mathlib

/-! Henk–Schürmann–Wills, Ehrhart polynomials and successive minima (Mathematika 52, 2005),
Problem 5.1: a counterexample in dimension 3. Part 1 to 6 below. -/

/-! ## Part 1 -/
open Finset

namespace HSW

/-- Triples of naturals with sum at most `n`. -/
def E (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)).filter (fun s => s.1 + s.2.1 + s.2.2 ≤ n)

/-- Pairs of naturals with sum at most `n`. -/
def F (n : ℕ) : Finset (ℕ × ℕ) :=
  (range (n+1) ×ˢ range (n+1)).filter (fun s => s.1 + s.2 ≤ n)

lemma card_F (n : ℕ) : #(F n) = ∑ a ∈ range (n+1), (n - a + 1) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range (n+1))]
  · apply sum_congr rfl
    intro a ha
    rw [mem_range] at ha
    rw [← card_range (n - a + 1)]
    apply card_nbij' (fun p => p.2) (fun c => (a, c))
    · intro p hp; simp [F] at hp ⊢; omega
    · intro c hc; simp [F] at hc ⊢; omega
    · intro p hp; simp [F] at hp ⊢; ext <;> simp; omega
    · intro c hc; simp
  · intro p hp; simp [F] at hp ⊢; omega

lemma sum_lin (n : ℕ) : 2 * ∑ a ∈ range (n+1), (n - a + 1) = (n+1)*(n+2) := by
  rw [← sum_range_reflect]
  have : ∀ j ∈ range (n+1), n - (n + 1 - 1 - j) + 1 = j + 1 := by
    intro j hj; simp at hj; omega
  rw [sum_congr rfl this]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih (fun j hj => by simp at hj ⊢; omega)]; ring

lemma two_card_F (n : ℕ) : 2 * #(F n) = (n+1)*(n+2) := by rw [card_F, sum_lin]

lemma card_E (n : ℕ) : #(E n) = ∑ a ∈ range (n+1), #(F (n - a)) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range (n+1))]
  · apply sum_congr rfl
    intro a ha
    rw [mem_range] at ha
    apply card_nbij' (fun p => p.2) (fun c => (a, c))
    · intro p hp; simp [E, F] at hp ⊢; omega
    · intro c hc; simp [E, F] at hc ⊢; omega
    · intro p hp; simp [E] at hp ⊢; ext <;> simp; omega
    · intro c hc; simp
  · intro p hp; simp [E] at hp ⊢; omega

lemma six_sum_F (n : ℕ) : 6 * ∑ j ∈ range (n+1), #(F j) = (n+1)*(n+2)*(n+3) := by
  induction n with
  | zero => simp [F]; decide
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    have := two_card_F (m+1)
    nlinarith

lemma six_card_E (n : ℕ) : 6 * #(E n) = (n+1)*(n+2)*(n+3) := by
  rw [card_E, ← sum_range_reflect]
  have : ∀ j ∈ range (n+1), #(F (n - (n + 1 - 1 - j))) = #(F j) := by
    intro j hj; simp at hj; congr 2; omega
  rw [sum_congr rfl this, six_sum_F]

end HSW

/-! ## Part 2 -/
open Finset

namespace HSW

/-- `9 ×` the gauge of `P` at an integer point `(a,b,c)`. -/
def f (p : ℤ × ℤ × ℤ) : ℤ := |9*p.1 - p.2.2| + |9*p.2.1 - p.2.2| + |p.2.2|

def S (k : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Icc (-(k:ℤ)) k ×ˢ Icc (-(k:ℤ)) k ×ˢ Icc (-9*(k:ℤ)) (9*k)).filter (fun p => f p ≤ 9*k)

abbrev I := Fin 9 × Bool × Bool × Bool

def W (i : I) : ℕ :=
  (if i.2.1 then 9 - i.1.val else i.1.val) + (if i.2.2.1 then 9 - i.1.val else i.1.val)
    + (if i.2.2.2 then 9 - i.1.val else i.1.val)

def D (k : ℕ) : Finset (I × (ℕ × ℕ × ℕ)) :=
  (univ ×ˢ (range (k+1) ×ˢ range (k+1) ×ˢ range (k+1))).filter
    (fun q => 9*(q.2.1+q.2.2.1+q.2.2.2) + W q.1 ≤ 9*k)

def enc (e : Bool) (s : ℕ) : ℤ := if e then (s:ℤ)+1 else -(s:ℤ)
def enc3 (e : Bool) (s : ℕ) : ℤ := if e then -(s:ℤ)-1 else (s:ℤ)

def Ψ (q : I × (ℕ × ℕ × ℕ)) : ℤ × ℤ × ℤ :=
  (enc q.1.2.1 q.2.1 + enc3 q.1.2.2.2 q.2.2.2, enc q.1.2.2.1 q.2.2.1 + enc3 q.1.2.2.2 q.2.2.2,
    9*enc3 q.1.2.2.2 q.2.2.2 + q.1.1.val)

def dec (n : ℤ) : Bool × ℕ := if 0 < n then (true, (n-1).toNat) else (false, (-n).toNat)
def dec3 (n : ℤ) : Bool × ℕ := if n < 0 then (true, (-n-1).toNat) else (false, n.toNat)

def Φ (p : ℤ × ℤ × ℤ) : I × (ℕ × ℕ × ℕ) :=
  ((⟨(p.2.2 % 9).toNat, by omega⟩, (dec (p.1 - p.2.2/9)).1, (dec (p.2.1 - p.2.2/9)).1,
      (dec3 (p.2.2/9)).1),
    ((dec (p.1 - p.2.2/9)).2, (dec (p.2.1 - p.2.2/9)).2, (dec3 (p.2.2/9)).2))

lemma mem_S (k : ℕ) (p : ℤ × ℤ × ℤ) : p ∈ S k ↔ f p ≤ 9 * k := by
  obtain ⟨a, b, c⟩ := p
  unfold S
  rw [mem_filter, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    have h' := h
    simp only [f, abs_eq_max_neg] at h'
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h⟩ <;> dsimp only <;> omega

lemma abs_enc (e : Bool) (s : ℕ) (r : ℕ) (hr : r < 9) :
    |9 * enc e s - r| = 9 * (s:ℤ) + ((if e then 9 - r else r : ℕ) : ℤ) := by
  cases e <;> simp only [enc, ite_true, ite_false, Bool.false_eq_true, abs_eq_max_neg] <;> omega

lemma abs_enc3 (e : Bool) (s : ℕ) (r : ℕ) (hr : r < 9) :
    |9 * enc3 e s + r| = 9 * (s:ℤ) + ((if e then 9 - r else r : ℕ) : ℤ) := by
  cases e <;> simp only [enc3, ite_true, ite_false, Bool.false_eq_true, abs_eq_max_neg] <;> omega

lemma f_Ψ (q : I × (ℕ × ℕ × ℕ)) :
    f (Ψ q) = 9 * ((q.2.1 + q.2.2.1 + q.2.2.2 : ℕ) : ℤ) + (W q.1 : ℤ) := by
  obtain ⟨⟨r, e1, e2, e3⟩, s1, s2, s3⟩ := q
  simp only [f, Ψ, W]
  have h1 : 9 * (enc e1 s1 + enc3 e3 s3) - (9 * enc3 e3 s3 + (r:ℕ)) = 9 * enc e1 s1 - (r:ℕ) := by ring
  have h2 : 9 * (enc e2 s2 + enc3 e3 s3) - (9 * enc3 e3 s3 + (r:ℕ)) = 9 * enc e2 s2 - (r:ℕ) := by ring
  rw [h1, h2, abs_enc _ _ _ r.isLt, abs_enc _ _ _ r.isLt, abs_enc3 _ _ _ r.isLt]
  push_cast; ring

lemma dec_enc (e : Bool) (s : ℕ) : dec (enc e s) = (e, s) := by
  cases e <;> simp only [dec, enc, ite_true, ite_false, Bool.false_eq_true] <;> split_ifs <;>
    simp <;> omega

lemma dec3_enc3 (e : Bool) (s : ℕ) : dec3 (enc3 e s) = (e, s) := by
  cases e <;> simp only [dec3, enc3, ite_true, ite_false, Bool.false_eq_true] <;> split_ifs <;>
    simp <;> omega

lemma enc_dec (n : ℤ) : enc (dec n).1 (dec n).2 = n := by
  simp only [dec]; split_ifs <;> simp [enc] <;> omega

lemma enc3_dec3 (n : ℤ) : enc3 (dec3 n).1 (dec3 n).2 = n := by
  simp only [dec3]; split_ifs <;> simp [enc3] <;> omega

lemma Ψ_Φ (p : ℤ × ℤ × ℤ) : Ψ (Φ p) = p := by
  obtain ⟨a, b, c⟩ := p
  simp only [Ψ, Φ, enc_dec, enc3_dec3, Prod.mk.injEq]
  refine ⟨by ring, by ring, ?_⟩
  omega

lemma Φ_Ψ (q : I × (ℕ × ℕ × ℕ)) : Φ (Ψ q) = q := by
  obtain ⟨⟨r, e1, e2, e3⟩, s1, s2, s3⟩ := q
  have hr := r.isLt
  have hm : (9 * enc3 e3 s3 + ((r:ℕ):ℤ)) / 9 = enc3 e3 s3 := by omega
  have hmod : ((9 * enc3 e3 s3 + ((r:ℕ):ℤ)) % 9).toNat = r := by omega
  simp only [Φ, Ψ, hm]
  simp only [add_sub_cancel_right, dec_enc, dec3_enc3, Prod.mk.injEq, and_true]
  exact Fin.ext hmod

lemma card_S_eq_card_D (k : ℕ) : #(S k) = #(D k) := by
  symm
  apply card_nbij' Ψ Φ
  · rintro q h
    rw [mem_coe] at h ⊢
    rw [mem_S, f_Ψ]
    simp only [D, mem_filter] at h
    exact_mod_cast h.2
  · rintro p h
    rw [mem_coe] at h ⊢
    rw [mem_S, ← Ψ_Φ p, f_Ψ] at h
    have h' : 9 * ((Φ p).2.1 + (Φ p).2.2.1 + (Φ p).2.2.2) + W (Φ p).1 ≤ 9 * k := by exact_mod_cast h
    simp only [D, mem_filter, mem_product, mem_univ, mem_range, true_and]
    refine ⟨⟨?_, ?_, ?_⟩, h'⟩ <;> omega
  · intro q _; exact Φ_Ψ q
  · intro p _; exact Ψ_Φ p

/-- number of triples `s` with `9 Σ s + w ≤ 9 k` -/
def g (k w : ℕ) : ℕ := if (w + 8) / 9 ≤ k then #(E (k - (w + 8) / 9)) else 0

lemma card_D (k : ℕ) : #(D k) = ∑ i : I, g k (W i) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro i _
  unfold g
  split_ifs with hc
  · apply card_nbij' (fun q => q.2) (fun s => (i, s))
    · rintro ⟨j, s⟩ h
      simp only [coe_filter, Set.mem_ofPred_eq] at h
      obtain ⟨hD, rfl⟩ := h
      simp [D, E] at hD ⊢; omega
    · rintro s h; simp [D, E] at h ⊢; omega
    · rintro ⟨j, s⟩ h
      simp only [coe_filter, Set.mem_ofPred_eq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
    · intro s _; rfl
  · rw [card_eq_zero]
    ext ⟨j, s⟩
    simp only [mem_filter, D, mem_product, mem_univ, mem_range, true_and, notMem_empty,
      iff_false, not_and]
    rintro h rfl; omega

lemma W_le (i : I) : W i ≤ 27 := by
  obtain ⟨r, e1, e2, e3⟩ := i
  have := r.isLt
  cases e1 <;> cases e2 <;> cases e3 <;> simp [W] <;> omega

lemma sum_W (G : ℕ → ℤ) :
    ∑ i : I, G ((W i + 8) / 9) = G 0 + 9 * G 1 + 57 * G 2 + 5 * G 3 := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range 4) (g := fun i => (W i + 8) / 9)
    (fun i _ => by have := W_le i; simp; omega)]
  have key : ∀ v ∈ range 4, ∑ i ∈ (univ : Finset I) with (W i + 8) / 9 = v, G ((W i + 8) / 9)
      = (#({i : I | (W i + 8) / 9 = v} : Finset I) : ℤ) * G v := by
    intro v _
    rw [sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2]), sum_const, nsmul_eq_mul]
  rw [sum_congr rfl key]
  have h0 : #({i : I | (W i + 8) / 9 = 0} : Finset I) = 1 := by decide
  have h1 : #({i : I | (W i + 8) / 9 = 1} : Finset I) = 9 := by decide
  have h2 : #({i : I | (W i + 8) / 9 = 2} : Finset I) = 57 := by decide
  have h3 : #({i : I | (W i + 8) / 9 = 3} : Finset I) = 5 := by decide
  simp only [sum_range_succ, sum_range_zero, h0, h1, h2, h3]
  push_cast; ring

lemma six_g (k v : ℕ) (hv : v ≤ 3) :
    6 * ((if v ≤ k then #(E (k - v)) else 0 : ℕ) : ℤ)
      = ((k:ℤ) - v + 1) * ((k:ℤ) - v + 2) * ((k:ℤ) - v + 3) := by
  split_ifs with h
  · have := six_card_E (k - v)
    have h' : ((6 * #(E (k - v)) : ℕ) : ℤ) = (((k - v + 1) * (k - v + 2) * (k - v + 3) : ℕ) : ℤ) := by
      rw [this]
    push_cast [Nat.cast_sub h] at h'
    linarith
  · interval_cases v <;> interval_cases k <;> norm_num at h ⊢

theorem card_S (k : ℕ) : (#(S k) : ℤ) = 12 * (k:ℤ)^3 + 3 * (k:ℤ)^2 - 3 * k + 1 := by
  rw [card_S_eq_card_D, card_D, Nat.cast_sum]
  have hs := sum_W (fun v => ((if v ≤ k then #(E (k - v)) else 0 : ℕ) : ℤ))
  have hg : ∀ i : I, ((g k (W i) : ℕ) : ℤ) = ((if (W i + 8) / 9 ≤ k then #(E (k - (W i + 8) / 9)) else 0 : ℕ) : ℤ) := by
    intro i; rfl
  rw [sum_congr rfl (fun i _ => hg i), hs]
  have e0 := six_g k 0 (by norm_num)
  have e1 := six_g k 1 (by norm_num)
  have e2 := six_g k 2 (by norm_num)
  have e3 := six_g k 3 (by norm_num)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero] at e0 e1 e2 e3
  linarith

end HSW

/-! ## Part 3 -/
open Finset
open scoped Pointwise

namespace HSW

noncomputable section

def v1 : Fin 3 → ℝ := ![1, 0, 0]
def v2 : Fin 3 → ℝ := ![0, 1, 0]
def v3 : Fin 3 → ℝ := ![1, 1, 9]

/-- The polytope `P = conv{±e₁, ±e₂, ±(1,1,9)}`. -/
def P : Set (Fin 3 → ℝ) := convexHull ℝ {v1, -v1, v2, -v2, v3, -v3}

/-- `9 ×` the gauge function of `P`. -/
def gauge9 (x : Fin 3 → ℝ) : ℝ := |9 * x 0 - x 2| + |9 * x 1 - x 2| + |x 2|

lemma abs_combo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : ℝ) :
    |a * u + b * v| ≤ a * |u| + b * |v| := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

lemma convex_gauge (t : ℝ) : Convex ℝ {x : Fin 3 → ℝ | gauge9 x ≤ t} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, gauge9, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  have e1 : 9 * (a * x 0 + b * y 0) - (a * x 2 + b * y 2)
      = a * (9 * x 0 - x 2) + b * (9 * y 0 - y 2) := by ring
  have e2 : 9 * (a * x 1 + b * y 1) - (a * x 2 + b * y 2)
      = a * (9 * x 1 - x 2) + b * (9 * y 1 - y 2) := by ring
  rw [e1, e2]
  have h1 := abs_combo ha hb (9 * x 0 - x 2) (9 * y 0 - y 2)
  have h2 := abs_combo ha hb (9 * x 1 - x 2) (9 * y 1 - y 2)
  have h3 := abs_combo ha hb (x 2) (y 2)
  have h4 := mul_le_mul_of_nonneg_left hx ha
  have h5 := mul_le_mul_of_nonneg_left hy hb
  have h6 : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
  linarith

lemma v_mem {v : Fin 3 → ℝ} (h : v ∈ ({v1, -v1, v2, -v2, v3, -v3} : Set (Fin 3 → ℝ))) : v ∈ P :=
  subset_convexHull ℝ _ h

lemma abs_smul_sign (y : ℝ) (v : Fin 3 → ℝ) : |y| • (if 0 ≤ y then v else -v) = y • v := by
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (not_le.mp h), smul_neg, neg_smul, neg_neg]

lemma sign_mem (y : ℝ) {v : Fin 3 → ℝ} (h1 : v ∈ P) (h2 : -v ∈ P) :
    (if 0 ≤ y then v else -v) ∈ P := by
  split_ifs <;> assumption

lemma zero_mem_P : (0 : Fin 3 → ℝ) ∈ P := by
  have := convex_convexHull ℝ ({v1, -v1, v2, -v2, v3, -v3} : Set (Fin 3 → ℝ))
    (v_mem (v := v1) (by simp)) (v_mem (v := -v1) (by simp)) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  simpa [P] using this

lemma mem_P (x : Fin 3 → ℝ) : x ∈ P ↔ gauge9 x ≤ 9 := by
  constructor
  · intro hx
    refine convexHull_min ?_ (convex_gauge 9) hx
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [gauge9, v1, v2, v3] <;> norm_num
  · intro hx
    set y1 := (9 * x 0 - x 2) / 9
    set y2 := (9 * x 1 - x 2) / 9
    set y3 := x 2 / 9
    have hs : |y1| + |y2| + |y3| ≤ 1 := by
      simp only [y1, y2, y3, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 9)]
      unfold gauge9 at hx
      linarith
    have key : x = ∑ i : Fin 4, (![|y1|, |y2|, |y3|, 1 - (|y1| + |y2| + |y3|)] i) •
        (![if 0 ≤ y1 then v1 else -v1, if 0 ≤ y2 then v2 else -v2,
            if 0 ≤ y3 then v3 else -v3, 0] i) := by
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, smul_zero,
        add_zero]
      rw [abs_smul_sign, abs_smul_sign, abs_smul_sign]
      funext j
      fin_cases j <;> simp [v1, v2, v3, y1, y2, y3] <;> ring
    rw [key]
    apply (convex_convexHull ℝ _).sum_mem
    · intro i _
      fin_cases i <;> simp [abs_nonneg] <;> linarith
    · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
    · intro i _
      fin_cases i
      · exact sign_mem _ (v_mem (by simp)) (v_mem (by simp))
      · exact sign_mem _ (v_mem (by simp)) (v_mem (by simp))
      · exact sign_mem _ (v_mem (by simp)) (v_mem (by simp))
      · exact zero_mem_P

lemma gauge_smul (c : ℝ) (hc : 0 ≤ c) (x : Fin 3 → ℝ) : gauge9 (c • x) = c * gauge9 x := by
  simp only [gauge9, Pi.smul_apply, smul_eq_mul]
  rw [show 9 * (c * x 0) - c * x 2 = c * (9 * x 0 - x 2) by ring,
    show 9 * (c * x 1) - c * x 2 = c * (9 * x 1 - x 2) by ring,
    abs_mul, abs_mul, abs_mul, abs_of_nonneg hc]
  ring

lemma mem_smul_P {l : ℝ} (hl : 0 < l) (x : Fin 3 → ℝ) : x ∈ l • P ↔ gauge9 x ≤ 9 * l := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hl.ne', mem_P, gauge_smul _ (inv_nonneg.mpr hl.le),
    inv_mul_le_iff₀ hl]
  constructor <;> intro h <;> linarith

lemma gauge_eq_zero {x : Fin 3 → ℝ} (h : gauge9 x ≤ 0) : x = 0 := by
  unfold gauge9 at h
  have a1 := abs_nonneg (9 * x 0 - x 2)
  have a2 := abs_nonneg (9 * x 1 - x 2)
  have a3 := abs_nonneg (x 2)
  have h3 : x 2 = 0 := abs_eq_zero.mp (le_antisymm (by linarith) a3)
  have h1 : 9 * x 0 - x 2 = 0 := abs_eq_zero.mp (le_antisymm (by linarith) a1)
  have h2 : 9 * x 1 - x 2 = 0 := abs_eq_zero.mp (le_antisymm (by linarith) a2)
  funext j; fin_cases j <;> simp <;> linarith

lemma mem_natsmul_P (k : ℕ) (x : Fin 3 → ℝ) : x ∈ (k:ℝ) • P ↔ gauge9 x ≤ 9 * k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.cast_zero, Set.zero_smul_set ⟨0, zero_mem_P⟩, Set.mem_zero, mul_zero]
    constructor
    · rintro rfl; simp [gauge9]
    · exact gauge_eq_zero
  · exact mem_smul_P (by exact_mod_cast hk) x

/-- Integer points of a set, as in `#(K ∩ ℤⁿ)`. -/
def latticePoints (K : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℤ) := {z | (fun i => (z i : ℝ)) ∈ K}

lemma gauge_int (z : Fin 3 → ℤ) :
    gauge9 (fun i => (z i : ℝ)) = ((f (z 0, z 1, z 2) : ℤ) : ℝ) := by
  simp [gauge9, f]

/-- **The Ehrhart polynomial of `P`.** For every natural `k`,
`#(kP ∩ ℤ³) = 12k³ + 3k² − 3k + 1`. -/
theorem card_lattice_smul_P (k : ℕ) :
    ((latticePoints ((k:ℝ) • P)).ncard : ℤ) = 12 * (k:ℤ)^3 + 3 * (k:ℤ)^2 - 3 * k + 1 := by
  have hset : latticePoints ((k:ℝ) • P)
      = (fun p : ℤ × ℤ × ℤ => (![p.1, p.2.1, p.2.2] : Fin 3 → ℤ)) '' (S k : Set (ℤ × ℤ × ℤ)) := by
    ext z
    simp only [latticePoints, Set.mem_ofPred_eq, mem_natsmul_P, gauge_int, Set.mem_image, mem_coe,
      mem_S]
    constructor
    · intro h
      refine ⟨(z 0, z 1, z 2), by exact_mod_cast h, ?_⟩
      funext j; fin_cases j <;> rfl
    · rintro ⟨p, hp, rfl⟩
      have : ((f p : ℤ) : ℝ) ≤ 9 * (k:ℝ) := by exact_mod_cast hp
      simpa [P] using this
  have hinj : Function.Injective (fun p : ℤ × ℤ × ℤ => (![p.1, p.2.1, p.2.2] : Fin 3 → ℤ)) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp at h0 h1 h2
    simp [h0, h1, h2]
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, card_S]

end

end HSW

/-! ## Part 4 -/
open Finset
open scoped Pointwise

namespace HSW

noncomputable section

/-- The integer lattice `ℤ³` inside `ℝ³`. -/
def intLattice : Set (Fin 3 → ℝ) := Set.range (fun z : Fin 3 → ℤ => fun i => (z i : ℝ))

/-- Minkowski's successive minima, as in the paper:
`λᵢ(K) = min {λ > 0 : dim (λK ∩ ℤⁿ) ≥ i}`, where the dimension of a set is the dimension of
its linear hull. -/
def succMin (K : Set (Fin 3 → ℝ)) (i : ℕ) : ℝ :=
  sInf {l : ℝ | 0 < l ∧ i ≤ Module.finrank ℝ (Submodule.span ℝ (l • K ∩ intLattice))}

def w3 : Fin 3 → ℝ := ![0, 0, 1]

lemma int_in {l : ℝ} (hl : 0 < l) {x : Fin 3 → ℝ} (hx : x ∈ l • P ∩ intLattice) :
    ∃ z : Fin 3 → ℤ, x = (fun i => (z i : ℝ)) ∧ ((f (z 0, z 1, z 2) : ℤ) : ℝ) ≤ 9 * l := by
  obtain ⟨h1, ⟨z, rfl⟩⟩ := hx
  rw [mem_smul_P hl, gauge_int] at h1
  exact ⟨z, rfl, h1⟩

lemma small1 {l : ℝ} (hl0 : 0 < l) (hl : l < 1) :
    l • P ∩ intLattice ⊆ {x | x 0 = 0 ∧ x 1 = 0} := by
  intro x hx
  obtain ⟨z, rfl, hz⟩ := int_in hl0 hx
  have h9 : f (z 0, z 1, z 2) < 9 := by
    have : ((f (z 0, z 1, z 2) : ℤ) : ℝ) < 9 := by linarith
    exact_mod_cast this
  simp only [f, abs_eq_max_neg] at h9
  have h0 : z 0 = 0 := by omega
  have h1 : z 1 = 0 := by omega
  simp [h0, h1]

lemma small0 {l : ℝ} (hl0 : 0 < l) (hl : l < 1/3) : l • P ∩ intLattice ⊆ {0} := by
  intro x hx
  obtain ⟨z, rfl, hz⟩ := int_in hl0 hx
  have h3 : f (z 0, z 1, z 2) < 3 := by
    have : ((f (z 0, z 1, z 2) : ℤ) : ℝ) < 3 := by linarith
    exact_mod_cast this
  simp only [f, abs_eq_max_neg] at h3
  have h0 : z 0 = 0 := by omega
  have h1 : z 1 = 0 := by omega
  have h2 : z 2 = 0 := by omega
  simp only [Set.mem_singleton_iff]
  funext j; fin_cases j <;> simp [h0, h1, h2]

lemma w3_mem {l : ℝ} (hl : 1/3 ≤ l) : w3 ∈ l • P ∩ intLattice := by
  refine ⟨?_, ⟨![0, 0, 1], ?_⟩⟩
  · rw [mem_smul_P (by linarith)]
    simp [gauge9, w3]; linarith
  · funext j; fin_cases j <;> simp [w3]

lemma v1_mem {l : ℝ} (hl : 1 ≤ l) : v1 ∈ l • P ∩ intLattice := by
  refine ⟨?_, ⟨![1, 0, 0], ?_⟩⟩
  · rw [mem_smul_P (by linarith)]
    simp [gauge9, v1]; linarith
  · funext j; fin_cases j <;> simp [v1]

lemma v2_mem {l : ℝ} (hl : 1 ≤ l) : v2 ∈ l • P ∩ intLattice := by
  refine ⟨?_, ⟨![0, 1, 0], ?_⟩⟩
  · rw [mem_smul_P (by linarith)]
    simp [gauge9, v2]; linarith
  · funext j; fin_cases j <;> simp [v2]

lemma w3_ne : w3 ≠ 0 := by
  intro h; have := congrFun h 2; simp [w3] at this

lemma finrank_le_one {l : ℝ} (hl0 : 0 < l) (hl : l < 1) :
    Module.finrank ℝ (Submodule.span ℝ (l • P ∩ intLattice)) ≤ 1 := by
  have hle : Submodule.span ℝ (l • P ∩ intLattice) ≤ ℝ ∙ w3 := by
    rw [Submodule.span_le]
    intro x hx
    obtain ⟨h0, h1⟩ := small1 hl0 hl hx
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨x 2, ?_⟩
    funext j; fin_cases j <;> simp [w3, h0, h1]
  calc _ ≤ Module.finrank ℝ (ℝ ∙ w3) := Submodule.finrank_mono hle
    _ = 1 := finrank_span_singleton w3_ne

lemma finrank_zero {l : ℝ} (hl0 : 0 < l) (hl : l < 1/3) :
    Module.finrank ℝ (Submodule.span ℝ (l • P ∩ intLattice)) = 0 := by
  have : Submodule.span ℝ (l • P ∩ intLattice) = ⊥ := by
    rw [Submodule.span_eq_bot]
    intro x hx; exact small0 hl0 hl hx
  rw [this, finrank_bot]

lemma one_le_finrank {l : ℝ} (hl : 1/3 ≤ l) :
    1 ≤ Module.finrank ℝ (Submodule.span ℝ (l • P ∩ intLattice)) := by
  have hle : (ℝ ∙ w3) ≤ Submodule.span ℝ (l • P ∩ intLattice) :=
    Submodule.span_mono (Set.singleton_subset_iff.mpr (w3_mem hl))
  calc 1 = Module.finrank ℝ (ℝ ∙ w3) := (finrank_span_singleton w3_ne).symm
    _ ≤ _ := Submodule.finrank_mono hle

lemma finrank_three {l : ℝ} (hl : 1 ≤ l) :
    Module.finrank ℝ (Submodule.span ℝ (l • P ∩ intLattice)) = 3 := by
  have htop : Submodule.span ℝ (l • P ∩ intLattice) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • v1 + x 1 • v2 + x 2 • w3 := by
      funext j; fin_cases j <;> simp [v1, v2, w3]
    rw [hx]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    · exact v1_mem hl
    · exact v2_mem hl
    · exact w3_mem (by linarith)
  rw [htop, finrank_top, Module.finrank_fin_fun]

theorem succMin_one : succMin P 1 = 1/3 := by
  have : {l : ℝ | 0 < l ∧ 1 ≤ Module.finrank ℝ (Submodule.span ℝ (l • P ∩ intLattice))}
      = Set.Ici (1/3) := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨hl0, h⟩
      by_contra hlt
      rw [finrank_zero hl0 (not_le.mp hlt)] at h
      omega
    · intro hl
      exact ⟨by linarith, one_le_finrank hl⟩
  rw [succMin, this, csInf_Ici]

lemma set_two_three (i : ℕ) (hi1 : 2 ≤ i) (hi2 : i ≤ 3) :
    {l : ℝ | 0 < l ∧ i ≤ Module.finrank ℝ (Submodule.span ℝ (l • P ∩ intLattice))}
      = Set.Ici 1 := by
  ext l
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · rintro ⟨hl0, h⟩
    by_contra hlt
    have := finrank_le_one hl0 (not_le.mp hlt)
    omega
  · intro hl
    exact ⟨by linarith, by rw [finrank_three hl]; exact hi2⟩

theorem succMin_two : succMin P 2 = 1 := by
  rw [succMin, set_two_three 2 (by norm_num) (by norm_num), csInf_Ici]

theorem succMin_three : succMin P 3 = 1 := by
  rw [succMin, set_two_three 3 (by norm_num) (by norm_num), csInf_Ici]

end

end HSW

/-! ## Part 5 -/
open Finset Polynomial
open scoped Pointwise

namespace HSW

noncomputable section

/-- `G` lists the coefficients of the Ehrhart polynomial of `P`:
`#(kP ∩ ℤ³) = ∑ Gᵢ kⁱ` for every natural `k`. -/
def IsEhrhartCoeffs (G : Fin 4 → ℝ) : Prop :=
  ∀ k : ℕ, ((latticePoints ((k:ℝ) • P)).ncard : ℝ) = ∑ i : Fin 4, G i * (k:ℝ) ^ (i:ℕ)

/-- The paper's `γᵢ`: `G(s) = ∑ Gᵢ sⁱ = ∏ (1 + s/γᵢ)` over `ℂ`. -/
def IsGamma (G : Fin 4 → ℝ) (γ : Fin 3 → ℂ) : Prop :=
  (∀ i, γ i ≠ 0) ∧ ∀ s : ℂ, ∑ i : Fin 4, (G i : ℂ) * s ^ (i:ℕ) = ∏ i, (1 + s / γ i)

lemma count_real (k : ℕ) :
    ((latticePoints ((k:ℝ) • P)).ncard : ℝ) = 12 * (k:ℝ)^3 + 3 * (k:ℝ)^2 - 3 * k + 1 := by
  have := congrArg (Int.cast : ℤ → ℝ) (card_lattice_smul_P k)
  push_cast at this
  exact this

def G0 : Fin 4 → ℝ := ![1, -3, 3, 12]

lemma isEhrhart_G0 : IsEhrhartCoeffs G0 := by
  intro k
  rw [count_real, Fin.sum_univ_four]
  simp [G0]; ring

lemma coeffs_unique {G : Fin 4 → ℝ} (hG : IsEhrhartCoeffs G) : G = G0 := by
  have h : ∀ k : ℕ, (12 * (k:ℝ)^3 + 3 * (k:ℝ)^2 - 3 * k + 1) = ∑ i : Fin 4, G i * (k:ℝ) ^ (i:ℕ) :=
    fun k => (count_real k).symm.trans (hG k)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Fin.sum_univ_four] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp [G0] <;> linarith

lemma sum_gamma_sq {γ : Fin 3 → ℂ} (hγ : IsGamma G0 γ) : ∑ i, γ i ^ 2 = 9/16 := by
  obtain ⟨hne, h⟩ := hγ
  set u0 := (γ 0)⁻¹
  set u1 := (γ 1)⁻¹
  set u2 := (γ 2)⁻¹
  have hs : ∀ s : ℂ, 1 - 3 * s + 3 * s^2 + 12 * s^3 = (1 + s * u0) * (1 + s * u1) * (1 + s * u2) := by
    intro s
    have := h s
    simp only [Fin.sum_univ_four, Fin.prod_univ_three, G0, div_eq_mul_inv] at this
    simp at this
    rw [← this]; ring
  have E1 := hs 1
  have E2 := hs (-1)
  have E3 := hs 2
  have he1 : u0 + u1 + u2 = -3 := by
    linear_combination (-1 : ℂ) * E1 + (1/3 : ℂ) * E2 + (1/6 : ℂ) * E3
  have he2 : u0 * u1 + u0 * u2 + u1 * u2 = 3 := by
    linear_combination (-1/2 : ℂ) * E1 + (-1/2 : ℂ) * E2
  have he3 : u0 * u1 * u2 = 12 := by
    linear_combination (1/2 : ℂ) * E1 + (1/6 : ℂ) * E2 + (-1/6 : ℂ) * E3
  have i0 : γ 0 * u0 = 1 := mul_inv_cancel₀ (hne 0)
  have i1 : γ 1 * u1 = 1 := mul_inv_cancel₀ (hne 1)
  have i2 : γ 2 * u2 = 1 := mul_inv_cancel₀ (hne 2)
  have g0 : γ 0 = u1 * u2 / 12 := by linear_combination (-γ 0 / 12) * he3 + (u1 * u2 / 12) * i0
  have g1 : γ 1 = u0 * u2 / 12 := by linear_combination (-γ 1 / 12) * he3 + (u0 * u2 / 12) * i1
  have g2 : γ 2 = u0 * u1 / 12 := by linear_combination (-γ 2 / 12) * he3 + (u0 * u1 / 12) * i2
  rw [Fin.sum_univ_three, g0, g1, g2]
  linear_combination (1/144 : ℂ) * ((u0 * u1 + u0 * u2 + u1 * u2 + 3) * he2
    - 2 * (u0 * u1 * u2) * he1 + 6 * he3)

/-- The polynomial `12 s³ + 3 s² − 3 s + 1` has three nonzero complex roots. -/
lemma exists_gamma : ∃ γ : Fin 3 → ℂ, IsGamma G0 γ := by
  set p : ℂ[X] := C 12 * X^3 + C 3 * X^2 - C 3 * X + C 1 with hp
  have hpdeg : p.degree = 3 := by rw [hp]; compute_degree!
  obtain ⟨r1, hr1⟩ := Complex.exists_root (f := p) (by rw [hpdeg]; norm_num)
  have hr1' : 12 * r1^3 + 3 * r1^2 - 3 * r1 + 1 = 0 := by
    simpa [hp, IsRoot] using hr1
  set b : ℂ := 3 + 12 * r1
  set c : ℂ := -3 + b * r1
  set q : ℂ[X] := C 12 * X^2 + C b * X + C c with hq
  have hqdeg : q.degree = 2 := by rw [hq]; compute_degree!
  obtain ⟨r2, hr2⟩ := Complex.exists_root (f := q) (by rw [hqdeg]; norm_num)
  have hr2' : 12 * r2^2 + b * r2 + c = 0 := by
    simpa [hq, IsRoot] using hr2
  set r3 : ℂ := -(b + 12 * r2) / 12
  have hfac : ∀ s : ℂ, 12 * s^3 + 3 * s^2 - 3 * s + 1 = 12 * (s - r1) * (s - r2) * (s - r3) := by
    intro s
    simp only [r3, c, b] at hr2' ⊢
    linear_combination hr1' + (s - r1) * hr2'
  have hprod : 12 * (-r1) * (-r2) * (-r3) = 1 := by
    have := hfac 0; linear_combination -this
  have n1 : r1 ≠ 0 := by rintro h; rw [h] at hprod; simp at hprod
  have n2 : r2 ≠ 0 := by rintro h; rw [h] at hprod; simp at hprod
  have n3 : r3 ≠ 0 := by rintro h; rw [h] at hprod; simp at hprod
  refine ⟨![-r1, -r2, -r3], ?_, ?_⟩
  · intro i; fin_cases i <;> simp [n1, n2, n3]
  · intro s
    have hR : r1 * r2 * r3 = -1/12 := by linear_combination (-1/12 : ℂ) * hprod
    have hP : ∏ i, (1 + s / (![-r1, -r2, -r3] : Fin 3 → ℂ) i)
        = -((s - r1) * (s - r2) * (s - r3)) / (r1 * r2 * r3) := by
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp
      ring
    rw [hP, hR]
    simp only [Fin.sum_univ_four, G0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    push_cast
    norm_num
    linear_combination hfac s
end

end HSW

/-! ## Part 6 -/
open Finset
open scoped Pointwise

namespace HSW

noncomputable section

lemma gauge_neg (x : Fin 3 → ℝ) : gauge9 (-x) = gauge9 x := by
  simp only [gauge9, Pi.neg_apply]
  rw [show 9 * -x 0 - -x 2 = -(9 * x 0 - x 2) by ring, show 9 * -x 1 - -x 2 = -(9 * x 1 - x 2) by ring,
    abs_neg, abs_neg, abs_neg]

/-- `P` is symmetric about the origin. -/
lemma neg_mem_P {x : Fin 3 → ℝ} (hx : x ∈ P) : -x ∈ P := by
  rw [mem_P] at hx ⊢; rwa [gauge_neg]

/-- `P` is full-dimensional: the origin is an interior point. -/
lemma zero_mem_interior_P : (0 : Fin 3 → ℝ) ∈ interior P := by
  have hopen : IsOpen {x : Fin 3 → ℝ | gauge9 x < 9} :=
    isOpen_lt (by unfold gauge9; fun_prop) continuous_const
  have hsub : {x : Fin 3 → ℝ | gauge9 x < 9} ⊆ P := fun x hx => (mem_P x).2 (le_of_lt hx)
  exact interior_maximal hsub hopen (by simp [gauge9])

lemma sum_lambda_sq : ∑ i : Fin 3, (succMin P ((i:ℕ) + 1) / 2) ^ 2 = 19/36 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add]
  rw [succMin_one, show (1:ℕ) + 1 = 2 from rfl, succMin_two, show (2:ℕ) + 1 = 3 from rfl,
    succMin_three]
  norm_num

/-- **Henk–Schürmann–Wills, Problem 5.1, has a negative answer.**
For the 0-symmetric lattice polytope `P = conv{±e₁, ±e₂, ±(1,1,9)}` of dimension 3:
its Ehrhart polynomial is `1 − 3s + 3s² + 12s³`; the `γᵢ` defined by
`G(s) = ∏ (1 + s/γᵢ)` exist and satisfy `∑ γᵢ² = 9/16`; and its successive minima are
`1/3, 1, 1`, so `∑ (λᵢ/2)² = 19/36 < 9/16`. -/
theorem problem_5_1_fails :
    (∀ x, x ∈ P → -x ∈ P) ∧ (0 : Fin 3 → ℝ) ∈ interior P ∧
    (∀ k : ℕ, ((latticePoints ((k:ℝ) • P)).ncard : ℤ) = 12 * (k:ℤ)^3 + 3 * (k:ℤ)^2 - 3 * k + 1) ∧
    (∀ G, IsEhrhartCoeffs G ↔ G = ![1, -3, 3, 12]) ∧
    (∃ γ, IsGamma ![1, -3, 3, 12] γ) ∧
    (∀ γ, IsGamma ![1, -3, 3, 12] γ → ∑ i, γ i ^ 2 = ((9/16 : ℝ) : ℂ)) ∧
    succMin P 1 = 1/3 ∧ succMin P 2 = 1 ∧ succMin P 3 = 1 ∧
    ∑ i : Fin 3, (succMin P ((i:ℕ) + 1) / 2) ^ 2 = 19/36 ∧ (19/36 : ℝ) < 9/16 := by
  refine ⟨fun x hx => neg_mem_P hx, zero_mem_interior_P, card_lattice_smul_P,
    fun G => ⟨coeffs_unique, fun h => h ▸ isEhrhart_G0⟩, exists_gamma, ?_, succMin_one,
    succMin_two, succMin_three, sum_lambda_sq, by norm_num⟩
  intro γ hγ
  rw [sum_gamma_sq hγ]; push_cast; ring

/-- The same, in one line: for this `P` the inequality `∑ γᵢ² ≤ ∑ (λᵢ/2)²` fails. -/
theorem problem_5_1_counterexample :
    ∃ (G : Fin 4 → ℝ) (γ : Fin 3 → ℂ) (r : ℝ), IsEhrhartCoeffs G ∧ IsGamma G γ ∧
      ∑ i, γ i ^ 2 = (r : ℂ) ∧ ∑ i : Fin 3, (succMin P ((i:ℕ) + 1) / 2) ^ 2 < r := by
  obtain ⟨γ, hγ⟩ := exists_gamma
  refine ⟨G0, γ, 9/16, isEhrhart_G0, hγ, ?_, ?_⟩
  · rw [sum_gamma_sq hγ]; push_cast; ring
  · rw [sum_lambda_sq]; norm_num

end

end HSW

#print axioms HSW.problem_5_1_fails
#print axioms HSW.problem_5_1_counterexample
