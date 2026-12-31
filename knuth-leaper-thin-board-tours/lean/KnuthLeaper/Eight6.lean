import KnuthLeaper.Eight5

/-! The 8k board has no closed tour. -/

namespace KL

open Finset Auto

section E8
variable {k : ℕ} {v : Fin (8*k) × Fin (2*k+1)} (p : (leaperGraph k (8*k)).Walk v v)
  (h0 : 0 < k) (hk : 2 ≤ k) (hp : p.IsHamiltonianCycle)

attribute [local instance] Classical.propDecidable
set_option linter.unusedSimpArgs false

lemma piece_swap {S : ℕ → ℕ → Prop} {a b c d : ℕ} (h : Piece p h0 S a b c d) : Piece p h0 S c d a b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h2, h1, fun x y hS hu hv => h3 x y hS hv hu, h5, h4⟩

/-- Columns of class c. -/
def InCls (k c x y : ℕ) : Prop := (x = c ∨ x = c+2*k ∨ x = c+4*k ∨ x = c+6*k) ∧ y ≤ 2*k

include hk hp in
lemma pieces_spec {c : ℕ} (hc : c < 2*k) {e : (ℕ × ℕ) × (ℕ × ℕ)} (he : e ∈ pieces (optc p h0 c)) :
    e.1.1 < 4 ∧ e.2.1 < 4 ∧ e.1.2 < 2 ∧ e.2.2 < 2 ∧
    ∃ S, Piece p h0 S (c + 2*k*e.1.1) (e.1.2*(2*k)) (c + 2*k*e.2.1) (e.2.2*(2*k)) ∧
      ∀ x y, S x y → InCls k c x y := by
  have okE' := okE p h0 hk hp hc
  have okO' := okO p h0 hk hp hc
  have cE : ∀ x y, (V0 k c x y ∨ V2 k c x y) → InCls k c x y := by
    intro x y h; unfold V0 V2 at h; unfold InCls; omega
  have cO : ∀ x y, (V1 k c x y ∨ V3 k c x y) → InCls k c x y := by
    intro x y h; unfold V1 V3 at h; unfold InCls; omega
  have mE : ∀ (P : ℕ → ℕ → Prop), (∀ x y, P x y → (V0 k c x y ∨ V2 k c x y)) →
      ∀ x y, P x y → InCls k c x y := fun P hP x y h => cE x y (hP x y h)
  have mO : ∀ (P : ℕ → ℕ → Prop), (∀ x y, P x y → (V1 k c x y ∨ V3 k c x y)) →
      ∀ x y, P x y → InCls k c x y := fun P hP x y h => cO x y (hP x y h)
  simp only [pieces, optc] at he
  by_cases a : ed p h0 (c+2*k) 1 c 0 <;> by_cases b : ed p h0 (c+2*k) (2*k-1) c (2*k) <;>
  by_cases d : ed p h0 (c+4*k) 1 (c+6*k) 0 <;>
  by_cases f : ed p h0 (c+4*k) (2*k-1) (c+6*k) (2*k) <;>
  simp only [a, b, d, f, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, if_true, if_false, ite_true, ite_false, Bool.false_eq_true, List.cons_append,
    List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at he <;>
  (try (exfalso; tauto)) <;>
  rcases he with rfl | rfl | rfl | rfl <;>
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩ <;>
  dsimp only <;>
  simp only [mul_zero, add_zero, mul_one, zero_mul, one_mul]
  all_goals first
    | exact ⟨V0 k c, P_V0 p h0 hk hp hc a b, mE _ (fun x y h => Or.inl h)⟩
    | exact ⟨V1 k c, P_V1 p h0 hk hp hc, mO _ (fun x y h => Or.inl h)⟩
    | exact ⟨V2 k c, by rw [show c + 2*k*2 = c + 4*k by ring]; exact P_V2 p h0 hk hp hc,
        mE _ (fun x y h => Or.inr h)⟩
    | exact ⟨V3 k c, by rw [show c + 2*k*3 = c + 6*k by ring]; exact P_V3 p h0 hk hp hc d f,
        mO _ (fun x y h => Or.inr h)⟩
    | exact ⟨HqE k c, by rw [show c + 2*k*2 = c + 4*k by ring]; exact P_HqE p h0 hk hp hc a b,
        mE _ (fun x y (h : HqE k c x y) => h.1)⟩
    | exact ⟨H0E k c, by rw [show c + 2*k*2 = c + 4*k by ring]; exact P_H0E p h0 hk hp hc a b,
        mE _ (fun x y (h : H0E k c x y) => h.1)⟩
    | exact ⟨HqO k c, by rw [show c + 2*k*3 = c + 6*k by ring]; exact P_HqO p h0 hk hp hc d f,
        mO _ (fun x y (h : HqO k c x y) => h.1)⟩
    | exact ⟨H0O k c, by rw [show c + 2*k*3 = c + 6*k by ring]; exact P_H0O p h0 hk hp hc d f,
        mO _ (fun x y (h : H0O k c x y) => h.1)⟩

include hk hp in
/-- No short cycle between class `c` and class `c'` (the next one, or across the seam). -/
lemma no_cyc {c c' sh : ℕ} (hc : c < 2*k) (hc' : c' < 2*k) (hne : c ≠ c')
    (hcol : ∀ t, t < 4 → c + 2*k*t + 1 = c' + 2*k*(t + sh)) :
    cyc (optc p h0 c) (optc p h0 c') (bitc p h0 c) sh = false := by
  by_contra hcon
  rw [Bool.not_eq_false] at hcon
  simp only [cyc, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcon
  obtain ⟨e, he, ⟨hb1, hb2⟩, f, hf, hm⟩ := hcon
  obtain ⟨t1, t2, r1, r2, S1, P1, hS1⟩ := pieces_spec p h0 hk hp hc he
  obtain ⟨u1, u2, s1, s2, S2, P2, hS2⟩ := pieces_spec p h0 hk hp hc' hf
  simp only [bitc, decide_eq_true_eq] at hb1 hb2
  -- the A-edge from an end of e lands on the matching end of f
  have land : ∀ (a : ℕ × ℕ), a.1 < 4 → a.2 < 2 →
      c' + 2*k*(Auto.flip sh a).1 = c + 2*k*a.1 + 1 ∧ (Auto.flip sh a).2 * (2*k) = (1 - a.2) * (2*k) := by
    intro a ha1 ha2
    simp only [Auto.flip]; exact ⟨(hcol a.1 ha1).symm, by trivial⟩
  have hdis : ∀ x y, S1 x y → ¬ S2 x y := by
    intro x y h1 h2
    have := hS1 x y h1; have := hS2 x y h2
    unfold InCls at *; omega
  have hgood : ∀ x y, (S1 x y ∨ S2 x y) → Good p h0 (fun x y => S1 x y ∨ S2 x y) x y := by
    rcases hm with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
    · obtain ⟨l1, l1'⟩ := land e.1 t1 r1
      obtain ⟨l2, l2'⟩ := land e.2 t2 r2
      rw [hf1, hf2, l1, l1', l2, l2'] at P2
      exact glue p h0 P1 P2 hdis hb1.2 hb2.2
    · obtain ⟨l1, l1'⟩ := land e.1 t1 r1
      obtain ⟨l2, l2'⟩ := land e.2 t2 r2
      rw [hf1, hf2, l1, l1', l2, l2'] at P2
      exact glue p h0 P1 (piece_swap p h0 P2) hdis hb1.2 hb2.2
  -- a cell outside both classes
  obtain ⟨w, hw3, hwc, hwc'⟩ : ∃ w, w < 3 ∧ w ≠ c ∧ w ≠ c' := by
    by_cases h1 : 0 ≠ c ∧ 0 ≠ c'
    · exact ⟨0, by omega, h1.1, h1.2⟩
    by_cases h2 : 1 ≠ c ∧ 1 ≠ c'
    · exact ⟨1, by omega, h2.1, h2.2⟩
    exact ⟨2, by omega, by omega, by omega⟩
  obtain ⟨hu1, -, -, -, -⟩ := P1
  apply closed_false p h0 hp (fun x y => S1 x y ∨ S2 x y)
    (by intro x y h; rcases h with h | h
        · have := hS1 x y h; unfold InCls at this; omega
        · have := hS2 x y h; unfold InCls at this; omega)
    hgood (Or.inl hu1) (xw := w) (yw := 0) (by omega) (by omega)
  rintro (h | h)
  · have := hS1 w 0 h; unfold InCls at this; omega
  · have := hS2 w 0 h; unfold InCls at this; omega

end E8

/-- **No closed tour of length 8k.** -/
theorem no_tour_eight {k : ℕ} (hk : 2 ≤ k) : ¬ HasTour k (8*k) := by
  classical
  rintro ⟨v, p, hp⟩
  have h0 : 0 < k := by omega
  apply no_config (2*k) (by omega) (by omega) (optc p h0) (fun c _ => optc_ok p h0 hk hp ‹_›)
    (bitc p h0)
  · intro t r ht hr
    have h := A_sum p h0 hk hp (c := 0) (by omega) ht hr
    rw [← h, iv_dec, iv_dec]
    have e2 : bitc p h0 0 t r = decide (0 + 2*k*t + 1 < 8*k ∧
        ed p h0 (0 + 2*k*t) (r*(2*k)) (0 + 2*k*t + 1) ((1-r)*(2*k))) := rfl
    rw [e2]
    congr 2
    interval_cases t
    · simp
    all_goals
      interval_cases r <;>
      simp only [bitc, Nat.reduceSub, Nat.sub_self, mul_zero, mul_one, zero_add, add_zero, zero_mul,
        one_mul, one_ne_zero, OfNat.ofNat_ne_zero, ite_false] <;>
      apply decide_eq_decide.mpr <;> rw [ed_comm p h0] <;>
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by omega, ?_⟩ <;>
      convert h2 using 1 <;> omega
  · intro c hc1 hc t r ht hr
    have h := A_sum p h0 hk hp (c := c) hc ht hr
    rw [← h, iv_dec, iv_dec]
    have e2 : bitc p h0 c t r = decide (c + 2*k*t + 1 < 8*k ∧
        ed p h0 (c + 2*k*t) (r*(2*k)) (c + 2*k*t + 1) ((1-r)*(2*k))) := rfl
    rw [e2]
    congr 2
    interval_cases t <;> interval_cases r <;>
      simp only [bitc, Nat.reduceSub, Nat.sub_self, mul_zero, mul_one, zero_add, add_zero, zero_mul,
        one_mul] <;>
      apply decide_eq_decide.mpr <;> rw [ed_comm p h0] <;>
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by omega, ?_⟩ <;>
      convert h2 using 1 <;> omega
  · intro r
    simp only [bitc, decide_eq_false_iff_not, not_and]
    intro h; omega
  · intro c hc
    exact no_cyc p h0 hk hp (sh := 0) (by omega) (by omega) (by omega) (fun t _ => by ring)
  · exact no_cyc p h0 hk hp (sh := 1) (by omega) (by omega) (by omega) (fun t _ => by
      rw [Nat.mul_add, Nat.mul_one]; omega)

end KL
