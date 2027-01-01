import CB.Core
import CB.Arith

namespace CB

/-- The core theorem, with vectors measured from vertex 7:
`e1 = P5 - P7`, `e2 = P6 - P7`, `p = P3 - P7`, `o = P0 - P7`, `y1 = P1 - P7`, `y2 = P2 - P7`,
`y4 = P4 - P7`. Hypotheses: the nine distances, five face planarities, and three strict side
conditions (P0, P3 on the same side of face 4576; P0, P6 of face 1375; P0, P5 of face 2376). -/
theorem core (e1 e2 p o y1 y2 y4 : V)
    (h57 : dot e1 e1 = 1) (h67 : dot e2 e2 = 1) (h56 : dot (e1 - e2) (e1 - e2) = 2)
    (h37 : dot p p = 1) (h05 : dot (o - e1) (o - e1) = 2) (h06 : dot (o - e2) (o - e2) = 2)
    (h03 : dot (o - p) (o - p) = 2) (h01 : dot (o - y1) (o - y1) = 1)
    (h02 : dot (o - y2) (o - y2) = 1)
    (f1375 : det3 e1 p y1 = 0) (f2376 : det3 e2 p y2 = 0) (f4576 : det3 e1 e2 y4 = 0)
    (f0154 : det3 (y1 - o) (e1 - o) (y4 - o) = 0) (f0264 : det3 (y2 - o) (e2 - o) (y4 - o) = 0)
    (c4576 : 0 < det3 e1 e2 o * det3 e1 e2 p) (c1375 : 0 < det3 e1 p o * det3 e1 p e2)
    (c2376 : 0 < det3 e2 p o * det3 e2 p e1) :
    dot e1 e2 = 0 ∧ dot e1 p = 0 ∧ dot e2 p = 0 ∧
    o = comb e1 e2 p 1 1 1 ∧ y1 = comb e1 e2 p 1 0 1 ∧ y2 = comb e1 e2 p 0 1 1 ∧
    y4 = comb e1 e2 p 1 1 0 := by
  rw [dot_sub_sub] at h56 h05 h06 h03
  set s := dot o e1 with hs
  set a := dot p e1 with ha
  set b := dot p e2 with hb
  have h12 : dot e1 e2 = 0 := by linarith
  have h21 : dot e2 e1 = 0 := by rw [dot_comm]; exact h12
  have hoo : dot o o = 1 + 2 * s := by linarith
  have ho2 : dot o e2 = s := by linarith
  have hop : dot o p = s := by linarith
  have he1o : dot e1 o = s := by rw [dot_comm]
  have he2o : dot e2 o = s := by rw [dot_comm]; exact ho2
  have hpo : dot p o = s := by rw [dot_comm]; exact hop
  have he1p : dot e1 p = a := by rw [dot_comm]
  have he2p : dot e2 p = b := by rw [dot_comm]
  -- Gram identities
  have G1 : det3 e1 e2 o * det3 e1 e2 p = s * (1 - a - b) := by
    rw [cb]; simp only [h57, h67, h37, hoo, h12, h21, ← hs, ho2, hop, he1o, he2o, hpo, he1p, he2p]; ring
  have Gc : det3 e1 e2 p * det3 e1 e2 p = 1 - a ^ 2 - b ^ 2 := by
    rw [cb]; simp only [h57, h67, h37, h12, h21, he1p, he2p, ← ha, ← hb]; ring
  have Gt : det3 e1 e2 o * det3 e1 e2 o = 1 + 2 * s - 2 * s ^ 2 := by
    rw [cb]; simp only [h57, h67, hoo, h12, h21, ← hs, ho2, he1o, he2o]; ring
  have K1 : det3 e1 p o * det3 e1 p e2 = s * (1 - b - a ^ 2 + a * b) := by
    rw [cb]; simp only [h57, h67, h37, h12, h21, ← hs, ho2, hop, he1o, he2o, hpo, he1p, he2p, ← ha,
      ← hb]; ring
  have K2 : det3 e2 p o * det3 e2 p e1 = s * (1 - a - b ^ 2 + a * b) := by
    rw [cb]; simp only [h57, h67, h37, h12, h21, ← hs, ho2, hop, he1o, he2o, hpo, he1p, he2p, ← ha,
      ← hb]; ring
  have L1 : det3 e1 p o * det3 e1 p o = 1 + 2 * s - 2 * s ^ 2 - a ^ 2 - 2 * a ^ 2 * s + 2 * a * s ^ 2 := by
    rw [cb]; simp only [h57, h37, hoo, ← hs, hop, he1o, hpo, he1p, ← ha]; ring
  have L2 : det3 e2 p o * det3 e2 p o = 1 + 2 * s - 2 * s ^ 2 - b ^ 2 - 2 * b ^ 2 * s + 2 * b * s ^ 2 := by
    rw [cb]; simp only [h67, h37, hoo, ho2, hop, he2o, hpo, he2p, ← hb]; ring
  -- Step 1: s > 0
  have hcne : det3 e1 e2 p ≠ 0 := by intro h; rw [h, mul_zero] at c4576; exact lt_irrefl _ c4576
  have hc2 : 0 < 1 - a ^ 2 - b ^ 2 := by rw [← Gc]; exact mul_self_pos.mpr hcne
  have hs0 : 0 < s := step1 s a b (G1 ▸ c4576) (K1 ▸ c1375) (K2 ▸ c2376) hc2
  -- Step 2: s ≥ 1 + a, s ≥ 1 + b
  have ha1 : a < 1 := lt1 a b hc2
  have hb1 : b < 1 := lt1 b a (by linarith)
  have S1 : 1 + a ≤ s := by
    have e : det3 e1 p o = det3 e1 p (o - y1) := by rw [det_sub_right, f1375, sub_zero]
    have hle := det_sq_le e1 p (o - y1)
    rw [← e, h57, h37, h01, he1p, sq, L1] at hle
    exact step2 s a hs0 ha1 hle
  have S2 : 1 + b ≤ s := by
    have e : det3 e2 p o = det3 e2 p (o - y2) := by rw [det_sub_right, f2376, sub_zero]
    have hle := det_sq_le e2 p (o - y2)
    rw [← e, h67, h37, h02, he2p, sq, L2] at hle
    exact step2 s b hs0 hb1 hle
  -- Step 3: s = 1, a = b = 0
  have E : (s * (1 - a - b)) ^ 2 = (1 - a ^ 2 - b ^ 2) * (1 + 2 * s - 2 * s ^ 2) := by
    rw [← G1, ← Gc, ← Gt]; ring
  have hT : 0 ≤ 1 + 2 * s - 2 * s ^ 2 := by rw [← Gt]; exact mul_self_nonneg _
  obtain ⟨hs1, ha0, hb0⟩ := step3 s a b S1 S2 E hT
  -- Step 4: the frame and the vertices
  have h1p : dot e1 p = 0 := by rw [he1p, ha0]
  have h2p : dot e2 p = 0 := by rw [he2p, hb0]
  have X := expand h57 h67 h37 h12 h1p h2p
  have hc : det3 e1 e2 p * det3 e1 e2 p = 1 := by rw [Gc, ha0, hb0]; ring
  have hc0 : det3 e1 e2 p ≠ 0 := by intro h; rw [h] at hc; simp at hc
  have hoc : o = comb e1 e2 p 1 1 1 := by
    rw [X o, ← hs, ho2, hop, hs1]
  have DC := dot_comb h57 h67 h37 h12 h1p h2p
  have cancel : ∀ x : ℝ, x * det3 e1 e2 p = 0 → x = 0 := fun x h =>
    (mul_eq_zero.mp h).resolve_right hc0
  -- vertex 1
  have hy1 : y1 = comb e1 e2 p 1 0 1 := by
    rw [X y1] at f1375 h01 ⊢
    have hη : dot y1 e2 = 0 := by
      have := cancel (-(dot y1 e2)) (by revert f1375; simp only [det3, comb, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; intro f; linear_combination f)
      linarith
    rw [hoc, comb_sub, DC, hη] at h01
    obtain ⟨h1, h2⟩ := sq_ones (dot y1 e1) (dot y1 p) (by linear_combination h01)
    rw [h1, hη, h2]
  have hy2 : y2 = comb e1 e2 p 0 1 1 := by
    rw [X y2] at f2376 h02 ⊢
    have hξ : dot y2 e1 = 0 :=
      cancel _ (by revert f2376; simp only [det3, comb, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; intro f; linear_combination f)
    rw [hoc, comb_sub, DC, hξ] at h02
    obtain ⟨h1, h2⟩ := sq_ones (dot y2 e2) (dot y2 p) (by linear_combination h02)
    rw [hξ, h1, h2]
  have hy4 : y4 = comb e1 e2 p 1 1 0 := by
    rw [X y4] at f4576 f0154 f0264 ⊢
    have hζ : dot y4 p = 0 :=
      cancel _ (by revert f4576; simp only [det3, comb, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; intro f; linear_combination f)
    rw [hy1, hoc] at f0154
    rw [hy2, hoc] at f0264
    have hξ : dot y4 e1 = 1 := by
      have := cancel (dot y4 e1 - 1) (by revert f0154; simp only [det3, comb, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; intro f; rw [hζ] at f; linear_combination f)
      linarith
    have hη : dot y4 e2 = 1 := by
      have := cancel (dot y4 e2 - 1) (by revert f0264; simp only [det3, comb, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; intro f; rw [hζ] at f; linear_combination -f)
      linarith
    rw [hξ, hη, hζ]
  exact ⟨h12, h1p, h2p, hoc, hy1, hy2, hy4⟩

end CB
