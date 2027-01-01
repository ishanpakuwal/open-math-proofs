import Mathlib

/-!
Borwein–Burachik–Yao (arXiv 1211.4953), open question (i):
does the closed epigraph condition imply the Bertsekas constraint qualification?
Answer: no. Counterexample on ℝ² = ℝ × ℝ with the standard pairing.
-/

open Set Pointwise

noncomputable section

namespace CEC

/-- standard inner product on ℝ × ℝ -/
def pair (u y : ℝ × ℝ) : ℝ := u.1 * y.1 + u.2 * y.2

lemma pair_comm (u y : ℝ × ℝ) : pair u y = pair y u := by
  unfold pair; ring

/-- Fenchel conjugate of an extended-real function on ℝ × ℝ -/
def conj (f : ℝ × ℝ → EReal) (u : ℝ × ℝ) : EReal :=
  ⨆ y, ((pair u y : ℝ) : EReal) - f y

/-- epigraph -/
def epi (g : ℝ × ℝ → EReal) : Set ((ℝ × ℝ) × ℝ) := {p | g p.1 ≤ (p.2 : EReal)}

/-- ε-subdifferential -/
def subdiff (ε : ℝ) (f : ℝ × ℝ → EReal) (x : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {u | ∀ y, f x + ((pair u (y - x) - ε : ℝ) : EReal) ≤ f y}

/-! ### EReal helper lemmas -/

lemma sub_swap (x : ℝ) (z w : EReal) (h : (x : EReal) - w ≤ z) : (x : EReal) - z ≤ w := by
  induction w using EReal.rec with
  | bot =>
    have : z = ⊤ := by simpa using h
    subst this; simp
  | top => simp
  | coe c =>
    induction z using EReal.rec with
    | bot =>
      exfalso
      rw [← EReal.coe_sub] at h
      exact absurd (le_bot_iff.1 h) (EReal.coe_ne_bot _)
    | top => simp
    | coe d =>
      rw [← EReal.coe_sub] at h ⊢
      exact_mod_cast (by have := (EReal.coe_le_coe_iff).1 h; linarith : x - d ≤ c)

lemma conj_conj_le (g : ℝ × ℝ → EReal) (u : ℝ × ℝ) : conj (conj g) u ≤ g u := by
  unfold conj
  refine iSup_le fun y => sub_swap _ _ _ ?_
  rw [pair_comm]
  exact le_iSup (fun v => ((pair y v : ℝ) : EReal) - g v) u

/-- lower bound for a conjugate from one test point -/
lemma conj_lb {f : ℝ × ℝ → EReal} {u y : ℝ × ℝ} {c r : ℝ}
    (hf : f y ≤ (c : EReal)) (hr : conj f u ≤ (r : EReal)) : pair u y - c ≤ r := by
  have h1 : ((pair u y : ℝ) : EReal) - f y ≤ conj f u :=
    le_iSup (fun v => ((pair u v : ℝ) : EReal) - f v) y
  have h2 : ((pair u y - c : ℝ) : EReal) ≤ ((pair u y : ℝ) : EReal) - f y := by
    rw [EReal.coe_sub]; exact EReal.sub_le_sub le_rfl hf
  exact_mod_cast h2.trans (h1.trans hr)

/-- upper bound for a conjugate -/
lemma conj_le {g : ℝ × ℝ → EReal} {y : ℝ × ℝ} {c : ℝ}
    (h : ∀ u, ((pair y u : ℝ) : EReal) - g u ≤ (c : EReal)) : conj g y ≤ (c : EReal) :=
  iSup_le h

/-! ### closed convex epigraphs of conjugates -/

lemma epi_conj (g : ℝ × ℝ → EReal) :
    epi (conj g) = ⋂ y, {p : (ℝ × ℝ) × ℝ | ((pair p.1 y : ℝ) : EReal) - g y ≤ (p.2 : EReal)} := by
  ext p; simp [epi, conj, iSup_le_iff]

lemma piece_closed_convex (y : ℝ × ℝ) (w : EReal) :
    IsClosed {p : (ℝ × ℝ) × ℝ | ((pair p.1 y : ℝ) : EReal) - w ≤ (p.2 : EReal)} ∧
    Convex ℝ {p : (ℝ × ℝ) × ℝ | ((pair p.1 y : ℝ) : EReal) - w ≤ (p.2 : EReal)} := by
  induction w using EReal.rec with
  | bot =>
    have : {p : (ℝ × ℝ) × ℝ | ((pair p.1 y : ℝ) : EReal) - ⊥ ≤ (p.2 : EReal)} = ∅ := by
      ext p; simp
    rw [this]; exact ⟨isClosed_empty, convex_empty⟩
  | top =>
    have : {p : (ℝ × ℝ) × ℝ | ((pair p.1 y : ℝ) : EReal) - ⊤ ≤ (p.2 : EReal)} = univ := by
      ext p; simp
    rw [this]; exact ⟨isClosed_univ, convex_univ⟩
  | coe c =>
    have : {p : (ℝ × ℝ) × ℝ | ((pair p.1 y : ℝ) : EReal) - (c : EReal) ≤ (p.2 : EReal)} =
        {p | p.1.1 * y.1 + p.1.2 * y.2 - c ≤ p.2} := by
      ext p; simp only [mem_ofPred_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff, pair]
    rw [this]
    constructor
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · intro p hp q hq s t hs ht hst
      simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_add] at hp hq ⊢
      have hc : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left hp hs, mul_le_mul_of_nonneg_left hq ht]

lemma epi_conj_closed (g : ℝ × ℝ → EReal) : IsClosed (epi (conj g)) := by
  rw [epi_conj]; exact isClosed_iInter fun y => (piece_closed_convex y (g y)).1

lemma epi_conj_convex (g : ℝ × ℝ → EReal) : Convex ℝ (epi (conj g)) := by
  rw [epi_conj]; exact convex_iInter fun y => (piece_closed_convex y (g y)).2

/-! ### the two functions -/

/-- Φ(a,b) = 2b + max(e^{-a}, |b|) for b ≥ -1, +∞ otherwise -/
def Φ (u : ℝ × ℝ) : EReal :=
  if -1 ≤ u.2 then ((2 * u.2 + max (Real.exp (-u.1)) |u.2| : ℝ) : EReal) else ⊤

/-- Ψ(a,b) = b for b ≥ -1, +∞ otherwise -/
def Ψ (u : ℝ × ℝ) : EReal := if -1 ≤ u.2 then ((u.2 : ℝ) : EReal) else ⊤

def f1 : ℝ × ℝ → EReal := conj Φ
def f2 : ℝ × ℝ → EReal := conj Ψ

/-- generic upper bound for conj of a function given by a real formula on b ≥ -1 -/
lemma conj_ite_le {h : ℝ × ℝ → ℝ} {y : ℝ × ℝ} {c : ℝ}
    (H : ∀ u : ℝ × ℝ, -1 ≤ u.2 → pair y u - h u ≤ c) :
    conj (fun u => if -1 ≤ u.2 then ((h u : ℝ) : EReal) else ⊤) y ≤ (c : EReal) := by
  refine conj_le fun u => ?_
  by_cases hu : -1 ≤ u.2
  · simp only [hu, ite_true, ← EReal.coe_sub]; exact_mod_cast H u hu
  · simp [hu]

lemma Φ_ge (u : ℝ × ℝ) (hu : -1 ≤ u.2) : u.2 ≤ 2 * u.2 + max (Real.exp (-u.1)) |u.2| := by
  have := le_max_right (Real.exp (-u.1)) |u.2|
  have := neg_abs_le u.2
  linarith

lemma f1_01 : f1 (0, 1) ≤ ((0 : ℝ) : EReal) := by
  unfold f1 Φ
  refine conj_ite_le fun u hu => ?_
  simp only [pair]
  have := le_max_right (Real.exp (-u.1)) |u.2|
  have := neg_le_abs u.2
  linarith

lemma f2_01 : f2 (0, 1) ≤ ((0 : ℝ) : EReal) := by
  unfold f2 Ψ
  refine conj_ite_le (h := fun u => u.2) fun u hu => ?_
  simp [pair]

lemma f1_neg (s : ℝ) (hs : 0 ≤ s) : f1 (0, -s) ≤ ((s + 1 : ℝ) : EReal) := by
  unfold f1 Φ
  refine conj_ite_le fun u hu => ?_
  simp only [pair]
  have h1 := Φ_ge u hu
  nlinarith

lemma f2_neg (s : ℝ) (hs : 0 ≤ s) : f2 (0, -s) ≤ ((s + 1 : ℝ) : EReal) := by
  unfold f2 Ψ
  refine conj_ite_le (h := fun u => u.2) fun u hu => ?_
  simp only [pair]
  nlinarith

lemma f1_tan (a : ℝ) :
    f1 (-Real.exp (-a), 2) ≤ ((-(Real.exp (-a) * (1 + a)) : ℝ) : EReal) := by
  unfold f1 Φ
  refine conj_ite_le fun u hu => ?_
  simp only [pair]
  have h1 := le_max_left (Real.exp (-u.1)) |u.2|
  have h2 : Real.exp (-a) * (1 + (a - u.1)) ≤ Real.exp (-u.1) := by
    have := Real.add_one_le_exp (a - u.1)
    have e : Real.exp (-u.1) = Real.exp (-a) * Real.exp (a - u.1) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  nlinarith

/-- f1(0) = 1 and f2(0) = 1 -/
lemma f1_zero : f1 0 = 1 := by
  apply le_antisymm
  · unfold f1 Φ
    have := conj_ite_le (y := 0) (c := 1)
      (h := fun u => 2 * u.2 + max (Real.exp (-u.1)) |u.2|) (fun u hu => by
        simp only [pair, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_mul, add_zero]
        have := Φ_ge u hu; linarith)
    simpa using this
  · have : ((pair 0 (0, -1) : ℝ) : EReal) - Φ (0, -1) ≤ f1 0 :=
      le_iSup (fun v => ((pair 0 v : ℝ) : EReal) - Φ v) (0, -1)
    have hΦ : Φ (0, -1) = ((-1 : ℝ) : EReal) := by
      simp only [Φ]; norm_num
    rw [hΦ] at this
    simpa [pair, ← EReal.coe_sub] using this

lemma f2_zero : f2 0 = 1 := by
  apply le_antisymm
  · unfold f2 Ψ
    have := conj_ite_le (y := 0) (c := 1) (h := fun u => u.2) (fun u hu => by
        simp only [pair, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_mul, add_zero]; linarith)
    simpa using this
  · have : ((pair 0 (0, -1) : ℝ) : EReal) - Ψ (0, -1) ≤ f2 0 :=
      le_iSup (fun v => ((pair 0 v : ℝ) : EReal) - Ψ v) (0, -1)
    have hΨ : Ψ (0, -1) = ((-1 : ℝ) : EReal) := by simp [Ψ]
    rw [hΨ] at this
    simpa [pair, ← EReal.coe_sub] using this

/-- f1, f2 never take the value -∞ -/
lemma f1_ne_bot (y : ℝ × ℝ) : f1 y ≠ ⊥ := by
  intro h
  have : ((pair y (0, -1) : ℝ) : EReal) - Φ (0, -1) ≤ f1 y :=
    le_iSup (fun v => ((pair y v : ℝ) : EReal) - Φ v) (0, -1)
  have hΦ : Φ (0, -1) = ((-1 : ℝ) : EReal) := by simp only [Φ]; norm_num
  rw [hΦ, h, ← EReal.coe_sub] at this
  exact absurd (le_bot_iff.1 this) (EReal.coe_ne_bot _)

lemma f2_ne_bot (y : ℝ × ℝ) : f2 y ≠ ⊥ := by
  intro h
  have : ((pair y (0, -1) : ℝ) : EReal) - Ψ (0, -1) ≤ f2 y :=
    le_iSup (fun v => ((pair y v : ℝ) : EReal) - Ψ v) (0, -1)
  have hΨ : Ψ (0, -1) = ((-1 : ℝ) : EReal) := by simp [Ψ]
  rw [hΨ, h, ← EReal.coe_sub] at this
  exact absurd (le_bot_iff.1 this) (EReal.coe_ne_bot _)

/-! ### the closed epigraph condition holds -/

/-- a point of epi f_i* has b ≥ -1 and r ≥ b -/
lemma epi_bound {f : ℝ × ℝ → EReal} (h01 : f (0, 1) ≤ ((0 : ℝ) : EReal))
    (hneg : ∀ s : ℝ, 0 ≤ s → f (0, -s) ≤ ((s + 1 : ℝ) : EReal))
    {p : (ℝ × ℝ) × ℝ} (hp : p ∈ epi (conj f)) : -1 ≤ p.1.2 ∧ p.1.2 ≤ p.2 := by
  have hp' : conj f p.1 ≤ (p.2 : EReal) := hp
  refine ⟨?_, ?_⟩
  · by_contra hb
    push Not at hb
    set s := (|p.2| + 2) / (-p.1.2 - 1) with hs
    have hpos : 0 < -p.1.2 - 1 := by linarith
    have hs0 : 0 ≤ s := div_nonneg (by positivity) hpos.le
    have := conj_lb (hneg s hs0) hp'
    simp only [pair] at this
    have key : s * (-p.1.2 - 1) = |p.2| + 2 := by rw [hs]; field_simp
    have := le_abs_self p.2
    nlinarith
  · have := conj_lb h01 hp'
    simp only [pair] at this
    linarith

theorem cec_set :
    epi (conj f1) + epi (conj f2) = {p : (ℝ × ℝ) × ℝ | -2 ≤ p.1.2 ∧ p.1.2 ≤ p.2} := by
  ext p
  constructor
  · rintro ⟨q1, hq1, q2, hq2, rfl⟩
    have h1 := epi_bound f1_01 f1_neg hq1
    have h2 := epi_bound f2_01 f2_neg hq2
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add]
    constructor <;> linarith
  · rintro ⟨hw, hr⟩
    refine ⟨((0, -1), -1), ?_, ((p.1.1, p.1.2 + 1), p.2 + 1), ?_, ?_⟩
    · show conj f1 (0, -1) ≤ ((-1 : ℝ) : EReal)
      refine (conj_conj_le Φ (0, -1)).trans ?_
      simp only [Φ]; norm_num
    · show conj f2 (p.1.1, p.1.2 + 1) ≤ ((p.2 + 1 : ℝ) : EReal)
      refine (conj_conj_le Ψ _).trans ?_
      have : -1 ≤ p.1.2 + 1 := by linarith
      simp only [Ψ, this, ite_true]
      exact_mod_cast (by linarith : p.1.2 + 1 ≤ p.2 + 1)
    · ext <;> simp

/-- Closed epigraph condition: epi f1* + epi f2* is closed. -/
theorem closed_epigraph_condition : IsClosed (epi (conj f1) + epi (conj f2)) := by
  rw [cec_set]
  exact (isClosed_le (f := fun p : (ℝ × ℝ) × ℝ => (-2 : ℝ)) (g := fun p => p.1.2)
    continuous_const (by fun_prop)).inter
    (isClosed_le (f := fun p : (ℝ × ℝ) × ℝ => p.1.2) (g := fun p => p.2) (by fun_prop)
      (by fun_prop))

/-! ### the Bertsekas condition fails at x = 0, ε = 1 -/

lemma subdiff_one {f : ℝ × ℝ → EReal} (h0 : f 0 = 1) (u : ℝ × ℝ) :
    u ∈ subdiff 1 f 0 ↔ ∀ y, ((pair u y : ℝ) : EReal) ≤ f y := by
  simp only [subdiff, h0, sub_zero]
  constructor <;> intro h y <;> have := h y
  · have e : (1 : EReal) + ((pair u y - 1 : ℝ) : EReal) = ((pair u y : ℝ) : EReal) := by
      rw [← EReal.coe_one, ← EReal.coe_add]; congr 1; ring
    rwa [e] at this
  · have e : (1 : EReal) + ((pair u y - 1 : ℝ) : EReal) = ((pair u y : ℝ) : EReal) := by
      rw [← EReal.coe_one, ← EReal.coe_add]; congr 1; ring
    rwa [e]

lemma mem_of_le {g : ℝ × ℝ → EReal} {u : ℝ × ℝ} (hu : g u ≤ ((0 : ℝ) : EReal))
    (y : ℝ × ℝ) : ((pair u y : ℝ) : EReal) ≤ conj g y := by
  have h : ((pair y u : ℝ) : EReal) - g u ≤ conj g y :=
    le_iSup (fun v => ((pair y v : ℝ) : EReal) - g v) u
  refine le_trans ?_ h
  rw [pair_comm]
  calc ((pair y u : ℝ) : EReal) = ((pair y u : ℝ) : EReal) - ((0 : ℝ) : EReal) := by simp
    _ ≤ _ := EReal.sub_le_sub le_rfl hu

lemma zero_not_mem : (0 : ℝ × ℝ) ∉ subdiff 1 f1 0 + subdiff 1 f2 0 := by
  rintro ⟨u1, h1, u2, h2, hsum⟩
  rw [subdiff_one f1_zero] at h1
  rw [subdiff_one f2_zero] at h2
  have hu2 : u2 = -u1 := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hsum
  subst hu2
  -- from f2: -b ≤ 0
  have hb : 0 ≤ u1.2 := by
    have := (h2 (0, 1)).trans f2_01
    simp only [pair, Prod.fst_neg, Prod.snd_neg] at this
    have := EReal.coe_le_coe_iff.1 this
    linarith
  rcases hb.lt_or_eq with hb | hb
  · have := (h1 (0, 1)).trans f1_01
    simp only [pair] at this
    have := EReal.coe_le_coe_iff.1 this
    linarith
  · have := (h1 (-Real.exp (-u1.1), 2)).trans (f1_tan u1.1)
    simp only [pair, ← hb] at this
    have := EReal.coe_le_coe_iff.1 this
    have := Real.exp_pos (-u1.1)
    nlinarith

lemma near_mem (n : ℕ) :
    ((0 : ℝ), -1 / ((n : ℝ) + 1)) ∈ subdiff 1 f1 0 + subdiff 1 f2 0 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨((n : ℝ), -1 / ((n : ℝ) + 1)), ?_, (-(n : ℝ), 0), ?_, by ext <;> simp⟩
  · rw [subdiff_one f1_zero]
    refine mem_of_le ?_
    have hb : -1 ≤ -1 / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ hn]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp only [Φ, hb, ite_true]
    have he : Real.exp (-(n : ℝ)) ≤ 1 / ((n : ℝ) + 1) := by
      rw [Real.exp_neg, le_div_iff₀ hn, inv_mul_eq_div, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (n : ℝ)]
    have habs : |(-1 / ((n : ℝ) + 1))| = 1 / ((n : ℝ) + 1) := by
      rw [abs_of_neg (by apply div_neg_of_neg_of_pos <;> linarith)]; ring
    rw [habs, max_eq_right he]
    have hq : 2 * (-1 / ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) ≤ 0 := by
      have e : 2 * (-1 / ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) = -(1 / ((n : ℝ) + 1)) := by ring
      rw [e]; exact neg_nonpos.2 (by positivity)
    exact_mod_cast hq
  · rw [subdiff_one f2_zero]
    refine mem_of_le ?_
    simp [Ψ]

/-- The Bertsekas constraint qualification fails: ∂_1 f1(0) + ∂_1 f2(0) is not closed. -/
theorem bertsekas_fails : ¬ IsClosed (subdiff 1 f1 0 + subdiff 1 f2 0) := by
  intro hc
  apply zero_not_mem
  have ht : Filter.Tendsto (fun n : ℕ => ((0 : ℝ), -1 / ((n : ℝ) + 1))) Filter.atTop
      (nhds ((0 : ℝ), (0 : ℝ))) := by
    refine Filter.Tendsto.prodMk_nhds tendsto_const_nhds ?_
    have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := h0.neg
    rw [neg_zero] at this
    convert this using 2
    ring
  have := hc.mem_of_tendsto ht (Filter.Eventually.of_forall near_mem)
  exact this

/-! ### main theorem -/

/-- f1 and f2 are proper, closed (lsc: closed epigraph) and convex on ℝ²; 0 lies in both
domains; the closed epigraph condition holds; the Bertsekas condition fails at x = 0, ε = 1. -/
theorem main :
    (∀ y, f1 y ≠ ⊥) ∧ (∀ y, f2 y ≠ ⊥) ∧ f1 0 = 1 ∧ f2 0 = 1 ∧
    IsClosed (epi f1) ∧ Convex ℝ (epi f1) ∧ IsClosed (epi f2) ∧ Convex ℝ (epi f2) ∧
    IsClosed (epi (conj f1) + epi (conj f2)) ∧
    ¬ IsClosed (subdiff 1 f1 0 + subdiff 1 f2 0) :=
  ⟨f1_ne_bot, f2_ne_bot, f1_zero, f2_zero, epi_conj_closed Φ, epi_conj_convex Φ,
    epi_conj_closed Ψ, epi_conj_convex Ψ, closed_epigraph_condition, bertsekas_fails⟩

end CEC

#print axioms CEC.main
