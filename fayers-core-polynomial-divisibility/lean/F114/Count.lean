import F114.Hook
import Fayers.Assemble

/-!
# Counting `(s, s+t, s+2t, …)`-cores by window vectors

For an `s`-core with `s`-set `x`, the core condition says
`x r - x (r - k t) - k t ≤ s` for all `r` and `k ≥ 0`. Writing
`x r = x (r - t) + t + s v r`, this says that every window sum
`v r + v (r - t) + … + v (r - (L-1) t)` is at most `1`, and `Σ v = -t`.
These `x` are exactly the raw solutions of `Param.lean` for the steps `0` and `-t` with the
vectors `u = 0` and `v`, so the general rotation count gives `#D = s · #cores`.
-/

open Finset Fayers

namespace F114

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {s : ℕ} [NeZero s]

/-- window sum of length `L` ending at `r`, going back in steps of `t` -/
def WS (t : ℕ) (v : ZMod s → ℤ) (r : ZMod s) (L : ℕ) : ℤ :=
  ∑ i ∈ range L, v (r - (i : ZMod s) * t)

open Classical in
/-- the window vectors -/
noncomputable def D (s t : ℕ) [NeZero s] : Finset (ZMod s → ℤ) :=
  (Fintype.piFinset (fun _ : ZMod s => Icc (-(t : ℤ) - s) 1)).filter
    (fun v => ∑ r, v r = -(t : ℤ) ∧ ∀ r L, WS t v r L ≤ 1)

lemma lower_bound {t : ℕ} {v : ZMod s → ℤ} (hsum : ∑ r, v r = -(t : ℤ))
    (hle : ∀ r, v r ≤ 1) (r : ZMod s) : -(t : ℤ) - s ≤ v r := by
  have h1 := Finset.add_sum_erase univ v (mem_univ r)
  have h2 : ∑ j ∈ univ.erase r, v j ≤ ∑ j ∈ univ.erase r, (1 : ℤ) := sum_le_sum (fun j _ => hle j)
  rw [sum_const, card_erase_of_mem (mem_univ r), card_univ, ZMod.card] at h2
  have h3 : ((s - 1 : ℕ) : ℤ) ≤ s := by omega
  simp only [nsmul_eq_mul, mul_one] at h2
  linarith

open Classical in
lemma mem_D {t : ℕ} {v : ZMod s → ℤ} :
    v ∈ D s t ↔ ∑ r, v r = -(t : ℤ) ∧ ∀ r L, WS t v r L ≤ 1 := by
  unfold D
  rw [mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun r => mem_Icc.2 ⟨lower_bound h.1 (fun r' => ?_) r, ?_⟩, h⟩
    · have := h.2 r' 1; simpa [WS] using this
    · have := h.2 r 1; simpa [WS] using this

lemma le_sub_of_lt {a c : ℤ} (h : a < c) (hc : ((a : ℤ) : ZMod s) = ((c : ℤ) : ZMod s)) :
    a ≤ c - s := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hc
  have hs : (0 : ℤ) < s := by have := NeZero.ne s; omega
  have : 1 ≤ k := by by_contra h'; push Not at h'; nlinarith
  nlinarith

/-- the core condition in `s`-set coordinates -/
lemma cond_sset {t : ℕ} {x : ZMod s → ℤ} (hx : Valid x) :
    (∀ b ∈ maya x, ∀ k : ℕ, b - (s + k * t : ℕ) ∈ maya x) ↔
      ∀ r : ZMod s, ∀ k : ℕ, x r - x (r - (k : ZMod s) * t) - k * t ≤ s := by
  constructor
  · intro h r k
    have hb : x r - s ∈ maya x := by
      show x r - s < x _; push_cast; rw [hx r]; simp; have := NeZero.ne s; omega
    have := h _ hb k
    change _ < x _ at this
    push_cast at this
    rw [hx r] at this
    simp only [ZMod.natCast_self, sub_zero, zero_add, sub_self] at this
    have hc : (((x r - s - (s + k * t) : ℤ)) : ZMod s) = ((x (r - (k : ZMod s) * t) : ℤ) : ZMod s) := by
      push_cast; rw [hx, hx]; simp
    have h2 := le_sub_of_lt (by push_cast at this ⊢; linarith) hc
    linarith
  · intro h b hb k
    change b < x _ at hb
    set r := ((b : ℤ) : ZMod s)
    have hc : ((b : ℤ) : ZMod s) = ((x r : ℤ) : ZMod s) := by rw [hx r]
    have h1 := le_sub_of_lt hb hc
    have h2 := h r k
    show _ < x _
    have e : (((b - (s + k * t : ℕ) : ℤ)) : ZMod s) = r - (k : ZMod s) * t := by push_cast; simp [r]
    rw [e]; push_cast; linarith

/-- the window vector of an `s`-set -/
def vOf (t : ℕ) (x : ZMod s → ℤ) : ZMod s → ℤ := fun r => (x r - x (r - t) - t) / s

lemma s_vOf {t : ℕ} {x : ZMod s → ℤ} (hx : Valid x) (r : ZMod s) :
    (s : ℤ) * vOf t x r = x r - x (r - t) - t := by
  apply Int.mul_ediv_cancel'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hx, hx]; ring

lemma s_WS {t : ℕ} {x : ZMod s → ℤ} (hx : Valid x) (r : ZMod s) (L : ℕ) :
    (s : ℤ) * WS t (vOf t x) r L = x r - x (r - (L : ZMod s) * t) - L * t := by
  induction L with
  | zero => simp [WS]
  | succ L ih =>
    unfold WS at ih ⊢
    rw [sum_range_succ, mul_add, ih, s_vOf hx]
    push_cast
    rw [show r - (L : ZMod s) * t - t = r - ((L : ZMod s) + 1) * t by ring]; ring

lemma sum_vOf {t : ℕ} {x : ZMod s → ℤ} (hx : Valid x) : ∑ r, vOf t x r = -(t : ℤ) := by
  have hs : (s : ℤ) ≠ 0 := by have := NeZero.ne s; omega
  apply mul_left_cancel₀ hs
  rw [mul_sum, sum_congr rfl (fun r _ => s_vOf hx r), sum_sub_distrib, sum_sub_distrib,
    sum_comp_sub x, sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring

lemma cond_iff_D {t : ℕ} {x : ZMod s → ℤ} (hx : Valid x) :
    (∀ r : ZMod s, ∀ k : ℕ, x r - x (r - (k : ZMod s) * t) - k * t ≤ s) ↔ vOf t x ∈ D s t := by
  have hs : (0 : ℤ) < s := by have := NeZero.ne s; omega
  rw [mem_D]
  constructor
  · intro h
    refine ⟨sum_vOf hx, fun r L => ?_⟩
    have := s_WS (t := t) hx r L
    have h2 := h r L
    by_contra hc; push Not at hc
    nlinarith
  · intro h r k
    have := s_WS (t := t) hx r k
    have h2 := h.2 r k
    nlinarith

lemma raw_iff {t : ℕ} {x y v : ZMod s → ℤ} :
    Raw 0 (-(t : ℤ)) 0 v x y ↔ Valid x ∧ y = x ∧ v = vOf t x := by
  have hs : (s : ℤ) ≠ 0 := by have := NeZero.ne s; omega
  constructor
  · rintro ⟨hx, hy, h⟩
    have hyx : y = x := funext fun j => by have := (h j).1; simpa using this
    refine ⟨hx, hyx, funext fun j => ?_⟩
    have e := (h j).2
    rw [hyx] at e
    apply mul_left_cancel₀ hs
    rw [s_vOf hx]; push_cast at e ⊢
    rw [show j + -(t : ZMod s) = j - t by ring] at e; linarith
  · rintro ⟨hx, rfl, rfl⟩
    refine ⟨hx, hx, fun j => ⟨by simp, ?_⟩⟩
    rw [s_vOf hx]; push_cast; rw [show j + -(t : ZMod s) = j - t by ring]; ring

lemma WS_shU {t : ℕ} (c : ZMod s) (v : ZMod s → ℤ) (r : ZMod s) (L : ℕ) :
    WS t (shU c v) r L = WS t v (r - c) L := by
  unfold WS shU; refine sum_congr rfl (fun i _ => ?_); congr 1; ring

/-- the number of window vectors is `s` times the number of cores -/
theorem count_D {t : ℕ} (hcop : Nat.Coprime s t) :
    ∃ T : Finset Ptn, (∀ l, l ∈ T ↔ IsCoreAP s t l) ∧ (D s t).card = s * T.card := by
  classical
  have hs1 : 1 ≤ s := by have := NeZero.ne s; omega
  have hδ : IsUnit (((-(t : ℤ)) - 0 : ℤ) : ZMod s) := by
    apply unit_of_gcd
    rw [show (-(t : ℤ) - 0) = -(t : ℤ) by ring, Int.gcd_neg, Int.gcd_natCast_natCast]; exact hcop
  set U : Finset (ZMod s → ℤ) := {0}
  have hU : ∀ u ∈ U, ∑ j, u j = 0 := by intro u hu; rw [mem_singleton.1 hu]; simp
  have hV : ∀ v ∈ D s t, ∑ j, v j = -(t : ℤ) := fun v hv => (mem_D.1 hv).1
  have hUs : ∀ u ∈ U, ∀ c, shU c u ∈ U := by
    intro u hu c; rw [mem_singleton.1 hu]; exact mem_singleton.2 (by funext j; simp [shU])
  have hVs : ∀ v ∈ D s t, ∀ c, shU c v ∈ D s t := by
    intro v hv c
    obtain ⟨h1, h2⟩ := mem_D.1 hv
    refine mem_D.2 ⟨?_, fun r L => by rw [WS_shU]; exact h2 _ L⟩
    simp only [shU, sum_comp_sub]; exact h1
  set P := Pfin U (D s t) 0 (-(t : ℤ))
  have hmem := mem_Pfin hδ hU hV hUs hVs
  have hcount := sum_UV_eq hδ hU hV hUs hVs (fun _ _ => (1 : ℤ))
  simp only [sum_const, card_product, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hcount
  have hPx : ∀ q ∈ P, Valid q.1 ∧ q.2 = q.1 ∧ ∑ r, q.1 r = ∑ r : ZMod s, (r.val : ℤ) ∧
      vOf t q.1 ∈ D s t := by
    intro q hq
    obtain ⟨hn, u, hu, v, hv, hr⟩ := (hmem q).1 hq
    rw [mem_singleton.1 hu] at hr
    obtain ⟨hx, hyx, hvx⟩ := raw_iff.1 hr
    exact ⟨hx, hyx, hn.1, hvx ▸ hv⟩
  let F : (ZMod s → ℤ) × (ZMod s → ℤ) → Ptn := fun q => ptnOf q.1
  have hFinj : Set.InjOn F P := by
    intro q hq q' hq' h
    obtain ⟨hx, hyx, hn, -⟩ := hPx q hq
    obtain ⟨hx', hyx', hn', -⟩ := hPx q' hq'
    have h1 : maya q.1 = maya q'.1 := by
      rw [← ptnOf_B hx hn, ← ptnOf_B hx' hn']; exact congrArg Ptn.B h
    have e := maya_inj hx hx' h1
    exact Prod.ext e (by rw [hyx, hyx', e])
  refine ⟨P.image F, fun l => ?_, ?_⟩
  · rw [isCoreAP_iff hs1]
    constructor
    · intro hl
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hl
      obtain ⟨hx, -, hn, hD⟩ := hPx q hq
      show ∀ b ∈ (ptnOf q.1).B, _
      rw [ptnOf_B hx hn, cond_sset hx, cond_iff_D hx]; exact hD
    · intro hc
      have hcore : ∀ y ∈ l.B, y - s ∈ l.B := by
        intro y hy; have := hc y hy 0; simpa using this
      obtain ⟨x, hx, hB⟩ := exists_sset l hcore
      have hn := (size_of_maya l hx hB).1
      rw [hB, cond_sset hx, cond_iff_D hx] at hc
      have hq : (x, x) ∈ P := (hmem (x, x)).2
        ⟨⟨hn, hn⟩, 0, mem_singleton_self _, vOf t x, hc, raw_iff.2 ⟨hx, rfl, rfl⟩⟩
      refine mem_image.2 ⟨(x, x), hq, ?_⟩
      exact Ptn.eq_of_B_eq ((ptnOf_B hx hn).trans hB.symm)
  · rw [card_image_of_injOn hFinj]
    have hU1 : U.card = 1 := by simp [U]
    rw [hU1] at hcount
    push_cast at hcount
    exact_mod_cast (by linarith : ((D s t).card : ℤ) = s * P.card)

end F114
