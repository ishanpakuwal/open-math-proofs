import Fayers.Families

/-!
# Assembling: from pairs of s-sets to pairs of partitions
-/

open Finset

namespace Fayers

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {s : ℕ} [NeZero s]

/-- the empty partition -/
def Ptn.empty : Ptn := ⟨fun _ => 0, fun _ _ _ => le_rfl, ⟨0, rfl⟩⟩

open Classical in
/-- the partition with s-set `x` (when `x` is a valid s-set). -/
noncomputable def ptnOf (x : ZMod s → ℤ) : Ptn :=
  if h : Valid x ∧ ∑ r, x r = ∑ r : ZMod s, (r.val : ℤ) then
    Classical.choose (exists_ptn_of_sset h.1 h.2) else Ptn.empty

lemma ptnOf_B {x : ZMod s → ℤ} (hx : Valid x) (hs : ∑ r, x r = ∑ r : ZMod s, (r.val : ℤ)) :
    (ptnOf x).B = maya x := by
  unfold ptnOf; rw [dif_pos ⟨hx, hs⟩]; exact Classical.choose_spec (exists_ptn_of_sset hx hs)

/-- `s Σ x² - (Σ x)²` -/
def Var (x : ZMod s → ℤ) : ℤ := s * ∑ j, x j ^ 2 - (∑ j, x j) ^ 2

lemma Var_add (x : ZMod s → ℤ) (t : ℤ) : Var (fun j => x j + t) = Var x := by
  unfold Var
  simp only [add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul]; ring

lemma Var_Sh (c : ZMod s) (x : ZMod s → ℤ) : Var (Sh c x) = Var x := by
  have := Var_add (fun j => x (j - c)) c.val
  rw [show (fun j => x (j - c) + (c.val : ℤ)) = Sh c x from rfl] at this
  rw [this]; unfold Var
  rw [sum_comp_sub (fun j => x j ^ 2) c, sum_comp_sub x c]

lemma Var_congr {x x' : ZMod s → ℤ} {t : ℤ} (h : ∀ j, x' j = x j + t) : Var x' = Var x := by
  rw [show x' = fun j => x j + t from funext h, Var_add]

variable {a b : ℤ} {U V : Finset (ZMod s → ℤ)}

lemma unit_of_gcd (h : Int.gcd (s : ℤ) (b - a) = 1) : IsUnit ((b - a : ℤ) : ZMod s) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one]; exact h

theorem assemble (hδ : IsUnit ((b - a : ℤ) : ZMod s))
    (hU : ∀ u ∈ U, ∑ j, u j = a) (hV : ∀ v ∈ V, ∑ j, v j = b)
    (hUp : PermClosed U) (hVp : PermClosed V)
    {CU CV : ℤ} (hCU : ∀ i j : ZMod s, i ≠ j → ∑ u ∈ U, u i * u j = CU)
    (hCV : ∀ i j : ZMod s, i ≠ j → ∑ v ∈ V, v i * v j = CV)
    (cond : Ptn × Ptn → Prop)
    (hcore : ∀ p, cond p → (∀ y ∈ p.1.B, y - s ∈ p.1.B) ∧ (∀ y ∈ p.2.B, y - s ∈ p.2.B))
    (hcond : ∀ (l m : Ptn) (x y : ZMod s → ℤ), Valid x → Valid y → Normal x y →
      l.B = maya x → m.B = maya y → (cond (l, m) ↔ ∃ u ∈ U, ∃ v ∈ V, Raw a b u v x y)) :
    ∃ T : Finset (Ptn × Ptn), (∀ p, p ∈ T ↔ cond p) ∧
      12 * s * ∑ p ∈ T, ((p.1.size : ℤ) + p.2.size) =
        ((s : ℤ) ^ 2 - 1) * ((a ^ 2 * U.card - s ^ 2 * CU) * V.card
          + (b ^ 2 * V.card - s ^ 2 * CV) * U.card) - s * ((s : ℤ) ^ 2 - 1) * T.card ∧
      (U.card : ℤ) * V.card = s * T.card := by
  classical
  have hUs : ∀ u ∈ U, ∀ c, shU c u ∈ U := fun u hu c => hUp u hu (Equiv.subRight c)
  have hVs : ∀ v ∈ V, ∀ c, shU c v ∈ V := fun v hv c => hVp v hv (Equiv.subRight c)
  set P := Pfin U V a b
  have hmemP := mem_Pfin hδ hU hV hUs hVs
  let F : (ZMod s → ℤ) × (ZMod s → ℤ) → Ptn × Ptn := fun q => (ptnOf q.1, ptnOf q.2)
  have hFB : ∀ q ∈ P, (F q).1.B = maya q.1 ∧ (F q).2.B = maya q.2 := by
    intro q hq
    obtain ⟨hn, u, hu, v, hv, hr⟩ := (hmemP q).1 hq
    exact ⟨ptnOf_B hr.1 hn.1, ptnOf_B hr.2.1 hn.2⟩
  have hFinj : Set.InjOn F P := by
    intro q hq q' hq' h
    obtain ⟨hn, u, hu, v, hv, hr⟩ := (hmemP q).1 hq
    obtain ⟨hn', u', hu', v', hv', hr'⟩ := (hmemP q').1 hq'
    have h1 : maya q.1 = maya q'.1 := by rw [← (hFB q hq).1, ← (hFB q' hq').1, h]
    have h2 : maya q.2 = maya q'.2 := by rw [← (hFB q hq).2, ← (hFB q' hq').2, h]
    exact Prod.ext (maya_inj hr.1 hr'.1 h1) (maya_inj hr.2.1 hr'.2.1 h2)
  refine ⟨P.image F, ?_, ?_⟩
  · intro p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      obtain ⟨hn, u, hu, v, hv, hr⟩ := (hmemP q).1 hq
      exact (hcond _ _ q.1 q.2 hr.1 hr.2.1 hn (hFB q hq).1 (hFB q hq).2).2 ⟨u, hu, v, hv, hr⟩
    · intro hp
      obtain ⟨hc1, hc2⟩ := hcore p hp
      obtain ⟨x, hx, hBx⟩ := exists_sset p.1 hc1
      obtain ⟨y, hy, hBy⟩ := exists_sset p.2 hc2
      have hn : Normal x y := ⟨(size_of_maya p.1 hx hBx).1, (size_of_maya p.2 hy hBy).1⟩
      obtain ⟨u, hu, v, hv, hr⟩ := (hcond p.1 p.2 x y hx hy hn hBx hBy).1 hp
      have hq : (x, y) ∈ P := (hmemP (x, y)).2 ⟨hn, u, hu, v, hv, hr⟩
      refine mem_image.2 ⟨(x, y), hq, ?_⟩
      obtain ⟨e1, e2⟩ := hFB (x, y) hq
      exact Prod.ext (Ptn.eq_of_B_eq (e1.trans hBx.symm)) (Ptn.eq_of_B_eq (e2.trans hBy.symm))
  -- the counting
  have hcard : (U.card : ℤ) * V.card = s * P.card := by
    have := sum_UV_eq hδ hU hV hUs hVs (fun _ _ => (1 : ℤ))
    simp only [sum_const, card_product, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at this
    push_cast at this; linarith
  have hcT : (P.image F).card = P.card := card_image_of_injOn hFinj
  rw [hcT]
  refine ⟨?_, hcard⟩
  -- invariance of Var under the fibre
  have hinv : ∀ p ∈ P, ∀ c : ZMod s,
      Var (hx a b (shU c (attU a p.1 p.2)) (shU c (attU b p.1 p.2))) +
        Var (hy a b (shU c (attU a p.1 p.2)) (shU c (attU b p.1 p.2))) = Var p.1 + Var p.2 := by
    intro p hp c
    obtain ⟨hn, u, hu, v, hv, hr⟩ := (hmemP p).1 hp
    obtain ⟨e1, e2⟩ := att_eq hr
    rw [e1, e2]
    have hu' : ∑ j, shU c u j = a := by simp only [shU, sum_comp_sub]; exact hU u hu
    have hv' : ∑ j, shU c v j = b := by simp only [shU, sum_comp_sub]; exact hV v hv
    obtain ⟨t, ht1, ht2⟩ := raw_unique hδ (raw_Sh hr c) (raw_h hδ hu' hv')
    rw [Var_congr ht1, Var_congr ht2, Var_Sh, Var_Sh]
  have hsumV := sum_UV_eq hδ hU hV hUs hVs
    (fun u v => Var (hx a b u v) + Var (hy a b u v))
  rw [sum_congr rfl (fun p hp => sum_congr rfl (fun c _ => hinv p hp c))] at hsumV
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hsumV
  -- the average formula
  have hA := avg_formula U V hδ hU hV (moment1 hUp) (moment0 hUp) hCU (moment1 hVp)
    (moment0 hVp) hCV
  simp only [Var] at hsumV
  -- sizes
  have hv := sum_val s
  have hv2 := sum_val_sq s
  have hsize : ∀ q ∈ P, 24 * (s : ℤ) ^ 2 * ((F q).1.size + (F q).2.size) =
      12 * (Var q.1 + Var q.2) - 2 * (s : ℤ) ^ 2 * ((s : ℤ) ^ 2 - 1) := by
    intro q hq
    obtain ⟨hn, u, hu, v, hv', hr⟩ := (hmemP q).1 hq
    obtain ⟨-, h1⟩ := size_of_maya (F q).1 hr.1 (hFB q hq).1
    obtain ⟨-, h2⟩ := size_of_maya (F q).2 hr.2.1 (hFB q hq).2
    unfold Var; rw [hn.1, hn.2]
    linear_combination (12 * (s : ℤ)) * h1 + (12 * (s : ℤ)) * h2
      + (12 * ∑ r : ZMod s, (r.val : ℤ) + 6 * s * (s - 1)) * hv - 4 * (s : ℤ) * hv2
  have h1 : 24 * (s : ℤ) ^ 2 * ∑ p ∈ P.image F, ((p.1.size : ℤ) + p.2.size) =
      12 * ∑ q ∈ P, (Var q.1 + Var q.2) - 2 * (s : ℤ) ^ 2 * ((s : ℤ) ^ 2 - 1) * P.card := by
    rw [sum_image hFinj, mul_sum, sum_congr rfl hsize, sum_sub_distrib, ← mul_sum, sum_const,
      nsmul_eq_mul]; ring
  have hsumV' : ∑ q ∈ U ×ˢ V, ((s : ℤ) * ∑ j, hx a b q.1 q.2 j ^ 2 - (∑ j, hx a b q.1 q.2 j) ^ 2
      + s * ∑ j, hy a b q.1 q.2 j ^ 2 - (∑ j, hy a b q.1 q.2 j) ^ 2) =
      (s : ℤ) * ∑ q ∈ P, (Var q.1 + Var q.2) := by
    rw [mul_sum]; unfold Var
    rw [← hsumV]; exact sum_congr rfl (fun _ _ => by ring)
  have hs0 : (2 * (s : ℤ) ^ 2) ≠ 0 := by have := NeZero.ne s; positivity
  apply mul_left_cancel₀ hs0
  linear_combination (s : ℤ) * h1 + 2 * hA - 12 * hsumV'

end Fayers
