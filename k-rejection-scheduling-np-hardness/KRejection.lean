import Mathlib

/-!
# Scheduling with exactly `k` rejections and rejection cost `e * w_j` : the reduction from Partition
(Yang, PhD thesis, Twente 2021, Definition 3.5 and the k-rejection half of Conjecture 3.1)

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0. Nothing is assumed.

The numbers of the instance are rounded so that they are explicit natural numbers (the write-up uses exact fractions).
-/

open Finset

namespace KRej

/-! ### The problem -/

section Problem
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `∑ w_j C_j` for the jobs of the list, run in this order from time `t` -/
def comp (p w : ι → ℕ) : ℕ → List ι → ℕ
  | _, [] => 0
  | t, j :: l => w j * (t + p j) + comp p w (t + p j) l

/-- cost of running the jobs of `l` in this order and rejecting all others -/
def cost (p w : ι → ℕ) (e : ℕ) (l : List ι) : ℕ := comp p w 0 l + e * ∑ j ∈ univ.filter (fun j => j ∉ l), w j

/-- `l` is a schedule in which exactly `k` jobs are rejected -/
def IsSchedule (k : ℕ) (l : List ι) : Prop := l.Nodup ∧ l.length + k = Fintype.card ι

/-- the decision problem: is there a schedule with exactly `k` rejections and cost at most `K`? -/
def Decision (p w : ι → ℕ) (k e K : ℕ) : Prop := ∃ l : List ι, IsSchedule k l ∧ cost p w e l ≤ K

end Problem

lemma comp_ofFn {ι : Type*} (p w : ι → ℕ) : ∀ (s : ℕ) (g : Fin s → ι) (t : ℕ),
    comp p w t (List.ofFn g) = ∑ r, w (g r) * (t + ∑ u, if u ≤ r then p (g u) else 0) := by
  intro s
  induction s with
  | zero => intro g t; simp [comp]
  | succ s ih =>
    intro g t
    rw [List.ofFn_succ, comp, ih, Fin.sum_univ_succ]
    congr 1
    · rw [Fin.sum_univ_succ]; simp
    · refine sum_congr rfl fun r _ => ?_
      rw [Fin.sum_univ_succ]; simp [add_assoc]

/-! ### Real-number estimates -/

lemma sum_le_ind {s : ℕ} (r : Fin s) : ∑ u : Fin s, (if u ≤ r then (1:ℝ) else 0) = r + 1 := by
  rw [sum_boole]
  have : univ.filter (fun u => u ≤ r) = Iic r := by ext; simp
  rw [this, Fin.card_Iic]; push_cast; ring

lemma sum_ge_ind {s : ℕ} (u : Fin s) : ∑ r : Fin s, (if u ≤ r then (1:ℝ) else 0) = s - u := by
  rw [sum_boole]
  have : univ.filter (fun r => u ≤ r) = Ici u := by ext; simp
  rw [this, Fin.card_Ici, Nat.cast_sub u.2.le]

/-- the cost, apart from the constant `e * ∑ w` -/
noncomputable def Φ {s : ℕ} (e : ℝ) (P W : Fin s → ℝ) : ℝ := ∑ r, W r * ((∑ u, if u ≤ r then P u else 0) - e)

lemma expand {s : ℕ} (e : ℝ) (x y : Fin s → ℝ) :
    Φ e (fun r => 1 + x r) (fun r => 1 + y r) = ∑ r : Fin s, ((r:ℝ) + 1 - e) + ∑ r : Fin s, ((r:ℝ) + 1 - e) * y r + ∑ r : Fin s, ((s:ℝ) - r) * x r
      + ∑ r, ∑ u, if u ≤ r then y r * x u else 0 := by
  unfold Φ
  have h1 : ∀ r : Fin s, (1 + y r) * ((∑ u, if u ≤ r then 1 + x u else 0) - e) =
      ((r:ℝ) + 1 - e) + ((r:ℝ) + 1 - e) * y r + (∑ u, if u ≤ r then x u else 0) + ∑ u, if u ≤ r then y r * x u else 0 := by
    intro r
    have a1 : (∑ u, if u ≤ r then 1 + x u else 0) = (r + 1) + ∑ u, if u ≤ r then x u else 0 := by
      rw [← sum_le_ind r, ← sum_add_distrib]; refine sum_congr rfl fun u _ => ?_; split_ifs <;> ring
    have a2 : (∑ u, if u ≤ r then y r * x u else 0) = y r * ∑ u, if u ≤ r then x u else 0 := by
      rw [mul_sum]; refine sum_congr rfl fun u _ => ?_; split_ifs <;> ring
    rw [a1, a2]; ring
  rw [sum_congr rfl fun r _ => h1 r, sum_add_distrib, sum_add_distrib, sum_add_distrib]
  congr 2
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_ge_ind u, sum_mul]; refine sum_congr rfl fun r _ => ?_; split_ifs <;> ring

/-- `q_i = i(2s+2-i)/2` for `i = j+1` -/
noncomputable def q (s : ℕ) (j : ℕ) : ℝ := ((j:ℝ) + 1) * (2 * s + 1 - j) / 2

section Est
variable {s : ℕ} {L B H μ ν e : ℝ} (hL : 2 ≤ L) (hs : (s:ℝ) + 1 ≤ L) (hB0 : 0 ≤ B) (hB : B ≤ L) (hH : H = 64 * L^2) (hμ : μ = 1/H^6) (hν : ν = 1/H^20)
include hL hs

lemma q_nonneg {j : ℕ} (hj : j < s) : 0 ≤ q s j := by
  have : (j:ℝ) + 1 ≤ s := by exact_mod_cast hj
  unfold q; have : (0:ℝ) ≤ j := by positivity
  apply div_nonneg _ (by norm_num); apply mul_nonneg <;> linarith

lemma q_le {j : ℕ} (hj : j < s) : q s j ≤ L^2 := by
  have h1 : (j:ℝ) + 1 ≤ s := by exact_mod_cast hj
  have h2 : (0:ℝ) ≤ j := by positivity
  have h3 : ((j:ℝ) + 1) * (2 * s + 1 - j) ≤ L * (2*L) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  unfold q; nlinarith

include hH in
lemma H_big : 256 ≤ H := by rw [hH]; nlinarith

include hH hμ in
/-- bounds for the perturbations of the common part -/
lemma pert {j : ℕ} (hj : j < s) : 0 ≤ μ*H*q s j ∧ μ*H*q s j ≤ 1/H^4/64 ∧ 0 ≤ μ*(H*q s j + (j+1)) ∧ μ*(H*q s j + (j+1)) ≤ 1/H^4/32 := by
  have h0 := H_big hL hs hH
  have hH0 : 0 < H := by linarith
  have a := q_nonneg hL hs hj; have b := q_le hL hs hj
  have h1 : (j:ℝ) + 1 ≤ s := by exact_mod_cast hj
  have hL2 : L^2 = H/64 := by rw [hH]; ring
  rw [hL2] at b
  have m0 : 0 < μ := by rw [hμ]; positivity
  have e1 : μ * H * (H/64) = 1/H^4/64 := by rw [hμ]; field_simp
  have b1 : μ*H*q s j ≤ 1/H^4/64 := by rw [← e1]; exact mul_le_mul_of_nonneg_left b (by positivity)
  refine ⟨by positivity, b1, by positivity, ?_⟩
  have b2 : (j:ℝ)+1 ≤ H*(H/64) := by nlinarith
  have : μ * (j+1) ≤ μ * (H*(H/64)) := mul_le_mul_of_nonneg_left b2 m0.le
  have e2 : μ * (H*(H/64)) = 1/H^4/64 := by rw [← e1]; ring
  linarith

include hB0 hB hH hμ hν in
/-- picking anything but one job of each index, in index order, costs more -/
lemma far (he : e = s + 1 + 1/H + ν*B) (j : Fin s → Fin s) (hj : ∃ r, j r ≠ r) (ξ α : Fin s → ℝ) (hξ : ∀ r, 0 ≤ ξ r) (hα : ∀ r, 0 ≤ α r) (hα2 : ∀ r, α r ≤ 2*B) :
    Φ e (fun r : Fin s => 1 + μ*(H*q s r + (r+1))) (fun r : Fin s => 1 + μ*H*q s r) <
    Φ e (fun r => 1 + (μ*(H*q s (j r) + ((j r : ℕ)+1)) + ξ r)) (fun r => 1 + (μ*H*q s (j r) + ν * α r)) := by
  have h0 := H_big hL hs hH
  have hH0 : 0 < H := by linarith
  have m0 : 0 < μ := by rw [hμ]; positivity
  have n0 : 0 < ν := by rw [hν]; positivity
  have hs0 : (0:ℝ) ≤ s := by positivity
  rw [expand, expand]
  have hL2 : L^2 = H/64 := by rw [hH]; ring
  -- linear terms
  have lin : ∀ j : Fin s → Fin s, ∑ r : Fin s, ((r:ℝ) + 1 - e) * (μ*H*q s (j r)) + ∑ r : Fin s, ((s:ℝ) - r) * (μ*(H*q s (j r) + ((j r : ℕ)+1))) =
      μ/2 * ∑ r : Fin s, (((j r : ℕ):ℝ) - r)^2 - μ/2 * ∑ r : Fin s, ((r:ℝ)+1)^2 - μ*ν*B*H*∑ r, q s (j r) := by
    intro j
    simp only [mul_sum]; rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [he]; unfold q; field_simp; ring
  have l1 := lin j
  have l2 := lin id
  simp only [id, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, mul_zero, zero_sub] at l2
  have s1 : (1:ℝ) ≤ ∑ r : Fin s, (((j r : ℕ):ℝ) - r)^2 := by
    obtain ⟨r, hr⟩ := hj
    refine le_trans ?_ (single_le_sum (fun r _ => sq_nonneg (((j r : ℕ):ℝ) - r)) (mem_univ r))
    have : ((j r : ℕ):ℤ) - (r:ℕ) ≠ 0 := fun h => hr (Fin.ext (by omega))
    have := Int.one_le_abs this
    have h2 : (1:ℤ) ≤ (((j r : ℕ):ℤ) - (r:ℕ))^2 := by rw [← sq_abs]; nlinarith
    exact_mod_cast h2
  have q1 : 0 ≤ ∑ r : Fin s, q s r := sum_nonneg fun r _ => q_nonneg hL hs r.2
  have q2 : ∑ r, q s (j r) ≤ s * (H/64) := by
    refine (sum_le_card_nsmul univ _ (H/64) fun r _ => (q_le hL hs (j r).2).trans hL2.le).trans ?_
    simp
  have hc : ∀ c d : ℝ, 0 ≤ c → c ≤ L → 0 ≤ d → d ≤ L → c * d ≤ H/64 := fun c d c0 c1 d0 d1 => by
    rw [← hL2, sq]; exact mul_le_mul c1 d1 d0 (by linarith)
  have q3 : μ*ν*B*H*∑ r, q s (j r) ≤ μ * (1/H) := by
    have : μ*ν*B*H*∑ r, q s (j r) ≤ μ*ν*H*(H/64)*(H/64) := by
      calc _ ≤ μ*ν*B*H*(s*(H/64)) := mul_le_mul_of_nonneg_left q2 (by positivity)
        _ = μ*ν*H*(B*s)*(H/64) := by ring
        _ ≤ _ := by gcongr; exact hc _ _ hB0 hB hs0 (by linarith)
    refine this.trans ?_
    rw [mul_assoc, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ m0.le
    have hp : (1:ℝ) ≤ H^16 := one_le_pow₀ (by linarith)
    rw [hν, le_div_iff₀ hH0]
    have : 1 / H ^ 20 * (H * (H / 64 * (H / 64))) * H = 1/(4096 * H^16) := by field_simp; norm_num
    rw [this, div_le_one (by positivity)]; linarith
  -- the terms with α and ξ
  have t1 : -(μ * (1/H)) ≤ ∑ r : Fin s, ((r:ℝ) + 1 - e) * (ν * α r) := by
    have he2 : e ≤ H/4 := by
      have : ν * B ≤ 1 := by
        have : ν * B ≤ ν * (H^20) := by
          refine mul_le_mul_of_nonneg_left ?_ n0.le
          have : H ≤ H^20 := le_self_pow₀ (by linarith) (by norm_num)
          nlinarith
        rw [hν] at this ⊢; rwa [one_div_mul_cancel (by positivity)] at this
      have : 1/H ≤ 1 := by rw [div_le_one hH0]; linarith
      rw [he]; nlinarith
    have he0 : 0 ≤ e := by rw [he]; positivity
    have : ∀ r : Fin s, -(H/4 * (ν * (2*L))) ≤ ((r:ℝ) + 1 - e) * (ν * α r) := by
      intro r
      have h1 : 0 ≤ ν * α r := mul_nonneg n0.le (hα r)
      have h2 : ν * α r ≤ ν * (2*L) := mul_le_mul_of_nonneg_left ((hα2 r).trans (by linarith)) n0.le
      have h3 : (0:ℝ) ≤ (r:ℝ) := by positivity
      nlinarith
    have h2 := card_nsmul_le_sum univ _ _ fun r (_ : r ∈ univ) => this r
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    refine le_trans ?_ h2
    have h3 : (s:ℝ) * (H/4*(ν*(2*L))) ≤ H/4*ν*2*(H/64) := by
      have := hc s L hs0 (by linarith) (by linarith) le_rfl
      calc _ = H/4*ν*2*(s*L) := by ring
        _ ≤ _ := by gcongr
    have h4 : H/4*ν*2*(H/64) ≤ μ*(1/H) := by
      rw [hν, hμ]
      have hp : (1:ℝ) ≤ H^11 := one_le_pow₀ (by linarith)
      have e1 : H/4*(1/H^20)*2*(H/64) = 1/H^7 * (1/(128*H^11)) := by field_simp; norm_num
      have e2 : 1/H^6*(1/H) = 1/H^7 * 1 := by field_simp
      rw [e1, e2]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_one (by positivity)]; linarith
    linarith
  have t2 : 0 ≤ ∑ r : Fin s, ((s:ℝ) - r) * ξ r := sum_nonneg fun r _ => mul_nonneg (by have : ((r:ℕ):ℝ) ≤ s := by exact_mod_cast r.2.le
                                                                                       linarith) (hξ r)
  have t3 : 0 ≤ ∑ r, ∑ u, if u ≤ r then (μ*H*q s (j r) + ν * α r) * (μ*(H*q s (j u) + ((j u : ℕ)+1)) + ξ u) else 0 :=
    sum_nonneg fun r _ => sum_nonneg fun u _ => by
      split_ifs
      · exact mul_nonneg (add_nonneg (pert hL hs hH hμ (j r).2).1 (mul_nonneg n0.le (hα r))) (add_nonneg (pert hL hs hH hμ (j u).2).2.2.1 (hξ u))
      · exact le_rfl
  have t4 : ∑ r : Fin s, ∑ u : Fin s, (if u ≤ r then (μ*H*q s r) * (μ*(H*q s u + ((u:ℕ)+1))) else 0) ≤ μ * (1/H) := by
    have : ∀ r u : Fin s, (if u ≤ r then (μ*H*q s r) * (μ*(H*q s u + ((u:ℕ)+1))) else 0) ≤ 1/H^4 * (1/H^4) := by
      intro r u
      have a := pert hL hs hH hμ r.2; have b := pert hL hs hH hμ u.2
      have p4 : 0 < 1/H^4 := by positivity
      split_ifs
      · exact mul_le_mul (by linarith) (by linarith) b.2.2.1 p4.le
      · positivity
    have h2 := sum_le_sum fun r (_ : r ∈ univ) => sum_le_sum fun u (_ : u ∈ univ) => this r u
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    refine h2.trans ?_
    have h3 := hc s s hs0 (by linarith) hs0 (by linarith)
    calc (s:ℝ) * (s * (1/H^4*(1/H^4))) = (s*s) * (1/H^4*(1/H^4)) := by ring
      _ ≤ (H/64) * (1/H^4*(1/H^4)) := by gcongr
      _ = 1/H^7 * (1/64) := by field_simp
      _ ≤ 1/H^7 * 1 := by gcongr; norm_num
      _ = _ := by rw [hμ]; field_simp
  have t5 : 3 * (μ * (1/H)) < μ/2 := by
    have : 1/H ≤ 1/256 := one_div_le_one_div_of_le (by norm_num) h0
    nlinarith
  have t6 : 0 ≤ μ*ν*B*H*∑ r : Fin s, q s r := by positivity
  have t7 : μ/2 * 1 ≤ μ/2 * ∑ r : Fin s, (((j r : ℕ):ℝ) - r)^2 := mul_le_mul_of_nonneg_left s1 (by linarith)
  simp only [mul_add ((_:ℝ) + 1 - e), mul_add ((s:ℝ) - _), sum_add_distrib] at *
  linarith


set_option maxHeartbeats 2000000 in
include hB0 hB hH hμ hν in
/-- cost when exactly one job of each index is chosen; `b r = 1` if the "one job" is chosen -/
lemma near (hs1 : 1 ≤ s) (he : e = s + 1 + 1/H + ν*B) (a b ξ θ : Fin s → ℝ) (ha : ∀ r, 1 ≤ a r) (hab : ∑ r, a r = 2*B) (hb : ∀ r, b r = 0 ∨ b r = 1)
    (P W G : Fin s → ℝ) (hP : ∀ r, P r = 1 + μ*(H*q s r + (r+1))) (hW : ∀ r, W r = 1 + μ*H*q s r)
    (hG : ∀ u, G u = ∑ r, if u ≤ r then W r else 0)
    (hθ : ∀ u, 0 ≤ θ u ∧ θ u ≤ G u * (1/H^42))
    (hξ : ∀ u, ξ u * G u = ν * a u * (s + 1 + 1/H - ∑ t, if t ≤ u then P t else 0) - ν^2 * (a u)^2/2 - θ u) :
    |Φ e (fun r => P r + b r * ξ r) (fun r => W r + b r * (ν * a r)) - Φ e P W - ν^2 * (((∑ r, b r * a r) - B)^2/2 - B^2/2)| < ν^2/4 := by
  have h0 := H_big hL hs hH
  have hH0 : 0 < H := by linarith
  have n0 : 0 < ν := by rw [hν]; positivity
  have hs0 : (0:ℝ) ≤ s := by positivity
  have hL2 : L^2 = H/64 := by rw [hH]; ring
  have p4 : 0 < 1/H^4 := by positivity
  have b0 : ∀ r, 0 ≤ b r := fun r => by rcases hb r with h | h <;> rw [h]; norm_num
  have b1 : ∀ r, b r ≤ 1 := fun r => by rcases hb r with h | h <;> rw [h]; norm_num
  have bb : ∀ r, b r * b r = b r := fun r => by rcases hb r with h | h <;> rw [h] <;> norm_num
  -- the exact identity
  have key : Φ e (fun r => P r + b r * ξ r) (fun r => W r + b r * (ν * a r)) - Φ e P W =
      ∑ r, b r * (ν * a r) * ((∑ u, if u ≤ r then P u else 0) - e) + ∑ u, b u * (ξ u * G u) + ∑ r, ∑ u, if u ≤ r then (b r * (ν * a r)) * (b u * ξ u) else 0 := by
    have e1 : ∑ u, b u * (ξ u * G u) = ∑ r, W r * ∑ u, if u ≤ r then b u * ξ u else 0 := by
      simp only [hG, mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun r _ => sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    rw [e1]; unfold Φ
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    have e2 : (∑ u, if u ≤ r then P u + b u * ξ u else 0) = (∑ u, if u ≤ r then P u else 0) + ∑ u, if u ≤ r then b u * ξ u else 0 := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun u _ => ?_; split_ifs <;> ring
    have e3 : (∑ u, if u ≤ r then (b r * (ν * a r)) * (b u * ξ u) else 0) = (b r * (ν * a r)) * ∑ u, if u ≤ r then b u * ξ u else 0 := by
      rw [mul_sum]; refine sum_congr rfl fun u _ => ?_; split_ifs <;> ring
    rw [e2, e3]; ring
  -- the double sum of `b a b a`
  have dbl : ∑ r, ∑ u, (if u ≤ r then (b r * a r) * (b u * a u) else 0) = ((∑ r, b r * a r)^2 + ∑ r, b r * (a r)^2)/2 := by
    have e1 : (∑ r, b r * a r)^2 = ∑ r, ∑ u, (b r * a r) * (b u * a u) := by rw [sq, sum_mul_sum]
    have e2 : ∑ r, ∑ u, (if u ≤ r then (b r * a r) * (b u * a u) else 0) = ∑ r, ∑ u, (if r ≤ u then (b r * a r) * (b u * a u) else 0) := by
      rw [sum_comm]; refine sum_congr rfl fun r _ => sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    have e3 : ∑ r, b r * (a r)^2 = ∑ r, ∑ u, if u = r then (b r * a r) * (b u * a u) else 0 := by
      refine sum_congr rfl fun r _ => ?_
      rw [sum_ite_eq' univ r]; simp only [mem_univ, if_true]; linear_combination (-(a r)^2) * bb r
    have e4 : ∑ r, ∑ u, (if u ≤ r then (b r * a r) * (b u * a u) else 0) + ∑ r, ∑ u, (if r ≤ u then (b r * a r) * (b u * a u) else 0) =
        ∑ r, ∑ u, (b r * a r) * (b u * a u) + ∑ r, ∑ u, if u = r then (b r * a r) * (b u * a u) else 0 := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rcases lt_trichotomy u r with h | h | h
      · simp [h.le, h.ne, not_le.mpr h]
      · simp [h]
      · simp [h.le, h.ne', not_le.mpr h]
    rw [e1, e3]; linarith
  have X0 : 0 ≤ ∑ r, b r * a r := sum_nonneg fun r _ => mul_nonneg (b0 r) (by linarith [ha r])
  have X1 : ∑ r, b r * a r ≤ 2*B := by
    rw [← hab]; exact sum_le_sum fun r _ => by nlinarith [ha r, b0 r, b1 r]
  -- total
  have tot : Φ e (fun r => P r + b r * ξ r) (fun r => W r + b r * (ν * a r)) - Φ e P W - ν^2 * (((∑ r, b r * a r) - B)^2/2 - B^2/2) =
      (∑ r, ∑ u, if u ≤ r then (b r * (ν * a r)) * (b u * (ξ u - ν * a u)) else 0) - ∑ u, b u * θ u := by
    have e1 : (∑ r, ∑ u, if u ≤ r then (b r * (ν * a r)) * (b u * (ξ u - ν * a u)) else 0) =
        (∑ r, ∑ u, if u ≤ r then (b r * (ν * a r)) * (b u * ξ u) else 0) - ν^2 * ∑ r, ∑ u, (if u ≤ r then (b r * a r) * (b u * a u) else 0) := by
      rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun r _ => ?_
      rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    have e2 : ∑ r, b r * (ν * a r) * ((∑ u, if u ≤ r then P u else 0) - e) + ∑ u, b u * (ξ u * G u) =
        -(ν^2*B) * ∑ r, b r * a r - ν^2/2 * ∑ r, b r * (a r)^2 - ∑ u, b u * θ u := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun r _ => ?_
      rw [hξ, he]; ring
    rw [e1, key, dbl]
    linear_combination e2
  rw [tot]
  -- estimates
  have hsp : ∀ u : Fin s, (1:ℝ) ≤ (s:ℝ) - u := fun u => by
    have : ((u:ℕ):ℝ) + 1 ≤ s := by exact_mod_cast u.2
    linarith
  have G1 : ∀ u, (s:ℝ) - u ≤ G u ∧ G u ≤ (s:ℝ) - u + 1/H^3 := by
    intro u
    have e1 : G u = (s - u) + ∑ r : Fin s, if u ≤ r then μ*H*q s r else 0 := by
      rw [hG, ← sum_ge_ind u, ← sum_add_distrib]; refine sum_congr rfl fun r _ => ?_; rw [hW]; split_ifs <;> ring
    have e2 : 0 ≤ ∑ r : Fin s, (if u ≤ r then μ*H*q s r else 0) := sum_nonneg fun r _ => by
      split_ifs; exacts [(pert hL hs hH hμ r.2).1, le_rfl]
    have e3 : ∑ r : Fin s, (if u ≤ r then μ*H*q s r else 0) ≤ ∑ r : Fin s, 1/H^4 := sum_le_sum fun r _ => by
      have := (pert hL hs hH hμ r.2).2.1
      split_ifs <;> linarith
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e3
    have e4 : (s:ℝ) * (1/H^4) ≤ H * (1/H^4) := mul_le_mul_of_nonneg_right (by nlinarith) p4.le
    have e5 : H * (1/H^4) = 1/H^3 := by field_simp
    rw [e1]; constructor <;> linarith
  have P1 : ∀ u : Fin s, (u:ℝ) + 1 ≤ (∑ t, if t ≤ u then P t else 0) ∧ (∑ t, if t ≤ u then P t else 0) ≤ (u:ℝ) + 1 + 1/H^3 := by
    intro u
    have e1 : (∑ t, if t ≤ u then P t else 0) = (u + 1) + ∑ t : Fin s, if t ≤ u then μ*(H*q s t + (t+1)) else 0 := by
      rw [← sum_le_ind u, ← sum_add_distrib]; refine sum_congr rfl fun r _ => ?_; rw [hP]; split_ifs <;> ring
    have e2 : 0 ≤ ∑ t : Fin s, (if t ≤ u then μ*(H*q s t + (t+1)) else 0) := sum_nonneg fun r _ => by
      split_ifs; exacts [(pert hL hs hH hμ r.2).2.2.1, le_rfl]
    have e3 : ∑ t : Fin s, (if t ≤ u then μ*(H*q s t + (t+1)) else 0) ≤ ∑ r : Fin s, 1/H^4 := sum_le_sum fun r _ => by
      have := (pert hL hs hH hμ r.2).2.2.2
      split_ifs <;> linarith
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e3
    have e4 : (s:ℝ) * (1/H^4) ≤ H * (1/H^4) := mul_le_mul_of_nonneg_right (by nlinarith) p4.le
    have e5 : H * (1/H^4) = 1/H^3 := by field_simp
    rw [e1]; constructor <;> linarith
  have hBpos : 1 ≤ 2*B := by
    rw [← hab]
    exact (ha ⟨0, hs1⟩).trans (single_le_sum (fun r _ => by linarith [ha r]) (mem_univ _))
  have a2 : ∀ r, a r ≤ 2*B := fun r => by rw [← hab]; exact single_le_sum (fun r _ => by linarith [ha r]) (mem_univ r)
  have h3 : 1/H^3 ≤ 1/H*(1/8) := by
    have e : 1/H^3 = 1/H * (1/H^2) := by field_simp
    rw [e]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hνs : ν ≤ 1/H*(1/H^2) := by
    have e : 1/H*(1/H^2) = 1/H^3 := by field_simp
    rw [hν, e]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have dev : ∀ u, |ξ u - ν * a u| ≤ ν * a u * (2/H) := by
    intro u
    obtain ⟨g1, g2⟩ := G1 u; obtain ⟨p1, p2⟩ := P1 u; obtain ⟨t1, t2⟩ := hθ u
    have gp : 1 ≤ G u := (hsp u).trans g1
    have ha0 := ha u
    have na : 0 < ν * a u := mul_pos n0 (by linarith)
    have e1 : (ξ u - ν * a u) * G u = ν * a u * ((s + 1 + 1/H - ∑ t, if t ≤ u then P t else 0) - G u) - ν^2 * (a u)^2/2 - θ u := by
      rw [sub_mul, hξ]; ring
    have d1 : |(s + 1 + 1/H - ∑ t, if t ≤ u then P t else 0) - G u| ≤ 1/H * (5/4) := by
      have : 0 < 1/H := by positivity
      rw [abs_le]; constructor <;> linarith
    have d2 : ν^2*(a u)^2/2 ≤ ν * a u * (1/H*(1/4)) := by
      have : ν * a u ≤ 1/H * (1/4) := by
        have h5 : a u ≤ H := by nlinarith [a2 u]
        calc ν * a u ≤ (1/H*(1/H^2)) * H := mul_le_mul hνs h5 (by linarith) (by positivity)
          _ = 1/H * (1/H) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) (by linarith)) (by positivity)
      nlinarith
    have d3 : θ u ≤ G u * (ν * a u * (1/H*(1/4))) := by
      refine t2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have e : 1/H^42 = ν * (1/H) * (1/H^21) := by rw [hν]; field_simp
      have h6 : 1/H^21 ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by
        have : H ≤ H^21 := le_self_pow₀ (by linarith) (by norm_num)
        linarith)
      rw [e]
      have p1 : 0 < ν * (1/H) := by positivity
      calc _ ≤ ν * (1/H) * (1/4) := mul_le_mul_of_nonneg_left h6 p1.le
        _ ≤ ν * (1/H) * (1/4) * a u := le_mul_of_one_le_right (by positivity) ha0
        _ = _ := by ring
    have d4 : |(ξ u - ν * a u) * G u| ≤ (ν * a u * (2/H)) * G u := by
      have q0 : 0 ≤ ν^2*(a u)^2/2 := by positivity
      have n1 : ν * a u * (1/H*(5/4)) ≤ (ν * a u * (1/H*(5/4))) * G u := le_mul_of_one_le_right (by positivity) gp
      have n2 : ν * a u * (1/H*(1/4)) ≤ (ν * a u * (1/H*(1/4))) * G u := le_mul_of_one_le_right (by positivity) gp
      have e2 : (ν * a u * (2/H)) * G u = (ν * a u * (1/H*(5/4))) * G u + (ν * a u * (1/H*(1/4))) * G u + G u * (ν * a u * (1/H*(1/4))) + (ν * a u * (1/H*(1/4))) * G u := by ring
      have n3 : 0 ≤ (ν * a u * (1/H*(1/4))) * G u := by positivity
      rw [e1, e2]
      have d1' := abs_le.mp d1
      have u1 := mul_le_mul_of_nonneg_left d1'.1 na.le
      have u2 := mul_le_mul_of_nonneg_left d1'.2 na.le
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos (show 0 < G u by linarith)] at d4
    exact le_of_mul_le_mul_right d4 (by linarith)
  have B2 : B^2 ≤ H/64 := by rw [← hL2]; exact pow_le_pow_left₀ hB0 hB 2
  have E1 : |∑ r, ∑ u, if u ≤ r then (b r * (ν * a r)) * (b u * (ξ u - ν * a u)) else 0| ≤ ν^2/8 := by
    have h : ∀ r u, |if u ≤ r then (b r * (ν * a r)) * (b u * (ξ u - ν * a u)) else 0| ≤ (ν * a r) * (ν * a u * (2/H)) := by
      intro r u
      have ar : 0 < ν * a r := mul_pos n0 (by linarith [ha r])
      have au : 0 < ν * a u := mul_pos n0 (by linarith [ha u])
      split_ifs
      · rw [abs_mul, abs_mul (b r), abs_mul (b u), abs_of_nonneg (b0 r), abs_of_nonneg (b0 u), abs_of_pos ar]
        refine mul_le_mul (mul_le_of_le_one_left ar.le (b1 r)) ((mul_le_of_le_one_left (abs_nonneg _) (b1 u)).trans (dev u)) (mul_nonneg (b0 u) (abs_nonneg _)) ar.le
      · rw [abs_zero]; positivity
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => h r u)).trans ?_)
    simp only [← mul_sum, ← sum_mul]
    rw [hab]
    have : ν * (2*B) * (ν * (2*B) * (2/H)) = ν^2 * (8 * B^2 / H) := by ring
    rw [this]
    have : 8*B^2/H ≤ 1/8 := by rw [div_le_iff₀ hH0]; linarith
    nlinarith [sq_nonneg ν]
  have E2 : 0 ≤ ∑ u, b u * θ u := sum_nonneg fun u _ => mul_nonneg (b0 u) (hθ u).1
  have E3 : ∑ u, b u * θ u ≤ ν^2/16 := by
    have h : ∀ u, b u * θ u ≤ (H/4) * (1/H^42) := by
      intro u
      have g : G u ≤ H/4 := by
        have := (G1 u).2; have h5 : (0:ℝ) ≤ ((u:ℕ):ℝ) := by positivity
        have : 1/H*(1/8) ≤ 1 := by
          have : 1/H ≤ 1 := by rw [div_le_one hH0]; linarith
          linarith
        nlinarith
      exact (mul_le_of_le_one_left (hθ u).1 (b1 u)).trans ((hθ u).2.trans (mul_le_mul_of_nonneg_right g (by positivity)))
    have h2 := sum_le_sum fun u (_ : u ∈ univ) => h u
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    refine h2.trans ?_
    have : (s:ℝ) ≤ H/4 := by nlinarith
    calc (s:ℝ) * (H/4*(1/H^42)) ≤ H/4 * (H/4*(1/H^42)) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = ν^2/16 := by rw [hν]; field_simp; norm_num
  have np : 0 < ν^2 := by positivity
  have := abs_le.mp E1
  rw [abs_lt]; constructor <;> linarith

end Est

/-! ### The instance, in natural numbers -/

section Instance
variable (s : ℕ) (a : Fin s → ℕ) (B : ℕ)

/-- the large number `H` -/
def HH : ℕ := 64 * (B + s + 1)^2

/-- weight of the zero job `i` -/
def wz (i : Fin s) : ℕ := HH s B^42 + HH s B/2 * HH s B^36 * ((i+1) * (2*s+1-i))

/-- processing time of the zero job `i` -/
def pz (i : Fin s) : ℕ := wz s B i + HH s B^36 * (i+1)

def E0 : ℕ := (s+1) * HH s B^42 + HH s B^41

/-- the rejection rate `e` -/
def ee : ℕ := E0 s B + HH s B^22 * B

/-- completion time of the zero job `i` when all zero jobs are run -/
def Pp (i : Fin s) : ℕ := ∑ t, if t ≤ i then pz s B t else 0

def Gg (i : Fin s) : ℕ := ∑ r, if i ≤ r then wz s B r else 0

/-- extra processing time of the one job `i` -/
def xx (i : Fin s) : ℕ := (2 * (E0 s B - Pp s B i) * HH s B^22 * a i - HH s B^44 * (a i)^2) / (2 * Gg s B i)

/-- processing times: job `(i, false)` is the zero job `i`, job `(i, true)` the one job `i` -/
def pp (j : Fin s × Bool) : ℕ := pz s B j.1 + if j.2 then xx s a B j.1 else 0

/-- weights -/
def ww (j : Fin s × Bool) : ℕ := wz s B j.1 + if j.2 then HH s B^22 * a j.1 else 0

/-- cost of running all zero jobs in index order and rejecting all one jobs -/
def F0 : ℕ := ∑ r, wz s B r * Pp s B r + ee s B * ∑ i, (wz s B i + HH s B^22 * a i)

/-- the threshold -/
def KK : ℕ := F0 s a B + HH s B^44/4 - HH s B^44/2 * B^2

variable {s a B}

lemma small (t : Fin s) : HH s B/2 * HH s B^36 * ((t+1) * (2*s+1-t)) + HH s B^36 * (t+1) ≤ HH s B^38 := by
  have h1 : (t:ℕ)+1 ≤ B+s+1 := by have := t.2; omega
  have h2 : 2*s+1-(t:ℕ) ≤ 2*(B+s+1) := by omega
  have h3 := Nat.mul_le_mul h1 h2
  have h4 : HH s B/2 * ((t+1) * (2*s+1-t)) + (t+1) ≤ HH s B^2 := by
    have e : HH s B/2 = 32*(B+s+1)^2 := by unfold HH; omega
    rw [e]; unfold HH
    generalize B+s+1 = L at *
    have h5 : 32*L^2*((t+1) * (2*s+1-t)) ≤ 32*L^2*(L*(2*L)) := Nat.mul_le_mul_left _ h3
    have h6 : 1 ≤ L := by omega
    have h7 : L ≤ L^4 := Nat.le_self_pow (by norm_num) L
    have h8 : 32*L^2*(L*(2*L)) = 64*L^4 := by ring
    have h9 : (64*L^2)^2 = 4096*L^4 := by ring
    omega
  calc _ = HH s B^36 * (HH s B/2 * ((t+1) * (2*s+1-t)) + (t+1)) := by ring
    _ ≤ HH s B^36 * HH s B^2 := Nat.mul_le_mul_left _ h4
    _ = _ := by ring

lemma HH_ge : 64 * (B+s+1) ≤ HH s B := by
  unfold HH; have : B+s+1 ≤ (B+s+1)^2 := Nat.le_self_pow (by norm_num) _
  omega

lemma Pp_le (i : Fin s) : Pp s B i + HH s B^42 ≤ E0 s B := by
  have h1 : Pp s B i ≤ ∑ t : Fin s, if t ≤ i then HH s B^42 + HH s B^38 else 0 := sum_le_sum fun t _ => by
    have := small (B := B) t
    split_ifs
    · unfold pz wz; omega
    · exact le_rfl
  have h2 : ∑ t : Fin s, (if t ≤ i then HH s B^42 + HH s B^38 else 0) = (i+1) * (HH s B^42 + HH s B^38) := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    have : univ.filter (fun u => u ≤ i) = Iic i := by ext; simp
    rw [this, Fin.card_Iic]
  rw [h2] at h1
  have h3 := i.2
  have h4 := HH_ge (s := s) (B := B)
  have h5 : (i+1) * HH s B^38 ≤ HH s B^41 := by
    calc _ ≤ HH s B * HH s B^38 := Nat.mul_le_mul_right _ (by omega)
      _ = HH s B^39 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h6 : (i+1) * HH s B^42 ≤ s * HH s B^42 := Nat.mul_le_mul_right _ h3
  unfold E0
  rw [mul_add] at h1
  have : (s+1) * HH s B^42 = s * HH s B^42 + HH s B^42 := by ring
  omega

lemma mono {x y c : ℝ} (h : x < y) (hc : 0 < c) : c * x < c * y := mul_lt_mul_of_pos_left h hc

lemma F0_eq : F0 s a B = cost (pp s a B) (ww s a B) (ee s B) (List.ofFn fun r : Fin s => (r, false)) := by
  have h : univ.filter (fun j : Fin s × Bool => j ∉ List.ofFn fun r : Fin s => (r, false)) = univ.map ⟨fun r => (r, true), fun a b h => by simpa using h⟩ := by
    ext ⟨i, b⟩
    simp only [mem_filter, mem_univ, true_and, List.mem_ofFn, mem_map]
    constructor
    · intro h; cases b
      · exact absurd ⟨i, rfl⟩ h
      · exact ⟨i, rfl⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩
      have h1 := congrArg Prod.snd hx; have h2 := congrArg Prod.snd hy
      exact Bool.noConfusion (h1.trans h2.symm)
  unfold cost F0
  rw [comp_ofFn, h, sum_map]
  refine congrArg₂ (· + ·) (sum_congr rfl fun r _ => ?_) (congrArg _ (sum_congr rfl fun r _ => ?_))
  · simp only [ww, pp, Pp, Bool.false_eq_true, if_false, add_zero, zero_add]
  · show _ = ww s a B (r, true)
    simp only [ww, if_true]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
/-- **The reduction.** Let `a_1, …, a_s` be positive integers with sum `2B`. The explicit instance with `2s` jobs, `k = s` rejections,
rejection rate `ee` and threshold `KK` has a schedule of cost at most the threshold if and only if some of the `a_i` add up to `B`. -/
theorem reduction (hs : 1 ≤ s) (ha : ∀ i, 1 ≤ a i) (hB : ∑ i, a i = 2*B) :
    Decision (pp s a B) (ww s a B) s (ee s B) (KK s a B) ↔ ∃ T : Finset (Fin s), ∑ i ∈ T, a i = B := by
  obtain ⟨n, hn⟩ : ∃ n, n = HH s B := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    have := (ha ⟨0, hs⟩).trans (single_le_sum (fun r _ => Nat.zero_le (a r)) (mem_univ (⟨0, hs⟩ : Fin s))); omega
  have n64 : 64 * (B+s+1) ≤ n := by rw [hn]; exact HH_ge
  -- real quantities
  obtain ⟨H, hHd⟩ : ∃ H : ℝ, H = n := ⟨_, rfl⟩
  have hHL : H = 64 * ((B:ℝ)+s+1)^2 := by rw [hHd, hn]; unfold HH; push_cast; ring
  have hL : (2:ℝ) ≤ (B:ℝ)+s+1 := by
    have h1 : (1:ℝ) ≤ B := by exact_mod_cast hB1
    have h2 : (0:ℝ) ≤ s := by positivity
    linarith
  have hsL : (s:ℝ)+1 ≤ (B:ℝ)+s+1 := by have : (0:ℝ) ≤ B := by positivity
                                       linarith
  have hBL : (B:ℝ) ≤ (B:ℝ)+s+1 := by have : (0:ℝ) ≤ s := by positivity
                                     linarith
  have hH0 : 0 < H := by have := H_big hL hsL hHL; linarith
  have U0 : 0 < H^42 := by positivity
  have hhalf : ((n/2 : ℕ):ℝ) = H/2 := by
    have : n = 2*(n/2) := by rw [hn]; unfold HH; omega
    have : (n:ℝ) = 2*((n/2:ℕ):ℝ) := by exact_mod_cast this
    rw [hHd]; linarith
  let P : Fin s → ℝ := fun i => (pz s B i : ℝ)/H^42
  let W : Fin s → ℝ := fun i => (wz s B i : ℝ)/H^42
  let G : Fin s → ℝ := fun i => (Gg s B i : ℝ)/H^42
  let ξ : Fin s → ℝ := fun i => (xx s a B i : ℝ)/H^42
  let e : ℝ := (ee s B : ℝ)/H^42
  have hW : ∀ r : Fin s, W r = 1 + 1/H^6*H*q s r := by
    intro r
    have h1 : ((2*s+1-(r:ℕ) : ℕ):ℝ) = 2*s+1-r := by rw [Nat.cast_sub (by have := r.2; omega)]; push_cast; ring
    simp only [W, wz]; rw [← hn]; push_cast; rw [h1, hhalf, ← hHd]; unfold q; field_simp
  have hP : ∀ r : Fin s, P r = 1 + 1/H^6*(H*q s r + (r+1)) := by
    intro r
    have : P r = W r + 1/H^6*(r+1) := by
      simp only [P, W, pz]; rw [← hn]; push_cast; rw [← hHd]; field_simp
    rw [this, hW]; ring
  have he : e = s + 1 + 1/H + 1/H^20*B := by
    simp only [e, ee, E0]; rw [← hn]; push_cast; rw [← hHd]; field_simp
  have hPp : ∀ u, (∑ t, if t ≤ u then P t else 0) = (Pp s B u : ℝ)/H^42 := by
    intro u; unfold Pp; push_cast; rw [sum_div]; refine sum_congr rfl fun t _ => ?_; split_ifs; exacts [rfl, by rw [zero_div]]
  have hG : ∀ u, G u = ∑ r, if u ≤ r then W r else 0 := by
    intro u; simp only [G]; unfold Gg; push_cast; rw [sum_div]; refine sum_congr rfl fun t _ => ?_; split_ifs; exacts [rfl, by rw [zero_div]]
  -- division with remainder
  have hN : ∀ u, HH s B^44 * (a u)^2 ≤ 2 * (E0 s B - Pp s B u) * HH s B^22 * a u := by
    intro u
    have h1 := Pp_le (B := B) u
    have h2 : a u ≤ n := by
      have := single_le_sum (fun r _ => Nat.zero_le (a r)) (mem_univ u); rw [hB] at this; omega
    rw [← hn] at h1 ⊢
    have h3 : n^42 ≤ E0 s B - Pp s B u := by omega
    calc n^44*(a u)^2 = n^44 * a u * a u := by ring
      _ ≤ n^44 * a u * n := Nat.mul_le_mul_left _ h2
      _ = n^45 * a u := by ring
      _ ≤ n^64 * a u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
      _ = n^42 * n^22 * a u := by ring
      _ ≤ (E0 s B - Pp s B u) * n^22 * a u := by gcongr
      _ ≤ _ := by gcongr; omega
  have hGp : ∀ u, 0 < Gg s B u := by
    intro u
    refine lt_of_lt_of_le ?_ (single_le_sum (fun r _ => Nat.zero_le (if u ≤ r then wz s B r else 0)) (mem_univ u))
    simp only [le_refl, if_true, wz]
    exact Nat.add_pos_left (Nat.pow_pos (by rw [← hn]; omega)) _
  let θ : Fin s → ℝ := fun u => (((2 * (E0 s B - Pp s B u) * HH s B^22 * a u - HH s B^44 * (a u)^2) % (2 * Gg s B u) : ℕ) : ℝ)/(2*H^84)
  have hθ : ∀ u, 0 ≤ θ u ∧ θ u ≤ G u * (1/H^42) := by
    intro u
    refine ⟨by positivity, ?_⟩
    have h1 := (Nat.mod_lt (2 * (E0 s B - Pp s B u) * HH s B^22 * a u - HH s B^44 * (a u)^2) (show 0 < 2 * Gg s B u by have := hGp u; omega)).le
    have h2 : (((2 * (E0 s B - Pp s B u) * HH s B^22 * a u - HH s B^44 * (a u)^2) % (2 * Gg s B u) : ℕ) : ℝ) ≤ 2 * (Gg s B u : ℝ) := by exact_mod_cast h1
    have h3 : G u * (1/H^42) = 2 * (Gg s B u : ℝ)/(2*H^84) := by simp only [G]; field_simp
    rw [h3]; exact div_le_div_of_nonneg_right h2 (by positivity)
  have hξ : ∀ u, ξ u * G u = 1/H^20 * a u * (s + 1 + 1/H - ∑ t, if t ≤ u then P t else 0) - (1/H^20)^2 * (a u:ℝ)^2/2 - θ u := by
    intro u
    have h1 := Nat.div_add_mod (2 * (E0 s B - Pp s B u) * HH s B^22 * a u - HH s B^44 * (a u)^2) (2 * Gg s B u)
    have h2 : (2 * (Gg s B u:ℝ)) * (xx s a B u) + θ u * (2*H^84) = 2 * ((E0 s B:ℝ) - Pp s B u) * H^22 * a u - H^44 * (a u:ℝ)^2 := by
      have e1 : θ u * (2*H^84) = (((2 * (E0 s B - Pp s B u) * HH s B^22 * a u - HH s B^44 * (a u)^2) % (2 * Gg s B u) : ℕ) : ℝ) :=
        div_mul_cancel₀ _ (by positivity)
      have h3 := congrArg (Nat.cast (R := ℝ)) h1
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hN u)] at h3
      rw [e1, show (xx s a B u : ℝ) = (((2 * (E0 s B - Pp s B u) * HH s B^22 * a u - HH s B^44 * (a u)^2) / (2 * Gg s B u) : ℕ) : ℝ) from rfl]
      have h4 : ((E0 s B - Pp s B u : ℕ) : ℝ) = (E0 s B:ℝ) - Pp s B u := Nat.cast_sub (by have := Pp_le (B := B) u; omega)
      rw [← hn] at h3 ⊢
      push_cast at h3 ⊢
      rw [h4, ← hHd] at h3
      linarith
    have hE : (E0 s B:ℝ) = (s+1)*H^42 + H^41 := by unfold E0; rw [← hn]; push_cast; rw [← hHd]
    rw [hE] at h2
    rw [hPp]
    have h5 : θ u = (2 * (((s+1)*H^42 + H^41:ℝ) - Pp s B u) * H^22 * a u - H^44 * (a u:ℝ)^2 - (2 * (Gg s B u:ℝ)) * (xx s a B u))/(2*H^84) := by
      rw [eq_div_iff (by positivity)]; linarith
    rw [h5]; simp only [ξ, G]; field_simp; ring
  -- cost of a list
  let Y : ℝ := ∑ j, (ww s a B j : ℝ)/H^42
  have hcost : ∀ g : Fin s → Fin s × Bool, Function.Injective g →
      (cost (pp s a B) (ww s a B) (ee s B) (List.ofFn g) : ℝ) = H^84 * (Φ e (fun r => (pp s a B (g r) : ℝ)/H^42) (fun r => (ww s a B (g r) : ℝ)/H^42) + e * Y) := by
    intro g hg
    have h1 : (∑ j ∈ univ.filter (fun j => j ∉ List.ofFn g), (ww s a B j:ℝ)) = ∑ j, (ww s a B j:ℝ) - ∑ r, (ww s a B (g r):ℝ) := by
      rw [eq_sub_iff_add_eq, ← sum_filter_add_sum_filter_not univ (fun j => j ∉ List.ofFn g)]
      congr 1
      have : univ.filter (fun j => ¬ (j ∉ List.ofFn g)) = univ.map ⟨g, hg⟩ := by ext j; simp [List.mem_ofFn]
      rw [this, sum_map]; rfl
    unfold cost
    rw [comp_ofFn]; push_cast; rw [h1]
    simp only [zero_add]
    have h2 : Φ e (fun r => (pp s a B (g r) : ℝ)/H^42) (fun r => (ww s a B (g r) : ℝ)/H^42) =
        ((∑ r, (ww s a B (g r):ℝ) * ∑ u, if u ≤ r then (pp s a B (g u):ℝ) else 0) - ee s B * ∑ r, (ww s a B (g r):ℝ))/H^84 := by
      unfold Φ
      rw [mul_sum, ← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun r _ => ?_
      have : (∑ u, if u ≤ r then (pp s a B (g u):ℝ)/H^42 else 0) = (∑ u, if u ≤ r then (pp s a B (g u):ℝ) else 0)/H^42 := by
        rw [sum_div]; refine sum_congr rfl fun u _ => ?_; split_ifs; exacts [rfl, by rw [zero_div]]
      rw [this]; simp only [e]; field_simp
    rw [h2]; simp only [Y, e]; rw [← sum_div]; field_simp; ring
  have hF0 : (F0 s a B : ℝ) = H^84 * (Φ e P W + e * Y) := by
    have h1 := hcost (fun r => (r, false)) (fun a b h => by simpa using h)
    have h2 : (fun r : Fin s => (pp s a B (r, false) : ℝ)/H^42) = P := by funext r; simp only [pp, P, Bool.false_eq_true, if_false, add_zero]
    have h3 : (fun r : Fin s => (ww s a B (r, false) : ℝ)/H^42) = W := by funext r; simp only [ww, W, Bool.false_eq_true, if_false, add_zero]
    rw [h2, h3] at h1
    rw [← h1, F0_eq]
  -- the threshold
  have hK : (KK s a B : ℝ) = F0 s a B + H^44/4 - H^44/2*B^2 := by
    have h1 : n^44/2 * B^2 ≤ F0 s a B := by
      have h2 : wz s B ⟨0, hs⟩ * Pp s B ⟨0, hs⟩ ≤ F0 s a B := by
        unfold F0
        exact (single_le_sum (f := fun r => wz s B r * Pp s B r) (fun r _ => Nat.zero_le _) (mem_univ _)).trans (Nat.le_add_right _ _)
      have h3 : n^42 ≤ wz s B ⟨0, hs⟩ := by unfold wz; rw [← hn]; exact Nat.le_add_right _ _
      have h4 : wz s B ⟨0, hs⟩ ≤ Pp s B ⟨0, hs⟩ := by
        refine le_trans ?_ (single_le_sum (fun r _ => Nat.zero_le (if r ≤ (⟨0, hs⟩ : Fin s) then pz s B r else 0)) (mem_univ (⟨0, hs⟩ : Fin s)))
        rw [if_pos le_rfl]; exact Nat.le_add_right _ _
      refine le_trans ?_ ((Nat.mul_le_mul h3 (h3.trans h4)).trans h2)
      calc _ ≤ n^44 * n^2 := Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.pow_le_pow_left (by omega) 2)
        _ = n^46 := by ring
        _ ≤ n^84 := Nat.pow_le_pow_right (by omega) (by norm_num)
        _ = _ := by ring
    have h4 : 4 ∣ n^44 := dvd_pow (by rw [hn]; unfold HH; exact ⟨16*(B+s+1)^2, by ring⟩) (by norm_num)
    have h5 : 2 ∣ n^44 := dvd_trans (by norm_num) h4
    unfold KK; rw [← hn, Nat.cast_sub (by omega)]; push_cast [Nat.cast_div_charZero h4, Nat.cast_div_charZero h5]; rw [← hHd]
  have haR : ∑ r, (a r:ℝ) = 2*B := by exact_mod_cast hB
  -- schedules with one job of each index
  have good : ∀ b : Fin s → Bool, (cost (pp s a B) (ww s a B) (ee s B) (List.ofFn fun r => (r, b r)) ≤ KK s a B ↔ ∑ r, (if b r then a r else 0) = B) := by
    intro b
    have h1 := hcost (fun r => (r, b r)) (fun a b h => by simp only [Prod.mk.injEq] at h; exact h.1)
    let β : Fin s → ℝ := fun r => if b r then 1 else 0
    have h2 : (fun r : Fin s => (pp s a B (r, b r) : ℝ)/H^42) = fun r => P r + β r * ξ r := by
      funext r; simp only [pp, P, β, ξ]; push_cast; split_ifs <;> simp only [Nat.cast_zero, add_zero, zero_mul, one_mul, add_div]
    have h3 : (fun r : Fin s => (ww s a B (r, b r) : ℝ)/H^42) = fun r => W r + β r * (1/H^20 * a r) := by
      funext r; simp only [ww, W, β]; rw [← hn]; push_cast; rw [← hHd]; split_ifs <;> simp [add_div]; field_simp
    rw [h2, h3] at h1
    have h4 := near hL hsL (by positivity) hBL hHL rfl rfl hs he (fun r => (a r:ℝ)) β ξ θ (fun r => by exact_mod_cast ha r) haR
      (fun r => by simp only [β]; split_ifs <;> simp) P W G hP hW hG hθ hξ
    have h5 : ∑ r, β r * (a r:ℝ) = ((∑ r, (if b r then a r else 0) : ℕ):ℝ) := by
      push_cast; refine sum_congr rfl fun r _ => ?_; simp only [β]; split_ifs <;> simp
    rw [h5] at h4
    generalize ∑ r, (if b r then a r else 0) = X at *
    rw [abs_lt] at h4
    have h6 : (cost (pp s a B) (ww s a B) (ee s B) (List.ofFn fun r => (r, b r)) : ℝ) - F0 s a B = H^84 * (Φ e (fun r => P r + β r * ξ r) (fun r => W r + β r * (1/H^20 * a r)) - Φ e P W) := by
      rw [h1, hF0]; ring
    have e44 : H^84 * (1/H^20)^2 = H^44 := by field_simp
    have h44 : 0 < H^44 := by positivity
    have h84 : 0 < H^84 := by positivity
    have u1 := mono h4.1 h84
    have u2 := mono h4.2 h84
    have f1 : H^84 * (Φ e (fun r => P r + β r * ξ r) (fun r => W r + β r * (1/H^20 * a r)) - Φ e P W - (1/H^20)^2 * (((X:ℝ) - B)^2/2 - B^2/2)) =
      (cost (pp s a B) (ww s a B) (ee s B) (List.ofFn fun r => (r, b r)) : ℝ) - F0 s a B - H^44 * (((X:ℝ) - B)^2/2 - B^2/2) := by
      rw [h6, ← e44]; ring
    have f2 : H^84 * ((1/H^20)^2/4) = H^44/4 := by rw [← e44]; ring
    have f3 : H^84 * -((1/H^20)^2/4) = -(H^44/4) := by rw [← e44]; ring
    rw [f1, f3] at u1; rw [f1, f2] at u2
    constructor
    · intro h
      have h' : (cost (pp s a B) (ww s a B) (ee s B) (List.ofFn fun r => (r, b r)) : ℝ) ≤ KK s a B := by exact_mod_cast h
      rw [hK] at h'
      by_contra hX
      have h7 : (X:ℤ) - B ≠ 0 := fun h => hX (by omega)
      have h8 : (1:ℤ) ≤ ((X:ℤ) - B)^2 := by have := Int.one_le_abs h7; rw [← sq_abs]; nlinarith
      have h9 : (1:ℝ) ≤ ((X:ℝ) - B)^2 := by exact_mod_cast h8
      nlinarith
    · intro hX
      have : (cost (pp s a B) (ww s a B) (ee s B) (List.ofFn fun r => (r, b r)) : ℝ) ≤ KK s a B := by
        rw [hK]; rw [hX] at u2; nlinarith
      exact_mod_cast this
  constructor
  · rintro ⟨l, ⟨hl1, hl2⟩, hl3⟩
    have hlen : l.length = s := by simp at hl2; omega
    obtain ⟨g, rfl⟩ : ∃ g : Fin s → Fin s × Bool, l = List.ofFn g := by
      exact ⟨fun i => l.get (i.cast hlen.symm), (List.ofFn_get l).symm.trans (List.ofFn_congr hlen _)⟩
    have hg : Function.Injective g := List.nodup_ofFn.mp hl1
    by_cases hid : ∀ r, (g r).1 = r
    · have e1 : g = fun r => (r, (g r).2) := by funext r; exact Prod.ext (hid r) rfl
      rw [e1] at hl3
      have := (good fun r => (g r).2).mp hl3
      exact ⟨univ.filter fun r => (g r).2 = true, by rw [sum_filter]; exact this⟩
    · exfalso
      push Not at hid
      have h1 := far hL hsL (by positivity) hBL hHL rfl rfl he (fun r => (g r).1) hid
        (fun r => if (g r).2 then ξ (g r).1 else 0) (fun r => if (g r).2 then (a (g r).1:ℝ) else 0)
        (fun r => by split_ifs; exacts [by positivity, le_rfl]) (fun r => by split_ifs; exacts [by positivity, le_rfl])
        (fun r => by
          have : (a (g r).1:ℝ) ≤ 2*B := by rw [← haR]; exact single_le_sum (f := fun r => (a r:ℝ)) (fun r _ => by positivity) (mem_univ _)
          split_ifs; exacts [this, by positivity])
      have h2 : (fun r : Fin s => (pp s a B (g r) : ℝ)/H^42) = fun r => 1 + (1/H^6*(H*q s (g r).1 + (((g r).1 : ℕ)+1)) + if (g r).2 then ξ (g r).1 else 0) := by
        funext r; rw [← add_assoc, ← hP]; simp only [pp, P, ξ]; push_cast; split_ifs <;> simp only [Nat.cast_zero, add_zero, zero_mul, one_mul, add_div]
      have h3 : (fun r : Fin s => (ww s a B (g r) : ℝ)/H^42) = fun r => 1 + (1/H^6*H*q s (g r).1 + 1/H^20 * if (g r).2 then (a (g r).1:ℝ) else 0) := by
        funext r; rw [← add_assoc, ← hW]; simp only [ww, W]; rw [← hn]; push_cast; rw [← hHd]; split_ifs <;> simp [add_div]; field_simp
      have h4 := hcost g hg
      rw [h2, h3] at h4
      have h5 : (cost (pp s a B) (ww s a B) (ee s B) (List.ofFn g) : ℝ) ≤ KK s a B := by exact_mod_cast hl3
      rw [hK, hF0, h4] at h5
      have h6 : P = fun r : Fin s => 1 + 1/H^6*(H*q s r + (r+1)) := funext hP
      have h7 : W = fun r : Fin s => 1 + 1/H^6*H*q s r := funext hW
      rw [h6, h7] at h5
      have h84 : 0 < H^84 := by positivity
      have h8 := mono h1 h84
      have h9 : (1:ℝ) ≤ (B:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hB1)
      have h10 : H^44/4 ≤ H^44/2*B^2 := by have : 0 < H^44 := by positivity
                                           nlinarith
      linarith
  · rintro ⟨T, hT⟩
    refine ⟨List.ofFn fun r => (r, decide (r ∈ T)), ⟨List.nodup_ofFn.mpr fun a b h => by simp only [Prod.mk.injEq] at h; exact h.1, by simp; omega⟩, ?_⟩
    rw [good]; simp [← hT, sum_ite_mem]

/-- all processing times are positive -/
theorem pp_pos (j) : 0 < pp s a B j := by
  have h : 0 < HH s B := by have := HH_ge (s := s) (B := B); omega
  unfold pp pz wz; have := Nat.pow_pos (n := 42) h; omega

/-- every number of the instance is at most a fixed power of `H = 64(B+s+1)²`, so it has polynomially many digits -/
theorem numbers_small (hB : ∑ i, a i = 2*B) :
    (∀ j, pp s a B j ≤ HH s B^70 ∧ ww s a B j ≤ HH s B^70) ∧ ee s B ≤ HH s B^70 ∧ KK s a B ≤ HH s B^120 := by
  have g := HH_ge (s := s) (B := B)
  have hz : ∀ t : Fin s, pz s B t ≤ HH s B^42 + HH s B^38 := fun t => by
    have := small (B := B) t; unfold pz wz; omega
  have hz' : ∀ t : Fin s, wz s B t ≤ HH s B^42 + HH s B^38 := fun t => (Nat.le_add_right _ _).trans (hz t)
  have ha : ∀ i, a i ≤ HH s B := fun i => by
    have := single_le_sum (fun r _ => Nat.zero_le (a r)) (mem_univ i); omega
  have hP : ∀ i : Fin s, Pp s B i ≤ E0 s B := fun i => by have := Pp_le (B := B) i; omega
  have hE : E0 s B ≤ (s+1) * HH s B^42 + HH s B^41 := le_rfl
  have hx : ∀ i, xx s a B i ≤ 2 * E0 s B * HH s B^22 * a i := fun i =>
    (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans (by gcongr; exact Nat.sub_le _ _))
  have hKK : KK s a B ≤ F0 s a B + HH s B^44 := by unfold KK; omega
  have hF : F0 s a B ≤ s * ((HH s B^42 + HH s B^38) * E0 s B) + ee s B * (s * (HH s B^42 + HH s B^38 + HH s B^22 * HH s B)) := by
    unfold F0
    refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ ?_)
    · refine (sum_le_card_nsmul univ _ _ fun r _ => Nat.mul_le_mul (hz' r) (hP r)).trans ?_; simp
    · refine (sum_le_card_nsmul univ _ _ fun r _ => Nat.add_le_add (hz' r) (Nat.mul_le_mul_left _ (ha r))).trans ?_; simp
  have hw : ∀ j, ww s a B j ≤ wz s B j.1 + HH s B^22 * a j.1 := fun j => by unfold ww; split_ifs <;> omega
  have hpp : ∀ j, pp s a B j ≤ pz s B j.1 + xx s a B j.1 := fun j => by unfold pp; split_ifs <;> omega
  have hee : ee s B = E0 s B + HH s B^22 * B := rfl
  generalize HH s B = n at *
  have n1 : 1 ≤ n := by omega
  have pw : ∀ i j, i ≤ j → n^i ≤ n^j := fun i j h => Nat.pow_le_pow_right n1 h
  have up : ∀ i j, j = i+1 → 64 * n^i ≤ n^j := fun i j h => by rw [h, pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hE2 : E0 s B ≤ n^43 := by
    have h1 : (s+1) * n^42 ≤ n * n^42 := Nat.mul_le_mul_right _ (by omega)
    have h2 : 64*((s+1) * n^42) ≤ n * n^42 := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have h3 := up 41 42 rfl; have h4 := up 42 43 rfl
    have h5 : n * n^42 = n^43 := by ring
    omega
  have hee2 : ee s B ≤ n^44 := by
    have h1 : n^22 * B ≤ n^22 * n := Nat.mul_le_mul_left _ (by omega)
    have h2 : n^22 * n = n^23 := by ring
    have h3 := pw 23 43 (by norm_num); have h4 := up 43 44 rfl
    omega
  have hz2 : n^42 + n^38 ≤ n^43 := by have := pw 38 42 (by norm_num); have := up 42 43 rfl; omega
  have hsn : s ≤ n := by omega
  refine ⟨fun j => ⟨?_, ?_⟩, hee2.trans (pw _ _ (by norm_num)), ?_⟩
  · have h1 : xx s a B j.1 ≤ n^68 := by
      refine (hx _).trans ?_
      calc 2 * E0 s B * n^22 * a j.1 ≤ n * n^43 * n^22 * n := by gcongr; omega; exact ha _
        _ = n^67 := by ring
        _ ≤ _ := pw _ _ (by norm_num)
    have h2 := (hz j.1).trans hz2; have h3 := pw 43 68 (by norm_num); have h4 := up 68 69 rfl; have h5 := pw 69 70 (by norm_num)
    have h7 := hpp j; omega
  · have h1 : n^22 * a j.1 ≤ n^23 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (ha _)
    have h2 := (hz' j.1).trans hz2; have h3 := pw 43 68 (by norm_num); have h6 := pw 23 68 (by norm_num); have h4 := up 68 69 rfl; have h5 := pw 69 70 (by norm_num)
    have h7 := hw j
    omega
  · have h1 : s * ((n^42 + n^38) * E0 s B) ≤ n * (n^43 * n^43) := by gcongr
    have h0 : n^42 + n^38 + n^22 * n ≤ n^44 := by
      have h2 : n^22 * n = n^23 := by ring
      have := pw 23 43 (by norm_num); have := up 43 44 rfl; omega
    have h2 : ee s B * (s * (n^42 + n^38 + n^22 * n)) ≤ n^44 * (n * n^44) := by gcongr
    have h3 : n * (n^43 * n^43) = n^87 := by ring
    have h4 : n^44 * (n * n^44) = n^89 := by ring
    have h5 := pw 87 118 (by norm_num); have h6 := pw 89 118 (by norm_num); have h7 := pw 44 118 (by norm_num); have h8 := up 118 119 rfl; have h9 := pw 119 120 (by norm_num)
    omega

end Instance
/-! ### The dynamic program -/

section DP
variable {ι : Type*} [DecidableEq ι] (p w : ι → ℕ) (e : ℕ)

/-- `dp L k t`: least cost when the jobs of `L` are still to be handled, exactly `k` of them must be rejected, and the machine is free from time `t`.
Only suffixes of the job list, `k ≤ n` and `t ≤ ∑ p` occur, so the table has at most `(n+1)(k+1)(∑ p + 1)` entries. -/
def dp : List ι → ℕ → ℕ → WithTop ℕ
  | [], 0, _ => 0
  | [], _+1, _ => ⊤
  | i :: L, 0, t => ((w i * (t + p i) : ℕ) : WithTop ℕ) + dp L 0 (t + p i)
  | i :: L, k+1, t => min (((w i * (t + p i) : ℕ) : WithTop ℕ) + dp L (k+1) (t + p i)) (((e * w i : ℕ) : WithTop ℕ) + dp L k t)

/-- moving a job with the best ratio to the front does not increase the cost -/
lemma to_front (i : ι) (v : List ι) : ∀ (u : List ι) (t : ℕ), (∀ b ∈ u, p i * w b ≤ p b * w i) → comp p w t (i :: (u ++ v)) ≤ comp p w t (u ++ i :: v) := by
  intro u
  induction u with
  | nil => intro t _; exact le_rfl
  | cons b u ih =>
    intro t h
    have h1 := ih (t + p b) fun c hc => h c (by simp [hc])
    have h2 := h b (by simp)
    simp only [List.cons_append, comp] at h1 ⊢
    rw [show t + p i + p b = t + p b + p i by ring]
    nlinarith

lemma dp_le : ∀ (L : List ι), L.Nodup → L.Pairwise (fun i j => p i * w j ≤ p j * w i) → ∀ (k t : ℕ) (l : List ι), l.Nodup → l ⊆ L → l.length + k = L.length →
    dp p w e L k t ≤ ((comp p w t l + e * ((L.filter fun j => decide (j ∉ l)).map w).sum : ℕ) : WithTop ℕ) := by
  intro L
  induction L with
  | nil =>
    intro _ _ k t l _ hl hk
    have : l = [] := List.eq_nil_of_subset_nil hl
    subst this
    have : k = 0 := by simpa using hk
    subst this; simp [dp]
  | cons i L ih =>
    intro hn hp k t l ln ls lk
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hp1, hp⟩ := List.pairwise_cons.mp hp
    by_cases hil : i ∈ l
    · obtain ⟨u, v, rfl⟩ := List.append_of_mem hil
      have hn2 : i ∉ u ++ v ∧ (u ++ v).Nodup := by
        have := List.nodup_middle.mp ln; exact List.nodup_cons.mp this
      have hs : u ++ v ⊆ L := by
        intro x hx
        have h1 : x ∈ i :: L := ls (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
        rcases List.mem_cons.mp h1 with rfl | h
        · exact absurd hx hn2.1
        · exact h
      have h1 := to_front p w i v u t fun b hb => hp1 b (hs (by simp [hb]))
      have h2 := ih hn hp k (t + p i) (u ++ v) hn2.2 hs (by simp at lk ⊢; omega)
      have h3 : (i :: L).filter (fun j => decide (j ∉ u ++ i :: v)) = L.filter fun j => decide (j ∉ u ++ v) := by
        rw [List.filter_cons_of_neg (by simp)]
        refine List.filter_congr fun x hx => ?_
        have : x ≠ i := fun h => hi (h ▸ hx)
        simp [this]
      rw [h3]
      have h4 : dp p w e (i :: L) k t ≤ ((w i * (t + p i) : ℕ) : WithTop ℕ) + dp p w e L k (t + p i) := by
        cases k with
        | zero => exact le_rfl
        | succ k => exact min_le_left _ _
      refine h4.trans ((add_le_add_right h2 _).trans ?_)
      simp only [comp] at h1
      rw [← Nat.cast_add]; exact Nat.cast_le.mpr (by omega)
    · have hs : l ⊆ L := fun x hx => (List.mem_cons.mp (ls hx)).resolve_left fun h => hil (h ▸ hx)
      have hle : l.length ≤ L.length := (List.subperm_of_subset ln hs).length_le
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at lk; omega⟩
      have h2 := ih hn hp k t l ln hs (by simp at lk; omega)
      refine (min_le_right _ _).trans ((add_le_add_right h2 _).trans ?_)
      rw [← Nat.cast_add, List.filter_cons_of_pos (by simpa using hil)]
      refine Nat.cast_le.mpr (le_of_eq ?_)
      simp only [List.map_cons, List.sum_cons]; ring

lemma dp_attained : ∀ (L : List ι), L.Nodup → ∀ (k t : ℕ), k ≤ L.length → ∃ l : List ι, l.Nodup ∧ l ⊆ L ∧ l.length + k = L.length ∧
    dp p w e L k t = ((comp p w t l + e * ((L.filter fun j => decide (j ∉ l)).map w).sum : ℕ) : WithTop ℕ) := by
  intro L
  induction L with
  | nil => intro _ k t hk; have : k = 0 := by simpa using hk
           subst this; exact ⟨[], by simp, by simp, by simp, by simp [dp, comp]⟩
  | cons i L ih =>
    intro hn k t hk
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    -- run `i` first
    have A : k ≤ L.length → ∃ l : List ι, l.Nodup ∧ l ⊆ i :: L ∧ l.length + k = (i :: L).length ∧
        ((w i * (t + p i) : ℕ) : WithTop ℕ) + dp p w e L k (t + p i) = ((comp p w t l + e * (((i :: L).filter fun j => decide (j ∉ l)).map w).sum : ℕ) : WithTop ℕ) := by
      intro hk
      obtain ⟨l, l1, l2, l3, l4⟩ := ih hn k (t + p i) hk
      refine ⟨i :: l, List.nodup_cons.mpr ⟨fun h => hi (l2 h), l1⟩, List.cons_subset_cons _ l2, by simp; omega, ?_⟩
      have h3 : (i :: L).filter (fun j => decide (j ∉ i :: l)) = L.filter fun j => decide (j ∉ l) := by
        rw [List.filter_cons_of_neg (by simp)]
        refine List.filter_congr fun x hx => ?_
        have : x ≠ i := fun h => hi (h ▸ hx)
        simp [this]
      rw [l4, h3, ← Nat.cast_add]; simp only [comp]; congr 1; ring
    -- reject `i`
    have C : ∀ k', k = k' + 1 → ∃ l : List ι, l.Nodup ∧ l ⊆ i :: L ∧ l.length + k = (i :: L).length ∧
        ((e * w i : ℕ) : WithTop ℕ) + dp p w e L k' t = ((comp p w t l + e * (((i :: L).filter fun j => decide (j ∉ l)).map w).sum : ℕ) : WithTop ℕ) := by
      rintro k' rfl
      obtain ⟨l, l1, l2, l3, l4⟩ := ih hn k' t (by simp at hk; omega)
      refine ⟨l, l1, fun x hx => List.mem_cons_of_mem _ (l2 hx), by simp; omega, ?_⟩
      rw [l4, List.filter_cons_of_pos (by simpa using fun h => hi (l2 h)), ← Nat.cast_add]
      simp only [List.map_cons, List.sum_cons]; congr 1; ring
    cases k with
    | zero => exact A (Nat.zero_le _)
    | succ k =>
      obtain ⟨l, l1, l2, l3, l4⟩ := C k rfl
      by_cases hk2 : k + 1 ≤ L.length
      · rcases min_choice (((w i * (t + p i) : ℕ) : WithTop ℕ) + dp p w e L (k+1) (t + p i)) (((e * w i : ℕ) : WithTop ℕ) + dp p w e L k t) with h | h
        · obtain ⟨l, l1, l2, l3, l4⟩ := A hk2
          exact ⟨l, l1, l2, l3, by rw [← l4]; exact h⟩
        · exact ⟨l, l1, l2, l3, by rw [← l4]; exact h⟩
      · have top : ∀ (L : List ι) (k t : ℕ), L.length < k → dp p w e L k t = ⊤ := by
          intro L
          induction L with
          | nil => intro k t h; obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by simp at h; omega⟩
                   rfl
          | cons j L ih =>
            intro k t h
            obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by simp at h; omega⟩
            simp only [List.length_cons] at h
            simp [dp, ih (k+1) _ (by omega), ih k t (by omega)]
        refine ⟨l, l1, l2, l3, ?_⟩
        rw [← l4]; simp only [dp]; rw [top L (k+1) _ (by omega)]; simp

/-- **The dynamic program is correct.** If `L` lists all jobs by nondecreasing ratio `p/w`, then `dp L k 0` is the least cost of a schedule with exactly `k` rejections. -/
theorem dp_correct [Fintype ι] (L : List ι) (hn : L.Nodup) (hall : ∀ i, i ∈ L) (hp : L.Pairwise fun i j => p i * w j ≤ p j * w i) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    IsLeast {c : WithTop ℕ | ∃ l : List ι, IsSchedule k l ∧ c = (cost p w e l : ℕ)} (dp p w e L k 0) := by
  have hlen : L.length = Fintype.card ι := by
    rw [← List.toFinset_card_of_nodup hn, ← card_univ]; congr 1; ext; simp [hall]
  have hc : ∀ l : List ι, ((L.filter fun j => decide (j ∉ l)).map w).sum = ∑ j ∈ univ.filter (fun j => j ∉ l), w j := by
    intro l
    rw [← List.sum_toFinset _ (hn.filter _)]
    refine sum_congr ?_ fun _ _ => rfl
    ext; simp [hall]
  constructor
  · obtain ⟨l, l1, l2, l3, l4⟩ := dp_attained p w e L hn k 0 (by omega)
    exact ⟨l, ⟨l1, by omega⟩, by rw [l4, hc]; rfl⟩
  · rintro _ ⟨l, ⟨l1, l2⟩, rfl⟩
    have := dp_le p w e L hn hp k 0 l l1 (fun x _ => hall x) (by omega)
    rw [hc] at this; exact this

end DP

end KRej

#print axioms KRej.reduction
#print axioms KRej.pp_pos
#print axioms KRej.dp_correct
#print axioms KRej.numbers_small
