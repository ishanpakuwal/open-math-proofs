import Mathlib

section
open Finset
namespace DistinctSites

section Finite
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Eq. (46): `m i j` is the message sent from `i` to its neighbour `j`. -/
def IsCavity (m : V → V → ℝ) : Prop :=
  ∀ i j, G.Adj i j → m i j = ((G.degree i : ℝ) - ∑ l ∈ (G.neighborFinset i).erase j, m l i)⁻¹

/-- Eq. (50): the prefactor `B` in `S(n) = B n`. -/
noncomputable def prefactor (m : V → V → ℝ) : ℝ :=
  (∑ j, ((G.degree j : ℝ) - ∑ i ∈ G.neighborFinset j, m i j)) / ∑ j, (G.degree j : ℝ)

/-- The average degree. -/
noncomputable def avgDegree : ℝ := (∑ j, (G.degree j : ℝ)) / Fintype.card V

/-- Messages that are probabilities and are not the trivial solution `1` on any link. -/
def Nontrivial' (m : V → V → ℝ) : Prop := ∀ i j, G.Adj i j → 0 ≤ m i j ∧ m i j < 1

variable {G}

lemma sum_erase_one_sub (m : V → V → ℝ) {i j : V} (h : G.Adj i j) :
    (G.degree i : ℝ) - ∑ l ∈ (G.neighborFinset i).erase j, m l i
      = 1 + ∑ l ∈ (G.neighborFinset i).erase j, (1 - m l i) := by
  have hj : j ∈ G.neighborFinset i := by simpa using h
  have hc : (((G.neighborFinset i).erase j).card : ℝ) = G.degree i - 1 := by
    rw [card_erase_of_mem hj, G.card_neighborFinset_eq_degree]
    have : 1 ≤ G.degree i := by
      rw [← G.card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨j, hj⟩
    push_cast [Nat.cast_sub this]; ring
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hc]; ring

/-- Comparison: the escape probabilities `1 - m` lie below every positive super-solution. -/
theorem escape_le {m Y : V → V → ℝ} (hm : IsCavity G m) (h01 : Nontrivial' G m)
    (hY : ∀ i j, G.Adj i j → 0 < Y i j)
    (hs : ∀ i j, G.Adj i j →
      (∑ l ∈ (G.neighborFinset i).erase j, Y l i) /
        (1 + ∑ l ∈ (G.neighborFinset i).erase j, Y l i) ≤ Y i j) :
    ∀ i j, G.Adj i j → 1 - m i j ≤ Y i j := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, b, hab, hlt⟩ := hcon
  let S : Finset (V × V) := univ.filter fun p => G.Adj p.1 p.2
  obtain ⟨⟨i, j⟩, hij, hmax⟩ := S.exists_max_image (fun p => (1 - m p.1 p.2) / Y p.1 p.2)
    ⟨(a, b), by simp [S, hab]⟩
  have hij' : G.Adj i j := by simpa [S] using hij
  set θ := (1 - m i j) / Y i j with hθ
  have h1 : 1 < θ := lt_of_lt_of_le ((one_lt_div (hY a b hab)).mpr hlt)
    (hmax (a, b) (by simp [S, hab]))
  have hle : ∀ l ∈ (G.neighborFinset i).erase j, 1 - m l i ≤ θ * Y l i := by
    intro l hl
    have hl' : G.Adj l i := by
      have := mem_of_mem_erase hl; rw [SimpleGraph.mem_neighborFinset] at this; exact this.symm
    exact (div_le_iff₀ (hY l i hl')).mp (hmax (l, i) (by simp [S, hl']))
  have hadj : ∀ l ∈ (G.neighborFinset i).erase j, G.Adj l i := by
    intro l hl
    have := mem_of_mem_erase hl; rw [SimpleGraph.mem_neighborFinset] at this; exact this.symm
  set s := ∑ l ∈ (G.neighborFinset i).erase j, (1 - m l i) with hsdef
  set t := ∑ l ∈ (G.neighborFinset i).erase j, Y l i with htdef
  have hst : s ≤ θ * t := by rw [htdef, mul_sum]; exact sum_le_sum hle
  have hs0 : 0 ≤ s := sum_nonneg fun l hl => by have := (h01 l i (hadj l hl)).2; linarith
  have ht0 : 0 ≤ t := sum_nonneg fun l hl => (hY l i (hadj l hl)).le
  have he : 1 - m i j = s / (1 + s) := by
    rw [hm i j hij', sum_erase_one_sub m hij', ← hsdef]; field_simp; ring
  have hθY : θ * Y i j = 1 - m i j := by rw [hθ]; field_simp [(hY i j hij').ne']
  have hYt := hs i j hij'
  rw [← htdef] at hYt
  have hpos : 0 < 1 - m i j := by have := (h01 i j hij').2; linarith
  have hspos : 0 < s := by
    rcases hs0.lt_or_eq with h | h
    · exact h
    · rw [he, ← h] at hpos; simp at hpos
  have htpos : 0 < t := by nlinarith
  have k1 : θ * (t / (1 + t)) ≤ s / (1 + s) := by
    rw [← he, ← hθY]; exact mul_le_mul_of_nonneg_left hYt (by linarith)
  have k2 : s / (1 + s) ≤ θ * t / (1 + θ * t) := by
    rw [div_le_div_iff₀ (by linarith) (by nlinarith)]; nlinarith
  have k3 : θ * t / (1 + θ * t) < θ * (t / (1 + t)) := by
    rw [← mul_div_assoc]
    apply div_lt_div_of_pos_left (by nlinarith) (by linarith) (by nlinarith)
  linarith

/-- On every finite graph the non-trivial solution of (46) is unique. -/
theorem cavity_unique {m m' : V → V → ℝ} (hm : IsCavity G m) (h01 : Nontrivial' G m)
    (hm' : IsCavity G m') (h01' : Nontrivial' G m') : ∀ i j, G.Adj i j → m i j = m' i j := by
  have key : ∀ {m m' : V → V → ℝ}, IsCavity G m → Nontrivial' G m → IsCavity G m' →
      Nontrivial' G m' → ∀ i j, G.Adj i j → m' i j ≤ m i j := by
    intro m m' hm h01 hm' h01' i j hij
    have := escape_le (Y := fun i j => 1 - m' i j) hm h01
      (fun i j h => by have := (h01' i j h).2; linarith) (fun i j h => by
        have hs0 : 0 ≤ ∑ l ∈ (G.neighborFinset i).erase j, (1 - m' l i) :=
          sum_nonneg fun l hl => by
            have := mem_of_mem_erase hl; rw [SimpleGraph.mem_neighborFinset] at this
            have := (h01' l i this.symm).2; linarith
        apply le_of_eq
        rw [hm' i j h, sum_erase_one_sub m' h]; field_simp; ring) i j hij
    linarith
  intro i j h
  exact le_antisymm (key hm' h01' hm h01 i j h) (key hm h01 hm' h01' i j h)

/-- If every node has at least three links, the non-trivial solution exists. -/
theorem cavity_exists (h3 : ∀ v, 3 ≤ G.degree v) :
    ∃ m : V → V → ℝ, IsCavity G m ∧ Nontrivial' G m := by
  let F : (V → V → ℝ) → V → V → ℝ := fun m i j =>
    if G.Adj i j then ((G.degree i : ℝ) - ∑ l ∈ (G.neighborFinset i).erase j, m l i)⁻¹ else 0
  let u : ℕ → V → V → ℝ := fun n => F^[n] 0
  have hu : ∀ n, u (n + 1) = F (u n) := fun n => Function.iterate_succ_apply' _ _ _
  have den : ∀ m : V → V → ℝ, (∀ i j, m i j ≤ 1 / 2) → ∀ i j, G.Adj i j →
      2 ≤ (G.degree i : ℝ) - ∑ l ∈ (G.neighborFinset i).erase j, m l i := by
    intro m hm i j h
    rw [sum_erase_one_sub m h]
    have hj : j ∈ G.neighborFinset i := by simpa using h
    have hc : 2 ≤ ((G.neighborFinset i).erase j).card := by
      rw [card_erase_of_mem hj, G.card_neighborFinset_eq_degree]; have := h3 i; omega
    have : ((G.neighborFinset i).erase j).card • (1 / 2 : ℝ) ≤
        ∑ l ∈ (G.neighborFinset i).erase j, (1 - m l i) :=
      card_nsmul_le_sum _ _ _ fun l _ => by have := hm l i; linarith
    rw [nsmul_eq_mul] at this
    have hc' : (2 : ℝ) ≤ ((G.neighborFinset i).erase j).card := by exact_mod_cast hc
    linarith
  have hb : ∀ n i j, u n i j ≤ 1 / 2 := by
    intro n
    induction n with
    | zero => intro i j; simp [u]
    | succ n ih =>
      intro i j; rw [hu]
      by_cases h : G.Adj i j
      · simp only [F, h, ite_true]
        rw [one_div]; exact inv_anti₀ (by norm_num) (den _ ih i j h)
      · simp [F, h]
  have hmono : ∀ n i j, u n i j ≤ u (n + 1) i j := by
    intro n
    induction n with
    | zero =>
      intro i j; rw [hu]
      by_cases h : G.Adj i j
      · simp only [F, h, ite_true]
        have := den (u 0) (hb 0) i j h
        have h0 : u 0 i j = 0 := by simp [u]
        rw [h0]; positivity
      · simp [F, h, u]
    | succ n ih =>
      intro i j; rw [hu, hu]
      by_cases h : G.Adj i j
      · simp only [F, h, ite_true]
        apply inv_anti₀ (by have := den _ (hb (n + 1)) i j h; linarith)
        exact sub_le_sub_left (sum_le_sum fun l _ => ih l i) _
      · simp [F, h]
  have hlim : ∀ i j, ∃ x, Filter.Tendsto (fun n => u n i j) Filter.atTop (nhds x) := fun i j =>
    ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => hmono n i j)
      ⟨1 / 2, by rintro _ ⟨n, rfl⟩; exact hb n i j⟩⟩
  choose m hm using hlim
  have hm2 : ∀ i j, m i j ≤ 1 / 2 := fun i j => le_of_tendsto' (hm i j) fun n => hb n i j
  have hm0 : ∀ i j, 0 ≤ m i j := fun i j => ge_of_tendsto' (hm i j) fun n => by
    have := (monotone_nat_of_le_succ fun n => hmono n i j) (Nat.zero_le n)
    simpa [u] using this
  refine ⟨m, fun i j h => ?_, fun i j _ => ⟨hm0 i j, by have := hm2 i j; linarith⟩⟩
  refine tendsto_nhds_unique ((Filter.tendsto_add_atTop_iff_nat 1).mpr (hm i j)) ?_
  have : (fun n => u (n + 1) i j) = fun n =>
      ((G.degree i : ℝ) - ∑ l ∈ (G.neighborFinset i).erase j, u n l i)⁻¹ := by
    funext n; rw [hu]; simp [F, h]
  rw [this]
  exact (tendsto_const_nhds.sub (tendsto_finsetSum _ fun l _ => hm l i)).inv₀
    (by have := den m hm2 i j h; linarith)

/-- Two kinds of nodes in a network: `false` has two links to its own kind and one across,
`true` has six links to its own kind and one across (3 and 7 links). -/
def TwoKinds (G : SimpleGraph V) [DecidableRel G.Adj] (t : V → Bool) : Prop :=
  ∀ v, ((G.neighborFinset v).filter fun w => t w = t v).card = (if t v then 6 else 2) ∧
    ((G.neighborFinset v).filter fun w => t w = !t v).card = 1

/-- A super-solution for the escape probabilities of such a network. -/
noncomputable def bd : Bool → Bool → ℝ
  | false, false => 147 / 250
  | false, true => 271 / 500
  | true, false => 104 / 125
  | true, true => 103 / 125

omit [DecidableEq V] in
lemma sum_kinds {t : V → Bool} (ht : TwoKinds G t) (v : V) (f : Bool → ℝ) :
    ∑ w ∈ G.neighborFinset v, f (t w) = (if t v then 6 else 2) * f (t v) + f (!t v) := by
  rw [← sum_filter_add_sum_filter_not _ (fun w => t w = t v)]
  have h1 : ∑ w ∈ (G.neighborFinset v).filter (fun w => t w = t v), f (t w)
      = (if t v then 6 else 2) * f (t v) := by
    rw [sum_congr rfl (g := fun _ => f (t v)) (fun w hw => by rw [(mem_filter.mp hw).2]),
      sum_const, (ht v).1, nsmul_eq_mul]
    split_ifs <;> norm_num
  have h2 : ∑ w ∈ (G.neighborFinset v).filter (fun w => ¬ t w = t v), f (t w) = f (!t v) := by
    have : (G.neighborFinset v).filter (fun w => ¬ t w = t v)
        = (G.neighborFinset v).filter (fun w => t w = !t v) :=
      filter_congr fun w _ => by cases t w <;> cases t v <;> simp
    rw [this, sum_congr rfl (g := fun _ => f (!t v)) (fun w hw => by rw [(mem_filter.mp hw).2]),
      sum_const, (ht v).2, one_smul]
  rw [h1, h2]

omit [DecidableEq V] in
lemma degree_kinds {t : V → Bool} (ht : TwoKinds G t) (v : V) :
    (G.degree v : ℝ) = if t v then 7 else 3 := by
  have := sum_kinds ht v (fun _ => 1)
  rw [sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul] at this
  rw [mul_one, mul_one] at this; rw [this]; split_ifs <;> norm_num

omit [DecidableEq V] in
/-- Equal numbers of the two kinds, because the links across form a perfect matching. -/
lemma card_kinds {t : V → Bool} (ht : TwoKinds G t) :
    ∑ v, (if t v then (1 : ℝ) else -1) = 0 := by
  have h1 : ∑ v, ∑ w ∈ G.neighborFinset v, (if t v ∧ !t w then (1 : ℝ) else 0)
      = ∑ v, ∑ w ∈ G.neighborFinset v, (if !t v ∧ t w then (1 : ℝ) else 0) := by
    simp only [SimpleGraph.neighborFinset_eq_filter, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    by_cases h : G.Adj v w
    · simp [h, h.symm, and_comm]
    · have h' : ¬ G.Adj w v := fun k => h k.symm
      simp [h, h']
  have h2 : ∀ v, ∑ w ∈ G.neighborFinset v, (if t v ∧ !t w then (1 : ℝ) else 0)
      = if t v then 1 else 0 := by
    intro v
    rw [sum_kinds ht v (fun b => if t v ∧ !b then (1 : ℝ) else 0)]
    cases t v <;> simp
  have h3 : ∀ v, ∑ w ∈ G.neighborFinset v, (if !t v ∧ t w then (1 : ℝ) else 0)
      = if t v then 0 else 1 := by
    intro v
    rw [sum_kinds ht v (fun b => if !t v ∧ b then (1 : ℝ) else 0)]
    cases t v <;> simp
  rw [sum_congr rfl fun v _ => h2 v, sum_congr rfl fun v _ => h3 v] at h1
  rw [← sub_eq_zero, ← sum_sub_distrib] at h1
  rw [← h1]; exact sum_congr rfl fun v _ => by cases t v <;> simp

/-- The conjectured bound fails for every network of this kind. -/
theorem twoKinds_violates [Nonempty V] {t : V → Bool} (ht : TwoKinds G t) {m : V → V → ℝ}
    (hm : IsCavity G m) (h01 : Nontrivial' G m) :
    avgDegree G = 5 ∧ prefactor G m ≤ 3747 / 5000 ∧
      prefactor G m < (avgDegree G - 2) / (avgDegree G - 1) := by
  have hc : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hdeg : ∑ v, (G.degree v : ℝ) = 5 * Fintype.card V := by
    have : ∑ v, (G.degree v : ℝ) = ∑ v, (5 + 2 * (if t v then (1 : ℝ) else -1)) :=
      sum_congr rfl fun v _ => by rw [degree_kinds ht v]; split_ifs <;> norm_num
    rw [this, sum_add_distrib, ← mul_sum, card_kinds ht]; simp [mul_comm]
  have havg : avgDegree G = 5 := by rw [avgDegree, hdeg]; field_simp
  have hsup := escape_le (Y := fun i j => bd (t i) (t j)) hm h01
    (fun i j _ => by cases t i <;> cases t j <;> simp only [bd] <;> norm_num)
    (fun i j h => by
      have hj : j ∈ G.neighborFinset i := by simpa using h
      have : ∑ l ∈ (G.neighborFinset i).erase j, bd (t l) (t i)
          = (if t i then 6 else 2) * bd (t i) (t i) + bd (!t i) (t i) - bd (t j) (t i) := by
        rw [← sum_kinds ht i (fun b => bd b (t i)), ← add_sum_erase _ _ hj]; ring
      simp only [this]
      cases t i <;> cases t j <;> simp only [bd] <;> norm_num [bd])
  have hB : prefactor G m ≤ 3747 / 5000 := by
    rw [prefactor, hdeg, div_le_iff₀ (by positivity)]
    have : ∀ j, (G.degree j : ℝ) - ∑ i ∈ G.neighborFinset j, m i j
        ≤ 3747 / 1000 + (if t j then (1 : ℝ) else -1) * (5486 - 2008) / 2000 := by
      intro j
      have e : (G.degree j : ℝ) - ∑ i ∈ G.neighborFinset j, m i j
          = ∑ i ∈ G.neighborFinset j, (1 - m i j) := by
        rw [sum_sub_distrib, sum_const, G.card_neighborFinset_eq_degree]; simp
      rw [e]
      refine (sum_le_sum fun i hi => hsup i j ?_).trans ?_
      · rw [SimpleGraph.mem_neighborFinset] at hi; exact hi.symm
      · rw [sum_kinds ht j (fun b => bd b (t j))]
        cases t j <;> simp only [bd] <;> norm_num [bd]
    refine (sum_le_sum fun j _ => this j).trans ?_
    rw [sum_add_distrib]
    simp only [mul_div_assoc]
    rw [← sum_mul, card_kinds ht]; simp; linarith
  refine ⟨havg, hB, hB.trans_lt ?_⟩
  rw [havg]; norm_num

end Finite
end DistinctSites
end

section
open Finset
namespace DistinctSites

/-- `ZMod n` twice: a ring with links to the nearest neighbours, a ring with links to the first,
second and third neighbours, and a rung joining the two copies of each point. -/
def step (n : ℕ) : Bool → Finset (ZMod n)
  | false => {1, -1}
  | true => {1, -1, 2, -2, 3, -3}

lemma neg_mem_step (n : ℕ) (b : Bool) {d : ZMod n} (h : d ∈ step n b) : -d ∈ step n b := by
  cases b
  · simp only [step, mem_insert, mem_singleton] at h ⊢
    rcases h with h | h <;> simp [h]
  · simp only [step, mem_insert, mem_singleton] at h ⊢
    rcases h with h | h | h | h | h | h <;> simp [h]

def ladder (n : ℕ) (hn : 7 ≤ n) : SimpleGraph (Bool × ZMod n) where
  Adj u v := (u.1 = v.1 ∧ v.2 - u.2 ∈ step n u.1) ∨ (u.1 ≠ v.1 ∧ u.2 = v.2)
  symm := ⟨by
    rintro ⟨a, x⟩ ⟨b, y⟩ (⟨h, h'⟩ | ⟨h, h'⟩)
    · left
      simp only at h h' ⊢; subst h
      refine ⟨rfl, ?_⟩
      rw [← neg_sub]
      exact neg_mem_step n a h'
    · exact Or.inr ⟨h.symm, h'.symm⟩⟩
  loopless := ⟨by
    rintro ⟨a, x⟩ (⟨-, h⟩ | ⟨h, -⟩)
    · have h1 : ∀ k : ℕ, 0 < k → k < 7 → (k : ZMod n) ≠ 0 := fun k h0 h7 e => by
        rw [ZMod.natCast_eq_zero_iff] at e
        exact absurd (Nat.le_of_dvd h0 e) (by omega)
      have a1 := h1 1 (by norm_num) (by norm_num)
      have a2 := h1 2 (by norm_num) (by norm_num)
      have a3 := h1 3 (by norm_num) (by norm_num)
      push_cast at a1 a2 a3
      simp only [sub_self] at h
      cases a <;> simp only [step, mem_insert, mem_singleton, eq_comm (a := (0 : ZMod n)), neg_eq_zero] at h <;> tauto
    · exact h rfl⟩

instance (n : ℕ) (hn : 7 ≤ n) : DecidableRel (ladder n hn).Adj := fun u v => by
  unfold ladder; infer_instance

lemma card_step (n : ℕ) (hn : 7 ≤ n) (b : Bool) : (step n b).card = if b then 6 else 2 := by
  have h1 : ∀ k : ℕ, 0 < k → k < 7 → (k : ZMod n) ≠ 0 := fun k h0 h7 e => by
    rw [ZMod.natCast_eq_zero_iff] at e
    exact absurd (Nat.le_of_dvd h0 e) (by omega)
  have a1 := h1 1 (by norm_num) (by norm_num)
  have a2 := h1 2 (by norm_num) (by norm_num)
  have a3 := h1 3 (by norm_num) (by norm_num)
  have a4 := h1 4 (by norm_num) (by norm_num)
  have a5 := h1 5 (by norm_num) (by norm_num)
  have a6 := h1 6 (by norm_num) (by norm_num)
  push_cast at a1 a2 a3 a4 a5 a6
  have e : ∀ a b c : ZMod n, c ≠ 0 → (a - b = c ∨ b - a = c) → a ≠ b := by
    rintro a b c hc (h | h) rfl <;> simp at h <;> exact hc h.symm
  have p1 : (1 : ZMod n) ≠ -1 := e _ _ 2 a2 (by left; ring)
  cases b
  · simp only [step]; rw [card_pair p1]; simp
  · have p2 : (1 : ZMod n) ≠ 2 := e _ _ 1 a1 (by right; ring)
    have p3 : (1 : ZMod n) ≠ -2 := e _ _ 3 a3 (by left; ring)
    have p4 : (1 : ZMod n) ≠ 3 := e _ _ 2 a2 (by right; ring)
    have p5 : (1 : ZMod n) ≠ -3 := e _ _ 4 a4 (by left; ring)
    have q2 : (-1 : ZMod n) ≠ 2 := e _ _ 3 a3 (by right; ring)
    have q3 : (-1 : ZMod n) ≠ -2 := e _ _ 1 a1 (by left; ring)
    have q4 : (-1 : ZMod n) ≠ 3 := e _ _ 4 a4 (by right; ring)
    have q5 : (-1 : ZMod n) ≠ -3 := e _ _ 2 a2 (by left; ring)
    have r3 : (2 : ZMod n) ≠ -2 := e _ _ 4 a4 (by left; ring)
    have r4 : (2 : ZMod n) ≠ 3 := e _ _ 1 a1 (by right; ring)
    have r5 : (2 : ZMod n) ≠ -3 := e _ _ 5 a5 (by left; ring)
    have s4 : (-2 : ZMod n) ≠ 3 := e _ _ 5 a5 (by right; ring)
    have s5 : (-2 : ZMod n) ≠ -3 := e _ _ 1 a1 (by left; ring)
    have t5 : (3 : ZMod n) ≠ -3 := e _ _ 6 a6 (by left; ring)
    simp only [step]
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; tauto),
      card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; tauto),
      card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; tauto),
      card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; tauto),
      card_insert_of_notMem (by simp only [mem_singleton]; tauto), card_singleton]
    simp

lemma mem_nbr (n : ℕ) (hn : 7 ≤ n) [NeZero n] (u v : Bool × ZMod n) :
    v ∈ (ladder n hn).neighborFinset u ↔
      (u.1 = v.1 ∧ v.2 - u.2 ∈ step n u.1) ∨ (u.1 ≠ v.1 ∧ u.2 = v.2) := by
  rw [SimpleGraph.mem_neighborFinset]; rfl

theorem ladder_twoKinds (n : ℕ) (hn : 7 ≤ n) [NeZero n] :
    TwoKinds (ladder n hn) (fun v => v.1) := by
  rintro ⟨b, x⟩
  constructor
  · rw [← card_step n hn b, ← card_image_of_injective (step n b)
      (f := fun d => ((b, x + d) : Bool × ZMod n)) (fun d d' h => by simpa using h)]
    congr 1
    ext ⟨c, y⟩
    simp only [mem_filter, mem_nbr, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, h⟩ | ⟨h, -⟩, h'⟩
      · exact ⟨y - x, h, h'.symm, by ring⟩
      · exact absurd h'.symm h
    · rintro ⟨d, hd, rfl, rfl⟩
      exact ⟨Or.inl ⟨rfl, by simpa using hd⟩, rfl⟩
  · rw [card_eq_one]
    refine ⟨(!b, x), ?_⟩
    ext ⟨c, y⟩
    simp only [mem_filter, mem_nbr, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h, -⟩ | ⟨-, h⟩, h'⟩
      · subst h; cases b <;> simp at h'
      · exact ⟨h', h.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨Or.inr ⟨by cases b <;> simp, rfl⟩, rfl⟩

theorem ladder_connected (n : ℕ) (hn : 7 ≤ n) [NeZero n] : (ladder n hn).Connected := by
  have h1 : ∀ (b : Bool) (k : ℕ), (ladder n hn).Reachable (b, 0) (b, (k : ZMod n)) := by
    intro b k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans (SimpleGraph.Adj.reachable (Or.inl ⟨rfl, ?_⟩))
      cases b <;> simp [step]
  have h2 : ∀ v, (ladder n hn).Reachable (false, 0) v := by
    rintro ⟨b, x⟩
    have hx := h1 b x.val
    rw [ZMod.natCast_zmod_val] at hx
    refine SimpleGraph.Reachable.trans ?_ hx
    cases b
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (Or.inr ⟨by simp, rfl⟩)
  have : Nonempty (Bool × ZMod n) := ⟨(false, 0)⟩
  exact ⟨fun u v => (h2 u).symm.trans (h2 v)⟩

/-- **The conjecture fails for connected networks with correlated degrees.** For every `n ≥ 7`
there is a connected network with `2 n` nodes, half with 3 links and half with 7, on which the
cavity equations (46) have exactly one non-trivial solution, and its prefactor (50) is below
the value `(⟨k⟩ - 2) / (⟨k⟩ - 1) = 3 / 4` of the regular graph. -/
theorem conjecture_false (n : ℕ) (hn : 7 ≤ n) [NeZero n] :
    (ladder n hn).Connected ∧ Fintype.card (Bool × ZMod n) = 2 * n ∧
    avgDegree (ladder n hn) = 5 ∧
    (∃ m, IsCavity (ladder n hn) m ∧ Nontrivial' (ladder n hn) m) ∧
    ∀ m, IsCavity (ladder n hn) m → Nontrivial' (ladder n hn) m →
      prefactor (ladder n hn) m ≤ 3747 / 5000 ∧
      prefactor (ladder n hn) m <
        (avgDegree (ladder n hn) - 2) / (avgDegree (ladder n hn) - 1) := by
  have : Nonempty (Bool × ZMod n) := ⟨(false, 0)⟩
  have ht := ladder_twoKinds n hn
  obtain ⟨m, hm, h01⟩ := cavity_exists (G := ladder n hn) (fun v => by
    have := degree_kinds ht v
    have h3 : (3 : ℝ) ≤ ((ladder n hn).degree v : ℝ) := by rw [this]; split_ifs <;> norm_num
    exact_mod_cast h3)
  refine ⟨ladder_connected n hn, by simp [ZMod.card], (twoKinds_violates ht hm h01).1,
    ⟨m, hm, h01⟩, fun m' hm' h' => (twoKinds_violates ht hm' h').2⟩

end DistinctSites
end

section
open MeasureTheory Finset
namespace DistinctSites

/-- A degree distribution with finite, positive mean. -/
structure DegreeLaw where
  p : ℕ → ℝ
  nonneg : ∀ k, 0 ≤ p k
  total : HasSum p 1
  summable_mean : Summable fun k : ℕ => (k : ℝ) * p k
  mean_pos : 0 < ∑' k : ℕ, (k : ℝ) * p k

namespace DegreeLaw
variable (D : DegreeLaw)

noncomputable def mean : ℝ := ∑' k : ℕ, (k : ℝ) * D.p k

/-- Probability that the node at the end of a random link has `n` further links. -/
noncomputable def q (n : ℕ) : ℝ := (n + 1) * D.p (n + 1) / D.mean

/-- The right-hand side of Eq. (46) for a node with `n` other neighbours, so degree `n + 1`. -/
noncomputable def out (n : ℕ) (x : Fin n → ℝ) : ℝ := ((n + 1 : ℝ) - ∑ i, x i)⁻¹

/-- Eq. (46) in distribution, for a large random network with the given degrees and no
correlations: a random message, computed from independent random messages, has the same law. -/
def IsCavityLaw (μ : Measure ℝ) : Prop :=
  μ = Measure.sum fun n => ENNReal.ofReal (D.q n) •
    (Measure.pi fun _ : Fin n => μ).map (out n)

/-- A node belongs to an infinite cluster when not all incoming messages are `1`. -/
def inGiant (k : ℕ) : Set (Fin k → ℝ) := {x | ∃ i, x i ≠ 1}

/-- Fraction of nodes in the giant component. -/
noncomputable def giantNodes (μ : Measure ℝ) : ℝ :=
  ∑' k, D.p k * ∫ x, (inGiant k).indicator (fun _ => (1 : ℝ)) x ∂(Measure.pi fun _ : Fin k => μ)

/-- Sum of the degrees in the giant component, per node of the network. -/
noncomputable def giantDegrees (μ : Measure ℝ) : ℝ :=
  ∑' k, D.p k * ∫ x, (inGiant k).indicator (fun _ => (k : ℝ)) x ∂(Measure.pi fun _ : Fin k => μ)

/-- Average degree in the giant component. -/
noncomputable def giantMean (μ : Measure ℝ) : ℝ := D.giantDegrees μ / D.giantNodes μ

/-- Eq. (50) for the giant component. (Nodes outside it contribute `k - ∑ x = 0`.) -/
noncomputable def giantPrefactor (μ : Measure ℝ) : ℝ :=
  (∑' k, D.p k * ∫ x, ((k : ℝ) - ∑ i, x i) ∂(Measure.pi fun _ : Fin k => μ)) / D.giantDegrees μ

lemma q_nonneg (n : ℕ) : 0 ≤ D.q n :=
  div_nonneg (mul_nonneg (by positivity) (D.nonneg _)) D.mean_pos.le

lemma measurable_out (n : ℕ) : Measurable (out n) := by unfold out; fun_prop

variable {D} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Exchange of a sum over nodes and their links for a sum over links: on a random link the two
messages are independent. -/
theorem edge_exchange (hμ : D.IsCavityLaw μ) (h : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry h))
    {C : ℝ} (hC : ∀ a b, |h a b| ≤ C) :
    HasSum (fun k => D.p k * ∫ x : Fin k → ℝ,
        ∑ j, h (x j) (((k : ℝ) - ∑ i ∈ univ.erase j, x i)⁻¹) ∂(Measure.pi fun _ : Fin k => μ))
      (D.mean * ∫ b, ∫ a, h a b ∂μ ∂μ) := by
  set H : ℝ → ℝ := fun b => ∫ a, h a b ∂μ with hH
  have hHm : StronglyMeasurable H :=
    StronglyMeasurable.integral_prod_right' (f := fun z : ℝ × ℝ => h z.2 z.1)
      (hm.stronglyMeasurable.comp_measurable measurable_swap)
  have hHb : ∀ b, ‖H b‖ ≤ C := fun b => by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun a => h a b) (C := C)
      (Filter.Eventually.of_forall fun a => hC a b)
    simpa using this
  have hHi : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], Integrable H ν := fun ν _ =>
    Integrable.of_bound hHm.aestronglyMeasurable C (Filter.Eventually.of_forall hHb)
  have s1 : HasSum (fun n => ∫ b, H b ∂(ENNReal.ofReal (D.q n) •
      (Measure.pi fun _ : Fin n => μ).map (out n))) (∫ b, H b ∂μ) := by
    have h2 := hHi μ
    have hμ' : μ = _ := hμ
    rw [hμ'] at h2
    have := hasSum_integral_measure h2
    rwa [← hμ'] at this
  have s2 := s1.mul_left D.mean
  have key : ∀ n : ℕ, D.mean * ∫ b, H b ∂(ENNReal.ofReal (D.q n) •
      (Measure.pi fun _ : Fin n => μ).map (out n)) =
      D.p (n + 1) * ∫ x : Fin (n + 1) → ℝ, ∑ j, h (x j)
        ((((n + 1 : ℕ) : ℝ) - ∑ i ∈ univ.erase j, x i)⁻¹) ∂(Measure.pi fun _ => μ) := by
    intro n
    rw [integral_smul_measure, ENNReal.toReal_ofReal (D.q_nonneg n),
      integral_map (measurable_out n).aemeasurable hHm.aestronglyMeasurable]
    have each : ∀ j : Fin (n + 1), ∫ x : Fin (n + 1) → ℝ, h (x j)
        ((((n + 1 : ℕ) : ℝ) - ∑ i ∈ univ.erase j, x i)⁻¹) ∂(Measure.pi fun _ => μ)
        = ∫ y, H (out n y) ∂(Measure.pi fun _ : Fin n => μ) := by
      intro j
      have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) j
      have e1 : ∀ x : Fin (n + 1) → ℝ, h (x j)
          ((((n + 1 : ℕ) : ℝ) - ∑ i ∈ univ.erase j, x i)⁻¹)
          = (fun z : ℝ × (Fin n → ℝ) => h z.1 (out n z.2))
            (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j x) := by
        intro x
        have : ∑ i ∈ univ.erase j, x i = ∑ i, x (j.succAbove i) := by
          have a := Fin.sum_univ_succAbove x j
          have b := add_sum_erase univ x (mem_univ j)
          linarith
        rw [this]
        simp [out, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.removeNth]
      simp_rw [e1]
      rw [mp.integral_comp' (g := fun z : ℝ × (Fin n → ℝ) => h z.1 (out n z.2))]
      rw [integral_prod_symm]
      refine Integrable.of_bound (C := C) ?_ (Filter.Eventually.of_forall fun z => hC _ _)
      exact (hm.comp (measurable_fst.prodMk
        ((measurable_out n).comp measurable_snd))).aestronglyMeasurable
    rw [integral_finsetSum]
    · rw [sum_congr rfl fun j _ => each j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        q, smul_eq_mul]
      have := D.mean_pos.ne'
      change D.mean ≠ 0 at this
      push_cast; field_simp
    · intro j _
      refine Integrable.of_bound (C := C) ?_ (Filter.Eventually.of_forall fun z => hC _ _)
      exact (hm.comp ((measurable_pi_apply j).prodMk
        (g := fun x : Fin (n + 1) → ℝ => (((n + 1 : ℕ) : ℝ) - ∑ i ∈ univ.erase j, x i)⁻¹)
        (by fun_prop))).aestronglyMeasurable
  rw [show (fun n => D.mean * ∫ b, H b ∂(ENNReal.ofReal (D.q n) •
      (Measure.pi fun _ : Fin n => μ).map (out n))) = _ from funext key] at s2
  have := (hasSum_nat_add_iff (f := fun k => D.p k * ∫ x : Fin k → ℝ,
        ∑ j, h (x j) (((k : ℝ) - ∑ i ∈ univ.erase j, x i)⁻¹) ∂(Measure.pi fun _ : Fin k => μ))
        1).mp s2
  simpa using this

/-- The two link functions. -/
noncomputable def both (a b : ℝ) : ℝ := if a = 1 ∧ b = 1 then 1 else 0
noncomputable def F (a b : ℝ) : ℝ := if a = 1 ∧ b = 1 then 0 else (1 - b) / (1 - a * b)
noncomputable def f (a b : ℝ) : ℝ :=
  if a = 1 ∧ b = 1 then 1 / 2 else (2 - a - b) / (2 * (1 - a * b))

lemma mul_lt_one' {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (h : ¬ (a = 1 ∧ b = 1)) : a * b < 1 := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  rcases a1.lt_or_eq with h1 | h1
  · nlinarith
  · rcases b1.lt_or_eq with h2 | h2
    · rw [h1]; linarith
    · exact absurd ⟨h1, h2⟩ h

lemma F_add_F {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    F a b + F b a = 2 * f a b - both a b := by
  by_cases h : a = 1 ∧ b = 1
  · simp [F, f, both, h]
  · have h' : ¬ (b = 1 ∧ a = 1) := fun k => h k.symm
    have := mul_lt_one' ha hb h
    simp only [F, f, both, h, h', ite_false]
    rw [mul_comm b a]
    have : 1 - a * b ≠ 0 := by linarith
    field_simp; ring

/-- `f` is concave in one variable, in tangent-line form with the error term. -/
lemma f_tangent {a b c : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    f a b ≤ f c b - (1 - b) ^ 2 / (2 * (1 - c * b) ^ 2) * (a - c) := by
  have hc' : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc.1, hc.2.le⟩
  have hcb : ¬ (c = 1 ∧ b = 1) := fun k => by linarith [hc.2, k.1]
  have h1 := mul_lt_one' hc' hb hcb
  have h1' : 0 < 1 - c * b := by linarith
  by_cases h : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h
    have : 1 - c ≠ 0 := by linarith [hc.2]
    have hc1 : c ≠ 1 := hc.2.ne
    simp only [f, hc1, false_and, true_and, ite_false, ite_true]
    have e : (2 - c - 1) / (2 * (1 - c * 1)) = 1 / 2 := by
      rw [mul_one]; field_simp; ring
    rw [e]; norm_num
  · have h2 := mul_lt_one' ha hb h
    have h2' : 0 < 1 - a * b := by linarith
    simp only [f, h, hcb, ite_false]
    have : (2 - c - b) / (2 * (1 - c * b)) - (1 - b) ^ 2 / (2 * (1 - c * b) ^ 2) * (a - c)
        - (2 - a - b) / (2 * (1 - a * b))
        = b * (1 - b) ^ 2 * (a - c) ^ 2 / (2 * (1 - c * b) ^ 2 * (1 - a * b)) := by
      have n1 := h1'.ne'
      have n2 := h2'.ne'
      rw [div_sub', div_sub_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity) (by positivity)]
      · field_simp; ring
      · positivity
    have h3 : 0 ≤ b * (1 - b) ^ 2 * (a - c) ^ 2 / (2 * (1 - c * b) ^ 2 * (1 - a * b)) := by
      have := hb.1; positivity
    linarith

/-- The second step, with the error term kept for the case of equality. -/
lemma f_tangent' {b c : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    f c b + c * (1 - c) ^ 2 / (2 * (1 - c ^ 2) ^ 2) * (b - c) ^ 2 ≤
      1 / (1 + c) - (1 - c) ^ 2 / (2 * (1 - c ^ 2) ^ 2) * (b - c) := by
  have hc' : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc.1, hc.2.le⟩
  have hcb : ¬ (c = 1 ∧ b = 1) := fun k => by linarith [hc.2, k.1]
  have h1 := mul_lt_one' hc' hb hcb
  have h1' : 0 < 1 - c * b := by linarith
  have h2 : 0 < 1 - c := by linarith [hc.2]
  have h3 : 0 < 1 + c := by linarith [hc.1]
  have h4 : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
  simp only [f, hcb, ite_false]
  rw [h4]
  have : 1 / (1 + c) - (1 - c) ^ 2 / (2 * ((1 - c) * (1 + c)) ^ 2) * (b - c)
      - (2 - c - b) / (2 * (1 - c * b))
      - c * (1 - c) ^ 2 / (2 * ((1 - c) * (1 + c)) ^ 2) * (b - c) ^ 2
      = c * (c * b) * (b - c) ^ 2 / (2 * (1 + c) ^ 2 * (1 - c * b)) := by
    field_simp; ring
  have h5 : 0 ≤ c * (c * b) * (b - c) ^ 2 / (2 * (1 + c) ^ 2 * (1 - c * b)) := by
    have := hb.1; have := hc.1; positivity
  linarith

/-- Summing over the links of one node. -/
lemma node_sums {k : ℕ} {x : Fin k → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ j, (1 - both (x j) (((k : ℝ) - ∑ i ∈ univ.erase j, x i)⁻¹))
        = (inGiant k).indicator (fun _ => (k : ℝ)) x) ∧
    (∑ j, (1 - both (x j) (((k : ℝ) - ∑ i ∈ univ.erase j, x i)⁻¹)
        - F (x j) (((k : ℝ) - ∑ i ∈ univ.erase j, x i)⁻¹))
        = (inGiant k).indicator (fun _ => (1 : ℝ)) x) := by
  have er : ∀ j, ∑ i ∈ univ.erase j, x i = ∑ i, x i - x j := fun j => by
    have := add_sum_erase univ x (mem_univ j); linarith
  have hS : ∑ i, (1 - x i) = k - ∑ i, x i := by rw [sum_sub_distrib]; simp
  by_cases hg : ∃ i, x i ≠ 1
  · obtain ⟨i₀, hi₀⟩ := hg
    have hpos : 0 < (k : ℝ) - ∑ i, x i := by
      rw [← hS]
      exact sum_pos' (fun i _ => by linarith [(hx i).2])
        ⟨i₀, mem_univ _, by have := lt_of_le_of_ne (hx i₀).2 hi₀; linarith⟩
    have hmem : x ∈ inGiant k := ⟨i₀, hi₀⟩
    set S := (k : ℝ) - ∑ i, x i with hSd
    have ho : ∀ j, (k : ℝ) - ∑ i ∈ univ.erase j, x i = S + x j := fun j => by rw [er]; ring
    have nb : ∀ j, ¬ (x j = 1 ∧ (S + x j)⁻¹ = 1) := by
      rintro j ⟨h1, h2⟩
      have h3 : S + x j = 1 := inv_injective (h2.trans inv_one.symm)
      linarith
    have hF : ∀ j, F (x j) ((S + x j)⁻¹) = (S + x j - 1) / S := by
      intro j
      have : 0 < S + x j := by linarith [(hx j).1]
      simp only [F, nb j, ite_false]
      have h3 : 1 - x j * (S + x j)⁻¹ = S / (S + x j) := by field_simp; ring
      rw [h3]; field_simp
    simp only [ho, hF, both, nb, ite_false, Set.indicator_of_mem hmem]
    refine ⟨by simp, ?_⟩
    have : ∀ j, (1 : ℝ) - 0 - (S + x j - 1) / S = (1 - x j) / S := fun j => by field_simp; ring
    simp only [this]
    rw [← sum_div, hS, div_self hpos.ne']
  · push Not at hg
    have hmem : x ∉ inGiant k := fun ⟨i, hi⟩ => hi (hg i)
    have ho : ∀ j, ((k : ℝ) - ∑ i ∈ univ.erase j, x i)⁻¹ = 1 := fun j => by
      rw [er]; simp [hg]
    simp only [ho]
    simp only [hg, both, F, Set.indicator_of_notMem hmem]
    simp

end DegreeLaw
end DistinctSites
end

section
open MeasureTheory Finset
namespace DistinctSites
namespace DegreeLaw
variable {D : DegreeLaw} {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma both_bd (a b : ℝ) : 0 ≤ both a b ∧ both a b ≤ 1 := by
  unfold both; split_ifs <;> norm_num

lemma F_bd {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ F a b ∧ F a b ≤ 1 := by
  unfold F
  split_ifs with h
  · norm_num
  · have := mul_lt_one' ha hb h
    have h1 : 0 < 1 - a * b := by linarith
    refine ⟨div_nonneg (by linarith [hb.2]) h1.le, (div_le_one h1).mpr ?_⟩
    nlinarith [ha.2, hb.1]

lemma meas_both : Measurable (Function.uncurry both) := by
  unfold both Function.uncurry
  exact Measurable.ite ((measurableSet_eq_fun measurable_fst measurable_const).inter
    (measurableSet_eq_fun measurable_snd measurable_const)) measurable_const measurable_const

lemma meas_F : Measurable (Function.uncurry F) := by
  unfold F Function.uncurry
  exact Measurable.ite ((measurableSet_eq_fun measurable_fst measurable_const).inter
    (measurableSet_eq_fun measurable_snd measurable_const)) measurable_const (by fun_prop)

/-- Projection to `[0,1]`, used to make the link functions bounded everywhere. -/
noncomputable def cl (a : ℝ) : ℝ := max 0 (min a 1)
lemma cl_mem (a : ℝ) : cl a ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cl; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
lemma cl_eq {a : ℝ} (h : a ∈ Set.Icc (0 : ℝ) 1) : cl a = a := by
  unfold cl; rw [min_eq_left h.2, max_eq_right h.1]
lemma meas_cl : Measurable cl := by unfold cl; fun_prop

lemma ae_pi (h01 : ∀ᵐ r ∂μ, r ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin k => μ), ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]; intro i
  exact (measurePreserving_eval (fun _ : Fin k => μ) i).quasiMeasurePreserving.ae h01

lemma rest_mem {k : ℕ} {x : Fin k → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (j : Fin k) :
    ((k : ℝ) - ∑ i ∈ univ.erase j, x i)⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
  have : (k : ℝ) - ∑ i ∈ univ.erase j, x i = (∑ i, (1 - x i)) + x j := by
    have := add_sum_erase univ x (mem_univ j)
    rw [sum_sub_distrib]; simp; linarith
  have h1 : ∑ i ∈ univ.erase j, x i ≤ ((univ.erase j).card : ℝ) := by
    have := sum_le_card_nsmul (univ.erase j) x 1 (fun i _ => (hx i).2)
    simpa using this
  have hk : 0 < k := Fin.pos j
  rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, Nat.cast_sub hk] at h1
  push_cast at h1
  have h2 : 1 ≤ (k : ℝ) - ∑ i ∈ univ.erase j, x i := by linarith
  exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ h2⟩

/-- `edge_exchange` for functions that are bounded on the unit square only. -/
theorem edge_exchange' (hμ : D.IsCavityLaw μ) (h01 : ∀ᵐ r ∂μ, r ∈ Set.Icc (0 : ℝ) 1)
    (h : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry h)) {C : ℝ}
    (hC : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, |h a b| ≤ C) (φ : (k : ℕ) → (Fin k → ℝ) → ℝ)
    (hφ : ∀ (k : ℕ) (x : Fin k → ℝ), (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      ∑ j, h (x j) (((k : ℝ) - ∑ i ∈ univ.erase j, x i)⁻¹) = φ k x) :
    HasSum (fun k => D.p k * ∫ x : Fin k → ℝ, φ k x ∂(Measure.pi fun _ : Fin k => μ))
      (D.mean * ∫ b, ∫ a, h a b ∂μ ∂μ) := by
  have := edge_exchange hμ (fun a b => h (cl a) (cl b))
    (hm.comp ((meas_cl.comp measurable_fst).prodMk (meas_cl.comp measurable_snd)))
    (fun a b => hC _ (cl_mem a) _ (cl_mem b))
  have e1 : ∫ b, ∫ a, h (cl a) (cl b) ∂μ ∂μ = ∫ b, ∫ a, h a b ∂μ ∂μ :=
    integral_congr_ae (h01.mono fun b hb => integral_congr_ae (h01.mono fun a ha => by
      simp only [cl_eq ha, cl_eq hb]))
  rw [e1] at this
  convert this using 1
  funext k
  congr 1
  refine integral_congr_ae ((ae_pi h01 k).mono fun x hx => ?_)
  simp only
  rw [← hφ k x hx]
  exact sum_congr rfl fun j _ => by rw [cl_eq (hx j), cl_eq (rest_mem hx j)]

section main
variable (hμ : D.IsCavityLaw μ) (h01 : ∀ᵐ r ∂μ, r ∈ Set.Icc (0 : ℝ) 1)
include h01

lemma int_of {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ a ∈ Set.Icc (0 : ℝ) 1, |g a| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (h01.mono fun a ha => hC a ha)

lemma int_id : Integrable (fun r : ℝ => r) μ :=
  int_of h01 measurable_id (C := 1) fun a ha => by rw [abs_of_nonneg ha.1]; exact ha.2

lemma ae_prod : ∀ᵐ z ∂(μ.prod μ), z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst.ae h01).and (Measure.quasiMeasurePreserving_snd.ae h01)

lemma int_prod {h : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry h)) {C : ℝ}
    (hC : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, |h a b| ≤ C) :
    Integrable (Function.uncurry h) (μ.prod μ) :=
  Integrable.of_bound hm.aestronglyMeasurable C ((ae_prod h01).mono fun z hz => hC _ hz.1 _ hz.2)

lemma mean_mem : ∫ r, r ∂μ ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact integral_nonneg_of_ae (h01.mono fun a ha => ha.1)
  · have := integral_mono_ae (int_id h01) (integrable_const (1 : ℝ)) (h01.mono fun a ha => ha.2)
    simpa using this

lemma mean_lt_one (hnt : μ {1} ≠ 1) : ∫ r, r ∂μ < 1 := by
  refine lt_of_le_of_ne (mean_mem h01).2 fun h => hnt ?_
  have h0 : ∫ r, (1 - r) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) (int_id h01), h]; simp
  rw [integral_eq_zero_iff_of_nonneg_ae (h01.mono fun a ha => sub_nonneg.mpr ha.2)
    ((integrable_const _).sub (int_id h01))] at h0
  have : ∀ᵐ r ∂μ, r ∈ ({1} : Set ℝ) := h0.mono fun a ha => by
    simp at ha ⊢; linarith
  rw [← prob_compl_eq_zero_iff (measurableSet_singleton _)]
  exact this

include hμ in
/-- Messages are positive. -/
lemma ae_out {P : ℝ → Prop} (hP : MeasurableSet {r | P r}) :
    (∀ᵐ r ∂μ, P r) ↔ ∀ n, D.q n ≠ 0 → ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), P (out n x) := by
  have : (∀ᵐ r ∂μ, P r) ↔ ∀ᵐ r ∂(Measure.sum fun n => ENNReal.ofReal (D.q n) •
    (Measure.pi fun _ : Fin n => μ).map (out n)), P r := by
    have h : μ = _ := hμ
    rw [← h]
  rw [this, Measure.ae_sum_iff' hP]
  refine forall_congr' fun n => ?_
  by_cases hn : D.q n = 0
  · simp [hn]
  · have : ENNReal.ofReal (D.q n) ≠ 0 := by
      have := lt_of_le_of_ne (D.q_nonneg n) (Ne.symm hn)
      simp [this]
    rw [Measure.ae_ennreal_smul_measure_iff this, ae_map_iff (measurable_out n).aemeasurable hP]
    simp [hn]

include hμ in
lemma mean_pos' : 0 < ∫ r, r ∂μ := by
  have hp : ∀ᵐ r ∂μ, 0 < r := by
    rw [ae_out hμ h01 measurableSet_Ioi]
    intro n _
    refine (ae_pi h01 n).mono fun x hx => ?_
    have : ∑ i, x i ≤ n := by
      have := sum_le_card_nsmul univ x 1 (fun i _ => (hx i).2); simpa using this
    exact inv_pos.mpr (by linarith)
  rw [integral_pos_iff_support_of_nonneg_ae (h01.mono fun a ha => ha.1) (int_id h01)]
  have : ∀ᵐ r ∂μ, r ∈ Function.support (fun r : ℝ => r) := hp.mono fun r hr => hr.ne'
  have h1 := (mem_ae_iff_prob_eq_one (measurableSet_support measurable_id)).mp this
  exact h1 ▸ one_pos


omit h01 [IsProbabilityMeasure μ] in
lemma f_bd {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |f a b| ≤ 2 := by
  have h1 := F_add_F ha hb
  have h2 := F_bd ha hb
  have h3 := F_bd hb ha
  have h4 := both_bd a b
  rw [abs_le]; constructor <;> linarith

omit h01 [IsProbabilityMeasure μ] in
lemma meas_f : Measurable (Function.uncurry f) := by
  unfold f Function.uncurry
  exact Measurable.ite ((measurableSet_eq_fun measurable_fst measurable_const).inter
    (measurableSet_eq_fun measurable_snd measurable_const)) measurable_const (by fun_prop)

/-- `∫∫ F = ∫∫ f - w / 2`, by exchanging the two messages on a link. -/
lemma int_F : ∫ b, ∫ a, F a b ∂μ ∂μ
    = (∫ b, ∫ a, f a b ∂μ ∂μ) - (∫ b, ∫ a, both a b ∂μ ∂μ) / 2 := by
  have iF := int_prod h01 meas_F (C := 1) fun a ha b hb => by
    rw [abs_of_nonneg (F_bd ha hb).1]; exact (F_bd ha hb).2
  have iw := int_prod h01 meas_both (C := 1) fun a _ b _ => by
    rw [abs_of_nonneg (both_bd a b).1]; exact (both_bd a b).2
  have jf := int_prod h01 meas_f (C := 2) fun a ha b hb => f_bd ha hb
  have e : ∀ h : ℝ → ℝ → ℝ, Integrable (Function.uncurry h) (μ.prod μ) →
      ∫ b, ∫ a, h a b ∂μ ∂μ = ∫ z, Function.uncurry h z ∂(μ.prod μ) := fun h hh =>
    (integral_prod_symm _ hh).symm
  rw [e _ iF, e _ iw, e _ jf]
  have sw : ∫ z, Function.uncurry F z ∂(μ.prod μ) = ∫ z, Function.uncurry F z.swap ∂(μ.prod μ) :=
    (integral_prod_swap (Function.uncurry F)).symm
  have : ∫ z, (Function.uncurry F z + Function.uncurry F z.swap) ∂(μ.prod μ)
      = ∫ z, (2 * Function.uncurry f z - Function.uncurry both z) ∂(μ.prod μ) :=
    integral_congr_ae ((ae_prod h01).mono fun z hz => F_add_F hz.1 hz.2)
  have iF' : Integrable (fun z : ℝ × ℝ => Function.uncurry F z.swap) (μ.prod μ) := iF.swap
  rw [integral_add iF iF', ← sw, integral_sub (jf.const_mul 2) iw, integral_const_mul] at this
  linarith

/-- Jensen's inequality in each of the two messages, with the error term. -/
lemma int_f_le (hc : ∫ r, r ∂μ < 1) :
    (∫ b, ∫ a, f a b ∂μ ∂μ) + (∫ r, r ∂μ) * (1 - ∫ r, r ∂μ) ^ 2 / (2 * (1 - (∫ r, r ∂μ) ^ 2) ^ 2) *
      ∫ b, (b - ∫ r, r ∂μ) ^ 2 ∂μ ≤ 1 / (1 + ∫ r, r ∂μ) := by
  set c := ∫ r, r ∂μ with hcd
  have hc0 : c ∈ Set.Ico (0 : ℝ) 1 := ⟨(mean_mem h01).1, hc⟩
  have ii := int_id h01
  have i0 : Integrable (fun r => r - c) μ := ii.sub (integrable_const c)
  have z0 : ∫ r, (r - c) ∂μ = 0 := by
    rw [integral_sub ii (integrable_const c)]; simp [hcd]
  have fb : ∀ b, Measurable fun a => f a b := fun b =>
    meas_f.comp (measurable_id.prodMk measurable_const)
  have fc : Integrable (fun b => f c b) μ :=
    int_of h01 (meas_f.comp (measurable_const.prodMk measurable_id)) (C := 2)
      fun b hb => f_bd ⟨hc0.1, hc.le⟩ hb
  have jf := int_prod h01 meas_f (C := 2) fun a ha b hb => f_bd ha hb
  have step1 : ∀ᵐ b ∂μ, ∫ a, f a b ∂μ ≤ f c b := h01.mono fun b hb => by
    have ia : Integrable (fun a => f a b) μ := int_of h01 (fb b) (C := 2) fun a ha => f_bd ha hb
    have := integral_mono_ae ia ((integrable_const (f c b)).sub
      (i0.const_mul ((1 - b) ^ 2 / (2 * (1 - c * b) ^ 2))))
      (h01.mono fun a ha => f_tangent ha hb hc0)
    simp only [Pi.sub_apply] at this
    rw [integral_sub (integrable_const _) (i0.const_mul _), integral_const_mul, z0] at this
    simpa using this
  have iq : Integrable (fun b => (b - c) ^ 2) μ := int_of h01 (by fun_prop) (C := 1) fun a ha => by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [ha.1, ha.2, hc0.1, hc0.2]
  have step2 := integral_mono_ae (fc.add (iq.const_mul (c * (1 - c) ^ 2 / (2 * (1 - c ^ 2) ^ 2))))
    ((integrable_const (1 / (1 + c))).sub (i0.const_mul ((1 - c) ^ 2 / (2 * (1 - c ^ 2) ^ 2))))
    (h01.mono fun b hb => f_tangent' hb hc0)
  simp only [Pi.sub_apply, Pi.add_apply] at step2
  rw [integral_sub (integrable_const _) (i0.const_mul _), integral_const_mul, z0,
    integral_add fc (iq.const_mul _), integral_const_mul] at step2
  have step3 : ∫ b, ∫ a, f a b ∂μ ∂μ ≤ ∫ b, f c b ∂μ :=
    integral_mono_ae jf.swap.integral_prod_left fc step1
  simp at step2 ⊢
  linarith

omit h01 in
lemma sub3 {u v : ℝ → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) :
    ∫ a, (1 - u a - v a) ∂μ = 1 - (∫ a, u a ∂μ) - ∫ a, v a ∂μ := by
  have h : Integrable (fun a => 1 - u a) μ := (integrable_const _).sub hu
  rw [integral_sub h hv, integral_sub (integrable_const _) hu]; simp

include hμ in
/-- The three averages over nodes, written as averages over links. -/
lemma averages :
    D.giantDegrees μ = D.mean * (1 - ∫ b, ∫ a, both a b ∂μ ∂μ) ∧
    D.giantNodes μ = D.mean * (1 - (∫ b, ∫ a, both a b ∂μ ∂μ) - ∫ b, ∫ a, F a b ∂μ ∂μ) ∧
    (∑' k, D.p k * ∫ x, ((k : ℝ) - ∑ i, x i) ∂(Measure.pi fun _ : Fin k => μ))
      = D.mean * (1 - ∫ r, r ∂μ) := by
  have iF := int_prod h01 meas_F (C := 1) fun a ha b hb => by
    rw [abs_of_nonneg (F_bd ha hb).1]; exact (F_bd ha hb).2
  have iw := int_prod h01 meas_both (C := 1) fun a _ b _ => by
    rw [abs_of_nonneg (both_bd a b).1]; exact (both_bd a b).2
  have jF := iF.swap.integral_prod_left
  have jw := iw.swap.integral_prod_left
  simp only [Function.comp_apply, Prod.swap_prod_mk, Function.uncurry_apply_pair] at jF jw
  have kF : ∀ᵐ b ∂μ, Integrable (fun a => F a b) μ := iF.swap.prod_right_ae
  have kw : ∀ᵐ b ∂μ, Integrable (fun a => both a b) μ := iw.swap.prod_right_ae
  refine ⟨?_, ?_, ?_⟩
  · have := (edge_exchange' hμ h01 (fun a b => 1 - both a b) (measurable_const.sub meas_both)
      (C := 1) (fun a _ b _ => by have := both_bd a b; rw [abs_le]; constructor <;> linarith)
      (fun k => (inGiant k).indicator fun _ => (k : ℝ)) (fun k x hx => (node_sums hx).1)).tsum_eq
    rw [giantDegrees, this]
    congr 1
    rw [integral_congr_ae (kw.mono fun b hb => integral_sub (integrable_const (1 : ℝ)) hb),
      integral_sub (by simp) jw]
    simp
  · have := (edge_exchange' hμ h01 (fun a b => 1 - both a b - F a b)
      ((measurable_const.sub meas_both).sub meas_F) (C := 3)
      (fun a ha b hb => by
        have := both_bd a b; have := F_bd ha hb; rw [abs_le]; constructor <;> linarith)
      (fun k => (inGiant k).indicator fun _ => (1 : ℝ)) (fun k x hx => (node_sums hx).2)).tsum_eq
    rw [giantNodes, this]
    congr 1
    have e : ∀ᵐ b ∂μ, ∫ a, (1 - both a b - F a b) ∂μ
        = 1 - (∫ a, both a b ∂μ) - ∫ a, F a b ∂μ := by
      filter_upwards [kw, kF] with b h1 h2
      exact sub3 h1 h2
    rw [integral_congr_ae e]; exact sub3 jw jF
  · have := (edge_exchange' hμ h01 (fun a _ => 1 - a) (measurable_const.sub measurable_fst)
      (C := 1) (fun a ha b _ => by rw [abs_le]; constructor <;> linarith [ha.1, ha.2])
      (fun k x => (k : ℝ) - ∑ i, x i) (fun k x _ => by rw [sum_sub_distrib]; simp)).tsum_eq
    rw [this]
    congr 1
    simp only [integral_const, probReal_univ, one_smul]
    rw [integral_sub (integrable_const _) (int_id h01)]; simp

lemma w_bounds (hnt : μ {1} ≠ 1) : 0 ≤ ∫ b, ∫ a, both a b ∂μ ∂μ ∧ ∫ b, ∫ a, both a b ∂μ ∂μ < 1 := by
  have hc := mean_lt_one h01 hnt
  have e : ∀ b, 0 ≤ ∫ a, both a b ∂μ := fun b => integral_nonneg fun a => (both_bd a b).1
  have iw := int_prod h01 meas_both (C := 1) fun a _ b _ => by
    rw [abs_of_nonneg (both_bd a b).1]; exact (both_bd a b).2
  have jw := iw.swap.integral_prod_left
  refine ⟨integral_nonneg e, lt_of_le_of_lt ?_ hc⟩
  refine integral_mono_ae jw (int_id h01) (h01.mono fun b hb => ?_)
  simp only [Function.comp_apply, Prod.swap_prod_mk, Function.uncurry_apply_pair]
  have : ∀ a, both a b ≤ b := fun a => by
    unfold both; split_ifs with h
    · exact h.2.ge
    · exact hb.1
  calc ∫ a, both a b ∂μ ≤ ∫ _, b ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun a => (both_bd a b).1)
          (integrable_const _) (Filter.Eventually.of_forall this)
    _ = b := by simp

omit h01 [IsProbabilityMeasure μ] in
/-- The final algebra. -/
lemma final_ineq {c w y e : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hw0 : 0 ≤ w) (hw1 : w < 1)
    (he : 0 ≤ e) (hI : y + w / 2 + e ≤ 1 / (1 + c)) (hN : 0 < 1 - w - y) (hF : 0 < y) :
    ((1 - w) / (1 - w - y) - 2) / ((1 - w) / (1 - w - y) - 1)
      ≤ (1 - c) / (1 - w) ∧
    (((1 - w) / (1 - w - y) - 2) / ((1 - w) / (1 - w - y) - 1)
      = (1 - c) / (1 - w) → e = 0) := by
  have h1 : 0 < 1 - w := by linarith
  have e1 : ((1 - w) / (1 - w - y) - 2) / ((1 - w) / (1 - w - y) - 1)
      = 2 - (1 - w) / y := by
    have : (1 - w) / (1 - w - y) - 1 = y / (1 - w - y) := by
      field_simp; ring
    have h2 : (1 - w) / (1 - w - y) - 2
        = (2 * y - (1 - w)) / (1 - w - y) := by field_simp; ring
    rw [this, h2]; field_simp
  rw [e1]
  have hI' : (y + w / 2 + e) * (1 + c) ≤ 1 := (le_div_iff₀ (by linarith)).mp hI
  have gap : (1 - c) / (1 - w) - (2 - (1 - w) / y)
      = ((1 - w) ^ 2 - (1 - 2 * w + c) * y) / ((1 - w) * y) := by
    field_simp; ring
  have main : (1 - 2 * w + c) * y + (1 + c - 2 * w) * e ≤ (1 - w) ^ 2 ∨
      1 + c - 2 * w ≤ 0 := by
    by_cases h : 1 + c - 2 * w ≤ 0
    · exact Or.inr h
    · left
      push Not at h
      have k1 : (1 + c) * ((1 - 2 * w + c) * (y + w / 2 + e)) ≤ 1 - 2 * w + c := by nlinarith
      have k2 : (1 + c) * ((1 - 2 * w + c) * (y + e)) ≤ (1 + c) * (1 - w) ^ 2 := by
        have : (1 - 2 * w + c) - (1 + c) * (1 - 2 * w + c) * (w / 2) ≤ (1 + c) * (1 - w) ^ 2 := by
          have : (1 + c) * (1 - w) ^ 2 - ((1 - 2 * w + c) - (1 + c) * (1 - 2 * w + c) * (w / 2))
            = w * (1 - c) ^ 2 / 2 := by ring
          have := mul_nonneg hw0 (sq_nonneg (1 - c)); linarith
        nlinarith
      have := le_of_mul_le_mul_left k2 (by linarith); linarith
  have hd : 0 < (1 - w) * y := mul_pos h1 hF
  rcases main with h | h
  · by_cases hs : 0 < 1 + c - 2 * w
    · have hx : 0 ≤ (1 + c - 2 * w) * e := mul_nonneg hs.le he
      constructor
      · rw [← sub_nonneg, gap]; exact div_nonneg (by linarith) hd.le
      · intro heq
        rw [heq, sub_self, eq_comm, div_eq_zero_iff] at gap
        rcases gap with g | g
        · have : (1 + c - 2 * w) * e = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hs.ne'
        · exact absurd g hd.ne'
    · push Not at hs
      have hx : (1 - 2 * w + c) * y ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hF.le
      have hn : 0 < (1 - w) ^ 2 - (1 - 2 * w + c) * y := by
        have := pow_pos h1 2; linarith
      have := div_pos hn hd
      rw [← gap] at this
      exact ⟨by linarith, fun heq => by linarith⟩
  · have hx : (1 - 2 * w + c) * y ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hF.le
    have hn : 0 < (1 - w) ^ 2 - (1 - 2 * w + c) * y := by
      have := pow_pos h1 2; linarith
    have := div_pos hn hd
    rw [← gap] at this
    exact ⟨by linarith, fun heq => by linarith⟩

end main
end DegreeLaw
end DistinctSites
end

section
open MeasureTheory Finset
namespace DistinctSites
namespace DegreeLaw
variable {D : DegreeLaw} {μ : Measure ℝ} [IsProbabilityMeasure μ]

section
variable (hμ : D.IsCavityLaw μ) (h01 : ∀ᵐ r ∂μ, r ∈ Set.Icc (0 : ℝ) 1) (hnt : μ {1} ≠ 1)
include hμ h01 hnt

lemma int_F_pos : 0 < ∫ b, ∫ a, F a b ∂μ ∂μ := by
  have hc := mean_lt_one h01 hnt
  have iF := int_prod h01 meas_F (C := 1) fun a ha b hb => by
    rw [abs_of_nonneg (F_bd ha hb).1]; exact (F_bd ha hb).2
  have jF := iF.swap.integral_prod_left
  have kF : ∀ᵐ b ∂μ, Integrable (fun a => F a b) μ := iF.swap.prod_right_ae
  have h1 : ∫ b, (1 - b) ∂μ ≤ ∫ b, ∫ a, F a b ∂μ ∂μ := by
    refine integral_mono_ae ((integrable_const _).sub (int_id h01)) jF ?_
    filter_upwards [h01, kF] with b hb hk
    have : ∫ _, (1 - b) ∂μ ≤ ∫ a, F a b ∂μ := by
      refine integral_mono_ae (integrable_const _) hk (h01.mono fun a ha => ?_)
      simp only [F]
      split_ifs with h
      · simp [h.2]
      · have h2 := mul_lt_one' ha hb h
        rw [le_div_iff₀ (by linarith)]
        nlinarith [mul_nonneg (mul_nonneg ha.1 hb.1) (sub_nonneg.mpr hb.2)]
    simpa using this
  rw [integral_sub (integrable_const _) (int_id h01)] at h1
  simp at h1; linarith

/-- The giant component contains a positive fraction of the nodes. -/
lemma giantNodes_pos : 0 < D.giantNodes μ := by
  obtain ⟨-, h2, -⟩ := averages hμ h01
  have hc := mean_lt_one h01 hnt
  have hc0 := mean_pos' hμ h01
  have iF := int_prod h01 meas_F (C := 1) fun a ha b hb => by
    rw [abs_of_nonneg (F_bd ha hb).1]; exact (F_bd ha hb).2
  have iw := int_prod h01 meas_both (C := 1) fun a _ b _ => by
    rw [abs_of_nonneg (both_bd a b).1]; exact (both_bd a b).2
  have jF := iF.swap.integral_prod_left
  have jw := iw.swap.integral_prod_left
  have kF : ∀ᵐ b ∂μ, Integrable (fun a => F a b) μ := iF.swap.prod_right_ae
  have kw : ∀ᵐ b ∂μ, Integrable (fun a => both a b) μ := iw.swap.prod_right_ae
  set c := ∫ r, r ∂μ with hcd
  have hb1 : ∀ᵐ b ∂μ, (∫ a, both a b ∂μ) + ∫ a, F a b ∂μ ≤ 1 - b * (1 - c) := by
    filter_upwards [h01, kF, kw] with b hb k1 k2
    have ib : Integrable (fun a => 1 - b * (1 - a)) μ :=
      (integrable_const _).sub (((integrable_const _).sub (int_id h01)).const_mul b)
    have hp : ∀ᵐ a ∂μ, both a b + F a b ≤ 1 - b * (1 - a) := h01.mono fun a ha => by
      simp only [F, both]
      split_ifs with h
      · simp [h.1]
      · have h2 := mul_lt_one' ha hb h
        rw [zero_add, div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg (mul_nonneg ha.1 hb.1) (mul_nonneg hb.1 (sub_nonneg.mpr ha.2))]
    have := integral_mono_ae (k2.add k1) ib hp
    simp only [Pi.add_apply] at this
    have ib' : Integrable (fun a : ℝ => 1 - a) μ := (integrable_const _).sub (int_id h01)
    rw [integral_add k2 k1, integral_sub (integrable_const _) (ib'.const_mul b), integral_const_mul,
      integral_sub (integrable_const _) (int_id h01)] at this
    simpa [hcd] using this
  have h3 := integral_mono_ae (jw.add jF)
    ((integrable_const (1 : ℝ)).sub ((int_id h01).mul_const (1 - c))) hb1
  simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, Prod.swap_prod_mk,
    Function.uncurry_apply_pair] at h3 jw jF
  rw [integral_add jw jF, integral_sub (integrable_const _) ((int_id h01).mul_const _),
    integral_mul_const] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  rw [h2]
  refine mul_pos D.mean_pos ?_
  have := mul_pos hc0 (sub_pos.mpr hc)
  linarith

/-- The inequality, and what equality forces on the messages. -/
lemma bound_aux :
    (D.giantMean μ - 2) / (D.giantMean μ - 1) ≤ D.giantPrefactor μ ∧
    ((D.giantMean μ - 2) / (D.giantMean μ - 1) = D.giantPrefactor μ →
      ∀ᵐ b ∂μ, b = ∫ r, r ∂μ) := by
  obtain ⟨h1, h2, h3⟩ := averages hμ h01
  have hc := mean_lt_one h01 hnt
  have hc0 := mean_pos' hμ h01
  have hw := w_bounds h01 hnt
  have hI := int_f_le h01 hc
  have hN := giantNodes_pos hμ h01 hnt
  have hFp := int_F_pos hμ h01 hnt
  have hk : 0 < D.mean := D.mean_pos
  rw [h2] at hN
  have hN' := (mul_pos_iff_of_pos_left hk).mp hN
  rw [giantMean, giantPrefactor, h1, h2, h3, mul_div_mul_left _ _ hk.ne',
    mul_div_mul_left _ _ hk.ne']
  have hF := int_F h01
  set c := ∫ r, r ∂μ with hcd
  set w := ∫ b, ∫ a, both a b ∂μ ∂μ
  set y := ∫ b, ∫ a, F a b ∂μ ∂μ
  have hq : 0 ≤ ∫ b, (b - c) ^ 2 ∂μ := integral_nonneg fun b => sq_nonneg _
  have hcc : 0 < 1 - c ^ 2 := by nlinarith
  have hK : 0 < c * (1 - c) ^ 2 / (2 * (1 - c ^ 2) ^ 2) := by
    have : 0 < 1 - c := by linarith
    positivity
  have fin := final_ineq (y := y) hc0 hc hw.1 hw.2 (mul_nonneg hK.le hq)
    (by rw [hF]; linarith) hN' hFp
  refine ⟨fin.1, fun h => ?_⟩
  have h0 := (mul_eq_zero.mp (fin.2 h)).resolve_left hK.ne'
  have iq : Integrable (fun b => (b - c) ^ 2) μ := int_of h01 (by fun_prop) (C := 1) fun a ha => by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [ha.1, ha.2]
  rw [integral_eq_zero_iff_of_nonneg (fun b => sq_nonneg _) iq] at h0
  exact h0.mono fun b hb => by
    have : (b - c) ^ 2 = 0 := hb
    have := pow_eq_zero_iff (two_ne_zero) |>.mp this
    linarith

/-- Equality forces a single degree. -/
lemma regular_of_eq (h : (D.giantMean μ - 2) / (D.giantMean μ - 1) = D.giantPrefactor μ) :
    ∃ d, ∀ k, k ≠ 0 → D.p k ≠ 0 → k = d := by
  have hb := (bound_aux hμ h01 hnt).2 h
  have hc := mean_lt_one h01 hnt
  set c := ∫ r, r ∂μ with hcd
  have hP := (ae_out hμ h01 (P := fun r => r = c) (measurableSet_singleton c)).mp hb
  have key : ∀ n, D.p (n + 1) ≠ 0 → (n : ℝ) * c = 1 := by
    intro n hn
    have hq : D.q n ≠ 0 := by
      unfold q; have : D.mean ≠ 0 := D.mean_pos.ne'
      have : (n + 1 : ℝ) ≠ 0 := by positivity
      positivity
    have hx : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), ∀ i, x i = c := by
      rw [ae_all_iff]; intro i
      exact (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae hb
    obtain ⟨x, hx1, hx2⟩ := ((hP n hq).and hx).exists
    rw [out, sum_congr rfl fun i _ => hx2 i] at hx1
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hx1
    have hc0 : 0 < c := mean_pos' hμ h01
    have h5 : ((n + 1 : ℝ) - n * c) * c = 1 := by
      have h6 : (n + 1 : ℝ) - n * c ≠ 0 := fun h0 => by rw [h0, inv_zero] at hx1; linarith
      nth_rw 2 [← hx1]; exact mul_inv_cancel₀ h6
    have : (1 - c) * (n * c - 1) = 0 := by linear_combination h5
    rcases mul_eq_zero.mp this with h | h <;> linarith
  by_cases hex : ∃ k, k ≠ 0 ∧ D.p k ≠ 0
  · obtain ⟨d, hd0, hd⟩ := hex
    refine ⟨d, fun k hk0 hk => ?_⟩
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have h1 := key a hd
    have h2 := key b hk
    have hc0 : c ≠ 0 := (mean_pos' hμ h01).ne'
    have : (b : ℝ) = a := mul_right_cancel₀ hc0 (h2.trans h1.symm)
    have : b = a := by exact_mod_cast this
    simp [this]
  · push Not at hex
    exact ⟨0, fun k h0 h1 => absurd (hex k h0) h1⟩

/-- A single degree gives equality. -/
lemma eq_of_regular (h : ∃ d, ∀ k, k ≠ 0 → D.p k ≠ 0 → k = d) :
    (D.giantMean μ - 2) / (D.giantMean μ - 1) = D.giantPrefactor μ := by
  obtain ⟨d, hd⟩ := h
  have hk : 0 < D.mean := D.mean_pos
  have hpz : ∀ k, k ≠ d → (k : ℝ) * D.p k = 0 := fun k hk' => by
    by_cases h0 : k = 0
    · simp [h0]
    · have : D.p k = 0 := by by_contra hp; exact hk' (hd k h0 hp)
      simp [this]
  have hm : D.mean = d * D.p d := tsum_eq_single d hpz
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    rw [hm, h0] at hk; simp at hk
  have hqn : D.q n = 1 := by
    unfold q; rw [hm] at hk ⊢; push_cast at hk ⊢; exact div_self hk.ne'
  have hqz : ∀ m, m ≠ n → D.q m = 0 := fun m hmn => by
    have := hpz (m + 1) (by omega); push_cast at this
    unfold q; rw [this, zero_div]
  have hmap : μ = (Measure.pi fun _ : Fin n => μ).map (out n) := by
    have h0 : μ = _ := hμ
    refine h0.trans ?_
    ext s hs
    rw [Measure.sum_apply _ hs, tsum_eq_single n fun m hmn => by simp [hqz m hmn]]
    simp [hqn]
  have hc := mean_lt_one h01 hnt
  have hc0 := mean_pos' hμ h01
  have hge := (bound_aux hμ h01 hnt).1
  obtain ⟨h1, h2, h3⟩ := averages hμ h01
  set c := ∫ r, r ∂μ with hcd
  -- the average message is at least `1 / n`
  have hs1 : ∀ x : Fin n → ℝ, (n + 1 : ℝ) - ∑ i, x i = 1 + ∑ i, (1 - x i) := fun x => by
    rw [sum_sub_distrib]; simp; ring
  have ii : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => x i) (Measure.pi fun _ : Fin n => μ) :=
    fun i => (measurePreserving_eval (fun _ : Fin n => μ) i).integrable_comp_of_integrable
      (int_id h01)
  have is : Integrable (fun x : Fin n → ℝ => ∑ i, x i) (Measure.pi fun _ : Fin n => μ) :=
    integrable_finsetSum _ fun i _ => ii i
  have es : ∫ x : Fin n → ℝ, ∑ i, x i ∂(Measure.pi fun _ : Fin n => μ) = n * c := by
    rw [integral_finsetSum _ fun i _ => ii i]
    have : ∀ i : Fin n, ∫ x : Fin n → ℝ, x i ∂(Measure.pi fun _ : Fin n => μ) = c := fun i =>
      integral_comp_eval (μ := fun _ : Fin n => μ) (i := i) (f := fun r : ℝ => r)
        measurable_id.aestronglyMeasurable
    rw [sum_congr rfl fun i _ => this i]; simp
  have ec : c = ∫ x, out n x ∂(Measure.pi fun _ : Fin n => μ) := by
    have : c = ∫ r, r ∂((Measure.pi fun _ : Fin n => μ).map (out n)) := by rw [← hmap]
    rw [this, integral_map (measurable_out n).aemeasurable (by fun_prop)]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set T : ℝ := n + 1 - n * c with hT
  have hTpos : 0 < T := by nlinarith
  have low : 1 / T ≤ c := by
    have io : Integrable (out n) (Measure.pi fun _ : Fin n => μ) :=
      Integrable.of_bound (measurable_out n).aestronglyMeasurable 1
        ((ae_pi h01 n).mono fun x hx => by
          have : 1 ≤ (n + 1 : ℝ) - ∑ i, x i := by
            rw [hs1]; have := sum_nonneg fun i (_ : i ∈ univ) => sub_nonneg.mpr (hx i).2
            linarith
          rw [out, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
          exact inv_le_one_of_one_le₀ this)
    have ig : Integrable (fun x : Fin n → ℝ => 1 / T + ((∑ i, x i) - n * c) * (1 / T ^ 2))
        (Measure.pi fun _ : Fin n => μ) :=
      (integrable_const _).add ((is.sub (integrable_const _)).mul_const _)
    have := integral_mono_ae ig io ((ae_pi h01 n).mono fun x hx => by
      have h5 : 1 ≤ (n + 1 : ℝ) - ∑ i, x i := by
        rw [hs1]; have := sum_nonneg fun i (_ : i ∈ univ) => sub_nonneg.mpr (hx i).2
        linarith
      simp only [out]
      set S := (n + 1 : ℝ) - ∑ i, x i with hS
      have : S⁻¹ - (1 / T + ((∑ i, x i) - n * c) * (1 / T ^ 2)) = (S - T) ^ 2 / (S * T ^ 2) := by
        have e : (∑ i, x i) - n * c = T - S := by rw [hT, hS]; ring
        have : S ≠ 0 := by linarith
        rw [e]; field_simp; ring
      have h6 : 0 ≤ (S - T) ^ 2 / (S * T ^ 2) := by
        have : 0 ≤ S := by linarith
        positivity
      linarith)
    have is' : Integrable (fun x : Fin n → ℝ => (∑ i, x i) - n * c)
        (Measure.pi fun _ : Fin n => μ) := is.sub (integrable_const _)
    rw [← ec, integral_add (integrable_const _) (is'.mul_const _),
      integral_mul_const, integral_sub is (integrable_const _), es] at this
    simpa using this
  have hnc : 1 ≤ n * c := by
    rw [div_le_iff₀ hTpos, hT] at low
    by_contra hh
    push Not at hh
    nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hh)]
  have hn2 : 2 ≤ n := by
    have : (1 : ℝ) < n := by nlinarith
    have : 1 < n := by exact_mod_cast this
    omega
  -- no message equals one
  have hat : μ {1} = 0 := by
    have e1 : μ {1} = μ {1} ^ n := by
      have : μ {1} = ((Measure.pi fun _ : Fin n => μ).map (out n)) {1} := by rw [← hmap]
      rw [Measure.map_apply (measurable_out n) (measurableSet_singleton _)] at this
      have e2 : (out n ⁻¹' {1} : Set (Fin n → ℝ)) =ᵐ[Measure.pi fun _ : Fin n => μ]
          (Set.pi Set.univ fun _ => {1}) := by
        filter_upwards [ae_pi h01 n] with x hx
        change out n x = 1 ↔ ∀ i, i ∈ Set.univ → x i ∈ ({1} : Set ℝ)
        rw [out, hs1, inv_eq_one]
        constructor
        · intro h i _
          have h0 : ∑ i, (1 - x i) = 0 := by linarith
          have := (sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (hx i).2).mp h0 i
            (mem_univ i)
          simp only [Set.mem_singleton_iff]; linarith
        · intro h
          have : ∀ i, 1 - x i = 0 := fun i => by
            have := h i (Set.mem_univ i); simp only [Set.mem_singleton_iff] at this; linarith
          simp [this]
      rw [measure_congr e2, Measure.pi_pi] at this
      simpa using this
    have hlt : μ.real {1} < 1 := by
      have := (ENNReal.toReal_lt_toReal (measure_ne_top μ {1}) ENNReal.one_ne_top).mpr
        (lt_of_le_of_ne prob_le_one hnt)
      simpa [Measure.real] using this
    by_contra h0
    have hpos : 0 < μ.real {1} := ENNReal.toReal_pos h0 (measure_ne_top _ _)
    have := pow_lt_self_of_lt_one₀ hpos hlt (by omega : 1 < n)
    have e3 : μ.real {1} = μ.real {1} ^ n := by
      have := congrArg ENNReal.toReal e1; rwa [ENNReal.toReal_pow] at this
    exact this.ne e3.symm
  have hw : ∫ b, ∫ a, both a b ∂μ ∂μ = 0 := by
    have hne : ∀ᵐ b ∂μ, b ≠ 1 := by
      rw [ae_iff]; simpa using hat
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hne.mono fun b hb => by simp [both, hb])]
    simp
  have hNp := giantNodes_pos hμ h01 hnt
  have hgm : D.giantMean μ = n + 1 := by
    have : D.giantDegrees μ = (n + 1) * D.giantNodes μ := by
      rw [giantDegrees, giantNodes, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      by_cases h0 : k = 0
      · subst h0
        have : inGiant 0 = ∅ := by ext x; simp [inGiant]
        simp [this]
      by_cases hp : D.p k = 0
      · simp [hp]
      · have := hd k h0 hp
        subst this
        rw [show (inGiant (n + 1)).indicator (fun _ => (((n + 1 : ℕ)) : ℝ))
          = fun x => (n + 1 : ℝ) * (inGiant (n + 1)).indicator (fun _ => (1 : ℝ)) x by
            funext x; by_cases hx : x ∈ inGiant (n + 1) <;> simp [hx]]
        rw [integral_const_mul]; ring
    rw [giantMean, this, mul_div_assoc, div_self hNp.ne', mul_one]
  refine le_antisymm hge ?_
  rw [giantPrefactor, h1, h3, hw, hgm, mul_div_mul_left _ _ hk.ne', sub_zero, div_one]
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [show (n + 1 - 1 : ℝ) = n by ring, le_div_iff₀ hn]
  nlinarith

/-- **The conjectured lower bound is true for random networks without degree correlations.**
`D` is any degree distribution with finite mean (nodes of degree 0, 1 and 2 are allowed),
`μ` any solution of the cavity equations (46) other than the trivial one.
The prefactor (50) of the giant component is at least `(⟨k⟩ - 2) / (⟨k⟩ - 1)`, where `⟨k⟩` is the
average degree in the giant component, and equality holds exactly when all nodes that have
any links have the same degree. -/
theorem conjecture_uncorrelated :
    (D.giantMean μ - 2) / (D.giantMean μ - 1) ≤ D.giantPrefactor μ ∧
    ((D.giantMean μ - 2) / (D.giantMean μ - 1) = D.giantPrefactor μ ↔
      ∃ d, ∀ k, k ≠ 0 → D.p k ≠ 0 → k = d) :=
  ⟨(bound_aux hμ h01 hnt).1, regular_of_eq hμ h01 hnt, eq_of_regular hμ h01 hnt⟩

end
end DegreeLaw
end DistinctSites
end

section
open MeasureTheory Finset
namespace DistinctSites
namespace DegreeLaw
variable (D : DegreeLaw)

/-- Law of the number of further links of the node at the end of a random link. -/
noncomputable def ν : Measure ℕ := Measure.sum fun n => ENNReal.ofReal (D.q n) • Measure.dirac n

lemma hasSum_q : HasSum D.q 1 := by
  have h1 : HasSum (fun k : ℕ => (k : ℝ) * D.p k) D.mean := D.summable_mean.hasSum
  have h2 := (hasSum_nat_add_iff' (f := fun k : ℕ => (k : ℝ) * D.p k) 1).mpr h1
  have h3 := h2.div_const D.mean
  have : D.mean ≠ 0 := D.mean_pos.ne'
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero, div_self this] at h3
  convert h3 using 1
  funext n; simp [q]

lemma ν_singleton (n : ℕ) : D.ν {n} = ENNReal.ofReal (D.q n) := by
  rw [ν, Measure.sum_apply _ (measurableSet_singleton n), tsum_eq_single n]
  · simp
  · intro m hm; simp [hm]

instance : IsProbabilityMeasure D.ν := ⟨by
  rw [ν, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg D.q_nonneg D.hasSum_q.summable, D.hasSum_q.tsum_eq]; simp⟩

/-- The random tree: the number of further links at every address. -/
noncomputable def P : Measure (List ℕ → ℕ) := Measure.infinitePi fun _ => D.ν
instance : IsProbabilityMeasure D.P := by unfold P; infer_instance

/-- The branch hanging at the `i`-th link. -/
def branch (i : ℕ) (ω : List ℕ → ℕ) : List ℕ → ℕ := fun v => ω (i :: v)

lemma measurable_branch (i : ℕ) : Measurable (branch i) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- `m` rounds of the message-passing iteration, started from `0`. -/
noncomputable def R : ℕ → (List ℕ → ℕ) → ℝ
  | 0, _ => 0
  | m + 1, ω => out (ω []) fun i => R m (branch i ω)

lemma out_mem {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ (n + 1 : ℝ) - ∑ i, x i ∧ out n x ∈ Set.Icc (0 : ℝ) 1 := by
  have : ∑ i, x i ≤ n := by
    have := sum_le_card_nsmul univ x 1 (fun i _ => (hx i).2); simpa using this
  have h1 : 1 ≤ (n + 1 : ℝ) - ∑ i, x i := by linarith
  exact ⟨h1, inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ h1⟩

lemma R_mem (m : ℕ) : ∀ ω, R m ω ∈ Set.Icc (0 : ℝ) 1 := by
  induction m with
  | zero => intro ω; simp [R]
  | succ m ih => intro ω; exact (out_mem fun i => ih _).2

lemma R_mono (m : ℕ) : ∀ ω, R m ω ≤ R (m + 1) ω := by
  induction m with
  | zero => intro ω; exact (R_mem 1 ω).1
  | succ m ih =>
    intro ω
    change out _ _ ≤ out _ _
    refine inv_anti₀ (by linarith [(out_mem (n := ω []) fun i => R_mem (m + 1) (branch i ω)).1]) ?_
    exact sub_le_sub_left (sum_le_sum fun i _ => ih _) _

lemma measurable_by_root {g : ℕ → (List ℕ → ℕ) → ℝ} (hg : ∀ n, Measurable (g n)) :
    Measurable fun ω => g (ω []) ω := by
  intro s hs
  have : (fun ω => g (ω []) ω) ⁻¹' s = ⋃ n, {ω : List ℕ → ℕ | ω [] = n} ∩ g n ⁻¹' s := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iUnion fun n =>
    (measurable_pi_apply (X := fun _ : List ℕ => ℕ) [] (measurableSet_singleton n)).inter (hg n hs)

lemma measurable_R (m : ℕ) : Measurable (R m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    exact measurable_by_root (g := fun n ω => out n fun i => R m (branch i ω)) fun n =>
      (measurable_out n).comp (Measurable.of_eval fun i => ih.comp (measurable_branch _))

/-- The limit of the iteration. -/
noncomputable def Rlim (ω : List ℕ → ℕ) : ℝ := ⨆ m, R m ω

lemma tendsto_R (ω) : Filter.Tendsto (fun m => R m ω) Filter.atTop (nhds (Rlim ω)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun m => R_mono m ω)
    ⟨1, by rintro _ ⟨m, rfl⟩; exact (R_mem m ω).2⟩

lemma Rlim_mem (ω) : Rlim ω ∈ Set.Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (tendsto_R ω) (Filter.Eventually.of_forall fun m => R_mem m ω)

lemma measurable_Rlim : Measurable Rlim :=
  measurable_of_tendsto_metrizable measurable_R (tendsto_pi_nhds.mpr tendsto_R)

/-- The limit solves the cavity equation at the root. -/
lemma Rlim_eq (ω) : Rlim ω = out (ω []) fun i => Rlim (branch i ω) := by
  refine tendsto_nhds_unique ((Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_R ω)) ?_
  change Filter.Tendsto (fun m => ((ω [] + 1 : ℝ) - ∑ i : Fin (ω []), R m (branch i ω))⁻¹) _ _
  refine (tendsto_const_nhds.sub (tendsto_finsetSum _ fun i _ => tendsto_R _)).inv₀ ?_
  have := (out_mem (n := ω []) fun i => Rlim_mem (branch i ω)).1
  linarith

/-- Addresses used to separate the root from its first `n` branches. -/
def addr (n : ℕ) : Fin (n + 1) × List ℕ → List ℕ := fun z =>
  Fin.cases (if z.2 = [] then [] else n :: z.2) (fun i : Fin n => (i : ℕ) :: z.2) z.1

lemma addr_inj (n : ℕ) : Function.Injective (addr n) := by
  rintro ⟨i, v⟩ ⟨j, w⟩ h
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero =>
      simp only [addr, Fin.cases_zero] at h
      split_ifs at h with h1 h2 h2
      · simp [h1, h2]
      · simpa using h
    | succ j =>
      simp only [addr, Fin.cases_zero, Fin.cases_succ] at h
      split_ifs at h
      have := j.2; simp at h; omega
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      simp only [addr, Fin.cases_zero, Fin.cases_succ] at h
      split_ifs at h
      have := i.2; simp at h; omega
    | succ j =>
      simp only [addr, Fin.cases_succ] at h
      simp only [List.cons.injEq] at h
      rw [Fin.ext h.1, h.2]

lemma map_reindex {κ : Type*} (e : κ → List ℕ) (he : Function.Injective e) :
    D.P.map (fun ω k => ω (e k)) = Measure.infinitePi fun _ : κ => D.ν := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have mf : Measurable fun (ω : List ℕ → ℕ) (k : κ) => ω (e k) := by fun_prop
  rw [Measure.map_apply mf
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let t' : List ℕ → Set ℕ := fun v => ⋂ k ∈ s, {x | e k = v → x ∈ t k}
  have h1 : (fun ω k => ω (e k)) ⁻¹' ((s : Set κ).pi t)
      = ((s.map ⟨e, he⟩ : Finset (List ℕ)) : Set (List ℕ)).pi t' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, mem_coe, mem_map, Function.Embedding.coeFn_mk,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, t', Set.mem_iInter,
      Set.mem_ofPred_eq]
    exact ⟨fun h k hk k' hk' hkk => hkk ▸ h k' hk', fun h k hk => h k hk k hk rfl⟩
  rw [h1, P, Measure.infinitePi_pi _ fun v _ => MeasurableSet.of_discrete, prod_map]
  refine prod_congr rfl fun k hk => ?_
  congr 1
  ext x
  simp only [Function.Embedding.coeFn_mk, t', Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun h => h k hk rfl, fun h k' _ hkk => he hkk ▸ h⟩

/-- The root and the first `n` branches are independent, and each branch is distributed like
the whole tree. -/
lemma root_branches (n : ℕ) {B : Set (Fin n → List ℕ → ℕ)} (hB : MeasurableSet B) :
    D.P {ω | ω [] = n ∧ (fun i : Fin n => branch i ω) ∈ B}
      = ENNReal.ofReal (D.q n) * (Measure.pi fun _ : Fin n => D.P) B := by
  have h1 := D.map_reindex (addr n) (addr_inj n)
  have h2 : D.P.map (fun ω (i : Fin (n + 1)) (v : List ℕ) => ω (addr n (i, v)))
      = Measure.pi fun _ : Fin (n + 1) => D.P := by
    rw [← Measure.infinitePi_eq_pi]
    have := Measure.infinitePi_map_curry (ι := Fin (n + 1)) (κ := List ℕ) (X := ℕ) (fun _ _ => D.ν)
    unfold P at h1 ⊢
    rw [← this]
    rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => D.P) 0
  have hA : MeasurableSet {w : List ℕ → ℕ | w [] = n} :=
    measurable_pi_apply (X := fun _ : List ℕ => ℕ) [] (measurableSet_singleton n)
  have h3 : {ω : List ℕ → ℕ | ω [] = n ∧ (fun i : Fin n => branch i ω) ∈ B}
      = (fun ω (i : Fin (n + 1)) (v : List ℕ) => ω (addr n (i, v))) ⁻¹'
        ((MeasurableEquiv.piFinSuccAbove (fun _ => List ℕ → ℕ) 0) ⁻¹'
          ({w : List ℕ → ℕ | w [] = n} ×ˢ B)) := by
    ext ω
    have e : (MeasurableEquiv.piFinSuccAbove (fun _ => List ℕ → ℕ) 0)
        (fun (i : Fin (n + 1)) (v : List ℕ) => ω (addr n (i, v)))
        = ((fun v => ω (addr n (0, v))), fun i : Fin n => branch i ω) := rfl
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [e]
    simp [addr]
  rw [h3, ← Measure.map_apply (by fun_prop) (mp.measurable (hA.prod hB)), h2,
    mp.measure_preimage (hA.prod hB).nullMeasurableSet, Measure.prod_prod]
  congr 1
  rw [← ν_singleton]
  have := measurePreserving_eval_infinitePi (fun _ : List ℕ => D.ν) []
  exact this.measure_preimage (measurableSet_singleton n).nullMeasurableSet

/-- Law of the limiting message. -/
noncomputable def law : Measure ℝ := D.P.map Rlim
instance : IsProbabilityMeasure D.law := by
  unfold law; exact (Measure.isProbabilityMeasure_map_iff measurable_Rlim.aemeasurable).mpr inferInstance

theorem law_isCavityLaw : D.IsCavityLaw D.law := by
  unfold IsCavityLaw
  ext s hs
  rw [Measure.sum_apply _ hs]
  conv_lhs => rw [law, Measure.map_apply measurable_Rlim hs]
  have hm : ∀ n, MeasurableSet ((fun w : Fin n → List ℕ → ℕ => out n fun i => Rlim (w i)) ⁻¹' s) :=
    fun n => ((measurable_out n).comp (Measurable.of_eval fun i =>
      measurable_Rlim.comp (measurable_pi_apply i))) hs
  have h1 : Rlim ⁻¹' s = ⋃ n, {ω : List ℕ → ℕ | ω [] = n ∧ (fun i : Fin n => branch i ω) ∈
      (fun w : Fin n → List ℕ → ℕ => out n fun i => Rlim (w i)) ⁻¹' s} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [Rlim_eq ω]; simp
  rw [h1, measure_iUnion]
  · refine tsum_congr fun n => ?_
    rw [D.root_branches n (hm n), smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_out n) hs]
    congr 1
    have : (Measure.pi fun _ : Fin n => D.law) = (Measure.pi fun _ : Fin n => D.P).map
        fun w i => Rlim (w i) :=
      (Measure.pi_map_pi fun _ => measurable_Rlim.aemeasurable).symm
    have mg : Measurable fun (w : Fin n → List ℕ → ℕ) (i : Fin n) => Rlim (w i) :=
      Measurable.of_eval fun i => measurable_Rlim.comp (measurable_pi_apply i)
    rw [this, Measure.map_apply mg (measurable_out n hs)]
    rfl
  · intro a b hab
    refine Set.disjoint_left.mpr fun ω h1 h2 => hab (h1.1.symm.trans h2.1)
  · intro n
    exact (measurable_pi_apply (X := fun _ : List ℕ => ℕ) [] (measurableSet_singleton n)).inter
      ((Measurable.of_eval fun i : Fin n => measurable_branch i) (hm n))

theorem law_mem : ∀ᵐ r ∂D.law, r ∈ Set.Icc (0 : ℝ) 1 := by
  rw [law]
  refine (ae_map_iff measurable_Rlim.aemeasurable (p := fun r => r ∈ Set.Icc (0 : ℝ) 1)
    measurableSet_Icc).mpr ?_
  exact Filter.Eventually.of_forall Rlim_mem

/-- If no node has one or two links, the messages are at most `1 / 2`. -/
theorem law_nontrivial (h1 : D.p 1 = 0) (h2 : D.p 2 = 0) : D.law {1} = 0 := by
  have h : ∀ᵐ ω ∂D.P, ∀ v, 2 ≤ ω v := by
    rw [ae_all_iff]; intro v
    have hν : ∀ᵐ n ∂D.ν, 2 ≤ n := by
      rw [ν, Measure.ae_sum_iff]
      intro n
      by_cases hn : 2 ≤ n
      · exact Measure.ae_smul_measure (by simp [ae_dirac_eq, hn]) _
      · have : D.q n = 0 := by
          interval_cases n
          · simp [q, h1]
          · simp only [q]; norm_num [h2]
        simp [this]
    exact (measurePreserving_eval_infinitePi (fun _ : List ℕ => D.ν) v).quasiMeasurePreserving.ae hν
  have hb : ∀ m ω, (∀ v, 2 ≤ ω v) → R m ω ≤ 1 / 2 := by
    intro m
    induction m with
    | zero => intro ω _; norm_num [R]
    | succ m ih =>
      intro ω hω
      have h3 : ∑ i : Fin (ω []), R m (branch i ω) ≤ ω [] * (1 / 2) := by
        have := sum_le_card_nsmul univ (fun i : Fin (ω []) => R m (branch i ω)) (1 / 2)
          (fun i _ => ih _ fun v => hω _)
        simpa using this
      have h4 : (2 : ℝ) ≤ ω [] := by exact_mod_cast hω []
      change ((ω [] + 1 : ℝ) - ∑ i : Fin (ω []), R m (branch i ω))⁻¹ ≤ 1 / 2
      rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  rw [law, Measure.map_apply measurable_Rlim (measurableSet_singleton _)]
  refine measure_mono_null (t := {ω | ¬ ∀ v, 2 ≤ ω v}) (fun ω hω hv => ?_) h
  have : Rlim ω ≤ 1 / 2 := le_of_tendsto' (tendsto_R ω) fun m => hb m ω hv
  have h5 : Rlim ω = 1 := hω
  linarith

variable {D} in
/-- Without a message equal to `1` every node with a link is in the giant component: the averages
are those of the whole network. -/
theorem whole_network {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : μ {1} = 0) :
    D.giantDegrees μ = D.mean ∧ D.giantNodes μ = 1 - D.p 0 := by
  have hne : ∀ k : ℕ, k ≠ 0 → ∀ᵐ x ∂(Measure.pi fun _ : Fin k => μ), x ∈ inGiant k := by
    intro k hk
    have : ∀ᵐ r ∂μ, r ≠ 1 := by rw [ae_iff]; simpa using h
    have i : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    exact ((measurePreserving_eval (fun _ : Fin k => μ) i).quasiMeasurePreserving.ae this).mono
      fun x hx => ⟨i, hx⟩
  have h0 : inGiant 0 = ∅ := by ext x; simp [inGiant]
  constructor
  · unfold giantDegrees mean
    refine tsum_congr fun k => ?_
    by_cases hk : k = 0
    · subst hk; simp
    · rw [integral_congr_ae (g := fun _ => (k : ℝ))
        ((hne k hk).mono fun x hx => Set.indicator_of_mem hx _)]
      simp [mul_comm]
  · unfold giantNodes
    have e : (fun k => D.p k * ∫ x, (inGiant k).indicator (fun _ => (1 : ℝ)) x
        ∂(Measure.pi fun _ : Fin k => μ)) = fun k => D.p k - if k = 0 then D.p 0 else 0 := by
      funext k
      by_cases hk : k = 0
      · subst hk; simp [h0]
      · rw [integral_congr_ae (g := fun _ => (1 : ℝ))
          ((hne k hk).mono fun x hx => Set.indicator_of_mem hx _)]
        simp [hk]
    rw [e]
    exact (D.total.sub (hasSum_ite_eq 0 (D.p 0))).tsum_eq

/-- **Networks in which every node has at least three links.** The cavity equations have a
non-trivial solution, and the prefactor of the network, `B = (∑ₖ pₖ E[k - ∑ m]) / ⟨k⟩`, is at least
`(⟨k⟩ - 2) / (⟨k⟩ - 1)`, with equality only for the regular network. -/
theorem conjecture_min_degree_three (h0 : D.p 0 = 0) (h1 : D.p 1 = 0) (h2 : D.p 2 = 0) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ D.IsCavityLaw μ ∧
      (∀ᵐ r ∂μ, r ∈ Set.Icc (0 : ℝ) 1) ∧ μ {1} = 0 ∧
      (D.mean - 2) / (D.mean - 1) ≤
        (∑' k, D.p k * ∫ x, ((k : ℝ) - ∑ i, x i) ∂(Measure.pi fun _ : Fin k => μ)) / D.mean ∧
      ((D.mean - 2) / (D.mean - 1) =
        (∑' k, D.p k * ∫ x, ((k : ℝ) - ∑ i, x i) ∂(Measure.pi fun _ : Fin k => μ)) / D.mean ↔
        ∃ d, ∀ k, D.p k ≠ 0 → k = d) := by
  have hn := D.law_nontrivial h1 h2
  have hw := whole_network (D := D) hn
  have hm := conjecture_uncorrelated D.law_isCavityLaw D.law_mem (by rw [hn]; simp)
  have e : D.giantMean D.law = D.mean := by rw [giantMean, hw.1, hw.2, h0]; simp
  rw [giantPrefactor, e, hw.1] at hm
  refine ⟨D.law, inferInstance, D.law_isCavityLaw, D.law_mem, hn, hm.1, hm.2.trans ?_⟩
  exact ⟨fun ⟨d, hd⟩ => ⟨d, fun k hk => hd k (fun hk0 => hk (hk0 ▸ h0)) hk⟩,
    fun ⟨d, hd⟩ => ⟨d, fun k _ hk => hd k hk⟩⟩

end DegreeLaw
end DistinctSites
end

#print axioms DistinctSites.conjecture_false
#print axioms DistinctSites.DegreeLaw.conjecture_uncorrelated
#print axioms DistinctSites.DegreeLaw.conjecture_min_degree_three
