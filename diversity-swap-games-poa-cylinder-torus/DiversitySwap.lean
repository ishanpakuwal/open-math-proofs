import Mathlib

open Finset

namespace DSG

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {C : Type} [Fintype C] [DecidableEq C] (col : V → C)

/-- number of neighbours of `v` with colour `c` -/
def nc (c : C) (v : V) : ℕ := ((G.neighborFinset v).filter (fun w => col w = c)).card

/-- number of same-coloured neighbours -/
def s (v : V) : ℕ := nc G col (col v) v

/-- colour class -/
def cls (c : C) : Finset V := univ.filter (fun v => col v = c)

/-- edge-ends from class `b` into colour `a`: Σ_{v ∈ b} n_a(v) -/
def e (a b : C) : ℕ := ∑ v ∈ cls col b, nc G col a v

lemma sum_nc (v : V) : ∑ c, nc G col c v = G.degree v := by
  unfold nc
  rw [← G.card_neighborFinset_eq_degree]
  exact (card_eq_sum_card_fiberwise (f := col) (by intro x _; exact mem_univ _)).symm

lemma nc_eq_sum (c : C) (v : V) : nc G col c v = ∑ w, if G.Adj v w ∧ col w = c then 1 else 0 := by
  unfold nc
  rw [card_eq_sum_ones, sum_filter]
  rw [← sum_subset (subset_univ (G.neighborFinset v))]
  · apply sum_congr rfl; intro w hw; simp [SimpleGraph.mem_neighborFinset] at hw; simp [hw]
  · intro w _ hw; simp [SimpleGraph.mem_neighborFinset] at hw; simp [hw]

lemma e_eq (a b : C) : e G col a b = ∑ v, ∑ w, if col v = b ∧ G.Adj v w ∧ col w = a then 1 else 0 := by
  unfold e cls
  rw [sum_filter]
  apply sum_congr rfl; intro v _
  by_cases h : col v = b
  · simp only [h, if_true, nc_eq_sum, true_and]
  · simp [h]

lemma e_symm (a b : C) : e G col a b = e G col b a := by
  rw [e_eq, e_eq, sum_comm]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  by_cases h1 : col x = a <;> by_cases h2 : col y = b <;> by_cases h3 : G.Adj x y <;>
    simp_all [G.adj_comm]

lemma sum_cls (f : V → ℕ) : ∑ b, ∑ v ∈ cls col b, f v = ∑ v, f v := by
  unfold cls
  exact sum_fiberwise univ col f

lemma col_sum (a : C) : ∑ v, nc G col a v = ∑ v ∈ cls col a, G.degree v := by
  simp_rw [nc_eq_sum]
  rw [sum_comm]
  unfold cls
  rw [sum_filter]
  apply sum_congr rfl; intro w _
  rw [← G.card_neighborFinset_eq_degree, card_eq_sum_ones, ← sum_subset (subset_univ (G.neighborFinset w))]
  · split_ifs with h
    · apply sum_congr rfl; intro x hx; simp [SimpleGraph.mem_neighborFinset] at hx; simp [h, G.adj_comm, hx]
    · simp [h]
  · intro x _ hx; simp [SimpleGraph.mem_neighborFinset] at hx; simp [G.adj_comm, hx]

lemma row (a : C) : ∑ b, e G col a b = ∑ v ∈ cls col a, G.degree v := by
  unfold e; rw [sum_cls]; exact col_sum G col a


/-- utility U# of an agent of colour `c` placed at `p` under assignment `f`:
number of neighbours of `p` with a colour different from `c` -/
def util (f : V → C) (c : C) (p : V) : ℕ := ((G.neighborFinset p).filter (fun w => f w ≠ c)).card

/-- swap equilibrium: no two agents of different colours both strictly gain by exchanging places -/
def Stable : Prop :=
  ∀ u v, col u ≠ col v →
    ¬ (util G col (col u) u < util G (col ∘ Equiv.swap u v) (col u) v ∧
       util G col (col v) v < util G (col ∘ Equiv.swap u v) (col v) u)

lemma util_add (f : V → C) (c : C) (p : V) :
    util G f c p + ((G.neighborFinset p).filter (fun w => f w = c)).card = G.degree p := by
  unfold util
  rw [← G.card_neighborFinset_eq_degree, add_comm]
  exact card_filter_add_card_filter_not _

lemma swap_same (u v : V) (h : col u ≠ col v) :
    ((G.neighborFinset v).filter (fun w => (col ∘ Equiv.swap u v) w = col u)).card
      + (if G.Adj u v then 1 else 0) = nc G col (col u) v := by
  have huv : u ≠ v := fun e => h (e ▸ rfl)
  have hset : (G.neighborFinset v).filter (fun w => (col ∘ Equiv.swap u v) w = col u)
      = ((G.neighborFinset v).filter (fun w => col w = col u)).erase u := by
    ext w
    simp only [mem_filter, mem_erase, SimpleGraph.mem_neighborFinset, Function.comp]
    constructor
    · rintro ⟨hw, hc⟩
      have hwv : w ≠ v := fun e => by subst e; exact G.irrefl hw
      by_cases hwu : w = u
      · subst hwu; rw [Equiv.swap_apply_left] at hc; exact absurd hc.symm h
      · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv] at hc; exact ⟨hwu, hw, hc⟩
    · rintro ⟨hwu, hw, hc⟩
      have hwv : w ≠ v := fun e => by subst e; exact G.irrefl hw
      rw [Equiv.swap_apply_of_ne_of_ne hwu hwv]; exact ⟨hw, hc⟩
  rw [hset]; unfold nc
  by_cases ha : G.Adj u v
  · have hm : u ∈ (G.neighborFinset v).filter (fun w => col w = col u) := by
      simp [SimpleGraph.mem_neighborFinset, G.adj_comm, ha]
    rw [if_pos ha, card_erase_of_mem hm]
    have := card_pos.mpr ⟨u, hm⟩; omega
  · have hm : u ∉ (G.neighborFinset v).filter (fun w => col w = col u) := by
      simp [SimpleGraph.mem_neighborFinset, G.adj_comm, ha]
    rw [if_neg ha, erase_eq_of_notMem hm]; simp

/-- the no-swap condition in counting form (regular graph) -/
lemma noswap {δ : ℕ} (hreg : ∀ v, G.degree v = δ) (hst : Stable G col) (u v : V) (h : col u ≠ col v) :
    s G col u + (if G.Adj u v then 1 else 0) ≤ nc G col (col u) v ∨
    s G col v + (if G.Adj u v then 1 else 0) ≤ nc G col (col v) u := by
  have h1 := swap_same G col u v h
  have h2 := swap_same G col v u (Ne.symm h)
  have hsw : Equiv.swap v u = Equiv.swap u v := Equiv.swap_comm v u
  rw [hsw] at h2
  have hvu : G.Adj v u ↔ G.Adj u v := G.adj_comm v u
  simp only [hvu] at h2
  have a1 := util_add G (col ∘ Equiv.swap u v) (col u) v
  have a2 := util_add G (col ∘ Equiv.swap u v) (col v) u
  have a3 := util_add G col (col u) u
  have a4 := util_add G col (col v) v
  have hs1 : s G col u = ((G.neighborFinset u).filter (fun w => col w = col u)).card := rfl
  have hs2 : s G col v = ((G.neighborFinset v).filter (fun w => col w = col v)).card := rfl
  rw [hreg] at a1 a2 a3 a4
  by_contra hc
  push Not at hc
  apply hst u v h
  split_ifs at h1 h2 hc <;> constructor <;> omega

section counting
variable {δ K : ℕ}

lemma e_self (a : C) : e G col a a = ∑ v ∈ cls col a, s G col v := by
  unfold e s; apply sum_congr rfl; intro v hv; simp [cls] at hv; rw [hv]

lemma D_eq : ∑ v, s G col v = ∑ a, e G col a a := by
  rw [← sum_cls col]; apply sum_congr rfl; intro a _; rw [e_self]

lemma row_le (hreg : ∀ v, G.degree v = δ) (hK : ∀ c, (cls col c).card ≤ K) (a : C) :
    ∑ b, e G col a b ≤ δ * K := by
  rw [row]; simp only [hreg, sum_const, smul_eq_mul]; rw [mul_comm]; exact Nat.mul_le_mul_left _ (hK a)

lemma e_ge (a b : C) (g : V → ℕ) (h : ∀ v ∈ cls col b, g v ≤ nc G col a v) :
    ∑ v ∈ cls col b, g v ≤ e G col a b := sum_le_sum h

lemma e_ge' (a b : C) (g : V → ℕ) (h : ∀ u ∈ cls col a, g u ≤ nc G col b u) :
    ∑ u ∈ cls col a, g u ≤ e G col a b := by rw [e_symm]; exact sum_le_sum h

lemma sum_T_nc (hreg : ∀ v, G.degree v = δ) (T : Finset C) (v : V) : ∑ c ∈ T, nc G col c v ≤ δ := by
  rw [← hreg v, ← sum_nc G col v]; exact sum_le_sum_of_subset (subset_univ T)

lemma nc_two (hreg : ∀ v, G.degree v = δ) {c c' : C} (h : c ≠ c') (v : V) : nc G col c v + nc G col c' v ≤ δ := by
  have := sum_T_nc G col hreg {c, c'} v; rwa [sum_pair h] at this

lemma nc_three (hreg : ∀ v, G.degree v = δ) {c c' c'' : C} (h1 : c ≠ c') (h2 : c ≠ c'') (h3 : c' ≠ c'') (v : V) :
    nc G col c v + nc G col c' v + nc G col c'' v ≤ δ := by
  have := sum_T_nc G col hreg {c, c', c''} v
  rw [sum_insert (by simp [h1, h2]), sum_pair h3] at this; omega

lemma s_le (hreg : ∀ v, G.degree v = δ) (v : V) : s G col v ≤ δ := by
  have := sum_T_nc G col hreg {col v} v; simpa [s] using this

/-- count of vertices of colour `a` satisfying `p` -/
def cnt (a : C) (p : V → Prop) [DecidablePred p] : ℕ := ((cls col a).filter p).card

lemma sum_ind (a : C) (p : V → Prop) [DecidablePred p] (m : ℕ) :
    ∑ v ∈ cls col a, (if p v then m else 0) = m * cnt col a p := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]; rfl

/-- the min lemma: pairwise covering of positive vertices gives e ≥ min of the counts -/
lemma min_lemma (a b : C) (p q : V → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ u ∈ cls col a, ∀ v ∈ cls col b, p u → q v → 1 ≤ nc G col a v ∨ 1 ≤ nc G col b u) :
    min (cnt col a p) (cnt col b q) ≤ e G col a b := by
  by_cases hall : ∀ u ∈ cls col a, p u → 1 ≤ nc G col b u
  · have := e_ge' G col a b (fun u => if p u then 1 else 0) (by
      intro u hu; split_ifs with hp; exact hall u hu hp; exact Nat.zero_le _)
    rw [sum_ind, one_mul] at this; omega
  · push Not at hall
    obtain ⟨u, hu, hp, hz⟩ := hall
    have := e_ge G col a b (fun v => if q v then 1 else 0) (by
      intro v hv; split_ifs with hq
      · rcases h u hu v hv hp hq with h1 | h1; exact h1; omega
      · exact Nat.zero_le _)
    rw [sum_ind, one_mul] at this; omega

end counting

section cases
variable {δ K : ℕ}

abbrev y (a : C) : ℕ := cnt col a (fun v => 1 ≤ s G col v)
abbrev z (a : C) : ℕ := cnt col a (fun v => s G col v = 2)

lemma dom (hreg : ∀ v, G.degree v = δ) (hK : ∀ c, (cls col c).card ≤ K) (a : C)
    (h : ∀ b, e G col b b ≤ e G col a b) : ∑ v, s G col v ≤ δ * K := by
  rw [D_eq]; exact (sum_le_sum (fun b _ => h b)).trans (row_le G col hreg hK a)

lemma case_max (hreg : ∀ v, G.degree v = δ) (hK : ∀ c, (cls col c).card ≤ K) (hst : Stable G col)
    (u : V) (hu : s G col u = δ) : ∑ v, s G col v ≤ δ * K := by
  apply dom G col hreg hK (col u)
  intro b
  by_cases hb : b = col u
  · rw [hb]
  · have : e G col b b = 0 := by
      rw [e_self]; apply sum_eq_zero; intro v hv
      simp [cls] at hv
      have hcv : col u ≠ col v := by rw [hv]; exact Ne.symm hb
      have h1 := noswap G col hreg hst u v hcv
      have h2 := nc_two G col hreg hcv u
      have h3 := nc_two G col hreg (Ne.symm hcv) v
      have hs : s G col u = nc G col (col u) u := rfl
      have hs' : s G col v = nc G col (col v) v := rfl
      split_ifs at h1 <;> omega
    rw [this]; exact Nat.zero_le _

lemma s_le_one_sum (a : C) (h : ∀ v, s G col v ≤ 1) : e G col a a = y G col a := by
  rw [e_self, y, cnt, card_eq_sum_ones, sum_filter]
  apply sum_congr rfl; intro v _; have := h v; split_ifs <;> omega

lemma case_one (hreg : ∀ v, G.degree v = δ) (hK : ∀ c, (cls col c).card ≤ K) (hst : Stable G col)
    (h : ∀ v, s G col v ≤ 1) : ∑ v, s G col v ≤ δ * K := by
  rcases (univ : Finset C).eq_empty_or_nonempty with hC | hC
  · have : ∑ v, s G col v = 0 := sum_eq_zero (fun v _ => absurd (mem_univ (col v)) (by rw [hC]; simp))
    omega
  obtain ⟨a, -, ha⟩ := exists_max_image univ (y G col) hC
  · apply dom G col hreg hK a
    intro b
    by_cases hb : b = a
    · rw [hb]
    · rw [s_le_one_sum G col b h]
      have hm := min_lemma G col a b (fun v => 1 ≤ s G col v) (fun v => 1 ≤ s G col v) (by
        intro u hu v hv pu qv
        simp [cls] at hu hv
        have hcv : col u ≠ col v := by rw [hu, hv]; exact Ne.symm hb
        have := noswap G col hreg hst u v hcv
        rw [hu, hv] at this; split_ifs at this <;> omega)
      have := ha b (mem_univ _); simp only [y] at this ⊢; omega
end cases

section casedm1
variable {δ K : ℕ}

lemma sum_cls_ite (a : C) (f : V → ℕ) : ∑ v ∈ cls col a, f v = ∑ v, if col v = a then f v else 0 := by
  unfold cls; rw [sum_filter]

lemma card_cls (a : C) : (cls col a).card = ∑ v, if col v = a then 1 else 0 := by
  rw [card_eq_sum_ones, sum_cls_ite]

lemma colsum' (hreg : ∀ v, G.degree v = δ) (a : C) :
    ∑ v, nc G col a v = δ * (cls col a).card := by
  rw [col_sum, sum_cls_ite, card_cls, mul_sum]; apply sum_congr rfl; intro v _; split_ifs <;> simp [hreg]

lemma case_dm1 (hreg : ∀ v, G.degree v = δ) (hK : ∀ c, (cls col c).card ≤ K) (hst : Stable G col)
    (hδ : δ = 3 ∨ δ = 4) (hmax : ∀ v, s G col v ≤ δ - 1) (u0 : V) (hu0 : s G col u0 = δ - 1) :
    ∑ v, s G col v ≤ δ * K := by
  set a := col u0 with ha
  have hδ3 : 3 ≤ δ := by omega
  -- every vertex outside a has s ≤ 1, and the basic alternative w.r.t. a top
  have alt : ∀ u v, col u = a → s G col u = δ - 1 → col v ≠ a → 1 ≤ s G col v →
      δ - 1 ≤ nc G col a v ∨ 1 ≤ nc G col (col v) u := by
    intro u v hu hsu hv hsv
    have hcv : col u ≠ col v := by rw [hu]; exact Ne.symm hv
    have := noswap G col hreg hst u v hcv
    rw [hu] at this; split_ifs at this <;> omega
  have out1 : ∀ v, col v ≠ a → s G col v ≤ 1 := by
    intro v hv
    by_contra hc; push Not at hc
    have hcv : col u0 ≠ col v := Ne.symm hv
    have h1 := noswap G col hreg hst u0 v hcv
    have h2 := nc_two G col hreg hcv u0
    have h3 := nc_two G col hreg (Ne.symm hcv) v
    have hs : s G col u0 = nc G col (col u0) u0 := rfl
    have hs' : s G col v = nc G col (col v) v := rfl
    split_ifs at h1 <;> omega
  -- global sums
  set A := ∑ v, if col v = a then s G col v else 0 with hA
  set B := ∑ v, if col v = a then 0 else s G col v with hB
  have hD : ∑ v, s G col v = A + B := by
    rw [hA, hB, ← sum_add_distrib]; apply sum_congr rfl; intro v _; split_ifs <;> simp
  have hN : ∑ v, nc G col a v = A + ∑ v, (if col v = a then 0 else nc G col a v) := by
    rw [hA, ← sum_add_distrib]; apply sum_congr rfl; intro v _
    split_ifs with h
    · simp [s, h]
    · simp
  have hcol := colsum' G col hreg a
  have hKa := hK a
  set T := ∑ v, if col v = a ∧ s G col v = δ - 1 then 1 else 0 with hT
  have hAle : A ≤ (δ - 2) * (cls col a).card + T := by
    rw [hA, hT, card_cls, mul_sum, ← sum_add_distrib]; apply sum_le_sum; intro v _
    have := hmax v
    by_cases h1 : col v = a <;> by_cases h2 : s G col v = δ - 1 <;> simp [h1, h2] <;> omega
  have hTle : T ≤ (cls col a).card := by
    rw [hT, card_cls]; apply sum_le_sum; intro v _; split_ifs <;> simp_all
  by_cases hsub : ∃ c, c ≠ a ∧ ∀ u, col u = a → s G col u = δ - 1 → 1 ≤ nc G col c u
  · obtain ⟨c, hca, hc⟩ := hsub
    -- vertices outside a ∪ c with s = 1 have ≥ δ-1 neighbours in a
    have far : ∀ v, col v ≠ a → col v ≠ c → 1 ≤ s G col v → δ - 1 ≤ nc G col a v := by
      intro v hva hvc hsv
      rcases alt u0 v rfl hu0 hva hsv with h | h
      · exact h
      · have h3 := nc_three G col hreg (c := a) (c' := c) (c'' := col v) (Ne.symm hca) (Ne.symm hva) (Ne.symm hvc) u0
        have := hc u0 rfl hu0
        have hs : s G col u0 = nc G col a u0 := rfl
        omega
    set Bc := ∑ v, if col v = c then s G col v else 0 with hBc
    set Bo := ∑ v, if col v = a ∨ col v = c then 0 else s G col v with hBo
    have hBsplit : B = Bc + Bo := by
      rw [hB, hBc, hBo, ← sum_add_distrib]; apply sum_congr rfl; intro v _
      by_cases h1 : col v = a <;> by_cases h2 : col v = c <;> simp_all
    have hBc_le : Bc ≤ K := by
      refine le_trans ?_ (hK c); rw [hBc, card_cls]; apply sum_le_sum; intro v _
      split_ifs with h1
      · have := out1 v (by rw [h1]; exact hca); simpa using this
      · simp
    -- edges from a to c at least T
    have hec : T ≤ ∑ v, if col v = c then nc G col a v else 0 := by
      have h := e_ge' G col a c (fun u => if s G col u = δ - 1 then 1 else 0) (by
        intro u hu; simp [cls] at hu; split_ifs with h; exact hc u hu h; exact Nat.zero_le _)
      unfold e at h; rw [sum_cls_ite, sum_cls_ite] at h
      refine le_trans (le_of_eq ?_) h; rw [hT]; apply sum_congr rfl; intro v _
      by_cases h1 : col v = a <;> by_cases h2 : s G col v = δ - 1 <;> simp [h1, h2]
    have hfar : (δ - 1) * Bo + (∑ v, if col v = c then nc G col a v else 0)
        ≤ ∑ v, (if col v = a then 0 else nc G col a v) := by
      rw [hBo, mul_sum, ← sum_add_distrib]; apply sum_le_sum; intro v _
      by_cases h1 : col v = a
      · have : col v ≠ c := by rw [h1]; exact Ne.symm hca
        simp [h1, this, hca, Ne.symm hca]
      · by_cases h2 : col v = c
        · simp [h1, h2, hca, Ne.symm hca]
        · simp only [h1, h2, false_or, if_false, add_zero]
          have := out1 v h1
          by_cases h3 : 1 ≤ s G col v
          · have := far v h1 h2 h3
            have : s G col v = 1 := by omega
            rw [this]; omega
          · have : s G col v = 0 := by omega
            rw [this]; simp
    rcases hδ with h | h <;> subst h <;> simp only [Nat.reduceSub] at * <;> nlinarith
  · push Not at hsub
    have far : ∀ v, col v ≠ a → 1 ≤ s G col v → δ - 1 ≤ nc G col a v := by
      intro v hva hsv
      by_contra hlt; push Not at hlt
      obtain ⟨u, hu, hsu, hlt2⟩ := hsub (col v) hva
      rcases alt u v hu hsu hva hsv with h | h <;> omega
    have hfar : (δ - 1) * B ≤ ∑ v, (if col v = a then 0 else nc G col a v) := by
      rw [hB, mul_sum]; apply sum_le_sum; intro v _
      by_cases h1 : col v = a
      · simp [h1]
      · simp only [h1, if_false]
        have := out1 v h1
        by_cases h3 : 1 ≤ s G col v
        · have := far v h1 h3
          have : s G col v = 1 := by omega
          rw [this]; omega
        · have : s G col v = 0 := by omega
          rw [this]; simp
    rcases hδ with h | h <;> subst h <;> simp only [Nat.reduceSub] at * <;> nlinarith
end casedm1

section case2
variable {K : ℕ}
variable (hreg : ∀ v, G.degree v = 4) (hK : ∀ c, (cls col c).card ≤ K) (hst : Stable G col)
  (hmax : ∀ v, s G col v ≤ 2)
include hreg hst hmax

/-- `Arr a b`: every top (s = 2) of colour `a` has both outside neighbours in `b` -/
def Arr (a b : C) : Prop := ∀ u, col u = a → s G col u = 2 → 2 ≤ nc G col b u

lemma tops_nonadj (u v : V) (hu : s G col u = 2) (hv : s G col v = 2) (h : col u ≠ col v) : ¬ G.Adj u v := by
  intro hadj
  have h1 := noswap G col hreg hst u v h
  have h2 := nc_two G col hreg h v
  have h3 := nc_two G col hreg (Ne.symm h) u
  have hs : s G col u = nc G col (col u) u := rfl
  have hs' : s G col v = nc G col (col v) v := rfl
  rw [if_pos hadj] at h1; omega

lemma arrow (u v : V) (hu : s G col u = 2) (hv : s G col v = 2) (h : col u ≠ col v) :
    2 ≤ nc G col (col u) v ∨ 2 ≤ nc G col (col v) u := by
  have := noswap G col hreg hst u v h; split_ifs at this <;> omega

lemma arr_or (a b : C) (hab : a ≠ b) : Arr G col a b ∨ Arr G col b a := by
  by_contra hc; simp only [Arr, not_or, not_forall] at hc
  obtain ⟨⟨u, hu, hsu, h1⟩, ⟨v, hv, hsv, h2⟩⟩ := hc
  rcases arrow G col hreg hst hmax u v hsu hsv (by rw [hu, hv]; exact hab) with h | h
  · rw [hu] at h; omega
  · rw [hv] at h; omega

lemma arr_excl (a b c : C) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (u : V) (hu : col u = a) (hsu : s G col u = 2)
    (h1 : Arr G col a b) (h2 : Arr G col a c) : False := by
  have := nc_three G col hreg hab hac hbc u
  have x1 := h1 u hu hsu; have x2 := h2 u hu hsu
  have hs : s G col u = nc G col a u := by rw [← hu]; rfl
  omega

/-- top of a with Arr a b has no neighbour in any third colour -/
lemma arr_zero (a b c : C) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (u : V) (hu : col u = a) (hsu : s G col u = 2)
    (h1 : Arr G col a b) : nc G col c u = 0 := by
  have := nc_three G col hreg hab hac hbc u
  have x1 := h1 u hu hsu
  have hs : s G col u = nc G col a u := by rw [← hu]; rfl
  omega

lemma s_split (a : C) : e G col a a = y G col a + z G col a := by
  rw [e_self, y, z, cnt, cnt, card_eq_sum_ones, card_eq_sum_ones, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl; intro v _; have := hmax v
  by_cases h1 : 1 ≤ s G col v <;> by_cases h2 : s G col v = 2 <;> simp [h1, h2] <;> omega

include hK in
lemma y_le (a : C) : y G col a ≤ K := (card_filter_le _ _).trans (hK a)
lemma z_le_y (a : C) : z G col a ≤ y G col a := by
  apply card_le_card; intro v; simp only [mem_filter]; intro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

end case2

section case2b
variable {K : ℕ}
variable (hreg : ∀ v, G.degree v = 4) (hK : ∀ c, (cls col c).card ≤ K) (hst : Stable G col)
  (hmax : ∀ v, s G col v ≤ 2)
include hreg hst hmax

lemma cover (w x : V) (hw : s G col w = 2) (h : col w ≠ col x) (h0 : nc G col (col x) w = 0)
    (hx : 1 ≤ s G col x) : 2 ≤ nc G col (col w) x := by
  have := noswap G col hreg hst w x h; split_ifs at this <;> omega

lemma cover' (w x : V) (hw : s G col w = 2) (h : col w ≠ col x) (h0 : nc G col (col x) w = 0) :
    s G col x ≤ nc G col (col w) x := by
  by_cases hx : 1 ≤ s G col x
  · have := cover G col hreg hst hmax w x hw h h0 hx; have := hmax x; omega
  · omega

lemma ecc_y (c : C) (h : ∀ v, col v = c → s G col v ≤ 1) : e G col c c = y G col c := by
  rw [s_split G col hreg hst hmax]
  have : z G col c = 0 := by
    rw [z, cnt, card_eq_zero, filter_eq_empty_iff]; intro v hv; simp [cls] at hv; have := h v hv; omega
  omega

end case2b

lemma sum_split2 {a b : C} (hab : a ≠ b) (f : C → ℕ) :
    ∑ c, f c = f a + f b + ∑ c ∈ (univ.erase a).erase b, f c := by
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩)]; ring

lemma sum_split1 (a : C) (f : C → ℕ) : ∑ c, f c = f a + ∑ c ∈ univ.erase a, f c := by
  rw [← add_sum_erase _ _ (mem_univ a)]

section case2c
variable {K : ℕ}
variable (hreg : ∀ v, G.degree v = 4) (hK : ∀ c, (cls col c).card ≤ K) (hst : Stable G col)
  (hmax : ∀ v, s G col v ≤ 2)
include hreg hK hst hmax

lemma case_P3 (a b c : C) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : Arr G col a b) (h2 : Arr G col b c) (h3 : Arr G col c a)
    (ua ub uc : V) (hua : col ua = a ∧ s G col ua = 2) (hub : col ub = b ∧ s G col ub = 2)
    (huc : col uc = c ∧ s G col uc = 2)
    (hle : e G col b b ≤ e G col a a) : ∑ v, s G col v ≤ 4 * K := by
  apply dom G col hreg hK a
  intro d
  by_cases hda : d = a
  · rw [hda]
  by_cases hdb : d = b
  · subst hdb
    refine hle.trans ?_
    rw [e_self, e_symm]; unfold e
    apply sum_le_sum; intro x hx; simp [cls] at hx
    have h0 : nc G col (col x) ub = 0 := by
      rw [hx]; exact arr_zero G col hreg hst hmax d c a hbc (Ne.symm hab) (Ne.symm hac) ub hub.1 hub.2 h2
    have := cover' G col hreg hst hmax ub x hub.2 (by rw [hub.1, hx]; exact hab.symm) h0
    rwa [hub.1] at this
  by_cases hdc : d = c
  · subst hdc
    rw [e_self]; unfold e
    apply sum_le_sum; intro x hx; simp [cls] at hx
    have h0 : nc G col (col x) ua = 0 := by
      rw [hx]; exact arr_zero G col hreg hst hmax a b d hab hac hbc ua hua.1 hua.2 h1
    have := cover' G col hreg hst hmax ua x hua.2 (by rw [hua.1, hx]; exact hac) h0
    rwa [hua.1] at this
  · have : e G col d d = 0 := by
      rw [e_self]; apply sum_eq_zero; intro x hx; simp [cls] at hx
      by_contra hne
      have hx1 : 1 ≤ s G col x := Nat.one_le_iff_ne_zero.mpr hne
      have ka := cover G col hreg hst hmax ua x hua.2 (by rw [hua.1, hx]; exact Ne.symm hda)
        (by rw [hx]; exact arr_zero G col hreg hst hmax a b d hab (Ne.symm hda) (Ne.symm hdb) ua hua.1 hua.2 h1) hx1
      have kb := cover G col hreg hst hmax ub x hub.2 (by rw [hub.1, hx]; exact Ne.symm hdb)
        (by rw [hx]; exact arr_zero G col hreg hst hmax b c d hbc (Ne.symm hdb) (Ne.symm hdc) ub hub.1 hub.2 h2) hx1
      have kc := cover G col hreg hst hmax uc x huc.2 (by rw [huc.1, hx]; exact Ne.symm hdc)
        (by rw [hx]; exact arr_zero G col hreg hst hmax c a d (Ne.symm hac) (Ne.symm hdc) (Ne.symm hda) uc huc.1 huc.2 h3) hx1
      rw [hua.1] at ka; rw [hub.1] at kb; rw [huc.1] at kc
      have hT := sum_T_nc G col hreg {a, b, c, d} x
      rw [sum_insert (by simp [hab, hac, Ne.symm hda]), sum_insert (by simp [hbc, Ne.symm hdb]),
        sum_pair (Ne.symm hdc)] at hT
      have : s G col x = nc G col d x := by rw [← hx]; rfl
      omega
    rw [this]; exact Nat.zero_le _

end case2c

section case2d
variable {K : ℕ}

def ncT (a : C) (v : V) : ℕ := ((G.neighborFinset v).filter (fun w => col w = a ∧ s G col w = 2)).card

lemma ncT_le (a : C) (v : V) : ncT G col a v ≤ nc G col a v := by
  unfold ncT nc; apply card_le_card; intro w; simp only [mem_filter]; tauto

lemma ncT_sum (a b : C) : ∑ v ∈ cls col b, ncT G col a v
    = ∑ u ∈ cls col a, if s G col u = 2 then nc G col b u else 0 := by
  have hT : ∀ v, ncT G col a v = ∑ w, if G.Adj v w ∧ (col w = a ∧ s G col w = 2) then 1 else 0 := by
    intro v; unfold ncT
    rw [card_eq_sum_ones, sum_filter, ← sum_subset (subset_univ (G.neighborFinset v))]
    · apply sum_congr rfl; intro w hw; simp [SimpleGraph.mem_neighborFinset] at hw; simp [hw]
    · intro w _ hw; simp [SimpleGraph.mem_neighborFinset] at hw; simp [hw]
  have L : ∑ v ∈ cls col b, ncT G col a v
      = ∑ v, ∑ w, if col v = b ∧ G.Adj v w ∧ col w = a ∧ s G col w = 2 then 1 else 0 := by
    rw [sum_cls_ite]; apply sum_congr rfl; intro v _
    by_cases h : col v = b
    · simp only [h, if_true, hT, true_and]
    · simp [h]
  have R : (∑ u ∈ cls col a, if s G col u = 2 then nc G col b u else 0)
      = ∑ u, ∑ w, if col u = a ∧ s G col u = 2 ∧ G.Adj u w ∧ col w = b then 1 else 0 := by
    rw [sum_cls_ite]; apply sum_congr rfl; intro u _
    by_cases h : col u = a <;> by_cases h2 : s G col u = 2
    · simp only [h, h2, if_true, nc_eq_sum, true_and]
    all_goals simp [h, h2]
  rw [L, R, sum_comm]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro w _
  by_cases h1 : col x = a <;> by_cases h2 : col w = b <;> by_cases h3 : G.Adj x w <;>
    by_cases h4 : s G col x = 2 <;> simp_all [G.adj_comm]

end case2d

section case2e
variable {K : ℕ}
variable (hreg : ∀ v, G.degree v = 4) (hK : ∀ c, (cls col c).card ≤ K) (hst : Stable G col)
  (hmax : ∀ v, s G col v ≤ 2)
include hreg hK hst hmax

lemma case_P2 (a b : C) (hab : a ≠ b) (h1 : Arr G col a b)
    (ua ub : V) (hua : col ua = a ∧ s G col ua = 2) (hub : col ub = b ∧ s G col ub = 2)
    (htop : ∀ v, s G col v = 2 → col v = a ∨ col v = b) : ∑ v, s G col v ≤ 4 * K := by
  set R := (univ.erase a).erase b with hR
  have memR : ∀ c, c ∈ R ↔ c ≠ a ∧ c ≠ b := by intro c; simp [hR]; tauto
  -- colours in R have no tops
  have noTopR : ∀ c ∈ R, ∀ v, col v = c → s G col v ≤ 1 := by
    intro c hc v hv; have := hmax v; by_contra h
    rcases htop v (by omega) with h' | h' <;> rw [hv] at h' <;> simp_all
  have eccR : ∀ c ∈ R, e G col c c = y G col c := fun c hc => ecc_y G col hreg hst hmax c (noTopR c hc)
  -- e a c ≥ 2 e c c on R
  have eaR : ∀ c ∈ R, 2 * e G col c c ≤ e G col a c := by
    intro c hc
    have hca := (memR c).1 hc
    rw [eccR c hc, y, ← sum_ind]
    apply e_ge; intro v hv; simp [cls] at hv
    split_ifs with hs1
    · have := cover G col hreg hst hmax ua v hua.2 (by rw [hua.1, hv]; exact Ne.symm hca.1)
        (by rw [hv]; exact arr_zero G col hreg hst hmax a b c hab (Ne.symm hca.1) (Ne.symm hca.2) ua hua.1 hua.2 h1) hs1
      rwa [hua.1] at this
    · exact Nat.zero_le _
  have hD : ∑ v, s G col v = e G col a a + e G col b b + ∑ c ∈ R, e G col c c := by
    rw [D_eq, sum_split2 hab]
  have rowa := row_le G col hreg hK a
  rw [sum_split2 hab, ← hR] at rowa
  have sumR := sum_le_sum eaR
  rw [← mul_sum] at sumR
  have ya := y_le G col hreg hK hst hmax a
  have yb := y_le G col hreg hK hst hmax b
  have zb := z_le_y G col hreg hst hmax b
  have za := z_le_y G col hreg hst hmax a
  have sa := s_split G col hreg hst hmax a
  have sb := s_split G col hreg hst hmax b
  by_cases hi : ∃ w, col w = b ∧ s G col w = 2 ∧ nc G col a w = 0
  · obtain ⟨w0, hw0, hsw0, hz⟩ := hi
    -- e a a ≤ e b a
    have haa : e G col a a ≤ e G col b a := by
      rw [e_self]; unfold e; apply sum_le_sum; intro x hx; simp [cls] at hx
      have := cover' G col hreg hst hmax w0 x hsw0 (by rw [hw0, hx]; exact Ne.symm hab) (by rw [hx]; exact hz)
      rwa [hw0] at this
    have hab' : e G col b a = e G col a b := e_symm G col b a
    by_cases hy : ∀ c ∈ R, y G col c ≤ y G col b
    · apply dom G col hreg hK b
      intro d
      by_cases hda : d = a
      · rw [hda]; exact haa
      by_cases hdb : d = b
      · rw [hdb]
      have hd : d ∈ R := (memR d).2 ⟨hda, hdb⟩
      rw [eccR d hd]
      have hm := min_lemma G col b d (fun v => 1 ≤ s G col v) (fun v => 1 ≤ s G col v) (by
        intro u hu v hv pu qv; simp [cls] at hu hv
        have hcv : col u ≠ col v := by rw [hu, hv]; exact Ne.symm hdb
        have := noswap G col hreg hst u v hcv; rw [hu, hv] at this; split_ifs at this <;> omega)
      have := hy d hd; simp only [y] at this ⊢; omega
    · push Not at hy
      obtain ⟨c0, hc0, hc0y⟩ := hy
      obtain ⟨d, hd, hdmax⟩ := exists_max_image R (y G col) ⟨c0, hc0⟩
      have hdab := (memR d).1 hd
      have hyd : y G col b < y G col d := lt_of_lt_of_le hc0y (hdmax c0 hc0)
      by_cases hb_small : e G col b b ≤ e G col a a + ∑ c ∈ R, e G col c c
      · omega
      · -- row of colour d
        have rowd := row_le G col hreg hK d
        rw [sum_split2 hab, ← hR] at rowd
        have eda : 2 * y G col d ≤ e G col d a := by
          rw [e_symm, ← eccR d hd]; exact eaR d hd
        have edb : y G col b ≤ e G col d b := by
          have hm := min_lemma G col d b (fun v => 1 ≤ s G col v) (fun v => 1 ≤ s G col v) (by
            intro u hu v hv pu qv; simp [cls] at hu hv
            have hcv : col u ≠ col v := by rw [hu, hv]; exact hdab.2
            have := noswap G col hreg hst u v hcv; rw [hu, hv] at this; split_ifs at this <;> omega)
          simp only [y] at hm hyd ⊢; omega
        have edR : ∑ c ∈ R, e G col c c ≤ ∑ c ∈ R, e G col d c := by
          apply sum_le_sum; intro c hc
          by_cases hcd : c = d
          · rw [hcd]
          · rw [eccR c hc]
            have hm := min_lemma G col d c (fun v => 1 ≤ s G col v) (fun v => 1 ≤ s G col v) (by
              intro u hu v hv pu qv; simp [cls] at hu hv
              have hcv : col u ≠ col v := by rw [hu, hv]; exact Ne.symm hcd
              have := noswap G col hreg hst u v hcv; rw [hu, hv] at this; split_ifs at this <;> omega)
            have := hdmax c hc; simp only [y] at hm this ⊢; omega
        have hyR : y G col d ≤ ∑ c ∈ R, e G col c c := by
          rw [← eccR d hd]; exact single_le_sum (f := fun c => e G col c c) (fun _ _ => Nat.zero_le _) hd
        omega
  · push Not at hi
    -- every top of b has a neighbour in a; edges a-b at least 2 z_a + z_b
    have heab : 2 * z G col a + z G col b ≤ e G col a b := by
      have step : ∀ v ∈ cls col b, ncT G col a v + (if s G col v = 2 then 1 else 0) ≤ nc G col a v := by
        intro v hv; simp [cls] at hv
        split_ifs with hsv
        · have : ncT G col a v = 0 := by
            unfold ncT; rw [card_eq_zero, filter_eq_empty_iff]; intro w hw ⟨hwa, hsw⟩
            exact tops_nonadj G col hreg hst hmax v w hsv hsw (by rw [hv, hwa]; exact Ne.symm hab)
              ((SimpleGraph.mem_neighborFinset _ _ _).1 hw)
          have := hi v hv hsv; omega
        · have := ncT_le G col a v; omega
      have hs := sum_le_sum step
      rw [sum_add_distrib, ncT_sum, sum_ind] at hs
      have h2 : 2 * z G col a ≤ ∑ u ∈ cls col a, if s G col u = 2 then nc G col b u else 0 := by
        rw [z, ← sum_ind]; apply sum_le_sum; intro u hu; simp [cls] at hu
        split_ifs with h; exact h1 u hu h; exact le_refl _
      unfold e; simp only [z, cnt] at h2 hs ⊢; omega
    omega

end case2e

section case2f
variable {K : ℕ}
variable (hreg : ∀ v, G.degree v = 4) (hK : ∀ c, (cls col c).card ≤ K) (hst : Stable G col)
  (hmax : ∀ v, s G col v ≤ 2)
include hreg hK hst hmax

lemma case_P1 (a : C) (u0 : V) (hu0 : col u0 = a ∧ s G col u0 = 2)
    (htop : ∀ v, s G col v = 2 → col v = a) : ∑ v, s G col v ≤ 4 * K := by
  set R := univ.erase a with hR
  have memR : ∀ c, c ∈ R ↔ c ≠ a := by intro c; simp [hR]
  have noTopR : ∀ c ∈ R, ∀ v, col v = c → s G col v ≤ 1 := by
    intro c hc v hv; have := hmax v; by_contra h
    have := htop v (by omega); rw [hv] at this; exact (memR c).1 hc this
  have eccR : ∀ c ∈ R, e G col c c = y G col c := fun c hc => ecc_y G col hreg hst hmax c (noTopR c hc)
  set J := R.filter (fun c => ∃ v, col v = c ∧ 1 ≤ s G col v ∧ nc G col a v ≤ 1) with hJ
  have typeI : ∀ c ∈ R.filter (fun c => ¬ ∃ v, col v = c ∧ 1 ≤ s G col v ∧ nc G col a v ≤ 1),
      2 * e G col c c ≤ e G col a c := by
    intro c hc; rw [mem_filter] at hc; push Not at hc
    rw [eccR c hc.1, y, ← sum_ind]; apply e_ge; intro v hv; simp [cls] at hv
    split_ifs with h; · have := hc.2 v hv h; omega
    · exact Nat.zero_le _
  have hJtop : ∀ c ∈ J, 1 ≤ nc G col c u0 := by
    intro c hc; rw [hJ, mem_filter] at hc
    obtain ⟨hcR, v, hv, hsv, hna⟩ := hc
    have hcv : col u0 ≠ col v := by rw [hu0.1, hv]; exact Ne.symm ((memR c).1 hcR)
    have hn := noswap G col hreg hst u0 v hcv; rw [hu0.1, hv] at hn
    have := hu0.2; split_ifs at hn <;> omega
  have hJcard : J.card ≤ 2 := by
    have h1 : J.card ≤ ∑ c ∈ J, nc G col c u0 := by
      rw [card_eq_sum_ones]; exact sum_le_sum hJtop
    have haJ : a ∉ J := by rw [hJ, mem_filter, memR]; simp
    have h2 := sum_T_nc G col hreg (insert a J) u0
    rw [sum_insert haJ] at h2
    have : nc G col a u0 = 2 := by rw [← hu0.1]; exact hu0.2
    omega
  have hJineq : ∀ c ∈ J, 2 * y G col c + y G col a ≤ e G col a c + 2 * K := by
    intro c hc
    have hca : c ≠ a := (memR c).1 (mem_filter.1 hc).1
    have hm := min_lemma G col a c (fun v => 1 ≤ s G col v) (fun v => 1 ≤ s G col v) (by
      intro u hu v hv pu qv; simp [cls] at hu hv
      have hcv : col u ≠ col v := by rw [hu, hv]; exact Ne.symm hca
      have := noswap G col hreg hst u v hcv; rw [hu, hv] at this; split_ifs at this <;> omega)
    have y1 := y_le G col hreg hK hst hmax c; have y2 := y_le G col hreg hK hst hmax a
    simp only [y] at hm y1 y2 ⊢; omega
  have hsumJ := sum_le_sum hJineq
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hsumJ
  have rowa := row_le G col hreg hK a
  rw [sum_split1 a, ← hR, ← sum_filter_add_sum_filter_not R (fun c => ∃ v, col v = c ∧ 1 ≤ s G col v ∧ nc G col a v ≤ 1), ← hJ] at rowa
  have hI := sum_le_sum typeI
  rw [← mul_sum] at hI
  have hD : ∑ v, s G col v = e G col a a + (∑ c ∈ J, y G col c) +
      ∑ c ∈ R.filter (fun c => ¬ ∃ v, col v = c ∧ 1 ≤ s G col v ∧ nc G col a v ≤ 1), e G col c c := by
    rw [D_eq, sum_split1 a, ← hR, ← sum_filter_add_sum_filter_not R (fun c => ∃ v, col v = c ∧ 1 ≤ s G col v ∧ nc G col a v ≤ 1), ← hJ]
    have : ∑ c ∈ J, e G col c c = ∑ c ∈ J, y G col c := sum_congr rfl (fun c hc => eccR c (mem_filter.1 hc).1)
    omega
  have sa := s_split G col hreg hst hmax a
  have za := z_le_y G col hreg hst hmax a
  have ya := y_le G col hreg hK hst hmax a
  interval_cases h : J.card <;> omega

end case2f

section main
variable {K : ℕ}

lemma case_sig2 (hreg : ∀ v, G.degree v = 4) (hK : ∀ c, (cls col c).card ≤ K) (hst : Stable G col)
    (hmax : ∀ v, s G col v ≤ 2) (u0 : V) (hu0 : s G col u0 = 2) : ∑ v, s G col v ≤ 4 * K := by
  by_cases hall : ∀ v, s G col v = 2 → col v = col u0
  · exact case_P1 G col hreg hK hst hmax (col u0) u0 ⟨rfl, hu0⟩ hall
  push Not at hall
  obtain ⟨u1, hs1, hc1⟩ := hall
  by_cases h2 : ∀ v, s G col v = 2 → col v = col u0 ∨ col v = col u1
  · rcases arr_or G col hreg hst hmax (col u0) (col u1) (Ne.symm hc1) with h | h
    · exact case_P2 G col hreg hK hst hmax (col u0) (col u1) (Ne.symm hc1) h u0 u1 ⟨rfl, hu0⟩ ⟨rfl, hs1⟩ h2
    · exact case_P2 G col hreg hK hst hmax (col u1) (col u0) hc1 h u1 u0 ⟨rfl, hs1⟩ ⟨rfl, hu0⟩
        (fun v hv => (h2 v hv).symm)
  push Not at h2
  obtain ⟨u2, hs2, hc20, hc21⟩ := h2
  -- cyclic helper
  have cyc : ∀ (a b c : C) (ua ub uc : V), a ≠ b → a ≠ c → b ≠ c →
      Arr G col a b → Arr G col b c → Arr G col c a →
      (col ua = a ∧ s G col ua = 2) → (col ub = b ∧ s G col ub = 2) → (col uc = c ∧ s G col uc = 2) →
      ∑ v, s G col v ≤ 4 * K := by
    intro a b c ua ub uc hab hac hbc h1 h2 h3 hua hub huc
    by_cases e1 : e G col b b ≤ e G col a a
    · exact case_P3 G col hreg hK hst hmax a b c hab hac hbc h1 h2 h3 ua ub uc hua hub huc e1
    by_cases e2 : e G col c c ≤ e G col b b
    · exact case_P3 G col hreg hK hst hmax b c a hbc (Ne.symm hab) (Ne.symm hac) h2 h3 h1 ub uc ua hub huc hua e2
    · exact case_P3 G col hreg hK hst hmax c a b (Ne.symm hac) (Ne.symm hbc) hab h3 h1 h2 uc ua ub huc hua hub
        (by omega)
  set a := col u0; set b := col u1; set c := col u2
  have hab : a ≠ b := Ne.symm hc1
  have hac : a ≠ c := Ne.symm hc20
  have hbc : b ≠ c := Ne.symm hc21
  have ta : col u0 = a ∧ s G col u0 = 2 := ⟨rfl, hu0⟩
  have tb : col u1 = b ∧ s G col u1 = 2 := ⟨rfl, hs1⟩
  have tc : col u2 = c ∧ s G col u2 = 2 := ⟨rfl, hs2⟩
  have X := arr_excl G col hreg hst hmax
  rcases arr_or G col hreg hst hmax a b hab with p | p <;>
  rcases arr_or G col hreg hst hmax b c hbc with q | q <;>
  rcases arr_or G col hreg hst hmax a c hac with r | r
  · exact (X a b c hab hac hbc u0 rfl hu0 p r).elim
  · exact cyc a b c u0 u1 u2 hab hac hbc p q r ta tb tc
  · exact (X a b c hab hac hbc u0 rfl hu0 p r).elim
  · exact (X c b a hbc.symm hac.symm hab.symm u2 rfl hs2 q r).elim
  · exact (X b a c hab.symm hbc hac u1 rfl hs1 p q).elim
  · exact (X b a c hab.symm hbc hac u1 rfl hs1 p q).elim
  · exact cyc a c b u0 u2 u1 hac hab hbc.symm r q p ta tc tb
  · exact (X c b a hbc.symm hac.symm hab.symm u2 rfl hs2 q r).elim

/-- Main theorem: in every swap equilibrium of the diversity-seeking swap game on a
δ-regular graph with δ ∈ {3,4}, the number of monochromatic edge-ends is at most δK. -/
theorem main_bound {δ : ℕ} (hδ : δ = 3 ∨ δ = 4) (hreg : ∀ v, G.degree v = δ)
    (hK : ∀ c, (cls col c).card ≤ K) (hst : Stable G col) : ∑ v, s G col v ≤ δ * K := by
  by_cases h1 : ∃ u, s G col u = δ
  · obtain ⟨u, hu⟩ := h1; exact case_max G col hreg hK hst u hu
  push Not at h1
  have hm1 : ∀ v, s G col v ≤ δ - 1 := fun v => by have := s_le G col hreg v; have := h1 v; omega
  by_cases h2 : ∃ u, s G col u = δ - 1
  · obtain ⟨u, hu⟩ := h2; exact case_dm1 G col hreg hK hst hδ hm1 u hu
  push Not at h2
  have hm2 : ∀ v, s G col v ≤ δ - 2 := fun v => by have := hm1 v; have := h2 v; omega
  rcases hδ with rfl | rfl
  · exact case_one G col hreg hK hst (fun v => hm2 v)
  · by_cases h3 : ∃ u, s G col u = 2
    · obtain ⟨u, hu⟩ := h3; exact case_sig2 G col hreg hK hst (fun v => hm2 v) u hu
    · push Not at h3
      exact case_one G col hreg hK hst (fun v => by have := hm2 v; have := h3 v; omega)

end main

section welfare
variable {K : ℕ}

/-- social welfare under U#: total number of differently coloured neighbours -/
def SW (f : V → C) : ℕ := ∑ v, util G f (f v) v

lemma SW_add {δ : ℕ} (hreg : ∀ v, G.degree v = δ) (f : V → C) :
    SW G f + ∑ v, s G f v = δ * Fintype.card V := by
  unfold SW; rw [← sum_add_distrib]
  have : ∀ v, util G f (f v) v + s G f v = δ := by
    intro v; rw [← hreg v, ← util_add G f (f v) v]; rfl
  simp [this, mul_comm]

theorem SW_ge {δ : ℕ} (hδ : δ = 3 ∨ δ = 4) (hreg : ∀ v, G.degree v = δ)
    (hK : ∀ c, (cls col c).card ≤ K) (hst : Stable G col) :
    δ * (Fintype.card V - K) ≤ SW G col := by
  have h1 := SW_add G hreg col
  have h2 := main_bound G col hδ hreg hK hst
  rw [Nat.mul_sub]; omega

lemma SW_le {δ : ℕ} (hreg : ∀ v, G.degree v = δ) (f : V → C) : SW G f ≤ δ * Fintype.card V := by
  have := SW_add G hreg f; omega

/-- price of anarchy bound: OPT / SW(equilibrium) ≤ n / (n - K), in cross-multiplied form,
for any colouring `f` whatsoever (in particular an optimal one). -/
theorem poa_bound {δ : ℕ} (hδ : δ = 3 ∨ δ = 4) (hreg : ∀ v, G.degree v = δ)
    (hK : ∀ c, (cls col c).card ≤ K) (hst : Stable G col) (f : V → C) :
    SW G f * (Fintype.card V - K) ≤ SW G col * Fintype.card V := by
  have h1 := SW_le G hreg f
  have h2 := SW_ge G col hδ hreg hK hst
  calc SW G f * (Fintype.card V - K) ≤ δ * Fintype.card V * (Fintype.card V - K) :=
        Nat.mul_le_mul_right _ h1
    _ = δ * (Fintype.card V - K) * Fintype.card V := by ring
    _ ≤ SW G col * Fintype.card V := Nat.mul_le_mul_right _ h2

/-- with t equal classes of size K (n = tK): PoA ≤ t/(t-1). -/
theorem poa_equal_classes {δ t : ℕ} (hδ : δ = 3 ∨ δ = 4) (hreg : ∀ v, G.degree v = δ)
    (hK : ∀ c, (cls col c).card ≤ K) (hn : Fintype.card V = t * K) (hK0 : 0 < K)
    (hst : Stable G col) (f : V → C) :
    SW G f * (t - 1) ≤ SW G col * t := by
  have h := poa_bound G col hδ hreg hK hst f
  rw [hn, show t * K - K = (t - 1) * K by rw [Nat.sub_one_mul]] at h
  have : (SW G f * (t - 1)) * K ≤ (SW G col * t) * K := by
    calc (SW G f * (t - 1)) * K = SW G f * ((t - 1) * K) := by ring
      _ ≤ SW G col * (t * K) := h
      _ = (SW G col * t) * K := by ring
  exact Nat.le_of_mul_le_mul_right this hK0

end welfare

section graphs
open SimpleGraph

/-- the paper's cylinder: a 2 × n circular ladder, i.e. the cycle C_n box K_2 (3-regular) -/
def cylinder (n : ℕ) : SimpleGraph (Fin (n + 3) × Fin 2) := cycleGraph (n + 3) □ (⊤ : SimpleGraph (Fin 2))
/-- the torus C_m box C_n (4-regular) -/
def torus (m n : ℕ) : SimpleGraph (Fin (m + 3) × Fin (n + 3)) := cycleGraph (m + 3) □ cycleGraph (n + 3)

instance (n : ℕ) : DecidableRel (cylinder n).Adj := fun _ _ => decidable_of_iff' _ boxProd_adj
instance (m n : ℕ) : DecidableRel (torus m n).Adj := fun _ _ => decidable_of_iff' _ boxProd_adj

lemma cylinder_regular (n : ℕ) (v : Fin (n + 3) × Fin 2) : (cylinder n).degree v = 3 := by
  have h := degree_boxProd (G := cycleGraph (n + 3)) (H := (⊤ : SimpleGraph (Fin 2))) v
  rw [cycleGraph_degree_three_le, complete_graph_degree] at h
  simp only [Fintype.card_fin] at h
  rw [← card_neighborSet_eq_degree] at h ⊢
  exact (@Fintype.card_congr ((cylinder n).neighborSet v) ((cycleGraph (n + 3) □ (⊤ : SimpleGraph (Fin 2))).neighborSet v) _ (boxProdFintypeNeighborSet v) (Equiv.refl _)).trans (by simpa using h)

lemma torus_regular (m n : ℕ) (v : Fin (m + 3) × Fin (n + 3)) : (torus m n).degree v = 4 := by
  have h := degree_boxProd (G := cycleGraph (m + 3)) (H := cycleGraph (n + 3)) v
  rw [cycleGraph_degree_three_le, cycleGraph_degree_three_le] at h
  rw [← card_neighborSet_eq_degree] at h ⊢
  exact (@Fintype.card_congr ((torus m n).neighborSet v) ((cycleGraph (m + 3) □ cycleGraph (n + 3)).neighborSet v) _ (boxProdFintypeNeighborSet v) (Equiv.refl _)).trans h

theorem cylinder_poa (n : ℕ) {C : Type} [Fintype C] [DecidableEq C] (col : Fin (n + 3) × Fin 2 → C)
    {K : ℕ} (hK : ∀ c, (cls col c).card ≤ K) (hst : Stable (cylinder n) col)
    (f : Fin (n + 3) × Fin 2 → C) :
    SW (cylinder n) f * (Fintype.card (Fin (n + 3) × Fin 2) - K)
      ≤ SW (cylinder n) col * Fintype.card (Fin (n + 3) × Fin 2) :=
  poa_bound (δ := 3) (cylinder n) col (Or.inl rfl) (cylinder_regular n) hK hst f

theorem torus_poa (m n : ℕ) {C : Type} [Fintype C] [DecidableEq C] (col : Fin (m + 3) × Fin (n + 3) → C)
    {K : ℕ} (hK : ∀ c, (cls col c).card ≤ K) (hst : Stable (torus m n) col)
    (f : Fin (m + 3) × Fin (n + 3) → C) :
    SW (torus m n) f * (Fintype.card (Fin (m + 3) × Fin (n + 3)) - K)
      ≤ SW (torus m n) col * Fintype.card (Fin (m + 3) × Fin (n + 3)) :=
  poa_bound (δ := 4) (torus m n) col (Or.inr rfl) (torus_regular m n) hK hst f

end graphs

end DSG

#print axioms DSG.main_bound
#print axioms DSG.poa_equal_classes
#print axioms DSG.cylinder_poa
#print axioms DSG.torus_poa
