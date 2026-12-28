import Mathlib

/-!
# Fair and efficient allocations that respect a priority ordering

Freeman, Shah and Vaish, "Best of Both Worlds: Ex-Ante and Ex-Post Fairness in Resource
Allocation" (EC 2020, arXiv 2005.14122), ask: given a priority ordering over the agents, does
there always exist an EF1 and Pareto optimal allocation in which no agent envies an agent with
lower priority?  The answer is yes for at most two agents and no for every larger number.
-/

set_option linter.unusedSectionVars false

namespace PriorityEnvy

open Finset

section Defs

variable {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]

/-- The value agent `i` gives to the bundle of agent `j` in the allocation `A`
(`A g` is the agent who receives the good `g`). -/
noncomputable def val (v : N → M → ℝ) (A : M → N) (i j : N) : ℝ :=
  ∑ g, if A g = j then v i g else 0

/-- Envy-freeness up to one good. -/
def EF1 (v : N → M → ℝ) (A : M → N) : Prop :=
  ∀ i j, (∃ g, A g = j) → ∃ g, A g = j ∧ val v A i j - v i g ≤ val v A i i

/-- Pareto optimality among all allocations. -/
def PO (v : N → M → ℝ) (A : M → N) : Prop :=
  ¬ ∃ B : M → N, (∀ i, val v A i i ≤ val v B i i) ∧ ∃ i, val v A i i < val v B i i

/-- No agent envies an agent of lower priority. Here `i < j` means that `i` has the higher
priority. -/
def RespectsPriority [LinearOrder N] (v : N → M → ℝ) (A : M → N) : Prop :=
  ∀ i j, i < j → val v A i j ≤ val v A i i

end Defs

/-! ## The example with three agents and five goods -/

/-- Values: rows are agents, columns are goods. -/
def u : Fin 3 → Fin 5 → ℕ := ![![3, 3, 3, 4, 3], ![2, 1, 1, 3, 2], ![4, 3, 3, 2, 4]]

def valN (A : Fin 5 → Fin 3) (i j : Fin 3) : ℕ := ∑ g, if A g = j then u i g else 0

theorem u_pos : ∀ i g, 0 < u i g := by decide

set_option maxRecDepth 100000 in
/-- The finite check behind the example. -/
theorem core : ∀ A : Fin 5 → Fin 3,
    (∀ i j, valN A i j = 0 ∨ ∃ g, A g = j ∧ valN A i j ≤ valN A i i + u i g) →
    (∀ i j, i < j → valN A i j ≤ valN A i i) →
    ∃ B : Fin 5 → Fin 3, (∀ i, valN A i i ≤ valN B i i) ∧ ∃ i, valN A i i < valN B i i := by
  decide +kernel

/-! ## Any number of agents, at least three -/

section General

variable {N : Type*} [Fintype N] [DecidableEq N] (e : Fin 3 → N)

/-- The extra goods: one for each agent outside the three chosen ones. -/
abbrev Extra := {x : N // ∀ k, e k ≠ x}

/-- The three chosen agents value the five main goods as in `u` and the extra goods at `0`.
Every other agent values only their own extra good. -/
noncomputable def w (i : N) : Fin 5 ⊕ Extra e → ℝ
  | .inl g => ∑ k, if e k = i then (u k g : ℝ) else 0
  | .inr x => if x.1 = i then 1 else 0

theorem w_nonneg (i : N) (g) : 0 ≤ w e i g := by
  rcases g with g | x
  · exact Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
  · simp only [w]; split_ifs <;> norm_num

variable {e}

theorem w_main (he : Function.Injective e) (k : Fin 3) (g : Fin 5) :
    w e (e k) (.inl g) = u k g := by
  simp [w, he.eq_iff]

theorem w_extra (k : Fin 3) (x : Extra e) : w e (e k) (.inr x) = 0 := by
  simp [w, (x.2 k).symm]

theorem w_other (x : N) (hx : ∀ k, e k ≠ x) (g : Fin 5) : w e x (.inl g) = 0 := by
  simp [w, hx]

/-- Value of a main agent for a main agent's bundle. -/
theorem val_main (he : Function.Injective e) (A : Fin 5 ⊕ Extra e → N) (A' : Fin 5 → Fin 3)
    (hA : ∀ g, A (.inl g) = e (A' g)) (i j : Fin 3) :
    val (w e) A (e i) (e j) = valN A' i j := by
  simp [val, valN, Fintype.sum_sum_type, hA, w_main he, w_extra, he.eq_iff]

theorem no_allocation (he : Function.Injective e) (A : Fin 5 ⊕ Extra e → N)
    (hE : EF1 (w e) A) (hP : PO (w e) A)
    (hr : ∀ i j : Fin 3, i < j → val (w e) A (e i) (e j) ≤ val (w e) A (e i) (e i)) : False := by
  classical
  -- every main good goes to a main agent
  have h1 : ∀ g, ∃ k, A (.inl g) = e k := by
    intro g
    by_contra hcon
    push Not at hcon
    apply hP
    refine ⟨Function.update A (.inl g) (e 0), ?_, e 0, ?_⟩
    · intro i
      refine Finset.sum_le_sum fun h _ => ?_
      by_cases hh : h = .inl g
      · subst hh
        rw [Function.update_self]
        by_cases hi : A (.inl g) = i
        · have : w e i (.inl g) = 0 := w_other i (fun k hk => hcon k (hi.trans hk.symm)) g
          simp [this]
        · rw [ite_eq_right hi]; split_ifs
          · exact w_nonneg e i _
          · exact le_rfl
      · rw [Function.update_of_ne hh]
    · refine Finset.sum_lt_sum (fun h _ => ?_) ⟨.inl g, Finset.mem_univ _, ?_⟩
      · by_cases hh : h = .inl g
        · subst hh
          rw [Function.update_self, ite_eq_right (hcon 0), ite_eq_left rfl]
          exact w_nonneg e _ _
        · rw [Function.update_of_ne hh]
      · rw [Function.update_self, ite_eq_right (hcon 0), ite_eq_left rfl, w_main he]
        exact_mod_cast u_pos 0 g
  choose A' hA' using h1
  obtain ⟨B', hB, i₀, hi₀⟩ := core A' (by
      intro i j
      by_cases hj : ∃ g, A' g = j
      · right
        obtain ⟨g₀, hg₀⟩ := hj
        obtain ⟨g, hg, hle⟩ := hE (e i) (e j) ⟨.inl g₀, by rw [hA', hg₀]⟩
        rw [val_main he A A' hA', val_main he A A' hA'] at hle
        rcases g with g | x
        · refine ⟨g, he (by rw [← hA', hg]), ?_⟩
          rw [w_main he] at hle
          have : (valN A' i j : ℝ) ≤ valN A' i i + u i g := by linarith
          exact_mod_cast this
        · refine ⟨g₀, hg₀, ?_⟩
          rw [w_extra] at hle
          have : (valN A' i j : ℝ) ≤ valN A' i i := by linarith
          have : valN A' i j ≤ valN A' i i := by exact_mod_cast this
          omega
      · left
        push Not at hj
        simp [valN, hj]) (by
      intro i j hij
      have := hr i j hij
      rw [val_main he A A' hA', val_main he A A' hA'] at this
      exact_mod_cast this)
  apply hP
  let B : Fin 5 ⊕ Extra e → N := Sum.elim (fun g => e (B' g)) (fun x => A (.inr x))
  have hBB : ∀ g, B (.inl g) = e (B' g) := fun _ => rfl
  refine ⟨B, ?_, e i₀, ?_⟩
  · intro i
    by_cases hi : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := hi
      rw [val_main he A A' hA', val_main he B B' hBB]
      exact_mod_cast hB k
    · push Not at hi
      simp only [val, Fintype.sum_sum_type, w_other i hi, B, Sum.elim_inr, ite_self]
      exact le_of_eq (by congr)
  · rw [val_main he A A' hA', val_main he B B' hBB]
    exact_mod_cast hi₀

end General

/-- **Three or more agents: no.** For every set of at least three agents and every priority
ordering there are nonnegative additive valuations, on two more goods than agents, for which no
EF1 and Pareto optimal allocation respects the priorities. -/
theorem exists_counterexample (N : Type) [Fintype N] [LinearOrder N] (h : 3 ≤ Fintype.card N) :
    ∃ (M : Type) (_ : Fintype M) (v : N → M → ℝ), Fintype.card M = Fintype.card N + 2 ∧
      (∀ i g, 0 ≤ v i g) ∧
      ¬ ∃ A : M → N, EF1 v A ∧ PO v A ∧ RespectsPriority v A := by
  classical
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset N)) (n := 3)
    (by simpa using h)
  let e : Fin 3 ↪o N := s.orderEmbOfFin hs
  have he : Function.Injective (e : Fin 3 → N) := e.injective
  refine ⟨Fin 5 ⊕ Extra (e : Fin 3 → N), inferInstance, w (e : Fin 3 → N), ?_,
    w_nonneg _, ?_⟩
  · have hc : Fintype.card (Extra (e : Fin 3 → N)) = Fintype.card N - 3 := by
      have h1 : Fintype.card {x : N // ¬ ∃ k, e k = x}
          = Fintype.card N - Fintype.card {x : N // ∃ k, e k = x} :=
        Fintype.card_subtype_compl _
      have h2 : Fintype.card {x : N // ∃ k, e k = x} = 3 := by
        convert (Fintype.card_congr (Equiv.ofInjective _ he).symm).trans (Fintype.card_fin 3)
        exact Iff.rfl
      rw [h2] at h1
      rw [← h1]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by push Not; rfl)
    rw [Fintype.card_sum, Fintype.card_fin, hc]; omega
  · rintro ⟨A, h1, h2, h3⟩
    exact no_allocation he A h1 h2 fun i j hij => h3 _ _ (e.strictMono hij)

/-- The example itself, with three agents, five goods and values between 1 and 4. -/
theorem three_agents_five_goods :
    ¬ ∃ A : Fin 5 → Fin 3, EF1 (fun i g => (u i g : ℝ)) A ∧ PO (fun i g => (u i g : ℝ)) A ∧
      RespectsPriority (fun i g => (u i g : ℝ)) A := by
  have hv : ∀ (A : Fin 5 → Fin 3) i j,
      val (fun i g => (u i g : ℝ)) A i j = valN A i j := by
    intro A i j; simp [val, valN]
  rintro ⟨A, h1, h2, h3⟩
  obtain ⟨B, hB, i, hi⟩ := core A (by
      intro i j
      by_cases hj : ∃ g, A g = j
      · right
        obtain ⟨g, hg, hle⟩ := h1 i j hj
        refine ⟨g, hg, ?_⟩
        rw [hv, hv] at hle
        have : (valN A i j : ℝ) ≤ valN A i i + u i g := by linarith
        exact_mod_cast this
      · left; push Not at hj; simp [valN, hj]) (by
      intro i j hij
      have := h3 i j hij
      rw [hv, hv] at this
      exact_mod_cast this)
  refine h2 ⟨B, fun k => ?_, i, ?_⟩
  · rw [hv, hv]; exact_mod_cast hB k
  · rw [hv, hv]; exact_mod_cast hi

/-! ## One or two agents: yes -/

section Two

variable {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

theorem val_nonneg {v : N → M → ℝ} (hv : ∀ i g, 0 ≤ v i g) (A : M → N) (i j : N) :
    0 ≤ val v A i j :=
  Finset.sum_nonneg fun g _ => by split_ifs; exacts [hv i g, le_rfl]

theorem val_add {a b : N} (hab : a ≠ b) (hN : ∀ x, x = a ∨ x = b) (v : N → M → ℝ)
    (A : M → N) (i : N) : val v A i a + val v A i b = ∑ g, v i g := by
  unfold val
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rcases hN (A g) with h | h <;> simp [h, hab, hab.symm]

theorem val_swap (a b : N) (v : N → M → ℝ) (A : M → N) (i j : N) :
    val v (fun g => Equiv.swap a b (A g)) i j = val v A i (Equiv.swap a b j) := by
  unfold val
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  rw [eq_iff_iff, Equiv.swap_apply_eq_iff]

theorem val_update {a b : N} (hab : a ≠ b) (v : N → M → ℝ) (A : M → N) (i : N) (g : M)
    (hg : A g = a) : val v (Function.update A g b) i b = val v A i b + v i g := by
  unfold val
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g),
    ← Finset.add_sum_erase (a := g) Finset.univ (fun h => if A h = b then v i h else 0)
      (Finset.mem_univ g)]
  have : ∑ x ∈ Finset.univ.erase g, (if Function.update A g b x = b then v i x else 0)
      = ∑ x ∈ Finset.univ.erase g, (if A x = b then v i x else 0) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]
  simp [hg, hab]
  ring

theorem two_agents {a b : N} (hab : a ≠ b) (hN : ∀ x, x = a ∨ x = b) (v : N → M → ℝ)
    (hv : ∀ i g, 0 ≤ v i g) :
    ∃ A : M → N, EF1 v A ∧ PO v A ∧ val v A a b ≤ val v A a a := by
  classical
  let S : Finset (M → N) := Finset.univ.filter fun A => val v A a b ≤ val v A a a
  have hS : S.Nonempty := ⟨fun _ => a, by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have : val v (fun _ : M => a) a b = 0 := by simp [val, hab]
    rw [this]; exact val_nonneg hv _ _ _⟩
  obtain ⟨A, hAS, hmax⟩ := S.exists_max_image
    (fun A => toLex (val v A b b, val v A a a)) hS
  have hA : val v A a b ≤ val v A a a := (Finset.mem_filter.1 hAS).2
  have hmax' : ∀ B : M → N, val v B a b ≤ val v B a a →
      val v B b b < val v A b b ∨ val v B b b = val v A b b ∧ val v B a a ≤ val v A a a := by
    intro B hB
    have := hmax B (Finset.mem_filter.2 ⟨Finset.mem_univ _, hB⟩)
    simpa [Prod.Lex.toLex_le_toLex] using this
  refine ⟨A, ?_, ?_, hA⟩
  · -- EF1
    have key : (∃ g, A g = a) → ∃ g, A g = a ∧ val v A b a - v b g ≤ val v A b b := by
      rintro ⟨g₀, hg₀⟩
      by_contra hcon
      push Not at hcon
      have hpos : ∃ g, A g = a ∧ 0 < v b g := by
        by_contra h0
        push Not at h0
        have : val v A b a = 0 := by
          refine Finset.sum_eq_zero fun g _ => ?_
          split_ifs with h
          · exact le_antisymm (h0 g h) (hv b g)
          · rfl
        have h1 := hcon g₀ hg₀
        have h2 := val_nonneg hv A b b
        have h3 := hv b g₀
        linarith
      obtain ⟨g, hg, hgp⟩ := hpos
      have hb := val_update hab v A b g hg
      set B := Function.update A g b with hBdef
      have hB : val v B a a < val v B a b := by
        by_contra hle
        rcases hmax' B (not_lt.1 hle) with h | h <;> linarith [h]
      have hC := hmax' (fun g => Equiv.swap a b (B g)) (by
        rw [val_swap, val_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]; exact hB.le)
      rw [val_swap, val_swap, Equiv.swap_apply_left, Equiv.swap_apply_right] at hC
      have t1 := val_add hab hN v A b
      have t2 := val_add hab hN v B b
      have h1 := hcon g hg
      rcases hC with h | h
      · linarith
      · linarith [h.1]
    intro i j hj
    rcases hN i with hi | hi <;> rcases hN j with hj' | hj' <;> rw [hi, hj'] <;> rw [hj'] at hj
    · obtain ⟨g, hg⟩ := hj; exact ⟨g, hg, by linarith [hv a g, hv b g, hA]⟩
    · obtain ⟨g, hg⟩ := hj; exact ⟨g, hg, by linarith [hv a g, hv b g, hA]⟩
    · exact key hj
    · obtain ⟨g, hg⟩ := hj; exact ⟨g, hg, by linarith [hv a g, hv b g, hA]⟩
  · -- Pareto optimality
    rintro ⟨B, hB, i, hi⟩
    have t1 := val_add hab hN v A a
    have t2 := val_add hab hN v B a
    have h1 := hB a
    have h2 := hB b
    have := hmax' B (by linarith)
    rcases hN i with rfl | rfl <;> rcases this with h | ⟨h, h'⟩ <;> linarith

theorem exists_of_card_le_two [LinearOrder N] [Nonempty N] (h : Fintype.card N ≤ 2)
    (v : N → M → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ A : M → N, EF1 v A ∧ PO v A ∧ RespectsPriority v A := by
  by_cases h1 : Fintype.card N ≤ 1
  · have hs := Fintype.card_le_one_iff.1 h1
    obtain ⟨a⟩ := ‹Nonempty N›
    refine ⟨fun _ => a, ?_, ?_, ?_⟩
    · rintro i j ⟨g, hg⟩
      refine ⟨g, hg, ?_⟩
      rw [hs j i]; linarith [hv i g]
    · rintro ⟨B, -, i, hi⟩
      rw [show B = fun _ => a from funext fun _ => hs _ _] at hi
      exact lt_irrefl _ hi
    · intro i j hij; exact absurd (hs i j) hij.ne
  · have h2 : Fintype.card N = 2 := by omega
    obtain ⟨x, y, hxy, hu⟩ := Finset.card_eq_two.1 ((Finset.card_univ (α := N)).trans h2)
    have hN : ∀ z, z = x ∨ z = y := fun z => by simpa [hu] using Finset.mem_univ z
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · obtain ⟨A, h1, h2, h3⟩ := two_agents hxy hN v hv
      refine ⟨A, h1, h2, fun i j hij => ?_⟩
      rcases hN i with rfl | rfl <;> rcases hN j with rfl | rfl
      · exact absurd hij (lt_irrefl _)
      · exact h3
      · exact absurd hij hlt.asymm
      · exact absurd hij (lt_irrefl _)
    · obtain ⟨A, h1, h2, h3⟩ := two_agents hxy.symm (fun z => (hN z).symm) v hv
      refine ⟨A, h1, h2, fun i j hij => ?_⟩
      rcases hN i with rfl | rfl <;> rcases hN j with rfl | rfl
      · exact absurd hij (lt_irrefl _)
      · exact absurd hij hlt.asymm
      · exact h3
      · exact absurd hij (lt_irrefl _)

end Two

/-- **Main theorem.** For a nonempty finite set of agents with a priority ordering, an EF1 and
Pareto optimal allocation respecting the priorities exists for all finite sets of goods and all
nonnegative additive valuations if and only if there are at most two agents. -/
theorem priority_iff (N : Type) [Fintype N] [LinearOrder N] [Nonempty N] :
    (∀ (M : Type) [Fintype M] (v : N → M → ℝ), (∀ i g, 0 ≤ v i g) →
      ∃ A : M → N, EF1 v A ∧ PO v A ∧ RespectsPriority v A) ↔ Fintype.card N ≤ 2 := by
  classical
  constructor
  · intro h
    by_contra hc
    obtain ⟨M, _, v, -, hv, hA⟩ := exists_counterexample N (by omega)
    exact hA (h M v hv)
  · intro h M _ v hv
    exact exists_of_card_le_two h v hv

end PriorityEnvy

#print axioms PriorityEnvy.priority_iff
#print axioms PriorityEnvy.exists_counterexample
#print axioms PriorityEnvy.three_agents_five_goods
