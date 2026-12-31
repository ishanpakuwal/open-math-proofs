import KnuthLeaper.BuildChain
import KnuthLeaper.BuildCov

namespace KL
open List

/-- Tactic for chain goals of explicit concatenations. -/
macro "chain_tac" : tactic => `(tactic| (
  simp (disch := omega) only [isChain_append, getLast?_append, head?_append, getLast?_zd, head?_zd,
    getLast?_zu, head?_zu, getLast?_sweepU, head?_sweepU, getLast?_sweepD, head?_sweepD,
    getLast?_singleton, head?_cons, Option.or_some, Option.mem_def, Option.some.injEq,
    forall_eq', IsChain.singleton, true_and, and_true, Option.getD_some]
  repeat' (apply And.intro)
  all_goals first
    | (apply List.IsChain.singleton)
    | (apply chain_zu; omega)
    | (apply chain_zd <;> omega)
    | (apply chain_sweepU; omega)
    | (apply chain_sweepD <;> omega)
    | (rw [M_iff]; omega)
    | (split <;> (rw [M_iff]; omega))
    | (split <;> split <;> (rw [M_iff]; omega))
    | trace_state))

variable {k : ℕ}

lemma chain_unitV (hk : 3 ≤ k) (c : ℕ) : IsChain (M k) (unitV (2*k) c) := by
  unfold unitV; chain_tac

lemma chain_unitW (hk : 3 ≤ k) (c : ℕ) : IsChain (M k) (unitW (2*k) c) := by
  unfold unitW; chain_tac

end KL

namespace KL
open List
variable {k : ℕ}

macro "ends_tac" : tactic => `(tactic| (
  simp (disch := omega) only [unitV, unitW, getLast?_append, head?_append, getLast?_zd, head?_zd,
    getLast?_zu, head?_zu, getLast?_sweepU, head?_sweepU, getLast?_sweepD, head?_sweepD,
    getLast?_singleton, head?_cons, Option.or_some, Option.getD_some, Option.some.injEq, Prod.mk.injEq,
    Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd, Nat.add_one_sub_one, ↓reduceIte, one_ne_zero, if_false, and_true]
  first | done | ((try split_ifs) <;> omega)))

lemma head?_unitV (hk : 3 ≤ k) (c : ℕ) : (unitV (2*k) c).head? = some (3*(2*k)+c, 2*k) := by ends_tac
lemma getLast?_unitV (hk : 3 ≤ k) (c : ℕ) : (unitV (2*k) c).getLast? = some (3*(2*k)+c, 0) := by
  simp [unitV]
lemma head?_unitW (hk : 3 ≤ k) (c : ℕ) : (unitW (2*k) c).head? = some (2*(2*k)+c, 2*k) := by ends_tac
lemma getLast?_unitW (hk : 3 ≤ k) (c : ℕ) : (unitW (2*k) c).getLast? = some (2*(2*k)+c, 0) := by
  ends_tac

lemma blockV_props (hk : 3 ≤ k) : IsChain (M k) (blockV (2*k)) ∧
    (blockV (2*k)).head? = some (3*(2*k)+1, 2*k) ∧
    (blockV (2*k)).getLast? = some (3*(2*k)+(2*k-2), 0) := by
  have hne : ∀ i, unitV (2*k) (i+1) ≠ [] := fun i => ne_nil_of_head? (head?_unitV hk _)
  obtain ⟨h1, h2⟩ := isChain_flatMap_range (R := M k) (fun i => unitV (2*k) (i+1)) (2*k-2)
    (fun i _ => chain_unitV hk _) (fun i _ => hne i)
    (by
      intro i _ a ha b hb
      rw [getLast?_unitV hk, Option.mem_def, Option.some.injEq] at ha
      rw [head?_unitV hk, Option.mem_def, Option.some.injEq] at hb
      subst ha hb; rw [M_iff]; omega)
  refine ⟨h1, ?_, ?_⟩
  · rw [blockV, head?_flatMap_range _ _ (by omega) (hne 0), head?_unitV hk]
  · rw [blockV, h2 (by omega), getLast?_unitV hk]; congr 2; omega

lemma blockW_props (hk : 3 ≤ k) : IsChain (M k) (blockW (2*k)) ∧
    (blockW (2*k)).head? = some (2*(2*k)+1, 2*k) ∧
    (blockW (2*k)).getLast? = some (2*(2*k)+(2*k-2), 0) := by
  have hne : ∀ i, unitW (2*k) (i+1) ≠ [] := fun i => ne_nil_of_head? (head?_unitW hk _)
  obtain ⟨h1, h2⟩ := isChain_flatMap_range (R := M k) (fun i => unitW (2*k) (i+1)) (2*k-2)
    (fun i _ => chain_unitW hk _) (fun i _ => hne i)
    (by
      intro i _ a ha b hb
      rw [getLast?_unitW hk, Option.mem_def, Option.some.injEq] at ha
      rw [head?_unitW hk, Option.mem_def, Option.some.injEq] at hb
      subst ha hb; rw [M_iff]; omega)
  refine ⟨h1, ?_, ?_⟩
  · rw [blockW, head?_flatMap_range _ _ (by omega) (hne 0), head?_unitW hk]
  · rw [blockW, h2 (by omega), getLast?_unitW hk]; congr 2; omega

end KL

namespace KL
open List
variable {k : ℕ}

lemma chain_partA (hk : 3 ≤ k) : IsChain (M k) (partA (2*k)) := by unfold partA; chain_tac
lemma chain_partB (hk : 3 ≤ k) : IsChain (M k) (partB (2*k)) := by unfold partB; chain_tac
lemma chain_partC (hk : 3 ≤ k) : IsChain (M k) (partC (2*k)) := by unfold partC; chain_tac

macro "ends_tac2" : tactic => `(tactic| (
  simp (disch := omega) only [partA, partB, partC, getLast?_append, head?_append, getLast?_zd, head?_zd,
    getLast?_zu, head?_zu, getLast?_sweepU, head?_sweepU, getLast?_sweepD, head?_sweepD,
    getLast?_singleton, head?_cons, Option.or_some, Option.getD_some, Option.some.injEq, Prod.mk.injEq,
    Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd, Nat.add_one_sub_one, ↓reduceIte, one_ne_zero,
    if_false, and_true]
  first | done | ((try split_ifs) <;> omega)))

lemma head?_partA (hk : 3 ≤ k) : (partA (2*k)).head? = some (0, 0) := by ends_tac2
lemma getLast?_partA (hk : 3 ≤ k) : (partA (2*k)).getLast? = some (3*(2*k), 0) := by
  simp [partA]
lemma head?_partB (hk : 3 ≤ k) : (partB (2*k)).head? = some (4*(2*k)-1, 2*k) := by
  simp [partB]
lemma getLast?_partB (hk : 3 ≤ k) : (partB (2*k)).getLast? = some (2*(2*k), 0) := by ends_tac2
lemma head?_partC (hk : 3 ≤ k) : (partC (2*k)).head? = some (3*(2*k)-1, 2*k) := by ends_tac2
lemma getLast?_partC (hk : 3 ≤ k) : (partC (2*k)).getLast? = some (1, 2*k) := by ends_tac2

lemma chain_tour (hk : 3 ≤ k) : IsChain (M k) (tourList (2*k)) := by
  obtain ⟨cV, hV, lV⟩ := blockV_props hk
  obtain ⟨cW, hW, lW⟩ := blockW_props hk
  have nV : blockV (2*k) ≠ [] := ne_nil_of_head? hV
  have nW : blockW (2*k) ≠ [] := ne_nil_of_head? hW
  have nB : partB (2*k) ≠ [] := ne_nil_of_head? (head?_partB hk)
  have nC : partC (2*k) ≠ [] := ne_nil_of_head? (head?_partC hk)
  unfold tourList
  rw [isChain_append, isChain_append, isChain_append, isChain_append]
  simp only [getLast?_append, head?_append, getLast?_partA hk, head?_partB hk, getLast?_partB hk,
    head?_partC hk, hV, lV, hW, lW, Option.or_some, Option.mem_def, Option.some.injEq, forall_eq']
  refine ⟨⟨⟨⟨chain_partA hk, cV, ?_⟩, chain_partB hk, ?_⟩, cW, ?_⟩, chain_partC hk, ?_⟩ <;>
    ((try simp only [Option.getD_some]); rw [M_iff]; omega)

lemma close_tour (hk : 3 ≤ k) : ∀ a ∈ (tourList (2*k)).getLast?, ∀ b ∈ (tourList (2*k)).head?, M k a b := by
  have hA := head?_partA hk
  unfold tourList
  simp only [getLast?_append, head?_append, getLast?_partC hk, hA, Option.or_some, Option.some_or,
    Option.mem_def, Option.some.injEq, forall_eq']
  rw [M_iff]; omega

end KL

namespace KL
open List
variable {k : ℕ}

lemma length_unitV (hk : 3 ≤ k) (c : ℕ) : (unitV (2*k) c).length = 3*(2*k)+1 := by
  simp only [unitV, zd, zu, length_append, length_map, length_range, length_singleton]; omega
lemma length_unitW (hk : 3 ≤ k) (c : ℕ) : (unitW (2*k) c).length = 3*(2*k)+1 := by
  simp only [unitW, zd, zu, length_append, length_map, length_range]; omega

lemma length_flatMap_range_const (f : ℕ → List α) (m L : ℕ) (h : ∀ i, (f i).length = L) :
    ((range m).flatMap f).length = m * L := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, flatMap_append, length_append, ih, flatMap_singleton, h]; ring

lemma length_tour (hk : 3 ≤ k) : (tourList (2*k)).length = 12*k*(2*k+1) := by
  have hV : (blockV (2*k)).length = (2*k-2)*(3*(2*k)+1) :=
    length_flatMap_range_const _ _ _ (fun i => length_unitV hk (i+1))
  have hW : (blockW (2*k)).length = (2*k-2)*(3*(2*k)+1) :=
    length_flatMap_range_const _ _ _ (fun i => length_unitW hk (i+1))
  simp only [tourList, length_append, hV, hW]
  simp only [partA, partB, partC, zd, zu, sweepU, sweepD, length_append, length_map, length_range,
    length_singleton, length_cons, length_nil]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have e1 : 2 * (j+3) - 2 = 2*j + 4 := by omega
  have e2 : 2 * (j+3) - 1 = 2*j + 5 := by omega
  have e3 : 2 * (j+3) - 2 - 0 = 2*j+4 := by omega
  rw [e1, e2]; ring

lemma mem_blockV {q : ℕ} {p : ℕ × ℕ} (h : p ∈ blockV q) : ∃ c, 1 ≤ c ∧ c ≤ q - 2 ∧ p ∈ unitV q c := by
  simp only [blockV, mem_flatMap, mem_range] at h
  obtain ⟨i, hi, hp⟩ := h; exact ⟨i+1, by omega, by omega, hp⟩
lemma mem_blockW {q : ℕ} {p : ℕ × ℕ} (h : p ∈ blockW q) : ∃ c, 1 ≤ c ∧ c ≤ q - 2 ∧ p ∈ unitW q c := by
  simp only [blockW, mem_flatMap, mem_range] at h
  obtain ⟨i, hi, hp⟩ := h; exact ⟨i+1, by omega, by omega, hp⟩

lemma bounds_tour (hk : 3 ≤ k) : ∀ p ∈ tourList (2*k), p.1 < 12*k ∧ p.2 < 2*k+1 := by
  intro p hp
  simp only [tourList, mem_append] at hp
  rcases hp with (((hp | hp) | hp) | hp) | hp
  · simp (disch := omega) only [partA, mem_append, mem_zu, mem_zd, mem_sweepU, mem_sweepD,
      mem_singleton] at hp
    rcases hp with ((((((((((hp | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) <;>
      (try subst hp) <;> (try simp only at *) <;> omega
  · obtain ⟨c, hc1, hc2, hp⟩ := mem_blockV hp
    simp (disch := omega) only [unitV, mem_append, mem_zu, mem_zd, mem_singleton] at hp
    rcases hp with ((((hp | hp) | hp) | hp) | hp) <;> (try subst hp) <;> (try simp only at *) <;> omega
  · simp (disch := omega) only [partB, mem_append, mem_zu, mem_zd, mem_singleton] at hp
    rcases hp with ((((hp | hp) | hp) | hp) | hp) <;> (try subst hp) <;> (try simp only at *) <;> omega
  · obtain ⟨c, hc1, hc2, hp⟩ := mem_blockW hp
    simp (disch := omega) only [unitW, mem_append, mem_zu, mem_zd, mem_singleton] at hp
    rcases hp with ((((hp | hp) | hp) | hp) | hp) <;> omega
  · simp (disch := omega) only [partC, mem_append, mem_zu, mem_zd, mem_sweepD] at hp
    rcases hp with ((hp | hp) | hp) <;> omega

lemma cover_tour (hk : 3 ≤ k) : ∀ x y, x < 12*k → y < 2*k+1 → (x, y) ∈ tourList (2*k) := by
  intro x y hx hy
  set q := 2*k with hq
  have hq0 : 0 < q := by omega
  have hxd := Nat.div_add_mod x q
  set t := x / q
  set c := x % q
  have hc : c < q := Nat.mod_lt _ hq0
  have ht : t < 6 := by
    by_contra h
    have : q * 6 ≤ q * t := Nat.mul_le_mul_left _ (by omega)
    omega
  clear_value t c
  rw [← hxd]
  simp only [tourList, mem_append]
  by_cases hedge : c = 0 ∨ c = q - 1
  · rcases cover_edge q c t y (by omega) (by omega) hedge ht (by omega) with h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr h
  by_cases hsw : (t = 0 ∨ t = 5) ∧ (y = 0 ∨ y = q)
  · rcases cover_sweep q c t y (by omega) (by omega) (by omega) (by omega) hsw.1 hsw.2 with h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr h
  rcases cover_mid q c t y (by omega) (by omega) (by omega) (by omega) ht (by omega) hsw with h | h
  · refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
    simp only [blockV, mem_flatMap, mem_range]
    exact ⟨c - 1, by omega, by rw [show c - 1 + 1 = c by omega]; exact h⟩
  · refine Or.inl (Or.inr ?_)
    simp only [blockW, mem_flatMap, mem_range]
    exact ⟨c - 1, by omega, by rw [show c - 1 + 1 = c by omega]; exact h⟩

/-- The construction: a closed tour on the 12k × (2k+1) board for every k ≥ 3. -/
theorem hasTour_twelve (hk : 3 ≤ k) : HasTour k (12*k) :=
  hasTour_of_natList k (12*k) (tourList (2*k)) (bounds_tour hk) (chain_tour hk) (close_tour hk)
    (cover_tour hk) (length_tour hk) (by rw [length_tour hk]; nlinarith)

end KL
