import KnuthLeaper.Build

namespace KL
open List

syntax "pick" : tactic
macro_rules | `(tactic| pick) => `(tactic| first | (apply Or.inl; pick) | (apply Or.inr; pick) | ((fail_if_success (apply Or.inl)); omega))

set_option maxHeartbeats 2000000 in
lemma cover_mid (q c t y : ℕ) (hq : 6 ≤ q) (hq2 : q % 2 = 0) (hc1 : 1 ≤ c) (hc2 : c ≤ q - 2) (ht : t < 6)
    (hy : y ≤ q) (hex : ¬ ((t = 0 ∨ t = 5) ∧ (y = 0 ∨ y = q))) : (q * t + c, y) ∈ unitV q c ∨ (q * t + c, y) ∈ unitW q c := by
  simp only [unitV, unitW, mem_append, mem_zu, mem_zd (show 2 ≤ q + 1 by omega),
    mem_zd (show q + 1 ≤ q + 1 by omega), mem_zd (show q - 1 ≤ q - 1 + 1 by omega),
    mem_zd (show q - 2 ≤ q - 2 + 1 by omega), mem_zd (show 2 ≤ 1 + 1 by omega), mem_singleton,
    Prod.mk.injEq]
  have hyc : y = 0 ∨ y = 1 ∨ y = q - 1 ∨ y = q ∨ (2 ≤ y ∧ y ≤ q - 2 ∧ y % 2 = 0) ∨
      (2 ≤ y ∧ y ≤ q - 2 ∧ y % 2 = 1) := by omega
  interval_cases t <;> rcases hyc with h | h | h | h | h | h <;> pick

end KL

namespace KL
open List

set_option maxHeartbeats 4000000 in
lemma cover_edge (q c t y : ℕ) (hq : 6 ≤ q) (hq2 : q % 2 = 0) (hc : c = 0 ∨ c = q - 1) (ht : t < 6)
    (hy : y ≤ q) : (q * t + c, y) ∈ partA q ∨ (q * t + c, y) ∈ partB q ∨ (q * t + c, y) ∈ partC q := by
  simp (disch := omega) only [partA, partB, partC, mem_append, mem_zu, mem_zd, mem_sweepU, mem_sweepD,
    mem_singleton, Prod.mk.injEq]
  have hyc : y = 0 ∨ y = 1 ∨ y = q - 1 ∨ y = q ∨ (2 ≤ y ∧ y ≤ q - 2 ∧ y % 2 = 0) ∨
      (2 ≤ y ∧ y ≤ q - 2 ∧ y % 2 = 1) := by omega
  rcases hc with rfl | rfl <;>
  interval_cases t <;> rcases hyc with h | h | h | h | h | h <;> pick

set_option maxHeartbeats 4000000 in
lemma cover_sweep (q c t y : ℕ) (hq : 6 ≤ q) (hq2 : q % 2 = 0) (hc1 : 1 ≤ c) (hc2 : c ≤ q - 2)
    (ht : t = 0 ∨ t = 5) (hy : y = 0 ∨ y = q) :
    (q * t + c, y) ∈ partA q ∨ (q * t + c, y) ∈ partB q ∨ (q * t + c, y) ∈ partC q := by
  simp (disch := omega) only [partA, partB, partC, mem_append, mem_zu, mem_zd, mem_sweepU, mem_sweepD,
    mem_singleton, Prod.mk.injEq]
  have hcc : c % 2 = 0 ∨ c % 2 = 1 := by omega
  rcases ht with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hcc with h | h <;> pick

end KL
