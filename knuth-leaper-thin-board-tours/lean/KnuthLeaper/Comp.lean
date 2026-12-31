import KnuthLeaper.Defs
import KnuthLeaper.Count

namespace KL

open Finset

variable {k n : ℕ}

/-- Component H(c, ε): class c = x mod 2k, parity of (x div 2k) + y equal to ε. -/
def comp (k n c e : ℕ) : Finset (Fin n × Fin (2*k+1)) :=
  univ.filter (fun a => (a.1 : ℕ) % (2*k) = c ∧ ((a.1 : ℕ) / (2*k) + a.2) % 2 = e)

lemma dist_eq_one {a b : ℕ} (h : Nat.dist a b = 1) : b = a + 1 ∨ a = b + 1 := by
  unfold Nat.dist at h; omega

lemma dist_eq_q {a b q : ℕ} (h : Nat.dist a b = q) : b = a + q ∨ a = b + q := by
  unfold Nat.dist at h; omega

lemma mod_succ_ne {x q : ℕ} (hq : 2 ≤ q) : (x + 1) % q ≠ x % q := by
  intro h
  have h2 := Nat.sub_mod_eq_zero_of_mod_eq h
  rw [show x + 1 - x = 1 by omega, Nat.one_mod_eq_zero_iff] at h2
  omega

/-- Facts about leaper moves relative to the components. -/
lemma adj_cases (hk : 1 ≤ k) {a b : Fin n × Fin (2*k+1)} (h : (leaperGraph k n).Adj a b) :
    ((a.1 : ℕ) % (2*k) ≠ (b.1 : ℕ) % (2*k) ∧ ((a.2 : ℕ) = 0 ∨ (a.2 : ℕ) = 2*k)) ∨
    ((a.1 : ℕ) % (2*k) = (b.1 : ℕ) % (2*k) ∧
      ((b.1 : ℕ) / (2*k) + b.2) % 2 = ((a.1 : ℕ) / (2*k) + a.2) % 2 ∧
      ((a.2 : ℕ) % 2 = 0 ↔ (b.2 : ℕ) % 2 ≠ 0)) := by
  have hq : 0 < 2*k := by omega
  have ha2 := a.2.isLt
  have hb2 := b.2.isLt
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨?_, ?_⟩
    · rcases dist_eq_one h1 with h | h
      · rw [h]; exact (mod_succ_ne (by omega)).symm
      · rw [h]; exact mod_succ_ne (by omega)
    · rcases dist_eq_q h2 with h | h <;> omega
  · right
    rcases dist_eq_q h1 with h | h
    · rw [h]
      refine ⟨by simp [Nat.add_mod_right], ?_, ?_⟩
      · rw [Nat.add_div_right _ hq]; unfold Nat.dist at h2; omega
      · unfold Nat.dist at h2; omega
    · rw [h]
      refine ⟨by simp [Nat.add_mod_right], ?_, ?_⟩
      · rw [Nat.add_div_right _ hq]; unfold Nat.dist at h2; omega
      · unfold Nat.dist at h2; omega

/-- Main counting consequence for one component: if it has at least as many odd-row cells as
even-row cells, is nonempty and is not everything, there is no tour. -/
theorem no_tour_of_comp (hk : 1 ≤ k) (c e : ℕ)
    (hle : ((comp k n c e).filter (fun a => (a.2 : ℕ) % 2 = 0)).card ≤
      ((comp k n c e).filter (fun a => ¬ (a.2 : ℕ) % 2 = 0)).card)
    {u w : Fin n × Fin (2*k+1)} (hu : u ∈ comp k n c e) (hw : w ∉ comp k n c e) :
    ¬ HasTour k n := by
  classical
  rintro ⟨v, p, hp⟩
  set H := comp k n c e
  have hadj : ∀ a b, s(a, b) ∈ p.edges → (leaperGraph k n).Adj a b :=
    fun a b h => p.adj_of_mem_edges h
  have key := count_out (fun a b => s(a, b) ∈ p.edges)
    (fun a b h => by rw [Sym2.eq_swap]; exact h) (ham_deg_two p hp) H
    (fun a => (a.2 : ℕ) % 2 = 0)
    (by
      intro a ha b hb hab
      simp only [H, comp, mem_filter, mem_univ, true_and] at ha hb
      rcases adj_cases hk (hadj a b hab) with ⟨h1, _⟩ | ⟨_, _, h3⟩
      · exact absurd (ha.1.trans hb.1.symm) h1
      · exact h3)
    (by
      intro a ha b hb hab
      simp only [H, comp, mem_filter, mem_univ, true_and] at ha hb
      rcases adj_cases hk (hadj a b hab) with ⟨_, h2⟩ | ⟨h1, h2, _⟩
      · rcases h2 with h2 | h2 <;> rw [h2] <;> omega
      · exact absurd ⟨h1 ▸ ha.1, h2.trans ha.2⟩ hb)
  have hzero : (∑ a ∈ H, ((univ.filter (fun b => s(a, b) ∈ p.edges)).filter (· ∉ H)).card) = 0 := by
    omega
  obtain ⟨a, haH, b, hbH, hab⟩ := ham_crosses p hp H hu hw
  have : ((univ.filter (fun b => s(a, b) ∈ p.edges)).filter (· ∉ H)).card = 0 :=
    (sum_eq_zero_iff.mp hzero) a haH
  rw [card_eq_zero, filter_eq_empty_iff] at this
  exact this (by simpa using hab) hbH

end KL
