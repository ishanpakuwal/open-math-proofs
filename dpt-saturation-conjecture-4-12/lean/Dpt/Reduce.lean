import Mathlib
import Dpt.Codes
import Dpt.Finite
/-! The contradiction for code sets: empty-column case by counting, other case by the finite step. -/
namespace Dpt

lemma card_pats_le {m a b c : ℕ} (T : Finset Pat) (hT : ∀ p ∈ T, ∃ j < m, pat a b c j = p) :
    T.card ≤ m := by
  calc T.card ≤ ((Finset.range m).image (pat a b c)).card := by
        apply Finset.card_le_card
        intro p hp
        obtain ⟨j, hj, rfl⟩ := hT p hp
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
    _ ≤ (Finset.range m).card := Finset.card_image_le
    _ = m := Finset.card_range m

lemma card_seven : ∀ p0 ∈ allPP, 7 ≤
    (({(false,false,false), (true,false,false), (false,true,false), (false,false,true)} : Finset Pat)
      ∪ allPP.toFinset.erase p0).card := by decide

lemma not_single1 : (true, false, false) ∉ allPP := by decide
lemma not_single2 : (false, true, false) ∉ allPP := by decide
lemma not_single3 : (false, false, true) ∉ allPP := by decide

theorem codes_contra {m : ℕ} (hm : m ≤ 6) {X : Finset ℕ} (hV : Valid m X)
    (hE : Good m X (fun _ => false))
    (hS : ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ∃ p0 ∈ allPP, ∀ p ∈ allPP, p ≠ p0 → ∃ j < m, pat a b c j = p) : False := by
  by_cases hA : ∃ j0 < m, ∀ w ∈ X, w.testBit j0 = false
  · -- an empty column: every singleton is a column, then too many coordinates
    obtain ⟨j0, hj0, hz⟩ := hA
    have single : ∀ v ∈ X, ∃ k < m, ∀ w ∈ X, w.testBit k = decide (w = v) := by
      intro v hv
      have hT : ∀ w ∈ X, flipT v j0 w = decide (w = v) := by
        intro w hw
        by_cases hwv : w = v
        · subst hwv; simp [flipT, hz w hw]
        · simp [flipT, hwv, hz w hw]
      rcases hV.flip v hv j0 hj0 with ⟨k, hk, hcol⟩ | ⟨a, ha, b, hb, c, hc, h1, h2, h3, hH⟩
      · exact ⟨k, hk, fun w hw => by rw [← hcol w hw, hT w hw]⟩
      · exfalso
        obtain ⟨p1, hp1, hmiss⟩ := hV.ff a ha b hb c hc h1 h2 h3
        have hp : (decide (a = v), decide (b = v), decide (c = v)) = p1 := by
          rcases hH p1 hp1 with ⟨j, hj, hpj⟩ | h
          · exact absurd hpj (hmiss j hj)
          · rw [← hT a ha, ← hT b hb, ← hT c hc]; exact h
        have hne := And.intro h1 (And.intro h2 h3)
        by_cases hav : a = v
        · subst hav
          simp only [decide_true, h1.symm, h3.symm, decide_false] at hp
          exact not_single1 (by rw [hp]; exact hp1)
        by_cases hbv : b = v
        · subst hbv
          simp only [decide_true, h1, h2.symm, decide_false] at hp
          exact not_single2 (by rw [hp]; exact hp1)
        by_cases hcv : c = v
        · subst hcv
          simp only [decide_true, h3, h2, decide_false] at hp
          exact not_single3 (by rw [hp]; exact hp1)
        simp only [hav, hbv, hcv, decide_false] at hp
        exact hmiss j0 hj0 (by rw [← hp]; simp [pat, hz a ha, hz b hb, hz c hc])
    obtain ⟨a, ha, b, hb, c, hc, h1, h2, h3, p0, hp0, hH⟩ := hS
    obtain ⟨ka, hka, hka'⟩ := single a ha
    obtain ⟨kb, hkb, hkb'⟩ := single b hb
    obtain ⟨kc, hkc, hkc'⟩ := single c hc
    have h7 := card_pats_le (m := m) (a := a) (b := b) (c := c)
      (({(false,false,false), (true,false,false), (false,true,false), (false,false,true)} : Finset Pat)
        ∪ allPP.toFinset.erase p0) (by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
        List.mem_toFinset] at hp
      rcases hp with ((rfl | rfl | rfl | rfl) | ⟨hne, hp⟩)
      · exact ⟨j0, hj0, by simp [pat, hz a ha, hz b hb, hz c hc]⟩
      · exact ⟨ka, hka, by simp [pat, hka' a ha, hka' b hb, hka' c hc, h1.symm, h3.symm]⟩
      · exact ⟨kb, hkb, by simp [pat, hkb' a ha, hkb' b hb, hkb' c hc, h1, h2.symm]⟩
      · exact ⟨kc, hkc, by simp [pat, hkc' a ha, hkc' b hb, hkc' c hc, h3, h2]⟩
      · exact hH p hp hne)
    have := card_seven p0 hp0
    omega
  · -- no empty column: the empty test gives a triple missing only 000
    push_neg at hA
    rcases hE with ⟨k, hk, hcol⟩ | ⟨a, ha, b, hb, c, hc, h1, h2, h3, hH⟩
    · obtain ⟨w, hw, hwk⟩ := hA k hk
      have := hcol w hw
      rw [← this] at hwk
      exact absurd hwk (by simp)
    obtain ⟨p1, hp1, hmiss⟩ := hV.ff a ha b hb c hc h1 h2 h3
    have hp1e : p1 = (false, false, false) := by
      rcases hH p1 hp1 with ⟨j, hj, hpj⟩ | h
      · exact absurd hpj (hmiss j hj)
      · exact h.symm
    subst hp1e
    have hco : ∀ p ∈ allPP, p ≠ (false, false, false) → ∃ j < m, pat a b c j = p := by
      intro p hp hne
      rcases hH p hp with h | h
      · exact h
      · exact absurd h.symm hne
    obtain ⟨j1, hj1, e1⟩ := hco (true, true, false) (by decide) (by decide)
    obtain ⟨j2, hj2, e2⟩ := hco (true, false, true) (by decide) (by decide)
    obtain ⟨j3, hj3, e3⟩ := hco (false, true, true) (by decide) (by decide)
    obtain ⟨j4, hj4, e4⟩ := hco (true, true, true) (by decide) (by decide)
    simp only [pat, Prod.mk.injEq] at e1 e2 e3 e4
    have hm4 : 4 ≤ m := by
      have := card_pats_le (m := m) (a := a) (b := b) (c := c)
        ({(true,true,false), (true,false,true), (false,true,true), (true,true,true)} : Finset Pat) (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨j1, hj1, by simp [pat, e1]⟩
        · exact ⟨j2, hj2, by simp [pat, e2]⟩
        · exact ⟨j3, hj3, by simp [pat, e3]⟩
        · exact ⟨j4, hj4, by simp [pat, e4]⟩)
      simpa using this
    have n12 : j1 ≠ j2 := by intro h; rw [h] at e1; rw [e1.2.1] at e2; exact absurd e2.2.1 (by simp)
    have n13 : j1 ≠ j3 := by intro h; rw [h] at e1; rw [e1.1] at e3; exact absurd e3.1 (by simp)
    have n14 : j1 ≠ j4 := by intro h; rw [h] at e1; rw [e1.2.2] at e4; exact absurd e4.2.2 (by simp)
    have n23 : j2 ≠ j3 := by intro h; rw [h] at e2; rw [e2.1] at e3; exact absurd e3.1 (by simp)
    have n24 : j2 ≠ j4 := by intro h; rw [h] at e2; rw [e2.2.1] at e4; exact absurd e4.2.1 (by simp)
    have n34 : j3 ≠ j4 := by intro h; rw [h] at e3; rw [e3.1] at e4; exact absurd e4.1 (by simp)
    have hd : [j1, j2, j3, j4].Nodup := by
      simp [n12, n13, n14, n23, n24, n34]
    obtain ⟨σ, hσ1, hσ2, s0, s1, s2, s3⟩ := exists_relabel hj1 hj2 hj3 hj4 hd
    have hV' := valid_permC hσ1 hσ2 hV
    have tb := fun x {i} (hi : i < m) => testBit_permC (m := m) σ x hi
    refine finite_step (m := m) (by omega) hV' (Finset.mem_image_of_mem _ ha)
      (Finset.mem_image_of_mem _ hb) (Finset.mem_image_of_mem _ hc) ?_ ?_ ?_ ?_
    · simp [startU, tb _ (show 0 < m by omega), tb _ (show 1 < m by omega),
        tb _ (show 2 < m by omega), tb _ (show 3 < m by omega), s0, s1, s2, s3, e1, e2, e3, e4]
    · simp [startV, tb _ (show 0 < m by omega), tb _ (show 1 < m by omega),
        tb _ (show 2 < m by omega), tb _ (show 3 < m by omega), s0, s1, s2, s3, e1, e2, e3, e4]
    · simp [startW, tb _ (show 0 < m by omega), tb _ (show 1 < m by omega),
        tb _ (show 2 < m by omega), tb _ (show 3 < m by omega), s0, s1, s2, s3, e1, e2, e3, e4]
    · simp only [noFFF, List.all_eq_true, List.mem_range, Bool.or_eq_true]
      intro j hj
      rw [tb a hj, tb b hj, tb c hj]
      have := hmiss (σ j) (hσ1 j hj)
      simp only [pat, ne_eq, Prod.mk.injEq, not_and] at this
      cases ha' : a.testBit (σ j) <;> cases hb' : b.testBit (σ j) <;> cases hc' : c.testBit (σ j) <;>
        simp only [ha', hb', hc', true_or, or_true, forall_const, not_true_eq_false] at this ⊢

end Dpt
