import BP.Part1b

/-!
# Elizalde's question: the values of `B(π)` are exactly 1 and the Parry numbers

All statements are proved from the definitions (the map `x ↦ {βx}` on `[0,1)`), with no
hypotheses.

* `BP.parry_is_B`: every Parry number is `B(π)` for some permutation `π`.
* `BP.B_one`: `B(12) = 1`.
* `BP.B_is_parry`: every `B(π) > 1` is a Parry number.
* `BP.values`: the set of values `B(π)` (over permutations realised for some `β > 1`) is
  `{1} ∪ {Parry numbers}`.
-/

namespace BP

lemma allowed_refl2 {b : ℝ} (hb : 1 < b) : Allowed b (Equiv.refl (Fin 2)) := by
  have hb0 : 0 < b := by linarith
  refine ⟨1 / (2 * b), by positivity, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  · have h1 : orb b (1 / (2 * b)) 1 = 1 / 2 := by
      rw [orb_succ, orb_zero]; unfold gT
      rw [show b * (1 / (2 * b)) = 1 / 2 by field_simp, Int.fract_eq_self]
      norm_num
    have hlt : 1 / (2 * b) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    intro i j
    have hu : orb b (1 / (2 * b)) 0 < orb b (1 / (2 * b)) 1 := by
      rw [h1]; exact hlt
    fin_cases i <;> fin_cases j
    · simp
    · simpa using hu
    · simpa using not_lt.2 hu.le
    · simp

theorem B_one : Bplus (Equiv.refl (Fin 2)) = 1 :=
  Bplus_eq _ le_rfl (fun b hb1 hb => absurd hb (not_le.2 hb1)) (fun b hb => allowed_refl2 hb)

/-- **Part 1.** Every value `B(π) > 1` is a Parry number. -/
theorem B_is_parry {n : ℕ} (π : Equiv.Perm (Fin n)) (h : 1 < Bplus π) : IsParry (Bplus π) := by
  cases n with
  | zero =>
    exfalso
    have : Bplus π = 1 := by
      apply Bplus_eq π le_rfl (fun b hb1 hb => absurd hb (not_le.2 hb1))
      intro b _
      exact ⟨0, le_rfl, one_pos, fun i => i.elim0⟩
    linarith
  | succ N => exact B_parry_direct π h

theorem values :
    {β : ℝ | ∃ n, ∃ π : Equiv.Perm (Fin n), (∃ b, 1 < b ∧ Allowed b π) ∧ Bplus π = β} =
      {1} ∪ {β | IsParry β} := by
  ext β
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, π, ⟨b, hb1, hb⟩, rfl⟩
    have hge : 1 ≤ Bplus π := le_csInf ⟨b, hb1, hb⟩ (fun x hx => hx.1.le)
    rcases eq_or_lt_of_le hge with h | h
    · exact Or.inl h.symm
    · exact Or.inr (B_is_parry π h)
  · rintro (rfl | h)
    · exact ⟨2, Equiv.refl _, ⟨2, one_lt_two, allowed_refl2 one_lt_two⟩, B_one⟩
    · obtain ⟨n, π, hπ⟩ := parry_is_B h
      refine ⟨n, π, ?_, hπ⟩
      by_contra hc
      push Not at hc
      have : {b : ℝ | 1 < b ∧ Allowed b π} = ∅ := by
        ext b; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact hc b
      have h0 : Bplus π = 0 := by unfold Bplus; rw [this, Real.sInf_empty]
      linarith [h.1]

end BP
