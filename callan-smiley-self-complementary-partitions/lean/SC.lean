import Mathlib

open Finset Classical

namespace SC

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {G X : Type*} [Group G] [Fintype G] [MulAction G X] [Fintype X]

lemma card_smul_eq [DecidableEq X] (x y : X) :
    (univ.filter (fun g : G => g • x = y)).card =
      if y ∈ MulAction.orbit G x then Fintype.card (MulAction.stabilizer G x) else 0 := by
  split_ifs with h
  · obtain ⟨g0, rfl⟩ := h
    have : (univ.filter (fun g : G => g • x = g0 • x)) =
        (univ.filter (fun s : G => s ∈ MulAction.stabilizer G x)).map (mulLeftEmbedding g0) := by
      ext g
      simp only [mem_filter, mem_univ, true_and, mem_map, mulLeftEmbedding_apply,
        MulAction.mem_stabilizer_iff]
      constructor
      · intro hg
        refine ⟨g0⁻¹ * g, ?_, by group⟩
        rw [mul_smul, hg, inv_smul_smul]
      · rintro ⟨s, hs, rfl⟩
        rw [mul_smul, hs]
    rw [this, card_map, Fintype.card_subtype]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro g _ hg
    exact h ⟨g, hg⟩

/-- Burnside over a coset: if `c⁻¹` normalises the action, the number of orbits fixed by `c`,
times `|G|`, is the sum over `g` of the number of points fixed by `c ∘ g`. -/
theorem coset_burnside [DecidableEq X] (c : X ≃ X)
    (hc : ∀ (g : G) (x : X), ∃ g' : G, c.symm (g • x) = g' • c.symm x) :
    ∑ g : G, (univ.filter (fun x : X => c (g • x) = x)).card =
      Fintype.card G *
        (univ.filter (fun O : MulAction.orbitRel.Quotient G X =>
          ∀ x : X, (Quotient.mk _ x : MulAction.orbitRel.Quotient G X) = O →
            c.symm x ∈ MulAction.orbit G x)).card := by
  have h1 : ∑ g : G, (univ.filter (fun x : X => c (g • x) = x)).card =
      ∑ x : X, (univ.filter (fun g : G => g • x = c.symm x)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun g _ => ?_
    congr 1
    exact propext ⟨fun h => (c.symm_apply_eq.mpr h.symm).symm, fun h => by rw [h, Equiv.apply_symm_apply]⟩
  rw [h1]
  simp_rw [card_smul_eq]
  -- invariance of the condition along orbits
  have hinv : ∀ (x y : X), y ∈ MulAction.orbit G x →
      c.symm x ∈ MulAction.orbit G x → c.symm y ∈ MulAction.orbit G y := by
    rintro x y ⟨g, rfl⟩ ⟨h, hh⟩
    obtain ⟨g', hg'⟩ := hc g x
    rw [hg', ← hh, ← mul_smul, MulAction.orbit_smul]
    exact ⟨g' * h, by simp only [mul_smul]⟩
  rw [← sum_fiberwise (s := univ) (g := fun x : X => (Quotient.mk _ x : MulAction.orbitRel.Quotient G X))]
  rw [card_eq_sum_ones, mul_sum, sum_filter]
  refine sum_congr rfl fun O _ => ?_
  obtain ⟨x0, rfl⟩ := Quotient.exists_rep O
  have hfib : ∀ x : X, (Quotient.mk _ x : MulAction.orbitRel.Quotient G X) = Quotient.mk _ x0 ↔
      x ∈ MulAction.orbit G x0 := fun x => by
    rw [Quotient.eq]; exact Iff.rfl
  have hstab : ∀ x ∈ MulAction.orbit G x0,
      Fintype.card (MulAction.stabilizer G x) = Fintype.card G / Fintype.card (MulAction.orbit G x0) := by
    intro x hx
    have e := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
    have ho : MulAction.orbit G x = MulAction.orbit G x0 := MulAction.orbit_eq_iff.mpr hx
    have hpos : 0 < Fintype.card (MulAction.orbit G x0) := Fintype.card_pos_iff.mpr ⟨⟨x0, MulAction.mem_orbit_self x0⟩⟩
    rw [← e]
    simp only [ho]
    rw [Nat.mul_div_cancel_left _ hpos]
  have hcard : (univ.filter (fun x : X => (Quotient.mk _ x : MulAction.orbitRel.Quotient G X) = Quotient.mk _ x0)).card
      = Fintype.card (MulAction.orbit G x0) := by
    rw [← Set.toFinset_card]; congr 1; ext x; simp [hfib]
  by_cases hP : ∀ x : X, (Quotient.mk _ x : MulAction.orbitRel.Quotient G X) = Quotient.mk _ x0 →
      c.symm x ∈ MulAction.orbit G x
  · rw [if_pos hP, mul_one]
    rw [sum_congr rfl (g := fun _ => Fintype.card G / Fintype.card (MulAction.orbit G x0))]
    · rw [sum_const, hcard, smul_eq_mul]
      exact Nat.mul_div_cancel' ⟨_, (MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x0).symm⟩
    · intro x hx
      have hx' := (mem_filter.mp hx).2
      rw [if_pos (hP x hx'), hstab x ((hfib x).mp hx')]
  · rw [if_neg hP]
    push_neg at hP
    obtain ⟨x1, hx1, hn⟩ := hP
    refine sum_eq_zero fun x hx => ?_
    have hx' := (hfib x).mp (mem_filter.mp hx).2
    have hx1' := (hfib x1).mp hx1
    rw [if_neg]
    intro hxP
    apply hn
    have : x1 ∈ MulAction.orbit G x := by
      rw [← MulAction.orbit_eq_iff.mpr hx'] at hx1'; exact hx1'
    exact hinv x x1 this hxP

/-! ## Set partitions of `ZMod n` as equivalence relations -/

/-- A set partition of `α`, as its equivalence relation (decidable, `Bool`-valued). -/
def Part (α : Type*) := {r : α → α → Bool // (∀ x, r x x) ∧ (∀ x y, r x y = r y x) ∧
    (∀ x y z, r x y = true → r y z = true → r x z = true)}

instance {α : Type*} [Fintype α] [DecidableEq α] : Fintype (Part α) := by
  unfold Part; infer_instance

instance {α : Type*} [DecidableEq α] [Fintype α] : DecidableEq (Part α) := by
  unfold Part; infer_instance

/-- Image of a partition under a permutation of the points (blocks `B ↦ p '' B`). -/
def permute {α : Type*} (p : Equiv.Perm α) (π : Part α) : Part α :=
  ⟨fun x y => π.1 (p.symm x) (p.symm y), fun x => π.2.1 _, fun x y => π.2.2.1 _ _,
    fun x y z h1 h2 => π.2.2.2 _ _ _ h1 h2⟩

lemma permute_apply {α : Type*} (p : Equiv.Perm α) (π : Part α) (x y : α) :
    (permute p π).1 x y = π.1 (p.symm x) (p.symm y) := rfl

lemma permute_mul {α : Type*} (p q : Equiv.Perm α) (π : Part α) :
    permute p (permute q π) = permute (p * q) π := by
  apply Subtype.ext; funext x y; simp [permute_apply, Equiv.Perm.mul_def]

lemma permute_one {α : Type*} (π : Part α) : permute 1 π = π := by
  apply Subtype.ext; funext x y; rfl

/-- Conjugate permutations fix equally many partitions. -/
lemma card_fix_conj {α : Type*} [Fintype α] [DecidableEq α] (p q : Equiv.Perm α) :
    (univ.filter (fun π : Part α => permute (p * q * p⁻¹) π = π)).card =
      (univ.filter (fun π : Part α => permute q π = π)).card := by
  refine card_bij' (fun π _ => permute p⁻¹ π) (fun π _ => permute p π) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ ⊢
    conv_rhs => rw [← hπ]
    repeat rw [permute_mul]
    congr 1; group
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ ⊢
    conv_rhs => rw [← hπ]
    repeat rw [permute_mul]
    congr 1; group
  · intro π _; rw [permute_mul]; simp [permute_one]
  · intro π _; rw [permute_mul]; simp [permute_one]

variable (n : ℕ) [NeZero n]

/-- Rotation `x ↦ x + k` of `ZMod n` (Callan–Smiley's `R^k`, labels `1..n` read mod `n`). -/
def rot (k : ZMod n) : Equiv.Perm (ZMod n) := Equiv.addRight k

/-- Complement `i ↦ n + 1 - i`, i.e. `x ↦ 1 - x` in `ZMod n`. -/
def compl : Equiv.Perm (ZMod n) := ⟨fun x => 1 - x, fun x => 1 - x, fun x => by simp, fun x => by simp⟩

/-- Reflection `x ↦ a - x`. -/
def refl (a : ZMod n) : Equiv.Perm (ZMod n) := ⟨fun x => a - x, fun x => a - x, fun x => by simp, fun x => by simp⟩

instance : MulAction (Multiplicative (ZMod n)) (Part (ZMod n)) where
  smul k π := permute (rot n (Multiplicative.toAdd k)) π
  one_smul π := by
    show permute (rot n 0) π = π
    convert permute_one π; ext x; simp [rot]
  mul_smul a b π := by
    show permute (rot n (Multiplicative.toAdd a + Multiplicative.toAdd b)) π =
      permute (rot n (Multiplicative.toAdd a)) (permute (rot n (Multiplicative.toAdd b)) π)
    rw [permute_mul]; congr 1; ext x; simp [rot, Equiv.Perm.mul_def]; abel

lemma smul_def (k : Multiplicative (ZMod n)) (π : Part (ZMod n)) :
    k • π = permute (rot n (Multiplicative.toAdd k)) π := rfl

/-- Reflections in the same class mod 2 fix equally many partitions. -/
lemma card_fix_refl_shift (a t : ZMod n) :
    (univ.filter (fun π : Part (ZMod n) => permute (refl n (a + 2 * t)) π = π)).card =
      (univ.filter (fun π : Part (ZMod n) => permute (refl n a) π = π)).card := by
  have : refl n (a + 2 * t) = rot n t * refl n a * (rot n t)⁻¹ := by
    ext x; simp [refl, rot, Equiv.Perm.mul_def]; ring
  rw [this, card_fix_conj]

lemma compl_rot (k : ZMod n) : compl n * rot n k = refl n (1 - k) := by
  ext x; simp [compl, rot, refl, Equiv.Perm.mul_def]; ring

/-- The main counting identity, given that the two reflection classes fix equally many
partitions (automatic for odd `n`). -/
theorem main_of_refl (hrefl : ∀ a : ZMod n,
    (univ.filter (fun π : Part (ZMod n) => permute (refl n a) π = π)).card =
      (univ.filter (fun π : Part (ZMod n) => permute (refl n 1) π = π)).card) :
    (univ.filter (fun O : MulAction.orbitRel.Quotient (Multiplicative (ZMod n)) (Part (ZMod n)) =>
        ∀ π : Part (ZMod n), (Quotient.mk _ π : MulAction.orbitRel.Quotient _ _) = O →
          permute (compl n) π ∈ MulAction.orbit (Multiplicative (ZMod n)) π)).card =
      (univ.filter (fun π : Part (ZMod n) => permute (compl n) π = π)).card := by
  let c : Part (ZMod n) ≃ Part (ZMod n) :=
    ⟨permute (compl n), permute (compl n), fun π => by
      rw [permute_mul]; convert permute_one π; ext x; simp [compl, Equiv.Perm.mul_def],
     fun π => by rw [permute_mul]; convert permute_one π; ext x; simp [compl, Equiv.Perm.mul_def]⟩
  have hcs : ∀ π, c.symm π = permute (compl n) π := fun _ => rfl
  have hB := coset_burnside (G := Multiplicative (ZMod n)) c (fun g π => by
    refine ⟨Multiplicative.ofAdd (- Multiplicative.toAdd g), ?_⟩
    rw [hcs, hcs, smul_def, smul_def, permute_mul, permute_mul]
    congr 1; ext x; simp [compl, rot, Equiv.Perm.mul_def]; ring)
  simp only [hcs] at hB
  have hsum : ∑ g : Multiplicative (ZMod n), (univ.filter (fun π : Part (ZMod n) => c (g • π) = π)).card
      = ∑ _g : Multiplicative (ZMod n), (univ.filter (fun π : Part (ZMod n) => permute (compl n) π = π)).card := by
    refine sum_congr rfl fun g _ => ?_
    have e1 : (univ.filter (fun π : Part (ZMod n) => c (g • π) = π)) =
        univ.filter (fun π : Part (ZMod n) => permute (refl n (1 - Multiplicative.toAdd g)) π = π) := by
      ext π; simp only [mem_filter, mem_univ, true_and]
      show permute (compl n) (permute (rot n _) π) = π ↔ _
      rw [permute_mul, compl_rot]
    have e2 : (univ.filter (fun π : Part (ZMod n) => permute (compl n) π = π)) =
        univ.filter (fun π : Part (ZMod n) => permute (refl n 1) π = π) := by
      congr
    rw [e1, e2, hrefl]
  rw [hsum, sum_const, card_univ, smul_eq_mul] at hB
  have hn : 0 < Fintype.card (Multiplicative (ZMod n)) := Fintype.card_pos
  exact (Nat.eq_of_mul_eq_mul_left hn hB).symm

/-- **Odd `n`.** The Callan–Smiley equality holds for every odd `n`. -/
theorem main_odd (hodd : Odd n) :
    (univ.filter (fun O : MulAction.orbitRel.Quotient (Multiplicative (ZMod n)) (Part (ZMod n)) =>
        ∀ π : Part (ZMod n), (Quotient.mk _ π : MulAction.orbitRel.Quotient _ _) = O →
          permute (compl n) π ∈ MulAction.orbit (Multiplicative (ZMod n)) π)).card =
      (univ.filter (fun π : Part (ZMod n) => permute (compl n) π = π)).card := by
  apply main_of_refl
  intro a
  obtain ⟨m, hm⟩ := hodd
  -- 2 is a unit: 2 * (m+1) = 1 in ZMod n
  have h2 : (2 : ZMod n) * ((m : ZMod n) + 1) = 1 := by
    have : ((2 * m + 1 : ℕ) : ZMod n) = 0 := by rw [← hm]; exact ZMod.natCast_self n
    push_cast at this
    linear_combination this
  have := card_fix_refl_shift n 1 ((a - 1) * ((m : ZMod n) + 1))
  rw [show (1 : ZMod n) + 2 * ((a - 1) * ((m : ZMod n) + 1)) = a by linear_combination (a - 1) * h2] at this
  exact this

end SC
