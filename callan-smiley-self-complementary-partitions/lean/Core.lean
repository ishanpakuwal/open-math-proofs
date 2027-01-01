import SC

open Finset

namespace SC

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The partition is fixed by `ρ` (as a relation). -/
lemma permute_eq_self_iff (ρ : Equiv.Perm α) (π : Part α) :
    permute ρ π = π ↔ ∀ x y, π.1 (ρ x) (ρ y) = π.1 x y := by
  constructor
  · intro h x y
    have := congrArg (fun π' : Part α => π'.1 (ρ x) (ρ y)) h
    simpa [permute_apply] using this.symm
  · intro h
    apply Subtype.ext; funext x y
    rw [permute_apply, ← h (ρ.symm x) (ρ.symm y)]; simp

section core
variable (p q : α) (o : α → Bool)

/-- Side of `z` in the new pair of blocks. -/
def side (r : α → α → Bool) (z : α) : Bool :=
  if z = p then true else if z = q then false else (r z p == o z)

/-- The swap map on relations (used when `p` and `q` are in different blocks). -/
def sw (r : α → α → Bool) (x y : α) : Bool :=
  if (r x p || r x q) && (r y p || r y q) then (side p q o r x == side p q o r y)
  else if (r x p || r x q) || (r y p || r y q) then false else r x y


variable {p q o}

/-- Facts about an equivalence relation `r` with `p ≁ q`. -/
structure Good (r : α → α → Bool) : Prop where
  refl : ∀ x, r x x = true
  symm : ∀ x y, r x y = r y x
  trans : ∀ x y z, r x y = true → r y z = true → r x z = true
  npq : r p q = false

lemma Good.of_part (π : Part α) (h : π.1 p q = false) : Good (p := p) (q := q) π.1 :=
  ⟨π.2.1, π.2.2.1, π.2.2.2, h⟩

variable (hpq : p ≠ q)
include hpq

lemma side_p (r : α → α → Bool) : side p q o r p = true := by simp [side]
lemma side_q (r : α → α → Bool) : side p q o r q = false := by simp [side, hpq.symm]

lemma sw_good {r : α → α → Bool} (hr : Good (p := p) (q := q) r) :
    Good (p := p) (q := q) (sw p q o r) := by
  obtain ⟨hre, hsy, htr, hn⟩ := hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x; unfold sw; split_ifs <;> simp_all
  · intro x y; unfold sw; split_ifs <;> simp_all [Bool.beq_comm]
  · intro x y z h1 h2
    unfold sw at h1 h2 ⊢
    by_cases hx : (r x p || r x q) = true <;> by_cases hy : (r y p || r y q) = true <;>
      by_cases hz : (r z p || r z q) = true <;> simp_all <;> exact htr x y z h1 h2
  · have hpp : (r p p || r p q) = true := by simp [hre]
    have hqq : (r q p || r q q) = true := by simp [hre]
    simp only [sw, hpp, hqq, Bool.and_self, if_true, side_p hpq, side_q hpq]
    rfl


lemma pq_eq {r : α → α → Bool} (hr : Good (p := p) (q := q) r) (x y : α)
    (hx : (r x p || r x q) = true) (hy : (r y p || r y q) = true) :
    r x y = (r x p == r y p) := by
  obtain ⟨hre, hsy, htr, hn⟩ := hr
  cases hxp : r x p <;> cases hyp : r y p
  · rw [hxp, Bool.false_or] at hx; rw [hyp, Bool.false_or] at hy
    show r x y = true
    exact htr x q y hx (by rw [hsy]; exact hy)
  · show r x y = false
    cases h : r x y
    · rfl
    · have := htr x y p h hyp; rw [hxp] at this; exact this.symm
  · show r x y = false
    cases h : r x y
    · rfl
    · have := htr y x p (by rw [hsy]; exact h) hxp; rw [hyp] at this; exact this.symm
  · show r x y = true
    exact htr x p y hxp (by rw [hsy]; exact hyp)

lemma out_eq {r : α → α → Bool} (hr : Good (p := p) (q := q) r) (x y : α)
    (hx : (r x p || r x q) = true) (hy : (r y p || r y q) = false) : r x y = false := by
  obtain ⟨hre, hsy, htr, hn⟩ := hr
  rw [Bool.or_eq_false_iff] at hy
  cases h : r x y
  · rfl
  · cases hxp : r x p
    · rw [hxp, Bool.false_or] at hx
      have := htr y x q (by rw [hsy]; exact h) hx; rw [hy.2] at this; exact this.symm
    · have := htr y x p (by rw [hsy]; exact h) hxp; rw [hy.1] at this; exact this.symm

lemma sw_sw {r : α → α → Bool} (hr : Good (p := p) (q := q) r) : sw p q o (sw p q o r) = r := by
  have hg := sw_good (o := o) hpq hr
  obtain ⟨hre, hsy, htr, hn⟩ := hr
  have hin : ∀ z, (sw p q o r z p || sw p q o r z q) = (r z p || r z q) := by
    intro z
    by_cases hz : (r z p || r z q) = true
    · have hpp : (r p p || r p q) = true := by simp [hre]
      have hqq : (r q p || r q q) = true := by simp [hre]
      simp only [sw, hz, hpp, hqq, Bool.and_self, if_true, side_p hpq, side_q hpq]
      cases side p q o r z <;> simp
    · have hpp : (r p p || r p q) = true := by simp [hre]
      have hqq : (r q p || r q q) = true := by simp [hre]
      simp only [sw, hpp, hqq]
      simp at hz; simp [hz]
  have hside : ∀ z, (r z p || r z q) = true → side p q o (sw p q o r) z = r z p := by
    intro z hz
    unfold side
    by_cases h1 : z = p
    · subst h1; simp [hre]
    by_cases h2 : z = q
    · subst h2; simp [h1, hpq.symm, hsy, hn]
    have hpp : (r p p || r p q) = true := by simp [hre]
    simp only [h1, h2, if_false, sw, hz, hpp, Bool.and_self, if_true, side_p hpq]
    simp only [side, h1, h2, if_false]
    cases r z p <;> cases o z <;> simp
  funext x y
  have hr : Good (p := p) (q := q) r := ⟨hre, hsy, htr, hn⟩
  by_cases hx : (r x p || r x q) = true <;> by_cases hy : (r y p || r y q) = true
  · have hx' := (hin x).trans hx
    have hy' := (hin y).trans hy
    simp only [sw.eq_1 p q o (sw p q o r), hx', hy', Bool.and_self, if_true, hside x hx, hside y hy]
    exact (pq_eq hpq hr x y hx hy).symm
  · have hx' := (hin x).trans hx
    have hy' : (sw p q o r y p || sw p q o r y q) = false := by rw [hin]; simpa using hy
    simp only [sw.eq_1 p q o (sw p q o r), hx', hy', Bool.and_false, Bool.true_or, if_true, if_false]
    exact (out_eq hpq hr x y hx (by simpa using hy)).symm
  · have hy' := (hin y).trans hy
    have hx' : (sw p q o r x p || sw p q o r x q) = false := by rw [hin]; simpa using hx
    simp only [sw.eq_1 p q o (sw p q o r), hx', hy', Bool.false_and, Bool.or_true, if_true, if_false]
    rw [hsy]; exact (out_eq hpq hr y x hy (by simpa using hx)).symm
  · have hx' : (sw p q o r x p || sw p q o r x q) = false := by rw [hin]; simpa using hx
    have hy' : (sw p q o r y p || sw p q o r y q) = false := by rw [hin]; simpa using hy
    simp only [sw.eq_1 p q o (sw p q o r), hx', hy']
    simp only [sw, (by simpa using hx : (r x p || r x q) = false), (by simpa using hy : (r y p || r y q) = false)]
    simp


omit hpq in
lemma beq_not_right (a b : Bool) : (a == !b) = !(a == b) := by cases a <;> cases b <;> rfl

variable (σ : Equiv.Perm α) (hσ : ∀ z, σ (σ z) = z) (hσp : σ p = p) (hσq : σ q = q)
  (hfix : ∀ z, σ z = z → z = p ∨ z = q) (ho : ∀ z, z ≠ p → z ≠ q → o (σ z) = !o z)

include hσ hσp hσq in
lemma sigma_ne {z : α} (hzp : z ≠ p) (hzq : z ≠ q) : σ z ≠ p ∧ σ z ≠ q := by
  constructor
  · intro h; apply hzp; rw [← hσ z, h, hσp]
  · intro h; apply hzq; rw [← hσ z, h, hσq]

include hσ hσp hσq in
lemma swap_mul_apply (z : α) : (Equiv.swap p q * σ) z =
    if z = p then q else if z = q then p else σ z := by
  simp only [Equiv.Perm.mul_apply]
  by_cases h1 : z = p
  · subst h1; simp [hσp]
  by_cases h2 : z = q
  · subst h2; simp [hσq, h1]
  obtain ⟨n1, n2⟩ := sigma_ne (hpq := hpq) (σ := σ) (hσ := hσ) (hσp := hσp) (hσq := hσq) h1 h2
  simp [h1, h2, Equiv.swap_apply_of_ne_of_ne n1 n2]

include hσ hσp hσq ho in
/-- From `σ`-invariant to `σ'`-invariant. -/
lemma sw_inv_to' {r : α → α → Bool} (hr : Good (p := p) (q := q) r)
    (hinv : ∀ x y, r (σ x) (σ y) = r x y) :
    ∀ x y, sw p q o r ((Equiv.swap p q * σ) x) ((Equiv.swap p q * σ) y) = sw p q o r x y := by
  obtain ⟨hre, hsy, htr, hn⟩ := hr
  have hin : ∀ x, (r ((Equiv.swap p q * σ) x) p || r ((Equiv.swap p q * σ) x) q) = (r x p || r x q) := by
    intro x; rw [swap_mul_apply (hpq := hpq) (σ := σ) (hσ := hσ) (hσp := hσp) (hσq := hσq)]
    by_cases h1 : x = p
    · subst h1; simp [hre]
    by_cases h2 : x = q
    · subst h2; simp [h1, hre]
    simp only [h1, h2, if_false]
    rw [← hσp, hinv, hσp]; conv_lhs => rw [← hσq, hinv]
  have hsd : ∀ x, side p q o r ((Equiv.swap p q * σ) x) = !side p q o r x := by
    intro x; rw [swap_mul_apply (hpq := hpq) (σ := σ) (hσ := hσ) (hσp := hσp) (hσq := hσq)]
    by_cases h1 : x = p
    · subst h1; simp [side, hpq.symm]
    by_cases h2 : x = q
    · subst h2; simp [side, h1]
    obtain ⟨n1, n2⟩ := sigma_ne (hpq := hpq) (σ := σ) (hσ := hσ) (hσp := hσp) (hσq := hσq) h1 h2
    simp only [h1, h2, if_false, side, n1, n2]
    rw [ho x h1 h2, beq_not_right]
    conv_lhs => rw [← hσp, hinv]
  intro x y
  simp only [sw, hin, hsd]
  by_cases hx : (r x p || r x q) = true
  · by_cases hy : (r y p || r y q) = true
    · simp only [hx, hy, Bool.and_self, if_true]; cases side p q o r x <;> cases side p q o r y <;> rfl
    · simp [hx, hy]
  · by_cases hy : (r y p || r y q) = true
    · simp [hx, hy]
    · simp only [hx, hy]
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hx hy
      have hxp : x ≠ p := fun h => by subst h; simp [hre] at hx
      have hxq : x ≠ q := fun h => by subst h; simp [hre] at hx
      have hyp : y ≠ p := fun h => by subst h; simp [hre] at hy
      have hyq : y ≠ q := fun h => by subst h; simp [hre] at hy
      rw [swap_mul_apply (hpq := hpq) (σ := σ) (hσ := hσ) (hσp := hσp) (hσq := hσq), swap_mul_apply (hpq := hpq) (σ := σ) (hσ := hσ) (hσp := hσp) (hσq := hσq)]
      simp [hxp, hxq, hyp, hyq, hinv]


include hσ hσp hσq ho in
/-- From `σ'`-invariant to `σ`-invariant. -/
lemma sw_inv_from' {r : α → α → Bool} (hr : Good (p := p) (q := q) r)
    (hinv : ∀ x y, r ((Equiv.swap p q * σ) x) ((Equiv.swap p q * σ) y) = r x y) :
    ∀ x y, sw p q o r (σ x) (σ y) = sw p q o r x y := by
  have hr' := hr
  obtain ⟨hre, hsy, htr, hn⟩ := hr
  have hsm := swap_mul_apply (hpq := hpq) (σ := σ) (hσ := hσ) (hσp := hσp) (hσq := hσq)
  have hσ' : ∀ x, x ≠ p → x ≠ q → σ x = (Equiv.swap p q * σ) x := by
    intro x h1 h2; rw [hsm]; simp [h1, h2]
  have hp' : (Equiv.swap p q * σ) p = q := by rw [hsm]; simp
  have hq' : (Equiv.swap p q * σ) q = p := by rw [hsm]; simp [hpq.symm]
  have hin : ∀ x, (r (σ x) p || r (σ x) q) = (r x p || r x q) := by
    intro x
    by_cases h1 : x = p
    · subst h1; rw [hσp]
    by_cases h2 : x = q
    · subst h2; rw [hσq]
    rw [hσ' x h1 h2]
    have e1 : r ((Equiv.swap p q * σ) x) p = r x q := by have := hinv x q; rwa [hq'] at this
    have e2 : r ((Equiv.swap p q * σ) x) q = r x p := by have := hinv x p; rwa [hp'] at this
    rw [e1, e2]; exact Bool.or_comm _ _
  have hsd : ∀ x, (r x p || r x q) = true → side p q o r (σ x) = side p q o r x := by
    intro x hx
    by_cases h1 : x = p
    · subst h1; rw [hσp]
    by_cases h2 : x = q
    · subst h2; rw [hσq]
    obtain ⟨n1, n2⟩ := sigma_ne (hpq := hpq) (σ := σ) (hσ := hσ) (hσp := hσp) (hσq := hσq) h1 h2
    simp only [side, h1, h2, n1, n2, if_false]
    rw [ho x h1 h2, beq_not_right]
    have e : r (σ x) p = r x q := by rw [hσ' x h1 h2]; have := hinv x q; rwa [hq'] at this
    rw [e]
    have hxq : r x q = !r x p := by
      cases hxp : r x p
      · rw [hxp, Bool.false_or] at hx; rw [hx]; rfl
      · cases hxq : r x q
        · rfl
        · have := htr p x q (by rw [hsy]; exact hxp) hxq; rw [hn] at this; exact absurd this (by simp)
    rw [hxq]; cases r x p <;> cases o x <;> rfl
  intro x y
  by_cases hx : (r x p || r x q) = true
  · by_cases hy : (r y p || r y q) = true
    · simp only [sw, hin, hx, hy, Bool.and_self, if_true, hsd x hx, hsd y hy]
    · simp [sw, hin, hx, hy]
  · by_cases hy : (r y p || r y q) = true
    · simp [sw, hin, hx, hy]
    · simp only [sw, hin, hx, hy]
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hx hy
      have hxp : x ≠ p := fun h => by subst h; simp [hre] at hx
      have hxq : x ≠ q := fun h => by subst h; simp [hre] at hx
      have hyp : y ≠ p := fun h => by subst h; simp [hre] at hy
      have hyq : y ≠ q := fun h => by subst h; simp [hre] at hy
      rw [hσ' x hxp hxq, hσ' y hyp hyq, hinv]
      simp


omit hpq in
lemma swap_rel {r : α → α → Bool} (hsy : ∀ x y, r x y = r y x)
    (htr : ∀ x y z, r x y = true → r y z = true → r x z = true) (hpq' : r p q = true) (a b : α) :
    r (Equiv.swap p q a) b = r a b := by
  have hqp : r q p = true := by rw [hsy]; exact hpq'
  have key : ∀ b, r q b = r p b := by
    intro b
    cases h1 : r p b <;> cases h2 : r q b <;> try rfl
    · have := htr p q b hpq' h2; rw [h1] at this; exact absurd this (by simp)
    · have := htr q p b hqp h1; rw [h2] at this; exact absurd this (by simp)
  by_cases ha : a = p
  · subst ha; rw [Equiv.swap_apply_left, key]
  by_cases hb : a = q
  · subst hb; rw [Equiv.swap_apply_right, key]
  · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

/-- The map `Θ` on partitions. -/
def theta (π : Part α) : Part α :=
  if h : π.1 p q = true then π else
    ⟨sw p q o π.1, (sw_good (o := o) hpq (Good.of_part π (by simpa using h))).refl,
      (sw_good (o := o) hpq (Good.of_part π (by simpa using h))).symm,
      (sw_good (o := o) hpq (Good.of_part π (by simpa using h))).trans⟩

lemma theta_pos {π : Part α} (h : π.1 p q = true) : theta (p := p) (q := q) (o := o) (hpq := hpq) π = π := by
  unfold theta; exact dif_pos h

lemma theta_neg {π : Part α} (h : ¬ π.1 p q = true) : (theta (p := p) (q := q) (o := o) (hpq := hpq) π).1 = sw p q o π.1 := by
  unfold theta; exact congrArg Subtype.val (dif_neg h)

lemma theta_pq (π : Part α) : (theta (p := p) (q := q) (o := o) (hpq := hpq) π).1 p q = π.1 p q := by
  by_cases h : π.1 p q = true
  · rw [theta_pos hpq h]
  · rw [theta_neg hpq h, (sw_good (o := o) hpq (Good.of_part π (by simpa using h))).npq]
    simpa using h

lemma theta_theta (π : Part α) : theta (p := p) (q := q) (o := o) (hpq := hpq) (theta (p := p) (q := q) (o := o) (hpq := hpq) π) = π := by
  by_cases h : π.1 p q = true
  · rw [theta_pos hpq h, theta_pos hpq h]
  · have h' : ¬ (theta (p := p) (q := q) (o := o) (hpq := hpq) π).1 p q = true := by rw [theta_pq]; exact h
    apply Subtype.ext
    rw [theta_neg hpq h', theta_neg hpq h]
    exact sw_sw hpq (Good.of_part π (by simpa using h))

include hσ hσp hσq ho in
/-- **Core lemma** (`N(t,0) = N(t-1,2)` in general form). -/
theorem card_fix_swap :
    (univ.filter (fun π : Part α => permute σ π = π)).card =
      (univ.filter (fun π : Part α => permute (Equiv.swap p q * σ) π = π)).card := by
  refine card_bij' (fun π _ => theta (p := p) (q := q) (o := o) (hpq := hpq) π) (fun π _ => theta (p := p) (q := q) (o := o) (hpq := hpq) π) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and, permute_eq_self_iff] at hπ ⊢
    by_cases h : π.1 p q = true
    · rw [theta_pos hpq h]
      intro x y
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, swap_rel π.2.2.1 π.2.2.2 h,
        π.2.2.1, swap_rel π.2.2.1 π.2.2.2 h, π.2.2.1, hπ]
    · rw [theta_neg hpq h]
      exact sw_inv_to' (hpq := hpq) (σ := σ) (hσ := hσ) (hσp := hσp) (hσq := hσq) (ho := ho)
        (Good.of_part π (by simpa using h)) hπ
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and, permute_eq_self_iff] at hπ ⊢
    by_cases h : π.1 p q = true
    · rw [theta_pos hpq h]
      intro x y
      have := hπ x y
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, swap_rel π.2.2.1 π.2.2.2 h,
        π.2.2.1, swap_rel π.2.2.1 π.2.2.2 h, π.2.2.1] at this
      exact this
    · rw [theta_neg hpq h]
      exact sw_inv_from' (hpq := hpq) (σ := σ) (hσ := hσ) (hσp := hσp) (hσq := hσq) (ho := ho)
        (Good.of_part π (by simpa using h)) hπ
  · intro π _; exact theta_theta hpq π
  · intro π _; exact theta_theta hpq π

end core
end SC
