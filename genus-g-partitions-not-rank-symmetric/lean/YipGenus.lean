import Mathlib

open Finset Equiv
open Fin.CommRing

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Yip

variable {n : ℕ} [NeZero n]

/-- Number of steps going up cyclically from `v + 1` to `u` (0 if `u = v + 1`, `n - 1` if `u = v`). -/
def dist (v u : Fin n) : ℕ := (u - (v + 1)).val

lemma vadd1 (x : Fin n) : (x + 1).val = if x.val + 1 < n then x.val + 1 else 0 := by
  rw [Fin.val_add, Fin.val_one']
  rcases Nat.lt_or_ge 1 n with h | h
  · rw [Nat.mod_eq_of_lt h]
    split_ifs with h2
    · exact Nat.mod_eq_of_lt h2
    · have : x.val + 1 = n := by omega
      rw [this, Nat.mod_self]
  · have hn : n = 1 := by have := NeZero.ne n; omega
    subst hn; simp

lemma vsub (a b : Fin n) : (a - b).val = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
  split_ifs with h
  · exact Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr h)
  · exact Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))

lemma dist_val (v u : Fin n) :
    dist v u = if v.val < u.val then u.val - v.val - 1 else n + u.val - v.val - 1 := by
  unfold dist
  rw [vsub, vadd1]
  have := u.isLt; have := v.isLt
  split_ifs <;> omega

lemma dist_lt (v u : Fin n) : dist v u < n := (u - (v+1)).isLt

lemma dist_inj {v u u' : Fin n} (h : dist v u = dist v u') : u = u' := by
  rw [dist_val, dist_val] at h
  have := u.isLt; have := v.isLt; have := u'.isLt
  ext; split_ifs at h <;> omega

lemma dist_inj' {v v' u : Fin n} (h : dist v u = dist v' u) : v = v' := by
  rw [dist_val, dist_val] at h
  have := u.isLt; have := v.isLt; have := v'.isLt
  ext; split_ifs at h <;> omega

lemma dist_self (v : Fin n) : dist v v = n - 1 := by
  rw [dist_val]; simp

lemma dist_succ (v : Fin n) : dist v (v + 1) = 0 := by simp [dist]

/-- next element of `B` strictly after `x` going around (the cyclic successor in `B`). -/
noncomputable def nxt (B : Finset (Fin n)) (x : Fin n) : Fin n :=
  if h : B.Nonempty then (B.exists_min_image (dist x) h).choose else x

/-- last element of `B` strictly before `z` going around. -/
noncomputable def prv (B : Finset (Fin n)) (z : Fin n) : Fin n :=
  if h : B.Nonempty then (B.exists_min_image (fun b => dist b z) h).choose else z

lemma nxt_spec {B : Finset (Fin n)} (h : B.Nonempty) (x : Fin n) :
    nxt B x ∈ B ∧ ∀ b ∈ B, dist x (nxt B x) ≤ dist x b := by
  unfold nxt; rw [dif_pos h]; exact (B.exists_min_image (dist x) h).choose_spec

lemma prv_spec {B : Finset (Fin n)} (h : B.Nonempty) (z : Fin n) :
    prv B z ∈ B ∧ ∀ b ∈ B, dist (prv B z) z ≤ dist b z := by
  unfold prv; rw [dif_pos h]; exact (B.exists_min_image (fun b => dist b z) h).choose_spec

lemma nxt_eq {B : Finset (Fin n)} {x b : Fin n} (hb : b ∈ B) (hmin : ∀ b' ∈ B, dist x b ≤ dist x b') :
    nxt B x = b := by
  obtain ⟨h1, h2⟩ := nxt_spec ⟨b, hb⟩ x
  exact dist_inj (le_antisymm (h2 b hb) (hmin _ h1))

lemma prv_eq {B : Finset (Fin n)} {z b : Fin n} (hb : b ∈ B) (hmin : ∀ b' ∈ B, dist b z ≤ dist b' z) :
    prv B z = b := by
  obtain ⟨h1, h2⟩ := prv_spec ⟨b, hb⟩ z
  exact dist_inj' (le_antisymm (h2 b hb) (hmin _ h1))

lemma nxt_prv {B : Finset (Fin n)} {z : Fin n} (hz : z ∈ B) : nxt B (prv B z) = z := by
  obtain ⟨h1, h2⟩ := prv_spec ⟨z, hz⟩ z
  apply nxt_eq hz
  intro b hb
  have hb2 := h2 b hb
  have := (prv B z).isLt; have := b.isLt; have := z.isLt
  rw [dist_val, dist_val] at *
  split_ifs at * <;> omega

lemma prv_nxt {B : Finset (Fin n)} {x : Fin n} (hx : x ∈ B) : prv B (nxt B x) = x := by
  obtain ⟨h1, h2⟩ := nxt_spec ⟨x, hx⟩ x
  apply prv_eq hx
  intro b hb
  have hb2 := h2 b hb
  have := (nxt B x).isLt; have := b.isLt; have := x.isLt
  rw [dist_val, dist_val] at *
  split_ifs at * <;> omega

/-! ### The permutations of a partition -/

variable (P : Finpartition (univ : Finset (Fin n)))

lemma mem_part (x : Fin n) : x ∈ P.part x := P.mem_part (mem_univ x)

lemma part_nonempty' (x : Fin n) : (P.part x).Nonempty := ⟨x, mem_part P x⟩

lemma part_eq_iff {x y : Fin n} : P.part y = P.part x ↔ y ∈ P.part x := by
  constructor
  · intro h; rw [← h]; exact mem_part P y
  · intro h; exact P.part_eq_of_mem (P.part_mem.2 (mem_univ x)) h

/-- `α_π`: each element goes to the next element of its block (blocks as increasing cycles). -/
noncomputable def blk (x : Fin n) : Fin n := nxt (P.part x) x

lemma blk_mem (x : Fin n) : blk P x ∈ P.part x := (nxt_spec (part_nonempty' P x) x).1

lemma part_blk (x : Fin n) : P.part (blk P x) = P.part x := (part_eq_iff P).2 (blk_mem P x)

lemma blk_inj : Function.Injective (blk P) := by
  intro x y h
  have hxy : P.part x = P.part y := by rw [← part_blk P x, ← part_blk P y, h]
  have h1 : prv (P.part x) (blk P x) = x := prv_nxt (mem_part P x)
  have h2 : prv (P.part y) (blk P y) = y := prv_nxt (mem_part P y)
  rw [← h1, ← h2, h, hxy]

noncomputable def piP : Perm (Fin n) :=
  Equiv.ofBijective (blk P) (Finite.injective_iff_bijective.mp (blk_inj P))

/-- `ζ = (1 2 ⋯ n)`. -/
def zeta : Perm (Fin n) := Equiv.addRight 1

/-- `α_π⁻¹ ζ`. -/
noncomputable def sigmaP : Perm (Fin n) := (piP P)⁻¹ * zeta

/-- number of cycles, fixed points included. -/
def cyc (f : Perm (Fin n)) : ℕ := Multiset.card f.partition.parts

/-- Euler–Poincaré: `2g = n + 1 - bk(π) - cyc(α_π⁻¹ ζ)`. -/
def IsGenus (g : ℕ) : Prop := 2 * g + #P.parts + cyc (sigmaP P) = n + 1

lemma sigma_apply (y : Fin n) : sigmaP P y = prv (P.part (y + 1)) (y + 1) := by
  have hz : (y + 1) ∈ P.part (y + 1) := mem_part P _
  have hp := (prv_spec (part_nonempty' P (y+1)) (y+1)).1
  have h : piP P (prv (P.part (y + 1)) (y + 1)) = y + 1 := by
    show blk P _ = _
    unfold blk
    rw [(part_eq_iff P).2 hp]
    exact nxt_prv hz
  show (piP P).symm (y + 1) = _
  rw [Equiv.symm_apply_eq]; exact h.symm

lemma cyc_eq (f : Perm (Fin n)) : cyc f = Multiset.card f.cycleType + (n - #f.support) := by
  simp [cyc, Equiv.Perm.parts_partition, Fintype.card_fin]

lemma cyc_of_isCycle {f : Perm (Fin n)} (hf : f.IsCycle) : cyc f = 1 + (n - #f.support) := by
  rw [cyc_eq, hf.cycleType]; simp

lemma cyc_one : cyc (1 : Perm (Fin n)) = n := by
  rw [cyc_eq]; simp


/-! ### Two ways to recognise a single cycle -/

lemma vne {a b : Fin n} (h : a ≠ b) : a.val ≠ b.val := fun h' => h (Fin.ext h')

lemma nsmul_one_val (k : ℕ) : (k • (1 : Fin n)).val = k % n := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Fin.val_add, ih, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod]

lemma iter_time {f : Perm (Fin n)} {ψ : Fin n → Fin n} (h : ∀ y, ψ (f y) = ψ y + 1)
    (y : Fin n) (k : ℕ) : ψ ((f ^ k) y) = ψ y + k • (1 : Fin n) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, h, ih, succ_nsmul, add_assoc]

lemma cycle_of_time (hn : 2 ≤ n) {f : Perm (Fin n)} (ψ : Fin n → Fin n)
    (h : ∀ y, ψ (f y) = ψ y + 1) : f.IsCycle ∧ f.support = univ := by
  have hne : ∀ y, f y ≠ y := by
    intro y hy
    have h0 := h y; rw [hy] at h0
    have h1 : (1 : Fin n) = 0 := by
      have := congrArg (· - ψ y) h0; simpa using this.symm
    have := congrArg Fin.val h1
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this; simp at this
  have hsupp : f.support = univ := by ext y; simp [hne y]
  refine ⟨⟨0, hne 0, fun z _ => ?_⟩, hsupp⟩
  have hinj : Set.InjOn (fun k => (f ^ k) (0 : Fin n)) (Set.Iio n) := by
    intro i hi j hj hij
    have h3 := congrArg ψ hij; simp only [iter_time h] at h3
    have h2 := congrArg Fin.val (add_left_cancel h3)
    rw [nsmul_one_val, nsmul_one_val, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2; exact h2
  have hcard : ((range n).image (fun k => (f ^ k) (0 : Fin n))).card = n := by
    rw [card_image_of_injOn]
    · simp
    · intro i hi j hj hij; exact hinj (by simpa using hi) (by simpa using hj) hij
  have huniv : (range n).image (fun k => (f ^ k) (0 : Fin n)) = univ := by
    apply eq_univ_of_card; simp [hcard]
  have hz : z ∈ (range n).image (fun k => (f ^ k) (0 : Fin n)) := by rw [huniv]; exact mem_univ z
  obtain ⟨k, -, hk⟩ := mem_image.mp hz
  exact ⟨k, by simpa [zpow_natCast] using hk⟩

lemma cycle_of_prv {f : Perm (Fin n)} {R : Finset (Fin n)} (hR : 2 ≤ #R)
    (hout : ∀ y ∉ R, f y = y) (hin : ∀ r ∈ R, f r = prv R r) : f.IsCycle ∧ f.support = R := by
  have hRne : R.Nonempty := card_pos.mp (by omega)
  have hmove : ∀ r ∈ R, prv R r ≠ r := by
    intro r hr heq
    obtain ⟨b, hb, hbr⟩ := exists_mem_ne (by omega : 1 < #R) r
    have h1 := (prv_spec hRne r).2 b hb
    rw [heq, dist_self] at h1
    have h2 : dist b r < n - 1 := by
      rw [dist_val]; have := b.isLt; have := r.isLt; have := vne hbr; split_ifs <;> omega
    omega
  have hsupp : f.support = R := by
    ext y; rw [Perm.mem_support]; constructor
    · intro h; by_contra hy; exact h (hout y hy)
    · intro hy; rw [hin y hy]; exact hmove y hy
  refine ⟨?_, hsupp⟩
  obtain ⟨r0, hr0⟩ := hRne
  refine ⟨r0, by rw [hin r0 hr0]; exact hmove r0 hr0, fun z hz => ?_⟩
  have hzR : z ∈ R := by rw [← hsupp]; exact Perm.mem_support.mpr hz
  suffices H : ∀ m, ∀ r ∈ R, dist r r0 = m → f.SameCycle r0 r from H _ z hzR rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r hr hm
    by_cases hrr : r = r0
    · subst hrr; exact Perm.SameCycle.refl _ _
    have hsR : nxt R r ∈ R := (nxt_spec ⟨r, hr⟩ r).1
    have hfs : f (nxt R r) = r := by rw [hin _ hsR]; exact prv_nxt hr
    have hsmin := (nxt_spec ⟨r, hr⟩ r).2 r0 hr0
    by_cases hs0 : nxt R r = r0
    · rw [← hfs, hs0]; exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)
    · have hsr : nxt R r ≠ r := by
        intro h; rw [h, dist_self] at hsmin
        have := dist_lt r r0
        exact hrr (dist_inj (v := r) (by rw [dist_self]; omega)).symm
      have hlt : dist (nxt R r) r0 < m := by
        rw [← hm]; rw [dist_val, dist_val] at *
        have := vne hs0; have := vne hsr; have := vne hrr
        have := r.isLt; have := r0.isLt; have := (nxt R r).isLt
        split_ifs at * <;> omega
      have := ih _ hlt _ hsR rfl
      rw [← hfs]; exact Perm.sameCycle_apply_right.mpr this


/-! ### Two-block partitions (the top rank) -/

lemma vsub1 (hn : 2 ≤ n) (w : Fin n) : (w - 1).val = if 1 ≤ w.val then w.val - 1 else n - 1 := by
  rw [vsub, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  split_ifs <;> omega

lemma parts_eq_image (P : Finpartition (univ : Finset (Fin n))) : P.parts = univ.image P.part := by
  ext t; constructor
  · intro ht; obtain ⟨a, -, ha⟩ := P.part_surjOn ht; exact mem_image.mpr ⟨a, mem_univ _, ha⟩
  · intro ht; obtain ⟨a, -, rfl⟩ := mem_image.mp ht; exact P.part_mem.2 (mem_univ a)

lemma two_parts (P : Finpartition (univ : Finset (Fin n))) (h : #P.parts = 2) (x y z : Fin n) :
    P.part x = P.part y ∨ P.part y = P.part z ∨ P.part x = P.part z := by
  obtain ⟨a, b, hab, hP⟩ := card_eq_two.mp h
  have hx := P.part_mem.2 (mem_univ x); have hy := P.part_mem.2 (mem_univ y)
  have hz := P.part_mem.2 (mem_univ z)
  rw [hP] at hx hy hz; simp only [mem_insert, mem_singleton] at hx hy hz
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    rw [hx, hy, hz] <;> simp

/-- positions `i` with `i` and `i + 1` in different blocks. -/
noncomputable def runEnds (P : Finpartition (univ : Finset (Fin n))) : Finset (Fin n) :=
  univ.filter (fun i => P.part (i + 1) ≠ P.part i)

lemma mem_runEnds (P : Finpartition (univ : Finset (Fin n))) (x : Fin n) :
    x ∈ runEnds P ↔ P.part (x + 1) ≠ P.part x := by simp [runEnds]

lemma sigma_fix (P : Finpartition (univ : Finset (Fin n))) {i : Fin n}
    (hi : P.part (i + 1) = P.part i) : sigmaP P i = i := by
  rw [sigma_apply]; apply prv_eq
  · exact (part_eq_iff P).1 hi.symm
  · intro b _; rw [dist_succ]; exact Nat.zero_le _

lemma sigma_run (hn : 2 ≤ n) (P : Finpartition (univ : Finset (Fin n))) (h2 : #P.parts = 2)
    {r : Fin n} (hr : r ∈ runEnds P) :
    sigmaP P r = prv (runEnds P) r ∧ prv (runEnds P) r ≠ r := by
  have hRne : (runEnds P).Nonempty := ⟨r, hr⟩
  obtain ⟨hqR, hqmin⟩ := prv_spec hRne r
  set q := prv (runEnds P) r
  have hconst : ∀ k, ∀ w, dist q w = k → k ≤ dist q r → P.part w = P.part (q + 1) := by
    intro k; induction k with
    | zero =>
      intro w hw _
      have : w = q + 1 := dist_inj (hw.trans (dist_succ q).symm)
      rw [this]
    | succ k ih =>
      intro w hw hk
      have hw' : dist q (w - 1) = k := by
        rw [dist_val, vsub1 hn] at *
        have := w.isLt; have := q.isLt
        split_ifs at * <;> omega
      have hnot : w - 1 ∉ runEnds P := by
        intro hmem
        have h1 := hqmin _ hmem
        have h2 : dist (w - 1) r < dist q r := by
          rw [dist_val, dist_val, vsub1 hn] at *
          have := w.isLt; have := q.isLt; have := r.isLt
          split_ifs at * <;> omega
        omega
      rw [mem_runEnds, not_not, sub_add_cancel] at hnot
      rw [hnot]; exact ih _ hw' (by omega)
  have hr_part : P.part r = P.part (q + 1) := hconst _ r rfl le_rfl
  have hrR := (mem_runEnds P r).1 hr
  have hqR' := (mem_runEnds P q).1 hqR
  have hqr : q ≠ r := by
    intro h; rw [h] at hr_part; exact hrR hr_part.symm
  refine ⟨?_, hqr⟩
  have hq_blk : P.part q = P.part (r + 1) := by
    rcases two_parts P h2 q (q + 1) (r + 1) with h | h | h
    · exact absurd h.symm hqR'
    · exact absurd (h.symm.trans hr_part.symm) hrR
    · exact h
  rw [sigma_apply]; apply prv_eq
  · exact (part_eq_iff P).1 hq_blk
  · intro b hb
    have hb' : P.part b = P.part (r + 1) := (part_eq_iff P).2 hb
    by_contra hlt; push Not at hlt
    have hdb : dist q b ≤ dist q r := by
      have := vne hqr
      simp only [dist_val, vadd1] at hlt ⊢
      have := b.isLt; have := q.isLt; have := r.isLt
      split_ifs at * <;> omega
    have h3 := hconst _ b rfl hdb
    exact hrR (hb'.symm.trans (h3.trans hr_part.symm))

lemma top_runs (hn : 2 ≤ n) (P : Finpartition (univ : Finset (Fin n))) (h2 : #P.parts = 2)
    {g : ℕ} (hg : IsGenus P g) : #(runEnds P) = 2 * g + 2 := by
  by_cases hR : (runEnds P).Nonempty
  · obtain ⟨r, hr⟩ := hR
    have h2R : 2 ≤ #(runEnds P) := by
      have hq := (sigma_run hn P h2 hr).2
      have : 1 < #(runEnds P) :=
        one_lt_card.mpr ⟨_, (prv_spec ⟨r, hr⟩ r).1, r, hr, hq⟩
      omega
    obtain ⟨hc, hs⟩ := cycle_of_prv h2R
      (fun y hy => sigma_fix P (by simpa [runEnds] using hy))
      (fun r hr => (sigma_run hn P h2 hr).1)
    have hcy := cyc_of_isCycle hc; rw [hs] at hcy
    unfold IsGenus at hg; rw [h2, hcy] at hg
    have := card_le_univ (runEnds P); simp only [Fintype.card_fin] at this
    omega
  · have hσ : sigmaP P = 1 := by
      ext i
      have hi : i ∉ runEnds P := fun h => hR ⟨i, h⟩
      rw [sigma_fix P (by simpa [runEnds] using hi)]; rfl
    unfold IsGenus at hg; rw [h2, hσ, cyc_one] at hg; omega

lemma two_step (P : Finpartition (univ : Finset (Fin n))) (h2 : #P.parts = 2) (w : Fin n) :
    (P.part (w + 1) = P.part 0 ↔ (P.part w = P.part 0 ↔ w ∉ runEnds P)) := by
  rw [mem_runEnds, not_not]
  by_cases hw : P.part (w + 1) = P.part w
  · rw [hw]; simp
  · simp only [hw, iff_false]
    rcases two_parts P h2 (w + 1) w 0 with h | h | h
    · exact absurd h hw
    · constructor
      · intro h'; exact absurd (h'.trans h.symm) hw
      · intro h'; exact absurd h h'
    · constructor
      · intro _ h'; exact hw (h.trans h'.symm)
      · intro _; exact h

lemma two_same (P : Finpartition (univ : Finset (Fin n))) (h2 : #P.parts = 2) (y z : Fin n) :
    P.part z = P.part y ↔ (P.part z = P.part 0 ↔ P.part y = P.part 0) := by
  constructor
  · intro h; rw [h]
  · intro h
    by_cases hz : P.part z = P.part 0
    · rw [hz, h.1 hz]
    · rcases two_parts P h2 z y 0 with h' | h' | h'
      · exact h'
      · exact absurd (h.2 h') hz
      · exact absurd h' hz

lemma top_inj (hn : 2 ≤ n) {P Q : Finpartition (univ : Finset (Fin n))} (hP : #P.parts = 2)
    (hQ : #Q.parts = 2) (h : runEnds P = runEnds Q) : P = Q := by
  have key : ∀ k, ∀ w : Fin n, w.val = k → (P.part w = P.part 0 ↔ Q.part w = Q.part 0) := by
    intro k; induction k with
    | zero => intro w hw; have : w = 0 := Fin.ext hw; subst this; simp
    | succ k ih =>
      intro w hw
      have h1 : (w - 1).val = k := by rw [vsub1 hn]; split_ifs <;> omega
      have := ih _ h1
      rw [← sub_add_cancel w 1, two_step P hP, two_step Q hQ, h, this]
  have hpart : ∀ y, P.part y = Q.part y := by
    intro y; ext z
    rw [← part_eq_iff, ← part_eq_iff, two_same P hP, two_same Q hQ, key _ z rfl, key _ y rfl]
  apply Finpartition.ext
  rw [parts_eq_image P, parts_eq_image Q, show P.part = Q.part from funext hpart]


/-! ### Partitions given by a key function -/

section Key
variable {β : Type*} [DecidableEq β]

/-- the partition of `Fin n` into the fibres of `κ`. -/
noncomputable def ofKey (κ : Fin n → β) : Finpartition (univ : Finset (Fin n)) :=
  @Finpartition.ofSetoid _ _ _ (Setoid.ker κ) (fun a b => decidable_of_iff (κ a = κ b) Iff.rfl)

lemma mem_ofKey (κ : Fin n → β) {x y : Fin n} : y ∈ (ofKey κ).part x ↔ κ x = κ y := by
  unfold ofKey; rw [Finpartition.mem_part_ofSetoid_iff_rel]; rfl

lemma card_image_eq_of_iff {α γ : Type*} [DecidableEq γ] (s : Finset α) (F : α → β) (G : α → γ)
    (h : ∀ a b, F a = F b ↔ G a = G b) : #(s.image F) = #(s.image G) := by
  have e1 : s.image F = (s.image fun a => (F a, G a)).image Prod.fst := by rw [image_image]; rfl
  have e2 : s.image G = (s.image fun a => (F a, G a)).image Prod.snd := by rw [image_image]; rfl
  have i1 : Set.InjOn Prod.fst (↑(s.image fun a => (F a, G a)) : Set (β × γ)) := by
    intro x hx y hy hxy
    obtain ⟨a, -, rfl⟩ := mem_image.mp hx; obtain ⟨b, -, rfl⟩ := mem_image.mp hy
    simp only at hxy; simp [hxy, (h a b).1 hxy]
  have i2 : Set.InjOn Prod.snd (↑(s.image fun a => (F a, G a)) : Set (β × γ)) := by
    intro x hx y hy hxy
    obtain ⟨a, -, rfl⟩ := mem_image.mp hx; obtain ⟨b, -, rfl⟩ := mem_image.mp hy
    simp only at hxy; simp [hxy, (h a b).2 hxy]
  rw [e1, e2, card_image_of_injOn i1, card_image_of_injOn i2]

lemma card_ofKey (κ : Fin n → β) : #(ofKey κ).parts = #(univ.image κ) := by
  rw [parts_eq_image]; apply card_image_eq_of_iff
  intro a b; rw [part_eq_iff, mem_ofKey]; exact eq_comm

end Key

/-! ### The family: two alternating blocks on a set `S`, singletons elsewhere -/

section Fam
variable {m : ℕ} [NeZero m]

noncomputable def idx (e : Fin m ↪o Fin n) (y : Fin n) : ℕ := #(univ.filter (fun j : Fin m => e j ≤ y))

lemma idx_e (e : Fin m ↪o Fin n) (k : Fin m) : idx e (e k) = k.val + 1 := by
  unfold idx
  have : univ.filter (fun j : Fin m => e j ≤ e k) = Iic k := by ext j; simp
  rw [this, Fin.card_Iic]

lemma idx_pred (e : Fin m ↪o Fin n) (k : Fin m) (y : Fin n) (hy : y.val + 1 = (e k).val) :
    idx e y = k.val := by
  unfold idx
  have : univ.filter (fun j : Fin m => e j ≤ y) = Iio k := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_Iio]
    rw [← e.lt_iff_lt, Fin.le_def, Fin.lt_def]; omega
  rw [this, Fin.card_Iio]

lemma idx_last (e : Fin m ↪o Fin n) (y : Fin n) (hy : y.val + 1 = n) : idx e y = m := by
  unfold idx
  have : univ.filter (fun j : Fin m => e j ≤ y) = univ := by
    ext j; simp only [mem_filter, mem_univ, true_and, iff_true, Fin.le_def]
    have := (e j).isLt; omega
  rw [this, card_univ, Fintype.card_fin]

lemma idx_succ (e : Fin m ↪o Fin n) (y : Fin n) (hy : y.val + 1 < n) (hS : ∀ j, e j ≠ y + 1) :
    idx e (y + 1) = idx e y := by
  unfold idx; congr 1; ext j; simp only [mem_filter, mem_univ, true_and]
  have h1 := vne (hS j); rw [vadd1, if_pos hy] at h1
  rw [Fin.le_def, Fin.le_def, vadd1, if_pos hy]; omega

lemma idx_zero (e : Fin m ↪o Fin n) (h0 : ∀ j, e j ≠ 0) : idx e 0 = 0 := by
  unfold idx; rw [card_eq_zero, filter_eq_empty_iff]
  intro j _ hj; exact h0 j (le_antisymm hj (Fin.zero_le _))

/-- index of the interval `[s_j, s_{j+1})` containing `y`. -/
noncomputable def J (e : Fin m ↪o Fin n) (y : Fin n) : Fin m :=
  ⟨(idx e y + m - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩

lemma J_e (e : Fin m ↪o Fin n) (k : Fin m) : J e (e k) = k := by
  ext; simp only [J, idx_e]
  rw [show k.val + 1 + m - 1 = k.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

lemma J_pred (hm : 2 ≤ m) (e : Fin m ↪o Fin n) (k : Fin m) (y : Fin n) (hy : y + 1 = e k) :
    J e y = k - 1 := by
  have hk := congrArg Fin.val hy; rw [vadd1] at hk
  ext; simp only [J]; rw [vsub1 hm]
  split_ifs at hk with h
  · rw [idx_pred e k y hk]
    split_ifs with h2
    · rw [show k.val + m - 1 = (k.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [show k.val = 0 by omega, Nat.mod_eq_of_lt (by omega)]; simp
  · rw [idx_last e y (by omega)]
    have hk0 : k = 0 := by
      have h3 : e 0 ≤ e k := e.monotone (Fin.zero_le k)
      have h4 : e k = e 0 := le_antisymm (by rw [Fin.le_def]; omega) h3
      exact (e.injective h4)
    subst hk0; simp
    rw [show m + m - 1 = (m - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

def cF (e : Fin m ↪o Fin n) (j : Fin m) : Fin n := e j + e (j + 1) - e 0

noncomputable def psiF (e : Fin m ↪o Fin n) (y : Fin n) : Fin n := y - cF e (J e y)

/-- odd/even position in `S` for points of `S`; a private label for the other points. -/
noncomputable def keyF (e : Fin m ↪o Fin n) (y : Fin n) : ℕ := by
  classical exact if ∃ j, e j = y then idx e y % 2 else y.val + 2

lemma keyF_e (e : Fin m ↪o Fin n) (k : Fin m) : keyF e (e k) = (k.val + 1) % 2 := by
  unfold keyF; rw [if_pos ⟨k, rfl⟩, idx_e]

lemma keyF_out (e : Fin m ↪o Fin n) (y : Fin n) (hy : ∀ j, e j ≠ y) : keyF e y = y.val + 2 := by
  unfold keyF; rw [if_neg (by push Not; exact hy)]

lemma keyF_lt_two_iff (e : Fin m ↪o Fin n) (y : Fin n) : keyF e y < 2 ↔ ∃ j, e j = y := by
  constructor
  · intro h; by_contra h'; push Not at h'; rw [keyF_out e y h'] at h; omega
  · rintro ⟨j, rfl⟩; rw [keyF_e]; omega

lemma two_val (hm : 3 ≤ m) : (2 : Fin m).val = 2 := by
  rw [show (2 : Fin m) = 1 + 1 from one_add_one_eq_two.symm, vadd1, Fin.val_one',
    Nat.mod_eq_of_lt (by omega)]; simp; omega

variable (h : ℕ) (hh : 2 ≤ h) (hmh : m = 2 * h)
include hh hmh

lemma sigF_out (e : Fin m ↪o Fin n) (y : Fin n) (hy : ∀ j, e j ≠ y + 1) :
    sigmaP (ofKey (keyF e)) y = y + 1 := by
  rw [sigma_apply]; apply prv_eq ((mem_ofKey _).2 rfl)
  intro b hb; rw [mem_ofKey, keyF_out e _ hy] at hb
  have hb2 : ∀ j, e j ≠ b := by
    intro j hj; have := (keyF_lt_two_iff e b).2 ⟨j, hj⟩; rw [← hb] at this
    exact Nat.not_lt_of_le (Nat.le_add_left 2 _) this
  rw [keyF_out e b hb2] at hb
  have : b = y + 1 := Fin.ext (Nat.add_right_cancel hb).symm
  rw [this]

lemma sigF_in (e : Fin m ↪o Fin n) (k : Fin m) (y : Fin n) (hy : y + 1 = e k) :
    sigmaP (ofKey (keyF e)) y = e (k - 2) := by
  have h2 := two_val (m := m) (by omega)
  have hk2 : (k - 2).val = if 2 ≤ k.val then k.val - 2 else m + k.val - 2 := by
    rw [vsub, h2]
  rw [sigma_apply, hy]; apply prv_eq
  · rw [mem_ofKey, keyF_e, keyF_e, hk2]; have := k.isLt; split_ifs <;> omega
  · intro b hb
    rw [mem_ofKey, keyF_e] at hb
    obtain ⟨j, rfl⟩ := (keyF_lt_two_iff e b).1 (by omega)
    rw [keyF_e] at hb
    have m1 := e.lt_iff_lt (a := j) (b := k - 2); have m2 := e.lt_iff_lt (a := k - 2) (b := j)
    have m3 := e.lt_iff_lt (a := j) (b := k); have m4 := e.lt_iff_lt (a := k) (b := j)
    have m5 := e.lt_iff_lt (a := k - 2) (b := k); have m6 := e.lt_iff_lt (a := k) (b := k - 2)
    simp only [Fin.lt_def] at m1 m2 m3 m4 m5 m6
    rw [dist_val, dist_val]
    have := k.isLt; have := j.isLt; have := (e j).isLt; have := (e k).isLt
    have := (e (k - 2)).isLt
    rw [hk2] at m1 m2 m5 m6
    split_ifs at * <;> omega

lemma psiF_step (hn : m ≤ n) (e : Fin m ↪o Fin n) (y : Fin n) :
    psiF e (sigmaP (ofKey (keyF e)) y) = psiF e y + 1 := by
  by_cases hy : ∃ k, e k = y + 1
  · obtain ⟨k, hk⟩ := hy
    rw [sigF_in h hh hmh e k y hk.symm]
    unfold psiF cF
    rw [J_e, J_pred (by omega) e k y hk.symm]
    have hyk : y = e k - 1 := eq_sub_of_add_eq hk.symm
    rw [show k - 2 + 1 = k - 1 by ring, sub_add_cancel, hyk]; ring
  · push Not at hy
    rw [sigF_out h hh hmh e y hy]
    have hJ : J e (y + 1) = J e y := by
      by_cases hl : y.val + 1 < n
      · simp only [J, idx_succ e y hl hy]
      · have h0 : y + 1 = 0 := by ext; rw [vadd1, if_neg hl]; rfl
        have hz : ∀ j, e j ≠ 0 := by rw [← h0]; exact hy
        ext; simp only [J]; rw [h0, idx_zero e hz, idx_last e y (by have := y.isLt; omega)]
        rw [show m + m - 1 = (m - 1) + m by omega, Nat.add_mod_right]; simp
    unfold psiF; rw [hJ]; ring


lemma vadd2 (hm : 3 ≤ m) (k : Fin m) :
    (k + 2).val = if k.val + 2 < m then k.val + 2 else k.val + 2 - m := by
  rw [Fin.val_add, two_val hm]
  have := k.isLt
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma famF_cyc (hn2 : 2 ≤ n) (hn : m ≤ n) (e : Fin m ↪o Fin n) :
    cyc (sigmaP (ofKey (keyF e))) = 1 := by
  obtain ⟨hc, hs⟩ := cycle_of_time hn2 (psiF e) (psiF_step h hh hmh hn e)
  rw [cyc_of_isCycle hc, hs, card_univ, Fintype.card_fin]; simp

lemma famF_parts (hn : m ≤ n) (e : Fin m ↪o Fin n) :
    #(ofKey (keyF e)).parts = 2 + (n - m) := by
  rw [card_ofKey]
  set S := univ.image e with hSdef
  have hS : #S = m := by rw [card_image_of_injective _ e.injective, card_univ, Fintype.card_fin]
  have hmem : ∀ y, y ∈ S ↔ ∃ j, e j = y := by intro y; simp [S]
  have hu : (univ : Finset (Fin n)) = S ∪ Sᶜ := by simp
  rw [hu, image_union, card_union_of_disjoint]
  · have h1 : S.image (keyF e) = {0, 1} := by
      ext v; simp only [mem_image, mem_insert, mem_singleton]
      constructor
      · rintro ⟨y, hy, rfl⟩; obtain ⟨j, rfl⟩ := (hmem y).1 hy; rw [keyF_e]; omega
      · rintro (rfl | rfl)
        · refine ⟨e 1, (hmem _).2 ⟨1, rfl⟩, ?_⟩
          rw [keyF_e, Fin.val_one', Nat.one_mod_eq_one.mpr (by omega)]
        · refine ⟨e 0, (hmem _).2 ⟨0, rfl⟩, ?_⟩; rw [keyF_e]; simp
    have h2 : #(Sᶜ.image (keyF e)) = n - m := by
      rw [card_image_of_injOn, card_compl, hS, Fintype.card_fin]
      intro a ha b hb hab
      have ha' : ∀ j, e j ≠ a := fun j hj => (mem_compl.1 ha) ((hmem a).2 ⟨j, hj⟩)
      have hb' : ∀ j, e j ≠ b := fun j hj => (mem_compl.1 hb) ((hmem b).2 ⟨j, hj⟩)
      rw [keyF_out e a ha', keyF_out e b hb'] at hab
      exact Fin.ext (by omega)
    rw [h1, h2, card_pair (by norm_num)]
  · rw [disjoint_left]
    intro v hv hv'
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hv; obtain ⟨b, hb, hab⟩ := mem_image.1 hv'
    have h1 := (keyF_lt_two_iff e a).2 ((hmem a).1 ha)
    have hb' : ∀ j, e j ≠ b := fun j hj => (mem_compl.1 hb) ((hmem b).2 ⟨j, hj⟩)
    rw [← hab, keyF_out e b hb'] at h1; omega

lemma famF_genus (hn : m ≤ n) (e : Fin m ↪o Fin n) : IsGenus (ofKey (keyF e)) (h - 1) := by
  unfold IsGenus
  rw [famF_cyc h hh hmh (by omega) hn e, famF_parts h hh hmh hn e]; omega

lemma famF_nontriv (e : Fin m ↪o Fin n) (y : Fin n) :
    (∃ j, e j = y) ↔ ∃ z, z ≠ y ∧ z ∈ (ofKey (keyF e)).part y := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨e (k + 2), ?_, ?_⟩
    · intro heq; have h5 := congrArg Fin.val (e.injective heq); rw [vadd2 h hh hmh (by omega)] at h5
      have := k.isLt; split_ifs at h5 <;> omega
    · rw [mem_ofKey, keyF_e, keyF_e, vadd2 h hh hmh (by omega)]; have := k.isLt; split_ifs <;> omega
  · rintro ⟨z, hzy, hz⟩
    by_contra hy; push Not at hy
    rw [mem_ofKey, keyF_out e y hy] at hz
    have hz' : ∀ j, e j ≠ z := by
      intro j hj; have := (keyF_lt_two_iff e z).2 ⟨j, hj⟩; rw [← hz] at this
      exact Nat.not_lt_of_le (Nat.le_add_left 2 _) this
    rw [keyF_out e z hz'] at hz
    exact hzy (Fin.ext (Nat.add_right_cancel hz).symm)

lemma famF_three (e : Fin m ↪o Fin n) (x y z : Fin n) (hx : ∃ j, e j = x) (hy : ∃ j, e j = y)
    (hz : ∃ j, e j = z) :
    (ofKey (keyF e)).part x = (ofKey (keyF e)).part y ∨
    (ofKey (keyF e)).part y = (ofKey (keyF e)).part z ∨
    (ofKey (keyF e)).part x = (ofKey (keyF e)).part z := by
  have h1 := (keyF_lt_two_iff e x).2 hx; have h2 := (keyF_lt_two_iff e y).2 hy
  have h3 := (keyF_lt_two_iff e z).2 hz
  simp only [part_eq_iff, mem_ofKey]; omega

end Fam


/-! ### One more bottom-rank partition: the word (ab)^g c a c, then singletons -/

section Extra

def keyXv (g v : ℕ) : ℕ :=
  if v < 2 * g then v % 2 else if v = 2 * g + 1 then 0
  else if v = 2 * g ∨ v = 2 * g + 2 then 2 else v + 3

/-- blocks `A = {0,2,…,2g-2,2g+1}`, `B = {1,3,…,2g-1}`, `C = {2g,2g+2}` (0-indexed), singletons after. -/
def keyX (g : ℕ) (y : Fin n) : ℕ := keyXv g y.val

def fX (g n v : ℕ) : ℕ :=
  if v = 0 then 2 * g - 1 else if v ≤ 2 * g - 2 then v - 1 else if v = 2 * g - 1 then 2 * g + 2
  else if v = 2 * g then 2 * g - 2 else if v = 2 * g + 1 then 2 * g
  else if v + 1 < n then v + 1 else 2 * g + 1

def psiXv (g v : ℕ) : ℕ :=
  if v ≤ 2 * g - 2 then 2 * g - v else if v = 2 * g - 1 then 2 * g + 1 else if v = 2 * g then 1
  else if v = 2 * g + 1 then 0 else v

variable (g : ℕ) (hg : 2 ≤ g) (hn : 2 * g + 3 ≤ n)
include hg hn

lemma fX_lt (v : ℕ) (hv : v < n) : fX g n v < n := by unfold fX; split_ifs <;> omega

lemma psiXv_lt (v : ℕ) (hv : v < n) : psiXv g v < n := by unfold psiXv; split_ifs <;> omega

set_option maxHeartbeats 2000000 in
lemma fX_mem (v : ℕ) (hv : v < n) :
    keyXv g (if v + 1 < n then v + 1 else 0) = keyXv g (fX g n v) := by
  unfold keyXv fX; split_ifs <;> omega

set_option maxHeartbeats 2000000 in
lemma fX_min (v u : ℕ) (hv : v < n) (hu : u < n)
    (hb : keyXv g (if v + 1 < n then v + 1 else 0) = keyXv g u) :
    (if fX g n v < (if v + 1 < n then v + 1 else 0)
      then (if v + 1 < n then v + 1 else 0) - fX g n v - 1
      else n + (if v + 1 < n then v + 1 else 0) - fX g n v - 1) ≤
    (if u < (if v + 1 < n then v + 1 else 0)
      then (if v + 1 < n then v + 1 else 0) - u - 1
      else n + (if v + 1 < n then v + 1 else 0) - u - 1) := by
  by_cases hl : v + 1 < n
  · simp only [if_pos hl] at hb ⊢
    unfold keyXv at hb; unfold fX
    split_ifs at hb ⊢ <;> omega
  · simp only [if_neg hl] at hb ⊢
    unfold keyXv at hb; unfold fX
    split_ifs at hb ⊢ <;> omega

lemma sigX (y : Fin n) :
    sigmaP (ofKey (keyX (n := n) g)) y = ⟨fX g n y.val, fX_lt g hg hn _ y.isLt⟩ := by
  rw [sigma_apply]; apply prv_eq
  · rw [mem_ofKey]; unfold keyX; rw [vadd1]; exact fX_mem g hg hn _ y.isLt
  · intro b hb
    rw [mem_ofKey] at hb; unfold keyX at hb; rw [vadd1] at hb
    rw [dist_val, dist_val, vadd1]
    exact fX_min g hg hn _ _ y.isLt b.isLt hb

lemma psiX_step (y : Fin n) :
    (⟨psiXv g (sigmaP (ofKey (keyX (n := n) g)) y).val, psiXv_lt g hg hn _ (Fin.isLt _)⟩ : Fin n) =
    ⟨psiXv g y.val, psiXv_lt g hg hn _ y.isLt⟩ + 1 := by
  rw [sigX g hg hn]; ext; rw [vadd1]; simp only
  have := y.isLt; generalize y.val = v at *
  unfold psiXv fX; split_ifs <;> omega

lemma extra_cyc : cyc (sigmaP (ofKey (keyX (n := n) g))) = 1 := by
  obtain ⟨hc, hs⟩ := cycle_of_time (by omega) (fun y => ⟨psiXv g y.val, psiXv_lt g hg hn _ y.isLt⟩)
    (psiX_step g hg hn)
  rw [cyc_of_isCycle hc, hs, card_univ, Fintype.card_fin]; simp

lemma extra_parts : #(ofKey (keyX (n := n) g)).parts = n - 2 * g := by
  rw [card_ofKey]
  set T := univ.filter (fun y : Fin n => 2 * g + 3 ≤ y.val)
  have hu : (univ : Finset (Fin n)) = Tᶜ ∪ T := by simp
  rw [hu, image_union, card_union_of_disjoint]
  · have h1 : Tᶜ.image (keyX g) = {0, 1, 2} := by
      ext v; simp only [mem_image, mem_compl, T, mem_filter, mem_univ, true_and, not_le,
        mem_insert, mem_singleton]
      constructor
      · rintro ⟨y, hy, rfl⟩; unfold keyX keyXv; split_ifs <;> omega
      · rintro (rfl | rfl | rfl)
        · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
          · show 0 < 2 * g + 3; omega
          · show keyXv g 0 = 0; unfold keyXv; split_ifs <;> omega
        · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
          · show 1 < 2 * g + 3; omega
          · show keyXv g 1 = 1; unfold keyXv; split_ifs <;> omega
        · refine ⟨⟨2 * g, by omega⟩, ?_, ?_⟩
          · show 2 * g < 2 * g + 3; omega
          · show keyXv g (2 * g) = 2; unfold keyXv; split_ifs <;> omega
    have h2 : #(T.image (keyX g)) = n - (2 * g + 3) := by
      rw [card_image_of_injOn]
      · have : T.map Fin.valEmbedding = Ico (2 * g + 3) n := by
          ext v; simp only [T, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply,
            mem_Ico]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.isLt⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨v, h2⟩, h1, rfl⟩
        rw [← card_map Fin.valEmbedding, this, Nat.card_Ico]
      · intro a ha b hb hab
        simp only [T, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha hb
        simp only [keyX, keyXv] at hab
        exact Fin.ext (by split_ifs at hab <;> omega)
    rw [h1, h2]
    have : #({0, 1, 2} : Finset ℕ) = 3 := by decide
    rw [this]; omega
  · rw [disjoint_left]
    intro v hv hv'
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hv; obtain ⟨b, hb, hab⟩ := mem_image.1 hv'
    simp only [T, mem_compl, mem_filter, mem_univ, true_and, not_le] at ha hb
    unfold keyX keyXv at hab; split_ifs at hab <;> omega

lemma extra_genus : IsGenus (ofKey (keyX (n := n) g)) g := by
  unfold IsGenus; rw [extra_cyc g hg hn, extra_parts g hg hn]; omega

end Extra

/-! ### The count -/

section Count

open Classical in
/-- The `j`-th Whitney number of `Π^g_n`: genus-`g` partitions of rank `j = n - 2g - bk(π)`. -/
noncomputable def rankCount (n g j : ℕ) [NeZero n] : ℕ :=
  #(univ.filter (fun P : Finpartition (univ : Finset (Fin n)) =>
    IsGenus P g ∧ #P.parts + 2 * g + j = n))

/-- `Π^g_n` (rank `n - 2g - 2`) is rank-symmetric. -/
def RankSymmetric (n g : ℕ) [NeZero n] : Prop :=
  ∀ j ≤ n - 2 * g - 2, rankCount n g j = rankCount n g (n - 2 * g - 2 - j)

/-- two alternating blocks on `S`, singletons elsewhere. -/
noncomputable def famF (m : ℕ) [NeZero m] (S : Finset (Fin n)) :
    Finpartition (univ : Finset (Fin n)) :=
  if hS : #S = m then ofKey (keyF (S.orderEmbOfFin hS)) else ofKey (fun y : Fin n => y)

lemma famF_eq {m : ℕ} [NeZero m] {S : Finset (Fin n)} (hS : #S = m) :
    famF m S = ofKey (keyF (S.orderEmbOfFin hS)) := by unfold famF; rw [dif_pos hS]

lemma mem_range_oe {m : ℕ} {S : Finset (Fin n)} (hS : #S = m) (y : Fin n) :
    y ∈ S ↔ ∃ j, S.orderEmbOfFin hS j = y := by
  have := Set.ext_iff.mp (S.range_orderEmbOfFin hS) y
  simp only [Set.mem_range, mem_coe] at this; exact this.symm

lemma keyXv_vals (g : ℕ) (hg : 2 ≤ g) :
    keyXv g 0 = 0 ∧ keyXv g 1 = 1 ∧ keyXv g 2 = 0 ∧ keyXv g 3 = 1 ∧ keyXv g (2 * g) = 2 ∧
    keyXv g (2 * g + 2) = 2 := by
  unfold keyXv; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

theorem yip_conjecture_4_16 (n g : ℕ) [NeZero n] (hg : 2 ≤ g) (hn : 2 * g + 3 ≤ n) :
    ¬ RankSymmetric n g := by
  classical
  intro hsym
  have h0 := hsym 0 (Nat.zero_le _)
  have : NeZero (2 * g + 2) := ⟨by omega⟩
  have hn2 : 2 ≤ n := by omega
  -- top rank: at most C(n, 2g+2) two-block partitions of genus g
  have htop : rankCount n g (n - 2 * g - 2 - 0) ≤ n.choose (2 * g + 2) := by
    unfold rankCount
    calc _ ≤ #(powersetCard (2 * g + 2) (univ : Finset (Fin n))) := by
          apply card_le_card_of_injOn runEnds
          · intro P hP
            simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hP
            rw [mem_coe, mem_powersetCard]
            exact ⟨subset_univ _, top_runs hn2 P (by omega) hP.1⟩
          · intro P hP Q hQ hPQ
            simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hP hQ
            exact top_inj hn2 (by omega) (by omega) hPQ
      _ = n.choose (2 * g + 2) := by rw [card_powersetCard, card_univ, Fintype.card_fin]
  -- bottom rank: the family plus one more
  have hmemS : ∀ S : Finset (Fin n), #S = 2 * g + 2 → ∀ y,
      (y ∈ S ↔ ∃ z, z ≠ y ∧ z ∈ (famF (2 * g + 2) S).part y) := by
    intro S hS y
    rw [mem_range_oe hS, famF_eq hS]
    exact famF_nontriv (g + 1) (by omega) (by ring) _ y
  have hinj : Set.InjOn (famF (n := n) (2 * g + 2))
      (↑(powersetCard (2 * g + 2) (univ : Finset (Fin n))) : Set (Finset (Fin n))) := by
    intro S hS S' hS' hSS
    rw [mem_coe, mem_powersetCard] at hS hS'
    ext y; rw [hmemS S hS.2, hmemS S' hS'.2, hSS]
  set X := ofKey (keyX (n := n) g) with hX
  obtain ⟨k0, k1, k2, k3, k2g, k2g2⟩ := keyXv_vals g hg
  have hXpart : ∀ a b : ℕ, ∀ (ha : a < n) (hb : b < n),
      ((⟨b, hb⟩ : Fin n) ∈ X.part ⟨a, ha⟩ ↔ keyXv g a = keyXv g b) := by
    intro a b ha hb; rw [hX, mem_ofKey]; rfl
  have hXnot : X ∉ (powersetCard (2 * g + 2) univ).image (famF (2 * g + 2)) := by
    intro hmem
    obtain ⟨S, hS, hSX⟩ := mem_image.mp hmem
    rw [mem_powersetCard] at hS
    have i0 : (⟨0, by omega⟩ : Fin n) ∈ S := (hmemS S hS.2 _).2
      ⟨⟨2, by omega⟩, by simp [Fin.ext_iff], by rw [hSX, hXpart]; rw [k0, k2]⟩
    have i1 : (⟨1, by omega⟩ : Fin n) ∈ S := (hmemS S hS.2 _).2
      ⟨⟨3, by omega⟩, by simp [Fin.ext_iff], by rw [hSX, hXpart]; rw [k1, k3]⟩
    have i2 : (⟨2 * g, by omega⟩ : Fin n) ∈ S := (hmemS S hS.2 _).2
      ⟨⟨2 * g + 2, by omega⟩, by simp [Fin.ext_iff], by rw [hSX, hXpart]; rw [k2g, k2g2]⟩
    have h3 := famF_three (g + 1) (by omega) (by ring) (S.orderEmbOfFin hS.2) _ _ _
      ((mem_range_oe hS.2 _).1 i0) ((mem_range_oe hS.2 _).1 i1) ((mem_range_oe hS.2 _).1 i2)
    rw [← famF_eq hS.2, hSX] at h3
    simp only [part_eq_iff, hXpart, k0, k1, k2g] at h3
    omega
  have hsub : insert X ((powersetCard (2 * g + 2) univ).image (famF (2 * g + 2))) ⊆
      univ.filter (fun P : Finpartition (univ : Finset (Fin n)) =>
        IsGenus P g ∧ #P.parts + 2 * g + 0 = n) := by
    intro P hP
    rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hP with rfl | hP
    · exact ⟨extra_genus g hg hn, by rw [extra_parts g hg hn]; omega⟩
    · obtain ⟨S, hS, rfl⟩ := mem_image.mp hP
      rw [mem_powersetCard] at hS
      rw [famF_eq hS.2]
      have hle : 2 * g + 2 ≤ n := by omega
      refine ⟨?_, ?_⟩
      · have := famF_genus (g + 1) (by omega) (by ring) hle (S.orderEmbOfFin hS.2)
        simpa using this
      · rw [famF_parts (g + 1) (by omega) (by ring) hle]; omega
  have hbot : n.choose (2 * g + 2) + 1 ≤ rankCount n g 0 := by
    unfold rankCount
    have hcard : #((powersetCard (2 * g + 2) univ).image (famF (n := n) (2 * g + 2))) =
        n.choose (2 * g + 2) := by
      rw [card_image_of_injOn hinj, card_powersetCard, card_univ, Fintype.card_fin]
    calc n.choose (2 * g + 2) + 1 = #(insert X _) := by rw [card_insert_of_notMem hXnot, hcard]
      _ ≤ _ := card_le_card hsub
  simp only [Nat.sub_zero] at htop h0
  omega

end Count

end Yip
