import Mathlib
import HeitzigNN.HZForest
import HeitzigNN.HZGeom

namespace Heitzig

open Finset

/-! ## Heitzig's definitions (arXiv math/0201298, Sections 2 and 6) -/

/-- `y` is the nearest neighbour of `x` for the distance function `d` -/
def IsNearest {α : Type*} (d : α → α → ℝ) (x y : α) : Prop :=
  y ≠ x ∧ ∀ z, z ≠ x → z ≠ y → d x y < d x z

/-- the paper's standing assumption: pairwise distances are all different -/
def DistinctDistances (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b c d : X, a ≠ b → c ≠ d → dist a b = dist c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- a nearest neighbour representation in E³: an injective map with nn(f x) = f(nn x) -/
def IsNNRepresentation {X : Type*} [MetricSpace X] (f : X → E3) : Prop :=
  Function.Injective f ∧ ∀ x y : X, IsNearest dist x y → IsNearest (fun a b => dist (f a) (f b)) x y

/-! ## From integer points to E³ -/

noncomputable def V (a : Int × Int × Int) : E3 :=
  WithLp.toLp 2 ![(a.1 : ℝ) / 10000, (a.2.1 : ℝ) / 10000, (a.2.2 : ℝ) / 10000]

theorem norm_V (a b : Int × Int × Int) : ‖V a - V b‖ = Real.sqrt ((sqZ a b : ℝ) / 100000000) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [V, Fin.sum_univ_three, WithLp.toLp_sub, PiLp.sub_apply, WithLp.ofLp_toLp,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, sqZ]
  push_cast; ring

theorem V_edge (a b : Int × Int × Int) (h1 : 99940009 ≤ sqZ a b) (h2 : sqZ a b ≤ 100060009) :
    9997/10000 ≤ ‖V a - V b‖ ∧ ‖V a - V b‖ ≤ 10003/10000 := by
  rw [norm_V]
  have h1' : (99940009 : ℝ) ≤ sqZ a b := by exact_mod_cast h1
  have h2' : (sqZ a b : ℝ) ≤ 100060009 := by exact_mod_cast h2
  constructor
  · apply Real.le_sqrt_of_sq_le; nlinarith
  · rw [Real.sqrt_le_left (by norm_num)]; nlinarith

theorem V_far (a b : Int × Int × Int) (h1 : 106090000 ≤ sqZ a b) : 103/100 ≤ ‖V a - V b‖ := by
  rw [norm_V]
  have h1' : (106090000 : ℝ) ≤ sqZ a b := by exact_mod_cast h1
  apply Real.le_sqrt_of_sq_le; nlinarith

theorem sqZ_comm (a b : Int × Int × Int) : sqZ a b = sqZ b a := by unfold sqZ; ring

/-! ## Main theorem: Conjecture 7 -/

theorem conjecture_7 (X : Type*) [MetricSpace X] [Fintype X] (hcard : Fintype.card X ≤ 13)
    (hd : DistinctDistances X) : ∃ f : X → E3, IsNNRepresentation f := by
  classical
  rcases subsingleton_or_nontrivial X with hX | hX
  · refine ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b, ?_⟩
    intro x y h; exact absurd (Subsingleton.elim y x) h.1
  -- nearest neighbours
  have hne : ∀ x : X, (univ.erase x).Nonempty := by
    intro x; obtain ⟨y, hy⟩ := exists_ne x; exact ⟨y, by simp [hy]⟩
  choose nn hnnmem hnnmin using fun x => Finset.exists_min_image (univ.erase x) (dist x) (hne x)
  have hnn : ∀ x, nn x ≠ x := fun x => (Finset.mem_erase.mp (hnnmem x)).1
  have hlt : ∀ x z, z ≠ x → z ≠ nn x → dist x (nn x) < dist x z := by
    intro x z hzx hzn
    have hle := hnnmin x z (by simp [hzx])
    rcases hle.lt_or_eq with h | h
    · exact h
    · rcases hd x (nn x) x z (hnn x).symm hzx.symm h with ⟨-, h'⟩ | ⟨h', -⟩
      · exact absurd h'.symm hzn
      · exact absurd h'.symm hzx
  have hnear : ∀ x y, IsNearest dist x y → y = nn x := by
    intro x y h
    by_contra hy
    have a1 := hlt x y h.1 hy
    have a2 := h.2 (nn x) (hnn x) (Ne.symm hy)
    linarith
  -- the rank: order by the distance to the nearest neighbour
  let key : X → Lex (ℝ × ℕ) := fun x => toLex (dist x (nn x), (Fintype.equivFin X x : ℕ))
  have hkey : Function.Injective key := by
    intro x y h
    have := congrArg (fun q => (ofLex q).2) h
    simp only [key, ofLex_toLex] at this
    exact (Fintype.equivFin X).injective (Fin.ext this)
  let rank : X → ℕ := fun x => (univ.filter (fun y => key y < key x)).card
  have rank_lt : ∀ x y, key y < key x → rank y < rank x := by
    intro x y h
    apply Finset.card_lt_card
    refine ⟨fun z hz => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.trans h
    · have := hsub (show y ∈ univ.filter (fun w => key w < key x) by simp [h])
      simp at this
  have hinj : Function.Injective rank := by
    intro x y h
    by_contra hxy
    rcases lt_trichotomy (key x) (key y) with h1 | h1 | h1
    · have := rank_lt y x h1; simp only [rank] at h this; omega
    · exact hxy (hkey h1)
    · have := rank_lt x y h1; simp only [rank] at h this; omega
  have hrank_card : ∀ x, rank x < Fintype.card X := by
    intro x
    calc rank x ≤ (univ.erase x).card := by
          apply Finset.card_le_card; intro z hz
          simp only [mem_filter, mem_univ, true_and] at hz
          simp only [mem_erase, mem_univ, and_true]; rintro rfl; exact lt_irrefl _ hz
      _ < Fintype.card X := by rw [card_erase_of_mem (mem_univ x)]; simp; exact Fintype.card_pos
  have h12 : ∀ x, rank x ≤ 12 := fun x => by have := hrank_card x; omega
  have hrank : ∀ x, nn (nn x) ≠ x → rank (nn x) < rank x := by
    intro x hx
    apply rank_lt
    have : dist (nn x) (nn (nn x)) < dist x (nn x) := by
      rw [dist_comm x]; exact hlt (nn x) x (hnn x).symm (Ne.symm hx)
    show key (nn x) < key x
    simp only [key]
    first
      | exact (Prod.Lex.lt_iff _ _).mpr (Or.inl this)
      | exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl this)
  -- the nearest-neighbour forest as a parent array, vertices numbered by rank
  let p : ℕ → ℕ := fun i => if h : ∃ x, rank x = i then
      (if rank (nn h.choose) < i then rank (nn h.choose) else i) else i
  have hp : ∀ i, p i ≤ i := by
    intro i; simp only [p]; split_ifs <;> omega
  have hpx : ∀ x, p (rank x) = if rank (nn x) < rank x then rank (nn x) else rank x := by
    intro x
    have h : ∃ y, rank y = rank x := ⟨x, rfl⟩
    have hc : h.choose = x := hinj h.choose_spec
    simp only [p, dif_pos h, hc]
  have hroot_lt : ∀ x, ¬ rank (nn x) < rank x → nn (nn x) = x ∧ rank x < rank (nn x) := by
    intro x h
    refine ⟨by by_contra hc; exact h (hrank x hc), ?_⟩
    rcases lt_trichotomy (rank x) (rank (nn x)) with h1 | h1 | h1
    · exact h1
    · exact absurd (hinj h1).symm (hnn x)
    · exact absurd h1 h
  have hadj : ∀ x y, adjF p (rank x) (rank y) ↔ (y = nn x ∨ x = nn y) := by
    have one : ∀ x y, y = nn x → adjF p (rank x) (rank y) := by
      intro x y hy; subst hy
      by_cases h : rank (nn x) < rank x
      · left; rw [hpx, if_pos h]; exact ⟨rfl, h⟩
      · obtain ⟨hroot, h2⟩ := hroot_lt x h
        right; rw [hpx, hroot, if_pos h2]; exact ⟨rfl, h2⟩
    intro x y; constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [hpx] at h1; split_ifs at h1 with h3
        · left; exact hinj h1.symm
        · omega
      · rw [hpx] at h1; split_ifs at h1 with h3
        · right; exact hinj h1.symm
        · omega
    · rintro (h | h)
      · exact one x y h
      · have := one y x h; unfold adjF at this ⊢; tauto
  -- integer placement of the forest, then the real points
  obtain ⟨Q, hQe, hQn⟩ := forest_place p hp (Fintype.card X) hcard
  let P : X → E3 := fun x => V (Q (rank x))
  have hE : ∀ x, 9997/10000 ≤ ‖P x - P (nn x)‖ ∧ ‖P x - P (nn x)‖ ≤ 10003/10000 := by
    intro x
    by_cases h : rank (nn x) < rank x
    · have := hQe (rank x) (hrank_card x) (by rw [hpx, if_pos h]; exact h)
      rw [hpx, if_pos h] at this
      exact V_edge _ _ this.1 this.2
    · obtain ⟨hroot, h2⟩ := hroot_lt x h
      have := hQe (rank (nn x)) (hrank_card _) (by rw [hpx, hroot, if_pos h2]; exact h2)
      rw [hpx, hroot, if_pos h2, sqZ_comm (Q (rank (nn x))) (Q (rank x))] at this
      exact V_edge _ _ this.1 this.2
  have hN : ∀ x z, x ≠ z → z ≠ nn x → x ≠ nn z → 103/100 ≤ ‖P x - P z‖ := by
    intro x z hxz hz1 hz2
    apply V_far
    apply hQn _ _ (hrank_card x) (hrank_card z) (fun h => hxz (hinj h))
    rw [hadj]; rintro (h | h)
    · exact hz1 h
    · exact hz2 h
  refine ⟨psi nn rank P, psi_injective hnn hrank hinj h12 hE hN, ?_⟩
  intro x y hxy
  have hy := hnear x y hxy
  subst hy
  refine ⟨hxy.1, fun z hzx hzy => ?_⟩
  simp only [dist_eq_norm]
  exact psi_nearest hnn hrank hinj h12 hE hN x z hzx hzy

end Heitzig
