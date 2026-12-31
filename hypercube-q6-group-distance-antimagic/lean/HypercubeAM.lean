import Mathlib

/-!
# Which hypercubes are `ℤ₂^d`-distance antimagic

Cichacz, Froncek, Sugeng, Zhou, *Group distance magic and antimagic graphs* (arXiv:1309.7454,
Acta Math. Sin. 2016). `Q_d` is `ℤ₂^d`-distance antimagic if some bijection `ℓ : ℤ₂^d → ℤ₂^d`
(vertices of `Q_d` are the words in `ℤ₂^d`) makes the neighbourhood sums
`w(x) = ∑_{y ∼ x} ℓ(y)` pairwise distinct. The paper proves it for `d` odd and `d ≡ 0 (mod 4)`
and asks (Problem 3, Remark 3.10) about `Q₆`.

Main theorem `HypercubeAM.classification`: for every `d`, `Q_d` is `ℤ₂^d`-distance antimagic
iff `d ≠ 2`. The new case is `Q₆` (explicit labelling, kernel `decide`); the product step for
even dimensions follows the paper's Remark 3.10 / Corollary 3.6(a).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace HypercubeAM

open Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Unit vector `e_i`. -/
abbrev e (i : ι) : ι → ZMod 2 := Pi.single i 1

/-- Neighbourhood sum in the cube on index set `ι` (neighbours of `x` are `x + e_i`). -/
def W (ℓ : (ι → ZMod 2) → (ι → ZMod 2)) (x : ι → ZMod 2) : ι → ZMod 2 :=
  ∑ i, ℓ (x + e i)

/-- Antimagic, in the neighbour-sum form. -/
def AM (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∃ ℓ : (ι → ZMod 2) → (ι → ZMod 2), Function.Injective ℓ ∧ Function.Injective (W ℓ)

lemma two_nsmul_zero (v : ZMod 2) : v + v = 0 := by fin_cases v <;> decide

lemma even_nsmul {n : ℕ} (h : Even n) (v : ZMod 2) : n • v = 0 := by
  rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff_even).mpr h, zero_mul]

lemma odd_nsmul {n : ℕ} (h : Odd n) (v : ZMod 2) : n • v = v := by
  rw [nsmul_eq_mul, (ZMod.natCast_eq_one_iff_odd).mpr h, one_mul]

/-! ### Odd dimension: the identity labelling -/

theorem am_odd (ι : Type*) [Fintype ι] [DecidableEq ι] (h : Odd (Fintype.card ι)) : AM ι := by
  refine ⟨id, Function.injective_id, ?_⟩
  have hW : ∀ x, W id x = x + ∑ i : ι, e i := by
    intro x
    simp only [W, id, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
    congr 1; funext j; rw [Pi.smul_apply, odd_nsmul h]
  intro x y hxy
  rw [hW, hW] at hxy
  exact add_right_cancel hxy

/-! ### Dimension 2 fails -/

theorem not_am_two : ¬ AM (Fin 2) := by
  rintro ⟨ℓ, -, hW⟩
  have h : W ℓ 0 = W ℓ (e 0 + e 1) := by
    simp only [W, Fin.sum_univ_two]
    have h1 : (e 0 + e 1 + e 0 : Fin 2 → ZMod 2) = e 1 := by
      funext j; fin_cases j <;> decide
    have h2 : (e 0 + e 1 + e 1 : Fin 2 → ZMod 2) = e 0 := by
      funext j; fin_cases j <;> decide
    rw [h1, h2, zero_add, zero_add, add_comm]
  have := hW h
  have h3 := congrFun this 0
  revert h3; decide

/-! ### Reindexing -/

theorem am_equiv (σ : ι ≃ κ) (h : AM ι) : AM κ := by
  obtain ⟨ℓ, hℓ, hW⟩ := h
  let ℓ' : (κ → ZMod 2) → (κ → ZMod 2) := fun z => ℓ (z ∘ σ) ∘ σ.symm
  have key : ∀ (z : κ → ZMod 2) (k : κ), (z + e k) ∘ σ = z ∘ σ + e (σ.symm k) := by
    intro z k; funext i
    simp only [Function.comp, Pi.add_apply, Pi.single_apply]
    congr 1
    by_cases h : i = σ.symm k
    · subst h; simp
    · have : σ i ≠ k := fun h' => h (by rw [← h']; simp)
      simp [h, this]
  have hW' : ∀ z, W ℓ' z = W ℓ (z ∘ σ) ∘ σ.symm := by
    intro z
    simp only [W, ℓ']
    funext a
    simp only [Finset.sum_apply, Function.comp, key]
    exact (Equiv.sum_comp σ.symm (fun i => ℓ (fun x => z (σ x) + e i x) (σ.symm a))).symm ▸
      by rw [show (fun i => ℓ (z ∘ σ + e i) (σ.symm a)) =
          (fun i => ℓ (fun x => z (σ x) + e i x) (σ.symm a)) from rfl]
  have comp_inj : ∀ u v : κ → ZMod 2, u ∘ σ = v ∘ σ → u = v := by
    intro u v h; funext k; simpa using congrFun h (σ.symm k)
  have comp_inj' : ∀ u v : ι → ZMod 2, u ∘ σ.symm = v ∘ σ.symm → u = v := by
    intro u v h; funext k; simpa using congrFun h (σ k)
  refine ⟨ℓ', fun u v huv => comp_inj _ _ (hℓ (comp_inj' _ _ huv)),
    fun u v huv => comp_inj _ _ (hW (comp_inj' _ _ ?_))⟩
  rw [← hW', ← hW']; exact huv


/-! ### Products of even-dimensional cubes (the paper's Remark 3.10 / Corollary 3.6(a)) -/

lemma inl_l (z : ι ⊕ κ → ZMod 2) (i : ι) : (z + e (Sum.inl i)) ∘ Sum.inl = z ∘ Sum.inl + e i := by
  funext a; simp only [Function.comp, Pi.add_apply, Pi.single_apply, Sum.inl.injEq]
lemma inl_r (z : ι ⊕ κ → ZMod 2) (i : ι) : (z + e (Sum.inl i)) ∘ Sum.inr = z ∘ Sum.inr := by
  funext a; simp [Function.comp, Pi.single_apply]
lemma inr_l (z : ι ⊕ κ → ZMod 2) (k : κ) : (z + e (Sum.inr k)) ∘ Sum.inl = z ∘ Sum.inl := by
  funext a; simp [Function.comp, Pi.single_apply]
lemma inr_r (z : ι ⊕ κ → ZMod 2) (k : κ) : (z + e (Sum.inr k)) ∘ Sum.inr = z ∘ Sum.inr + e k := by
  funext a; simp only [Function.comp, Pi.add_apply, Pi.single_apply, Sum.inr.injEq]

theorem am_sum (hι : Even (Fintype.card ι)) (hκ : Even (Fintype.card κ))
    (h1 : AM ι) (h2 : AM κ) : AM (ι ⊕ κ) := by
  obtain ⟨ℓ1, hℓ1, hW1⟩ := h1
  obtain ⟨ℓ2, hℓ2, hW2⟩ := h2
  let ℓ : (ι ⊕ κ → ZMod 2) → (ι ⊕ κ → ZMod 2) :=
    fun z => Sum.elim (ℓ1 (z ∘ Sum.inl)) (ℓ2 (z ∘ Sum.inr))
  have wl : ∀ z a, W ℓ z (Sum.inl a) = W ℓ1 (z ∘ Sum.inl) a := by
    intro z a
    simp only [W, Finset.sum_apply, Fintype.sum_sum_type, ℓ, Sum.elim_inl, inl_l, inr_l,
      Finset.sum_const, Finset.card_univ, even_nsmul hκ, add_zero]
  have wr : ∀ z a, W ℓ z (Sum.inr a) = W ℓ2 (z ∘ Sum.inr) a := by
    intro z a
    simp only [W, Finset.sum_apply, Fintype.sum_sum_type, ℓ, Sum.elim_inr, inl_r, inr_r,
      Finset.sum_const, Finset.card_univ, even_nsmul hι, zero_add]
  have split : ∀ u v : ι ⊕ κ → ZMod 2, u ∘ Sum.inl = v ∘ Sum.inl → u ∘ Sum.inr = v ∘ Sum.inr →
      u = v := by
    intro u v h1 h2; funext s
    cases s with
    | inl a => exact congrFun h1 a
    | inr b => exact congrFun h2 b
  refine ⟨ℓ, fun u v huv => split _ _ (hℓ1 ?_) (hℓ2 ?_), fun u v huv => split _ _ (hW1 ?_) (hW2 ?_)⟩
  · funext a; exact congrFun huv (Sum.inl a)
  · funext a; exact congrFun huv (Sum.inr a)
  · funext a; rw [← wl, ← wl, huv]
  · funext a; rw [← wr, ← wr, huv]

/-! ### Base cases `Q₄` and `Q₆` -/

def enc (d : ℕ) (n : ℕ) : Fin d → ZMod 2 := fun i => ((n / 2 ^ i.val % 2 : ℕ) : ZMod 2)
def dec {d : ℕ} (x : Fin d → ZMod 2) : ℕ := ∑ i : Fin d, (x i).val * 2 ^ i.val

def tab4 : List ℕ := [7,6,2,0,5,15,4,10,13,9,11,1,14,3,8,12]
def tab6 : List ℕ := [49,40,37,57,13,2,30,60,1,54,56,39,28,29,34,58,4,6,42,15,35,0,59,33,
  21,53,44,55,17,62,46,47,10,43,24,50,7,18,26,22,11,38,3,63,20,27,61,41,19,31,5,51,16,9,45,8,14,32,
  36,48,23,12,52,25]

def lab4 (x : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 := enc 4 (tab4.getD (dec x) 0)
def lab6 (x : Fin 6 → ZMod 2) : Fin 6 → ZMod 2 := enc 6 (tab6.getD (dec x) 0)

theorem am_four : AM (Fin 4) :=
  ⟨lab4, by unfold Function.Injective; decide +kernel,
    by unfold Function.Injective W; decide +kernel⟩

/-- The new case: `Q₆` is `ℤ₂⁶`-distance antimagic (Problem 3 of the paper). -/
theorem am_six : AM (Fin 6) :=
  ⟨lab6, by unfold Function.Injective; decide +kernel,
    by unfold Function.Injective W; decide +kernel⟩

/-! ### All dimensions -/

theorem am_even : ∀ d, Even d → 4 ≤ d → AM (Fin d)
  | d, hd, h4 => by
    by_cases h : d = 4
    · subst h; exact am_four
    by_cases h' : d = 6
    · subst h'; exact am_six
    have h8 : 8 ≤ d := by obtain ⟨k, rfl⟩ := hd; omega
    have ih := am_even (d - 4) (by obtain ⟨k, rfl⟩ := hd; exact ⟨k - 2, by omega⟩) (by omega)
    have hs := am_sum (by simpa using (show Even (d - 4) by obtain ⟨k, rfl⟩ := hd; exact ⟨k - 2, by omega⟩))
      (by simp; decide) ih am_four
    have := am_equiv finSumFinEquiv hs
    rwa [show d - 4 + 4 = d by omega] at this

/-- Classification in neighbour-sum form: `AM (Fin d) ↔ d ≠ 2`. -/
theorem am_iff (d : ℕ) : AM (Fin d) ↔ d ≠ 2 := by
  constructor
  · rintro h rfl; exact not_am_two h
  · intro h2
    rcases Nat.even_or_odd d with hd | hd
    · rcases Nat.lt_or_ge d 4 with hl | hl
      · interval_cases d
        all_goals first
          | exact ⟨id, Function.injective_id, fun x y _ => Subsingleton.elim x y⟩
          | exact absurd rfl h2
          | exact absurd hd (by decide)
      · exact am_even d hd hl
    · exact am_odd (Fin d) (by simpa using hd)

/-! ### The statement for the graph `Q_d` -/

/-- Adjacency in `Q_d`: the words differ in exactly one coordinate. -/
def Adj {d : ℕ} (x y : Fin d → ZMod 2) : Prop := (univ.filter (fun i => x i ≠ y i)).card = 1

instance {d : ℕ} : DecidableRel (@Adj d) := fun _ _ => by unfold Adj; infer_instance

/-- The hypercube graph `Q_d` on `ℤ₂^d`. -/
def Q (d : ℕ) : SimpleGraph (Fin d → ZMod 2) where
  Adj := Adj
  symm := ⟨fun x y h => by unfold Adj at *; simpa [ne_comm] using h⟩
  loopless := ⟨fun x h => by simp [Adj] at h⟩

instance {d : ℕ} : DecidableRel (Q d).Adj := inferInstanceAs (DecidableRel (@Adj d))

lemma ne_iff_succ (a b : ZMod 2) : a ≠ b ↔ b = a + 1 := by
  revert a b; decide

lemma adj_iff {d : ℕ} (x y : Fin d → ZMod 2) : Adj x y ↔ ∃ i, y = x + e i := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    have mem : ∀ j, x j ≠ y j ↔ j = i := by
      intro j
      have := congrArg (j ∈ ·) hi
      simpa using this
    refine ⟨i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simp [Pi.single_apply]; exact (ne_iff_succ _ _).mp ((mem j).mpr rfl)
    · have : ¬ x j ≠ y j := fun h' => hj ((mem j).mp h')
      push Not at this
      simp [Pi.single_apply, hj, this]
  · rintro ⟨i, rfl⟩
    unfold Adj
    have : univ.filter (fun j => x j ≠ (x + e i) j) = {i} := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [Pi.single_apply, ne_iff_succ]
      · simp [Pi.single_apply, hj]
    rw [this, Finset.card_singleton]

lemma nbr_sum {d : ℕ} (ℓ : (Fin d → ZMod 2) → (Fin d → ZMod 2)) (x : Fin d → ZMod 2) :
    ∑ y ∈ univ.filter (fun y => (Q d).Adj x y), ℓ y = W ℓ x := by
  have hset : univ.filter (fun y => (Q d).Adj x y) = univ.image (fun i => x + e i) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    change Adj x y ↔ _
    rw [adj_iff]; constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
  rw [hset, Finset.sum_image]
  · rfl
  · intro i _ j _ hij
    have h := congrFun (add_left_cancel hij) i
    by_contra hne
    simp [Pi.single_apply, hne] at h

/-- `Q_d` is `ℤ₂^d`-distance antimagic: a bijective labelling `ℓ` of the vertices by `ℤ₂^d`
whose neighbourhood sums are pairwise distinct. -/
def DistanceAntimagic (d : ℕ) : Prop :=
  ∃ ℓ : (Fin d → ZMod 2) → (Fin d → ZMod 2), Function.Bijective ℓ ∧
    Function.Injective (fun x => ∑ y ∈ univ.filter (fun y => (Q d).Adj x y), ℓ y)

/-- **Headline.** For every `d`, `Q_d` is `ℤ₂^d`-distance antimagic iff `d ≠ 2`.
(Odd `d` and `d ≡ 0 mod 4` are in the paper; `Q₆`, its Problem 3, is `am_six`.) -/
theorem classification (d : ℕ) : DistanceAntimagic d ↔ d ≠ 2 := by
  rw [← am_iff]
  have hfun : ∀ ℓ : (Fin d → ZMod 2) → (Fin d → ZMod 2),
      (fun x => ∑ y ∈ univ.filter (fun y => (Q d).Adj x y), ℓ y) = W ℓ :=
    fun ℓ => funext (nbr_sum ℓ)
  constructor
  · rintro ⟨ℓ, hb, hi⟩; exact ⟨ℓ, hb.1, by rwa [hfun] at hi⟩
  · rintro ⟨ℓ, hi, hw⟩
    exact ⟨ℓ, Finite.injective_iff_bijective.mp hi, by rwa [hfun]⟩

/-- Problem 3 of the paper, in graph form. -/
theorem q6_distance_antimagic : DistanceAntimagic 6 := (classification 6).mpr (by decide)

end HypercubeAM

#print axioms HypercubeAM.classification
#print axioms HypercubeAM.q6_distance_antimagic
