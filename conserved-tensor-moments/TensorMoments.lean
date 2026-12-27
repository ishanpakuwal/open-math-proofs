import Mathlib

/-!
# Low moments of a conserved symmetric tensor vanish

C. Schwartz, "A conjecture about conserved symmetric tensors", arXiv:1206.2594 (2012).
-/

open MeasureTheory Multiset

namespace TensorMoments

variable {ι : Type*} [DecidableEq ι]

/-- The algebraic core.  `M u v` stands for the moment with coordinates `u` and tensor indices `v`. -/
theorem core (m : ℕ) : ∀ (r : ℕ), m < r → ∀ M : Multiset ι → Multiset ι → ℝ,
    (∀ u v, card u = m + 1 → card v + 1 = r →
      (u.map fun j => M (u.erase j) (j ::ₘ v)).sum = 0) →
    ∀ u v, card u = m → card v = r → M u v = 0 := by
  induction m with
  | zero =>
    intro r hr M h u v hu hv
    obtain ⟨p, v, rfl⟩ : ∃ p v', v = p ::ₘ v' := by
      obtain ⟨p, hp⟩ := card_pos_iff_exists_mem.1 (hv ▸ hr)
      exact ⟨p, v.erase p, (cons_erase hp).symm⟩
    have := h {p} v (by simp) (by simpa using hv)
    rw [card_eq_zero] at hu
    subst hu
    simpa using this
  | succ m ih =>
    intro r hr M h u v hu hv
    have ex : ∀ p q u' v', card u' = m → card v' + 1 = r →
        M (p ::ₘ u') (q ::ₘ v') = M (q ::ₘ u') (p ::ₘ v') := by
      intro p q u' v' hu' hv'
      have := ih (r - 1) (by omega)
        (fun a b => M (p ::ₘ a) (q ::ₘ b) - M (q ::ₘ a) (p ::ₘ b)) ?_ u' v' hu' (by omega)
      · exact sub_eq_zero.1 this
      intro B b hB hb
      have key : ∀ p q : ι, M B (p ::ₘ q ::ₘ b) +
          (B.map fun j => M (p ::ₘ B.erase j) (q ::ₘ j ::ₘ b)).sum = 0 := by
        intro p q
        have h1 := h (p ::ₘ B) (q ::ₘ b) (by simp [hB]) (by simp; omega)
        rw [map_cons, sum_cons, erase_cons_head] at h1
        rw [← h1]
        congr 2
        refine map_congr rfl fun j hj => ?_
        rw [cons_swap q j]
        congr 1
        by_cases hpj : p = j
        · subst hpj; rw [erase_cons_head, cons_erase hj]
        · rw [erase_cons_tail _ (by simpa using hpj)]
      have h1 := key p q
      have h2 := key q p
      rw [cons_swap q p] at h2
      rw [sum_map_sub]
      linarith
    obtain ⟨p, v, rfl⟩ : ∃ p v', v = p ::ₘ v' := by
      obtain ⟨p, hp⟩ := card_pos_iff_exists_mem.1 (hv ▸ (by omega : 0 < r))
      exact ⟨p, v.erase p, (cons_erase hp).symm⟩
    rw [card_cons] at hv
    have h1 := h (p ::ₘ u) v (by simp [hu]) hv
    have h2 : ((p ::ₘ u).map fun j => M ((p ::ₘ u).erase j) (j ::ₘ v)) =
        (p ::ₘ u).map fun _ => M u (p ::ₘ v) := by
      refine map_congr rfl fun j hj => ?_
      by_cases hpj : p = j
      · subst hpj; rw [erase_cons_head]
      · have hj' : j ∈ u := by
          rcases mem_cons.1 hj with h | h
          · exact absurd h.symm hpj
          · exact h
        rw [erase_cons_tail _ (by simpa using hpj),
          ex p j _ v (by rw [card_erase_of_mem hj', hu]; rfl) hv, cons_erase hj']
    rw [h2, map_const', sum_replicate, nsmul_eq_mul] at h1
    rcases mul_eq_zero.1 h1 with h3 | h3
    · simp at h3; norm_cast at h3
    · exact h3

variable [Fintype ι]

/-- The monomial `x_{u₁} ⋯ x_{u_m}`. -/
noncomputable def mon (u : Multiset ι) (x : EuclideanSpace ℝ ι) : ℝ := (u.map fun j => x j).prod

theorem hasFDerivAt_mon (u : Multiset ι) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (mon u)
      (u.map fun j => mon (u.erase j) x • (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ)).sum
      x := by
  have := HasFDerivAt.multiset_prod (𝕜 := ℝ) (u := u)
    (g := fun j (x : EuclideanSpace ℝ ι) => x j)
    (g' := fun j => (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ)) (x := x)
    (fun j _ => (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt)
  exact this

theorem fderiv_mon (u : Multiset ι) (x : EuclideanSpace ℝ ι) (i : ι) :
    fderiv ℝ (mon u) x (EuclideanSpace.single i 1) =
      (u.map fun j => mon (u.erase j) x * if j = i then 1 else 0).sum := by
  rw [(hasFDerivAt_mon u x).fderiv]
  have := map_multiset_sum (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))
    (u.map fun j => mon (u.erase j) x • (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ))
  rw [Multiset.map_map] at this
  refine this.trans (congrArg _ (map_congr rfl fun j _ => ?_))
  simp

omit [Fintype ι] in
/-- Two words with the same letters differ by a permutation of the places. -/
theorem exists_perm {r : ℕ} (w w' : Fin r → ι)
    (h : (Finset.univ.val.map w) = Finset.univ.val.map w') :
    ∃ σ : Equiv.Perm (Fin r), w' = w ∘ σ := by
  have hc : ∀ a, Fintype.card {i // w' i = a} = Fintype.card {i // w i = a} := by
    intro a
    have := congrArg (Multiset.count a) h
    rw [count_map, count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_def, Finset.card_def,
      Finset.filter_val, Finset.filter_val]
    simpa [eq_comm] using this.symm
  let e : ∀ a, {i // w' i = a} ≃ {i // w i = a} := fun a => Fintype.equivOfCardEq (hc a)
  refine ⟨(Equiv.sigmaFiberEquiv w').symm.trans ((Equiv.sigmaCongrRight e).trans
    (Equiv.sigmaFiberEquiv w)), ?_⟩
  funext i
  exact ((e (w' i) ⟨i, rfl⟩).2).symm

/-- **Schwartz's conjecture.**  Let `T` be a symmetric tensor field of rank `s + 1` on `ℝ^n`, every
component differentiable, conserved, and small enough at infinity that its products with monomials,
and those of its first derivatives, are integrable.  Then every moment of `T` with fewer coordinates
than its rank vanishes.  No condition on the dimension is needed. -/
theorem moment_eq_zero {s m : ℕ} (hm : m < s + 1)
    (T : (Fin (s + 1) → ι) → EuclideanSpace ℝ ι → ℝ)
    (symm : ∀ w (σ : Equiv.Perm (Fin (s + 1))), T (w ∘ σ) = T w)
    (diff : ∀ w, Differentiable ℝ (T w))
    (int : ∀ (k : ℕ) (u : Fin k → ι) w, Integrable fun x => (∏ j, x (u j)) * T w x)
    (int' : ∀ (k : ℕ) (u : Fin k → ι) w i, Integrable fun x =>
      (∏ j, x (u j)) * fderiv ℝ (T w) x (EuclideanSpace.single i 1))
    (cons : ∀ (w : Fin s → ι) x,
      ∑ i, fderiv ℝ (T (Fin.cons i w)) x (EuclideanSpace.single i 1) = 0)
    (u : Fin m → ι) (w : Fin (s + 1) → ι) :
    ∫ x, (∏ j, x (u j)) * T w x = 0 := by
  classical
  -- words as multisets
  let L : ∀ {k : ℕ}, (Fin k → ι) → Multiset ι := fun w => Finset.univ.val.map w
  have Lsurj : ∀ (k : ℕ) (v : Multiset ι), card v = k → ∃ w : Fin k → ι, L w = v := by
    intro k v hv
    subst hv
    induction v using Quotient.inductionOn with
    | h l =>
      refine ⟨l.get, ?_⟩
      simp [L, Fin.univ_val_map]
  have monL : ∀ (k : ℕ) (u : Fin k → ι) x, mon (L u) x = ∏ j, x (u j) := by
    intro k u x
    simp only [mon, L, Finset.prod, Multiset.map_map, Function.comp_def]
  have Lcons : ∀ i (w : Fin s → ι), L (Fin.cons i w : Fin (s + 1) → ι) = i ::ₘ L w := by
    intro i w
    simp [L, Fin.univ_val_map, List.ofFn_succ]
  let S : Multiset ι → EuclideanSpace ℝ ι → ℝ := fun v =>
    if h : ∃ w : Fin (s + 1) → ι, L w = v then T h.choose else 0
  have SL : ∀ w : Fin (s + 1) → ι, S (L w) = T w := by
    intro w
    have h : ∃ w' : Fin (s + 1) → ι, L w' = L w := ⟨w, rfl⟩
    simp only [S, dite_eq_left h]
    obtain ⟨σ, hσ⟩ := exists_perm w h.choose h.choose_spec.symm
    rw [hσ, symm]
  have intM : ∀ (u : Multiset ι) w, Integrable fun x => mon u x * T w x := by
    intro u w
    obtain ⟨u', hu'⟩ := Lsurj _ u rfl
    rw [← hu']
    simpa only [monL] using int _ u' w
  have intM' : ∀ (u : Multiset ι) w i, Integrable fun x =>
      mon u x * fderiv ℝ (T w) x (EuclideanSpace.single i 1) := by
    intro u w i
    obtain ⟨u', hu'⟩ := Lsurj _ u rfl
    rw [← hu']
    simpa only [monL] using int' _ u' w i
  have main := core m (s + 1) hm (fun u v => ∫ x, mon u x * S v x) ?_ (L u) (L w)
    (by simp [L]) (by simp [L])
  · simpa only [monL, SL] using main
  intro u v _ hv
  obtain ⟨w, rfl⟩ := Lsurj s v (by omega)
  simp only [← Lcons, SL]
  -- the derivative of a monomial times a component
  have dm : ∀ i (w' : Fin (s + 1) → ι) x,
      fderiv ℝ (mon u) x (EuclideanSpace.single i 1) * T w' x =
        (u.map fun j => (if j = i then 1 else 0) * (mon (u.erase j) x * T w' x)).sum := by
    intro i w' x
    rw [fderiv_mon, ← sum_map_mul_right]
    exact congrArg _ (map_congr rfl fun j _ => by ring)
  have intS : ∀ (t : Multiset ι) (F : ι → EuclideanSpace ℝ ι → ℝ), (∀ j, Integrable (F j)) →
      Integrable (fun x => (t.map fun j => F j x).sum) ∧
        ∫ x, (t.map fun j => F j x).sum = (t.map fun j => ∫ x, F j x).sum := by
    intro t F hF
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [map_cons, sum_cons]
      exact ⟨(hF a).add ih.1, by rw [integral_add (hF a) ih.1, ih.2]⟩
  have dint : ∀ i (w' : Fin (s + 1) → ι),
      Integrable (fun x => fderiv ℝ (mon u) x (EuclideanSpace.single i 1) * T w' x) ∧
      ∫ x, fderiv ℝ (mon u) x (EuclideanSpace.single i 1) * T w' x =
        (u.map fun j => (if j = i then 1 else 0) * ∫ x, mon (u.erase j) x * T w' x).sum := by
    intro i w'
    simp only [dm]
    have := intS u (fun j x => (if j = i then 1 else 0) * (mon (u.erase j) x * T w' x))
      (fun j => (intM _ _).const_mul _)
    refine ⟨this.1, this.2.trans ?_⟩
    simp only [integral_const_mul]
  have ibp : ∀ i, ∫ x, mon u x *
      fderiv ℝ (T (Fin.cons i w)) x (EuclideanSpace.single i 1) =
      - (u.map fun j => (if j = i then 1 else 0) *
        ∫ x, mon (u.erase j) x * T (Fin.cons i w) x).sum := by
    intro i
    rw [← (dint i _).2]
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (dint i _).1 (intM' _ _ _)
      (intM _ _) (fun x _ => (hasFDerivAt_mon u x).differentiableAt) (fun x _ => diff _ x)
  have h0 : ∑ i, ∫ x, mon u x *
      fderiv ℝ (T (Fin.cons i w)) x (EuclideanSpace.single i 1) = 0 := by
    rw [← integral_finsetSum _ (fun i _ => intM' _ _ _)]
    simp only [← Finset.mul_sum, cons, mul_zero, integral_zero]
  simp only [ibp, Finset.sum_neg_distrib, neg_eq_zero] at h0
  have h1 := (sum_map_sum_map (Finset.univ : Finset ι).val u (f := fun i j =>
    (if j = i then (1 : ℝ) else 0) * ∫ x, mon (u.erase j) x * T (Fin.cons i w) x)).symm.trans h0
  rw [← h1]
  refine congrArg _ (map_congr rfl fun j _ => ?_)
  change _ = ∑ i, (if j = i then (1 : ℝ) else 0) * ∫ x, mon (u.erase j) x * T (Fin.cons i w) x
  simp

/-- The case of a source of finite extent: continuously differentiable components that vanish
outside a bounded region.  Here nothing has to be assumed about integrals. -/
theorem moment_eq_zero_of_hasCompactSupport {s m : ℕ} (hm : m < s + 1)
    (T : (Fin (s + 1) → ι) → EuclideanSpace ℝ ι → ℝ)
    (symm : ∀ w (σ : Equiv.Perm (Fin (s + 1))), T (w ∘ σ) = T w)
    (diff : ∀ w, ContDiff ℝ 1 (T w)) (supp : ∀ w, HasCompactSupport (T w))
    (cons : ∀ (w : Fin s → ι) x,
      ∑ i, fderiv ℝ (T (Fin.cons i w)) x (EuclideanSpace.single i 1) = 0)
    (u : Fin m → ι) (w : Fin (s + 1) → ι) :
    ∫ x, (∏ j, x (u j)) * T w x = 0 := by
  have hc : ∀ (k : ℕ) (u : Fin k → ι), Continuous fun x : EuclideanSpace ℝ ι => ∏ j, x (u j) :=
    fun k u => by fun_prop
  refine moment_eq_zero hm T symm (fun w => (diff w).differentiable (by simp)) ?_ ?_ cons u w
  · intro k u w
    exact ((hc k u).mul (diff w).continuous).integrable_of_hasCompactSupport (supp w).mul_left
  · intro k u w i
    have h1 : Continuous fun x => fderiv ℝ (T w) x (EuclideanSpace.single i 1) :=
      ((diff w).continuous_fderiv (by simp)).clm_apply continuous_const
    exact ((hc k u).mul h1).integrable_of_hasCompactSupport
      ((supp w).fderiv_apply ℝ _).mul_left

end TensorMoments

#print axioms TensorMoments.moment_eq_zero
#print axioms TensorMoments.moment_eq_zero_of_hasCompactSupport
