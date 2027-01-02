import Mathlib

namespace EQ
open Finset

/-- Counting slots `(v, j, r)` with `j ≠ c v` and (`j ∈ C` or `v ∈ W`). -/
lemma card_slots {P : Type} [Fintype P] [DecidableEq P] {t K : ℕ} (c : P → Fin t)
    (C : Finset (Fin t)) (W : Finset P) :
    #(univ.filter (fun x : P × Fin t × Fin K => c x.1 ≠ x.2.1 ∧ (x.2.1 ∈ C ∨ x.1 ∈ W))) =
      ∑ v, (if v ∈ W then (t - 1) * K else #(C.erase (c v)) * K) := by
  rw [card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Fintype.sum_prod_type]
  rw [show (∑ j : Fin t, ∑ _r : Fin K,
      (if c (v, j, _r).1 ≠ (v, j, _r).2.1 ∧ ((v, j, _r).2.1 ∈ C ∨ (v, j, _r).1 ∈ W) then 1 else 0))
      = ∑ j : Fin t, (if c v ≠ j ∧ (j ∈ C ∨ v ∈ W) then K else 0) from
    Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  split_ifs with hv
  · have : (univ.filter (fun j : Fin t => c v ≠ j ∧ (j ∈ C ∨ v ∈ W))) = univ.erase (c v) := by
      ext j; simp [hv, eq_comm]
    rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  · have : (univ.filter (fun j : Fin t => c v ≠ j ∧ (j ∈ C ∨ v ∈ W))) = C.erase (c v) := by
      ext j; simp [hv, eq_comm, and_comm]
    rw [this]

/-- Transportation lemma (Gale's condition), proved with Hall's theorem. -/
lemma transport {P : Type} [Fintype P] [DecidableEq P] {t K m : ℕ} (c : P → Fin t)
    (y : Fin t → ℕ) (hm : m ≤ (t - 1) * K) (hsum : ∑ j, y j = m * Fintype.card P)
    (hgale : ∀ C : Finset (Fin t), ∑ j ∈ C, y j ≤ ∑ v, min m (K * #(C.erase (c v)))) :
    ∃ μ : P → Fin t → ℕ, (∀ v, μ v (c v) = 0) ∧ (∀ v j, μ v j ≤ K) ∧
      (∀ v, ∑ j, μ v j = m) ∧ (∀ j, ∑ v, μ v j = y j) := by
  classical
  set d := (t - 1) * K - m with hd
  let ι := ((j : Fin t) × Fin (y j)) ⊕ (P × Fin d)
  let α := P × Fin t × Fin K
  let T : ι → Finset α := fun x => match x with
    | Sum.inl σ => univ.filter (fun s : α => s.2.1 = σ.1 ∧ c s.1 ≠ s.2.1)
    | Sum.inr w => univ.filter (fun s : α => s.1 = w.1 ∧ c s.1 ≠ s.2.1)
  have hall : ∀ s : Finset ι, #s ≤ #(s.biUnion T) := by
    intro s
    let C : Finset (Fin t) := univ.filter (fun j => ∃ e, Sum.inl ⟨j, e⟩ ∈ s)
    let W : Finset P := univ.filter (fun v => ∃ e, Sum.inr (v, e) ∈ s)
    -- upper bound on #s
    have hs : #s ≤ ∑ j ∈ C, y j + #W * d := by
      have hsub : s ⊆ (C.sigma (fun j => (univ : Finset (Fin (y j))))).map
          ⟨Sum.inl, Sum.inl_injective⟩ ∪ (W ×ˢ (univ : Finset (Fin d))).map
          ⟨Sum.inr, Sum.inr_injective⟩ := by
        intro x hx
        rcases x with ⟨j, e⟩ | ⟨v, e⟩
        · apply mem_union_left; simp only [mem_map, mem_sigma, mem_univ, and_true]
          exact ⟨⟨j, e⟩, by simp only [C, mem_filter, mem_univ, true_and]; exact ⟨e, hx⟩, rfl⟩
        · apply mem_union_right; simp only [mem_map, mem_product, mem_univ, and_true]
          exact ⟨(v, e), by simp only [W, mem_filter, mem_univ, true_and]; exact ⟨e, hx⟩, rfl⟩
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      simp [card_sigma, card_product]
    -- lower bound on the neighbourhood
    have hN : univ.filter (fun x : α => c x.1 ≠ x.2.1 ∧ (x.2.1 ∈ C ∨ x.1 ∈ W)) ⊆ s.biUnion T := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      obtain ⟨hne, hx⟩ := hx
      rw [mem_biUnion]
      rcases hx with hC | hW
      · simp only [C, mem_filter, mem_univ, true_and] at hC
        obtain ⟨e, he⟩ := hC
        exact ⟨_, he, by simp [T, hne]⟩
      · simp only [W, mem_filter, mem_univ, true_and] at hW
        obtain ⟨e, he⟩ := hW
        exact ⟨_, he, by simp [T, hne]⟩
    have h2 := card_le_card hN
    rw [card_slots] at h2
    refine hs.trans (le_trans ?_ h2)
    have hg := hgale C
    have hsplit : ∑ v, min m (K * #(C.erase (c v))) ≤
        ∑ v, (if v ∈ W then m else #(C.erase (c v)) * K) := by
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · exact min_le_left _ _
      · rw [mul_comm]; exact min_le_right _ _
    have hW2 : #W * d + ∑ v, (if v ∈ W then m else #(C.erase (c v)) * K) =
        ∑ v, (if v ∈ W then (t - 1) * K else #(C.erase (c v)) * K) := by
      have e1 : ∀ v, (if v ∈ W then (t - 1) * K else #(C.erase (c v)) * K) =
          (if v ∈ W then d else 0) + (if v ∈ W then m else #(C.erase (c v)) * K) := by
        intro v; split_ifs <;> omega
      rw [Finset.sum_congr rfl (fun v _ => e1 v), Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      congr 2; ext v; simp
    omega
  obtain ⟨f, hfinj, hfT⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective T).mp hall
  let μ : P → Fin t → ℕ := fun v j => #(univ.filter (fun e : Fin (y j) => (f (Sum.inl ⟨j, e⟩)).1 = v))
  have hfl : ∀ j e, (f (Sum.inl ⟨j, e⟩)).2.1 = j ∧ c (f (Sum.inl ⟨j, e⟩)).1 ≠ j := by
    intro j e; have := hfT (Sum.inl ⟨j, e⟩); simp only [T, mem_filter, mem_univ, true_and] at this
    obtain ⟨h1, h2⟩ := this; rw [h1] at h2; exact ⟨h1, h2⟩
  have hfr : ∀ v e, (f (Sum.inr (v, e))).1 = v ∧ c v ≠ (f (Sum.inr (v, e))).2.1 := by
    intro v e; have := hfT (Sum.inr (v, e)); simp only [T, mem_filter, mem_univ, true_and] at this
    obtain ⟨h1, h2⟩ := this; rw [h1] at h2; exact ⟨h1, h2⟩
  have hcol : ∀ j, ∑ v, μ v j = y j := by
    intro j
    simp only [μ]
    rw [← card_eq_sum_card_fiberwise (f := fun e : Fin (y j) => (f (Sum.inl ⟨j, e⟩)).1)
      (fun _ _ => mem_univ _), card_univ, Fintype.card_fin]
  have hle : ∀ v, ∑ j, μ v j ≤ m := by
    intro v
    let S1 : Finset ι := (univ.sigma (fun j => univ.filter
      (fun e : Fin (y j) => (f (Sum.inl ⟨j, e⟩)).1 = v))).map ⟨Sum.inl, Sum.inl_injective⟩
    let S2 : Finset ι := ((univ : Finset (Fin d)).map ⟨fun e => (v, e), fun a b h => by
      simpa using h⟩).map ⟨Sum.inr, Sum.inr_injective⟩
    have hdisj : Disjoint S1 S2 := by
      rw [disjoint_left]; intro x h1 h2
      simp only [S1, S2, mem_map] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; cases h
    have hinj : Set.InjOn f ↑(S1 ∪ S2) := fun a _ b _ h => hfinj h
    have hmaps : ∀ x ∈ S1 ∪ S2, f x ∈ univ.filter (fun s : α => s.1 = v ∧ c s.1 ≠ s.2.1) := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and]
      rcases mem_union.mp hx with h | h
      · simp only [S1, mem_map, mem_sigma, mem_univ, mem_filter, true_and] at h
        obtain ⟨⟨j, e⟩, he, rfl⟩ := h
        refine ⟨he, ?_⟩
        simp only [Function.Embedding.coeFn_mk]
        rw [(hfl j e).1]; exact (hfl j e).2
      · simp only [S2, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk] at h
        obtain ⟨_, ⟨e, rfl⟩, rfl⟩ := h
        show (f (Sum.inr (v, e))).1 = v ∧ c (f (Sum.inr (v, e))).1 ≠ (f (Sum.inr (v, e))).2.1
        exact ⟨(hfr v e).1, by rw [(hfr v e).1]; exact (hfr v e).2⟩
    have hcard := card_le_card_of_injOn f hmaps hinj
    rw [card_union_of_disjoint hdisj] at hcard
    have hslots : #(univ.filter (fun s : α => s.1 = v ∧ c s.1 ≠ s.2.1)) = (t - 1) * K := by
      have := card_slots (K := K) c ∅ {v}
      rw [Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)] at this
      simp only [mem_singleton, if_true] at this
      rw [← this]; congr 1; ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton,
        Finset.notMem_empty, false_or]; constructor
      · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩
      · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
    have h1 : #S1 = ∑ j, μ v j := by simp [S1, card_sigma, μ]
    have h2 : #S2 = d := by simp [S2]
    omega
  have hrow : ∀ v, ∑ j, μ v j = m := by
    have htot : ∑ v, ∑ j, μ v j = ∑ v : P, m := by
      rw [Finset.sum_comm]; simp only [hcol, hsum, Finset.sum_const, card_univ, smul_eq_mul, mul_comm]
    intro v
    exact (Finset.sum_eq_sum_iff_of_le (fun v _ => hle v)).mp htot v (mem_univ _)
  refine ⟨μ, ?_, ?_, hrow, hcol⟩
  · intro v
    simp only [μ]
    rw [card_eq_zero, filter_eq_empty_iff]
    intro e _ h
    exact (hfl (c v) e).2 (by rw [h])
  · intro v j
    simp only [μ]
    have hinj : Set.InjOn (fun e : Fin (y j) => (f (Sum.inl ⟨j, e⟩)).2.2)
        ↑(univ.filter (fun e : Fin (y j) => (f (Sum.inl ⟨j, e⟩)).1 = v)) := by
      intro a ha b hb h
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha hb
      have : f (Sum.inl ⟨j, a⟩) = f (Sum.inl ⟨j, b⟩) :=
        Prod.ext (ha.trans hb.symm) (Prod.ext ((hfl j a).1.trans (hfl j b).1.symm) h)
      have := hfinj this
      injection this with h'
      exact eq_of_heq (Sigma.mk.inj h').2
    have := card_le_card_of_injOn _ (fun e _ => mem_univ _) hinj
    simpa using this
end EQ
