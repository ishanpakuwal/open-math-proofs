import MQ.Order
open Finset SimpleGraph

namespace MQ

section Full
variable {s n d : ℕ} [NeZero d] (hs : 2 ≤ s) (hn : 1 ≤ n) (hd : d = (s-1)*n)
variable {S : Finset ℕ} {k : ℕ}

include hd in
lemma dvd_d : (s-1) ∣ d := by rw [hd]; exact dvd_mul_right _ _

lemma enc_inl_fst (x : ZMod d) : (enc hs hn hd (Sum.inl x)).1.val < s - 1 := by
  simp only [enc]; exact Nat.mod_lt _ (by omega)

lemma enc_inr_fst (a : ℕ) : (enc hs hn hd (Sum.inr a)).1.val = s - 1 := by
  simp [enc]

lemma enc_inr_eq (v : Fin s × Fin n) (hv : v.1.val = s - 1) : enc hs hn hd (Sum.inr v.2.val) = v := by
  ext
  · simp [enc, hv]
  · simp [enc, Nat.mod_eq_of_lt v.2.isLt]

lemma enc_inl_surj (v : Fin s × Fin n) (hv : v.1.val < s - 1) :
    ∃ x : ZMod d, enc hs hn hd (Sum.inl x) = v := by
  have h2 := v.2.isLt
  have hN : v.2.val * (s-1) + v.1.val < d := by
    rw [hd]
    have : v.2.val * (s-1) + (s-1) ≤ n * (s-1) := by
      have := Nat.mul_le_mul_right (s-1) (show v.2.val + 1 ≤ n by omega)
      rw [add_mul, one_mul] at this; exact this
    rw [mul_comm (s-1)]; omega
  refine ⟨((v.2.val * (s-1) + v.1.val : ℕ) : ZMod d), ?_⟩
  have hval : (((v.2.val * (s-1) + v.1.val : ℕ) : ZMod d)).val = v.2.val * (s-1) + v.1.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hN]
  ext
  · simp only [enc, hval]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  · simp only [enc, hval]
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, add_zero]

/-- the castHom into `ZMod (s-1)` -/
lemma part_ne_of (hsv : ∀ v ∈ S, ¬ (s-1) ∣ v) {v0 : ℕ} (hv0 : v0 ∈ S) (x y : ZMod d)
    (hxy : x - y = ((v0 : ℕ) : ZMod d)) :
    (enc hs hn hd (Sum.inl x)).1 ≠ (enc hs hn hd (Sum.inl y)).1 := by
  intro h
  rw [enc_part_eq_iff] at h
  have : ZMod.castHom (dvd_d hd) (ZMod (s-1)) ((v0 : ℕ) : ZMod d) = 0 := by
    rw [← hxy, map_sub, h, sub_self]
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at this
  exact hsv v0 hv0 this

include hs hn in
lemma edge_adj (hG : Good (d := d) (n := n) S k) (hsv : ∀ v ∈ S, ¬ (s-1) ∣ v) (t : ZMod d)
    {p : ℕ} (hp : p < k) : edge hs hn hd S t p ∈ (completeEquipartiteGraph s n).edgeSet := by
  unfold edge
  rw [mem_edgeSet, completeEquipartiteGraph_adj]
  by_cases hpair : IsPair S p
  · simp only [Rt, Lf, sh, if_pos hpair]
    apply part_ne_of hs hn hd hsv hpair
    push_cast; ring
  · simp only [Rt, Lf, sh, if_neg hpair]
    intro h
    have h1 := enc_inl_fst hs hn hd (p + t)
    have h2 := enc_inr_fst hs hn hd (p - lb S p)
    rw [h] at h1; omega

lemma mem_theList (t : ZMod d) {p : ℕ} (hp : p < k) :
    edge hs hn hd S t p ∈ theList hs hn hd S k := by
  unfold theList
  rw [List.mem_ofFn]
  have ht := ZMod.val_lt t
  have hlt : t.val * k + p < d * k := by
    have := Nat.mul_le_mul_right k (show t.val + 1 ≤ d by omega)
    rw [add_mul, one_mul] at this; omega
  refine ⟨⟨t.val * k + p, hlt⟩, ?_⟩
  simp only
  have hk : 0 < k := by omega
  rw [show (t.val * k + p) / k = t.val by
        rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hp, add_zero],
      show (t.val * k + p) % k = p by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp],
      ZMod.natCast_zmod_val]

include hs hn hd in
lemma cover_edge (hG : Good (d := d) (n := n) S k)
    (hb : ∀ D, 0 < D → D < d → ¬ (s-1) ∣ D → D ∈ S ∨ d - D ∈ S)
    (v w : Fin s × Fin n) (hvw : v.1 ≠ w.1) :
    ∃ t : ZMod d, ∃ p < k, edge hs hn hd S t p = s(v, w) ∨ edge hs hn hd S t p = s(w, v) := by
  -- infinity case, as a reusable claim
  have hinf : ∀ a b : Fin s × Fin n, a.1.val = s - 1 → b.1.val < s - 1 →
      ∃ t : ZMod d, ∃ p < k, edge hs hn hd S t p = s(b, a) := by
    intro a b ha hb'
    obtain ⟨y, hy⟩ := enc_inl_surj hs hn hd b hb'
    have hlbk := hG.lbk
    have hnk := hG.hnk
    have ha2 := a.2.isLt
    obtain ⟨p, hpk, hnp, hpa⟩ := cover_inf (S := S) k (a := a.2.val) (by omega)
    refine ⟨y - p, p, hpk, ?_⟩
    unfold edge
    simp only [Rt, Lf, sh, if_neg hnp, hpa]
    rw [enc_inr_eq hs hn hd a ha, show ((p : ℕ) : ZMod d) + (y - p) = y by ring, hy]
  have hv := v.1.isLt
  have hw := w.1.isLt
  by_cases hv1 : v.1.val = s - 1
  · have hw1 : w.1.val < s - 1 := by
      have : w.1.val ≠ v.1.val := fun h => hvw (Fin.ext h.symm)
      omega
    obtain ⟨t, p, hp, he⟩ := hinf v w hv1 hw1
    exact ⟨t, p, hp, Or.inr he⟩
  by_cases hw1 : w.1.val = s - 1
  · obtain ⟨t, p, hp, he⟩ := hinf w v hw1 (by omega)
    exact ⟨t, p, hp, Or.inl he⟩
  obtain ⟨x, hx⟩ := enc_inl_surj hs hn hd v (by omega)
  obtain ⟨y, hy⟩ := enc_inl_surj hs hn hd w (by omega)
  set δ := x - y with hδ
  have hδ0 : δ ≠ 0 := by
    intro h0
    have : x = y := sub_eq_zero.mp h0
    apply hvw; rw [← hx, ← hy, this]
  have hD0 : 0 < δ.val := by
    rcases Nat.eq_zero_or_pos δ.val with h | h
    · exact absurd ((ZMod.val_eq_zero δ).mp h) hδ0
    · exact h
  have hDd := ZMod.val_lt δ
  have hndvd : ¬ (s-1) ∣ δ.val := by
    intro hdv
    apply hvw
    rw [← hx, ← hy]
    have hc : ZMod.castHom (dvd_d hd) (ZMod (s-1)) δ = 0 := by
      rw [← ZMod.natCast_zmod_val δ, map_natCast, ZMod.natCast_eq_zero_iff]; exact hdv
    rw [hδ, map_sub, sub_eq_zero] at hc
    exact (enc_part_eq_iff hs hn hd x y).mpr hc
  have hδv : ((δ.val : ℕ) : ZMod d) = δ := ZMod.natCast_zmod_val δ
  rcases hb δ.val hD0 hDd hndvd with hS | hS
  · obtain ⟨p, hpk, hpp, hpv⟩ := cover_S hG.h0 hG.hc hG.hsub k hG.hcard hS
    refine ⟨x - p, p, hpk, Or.inl ?_⟩
    unfold edge
    simp only [Rt, Lf, sh, if_pos hpp]
    have e1 : ((p : ℕ) : ZMod d) + (x - p) = x := by ring
    have e2 : -((lb S p + 1 : ℕ) : ZMod d) + (x - p) = y := by
      have : ((p + lb S p + 1 : ℕ) : ZMod d) = δ := by rw [hpv, hδv]
      push_cast at this ⊢
      linear_combination -this + hδ
    rw [e1, e2, hx, hy]
  · obtain ⟨p, hpk, hpp, hpv⟩ := cover_S hG.h0 hG.hc hG.hsub k hG.hcard hS
    refine ⟨y - p, p, hpk, Or.inr ?_⟩
    unfold edge
    simp only [Rt, Lf, sh, if_pos hpp]
    have e1 : ((p : ℕ) : ZMod d) + (y - p) = y := by ring
    have e2 : -((lb S p + 1 : ℕ) : ZMod d) + (y - p) = x := by
      have : ((p + lb S p + 1 : ℕ) : ZMod d) = -δ := by
        rw [hpv, Nat.cast_sub hDd.le, ZMod.natCast_self, hδv, zero_sub]
      push_cast at this ⊢
      linear_combination -this - hδ
    rw [e1, e2, hx, hy]

omit [NeZero d] in
include hs hd in
lemma card_edges (hk : 2 * k = s * n) :
    #(completeEquipartiteGraph s n).edgeFinset = d * k := by
  have hsum := sum_degrees_eq_twice_card_edges (completeEquipartiteGraph s n)
  have hdeg : ∀ v : Fin s × Fin n, (completeEquipartiteGraph s n).degree v = d := by
    intro v
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    have : (univ.filter fun w : Fin s × Fin n => (completeEquipartiteGraph s n).Adj v w) =
        (univ.filter fun i : Fin s => v.1 ≠ i) ×ˢ (univ : Finset (Fin n)) := by
      ext w; simp [completeEquipartiteGraph_adj]
    rw [this, card_product, card_univ, Fintype.card_fin, filter_ne, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin, hd]
  simp only [hdeg, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at hsum
  have : 2 * #(completeEquipartiteGraph s n).edgeFinset = 2 * (d * k) := by
    rw [← hsum]; rw [show 2 * (d * k) = d * (2 * k) by ring, hk]; ring
  omega

include hs hn in
theorem theList_order (hG : Good (d := d) (n := n) S k) (hsv : ∀ v ∈ S, ¬ (s-1) ∣ v)
    (hb : ∀ D, 0 < D → D < d → ¬ (s-1) ∣ D → D ∈ S ∨ d - D ∈ S) (hk : 2 * k = s * n) :
    IsOrder (completeEquipartiteGraph s n) (theList hs hn hd S k) := by
  have hsub : (theList hs hn hd S k).toFinset ⊆ (completeEquipartiteGraph s n).edgeFinset := by
    intro e he
    rw [List.mem_toFinset, theList, List.mem_ofFn] at he
    obtain ⟨i, rfl⟩ := he
    rw [mem_edgeFinset]
    exact edge_adj hs hn hd hG hsv _ (Nat.mod_lt _ (by have := hG.hk2; omega))
  have hsup : (completeEquipartiteGraph s n).edgeFinset ⊆ (theList hs hn hd S k).toFinset := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | h v w =>
      rw [mem_edgeSet, completeEquipartiteGraph_adj] at he
      obtain ⟨t, p, hp, h1 | h1⟩ := cover_edge hs hn hd hG hb v w he
      · rw [List.mem_toFinset, ← h1]; exact mem_theList hs hn hd t hp
      · rw [List.mem_toFinset, Sym2.eq_swap, ← h1]; exact mem_theList hs hn hd t hp
  have heq := Finset.Subset.antisymm hsub hsup
  refine ⟨?_, heq⟩
  have hc : #(theList hs hn hd S k).toFinset = (theList hs hn hd S k).length := by
    rw [heq, card_edges hs hd hk, theList_length]
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp hc

end Full
end MQ
