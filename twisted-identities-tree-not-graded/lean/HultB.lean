import HultA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Hult
open CoxeterSystem
local notation "π" => cs.wordProd
local notation "ℓ" => cs.length

theorem cl (k : ℕ) (hk : k < 837) : Qc k := allcl k (Nat.zero_le _) hk

theorem F (ω : List (Fin 4)) (h : ω.length ≤ 12) :
    ∃ k < 1070, π ω = π (nf k) ∧ lev k ≤ ω.length := by
  induction ω with
  | nil => exact ⟨0, by decide, rfl, by decide⟩
  | cons i l ih =>
    simp only [List.length_cons] at h
    obtain ⟨k, hk, he, hl⟩ := ih (by omega)
    have hk11 : k < 837 := lev_lt k hk (by omega)
    obtain ⟨h1, h2⟩ := tab_ok k hk11 i
    refine ⟨succ i k, h1, ?_, by simp only [List.length_cons]; omega⟩
    rw [cs.wordProd_cons, he, ← cs.wordProd_cons]
    exact cl k hk11 i

def walk : List (Fin 4) → ℕ
  | [] => 0
  | i :: l => succ i (walk l)
def walkOK : List (Fin 4) → Bool
  | [] => true
  | i :: l => walkOK l && decide (walk l < 837)

theorem walk_spec : ∀ ω, walkOK ω = true → π ω = π (nf (walk ω))
  | [], _ => rfl
  | i :: l, h => by
    simp only [walkOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [cs.wordProd_cons, walk_spec l h.1, ← cs.wordProd_cons]
    exact cl _ h.2 i

/-- `nf k` is a shortest word for its matrix among the tabulated words. -/
def Lmin (k : ℕ) : Prop := ∀ j < 1070, lev j < lev k → matT j ≠ matT k
instance (k : ℕ) : Decidable (Lmin k) := by unfold Lmin; infer_instance

theorem len_exact (k : ℕ) (hk : k < 1070) (hm : Lmin k) : ℓ (π (nf k)) = lev k := by
  refine le_antisymm (cs.length_wordProd_le _) ?_
  by_contra hlt
  push_neg at hlt
  obtain ⟨ω, hr, he⟩ := cs.exists_isReduced (π (nf k))
  have hω : ω.length < lev k := by rw [← hr.eq, ← he]; exact hlt
  obtain ⟨k3, hk3, he3, hl3⟩ := F ω (by have := lev_le k hk; omega)
  have hmat : matT k3 = matT k := by rw [← ρ_nf k3 hk3, ← ρ_nf k hk, ← he3, ← he]
  exact hm k3 hk3 (by omega) hmat

theorem ρ_inv (k : ℕ) (hk : k < 1070) (h : matT k * invT k = 1) : ρ (π (nf k))⁻¹ = invT k := by
  calc ρ (π (nf k))⁻¹ = ρ (π (nf k))⁻¹ * (matT k * invT k) := by rw [h, mul_one]
    _ = (ρ (π (nf k))⁻¹ * ρ (π (nf k))) * invT k := by rw [ρ_nf k hk, mul_assoc]
    _ = invT k := by rw [← map_mul, inv_mul_cancel, map_one, one_mul]

/-- Up-closure: a finite set of normal forms closed under Bruhat steps (up to length `Lmax`),
where a step `u → u t` is allowed whenever `ρ(t) - 1` has rank ≤ 1 (a necessary condition). -/
theorem ucl (S : List ℕ) (Lmax : ℕ) (hL : Lmax ≤ 12)
    (hS : ∀ k ∈ S, k < 1070 ∧ Lmin k ∧ matT k * invT k = 1)
    (hcl : ∀ k ∈ S, ∀ k' < 1070, lev k < lev k' → lev k' ≤ Lmax →
      MinorsOK (invT k * matT k') → k' ∈ S)
    {x c : W} (hx : ∃ k ∈ S, x = π (nf k)) (h : bru x c) (hc : ℓ c ≤ Lmax) :
    ∃ k ∈ S, c = π (nf k) := by
  revert hc
  induction h with
  | refl => intro _; exact hx
  | tail _ hbc ih =>
    intro hc
    obtain ⟨t, ht, rfl, hlt⟩ := hbc
    obtain ⟨k, hkS, rfl⟩ := ih (by omega)
    obtain ⟨hk, hmk, hi⟩ := hS k hkS
    obtain ⟨ω, hr, he⟩ := cs.exists_isReduced (π (nf k) * t)
    obtain ⟨k', hk', he', hl'⟩ := F ω (by rw [← hr.eq, ← he]; omega)
    have e1 : ℓ (π (nf k)) = lev k := len_exact k hk hmk
    have e2 : ℓ (π (nf k) * t) = lev k' := by
      refine le_antisymm ?_ ?_
      · rw [he, he']; exact cs.length_wordProd_le _
      · rw [he, hr.eq]; exact hl'
    have hρt : ρ t = invT k * matT k' := by
      have : ρ t = ρ (π (nf k))⁻¹ * ρ (π (nf k) * t) := by
        rw [map_mul, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      rw [this, ρ_inv k hk hi, he, he', ρ_nf k' hk']
    have hmin := refl_minors ht
    rw [hρt] at hmin
    have := hcl k hkS k' hk' (by omega) (by omega) hmin
    exact ⟨k', this, by rw [he, he']⟩

theorem twid_of (k : ℕ) (w : List (Fin 4)) (hw : walkOK (w.reverse.map fl ++ w) = true)
    (hk : walk (w.reverse.map fl ++ w) = k) : TwId (π (nf k)) := by
  refine ⟨π w, ?_⟩
  rw [← hk, ← walk_spec _ hw, cs.wordProd_append, ← θ_word, cs.wordProd_reverse]

theorem brc_del (b j a : ℕ) (hb : b < 1070) (hj : j < (nf b).length)
    (hw : walkOK ((nf b).eraseIdx j) = true) (hwa : walk ((nf b).eraseIdx j) = a)
    (ma : Lmin a) (mb : Lmin b) (hl : lev a < lev b) (ha : a < 1070) :
    brc (π (nf a)) (π (nf b)) := by
  have ht : cs.IsReflection ((cs.rightInvSeq (nf b)).getD j 1) := by
    apply cs.isReflection_of_mem_rightInvSeq (nf b)
    rw [List.getD_eq_getElem _ _ (by rw [cs.length_rightInvSeq]; exact hj)]
    exact List.getElem_mem _
  have h1 : π (nf b) * (cs.rightInvSeq (nf b)).getD j 1 = π (nf a) := by
    rw [cs.wordProd_mul_getD_rightInvSeq, walk_spec _ hw, hwa]
  refine ⟨(cs.rightInvSeq (nf b)).getD j 1, ht, ?_, ?_⟩
  · rw [← h1, mul_assoc, ht.mul_self, mul_one]
  · rw [len_exact a ha ma, len_exact b hb mb]; exact hl

theorem cov2 (ka kb : ℕ) (hka : ka < 1070) (hkb : kb < 1070) (ma : Lmin ka) (mb : Lmin kb)
    (hl : lev kb = lev ka + 2) (ta : TwId (π (nf ka))) (tb : TwId (π (nf kb)))
    (hb : bru (π (nf ka)) (π (nf kb))) : CovI (π (nf ka)) (π (nf kb)) := by
  have ea := len_exact ka hka ma
  have eb := len_exact kb hkb mb
  have pa := twid_even ta
  refine ⟨ta, tb, fun h => by rw [h] at ea; omega, hb, fun c tc h1 h2 => ?_⟩
  have pc := twid_even tc
  rcases bru_mono h1 with h | h
  · left; exact h.symm
  rcases bru_mono h2 with h' | h'
  · right; exact h'
  omega

/-! ## The two chains -/

theorem tw0 : TwId (π (nf 0)) := twid_of 0 [] (by decide) (by decide)
theorem tw7 : TwId (π (nf 7)) := twid_of 7 [0] (by decide) (by decide)
theorem tw57 : TwId (π (nf 57)) := twid_of 57 [2, 3] (by decide) (by decide)
theorem tw124 : TwId (π (nf 124)) := twid_of 124 [0, 2, 3] (by decide) (by decide)
theorem tw281 : TwId (π (nf 281)) := twid_of 281 [0, 2, 3, 2] (by decide) (by decide)
theorem tw345 : TwId (π (nf 345)) := twid_of 345 [0, 1, 2, 3] (by decide) (by decide)
theorem tw634 : TwId (π (nf 634)) := twid_of 634 [1, 0, 1, 2, 3] (by decide) (by decide)
theorem tw1053 : TwId (π (nf 1053)) := twid_of 1053 [1, 0, 1, 2, 3, 2] (by decide) (by decide)
theorem br0_7 : bru (π (nf 0)) (π (nf 7)) :=
  (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail Relation.ReflTransGen.refl (brc_del 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide))) (brc_del 7 0 1 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
theorem br7_57 : bru (π (nf 7)) (π (nf 57)) :=
  (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail Relation.ReflTransGen.refl (brc_del 19 0 7 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide))) (brc_del 57 1 19 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
theorem br57_124 : bru (π (nf 57)) (π (nf 124)) :=
  (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail Relation.ReflTransGen.refl (brc_del 74 4 57 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide))) (brc_del 124 0 74 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
theorem br124_281 : bru (π (nf 124)) (π (nf 281)) :=
  (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail Relation.ReflTransGen.refl (brc_del 190 5 124 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide))) (brc_del 281 1 190 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
theorem br281_1053 : bru (π (nf 281)) (π (nf 1053)) :=
  (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail Relation.ReflTransGen.refl (brc_del 397 1 281 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide))) (brc_del 541 0 397 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide))) (brc_del 822 1 541 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide))) (brc_del 1053 0 822 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
theorem br124_345 : bru (π (nf 124)) (π (nf 345)) :=
  (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail Relation.ReflTransGen.refl (brc_del 193 1 124 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide))) (brc_del 345 2 193 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
theorem br345_634 : bru (π (nf 345)) (π (nf 634)) :=
  (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail Relation.ReflTransGen.refl (brc_del 475 4 345 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide))) (brc_del 634 4 475 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
theorem br634_1053 : bru (π (nf 634)) (π (nf 1053)) :=
  (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail Relation.ReflTransGen.refl (brc_del 822 10 634 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide))) (brc_del 1053 0 822 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)))
theorem cov0_7 : CovI (π (nf 0)) (π (nf 7)) :=
  cov2 0 7 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) tw0 tw7 br0_7
theorem cov7_57 : CovI (π (nf 7)) (π (nf 57)) :=
  cov2 7 57 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) tw7 tw57 br7_57
theorem cov57_124 : CovI (π (nf 57)) (π (nf 124)) :=
  cov2 57 124 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) tw57 tw124 br57_124
theorem cov124_281 : CovI (π (nf 124)) (π (nf 281)) :=
  cov2 124 281 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) tw124 tw281 br124_281
theorem cov124_345 : CovI (π (nf 124)) (π (nf 345)) :=
  cov2 124 345 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) tw124 tw345 br124_345
theorem cov345_634 : CovI (π (nf 345)) (π (nf 634)) :=
  cov2 345 634 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) tw345 tw634 br345_634
theorem cov634_1053 : CovI (π (nf 634)) (π (nf 1053)) :=
  cov2 634 1053 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) tw634 tw1053 br634_1053
def SU : List ℕ := [281, 379, 394, 397, 398, 399, 428, 461, 471, 480, 501, 510, 516, 519, 520, 521, 530, 534, 537, 538, 539, 541, 542, 543, 544, 545, 561, 574, 576, 578, 579, 580, 581, 594, 604, 609, 616, 619, 620, 621, 626, 627, 630, 632, 636]
def SU519 : List ℕ := [519, 668, 686, 690, 692, 741, 848, 856, 866, 870, 872, 888, 892, 894, 897, 898, 900, 917, 948, 953, 957, 959, 980, 1002, 1012, 1018, 1023, 1031, 1046]
def SU574 : List ℕ := [574, 663, 736, 754, 757, 758, 760, 773, 843, 854, 861, 864, 865, 867, 869, 880, 906, 910, 921, 927, 939, 948, 951, 952, 954, 967, 970, 973, 974, 976, 977, 978, 979, 980, 981, 989, 994, 995, 996, 1002, 1017, 1045, 1069]
def SU580 : List ℕ := [580, 669, 742, 760, 763, 764, 765, 782, 792, 842, 849, 851, 867, 870, 871, 872, 876, 889, 899, 941, 954, 957, 958, 959, 968, 971, 976, 979, 980, 981, 984, 985, 986, 987, 989, 1002, 1005, 1006, 1007, 1012, 1015, 1016, 1018, 1019, 1021, 1032, 1033, 1040, 1055, 1061]
def SU621 : List ℕ := [621, 710, 783, 809, 812, 814, 815, 835, 854, 864, 869, 890, 906, 910, 916, 919, 921, 922, 927, 939, 942, 977, 996, 1003, 1006, 1008, 1009, 1017, 1029, 1033, 1036, 1038, 1039, 1040, 1042, 1043, 1044, 1045, 1048, 1059, 1066, 1068, 1069]
theorem cov281_1053 : CovI (π (nf 281)) (π (nf 1053)) := by
  have eu := len_exact 281 (by decide) (by decide +kernel)
  have ev := len_exact 1053 (by decide) (by decide +kernel)
  refine ⟨tw281, tw1053, fun h => by rw [h] at eu; rw [eu] at ev; exact absurd ev (by decide), br281_1053, fun c tc h1 h2 => ?_⟩
  rcases bru_mono h1 with h | h
  · left; exact h.symm
  rcases bru_mono h2 with h' | h'
  · right; exact h'
  exfalso
  have pc := twid_even tc
  have lu : lev 281 = 8 := by decide
  have lv : lev 1053 = 12 := by decide
  have hc10 : ℓ c = 10 := by omega
  have hSU : ∀ k ∈ SU, k < 1070 ∧ Lmin k := by decide +kernel
  have hCd : ∀ k ∈ SU, lev k = 10 → Pm * matT k * Pm * matT k = 1 → k = 519 ∨ k = 574 ∨ k = 580 ∨ k = 621 := by
    decide +kernel
  obtain ⟨k, hkU, rfl⟩ := ucl SU 10 (by decide) (by decide +kernel) (by decide +kernel) ⟨281, by decide, rfl⟩ h1 (by omega)
  have hlk : lev k = 10 := by
    rw [← len_exact k (hSU k hkU).1 (hSU k hkU).2]; exact hc10
  have htw := twid_twinv tc
  rw [ρ_nf k (hSU k hkU).1] at htw
  rcases hCd k hkU hlk htw with rfl | rfl | rfl | rfl
  · have hUp : ∀ k' ∈ SU519, k' < 1070 ∧ matT k' ≠ matT 1053 := by decide +kernel
    obtain ⟨k', hk', hv⟩ := ucl SU519 12 le_rfl (by decide +kernel) (by decide +kernel) ⟨519, by decide, rfl⟩ h2 (by rw [ev]; decide)
    exact (hUp k' hk').2 (by rw [← ρ_nf k' (hUp k' hk').1, ← hv, ρ_nf 1053 (by decide)])
  · have hUp : ∀ k' ∈ SU574, k' < 1070 ∧ matT k' ≠ matT 1053 := by decide +kernel
    obtain ⟨k', hk', hv⟩ := ucl SU574 12 le_rfl (by decide +kernel) (by decide +kernel) ⟨574, by decide, rfl⟩ h2 (by rw [ev]; decide)
    exact (hUp k' hk').2 (by rw [← ρ_nf k' (hUp k' hk').1, ← hv, ρ_nf 1053 (by decide)])
  · have hUp : ∀ k' ∈ SU580, k' < 1070 ∧ matT k' ≠ matT 1053 := by decide +kernel
    obtain ⟨k', hk', hv⟩ := ucl SU580 12 le_rfl (by decide +kernel) (by decide +kernel) ⟨580, by decide, rfl⟩ h2 (by rw [ev]; decide)
    exact (hUp k' hk').2 (by rw [← ρ_nf k' (hUp k' hk').1, ← hv, ρ_nf 1053 (by decide)])
  · have hUp : ∀ k' ∈ SU621, k' < 1070 ∧ matT k' ≠ matT 1053 := by decide +kernel
    obtain ⟨k', hk', hv⟩ := ucl SU621 12 le_rfl (by decide +kernel) (by decide +kernel) ⟨621, by decide, rfl⟩ h2 (by rw [ev]; decide)
    exact (hUp k' hk').2 (by rw [← ρ_nf k' (hUp k' hk').1, ← hv, ρ_nf 1053 (by decide)])

def chainShort : List W := [π (nf 0), π (nf 7), π (nf 57), π (nf 124), π (nf 281), π (nf 1053)]
def chainLong : List W := [π (nf 0), π (nf 7), π (nf 57), π (nf 124), π (nf 345), π (nf 634), π (nf 1053)]
theorem chainShort_max : MaxChainI 1 (π (nf 1053)) chainShort :=
  ⟨rfl, rfl, (List.IsChain.cons_cons cov0_7 (List.IsChain.cons_cons cov7_57 (List.IsChain.cons_cons cov57_124 (List.IsChain.cons_cons cov124_281 (List.IsChain.cons_cons cov281_1053 (List.IsChain.singleton _))))))⟩
theorem chainLong_max : MaxChainI 1 (π (nf 1053)) chainLong :=
  ⟨rfl, rfl, (List.IsChain.cons_cons cov0_7 (List.IsChain.cons_cons cov7_57 (List.IsChain.cons_cons cov57_124 (List.IsChain.cons_cons cov124_345 (List.IsChain.cons_cons cov345_634 (List.IsChain.cons_cons cov634_1053 (List.IsChain.singleton _)))))))⟩

/-- The element `v = s₁s₀s₁s₂s₃s₂s₁s₀s₁s₂s₃s₂`, of length 12. -/
theorem v_eq : π (nf 1053) = π [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] := by
  rw [walk_spec [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] (by decide), show walk [1, 0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2] = 1053 by decide]
theorem v_len : ℓ (π (nf 1053)) = 12 := len_exact 1053 (by decide) (by decide +kernel)
theorem v_twid : TwId (π (nf 1053)) := tw1053

/-- **Answer to Hultman's Question 6.2.** For `W` of type `C̃₃` (a tree) and `θ` the diagram flip,
the interval `[e, v]` of `Br(ι(θ))` has maximal chains with 5 and with 6 steps. -/
theorem two_chain_lengths : MaxChainI 1 (π (nf 1053)) chainShort ∧ MaxChainI 1 (π (nf 1053)) chainLong ∧
    chainShort.length = 6 ∧ chainLong.length = 7 :=
  ⟨chainShort_max, chainLong_max, rfl, rfl⟩

theorem not_graded : ¬ Graded := fun h => by
  have := h _ _ _ _ chainShort_max chainLong_max
  simp [chainShort, chainLong] at this

end Hult

#print axioms Hult.not_graded
#print axioms Hult.two_chain_lengths
#print axioms Hult.v_eq
