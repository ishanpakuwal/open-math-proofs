import D416.Upper
/-!
# The lower bound `|M| ≥ 3n - 2` for an abstract family of sets
-/
namespace D416
open Module Submodule

variable {n : ℕ}

/-- what saturation gives (Step 1 of the write-up), for a family of subsets of `Fin n` -/
structure Hyp (M : Finset (Finset (Fin n))) : Prop where
  small : ∀ Y : Finset (Fin n), Y.card ≤ 1 → Y ∈ M
  sat : ∀ Y, Y ∉ M → ∀ S ∈ M, Y ⊆ S → ∃ a ∈ Y, ∃ b ∈ Y, ∃ c, c ∉ Y ∧ a ≠ b ∧
    (∀ T ∈ M, a ∈ T → b ∈ T → c ∈ T) ∧ (∃ P ∈ M, a ∈ P ∧ c ∈ P ∧ b ∉ P) ∧
    (∃ Q ∈ M, b ∈ Q ∧ c ∈ Q ∧ a ∉ Q)
  pair : ∀ a b : Fin n, ∃ S ∈ M, a ∈ S ∧ b ∈ S

variable {M : Finset (Finset (Fin n))}

lemma Hyp.inter (h : Hyp M) {A B : Finset (Fin n)} (hA : A ∈ M) (hB : B ∈ M) : A ∩ B ∈ M := by
  by_contra hY
  obtain ⟨a, ha, b, hb, c, hc, -, hcl, -, -⟩ := h.sat _ hY A hA Finset.inter_subset_left
  rw [Finset.mem_inter] at ha hb
  exact hc (Finset.mem_inter.mpr ⟨hcl A hA ha.1 hb.1, hcl B hB ha.2 hb.2⟩)

/-- pairs of `S` that lie in a smaller member -/
def G (M : Finset (Finset (Fin n))) (S : Finset (Fin n)) (a b : Fin n) : Prop :=
  ∃ T ∈ M, a ∈ T ∧ b ∈ T ∧ T ⊂ S

theorem key (h : Hyp M) {S : Finset (Fin n)} (hS : S ∈ M) (h2 : 2 ≤ S.card) :
    2 * S.card ≤ finrank ℚ (R (G M S) S) + 4 := by
  have main : ∀ a0 ∈ S, ∀ b0 ∈ S, a0 ≠ b0 →
      (∀ Y, a0 ∈ Y ∧ b0 ∈ Y → Y ⊆ S → Y ≠ S → ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ S, c ∉ Y ∧ a ≠ b ∧
        G M S a c ∧ G M S b c ∧ (a0 ∈ insert c Y ∧ b0 ∈ insert c Y)) →
      2 * S.card ≤ finrank ℚ (R (G M S) S) + 4 := by
    intro a0 ha0 b0 hb0 hab hstep
    have hsub : ({a0, b0} : Finset (Fin n)) ⊆ S := Finset.insert_subset ha0 (by simpa using hb0)
    have hc : (S \ {a0, b0}).card = S.card - 2 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hab]
    have := grow_R (G M S) S (fun Y => a0 ∈ Y ∧ b0 ∈ Y) hstep _ {a0, b0} (by simp) hsub hc
    omega
  by_cases hall : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G M S a b
  · obtain ⟨a0, ha0, b0, hb0, hab⟩ := Finset.one_lt_card.mp h2
    refine main a0 ha0 b0 hb0 hab ?_
    rintro Y ⟨hY1, hY2⟩ hYS hne
    obtain ⟨c, hcS, hcY⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hYS, hne⟩)
    exact ⟨a0, hY1, b0, hY2, c, hcS, hcY, hab, hall a0 ha0 c hcS (fun e => hcY (e ▸ hY1)),
      hall b0 hb0 c hcS (fun e => hcY (e ▸ hY2)), Finset.mem_insert_of_mem hY1,
      Finset.mem_insert_of_mem hY2⟩
  · push_neg at hall
    obtain ⟨a0, ha0, b0, hb0, hab, hG⟩ := hall
    refine main a0 ha0 b0 hb0 hab ?_
    rintro Y ⟨hY1, hY2⟩ hYS hne
    have hYM : Y ∉ M := fun hYM =>
      hG ⟨Y, hYM, hY1, hY2, Finset.ssubset_iff_subset_ne.mpr ⟨hYS, hne⟩⟩
    obtain ⟨a, ha, b, hb, c, hcY, hab', hcl, ⟨P, hP, hPa, hPc, hPb⟩, ⟨Q, hQ, hQb, hQc, hQa⟩⟩ :=
      h.sat Y hYM S hS hYS
    have hcS : c ∈ S := hcl S hS (hYS ha) (hYS hb)
    refine ⟨a, ha, b, hb, c, hcS, hcY, hab', ⟨P ∩ S, h.inter hP hS, ?_, ?_, ?_⟩,
      ⟨Q ∩ S, h.inter hQ hS, ?_, ?_, ?_⟩, Finset.mem_insert_of_mem hY1,
      Finset.mem_insert_of_mem hY2⟩
    · exact Finset.mem_inter.mpr ⟨hPa, hYS ha⟩
    · exact Finset.mem_inter.mpr ⟨hPc, hcS⟩
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun e => hPb ?_⟩
      have : b ∈ P ∩ S := by rw [e]; exact hYS hb
      exact (Finset.mem_inter.mp this).1
    · exact Finset.mem_inter.mpr ⟨hQb, hYS hb⟩
    · exact Finset.mem_inter.mpr ⟨hQc, hcS⟩
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun e => hQa ?_⟩
      have : a ∈ Q ∩ S := by rw [e]; exact hYS ha
      exact (Finset.mem_inter.mp this).1

/-- the span of the rows of all pairs inside some member of `L` -/
def KL (L : Finset (Finset (Fin n))) : Submodule ℚ (V n) :=
  span ℚ {v | ∃ T ∈ L, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ v = row a b}

lemma KL_mono {L L' : Finset (Finset (Fin n))} (h : L ⊆ L') : KL L ≤ KL L' :=
  span_mono (by rintro v ⟨T, hT, a, ha, b, hb, hab, rfl⟩; exact ⟨T, h hT, a, ha, b, hb, hab, rfl⟩)

lemma KL_insert (L : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    KL (insert S L) ≤ KL L ⊔ R (fun _ _ => True) S := by
  apply span_le.mpr
  rintro v ⟨T, hT, a, ha, b, hb, hab, rfl⟩
  rcases Finset.mem_insert.mp hT with rfl | hT
  · exact mem_sup_right (row_mem_R ha hb hab trivial)
  · exact mem_sup_left (subset_span ⟨T, hT, a, ha, b, hb, hab, rfl⟩)

lemma step_one (h : Hyp M) {S : Finset (Fin n)} (hS : S ∈ M) (h2 : 2 ≤ S.card)
    (X : Submodule ℚ (V n)) (hX : R (G M S) S ≤ X) :
    finrank ℚ ↥(X ⊔ R (fun _ _ => True) S) ≤ finrank ℚ X + 1 := by
  have e := finrank_sup_add_finrank_inf_eq X (R (fun _ _ => True) S)
  have h1 : R (G M S) S ≤ X ⊓ R (fun _ _ => True) S := le_inf hX (R_mono (fun _ _ _ => trivial) le_rfl)
  have h3 := finrank_mono h1
  have h4 := key h hS h2
  have h5 := rank_complete_le h2
  omega

/-- members with between 2 and `t` elements -/
def Lt (M : Finset (Finset (Fin n))) (t : ℕ) : Finset (Finset (Fin n)) :=
  M.filter fun T => 2 ≤ T.card ∧ T.card ≤ t

theorem count (h : Hyp M) : ∀ t, finrank ℚ (KL (Lt M t)) ≤ (Lt M t).card := by
  intro t
  induction t with
  | zero =>
    have : Lt M 0 = ∅ := by
      ext T; simp only [Lt, Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
    rw [this]
    have : KL (∅ : Finset (Finset (Fin n))) = ⊥ := by
      rw [eq_bot_iff]; apply span_le.mpr; rintro v ⟨T, hT, -⟩; simp at hT
    simp [this]
  | succ t ih =>
    set D := M.filter fun T => 2 ≤ T.card ∧ T.card = t + 1 with hD
    have hsplit : Lt M (t + 1) = Lt M t ∪ D := by
      ext T; simp only [Lt, hD, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩; by_cases h4 : T.card ≤ t
        · exact Or.inl ⟨h1, h2, h4⟩
        · exact Or.inr ⟨h1, h2, by omega⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1, h2, by omega⟩
        · exact ⟨h1, h2, by omega⟩
    have hdisj : Disjoint (Lt M t) D := by
      rw [Finset.disjoint_left]; intro T h1 h2
      simp only [Lt, hD, Finset.mem_filter] at h1 h2; omega
    have inner : ∀ D' ⊆ D, finrank ℚ (KL (Lt M t ∪ D')) ≤ finrank ℚ (KL (Lt M t)) + D'.card := by
      intro D'
      induction D' using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.card_empty, add_zero]
        exact finrank_mono (KL_mono (Finset.union_subset le_rfl (Finset.empty_subset _)))
      | insert S D' hSD ihD =>
        intro hsub
        have hSD' : S ∈ D := hsub (Finset.mem_insert_self _ _)
        simp only [hD, Finset.mem_filter] at hSD'
        have ih' := ihD (fun x hx => hsub (Finset.mem_insert_of_mem hx))
        have hG : R (G M S) S ≤ KL (Lt M t ∪ D') := by
          apply span_le.mpr
          rintro v ⟨a, ha, b, hb, hab, ⟨T, hT, haT, hbT, hTS⟩, rfl⟩
          have hTc := Finset.card_lt_card hTS
          have hT2 : 2 ≤ T.card := by
            rw [← Finset.card_pair hab]; exact Finset.card_le_card (Finset.insert_subset haT (by simpa using hbT))
          exact subset_span ⟨T, Finset.mem_union_left _ (by simp only [Lt, Finset.mem_filter]; exact ⟨hT, hT2, by omega⟩),
            a, haT, b, hbT, hab, rfl⟩
        have e1 : Lt M t ∪ insert S D' = insert S (Lt M t ∪ D') := by
          ext; simp [or_left_comm]
        rw [e1, Finset.card_insert_of_notMem hSD]
        have := finrank_mono (KL_insert (Lt M t ∪ D') S)
        have := step_one h hSD'.1 hSD'.2.1 _ hG
        omega
    have := inner D le_rfl
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    omega

/-- the complete graph on `n ≥ 2` points has rank at least `2n - 3` -/
theorem rank_complete_ge (hn : 2 ≤ n) :
    2 * n ≤ finrank ℚ (R (fun _ _ => True) (Finset.univ : Finset (Fin n))) + 3 := by
  let a0 : Fin n := ⟨0, by omega⟩
  let b0 : Fin n := ⟨1, by omega⟩
  have hab : a0 ≠ b0 := by simp [a0, b0, Fin.ext_iff]
  have hstep : ∀ Y, a0 ∈ Y ∧ b0 ∈ Y → Y ⊆ Finset.univ → Y ≠ Finset.univ →
      ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ (Finset.univ : Finset (Fin n)), c ∉ Y ∧ a ≠ b ∧
        True ∧ True ∧ (a0 ∈ insert c Y ∧ b0 ∈ insert c Y) := by
    rintro Y ⟨h1, h2⟩ - hne
    obtain ⟨c, hc⟩ : ∃ c, c ∉ Y := by
      by_contra hh; push_neg at hh; exact hne (Finset.eq_univ_iff_forall.mpr hh)
    exact ⟨a0, h1, b0, h2, c, Finset.mem_univ _, hc, hab, trivial, trivial,
      Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩
  have hc : ((Finset.univ : Finset (Fin n)) \ {a0, b0}).card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hab, Finset.card_univ,
      Fintype.card_fin]
  have hg := grow_R (fun _ _ => True) Finset.univ (fun Y => a0 ∈ Y ∧ b0 ∈ Y) hstep _ {a0, b0}
    (by simp) (Finset.subset_univ _) hc
  have hpos : 1 ≤ finrank ℚ (R (fun _ _ => True) ({a0, b0} : Finset (Fin n))) := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    rw [Submodule.finrank_eq_zero] at h0
    have hm := row_mem_R (E := fun _ _ => True) (Finset.mem_insert_self a0 {b0})
      (by simp) hab trivial
    rw [h0, mem_bot] at hm
    have := congrArg (fun w => (w a0).1) hm
    simp only [row, if_pos rfl, pt, Prod.fst_sub, Pi.zero_apply, Prod.fst_zero] at this
    exact px_sub_ne hab this
  omega

/-- **the lower bound** -/
theorem lower (h : Hyp M) (hn : 2 ≤ n) : 3 * n - 2 ≤ M.card := by
  have h1 := count h n
  have h2 : Lt M n = M.filter fun T => 2 ≤ T.card := by
    ext T; simp only [Lt, Finset.mem_filter]
    have := Finset.card_le_univ T; simp only [Fintype.card_fin] at this
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, this⟩
  have h3 : R (fun _ _ => True) (Finset.univ : Finset (Fin n)) ≤ KL (Lt M n) := by
    apply span_le.mpr
    rintro v ⟨a, -, b, -, hab, -, rfl⟩
    obtain ⟨T, hT, haT, hbT⟩ := h.pair a b
    have hT2 : 2 ≤ T.card := by
      rw [← Finset.card_pair hab]; exact Finset.card_le_card (Finset.insert_subset haT (by simpa using hbT))
    have hTn : T.card ≤ n := by have := Finset.card_le_univ T; simpa using this
    exact subset_span ⟨T, by simp only [Lt, Finset.mem_filter]; exact ⟨hT, hT2, hTn⟩, a, haT, b, hbT, hab, rfl⟩
  have h4 := finrank_mono h3
  have h5 := rank_complete_ge hn
  -- the small members
  have h6 : (Finset.univ.powersetCard 0 ∪ Finset.univ.powersetCard 1 : Finset (Finset (Fin n))) ⊆
      M.filter fun T => ¬ 2 ≤ T.card := by
    intro T hT
    simp only [Finset.mem_union, Finset.mem_powersetCard] at hT
    simp only [Finset.mem_filter]
    have : T.card ≤ 1 := by omega
    exact ⟨h.small T this, by omega⟩
  have h7 : (Finset.univ.powersetCard 0 ∪ Finset.univ.powersetCard 1 :
      Finset (Finset (Fin n))).card = n + 1 := by
    rw [Finset.card_union_of_disjoint]
    · simp [Finset.card_powersetCard]; omega
    · rw [Finset.disjoint_left]; intro T h1 h2
      simp only [Finset.mem_powersetCard] at h1 h2; omega
  have h8 := Finset.card_le_card h6
  have h9 := Finset.card_filter_add_card_filter_not (s := M) (fun T => 2 ≤ T.card)
  rw [h2] at h1 h4
  omega

end D416
