
theorem cl (k : ℕ) (hk : k < NN11) : Qc k := allcl k (Nat.zero_le _) hk

theorem F (ω : List (Fin 4)) (h : ω.length ≤ 12) :
    ∃ k < NN, π ω = π (nf k) ∧ lev k ≤ ω.length := by
  induction ω with
  | nil => exact ⟨0, by decide, rfl, by decide⟩
  | cons i l ih =>
    simp only [List.length_cons] at h
    obtain ⟨k, hk, he, hl⟩ := ih (by omega)
    have hk11 : k < NN11 := lev_lt k hk (by omega)
    obtain ⟨h1, h2⟩ := tab_ok k hk11 i
    refine ⟨succ i k, h1, ?_, by simp only [List.length_cons]; omega⟩
    rw [cs.wordProd_cons, he, ← cs.wordProd_cons]
    exact cl k hk11 i

def walk : List (Fin 4) → ℕ
  | [] => 0
  | i :: l => succ i (walk l)
def walkOK : List (Fin 4) → Bool
  | [] => true
  | i :: l => walkOK l && decide (walk l < NN11)

theorem walk_spec : ∀ ω, walkOK ω = true → π ω = π (nf (walk ω))
  | [], _ => rfl
  | i :: l, h => by
    simp only [walkOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [cs.wordProd_cons, walk_spec l h.1, ← cs.wordProd_cons]
    exact cl _ h.2 i

/-- `nf k` is a shortest word for its matrix among the tabulated words. -/
def Lmin (k : ℕ) : Prop := ∀ j < NN, lev j < lev k → matT j ≠ matT k
instance (k : ℕ) : Decidable (Lmin k) := by unfold Lmin; infer_instance

theorem len_exact (k : ℕ) (hk : k < NN) (hm : Lmin k) : ℓ (π (nf k)) = lev k := by
  refine le_antisymm (cs.length_wordProd_le _) ?_
  by_contra hlt
  push_neg at hlt
  obtain ⟨ω, hr, he⟩ := cs.exists_isReduced (π (nf k))
  have hω : ω.length < lev k := by rw [← hr.eq, ← he]; exact hlt
  obtain ⟨k3, hk3, he3, hl3⟩ := F ω (by have := lev_le k hk; omega)
  have hmat : matT k3 = matT k := by rw [← ρ_nf k3 hk3, ← ρ_nf k hk, ← he3, ← he]
  exact hm k3 hk3 (by omega) hmat

theorem ρ_inv (k : ℕ) (hk : k < NN) (h : matT k * invT k = 1) : ρ (π (nf k))⁻¹ = invT k := by
  calc ρ (π (nf k))⁻¹ = ρ (π (nf k))⁻¹ * (matT k * invT k) := by rw [h, mul_one]
    _ = (ρ (π (nf k))⁻¹ * ρ (π (nf k))) * invT k := by rw [ρ_nf k hk, mul_assoc]
    _ = invT k := by rw [← map_mul, inv_mul_cancel, map_one, one_mul]

/-- Up-closure: a finite set of normal forms closed under Bruhat steps (up to length `Lmax`),
where a step `u → u t` is allowed whenever `ρ(t) - 1` has rank ≤ 1 (a necessary condition). -/
theorem ucl (S : List ℕ) (Lmax : ℕ) (hL : Lmax ≤ 12)
    (hS : ∀ k ∈ S, k < NN ∧ Lmin k ∧ matT k * invT k = 1)
    (hcl : ∀ k ∈ S, ∀ k' < NN, lev k < lev k' → lev k' ≤ Lmax →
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

theorem brc_del (b j a : ℕ) (hb : b < NN) (hj : j < (nf b).length)
    (hw : walkOK ((nf b).eraseIdx j) = true) (hwa : walk ((nf b).eraseIdx j) = a)
    (ma : Lmin a) (mb : Lmin b) (hl : lev a < lev b) (ha : a < NN) :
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

theorem cov2 (ka kb : ℕ) (hka : ka < NN) (hkb : kb < NN) (ma : Lmin ka) (mb : Lmin kb)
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
