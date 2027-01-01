import SL.Two

/-!
The exceptional set for k = 3 has at most one pattern with a segmentation, and the final
theorem: the left half of Elizalde–Moore Conjecture 7.4 for k = 3 and n ≥ 8, stated for the
concrete Definitions 3.1, 3.4 and 3.5, with Theorems 3.6, 4.7, 6.9 and Lemma 3.11 cited.
-/
namespace SL
open Finset Classical
noncomputable section

variable {n : ℕ}

/-- no discordant pair: two permutations in which indices n-1 and n compare the same way with
everything, and which both push comparisons forward with reversal below n-1, are equal. -/
lemma push_all {π π' : ℕ → ℕ} (hP : IsPerm n π) (hP' : IsPerm n π') (hn : 3 ≤ n)
    (hfix : ∀ m j, (m = n - 1 ∨ m = n) → 1 ≤ j → j ≤ n →
      (π m < π j ↔ π' m < π' j) ∧ (π j < π m ↔ π' j < π' m))
    (hd : ∀ i j, 1 ≤ i → i + 1 < n → 1 ≤ j → j + 1 < n → π i < π j → π (j+1) < π (i+1))
    (hd' : ∀ i j, 1 ≤ i → i + 1 < n → 1 ≤ j → j + 1 < n → π' i < π' j → π' (j+1) < π' (i+1)) :
    π = π' := by
  have claim : ∀ d i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → n - i ≤ d →
      ¬ ((π i < π j ∧ π' j < π' i) ∨ (π j < π i ∧ π' i < π' j)) := by
    intro d
    induction d with
    | zero =>
      intro i j a b c e f
      have := hfix i j (by omega) c e
      omega
    | succ d ih =>
      intro i j a b c e f
      by_cases hi : n - 1 ≤ i
      · have := hfix i j (by omega) c e; omega
      by_cases hj : n - 1 ≤ j
      · have := hfix j i (by omega) a b; omega
      intro hD
      apply ih (i+1) (j+1) (by omega) (by omega) (by omega) (by omega) (by omega)
      rcases hD with ⟨x, y⟩ | ⟨x, y⟩
      · right; exact ⟨hd i j a (by omega) c (by omega) x, hd' j i c (by omega) a (by omega) y⟩
      · left; exact ⟨hd j i c (by omega) a (by omega) x, hd' i j a (by omega) c (by omega) y⟩
  apply perm_eq_of_order hP hP'
  intro i j a b c e
  have h := claim n i j a b c e (by omega)
  by_cases hij : i = j
  · subst hij; simp
  have n1 : π i ≠ π j := fun x => hij (hP.inj i j a b c e x)
  have n2 : π' i ≠ π' j := fun x => hij (hP'.inj i j a b c e x)
  constructor
  · intro x; have : π i < π j := by exact_mod_cast x
    have : π' i < π' j := by omega
    exact_mod_cast this
  · intro x; have : π' i < π' j := by exact_mod_cast x
    have : π i < π j := by omega
    exact_mod_cast this

/-- the exceptional set, restricted to patterns with a segmentation -/
def Xset (n k : ℕ) (σ : ℕ → Bool) : Finset (ℕ → ℕ) :=
  (permsF n).filter (fun π => Xcond n k σ π ∧ ∃ E, IsSeg n k σ π E)

lemma small_vals {π : ℕ → ℕ} (hP : IsPerm n π) (hn : 3 ≤ n) (h1 : π (n-1) = 2) (h2 : π n = 1) :
    ∀ j, 1 ≤ j → j ≤ n → (j = n ∨ 2 ≤ π j) ∧ (j = n ∨ j = n - 1 ∨ 3 ≤ π j) := by
  intro j a b
  have r := hP.range j a b
  constructor
  · by_contra hh; push Not at hh
    have := hP.inj j n a b (by omega) le_rfl (by omega); omega
  · by_contra hh; push Not at hh
    rcases (show π j = 1 ∨ π j = 2 by omega) with e | e
    · have := hP.inj j n a b (by omega) le_rfl (by omega); omega
    · have := hP.inj j (n-1) a b (by omega) (by omega) (by omega); omega

lemma big_vals {π : ℕ → ℕ} (hP : IsPerm n π) (hn : 3 ≤ n) (h1 : π (n-1) = n-1) (h2 : π n = n) :
    ∀ j, 1 ≤ j → j ≤ n → (j = n ∨ π j ≤ n - 1) ∧ (j = n ∨ j = n - 1 ∨ π j ≤ n - 2) := by
  intro j a b
  have r := hP.range j a b
  constructor
  · by_contra hh; push Not at hh
    have := hP.inj j n a b (by omega) le_rfl (by omega); omega
  · by_contra hh; push Not at hh
    rcases (show π j = n ∨ π j = n - 1 by omega) with e | e
    · have := hP.inj j n a b (by omega) le_rfl (by omega); omega
    · have := hP.inj j (n-1) a b (by omega) (by omega) (by omega); omega

lemma Xset_card (σ : ℕ → Bool) (hn : 3 ≤ n) (hσ : ∃ t t', t < 3 ∧ t' < 3 ∧ σ t ≠ σ t') :
    (Xset n 3 σ).card ≤ 1 := by
  rw [card_le_one]
  intro π hπ π' hπ'
  simp only [Xset, mem_filter] at hπ hπ'
  obtain ⟨m1, X1, E1, s1⟩ := hπ
  obtain ⟨m2, X2, E2, s2⟩ := hπ'
  have P1 := isPerm_of_mem m1; have P2 := isPerm_of_mem m2
  obtain ⟨t, t', ht, ht', hne⟩ := hσ
  unfold Xcond at X1 X2
  rcases X1 with ⟨a1, b1, c1, d1⟩ | ⟨a1, b1, c1, d1⟩ <;>
    rcases X2 with ⟨a2, b2, c2, d2⟩ | ⟨a2, b2, c2, d2⟩
  · -- σ = + − −: positions ≥ 3 lie in the last block, which is decreasing
    have e12 := d1 1 le_rfl (by omega)
    have sg1 : σ 1 = false := by
      cases h : σ 1
      · rfl
      · exfalso
        have all : ∀ u, u < 3 → σ u = true := by
          intro u hu; interval_cases u
          · exact a1
          · exact h
          · rw [← e12]; exact h
        exact hne (by rw [all t ht, all t' ht'])
    have sg2 : σ 2 = false := by rw [← e12]; exact sg1
    have dec : ∀ {ρ F : ℕ → ℕ}, IsPerm n ρ → IsSeg n 3 σ ρ F → ρ (n-1) = 2 → ρ n = 1 →
        ∀ i j, 1 ≤ i → i + 1 < n → 1 ≤ j → j + 1 < n → ρ i < ρ j → ρ (j+1) < ρ (i+1) := by
      intro ρ F hρ hF e1 e2 i j hi hin hj hjn hlt
      have sv := small_vals hρ hn e1 e2
      have F1 : F 1 = 0 := hF.b a1 e1 e2
      have F2 : F 2 ≤ 2 := by
        by_contra hh; push Not at hh
        obtain ⟨j3, j31, j32, e3⟩ := perm_surj hρ 3 (by omega) hn
        have j3n : j3 ≠ n := by intro e; rw [e] at e3; omega
        have := hF.a 1 (by omega) (n-1) j3 (by omega) (by omega) j31 (by omega) (by rw [F1, e1]; omega)
          (by rw [e1, e3]; omega) (by rw [e3]; show 3 ≤ F 2; omega)
        rw [show n - 1 + 1 = n by omega, e2] at this
        have r := hρ.range (j3+1) (by omega) (by omega)
        unfold rel' at this; rw [sg1] at this; simp at this; omega
      have vi := (sv i hi (by omega)).2; have vj := (sv j hj (by omega)).2
      have := hF.a 2 (by omega) i j hi (by omega) hj (by omega) (by omega) hlt
        (by rw [hF.ek]; exact (hρ.range j hj (by omega)).2)
      unfold rel' at this; rw [sg2] at this; simpa using this
    apply push_all P1 P2 hn _ (dec P1 s1 b1 c1) (dec P2 s2 b2 c2)
    intro m j hm a b
    have x := small_vals P1 hn b1 c1 j a b; have y := small_vals P2 hn b2 c2 j a b
    rcases hm with hm | hm <;> rw [hm] <;>
      rcases (show j = n ∨ j = n - 1 ∨ (j ≠ n ∧ j ≠ n - 1) by omega) with h | h | ⟨h1, h2⟩ <;>
      first | (rw [h] at x y ⊢; omega) | omega
  · exfalso
    have all : ∀ u, u < 3 → σ u = true := by
      intro u hu; interval_cases u
      · exact a1
      · rw [d1 1 le_rfl (by omega)]; exact a2
      · exact a2
    exact hne (by rw [all t ht, all t' ht'])
  · exfalso
    have all : ∀ u, u < 3 → σ u = true := by
      intro u hu; interval_cases u
      · exact a2
      · rw [d2 1 le_rfl (by omega)]; exact a1
      · exact a1
    exact hne (by rw [all t ht, all t' ht'])
  · -- σ = − − +: positions ≤ n-2 lie in the first block, which is decreasing
    have e01 := d1 0 (by omega)
    have sg0 : σ 0 = false := by
      cases h : σ 0
      · rfl
      · exfalso
        have all : ∀ u, u < 3 → σ u = true := by
          intro u hu; interval_cases u
          · exact h
          · rw [← e01]; exact h
          · exact a1
        exact hne (by rw [all t ht, all t' ht'])
    have dec : ∀ {ρ F : ℕ → ℕ}, IsPerm n ρ → IsSeg n 3 σ ρ F → ρ (n-1) = n-1 → ρ n = n →
        ∀ i j, 1 ≤ i → i + 1 < n → 1 ≤ j → j + 1 < n → ρ i < ρ j → ρ (j+1) < ρ (i+1) := by
      intro ρ F hρ hF e1 e2 i j hi hin hj hjn hlt
      have sv := big_vals hρ hn e1 e2
      have F2 : F 2 = n - 1 := hF.c a1 e1 e2
      have F1 : n - 2 ≤ F 1 := by
        by_contra hh; push Not at hh
        obtain ⟨j3, j31, j32, e3⟩ := perm_surj hρ (n-2) (by omega) (by omega)
        have j3n : j3 ≠ n := by intro e; rw [e] at e3; omega
        have := hF.a 1 (by omega) j3 (n-1) j31 (by omega) (by omega) (by omega) (by rw [e3]; omega)
          (by rw [e1, e3]; omega) (by rw [e1, F2])
        rw [show n - 1 + 1 = n by omega, e2] at this
        have r := hρ.range (j3+1) (by omega) (by omega)
        unfold rel' at this; rw [← e01, sg0] at this; simp at this; omega
      have vi := (sv i hi (by omega)).2; have vj := (sv j hj (by omega)).2
      have := hF.a 0 (by omega) i j hi (by omega) hj (by omega)
        (by rw [hF.e0]; exact (hρ.range i hi (by omega)).1) hlt (by show ρ j ≤ F 1; omega)
      unfold rel' at this; rw [sg0] at this; simpa using this
    apply push_all P1 P2 hn _ (dec P1 s1 b1 c1) (dec P2 s2 b2 c2)
    intro m j hm a b
    have x := big_vals P1 hn b1 c1 j a b; have y := big_vals P2 hn b2 c2 j a b
    rcases hm with hm | hm <;> rw [hm] <;>
      rcases (show j = n ∨ j = n - 1 ∨ (j ≠ n ∧ j ≠ n - 1) by omega) with h | h | ⟨h1, h2⟩ <;>
      first | (rw [h] at x y ⊢; omega) | omega


/-- pairs (π, E) with E a σ-segmentation of π̂⋆ -/
def segPairs (n k : ℕ) (σ : ℕ → Bool) : Finset ((ℕ → ℕ) × (ℕ → ℕ)) :=
  (permsF n ×ˢ segsF n k).filter (fun pe => IsSeg n k σ pe.1 pe.2)

/-- pairs (π, E) with E a valid σ-segmentation: their number is I_n(Σ_σ) -/
def validPairs (n k : ℕ) (σ : ℕ → Bool) : Finset ((ℕ → ℕ) × (ℕ → ℕ)) :=
  (permsF n ×ˢ segsF n k).filter (fun pe => IsSeg n k σ pe.1 pe.2 ∧ ¬ Invalid n k pe.1 pe.2)

/-- patterns π ∈ S_n such that π̂⋆ has a valid σ-segmentation; by Theorem 3.6 this is
Allow_n(Σ_σ) -/
def AllowSeg (n k : ℕ) (σ : ℕ → Bool) : Finset (ℕ → ℕ) :=
  (permsF n).filter (fun π => ∃ E ∈ segsF n k, IsSeg n k σ π E ∧ ¬ Invalid n k π E)

/-- Elizalde–Moore Theorem 4.7 for k = 3 (cited): I_n(Σ_σ) = a(n,3) + 3^{n-2} if σ₀ = σ₂ = +,
a(n,3) + 2·3^{n-2} if σ₀ ≠ σ₂, a(n,3) + 7·3^{n-3} if σ₀ = σ₂ = −. -/
def Thm47 (n : ℕ) (σ : ℕ → Bool) : Prop :=
  ((validPairs n 3 σ).card : ℤ) = a n 3 +
    (if σ 0 = true ∧ σ 2 = true then 3^(n-2) else if σ 0 = σ 2 then 7 * 3^(n-3) else 2 * 3^(n-2))

/-- Elizalde–Moore Theorem 6.9 with k = 2, 3 (cited, with Theorem 3.6 for the 3-shift):
|Allow_n(Σ_3)| = a(n,3) + 3^{n-2} − (n−1)·a(n,2). -/
def Thm69 (n : ℕ) : Prop :=
  ((AllowSeg n 3 (fun _ => true)).card : ℤ) = a n 3 + 3^(n-2) - ((n:ℤ) - 1) * a n 2

lemma seg_sum (n k : ℕ) (σ : ℕ → Bool) :
    ∑ π ∈ permsF n, ((segsF n k).filter (IsSeg n k σ π)).card = (segPairs n k σ).card := by
  unfold segPairs
  rw [card_filter, sum_product]
  simp only [card_filter]

lemma seg_split_count (n k : ℕ) (σ : ℕ → Bool) :
    (segPairs n k σ).card = (validPairs n k σ).card + (invPairs n k σ).card := by
  have := card_filter_add_card_filter_not (s := segPairs n k σ)
    (fun pe => Invalid n k pe.1 pe.2)
  rw [← this]
  unfold segPairs validPairs invPairs
  rw [filter_filter, filter_filter, add_comm]

/-- **Left half of Archer's Conjecture 3.11 = Elizalde–Moore Conjecture 7.4 for k = 3, n ≥ 8**,
for the concrete Definitions 3.1, 3.4, 3.5.  Cited: Theorems 3.6 (in the meaning of `AllowSeg`),
4.7, 6.9 and Lemma 3.11 (primitivity). -/
theorem left_half_k3_concrete (n : ℕ) (hn : 8 ≤ n) (σ : ℕ → Bool)
    (hσ : ∃ t t', t < 3 ∧ t' < 3 ∧ σ t ≠ σ t')
    (h47 : Thm47 n σ) (h69 : Thm69 n) (h311 : Lemma311 n 3 σ) :
    (AllowSeg n 3 σ).card ≤ (AllowSeg n 3 (fun _ => true)).card := by
  set seg : (ℕ → ℕ) → Finset (ℕ → ℕ) := fun π => (segsF n 3).filter (IsSeg n 3 σ π)
  set valid : (ℕ → ℕ) → Finset (ℕ → ℕ) := fun π => (seg π).filter (fun E => ¬ Invalid n 3 π E)
  have hsub : ∀ π, valid π ⊆ seg π := fun π => filter_subset _ _
  have hB : ∀ π ∈ permsF n, (valid π).Nonempty → π ∉ Xset n 3 σ → 2 ≤ (seg π).card := by
    intro π hπ hne hX
    obtain ⟨E, hE⟩ := hne
    simp only [valid, seg, mem_filter] at hE
    have hXc : ¬ Xcond n 3 σ π := fun h => hX (by simp only [Xset, mem_filter]; exact ⟨hπ, h, E, hE.1.2⟩)
    exact two_segs (by omega) (by omega) hσ hπ hE.1.2 hXc
  have hX : (Xset n 3 σ).card ≤ n := (Xset_card σ (by omega) hσ).trans (by omega)
  have hT : ((∑ π ∈ permsF n, (seg π).card : ℕ) : ℤ) =
      ((validPairs n 3 σ).card : ℤ) + ((invPairs n 3 σ).card : ℤ) := by
    have := seg_sum n 3 σ; rw [seg_split_count] at this
    simp only [seg]; rw [this]; push_cast; ring
  have hC : ((invPairs n 3 σ).card : ℤ) ≤ Th n := by
    have := inv_le (n := n) (k := 3) (σ := σ) (by omega) h311
    have e : ((ThK n 3 : ℕ) : ℤ) = Th n := by unfold ThK Th; push_cast; rfl
    rw [← e]; exact_mod_cast this
  have h47' : ((validPairs n 3 σ).card : ℤ) ≤ a n 3 + 7 * 3^(n-3) := by
    rw [h47]
    have p : (3:ℤ)^(n-2) = 3 * 3^(n-3) := by rw [← pow_succ']; congr 1; omega
    have : (0:ℤ) ≤ 3^(n-3) := by positivity
    split_ifs <;> linarith
  have main := left_half_k3 n hn (permsF n) seg valid hsub (Xset n 3 σ) _ _ _ hB hX hT hC h47' h69
  have eq : (permsF n).filter (fun π => (valid π).Nonempty) = AllowSeg n 3 σ := by
    unfold AllowSeg; apply filter_congr
    intro π _
    simp only [valid, seg, Finset.Nonempty, mem_filter]
    constructor
    · rintro ⟨E, ⟨h1, h2⟩, h3⟩; exact ⟨E, h1, h2, h3⟩
    · rintro ⟨E, h1, h2, h3⟩; exact ⟨E, ⟨h1, h2⟩, h3⟩
  rw [eq] at main
  exact_mod_cast main

end
end SL
