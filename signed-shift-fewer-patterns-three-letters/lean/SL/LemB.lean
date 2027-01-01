import SL.LemA

/-!
Lemma B (frozen form): conditions (b)-(e) of Definition 3.1 require the first block, or the last
block, to be empty.  If the blocks that are not frozen carry a non-constant signature, a second
splitting exists that keeps the frozen blocks empty.
-/
namespace SL

/-- s ∈ {0,1} blocks frozen at the start, e ∈ {0,1} at the end. -/
def Frozen (m N s e : ℕ) (c : ℕ → ℕ) : Prop := (s = 1 → c 1 = 0) ∧ (e = 1 → c (m-1) = N)

theorem lemmaB (m N s e : ℕ) (τ : ℕ → Bool) (v : ℕ → ℤ) (c : ℕ → ℕ)
    (hs : s ≤ 1) (he : e ≤ 1) (hm : s + e + 2 ≤ m)
    (hN : 1 ≤ N) (hinj : ∀ i j, i < N → j < N → v i = v j → i = j)
    (hτ : ∃ t, s ≤ t ∧ t + 1 < m - e ∧ τ t ≠ τ (t+1))
    (hS : Split m N τ v c) (hF : Frozen m N s e c) :
    ∃ c', Split m N τ v c' ∧ Frozen m N s e c' ∧ ∃ u, u ≤ m ∧ c' u ≠ c u := by
  obtain ⟨h0, hmN, hmono, hblk⟩ := hS
  obtain ⟨f0, f1⟩ := hF
  have hcs : c s = 0 := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h, h0]
    · have h1 : s = 1 := by omega
      rw [h1]; exact f0 h1
  have hce : c (m - e) = N := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, Nat.sub_zero, hmN]
    · have h1 : e = 1 := by omega
      rw [h1]; exact f1 h1
  -- the sub-splitting on blocks s .. m-e-1
  set m' := m - e - s
  have hsub : Split m' N (fun t => τ (t+s)) v (fun t => c (t+s)) := by
    refine ⟨by simpa using hcs, by show c (m' + s) = N; rw [show m' + s = m - e by omega]; exact hce, ?_, ?_⟩
    · intro t ht; show c (t + s) ≤ c (t + 1 + s); rw [show t + 1 + s = (t+s) + 1 by ring]; exact hmono (t+s) (by omega)
    · intro t ht i h1 h2
      simp only at h1 h2 ⊢
      rw [show t + 1 + s = (t+s) + 1 by ring] at h2; exact hblk (t+s) (by omega) i h1 h2
  obtain ⟨t0, ht0, ht1, hne⟩ := hτ
  obtain ⟨d, ⟨d0, dm, dmono, dblk⟩, u, hu, dne⟩ := lemmaA m' N (fun t => τ (t+s)) v (fun t => c (t+s)) hN hinj
    ⟨t0 - s, by omega, by simpa [show t0 - s + s = t0 by omega, show t0 - s + 1 + s = t0 + 1 by omega] using hne⟩ hsub
  -- glue back
  let c' : ℕ → ℕ := fun t => if t < s then 0 else if m - e < t then N else d (t - s)
  have hc'in : ∀ t, s ≤ t → t ≤ m - e → c' t = d (t - s) := by
    intro t h1 h2; simp only [c']; rw [if_neg (by omega), if_neg (by omega)]
  -- d is bounded by N
  have dle : ∀ u, u ≤ m' → d u ≤ N := by
    intro u hu
    have : ∀ w, u + w ≤ m' → d u ≤ d (u + w) := by
      intro w; induction w with
      | zero => intro _; exact le_refl _
      | succ w ih => intro h; exact (ih (by omega)).trans (by rw [show u + (w+1) = (u+w)+1 by ring]; exact dmono _ (by omega))
    have := this (m' - u) (by omega); rwa [show u + (m' - u) = m' by omega, dm] at this
  refine ⟨c', ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [c']; split_ifs with h h' <;> first | rfl | omega | (rw [show 0 - s = 0 by omega]; exact d0)
  · by_cases h : e = 1
    · simp only [c']; rw [if_neg (by omega), if_pos (by omega)]
    · rw [hc'in m (by omega) (by omega)]; rw [show m - s = m' by omega]; exact dm
  · intro t ht
    by_cases a1 : t + 1 < s
    · simp only [c']; rw [if_pos (by omega), if_pos a1]
    by_cases a2 : t + 1 = s
    · simp only [c']; rw [if_pos (by omega)]; exact Nat.zero_le _
    by_cases a3 : m - e < t
    · simp only [c']; rw [if_neg (by omega), if_pos a3, if_neg (by omega), if_pos (by omega)]
    by_cases a4 : t = m - e
    · simp only [c']; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact dle _ (by omega)
    rw [hc'in t (by omega) (by omega), hc'in (t+1) (by omega) (by omega),
      show t + 1 - s = (t - s) + 1 by omega]
    exact dmono _ (by omega)
  · intro t ht i h1 h2
    by_cases a1 : t < s
    · simp only [c'] at h1 h2; rw [if_pos a1] at h1
      split_ifs at h2 with b1 b2 <;> first | omega | (rw [show t + 1 - s = 0 by omega, d0] at h2; omega)
    by_cases a3 : m - e ≤ t
    · simp only [c'] at h1 h2
      rw [if_neg (by omega)] at h1; rw [if_neg (by omega), if_pos (by omega)] at h2
      split_ifs at h1 with b1
      · omega
      · rw [show t - s = m' by omega, dm] at h1; omega
    rw [hc'in t (by omega) (by omega)] at h1
    rw [hc'in (t+1) (by omega) (by omega), show t + 1 - s = (t - s) + 1 by omega] at h2
    have := dblk (t - s) (by omega) i h1 h2
    simp only at this
    rwa [show t - s + s = t by omega] at this
  · intro h; simp only [c']
    rw [if_neg (by omega), if_neg (by omega), show 1 - s = 0 by omega]; exact d0
  · intro h; simp only [c']
    rw [if_neg (by omega), if_neg (by omega), show m - 1 - s = m' by omega]; exact dm
  · refine ⟨u + s, by omega, ?_⟩
    rw [hc'in (u+s) (by omega) (by omega), show u + s - s = u by omega]; exact dne

end SL
