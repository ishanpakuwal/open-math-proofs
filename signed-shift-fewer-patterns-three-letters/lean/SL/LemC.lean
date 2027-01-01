import Mathlib

/-!
Lemma C (injectivity of invalid segmentations), abstract form.
Indices 1..n with n = b + 2c.  z : letters, neg : which letters reverse the order.
`L310 π` is Lemma 3.10 of Elizalde–Moore for the order π on indices 1..n with prefix z.
-/
namespace SL

variable (b c : ℕ) (z : ℕ → ℕ) (neg : ℕ → Prop) [DecidablePred neg]

/-- Lemma 3.10 of Elizalde–Moore, as a property of an order π on 1..n with prefix z. -/
def L310 (π : ℕ → ℤ) : Prop :=
  ∀ i j, 1 ≤ i → i < b + 2*c → 1 ≤ j → j < b + 2*c → π i < π j →
    z i < z j ∨ (z i = z j ∧ (¬ neg (z i) → π (i+1) < π (j+1)) ∧ (neg (z i) → π (j+1) < π (i+1)))

/-- the infinite word z[i, n-1] q^∞ with q = z[b+c, n-1] -/
def W (i t : ℕ) : ℕ := if i + t < b + 2*c then z (i+t) else z (b + c + (i + t - (b + 2*c)) % c)

lemma W_succ (i t : ℕ) : W b c z (i+1) t = W b c z i (t+1) := by
  unfold W; rw [show i + 1 + t = i + (t+1) by ring]

lemma W_top (hc : 1 ≤ c) : W b c z (b+c) = W b c z (b+2*c) := by
  funext t; unfold W
  by_cases ht : t < c
  · rw [if_pos (by omega), if_neg (by omega), Nat.mod_eq_of_lt (by omega : b+2*c+t-(b+2*c) < c)]
    congr 1; omega
  · rw [if_neg (by omega), if_neg (by omega)]
    congr 2
    rw [show b + c + t - (b + 2*c) = t - c by omega, show b + 2*c + t - (b+2*c) = t by omega]
    conv_rhs => rw [show t = (t - c) + c by omega]
    rw [Nat.add_mod_right]

def D (π π' : ℕ → ℤ) (i j : ℕ) : Prop :=
  (π i < π j ∧ π' j < π' i) ∨ (π j < π i ∧ π' i < π' j)

lemma D_symm {π π' : ℕ → ℤ} {i j : ℕ} (h : D π π' i j) : D π π' j i := by
  unfold D at *; tauto

section
variable {b c z neg}
variable {π π' : ℕ → ℤ} (hc : 1 ≤ c) (hb : 1 ≤ b)
  (hL : L310 b c z neg π) (hL' : L310 b c z neg π')

include hL hL' in
/-- push: a discordant pair below n with equal letters moves one step right. -/
lemma push {i j : ℕ} (hi : 1 ≤ i) (hin : i < b+2*c) (hj : 1 ≤ j) (hjn : j < b+2*c)
    (hD : D π π' i j) : z i = z j ∧ D π π' (i+1) (j+1) := by
  unfold D at hD
  rcases hD with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hL i j hi hin hj hjn h1 with h | ⟨e, a1, a2⟩
    · rcases hL' j i hj hjn hi hin h2 with h' | ⟨e', _, _⟩ <;> omega
    · rcases hL' j i hj hjn hi hin h2 with h' | ⟨e', b1, b2⟩
      · omega
      · refine ⟨e, ?_⟩
        unfold D
        by_cases hn : neg (z i)
        · have hn' : neg (z j) := e ▸ hn
          right; exact ⟨a2 hn, b2 hn'⟩
        · have hn' : ¬ neg (z j) := e ▸ hn
          left; exact ⟨a1 hn, b1 hn'⟩
  · rcases hL j i hj hjn hi hin h1 with h | ⟨e, a1, a2⟩
    · rcases hL' i j hi hin hj hjn h2 with h' | ⟨e', _, _⟩ <;> omega
    · rcases hL' i j hi hin hj hjn h2 with h' | ⟨e', b1, b2⟩
      · omega
      · refine ⟨e.symm, ?_⟩
        unfold D
        by_cases hn : neg (z j)
        · have hn' : neg (z i) := e ▸ hn
          left; exact ⟨a2 hn, b2 hn'⟩
        · have hn' : ¬ neg (z i) := e ▸ hn
          right; exact ⟨a1 hn, b1 hn'⟩

include hL hL' in
lemma no_D_diff {i j : ℕ} (hi : 1 ≤ i) (hin : i < b+2*c) (hj : 1 ≤ j) (hjn : j < b+2*c)
    (hz : z i ≠ z j) : ¬ D π π' i j := fun hD => hz (push hL hL' hi hin hj hjn hD).1

end

/-- adjacency: π_n and π_{n-c} are consecutive values -/
def Adj (π : ℕ → ℤ) : Prop :=
  π (b + c) + 1 = π (b + 2*c) ∧ π (b + 2*c) < π b ∧
  ∀ i j, 1 ≤ i → i ≤ b + 2*c → 1 ≤ j → j ≤ b + 2*c → π i = π j → i = j

section
variable {b c z neg}
variable {π π' : ℕ → ℤ} (hc : 1 ≤ c) (hb : 1 ≤ b)
  (hL : L310 b c z neg π) (hL' : L310 b c z neg π') (hA : Adj b c π) (hA' : Adj b c π')

include hA hA' in
lemma swap {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ b+2*c) (h1 : m ≠ b+2*c) (h2 : m ≠ b+c)
    (hD : D π π' m (b+2*c)) : D π π' m (b+c) := by
  obtain ⟨e, -, inj⟩ := hA; obtain ⟨e', -, inj'⟩ := hA'
  have n1 : π m ≠ π (b+c) := fun h => h2 (inj _ _ hm hmn (by omega) (by omega) h)
  have n2 : π' m ≠ π' (b+c) := fun h => h2 (inj' _ _ hm hmn (by omega) (by omega) h)
  unfold D at *
  rcases hD with ⟨a, a'⟩ | ⟨a, a'⟩
  · left; constructor
    · rcases lt_or_gt_of_ne n1 with h | h; exact h; omega
    · omega
  · right; constructor
    · omega
    · rcases lt_or_gt_of_ne n2 with h | h; exact h; omega

include hA hA' in
lemma no_D_top1 : ¬ D π π' (b+c) (b+2*c) := by
  obtain ⟨e, _, _⟩ := hA; obtain ⟨e', _, _⟩ := hA'
  unfold D; omega

include hA hA' in
lemma no_D_top2 : ¬ D π π' b (b+2*c) := by
  obtain ⟨_, e, _⟩ := hA; obtain ⟨_, e', _⟩ := hA'
  unfold D; omega

include hc hL hL' hA hA' in
/-- non-tie case, by induction on the first difference -/
lemma no_D_nontie : ∀ δ i j, 1 ≤ i → i ≤ b+2*c → 1 ≤ j → j ≤ b+2*c →
    W b c z i δ ≠ W b c z j δ → (∀ t < δ, W b c z i t = W b c z j t) → ¬ D π π' i j := by
  intro δ
  induction δ with
  | zero =>
    -- both below n handled; if one equals n, swap to b+c (same W)
    have key : ∀ i j, 1 ≤ i → i < b+2*c → 1 ≤ j → j < b+2*c →
        W b c z i 0 ≠ W b c z j 0 → ¬ D π π' i j := by
      intro i j hi hin hj hjn hW
      apply no_D_diff hL hL' hi hin hj hjn
      unfold W at hW; rwa [if_pos (by omega), if_pos (by omega)] at hW
    intro i j hi hin hj hjn hW _
    rcases Nat.lt_or_ge i (b+2*c) with h1 | h1 <;> rcases Nat.lt_or_ge j (b+2*c) with h2 | h2
    · exact key i j hi h1 hj h2 hW
    · have hj' : j = b+2*c := by omega
      subst hj'
      have hne : i ≠ b + c := by
        intro h; subst h; exact hW (by rw [W_top b c z hc])
      intro hD
      exact key i (b+c) hi h1 (by omega) (by omega) (by rw [W_top b c z hc]; exact hW)
        (swap hA hA' hi hin (by omega) hne hD)
    · have hi' : i = b+2*c := by omega
      subst hi'
      have hne : j ≠ b + c := by
        intro h; subst h; exact hW (by rw [W_top b c z hc])
      intro hD
      exact key j (b+c) hj h2 (by omega) (by omega) (by rw [W_top b c z hc]; exact fun h => hW h.symm)
        (swap hA hA' hj hjn (by omega) hne (D_symm hD))
    · intro _; exact hW (by rw [show i = j by omega])
  | succ d ih =>
    have key : ∀ i j, 1 ≤ i → i < b+2*c → 1 ≤ j → j < b+2*c →
        W b c z i (d+1) ≠ W b c z j (d+1) → (∀ t < d+1, W b c z i t = W b c z j t) → ¬ D π π' i j := by
      intro i j hi hin hj hjn hW hlt hD
      obtain ⟨_, hD'⟩ := push hL hL' hi hin hj hjn hD
      refine ih (i+1) (j+1) (by omega) (by omega) (by omega) (by omega) ?_ ?_ hD'
      · rw [W_succ, W_succ]; exact hW
      · intro t ht; rw [W_succ, W_succ]; exact hlt (t+1) (by omega)
    intro i j hi hin hj hjn hW hlt
    rcases Nat.lt_or_ge i (b+2*c) with h1 | h1 <;> rcases Nat.lt_or_ge j (b+2*c) with h2 | h2
    · exact key i j hi h1 hj h2 hW hlt
    · have hj' : j = b+2*c := by omega
      subst hj'
      have hne : i ≠ b + c := by
        intro h; subst h; exact hW (by rw [W_top b c z hc])
      intro hD
      refine key i (b+c) hi h1 (by omega) (by omega) (by rw [W_top b c z hc]; exact hW) ?_
        (swap hA hA' hi hin (by omega) hne hD)
      intro t ht; rw [W_top b c z hc]; exact hlt t ht
    · have hi' : i = b+2*c := by omega
      subst hi'
      have hne : j ≠ b + c := by
        intro h; subst h; exact hW (by rw [W_top b c z hc])
      intro hD
      refine key j (b+c) hj h2 (by omega) (by omega) (by rw [W_top b c z hc]; exact fun h => hW h.symm) ?_
        (swap hA hA' hj hjn (by omega) hne (D_symm hD))
      intro t ht; rw [W_top b c z hc]; exact (hlt t ht).symm
    · intro _; exact hW (by rw [show i = j by omega])

end

lemma W_shift (i s t : ℕ) : W b c z (i+s) t = W b c z i (t+s) := by
  unfold W; rw [show i + s + t = i + (t+s) by ring]

lemma W_top_val (t : ℕ) : W b c z (b+2*c) t = z (b + c + t % c) := by
  unfold W; rw [if_neg (by omega)]; congr 2; rw [show b + 2*c + t - (b+2*c) = t by omega]

lemma W_top_per (hc : 1 ≤ c) (t : ℕ) : W b c z (b+2*c) (t + c) = W b c z (b+2*c) t := by
  rw [W_top_val, W_top_val, Nat.add_mod_right]

/-- q = z[b+c, n-1] is primitive: it differs from each of its non-trivial rotations -/
def Prim : Prop := ∀ r, 0 < r → r < c → ∃ t < c, z (b + c + (t + r) % c) ≠ z (b + c + t)

section
variable {b c z neg}
variable {π π' : ℕ → ℤ} (hc : 1 ≤ c) (hb : 1 ≤ b)
  (hL : L310 b c z neg π) (hL' : L310 b c z neg π') (hA : Adj b c π) (hA' : Adj b c π')

include hL hL' in
lemma push_many : ∀ s i j, 1 ≤ i → 1 ≤ j → i + s ≤ b+2*c → j + s ≤ b+2*c →
    (s > 0 → i + s < b + 2*c + 1 ∧ i < b+2*c ∧ j < b+2*c) →
    (∀ t < s, i + t < b+2*c ∧ j + t < b+2*c) → D π π' i j → D π π' (i+s) (j+s) := by
  intro s
  induction s with
  | zero => intro i j _ _ _ _ _ _ h; simpa using h
  | succ s ih =>
    intro i j hi hj his hjs _ hall hD
    have h0 := hall 0 (by omega)
    obtain ⟨_, hD1⟩ := push hL hL' hi (by omega) hj (by omega) hD
    have := ih (i+1) (j+1) (by omega) (by omega) (by omega) (by omega)
      (fun _ => ⟨by omega, by have := hall 1; omega, by have := hall 1; omega⟩)
      (fun t ht => by have := hall (t+1) (by omega); constructor <;> omega) hD1
    rwa [show i + 1 + s = i + (s+1) by ring, show j + 1 + s = j + (s+1) by ring] at this

include hc hL hL' hA hA' in
lemma no_D_tie_top (hP : Prim b c z) : ∀ L i, 1 ≤ i → i + L = b + 2*c → 1 ≤ L →
    W b c z i = W b c z (b+2*c) → ¬ D π π' i (b+2*c) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro i hi hiL hL1 hW hD
    rcases Nat.lt_or_ge L c with h | h
    · -- primitivity contradiction
      obtain ⟨t, ht, hne⟩ := hP L hL1 h
      apply hne
      have e1 : W b c z (b+2*c) (t + L) = W b c z (b+2*c) t := by
        rw [← hW, ← W_shift, hiL, hW]
      rw [W_top_val, W_top_val, Nat.mod_eq_of_lt ht] at e1
      exact e1
    rcases Nat.eq_or_lt_of_le h with h | h
    · have : i = b + c := by omega
      subst this; exact no_D_top1 hA hA' hD
    by_cases h2 : L = 2*c
    · have : i = b := by omega
      subst this; exact no_D_top2 hA hA' hD
    have hD2 := swap hA hA' hi (by omega) (by omega) (by omega) hD
    have hD3 := push_many hL hL' c i (b+c) hi (by omega) (by omega) (by omega)
      (fun _ => ⟨by omega, by omega, by omega⟩) (fun t ht => ⟨by omega, by omega⟩) hD2
    rw [show b + c + c = b + 2*c by ring] at hD3
    refine ih (L - c) (by omega) (i + c) (by omega) (by omega) (by omega) ?_ hD3
    funext t; rw [W_shift, hW, W_top_per b c z hc]

include hc hb hL hL' hA hA' in
theorem no_D (hP : Prim b c z) : ∀ i j, 1 ≤ i → i ≤ b+2*c → 1 ≤ j → j ≤ b+2*c → ¬ D π π' i j := by
  -- tie pairs
  have tie : ∀ i j, 1 ≤ i → i < j → j ≤ b+2*c → W b c z i = W b c z j → ¬ D π π' i j := by
    intro i j hi hij hj hW hD
    have hD' := push_many hL hL' (b+2*c-j) i j hi (by omega) (by omega) (by omega)
      (fun _ => ⟨by omega, by omega, by omega⟩) (fun t ht => ⟨by omega, by omega⟩) hD
    rw [show j + (b+2*c-j) = b+2*c by omega] at hD'
    refine no_D_tie_top hc hL hL' hA hA' hP (j - i) (i + (b+2*c-j)) (by omega) (by omega) (by omega) ?_ hD'
    funext t
    have : W b c z j = W b c z (b+2*c) ∨ True := Or.inr trivial
    rw [W_shift, hW, ← W_shift, show j + (b+2*c-j) = b+2*c by omega]
  intro i j hi hin hj hjn hD
  by_cases hW : W b c z i = W b c z j
  · rcases lt_trichotomy i j with h | h | h
    · exact tie i j hi h hjn hW hD
    · subst h; unfold D at hD; omega
    · exact tie j i hj h hin hW.symm (D_symm hD)
  · have hex : ∃ t, W b c z i t ≠ W b c z j t := by
      by_contra hno; push Not at hno; exact hW (funext hno)
    classical
    exact no_D_nontie hc hL hL' hA hA' (Nat.find hex) i j hi hin hj hjn (Nat.find_spec hex)
      (fun t ht => by have := Nat.find_min hex ht; push Not at this; exact this) hD

include hc hb hL hL' hA hA' in
/-- **Lemma C.** Two orders with the same prefix, the same type and the same period agree. -/
theorem lemmaC (hP : Prim b c z) : ∀ i j, 1 ≤ i → i ≤ b+2*c → 1 ≤ j → j ≤ b+2*c →
    (π i < π j ↔ π' i < π' j) := by
  intro i j hi hin hj hjn
  have h := no_D hc hb hL hL' hA hA' hP i j hi hin hj hjn
  obtain ⟨_, _, inj⟩ := hA; obtain ⟨_, _, inj'⟩ := hA'
  unfold D at h
  by_cases hij : i = j
  · subst hij; simp
  have n1 : π i ≠ π j := fun e => hij (inj _ _ hi hin hj hjn e)
  have n2 : π' i ≠ π' j := fun e => hij (inj' _ _ hi hin hj hjn e)
  constructor
  · intro a; rcases lt_or_gt_of_ne n2 with b' | b'; exact b'; exact absurd ⟨a, b'⟩ (fun x => h (Or.inl x))
  · intro a; rcases lt_or_gt_of_ne n1 with b' | b'; exact b'; exact absurd ⟨b', a⟩ (fun x => h (Or.inr x))

end
end SL
