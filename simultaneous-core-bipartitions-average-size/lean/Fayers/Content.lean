import Fayers.Main

/-!
# Fayers' content definition of `C(s | c)` (stage 2)

Nodes of a partition `λ` are the pairs `(i, j)` (row `i`, column `j`, counted from 0) with
`j < λ_i`. Fayers (Section 2.3) gives the node in row `a`, column `b` (counted from 1) of
component `k` the residue `b - a + c_k` modulo `s`; with rows and columns counted from 0 this is
`j - i + c_k`. The `(s | c)`-content of a multipartition is the multiset of residues of all its
nodes, and a multipartition is an `(s | c)`-core when no other multipartition has the same content.
-/

open Finset

namespace Fayers

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Ptn
variable (l : Ptn)

/-- The nodes `(i, j)` of the Young diagram: row `i`, column `j`, both from `0`, `j < λ_i`. -/
noncomputable def nodes : Finset (ℕ × ℕ) :=
  ((range (Nat.find l.fin)) ×ˢ (range (l.f 0))).filter (fun ij => ij.2 < l.f ij.1)

lemma mem_nodes (i j : ℕ) : (i, j) ∈ l.nodes ↔ j < l.f i := by
  unfold nodes
  rw [mem_filter, mem_product, mem_range, mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨?_, lt_of_lt_of_le h (l.anti (Nat.zero_le i))⟩, h⟩
    by_contra hi; push Not at hi
    have h0 := l.eq_zero_of_ge (Nat.find_spec l.fin) hi
    rw [h0] at h; exact absurd h (Nat.not_lt_zero _)

/-- Fayers' `(s | c)`-content of `λ` with charge `c`: the multiset of residues `j - i + c`
(mod `s`) of its nodes `(i, j)`. -/
noncomputable def content (s : ℕ) (c : ℤ) : Multiset (ZMod s) :=
  l.nodes.val.map (fun ij => (((ij.2 : ℤ) - ij.1 + c : ℤ) : ZMod s))

end Ptn

/-- The `(s | c, d)`-content of a bipartition. -/
noncomputable def content2 (s : ℕ) (c d : ℤ) (p : Ptn × Ptn) : Multiset (ZMod s) :=
  p.1.content s c + p.2.content s d

/-- **Fayers' definition.** `(λ, μ)` is an `(s | c, d)`-core when no other bipartition has the
same `(s | c, d)`-content. -/
def IsCore (s : ℕ) (c d : ℤ) (p : Ptn × Ptn) : Prop :=
  ∀ q : Ptn × Ptn, content2 s c d q = content2 s c d p → q = p

/-! ### Counting residues in intervals -/

/-- indicator of the residue class `r` -/
def ind (s : ℕ) (r : ZMod s) (y : ℤ) : ℤ := if (y : ZMod s) = r then 1 else 0

/-- number of `y ∈ [L, t)` in the class `r` -/
def G (s : ℕ) (r : ZMod s) (L t : ℤ) : ℤ := ∑ y ∈ Ico L t, ind s r y

variable {s : ℕ}

lemma G_self (r : ZMod s) (L : ℤ) : G s r L L = 0 := by simp [G]

lemma G_succ (r : ZMod s) {L t : ℤ} (h : L ≤ t) : G s r L (t + 1) = G s r L t + ind s r t := by
  unfold G
  rw [← Finset.insert_Ico_right_eq_Ico_add_one h, sum_insert (by simp)]; ring

/-- induction over `t ≥ L` -/
lemma int_ind {L : ℤ} (P : ℤ → Prop) (h0 : P L) (hs : ∀ t, L ≤ t → P t → P (t + 1)) :
    ∀ t, L ≤ t → P t := by
  have : ∀ n : ℕ, P (L + n) := by
    intro n; induction n with
    | zero => simpa using h0
    | succ n ih => have := hs _ (by omega) ih; push_cast; rwa [← add_assoc]
  intro t ht
  have := this (t - L).toNat
  rwa [Int.toNat_of_nonneg (by omega), show L + (t - L) = t by ring] at this

lemma G_shift (r : ZMod s) {L' L t : ℤ} (h1 : L' ≤ L) (h2 : L ≤ t) :
    G s r L' t = G s r L' L + G s r L t := by
  refine int_ind (L := L) (fun t => G s r L' t = G s r L' L + G s r L t) (by rw [G_self]; ring)
    (fun t ht ih => ?_) t h2
  rw [G_succ r (by omega), G_succ r ht, ih]; ring

lemma G_sum (r : ZMod s) {L a : ℤ} (h : L ≤ a) (n : ℕ) :
    ∑ j ∈ range n, ind s r (a + j) = G s r L (a + n) - G s r L a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]; push_cast
    rw [← add_assoc, G_succ r (by omega)]; ring

lemma ind_succ (r : ZMod s) (t : ℤ) : ind s (r + 1) (t + 1) = ind s r t := by
  unfold ind; push_cast
  have : ((t : ZMod s) + 1 = r + 1) ↔ ((t : ZMod s) = r) := add_left_inj 1
  simp only [this]

lemma G_class (r : ZMod s) {L t : ℤ} (h : L ≤ t) :
    G s r L t - G s (r + 1) L t = ind s (r + 1) t - ind s (r + 1) L := by
  refine int_ind (L := L) (fun t => G s r L t - G s (r + 1) L t = ind s (r + 1) t - ind s (r + 1) L)
    (by simp [G_self]) (fun t ht ih => ?_) t h
  rw [G_succ r ht, G_succ (r + 1) ht, ind_succ]
  linear_combination ih

lemma G_period [NeZero s] (r : ZMod s) {L t : ℤ} (h : L ≤ t) :
    G s r L (t + s) = G s r L t + 1 := by
  have e := G_sum r h s
  have : ∑ j ∈ range s, ind s r (t + j) = 1 := by
    have hj : ∀ j ∈ range s, ind s r (t + j) = if j = (r - t).val then 1 else 0 := by
      intro j hj
      rw [mem_range] at hj
      unfold ind; push_cast
      have : ((t : ZMod s) + j = r) ↔ j = (r - (t : ZMod s)).val := by
        constructor
        · intro h'
          have : (j : ZMod s) = r - t := by rw [← h']; ring
          rw [← this, ZMod.val_natCast, Nat.mod_eq_of_lt hj]
        · intro h'
          rw [h', ZMod.natCast_zmod_val]; ring
      simp only [this]
    rw [sum_congr rfl hj, sum_ite_eq' (range s), if_pos (mem_range.2 (ZMod.val_lt _))]
  linarith

lemma G_period_mul [NeZero s] (r : ZMod s) {L t : ℤ} (h : L ≤ t) (k : ℕ) :
    G s r L (t + s * k) = G s r L t + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : (0 : ℤ) ≤ s * k := by positivity
    have := G_period r (show L ≤ t + s * k by omega)
    push_cast
    rw [show t + (s : ℤ) * (k + 1) = t + s * k + s by ring, this, ih]; ring

lemma G_congr [NeZero s] (r : ZMod s) {L t t' : ℤ} (h : L ≤ t) (h' : L ≤ t')
    (hc : (t : ZMod s) = t') : s * (G s r L t - G s r L t') = t - t' := by
  have main : ∀ a b : ℤ, L ≤ b → b ≤ a → (a : ZMod s) = b →
      s * (G s r L a - G s r L b) = a - b := by
    intro a b hb hab hc'
    have hd : (s : ℤ) ∣ a - b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hc']; ring
    obtain ⟨k, hk⟩ := hd
    have hs : (0 : ℤ) < s := by have := NeZero.ne s; omega
    have hk0 : 0 ≤ k := by
      by_contra hk0; push Not at hk0
      have : (s : ℤ) * k < 0 := mul_neg_of_pos_of_neg hs hk0
      omega
    have := G_period_mul r hb k.toNat
    rw [Int.toNat_of_nonneg hk0, ← hk, show b + (a - b) = a by ring] at this
    rw [this, hk]; ring
  rcases le_total t' t with h1 | h1
  · exact main t t' h' h1 hc
  · have := main t' t h h1 hc.symm; linarith

/-! ### The content in terms of the beta-set -/

lemma count_map_eq_sum {α : Type*} (S : Finset α) (g : α → ZMod s) (r : ZMod s) :
    ((S.val.map g).count r : ℤ) = ∑ a ∈ S, (if g a = r then 1 else 0) := by
  classical
  rw [Multiset.count_map, sum_boole]
  norm_cast
  simp only [Finset.card, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr (fun a _ => eq_comm)

/-- Residue counts of the content, row by row, through the beta numbers. -/
lemma count_content (l : Ptn) (c : ℤ) (r : ZMod s) {N : ℕ} (hN : l.f N = 0) {L : ℤ}
    (hL : L ≤ c - N) :
    ((l.content s c).count r : ℤ) =
      ∑ i ∈ range N, (G s r L (l.beta i + c + 1) - G s r L (c - i)) := by
  classical
  unfold Ptn.content
  rw [count_map_eq_sum]
  unfold Ptn.nodes
  rw [sum_filter, sum_product]
  have hN0 : Nat.find l.fin ≤ N := Nat.find_min' l.fin hN
  have hrow : ∀ i : ℕ, (∑ j ∈ range (l.f 0), if j < l.f i then
      (if ((((j : ℕ) : ℤ) - (i : ℕ) + c : ℤ) : ZMod s) = r then (1 : ℤ) else 0) else 0) =
      ∑ j ∈ range (l.f i), ind s r ((c - i) + j) := by
    intro i
    rw [← sum_filter]
    have : (range (l.f 0)).filter (fun j => j < l.f i) = range (l.f i) := by
      ext j; simp only [mem_filter, mem_range]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨lt_of_lt_of_le h (l.anti (Nat.zero_le i)), h⟩
    rw [this]
    refine sum_congr rfl (fun j _ => ?_)
    unfold ind; congr 2; push_cast; ring
  simp only [hrow]
  rw [← sum_subset (range_subset_range.2 hN0)]
  · refine sum_congr rfl (fun i hi => ?_)
    rw [mem_range] at hi
    rw [G_sum r (show L ≤ c - i by push_cast; omega)]
    congr 2; unfold Ptn.beta; ring
  · intro i hi hi'
    rw [mem_range] at hi'
    push Not at hi'
    rw [l.beta_of_ge (Nat.find_spec l.fin) hi', show -(i : ℤ) - 1 + c + 1 = c - i by ring]
    ring

lemma card_content (l : Ptn) (s : ℕ) (c : ℤ) : Multiset.card (l.content s c) = l.size := by
  classical
  unfold Ptn.content Ptn.size
  rw [Multiset.card_map, ← Finset.card_def, Ptn.nodes, card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← sum_filter, ← card_eq_sum_ones]
  have : (range (l.f 0)).filter (fun j => j < l.f i) = range (l.f i) := by
    ext j; simp only [mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h (l.anti (Nat.zero_le i)), h⟩⟩
  rw [this, card_range]

/-! ### Moving one bead -/

lemma beta_lt_f0 (l : Ptn) (i : ℕ) : l.beta i < l.f 0 := by
  unfold Ptn.beta; have := l.anti (Nat.zero_le i); omega

lemma beta_le_beta0 (l : Ptn) (i : ℕ) : l.beta i ≤ l.beta 0 :=
  l.beta_strictAnti.antitone (Nat.zero_le i)

lemma top_not_mem (l : Ptn) {k : ℤ} (hk : 0 < k) : l.beta 0 + k ∉ l.B := by
  rintro ⟨i, hi⟩; have := beta_le_beta0 l i; omega

open Classical in
lemma image_filter_B (l : Ptn) {N : ℕ} (hN : l.f N = 0) (h0 : l.f 0 ≤ N) :
    (Ico (-(N : ℤ)) N).filter (· ∈ l.B) = (range N).image l.beta := by
  ext y; rw [mem_filter, mem_Ico, ← l.window hN]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩; refine ⟨⟨h1, ?_⟩, h2⟩
    obtain ⟨i, rfl⟩ := h2; have := beta_lt_f0 l i; omega

/-- Moving one bead from `p ∈ B` to `q ∉ B` gives the beta-set of a partition. -/
theorem exists_swap (l : Ptn) {p q : ℤ} (hp : p ∈ l.B) (hq : q ∉ l.B) :
    ∃ l' : Ptn, l'.B = insert q (l.B \ {p}) := by
  classical
  obtain ⟨N0, hN0⟩ := l.fin
  set N : ℕ := N0 + l.f 0 + p.natAbs + q.natAbs + 1 with hNdef
  have hfN : l.f N = 0 := l.eq_zero_of_ge hN0 (by omega)
  apply exists_ptn_of_maya _ N
  · intro y hy
    have : y ∈ l.B := l.mem_B_of_lt hfN hy
    exact Set.mem_insert_of_mem _ ⟨this, by simp only [Set.mem_singleton_iff]; omega⟩
  · intro y hy hm
    rcases hm with h | ⟨h, _⟩
    · omega
    · obtain ⟨i, rfl⟩ := h; have := beta_lt_f0 l i; omega
  · have hF := image_filter_B l hfN (by omega)
    have hpF : p ∈ (Ico (-(N : ℤ)) N).filter (· ∈ l.B) := by
      rw [hF]; exact (l.window hfN p).1 ⟨hp, by omega⟩
    have hqF : q ∉ ((Ico (-(N : ℤ)) N).filter (· ∈ l.B)).erase p :=
      fun h => hq (mem_filter.1 (mem_of_mem_erase h)).2
    have hc : (insert q (((Ico (-(N : ℤ)) N).filter (· ∈ l.B)).erase p)).card = N := by
      rw [card_insert_of_notMem hqF, card_erase_of_mem hpF, hF,
        card_image_of_injective _ l.beta_strictAnti.injective, card_range]
      omega
    convert hc using 2
    ext y
    simp only [mem_filter, mem_insert, mem_erase, mem_Ico, Set.mem_insert_iff, Set.mem_diff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2 | ⟨h3, h4⟩⟩
      · left; exact h2
      · right; exact ⟨h4, h1, h3⟩
    · rintro (h2 | ⟨h4, h1, h3⟩)
      · subst h2; exact ⟨⟨by omega, by omega⟩, Or.inl rfl⟩
      · exact ⟨h1, Or.inr ⟨h3, h4⟩⟩

/-- How a sum over the beta numbers changes when one bead moves. -/
lemma move_sum {l l' : Ptn} {p q : ℤ} (hp : p ∈ l.B) (hq : q ∉ l.B)
    (h' : l'.B = insert q (l.B \ {p})) (φ : ℤ → ℤ) {N : ℕ} (hN : l.f N = 0) (hN' : l'.f N = 0)
    (hpN : -(N : ℤ) ≤ p) (hqN : -(N : ℤ) ≤ q) :
    ∑ i ∈ range N, φ (l'.beta i) = ∑ i ∈ range N, φ (l.beta i) + φ q - φ p := by
  classical
  have hw : (range N).image l'.beta = insert q (((range N).image l.beta).erase p) := by
    ext y
    rw [← l'.window hN', mem_insert, mem_erase, ← l.window hN, h']
    simp only [Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1 | ⟨h1, h2⟩, h3⟩
      · left; exact h1
      · right; exact ⟨h2, h1, h3⟩
    · rintro (h1 | ⟨h2, h1, h3⟩)
      · subst h1; exact ⟨Or.inl rfl, hqN⟩
      · exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
  have hpw : p ∈ (range N).image l.beta := (l.window hN p).1 ⟨hp, hpN⟩
  have hqw : q ∉ ((range N).image l.beta).erase p :=
    fun h => hq ((l.window hN q).2 (mem_of_mem_erase h)).1
  have i1 := sum_image (f := φ) (s := range N) (fun a _ b _ h => l.beta_strictAnti.injective h)
  have i2 := sum_image (f := φ) (s := range N) (fun a _ b _ h => l'.beta_strictAnti.injective h)
  rw [← i1, ← i2, hw, sum_insert hqw, sum_erase_eq_sub hpw]; ring

/-- How the residue counts change when one bead moves. -/
lemma move_count {l l' : Ptn} {p q : ℤ} (hp : p ∈ l.B) (hq : q ∉ l.B)
    (h' : l'.B = insert q (l.B \ {p})) (c : ℤ) (r : ZMod s) {L : ℤ}
    (hLp : L ≤ p + c + 1) (hLq : L ≤ q + c + 1) :
    ((l'.content s c).count r : ℤ) =
      (l.content s c).count r + G s r L (q + c + 1) - G s r L (p + c + 1) := by
  obtain ⟨N1, hN1⟩ := l.fin
  obtain ⟨N2, hN2⟩ := l'.fin
  set N : ℕ := N1 + N2 + p.natAbs + q.natAbs + (c - L).natAbs + 1 with hNdef
  have hfN : l.f N = 0 := l.eq_zero_of_ge hN1 (by omega)
  have hfN' : l'.f N = 0 := l'.eq_zero_of_ge hN2 (by omega)
  rw [count_content l c r hfN (le_refl _), count_content l' c r hfN' (le_refl _),
    sum_sub_distrib, sum_sub_distrib]
  have := move_sum hp hq h' (fun b => G s r (c - N) (b + c + 1)) hfN hfN' (by omega) (by omega)
  rw [this, G_shift r (show c - (N : ℤ) ≤ L by omega) hLq,
    G_shift r (show c - (N : ℤ) ≤ L by omega) hLp]
  ring

/-- Adding `n` hooks of length `s` (in the first row) adds `n` to every residue count. -/
lemma add_hooks [NeZero s] (n : ℕ) (l : Ptn) :
    ∃ l' : Ptn, l'.size = l.size + s * n ∧
      ∀ (c : ℤ) (r : ZMod s), ((l'.content s c).count r : ℤ) = (l.content s c).count r + n := by
  induction n generalizing l with
  | zero => exact ⟨l, by simp, fun c r => by simp⟩
  | succ n ih =>
    have hs : (0 : ℤ) < s := by have := NeZero.ne s; omega
    have hp : l.beta 0 ∈ l.B := ⟨0, rfl⟩
    have hq := top_not_mem l hs
    obtain ⟨l1, h1⟩ := exists_swap l hp hq
    obtain ⟨l2, hsz, h2⟩ := ih l1
    refine ⟨l2, ?_, fun c r => ?_⟩
    · obtain ⟨N1, hN1⟩ := l.fin
      obtain ⟨N2, hN2⟩ := l1.fin
      set N : ℕ := N1 + N2 + (l.beta 0).natAbs + s + 1 with hNdef
      have hfN : l.f N = 0 := l.eq_zero_of_ge hN1 (by omega)
      have hfN' : l1.f N = 0 := l1.eq_zero_of_ge hN2 (by omega)
      have e := move_sum hp hq h1 id hfN hfN' (by omega) (by omega)
      have s1 := l.size_eq_beta hfN
      have s2 := l1.size_eq_beta hfN'
      simp only [id] at e
      have : (l1.size : ℤ) = l.size + s := by linarith
      have : (l2.size : ℤ) = l.size + s * (n + 1 : ℕ) := by rw [hsz]; push_cast; linarith
      exact_mod_cast this
    · rw [h2, move_count hp hq h1 c r (L := l.beta 0 + c + 1) (by omega) (by omega),
        show l.beta 0 + s + c + 1 = l.beta 0 + c + 1 + s by ring,
        G_period r (le_refl _)]
      push_cast; ring

/-! ### Class counts of the beta-set -/

/-- signed number of beads in class `t` (relative to the empty partition), over the first `N` rows -/
def ccount (s : ℕ) (l : Ptn) (t : ZMod s) (N : ℕ) : ℤ :=
  ∑ i ∈ range N, (ind s t (l.beta i) - ind s t (-(i : ℤ) - 1))

lemma ccount_mono (l : Ptn) (t : ZMod s) {N N' : ℕ} (hN : l.f N = 0) (h : N ≤ N') :
    ccount s l t N' = ccount s l t N := by
  unfold ccount
  symm; apply sum_subset (range_subset_range.2 h)
  intro i _ hi
  rw [mem_range] at hi; push Not at hi
  rw [l.beta_of_ge hN hi]; ring

/-- the canonical class count -/
noncomputable def cc (s : ℕ) (l : Ptn) (t : ZMod s) : ℤ := ccount s l t (Nat.find l.fin)

lemma ccount_eq_cc (l : Ptn) (t : ZMod s) {N : ℕ} (hN : l.f N = 0) : ccount s l t N = cc s l t :=
  ccount_mono l t (Nat.find_spec l.fin) (Nat.find_min' l.fin hN)

lemma count_sub_count (l : Ptn) (c : ℤ) (r : ZMod s) :
    ((l.content s c).count r : ℤ) - (l.content s c).count (r + 1) = cc s l (r - c) := by
  obtain ⟨N, hN⟩ := l.fin
  rw [count_content l c r hN (le_refl (c - N)), count_content l c (r + 1) hN (le_refl _),
    ← sum_sub_distrib, ← ccount_eq_cc l _ hN]
  unfold ccount; refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  have h1 := G_class r (show c - (N : ℤ) ≤ l.beta i + c + 1 by have := l.beta_ge i; omega)
  have h2 := G_class r (show c - (N : ℤ) ≤ c - i by omega)
  have e1 : ind s (r + 1) (l.beta i + c + 1) = ind s (r - c) (l.beta i) := by
    unfold ind; push_cast
    have : ((l.beta i : ZMod s) + c + 1 = r + 1) ↔ ((l.beta i : ZMod s) = r - c) :=
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    simp only [this]
  have e2 : ind s (r + 1) (c - i) = ind s (r - c) (-(i : ℤ) - 1) := by
    unfold ind; push_cast
    have : ((c : ZMod s) - i = r + 1) ↔ (-(i : ZMod s) - 1 = r - c) :=
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    simp only [this]
  linear_combination h1 - h2 + e1 - e2

/-- A bead move inside a residue class keeps the class counts. -/
lemma cc_move [NeZero s] {l l' : Ptn} {p : ℤ} (hp : p ∈ l.B) (hq : p - s ∉ l.B)
    (h' : l'.B = insert (p - s) (l.B \ {p})) (t : ZMod s) : cc s l' t = cc s l t := by
  obtain ⟨N1, hN1⟩ := l.fin
  obtain ⟨N2, hN2⟩ := l'.fin
  set N : ℕ := N1 + N2 + p.natAbs + s + 1 with hNdef
  have hfN : l.f N = 0 := l.eq_zero_of_ge hN1 (by omega)
  have hfN' : l'.f N = 0 := l'.eq_zero_of_ge hN2 (by omega)
  rw [← ccount_eq_cc l t hfN, ← ccount_eq_cc l' t hfN']
  unfold ccount
  rw [sum_sub_distrib, sum_sub_distrib, move_sum hp hq h' (ind s t) hfN hfN' (by omega) (by omega)]
  have : ind s t (p - s) = ind s t p := by unfold ind; push_cast; simp
  rw [this]; ring

lemma size_move {l l' : Ptn} {p q : ℤ} (hp : p ∈ l.B) (hq : q ∉ l.B)
    (h' : l'.B = insert q (l.B \ {p})) : (l'.size : ℤ) = l.size + q - p := by
  obtain ⟨N1, hN1⟩ := l.fin
  obtain ⟨N2, hN2⟩ := l'.fin
  set N : ℕ := N1 + N2 + p.natAbs + q.natAbs + 1 with hNdef
  have hfN : l.f N = 0 := l.eq_zero_of_ge hN1 (by omega)
  have hfN' : l'.f N = 0 := l'.eq_zero_of_ge hN2 (by omega)
  have e := move_sum hp hq h' id hfN hfN' (by omega) (by omega)
  simp only [id] at e
  rw [l.size_eq_beta hfN, l'.size_eq_beta hfN', e]; ring

/-- Removing rim `s`-hooks: every partition reduces to an `s`-core with the same class counts. -/
theorem reduce_core [NeZero s] (l : Ptn) :
    ∃ k : Ptn, ∃ w : ℕ, (∀ y ∈ k.B, y - s ∈ k.B) ∧ l.size = k.size + s * w ∧
      (∀ t, cc s k t = cc s l t) ∧ (w = 0 → k = l) := by
  induction h : l.size using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    by_cases hc : ∀ y ∈ l.B, y - s ∈ l.B
    · exact ⟨l, 0, hc, by simp [h], fun t => rfl, fun _ => rfl⟩
    · push Not at hc
      obtain ⟨y, hy, hys⟩ := hc
      obtain ⟨l1, h1⟩ := exists_swap l hy hys
      have hsz := size_move hy hys h1
      have hs : (0 : ℤ) < s := by have := NeZero.ne s; omega
      have hlt : l1.size < n := by rw [← h]; zify; linarith
      obtain ⟨k, w, hk, hkw, hcc, _⟩ := ih l1.size hlt l1 rfl
      refine ⟨k, w + 1, hk, ?_, fun t => by rw [hcc t, cc_move hy hys h1 t], fun h => by omega⟩
      zify at hkw ⊢; rw [← h]; push_cast; linarith

/-- the empty partition has beta-set `{y < 0}` -/
lemma empty_B : Ptn.empty.B = {y | y < 0} := by
  ext y; constructor
  · rintro ⟨i, rfl⟩; simp [Ptn.beta, Ptn.empty]; omega
  · intro hy
    refine ⟨(-y - 1).toNat, ?_⟩
    simp only [Ptn.beta, Ptn.empty]; simp at hy ⊢; omega

lemma empty_maya [NeZero s] : Ptn.empty.B = maya (fun r : ZMod s => (r.val : ℤ)) := by
  rw [empty_B]; ext y
  simp only [Set.mem_setOf_eq, maya]
  rw [ZMod.val_intCast]
  have hs : (0 : ℤ) < s := by have := NeZero.ne s; omega
  have h1 := Int.emod_nonneg y hs.ne'
  have h2 := Int.mul_ediv_add_emod y s
  constructor
  · intro h; omega
  · intro h; by_contra h'; push Not at h'
    have : 0 ≤ y / s := Int.ediv_nonneg h' hs.le
    nlinarith

lemma sum_ind_core [NeZero s] (l : Ptn) {x : ZMod s → ℤ} (hx : Valid x) (hB : l.B = maya x)
    (t : ZMod s) {Kn : ℕ} (hfK : l.f Kn = 0) (hK : (s : ℤ) ∣ (Kn : ℤ))
    (hxK : ∀ r, -(Kn : ℤ) ≤ x r) :
    (s : ℤ) * ∑ i ∈ range Kn, ind s t (l.beta i) = x t - t.val + Kn := by
  have hset : (range Kn).image l.beta = win x (Kn : ℤ) := by
    ext y; rw [mem_win hx hK hxK, ← hB, ← l.window hfK]
  have hK0 : (((Kn : ℤ) : ℤ) : ZMod s) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hK
  rw [← sum_image (f := ind s t) (fun a _ b _ h => l.beta_strictAnti.injective h), hset]
  unfold win
  rw [sum_image (win_injOn hK), sum_sigma]
  have : ∀ r : ZMod s, ∑ j ∈ range (cnt x Kn r), ind s t ((r.val : ℤ) - Kn + s * j) =
      if r = t then (cnt x Kn r : ℤ) else 0 := by
    intro r
    have hr : ∀ j : ℕ, ((((r.val : ℤ) - Kn + s * j : ℤ)) : ZMod s) = r := by
      intro j
      push_cast; rw [ZMod.natCast_zmod_val]
      have : (((Kn : ℤ)) : ZMod s) = 0 := hK0
      push_cast at this; rw [this]; simp
    unfold ind
    simp only [hr]
    split_ifs <;> simp
  rw [sum_congr rfl (fun r _ => this r), sum_ite_eq' univ t, if_pos (mem_univ _),
    s_mul_cnt hx hK hxK t]

/-- For an `s`-core with `s`-set `x`: `s · cc = x_t - t`. -/
lemma cc_core [NeZero s] (l : Ptn) {x : ZMod s → ℤ} (hx : Valid x) (hB : l.B = maya x)
    (t : ZMod s) : (s : ℤ) * cc s l t = x t - t.val := by
  obtain ⟨N, hN⟩ := l.fin
  set M : ℕ := N + ∑ r, (x r).natAbs + 1
  set Kn : ℕ := s * M
  have hs1 : 1 ≤ s := by have := NeZero.ne s; omega
  have hKn : N ≤ Kn := by
    calc N ≤ M := by omega
      _ ≤ s * M := Nat.le_mul_of_pos_left _ (by omega)
  have hfK : l.f Kn = 0 := l.eq_zero_of_ge hN hKn
  have hK : (s : ℤ) ∣ (Kn : ℤ) := ⟨M, by simp [Kn]⟩
  have hxK : ∀ r, -(Kn : ℤ) ≤ x r := by
    intro r
    have h1 : (x r).natAbs ≤ ∑ r, (x r).natAbs :=
      Finset.single_le_sum (f := fun r => (x r).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ r)
    have h2 : M ≤ Kn := Nat.le_mul_of_pos_left _ (by omega)
    have : ((x r).natAbs : ℤ) ≤ Kn := by exact_mod_cast le_trans h1 (by omega)
    omega
  have hvK : ∀ r : ZMod s, -(Kn : ℤ) ≤ (r.val : ℤ) := fun r => by
    have : (0 : ℤ) ≤ r.val := by positivity
    omega
  have hval : Valid (fun r : ZMod s => (r.val : ℤ)) := fun r => val_cast r
  have hfK0 : Ptn.empty.f Kn = 0 := rfl
  have e1 := sum_ind_core l hx hB t hfK hK hxK
  have e2 := sum_ind_core Ptn.empty hval empty_maya t hfK0 hK hvK
  have hb : ∀ i : ℕ, Ptn.empty.beta i = -(i : ℤ) - 1 := fun i => by simp [Ptn.beta, Ptn.empty]
  simp only [hb] at e2
  rw [← ccount_eq_cc l t hfK]
  unfold ccount; rw [sum_sub_distrib, mul_sub, e1, e2]; ring

end Fayers
