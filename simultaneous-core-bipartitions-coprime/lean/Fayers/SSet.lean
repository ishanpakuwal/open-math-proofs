import Fayers.Partition

/-!
# s-sets of s-cores

For an s-core `λ` (beta-set closed under `y ↦ y - s`), the s-set is the function
`x : ZMod s → ℤ`, `x r` = least element of the class `r` not in `B λ`.
Then `B λ = {y | y < x (y mod s)}`, `Σ x r = Σ r.val`, and `2 s |λ| = Σ x r ^ 2 - Σ r.val ^ 2`.
Conversely every valid `x` with the right sum is the s-set of a partition.
-/

open Finset

namespace Fayers

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {s : ℕ} [NeZero s]

/-- `x r ≡ r (mod s)` for every residue `r`. -/
def Valid (x : ZMod s → ℤ) : Prop := ∀ r, ((x r : ℤ) : ZMod s) = r

/-- The Maya diagram (beta-set) with s-set `x`. -/
def maya (x : ZMod s → ℤ) : Set ℤ := {y | y < x (y : ZMod s)}

lemma val_cast (r : ZMod s) : (((r.val : ℤ)) : ZMod s) = r := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

lemma dvd_sub_val {x : ZMod s → ℤ} (hx : Valid x) (r : ZMod s) : (s : ℤ) ∣ x r - r.val := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hx r, ZMod.natCast_zmod_val]; simp

lemma dvd_sub_val' (y : ℤ) : (s : ℤ) ∣ y - ((y : ZMod s).val : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val]; simp

lemma val_lt' (r : ZMod s) : (r.val : ℤ) < s := by exact_mod_cast ZMod.val_lt r

lemma sum_val (s : ℕ) [NeZero s] : 2 * ∑ r : ZMod s, (r.val : ℤ) = s * (s - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by have := NeZero.ne s; omega⟩
  change 2 * ∑ r : Fin (n + 1), ((r : ℕ) : ℤ) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℤ)) (n + 1)]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

lemma sum_val_sq (s : ℕ) [NeZero s] :
    6 * ∑ r : ZMod s, (r.val : ℤ) ^ 2 = (s - 1) * s * (2 * s - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by have := NeZero.ne s; omega⟩
  change 6 * ∑ r : Fin (n + 1), ((r : ℕ) : ℤ) ^ 2 = _
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℤ) ^ 2) (n + 1)]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

lemma two_sum_ap (c d : ℤ) (L : ℕ) :
    2 * ∑ j ∈ range L, (c + d * j) = 2 * L * c + d * L * (L - 1) := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

section window

variable (x : ZMod s → ℤ) (K : ℤ)

/-- number of elements of class `r` of `maya x` in `[-K, ∞)`. -/
def cnt (r : ZMod s) : ℕ := ((x r - r.val + K) / s).toNat

/-- the window `{y ∈ maya x | -K ≤ y}` listed class by class. -/
def win : Finset ℤ :=
  (univ.sigma fun r : ZMod s => range (cnt x K r)).image
    (fun p => (p.1.val : ℤ) - K + s * p.2)

variable {x K}

lemma s_mul_cnt (hx : Valid x) (hK : (s : ℤ) ∣ K) (hxK : ∀ r, -K ≤ x r) (r : ZMod s) :
    (s : ℤ) * cnt x K r = x r - r.val + K := by
  have hs : (0 : ℤ) < s := by have := NeZero.ne s; omega
  have hd : (s : ℤ) ∣ x r - r.val + K := dvd_add (dvd_sub_val hx r) hK
  obtain ⟨q, hq⟩ := hd
  have h1 := hxK r
  have h2 := val_lt' r
  have hq0 : 0 ≤ q := by
    by_contra h; push Not at h
    have : (s : ℤ) * q ≤ -s := by nlinarith
    omega
  unfold cnt; rw [hq, Int.mul_ediv_cancel_left _ (by omega), Int.toNat_of_nonneg hq0]

lemma mem_win (hx : Valid x) (hK : (s : ℤ) ∣ K) (hxK : ∀ r, -K ≤ x r) (y : ℤ) :
    y ∈ win x K ↔ (y ∈ maya x ∧ -K ≤ y) := by
  have hs : (0 : ℤ) < s := by have := NeZero.ne s; omega
  have hK0 : ((K : ℤ) : ZMod s) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hK
  constructor
  · intro h
    obtain ⟨⟨r, j⟩, hp, rfl⟩ := mem_image.1 h
    rw [mem_sigma, mem_range] at hp
    have hr : (((r.val : ℤ) - K + s * j : ℤ) : ZMod s) = r := by
      push_cast; rw [ZMod.natCast_zmod_val]
      have : ((K : ℤ) : ZMod s) = 0 := hK0
      rw [this]; simp
    refine ⟨?_, ?_⟩
    · show _ < x _
      rw [hr]
      have := s_mul_cnt hx hK hxK r
      have hj : (j : ℤ) + 1 ≤ cnt x K r := by exact_mod_cast hp.2
      nlinarith
    · have : (0 : ℤ) ≤ s * j := by positivity
      have := (ZMod.val (r : ZMod s)).cast_nonneg (α := ℤ)
      linarith
  · rintro ⟨hy, hyK⟩
    set r : ZMod s := (y : ZMod s)
    have hd : (s : ℤ) ∣ y - r.val + K := dvd_add (dvd_sub_val' y) hK
    obtain ⟨j, hj⟩ := hd
    have h2 := val_lt' r
    have hv0 : (0 : ℤ) ≤ r.val := by positivity
    have hj0 : 0 ≤ j := by
      by_contra h; push Not at h
      have : (s : ℤ) * j ≤ -s := by nlinarith
      omega
    refine mem_image.2 ⟨⟨r, j.toNat⟩, ?_, ?_⟩
    · rw [mem_sigma, mem_range]
      refine ⟨mem_univ _, ?_⟩
      have hc := s_mul_cnt hx hK hxK r
      have hy' : y < x r := hy
      have : (s : ℤ) * j < s * cnt x K r := by rw [hc]; linarith
      have : j < cnt x K r := lt_of_mul_lt_mul_left this hs.le
      show j.toNat < cnt x K r
      omega
    · show ((r.val : ℤ)) - K + (s : ℤ) * ((j.toNat : ℕ) : ℤ) = y
      rw [Int.toNat_of_nonneg hj0]; linarith

lemma win_injOn (hK : (s : ℤ) ∣ K) :
    Set.InjOn (fun p : (Σ _ : ZMod s, ℕ) => (p.1.val : ℤ) - K + s * p.2)
      ↑(univ.sigma fun r : ZMod s => range (cnt x K r)) := by
  have hK0 : ((K : ℤ) : ZMod s) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hK
  have hs : (0 : ℤ) < s := by have := NeZero.ne s; omega
  rintro ⟨r, j⟩ _ ⟨r', j'⟩ _ h
  simp only at h
  have hr : r = r' := by
    have := congrArg (fun z : ℤ => (z : ZMod s)) h
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val, hK0, ZMod.natCast_self, zero_mul, sub_zero, add_zero] at this
    exact this
  subst hr
  have : (s : ℤ) * j = s * j' := by linarith
  have : (j : ℤ) = j' := mul_left_cancel₀ hs.ne' this
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]; exact_mod_cast this

lemma card_win (hK : (s : ℤ) ∣ K) : (win x K).card = ∑ r, cnt x K r := by
  unfold win; rw [card_image_of_injOn (win_injOn hK), card_sigma]; simp

lemma sum_win (hK : (s : ℤ) ∣ K) :
    ∑ y ∈ win x K, y = ∑ r, ∑ j ∈ range (cnt x K r), ((r.val : ℤ) - K + s * j) := by
  unfold win; rw [sum_image (win_injOn hK), sum_sigma]

end window

/-- The main computation: if the beta-set of `λ` is `maya x` for a valid `x`, then
`Σ x = Σ r.val` and `2 s |λ| = Σ x^2 - Σ r.val^2`. -/
theorem size_of_maya (l : Ptn) {x : ZMod s → ℤ} (hx : Valid x) (hB : l.B = maya x) :
    ∑ r, x r = ∑ r : ZMod s, (r.val : ℤ) ∧
    2 * s * (l.size : ℤ) = ∑ r, x r ^ 2 - ∑ r : ZMod s, (r.val : ℤ) ^ 2 := by
  obtain ⟨N, hN⟩ := l.fin
  set M : ℕ := N + ∑ r, (x r).natAbs
  set Kn : ℕ := s * M
  have hs1 : 1 ≤ s := by have := NeZero.ne s; omega
  have hKn : N ≤ Kn := by
    calc N ≤ M := Nat.le_add_right _ _
      _ ≤ s * M := Nat.le_mul_of_pos_left _ (by omega)
  have hfK : l.f Kn = 0 := l.eq_zero_of_ge hN hKn
  set K : ℤ := (Kn : ℤ)
  have hK : (s : ℤ) ∣ K := ⟨M, by simp [K, Kn]⟩
  have hxK : ∀ r, -K ≤ x r := by
    intro r
    have h1 : (x r).natAbs ≤ ∑ r, (x r).natAbs :=
      Finset.single_le_sum (f := fun r => (x r).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ r)
    have h2 : M ≤ Kn := Nat.le_mul_of_pos_left _ (by omega)
    have : ((x r).natAbs : ℤ) ≤ K := by
      simp only [K]; exact_mod_cast le_trans h1 (le_trans (Nat.le_add_left _ _) h2)
    omega
  have hset : (range Kn).image l.beta = win x K := by
    ext y; rw [mem_win hx hK hxK, ← hB, ← l.window hfK]
  have hc := fun r => s_mul_cnt hx hK hxK r
  -- card
  have hcard : (Kn : ℤ) = ∑ r, (cnt x K r : ℤ) := by
    have := congrArg Finset.card hset
    rw [card_image_of_injective _ l.beta_strictAnti.injective, card_range, card_win hK] at this
    exact_mod_cast this
  have hsum1 : ∑ r, x r = ∑ r : ZMod s, (r.val : ℤ) := by
    have e1 : (s : ℤ) * Kn = ∑ r, (x r - r.val + K) := by
      rw [hcard, mul_sum]; exact sum_congr rfl (fun r _ => hc r)
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, ZMod.card] at e1
    simp only [nsmul_eq_mul, K] at e1; linarith
  refine ⟨hsum1, ?_⟩
  -- size
  have hsz := l.size_eq_beta hfK
  have hb : ∑ i ∈ range Kn, l.beta i = ∑ y ∈ win x K, y := by
    rw [← hset, sum_image (fun a _ b _ h => l.beta_strictAnti.injective h)]
  rw [hb, sum_win hK] at hsz
  have hper : ∀ r : ZMod s, 2 * s * ∑ j ∈ range (cnt x K r), ((r.val : ℤ) - K + s * j) =
      x r ^ 2 - (r.val : ℤ) ^ 2 + 2 * K * r.val - K ^ 2 - s * (x r - r.val + K) := by
    intro r
    have h1 := two_sum_ap ((r.val : ℤ) - K) s (cnt x K r)
    have h2 := hc r
    linear_combination (s : ℤ) * h1 + (2 * ((r.val : ℤ) - K) + s * cnt x K r +
      (x r - r.val + K) - s) * h2
  have hiK : 2 * ∑ i ∈ range Kn, ((i : ℤ) + 1) = K * (K + 1) := by
    have := two_sum_ap 1 1 Kn
    rw [show (∑ i ∈ range Kn, ((i : ℤ) + 1)) = ∑ j ∈ range Kn, (1 + 1 * (j : ℤ)) from
      sum_congr rfl (fun _ _ => by ring), this]
    simp only [K]; ring
  have hv := sum_val s
  have hall : 2 * s * (l.size : ℤ) = ∑ r, (x r ^ 2 - (r.val : ℤ) ^ 2 + 2 * K * r.val - K ^ 2
      - s * (x r - r.val + K)) + s * (K * (K + 1)) := by
    rw [hsz, mul_add, mul_sum, ← hiK]
    rw [sum_congr rfl (fun r _ => hper r)]; ring
  rw [hall]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul]
  rw [hsum1]
  linear_combination K * hv


lemma maya_inj {x x' : ZMod s → ℤ} (hx : Valid x) (hx' : Valid x') (h : maya x = maya x') :
    x = x' := by
  have key : ∀ {x x' : ZMod s → ℤ}, Valid x → Valid x' → maya x = maya x' → ∀ r, x' r ≤ x r := by
    intro x x' hx hx' h r
    by_contra hlt; push Not at hlt
    have h1 : x r ∈ maya x' := by show x r < x' _; rw [hx r]; exact hlt
    rw [← h] at h1
    have : x r < x _ := h1
    rw [hx r] at this; exact lt_irrefl _ this
  funext r; exact le_antisymm (key hx' hx h.symm r) (key hx hx' h r)

lemma maya_subset_iff {x x' : ZMod s → ℤ} (hx : Valid x) (hx' : Valid x') :
    maya x ⊆ maya x' ↔ ∀ r, x r ≤ x' r := by
  constructor
  · intro h r
    by_contra hlt; push Not at hlt
    have h1 : x' r ∈ maya x := by show x' r < x _; rw [hx' r]; exact hlt
    have : x' r < x' _ := h h1
    rw [hx' r] at this; exact lt_irrefl _ this
  · intro h z hz
    exact lt_of_lt_of_le hz (h _)

/-- shifting a Maya diagram by `e`. -/
def shiftX (x : ZMod s → ℤ) (e : ℤ) : ZMod s → ℤ := fun j => x (j - e) + e

lemma valid_shiftX {x : ZMod s → ℤ} (hx : Valid x) (e : ℤ) : Valid (shiftX x e) := by
  intro j; simp only [shiftX]; push_cast; rw [hx]; ring

lemma image_maya (x : ZMod s → ℤ) (e : ℤ) : (· + e) '' maya x = maya (shiftX x e) := by
  ext z; constructor
  · rintro ⟨y, hy, rfl⟩
    show y + e < x (((y + e : ℤ) : ZMod s) - e) + e
    push_cast; simp only [add_sub_cancel_right]; have : y < x y := hy; linarith
  · intro hz
    refine ⟨z - e, ?_, by ring⟩
    have : z < x ((z : ZMod s) - e) + e := hz
    show z - e < x (((z - e : ℤ) : ZMod s))
    push_cast; linarith

/-- The s-set of an s-core. -/
theorem exists_sset (l : Ptn) (hcore : ∀ y ∈ l.B, y - s ∈ l.B) :
    ∃ x : ZMod s → ℤ, Valid x ∧ l.B = maya x := by
  obtain ⟨N, hN⟩ := l.fin
  have hiter : ∀ k : ℕ, ∀ y ∈ l.B, y - s * k ∈ l.B := by
    intro k; induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih =>
      intro y hy
      have := hcore _ (ih y hy)
      rw [show y - s * ((k + 1 : ℕ) : ℤ) = y - s * k - s by push_cast; ring]; exact this
  have hBle : ∀ y ∈ l.B, y < l.f 0 := by
    rintro y ⟨i, rfl⟩
    have h1 : l.beta i ≤ l.beta 0 := l.beta_strictAnti.antitone (Nat.zero_le i)
    unfold Ptn.beta at h1 ⊢; push_cast at h1 ⊢; omega
  let S : ZMod s → Set ℤ := fun r => {y | (y : ZMod s) = r ∧ y ∉ l.B}
  have hne : ∀ r, (S r).Nonempty := by
    intro r
    refine ⟨r.val + s * l.f 0, ?_, ?_⟩
    · push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_self]; ring
    · intro h
      have := hBle _ h
      have h1 : (1 : ℤ) ≤ s := by have := NeZero.ne s; omega
      have h2 : (0 : ℤ) ≤ r.val := by positivity
      have h3 : (l.f 0 : ℤ) ≤ s * l.f 0 := by nlinarith [(l.f 0).cast_nonneg (α := ℤ)]
      linarith
  have hbdd : ∀ r, BddBelow (S r) := by
    intro r; refine ⟨-(N : ℤ), fun y hy => ?_⟩
    by_contra h; push Not at h; exact hy.2 (l.mem_B_of_lt hN h)
  refine ⟨fun r => sInf (S r), ?_, ?_⟩
  · intro r; exact (Int.csInf_mem (hne r) (hbdd r)).1
  · ext y; constructor
    · intro hy
      show y < sInf (S _)
      by_contra hle; push Not at hle
      set r := (y : ZMod s)
      have hm := Int.csInf_mem (hne r) (hbdd r)
      have hd : (s : ℤ) ∣ y - sInf (S r) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by rw [hm.1])
      obtain ⟨k, hk⟩ := hd
      have hk0 : 0 ≤ k := by
        have h1 : (0 : ℤ) < s := by have := NeZero.ne s; omega
        by_contra h; push Not at h; nlinarith
      have := hiter k.toNat y hy
      rw [Int.toNat_of_nonneg hk0, show y - s * k = sInf (S r) by linarith] at this
      exact hm.2 this
    · intro hy
      by_contra hn
      have : sInf (S (y : ZMod s)) ≤ y := csInf_le (hbdd _) ⟨rfl, hn⟩
      exact absurd hy (not_lt.2 this)

/-- Every valid `x` with `Σ x = Σ r.val` is the s-set of a partition. -/
theorem exists_ptn_of_sset {x : ZMod s → ℤ} (hx : Valid x)
    (hsum : ∑ r, x r = ∑ r : ZMod s, (r.val : ℤ)) : ∃ l : Ptn, l.B = maya x := by
  set M : ℕ := 1 + ∑ r, (x r).natAbs with hM
  set Kn : ℕ := s * M
  have hs1 : 1 ≤ s := by have := NeZero.ne s; omega
  set K : ℤ := (Kn : ℤ)
  have hK : (s : ℤ) ∣ K := ⟨M, by simp [K, Kn]⟩
  have hbound : ∀ r, ((x r).natAbs : ℤ) + 1 ≤ K := by
    intro r
    have h1 : (x r).natAbs ≤ ∑ r, (x r).natAbs :=
      Finset.single_le_sum (f := fun r => (x r).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ r)
    have h2 : M ≤ Kn := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : (x r).natAbs + 1 ≤ Kn := by omega
    simp only [K]; exact_mod_cast h3
  have hxK : ∀ r, -K ≤ x r := fun r => by have := hbound r; omega
  have hc := fun r => s_mul_cnt hx hK hxK r
  apply exists_ptn_of_maya (maya x) Kn
  · intro y hy; show y < x _; have := hbound (y : ZMod s); omega
  · intro y hy h; have : y < x _ := h; have := hbound (y : ZMod s); omega
  · classical
    have hset : (Ico (-(Kn : ℤ)) Kn).filter (· ∈ maya x) = win x K := by
      ext y; rw [mem_win hx hK hxK, mem_filter, mem_Ico]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        have : y < x _ := h2; have := hbound (y : ZMod s); simp only [K] at *; omega
    rw [hset, card_win hK]
    have e1 : ∑ r, (s : ℤ) * cnt x K r = ∑ r, (x r - r.val + K) := sum_congr rfl (fun r _ => hc r)
    rw [← mul_sum, sum_add_distrib, sum_sub_distrib, hsum, sum_const, card_univ, ZMod.card] at e1
    simp only [nsmul_eq_mul, sub_self, zero_add] at e1
    have hs0 : (s : ℤ) ≠ 0 := by omega
    have : ((∑ r, cnt x K r : ℕ) : ℤ) = K := by push_cast; exact mul_left_cancel₀ hs0 e1
    simp only [K] at this; exact_mod_cast this

end Fayers
