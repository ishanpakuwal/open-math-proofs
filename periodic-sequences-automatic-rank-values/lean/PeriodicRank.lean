import Mathlib


open Classical

namespace PerRank

/-- `p` is a period of `s`. -/
def IsPeriod (s : ℕ → ℤ) (p : ℕ) : Prop := ∀ n, s (n + p) = s n

/-- `ℓ` is the least period of `s` (the paper's "period length"). -/
def LeastPeriod (s : ℕ → ℤ) (ℓ : ℕ) : Prop :=
  0 < ℓ ∧ IsPeriod s ℓ ∧ ∀ p, 0 < p → IsPeriod s p → ℓ ≤ p

/-- The `k`-kernel: `{ n ↦ s (k^e n + j) : e ≥ 0, 0 ≤ j < k^e }`. -/
def kerK (k : ℕ) (s : ℕ → ℤ) : Set (ℕ → ℤ) :=
  {t | ∃ e j, j < k ^ e ∧ t = fun n => s (k ^ e * n + j)}

/-- The `k`-rank: the number of sequences in the `k`-kernel. -/
noncomputable def rankK (k : ℕ) (s : ℕ → ℤ) : ℕ := (kerK k s).ncard

lemma IsPeriod.mul {s : ℕ → ℤ} {p : ℕ} (h : IsPeriod s p) (q n : ℕ) :
    s (n + p * q) = s n := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]

lemma IsPeriod.mod {s : ℕ → ℤ} {p : ℕ} (h : IsPeriod s p) (n : ℕ) :
    s n = s (n % p) := by
  conv_lhs => rw [← Nat.mod_add_div n p]
  exact h.mul _ _

lemma IsPeriod.modEq {s : ℕ → ℤ} {p : ℕ} (h : IsPeriod s p) {a b : ℕ}
    (hab : a % p = b % p) : s a = s b := by
  rw [h.mod a, h.mod b, hab]

lemma IsPeriod.dvd {s : ℕ → ℤ} {p q : ℕ} (h : IsPeriod s p) (hpq : p ∣ q) :
    IsPeriod s q := by
  obtain ⟨c, rfl⟩ := hpq; intro n; exact h.mul c n

/-- every kernel element of a `p`-periodic sequence is `p`-periodic -/
lemma kerK_period {k : ℕ} {s : ℕ → ℤ} {p : ℕ} (h : IsPeriod s p) {t : ℕ → ℤ}
    (ht : t ∈ kerK k s) : IsPeriod t p := by
  obtain ⟨e, j, -, rfl⟩ := ht
  intro n
  show s (k ^ e * (n + p) + j) = s (k ^ e * n + j)
  have : k ^ e * (n + p) + j = (k ^ e * n + j) + p * k ^ e := by ring
  rw [this, h.mul]

/-- children decomposition of the kernel -/
lemma kerK_children (k : ℕ) (hk : 0 < k) (s : ℕ → ℤ) :
    kerK k s = insert s (⋃ d : Fin k, kerK k (fun n => s (k * n + d))) := by
  ext t; constructor
  · rintro ⟨e, j, hj, rfl⟩
    cases e with
    | zero =>
      left; simp at hj; subst hj; funext n; simp
    | succ e =>
      right
      simp only [Set.mem_iUnion]
      refine ⟨⟨j % k, Nat.mod_lt _ hk⟩, e, j / k, ?_, ?_⟩
      · rw [pow_succ] at hj
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hj)
      · funext n; simp only
        congr 1
        have := Nat.div_add_mod j k
        rw [pow_succ]
        nlinarith [this]
  · rintro (rfl | ht)
    · exact ⟨0, 0, by simp, by funext n; simp⟩
    · simp only [Set.mem_iUnion] at ht
      obtain ⟨d, e, j, hj, rfl⟩ := ht
      refine ⟨e + 1, k * j + d, ?_, ?_⟩
      · rw [pow_succ]
        have := d.isLt
        nlinarith
      · funext n; simp only; congr 1; rw [pow_succ]; ring


/-- Kernel of a `k^m`-periodic sequence lies in the image of the levels `e ≤ m`. -/
lemma kerK_subset_levels (k m : ℕ) (hk : 0 < k) (s : ℕ → ℤ) (hs : IsPeriod s (k ^ m)) :
    kerK k s ⊆ (fun p : (Σ _ : ℕ, ℕ) => fun n => s (k ^ p.1 * n + p.2)) ''
      ((Finset.range (m + 1)).sigma (fun e => Finset.range (k ^ e)) : Set (Σ _ : ℕ, ℕ)) := by
  rintro t ⟨e, j, hj, rfl⟩
  by_cases he : e ≤ m
  · exact ⟨⟨e, j⟩, by simp; omega, rfl⟩
  · refine ⟨⟨m, j % k ^ m⟩, ?_, ?_⟩
    · simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio]
      exact ⟨by omega, Nat.mod_lt _ (pow_pos hk _)⟩
    · funext n; simp only
      apply hs.modEq
      have h1 : k ^ e = k ^ m * k ^ (e - m) := by rw [← pow_add]; congr 1; omega
      rw [h1, mul_assoc, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_mod]

lemma kerK_finite (k m : ℕ) (hk : 0 < k) (s : ℕ → ℤ) (hs : IsPeriod s (k ^ m)) :
    (kerK k s).Finite :=
  ((Finset.finite_toSet _).image _).subset (kerK_subset_levels k m hk s hs)

lemma rankK_le (k m : ℕ) (hk : 0 < k) (s : ℕ → ℤ) (hs : IsPeriod s (k ^ m)) :
    rankK k s ≤ ∑ e ∈ Finset.range (m + 1), k ^ e := by
  unfold rankK
  calc (kerK k s).ncard ≤ ((fun p : (Σ _ : ℕ, ℕ) => fun n => s (k ^ p.1 * n + p.2)) ''
      ((Finset.range (m + 1)).sigma (fun e => Finset.range (k ^ e)) : Set (Σ _ : ℕ, ℕ))).ncard :=
        Set.ncard_le_ncard (kerK_subset_levels k m hk s hs) ((Finset.finite_toSet _).image _)
    _ ≤ (((Finset.range (m + 1)).sigma (fun e => Finset.range (k ^ e)) : Set (Σ _ : ℕ, ℕ))).ncard :=
        Set.ncard_image_le (Finset.finite_toSet _)
    _ = ∑ e ∈ Finset.range (m + 1), k ^ e := by
        rw [Set.ncard_coe_finset, Finset.card_sigma]; simp


lemma const_periodic (v : ℤ) (p : ℕ) : IsPeriod (fun _ => v) p := fun _ => rfl

lemma rankK_ge (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (s : ℕ → ℤ) (hs : LeastPeriod s (k ^ m)) :
    m + 2 ≤ rankK k s := by
  obtain ⟨-, hper, hleast⟩ := hs
  have hk0 : 0 < k := by omega
  have hlt : k ^ (m - 1) < k ^ m := Nat.pow_lt_pow_right hk (by omega)
  obtain ⟨n, hn⟩ : ∃ n, s (n + k ^ (m - 1)) ≠ s n := by
    by_contra h; push_neg at h
    have := hleast _ (pow_pos hk0 _) h; omega
  let w : ℕ → (ℕ → ℤ) := fun e x => s (k ^ e * x + n % k ^ e)
  have hwk : ∀ e, w e ∈ kerK k s := fun e => ⟨e, n % k ^ e, Nat.mod_lt _ (pow_pos hk0 _), rfl⟩
  have hnot : ∀ e, e < m → ¬ IsPeriod (w e) (k ^ (m - 1 - e)) := by
    intro e he hp
    have h := hp (n / k ^ e)
    simp only [w] at h
    have e1 : k ^ e * (n / k ^ e + k ^ (m - 1 - e)) + n % k ^ e = n + k ^ (m - 1) := by
      have : k ^ e * k ^ (m - 1 - e) = k ^ (m - 1) := by rw [← pow_add]; congr 1; omega
      rw [mul_add, this]; have := Nat.div_add_mod n (k ^ e); omega
    rw [e1, Nat.div_add_mod] at h
    exact hn h
  have hyes : ∀ e e', e < e' → IsPeriod (w e') (k ^ (m - 1 - e)) := by
    intro e e' hee x
    simp only [w]
    by_cases hm' : e' ≤ m
    · have : k ^ e' * (x + k ^ (m - 1 - e)) + n % k ^ e' =
          (k ^ e' * x + n % k ^ e') + k ^ m * k ^ (e' - 1 - e) := by
        have : k ^ e' * k ^ (m - 1 - e) = k ^ m * k ^ (e' - 1 - e) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [mul_add, this]; ring
      rw [this, hper.mul]
    · have : k ^ e' * (x + k ^ (m - 1 - e)) + n % k ^ e' =
          (k ^ e' * x + n % k ^ e') + k ^ m * (k ^ (e' - m) * k ^ (m - 1 - e)) := by
        have : k ^ e' = k ^ m * k ^ (e' - m) := by rw [← pow_add]; congr 1; omega
        rw [this]; ring
      rw [this, hper.mul]
  have hinj : Set.InjOn w (Finset.range m : Set ℕ) := by
    intro e he e' he' h
    simp only [Finset.coe_range, Set.mem_Iio] at he he'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact hnot e he (h ▸ hyes e e' h1)
    · exact hnot e' he' (h ▸ hyes e' e h1)
  let c1 : ℕ → ℤ := fun _ => s n
  let c2 : ℕ → ℤ := fun _ => s (n + k ^ (m - 1))
  have hc1 : c1 ∈ kerK k s := by
    refine ⟨m, n % k ^ m, Nat.mod_lt _ (pow_pos hk0 _), ?_⟩
    funext x; apply hper.modEq; simp [Nat.mul_add_mod]
  have hc2 : c2 ∈ kerK k s := by
    refine ⟨m, (n + k ^ (m - 1)) % k ^ m, Nat.mod_lt _ (pow_pos hk0 _), ?_⟩
    funext x; apply hper.modEq; simp [Nat.mul_add_mod]
  have hc12 : c1 ≠ c2 := fun h => hn (congrFun h 0).symm
  have hcw : ∀ c, IsPeriod c 1 → c ∉ (Finset.range m).image w := by
    intro c hc hmem
    simp only [Finset.mem_image, Finset.mem_range] at hmem
    obtain ⟨e, he, rfl⟩ := hmem
    exact hnot e he (hc.dvd (one_dvd _))
  let A : Finset (ℕ → ℤ) := insert c1 (insert c2 ((Finset.range m).image w))
  have hA : A.card = m + 2 := by
    simp only [A]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_image_of_injOn hinj, Finset.card_range]
    · exact hcw c2 (const_periodic _ _)
    · simp only [Finset.mem_insert, not_or]
      exact ⟨hc12, hcw c1 (const_periodic _ _)⟩
  have hsub : (A : Set (ℕ → ℤ)) ⊆ kerK k s := by
    intro t ht
    simp only [A, Finset.coe_insert, Finset.coe_image, Finset.coe_range, Set.mem_insert_iff,
      Set.mem_image, Set.mem_Iio] at ht
    rcases ht with rfl | rfl | ⟨e, -, rfl⟩
    · exact hc1
    · exact hc2
    · exact hwk e
  unfold rankK
  rw [← hA, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub (kerK_finite k m hk0 s hper)


/-! ### Relabelling values, constants, children -/

lemma kerK_comp (k : ℕ) (φ : ℤ → ℤ) (s : ℕ → ℤ) :
    kerK k (φ ∘ s) = (fun t => φ ∘ t) '' kerK k s := by
  ext t; constructor
  · rintro ⟨e, j, hj, rfl⟩; exact ⟨_, ⟨e, j, hj, rfl⟩, rfl⟩
  · rintro ⟨t', ⟨e, j, hj, rfl⟩, rfl⟩; exact ⟨e, j, hj, rfl⟩

lemma rankK_comp (k : ℕ) {φ : ℤ → ℤ} (hφ : Function.Injective φ) (s : ℕ → ℤ) :
    rankK k (φ ∘ s) = rankK k s := by
  unfold rankK; rw [kerK_comp]
  exact Set.ncard_image_of_injective _ (fun a b h => funext fun n => hφ (congrFun h n))

lemma kerK_const (k : ℕ) (v : ℤ) : kerK k (fun _ => v) = {fun _ => v} := by
  ext t; constructor
  · rintro ⟨e, j, hj, rfl⟩; rfl
  · rintro rfl; exact ⟨0, 0, by simp, rfl⟩

lemma rankK_const (k : ℕ) (v : ℤ) : rankK k (fun _ => v) = 1 := by
  simp [rankK, kerK_const]

lemma range_of_mem_kerK {k : ℕ} {s t : ℕ → ℤ} (ht : t ∈ kerK k s) (n : ℕ) :
    ∃ m, t n = s m := by
  obtain ⟨e, j, -, rfl⟩ := ht; exact ⟨_, rfl⟩

lemma const_mem_kerK {k : ℕ} (hk : 0 < k) {p : ℕ} {s : ℕ → ℤ} (hs : IsPeriod s (k ^ p))
    (n : ℕ) : (fun _ => s n) ∈ kerK k s := by
  refine ⟨p, n % k ^ p, Nat.mod_lt _ (pow_pos hk _), ?_⟩
  funext x; apply hs.modEq; simp [Nat.mul_add_mod]

/-- the sequence with prescribed children -/
def glue (k : ℕ) (c : ℕ → ℕ → ℤ) : ℕ → ℤ := fun n => c (n % k) (n / k)

lemma glue_child {k : ℕ} (hk : 0 < k) (c : ℕ → ℕ → ℤ) (d n : ℕ) (hd : d < k) :
    glue k c (k * n + d) = c d n := by
  simp only [glue]
  congr 1
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
  · rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hd, Nat.add_zero]

lemma glue_period {k : ℕ} (hk : 0 < k) (c : ℕ → ℕ → ℤ) (p : ℕ)
    (hc : ∀ d, d < k → IsPeriod (c d) p) : IsPeriod (glue k c) (k * p) := by
  intro n
  simp only [glue]
  have h1 : (n + k * p) % k = n % k := by simp
  have h2 : (n + k * p) / k = n / k + p := by rw [Nat.add_mul_div_left _ _ hk]
  rw [h1, h2]; exact hc _ (Nat.mod_lt _ hk) _

lemma kerK_glue {k : ℕ} (hk : 0 < k) (c : ℕ → ℕ → ℤ) :
    kerK k (glue k c) = insert (glue k c) (⋃ d : Fin k, kerK k (c d)) := by
  rw [kerK_children k hk]
  congr 1
  apply Set.iUnion_congr; intro d
  congr 1; funext n; exact glue_child hk c d n d.isLt

/-- `n ↦ n mod k` shows up as the least period if some value occurs only at
positions `≡ 0 (mod k)` and the `0`-th child has least period `q`. -/
lemma glue_leastPeriod {k : ℕ} (hk : 0 < k) (c : ℕ → ℕ → ℤ) (q : ℕ) (u : ℤ) (n0 : ℕ)
    (hc : ∀ d, d < k → IsPeriod (c d) q) (h0 : LeastPeriod (c 0) q) (hu : c 0 n0 = u)
    (honly : ∀ d n, d < k → c d n = u → d = 0) : LeastPeriod (glue k c) (k * q) := by
  refine ⟨Nat.mul_pos hk h0.1, glue_period hk c q hc, ?_⟩
  intro p hp hper
  have hval : glue k c (k * n0 + p) = u := by
    have := glue_child hk c 0 n0 hk; rw [Nat.add_zero] at this; rw [hper, this, hu]
  have hmod : p % k = 0 := by
    simp only [glue] at hval
    have := honly _ _ (Nat.mod_lt _ hk) hval
    rwa [Nat.mul_add_mod] at this
  obtain ⟨p', rfl⟩ : k ∣ p := Nat.dvd_of_mod_eq_zero hmod
  have hp' : 0 < p' := by rcases Nat.eq_zero_or_pos p' with h | h <;> simp_all
  have : IsPeriod (c 0) p' := by
    intro n
    have := hper (k * n + 0)
    rw [show k * n + 0 + k * p' = k * (n + p') + 0 by ring, glue_child hk c 0 _ hk,
      glue_child hk c 0 _ hk] at this
    exact this
  exact Nat.mul_le_mul_left _ (h0.2.2 p' hp' this)


/-! ### Tagged values -/

/-- value `v` with tag `i` -/
def enc (i : ℕ) (v : ℤ) : ℤ := (Nat.pair i (Equiv.intEquivNat v) : ℤ)

lemma enc_inj {i i' : ℕ} {v v' : ℤ} (h : enc i v = enc i' v') : i = i' ∧ v = v' := by
  unfold enc at h
  have h' := Nat.pair_eq_pair.mp (Int.ofNat.inj h)
  exact ⟨h'.1, Equiv.intEquivNat.injective h'.2⟩

lemma enc_injective (i : ℕ) : Function.Injective (enc i) := fun _ _ h => (enc_inj h).2

lemma leastPeriod_comp {φ : ℤ → ℤ} (hφ : Function.Injective φ) {s : ℕ → ℤ} {q : ℕ}
    (hs : LeastPeriod s q) : LeastPeriod (φ ∘ s) q := by
  refine ⟨hs.1, fun n => by simp [hs.2.1 n], fun p hp hper => hs.2.2 p hp ?_⟩
  intro n; exact hφ (hper n)

lemma tag_of_mem {k i : ℕ} {Z t : ℕ → ℤ} (ht : t ∈ kerK k (enc i ∘ Z)) :
    ∃ v, t 0 = enc i v := by
  obtain ⟨m, hm⟩ := range_of_mem_kerK ht 0; exact ⟨Z m, hm⟩

/-- the gluing step -/
lemma step (k p : ℕ) (hk2 : 2 ≤ k) (X : ℕ → ℤ) (hX : LeastPeriod X (k ^ p)) (n0 n1 : ℕ)
    (huv : X n0 ≠ X n1) (Y : ℕ → Option (ℕ → ℤ))
    (hY : ∀ d Z, Y d = some Z → IsPeriod Z (k ^ p)) :
    ∃ s, LeastPeriod s (k ^ (p + 1)) ∧
      rankK k s = 1 + rankK k X + ∑ d ∈ (Finset.range k).erase 0,
        (match Y d with | none => 0 | some Z => rankK k Z) := by
  have hk : 0 < k := by omega
  let c : ℕ → ℕ → ℤ := fun d =>
    if d = 0 then enc 0 ∘ X else
      (match Y d with | none => fun _ => enc 0 (X n1) | some Z => enc d ∘ Z)
  have hc0 : c 0 = enc 0 ∘ X := by simp [c]
  have hcper : ∀ d, d < k → IsPeriod (c d) (k ^ p) := by
    intro d _
    by_cases hd : d = 0
    · subst hd; rw [hc0]; intro n; simp [hX.2.1 n]
    · simp only [c, hd, ite_false]
      cases h : Y d with
      | none => exact const_periodic _ _
      | some Z => intro n; simp [hY d Z h n]
  have hls : LeastPeriod (glue k c) (k ^ (p + 1)) := by
    rw [pow_succ, mul_comm]
    refine glue_leastPeriod hk c _ (enc 0 (X n0)) n0 hcper ?_ (by simp [hc0]) ?_
    · rw [hc0]; exact leastPeriod_comp (enc_injective 0) hX
    · intro d n _ h
      by_contra hd
      simp only [c, hd, ite_false] at h
      cases hY' : Y d with
      | none => rw [hY'] at h; exact huv ((enc_inj h).2).symm
      | some Z => rw [hY'] at h; exact hd (enc_inj h).1
  refine ⟨glue k c, hls, ?_⟩
  -- the kernel
  let K : Fin k → Set (ℕ → ℤ) := fun d =>
    if (d : ℕ) = 0 then kerK k (c 0) else
      (match Y d with | none => ∅ | some _ => kerK k (c d))
  have hU : (⋃ d : Fin k, kerK k (c d)) = ⋃ d : Fin k, K d := by
    apply Set.Subset.antisymm
    · intro t ht
      simp only [Set.mem_iUnion] at ht ⊢
      obtain ⟨d, hd⟩ := ht
      by_cases h0 : (d : ℕ) = 0
      · exact ⟨d, by simp only [K, h0, ite_true]; rwa [h0] at hd⟩
      · cases hY' : Y d with
        | none =>
          have : c d = fun _ => enc 0 (X n1) := by simp [c, h0, hY']
          rw [this, kerK_const] at hd
          refine ⟨⟨0, hk⟩, ?_⟩
          simp only [K, ite_true]
          rw [hd, hc0]
          exact const_mem_kerK hk (p := p) (fun n => by simp [hX.2.1 n]) n1
        | some Z => exact ⟨d, by simp only [K, h0, ite_false, hY']; exact hd⟩
    · apply Set.iUnion_mono; intro d t ht
      by_cases h0 : (d : ℕ) = 0
      · simp only [K, h0, ite_true] at ht; rwa [h0]
      · simp only [K, h0, ite_false] at ht
        cases hY' : Y d with
        | none => rw [hY'] at ht; exact absurd ht (Set.notMem_empty t)
        | some Z => rw [hY'] at ht; exact ht
  -- tags
  have htag : ∀ d : Fin k, ∀ t ∈ K d, ∃ v, t 0 = enc d v := by
    intro d t ht
    by_cases h0 : (d : ℕ) = 0
    · simp only [K, h0, ite_true] at ht; rw [hc0] at ht; rw [h0]; exact tag_of_mem ht
    · simp only [K, h0, ite_false] at ht
      cases hY' : Y d with
      | none => rw [hY'] at ht; exact absurd ht (Set.notMem_empty t)
      | some Z =>
        rw [hY'] at ht
        have : c d = enc d ∘ Z := by simp [c, h0, hY']
        rw [this] at ht; exact tag_of_mem ht
  have hdisj : Pairwise (Function.onFun Disjoint K) := by
    intro d d' hne
    rw [Function.onFun, Set.disjoint_left]
    intro t h1 h2
    obtain ⟨v, hv⟩ := htag d t h1
    obtain ⟨v', hv'⟩ := htag d' t h2
    exact hne (Fin.ext (enc_inj (hv.symm.trans hv')).1)
  have hfin : ∀ d, (K d).Finite := by
    intro d
    exact (kerK_finite k p hk (c d) (hcper d d.isLt)).subset (by
      intro t ht
      by_cases h0 : (d : ℕ) = 0
      · simp only [K, h0, ite_true] at ht; rwa [h0]
      · simp only [K, h0, ite_false] at ht
        cases hY' : Y d with
        | none => rw [hY'] at ht; exact absurd ht (Set.notMem_empty t)
        | some Z => rw [hY'] at ht; exact ht)
  have hnot : glue k c ∉ ⋃ d : Fin k, kerK k (c d) := by
    intro h
    simp only [Set.mem_iUnion] at h
    obtain ⟨d, hd⟩ := h
    have := kerK_period (hcper d d.isLt) hd
    have h2 := hls.2.2 _ (pow_pos hk _) this
    have : k ^ p < k ^ (p + 1) := Nat.pow_lt_pow_right hk2 (by omega)
    omega
  have hcardK : ∀ d : Fin k, (K d).ncard =
      if (d : ℕ) = 0 then rankK k X else (match Y d with | none => 0 | some Z => rankK k Z) := by
    intro d
    by_cases h0 : (d : ℕ) = 0
    · simp only [K, h0, ite_true, rankK]; rw [hc0]; exact rankK_comp k (enc_injective 0) X
    · simp only [K, h0, ite_false]
      cases hY' : Y d with
      | none => simp
      | some Z =>
        have : c d = enc d ∘ Z := by simp [c, h0, hY']
        simp only [this]; exact rankK_comp k (enc_injective d) Z
  unfold rankK
  have hfinU : (⋃ d : Fin k, kerK k (c d)).Finite :=
    Set.finite_iUnion (fun d => kerK_finite k p hk (c d) (hcper d d.isLt))
  rw [kerK_glue hk, Set.ncard_insert_of_notMem hnot hfinU, hU, Set.ncard_iUnion_of_finite hfin hdisj,
    finsum_eq_sum_of_fintype]
  simp only [hcardK]
  rw [Fin.sum_univ_eq_sum_range (fun d => if d = 0 then rankK k X else
    (match Y d with | none => 0 | some Z => rankK k Z)) k]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk)]
  simp only [ite_true]
  rw [Finset.sum_congr rfl (fun d hd => by rw [if_neg (Finset.ne_of_mem_erase hd)])]
  · unfold rankK; omega


/-! ### Base case `m = 1` and the exceptional case `k = 2, m = 2` -/

lemma leastPeriod_const (v : ℤ) : LeastPeriod (fun _ => v) 1 :=
  ⟨one_pos, const_periodic _ _, fun _ hp _ => hp⟩

lemma base_case (k r : ℕ) (hk : 2 ≤ k) (hr : 2 ≤ r) (hrk : r ≤ k) :
    ∃ s, LeastPeriod s (k ^ 1) ∧ rankK k s = r + 1 := by
  have hk0 : 0 < k := by omega
  let c : ℕ → ℕ → ℤ := fun d _ => ((min d (r - 1) : ℕ) : ℤ)
  have hls : LeastPeriod (glue k c) (k ^ 1) := by
    have h := glue_leastPeriod hk0 c 1 0 0 (fun d _ => const_periodic _ _)
      (leastPeriod_const _) (by simp [c]) (by
        intro d n _ h
        simp only [c, Nat.cast_eq_zero] at h
        omega)
    rw [mul_one] at h; rwa [pow_one]
  refine ⟨glue k c, hls, ?_⟩
  have hU : (⋃ d : Fin k, kerK k (c d)) =
      (fun v : ℕ => fun _ : ℕ => (v : ℤ)) '' (Finset.range r : Set ℕ) := by
    ext t
    simp only [Set.mem_iUnion, c, kerK_const, Set.mem_singleton_iff, Finset.coe_range,
      Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨d, rfl⟩; exact ⟨min d (r - 1), by omega, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨v, by omega⟩, ?_⟩
      have : min v (r - 1) = v := by omega
      simp only [this]
  have hnot : glue k c ∉ ⋃ d : Fin k, kerK k (c d) := by
    rw [hU]; rintro ⟨v, -, hv⟩
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have e0 : glue k c 0 = 0 := by simp [glue, c]
    have e1 : glue k c 1 = 1 := by
      simp only [glue, c]; rw [Nat.mod_eq_of_lt (by omega)]
      have : min 1 (r - 1) = 1 := by omega
      rw [this]; rfl
    rw [e0] at h0; rw [e1] at h1; simp only at h0 h1; omega
  unfold rankK
  rw [kerK_glue hk0, Set.ncard_insert_of_notMem hnot (by rw [hU]; exact Set.toFinite _), hU,
    Set.ncard_image_of_injective _ (fun a b h => by
      have := congrFun h 0; exact_mod_cast this), Set.ncard_coe_finset, Finset.card_range]

lemma exceptional : ∃ s, LeastPeriod s (2 ^ 2) ∧ rankK 2 s = 6 := by
  let c0 : ℕ → ℤ := glue 2 (fun d _ => if d = 0 then 0 else 2)
  let c1 : ℕ → ℤ := glue 2 (fun d _ => if d = 0 then 1 else 0)
  let s : ℕ → ℤ := glue 2 (fun d => if d = 0 then c0 else c1)
  have hc0 : LeastPeriod c0 2 := by
    rw [show (2 : ℕ) = 2 * 1 by rfl]
    exact glue_leastPeriod (by norm_num) _ 1 0 0 (fun d _ => const_periodic _ _)
      (by simpa using leastPeriod_const 0) (by simp) (fun d n hd h => by
        by_contra h'; simp [h'] at h)
  have hc1p : IsPeriod c1 2 := by
    rw [show (2 : ℕ) = 2 * 1 by rfl]; exact glue_period (by norm_num) _ 1 (fun _ _ => const_periodic _ _)
  have hs : LeastPeriod s (2 ^ 2) := by
    rw [show (2 : ℕ) ^ 2 = 2 * 2 by rfl]
    refine glue_leastPeriod (by norm_num) _ 2 2 1 (fun d _ => ?_) (by simpa using hc0) ?_ ?_
    · by_cases h : d = 0 <;> simp [h, hc0.2.1, hc1p]
    · simp [c0, glue]
    · intro d n hd h
      by_contra h'
      simp only [h', ite_false, c1, glue] at h
      split_ifs at h <;> simp_all
  refine ⟨s, hs, ?_⟩
  have k0 : kerK 2 c0 = {c0, fun _ => 0, fun _ => 2} := by
    simp only [c0]; rw [kerK_glue (by norm_num)]
    ext t; simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨d, hd⟩)
      · left; exact h
      · fin_cases d <;> simp [kerK_const] at hd <;> simp [hd]
    · rintro (h | h | h)
      · left; exact h
      · right; exact ⟨0, by simp [kerK_const, h]⟩
      · right; exact ⟨1, by simp [kerK_const, h]⟩
  have k1 : kerK 2 c1 = {c1, fun _ => 1, fun _ => 0} := by
    simp only [c1]; rw [kerK_glue (by norm_num)]
    ext t; simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨d, hd⟩)
      · left; exact h
      · fin_cases d <;> simp [kerK_const] at hd <;> simp [hd]
    · rintro (h | h | h)
      · left; exact h
      · right; exact ⟨0, by simp [kerK_const, h]⟩
      · right; exact ⟨1, by simp [kerK_const, h]⟩
  have hK : kerK 2 s = {s, c0, c1, fun _ => 0, fun _ => 1, fun _ => 2} := by
    simp only [s]; rw [kerK_glue (by norm_num)]
    have e : (⋃ d : Fin 2, kerK 2 (if (d : ℕ) = 0 then c0 else c1)) = kerK 2 c0 ∪ kerK 2 c1 := by
      ext t; simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨d, hd⟩; fin_cases d
        · left; simpa using hd
        · right; simpa using hd
      · rintro (h | h)
        · exact ⟨0, by simpa using h⟩
        · exact ⟨1, by simpa using h⟩
    rw [e, k0, k1]
    ext t; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]; tauto
  -- evaluation map to tuples distinguishes them
  let F : (ℕ → ℤ) → ℤ × ℤ × ℤ × ℤ := fun t => (t 0, t 1, t 2, t 3)
  have ev : F '' (kerK 2 s) = ({(0,1,2,0), (0,2,0,2), (1,0,1,0), (0,0,0,0), (1,1,1,1), (2,2,2,2)} :
      Finset (ℤ × ℤ × ℤ × ℤ)) := by
    rw [hK]; simp only [Set.image_insert_eq, Set.image_singleton, F]
    simp [s, c0, c1, glue]
  have hinj : Set.InjOn F (kerK 2 s) := by
    intro a ha b hb hab
    rw [hK] at ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (simp [F, s, c0, c1, glue] at hab)
  unfold rankK
  rw [← hinj.ncard_image, ev, Set.ncard_coe_finset]; decide


/-! ### Arithmetic and the induction -/

/-- `N k m = 1 + k + ⋯ + k^m` -/
def NN (k m : ℕ) : ℕ := ∑ e ∈ Finset.range (m + 1), k ^ e

lemma NN_succ (k m : ℕ) : NN k (m + 1) = 1 + k * NN k m := by
  unfold NN
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ, pow_zero]
  rw [add_comm]; congr 1; apply Finset.sum_congr rfl; intro i _; ring

lemma NN_zero (k : ℕ) : NN k 0 = 1 := by simp [NN]

lemma NN_ge (k : ℕ) (hk : 2 ≤ k) : ∀ j, 1 ≤ j → j + 2 ≤ NN k j := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rw [NN_succ]
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · rw [NN_zero]; omega
    · have := ih hj'; nlinarith

lemma sum_steps (A q r : ℕ) : ∀ K, ∑ i ∈ Finset.range K,
    (if i < q then A else if i = q then r else 0) = if K ≤ q then K * A else q * A + r := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h1 : K + 1 ≤ q
    · rw [if_pos (by omega : K ≤ q), if_pos h1, if_pos (by omega : K < q)]; ring
    · by_cases h2 : K = q
      · subst h2; simp
      · rw [if_neg (by omega : ¬ K ≤ q), if_neg h1, if_neg (by omega : ¬ K < q), if_neg h2]; simp

lemma sum_erase_zero (k : ℕ) (hk : 0 < k) (g : ℕ → ℕ) :
    ∑ d ∈ (Finset.range k).erase 0, g d = ∑ i ∈ Finset.range (k - 1), g (i + 1) := by
  have h1 := Finset.add_sum_erase (Finset.range k) g (Finset.mem_range.mpr hk)
  have h2 := Finset.sum_range_succ' g (k - 1)
  rw [Nat.sub_add_cancel hk] at h2
  omega

lemma arith (k p N d : ℕ) (hk : 2 ≤ k) (hN : p + 2 ≤ N) (hN3 : 3 ≤ N)
    (hd1 : p + 3 ≤ d) (hd2 : d ≤ 1 + k * N) (hgood : p + 3 ≤ N ∨ (d - 1 - N) % N ≠ 2) :
    ∃ t q r, p + 2 ≤ t ∧ t ≤ N ∧ (r = 0 ∨ r = 1 ∨ 3 ≤ r) ∧ r < N ∧
      (q < k - 1 ∨ (q = k - 1 ∧ r = 0)) ∧ d = 1 + t + q * N + r := by
  by_cases hsmall : d ≤ 1 + N
  · exact ⟨d - 1, 0, 0, by omega, by omega, by omega, by omega, by omega, by simp; omega⟩
  push_neg at hsmall
  set R := d - 1 - N with hR
  have hRle : R ≤ (k - 1) * N := by
    have : (k - 1) * N = k * N - N := by rw [Nat.sub_mul, one_mul]
    omega
  have hNpos : 0 < N := by omega
  -- generic choice from a remainder
  have choose : ∀ R' t, R' ≤ (k - 1) * N → (R' % N = 0 ∨ R' % N = 1 ∨ 3 ≤ R' % N) →
      p + 2 ≤ t → t ≤ N → d = 1 + t + R' →
      ∃ t q r, p + 2 ≤ t ∧ t ≤ N ∧ (r = 0 ∨ r = 1 ∨ 3 ≤ r) ∧ r < N ∧
        (q < k - 1 ∨ (q = k - 1 ∧ r = 0)) ∧ d = 1 + t + q * N + r := by
    intro R' t hR' hr ht1 ht2 hdt
    refine ⟨t, R' / N, R' % N, ht1, ht2, hr, Nat.mod_lt _ hNpos, ?_, ?_⟩
    · have hdm := Nat.div_add_mod R' N
      have hml := Nat.mod_lt R' hNpos
      by_cases hq : R' / N < k - 1
      · left; exact hq
      · right
        push_neg at hq
        have h3 : N * (k - 1) ≤ N * (R' / N) := Nat.mul_le_mul_left _ hq
        have hR'' : R' ≤ N * (k - 1) := by rw [mul_comm]; exact hR'
        have h4 : R' % N = 0 := by omega
        have h5 : R' / N ≤ k - 1 := by
          by_contra h; push_neg at h
          have : N * (k - 1 + 1) ≤ N * (R' / N) := Nat.mul_le_mul_left _ h
          rw [mul_add, mul_one] at this
          omega
        exact ⟨by omega, h4⟩
    · have := Nat.div_add_mod R' N
      rw [hdt]; nlinarith
  by_cases h2 : R % N = 2
  · have hgood' : p + 3 ≤ N := by rcases hgood with h | h; exact h; exact absurd h2 h
    have hRlt : R + 1 ≤ (k - 1) * N := by
      by_contra h; push_neg at h
      have : R = (k - 1) * N := by omega
      rw [this, Nat.mul_mod_left] at h2; omega
    apply choose (R + 1) (N - 1) hRlt _ (by omega) (by omega) (by omega)
    rw [Nat.add_mod, h2]
    rcases Nat.lt_or_ge 3 N with h | h
    · right; right
      rw [Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt (by omega : 2 + 1 < N)]
    · left; have : N = 3 := by omega
      subst this; decide
  · apply choose R N hRle _ (by omega) le_rfl (by omega)
    have := Nat.mod_lt R hNpos; omega

/-- available children: every rank `1` or `3 ≤ y ≤ N_p`, with period `k^p` -/
lemma realize (k : ℕ) (hk : 2 ≤ k) : ∀ m, 1 ≤ m → ∀ d, m + 2 ≤ d → d ≤ NN k m →
    ∃ s, LeastPeriod s (k ^ m) ∧ rankK k s = d := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro hm d hd1 hd2
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · have : m = 1 := by omega
    subst this
    have hN1 : NN k 1 = 1 + k := by rw [NN_succ, NN_zero]; ring
    obtain ⟨s, hs, hr⟩ := base_case k (d - 1) hk (by omega) (by omega)
    exact ⟨s, hs, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  have hp : 1 ≤ p := by omega
  have hNp := NN_ge k hk p hp
  -- available children
  have avail : ∀ y, (y = 1 ∨ (3 ≤ y ∧ y ≤ NN k p)) →
      ∃ Z, IsPeriod Z (k ^ p) ∧ rankK k Z = y := by
    intro y hy
    rcases hy with rfl | ⟨hy1, hy2⟩
    · exact ⟨fun _ => 0, const_periodic _ _, rankK_const _ _⟩
    · let m' := min (y - 2) p
      have hm'1 : 1 ≤ m' := by omega
      have hm'2 : m' + 2 ≤ y := by omega
      have hm'3 : y ≤ NN k m' := by
        rcases Nat.le_total (y - 2) p with h | h
        · have : m' = y - 2 := by omega
          have := NN_ge k hk (y - 2) (by omega); rw [‹m' = y - 2›]; omega
        · have : m' = p := by omega
          rw [this]; exact hy2
      obtain ⟨Z, hZ, hrZ⟩ := IH m' (by omega) hm'1 y hm'2 hm'3
      exact ⟨Z, hZ.2.1.dvd (pow_dvd_pow k (by omega)), hrZ⟩
  choose! Zf hZf using avail
  have hNsucc := NN_succ k p
  by_cases hex : k = 2 ∧ p = 1 ∧ d = 6
  · obtain ⟨rfl, rfl, rfl⟩ := hex; exact exceptional
  have hgood : p + 3 ≤ NN k p ∨ (d - 1 - NN k p) % NN k p ≠ 2 := by
    by_contra h; push_neg at h
    obtain ⟨h1, h2⟩ := h
    have hN : NN k p = p + 2 := by omega
    -- only k = 2, p = 1
    have hp1 : p = 1 := by
      by_contra hne
      have := NN_ge k hk p hp
      have h3 : NN k p = 1 + k * NN k (p - 1) := by
        rw [← NN_succ]; congr 1; omega
      have h4 := NN_ge k hk (p - 1) (by omega)
      have h5 : 2 * NN k (p - 1) ≤ k * NN k (p - 1) := Nat.mul_le_mul_right _ hk
      omega
    subst hp1
    have hN1 : NN k 1 = 1 + k := by rw [NN_succ, NN_zero]; ring
    have hk2 : k = 2 := by omega
    subst hk2
    rw [hNsucc, hN1] at hd2
    rw [hN1] at h2
    have : d = 6 := by omega
    exact hex ⟨rfl, rfl, this⟩
  obtain ⟨t, q, r, ht1, ht2, hr, hrN, hq, hdt⟩ :=
    arith k p (NN k p) d hk (by omega) (by omega) (by omega) (by rw [← hNsucc]; exact hd2) hgood
  obtain ⟨X, hX, hXr⟩ := IH p (by omega) hp t ht1 ht2
  obtain ⟨n1, hn1⟩ : ∃ n1, X 0 ≠ X n1 := by
    by_contra h; push_neg at h
    have : IsPeriod X 1 := fun n => by rw [← h (n + 1), ← h n]
    have := hX.2.2 1 one_pos this
    have : 1 < k ^ p := Nat.one_lt_pow (by omega) (by omega)
    omega
  let yv : ℕ → ℕ := fun i => if i < q then NN k p else if i = q then r else 0
  let Y : ℕ → Option (ℕ → ℤ) := fun d =>
    if d = 0 then none else if yv (d - 1) = 0 then none else some (Zf (yv (d - 1)))
  have hyv : ∀ i, yv i = 0 ∨ yv i = 1 ∨ (3 ≤ yv i ∧ yv i ≤ NN k p) := by
    intro i; simp only [yv]; split_ifs <;> omega
  obtain ⟨s, hs, hrs⟩ := step k p hk X hX 0 n1 hn1 Y (by
    intro d Z hYd
    simp only [Y] at hYd
    split_ifs at hYd with h1 h2
    cases hYd
    have := hyv (d - 1)
    exact (hZf _ (by omega)).1)
  refine ⟨s, hs, ?_⟩
  rw [hrs, hXr, sum_erase_zero k (by omega)]
  have hterm : ∀ i ∈ Finset.range (k - 1),
      (match Y (i + 1) with | none => 0 | some Z => rankK k Z) = yv i := by
    intro i _
    simp only [Y, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero i)]
    by_cases h0 : yv i = 0
    · simp [h0]
    · simp only [if_neg h0]
      have := hyv i
      exact (hZf _ (by omega)).2
  rw [Finset.sum_congr rfl hterm]
  have := sum_steps (NN k p) q r (k - 1)
  simp only [yv]
  rw [this]
  rcases hq with hq | ⟨hq, hr0⟩
  · rw [if_neg (by omega)]; omega
  · rw [if_pos (by omega), hdt, hq, hr0]; ring

/-- **Theorem B.** For `k ≥ 2` and `m ≥ 1`, the `k`-ranks of the sequences with least period
`k^m` are exactly the integers from `m + 2` to `1 + k + ⋯ + k^m`. -/
theorem theoremB (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    {d | ∃ s, LeastPeriod s (k ^ m) ∧ rankK k s = d} =
      Set.Icc (m + 2) (∑ e ∈ Finset.range (m + 1), k ^ e) := by
  ext d; constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨rankK_ge k m hk hm s hs, rankK_le k m (by omega) s hs.2.1⟩
  · rintro ⟨h1, h2⟩
    exact realize k hk m hm d h1 h2

end PerRank



open Classical

namespace PerRank

/-! ### The affine group of `ZMod m` -/

@[ext] structure Aff (m : ℕ) where
  c : (ZMod m)ˣ
  w : ZMod m

namespace Aff
variable {m : ℕ}

def apply (g : Aff m) (z : ZMod m) : ZMod m := (g.c : ZMod m) * z + g.w

instance : Mul (Aff m) := ⟨fun g h => ⟨g.c * h.c, (g.c : ZMod m) * h.w + g.w⟩⟩
instance : One (Aff m) := ⟨⟨1, 0⟩⟩
instance : Inv (Aff m) := ⟨fun g => ⟨g.c⁻¹, -((g.c⁻¹ : (ZMod m)ˣ) * g.w)⟩⟩

@[simp] lemma mul_c (g h : Aff m) : (g * h).c = g.c * h.c := rfl
@[simp] lemma mul_w (g h : Aff m) : (g * h).w = (g.c : ZMod m) * h.w + g.w := rfl
@[simp] lemma one_c : (1 : Aff m).c = 1 := rfl
@[simp] lemma one_w : (1 : Aff m).w = 0 := rfl
@[simp] lemma inv_c (g : Aff m) : g⁻¹.c = g.c⁻¹ := rfl
@[simp] lemma inv_w (g : Aff m) : g⁻¹.w = -((g.c⁻¹ : (ZMod m)ˣ) * g.w) := rfl

instance : Group (Aff m) where
  mul_assoc a b c := by ext <;> simp [mul_assoc]; ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by
    ext
    · simp
    · simp only [mul_w, inv_c, inv_w, one_w]
      ring

lemma apply_mul (g h : Aff m) (z : ZMod m) : apply (g * h) z = apply g (apply h z) := by
  simp [apply]; ring

lemma apply_one (z : ZMod m) : apply 1 z = z := by simp [apply]

/-- action on functions: `g • f = f ∘ g⁻¹` -/
instance : MulAction (Aff m) (ZMod m → ℤ) where
  smul g f := fun z => f (apply g⁻¹ z)
  one_smul f := by funext z; show f (apply 1⁻¹ z) = f z; rw [inv_one, apply_one]
  mul_smul g h f := by
    funext z; show f (apply (g * h)⁻¹ z) = f (apply h⁻¹ (apply g⁻¹ z))
    rw [mul_inv_rev, apply_mul]

lemma smul_def (g : Aff m) (f : ZMod m → ℤ) : g • f = fun z => f (apply g⁻¹ z) := rfl

/-- the subgroup with linear part in `⟨u⟩` -/
def H (u : (ZMod m)ˣ) : Subgroup (Aff m) where
  carrier := {g | g.c ∈ Subgroup.zpowers u}
  mul_mem' := fun {a b} ha hb => by
    show a.c * b.c ∈ Subgroup.zpowers u
    exact Subgroup.mul_mem _ ha hb
  one_mem' := by
    show (1 : Aff m).c ∈ Subgroup.zpowers u
    exact Subgroup.one_mem _
  inv_mem' := fun {x} ha => by
    show x.c⁻¹ ∈ Subgroup.zpowers u
    exact Subgroup.inv_mem _ ha

lemma mem_H {u : (ZMod m)ˣ} {g : Aff m} : g ∈ H u ↔ g.c ∈ Subgroup.zpowers u := by
  rfl

/-- the orbit as the set of compositions -/
lemma mem_orbit_iff {u : (ZMod m)ˣ} (f t : ZMod m → ℤ) :
    t ∈ MulAction.orbit (H u) f ↔ ∃ g ∈ H u, t = fun z => f (apply g z) := by
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    exact ⟨g⁻¹, (H u).inv_mem hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨g⁻¹, (H u).inv_mem hg⟩, ?_⟩
    show (fun z => f (apply g⁻¹⁻¹ z)) = _
    rw [inv_inv]

end Aff


namespace Aff
variable {m : ℕ}

instance [NeZero m] : Finite (Aff m) :=
  Finite.of_injective (fun g : Aff m => (g.c, g.w)) (fun a b h => by
    simp only [Prod.mk.injEq] at h; exact Aff.ext h.1 h.2)

/-- no nonzero translation fixes `f` -/
def NoTrans (f : ZMod m → ℤ) : Prop := ∀ w : ZMod m, (∀ z, f (z + w) = f z) → w = 0

lemma card_H [NeZero m] (u : (ZMod m)ˣ) : Nat.card (H u) = m * orderOf u := by
  have e : H u ≃ Subgroup.zpowers u × ZMod m :=
    { toFun := fun g => (⟨g.1.c, g.2⟩, g.1.w)
      invFun := fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩
      left_inv := fun g => rfl
      right_inv := fun p => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zpowers, Nat.card_zmod, mul_comm]

/-- linear part as a hom -/
def lin (u : (ZMod m)ˣ) : H u →* (ZMod m)ˣ where
  toFun g := g.1.c
  map_one' := rfl
  map_mul' _ _ := rfl

lemma orbit_card_dvd [NeZero m] (u : (ZMod m)ˣ) (f : ZMod m → ℤ) (hf : NoTrans f) :
    ∃ d, d ∣ orderOf u ∧ (MulAction.orbit (H u) f).ncard = m * d := by
  set S := MulAction.stabilizer (H u) f
  have hinj : Function.Injective ((lin u).comp S.subtype) := by
    intro g g' h
    simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, lin,
      MonoidHom.coe_mk, OneHom.coe_mk] at h
    have hfix : ((g⁻¹ * g' : S) : H u) • f = f := (g⁻¹ * g').2
    set hh : Aff m := (((g⁻¹ * g' : S) : H u) : Aff m) with hhdef
    have hc : hh.c = 1 := by
      simp only [hh, Subgroup.coe_mul, Subgroup.coe_inv, mul_c, inv_c]
      rw [h, inv_mul_cancel]
    have hfix' : ∀ z, f (apply hh⁻¹ z) = f z := fun z => congrFun hfix z
    have happ : ∀ z, apply hh⁻¹ z = z + hh⁻¹.w := by
      intro z; simp [apply, hc]
    have hw : hh⁻¹.w = 0 := hf _ (fun z => by rw [← happ]; exact hfix' z)
    have hw' : hh.w = 0 := by simpa [hc] using hw
    have h1 : hh = 1 := Aff.ext hc hw'
    have : (g⁻¹ * g' : S) = 1 := by
      apply Subtype.ext; apply Subtype.ext; exact h1
    exact (inv_mul_eq_one.mp this)
  set L := ((lin u).comp S.subtype).range
  have hcardS : Nat.card S = Nat.card L := Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv
  have hLle : L ≤ Subgroup.zpowers u := by
    rintro x ⟨g, rfl⟩
    exact (g : H u).2
  have hdvd : Nat.card S ∣ orderOf u := by
    rw [hcardS, ← Nat.card_zpowers]; exact Subgroup.card_dvd_of_le hLle
  obtain ⟨d, hd⟩ := hdvd
  refine ⟨d, Dvd.intro_left _ hd.symm, ?_⟩
  have h1 := Subgroup.card_mul_index S
  rw [MulAction.index_stabilizer, card_H, hd] at h1
  have hpos : 0 < Nat.card S := Nat.card_pos
  have : Nat.card S * (MulAction.orbit (H u) f).ncard = Nat.card S * (m * d) := by
    rw [h1]; ring
  exact Nat.eq_of_mul_eq_mul_left hpos this


section realise
variable [NeZero m]

/-- the value set used to define the orbit-index function -/
noncomputable def vals (v : (ZMod m)ˣ) (z : ZMod m) : Finset ℕ :=
  (Finset.univ.filter (fun g : (ZMod m)ˣ => g ∈ Subgroup.zpowers v)).image
    (fun g : (ZMod m)ˣ => ((g : ZMod m) * z).val)

lemma mem_vals (v : (ZMod m)ˣ) (z : ZMod m) (n : ℕ) :
    n ∈ vals v z ↔ ∃ g ∈ Subgroup.zpowers v, ((g : ZMod m) * z).val = n := by
  unfold vals; rw [Finset.mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩; exact ⟨g, (Finset.mem_filter.mp hg).2, rfl⟩
  · rintro ⟨g, hg, rfl⟩; exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩

lemma vals_nonempty (v : (ZMod m)ˣ) (z : ZMod m) : (vals v z).Nonempty :=
  ⟨_, (mem_vals v z _).mpr ⟨1, Subgroup.one_mem _, rfl⟩⟩

/-- orbit index: least residue in the `⟨v⟩`-orbit of `z` -/
noncomputable def oidx (v : (ZMod m)ˣ) (z : ZMod m) : ℤ :=
  ((vals v z).min' (vals_nonempty v z) : ℤ)

lemma vals_mul (v : (ZMod m)ˣ) (z : ZMod m) (h : (ZMod m)ˣ) (hh : h ∈ Subgroup.zpowers v) :
    vals v ((h : ZMod m) * z) = vals v z := by
  ext n; rw [mem_vals, mem_vals]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g * h, Subgroup.mul_mem _ hg hh, by simp [mul_assoc]⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g * h⁻¹, Subgroup.mul_mem _ hg (Subgroup.inv_mem _ hh), ?_⟩
    simp only [Units.val_mul]
    rw [mul_assoc, ← mul_assoc (h⁻¹ : (ZMod m)ˣ).val, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]

lemma oidx_eq_iff (v : (ZMod m)ˣ) (z z' : ZMod m) :
    oidx v z = oidx v z' ↔ ∃ g ∈ Subgroup.zpowers v, z' = (g : ZMod m) * z := by
  constructor
  · intro h
    have h1 := Finset.min'_mem (vals v z) (vals_nonempty v z)
    have h2 := Finset.min'_mem (vals v z') (vals_nonempty v z')
    simp only [oidx, Nat.cast_inj] at h
    rw [h] at h1
    obtain ⟨g, hg, e1⟩ := (mem_vals _ _ _).mp h1
    obtain ⟨g', hg', e2⟩ := (mem_vals _ _ _).mp h2
    have : (g : ZMod m) * z = (g' : ZMod m) * z' := ZMod.val_injective m (e1.trans e2.symm)
    refine ⟨g'⁻¹ * g, Subgroup.mul_mem _ (Subgroup.inv_mem _ hg') hg, ?_⟩
    rw [Units.val_mul, mul_assoc, this, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]
  · rintro ⟨g, hg, rfl⟩
    simp only [oidx]; congr 2
    · exact (vals_mul v z g hg).symm

lemma oidx_zero (v : (ZMod m)ˣ) (z : ZMod m) : oidx v z = oidx v 0 ↔ z = 0 := by
  rw [oidx_eq_iff]
  constructor
  · rintro ⟨g, -, h⟩
    have := congrArg (fun x => (g⁻¹ : (ZMod m)ˣ).val * x) h
    simp only [mul_zero] at this
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at this
    exact this.symm.symm ▸ (by simpa using this.symm)
  · rintro rfl; exact ⟨1, Subgroup.one_mem _, by simp⟩

lemma oidx_noTrans (v : (ZMod m)ˣ) : NoTrans (oidx v) := by
  intro w hw
  have := hw 0
  rw [zero_add] at this
  exact (oidx_zero v w).mp this

/-- fixing condition for the orbit-index function -/
lemma oidx_fix (v : (ZMod m)ˣ) (h : Aff m) :
    (∀ z, oidx v (apply h z) = oidx v z) ↔ h.c ∈ Subgroup.zpowers v ∧ h.w = 0 := by
  constructor
  · intro hf
    have h0 := hf 0
    simp only [apply, mul_zero, zero_add] at h0
    have hw : h.w = 0 := (oidx_zero v _).mp h0
    refine ⟨?_, hw⟩
    have h1 := hf 1
    simp only [apply, mul_one, hw, add_zero] at h1
    obtain ⟨g, hg, e⟩ := (oidx_eq_iff v _ _).mp h1.symm
    have : h.c = g := by
      apply Units.ext; rw [e, mul_one]
    rw [this]; exact hg
  · rintro ⟨hc, hw⟩ z
    simp only [apply, hw, add_zero]
    exact ((oidx_eq_iff v z _).mpr ⟨h.c, hc, rfl⟩).symm

lemma oidx_orbit (u : (ZMod m)ˣ) (d : ℕ) (hd : d ∣ orderOf u) :
    (MulAction.orbit (H u) (oidx (u ^ d))).ncard = m * d := by
  set v := u ^ d
  have hd0 : d ≠ 0 := by
    rintro rfl; rw [zero_dvd_iff] at hd; exact absurd hd (orderOf_pos u).ne'
  have hvle : Subgroup.zpowers v ≤ Subgroup.zpowers u :=
    Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers u d)
  set S := MulAction.stabilizer (H u) (oidx v)
  have hmemS : ∀ g : H u, g ∈ S ↔ (g : Aff m).c ∈ Subgroup.zpowers v ∧ (g : Aff m).w = 0 := by
    intro g
    rw [MulAction.mem_stabilizer_iff]
    have key : g • oidx v = oidx v ↔ ∀ z, oidx v (apply (g : Aff m)⁻¹ z) = oidx v z := by
      constructor
      · intro h z; exact congrFun h z
      · intro h; funext z; exact h z
    rw [key, oidx_fix]
    simp only [inv_c, inv_w, neg_eq_zero]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa using Subgroup.inv_mem _ h1, ?_⟩
      have := congrArg (fun x => (g : Aff m).c.val * x) h2
      simp only [mul_zero] at this
      rwa [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at this
    · rintro ⟨h1, h2⟩
      exact ⟨Subgroup.inv_mem _ h1, by rw [h2, mul_zero]⟩
  have hS : Nat.card S = orderOf v := by
    rw [← Nat.card_zpowers]
    apply Nat.card_congr
    exact
      { toFun := fun g => ⟨(g : H u).1.c, ((hmemS g).mp g.2).1⟩
        invFun := fun c => ⟨⟨⟨c.1, 0⟩, hvle c.2⟩, (hmemS _).mpr ⟨c.2, rfl⟩⟩
        left_inv := fun g => by
          apply Subtype.ext; apply Subtype.ext
          exact Aff.ext rfl ((hmemS g).mp g.2).2.symm
        right_inv := fun c => rfl }
  have hv : orderOf v = orderOf u / d := orderOf_pow_of_dvd hd0 hd
  have h1 := Subgroup.card_mul_index S
  rw [MulAction.index_stabilizer, card_H, hS, hv] at h1
  obtain ⟨e, he⟩ := hd
  have hpos : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, mul_zero] at he; exact absurd he (orderOf_pos u).ne'
    · exact h
  rw [he, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)] at h1
  have : e * (MulAction.orbit (H u) (oidx v)).ncard = e * (m * d) := by rw [h1]; ring
  exact Nat.eq_of_mul_eq_mul_left hpos this

end realise

end Aff

end PerRank


open Classical

namespace PerRank
open Aff

/-! ### Sequences of period `a*b` as families `ZMod a → ZMod b → ℤ` -/

def seqOf {a b : ℕ} (t : ZMod a → ZMod b → ℤ) : ℕ → ℤ := fun n => t (n : ZMod a) (n : ZMod b)

def Lift {b : ℕ} (h : ZMod b → ℤ) : ℕ → ℤ := fun n => h (n : ZMod b)

lemma Lift_injective {b : ℕ} [NeZero b] : Function.Injective (@Lift b) := by
  intro h h' e; funext z
  have := congrFun e z.val
  simpa [Lift] using this

lemma Lift_period {b : ℕ} (h : ZMod b → ℤ) : IsPeriod (Lift h) b := by
  intro n; simp [Lift]

lemma seq_repr {a b : ℕ} [NeZero a] [NeZero b] (co : a.Coprime b) (s : ℕ → ℤ)
    (hs : IsPeriod s (a * b)) :
    s = seqOf (fun (x : ZMod a) (w : ZMod b) => s (Nat.chineseRemainder co x.val w.val)) := by
  funext n
  simp only [seqOf]
  apply hs.modEq
  have h := (Nat.chineseRemainder co (n : ZMod a).val (n : ZMod b).val).2
  have h1 : (Nat.chineseRemainder co (n : ZMod a).val (n : ZMod b).val : ℕ) ≡ n [MOD a] := by
    refine h.1.trans ?_; rw [ZMod.val_natCast]; exact Nat.mod_modEq n a
  have h2 : (Nat.chineseRemainder co (n : ZMod a).val (n : ZMod b).val : ℕ) ≡ n [MOD b] := by
    refine h.2.trans ?_; rw [ZMod.val_natCast]; exact Nat.mod_modEq n b
  exact ((Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨h1, h2⟩).symm

variable {k a b : ℕ}

/-- the kernel of `seqOf t` -/
lemma kerK_seqOf [NeZero a] [NeZero b] (hk : 2 ≤ k) (hak : a ∣ k) (co : a.Coprime b)
    (hkb : k.Coprime b) (t : ZMod a → ZMod b → ℤ) :
    kerK k (seqOf t) = insert (seqOf t)
      (Lift '' ⋃ x : ZMod a, MulAction.orbit (H (ZMod.unitOfCoprime k hkb)) (t x)) := by
  set u := ZMod.unitOfCoprime k hkb
  have hka : (k : ZMod a) = 0 := (ZMod.natCast_eq_zero_iff k a).mpr hak
  have hu : (u : ZMod b) = k := rfl
  ext f; constructor
  · rintro ⟨e, j, hj, rfl⟩
    cases e with
    | zero => left; simp at hj; subst hj; funext n; simp [seqOf]
    | succ e =>
      right
      refine ⟨t (j : ZMod a) ∘ apply ⟨u ^ (e + 1), (j : ZMod b)⟩, ?_, ?_⟩
      · simp only [Set.mem_iUnion]
        refine ⟨(j : ZMod a), (mem_orbit_iff _ _).mpr ⟨⟨u ^ (e + 1), (j : ZMod b)⟩, ?_, rfl⟩⟩
        rw [mem_H]; exact Subgroup.npow_mem_zpowers u _
      · funext n
        simp only [Lift, seqOf, Function.comp_apply, apply, Nat.cast_add, Nat.cast_mul,
          Nat.cast_pow, hka, zero_pow (Nat.succ_ne_zero e), zero_mul, zero_add, Units.val_pow_eq_pow_val, hu]
  · rintro (rfl | ⟨h, hh, rfl⟩)
    · exact ⟨0, 0, by simp, by funext n; simp⟩
    · simp only [Set.mem_iUnion] at hh
      obtain ⟨x, hx⟩ := hh
      obtain ⟨g, hg, rfl⟩ := (mem_orbit_iff _ _).mp hx
      rw [mem_H, Subgroup.mem_zpowers_iff] at hg
      obtain ⟨i, hi⟩ := hg
      set o := orderOf u
      have ho : 0 < o := orderOf_pos u
      set M := a * b
      set e := (i % (o : ℤ)).toNat + o * M with he
      have he1 : 1 ≤ e := by
        have : 1 ≤ o * M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ho.ne'
          (Nat.mul_ne_zero (NeZero.ne a) (NeZero.ne b)))
        omega
      have hue : u ^ e = g.c := by
        rw [← hi, he, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast ho.ne'))]
        exact zpow_mod_orderOf u i
      set j := (Nat.chineseRemainder co x.val g.w.val : ℕ)
      have hjM : j < M := Nat.chineseRemainder_lt_mul co _ _ (NeZero.ne a) (NeZero.ne b)
      have hMk : M < k ^ e := by
        calc M < 2 ^ M := Nat.lt_two_pow_self
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by
              have : M ≤ o * M := Nat.le_mul_of_pos_left M ho
              omega)
          _ ≤ k ^ e := Nat.pow_le_pow_left hk e
      have hja : (j : ZMod a) = x := by
        rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_natCast_iff]
        exact (Nat.chineseRemainder co x.val g.w.val).2.1
      have hjb : (j : ZMod b) = g.w := by
        rw [← ZMod.natCast_zmod_val g.w, ZMod.natCast_eq_natCast_iff]
        exact (Nat.chineseRemainder co x.val g.w.val).2.2
      refine ⟨e, j, by omega, ?_⟩
      funext n
      have hke : ((k : ZMod a)) ^ e = 0 := by rw [hka]; exact zero_pow (by omega)
      simp only [Lift, seqOf, apply, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hke, zero_mul,
        zero_add, hja, hjb]
      congr 1
      rw [← hue, Units.val_pow_eq_pow_val, hu]


lemma orbit_finite {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) (f : ZMod m → ℤ) :
    (MulAction.orbit (H u) f).Finite := Set.finite_range _

/-- the rank formula: one plus the sizes of the distinct orbits -/
lemma rank_seqOf [NeZero a] [NeZero b] (hk : 2 ≤ k) (hak : a ∣ k) (co : a.Coprime b)
    (hkb : k.Coprime b) (t : ZMod a → ZMod b → ℤ)
    (hnot : seqOf t ∉ Lift '' ⋃ x : ZMod a, MulAction.orbit (H (ZMod.unitOfCoprime k hkb)) (t x)) :
    rankK k (seqOf t) = 1 + ∑ O ∈ Finset.univ.image
      (fun x => MulAction.orbit (H (ZMod.unitOfCoprime k hkb)) (t x)), O.ncard := by
  set u := ZMod.unitOfCoprime k hkb
  set S := Finset.univ.image (fun x => MulAction.orbit (H u) (t x))
  have hU : (⋃ x : ZMod a, MulAction.orbit (H u) (t x)) = ⋃ O ∈ (S : Set (Set (ZMod b → ℤ))), O := by
    ext f; simp only [Set.mem_iUnion, S, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range, exists_prop]
    constructor
    · rintro ⟨x, hx⟩; exact ⟨_, ⟨x, rfl⟩, hx⟩
    · rintro ⟨_, ⟨x, rfl⟩, hx⟩; exact ⟨x, hx⟩
  have hfin : (⋃ x : ZMod a, MulAction.orbit (H u) (t x)).Finite :=
    Set.finite_iUnion (fun x => orbit_finite u (t x))
  have hdisj : (S : Set (Set (ZMod b → ℤ))).PairwiseDisjoint id := by
    intro O1 h1 O2 h2 hne
    simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at h1 h2
    obtain ⟨x, rfl⟩ := h1; obtain ⟨y, rfl⟩ := h2
    rw [Function.onFun, Set.disjoint_left]
    intro f hf1 hf2
    apply hne
    rw [← MulAction.orbit_eq_iff.mpr hf1, ← MulAction.orbit_eq_iff.mpr hf2]
  have hb := Set.Finite.ncard_biUnion (Finset.finite_toSet S) (s := id) (fun O hO => by
      simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hO
      obtain ⟨x, rfl⟩ := hO; exact orbit_finite u (t x)) hdisj
  simp only [id] at hb
  unfold rankK
  rw [kerK_seqOf hk hak co hkb, Set.ncard_insert_of_notMem hnot (hfin.image _),
    Set.ncard_image_of_injective _ Lift_injective, hU, hb, finsum_mem_coe_finset, add_comm]

end PerRank


open Classical

namespace PerRank
open Aff

/-! ### Transfer between `ZMod b` and `ZMod b'` for `b' ∣ b` -/

section transfer
variable {b b' : ℕ} [NeZero b] [NeZero b'] (hbb : b' ∣ b)

lemma castHom_surj : Function.Surjective (ZMod.castHom hbb (ZMod b')) :=
  ZMod.ringHom_surjective _

lemma castHom_lift (y : ZMod b') : ZMod.castHom hbb (ZMod b') ((y.val : ℕ) : ZMod b) = y := by
  rw [map_natCast, ZMod.natCast_zmod_val]

lemma orbit_transfer (u : (ZMod b)ˣ) (t' : ZMod b' → ℤ) :
    MulAction.orbit (H u) (fun z => t' (ZMod.castHom hbb (ZMod b') z)) =
      (fun h : ZMod b' → ℤ => fun z => h (ZMod.castHom hbb (ZMod b') z)) ''
        MulAction.orbit (H (Units.map (ZMod.castHom hbb (ZMod b')).toMonoidHom u)) t' := by
  set red := ZMod.castHom hbb (ZMod b')
  set u' := Units.map red.toMonoidHom u
  ext f; rw [mem_orbit_iff]; constructor
  · rintro ⟨g, hg, rfl⟩
    rw [mem_H, Subgroup.mem_zpowers_iff] at hg
    obtain ⟨i, hi⟩ := hg
    refine ⟨fun y => t' (apply ⟨Units.map red.toMonoidHom g.c, red g.w⟩ y), ?_, ?_⟩
    · rw [mem_orbit_iff]
      refine ⟨⟨Units.map red.toMonoidHom g.c, red g.w⟩, ?_, rfl⟩
      rw [mem_H, Subgroup.mem_zpowers_iff]; exact ⟨i, by rw [← hi, map_zpow]⟩
    · funext z; simp only [apply]; congr 1
      simp [red, map_add, map_mul]
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨g', hg', rfl⟩ := (mem_orbit_iff _ _).mp hh
    rw [mem_H, Subgroup.mem_zpowers_iff] at hg'
    obtain ⟨i, hi⟩ := hg'
    refine ⟨⟨u ^ i, ((g'.w.val : ℕ) : ZMod b)⟩, ?_, ?_⟩
    · rw [mem_H]; exact Subgroup.zpow_mem_zpowers u i
    · funext z; simp only [apply]; congr 1
      rw [map_add, map_mul, castHom_lift hbb, ← hi]
      congr 2
      rw [← map_zpow]; rfl

lemma orbit_transfer_ncard (u : (ZMod b)ˣ) (t' : ZMod b' → ℤ) :
    (MulAction.orbit (H u) (fun z => t' (ZMod.castHom hbb (ZMod b') z))).ncard =
      (MulAction.orbit (H (Units.map (ZMod.castHom hbb (ZMod b')).toMonoidHom u)) t').ncard := by
  rw [orbit_transfer hbb]
  apply Set.ncard_image_of_injective
  intro h h' e; funext y
  obtain ⟨z, rfl⟩ := castHom_surj hbb y
  exact congrFun e z

end transfer

/-! ### Least period of a function on `ZMod b` -/

section per
variable {b : ℕ} [NeZero b]

def IsPerZ (t : ZMod b → ℤ) (p : ℕ) : Prop := ∀ z, t (z + (p : ZMod b)) = t z

lemma IsPerZ.mul {t : ZMod b → ℤ} {p : ℕ} (h : IsPerZ t p) (n : ℕ) : IsPerZ t (p * n) := by
  induction n with
  | zero => intro z; simp
  | succ n ih =>
    intro z
    rw [Nat.mul_succ, Nat.cast_add, ← add_assoc, h, ih]

lemma IsPerZ.smul {t : ZMod b → ℤ} {p : ℕ} (h : IsPerZ t p) (c : ZMod b) :
    ∀ z, t (z + c * (p : ZMod b)) = t z := by
  intro z
  have := h.mul c.val z
  rwa [Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm] at this

lemma exists_per (t : ZMod b → ℤ) : ∃ p, 0 < p ∧ IsPerZ t p :=
  ⟨b, Nat.pos_of_ne_zero (NeZero.ne b), fun z => by simp⟩

noncomputable def per (t : ZMod b → ℤ) : ℕ := Nat.find (exists_per t)

lemma per_spec (t : ZMod b → ℤ) : 0 < per t ∧ IsPerZ t (per t) := Nat.find_spec (exists_per t)

lemma per_min (t : ZMod b → ℤ) {p : ℕ} (hp : 0 < p) (h : IsPerZ t p) : per t ≤ p :=
  Nat.find_min' (exists_per t) ⟨hp, h⟩

lemma per_dvd_of (t : ZMod b → ℤ) {p : ℕ} (h : IsPerZ t p) : per t ∣ p := by
  obtain ⟨hp0, hp⟩ := per_spec t
  have hr : IsPerZ t (p % per t) := by
    intro z
    have e : (p : ZMod b) = ((p % per t : ℕ) : ZMod b) + ((per t * (p / per t) : ℕ) : ZMod b) := by
      rw [← Nat.cast_add, Nat.mod_add_div]
    have := h z
    rw [e, ← add_assoc, hp.mul] at this
    exact this
  by_contra hnd
  have hpos : 0 < p % per t := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  have := per_min t hpos hr
  have := Nat.mod_lt p hp0
  omega

lemma per_dvd (t : ZMod b → ℤ) : per t ∣ b := per_dvd_of t (fun z => by simp)

instance per_neZero (t : ZMod b → ℤ) : NeZero (per t) := ⟨(per_spec t).1.ne'⟩

/-- the factor of `t` through `ZMod (per t)` -/
noncomputable def red (t : ZMod b → ℤ) : ZMod (per t) → ℤ := fun y => t ((y.val : ℕ) : ZMod b)

lemma red_factor_apply (t : ZMod b → ℤ) (z : ZMod b) :
    t z = red t (ZMod.castHom (per_dvd t) (ZMod (per t)) z) := by
  simp only [red, ZMod.castHom_apply]
  obtain ⟨-, hp⟩ := per_spec t
  rw [ZMod.cast_eq_val, ZMod.val_natCast]
  have e : ((z.val : ℕ) : ZMod b) = ((z.val % per t : ℕ) : ZMod b) +
      ((per t * (z.val / per t) : ℕ) : ZMod b) := by rw [← Nat.cast_add, Nat.mod_add_div]
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  rw [e, hp.mul]

lemma red_factor (t : ZMod b → ℤ) :
    t = fun z => red t (ZMod.castHom (per_dvd t) (ZMod (per t)) z) :=
  funext (red_factor_apply t)

lemma red_noTrans (t : ZMod b → ℤ) : NoTrans (red t) := by
  intro w hw
  obtain ⟨hp0, hp⟩ := per_spec t
  have hper : IsPerZ t w.val := by
    intro z
    calc t (z + (w.val : ZMod b))
        = red t (ZMod.castHom (per_dvd t) (ZMod (per t)) (z + (w.val : ZMod b))) :=
          red_factor_apply t _
      _ = red t (ZMod.castHom (per_dvd t) (ZMod (per t)) z + w) := by
          rw [map_add, map_natCast, ZMod.natCast_zmod_val]
      _ = red t (ZMod.castHom (per_dvd t) (ZMod (per t)) z) := hw _
      _ = t z := (red_factor_apply t z).symm
  by_contra hne
  have hpos : 0 < w.val := by
    rcases Nat.eq_zero_or_pos w.val with h | h
    · exact absurd ((ZMod.val_eq_zero w).mp h) hne
    · exact h
  have := per_min t hpos hper
  have := ZMod.val_lt w
  omega

end per

end PerRank


open Classical

namespace PerRank
open Aff

variable {k a b : ℕ}

/-- The set `R` of Theorem A. -/
def Rset (k a b : ℕ) : Set ℕ :=
  {d | ∃ r, 1 ≤ r ∧ r ≤ a ∧ ∃ bs ds : Fin r → ℕ, (∀ i, bs i ∣ b) ∧
    (∀ i, ds i ∣ orderOf (k : ZMod (bs i))) ∧ Finset.univ.lcm bs = b ∧ ¬ (r = 1 ∧ b = 1) ∧
    d = 1 + ∑ i, bs i * ds i}

lemma seqOf_period (t : ZMod a → ZMod b → ℤ) : IsPeriod (seqOf t) (a * b) := by
  intro n; simp [seqOf]

/-- a shift of the family gives a period of the sequence -/
lemma shift_period [NeZero a] [NeZero b] (co : a.Coprime b) (t : ZMod a → ZMod b → ℤ)
    (α : ZMod a) (β : ZMod b) (h : ∀ x y, t (x + α) (y + β) = t x y) :
    IsPeriod (seqOf t) (Nat.chineseRemainder co α.val β.val) := by
  intro n
  simp only [seqOf]
  have h1 : ((Nat.chineseRemainder co α.val β.val : ℕ) : ZMod a) = α := by
    conv_rhs => rw [← ZMod.natCast_zmod_val α]
    rw [ZMod.natCast_eq_natCast_iff]
    exact (Nat.chineseRemainder co α.val β.val).2.1
  have h2 : ((Nat.chineseRemainder co α.val β.val : ℕ) : ZMod b) = β := by
    conv_rhs => rw [← ZMod.natCast_zmod_val β]
    rw [ZMod.natCast_eq_natCast_iff]
    exact (Nat.chineseRemainder co α.val β.val).2.2
  rw [Nat.cast_add, Nat.cast_add, h1, h2, h]

lemma shift_contra [NeZero a] [NeZero b] (co : a.Coprime b) (t : ZMod a → ZMod b → ℤ)
    (hs : LeastPeriod (seqOf t) (a * b)) (α : ZMod a) (β : ZMod b)
    (h : ∀ x y, t (x + α) (y + β) = t x y) : α = 0 ∧ β = 0 := by
  have hp := shift_period co t α β h
  set z0 := (Nat.chineseRemainder co α.val β.val : ℕ)
  have hlt : z0 < a * b := Nat.chineseRemainder_lt_mul co _ _ (NeZero.ne a) (NeZero.ne b)
  have hz0 : z0 = 0 := by
    by_contra hne
    have := hs.2.2 z0 (Nat.pos_of_ne_zero hne) hp
    omega
  have h1 := (Nat.chineseRemainder co α.val β.val).2.1
  have h2 := (Nat.chineseRemainder co α.val β.val).2.2
  change z0 ≡ α.val [MOD a] at h1
  change z0 ≡ β.val [MOD b] at h2
  rw [hz0] at h1 h2
  constructor
  · rw [← ZMod.natCast_zmod_val α, ← Nat.cast_zero, ZMod.natCast_eq_natCast_iff]; exact h1.symm
  · rw [← ZMod.natCast_zmod_val β, ← Nat.cast_zero, ZMod.natCast_eq_natCast_iff]; exact h2.symm

/-- orbit sizes: `per t * d` with `d ∣ ord_{per t}(k)` -/
lemma orbit_size [NeZero b] (hkb : k.Coprime b) (t : ZMod b → ℤ) :
    ∃ d, d ∣ orderOf (k : ZMod (per t)) ∧
      (MulAction.orbit (H (ZMod.unitOfCoprime k hkb)) t).ncard = per t * d := by
  set u := ZMod.unitOfCoprime k hkb
  have e := congrArg (fun f => (MulAction.orbit (H u) f).ncard) (red_factor t)
  rw [e, orbit_transfer_ncard (per_dvd t)]
  obtain ⟨d, hd, hc⟩ := orbit_card_dvd _ (red t) (red_noTrans t)
  refine ⟨d, ?_, hc⟩
  rw [← orderOf_units] at hd
  convert hd using 2
  simp [u]

/-- elements of an orbit have every period of the base point -/
lemma orbit_period [NeZero b] (u : (ZMod b)ˣ) {t f : ZMod b → ℤ} (hf : f ∈ MulAction.orbit (H u) t)
    {L : ℕ} (hL : IsPerZ t L) : IsPerZ f L := by
  obtain ⟨g, -, rfl⟩ := (mem_orbit_iff _ _).mp hf
  intro z
  simp only [apply]
  rw [mul_add, add_right_comm]
  exact hL.smul _ _

/-- **Theorem A, `⊆`** -/
lemma thmA_sub [NeZero a] [NeZero b] (hk : 2 ≤ k) (ha : 1 < a) (hak : a ∣ k) (co : a.Coprime b)
    (hkb : k.Coprime b) (s : ℕ → ℤ) (hs : LeastPeriod s (a * b)) : rankK k s ∈ Rset k a b := by
  set u := ZMod.unitOfCoprime k hkb
  set t : ZMod a → ZMod b → ℤ := fun x w => s (Nat.chineseRemainder co x.val w.val)
  have hst : s = seqOf t := seq_repr co s hs.2.1
  rw [hst] at hs ⊢
  have hnot : seqOf t ∉ Lift '' ⋃ x : ZMod a, MulAction.orbit (H u) (t x) := by
    rintro ⟨h, -, hh⟩
    have := hs.2.2 b (Nat.pos_of_ne_zero (NeZero.ne b)) (hh ▸ Lift_period h)
    have : a * b ≤ 1 * b := by simpa using this
    have := Nat.le_of_mul_le_mul_right this (Nat.pos_of_ne_zero (NeZero.ne b))
    omega
  rw [rank_seqOf hk hak co hkb t hnot]
  set S := Finset.univ.image (fun x => MulAction.orbit (H u) (t x))
  set r := S.card
  have hr1 : 1 ≤ r := Finset.card_pos.mpr (Finset.image_nonempty.mpr Finset.univ_nonempty)
  have hra : r ≤ a := by
    calc r ≤ (Finset.univ : Finset (ZMod a)).card := Finset.card_image_le
      _ = a := by rw [Finset.card_univ, ZMod.card]
  have hrep : ∀ O ∈ S, ∃ x, MulAction.orbit (H u) (t x) = O := by
    intro O hO; simpa [S] using hO
  choose! rep hrep' using hrep
  let Oi : Fin r → Set (ZMod b → ℤ) := fun i => (S.equivFin.symm i).1
  have hOi : ∀ i, Oi i ∈ S := fun i => (S.equivFin.symm i).2
  have hsz : ∀ i, ∃ d, d ∣ orderOf (k : ZMod (per (t (rep (Oi i))))) ∧
      (Oi i).ncard = per (t (rep (Oi i))) * d := by
    intro i
    obtain ⟨d, hd, hc⟩ := orbit_size hkb (t (rep (Oi i)))
    refine ⟨d, hd, ?_⟩
    rw [← hc, hrep' _ (hOi i)]
  choose ds hds using hsz
  let bs : Fin r → ℕ := fun i => per (t (rep (Oi i)))
  refine ⟨r, hr1, hra, bs, ds, fun i => per_dvd _, fun i => (hds i).1, ?_, ?_, ?_⟩
  · -- lcm
    set L := Finset.univ.lcm bs
    have hLb : L ∣ b := Finset.lcm_dvd (fun i _ => per_dvd _)
    have hper : ∀ x, IsPerZ (t x) L := by
      intro x
      have hO : MulAction.orbit (H u) (t x) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ x)
      set i := S.equivFin ⟨_, hO⟩
      have hi : Oi i = MulAction.orbit (H u) (t x) := by simp [Oi, i]
      have hmem : t x ∈ MulAction.orbit (H u) (t (rep (Oi i))) := by
        rw [hrep' _ (hOi i), hi]; exact MulAction.mem_orbit_self _
      apply orbit_period u hmem
      obtain ⟨c, hc⟩ : bs i ∣ L := Finset.dvd_lcm (Finset.mem_univ i)
      rw [hc]; exact (per_spec _).2.mul c
    have h0 := (shift_contra co t hs 0 (L : ZMod b) (fun x y => by
      rw [add_zero]; exact hper x y)).2
    have hbL : b ∣ L := (ZMod.natCast_eq_zero_iff L b).mp h0
    exact Nat.dvd_antisymm hLb hbL
  · -- exclusion
    rintro ⟨hr, hb1⟩
    have hz : ∀ p : ZMod b, p = 0 := fun p =>
      (ZMod.val_eq_zero p).mp (by have := ZMod.val_lt p; omega)
    have hall : ∀ x y, t x = t y := by
      intro x y
      have hx : MulAction.orbit (H u) (t x) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ x)
      have hy : MulAction.orbit (H u) (t y) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ y)
      have heq := Finset.card_le_one.mp (le_of_eq hr) _ hx _ hy
      have hmem : t x ∈ MulAction.orbit (H u) (t y) := heq ▸ MulAction.mem_orbit_self _
      obtain ⟨g, -, hg⟩ := (mem_orbit_iff _ _).mp hmem
      rw [hg]; funext z; congr 1; rw [hz (apply g z), hz z]
    have h10 := (shift_contra co t hs 1 0 (fun x y => by rw [add_zero, hall (x + 1) x])).1
    haveI : Fact (1 < a) := ⟨ha⟩
    exact absurd h10 one_ne_zero
  · -- the sum
    rw [← Finset.sum_coe_sort S]
    congr 1
    rw [← Equiv.sum_comp S.equivFin.symm]
    apply Finset.sum_congr rfl
    intro i _
    exact (hds i).2

end PerRank


open Classical

namespace PerRank
open Aff

lemma neZero_of_dvd {m b : ℕ} [NeZero b] (h : m ∣ b) : NeZero m :=
  ⟨by rintro rfl; exact NeZero.ne b (Nat.eq_zero_of_zero_dvd h)⟩

lemma orbit_relabel {m : ℕ} (u : (ZMod m)ˣ) {φ : ℤ → ℤ} (hφ : Function.Injective φ)
    (f : ZMod m → ℤ) :
    (MulAction.orbit (H u) (fun z => φ (f z))).ncard = (MulAction.orbit (H u) f).ncard := by
  have : MulAction.orbit (H u) (fun z => φ (f z)) = (fun h => fun z => φ (h z)) '' MulAction.orbit (H u) f := by
    ext g; rw [mem_orbit_iff]; constructor
    · rintro ⟨g', hg', rfl⟩; exact ⟨_, (mem_orbit_iff _ _).mpr ⟨g', hg', rfl⟩, rfl⟩
    · rintro ⟨h, hh, rfl⟩
      obtain ⟨g', hg', rfl⟩ := (mem_orbit_iff _ _).mp hh
      exact ⟨g', hg', rfl⟩
  rw [this]
  exact Set.ncard_image_of_injective _ (fun h h' e => funext fun z => hφ (congrFun e z))

/-- the building block: tagged orbit-index function pulled back to `ZMod b` -/
noncomputable def Tf (k b m d i : ℕ) [NeZero b] (hm : m ∣ b) (hkm : k.Coprime m) : ZMod b → ℤ :=
  @fun z => enc i (@oidx m (neZero_of_dvd hm) ((ZMod.unitOfCoprime k hkm) ^ d)
    (ZMod.castHom hm (ZMod m) z))

lemma Tf_tag (k b m d i : ℕ) [NeZero b] (hm : m ∣ b) (hkm : k.Coprime m) (z : ZMod b) :
    ∃ v, Tf k b m d i hm hkm z = enc i v := ⟨_, rfl⟩

lemma Tf_shift (k b m d i : ℕ) [NeZero b] (hm : m ∣ b) (hkm : k.Coprime m) (β : ZMod b)
    (h : ∀ z, Tf k b m d i hm hkm (z + β) = Tf k b m d i hm hkm z) :
    ZMod.castHom hm (ZMod m) β = 0 := by
  haveI := neZero_of_dvd hm
  apply oidx_noTrans ((ZMod.unitOfCoprime k hkm) ^ d)
  intro y
  obtain ⟨z, rfl⟩ := castHom_surj hm y
  have := h z
  simp only [Tf, map_add] at this
  exact enc_injective i this

lemma Tf_orbit (k b m d i : ℕ) [NeZero b] (hm : m ∣ b) (hkb : k.Coprime b) (hkm : k.Coprime m)
    (hd : d ∣ orderOf (k : ZMod m)) :
    (MulAction.orbit (H (ZMod.unitOfCoprime k hkb)) (Tf k b m d i hm hkm)).ncard = m * d := by
  haveI := neZero_of_dvd hm
  have e : Units.map (ZMod.castHom hm (ZMod m)).toMonoidHom (ZMod.unitOfCoprime k hkb) =
      ZMod.unitOfCoprime k hkm := by
    apply Units.ext; simp
  unfold Tf
  rw [orbit_transfer_ncard hm (ZMod.unitOfCoprime k hkb)
    (fun y => enc i (oidx ((ZMod.unitOfCoprime k hkm) ^ d) y)), e,
    orbit_relabel _ (enc_injective i)]
  apply oidx_orbit
  rw [← orderOf_units]
  convert hd using 2
  rfl

end PerRank


open Classical

namespace PerRank
open Aff

variable {k a b : ℕ}

lemma lcm_fin_one (bs : Fin 1 → ℕ) : Finset.univ.lcm bs = bs 0 := by
  rw [Finset.univ_unique, Finset.lcm_singleton, normalize_eq]; rfl

/-- **Theorem A, `⊇`** -/
lemma thmA_sup [NeZero a] [NeZero b] (hk : 2 ≤ k) (ha : 1 < a) (hak : a ∣ k) (co : a.Coprime b)
    (hkb : k.Coprime b) (d : ℕ) (hd : d ∈ Rset k a b) :
    ∃ s, LeastPeriod s (a * b) ∧ rankK k s = d := by
  obtain ⟨r, hr1, hra, bs, ds, hbs, hds, hlcm, hex, rfl⟩ := hd
  set u := ZMod.unitOfCoprime k hkb
  have cop : ∀ i, k.Coprime (bs i) := fun i => Nat.Coprime.coprime_dvd_right (hbs i) hkb
  let T : Fin r → ZMod b → ℤ := fun i => Tf k b (bs i) (ds i) i (hbs i) (cop i)
  let i0 : Fin r := ⟨0, by omega⟩
  let idx : ZMod a → Fin r := fun x => ⟨min x.val (r - 1), by omega⟩
  let tf : ZMod a → ZMod b → ℤ := fun x =>
    if r = 1 then (if x = 0 then T i0 else fun z => T i0 (z + 1)) else T (idx x)
  have hT0 : ∀ i (z : ZMod b), ∃ v, T i z = enc i v := fun i z => Tf_tag _ _ _ _ _ _ _ z
  have F1 : ∀ i j, T i = T j → i = j := by
    intro i j h
    obtain ⟨v, hv⟩ := hT0 i 0
    obtain ⟨v', hv'⟩ := hT0 j 0
    rw [h] at hv
    exact Fin.ext (enc_inj (hv.symm.trans hv')).1
  have F2 : ∀ i, ∃ x, tf x = T i := by
    intro i
    by_cases hr : r = 1
    · refine ⟨0, ?_⟩
      have : i = i0 := Fin.ext (by have := i.isLt; omega)
      simp [tf, hr, this]
    · refine ⟨((i : ℕ) : ZMod a), ?_⟩
      have hv : (((i : ℕ) : ZMod a)).val = i := ZMod.val_cast_of_lt (by have := i.isLt; omega)
      simp only [tf, hr, if_false]
      congr 1; apply Fin.ext; simp only [idx, hv]; have := i.isLt; omega
  -- the core: no nonzero shift of the family
  have F4 : ∀ (α : ZMod a) (β : ZMod b), (∀ x y, tf (x + α) (y + β) = tf x y) → α = 0 ∧ β = 0 := by
    intro α β h
    have hit : ∀ n : ℕ, ∀ x y, tf (x + (n : ZMod a) * α) (y + (n : ZMod b) * β) = tf x y := by
      intro n
      induction n with
      | zero => intro x y; simp
      | succ n ih =>
        intro x y
        have e1 : x + ((n + 1 : ℕ) : ZMod a) * α = (x + (n : ZMod a) * α) + α := by push_cast; ring
        have e2 : y + ((n + 1 : ℕ) : ZMod b) * β = (y + (n : ZMod b) * β) + β := by push_cast; ring
        rw [e1, e2, h, ih]
    have hαb : ∀ x y, tf (x + (b : ZMod a) * α) y = tf x y := by
      intro x y; have := hit b x y; rwa [ZMod.natCast_self, zero_mul, add_zero] at this
    have hα : α = 0 := by
      by_contra hα
      set c := (b : ZMod a) * α
      have hc : c ≠ 0 := by
        intro hc0
        apply hα
        have hu : IsUnit (b : ZMod a) := (ZMod.unitOfCoprime b co.symm).isUnit
        exact (hu.mul_right_eq_zero).mp hc0
      have htf : tf c = tf 0 := by funext y; have := hαb 0 y; rwa [zero_add] at this
      by_cases hr : r = 1
      · simp only [tf, hr, ite_true, hc, ite_false] at htf
        have hsh : ∀ z, T i0 (z + 1) = T i0 z := fun z => congrFun htf z
        have h1 := Tf_shift _ _ _ _ _ _ _ 1 hsh
        rw [map_one] at h1
        have hb1 : bs i0 = 1 := by
          haveI := neZero_of_dvd (hbs i0)
          have := (ZMod.natCast_eq_zero_iff 1 (bs i0)).mp (by rw [Nat.cast_one]; exact h1)
          exact Nat.dvd_one.mp this
        apply hex
        refine ⟨hr, ?_⟩
        subst hr
        rw [← hlcm, lcm_fin_one]
        exact hb1
      · simp only [tf, hr, if_false] at htf
        have := F1 _ _ htf
        simp only [idx, Fin.mk.injEq, ZMod.val_zero] at this
        have hcv : c.val ≠ 0 := fun h0 => hc ((ZMod.val_eq_zero c).mp h0)
        omega
    refine ⟨hα, ?_⟩
    subst hα
    have hdv : ∀ i, bs i ∣ β.val := by
      intro i
      obtain ⟨x, hx⟩ := F2 i
      have hsh : ∀ z, T i (z + β) = T i z := by
        intro z; have := h x z; rw [add_zero, hx] at this; exact this
      have h1 := Tf_shift _ _ _ _ _ _ _ β hsh
      haveI := neZero_of_dvd (hbs i)
      rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
      exact (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hbv : b ∣ β.val := by
      have := Finset.lcm_dvd (s := Finset.univ) (f := bs) (fun i _ => hdv i)
      rwa [hlcm] at this
    have := ZMod.val_lt β
    have h0 : β.val = 0 := by
      rcases Nat.eq_zero_or_pos β.val with h | h
      · exact h
      · exact absurd (Nat.le_of_dvd h hbv) (by omega)
    exact (ZMod.val_eq_zero β).mp h0
  -- least period
  have hls : LeastPeriod (seqOf tf) (a * b) := by
    refine ⟨Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne a)) (Nat.pos_of_ne_zero (NeZero.ne b)),
      seqOf_period tf, fun p hp hper => ?_⟩
    have hsh : ∀ x y, tf (x + (p : ZMod a)) (y + (p : ZMod b)) = tf x y := by
      intro x y
      set n := (Nat.chineseRemainder co x.val y.val : ℕ)
      have hna : (n : ZMod a) = x := by
        conv_rhs => rw [← ZMod.natCast_zmod_val x]
        rw [ZMod.natCast_eq_natCast_iff]; exact (Nat.chineseRemainder co x.val y.val).2.1
      have hnb : (n : ZMod b) = y := by
        conv_rhs => rw [← ZMod.natCast_zmod_val y]
        rw [ZMod.natCast_eq_natCast_iff]; exact (Nat.chineseRemainder co x.val y.val).2.2
      have := hper n
      simp only [seqOf, Nat.cast_add, hna, hnb] at this
      exact this
    obtain ⟨h1, h2⟩ := F4 _ _ hsh
    have ha' : a ∣ p := (ZMod.natCast_eq_zero_iff p a).mp h1
    have hb' : b ∣ p := (ZMod.natCast_eq_zero_iff p b).mp h2
    exact Nat.le_of_dvd hp (Nat.Coprime.mul_dvd_of_dvd_of_dvd co ha' hb')
  refine ⟨seqOf tf, hls, ?_⟩
  have hnot : seqOf tf ∉ Lift '' ⋃ x : ZMod a, MulAction.orbit (H u) (tf x) := by
    rintro ⟨h, -, hh⟩
    have := hls.2.2 b (Nat.pos_of_ne_zero (NeZero.ne b)) (hh ▸ Lift_period h)
    have : a * b ≤ 1 * b := by simpa using this
    have := Nat.le_of_mul_le_mul_right this (Nat.pos_of_ne_zero (NeZero.ne b))
    omega
  rw [rank_seqOf hk hak co hkb tf hnot]
  congr 1
  have hS : Finset.univ.image (fun x => MulAction.orbit (H u) (tf x)) =
      Finset.univ.image (fun i => MulAction.orbit (H u) (T i)) := by
    ext O; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hr : r = 1
      · refine ⟨i0, ?_⟩
        by_cases hx : x = 0
        · simp [tf, hr, hx]
        · simp only [tf, hr, ite_true, hx, ite_false]
          apply MulAction.orbit_eq_iff.mpr
          rw [mem_orbit_iff]
          refine ⟨⟨1, -1⟩, mem_H.mpr (Subgroup.one_mem _), ?_⟩
          funext z; simp [apply]
      · exact ⟨idx x, by simp [tf, hr]⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨x, hx⟩ := F2 i
      exact ⟨x, by rw [hx]⟩
  rw [hS, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i _
    exact Tf_orbit k b (bs i) (ds i) i (hbs i) hkb (cop i) (hds i)
  · intro i _ j _ hij
    have hij' : MulAction.orbit (H u) (T i) = MulAction.orbit (H u) (T j) := hij
    have hmem : T i ∈ MulAction.orbit (H u) (T j) := hij' ▸ MulAction.mem_orbit_self _
    obtain ⟨g, -, hg⟩ := (mem_orbit_iff _ _).mp hmem
    obtain ⟨v, hv⟩ := hT0 i 0
    obtain ⟨v', hv'⟩ := hT0 j (apply g 0)
    have := congrFun hg 0
    rw [hv, hv'] at this
    exact Fin.ext (enc_inj this).1

/-- **Theorem A.** Let `k ≥ 2` and `ℓ = a * b` with `1 < a`, `a ∣ k`, `gcd(b, k) = 1`. The
`k`-ranks of the sequences with least period `ℓ` are exactly the numbers
`1 + ∑_{i<r} b_i d_i` with `1 ≤ r ≤ a`, `b_i ∣ b`, `d_i ∣ ord_{b_i}(k)`, `lcm b_i = b`,
and not `r = 1 = b`. -/
theorem theoremA (k a b : ℕ) (hk : 2 ≤ k) (ha : 1 < a) (hak : a ∣ k) (hb : 0 < b)
    (hkb : k.Coprime b) :
    {d | ∃ s, LeastPeriod s (a * b) ∧ rankK k s = d} = Rset k a b := by
  haveI : NeZero a := ⟨by omega⟩
  haveI : NeZero b := ⟨by omega⟩
  have co : a.Coprime b := Nat.Coprime.coprime_dvd_left hak hkb
  ext d; constructor
  · rintro ⟨s, hs, rfl⟩; exact thmA_sub hk ha hak co hkb s hs
  · intro hd; exact thmA_sup hk ha hak co hkb d hd

end PerRank


#print axioms PerRank.theoremB
#print axioms PerRank.theoremA
