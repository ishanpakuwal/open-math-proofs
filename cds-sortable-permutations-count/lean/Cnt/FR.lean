import Mathlib

/-! First-return maps and cycle counts. -/

open Equiv Finset Function

namespace Cnt

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma sc_iff (σ : Perm α) (v w : α) : σ.SameCycle v w ↔ ∃ k : ℕ, (σ ^ k) v = w :=
  ⟨fun h => let ⟨i, _, hi⟩ := h.exists_pow_eq'; ⟨i, hi⟩,
   fun ⟨k, hk⟩ => ⟨k, by simpa using hk⟩⟩

lemma exists_ret (τ : Perm α) (v : α) : (τ ^ (orderOf τ - 1)) (τ v) = v := by
  rw [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos τ), pow_orderOf_eq_one]; rfl

open Classical in
/-- Steps from `w` to the first point of `A` on its forward orbit. -/
noncomputable def hitN (τ : Perm α) (A : Finset α) (w : α) : ℕ :=
  if h : ∃ k, (τ ^ k) w ∈ A then Nat.find h else 0

/-- The first point of `A` on the forward orbit of `w` (`w` itself if `w ∈ A`). -/
noncomputable def hit (τ : Perm α) (A : Finset α) (w : α) : α := (τ ^ hitN τ A w) w

variable {τ : Perm α} {A : Finset α}

lemma hitN_spec {w : α} (h : ∃ k, (τ ^ k) w ∈ A) :
    (τ ^ hitN τ A w) w ∈ A ∧ ∀ j < hitN τ A w, (τ ^ j) w ∉ A := by
  classical
  unfold hitN; rw [dif_pos h]
  exact ⟨Nat.find_spec h, fun j hj => Nat.find_min h hj⟩

lemma hitN_eq {w : α} {K : ℕ} (hK : (τ ^ K) w ∈ A) (hmin : ∀ j < K, (τ ^ j) w ∉ A) :
    hitN τ A w = K := by
  have h : ∃ k, (τ ^ k) w ∈ A := ⟨K, hK⟩
  obtain ⟨h1, h2⟩ := hitN_spec h
  rcases lt_trichotomy (hitN τ A w) K with hlt | heq | hgt
  · exact absurd h1 (hmin _ hlt)
  · exact heq
  · exact absurd hK (h2 _ hgt)

lemma hit_of_mem {w : α} (hw : w ∈ A) : hit τ A w = w := by
  unfold hit; rw [hitN_eq (K := 0) (by simpa using hw) (fun j hj => by omega)]; rfl

/-- First-return map of `τ` on `A`; the identity off `A`. -/
noncomputable def frf (τ : Perm α) (A : Finset α) (v : α) : α :=
  if v ∈ A then hit τ A (τ v) else v

/-- Return time from `v`. -/
noncomputable def K (τ : Perm α) (A : Finset α) (v : α) : ℕ := hitN τ A (τ v) + 1

lemma K_spec {v : α} (hv : v ∈ A) :
    1 ≤ K τ A v ∧ (τ ^ K τ A v) v ∈ A ∧ (∀ j, 1 ≤ j → j < K τ A v → (τ ^ j) v ∉ A) ∧
      frf τ A v = (τ ^ K τ A v) v := by
  have h : ∃ k, (τ ^ k) (τ v) ∈ A := ⟨_, by rw [exists_ret]; exact hv⟩
  obtain ⟨h1, h2⟩ := hitN_spec h
  have e : ∀ j, (τ ^ (j + 1)) v = (τ ^ j) (τ v) := fun j => by
    rw [pow_succ, Perm.mul_apply]
  refine ⟨by unfold K; omega, ?_, ?_, ?_⟩
  · unfold K; rw [e]; exact h1
  · intro j hj1 hj2
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [e]; exact h2 i (by unfold K at hj2; omega)
  · unfold frf hit K; rw [if_pos hv, e]

lemma K_eq {v : α} (hv : v ∈ A) {k : ℕ} (hk1 : 1 ≤ k) (hk : (τ ^ k) v ∈ A)
    (hmin : ∀ j, 1 ≤ j → j < k → (τ ^ j) v ∉ A) : K τ A v = k := by
  obtain ⟨h1, h2, h3, -⟩ := K_spec (τ := τ) hv
  rcases lt_trichotomy (K τ A v) k with hlt | heq | hgt
  · exact absurd h2 (hmin _ h1 hlt)
  · exact heq
  · exact absurd hk (h3 _ hk1 hgt)

lemma frf_mem {v : α} (hv : v ∈ A) : frf τ A v ∈ A := by
  obtain ⟨-, h2, -, h4⟩ := K_spec (τ := τ) hv; rw [h4]; exact h2

lemma frf_not_mem {v : α} (hv : v ∉ A) : frf τ A v = v := by unfold frf; rw [if_neg hv]

lemma frf_injective : Injective (frf τ A) := by
  intro v w h
  by_cases hv : v ∈ A <;> by_cases hw : w ∈ A
  · obtain ⟨a1, a2, a3, a4⟩ := K_spec (τ := τ) hv
    obtain ⟨b1, b2, b3, b4⟩ := K_spec (τ := τ) hw
    rw [a4, b4] at h
    have key : ∀ (v w : α) (kv kw : ℕ), 1 ≤ kv → kv ≤ kw → (τ ^ kv) v = (τ ^ kw) w →
        (∀ j, 1 ≤ j → j < kw → (τ ^ j) w ∉ A) → v ∈ A → kv = kw ∧ v = w := by
      intro v w kv kw hkv hle e hmin hvA
      have e2 : v = (τ ^ (kw - kv)) w := by
        have : (τ ^ kv) v = (τ ^ kv) ((τ ^ (kw - kv)) w) := by
          rw [e, ← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle]
        exact (τ ^ kv).injective this
      by_cases hkk : kv = kw
      · subst hkk; simp at e2; exact ⟨rfl, e2⟩
      · exact absurd (e2 ▸ hvA) (hmin _ (by omega) (by omega))
    rcases le_total (K τ A v) (K τ A w) with hle | hle
    · exact (key v w _ _ a1 hle h b3 hv).2
    · exact (key w v _ _ b1 hle h.symm a3 hw).2.symm
  · rw [frf_not_mem hw] at h; exact absurd (h ▸ frf_mem hv) hw
  · rw [frf_not_mem hv] at h; exact absurd (h.symm ▸ frf_mem hw) hv
  · rwa [frf_not_mem hv, frf_not_mem hw] at h

/-- The first-return permutation. -/
noncomputable def fr (τ : Perm α) (A : Finset α) : Perm α :=
  Equiv.ofBijective (frf τ A) (Finite.injective_iff_bijective.mp frf_injective)

lemma fr_apply (v : α) : fr τ A v = frf τ A v := rfl

lemma fr_pow_mem {v : α} (hv : v ∈ A) (m : ℕ) : (fr τ A ^ m) v ∈ A := by
  induction m with
  | zero => simpa using hv
  | succ m ih => rw [pow_succ', Perm.mul_apply, fr_apply]; exact frf_mem ih

lemma fr_pow_eq {v : α} (hv : v ∈ A) (m : ℕ) : ∃ k, (fr τ A ^ m) v = (τ ^ k) v := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨-, -, -, h4⟩ := K_spec (τ := τ) (fr_pow_mem (τ := τ) hv m)
    refine ⟨K τ A ((fr τ A ^ m) v) + k, ?_⟩
    rw [pow_succ', Perm.mul_apply, fr_apply, h4, hk, ← Perm.mul_apply, ← pow_add]

lemma sc_fr {v w : α} (hv : v ∈ A) (hw : w ∈ A) :
    (fr τ A).SameCycle v w ↔ τ.SameCycle v w := by
  rw [sc_iff, sc_iff]
  constructor
  · rintro ⟨m, rfl⟩; exact (fr_pow_eq hv m).imp fun k hk => hk.symm
  · rintro ⟨k, hk⟩
    induction k using Nat.strong_induction_on generalizing v with
    | _ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact ⟨0, by simpa using hk⟩
      obtain ⟨h1, h2, h3, h4⟩ := K_spec (τ := τ) hv
      by_cases hle : K τ A v ≤ k
      · have : (τ ^ (k - K τ A v)) (frf τ A v) = w := by
          rw [h4, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle]; exact hk
        obtain ⟨m, hm⟩ := ih _ (by omega) (frf_mem hv) this
        exact ⟨m + 1, by rw [pow_succ, Perm.mul_apply, fr_apply]; exact hm⟩
      · exact absurd (hk ▸ hw) (h3 k hk0 (by omega))

/-! ## Orbits and cycle counts -/

/-- The cycle (orbit) of `v`. -/
def orb (σ : Perm α) (v : α) : Finset α := univ.filter fun w => σ.SameCycle v w

/-- Number of cycles, fixed points included. -/
def cyc (σ : Perm α) : ℕ := (univ.image (orb σ)).card

/-- Number of cycles avoiding `A`. -/
def mB (σ : Perm α) (A : Finset α) : ℕ :=
  ((univ.image (orb σ)).filter fun O => Disjoint O A).card

lemma orb_eq_iff (σ : Perm α) (v w : α) : orb σ v = orb σ w ↔ σ.SameCycle v w := by
  constructor
  · intro h
    have : w ∈ orb σ v := by rw [h]; simp [orb, Perm.SameCycle.refl]
    simpa [orb] using this
  · intro h; ext u; simp only [orb, mem_filter, mem_univ, true_and]
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

lemma mem_orb (σ : Perm α) (v w : α) : w ∈ orb σ v ↔ σ.SameCycle v w := by simp [orb, Perm.SameCycle.refl]

lemma image_meet (σ : Perm α) (A : Finset α) :
    (univ.image (orb σ)).filter (fun O => ¬ Disjoint O A) = A.image (orb σ) := by
  ext O
  simp only [mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨v, rfl⟩, hd⟩
    rw [Finset.not_disjoint_iff] at hd
    obtain ⟨w, hw1, hw2⟩ := hd
    exact ⟨w, hw2, (orb_eq_iff σ w v).2 ((mem_orb σ v w).1 hw1).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, rfl⟩, Finset.not_disjoint_iff.2 ⟨v, by simp [orb, Perm.SameCycle.refl], hv⟩⟩

lemma orb_fr_sub {v : α} (hv : v ∈ A) : orb (fr τ A) v ⊆ A := by
  intro w hw
  obtain ⟨m, rfl⟩ := (sc_iff _ _ _).1 ((mem_orb _ _ _).1 hw)
  exact fr_pow_mem hv m

lemma orb_fr_eq {v : α} (hv : v ∈ A) : orb (fr τ A) v = orb τ v ∩ A := by
  ext w
  constructor
  · intro hw
    have hwA := orb_fr_sub hv hw
    rw [mem_inter, mem_orb, ← sc_fr hv hwA]; exact ⟨(mem_orb _ _ _).1 hw, hwA⟩
  · rw [mem_inter, mem_orb, mem_orb]; rintro ⟨h1, h2⟩; exact (sc_fr hv h2).2 h1

lemma fr_fix {b : α} (hb : b ∉ A) : fr τ A b = b := frf_not_mem hb

lemma orb_fr_out {b : α} (hb : b ∉ A) : orb (fr τ A) b = {b} := by
  ext w; rw [mem_orb, mem_singleton, sc_iff]
  constructor
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, ih, fr_fix hb]
  · rintro rfl; exact ⟨0, rfl⟩

/-- `c(τ) + |Aᶜ| = c(τ_A) + (cycles of τ avoiding A)`. -/
theorem cyc_fr (τ : Perm α) (A : Finset α) : cyc τ + (univ \ A).card = cyc (fr τ A) + mB τ A := by
  have s1 := Finset.card_filter_add_card_filter_not (s := univ.image (orb τ))
    (fun O => Disjoint O A)
  have s2 := Finset.card_filter_add_card_filter_not (s := univ.image (orb (fr τ A)))
    (fun O => Disjoint O A)
  rw [image_meet] at s1 s2
  unfold cyc mB
  rw [← s1, ← s2]
  have e1 : (univ.image (orb (fr τ A))).filter (fun O => Disjoint O A) =
      (univ \ A).image (fun b => ({b} : Finset α)) := by
    ext O; simp only [mem_filter, mem_image, mem_univ, true_and, mem_sdiff]
    constructor
    · rintro ⟨⟨v, rfl⟩, hd⟩
      by_cases hv : v ∈ A
      · exact absurd hd (Finset.not_disjoint_iff.2 ⟨v, by simp [orb, Perm.SameCycle.refl], hv⟩)
      · exact ⟨v, hv, (orb_fr_out hv).symm⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, orb_fr_out hb⟩, by simpa using hb⟩
  have e2 : A.image (orb (fr τ A)) = (A.image (orb τ)).image (fun O => O ∩ A) := by
    rw [Finset.image_image]; apply Finset.image_congr; intro v hv; exact orb_fr_eq hv
  have inj : Set.InjOn (fun O : Finset α => O ∩ A) (A.image (orb τ) : Set (Finset α)) := by
    intro O1 h1 O2 h2 h
    simp only [coe_image, Set.mem_image, mem_coe] at h1 h2
    obtain ⟨v, hv, rfl⟩ := h1; obtain ⟨w, hw, rfl⟩ := h2
    have : v ∈ orb τ w ∩ A := by
      simp only at h; rw [← h]; simp [orb, hv, Perm.SameCycle.refl]
    rw [orb_eq_iff]; exact ((mem_orb _ _ _).1 (mem_inter.1 this).1).symm
  rw [e1, e2, card_image_of_injOn inj, card_image_of_injective (univ \ A) Finset.singleton_injective]
  omega

/-! ## How first returns change -/

/-- `β` moves only points of `A`. -/
def SuppIn (β : Perm α) (A : Finset α) : Prop := ∀ b, b ∉ A → β b = b

lemma SuppIn.mem {β : Perm α} {A : Finset α} (h : SuppIn β A) {a : α} (ha : a ∈ A) : β a ∈ A := by
  by_contra h'; have e := β.injective (h _ h'); rw [e] at h'; exact h' ha

lemma SuppIn.not_mem {β : Perm α} {A : Finset α} (h : SuppIn β A) {b : α} (hb : b ∉ A) :
    β b ∉ A := by rw [h b hb]; exact hb

lemma SuppIn.inv {β : Perm α} {A : Finset α} (h : SuppIn β A) : SuppIn β⁻¹ A := by
  intro b hb; rw [Perm.inv_eq_iff_eq]; exact (h b hb).symm

/-- `fr (α τ) = α · fr τ` when `α` moves only points of `A`. -/
lemma fr_mul_left {β : Perm α} (hβ : SuppIn β A) (τ : Perm α) :
    fr (β * τ) A = β * fr τ A := by
  ext v
  by_cases hv : v ∈ A
  · obtain ⟨k1, k2, k3, k4⟩ := K_spec (τ := τ) hv
    have walk : ∀ j, 1 ≤ j → j < K τ A v → ((β * τ) ^ j) v = (τ ^ j) v := by
      intro j hj1 hj2
      induction j with
      | zero => omega
      | succ j ih =>
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp only [zero_add, pow_one, Perm.mul_apply]; exact hβ _ (by simpa using k3 1 le_rfl hj2)
        · rw [pow_succ', Perm.mul_apply, ih hj (by omega), Perm.mul_apply, ← Perm.mul_apply τ,
            ← pow_succ']
          exact hβ _ (k3 _ hj1 hj2)
    have top : ((β * τ) ^ K τ A v) v = β ((τ ^ K τ A v) v) := by
      obtain ⟨j, hj⟩ : ∃ j, K τ A v = j + 1 := ⟨K τ A v - 1, by omega⟩
      rw [hj, pow_succ', Perm.mul_apply]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · rw [walk j hj0 (by omega), Perm.mul_apply, ← Perm.mul_apply τ, ← pow_succ']
    have hK : K (β * τ) A v = K τ A v := by
      apply K_eq hv k1
      · rw [top]; exact hβ.mem k2
      · intro j hj1 hj2; rw [walk j hj1 hj2]; exact k3 j hj1 hj2
    obtain ⟨-, -, -, h4⟩ := K_spec (τ := β * τ) hv
    rw [fr_apply, h4, hK, top, Perm.mul_apply, fr_apply, k4]
  · rw [fr_apply, frf_not_mem hv, Perm.mul_apply, fr_apply, frf_not_mem hv, hβ v hv]

lemma hit_congr {τ τ' : Perm α} (h : ∀ b, b ∉ A → τ' b = τ b) {w : α}
    (hex : ∃ k, (τ ^ k) w ∈ A) : hit τ' A w = hit τ A w := by
  obtain ⟨h1, h2⟩ := hitN_spec hex
  have walk : ∀ j, j ≤ hitN τ A w → (τ' ^ j) w = (τ ^ j) w := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply, ih (by omega), h _ (h2 j (by omega)), ← Perm.mul_apply,
        ← pow_succ']
  have : hitN τ' A w = hitN τ A w :=
    hitN_eq (by rw [walk _ le_rfl]; exact h1) (fun j hj => by rw [walk j hj.le]; exact h2 j hj)
  unfold hit; rw [this, walk _ le_rfl]

/-- `fr (τ · (x₁ x₂)) = fr τ · (x₁ x₂)` for `x₁, x₂ ∈ A`. -/
lemma fr_mul_swap (τ : Perm α) {x1 x2 : α} (h1 : x1 ∈ A) (h2 : x2 ∈ A) :
    fr (τ * swap x1 x2) A = fr τ A * swap x1 x2 := by
  ext v
  have hs : ∀ b, b ∉ A → (τ * swap x1 x2) b = τ b := by
    intro b hb; rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by rintro rfl; exact hb h1)
      (by rintro rfl; exact hb h2)]
  by_cases hv : v ∈ A
  · have hsv : swap x1 x2 v ∈ A := by
      rcases eq_or_ne v x1 with rfl | h1'
      · rw [swap_apply_left]; exact h2
      rcases eq_or_ne v x2 with rfl | h2'
      · rw [swap_apply_right]; exact h1
      rw [swap_apply_of_ne_of_ne h1' h2']; exact hv
    rw [fr_apply, Perm.mul_apply, fr_apply]
    unfold frf; rw [if_pos hv, if_pos hsv]
    rw [Perm.mul_apply]
    exact hit_congr hs ⟨_, by rw [exists_ret]; exact hsv⟩
  · have : swap x1 x2 v = v :=
      swap_apply_of_ne_of_ne (by rintro rfl; exact hv h1) (by rintro rfl; exact hv h2)
    rw [fr_apply, frf_not_mem hv, Perm.mul_apply, this, fr_apply, frf_not_mem hv]

lemma orb_mul_of_disjoint {β σ : Perm α} (hβ : SuppIn β A) {v : α}
    (hd : Disjoint (orb σ v) A) : orb (β * σ) v = orb σ v := by
  have hp : ∀ k, ((β * σ) ^ k) v = (σ ^ k) v := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, Perm.mul_apply, ← Perm.mul_apply σ, ← pow_succ']
      apply hβ
      exact Finset.disjoint_left.1 hd ((mem_orb _ _ _).2 ((sc_iff _ _ _).2 ⟨_, rfl⟩))
  ext w; rw [mem_orb, mem_orb, sc_iff, sc_iff]; simp only [hp]

lemma mB_mul_left {β : Perm α} (hβ : SuppIn β A) (τ : Perm α) : mB (β * τ) A = mB τ A := by
  unfold mB; congr 1
  ext O; simp only [mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨v, rfl⟩, hd⟩
    have e := orb_mul_of_disjoint (σ := β * τ) hβ.inv hd
    rw [← mul_assoc, inv_mul_cancel, one_mul] at e
    exact ⟨⟨v, e⟩, hd⟩
  · rintro ⟨⟨v, rfl⟩, hd⟩
    exact ⟨⟨v, orb_mul_of_disjoint hβ hd⟩, hd⟩

/-- `c(β τ) + |Aᶜ| = c(β · fr τ) + (cycles of τ avoiding A)` for `β` moving only `A`. -/
theorem cyc_mul (β : Perm α) (hβ : SuppIn β A) (τ : Perm α) :
    cyc (β * τ) + (univ \ A).card = cyc (β * fr τ A) + mB τ A := by
  rw [cyc_fr, fr_mul_left hβ, mB_mul_left hβ]

/-- The point before the first return. -/
lemma frf_prev {σ : Perm α} {v : α} (hv : v ∈ A) (h2 : 2 ≤ K σ A v) :
    ∃ b, b ∉ A ∧ frf σ A v = σ b := by
  obtain ⟨-, -, k3, k4⟩ := K_spec (τ := σ) hv
  refine ⟨(σ ^ (K σ A v - 1)) v, k3 _ (by omega) (by omega), ?_⟩
  rw [k4, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]

lemma K_ge_two {σ : Perm α} {v : α} (hv : v ∈ A) (h : σ v ∉ A) : 2 ≤ K σ A v := by
  obtain ⟨k1, k2, -, -⟩ := K_spec (τ := σ) hv
  by_contra h'
  have : K σ A v = 1 := by omega
  rw [this, pow_one] at k2; exact h k2

lemma K_one {σ : Perm α} {v : α} (hv : v ∈ A) (h : σ v ∈ A) : frf σ A v = σ v := by
  obtain ⟨-, -, -, k4⟩ := K_spec (τ := σ) hv
  rw [k4, K_eq hv le_rfl (by simpa using h) (fun j h1 h2 => by omega), pow_one]

/-- Exits of `A` under `Z`. -/
def exits (Z : Perm α) (A : Finset α) : Finset α := A.filter fun x => Z x ∉ A

lemma entries_card (Z : Perm α) (A : Finset α) :
    (A.filter fun y => Z⁻¹ y ∉ A).card = (exits Z A).card := by
  have s1 := Finset.card_filter_add_card_filter_not (s := A) (fun x => Z x ∈ A)
  have s2 := Finset.card_filter_add_card_filter_not (s := A) (fun y => Z⁻¹ y ∈ A)
  have e : (A.filter fun x => Z x ∈ A).card = (A.filter fun y => Z⁻¹ y ∈ A).card := by
    apply Finset.card_bij (fun x _ => Z x)
    · intro x hx; simp only [mem_filter] at hx ⊢; exact ⟨hx.2, by simpa using hx.1⟩
    · intro x _ y _ h; exact Z.injective h
    · intro y hy; simp only [mem_filter] at hy
      exact ⟨Z⁻¹ y, by simp only [mem_filter]; exact ⟨hy.2, by simpa using hy.1⟩, by simp⟩
  unfold exits; omega

/-- With at most one exit, `fr (β Z) = fr Z` for every `β` moving only points outside `A`. -/
lemma fr_mul_one_exit {β Z : Perm α} (hβ : ∀ a, a ∈ A → β a = a) (hex : (exits Z A).card ≤ 1) :
    fr (β * Z) A = fr Z A := by
  have hβB : ∀ b, b ∉ A → β b ∉ A := by
    intro b hb h; exact hb (β.injective (hβ _ h) ▸ h)
  -- uniqueness of the entry point
  have uniq : ∀ b b', b ∉ A → b' ∉ A → Z b ∈ A → Z b' ∈ A → b = b' := by
    intro b b' hb hb' hZb hZb'
    have hc := entries_card Z A
    have : Z b = Z b' := by
      apply Finset.card_le_one.1 (hc ▸ hex) <;> simp only [mem_filter] <;> simp_all
    exact Z.injective this
  ext v
  by_cases hv : v ∈ A
  · by_cases hZv : Z v ∈ A
    · rw [fr_apply, fr_apply, K_one hv (by rw [Perm.mul_apply, hβ _ hZv]; exact hZv),
        K_one hv hZv, Perm.mul_apply, hβ _ hZv]
    · obtain ⟨b, hb, e1⟩ := frf_prev hv (K_ge_two (σ := β * Z) hv
        (by rw [Perm.mul_apply]; exact hβB _ hZv))
      obtain ⟨b', hb', e2⟩ := frf_prev hv (K_ge_two (σ := Z) hv hZv)
      have m1 := frf_mem (τ := β * Z) hv
      have m2 := frf_mem (τ := Z) hv
      rw [e1, Perm.mul_apply] at m1
      have hZb : Z b ∈ A := by by_contra h; exact hβB _ h m1
      rw [e2] at m2
      rw [fr_apply, fr_apply, e1, e2, Perm.mul_apply, hβ _ hZb, uniq b b' hb hb' hZb m2]
  · rw [fr_apply, fr_apply, frf_not_mem hv, frf_not_mem hv]

end Cnt
