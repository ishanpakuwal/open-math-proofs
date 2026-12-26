import Mathlib

/-! Rupert Li, "Vincular pattern avoidance on cyclic permutations" (arXiv 2107.12353):
Conjecture 6.3 (the smallest unavoidable sets have (k-1)! elements) and Question 7.3
(for every k ≥ 4 there is a maximum avoidable set not of the form S_k ∖ [π]).

A cyclic permutation of length n is a permutation σ of Fin n, up to rotation of positions; every
notion below reads positions mod n, so it does not see the rotation. Values and positions start
at 0 instead of 1. -/

namespace CyclicPatterns
open Equiv

/-- The k cyclically consecutive entries of σ from position j on are order-isomorphic to π. -/
def OccursAt {n k : ℕ} [NeZero n] (σ : Perm (Fin n)) (π : Perm (Fin k)) (j : ℕ) : Prop :=
  ∀ a b : Fin k, π a < π b ↔ σ (Fin.ofNat n (j + a)) < σ (Fin.ofNat n (j + b))

/-- The cyclic permutation [σ] avoids every pattern in S. -/
def Avoids {n k : ℕ} [NeZero n] (σ : Perm (Fin n)) (S : Finset (Perm (Fin k))) : Prop :=
  ∀ π ∈ S, ∀ j, ¬ OccursAt σ π j

/-- S is unavoidable: no cyclic permutation of length n avoids it, for all large n. -/
def Unavoidable {k : ℕ} (S : Finset (Perm (Fin k))) : Prop :=
  ∃ N, ∀ n, N ≤ n → ∀ _ : NeZero n, ¬ ∃ σ : Perm (Fin n), Avoids σ S

variable {k : ℕ} [NeZero k]

/-- Rotation of the positions of π by j. -/
def rot (π : Perm (Fin k)) (j : Fin k) : Perm (Fin k) := (Equiv.addRight j).trans π

/-- The class [π] of the k position rotations of π. -/
def rotClass (π : Perm (Fin k)) : Finset (Perm (Fin k)) := Finset.univ.image (rot π)

omit [NeZero k] in
lemma perm_ext_lt {π ρ : Perm (Fin k)} (h : ∀ a b, π a < π b ↔ ρ a < ρ b) : π = ρ := by
  have hm : StrictMono (fun x => ρ (π.symm x)) := by
    intro x y hxy
    exact (h _ _).mp (by simpa using hxy)
  have he : (fun x => ρ (π.symm x)) = id := by
    have hr : Set.range (fun x => ρ (π.symm x)) = Set.range (id : Fin k → Fin k) := by
      rw [Set.range_id]; exact (π.symm.trans ρ).surjective.range_eq
    exact hm.range_inj strictMono_id |>.mp hr
  ext a
  have := congrFun he (π a)
  simp only [Equiv.symm_apply_apply, id] at this
  rw [this]

omit [NeZero k] in
/-- Every injective word of length k has a pattern. -/
lemma exists_pattern {α : Type*} [LinearOrder α] (f : Fin k → α) (hf : Function.Injective f) :
    ∃ π : Perm (Fin k), ∀ a b, π a < π b ↔ f a < f b := by
  have hc : (Finset.univ.image f).card = k := by simp [Finset.card_image_of_injective _ hf]
  let g := (Finset.univ.image f).orderIsoOfFin hc
  let F : Fin k → Fin k := fun a => g.symm ⟨f a, by simp⟩
  have hF : ∀ a b, F a < F b ↔ f a < f b := by
    intro a b; simp only [F, g.symm.lt_iff_lt, Subtype.mk_lt_mk]
  have hi : Function.Injective F := by
    intro a b hab
    apply hf
    have := g.symm.injective hab
    simpa using this
  exact ⟨Equiv.ofBijective F (Finite.injective_iff_bijective.mp hi), hF⟩

/-- The patterns whose smallest entry stands in position i. -/
def minAt (i : Fin k) : Finset (Perm (Fin k)) := Finset.univ.filter fun π => π i = 0

lemma card_minAt_zero : (minAt (0 : Fin k)).card = (k-1).factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k-1, by have := NeZero.ne k; omega⟩
  have : (Finset.univ : Finset (Perm (Fin m))).card = m.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [Nat.add_sub_cancel, ← this]
  symm
  refine Finset.card_bij (fun e _ => Equiv.Perm.decomposeFin.symm (0, e)) ?_ ?_ ?_
  · intro e _
    simp only [minAt, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Equiv.Perm.decomposeFin_symm_apply_zero _ _
  · intro a _ b _ h
    have := Equiv.Perm.decomposeFin.symm.injective h
    exact (Prod.ext_iff.mp this).2
  · intro π hπ
    simp only [minAt, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    refine ⟨(Equiv.Perm.decomposeFin π).2, Finset.mem_univ _, ?_⟩
    have h1 : (Equiv.Perm.decomposeFin π).1 = 0 := by
      have := Equiv.Perm.decomposeFin_symm_apply_zero (Equiv.Perm.decomposeFin π).1 (Equiv.Perm.decomposeFin π).2
      rw [Prod.mk.eta, Equiv.symm_apply_apply] at this
      exact this.symm.trans hπ
    rw [← h1, Prod.mk.eta, Equiv.symm_apply_apply]

lemma ofNat_inj {n : ℕ} [NeZero n] (hn : k ≤ n) (j : ℕ) :
    Function.Injective (fun a : Fin k => Fin.ofNat n (j + a)) := by
  intro a b h
  have h' : (j + a) % n = (j + b) % n := congrArg Fin.val h
  have h2 : (a : ℕ) ≡ b [MOD n] := Nat.ModEq.add_left_cancel' j h'
  have := Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega)
  exact Fin.ext this

/-- Theorem 6.1 of the paper: forcing a position for the smallest entry is unavoidable. -/
theorem minAt_unavoidable (i : Fin k) : Unavoidable (minAt i) := by
  refine ⟨k, fun n hn hz ⟨σ, hσ⟩ => ?_⟩
  set p := σ.symm 0 with hp
  set j := (p : ℕ) + n - i with hj
  have hjp : Fin.ofNat n (j + i) = p := by
    apply Fin.ext
    change (j + i) % n = p
    have : j + i = p + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt p.2]
  obtain ⟨π, hπ⟩ := exists_pattern (fun a : Fin k => σ (Fin.ofNat n (j + a)))
    (σ.injective.comp (ofNat_inj hn j))
  refine hσ π ?_ j hπ
  simp only [minAt, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra h0
  have h1 : π (π.symm 0) < π i := by
    rw [Equiv.apply_symm_apply]; exact Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
  have h2 := (hπ _ _).mp h1
  simp only [hjp, hp, Equiv.apply_symm_apply] at h2
  exact absurd h2 (Fin.not_lt_zero _)

lemma lex {p q x y m : ℕ} (hx : x < m) (hy : y < m) :
    p*m + x < q*m + y ↔ p < q ∨ (p = q ∧ x < y) := by
  rcases Nat.lt_trichotomy p q with h | h | h
  · have := Nat.mul_le_mul_right m h
    rw [Nat.succ_mul] at this
    constructor <;> intro <;> omega
  · subst h; constructor <;> intro <;> omega
  · have := Nat.mul_le_mul_right m h
    rw [Nat.succ_mul] at this
    constructor <;> intro <;> omega

/-- The interleaved permutation of length m*k: at position q*k + r the value is π(r)*m + q. -/
lemma interleave (π : Perm (Fin k)) (m : ℕ) [NeZero (m*k)] :
    ∃ σ : Perm (Fin (m*k)), ∀ x : Fin (m*k),
      (σ x : ℕ) = π (Fin.ofNat k x) * m + x / k := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hq : ∀ x : Fin (m*k), (x : ℕ) / k < m := fun x => Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.2 (mul_comm _ _))
  let f : Fin (m*k) → Fin (m*k) := fun x => ⟨π (Fin.ofNat k x) * m + x / k, by
    have h1 : (π (Fin.ofNat k x) : ℕ) + 1 ≤ k := (π (Fin.ofNat k x)).2
    have h2 := Nat.mul_le_mul_right m h1
    have h3 := hq x
    have h4 := mul_comm m k
    rw [Nat.succ_mul] at h2
    exact lt_of_lt_of_le (Nat.add_lt_add_left h3 _) (h2.trans h4.ge)⟩
  have hf : Function.Injective f := by
    intro x y h
    have h : (π (Fin.ofNat k x) : ℕ) * m + x / k = π (Fin.ofNat k y) * m + y / k := congrArg Fin.val h
    have hx := hq x
    have hy := hq y
    have e1 : (π (Fin.ofNat k x) : ℕ) = π (Fin.ofNat k y) := by
      rcases Nat.lt_trichotomy (π (Fin.ofNat k x) : ℕ) (π (Fin.ofNat k y)) with h1 | h1 | h1
      · exact absurd h ((lex hx hy).mpr (.inl h1)).ne
      · exact h1
      · exact absurd h.symm ((lex hy hx).mpr (.inl h1)).ne
    have e2 : (x : ℕ) / k = y / k := by rw [e1] at h; omega
    have e3 : (x : ℕ) % k = y % k := congrArg Fin.val (π.injective (Fin.ext e1))
    apply Fin.ext
    rw [← Nat.div_add_mod (x:ℕ) k, ← Nat.div_add_mod (y:ℕ) k, e2, e3]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun x => rfl⟩

/-- Proposition 7.2 of the paper. -/
theorem compl_rotClass_avoidable (π : Perm (Fin k)) : ¬ Unavoidable (rotClass π)ᶜ := by
  rintro ⟨N, hN⟩
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hz : NeZero ((N+1)*k) := ⟨by positivity⟩
  refine hN ((N+1)*k) (by nlinarith) hz ?_
  obtain ⟨σ, hσ⟩ := interleave π (N+1)
  refine ⟨σ, fun ρ hρ j hocc => ?_⟩
  rw [Finset.mem_compl] at hρ
  apply hρ
  rw [rotClass, Finset.mem_image]
  refine ⟨Fin.ofNat k j, Finset.mem_univ _, perm_ext_lt fun a b => ?_⟩
  rw [hocc a b]
  have pos : ∀ a : Fin k, Fin.ofNat k ((Fin.ofNat ((N+1)*k) (j + a) : Fin _) : ℕ) = a + Fin.ofNat k j := by
    intro a; apply Fin.ext
    simp only [Fin.ofNat, Fin.val_add]
    rw [Nat.mod_mul_left_mod]; simp [add_comm]
  have hlt : ∀ x : Fin ((N+1)*k), (x : ℕ) / k < N+1 := fun x => Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.2 (mul_comm _ _))
  have hval := fun a : Fin k => hσ (Fin.ofNat ((N+1)*k) (j + a))
  simp only [pos] at hval
  simp only [rot, Equiv.trans_apply, Equiv.coe_addRight]
  rw [Fin.lt_def, Fin.lt_def, hval a, hval b]
  have ha := hlt (Fin.ofNat ((N+1)*k) (j + a))
  have hb := hlt (Fin.ofNat ((N+1)*k) (j + b))
  rw [lex ha hb]
  constructor
  · intro h; exact .inl h
  · rintro (h | ⟨h1, h⟩)
    · exact h
    · have : a = b := by simpa using π.injective (Fin.ext h1)
      subst this; exact absurd h (lt_irrefl _)

omit [NeZero k] in
lemma Unavoidable.mono {S T : Finset (Perm (Fin k))} (h : S ⊆ T) (hS : Unavoidable S) : Unavoidable T := by
  obtain ⟨N, hN⟩ := hS
  exact ⟨N, fun n hn hz ⟨σ, hσ⟩ => hN n hn hz ⟨σ, fun π hπ => hσ π (h hπ)⟩⟩

/-- **Conjecture 6.3**: for every k ≥ 1 the smallest size of an unavoidable subset of S_k
is (k-1)!. -/
theorem conjecture_6_3 :
    IsLeast {c | ∃ S : Finset (Perm (Fin k)), Unavoidable S ∧ S.card = c} (k-1).factorial := by
  refine ⟨⟨minAt 0, minAt_unavoidable 0, card_minAt_zero⟩, ?_⟩
  rintro c ⟨S, hS, rfl⟩
  rw [← card_minAt_zero (k := k)]
  have : minAt (0 : Fin k) ⊆ S.image fun ρ => rot ρ (ρ.symm 0) := by
    intro π hπ
    simp only [minAt, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    have hmeet : ∃ ρ ∈ S, ρ ∈ rotClass π := by
      by_contra hn
      push Not at hn
      exact compl_rotClass_avoidable π (hS.mono fun ρ hρ => Finset.mem_compl.mpr (hn ρ hρ))
    obtain ⟨ρ, hρ, hc⟩ := hmeet
    rw [rotClass, Finset.mem_image] at hc
    obtain ⟨j, -, rfl⟩ := hc
    refine Finset.mem_image.mpr ⟨_, hρ, ?_⟩
    have e : (rot π j).symm 0 = -j := by
      rw [Equiv.symm_apply_eq]; simp [rot, hπ]
    rw [e]; ext a; simp [rot]
  exact (Finset.card_le_card this).trans Finset.card_image_le

lemma avoidable_card_le {S : Finset (Perm (Fin k))} (hS : ¬ Unavoidable S) :
    S.card ≤ k.factorial - k := by
  have h : ∀ i : Fin k, ∃ π, π ∈ minAt i ∧ π ∉ S := by
    intro i; by_contra hn; push Not at hn
    exact hS ((minAt_unavoidable i).mono hn)
  choose t ht1 ht2 using h
  have hi : Function.Injective t := by
    intro a b hab
    have h1 := ht1 a; have h2 := ht1 b
    simp only [minAt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [hab] at h1; exact (t b).injective (h1.trans h2.symm)
  have h3 : Finset.univ.image t ⊆ Sᶜ := by
    intro π hπ; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hπ; simp [ht2 i]
  have h4 := Finset.card_le_card h3
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin, Finset.card_compl,
    Fintype.card_perm, Fintype.card_fin] at h4
  have h5 := Finset.card_le_univ S
  rw [Fintype.card_perm, Fintype.card_fin] at h5
  omega

/-- S is a maximum avoidable set. -/
def IsMaximumAvoidable (S : Finset (Perm (Fin k))) : Prop :=
  ¬ Unavoidable S ∧ ∀ T : Finset (Perm (Fin k)), ¬ Unavoidable T → T.card ≤ S.card

/-- τ = (0, 2, 3, …, k-1, 1), i.e. the pattern 1 3 4 ⋯ k 2. -/
def tauFun (a : ℕ) (k : ℕ) : ℕ := if a = 0 then 0 else if a = k - 1 then 1 else a + 1

lemma exists_tau (hk : 4 ≤ k) : ∃ τ : Perm (Fin k), ∀ a, (τ a : ℕ) = tauFun a k := by
  let f : Fin k → Fin k := fun a => ⟨tauFun a k, by have := a.2; unfold tauFun; split_ifs <;> omega⟩
  have hf : Function.Injective f := by
    intro a b h
    have h : tauFun a k = tauFun b k := congrArg Fin.val h
    have := a.2; have := b.2
    apply Fin.ext; unfold tauFun at h; split_ifs at h <;> omega
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun a => rfl⟩

/-- The k cyclic value shifts of τ. -/
def valueShifts (τ : Perm (Fin k)) : Finset (Perm (Fin k)) :=
  Finset.univ.image fun s : Fin k => τ.trans (Equiv.addRight s)

lemma card_valueShifts (τ : Perm (Fin k)) : (valueShifts τ).card = k := by
  rw [valueShifts, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro s t h
  have := congrArg (fun e : Perm (Fin k) => e (τ.symm 0)) h
  simpa using this

lemma valueShifts_not_rotClass (hk : 4 ≤ k) (τ : Perm (Fin k)) (hτ : ∀ a, (τ a : ℕ) = tauFun a k)
    (ρ : Perm (Fin k)) : valueShifts τ ≠ rotClass ρ := by
  intro h
  have h0 : τ ∈ rotClass ρ := by
    rw [← h]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by ext a; simp⟩
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h0
  have h1 : rot τ 1 ∈ valueShifts τ := by
    rw [h]; refine Finset.mem_image.mpr ⟨j + 1, Finset.mem_univ _, ?_⟩
    rw [← hj]; ext a; simp [rot, add_assoc, add_comm]
  obtain ⟨s, -, hs⟩ := Finset.mem_image.mp h1
  have key : ∀ a : Fin k, τ a + s = τ (a + 1) := by
    intro a; have := congrArg (fun e : Perm (Fin k) => e a) hs; simpa [rot] using this
  have v1 : ((1 : Fin k) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have v2 : ((1 + 1 : Fin k) : ℕ) = 2 := by
    rw [Fin.val_add, v1, Nat.mod_eq_of_lt (by omega)]
  have t0 : τ 0 = 0 := Fin.ext (by rw [hτ]; simp [tauFun])
  have t1 : (τ 1 : ℕ) = 2 := by rw [hτ, v1]; unfold tauFun; split_ifs <;> omega
  have t2 : (τ (1+1) : ℕ) = 3 := by rw [hτ, v2]; unfold tauFun; split_ifs <;> omega
  have e0 := key 0
  rw [t0, zero_add, zero_add] at e0
  have e1 := congrArg Fin.val (key 1)
  rw [e0, Fin.val_add, t1, t2] at e1
  rcases Nat.lt_or_ge 4 k with h4 | h4
  · rw [Nat.mod_eq_of_lt (by omega)] at e1; omega
  · have : k = 4 := by omega
    subst this; norm_num at e1

/-- A purely arithmetic version of steps (ii) and (iii) of the proof: entries A + t c mod n,
0 ≤ t < k, wrap around at a threshold u in the order given by τ. -/
lemma window (hk : 4 ≤ k) (c n A : ℕ) (hc : k - 2 < c) (hn : (k-1)*c = n + (k-2)) (hA : A < n) :
    ∃ s : ℕ, s < k ∧ ∀ a b : ℕ, a < k → b < k →
      ((tauFun a k + s) % k < (tauFun b k + s) % k ↔ (A + a*c) % n < (A + b*c) % n) := by
  -- offsets
  let d : ℕ → ℕ := fun t => if t = k-1 then k-2 else t*c
  have hd1 : ∀ t < k, (A + t*c) % n = (A + d t) % n := by
    intro t ht
    by_cases h : t = k-1
    · simp only [d, h, if_true]; rw [hn, show A + (n + (k-2)) = A + (k-2) + n by ring, Nat.add_mod_right]
    · simp only [d, h, if_false]
  have hbig : (k-2)*c + c = n + (k-2) := by
    rw [← hn, ← Nat.succ_mul]; congr 1; omega
  have hd2 : ∀ t < k, d t < n := by
    intro t ht
    by_cases h : t = k-1
    · simp only [d, h, if_true]
      have : 2 * c ≤ (k-2)*c := Nat.mul_le_mul_right _ (by omega)
      omega
    · simp only [d, h, if_false]
      have : t * c ≤ (k-2)*c := Nat.mul_le_mul_right _ (by omega)
      omega
  have hmono : ∀ a b, a < k → b < k → (tauFun a k < tauFun b k → d a < d b) := by
    intro a b ha hb hab
    have hcm : ∀ x y, x < y → x*c + c ≤ y*c := by
      intro x y hxy; have := Nat.mul_le_mul_right c hxy; rwa [Nat.succ_mul] at this
    unfold tauFun at hab
    simp only [d]
    have p1 := hcm 0 b
    have p2 := hcm a b
    have p3 : a = 0 → a*c = 0 := by rintro rfl; simp
    rw [Nat.zero_mul] at p1
    split_ifs at hab ⊢ <;> omega
  have hiff : ∀ a b, a < k → b < k → (tauFun a k < tauFun b k ↔ d a < d b) := by
    intro a b ha hb
    refine ⟨hmono a b ha hb, fun h => ?_⟩
    by_contra hn'
    rcases Nat.lt_or_ge (tauFun b k) (tauFun a k) with h1 | h1
    · have := hmono b a hb ha h1; omega
    · have he : tauFun a k = tauFun b k := by omega
      have : a = b := by unfold tauFun at he; split_ifs at he <;> omega
      subst this; omega
  have ht : ∀ a < k, tauFun a k < k := by intro a ha; unfold tauFun; split_ifs <;> omega
  -- threshold
  have hex : ∃ u, ∀ t < k, A + d t < n → tauFun t k < u := ⟨k, fun t h _ => ht t h⟩
  classical
  let u := Nat.find hex
  have hu1 := Nat.find_spec hex
  have huk : u ≤ k := Nat.find_min' hex (fun t h _ => ht t h)
  have hu0 : 0 < u := by
    have := hu1 0 (by omega) (by simp only [d]; rw [ite_eq_right (by omega)]; omega)
    exact lt_of_le_of_lt (Nat.zero_le _) this
  have hu2 : ∀ t < k, tauFun t k < u → A + d t < n := by
    intro t htk htu
    by_contra hcon
    have := Nat.find_min hex htu
    apply this
    intro t' ht' hlt
    by_contra hge
    rcases Nat.lt_or_ge (tauFun t k) (tauFun t' k) with h1 | h1
    · have := (hiff t t' htk ht').mp h1; omega
    · have he : tauFun t k = tauFun t' k := by omega
      have : t = t' := by unfold tauFun at he; split_ifs at he <;> omega
      subst this; exact hcon hlt
  have m1 : ∀ x y, x < y → x % y = x := fun x y h => Nat.mod_eq_of_lt h
  have m2 : ∀ x y, y ≤ x → x < 2*y → x % y = x - y := by
    intro x y h1 h2
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
  have hv : ∀ t < k, (tauFun t k < u ∧ (A + d t) % n = A + d t ∧ A + d t < n) ∨
      (u ≤ tauFun t k ∧ (A + d t) % n = A + d t - n ∧ n ≤ A + d t) := by
    intro t htk
    rcases Nat.lt_or_ge (tauFun t k) u with h | h
    · left; exact ⟨h, m1 _ _ (hu2 t htk h), hu2 t htk h⟩
    · right
      have h' : n ≤ A + d t := by
        by_contra hcon; exact absurd (hu1 t htk (by omega)) (by change ¬ tauFun t k < u; omega)
      exact ⟨h, m2 _ _ h' (by have := hd2 t htk; omega), h'⟩
  refine ⟨if u = k then 0 else k - u, by split_ifs <;> omega, ?_⟩
  intro a b ha hb
  rw [hd1 a ha, hd1 b hb]
  have hab := hiff a b ha hb
  have da := hd2 a ha
  have db := hd2 b hb
  have ta := ht a ha
  have tb := ht b hb
  have hs : ∀ t < k, (tauFun t k + (if u = k then 0 else k - u)) % k =
      if tauFun t k < u then (if u = k then tauFun t k else tauFun t k + (k - u)) else tauFun t k - u := by
    intro t htk
    have := ht t htk
    split_ifs with h1 h2 h2
    · exact m1 _ _ (by omega)
    · omega
    · exact m1 _ _ (by omega)
    · rw [m2 _ _ (by omega) (by omega)]; omega
  rw [hs a ha, hs b hb]
  rcases hv a ha with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ <;> rcases hv b hb with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ <;>
    rw [p2, q2] <;> split_ifs <;> omega

theorem compl_valueShifts_avoidable (hk : 4 ≤ k) (τ : Perm (Fin k))
    (hτ : ∀ a, (τ a : ℕ) = tauFun a k) : ¬ Unavoidable (valueShifts τ)ᶜ := by
  rintro ⟨N, hN⟩
  -- M = (N+1)(k-2), c = M+1, n = (k-1)M+1
  set c := (N+1)*(k-2) + 1 with hc
  set n := (k-1)*((N+1)*(k-2)) + 1 with hn
  have hrel : (k-1)*c = n + (k-2) := by
    rw [hc, hn, Nat.mul_add, Nat.mul_one]; omega
  have hNn : N ≤ n := by
    have h1 : (N+1)*1 ≤ (N+1)*(k-2) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 1*((N+1)*(k-2)) ≤ (k-1)*((N+1)*(k-2)) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hz : NeZero n := ⟨by omega⟩
  have hcop : Nat.Coprime n c := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have g1 := Nat.gcd_dvd_left n c
    have g2 := Nat.gcd_dvd_right n c
    have g3 : n.gcd c ∣ k - 2 := (Nat.dvd_add_right g1).mp (hrel ▸ Dvd.dvd.mul_left g2 _)
    have g4 : n.gcd c ∣ (N+1)*(k-2) := Dvd.dvd.mul_left g3 _
    exact Nat.dvd_one.mp ((Nat.dvd_add_right g4).mp (hc ▸ g2))
  let f : Fin n → Fin n := fun x => ⟨(x * c) % n, Nat.mod_lt _ (by omega)⟩
  have hf : Function.Injective f := by
    intro x y h
    have h : (x * c) % n = (y * c) % n := congrArg Fin.val h
    have := Nat.ModEq.cancel_right_of_coprime hcop h
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this x.2 y.2)
  refine hN n hNn hz ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  intro ρ hρ j hocc
  apply Finset.mem_compl.mp hρ
  have hkc : k - 2 < c := by
    have h1 : 1*(k-2) ≤ (N+1)*(k-2) := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨s, hs, hw⟩ := window hk c n ((j*c) % n) hkc hrel (Nat.mod_lt _ (by omega))
  refine Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_univ _, perm_ext_lt fun a b => ?_⟩
  rw [hocc a b]
  have hval : ∀ a : Fin k, ((f (Fin.ofNat n (j + a)) : Fin n) : ℕ) = ((j*c) % n + a*c) % n := by
    intro a
    change ((j + a) % n * c) % n = _
    rw [Nat.mod_mul_mod, Nat.add_mul, Nat.mod_add_mod]
  have := hw a b a.2 b.2
  simp only [Equiv.ofBijective_apply, Fin.lt_def, hval, Equiv.trans_apply, Equiv.coe_addRight, Fin.val_add, hτ]
  exact this

/-- **Question 7.3**: for every k ≥ 4 there is a maximum avoidable subset of S_k that is not the
complement of a rotation class. It is the complement of the k value shifts of 1 3 4 ⋯ k 2. -/
theorem question_7_3 (hk : 4 ≤ k) : ∃ τ : Perm (Fin k), (∀ a, (τ a : ℕ) = tauFun a k) ∧
    IsMaximumAvoidable (valueShifts τ)ᶜ ∧ ∀ π : Perm (Fin k), (valueShifts τ)ᶜ ≠ (rotClass π)ᶜ := by
  obtain ⟨τ, hτ⟩ := exists_tau hk
  refine ⟨τ, hτ, ⟨compl_valueShifts_avoidable hk τ hτ, fun T hT => ?_⟩, fun π h => ?_⟩
  · rw [Finset.card_compl, card_valueShifts, Fintype.card_perm, Fintype.card_fin]
    exact avoidable_card_le hT
  · exact valueShifts_not_rotClass hk τ hτ π (compl_injective h)

end CyclicPatterns

#print axioms CyclicPatterns.conjecture_6_3
#print axioms CyclicPatterns.question_7_3
