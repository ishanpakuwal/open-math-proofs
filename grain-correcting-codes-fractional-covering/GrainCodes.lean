import Mathlib

/-!
# Kashyap–Zémor Conjecture 3.1 on grain-correcting codes

AI-assisted proof (Claude). Main theorems: `Grain.conjecture_3_1` and `Grain.code_bound`.
Core: `Grain.key`, an injection from pairs (E, F) into pairs of admissible patterns.
-/

open Finset

namespace Grain

/-- no two consecutive elements -/
def Indep (A : Finset ℕ) : Prop := ∀ i ∈ A, i + 1 ∉ A

instance (A : Finset ℕ) : Decidable (Indep A) := by unfold Indep; infer_instance

/-- independent subsets of `S` with at most `t` elements -/
def P (t : ℕ) (S : Finset ℕ) : Finset (Finset ℕ) :=
  S.powerset.filter (fun A => Indep A ∧ A.card ≤ t)

/-- support of the derivative after a grain pattern `E ⊆ S` acts -/
def SE (n : ℕ) (S E : Finset ℕ) : Finset ℕ :=
  (range n).filter (fun i => (i ∈ S ∧ i ∉ E ∧ i - 1 ∉ E) ∨ (i - 1 ∈ E ∧ i ∉ S))

section inj
variable (S E F : Finset ℕ)

def c1 (j : ℕ) : Prop := j ∈ E ∧ j + 1 ∈ F ∧ j + 1 ∉ S ∧ j - 1 ∈ F ∧ j - 1 ∈ S
def c2 (j : ℕ) : Prop := j ∈ E ∧ j + 1 ∈ F ∧ j + 1 ∉ S ∧ ¬ (j - 1 ∈ F ∧ j - 1 ∈ S)

instance (j : ℕ) : Decidable (c1 S E F j) := by unfold c1; infer_instance
instance (j : ℕ) : Decidable (c2 S E F j) := by unfold c2; infer_instance

def E2 : Finset ℕ := E.image (fun j => if c1 S E F j then j - 1 else j)
def F2 : Finset ℕ :=
  (F.filter (fun i => ¬ c1 S E F (i - 1))).image (fun i => if c2 S E F (i - 1) then i - 1 else i)


structure Valid (n : ℕ) : Prop where
  S0 : 0 ∉ S
  Sn : ∀ i ∈ S, i < n
  ES : E ⊆ S
  EI : Indep E
  FS : F ⊆ SE n S E
  FI : Indep F

variable {S E F}

lemma Valid.memF {n : ℕ} (h : Valid S E F n) {p : ℕ} (hp : p ∈ F) :
    (p ∈ S ∧ p ∉ E ∧ p - 1 ∉ E) ∨ (p - 1 ∈ E ∧ p ∉ S) := by
  have := h.FS hp; simp only [SE, mem_filter] at this; exact this.2

lemma Valid.E0 {n : ℕ} (h : Valid S E F n) : 0 ∉ E := fun h0 => h.S0 (h.ES h0)

lemma Valid.F0 {n : ℕ} (h : Valid S E F n) : 0 ∉ F := by
  intro h0; rcases h.memF h0 with h1 | h1
  · exact h.S0 h1.1
  · exact h.E0 h1.1

lemma memE2 {n : ℕ} (h : Valid S E F n) (i : ℕ) :
    i ∈ E2 S E F ↔ (i ∈ E ∧ ¬ c1 S E F i) ∨ c1 S E F (i + 1) := by
  simp only [E2, mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases hc : c1 S E F j
    · rw [if_pos hc]; right
      have : j ≠ 0 := fun h0 => h.E0 (h0 ▸ hj)
      rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 this)]
    · rw [if_neg hc]; exact Or.inl ⟨hj, hc⟩
  · rintro (⟨hi, hc⟩ | hc)
    · exact ⟨i, hi, by rw [if_neg hc]⟩
    · exact ⟨i + 1, hc.1, by rw [if_pos hc]; rfl⟩

lemma memF2 {n : ℕ} (h : Valid S E F n) (i : ℕ) :
    i ∈ F2 S E F ↔ (i ∈ F ∧ i - 1 ∉ E) ∨ c2 S E F i := by
  simp only [F2, mem_image, mem_filter]
  constructor
  · rintro ⟨k, ⟨hk, hc1⟩, rfl⟩
    have k0 : k ≠ 0 := fun h0 => h.F0 (h0 ▸ hk)
    have kk : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 k0)
    by_cases hc : c2 S E F (k - 1)
    · rw [if_pos hc]; exact Or.inr hc
    · rw [if_neg hc]; left; refine ⟨hk, fun hE => ?_⟩
      rcases h.memF hk with h1 | h1
      · exact h1.2.2 hE
      · by_cases hh : k - 1 - 1 ∈ F ∧ k - 1 - 1 ∈ S
        · exact hc1 ⟨hE, by rw [kk]; exact hk, by rw [kk]; exact h1.2, hh.1, hh.2⟩
        · exact hc ⟨hE, by rw [kk]; exact hk, by rw [kk]; exact h1.2, hh⟩
  · rintro (⟨hi, hE⟩ | hc)
    · refine ⟨i, ⟨hi, fun hc => hE hc.1⟩, ?_⟩
      rw [if_neg (fun hc => hE hc.1)]
    · refine ⟨i + 1, ⟨hc.2.1, ?_⟩, ?_⟩
      · simp only [Nat.add_sub_cancel]; exact fun h1 => hc.2.2.2 ⟨h1.2.2.2.1, h1.2.2.2.2⟩
      · simp only [Nat.add_sub_cancel]; rw [if_pos hc]

lemma Valid.disj {n : ℕ} (h : Valid S E F n) {i : ℕ} (hi : i ∈ F) : i ∉ E := by
  rcases h.memF hi with h1 | h1
  · exact h1.2.1
  · have i0 : i ≠ 0 := fun h0 => h.F0 (h0 ▸ hi)
    have := h.EI _ h1.1
    rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 i0)] at this

lemma Valid.fix {n : ℕ} (h : Valid S E F n) {i : ℕ} (hi : i ∈ F) (hE : i - 1 ∈ E) :
    c1 S E F (i - 1) ∨ c2 S E F (i - 1) := by
  have i0 : i ≠ 0 := fun h0 => h.F0 (h0 ▸ hi)
  have kk : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 i0)
  have hiS : i ∉ S := by
    rcases h.memF hi with h1 | h1
    · exact absurd hE h1.2.2
    · exact h1.2
  by_cases hh : i - 1 - 1 ∈ F ∧ i - 1 - 1 ∈ S
  · exact Or.inl ⟨hE, by rw [kk]; exact hi, by rw [kk]; exact hiS, hh.1, hh.2⟩
  · exact Or.inr ⟨hE, by rw [kk]; exact hi, by rw [kk]; exact hiS, hh⟩

lemma key1 {n : ℕ} (h : Valid S E F n) (i : ℕ) :
    c1 S E F (i + 1) ↔ i ∈ E2 S E F ∧ i ∈ F2 S E F ∧ i + 1 ∈ S := by
  rw [memE2 h, memF2 h]
  constructor
  · intro hc
    have hiF : i ∈ F := by simpa using hc.2.2.2.1
    have hiS : i ∈ S := by simpa using hc.2.2.2.2
    refine ⟨Or.inr hc, Or.inl ⟨hiF, ?_⟩, h.ES hc.1⟩
    rcases h.memF hiF with h1 | h1
    · exact h1.2.2
    · exact absurd hiS h1.2
  · rintro ⟨h1 | h1, h2 | h2, h3⟩
    · exact absurd h1.1 (h.disj h2.1)
    · exact absurd h3 h2.2.2.1
    · exact h1
    · exact h1

lemma key2 {n : ℕ} (h : Valid S E F n) (i : ℕ) :
    c2 S E F i ↔ i ∈ E2 S E F ∧ i ∈ F2 S E F ∧ i + 1 ∉ S := by
  rw [memE2 h, memF2 h]
  constructor
  · intro hc
    exact ⟨Or.inl ⟨hc.1, fun h1 => hc.2.2.2 ⟨h1.2.2.2.1, h1.2.2.2.2⟩⟩, Or.inr hc, hc.2.2.1⟩
  · rintro ⟨h1 | h1, h2 | h2, h3⟩
    · exact absurd h1.1 (h.disj h2.1)
    · exact h2
    · exact absurd (h.ES h1.1) h3
    · exact h2

lemma c1_zero {n : ℕ} (h : Valid S E F n) : ¬ c1 S E F 0 := fun hc => h.E0 hc.1
lemma c2_zero {n : ℕ} (h : Valid S E F n) : ¬ c2 S E F 0 := fun hc => h.E0 hc.1

lemma decodeE {n : ℕ} (h : Valid S E F n) (i : ℕ) :
    i ∈ E ↔ (i ∈ E2 S E F ∧ ¬ c1 S E F (i + 1)) ∨ c1 S E F i := by
  rw [memE2 h]
  constructor
  · intro hi
    by_cases hc : c1 S E F i
    · exact Or.inr hc
    · exact Or.inl ⟨Or.inl ⟨hi, hc⟩, fun h1 => h.EI i hi h1.1⟩
  · rintro (⟨h1 | h1, h2⟩ | h1)
    · exact h1.1
    · exact absurd h1 h2
    · exact h1.1

lemma decodeF {n : ℕ} (h : Valid S E F n) (i : ℕ) :
    i ∈ F ↔ (i ∈ F2 S E F ∧ ¬ c2 S E F i) ∨ c2 S E F (i - 1) ∨ c1 S E F (i - 1) := by
  rw [memF2 h]
  constructor
  · intro hi
    by_cases hE : i - 1 ∈ E
    · rcases h.fix hi hE with h1 | h1
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h1)
    · exact Or.inl ⟨Or.inl ⟨hi, hE⟩, fun h1 => h.disj hi h1.1⟩
  · rintro (⟨h1 | h1, h2⟩ | h1 | h1)
    · exact h1.1
    · exact absurd h1 h2
    · rcases i with _ | i
      · exact absurd h1 (c2_zero h)
      · simpa using h1.2.1
    · rcases i with _ | i
      · exact absurd h1 (c1_zero h)
      · simpa using h1.2.1

lemma c1_iff {n : ℕ} (h : Valid S E F n) (i : ℕ) :
    c1 S E F i ↔ 1 ≤ i ∧ i - 1 ∈ E2 S E F ∧ i - 1 ∈ F2 S E F ∧ i ∈ S := by
  rcases i with _ | i
  · simp only [Nat.le_zero, one_ne_zero, false_and, iff_false]; exact c1_zero h
  · rw [key1 h]; simp

theorem inj {n : ℕ} {E' F' : Finset ℕ} (h : Valid S E F n) (h' : Valid S E' F' n)
    (he : E2 S E F = E2 S E' F') (hf : F2 S E F = F2 S E' F') : E = E' ∧ F = F' := by
  have h1 : ∀ i, c1 S E F i ↔ c1 S E' F' i := fun i => by rw [c1_iff h, c1_iff h', he, hf]
  have h2 : ∀ i, c2 S E F i ↔ c2 S E' F' i := fun i => by rw [key2 h, key2 h', he, hf]
  constructor
  · ext i; rw [decodeE h, decodeE h', he, h1, h1]
  · ext i; rw [decodeF h, decodeF h', hf, h2, h2, h1]

lemma E2_sub {n : ℕ} (h : Valid S E F n) : E2 S E F ⊆ S := by
  intro i hi
  rcases (memE2 h i).1 hi with h1 | h1
  · exact h.ES h1.1
  · simpa using h1.2.2.2.2

lemma E2_indep {n : ℕ} (h : Valid S E F n) : Indep (E2 S E F) := by
  intro i hi hi1
  rcases (memE2 h i).1 hi with h1 | h1 <;> rcases (memE2 h (i+1)).1 hi1 with h2 | h2
  · exact h.EI i h1.1 h2.1
  · have hF : i + 1 ∈ F := by simpa using h2.2.2.2.1
    have hS : i + 1 ∈ S := by simpa using h2.2.2.2.2
    rcases h.memF hF with h3 | h3
    · exact h3.2.2 (by simpa using h1.1)
    · exact h3.2 hS
  · exact h2.2 h1
  · exact h.EI _ h1.1 h2.1

lemma F2_sub {n : ℕ} (h : Valid S E F n) : F2 S E F ⊆ S := by
  intro i hi
  rcases (memF2 h i).1 hi with h1 | h1
  · rcases h.memF h1.1 with h2 | h2
    · exact h2.1
    · exact absurd h2.1 h1.2
  · exact h.ES h1.1

lemma F2_indep {n : ℕ} (h : Valid S E F n) : Indep (F2 S E F) := by
  intro i hi hi1
  rcases (memF2 h i).1 hi with h1 | h1 <;> rcases (memF2 h (i+1)).1 hi1 with h2 | h2
  · exact h.FI i h1.1 h2.1
  · rcases h.memF h1.1 with h3 | h3
    · exact h2.2.2.2 ⟨by simpa using h1.1, by simpa using h3.1⟩
    · exact h1.2 h3.1
  · exact (by simpa using h2.2 : i ∉ E) h1.1
  · exact h.EI i h1.1 h2.1

lemma E2_card : (E2 S E F).card ≤ E.card := card_image_le
lemma F2_card : (F2 S E F).card ≤ F.card := card_image_le.trans (card_filter_le _ _)

end inj

lemma mem_P {t : ℕ} {S A : Finset ℕ} : A ∈ P t S ↔ A ⊆ S ∧ Indep A ∧ A.card ≤ t := by
  simp [P]

/-- The counting inequality behind the conjecture: for every set `S ⊆ {1,…,n-1}`,
summing the number of admissible patterns after every admissible pattern `E`
gives at most the square of the number of admissible patterns. -/
theorem key (n t : ℕ) (S : Finset ℕ) (hS0 : 0 ∉ S) (hSn : ∀ i ∈ S, i < n) :
    ∑ E ∈ P t S, (P t (SE n S E)).card ≤ (P t S).card ^ 2 := by
  rw [← card_sigma, sq, ← card_product]
  refine card_le_card_of_injOn (fun p => (E2 S p.1 p.2, F2 S p.1 p.2)) ?_ ?_
  · rintro ⟨E, F⟩ hp
    simp only [mem_coe, mem_sigma, mem_P] at hp
    have hv : Valid S E F n := ⟨hS0, hSn, hp.1.1, hp.1.2.1, hp.2.1, hp.2.2.1⟩
    simp only [mem_coe, mem_product, mem_P]
    exact ⟨⟨E2_sub hv, E2_indep hv, E2_card.trans hp.1.2.2⟩,
      ⟨F2_sub hv, F2_indep hv, F2_card.trans hp.2.2.2⟩⟩
  · rintro ⟨E, F⟩ hp ⟨E', F'⟩ hp' heq
    simp only [mem_coe, mem_sigma, mem_P] at hp hp'
    have hv : Valid S E F n := ⟨hS0, hSn, hp.1.1, hp.1.2.1, hp.2.1, hp.2.2.1⟩
    have hv' : Valid S E' F' n := ⟨hS0, hSn, hp'.1.1, hp'.1.2.1, hp'.2.1, hp'.2.2.1⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := inj hv hv' heq.1 heq.2
    rfl

/-! ## The grain-error model of Kashyap and Zémor

Positions are numbered `0, …, n-1` (the paper uses `1, …, n`). A grain pattern is a set
`E ⊆ {1, …, n-1}` with no two consecutive elements (paper: `E ⊆ {2, …, n}`); it turns `x` into
`y` with `y j = x (j-1)` for `j ∈ E` and `y j = x j` otherwise. -/

section model
variable {n : ℕ}

/-- `x` extended by `false` past position `n-1` (only used at positions below `n`). -/
def xe (x : Fin n → Bool) (i : ℕ) : Bool := if h : i < n then x ⟨i, h⟩ else false

/-- The grain patterns `E_{n,t}`: sets `E ⊆ {1,…,n-1}`, no two consecutive, `|E| ≤ t`. -/
def patterns (n t : ℕ) : Finset (Finset ℕ) :=
  (range n).powerset.filter (fun E => 0 ∉ E ∧ Indep E ∧ E.card ≤ t)

/-- The action `φ_E` of a grain pattern. -/
def phi (E : Finset ℕ) (x : Fin n → Bool) : Fin n → Bool :=
  fun j => if j.val ∈ E then xe x (j.val - 1) else x j

/-- `Φ_t(x)`: all words obtainable from `x` by a pattern of at most `t` grains. -/
def Phi (t : ℕ) (x : Fin n → Bool) : Finset (Fin n → Bool) :=
  (patterns n t).image (fun E => phi E x)

/-- Support of the derivative sequence `x'` (run boundaries). -/
def D (x : Fin n → Bool) : Finset ℕ :=
  (range n).filter (fun i => 1 ≤ i ∧ xe x (i - 1) ≠ xe x i)

lemma D_lt (x : Fin n → Bool) : ∀ i ∈ D x, i < n := fun i hi => by
  simp only [D, mem_filter, mem_range] at hi; exact hi.1

lemma D_zero (x : Fin n → Bool) : 0 ∉ D x := by simp [D]

lemma xe_phi {E : Finset ℕ} (hE : ∀ i ∈ E, i < n) (x : Fin n → Bool) (i : ℕ) :
    xe (phi E x) i = if i ∈ E then xe x (i - 1) else xe x i := by
  by_cases hi : i < n
  · rw [show xe (phi E x) i = phi E x ⟨i, hi⟩ from dif_pos hi]
    simp only [phi]
    split_ifs
    · rfl
    · simp [xe, hi]
  · have : i ∉ E := fun h => hi (hE i h)
    rw [if_neg this]; simp [xe, hi]

lemma phi_inter {E : Finset ℕ} (h0 : 0 ∉ E) (x : Fin n → Bool) :
    phi E x = phi (E ∩ D x) x := by
  funext j
  unfold phi
  by_cases hj : j.val ∈ E
  · by_cases hd : j.val ∈ D x
    · simp [hj, hd]
    · have hj0 : j.val ≠ 0 := fun h => h0 (h ▸ hj)
      have : xe x (j.val - 1) = xe x j.val := by
        by_contra hne
        exact hd (by simp only [D, mem_filter, mem_range]; exact ⟨j.2, by omega, hne⟩)
      rw [if_pos hj, if_neg (by simp [hd]), this]; simp [xe, j.2]
  · simp [hj]

lemma P_sub_patterns (t : ℕ) (x : Fin n → Bool) : P t (D x) ⊆ patterns n t := by
  intro E hE
  rw [mem_P] at hE
  simp only [patterns, mem_filter, mem_powerset]
  exact ⟨fun i hi => mem_range.2 (D_lt x i (hE.1 hi)), fun h => D_zero x (hE.1 h), hE.2⟩

lemma Phi_eq (t : ℕ) (x : Fin n → Bool) : Phi t x = (P t (D x)).image (fun E => phi E x) := by
  ext y
  simp only [Phi, mem_image]
  constructor
  · rintro ⟨E, hE, rfl⟩
    simp only [patterns, mem_filter, mem_powerset] at hE
    refine ⟨E ∩ D x, ?_, (phi_inter hE.2.1 x).symm⟩
    rw [mem_P]
    exact ⟨inter_subset_right, fun i hi hi1 => hE.2.2.1 i (mem_inter.1 hi).1 (mem_inter.1 hi1).1,
      (card_le_card inter_subset_left).trans hE.2.2.2⟩
  · rintro ⟨E, hE, rfl⟩
    exact ⟨E, P_sub_patterns t x hE, rfl⟩

lemma phi_injOn (x : Fin n → Bool) {E E' : Finset ℕ} (hE : E ⊆ D x) (hE' : E' ⊆ D x)
    (h : phi E x = phi E' x) : E = E' := by
  have key : ∀ {A B : Finset ℕ}, A ⊆ D x → phi A x = phi B x → A ⊆ B := by
    intro A B hA hAB i hi
    have hD := hA hi
    simp only [D, mem_filter, mem_range] at hD
    have := congrFun hAB ⟨i, hD.1⟩
    simp only [phi, hi, if_true] at this
    by_contra hiB
    simp only [hiB, if_false] at this
    apply hD.2.2
    rw [this]; simp [xe, hD.1]
  exact Subset.antisymm (key hE h) (key hE' h.symm)

lemma card_Phi (t : ℕ) (x : Fin n → Bool) : (Phi t x).card = (P t (D x)).card := by
  rw [Phi_eq, card_image_of_injOn]
  intro E hE E' hE' h
  exact phi_injOn x (mem_P.1 hE).1 (mem_P.1 hE').1 h

lemma D_phi {t : ℕ} (x : Fin n → Bool) {E : Finset ℕ} (hE : E ∈ P t (D x)) :
    D (phi E x) = SE n (D x) E := by
  rw [mem_P] at hE
  have hlt : ∀ i ∈ E, i < n := fun i hi => D_lt x i (hE.1 hi)
  have h0 : 0 ∉ E := fun h => D_zero x (hE.1 h)
  ext i
  simp only [D, SE, mem_filter, mem_range, xe_phi hlt]
  constructor
  · rintro ⟨hin, hi1, hne⟩
    refine ⟨hin, ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hne ⊢
    by_cases hk1 : k + 1 ∈ E
    · have hk : k ∉ E := fun h => hE.2.1 k h hk1
      simp [hk1, hk] at hne
    · by_cases hk : k ∈ E
      · have hkD := hE.1 hk
        simp only [D, mem_filter, mem_range] at hkD
        simp only [hk1, hk, if_true, if_false] at hne
        right
        refine ⟨hk, fun hD => ?_⟩
        revert hne hkD hD
        cases xe x (k - 1) <;> cases xe x k <;> cases xe x (k + 1) <;> simp
      · simp only [hk1, hk, if_false] at hne
        left
        exact ⟨⟨hin, by omega, hne⟩, hk1, hk⟩
  · rintro ⟨hin, h⟩
    have hi1 : 1 ≤ i := by
      rcases h with h | h
      · exact h.1.2.1
      · rcases Nat.eq_zero_or_pos i with rfl | hp
        · exact absurd h.1 h0
        · exact hp
    refine ⟨hin, hi1, ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h ⊢
    rcases h with ⟨hD, hk1, hk⟩ | ⟨hk, hD⟩
    · simp only [hk1, hk, if_false]; exact hD.2.2
    · have hk1 : k + 1 ∉ E := hE.2.1 k hk
      have hkD := hE.1 hk
      simp only [D, mem_filter, mem_range] at hkD
      simp only [hk1, hk, if_true, if_false]
      have : xe x k = xe x (k + 1) := by
        by_contra hne; exact hD ⟨hin, by omega, hne⟩
      rw [← this]; exact hkD.2.2

lemma card_P_pos (t : ℕ) (S : Finset ℕ) : 0 < (P t S).card :=
  card_pos.2 ⟨∅, mem_P.2 ⟨empty_subset _, fun i h => absurd h (notMem_empty i), by simp⟩⟩

/-- **Conjecture 3.1 of Kashyap and Zémor** (arXiv:1302.6154): for all `n`, `t` and every word
`x ∈ {0,1}^n`, the weights `1/|Φ_t(y)|` sum to at least `1` over `y ∈ Φ_t(x)`. -/
theorem conjecture_3_1 (t : ℕ) (x : Fin n → Bool) :
    1 ≤ ∑ y ∈ Phi t x, (1 : ℝ) / (Phi t y).card := by
  rw [Phi_eq, sum_image (fun E hE E' hE' h => phi_injOn x (mem_P.1 hE).1 (mem_P.1 hE').1 h)]
  set s := P t (D x)
  have hc : ∀ E ∈ s, ((Phi t (phi E x)).card : ℝ) = (P t (SE n (D x) E)).card := by
    intro E hE; rw [card_Phi, D_phi x hE]
  rw [sum_congr rfl (fun E hE => by rw [hc E hE])]
  set a : Finset ℕ → ℝ := fun E => ((P t (SE n (D x) E)).card : ℝ)
  have ha : ∀ E ∈ s, 0 < a E := fun E _ => by simp only [a]; exact_mod_cast card_P_pos _ _
  have hkey : ∑ E ∈ s, a E ≤ (s.card : ℝ) ^ 2 := by
    simp only [a]; exact_mod_cast key n t (D x) (D_zero x) (D_lt x)
  have hcs : (∑ E ∈ s, (1 : ℝ)) ^ 2 ≤ (∑ E ∈ s, a E) * ∑ E ∈ s, 1 / a E :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun E hE => (ha E hE).le)
      (fun E hE => (one_div_pos.2 (ha E hE)).le)
      (fun E hE => by rw [mul_one_div_cancel (ha E hE).ne']; norm_num)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hcs
  have hN : (0 : ℝ) < s.card := by exact_mod_cast card_P_pos t (D x)
  have hT : 0 ≤ ∑ E ∈ s, 1 / a E := sum_nonneg fun E hE => (one_div_pos.2 (ha E hE)).le
  by_contra hlt
  push_neg at hlt
  have : (∑ E ∈ s, a E) * ∑ E ∈ s, 1 / a E < (s.card : ℝ) ^ 2 := by
    calc (∑ E ∈ s, a E) * ∑ E ∈ s, 1 / a E ≤ (s.card : ℝ) ^ 2 * ∑ E ∈ s, 1 / a E :=
          mul_le_mul_of_nonneg_right hkey hT
      _ < (s.card : ℝ) ^ 2 * 1 := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = _ := mul_one _
  linarith

/-- A code corrects `t` grain errors if no two distinct codewords are `t`-confusable. -/
def GrainCorrecting (t : ℕ) (C : Finset (Fin n → Bool)) : Prop :=
  ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (Phi t c) (Phi t c')

/-- **The resulting upper bound (12)**: every `t`-grain-correcting code `C` of length `n` has
`|C| ≤ ∑_x 1/|Φ_t(x)|`, so `M(n,t) ≤ ∑_x 1/|Φ_t(x)|`. -/
theorem code_bound (t : ℕ) (C : Finset (Fin n → Bool)) (hC : GrainCorrecting t C) :
    (C.card : ℝ) ≤ ∑ x : Fin n → Bool, (1 : ℝ) / (Phi t x).card := by
  calc (C.card : ℝ) = ∑ c ∈ C, (1 : ℝ) := by simp
    _ ≤ ∑ c ∈ C, ∑ y ∈ Phi t c, (1 : ℝ) / (Phi t y).card :=
        sum_le_sum fun c _ => conjecture_3_1 t c
    _ = ∑ y ∈ C.biUnion (Phi t), (1 : ℝ) / (Phi t y).card := by
        rw [sum_biUnion]
        intro c hc c' hc' hne
        exact hC c hc c' hc' hne
    _ ≤ ∑ x : Fin n → Bool, (1 : ℝ) / (Phi t x).card :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

end model
end Grain

#print axioms Grain.conjecture_3_1
#print axioms Grain.code_bound
