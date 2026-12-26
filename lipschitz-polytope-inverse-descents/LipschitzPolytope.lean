import Mathlib
open Finset
open scoped Pointwise

namespace Lipschitz

/-! ### Counting weakly increasing sequences that are strict at given places -/

/-- sequences `0 ≤ s 0 ≤ … ≤ s n ≤ k`, strict at the places in `D` (place `0` is `0 ≤ s 0`) -/
def W {n : ℕ} (k : ℕ) (D : Fin (n + 1) → Prop) [DecidablePred D] : Finset (Fin (n + 1) → ℕ) :=
  {s ∈ Fintype.piFinset fun _ => range (k + 1) |
    (if D 0 then 1 else 0) ≤ s 0 ∧ ∀ i : Fin n, s i.castSucc + (if D i.succ then 1 else 0) ≤ s i.succ}

lemma mem_W {n k : ℕ} {D : Fin (n + 1) → Prop} [DecidablePred D] {s : Fin (n + 1) → ℕ} :
    s ∈ W k D ↔ (∀ i, s i ≤ k) ∧ (if D 0 then 1 else 0) ≤ s 0 ∧
      ∀ i : Fin n, s i.castSucc + (if D i.succ then 1 else 0) ≤ s i.succ := by
  simp [W, Fintype.mem_piFinset, Nat.lt_succ_iff]

lemma hockey (N c : ℕ) (hc : c ≤ N) (M : ℕ) : ∑ u ∈ range M, (u + c).choose N = (M + c).choose (N + 1) := by
  induction M with
  | zero => simp [Nat.choose_eq_zero_of_lt (show c < N + 1 by omega)]
  | succ M ih => rw [sum_range_succ, ih, show M + 1 + c = (M + c) + 1 by omega, Nat.choose_succ_succ]; ring

lemma card_W : ∀ (n k : ℕ) (D : Fin (n + 1) → Prop) [DecidablePred D],
    #(W k D) = (k + (n + 1) - #{i | D i}).choose (n + 1)
  | 0, k, D, _ => by
      have : W k D = (Finset.Icc (if D 0 then 1 else 0) k).map
          ⟨fun v (_ : Fin 1) => v, fun a b h => congrFun h 0⟩ := by
        ext s
        simp only [mem_W, mem_map, mem_Icc, Function.Embedding.coeFn_mk, IsEmpty.forall_iff, and_true]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨s 0, ⟨h2, h1 0⟩, by funext i; change s 0 = s i; rw [show i = 0 from Fin.ext (by omega)]⟩
        · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨fun _ => h2, h1⟩
      rw [this, card_map, Nat.card_Icc, card_filter, Fin.sum_univ_succ]
      simp
  | n + 1, k, D, _ => by
      set d := if D (Fin.last (n + 1)) then 1 else 0 with hd
      have hd1 : d ≤ 1 := by rw [hd]; split_ifs <;> omega
      set c := #{i : Fin (n + 1) | D i.castSucc} with hc
      have hcn : c ≤ n + 1 := by simpa using card_filter_le (univ : Finset (Fin (n + 1))) (fun i => D i.castSucc)
      have hD : #{i | D i} = c + d := by
        rw [card_filter, Fin.sum_univ_castSucc, ← card_filter]
      have hfib : ∀ v ∈ range (k + 1), #{s ∈ W k D | s (Fin.last (n + 1)) = v}
          = if d ≤ v then #(W (v - d) fun i : Fin (n + 1) => D i.castSucc) else 0 := by
        intro v hv
        have hv' := mem_range.1 hv
        split_ifs with h
        · symm
          refine card_bij (fun t _ => (Fin.snoc t v : Fin (n + 2) → ℕ)) ?_ ?_ ?_
          · intro t ht
            rw [mem_W] at ht
            rw [mem_filter, mem_W]
            refine ⟨⟨fun i => ?_, ?_, fun i => ?_⟩, by simp⟩
            · refine Fin.lastCases ?_ (fun i => ?_) i
              · simp; omega
              · have := ht.1 i; simp; omega
            · have := ht.2.1
              rwa [show (0 : Fin (n + 2)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
            · refine Fin.lastCases ?_ (fun i => ?_) i
              · have := ht.1 (Fin.last n)
                rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
                change t (Fin.last n) + d ≤ v; omega
              · have := ht.2.2 i
                rwa [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          · intro t _ t' _ e
            funext i
            have := congrFun e i.castSucc
            simpa using this
          · intro s hs
            rw [mem_filter, mem_W] at hs
            obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hs
            have hmono : Monotone s := Fin.monotone_iff_le_succ.2 fun i => (Nat.le_add_right _ _).trans (h3 i)
            refine ⟨fun i => s i.castSucc, ?_, ?_⟩
            · rw [mem_W]
              refine ⟨fun i => ?_, h2, fun i => h3 i.castSucc⟩
              have a := h3 (Fin.last n)
              rw [Fin.succ_last, h4] at a
              have b : s i.castSucc ≤ s (Fin.last n).castSucc := hmono (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))
              change s (Fin.last n).castSucc + d ≤ v at a
              omega
            · rw [← h4]; exact Fin.snoc_init_self s
        · rw [card_eq_zero, filter_eq_empty_iff]
          intro s hs h4
          have := (mem_W.1 hs).2.2 (Fin.last n)
          rw [Fin.succ_last, h4] at this
          change _ + d ≤ v at this
          omega
      rw [card_eq_sum_card_fiberwise (f := fun s => s (Fin.last (n + 1))) (t := range (k + 1))
        (fun s hs => by have := (mem_W.1 (mem_coe.1 hs)).1 (Fin.last (n + 1)); simp; omega), sum_congr rfl hfib, hD]
      simp only [card_W n, ← hc]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd1 with h0 | h0
      · rw [h0]; simp only [Nat.zero_le, if_true, Nat.sub_zero, Nat.add_zero]
        have := hockey (n + 1) (n + 1 - c) (by omega) (k + 1)
        rw [show k + (n + 1 + 1) - c = k + 1 + (n + 1 - c) by omega, ← this]
        exact sum_congr rfl fun u _ => by congr 1; omega
      · rw [h0, sum_range_succ']
        simp only [show ∀ u, 1 ≤ u + 1 from fun u => by omega, if_true, Nat.add_sub_cancel, show ¬ (1 ≤ 0) by omega, if_false,
          add_zero]
        have := hockey (n + 1) (n + 1 - c) (by omega) k
        rw [show k + (n + 1 + 1) - (c + 1) = k + (n + 1 - c) by omega, ← this]
        exact sum_congr rfl fun u _ => by congr 1; omega

/-! ### Definitions of Sanyal and Stump -/

variable {P : Type*} [Fintype P] [PartialOrder P] {n : ℕ}

/-- the Lipschitz polytope of `P`; the covers `0̂ ⋖ a` are those with `a` minimal -/
def L (P : Type*) [PartialOrder P] : Set (P → ℝ) :=
  {x | (∀ a, IsMin a → 0 ≤ x a ∧ x a ≤ 1) ∧ ∀ a b, a ⋖ b → 0 ≤ x b - x a ∧ x b - x a ≤ 1}

/-- the integer points of `k L(P)` -/
def points (P : Type*) [PartialOrder P] (k : ℕ) : Set (P → ℤ) :=
  {y | (fun a => (y a : ℝ)) ∈ (k : ℝ) • L P}

/-- `Desc τ a d`: some saturated chain `0̂ ⋖ ⋯ ⋖ a` has exactly `d` descents of `τ` -/
inductive Desc (τ : P ≃ Fin (n + 1)) : P → ℕ → Prop
  | base (a : P) : IsMin a → Desc τ a 0
  | step (a b : P) (d : ℕ) : Desc τ a d → a ⋖ b → Desc τ b (d + if τ b < τ a then 1 else 0)

/-- `τ` is descent-compatible -/
def DC (τ : P ≃ Fin (n + 1)) : Prop := ∀ a d d', Desc τ a d → Desc τ a d' → d = d'

open Classical in
/-- the number of descents along the saturated chains to `a` -/
noncomputable def des (τ : P ≃ Fin (n + 1)) (a : P) : ℕ := if h : ∃ d, Desc τ a d then h.choose else 0

/-- inverse descents, with respect to the labelling `ω` -/
def ides (ω τ : P ≃ Fin (n + 1)) : ℕ := #{i : Fin n | ω (τ.symm i.succ) < ω (τ.symm i.castSucc)}

/-- the Lipschitz descent statistic; the first summand is the place between `0̂` and `τ⁻¹(1)` -/
noncomputable def Ldes (ω τ : P ≃ Fin (n + 1)) : ℕ :=
  (if 0 < des τ (τ.symm 0) then 1 else 0) +
  #{i : Fin n | des τ (τ.symm i.castSucc) < des τ (τ.symm i.succ) ∨
    (des τ (τ.symm i.castSucc) = des τ (τ.symm i.succ) ∧ ω (τ.symm i.succ) < ω (τ.symm i.castSucc))}

/-! ### Descent-compatible labellings -/

lemma cover_below {b : P} (h : ¬ IsMin b) : ∃ a, a ⋖ b := by
  obtain ⟨a, ha⟩ := not_isMin_iff.1 h
  obtain ⟨c, _, hc⟩ := exists_le_covBy_of_lt ha
  exact ⟨c, hc⟩

lemma poset_induction {p : P → Prop} (h0 : ∀ a, IsMin a → p a) (h1 : ∀ a b, a ⋖ b → p a → p b) (a : P) : p a := by
  induction a using WellFoundedLT.induction with
  | ind b ih =>
    by_cases h : IsMin b
    · exact h0 b h
    · obtain ⟨a, ha⟩ := cover_below h
      exact h1 a b ha (ih a ha.lt)

lemma exists_desc (τ : P ≃ Fin (n + 1)) (a : P) : ∃ d, Desc τ a d :=
  poset_induction (p := fun a => ∃ d, Desc τ a d) (fun a h => ⟨0, .base a h⟩)
    (fun a b h ⟨d, hd⟩ => ⟨_, .step a b d hd h⟩) a

lemma des_spec (τ : P ≃ Fin (n + 1)) (a : P) : Desc τ a (des τ a) := by
  unfold des; rw [dif_pos (exists_desc τ a)]; exact (exists_desc τ a).choose_spec

/-- the recursion for the number of descents -/
def Rec (τ : P ≃ Fin (n + 1)) (q : P → ℕ) : Prop :=
  (∀ a, IsMin a → q a = 0) ∧ ∀ a b, a ⋖ b → q b = q a + if τ b < τ a then 1 else 0

lemma rec_des {τ : P ≃ Fin (n + 1)} (h : DC τ) : Rec τ (des τ) :=
  ⟨fun a ha => h a _ _ (des_spec τ a) (.base a ha),
   fun a b hab => h b _ _ (des_spec τ b) (.step a b _ (des_spec τ a) hab)⟩

lemma dc_of_rec {τ : P ≃ Fin (n + 1)} {q : P → ℕ} (h : Rec τ q) : DC τ ∧ des τ = q := by
  have key : ∀ a d, Desc τ a d → d = q a := by
    intro a d hd
    induction hd with
    | base a ha => exact (h.1 a ha).symm
    | step a b d _ hab ih => rw [h.2 a b hab, ih]
  exact ⟨fun a d d' h1 h2 => (key a d h1).trans (key a d' h2).symm, funext fun a => key a _ (des_spec τ a)⟩

/-! ### Integer points -/

lemma mem_points (k : ℕ) (y : P → ℤ) : y ∈ points P k ↔
    (∀ a, IsMin a → 0 ≤ y a ∧ y a ≤ k) ∧ ∀ a b, a ⋖ b → 0 ≤ y b - y a ∧ y b - y a ≤ k := by
  unfold points L
  rw [Set.mem_setOf_eq, Set.mem_smul_set]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, hx⟩
    have hx' : ∀ a, (y a : ℝ) = k * x a := fun a => (congrFun hx a).symm
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨fun a ha => ?_, fun a b hab => ?_⟩
    · obtain ⟨u, v⟩ := h1 a ha
      constructor
      · have : (0 : ℝ) ≤ y a := by rw [hx']; positivity
        exact_mod_cast this
      · have : (y a : ℝ) ≤ k := by rw [hx']; nlinarith
        exact_mod_cast this
    · obtain ⟨u, v⟩ := h2 a b hab
      constructor
      · have : (0 : ℝ) ≤ y b - y a := by rw [hx', hx', ← mul_sub]; positivity
        exact_mod_cast this
      · have : (y b : ℝ) - y a ≤ k := by rw [hx', hx', ← mul_sub]; nlinarith
        exact_mod_cast this
  · rintro ⟨h1, h2⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : ∀ a, y a = 0 := poset_induction (fun a ha => by have := h1 a ha; push_cast at this; omega)
        (fun a b hab ha => by have := h2 a b hab; push_cast at this; omega)
      refine ⟨0, ⟨fun a _ => by simp, fun a b _ => by simp⟩, ?_⟩
      funext a; simp [h0]
    · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      refine ⟨fun a => y a / k, ⟨fun a ha => ?_, fun a b hab => ?_⟩, ?_⟩
      · obtain ⟨u, v⟩ := h1 a ha
        have u' : (0 : ℝ) ≤ y a := by exact_mod_cast u
        have v' : (y a : ℝ) ≤ k := by exact_mod_cast v
        exact ⟨by positivity, (div_le_one hk').2 v'⟩
      · obtain ⟨u, v⟩ := h2 a b hab
        have u' : (0 : ℝ) ≤ y b - y a := by exact_mod_cast u
        have v' : (y b : ℝ) - y a ≤ k := by exact_mod_cast v
        rw [← sub_div]
        exact ⟨by positivity, (div_le_one hk').2 v'⟩
      · funext a; simp [hk'.ne', mul_div_cancel₀]

/-! ### Sorting -/

/-- sorting key: first `r`, then larger `w` first, then the label -/
def key (ω : P ≃ Fin (n + 1)) (w r : P → ℕ) (a : P) : ℕ ×ₗ ℕᵒᵈ ×ₗ Fin (n + 1) :=
  toLex (r a, toLex (OrderDual.toDual (w a), ω a))

lemma key_lt (ω : P ≃ Fin (n + 1)) (w r : P → ℕ) (a b : P) : key ω w r a < key ω w r b ↔
    r a < r b ∨ (r a = r b ∧ (w b < w a ∨ (w a = w b ∧ ω a < ω b))) := by
  simp only [key, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual, OrderDual.toDual_inj]

lemma key_inj (ω : P ≃ Fin (n + 1)) (w r : P → ℕ) : Function.Injective (key ω w r) := by
  intro a b h
  simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact h.2.2

/-- `τ` lists `P` by increasing key -/
def Sorts (ω : P ≃ Fin (n + 1)) (w r : P → ℕ) (τ : P ≃ Fin (n + 1)) : Prop :=
  ∀ a b, τ a < τ b ↔ key ω w r a < key ω w r b

lemma exists_sorts (ω : P ≃ Fin (n + 1)) (w r : P → ℕ) : ∃ τ, Sorts ω w r τ := by
  let f : Fin (n + 1) → _ := key ω w r ∘ ω.symm
  have hf : StrictMono (f ∘ Tuple.sort f) :=
    (Tuple.monotone_sort f).strictMono_of_injective
      (((key_inj ω w r).comp ω.symm.injective).comp (Tuple.sort f).injective)
  refine ⟨ω.trans (Tuple.sort f).symm, fun a b => ?_⟩
  have := hf.lt_iff_lt (a := (Tuple.sort f).symm (ω a)) (b := (Tuple.sort f).symm (ω b))
  simpa [f] using this.symm

lemma sorts_unique {ω : P ≃ Fin (n + 1)} {w r : P → ℕ} {τ τ' : P ≃ Fin (n + 1)} (h : Sorts ω w r τ)
    (h' : Sorts ω w r τ') : τ = τ' := by
  let e : Fin (n + 1) ≃o Fin (n + 1) := (τ.symm.trans τ').toOrderIso
    (fun i j hij => by
      rcases hij.lt_or_eq with hl | rfl
      · exact ((h' _ _).2 ((h _ _).1 (by simpa using hl))).le
      · exact le_rfl)
    (fun i j hij => by
      rcases hij.lt_or_eq with hl | rfl
      · exact ((h _ _).2 ((h' _ _).1 (by simpa using hl))).le
      · exact le_rfl)
  have he : e = OrderIso.refl _ := Subsingleton.elim _ _
  ext a
  have := congrArg (fun g : Fin (n + 1) ≃o Fin (n + 1) => g (τ a)) he
  have h2 : τ' (τ.symm (τ a)) = τ a := this
  rw [Equiv.symm_apply_apply] at h2
  rw [h2]

/-- places where the sorted sequence has to be strict -/
def D (ω τ : P ≃ Fin (n + 1)) (w : P → ℕ) : Fin (n + 1) → Prop :=
  Fin.cases (0 < w (τ.symm 0)) fun i => w (τ.symm i.castSucc) < w (τ.symm i.succ) ∨
    (w (τ.symm i.castSucc) = w (τ.symm i.succ) ∧ ω (τ.symm i.succ) < ω (τ.symm i.castSucc))

instance (ω τ : P ≃ Fin (n + 1)) (w : P → ℕ) : DecidablePred (D ω τ w) := fun i => by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact inferInstanceAs (Decidable (0 < w (τ.symm 0)))
  · exact inferInstanceAs (Decidable (w (τ.symm i.castSucc) < w (τ.symm i.succ) ∨
      (w (τ.symm i.castSucc) = w (τ.symm i.succ) ∧ ω (τ.symm i.succ) < ω (τ.symm i.castSucc))))

lemma mem_W_iff (ω τ : P ≃ Fin (n + 1)) (w r : P → ℕ) (k : ℕ) :
    (fun i => r (τ.symm i)) ∈ W k (D ω τ w) ↔
      (∀ a, r a ≤ k) ∧ (∀ a, r a = 0 → w a = 0) ∧ Sorts ω w r τ := by
  have hD0 : D ω τ w 0 ↔ 0 < w (τ.symm 0) := Iff.rfl
  have hDs : ∀ i : Fin n, D ω τ w i.succ ↔ w (τ.symm i.castSucc) < w (τ.symm i.succ) ∨
    (w (τ.symm i.castSucc) = w (τ.symm i.succ) ∧ ω (τ.symm i.succ) < ω (τ.symm i.castSucc)) := fun i => Iff.rfl
  have hs : (∀ i : Fin n, r (τ.symm i.castSucc) + (if D ω τ w i.succ then 1 else 0) ≤ r (τ.symm i.succ)) ↔
      Sorts ω w r τ := by
    have e1 : ∀ i : Fin n, r (τ.symm i.castSucc) + (if D ω τ w i.succ then 1 else 0) ≤ r (τ.symm i.succ) ↔
        key ω w r (τ.symm i.castSucc) < key ω w r (τ.symm i.succ) := by
      intro i
      rw [key_lt]
      have hne : ω (τ.symm i.castSucc) ≠ ω (τ.symm i.succ) := by
        simp [Fin.ext_iff]
      have := lt_or_gt_of_ne hne
      by_cases hd : D ω τ w i.succ
      · rw [if_pos hd]; rw [hDs] at hd; omega
      · rw [if_neg hd]; rw [hDs] at hd; omega
    simp only [e1]
    rw [← Fin.strictMono_iff_lt_succ (f := fun i => key ω w r (τ.symm i))]
    constructor
    · intro h a b
      have := h.lt_iff_lt (a := τ a) (b := τ b)
      simpa using this.symm
    · intro h i j hij
      exact (h _ _).1 (by simpa using hij)
  rw [mem_W, hs]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a => by simpa using h1 (τ a), fun a ha => ?_, h3⟩
    have hle : (0 : Fin (n + 1)) ≤ τ a := Fin.zero_le _
    have hk : ¬ key ω w r a < key ω w r (τ.symm 0) := by
      rw [← h3]; simp
    rw [key_lt] at hk
    split_ifs at h2 with hd
    · omega
    · rw [hD0] at hd; omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => h1 _, ?_, h3⟩
    split_ifs with hd
    · rw [hD0] at hd
      have := h2 (τ.symm 0)
      omega
    · omega

/-! ### The two digit expansions -/

/-- `(q, r)` are the digits of `y`; `ε = 0`: ordinary division by `k + 1`;
`ε = 1`: division by `k` with remainder in `1, …, k` (and `0 = 0 · k + 0`) -/
def Digits (ε k : ℕ) (y : ℤ) (q r : ℕ) : Prop :=
  y = ((k : ℤ) + 1 - ε) * q + r ∧ r ≤ k ∧ (r = 0 → ε * q = 0)

lemma digits_exists {ε k : ℕ} (hε : ε ≤ 1) {y : ℤ} (hy : 0 ≤ y) (hk : k = 0 → y = 0) : ∃ q r, Digits ε k y q r := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hε with rfl | rfl
  · refine ⟨(y / (k + 1)).toNat, (y % (k + 1)).toNat, ?_, ?_, by simp⟩
    · have a := Int.ediv_nonneg hy (show (0 : ℤ) ≤ k + 1 by omega)
      have b := Int.emod_nonneg y (show (k : ℤ) + 1 ≠ 0 by omega)
      rw [Int.toNat_of_nonneg a, Int.toNat_of_nonneg b]
      have := Int.mul_ediv_add_emod y (k + 1)
      push_cast; linarith
    · have := Int.emod_lt_of_pos y (show (0 : ℤ) < k + 1 by omega)
      omega
  · by_cases h0 : y = 0
    · exact ⟨0, 0, by simp [h0], by omega, by simp⟩
    · have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => h0 (hk h)
      have a := Int.ediv_nonneg (show 0 ≤ y - 1 by omega) (show (0 : ℤ) ≤ k by omega)
      have b := Int.emod_nonneg (y - 1) (show (k : ℤ) ≠ 0 by omega)
      have c := Int.emod_lt_of_pos (y - 1) (show (0 : ℤ) < k by omega)
      refine ⟨((y - 1) / k).toNat, ((y - 1) % k).toNat + 1, ?_, by omega, by omega⟩
      push_cast
      rw [Int.toNat_of_nonneg a, Int.toNat_of_nonneg b]
      have := Int.mul_ediv_add_emod (y - 1) k
      linarith

/-- `y_b - y_a` lies in `[0, k]` exactly when the quotient steps up by one if the remainder drops -/
lemma digits_step {ε k : ℕ} (hε : ε ≤ 1) {y y' : ℤ} {q r q' r' : ℕ} (h : Digits ε k y q r) (h' : Digits ε k y' q' r') :
    (0 ≤ y' - y ∧ y' - y ≤ k) ↔
      q' = q + if (r' < r ∨ (r' = r ∧ ε * q < ε * q')) then 1 else 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have hd : y' - y = ((k : ℤ) + 1 - ε) * ((q' : ℤ) - q) + (r' - r) := by rw [h1, h1']; ring
  rw [hd]
  have hm : (0 : ℤ) ≤ (k : ℤ) + 1 - ε := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hε with rfl | rfl
  · simp only [zero_mul, lt_irrefl, and_false, or_false, Nat.cast_zero, sub_zero]
    constructor
    · rintro ⟨u, v⟩
      have a : (q' : ℤ) - q ≤ 1 := by by_contra hc; nlinarith
      have b : (0 : ℤ) ≤ (q' : ℤ) - q := by by_contra hc; nlinarith
      obtain h | h : (q' : ℤ) - q = 0 ∨ (q' : ℤ) - q = 1 := by omega
      · rw [h] at u v; split_ifs <;> omega
      · rw [h] at u v; split_ifs <;> omega
    · intro h
      split_ifs at h with hc
      · rw [h]; push_cast; constructor <;> ring_nf <;> omega
      · rw [h]; push_cast; constructor <;> ring_nf <;> omega
  · simp only [one_mul] at h3 h3' ⊢
    rw [show ((k : ℤ) + 1 - ((1 : ℕ) : ℤ)) = k by push_cast; ring]
    constructor
    · rintro ⟨u, v⟩
      have a : (q' : ℤ) - q ≤ 1 := by
        by_contra hc
        have hr : r' ≠ 0 := fun h0 => by have := h3' h0; omega
        have h5 := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ (q' : ℤ) - q by omega) (show (0 : ℤ) ≤ k by omega)
        have h6 : (1 : ℤ) ≤ r' := by omega
        have h7 : (r : ℤ) ≤ k := by omega
        linarith
      have b : (0 : ℤ) ≤ (q' : ℤ) - q := by
        by_contra hc
        have hr : r ≠ 0 := fun h0 => by have := h3 h0; omega
        have h5 := mul_le_mul_of_nonneg_left (show (q' : ℤ) - q ≤ -1 by omega) (show (0 : ℤ) ≤ k by omega)
        have h6 : (1 : ℤ) ≤ r := by omega
        have h7 : (r' : ℤ) ≤ k := by omega
        linarith
      obtain h | h : (q' : ℤ) - q = 0 ∨ (q' : ℤ) - q = 1 := by omega
      · rw [h] at u v; split_ifs <;> omega
      · rw [h] at u v; split_ifs <;> omega
    · intro h
      split_ifs at h with hc
      · rw [h]; push_cast; constructor <;> ring_nf <;> omega
      · rw [h]; push_cast; constructor <;> ring_nf <;> omega

lemma digits_zero (ε k : ℕ) : Digits ε k 0 0 0 := ⟨by simp, by omega, by simp⟩

lemma digits_first {ε k : ℕ} (hε : ε ≤ 1) {y : ℤ} {q r : ℕ} (h : Digits ε k y q r) : (0 ≤ y ∧ y ≤ k) ↔ q = 0 := by
  have := digits_step hε (digits_zero ε k) h
  rw [sub_zero] at this
  rw [this]
  obtain ⟨h1, h2, h3⟩ := h
  simp only [mul_zero, zero_add, not_lt_zero', false_or]
  split_ifs with hc
  · have := h3 hc.1; omega
  · rfl

lemma digits_unique {ε k : ℕ} (hε : ε ≤ 1) {y : ℤ} {q r q' r' : ℕ} (h : Digits ε k y q r) (h' : Digits ε k y q' r') :
    q = q' ∧ r = r' := by
  have a := (digits_step hε h h').1 (by simp)
  have b := (digits_step hε h' h).1 (by simp)
  have hq : q = q' := by split_ifs at a b <;> omega
  refine ⟨hq, ?_⟩
  have := h.1.symm.trans h'.1
  rw [hq] at this
  omega

/-! ### The count of integer points -/

variable [DecidableEq P]

/-- number of forced strict places, for `ε = 0` and `ε = 1` -/
noncomputable def stat (ε : ℕ) (ω τ : P ≃ Fin (n + 1)) : ℕ := #{i | D ω τ (fun a => ε * des τ a) i}

open Classical in
theorem ehrhart (ω : P ≃ Fin (n + 1)) (hω : StrictMono ω) {ε : ℕ} (hε : ε ≤ 1) (k : ℕ) :
    (points P k).ncard = ∑ τ : P ≃ Fin (n + 1) with DC τ, (k + (n + 1) - stat ε ω τ).choose (n + 1) := by
  let S : Finset (Σ _ : P ≃ Fin (n + 1), (Fin (n + 1) → ℕ)) :=
    ({τ : P ≃ Fin (n + 1) | DC τ} : Finset _).sigma fun τ => W k (D ω τ fun a => ε * des τ a)
  let f : (Σ _ : P ≃ Fin (n + 1), (Fin (n + 1) → ℕ)) → P → ℤ :=
    fun x a => ((k : ℤ) + 1 - ε) * des x.1 a + x.2 (x.1 a)
  have hS : ∀ x ∈ S, DC x.1 ∧ (∀ a, Digits ε k (f x a) (des x.1 a) (x.2 (x.1 a))) ∧
      Sorts ω (fun a => ε * des x.1 a) (fun a => x.2 (x.1 a)) x.1 := by
    rintro ⟨τ, s⟩ hx
    simp only [S, mem_sigma, mem_filter, mem_univ, true_and] at hx
    obtain ⟨h1, h2⟩ := hx
    have := (mem_W_iff ω τ (fun a => ε * des τ a) (fun a => s (τ a)) k).1 (by simpa using h2)
    exact ⟨h1, fun a => ⟨rfl, this.1 a, this.2.1 a⟩, this.2.2⟩
  have himg : points P k = f '' (S : Set _) := by
    ext y
    constructor
    · intro hy
      rw [mem_points] at hy
      have hnn : ∀ a, 0 ≤ y a := poset_induction (fun a ha => (hy.1 a ha).1)
        (fun a b hab ha => by have := hy.2 a b hab; omega)
      have hz : k = 0 → ∀ a, y a = 0 := fun hk => poset_induction
        (fun a ha => by have := hy.1 a ha; rw [hk] at this; push_cast at this; omega)
        (fun a b hab ha => by have := hy.2 a b hab; rw [hk] at this; push_cast at this; omega)
      choose q r hqr using fun a => digits_exists hε (hnn a) (fun hk => hz hk a)
      obtain ⟨τ, hτ⟩ := exists_sorts ω (fun a => ε * q a) r
      have hrec : Rec τ q := by
        refine ⟨fun a ha => (digits_first hε (hqr a)).1 (hy.1 a ha), fun a b hab => ?_⟩
        rw [(digits_step hε (hqr a) (hqr b)).1 (hy.2 a b hab)]
        have h1 : ω a < ω b := hω hab.lt
        have : (τ b < τ a) ↔ (r b < r a ∨ (r b = r a ∧ ε * q a < ε * q b)) := by
          rw [hτ, key_lt]
          have := h1.not_gt
          tauto
        simp only [this]
      obtain ⟨hdc, hdes⟩ := dc_of_rec hrec
      refine ⟨⟨τ, fun i => r (τ.symm i)⟩, ?_, ?_⟩
      · simp only [S, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and]
        refine ⟨hdc, ?_⟩
        rw [mem_W_iff, hdes]
        exact ⟨fun a => (hqr a).2.1, fun a => (hqr a).2.2, hτ⟩
      · funext a
        simp only [f, hdes, Equiv.symm_apply_apply]
        exact (hqr a).1.symm
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hS x (mem_coe.1 hx)
      have hrec := rec_des h1
      rw [mem_points]
      refine ⟨fun a ha => (digits_first hε (h2 a)).2 (hrec.1 a ha), fun a b hab => ?_⟩
      rw [digits_step hε (h2 a) (h2 b), hrec.2 a b hab]
      have h4 : ω a < ω b := hω hab.lt
      have h5 := h3 b a
      rw [key_lt] at h5
      have h6 := h4.not_gt
      have : (x.1 b < x.1 a) ↔ (x.2 (x.1 b) < x.2 (x.1 a) ∨ (x.2 (x.1 b) = x.2 (x.1 a)
          ∧ ε * des x.1 a < ε * des x.1 b)) := by tauto
      have h7 := hrec.2 a b hab
      rw [← h7]
      simp only [this] at h7
      exact h7
  have hinj : Set.InjOn f (S : Set _) := by
    rintro ⟨τ, s⟩ hx ⟨τ', s'⟩ hx' he
    obtain ⟨h1, h2, h3⟩ := hS _ (mem_coe.1 hx)
    obtain ⟨h1', h2', h3'⟩ := hS _ (mem_coe.1 hx')
    simp only at h1 h2 h3 h1' h2' h3'
    have h4 : ∀ a, des τ a = des τ' a ∧ s (τ a) = s' (τ' a) := fun a =>
      digits_unique hε (h2 a) (by rw [congrFun he a]; exact h2' a)
    have h5 : τ = τ' := by
      refine sorts_unique h3 ?_
      simp only [fun a => (h4 a).1, fun a => (h4 a).2]
      exact h3'
    subst h5
    have : s = s' := by funext i; simpa using (h4 (τ.symm i)).2
    rw [this]
  rw [himg, hinj.ncard_image, Set.ncard_coe_finset, card_sigma]
  exact sum_congr rfl fun τ _ => card_W n k _

lemma stat_zero (ω τ : P ≃ Fin (n + 1)) : stat 0 ω τ = ides ω τ := by
  unfold stat ides
  rw [card_filter, Fin.sum_univ_succ, card_filter]
  simp [D]

lemma stat_one (ω τ : P ≃ Fin (n + 1)) : stat 1 ω τ = Ldes ω τ := by
  unfold stat Ldes
  rw [card_filter, Fin.sum_univ_succ, card_filter]
  simp [D]

/-! ### Generating functions -/

open PowerSeries in
lemma series (n d : ℕ) (hd : d ≤ n + 1) :
    (PowerSeries.mk fun k => (((k + (n + 1) - d).choose (n + 1) : ℕ) : ℤ)) * (1 - PowerSeries.X) ^ (n + 2) = PowerSeries.X ^ d := by
  have h : (PowerSeries.mk fun k => (((k + (n + 1) - d).choose (n + 1) : ℕ) : ℤ))
      = PowerSeries.X ^ d * (PowerSeries.invOneSubPow ℤ (n + 2) : PowerSeries ℤ) := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ (by omega)]
    split_ifs with hk
    · rw [PowerSeries.coeff_mk]; congr 2; omega
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; rfl
  rw [h, mul_assoc]
  have := (PowerSeries.invOneSubPow ℤ (n + 2)).mul_inv
  rw [← Units.inv_eq_val_inv, PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at this
  rw [this, mul_one]

lemma card_le (p : Fin (n + 1) → Prop) [DecidablePred p] : #{i | p i} ≤ n + 1 := by
  simpa using card_filter_le (univ : Finset (Fin (n + 1))) p

open Classical in
lemma hstar_aux (ω : P ≃ Fin (n + 1)) (hω : StrictMono ω) {ε : ℕ} (hε : ε ≤ 1) :
    (PowerSeries.mk fun k => ((points P k).ncard : ℤ)) * (1 - PowerSeries.X) ^ (n + 2)
      = ((∑ τ : P ≃ Fin (n + 1) with DC τ, Polynomial.X ^ stat ε ω τ : Polynomial ℤ) : PowerSeries ℤ) := by
  have : (PowerSeries.mk fun k => ((points P k).ncard : ℤ))
      = ∑ τ : P ≃ Fin (n + 1) with DC τ, PowerSeries.mk fun k => (((k + (n + 1) - stat ε ω τ).choose (n + 1) : ℕ) : ℤ) := by
    ext k
    rw [PowerSeries.coeff_mk, ehrhart ω hω hε k, map_sum]
    push_cast
    exact sum_congr rfl fun τ _ => by rw [PowerSeries.coeff_mk]
  rw [this, sum_mul, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [series n (stat ε ω τ) (card_le _)]
  simp

open Classical in
/-- The h*-polynomial of `L(P)`, that is, the numerator of its Ehrhart series, counts
descent-compatible labellings by inverse descents. -/
theorem hstar_ides (ω : P ≃ Fin (n + 1)) (hω : StrictMono ω) :
    (PowerSeries.mk fun k => ((points P k).ncard : ℤ)) * (1 - PowerSeries.X) ^ (n + 2)
      = ((∑ τ : P ≃ Fin (n + 1) with DC τ, Polynomial.X ^ ides ω τ : Polynomial ℤ) : PowerSeries ℤ) := by
  simpa only [stat_zero] using hstar_aux ω hω (ε := 0) (by omega)

open Classical in
/-- Theorem 3.7 of Sanyal and Stump -/
theorem hstar_Ldes (ω : P ≃ Fin (n + 1)) (hω : StrictMono ω) :
    (PowerSeries.mk fun k => ((points P k).ncard : ℤ)) * (1 - PowerSeries.X) ^ (n + 2)
      = ((∑ τ : P ≃ Fin (n + 1) with DC τ, Polynomial.X ^ Ldes ω τ : Polynomial ℤ) : PowerSeries ℤ) := by
  simpa only [stat_one] using hstar_aux ω hω (ε := 1) (by omega)

open Classical in
/-- **Conjecture 3.12 of Sanyal and Stump.** -/
theorem conjecture (ω : P ≃ Fin (n + 1)) (hω : StrictMono ω) :
    (∑ τ : P ≃ Fin (n + 1) with DC τ, Polynomial.X ^ Ldes ω τ : Polynomial ℤ)
      = ∑ τ : P ≃ Fin (n + 1) with DC τ, Polynomial.X ^ ides ω τ :=
  Polynomial.coe_injective ℤ ((hstar_Ldes ω hω).symm.trans (hstar_ides ω hω))

end Lipschitz
#print axioms Lipschitz.hstar_ides
#print axioms Lipschitz.hstar_Ldes
#print axioms Lipschitz.conjecture
