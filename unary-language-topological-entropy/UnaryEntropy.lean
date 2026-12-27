import Mathlib

/-!
# Every value in [0, 1] is the topological entropy of a unary language

Conjecture 3.11 of F. Starke, "Exploring the topological entropy of formal languages"
(arXiv 1801.07321, Theoret. Comput. Sci. 2021).
-/

open Filter Topology

namespace UnaryEntropy

/-- `Θ_n(L)`: `u` and `v` are related if no word `w` of length at most `n` separates them. -/
def theta {α : Type*} (L : Set (List α)) (n : ℕ) : Setoid (List α) where
  r u v := ∀ w : List α, w.length ≤ n → (u ++ w ∈ L ↔ v ++ w ∈ L)
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h w hw => (h w hw).symm,
    fun h k w hw => (h w hw).trans (k w hw)⟩

/-- `ind Θ_n(L)`: the number of classes of `Θ_n(L)`. -/
noncomputable def ind {α : Type*} (L : Set (List α)) (n : ℕ) : ℕ :=
  Nat.card (Quotient (theta L n))

/-- The topological entropy `η(L) = limsup log₂ (ind Θ_n(L)) / n`, as an extended real. -/
noncomputable def entropy {α : Type*} (L : Set (List α)) : EReal :=
  limsup (fun n : ℕ => ((Real.logb 2 (ind L n) / n : ℝ) : EReal)) atTop

/-! ### Unary languages as infinite binary words -/

/-- the factor of length `N` of `x` at position `i` -/
def factor (x : ℕ → Bool) (N i : ℕ) : Fin N → Bool := fun j => x (i + j)

/-- the unary language with characteristic sequence `x` -/
def lang (α : Type*) (x : ℕ → Bool) : Set (List α) := {w | x w.length = true}

lemma exists_lang {α : Type*} [Unique α] (L : Set (List α)) : ∃ x, L = lang α x := by
  classical
  refine ⟨fun n => decide (List.replicate n (default : α) ∈ L), ?_⟩
  ext w
  have : w = List.replicate w.length default :=
    List.eq_replicate_iff.2 ⟨rfl, fun b _ => Subsingleton.elim _ _⟩
  simp only [lang, Set.mem_ofPred_eq, decide_eq_true_eq]
  rw [← this]

lemma ind_lang (α : Type*) [Unique α] (x : ℕ → Bool) (n : ℕ) :
    ind (lang α x) n = Nat.card (Set.range (factor x (n + 1))) := by
  let F : List α → (Fin (n + 1) → Bool) := fun w => factor x (n + 1) w.length
  have hF : theta (lang α x) n = Setoid.ker F := by
    ext u v
    rw [Setoid.ker_def]
    constructor
    · intro h
      funext j
      have := h (List.replicate j default) (by simpa using Nat.lt_succ_iff.1 j.2)
      simp only [lang, Set.mem_ofPred_eq, List.length_append, List.length_replicate] at this
      exact Bool.eq_iff_iff.2 this
    · intro h w hw
      have := congrFun h ⟨w.length, Nat.lt_succ_of_le hw⟩
      simp only [F, factor] at this
      simp only [lang, Set.mem_ofPred_eq, List.length_append, this]
  have hr : Set.range F = Set.range (factor x (n + 1)) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨List.replicate i default, by simp [F]⟩
  rw [ind, hF, Nat.card_congr (Setoid.quotientKerEquivRange F), hr]

/-! ### Counting -/

lemma card_range_le {β γ δ : Type*} [Fintype γ] (f : β → δ) (g : β → γ)
    (h : ∀ i i', g i = g i' → f i = f i') : Nat.card (Set.range f) ≤ Fintype.card γ := by
  classical
  have hs : ∀ z : Set.range f, ∃ i, f i = z := fun z => z.2
  choose s hs using hs
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun z => g (s z)) fun z z' hz => ?_
  exact Subtype.ext (by rw [← hs z, ← hs z']; exact h _ _ hz)

/-! ### The word -/

/-- a binary word with `2 ^ m` different factors of each length `m` -/
def y (q : ℕ) : Bool := (Nat.log 2 q).testBit (q - 2 ^ Nat.log 2 q)

/-- position of the factor of `y` that spells the `m` binary digits of `c` -/
def pos (m c : ℕ) : ℕ := 2 ^ (2 ^ m + c)

lemma y_pos {m c j : ℕ} (hj : j < m) : y (pos m c + j) = c.testBit j := by
  have h1 : j < 2 ^ (2 ^ m + c) := by
    calc j < m := hj
      _ < 2 ^ m := Nat.lt_two_pow_self
      _ ≤ 2 ^ m + c := Nat.le_add_right _ _
      _ < _ := Nat.lt_two_pow_self
  have h2 : Nat.log 2 (pos m c + j) = 2 ^ m + c := by
    rw [Nat.log_eq_iff (by left; positivity)]
    unfold pos
    constructor
    · omega
    · rw [pow_succ]; omega
  unfold y
  rw [h2]
  unfold pos
  rw [Nat.add_sub_cancel_left, Nat.testBit_two_pow_add_gt hj]

variable (h : ℝ)

/-- number of free positions before `i` -/
noncomputable def b (i : ℕ) : ℕ := ⌊(i : ℝ) * h⌋₊

/-- the word: letters of `y` at the free positions, `0` elsewhere -/
noncomputable def x (i : ℕ) : Bool := decide (b h (i + 1) = b h i + 1) && y (b h i)

/-- carries -/
noncomputable def carry (N i : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun j => 1 ≤ Int.fract ((i : ℝ) * h) + Int.fract ((j : ℝ) * h)

variable {h}

lemma b_add (h0 : 0 ≤ h) {N i j : ℕ} (hj : j ≤ N) :
    b h (i + j) = b h i + b h j + if j ∈ carry h N i then 1 else 0 := by
  have hi : 0 ≤ (i : ℝ) * h := by positivity
  have hj' : 0 ≤ (j : ℝ) * h := by positivity
  have e : ((i + j : ℕ) : ℝ) * h = i * h + j * h := by push_cast; ring
  have key : (⌊(i : ℝ) * h + j * h⌋ : ℤ) = ⌊(i : ℝ) * h⌋ + ⌊(j : ℝ) * h⌋ +
      if j ∈ carry h N i then 1 else 0 := by
    have a1 := Int.fract_add_floor ((i : ℝ) * h)
    have a2 := Int.fract_add_floor ((j : ℝ) * h)
    have b1 := Int.fract_lt_one ((i : ℝ) * h)
    have b2 := Int.fract_lt_one ((j : ℝ) * h)
    have c1 := Int.fract_nonneg ((i : ℝ) * h)
    have c2 := Int.fract_nonneg ((j : ℝ) * h)
    rw [Int.floor_eq_iff]
    by_cases hc : j ∈ carry h N i
    · have := (Finset.mem_filter.1 hc).2
      rw [ite_eq_left hc]; push_cast; constructor <;> linarith
    · have : ¬ 1 ≤ Int.fract ((i : ℝ) * h) + Int.fract ((j : ℝ) * h) := fun hh =>
        hc (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hh⟩)
      rw [ite_eq_right hc]; push_cast; push Not at this; constructor <;> linarith
  unfold b
  rw [e]
  zify
  rw [Int.natCast_floor_eq_floor (by positivity), Int.natCast_floor_eq_floor hi,
    Int.natCast_floor_eq_floor hj', key]

lemma carry_eq {N i i' : ℕ} (hc : (carry h N i).card = (carry h N i').card) :
    carry h N i = carry h N i' := by
  rcases le_total (Int.fract ((i : ℝ) * h)) (Int.fract ((i' : ℝ) * h)) with hl | hl
  · refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) hc.ge
    rw [carry, Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, by linarith [hj.2]⟩
  · refine (Finset.eq_of_subset_of_card_le (fun j hj => ?_) hc.le).symm
    rw [carry, Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, by linarith [hj.2]⟩

lemma carry_card (N i : ℕ) : (carry h N i).card < N + 2 := by
  have := Finset.card_filter_le (Finset.range (N + 1))
    fun j => 1 ≤ Int.fract ((i : ℝ) * h) + Int.fract ((j : ℝ) * h)
  rw [Finset.card_range] at this
  unfold carry; omega

/-- the relative number of free positions, determined by the carries -/
lemma b_diff (h0 : 0 ≤ h) {N i i' j : ℕ} (hj : j ≤ N)
    (hc : (carry h N i).card = (carry h N i').card) :
    b h (i + j) + b h i' = b h (i' + j) + b h i := by
  rw [b_add h0 hj, b_add (i := i') h0 hj, carry_eq hc]; ring

lemma b_mono (h0 : 0 ≤ h) : Monotone (b h) := fun i j hij => by
  unfold b; gcongr

lemma b_succ (h0 : 0 ≤ h) (h1 : h ≤ 1) (i : ℕ) : b h (i + 1) ≤ b h i + 1 := by
  unfold b
  rw [← Nat.floor_add_one (by positivity)]
  apply Nat.floor_le_floor
  push_cast; nlinarith

/-- upper bound for the number of factors -/
lemma upper (h0 : 0 ≤ h) (N : ℕ) :
    Nat.card (Set.range (factor (x h) N)) ≤ (N + 2) * 2 ^ (b h N + 1) := by
  let g : ℕ → Fin (N + 2) × (Fin (b h N + 1) → Bool) :=
    fun i => (⟨_, carry_card (h := h) N i⟩, factor y (b h N + 1) (b h i))
  have := card_range_le (factor (x h) N) g ?_
  · simpa using this
  intro i i' hg
  have hc : (carry h N i).card = (carry h N i').card := congrArg Fin.val (congrArg Prod.fst hg)
  have hy : factor y (b h N + 1) (b h i) = factor y (b h N + 1) (b h i') := congrArg Prod.snd hg
  funext j
  have e1 := b_diff h0 (Nat.le_of_lt j.2) hc
  have e2 := b_diff h0 (Nat.succ_le_of_lt j.2) hc
  have e3 := b_mono h0 (Nat.le_add_right i j)
  have e4 := b_mono h0 (Nat.succ_le_of_lt j.2)
  have e5 := b_add (i := i) h0 (Nat.succ_le_of_lt j.2)
  have e6 := b_mono h0 (Nat.le_add_right i' j)
  have hs : (if (j : ℕ).succ ∈ carry h N i then 1 else 0) ≤ 1 := by split_ifs <;> omega
  simp only [factor, x]
  simp only [Nat.succ_eq_add_one, ← add_assoc] at e2 e4 e5 hs
  by_cases hd : b h (i + j + 1) = b h (i + j) + 1
  · have hd' : b h (i' + j + 1) = b h (i' + j) + 1 := by omega
    have := congrFun hy ⟨b h (i + j) - b h i, by omega⟩
    simp only [factor] at this
    rw [show b h i + (b h (i + j) - b h i) = b h (i + j) by omega,
      show b h i' + (b h (i + j) - b h i) = b h (i' + j) by omega] at this
    simp [hd, hd', this]
  · have hd' : ¬ b h (i' + j + 1) = b h (i' + j) + 1 := by omega
    simp [hd, hd']

lemma exists_b (h0 : 0 < h) (h1 : h ≤ 1) (q : ℕ) : ∃ i, b h i = q := by
  refine ⟨⌈(q : ℝ) / h⌉₊, ?_⟩
  unfold b
  rw [Nat.floor_eq_iff (by positivity)]
  have a := Nat.le_ceil ((q : ℝ) / h)
  have c := Nat.ceil_lt_add_one (show 0 ≤ (q : ℝ) / h by positivity)
  have e : (q : ℝ) / h * h = q := by field_simp
  constructor
  · nlinarith
  · nlinarith

lemma exists_step (h0 : 0 ≤ h) (h1 : h ≤ 1) (i N k : ℕ) (hk : b h i + k < b h (i + N)) :
    ∃ j < N, b h (i + j) = b h i + k ∧ b h (i + j + 1) = b h i + k + 1 := by
  induction N with
  | zero => simp at hk
  | succ N ih =>
    by_cases hN : b h i + k < b h (i + N)
    · obtain ⟨j, hj, hh⟩ := ih hN
      exact ⟨j, by omega, hh⟩
    · have := b_succ h0 h1 (i + N)
      rw [← add_assoc] at hk
      exact ⟨N, by omega, by omega, by omega⟩

/-- lower bound for the number of factors -/
lemma lower (h0 : 0 < h) (h1 : h ≤ 1) (N : ℕ) :
    2 ^ b h N ≤ (N + 2) * Nat.card (Set.range (factor (x h) N)) := by
  choose p hp using exists_b h0 h1
  let G : Fin (2 ^ b h N) → Fin (N + 2) × Set.range (factor (x h) N) :=
    fun c => (⟨_, carry_card (h := h) N (p (pos (b h N) c))⟩, ⟨_, p (pos (b h N) c), rfl⟩)
  have hG : Function.Injective G := by
    intro c c' hcc
    have hc := congrArg Fin.val (congrArg Prod.fst hcc)
    have hf := congrArg Subtype.val (congrArg Prod.snd hcc)
    simp only [G] at hc hf
    apply Fin.ext
    refine Nat.eq_of_testBit_eq fun k => ?_
    by_cases hk : k < b h N
    · rw [← y_pos (c := c) hk, ← y_pos (c := c') hk]
      set i := p (pos (b h N) c) with hi
      set i' := p (pos (b h N) c') with hi'
      have q1 : b h i = pos (b h N) c := hp _
      have q2 : b h i' = pos (b h N) c' := hp _
      rw [← q1, ← q2]
      have := b_add (i := i) h0.le (le_refl N)
      obtain ⟨j, hj, s1, s2⟩ := exists_step h0.le h1 i N k (by omega)
      have e1 := b_diff h0.le hj.le hc
      have e2 := b_diff h0.le (Nat.succ_le_of_lt hj) hc
      simp only [Nat.succ_eq_add_one, ← add_assoc] at e2
      have := congrFun hf ⟨j, hj⟩
      simp only [factor, x] at this
      rw [s1, s2, show b h (i' + j) = b h i' + k by omega,
        show b h (i' + j + 1) = b h i' + k + 1 by omega] at this
      simpa using this
    · rw [Nat.testBit_lt_two_pow, Nat.testBit_lt_two_pow]
      · exact c'.2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      · exact c.2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := Nat.card_le_card_of_injective G hG
  simpa [Nat.card_prod] using this

/-! ### The entropy -/

lemma card_pos (z : ℕ → Bool) (N : ℕ) : 0 < Nat.card (Set.range (factor z N)) := by
  have : Nonempty (Set.range (factor z N)) := ⟨⟨_, 0, rfl⟩⟩
  exact Nat.card_pos

lemma tendsto_log : Tendsto (fun n : ℕ => Real.logb 2 (n + 3 : ℝ) / n) atTop (𝓝 0) := by
  have a : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have a' : Tendsto (fun n : ℕ => ((n : ℝ) + 3)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have c : Tendsto (fun n : ℕ => 1 + 3 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 3)
  have := ((a.comp a').mul c).div_const (Real.log 2)
  simp only [zero_mul, zero_div] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, Real.logb]
  field_simp

lemma entropy_lang (α : Type*) [Unique α] (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    entropy (lang α (x h)) = (h : EReal) := by
  apply Tendsto.limsup_eq
  refine (continuous_coe_real_ereal.tendsto h).comp ?_
  have key : ∀ n : ℕ, (n + 1) * h - 1 - Real.logb 2 (n + 3 : ℝ) ≤
      Real.logb 2 (ind (lang α (x h)) n) ∧
      Real.logb 2 (ind (lang α (x h)) n) ≤ (n + 1) * h + 1 + Real.logb 2 (n + 3 : ℝ) := by
    intro n
    rw [ind_lang]
    set K := Nat.card (Set.range (factor (x h) (n + 1))) with hK
    have Kpos : (0 : ℝ) < K := by exact_mod_cast card_pos (x h) (n + 1)
    have n3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have fl : (b h (n + 1) : ℝ) ≤ (n + 1) * h := by
      have := Nat.floor_le (show 0 ≤ ((n + 1 : ℕ) : ℝ) * h by positivity)
      unfold b; push_cast at this ⊢; exact this
    have fl' : (n + 1) * h - 1 ≤ (b h (n + 1) : ℝ) := by
      have := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * h)
      unfold b; push_cast at this ⊢; linarith
    constructor
    · rcases h0.eq_or_lt with rfl | hpos
      · have : 0 ≤ Real.logb 2 (K : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast card_pos (x 0) (n + 1))
        have : 0 ≤ Real.logb 2 ((n : ℝ) + 3) := Real.logb_nonneg (by norm_num) (by linarith)
        linarith
      · have := lower hpos h1 (n + 1)
        have H : (2 : ℝ) ^ (b h (n + 1)) ≤ ((n : ℝ) + 3) * K := by
          have : ((2 ^ b h (n + 1) : ℕ) : ℝ) ≤ ((n + 1 + 2) * K : ℕ) := by exact_mod_cast this
          push_cast at this; linarith
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) H
        rw [Real.logb_mul n3.ne' Kpos.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          at this
        linarith
    · have := upper h0 (n + 1)
      have H : (K : ℝ) ≤ ((n : ℝ) + 3) * 2 ^ (b h (n + 1) + 1) := by
        have : (K : ℝ) ≤ ((n + 1 + 2) * 2 ^ (b h (n + 1) + 1) : ℕ) := by exact_mod_cast this
        push_cast at this ⊢; linarith
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) Kpos H
      rw [Real.logb_mul n3.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        at this
      push_cast at this
      linarith
  have c1 : Tendsto (fun n : ℕ => h + (h - 1) / n - Real.logb 2 (n + 3 : ℝ) / n) atTop (𝓝 h) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (h - 1))).sub
      tendsto_log
  have c2 : Tendsto (fun n : ℕ => h + (h + 1) / n + Real.logb 2 (n + 3 : ℝ) / n) atTop (𝓝 h) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (h + 1))).add
      tendsto_log
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' c1 c2 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn']
    have := (key n).1
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    have := (key n).2
    field_simp
    linarith

/-- Theorem 3.9 of the paper: a unary language has entropy between `0` and `1`. -/
lemma entropy_mem {α : Type*} [Unique α] (L : Set (List α)) : entropy L ∈ Set.Icc 0 1 := by
  obtain ⟨z, rfl⟩ := exists_lang L
  have hpos : ∀ n, 1 ≤ ind (lang α z) n := fun n => by rw [ind_lang]; exact card_pos z _
  constructor
  · refine le_limsup_of_frequently_le (Eventually.frequently (Eventually.of_forall fun n => ?_))
    have : 0 ≤ Real.logb 2 (ind (lang α z) n) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos n)
    exact_mod_cast div_nonneg this (Nat.cast_nonneg n)
  · have t : Tendsto (fun n : ℕ => ((1 + 1 / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 ((1 : ℝ) : EReal)) := by
      refine (continuous_coe_real_ereal.tendsto 1).comp ?_
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    refine le_trans (limsup_le_limsup ?_) t.limsup_eq.le
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [EReal.coe_le_coe_iff, div_le_iff₀ hn']
    have hle : ind (lang α z) n ≤ 2 ^ (n + 1) := by
      rw [ind_lang]
      simpa using card_range_le (factor z (n + 1)) (factor z (n + 1)) fun _ _ h => h
    have : ((ind (lang α z) n : ℕ) : ℝ) ≤ 2 ^ (n + 1) := by exact_mod_cast hle
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by exact_mod_cast hpos n) this
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
    push_cast at this
    field_simp
    linarith

/-- **Conjecture 3.11** (Starke): over a one-letter alphabet the entropy function takes values in
`[0, 1]` and maps the set of all languages onto `[0, 1]`. -/
theorem conjecture_3_11 (α : Type*) [Unique α] :
    Set.range (entropy : Set (List α) → EReal) = Set.Icc 0 1 := by
  ext r
  constructor
  · rintro ⟨L, rfl⟩; exact entropy_mem L
  · rintro ⟨h0, h1⟩
    have hb : r ≠ ⊥ := fun e => by simp [e] at h0
    have ht : r ≠ ⊤ := fun e => absurd (e ▸ h1) (not_le.2 (EReal.coe_lt_top 1))
    lift r to ℝ using ⟨ht, hb⟩
    exact ⟨_, entropy_lang α (by exact_mod_cast h0) (by exact_mod_cast h1)⟩

end UnaryEntropy

#print axioms UnaryEntropy.conjecture_3_11
