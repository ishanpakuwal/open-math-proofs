import Mathlib

/-!
# β-shifts: basic facts about orbits, windows of digits, and patterns

`gT β x = {β x}` is the β-transformation, `orb β x k = gT^k x`, and `dig β y = ⌊β y⌋`.
-/

namespace BP

noncomputable def gT (β x : ℝ) : ℝ := Int.fract (β * x)

noncomputable def dig (β y : ℝ) : ℕ := ⌊β * y⌋₊

noncomputable def orb (β x : ℝ) (k : ℕ) : ℝ := (gT β)^[k] x

/-- A permutation `π` of `Fin n` is realised at `β` if some `x ∈ [0,1)` has its first `n`
orbit points in the relative order `π`. -/
def Allowed (β : ℝ) {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ ∀ i j : Fin n, orb β x i < orb β x j ↔ π i < π j

/-- Elizalde's `B(π)`: the infimum of the `β > 1` at which `π` is realised. -/
noncomputable def Bplus {n : ℕ} (π : Equiv.Perm (Fin n)) : ℝ :=
  sInf {β : ℝ | 1 < β ∧ Allowed β π}

lemma orb_zero (β x : ℝ) : orb β x 0 = x := rfl

lemma orb_succ (β x : ℝ) (k : ℕ) : orb β x (k + 1) = gT β (orb β x k) := by
  unfold orb; rw [Function.iterate_succ_apply']

lemma orb_add (β x : ℝ) (a b : ℕ) : orb β x (a + b) = orb β (orb β x a) b := by
  unfold orb; rw [add_comm, Function.iterate_add_apply]

lemma orb_nonneg {β x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ orb β x k := by
  cases k with
  | zero => exact hx
  | succ k => rw [orb_succ]; exact Int.fract_nonneg _

lemma orb_lt_one {β x : ℝ} (hx : x < 1) (k : ℕ) : orb β x k < 1 := by
  cases k with
  | zero => exact hx
  | succ k => rw [orb_succ]; exact Int.fract_lt_one _

lemma step {β y : ℝ} (hβ : 0 ≤ β) (hy : 0 ≤ y) : β * y = (dig β y : ℝ) + gT β y := by
  have h0 : 0 ≤ β * y := mul_nonneg hβ hy
  unfold dig gT
  have : ((⌊β * y⌋₊ : ℕ) : ℝ) = ((⌊β * y⌋ : ℤ) : ℝ) := by
    rw [← Int.natCast_floor_eq_floor h0]; norm_cast
  rw [this, Int.floor_add_fract]

lemma orb_step {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) (k : ℕ) :
    β * orb β x k = (dig β (orb β x k) : ℝ) + orb β x (k + 1) := by
  rw [orb_succ]; exact step hβ (orb_nonneg hx k)

lemma dig_mono {β y y' : ℝ} (hβ : 0 ≤ β) (h : y ≤ y') : dig β y ≤ dig β y' :=
  Nat.floor_le_floor (mul_le_mul_of_nonneg_left h hβ)

lemma lt_of_dig_lt {β y y' : ℝ} (hβ : 0 ≤ β) (h : dig β y < dig β y') : y < y' := by
  by_contra hc; push Not at hc
  have := dig_mono hβ hc; omega

/-- First-difference comparison along one orbit. -/
lemma lex_lt {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) :
    ∀ r i j : ℕ, (∀ s < r, dig β (orb β x (i + s)) = dig β (orb β x (j + s))) →
      dig β (orb β x (i + r)) < dig β (orb β x (j + r)) → orb β x i < orb β x j := by
  intro r
  induction r with
  | zero => intro i j _ h; simpa using lt_of_dig_lt hβ.le h
  | succ r ih =>
    intro i j hs h
    have h1 : orb β x (i + 1) < orb β x (j + 1) := by
      apply ih (i + 1) (j + 1)
      · intro s hs'; have := hs (s + 1) (by omega)
        rw [show i + 1 + s = i + (s + 1) by omega, show j + 1 + s = j + (s + 1) by omega]; exact this
      · rw [show i + 1 + r = i + (r + 1) by omega, show j + 1 + r = j + (r + 1) by omega]; exact h
    have h0 := hs 0 (by omega)
    simp only [add_zero] at h0
    have ei := orb_step hβ.le hx i
    have ej := orb_step hβ.le hx j
    have : β * orb β x i < β * orb β x j := by rw [ei, ej, h0]; linarith
    exact lt_of_mul_lt_mul_left this hβ.le

/-! ## Windows of digits -/

/-- `V β f s len z = Σ_{k<len} f (s+k) β^{-(k+1)} + β^{-len} z`. -/
noncomputable def V (β : ℝ) (f : ℕ → ℕ) : ℕ → ℕ → ℝ → ℝ
  | _, 0, z => z
  | s, len + 1, z => ((f s : ℝ) + V β f (s + 1) len z) / β

lemma V_zero (β : ℝ) (f : ℕ → ℕ) (s : ℕ) (z : ℝ) : V β f s 0 z = z := rfl

lemma V_succ (β : ℝ) (f : ℕ → ℕ) (s len : ℕ) (z : ℝ) :
    V β f s (len + 1) z = ((f s : ℝ) + V β f (s + 1) len z) / β := rfl

lemma V_orbit {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) :
    ∀ len s, orb β x s = V β (fun k => dig β (orb β x k)) s len (orb β x (s + len)) := by
  intro len
  induction len with
  | zero => intro s; rfl
  | succ len ih =>
    intro s
    rw [V_succ, ← show s + 1 + len = s + (len + 1) by omega, ← ih (s + 1)]
    have := orb_step hβ.le hx s
    field_simp; linarith

lemma V_split (β : ℝ) (f : ℕ → ℕ) :
    ∀ a b s z, V β f s (a + b) z = V β f s a (V β f (s + a) b z) := by
  intro a
  induction a with
  | zero => intro b s z; simp [V_zero]
  | succ a ih =>
    intro b s z
    rw [show a + 1 + b = (a + b) + 1 by omega, V_succ, V_succ, ih,
      show s + 1 + a = s + (a + 1) by omega]

lemma V_nonneg {β : ℝ} (hβ : 0 < β) (f : ℕ → ℕ) :
    ∀ len s {z : ℝ}, 0 ≤ z → 0 ≤ V β f s len z := by
  intro len
  induction len with
  | zero => intro s z hz; exact hz
  | succ len ih =>
    intro s z hz; rw [V_succ]
    exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (ih _ hz)) hβ.le

lemma V_mono {β : ℝ} (hβ : 0 < β) (f g : ℕ → ℕ) :
    ∀ len s {z z' : ℝ}, (∀ k, s ≤ k → k < s + len → f k ≤ g k) → z ≤ z' →
      V β f s len z ≤ V β g s len z' := by
  intro len
  induction len with
  | zero => intro s z z' _ hz; exact hz
  | succ len ih =>
    intro s z z' hfg hz; rw [V_succ, V_succ]
    apply div_le_div_of_nonneg_right _ hβ.le
    have h1 : (f s : ℝ) ≤ g s := by exact_mod_cast hfg s le_rfl (by omega)
    have h2 := ih (s + 1) (fun k hk hk' => hfg k (by omega) (by omega)) hz
    linarith

lemma V_strictMono_tail {β : ℝ} (hβ : 0 < β) (f : ℕ → ℕ) :
    ∀ len s {z z' : ℝ}, z < z' → V β f s len z < V β f s len z' := by
  intro len
  induction len with
  | zero => intro s z z' hz; exact hz
  | succ len ih =>
    intro s z z' hz; rw [V_succ, V_succ]
    apply div_lt_div_of_pos_right _ hβ
    linarith [ih (s + 1) hz]

lemma V_affine {β : ℝ} (hβ : 0 < β) (f : ℕ → ℕ) :
    ∀ len s z, V β f s len z = V β f s len 0 + z / β ^ len := by
  intro len
  induction len with
  | zero => intro s z; simp [V_zero]
  | succ len ih =>
    intro s z; rw [V_succ, V_succ, ih]
    field_simp; ring

lemma V_anti {β β' : ℝ} (hβ : 0 < β) (hbb : β ≤ β') (f : ℕ → ℕ) :
    ∀ len s {z : ℝ}, 0 ≤ z → V β' f s len z ≤ V β f s len z := by
  intro len
  induction len with
  | zero => intro s z _; exact le_rfl
  | succ len ih =>
    intro s z hz; rw [V_succ, V_succ]
    have hβ' : 0 < β' := lt_of_lt_of_le hβ hbb
    have h1 := ih (s + 1) hz
    have h2 : 0 ≤ (f s : ℝ) + V β f (s + 1) len z :=
      add_nonneg (Nat.cast_nonneg _) (V_nonneg hβ f len _ hz)
    calc ((f s : ℝ) + V β' f (s + 1) len z) / β' ≤ ((f s : ℝ) + V β f (s + 1) len z) / β' :=
          div_le_div_of_nonneg_right (by linarith) hβ'.le
      _ ≤ ((f s : ℝ) + V β f (s + 1) len z) / β := div_le_div_of_nonneg_left h2 hβ hbb

lemma V_anti_strict {β β' : ℝ} (hβ : 0 < β) (hbb : β < β') (f : ℕ → ℕ) (len s : ℕ) {z : ℝ}
    (hz : 0 ≤ z) (hf : 1 ≤ f s) : V β' f s (len + 1) z < V β f s (len + 1) z := by
  rw [V_succ, V_succ]
  have hβ' : 0 < β' := lt_trans hβ hbb
  have h1 := V_anti hβ hbb.le f len (s + 1) hz
  have h2 : 0 < (f s : ℝ) + V β f (s + 1) len z := by
    have : (1 : ℝ) ≤ f s := by exact_mod_cast hf
    linarith [V_nonneg hβ f len (s + 1) hz]
  calc ((f s : ℝ) + V β' f (s + 1) len z) / β' ≤ ((f s : ℝ) + V β f (s + 1) len z) / β' :=
        div_le_div_of_nonneg_right (by linarith) hβ'.le
    _ < ((f s : ℝ) + V β f (s + 1) len z) / β := div_lt_div_of_pos_left h2 hβ hbb

/-- Realising a window: if every suffix value of the window lies in `[0,1)`, the orbit of
`V β f 0 N z` runs through the suffix values and has digits `f`. -/
lemma window_orbit {β : ℝ} (hβ : 0 < β) (f : ℕ → ℕ) (N : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hlt : ∀ k ≤ N, V β f k (N - k) z < 1) :
    ∀ k ≤ N, orb β (V β f 0 N z) k = V β f k (N - k) z := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [orb_succ, ih (by omega)]
    have e : N - k = (N - (k + 1)) + 1 := by omega
    rw [e, V_succ]
    unfold gT
    rw [show β * (((f k : ℝ) + V β f (k + 1) (N - (k + 1)) z) / β)
        = (f k : ℝ) + V β f (k + 1) (N - (k + 1)) z by field_simp]
    rw [Int.fract_natCast_add, Int.fract_eq_self]
    exact ⟨V_nonneg hβ f _ _ hz, hlt (k + 1) hk⟩

lemma window_dig {β : ℝ} (hβ : 0 < β) (f : ℕ → ℕ) (N : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hlt : ∀ k ≤ N, V β f k (N - k) z < 1) :
    ∀ k < N, dig β (orb β (V β f 0 N z) k) = f k := by
  intro k hk
  rw [window_orbit hβ f N hz hlt k hk.le]
  have e : N - k = (N - (k + 1)) + 1 := by omega
  rw [e, V_succ]
  unfold dig
  rw [show β * (((f k : ℝ) + V β f (k + 1) (N - (k + 1)) z) / β)
      = (f k : ℝ) + V β f (k + 1) (N - (k + 1)) z by field_simp]
  have h0 := V_nonneg hβ f (N - (k + 1)) (k + 1) hz
  have h1 := hlt (k + 1) hk
  rw [Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

/-! ## Permutations from distinct values, and the value of `B` -/

lemma exists_perm {n : ℕ} (f : Fin n → ℝ) (hf : Function.Injective f) :
    ∃ π : Equiv.Perm (Fin n), ∀ i j, π i < π j ↔ f i < f j := by
  set g := Tuple.sort f
  have hm : Monotone (f ∘ g) := Tuple.monotone_sort f
  refine ⟨g.symm, fun i j => ?_⟩
  have fi : f i = (f ∘ g) (g.symm i) := by simp
  have fj : f j = (f ∘ g) (g.symm j) := by simp
  constructor
  · intro h
    rw [fi, fj]
    refine lt_of_le_of_ne (hm h.le) ?_
    intro he
    have : g.symm i = g.symm j := by
      have := hf he; exact g.injective this
    exact absurd this (ne_of_lt h)
  · intro h
    by_contra hc; push Not at hc
    have := hm hc
    rw [← fi, ← fj] at this
    linarith

lemma Bplus_eq {n : ℕ} (π : Equiv.Perm (Fin n)) {β : ℝ} (h1 : 1 ≤ β)
    (hlow : ∀ b, 1 < b → b ≤ β → ¬ Allowed b π) (hup : ∀ b, β < b → Allowed b π) :
    Bplus π = β := by
  have : {b : ℝ | 1 < b ∧ Allowed b π} = Set.Ioi β := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    constructor
    · rintro ⟨hb1, hb⟩; by_contra hc; push Not at hc; exact hlow b hb1 hc hb
    · intro hb; exact ⟨lt_of_le_of_lt h1 hb, hup b hb⟩
  unfold Bplus; rw [this, csInf_Ioi]

/-! ## The digit lemma -/

/-- If two orbits have the same order pattern on `0..n-1`, and in the first one every
boundary between digit classes `k-1` and `k` is "crossed" (condition `C_k`), then the
second orbit has digits at least as large, at every point with a successor. -/
lemma digit_lower {n : ℕ} {β₁ β₂ x₁ x₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hsame : ∀ i j, i < n → j < n → (orb β₁ x₁ i < orb β₁ x₁ j ↔ orb β₂ x₂ i < orb β₂ x₂ j))
    (Dm : ℕ) (hdm : ∀ i, i + 1 < n → dig β₁ (orb β₁ x₁ i) ≤ Dm)
    (hC : ∀ k, 1 ≤ k → k ≤ Dm → ∃ X Y, X + 1 < n ∧ Y + 1 < n ∧
      dig β₁ (orb β₁ x₁ X) = k - 1 ∧ dig β₁ (orb β₁ x₁ Y) = k ∧
      orb β₁ x₁ (Y + 1) < orb β₁ x₁ (X + 1)) :
    ∀ i, i + 1 < n → dig β₁ (orb β₁ x₁ i) ≤ dig β₂ (orb β₂ x₂ i) := by
  set y := orb β₁ x₁ with hy
  set z := orb β₂ x₂ with hz
  set d := fun i => dig β₁ (y i) with hd
  set e := fun i => dig β₂ (z i) with he
  -- same-class successors are ordered like their points
  have succ_mono : ∀ a b, d a = d b → y a ≤ y b → y (a + 1) ≤ y (b + 1) := by
    intro a b hab h
    have ea := orb_step hβ₁.le hx₁ a
    have eb := orb_step hβ₁.le hx₁ b
    have : β₁ * y a ≤ β₁ * y b := mul_le_mul_of_nonneg_left h hβ₁.le
    simp only [hd] at hab
    rw [hy] at this ⊢
    rw [ea, eb, hab] at this; linarith
  suffices key : ∀ k, ∀ i, i + 1 < n → k ≤ d i → k ≤ e i by
    intro i hi; exact key _ i hi le_rfl
  intro k
  induction k with
  | zero => intro i _ _; exact Nat.zero_le _
  | succ k ih =>
    intro i hi hki
    obtain ⟨X, Y, hX, hY, dX, dY, hXY⟩ := hC (k + 1) (by omega) (le_trans hki (hdm i hi))
    simp only [Nat.add_sub_cancel] at dX
    set S := (Finset.range n).filter (fun a => a + 1 < n ∧ k + 1 ≤ d a)
    set S' := (Finset.range n).filter (fun a => a + 1 < n ∧ d a ≤ k)
    have hiS : i ∈ S := by simp [S]; exact ⟨by omega, hi, hki⟩
    have hYS : Y ∈ S := by simp [S]; refine ⟨by omega, hY, ?_⟩; simp [hd]; omega
    have hXS' : X ∈ S' := by simp [S']; refine ⟨by omega, hX, ?_⟩; simp [hd]; omega
    obtain ⟨j, hjS, hjmin⟩ := S.exists_min_image y ⟨i, hiS⟩
    obtain ⟨j', hj'S, hj'max⟩ := S'.exists_max_image y ⟨X, hXS'⟩
    simp only [S, S', Finset.mem_filter, Finset.mem_range] at hjS hj'S
    have hdj : d j = k + 1 := by
      have h1 := dig_mono hβ₁.le (hjmin Y hYS)
      have : d Y = k + 1 := by simp [hd]; exact dY
      have h2 := hjS.2.2
      simp only [hd] at h1 this h2 ⊢; omega
    have hdj' : d j' = k := by
      have h1 := dig_mono hβ₁.le (hj'max X hXS')
      have : d X = k := by simp [hd]; exact dX
      have h2 := hj'S.2.2
      simp only [hd] at h1 this h2 ⊢; omega
    have s1 : y (X + 1) ≤ y (j' + 1) :=
      succ_mono X j' (by simp only [hd] at hdj' ⊢; rw [dX]; exact hdj'.symm) (hj'max X hXS')
    have s2 : y (j + 1) ≤ y (Y + 1) :=
      succ_mono j Y (by simp only [hd] at hdj ⊢; rw [dY]; exact hdj) (hjmin Y hYS)
    have a1 : y (j + 1) < y (j' + 1) := by linarith
    have a2 : y j' < y j := lt_of_dig_lt hβ₁.le (by simp only [hd] at hdj hdj'; omega)
    have b1 : z (j + 1) < z (j' + 1) := (hsame _ _ hjS.2.1 hj'S.2.1).1 a1
    have b2 : z j' < z j := (hsame _ _ (by omega) (by omega)).1 a2
    have hej : e j' < e j := by
      have ea := orb_step hβ₂.le hx₂ j'
      have eb := orb_step hβ₂.le hx₂ j
      have : β₂ * z j' < β₂ * z j := mul_lt_mul_of_pos_left b2 hβ₂
      rw [hz] at this b1
      rw [ea, eb] at this
      have : (dig β₂ (orb β₂ x₂ j') : ℝ) < dig β₂ (orb β₂ x₂ j) := by linarith
      simp only [he]; exact_mod_cast this
    have ihj' := ih j' hj'S.2.1 (le_of_eq hdj'.symm)
    have hji : z j ≤ z i := by
      have h := hjmin i hiS
      by_contra hc; push Not at hc
      have := (hsame i j (by omega) (by omega)).2 hc
      linarith
    have := dig_mono hβ₂.le hji
    simp only [he] at hej ihj' ⊢
    omega

end BP
