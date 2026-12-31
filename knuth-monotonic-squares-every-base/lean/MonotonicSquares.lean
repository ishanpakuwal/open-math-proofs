import Mathlib

namespace MonoSq

/-- the `i`-th base-`b` digit of `x` (position 0 = least significant) -/
def dg (b x i : ℕ) : ℕ := x / b ^ i % b

/-- digits never decrease when read from the most significant end -/
def Mono (b x : ℕ) : Prop := ∀ i, dg b x (i + 1) ≤ dg b x i

lemma dg_succ (b x i : ℕ) : dg b x (i + 1) = dg b (x / b) i := by
  simp only [dg, pow_succ, Nat.div_div_eq_div_mul, mul_comm]

lemma dg_zero (b x : ℕ) : dg b x 0 = x % b := by simp [dg]

lemma mono_iff (b x : ℕ) : Mono b x ↔ (x / b) % b ≤ x % b ∧ Mono b (x / b) := by
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · have := h 0; rwa [dg_succ, dg_zero, dg_zero] at this
    · have := h (i + 1); rwa [dg_succ, dg_succ (x := x)] at this
  · rintro ⟨h0, h⟩ i
    cases i with
    | zero => rw [dg_succ, dg_zero, dg_zero]; exact h0
    | succ i => rw [dg_succ, dg_succ (x := x)]; exact h i

lemma Mono.div {b x : ℕ} (h : Mono b x) : Mono b (x / b) := ((mono_iff b x).1 h).2

lemma Mono.anti {b x : ℕ} (h : Mono b x) {i j : ℕ} (hij : i ≤ j) : dg b x j ≤ dg b x i := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact (h _).trans ih

lemma dg_lt {b : ℕ} (hb : 0 < b) (x i : ℕ) : dg b x i < b := Nat.mod_lt _ hb

lemma mem_digits_le {b : ℕ} (hb : 2 ≤ b) : ∀ m, Mono b m → ∀ x ∈ Nat.digits b m, x ≤ m % b := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm x hx
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hx
    rw [Nat.digits_def' (by omega) hpos] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_rfl
    · have h1 := ih (m / b) (Nat.div_lt_self hpos (by omega)) hm.div x hx
      exact h1.trans ((mono_iff b m).1 hm).1

/-- bridge to `Nat.digits` (least significant digit first) -/
theorem mono_iff_digits {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    Mono b n ↔ (Nat.digits b n).Pairwise (· ≥ ·) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [Nat.digits_zero, List.Pairwise.nil, iff_true]
      intro i; simp [dg]
    rw [Nat.digits_def' (by omega) hpos, List.pairwise_cons, mono_iff,
      ← ih (n / b) (Nat.div_lt_self hpos (by omega))]
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨fun x hx => (mem_digits_le hb _ h x hx).trans h0, h⟩
    · rintro ⟨h0, h⟩
      refine ⟨?_, h⟩
      rcases Nat.eq_zero_or_pos (n / b) with h' | h'
      · rw [h']; simp
      · apply h0
        rw [Nat.digits_def' (by omega) h']
        exact List.mem_cons_self

end MonoSq

namespace MonoSq

/-- repunit `1 + b + ⋯ + b^(k-1)` -/
def rep (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => b * rep b k + 1

lemma rep_mul (c k : ℕ) : c * rep (c + 1) k + 1 = (c + 1) ^ k := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep, pow_succ, ← ih]; ring

lemma rep_succ' (b k : ℕ) : rep b (k + 1) = rep b k + b ^ k := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    have h1 : b * rep b k + 1 = rep b k + b ^ k := ih
    rw [show rep b (k + 1 + 1) = b * rep b (k + 1) + 1 from rfl, ih, pow_succ]
    nlinarith [h1]

lemma rep_add (b j k : ℕ) : rep b (j + k) = rep b j + b ^ j * rep b k := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [← add_assoc, rep_succ', ih, rep_succ']; ring

/-- digits of `b^J * Y + r` with `r < b^J` -/
lemma dg_shift {b : ℕ} (hb : 0 < b) (J Y r j : ℕ) (hr : r < b ^ J) :
    dg b (b ^ J * Y + r) (J + j) = dg b Y j := by
  unfold dg
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  congr 2
  rw [add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add]

lemma dg_block {c : ℕ} (p ρ K j : ℕ) (hρ : ρ < c) (hj : j < K) :
    dg (c + 1) ((c + 1) ^ K * p + ρ * rep (c + 1) K) j = ρ := by
  obtain ⟨t, rfl⟩ : ∃ t, K = j + (t + 1) := ⟨K - j - 1, by omega⟩
  have hsmall : ρ * rep (c + 1) j < (c + 1) ^ j := by
    have := rep_mul c j
    have : ρ * rep (c + 1) j ≤ c * rep (c + 1) j := Nat.mul_le_mul_right _ hρ.le
    omega
  have e : (c + 1) ^ (j + (t + 1)) * p + ρ * rep (c + 1) (j + (t + 1)) =
      (c + 1) ^ j * ((c + 1) ^ (t + 1) * p + ρ * rep (c + 1) (t + 1)) + ρ * rep (c + 1) j := by
    rw [rep_add, pow_add]; ring
  have := dg_shift (b := c + 1) (by omega) j ((c + 1) ^ (t + 1) * p + ρ * rep (c + 1) (t + 1))
    (ρ * rep (c + 1) j) 0 hsmall
  rw [add_zero] at this
  rw [e, this, dg_zero, rep, pow_succ]
  have : (c + 1) ^ t * (c + 1) * p + ρ * ((c + 1) * rep (c + 1) t + 1)
      = ρ + (c + 1) * ((c + 1) ^ t * p + ρ * rep (c + 1) t) := by ring
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Lemma 2 (cut): a long block of the digit `P % c` -/
lemma cut {c W P Q G J : ℕ} (hc : 0 < c) (h : c * W = P * (c + 1) ^ G + Q)
    (hQ : Q < (c + 1) ^ J) (hJG : J ≤ G) :
    ∀ i, J ≤ i → i < G → dg (c + 1) W i = P % c := by
  set ρ := P % c
  set p := P / c
  have hρ : ρ < c := Nat.mod_lt _ hc
  have hP : P = c * p + ρ := (Nat.div_add_mod P c).symm
  have hG := rep_mul c G
  have hJ := rep_mul c J
  set V := (c + 1) ^ G * p + ρ * rep (c + 1) G
  have h2 : c * W = c * V + (ρ + Q) := by
    rw [h]; simp only [V]; rw [hP, ← hG]; ring
  have hVW : V ≤ W := by
    by_contra hh; push Not at hh
    have : c * W < c * V := Nat.mul_lt_mul_of_pos_left hh hc
    omega
  set q := W - V
  have hq : c * q = ρ + Q := by
    have : c * W = c * V + c * q := by rw [← mul_add]; congr 1; omega
    omega
  have hlow : ρ * rep (c + 1) J + q < (c + 1) ^ J := by
    have h3 : c * (ρ * rep (c + 1) J + q) = ρ * (c * rep (c + 1) J + 1) + Q := by
      rw [mul_add, hq]; ring
    rw [hJ] at h3
    have h4 : ρ * (c + 1) ^ J + Q < c * (c + 1) ^ J := by
      have : (ρ + 1) * (c + 1) ^ J ≤ c * (c + 1) ^ J := Nat.mul_le_mul_right _ hρ
      nlinarith
    have : c * (ρ * rep (c + 1) J + q) < c * (c + 1) ^ J := by omega
    exact lt_of_mul_lt_mul_left this (Nat.zero_le c)
  obtain ⟨K, rfl⟩ : ∃ K, G = J + K := ⟨G - J, by omega⟩
  have hW : W = (c + 1) ^ J * ((c + 1) ^ K * p + ρ * rep (c + 1) K) + (ρ * rep (c + 1) J + q) := by
    have : W = V + q := by omega
    rw [this]; simp only [V]; rw [rep_add, pow_add]; ring
  intro i hi1 hi2
  obtain ⟨j, rfl⟩ : ∃ j, i = J + j := ⟨i - J, by omega⟩
  rw [hW, dg_shift (by omega) _ _ _ _ hlow]
  exact dg_block p ρ K j hρ (by omega)

end MonoSq

namespace MonoSq

lemma low_le {b : ℕ} (_hb : 0 < b) : ∀ i x, Mono b x → (x / b) % b ^ i ≤ x % b ^ i := by
  intro i
  induction i with
  | zero => intro x _; simp [Nat.mod_one]
  | succ i ih =>
    intro x hx
    rw [pow_succ', Nat.mod_mul, Nat.mod_mul (x := x)]
    have h1 := ((mono_iff b x).1 hx).1
    have h2 := ih (x / b) hx.div
    have : b * (x / b / b % b ^ i) ≤ b * (x / b % b ^ i) := Nat.mul_le_mul_left _ h2
    omega

/-- digits of `W = (b-1) m + (m mod b)` are the differences of consecutive digits of `m` -/
lemma W_digits {c m : ℕ} (hm : Mono (c + 1) m) (i : ℕ) :
    dg (c + 1) (c * m + m % (c + 1)) (i + 1) + dg (c + 1) m (i + 1) = dg (c + 1) m i := by
  set b := c + 1 with hbdef
  have hb : 0 < b := by omega
  set Z := c * (m / b) + m % b
  have hm1 := Nat.div_add_mod m b
  have hW : c * m + m % b = b * Z := by
    simp only [Z]
    have : c * m = c * (b * (m / b) + m % b) := by rw [hm1]
    rw [this, hbdef]; ring
  have hZm : Z + m / b = m := by
    simp only [Z]; rw [hbdef] at hm1 ⊢; nlinarith [hm1]
  -- dg W (i+1) = dg Z i
  have hd1 : dg b (c * m + m % b) (i + 1) = dg b Z i := by
    rw [hW, dg_succ, Nat.mul_div_cancel_left _ hb]
  rw [hd1]
  set A := m / b ^ i
  set A' := m / b ^ (i + 1)
  have hAA : A' = A / b := by simp only [A, A', pow_succ, Nat.div_div_eq_div_mul]
  have e1 : b ^ i * A + m % b ^ i = m := Nat.div_add_mod m (b ^ i)
  have hA'' : m / b / b ^ i = A' := by
    simp only [A', pow_succ', Nat.div_div_eq_div_mul]
  have e2 : b ^ i * A' + m / b % b ^ i = m / b := by
    rw [← hA'']; exact Nat.div_add_mod (m / b) (b ^ i)
  have hl := low_le hb i m hm
  have hl' : m % b ^ i < b ^ i := Nat.mod_lt _ (by positivity)
  have hA'A : A' ≤ A := by rw [hAA]; exact Nat.div_le_self _ _
  have hZ : Z = b ^ i * (A - A') + (m % b ^ i - m / b % b ^ i) := by
    have : b ^ i * (A - A') + b ^ i * A' = b ^ i * A := by
      rw [← mul_add, Nat.sub_add_cancel hA'A]
    omega
  have hZd : Z / b ^ i = A - A' := by
    rw [hZ, add_comm, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hl'), zero_add]
  show Z / b ^ i % b + A' % b = A % b
  rw [hZd]
  -- (A - A') % b = A % b - A' % b
  have hd : A' % b ≤ A % b := by
    have := hm i; unfold dg at this; exact this
  have eA := Nat.div_add_mod A b
  have eA' := Nat.div_add_mod A' b
  rw [← hAA] at eA
  have key : A - A' = b * (c * (A' / b) + A' % b) + (A % b - A' % b) := by
    have eA2 : (b:ℤ) * A' + (A % b : ℕ) = A := by exact_mod_cast eA
    have eA2' : (b:ℤ) * (A' / b : ℕ) + (A' % b : ℕ) = A' := by exact_mod_cast eA'
    have hb' : (b:ℤ) = c + 1 := by rw [hbdef]; push_cast; ring
    zify [hd, hA'A]
    zify at eA2 eA2'
    rw [hb'] at eA2 eA2' ⊢
    linear_combination (-1 : ℤ) * eA2 - (c : ℤ) * eA2'
  rw [key, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt A hb; omega)]
  omega

lemma telescope {c m W ρ J G : ℕ} (hm : Mono (c + 1) m) (hW : W = c * m + m % (c + 1))
    (hblk : ∀ i, J ≤ i → i < G → dg (c + 1) W i = ρ) (hJ : 1 ≤ J) (hJG : J ≤ G) :
    ρ * (G - J) ≤ dg (c + 1) m (J - 1) := by
  have : ∀ k, k ≤ G - J → dg (c + 1) m (J - 1) = ρ * k + dg (c + 1) m (J - 1 + k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [ih (by omega)]
      have h1 := W_digits hm (J - 1 + k)
      rw [← hW, hblk _ (by omega) (by omega)] at h1
      rw [show J - 1 + (k + 1) = J - 1 + k + 1 by omega, ← h1]; ring
  rw [this (G - J) le_rfl]; omega

end MonoSq

namespace MonoSq

/-- the run bound: a run of a digit `u` with `(b-1) ∤ u²` at positions `h, …, G-1`
(everything below it larger) ends by position `2h + b + 2` -/
lemma run_bound {c n u h G : ℕ} (hc : 1 ≤ c) (hn2 : Mono (c + 1) (n ^ 2))
    (hu1 : 1 ≤ u) (huc : u ≤ c) (hhG : h < G)
    (hrun : ∀ i, h ≤ i → i < G → dg (c + 1) n i = u)
    (hbelow : ∀ i, i < h → u + 1 ≤ dg (c + 1) n i) (hbad : ¬ c ∣ u ^ 2) :
    G ≤ 2 * h + c + 3 := by
  by_contra hcon
  push Not at hcon
  have hb : 0 < c + 1 := by omega
  have hlow : ∀ k, k ≤ h → (u + 1) * rep (c + 1) k ≤ n % (c + 1) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp [rep]
    | succ k ih =>
      intro hk
      rw [Nat.mod_pow_succ, rep_succ']
      have h1 := ih (by omega)
      have h2 := hbelow k (by omega)
      unfold dg at h2
      have : (c + 1) ^ k * (u + 1) ≤ (c + 1) ^ k * (n / (c + 1) ^ k % (c + 1)) :=
        Nat.mul_le_mul_left _ h2
      nlinarith
  have hmid : ∀ k, h + k ≤ G → n % (c + 1) ^ (h + k) = n % (c + 1) ^ h + u * (c + 1) ^ h * rep (c + 1) k := by
    intro k
    induction k with
    | zero => intro _; simp [rep]
    | succ k ih =>
      intro hk
      rw [← add_assoc, Nat.mod_pow_succ, ih (by omega), rep_succ']
      have h2 := hrun (h + k) (by omega) (by omega)
      unfold dg at h2
      rw [h2, pow_add]; ring
  obtain ⟨K, hGK⟩ : ∃ K, G = h + K := ⟨G - h, by omega⟩
  have hnG : n = (c + 1) ^ G * (n / (c + 1) ^ G) + (n % (c + 1) ^ h + u * (c + 1) ^ h * rep (c + 1) K) := by
    rw [← hmid K (by omega), ← hGK]; exact (Nat.div_add_mod n _).symm
  have hrh := rep_mul c h
  have hrK := rep_mul c K
  have hek : (u + 1) * rep (c + 1) h ≤ n % (c + 1) ^ h := hlow h le_rfl
  have helt : n % (c + 1) ^ h < (c + 1) ^ h := Nat.mod_lt _ (by positivity)
  have hs : n ^ 2 % (c + 1) < c + 1 := Nat.mod_lt _ hb
  -- integer bookkeeping
  set x := n / (c + 1) ^ G
  set e := n % (c + 1) ^ h
  set s := n ^ 2 % (c + 1)
  set rh := rep (c + 1) h
  set rK := rep (c + 1) K
  set A : ℤ := c * x + u with hA
  set B : ℤ := c * e - u * ((c : ℤ) + 1) ^ h with hB
  have hnG' : (n : ℤ) = ((c : ℤ) + 1) ^ G * x + (e + u * ((c : ℤ) + 1) ^ h * rK) := by
    exact_mod_cast hnG
  have hrK' : (c : ℤ) * rK + 1 = ((c : ℤ) + 1) ^ K := by exact_mod_cast hrK
  have hrh' : (c : ℤ) * rh + 1 = ((c : ℤ) + 1) ^ h := by exact_mod_cast hrh
  have hpowG : ((c : ℤ) + 1) ^ G = ((c : ℤ) + 1) ^ h * ((c : ℤ) + 1) ^ K := by rw [hGK, pow_add]
  have hX : (c : ℤ) * n = A * ((c : ℤ) + 1) ^ G + B := by
    rw [hA, hB]
    linear_combination (c : ℤ) * hnG' + (u : ℤ) * ((c : ℤ) + 1) ^ h * hrK' - (u : ℤ) * hpowG
  set Pz : ℤ := A ^ 2 * ((c : ℤ) + 1) ^ G + 2 * A * B with hPz
  set Qz : ℤ := B ^ 2 + c * s with hQz
  have hWz : (c : ℤ) * ((c * n ^ 2 + s : ℕ) : ℤ) = Pz * ((c : ℤ) + 1) ^ G + Qz := by
    push_cast
    rw [hPz, hQz]
    linear_combination ((c : ℤ) * n + A * ((c : ℤ) + 1) ^ G + B) * hX
  have hA0 : (u : ℤ) ≤ A := by
    rw [hA]; have : (0 : ℤ) ≤ c * x := by positivity
    linarith
  have hG1 : (2 : ℤ) ≤ ((c : ℤ) + 1) ^ G := by
    have : ((c : ℤ) + 1) ^ 1 ≤ ((c : ℤ) + 1) ^ G :=
      pow_le_pow_right₀ (by linarith [(by exact_mod_cast hc : (1 : ℤ) ≤ c)]) (by omega)
    have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
    linarith
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have hs' : (s : ℤ) ≤ c := by exact_mod_cast (show s ≤ c by omega)
  have hu' : (u : ℤ) ≤ c := by exact_mod_cast huc
  have hu1' : (1 : ℤ) ≤ u := by exact_mod_cast hu1
  -- bounds on P and Q
  have hPQ : 0 ≤ Pz ∧ 0 ≤ Qz ∧ Qz < ((c : ℤ) + 1) ^ (2 * h + 3) := by
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · have he : e = 0 := by
        show n % (c + 1) ^ h = 0
        rw [h0, pow_zero, Nat.mod_one]
      have hB' : B = -u := by rw [hB, he, h0]; ring
      have hApos : (0 : ℤ) ≤ A := by linarith
      refine ⟨?_, ?_, ?_⟩
      · have h1 : A * 2 ≤ A * ((c : ℤ) + 1) ^ G := mul_le_mul_of_nonneg_left hG1 hApos
        have h2 : 0 ≤ A * ((c : ℤ) + 1) ^ G - 2 * u := by linarith
        have h3 : Pz = A * (A * ((c : ℤ) + 1) ^ G - 2 * u) := by rw [hPz, hB']; ring
        rw [h3]; exact mul_nonneg hApos h2
      · rw [hQz]; positivity
      · have h1 : (u : ℤ) * u ≤ c * c := mul_le_mul hu' hu' (by linarith) (by linarith)
        have h2 : (c : ℤ) * s ≤ c * c := mul_le_mul_of_nonneg_left hs' (by linarith)
        have h3 : Qz = (u : ℤ) * u + c * s := by rw [hQz, hB']; ring
        rw [h3, h0]
        have h4 : ((c : ℤ) + 1) ^ (2 * 0 + 3) = c * c * c + 3 * (c * c) + 3 * c + 1 := by ring
        rw [h4]
        have h5 : (0 : ℤ) ≤ c * c * c := by positivity
        have h6 : (0 : ℤ) ≤ c * c := by positivity
        linarith
    · have hbh : (c : ℤ) + 1 ≤ ((c : ℤ) + 1) ^ h := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ (c : ℤ) + 1 by linarith) (show 1 ≤ h by omega)
        simpa using this
      have hek' : ((u : ℤ) + 1) * rh ≤ e := by exact_mod_cast hek
      have helt' : (e : ℤ) + 1 ≤ ((c : ℤ) + 1) ^ h := by exact_mod_cast helt
      have hB0 : 0 ≤ B := by
        have h1 : (c : ℤ) * (((u : ℤ) + 1) * rh) ≤ c * e := mul_le_mul_of_nonneg_left hek' (by linarith)
        have h2 : (c : ℤ) * (((u : ℤ) + 1) * rh) = ((u : ℤ) + 1) * (((c : ℤ) + 1) ^ h - 1) := by
          rw [← hrh']; ring
        have h3 : ((u : ℤ) + 1) * (((c : ℤ) + 1) ^ h - 1) = u * ((c : ℤ) + 1) ^ h + ((c : ℤ) + 1) ^ h - u - 1 := by ring
        rw [hB]; linarith only [h1, h2, h3, hbh, hu']
      have hBlt : B + 1 ≤ ((c : ℤ) + 1) ^ (h + 1) := by
        have h1 : (c : ℤ) * (e + 1) ≤ c * ((c : ℤ) + 1) ^ h := mul_le_mul_of_nonneg_left helt' (by linarith)
        have h2 : (0 : ℤ) ≤ u * ((c : ℤ) + 1) ^ h := by positivity
        have h3 : ((c : ℤ) + 1) ^ (h + 1) = c * ((c : ℤ) + 1) ^ h + ((c : ℤ) + 1) ^ h := by ring
        have h4 : (c : ℤ) * (e + 1) = c * e + c := by ring
        rw [hB, h3]; linarith only [h1, h2, h4, hbh]
      refine ⟨?_, ?_, ?_⟩
      · rw [hPz]; positivity
      · rw [hQz]; positivity
      · have hB2 : B ^ 2 + 1 ≤ ((c : ℤ) + 1) ^ (2 * h + 2) := by
          have : B ^ 2 < (((c : ℤ) + 1) ^ (h + 1)) ^ 2 :=
            pow_lt_pow_left₀ (by linarith) hB0 (by norm_num)
          rw [← pow_mul, show (h + 1) * 2 = 2 * h + 2 by ring] at this
          linarith
        have hcs : (c : ℤ) * s + 1 ≤ ((c : ℤ) + 1) ^ (2 * h + 2) := by
          have h1 : ((c : ℤ) + 1) ^ 2 ≤ ((c : ℤ) + 1) ^ (2 * h + 2) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          have h2 : (c : ℤ) * s ≤ c * c := mul_le_mul_of_nonneg_left hs' (by linarith)
          have h3 : ((c : ℤ) + 1) ^ 2 = c * c + 2 * c + 1 := by ring
          linarith
        have h4 : ((c : ℤ) + 1) ^ (2 * h + 3) = ((c : ℤ) + 1) ^ (2 * h + 2) * ((c : ℤ) + 1) := by
          rw [← pow_succ]
        have h5 : ((c : ℤ) + 1) ^ (2 * h + 2) * 2 ≤ ((c : ℤ) + 1) ^ (2 * h + 2) * ((c : ℤ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        rw [hQz, h4]; linarith
  obtain ⟨hP0, hQ0, hQlt⟩ := hPQ
  -- residue of P
  have hres : Pz + (u : ℤ) ^ 2 = c * ((rep (c + 1) G : ℤ) * A ^ 2 + c * (x + (e - u * rh)) ^ 2
      - c * (e - u * rh) ^ 2 + 2 * (e - u * rh) * u) := by
    have hrG' : (c : ℤ) * (rep (c + 1) G : ℕ) + 1 = ((c : ℤ) + 1) ^ G := by
      exact_mod_cast rep_mul c G
    rw [hPz, hA, hB, ← hrG', ← hrh']; ring
  set P := Pz.toNat
  set Q := Qz.toNat
  have hPP : (P : ℤ) = Pz := Int.toNat_of_nonneg hP0
  have hQQ : (Q : ℤ) = Qz := Int.toNat_of_nonneg hQ0
  have hcut : c * (c * n ^ 2 + s) = P * (c + 1) ^ G + Q := by
    have : ((c * (c * n ^ 2 + s) : ℕ) : ℤ) = ((P * (c + 1) ^ G + Q : ℕ) : ℤ) := by
      push_cast; rw [hPP, hQQ, ← hWz]; push_cast; ring
    exact_mod_cast this
  have hQn : Q < (c + 1) ^ (2 * h + 3) := by
    have : (Q : ℤ) < ((c + 1) ^ (2 * h + 3) : ℕ) := by rw [hQQ]; push_cast; exact hQlt
    exact_mod_cast this
  have hρ : P % c ≠ 0 := by
    intro h0
    apply hbad
    have h1 : (c : ℤ) ∣ Pz := by
      rw [← hPP]; exact_mod_cast Nat.dvd_of_mod_eq_zero h0
    have h2 : (c : ℤ) ∣ Pz + (u : ℤ) ^ 2 := ⟨_, hres⟩
    have h3 : (c : ℤ) ∣ (u : ℤ) ^ 2 := by
      have := dvd_sub h2 h1; simpa using this
    exact_mod_cast h3
  have hblk := cut (by omega) hcut hQn (by omega)
  have htel := telescope (m := n ^ 2) hn2 rfl hblk (by omega) (by omega)
  have hdl := dg_lt hb (n ^ 2) (2 * h + 3 - 1)
  have : 1 * (G - (2 * h + 3)) ≤ P % c * (G - (2 * h + 3)) :=
    Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.2 hρ)
  omega

end MonoSq

namespace MonoSq

lemma zero_of_dg {b x : ℕ} (hb : 2 ≤ b) (h : ∀ i, dg b x i = 0) : x = 0 := by
  have hk : ∀ k, x % b ^ k = 0 := by
    intro k
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih => rw [Nat.mod_pow_succ, ih]; have := h k; unfold dg at this; rw [this]; simp
  have hlt : x < b ^ x := Nat.lt_pow_self (by omega)
  have := hk x
  rwa [Nat.mod_eq_of_lt hlt] at this

/-- the digit `b-1` is never repeated at the end -/
lemma no_double_top {c n : ℕ} (hc : 1 ≤ c) (h0 : dg (c + 1) n 0 = c) (h1 : dg (c + 1) n 1 = c)
    (hm : Mono (c + 1) (n ^ 2)) : False := by
  have hb : 0 < c + 1 := by omega
  have hmod : n % (c + 1) ^ 2 = c + (c + 1) * c := by
    have := Nat.mod_pow_succ (x := n) (b := c + 1) (k := 1)
    rw [pow_one] at this
    have e0 : n % (c + 1) = c := by rw [← dg_zero]; exact h0
    have e1 : n / (c + 1) % (c + 1) = c := by
      have := h1; unfold dg at this; rwa [pow_one] at this
    rw [this, e0, e1]
  obtain ⟨t, ht⟩ : ∃ t, c * c + 2 * c = t + 1 := ⟨c * c + 2 * c - 1, by omega⟩
  have hb2 : (c + 1) ^ 2 = t + 2 := by nlinarith
  set q := n / (c + 1) ^ 2
  have hn : n = (t + 2) * q + (t + 1) := by
    have := Nat.div_add_mod n ((c + 1) ^ 2)
    rw [hmod, hb2] at this
    have e : c + (c + 1) * c = t + 1 := by nlinarith
    rw [e] at this; simp only [q, hb2]; linarith
  have hsq : n ^ 2 % (c + 1) ^ 2 = 1 := by
    rw [hb2, hn]
    have : ((t + 2) * q + (t + 1)) ^ 2 = 1 + (t + 2) * ((t + 2) * q ^ 2 + 2 * q * (t + 1) + t) := by
      ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hsplit := Nat.mod_pow_succ (x := n ^ 2) (b := c + 1) (k := 1)
  rw [pow_one, hsq] at hsplit
  have hd1 : n ^ 2 / (c + 1) % (c + 1) = 0 := by
    rcases Nat.eq_zero_or_pos (n ^ 2 / (c + 1) % (c + 1)) with h | h
    · exact h
    · have : (c + 1) * 1 ≤ (c + 1) * (n ^ 2 / (c + 1) % (c + 1)) := Nat.mul_le_mul_left _ h
      omega
  have hall : ∀ i, dg (c + 1) (n ^ 2 / (c + 1)) i = 0 := by
    intro i
    rw [← dg_succ]
    have := hm.anti (show 1 ≤ i + 1 by omega)
    have h1' : dg (c + 1) (n ^ 2) 1 = 0 := by unfold dg; rwa [pow_one]
    omega
  have hz := zero_of_dg (by omega) hall
  have : (c + 1) ^ 2 ≤ n + 1 := by
    have := Nat.mod_le n ((c + 1) ^ 2); rw [hmod] at this; nlinarith
  have hnb : c + 1 ≤ n := by nlinarith
  have : n ^ 2 < c + 1 := by
    rcases Nat.lt_or_ge (n ^ 2) (c + 1) with h | h
    · exact h
    · have := Nat.div_pos h hb; omega
  nlinarith

lemma dg_eventually {b n : ℕ} (hb : 2 ≤ b) (j : ℕ) (hj : n ≤ j) : dg b n j = 0 := by
  unfold dg
  have : n < b ^ j := lt_of_lt_of_le (Nat.lt_pow_self (by omega)) (Nat.pow_le_pow_right (by omega) hj)
  rw [Nat.div_eq_of_lt this]; simp

/-- the induction over digit values, for squarefree `b - 1` -/
lemma pos_bound {c n : ℕ} (hc : 1 ≤ c) (hsq : Squarefree c) (hn : Mono (c + 1) n)
    (hn2 : Mono (c + 1) (n ^ 2)) :
    ∀ t u i, u + t = c → 1 ≤ u → dg (c + 1) n i = u → i + (c + 4) ≤ (c + 4) * 2 ^ (t + 1) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro u i hut hu1 hi
  have hb : 0 < c + 1 := by omega
  have hex : ∃ j, dg (c + 1) n j = u := ⟨i, hi⟩
  set h := Nat.find hex with hhdef
  have hh : dg (c + 1) n h = u := Nat.find_spec hex
  have hhi : h ≤ i := Nat.find_min' hex hi
  have hex2 : ∃ j, i < j ∧ dg (c + 1) n j ≠ u :=
    ⟨n + i + 1, by omega, by rw [dg_eventually (by omega) _ (by omega)]; omega⟩
  set G := Nat.find hex2 with hGdef
  have hG : i < G ∧ dg (c + 1) n G ≠ u := Nat.find_spec hex2
  have hbelow : ∀ j, j < h → u + 1 ≤ dg (c + 1) n j := by
    intro j hj
    have h1 : dg (c + 1) n j ≠ u := Nat.find_min hex hj
    have h2 : dg (c + 1) n i ≤ dg (c + 1) n j := hn.anti (by omega)
    omega
  have hrun : ∀ j, h ≤ j → j < G → dg (c + 1) n j = u := by
    intro j hj1 hj2
    rcases Nat.lt_or_ge i j with hij | hij
    · by_contra hne
      exact Nat.find_min hex2 hj2 ⟨hij, hne⟩
    · have h1 : dg (c + 1) n i ≤ dg (c + 1) n j := hn.anti hij
      have h2 : dg (c + 1) n j ≤ dg (c + 1) n h := hn.anti hj1
      omega
  have hpow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · -- u = b - 1
    have hu : u = c := by omega
    have hh0 : h = 0 := by
      by_contra hne
      have := hbelow (h - 1) (by omega)
      have := dg_lt hb n (h - 1)
      omega
    have hG1 : G ≤ 1 := by
      by_contra hne
      exact no_double_top hc (by rw [hrun 0 (by omega) (by omega), hu])
        (by rw [hrun 1 (by omega) (by omega), hu]) hn2
    subst ht0
    have : i = 0 := by omega
    subst this; simp
  · have hbad : ¬ c ∣ u ^ 2 := by
      rw [hsq.dvd_pow_iff_dvd two_ne_zero]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hrb := run_bound hc hn2 hu1 (by omega) (by omega) hrun hbelow hbad
    have h2t : (c + 4) * 2 ^ (t + 1) = 2 * ((c + 4) * 2 ^ t) := by ring
    rcases Nat.eq_zero_or_pos h with hh0 | hhpos
    · have : 2 ≤ 2 ^ t := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) htpos
      have : (c + 4) * 2 ≤ (c + 4) * 2 ^ t := Nat.mul_le_mul_left _ this
      omega
    · set u' := dg (c + 1) n (h - 1)
      have hu'1 : u + 1 ≤ u' := hbelow (h - 1) (by omega)
      have hu'2 : u' < c + 1 := dg_lt hb n (h - 1)
      have := ih (c - u') (by omega) u' (h - 1) (by omega) (by omega) rfl
      have hp : (c + 4) * 2 ^ (c - u' + 1) ≤ (c + 4) * 2 ^ t :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega

/-- digit bound for squarefree `b - 1` -/
theorem digits_length_lt {b n : ℕ} (hb : 2 ≤ b) (hsq : Squarefree (b - 1))
    (hn : (Nat.digits b n).Pairwise (· ≥ ·)) (hn2 : (Nat.digits b (n ^ 2)).Pairwise (· ≥ ·)) :
    (Nat.digits b n).length < (b + 3) * 2 ^ (b - 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hsq ⊢
  rw [← mono_iff_digits hb] at hn hn2
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  rw [Nat.length_digits _ _ (by omega) (by omega)]
  set i := Nat.log (c + 1) n
  have h1 : (c + 1) ^ i ≤ n := Nat.pow_log_le_self _ (by omega)
  have h2 : n < (c + 1) ^ (i + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have hq1 : 1 ≤ n / (c + 1) ^ i := (Nat.one_le_div_iff (by positivity)).2 h1
  have hq2 : n / (c + 1) ^ i < c + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']; exact h2
  have hdi : dg (c + 1) n i = n / (c + 1) ^ i := Nat.mod_eq_of_lt hq2
  have hb' := pos_bound (by omega) hsq hn hn2 (c - n / (c + 1) ^ i) (n / (c + 1) ^ i) i
    (by omega) hq1 hdi
  have hp : (c + 4) * 2 ^ (c - n / (c + 1) ^ i + 1) ≤ (c + 4) * 2 ^ c :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have : c + 1 + 3 = c + 4 := by ring
  rw [this]; omega

lemma mono_block {c a y : ℕ} (ha : a < c + 1) (hy : Mono (c + 1) y) (hya : y % (c + 1) ≤ a) :
    ∀ K, Mono (c + 1) (a * rep (c + 1) K + (c + 1) ^ K * y) := by
  intro K
  induction K with
  | zero => simpa [rep] using hy
  | succ K ih =>
    have e : a * rep (c + 1) (K + 1) + (c + 1) ^ (K + 1) * y
        = a + (c + 1) * (a * rep (c + 1) K + (c + 1) ^ K * y) := by
      rw [rep, pow_succ]; ring
    rw [e, mono_iff, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    refine ⟨?_, ih⟩
    cases K with
    | zero => simpa [rep] using hya
    | succ K =>
      rw [rep, pow_succ]
      have : a * ((c + 1) * rep (c + 1) K + 1) + (c + 1) ^ K * (c + 1) * y
          = a + (c + 1) * (a * rep (c + 1) K + (c + 1) ^ K * y) := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

lemma mono_zero (b : ℕ) : Mono b 0 := by intro i; simp [dg]

lemma blk_mod_succ {c a y K : ℕ} (ha : a < c + 1) :
    (a * rep (c + 1) (K + 1) + (c + 1) ^ (K + 1) * y) % (c + 1) = a := by
  rw [show a * rep (c + 1) (K + 1) + (c + 1) ^ (K + 1) * y
      = a + (c + 1) * (a * rep (c + 1) K + (c + 1) ^ K * y) by rw [rep, pow_succ]; ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

lemma blk_zero (b a y : ℕ) : a * rep b 0 + b ^ 0 * y = y := by simp [rep]

/-- the infinite families: `b - 1 = (q+1)^2 k`, `d = (q+1) k`, `n = d·(11…1) + 1` -/
lemma family {q k c : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hc : c = (q + 1) ^ 2 * k) (L : ℕ) :
    Mono (c + 1) ((q + 1) * k * rep (c + 1) (L + 1) + 1) ∧
    Mono (c + 1) (((q + 1) * k * rep (c + 1) (L + 1) + 1) ^ 2) := by
  have hR : rep (c + 1) (L + 1) = (c + 1) * rep (c + 1) L + 1 := rfl
  have hcd : (q + 1) * k + 1 < c + 1 := by rw [hc]; nlinarith
  have ha2 : k * (2 * q + 1) + 1 < c + 1 := by rw [hc]; nlinarith
  have hkc : k < c + 1 := by rw [hc]; nlinarith
  have hrep1 : rep (c + 1) 1 = 1 := by simp [rep]
  constructor
  · have e : (q + 1) * k * rep (c + 1) (L + 1) + 1 = ((q + 1) * k + 1) * rep (c + 1) 1 +
        (c + 1) ^ 1 * ((q + 1) * k * rep (c + 1) L + (c + 1) ^ L * 0) := by
      rw [hR, hrep1]; ring
    rw [e]
    apply mono_block hcd _ _ 1
    · exact mono_block (by omega) (mono_zero _) (by simp) L
    · cases L with
      | zero => rw [blk_zero]; simp
      | succ L => rw [blk_mod_succ (by omega)]; omega
  · have hrm := rep_mul c (L + 1)
    have e : ((q + 1) * k * rep (c + 1) (L + 1) + 1) ^ 2 = (k * (2 * q + 1) + 1) * rep (c + 1) 1 +
        (c + 1) ^ 1 * (k * (2 * q + 1) * rep (c + 1) L + (c + 1) ^ L *
          (k * rep (c + 1) (L + 1) + (c + 1) ^ (L + 1) * 0)) := by
      rw [hR] at hrm ⊢
      rw [hrep1]
      have hrel : ((c : ℤ) + 1) * ((c : ℤ) + 1) ^ L
          = c * (((c : ℤ) + 1) * (rep (c + 1) L : ℕ) + 1) + 1 := by
        have : ((c * ((c + 1) * rep (c + 1) L + 1) + 1 : ℕ) : ℤ) = (((c + 1) ^ (L + 1) : ℕ) : ℤ) := by
          rw [hrm]
        push_cast at this
        rw [this]; ring
      subst hc
      rw [← Nat.cast_inj (R := ℤ)]
      push_cast
      push_cast at hrel
      linear_combination (-((k : ℤ) * ((((q : ℤ) + 1) ^ 2 * k + 1) * (rep ((q + 1) ^ 2 * k + 1) L : ℕ) + 1))) * hrel
    rw [e]
    have hinner : Mono (c + 1) (k * rep (c + 1) (L + 1) + (c + 1) ^ (L + 1) * 0) :=
      mono_block hkc (mono_zero _) (by simp) (L + 1)
    have hk0 : (k * rep (c + 1) (L + 1) + (c + 1) ^ (L + 1) * 0) % (c + 1) = k := blk_mod_succ hkc
    have hmid : Mono (c + 1) (k * (2 * q + 1) * rep (c + 1) L + (c + 1) ^ L *
        (k * rep (c + 1) (L + 1) + (c + 1) ^ (L + 1) * 0)) :=
      mono_block (by omega) hinner (by rw [hk0]; nlinarith) L
    apply mono_block ha2 hmid _ 1
    cases L with
    | zero => rw [blk_zero, hk0]; nlinarith
    | succ L => rw [blk_mod_succ (by omega)]; omega

/-- **Knuth's 1985 monotonic-squares statement.** For every base `b ≥ 2`, there are infinitely
many `n` such that the base-`b` digits of `n` and of `n²` are nondecreasing (read from the most
significant digit; `Nat.digits` lists the least significant digit first) if and only if
`b - 1` is divisible by the square of a prime. -/
theorem monotonic_squares (b : ℕ) (hb : 2 ≤ b) :
    {n : ℕ | (Nat.digits b n).Pairwise (· ≥ ·) ∧ (Nat.digits b (n ^ 2)).Pairwise (· ≥ ·)}.Infinite
      ↔ ∃ p, p.Prime ∧ p ^ 2 ∣ b - 1 := by
  constructor
  · intro hinf
    by_contra hno
    push Not at hno
    have hsq : Squarefree (b - 1) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro x hx hxx
      exact hno x hx (by rw [pow_two]; exact hxx)
    apply hinf
    apply Set.Finite.subset (Set.finite_Iio (b ^ ((b + 3) * 2 ^ (b - 1))))
    rintro n ⟨h1, h2⟩
    have hl := digits_length_lt hb hsq h1 h2
    have := Nat.lt_base_pow_length_digits (b := b) (m := n) (by omega)
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) hl.le)
  · rintro ⟨p, hp, hpd⟩
    obtain ⟨k, hk⟩ := hpd
    have hp2 := hp.two_le
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hk; omega
      · exact h
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have hc : b - 1 = (q + 1) ^ 2 * k := by rw [hk]
    let f : ℕ → ℕ := fun L => (q + 1) * k * rep b (L + 1) + 1
    have hmono : StrictMono f := by
      apply strictMono_nat_of_lt_succ
      intro L
      simp only [f]
      rw [rep_succ' _ (L + 1)]
      have : 0 < (q + 1) * k * b ^ (L + 1) := by positivity
      nlinarith
    apply Set.infinite_of_injective_forall_mem hmono.injective
    intro L
    have hfam := family (q := q) (k := k) (c := b - 1) (by omega) hk1 hc L
    have hb1 : b - 1 + 1 = b := by omega
    rw [hb1] at hfam
    simp only [Set.mem_ofPred_eq, f]
    rw [← mono_iff_digits hb, ← mono_iff_digits hb]
    exact hfam

end MonoSq
