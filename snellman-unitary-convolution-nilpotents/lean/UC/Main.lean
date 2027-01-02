import UC.Ring

/-!
# Snellman's Question 5.9 has a negative answer

Snellman, "The ring of arithmetical functions with unitary convolution: divisorial and
topological properties", Archivum Math. 40 (2004), Question 5.9: "Are all [nilpotent elements,
zero divisors] of polynomial type?" By Theorem 5.7 (iii) of the paper, a non-unit f is of
polynomial type iff there is a finite set Q of primes with f(k) = 0 for every k coprime to all
p ∈ Q; equivalently (Definition 5.2) only finitely many of the pieces f_i (f restricted to the k
whose least prime factor is p_i) are non-zero.

We build F with F ⊕ F = 0 (so F is nilpotent, and a zero divisor) such that for every N some
m with all prime factors ≥ N has F(m) ≠ 0. Construction: at every node v of the infinite binary
tree (heap numbering: root 1, children 2v, 2v+1) put two primes, c_v = δ_{p_{2v}} and
d_v = δ_{p_{2v+1}} (p_i the i-th prime), and set
  F_v = F_{2v} F_{2v+1} + c_v d_v + F_{2v} c_v − F_{2v+1} d_v.
If g² = h² = c² = d² = 0 then (gh + cd + gc − hd)² = 0. The truncations `Fn k v` (the tree cut
k levels below v) have square zero, agree on every fixed m once k is large, and the limit F has
the monomial ∏_{|u| = k} c_u d_u with coefficient 1 for every k.
-/

open Finset

namespace UC

/-! ## Indicator functions -/

/-- δ_m, the indicator function of `m` (for `m ≠ 0`). -/
def delta (m : ℕ) : UA := ⟨fun n => if n = m ∧ n ≠ 0 then 1 else 0, by simp⟩

theorem delta_apply (m n : ℕ) : delta m n = if n = m ∧ n ≠ 0 then 1 else 0 := rfl

theorem delta_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    delta a * delta b = delta (a * b) := by
  ext n
  rw [mul_apply, delta_apply]
  by_cases hn : n = a * b
  · subst hn
    have hn0 : a * b ≠ 0 := Nat.mul_ne_zero ha hb
    rw [sum_eq_single (a, b)]
    · simp [delta_apply, ha, hb, hn0]
    · rintro ⟨x, y⟩ _ hne
      simp only [delta_apply]
      by_cases hx : x = a
      · by_cases hy : y = b
        · exact absurd (by rw [hx, hy]) hne
        · simp [hy]
      · simp [hx]
    · intro h; exfalso; apply h; rw [mem_udiv]; exact ⟨rfl, hn0, hab⟩
  · rw [if_neg (by tauto)]
    apply sum_eq_zero
    rintro ⟨x, y⟩ hxy
    rw [mem_udiv] at hxy
    simp only [delta_apply]
    by_cases hx : x = a
    · by_cases hy : y = b
      · exfalso; apply hn; rw [← hxy.1, hx, hy]
      · simp [hy]
    · simp [hx]

theorem delta_sq {p : ℕ} (hp : 1 < p) : delta p * delta p = 0 := by
  ext n
  rw [mul_apply, zero_apply]
  apply sum_eq_zero
  rintro ⟨x, y⟩ hxy
  rw [mem_udiv] at hxy
  simp only [delta_apply]
  by_cases hx : x = p
  · by_cases hy : y = p
    · exfalso
      have := hxy.2.2
      rw [hx, hy, Nat.coprime_self] at this
      omega
    · simp [hy]
  · simp [hx]

/-! ## Primes on the tree -/

/-- The `i`-th prime (from 0). -/
noncomputable def P (i : ℕ) : ℕ := Nat.nth Nat.Prime i

theorem P_prime (i : ℕ) : (P i).Prime := Nat.prime_nth_prime i

theorem P_strictMono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOf_prime

theorem P_inj {i j : ℕ} (h : P i = P j) : i = j := P_strictMono.injective h

theorem le_P (i : ℕ) : i ≤ P i := P_strictMono.id_le i

theorem P_lt_iff {i j : ℕ} : P i < P j ↔ i < j := P_strictMono.lt_iff_lt

theorem P_le_iff {i j : ℕ} : P i ≤ P j ↔ i ≤ j := P_strictMono.le_iff_le

theorem P_coprime {i j : ℕ} (h : i ≠ j) : (P i).Coprime (P j) :=
  (Nat.coprime_primes (P_prime i) (P_prime j)).2 (fun e => h (P_inj e))

/-- The two primes at node `v`. -/
noncomputable def cc (v : ℕ) : UA := delta (P (2 * v))
noncomputable def dd (v : ℕ) : UA := delta (P (2 * v + 1))

theorem cc_sq (v : ℕ) : cc v * cc v = 0 := delta_sq (P_prime _).one_lt
theorem dd_sq (v : ℕ) : dd v * dd v = 0 := delta_sq (P_prime _).one_lt

/-- The tree element cut `k` levels below node `v`. -/
noncomputable def Fn : ℕ → ℕ → UA
  | 0, _ => 0
  | k + 1, v => Fn k (2 * v) * Fn k (2 * v + 1) + cc v * dd v + Fn k (2 * v) * cc v
      - Fn k (2 * v + 1) * dd v

/-- The identity behind the construction. -/
theorem key_identity {R : Type*} [CommRing R] {g h c d : R} (hg : g * g = 0) (hh : h * h = 0)
    (hc : c * c = 0) (hd : d * d = 0) :
    (g * h + c * d + g * c - h * d) * (g * h + c * d + g * c - h * d) = 0 := by
  linear_combination (h ^ 2 + c ^ 2 + 2 * h * c) * hg + (d ^ 2 - 2 * g * d) * hh
    + (d ^ 2 + 2 * g * d) * hc + (-2 * h * c) * hd

theorem Fn_sq (k : ℕ) : ∀ v, Fn k v * Fn k v = 0 := by
  induction k with
  | zero => intro v; simp [Fn]
  | succ k ih =>
    intro v
    simp only [Fn]
    exact key_identity (ih _) (ih _) (cc_sq v) (dd_sq v)

/-! ## Vanishing off multiples of a set of primes -/

/-- `f` vanishes at every `m` that has no divisor in `S`. -/
def Van (S : Set ℕ) (f : UA) : Prop := ∀ m, f m ≠ 0 → ∃ p ∈ S, p ∣ m

theorem Van.mono {S T : Set ℕ} {f : UA} (h : Van S f) (hST : S ⊆ T) : Van T f :=
  fun m hm => let ⟨p, hp, hd⟩ := h m hm; ⟨p, hST hp, hd⟩

theorem Van.mul_right {S : Set ℕ} {f : UA} (h : Van S f) (g : UA) : Van S (f * g) := by
  intro m hm
  rw [mul_apply] at hm
  obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_sum_ne_zero hm
  rw [mem_udiv] at hx
  have hf : f x.1 ≠ 0 := fun e => hne (by rw [e, zero_mul])
  obtain ⟨p, hp, hd⟩ := h _ hf
  exact ⟨p, hp, hd.trans ⟨x.2, hx.1.symm⟩⟩

theorem Van.mul_left {S : Set ℕ} {f : UA} (h : Van S f) (g : UA) : Van S (g * f) := by
  rw [mul_comm]; exact h.mul_right g

theorem Van.add {S : Set ℕ} {f g : UA} (hf : Van S f) (hg : Van S g) : Van S (f + g) := by
  intro m hm
  rw [add_apply] at hm
  by_cases h : f m = 0
  · exact hg m (by rw [h, zero_add] at hm; exact hm)
  · exact hf m h

theorem Van.neg {S : Set ℕ} {f : UA} (hf : Van S f) : Van S (-f) := by
  intro m hm
  rw [neg_apply, neg_ne_zero] at hm
  exact hf m hm

theorem Van.sub {S : Set ℕ} {f g : UA} (hf : Van S f) (hg : Van S g) : Van S (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Van_delta (q : ℕ) : Van {q} (delta q) := by
  intro m hm
  rw [delta_apply] at hm
  by_cases h : m = q ∧ m ≠ 0
  · exact ⟨q, rfl, by rw [h.1]⟩
  · simp [h] at hm

/-- Primes of index at least `a`. -/
def Big (a : ℕ) : Set ℕ := {p | ∃ i, a ≤ i ∧ p = P i}

theorem Van_diff (j : ℕ) : ∀ v, Van (Big (2 ^ (j + 1) * v)) (Fn (j + 1) v - Fn j v) := by
  induction j with
  | zero =>
    intro v
    have : Fn 1 v - Fn 0 v = cc v * dd v := by simp [Fn]
    rw [this]
    refine ((Van_delta _).mono ?_).mul_right _
    rintro p rfl
    exact ⟨2 * v, by simp, rfl⟩
  | succ j ih =>
    intro v
    have e : Fn (j + 1 + 1) v - Fn (j + 1) v =
        (Fn (j + 1) (2 * v) - Fn j (2 * v)) * Fn (j + 1) (2 * v + 1)
        + Fn j (2 * v) * (Fn (j + 1) (2 * v + 1) - Fn j (2 * v + 1))
        + (Fn (j + 1) (2 * v) - Fn j (2 * v)) * cc v
        - (Fn (j + 1) (2 * v + 1) - Fn j (2 * v + 1)) * dd v := by
      have h1 : Fn (j + 1 + 1) v = Fn (j + 1) (2 * v) * Fn (j + 1) (2 * v + 1) + cc v * dd v
          + Fn (j + 1) (2 * v) * cc v - Fn (j + 1) (2 * v + 1) * dd v := rfl
      have h0 : Fn (j + 1) v = Fn j (2 * v) * Fn j (2 * v + 1) + cc v * dd v
          + Fn j (2 * v) * cc v - Fn j (2 * v + 1) * dd v := rfl
      rw [h1, h0]; ring
    have h1 : Big (2 ^ (j + 1) * (2 * v)) ⊆ Big (2 ^ (j + 1 + 1) * v) := by
      rintro p ⟨i, hi, rfl⟩; exact ⟨i, by rw [pow_succ]; linarith, rfl⟩
    have h2 : Big (2 ^ (j + 1) * (2 * v + 1)) ⊆ Big (2 ^ (j + 1 + 1) * v) := by
      rintro p ⟨i, hi, rfl⟩
      refine ⟨i, ?_, rfl⟩
      rw [pow_succ]
      nlinarith [Nat.one_le_two_pow (n := j + 1)]
    rw [e]
    exact ((((ih (2 * v)).mono h1).mul_right _).add (((ih (2 * v + 1)).mono h2).mul_left _)).add
      (((ih (2 * v)).mono h1).mul_right _) |>.sub (((ih (2 * v + 1)).mono h2).mul_right _)

/-- If every prime factor of `m` has index `< 2^(j+1)`, the truncations at levels `j` and `j+1`
agree at `m` (for the root). -/
theorem Fn_succ_eq (j m : ℕ) (hm : ∀ i, P i ∣ m → i < 2 ^ (j + 1)) :
    Fn (j + 1) 1 m = Fn j 1 m := by
  by_contra h
  have h' : (Fn (j + 1) 1 - Fn j 1) m ≠ 0 := by rw [sub_apply]; exact sub_ne_zero.2 h
  obtain ⟨p, ⟨i, hi, rfl⟩, hd⟩ := Van_diff j 1 m h'
  have := hm i hd
  rw [mul_one] at hi
  omega

theorem Fn_stable (j₀ m : ℕ) (hm : ∀ i, P i ∣ m → i < 2 ^ (j₀ + 1)) :
    ∀ K, j₀ ≤ K → Fn K 1 m = Fn j₀ 1 m := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K hK ih =>
    rw [Fn_succ_eq K m, ih]
    intro i hi
    have := hm i hi
    calc i < 2 ^ (j₀ + 1) := this
      _ ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Prime factors of `m ≠ 0` have index at most `m`, hence less than `2^(m+1)`. -/
theorem idx_small {m : ℕ} (hm : m ≠ 0) : ∀ i, P i ∣ m → i < 2 ^ (m + 1) := by
  intro i hi
  have h1 : P i ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hi
  have h2 : m < 2 ^ (m + 1) := by
    calc m < 2 ^ m := Nat.lt_two_pow_self
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := le_P i
  omega

/-! ## The limit element -/

/-- The limit of the truncations: `F m = Fn m 1 m`. -/
noncomputable def F : UA := ⟨fun m => Fn m 1 m, by simp [Fn]⟩

theorem F_apply (m : ℕ) : F m = Fn m 1 m := rfl

theorem F_eq_Fn {m K : ℕ} (hK : m ≤ K) : F m = Fn K 1 m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [F_apply, Fn_stable m m (idx_small hm) K hK]

/-- `F ⊕ F = 0`: F is nilpotent. -/
theorem F_sq : F * F = 0 := by
  ext m
  rw [mul_apply, zero_apply]
  have : ∑ x ∈ udiv m, F x.1 * F x.2 = ∑ x ∈ udiv m, Fn m 1 x.1 * Fn m 1 x.2 := by
    apply sum_congr rfl
    rintro ⟨a, b⟩ hx
    rw [mem_udiv] at hx
    have hm : 0 < m := Nat.pos_of_ne_zero hx.2.1
    have ha : a ≤ m := Nat.le_of_dvd hm ⟨b, hx.1.symm⟩
    have hb : b ≤ m := Nat.le_of_dvd hm ⟨a, by rw [← hx.1, Nat.mul_comm]⟩
    rw [F_eq_Fn ha, F_eq_Fn hb]
  rw [this, ← mul_apply, Fn_sq, zero_apply]

/-! ## The depth-k monomial -/

/-- Product of the primes at the nodes `j` levels below `v`. -/
noncomputable def M : ℕ → ℕ → ℕ
  | 0, v => P (2 * v) * P (2 * v + 1)
  | j + 1, v => M j (2 * v) * M j (2 * v + 1)

theorem M_ne_zero (j : ℕ) : ∀ v, M j v ≠ 0 := by
  induction j with
  | zero => intro v; simp [M, (P_prime _).ne_zero]
  | succ j ih => intro v; simp [M, ih]

theorem M_primes (j : ℕ) : ∀ v p, p.Prime → p ∣ M j v →
    ∃ i, 2 ^ (j + 1) * v ≤ i ∧ i < 2 ^ (j + 1) * (v + 1) ∧ p = P i := by
  induction j with
  | zero =>
    intro v p hp hd
    simp only [M] at hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · exact ⟨2 * v, by simp, by simp <;> omega,
        (Nat.prime_dvd_prime_iff_eq hp (P_prime _)).1 h⟩
    · exact ⟨2 * v + 1, by simp, by simp <;> omega,
        (Nat.prime_dvd_prime_iff_eq hp (P_prime _)).1 h⟩
  | succ j ih =>
    intro v p hp hd
    simp only [M] at hd
    have e : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [pow_succ]; ring
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · obtain ⟨i, h1, h2, rfl⟩ := ih _ p hp h
      refine ⟨i, ?_, ?_, rfl⟩
      · rw [e]; nlinarith
      · rw [e]; nlinarith [Nat.one_le_two_pow (n := j + 1)]
    · obtain ⟨i, h1, h2, rfl⟩ := ih _ p hp h
      refine ⟨i, ?_, ?_, rfl⟩
      · rw [e]; nlinarith [Nat.one_le_two_pow (n := j + 1)]
      · rw [e]; nlinarith

theorem M_coprime (j v : ℕ) : (M j (2 * v)).Coprime (M j (2 * v + 1)) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  obtain ⟨i, _, hi2, rfl⟩ := M_primes j _ p hp h1
  obtain ⟨i', hi1', _, e⟩ := M_primes j _ _ hp h2
  have := P_inj e
  subst this
  nlinarith

/-! ## Killing small primes: a ring homomorphism -/

/-- All prime factors of `m` are at least `N`. -/
def Large (N m : ℕ) : Prop := ∀ p, p.Prime → p ∣ m → N ≤ p

open Classical in
/-- Restriction to the `m` whose prime factors are all `≥ N`. -/
noncomputable def kill (N : ℕ) (f : UA) : UA :=
  ⟨fun m => if Large N m then f m else 0, by split_ifs <;> simp⟩

theorem kill_apply_of_large {N m : ℕ} (h : Large N m) (f : UA) : kill N f m = f m := by
  unfold kill; exact if_pos h

theorem kill_apply_of_not {N m : ℕ} (h : ¬ Large N m) (f : UA) : kill N f m = 0 := by
  unfold kill; exact if_neg h

theorem kill_add (N : ℕ) (f g : UA) : kill N (f + g) = kill N f + kill N g := by
  ext m; by_cases h : Large N m
  · simp only [add_apply, sub_apply, kill_apply_of_large h]
  · simp only [add_apply, sub_apply, kill_apply_of_not h]; ring

theorem kill_sub (N : ℕ) (f g : UA) : kill N (f - g) = kill N f - kill N g := by
  ext m; by_cases h : Large N m
  · simp only [add_apply, sub_apply, kill_apply_of_large h]
  · simp only [add_apply, sub_apply, kill_apply_of_not h]; ring

theorem kill_mul (N : ℕ) (f g : UA) : kill N (f * g) = kill N f * kill N g := by
  ext m
  rw [mul_apply]
  by_cases h : Large N m
  · rw [kill_apply_of_large h, mul_apply]
    apply sum_congr rfl
    rintro ⟨a, b⟩ hx
    rw [mem_udiv] at hx
    have ha : Large N a := fun p hp hd => h p hp (hd.trans ⟨b, hx.1.symm⟩)
    have hb : Large N b := fun p hp hd => h p hp (hd.trans ⟨a, by rw [← hx.1, Nat.mul_comm]⟩)
    rw [kill_apply_of_large ha, kill_apply_of_large hb]
  · rw [kill_apply_of_not h]
    symm
    apply sum_eq_zero
    rintro ⟨a, b⟩ hx
    rw [mem_udiv] at hx
    simp only [Large, not_forall] at h
    obtain ⟨p, hp, hd, hlt⟩ := h
    rw [← hx.1] at hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h' | h'
    · rw [kill_apply_of_not (fun hl => hlt (hl p hp h')), zero_mul]
    · rw [kill_apply_of_not (fun hl => hlt (hl p hp h')), mul_zero]

theorem kill_zero (N : ℕ) : kill N 0 = 0 := by
  ext m; by_cases h : Large N m
  · rw [kill_apply_of_large h]
  · rw [kill_apply_of_not h]; rfl

theorem kill_delta_big {N p : ℕ} (hp : p.Prime) (h : N ≤ p) : kill N (delta p) = delta p := by
  ext m
  by_cases hl : Large N m
  · rw [kill_apply_of_large hl]
  · rw [kill_apply_of_not hl, delta_apply]
    split_ifs with hm
    · exfalso; apply hl; rw [hm.1]
      intro q hq hd
      rw [(Nat.prime_dvd_prime_iff_eq hq hp).1 hd]; exact h
    · rfl

theorem kill_delta_small {N p : ℕ} (hp : p.Prime) (h : p < N) : kill N (delta p) = 0 := by
  ext m
  by_cases hl : Large N m
  · rw [kill_apply_of_large hl, delta_apply, zero_apply]
    split_ifs with hm
    · exfalso; have := hl p hp (by rw [hm.1]); omega
    · rfl
  · rw [kill_apply_of_not hl, zero_apply]

/-- Killing the primes above depth `k` turns the truncation at depth `k+1` into the single
monomial δ_{M}. Stated for node `v` at depth `k - j` (so `2^k ≤ 2^j v` and
`2^j (v+1) ≤ 2^(k+1)`). -/
theorem kill_Fn (k : ℕ) : ∀ j v, 2 ^ k ≤ 2 ^ j * v → 2 ^ j * (v + 1) ≤ 2 ^ (k + 1) →
    kill (P (2 ^ (k + 1))) (Fn (j + 1) v) = delta (M j v) := by
  intro j
  induction j with
  | zero =>
    intro v h1 h2
    simp only [pow_zero, one_mul] at h1 h2
    have e : Fn 1 v = cc v * dd v := by simp [Fn]
    have hk : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    rw [e, kill_mul, cc, dd, kill_delta_big (P_prime _) (P_le_iff.2 (by omega)),
      kill_delta_big (P_prime _) (P_le_iff.2 (by omega)),
      delta_mul (P_prime _).ne_zero (P_prime _).ne_zero (P_coprime (by omega))]
    rfl
  | succ j ih =>
    intro v h1 h2
    have e2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    have hj : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hA := ih (2 * v) (by rw [e2] at h1; nlinarith) (by rw [e2] at h2; nlinarith)
    have hB := ih (2 * v + 1) (by rw [e2] at h1; nlinarith) (by rw [e2] at h2; nlinarith)
    have hv : 2 * v + 1 < 2 ^ (k + 1) := by
      have : 2 * (v + 1) ≤ 2 ^ (j + 1) * (v + 1) := by
        rw [e2]; nlinarith
      omega
    have hc : kill (P (2 ^ (k + 1))) (cc v) = 0 :=
      kill_delta_small (P_prime _) (P_lt_iff.2 (by omega))
    have hd : kill (P (2 ^ (k + 1))) (dd v) = 0 :=
      kill_delta_small (P_prime _) (P_lt_iff.2 hv)
    rw [Fn, kill_sub, kill_add, kill_add, kill_mul, kill_mul, kill_mul, kill_mul, hA, hB, hc, hd,
      delta_mul (M_ne_zero _ _) (M_ne_zero _ _) (M_coprime _ _)]
    simp [M]

/-- The depth-`k` monomial has coefficient 1 in F. -/
theorem F_M (k : ℕ) : F (M k 1) = 1 := by
  have hM := M_ne_zero k 1
  -- prime factors of M k 1 have index in [2^(k+1), 2^(k+2))
  have hidx : ∀ i, P i ∣ M k 1 → 2 ^ (k + 1) ≤ i ∧ i < 2 ^ (k + 1 + 1) := by
    intro i hi
    obtain ⟨i', h1, h2, e⟩ := M_primes k 1 (P i) (P_prime i) hi
    have := P_inj e
    subst this
    refine ⟨by simpa using h1, ?_⟩
    rw [pow_succ]; simpa [mul_two] using h2
  have hstab : ∀ K, k + 1 ≤ K → Fn K 1 (M k 1) = Fn (k + 1) 1 (M k 1) :=
    Fn_stable (k + 1) (M k 1) (fun i hi => (hidx i hi).2)
  have hlarge : Large (P (2 ^ (k + 1))) (M k 1) := by
    intro p hp hd
    obtain ⟨i, h1, _, rfl⟩ := M_primes k 1 p hp hd
    exact P_le_iff.2 (by simpa using h1)
  rw [F_eq_Fn (le_max_left (M k 1) (k + 1)), hstab _ (le_max_right _ _),
    ← kill_apply_of_large hlarge, kill_Fn k k 1 (by simp) (by rw [pow_succ]),
    delta_apply, if_pos ⟨rfl, hM⟩]

/-! ## Main theorem -/

/-- **Snellman, Question 5.9: no.** There is an arithmetical function F with F ⊕ F = 0 (so F
is nilpotent, hence a zero divisor) which is not of polynomial type: for every N there is
m ≠ 0, all of whose prime factors are `≥ N`, with F(m) ≠ 0. -/
theorem question_5_9 :
    ∃ F : UA, F * F = 0 ∧ ∀ N : ℕ, ∃ m : ℕ, m ≠ 0 ∧ F m ≠ 0 ∧ ∀ p, p.Prime → p ∣ m → N ≤ p := by
  refine ⟨F, F_sq, fun N => ⟨M N 1, M_ne_zero N 1, by rw [F_M]; norm_num, ?_⟩⟩
  intro p hp hd
  obtain ⟨i, h1, _, rfl⟩ := M_primes N 1 p hp hd
  have : N < 2 ^ (N + 1) * 1 := by
    rw [mul_one]
    calc N < 2 ^ N := Nat.lt_two_pow_self
      _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := le_P i
  omega

/-- The same, in the form of Theorem 5.7 (iii): for every finite set Q of primes, F is non-zero
at some k coprime to every element of Q. -/
theorem question_5_9' :
    ∃ F : UA, F * F = 0 ∧ ∀ Q : Finset ℕ, ∃ k : ℕ, F k ≠ 0 ∧ ∀ p ∈ Q, p.Prime → ¬ p ∣ k := by
  obtain ⟨F, hF, h⟩ := question_5_9
  refine ⟨F, hF, fun Q => ?_⟩
  obtain ⟨m, _, hm, hlarge⟩ := h (Q.sup id + 1)
  refine ⟨m, hm, fun p hpQ hp hd => ?_⟩
  have h1 := hlarge p hp hd
  have h2 : p ≤ Q.sup id := Finset.le_sup (f := id) hpQ
  omega

/-- And in the form of Definition 5.2: the pieces f_i are non-zero for infinitely many i, i.e.
F is non-zero at numbers with arbitrarily large least prime factor. -/
theorem one_lt_M (j : ℕ) : ∀ v, 1 < M j v := by
  induction j with
  | zero =>
    intro v; simp only [M]
    exact Nat.one_lt_mul_iff.2 ⟨(P_prime _).pos, (P_prime _).pos, Or.inl (P_prime _).one_lt⟩
  | succ j ih =>
    intro v; simp only [M]
    exact Nat.one_lt_mul_iff.2 ⟨by linarith [ih (2 * v)], by linarith [ih (2 * v + 1)],
      Or.inl (ih _)⟩

theorem question_5_9'' :
    ∃ F : UA, F * F = 0 ∧ ∀ N : ℕ, ∃ m : ℕ, 1 < m ∧ N ≤ m.minFac ∧ F m ≠ 0 := by
  refine ⟨F, F_sq, fun N => ⟨M N 1, one_lt_M N 1, ?_, by rw [F_M]; norm_num⟩⟩
  have hm1 : M N 1 ≠ 1 := (one_lt_M N 1).ne'
  obtain ⟨i, h1, _, e⟩ := M_primes N 1 _ (Nat.minFac_prime hm1) (Nat.minFac_dvd _)
  rw [e]
  have : N < 2 ^ (N + 1) * 1 := by
    rw [mul_one]
    calc N < 2 ^ N := Nat.lt_two_pow_self
      _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := le_P i
  omega

end UC
