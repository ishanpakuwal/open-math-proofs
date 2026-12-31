/-
  Evans, Greene and Van Veen, "Nullities for a class of 0-1 symmetric Toeplitz band matrices",
  Electron. J. Linear Algebra 37 (2021), DOI 10.13001/ela.2021.5705: Conjectures 6.4 and 6.5,
  for every odd k and every n ≥ 1.

  Headline theorems (end of file):
  * `SymT.conjecture_6_4` : Odd k → (∃ L, Even L ∧ GCycle n k L) → N0 n k = 0
  * `SymT.conjecture_6_5` : Odd k → (N0 = NN ∨ N0 = 0 ∨ N0 = 1) ∧ (1 < N0 → N0 = NN) ∧
      (N0 = 1 → Odd n ∧ N0 ≤ NN ∧ (nonzero skew-symmetric kernel vector → N0 = NN))
  Definitions in the paper's terms: `Smat` = S(n,k), `Amat` = A(n,k), `N0`, `NN` their nullities
  over ℚ, `GEdge`/`GCycle` = the graph G(n,k) of Evans–Greene–Van Veen (LAA 2020, Section 2).
  Nothing about G(n,k) or N(n,k) is assumed: the link between the cycles of G(n,k) and both
  nullities is proved here.
-/
import Mathlib
open Polynomial Finset BigOperators Matrix

namespace SymT
noncomputable section

def sig (k : ℕ) : ℚ[X] := ∑ i ∈ range k, X ^ i
def Phi (c : ℚ) (k : ℕ) : ℚ[X] := sig k * (1 + C c * X ^ (k + 1))

def Mat (c : ℚ) (n k : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j =>
  if (i : ℕ) < j ∧ (j : ℕ) ≤ i + k then 1 else if (j : ℕ) < i ∧ (i : ℕ) ≤ j + k then c else 0

def pv {n : ℕ} (v : Fin n → ℚ) : ℚ[X] := ∑ i : Fin n, C (v i) * X ^ (i : ℕ)

lemma coeff_fsum (M : ℕ) (f : ℕ → ℚ) (d : ℕ) :
    (∑ j ∈ range M, C (f j) * X ^ j).coeff d = if d < M then f d else 0 := by
  rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]; simp [Finset.mem_range]

lemma coeff_sig (k d : ℕ) : (sig k).coeff d = if d < k then 1 else 0 := by
  unfold sig; rw [finsetSum_coeff]; simp only [coeff_X_pow]; rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

lemma coeff_Phi (c : ℚ) (k d : ℕ) : (Phi c k).coeff d =
    (if d < k then 1 else 0) + c * (if k + 1 ≤ d ∧ d - (k + 1) < k then 1 else 0) := by
  unfold Phi
  rw [mul_add, mul_one, coeff_add, coeff_sig,
    show sig k * (C c * X ^ (k + 1)) = C c * (sig k * X ^ (k+1)) by ring,
    coeff_C_mul, coeff_mul_X_pow', coeff_sig]
  congr 1; split_ifs <;> simp_all

lemma pv_coeff {n : ℕ} (v : Fin n → ℚ) (d : ℕ) :
    (pv v).coeff d = if h : d < n then v ⟨d, h⟩ else 0 := by
  unfold pv
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨d, h⟩]
    · simp
    · intro b _ hb; rw [if_neg]; intro hm; apply hb; ext; simp [hm]
    · simp
  · refine sum_eq_zero (fun i _ => ?_)
    rw [if_neg]; have := i.2; omega

lemma Mat_mulVec (c : ℚ) {n k : ℕ} (v : Fin n → ℚ) (i : Fin n) :
    (Mat c n k *ᵥ v) i = (Phi c k * pv v).coeff ((i : ℕ) + k) := by
  unfold pv
  rw [mul_sum, finsetSum_coeff]
  simp only [mulVec, dotProduct]
  refine sum_congr rfl (fun j _ => ?_)
  rw [show Phi c k * (C (v j) * X ^ (j : ℕ)) = C (v j) * (Phi c k * X ^ (j : ℕ)) by ring,
    coeff_C_mul, coeff_mul_X_pow']
  simp only [Mat, of_apply]
  have hi := i.2; have hj := j.2
  split_ifs <;> (try rw [coeff_Phi]) <;> (try split_ifs) <;> first | ring1 | (exfalso; omega) | simp_all <;> omega

lemma dvd_two_block (M : ℕ) (hM : 1 ≤ M) (e : ℚ) (R : ℚ[X])
    (hR : ∀ d, 2 * M ≤ d → R.coeff d = 0) :
    (X ^ M - C e) ∣ R ↔ ∀ j < M, R.coeff j + e * R.coeff (j + M) = 0 := by
  set lo := ∑ j ∈ range M, C (R.coeff j) * X ^ j
  set hi := ∑ j ∈ range M, C (R.coeff (j + M)) * X ^ j
  have hsplit : R = (X ^ M - C e) * hi + (lo + C e * hi) := by
    ext d
    rw [show (X ^ M - C e) * hi + (lo + C e * hi) = lo + X ^ M * hi by ring]
    rw [coeff_add, coeff_X_pow_mul', coeff_fsum]
    by_cases h1 : d < M
    · rw [if_pos h1, if_neg (by omega)]; ring
    · rw [if_neg h1, if_pos (by omega), coeff_fsum]
      by_cases h2 : d - M < M
      · rw [if_pos h2, Nat.sub_add_cancel (by omega)]; ring
      · rw [if_neg h2, hR d (by push_neg at h1 h2; omega)]; ring
  have hmonic : (X ^ M - C e).Monic := monic_X_pow_sub_C e (by omega)
  have hdeg : (X ^ M - C e).natDegree = M := natDegree_X_pow_sub_C e
  have hZ : ∀ d, (lo + C e * hi).coeff d = if d < M then R.coeff d + e * R.coeff (d + M) else 0 := by
    intro d; rw [coeff_add, coeff_C_mul, coeff_fsum, coeff_fsum]; split_ifs <;> ring
  constructor
  · intro h j hj
    have h2 : (X ^ M - C e) ∣ (lo + C e * hi) := by
      have := dvd_sub h (dvd_mul_right (X ^ M - C e) hi)
      rwa [show R - (X ^ M - C e) * hi = lo + C e * hi by
        conv_lhs => rw [hsplit]
        ring] at this
    have h3 : lo + C e * hi = 0 := by
      by_contra hne
      have := natDegree_le_of_dvd h2 hne
      rw [hdeg] at this
      have hle : (lo + C e * hi).natDegree < M := by
        rcases Nat.lt_or_ge (lo + C e * hi).natDegree M with h | h
        · exact h
        · exfalso
          have hc := hZ (lo + C e * hi).natDegree
          rw [if_neg (by omega)] at hc
          exact hne (leadingCoeff_eq_zero.mp hc)
      omega
    have := hZ j
    rw [h3, coeff_zero, if_pos hj] at this
    exact this.symm
  · intro h
    have h3 : lo + C e * hi = 0 := by
      ext d; rw [hZ, coeff_zero]; split_ifs with hd
      · exact h d hd
      · rfl
    rw [hsplit, h3, add_zero]; exact dvd_mul_right _ _


lemma sig_mul (k : ℕ) : (X - C 1) * sig k = X ^ k - C 1 := by
  unfold sig
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, mul_add, ih]; simp; ring

lemma dvd_sig_iff (k : ℕ) (Q : ℚ[X]) :
    sig k ∣ Q ↔ ∃ l : ℚ, (X ^ k - C 1) ∣ Q - C l * sig k := by
  constructor
  · rintro ⟨R, rfl⟩
    have hroot : (X - C 1) ∣ R - C (R.eval 1) := by
      rw [dvd_iff_isRoot]; simp
    obtain ⟨R', hR'⟩ := hroot
    refine ⟨R.eval 1, R', ?_⟩
    rw [← sig_mul]
    linear_combination (sig k) * hR'
  · rintro ⟨l, h⟩
    have h1 : sig k ∣ Q - C l * sig k := dvd_trans ⟨X - C 1, by rw [← sig_mul]; ring⟩ h
    have := dvd_add h1 (dvd_mul_left (sig k) (C l))
    simpa using this

lemma coprime_sig (k : ℕ) (c : ℚ) (he : (sig k).eval (-c) ≠ 0) :
    IsCoprime (sig k) (X ^ (k + 1) - C (-c)) := by
  set e := (sig k).eval (-c)
  have hroot : (X - C (-c)) ∣ sig k - C e := by rw [dvd_iff_isRoot]; simp [e]
  obtain ⟨B, hB⟩ := hroot
  have hs := sig_mul k
  rw [C_1] at hs
  refine ⟨C e⁻¹ * (1 + B * X * (X - 1)), - C e⁻¹ * B, ?_⟩
  have hee : C e * C e⁻¹ = (1 : ℚ[X]) := by rw [← C_mul, mul_inv_cancel₀ he, C_1]
  linear_combination (C e⁻¹) * hB + (C e⁻¹ * B * X) * hs + hee

lemma sig_eval_neg_one (t : ℕ) : (sig (2 * t + 1)).eval (-1) = 1 := by
  unfold sig
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      eval_add, eval_add, ih]
    simp only [eval_pow, eval_X]
    rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, pow_succ, pow_mul]; norm_num

lemma sig_eval_one (k : ℕ) : (sig k).eval 1 = k := by
  unfold sig; simp [eval_finsetSum]

lemma Phi_eq (c : ℚ) (hc : c ^ 2 = 1) (k : ℕ) :
    Phi c k = C c * (sig k * (X ^ (k + 1) - C (-c))) := by
  unfold Phi
  have : C c * C c = (1 : ℚ[X]) := by rw [← C_mul, ← sq, hc, C_1]
  rw [C_neg]
  linear_combination (-sig k) * this

lemma dvd_Phi_iff (c : ℚ) (hc : c ^ 2 = 1) (k : ℕ) (he : (sig k).eval (-c) ≠ 0) (Q : ℚ[X]) :
    Phi c k ∣ Q ↔ sig k ∣ Q ∧ (X ^ (k + 1) - C (-c)) ∣ Q := by
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have hu : IsUnit (C c) := isUnit_C.mpr (Ne.isUnit hc0)
  rw [Phi_eq c hc, hu.mul_left_dvd]
  constructor
  · intro h; exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
  · rintro ⟨h1, h2⟩; exact (coprime_sig k c he).mul_dvd h1 h2

/-! ## The parameters r, s, q and the index maps -/

def rr (n k : ℕ) : ℕ := (n + k) % k
def ss (n k : ℕ) : ℕ := (n + k) % (k + 1)
def qq (n k : ℕ) : ℕ := (n + k) / (k + 1)
def pp (n k : ℕ) : ℕ := (n + k) / k

lemma rr_lt {n k : ℕ} (hk : 1 ≤ k) : rr n k < k := Nat.mod_lt _ (by omega)
lemma ss_le {n k : ℕ} : ss n k ≤ k := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
lemma m_eq_r (n k : ℕ) : n + k = pp n k * k + rr n k := by
  unfold pp rr; rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
lemma m_eq_s (n k : ℕ) : n + k = qq n k * (k + 1) + ss n k := by
  unfold qq ss; rw [mul_comm]; exact (Nat.div_add_mod _ _).symm

/-- (j - r) mod k -/
def rho' (r k j : ℕ) : ℕ := if r ≤ j then j - r else j + k - r
/-- (j' - s) mod (k+1) -/
def sg' (s k j : ℕ) : ℕ := if s ≤ j then j - s else j + k + 1 - s
/-- the sign in the second family -/
def wt' (c : ℚ) (q s j : ℕ) : ℚ := (-c) ^ q * (if s ≤ j then 1 else -c)

/-- low and high blocks -/
def Av (k : ℕ) (Q : ℚ[X]) (j : ℕ) : ℚ := if j < k then Q.coeff j else 0
def Bv (m k : ℕ) (Q : ℚ[X]) (i : ℕ) : ℚ := if i < k then Q.coeff (m + i) else 0

lemma Q_split (m k : ℕ) (hkm : k ≤ m) (Q : ℚ[X])
    (hQ : ∀ d, (k ≤ d ∧ d < m) ∨ m + k ≤ d → Q.coeff d = 0) :
    Q = (∑ j ∈ range k, C (Q.coeff j) * X ^ j) +
      X ^ m * ∑ i ∈ range k, C (Q.coeff (m + i)) * X ^ i := by
  ext d
  rw [coeff_add, coeff_X_pow_mul', coeff_fsum]
  by_cases h1 : d < k
  · rw [if_pos h1, if_neg (by omega)]; ring
  · rw [if_neg h1, zero_add]
    split_ifs with h2
    · rw [coeff_fsum]; split_ifs with h3
      · congr 1; omega
      · exact hQ d (Or.inr (by omega))
    · exact hQ d (Or.inl ⟨by omega, by omega⟩)

lemma eqs_iff_aux (c : ℚ) (hc : c ^ 2 = 1) (m k r s p q : ℕ) (hk : 1 ≤ k) (hkm : k + 1 ≤ m)
    (hmr : m = p * k + r) (hms : m = q * (k + 1) + s) (hr : r < k) (hs : s ≤ k)
    (he : (sig k).eval (-c) ≠ 0) (Q : ℚ[X])
    (hQ : ∀ d, (k ≤ d ∧ d < m) ∨ m + k ≤ d → Q.coeff d = 0) :
    Phi c k ∣ Q ↔ ∃ l : ℚ, (∀ j < k, Q.coeff j + Bv m k Q (rho' r k j) = l) ∧
      (∀ j ≤ k, Av k Q j + wt' c q s j * Bv m k Q (sg' s k j) = 0) := by
  set a := ∑ j ∈ range k, C (Q.coeff j) * X ^ j with ha
  set b := ∑ i ∈ range k, C (Q.coeff (m + i)) * X ^ i with hb
  have hsplit := Q_split m k (by omega) Q hQ
  rw [← ha, ← hb] at hsplit
  rw [dvd_Phi_iff c hc k he, dvd_sig_iff]
  have red1 : ∀ l : ℚ, (X ^ k - C 1) ∣ Q - C l * sig k ↔
      (X ^ k - C 1) ∣ a + X ^ r * b - C l * sig k := by
    intro l
    have hd : (X ^ k - C 1) ∣ (Q - C l * sig k) - (a + X ^ r * b - C l * sig k) := by
      rw [hsplit, show a + X ^ m * b - C l * sig k - (a + X ^ r * b - C l * sig k)
        = X ^ r * b * ((X ^ k) ^ p - (C 1) ^ p) by
          rw [hmr, pow_add, ← pow_mul, mul_comm k]; simp; ring]
      exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _
    constructor
    · intro h; have := dvd_sub h hd; simpa using this
    · intro h; have := dvd_add h hd; simpa using this
  have red2 : (X ^ (k + 1) - C (-c)) ∣ Q ↔
      (X ^ (k + 1) - C (-c)) ∣ a + C ((-c) ^ q) * X ^ s * b := by
    have hd : (X ^ (k + 1) - C (-c)) ∣ Q - (a + C ((-c) ^ q) * X ^ s * b) := by
      rw [hsplit, show a + X ^ m * b - (a + C ((-c) ^ q) * X ^ s * b)
        = X ^ s * b * ((X ^ (k + 1)) ^ q - (C (-c)) ^ q) by
          rw [hms, pow_add, ← pow_mul, mul_comm (k + 1)]; simp only [C_pow]; ring]
      exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _
    constructor
    · intro h; have := dvd_sub h hd; simpa using this
    · intro h; have := dvd_add h hd; simpa using this
  have ca : ∀ d, a.coeff d = if d < k then Q.coeff d else 0 := fun d => by rw [ha, coeff_fsum]
  have cXb : ∀ e d, (X ^ e * b).coeff d = if e ≤ d then Bv m k Q (d - e) else 0 := by
    intro e d; rw [coeff_X_pow_mul']; split_ifs <;> simp [hb, coeff_fsum, Bv]
  -- the two coefficient identities
  have E1 : ∀ l : ℚ, ∀ j < k, (a + X ^ r * b - C l * sig k).coeff j
      + 1 * (a + X ^ r * b - C l * sig k).coeff (j + k) = Q.coeff j + Bv m k Q (rho' r k j) - l := by
    intro l j hj
    simp only [coeff_add, coeff_sub, coeff_C_mul, cXb, ca, coeff_sig]
    have h1 : ¬ (j + k < k) := by omega
    have h2 : r ≤ j + k := by omega
    simp only [hj, h1, h2, if_true, if_false]
    unfold rho'
    by_cases h3 : r ≤ j
    · have h4 : ¬ (j + k - r < k) := by omega
      simp only [h3, if_true, Bv, h4, if_false]; ring
    · simp only [h3, if_false]; ring
  have E1z : ∀ l : ℚ, ∀ d, 2 * k ≤ d → (a + X ^ r * b - C l * sig k).coeff d = 0 := by
    intro l d hd
    simp only [coeff_add, coeff_sub, coeff_C_mul, cXb, ca, coeff_sig]
    have h1 : ¬ (d < k) := by omega
    simp only [h1, if_false]
    split_ifs <;> simp [Bv] <;> omega
  have E2 : ∀ j ≤ k, (a + C ((-c) ^ q) * X ^ s * b).coeff j
      + (-c) * (a + C ((-c) ^ q) * X ^ s * b).coeff (j + (k + 1)) =
      Av k Q j + wt' c q s j * Bv m k Q (sg' s k j) := by
    intro j hj
    simp only [coeff_add, mul_assoc, coeff_C_mul, cXb, ca]
    unfold Av wt' sg'
    have h1 : ¬ (j + (k + 1) < k) := by omega
    have h2 : s ≤ j + (k + 1) := by omega
    simp only [h1, h2, if_false, if_true]
    by_cases h3 : s ≤ j
    · have h4 : ¬ (j + (k + 1) - s < k) := by omega
      simp only [h3, if_true, Bv, h4, if_false]; ring
    · simp only [h3, if_false]
      rw [show j + (k + 1) - s = j + k + 1 - s by omega]; ring
  have E2z : ∀ d, 2 * (k + 1) ≤ d → (a + C ((-c) ^ q) * X ^ s * b).coeff d = 0 := by
    intro d hd
    simp only [coeff_add, mul_assoc, coeff_C_mul, cXb, ca]
    have h1 : ¬ (d < k) := by omega
    simp only [h1, if_false]
    split_ifs <;> simp [Bv] <;> omega
  constructor
  · rintro ⟨⟨l, h1⟩, h2⟩
    refine ⟨l, ?_, ?_⟩
    · rw [red1, dvd_two_block k hk 1 _ (E1z l)] at h1
      intro j hj; have := h1 j hj; rw [E1 l j hj] at this; linarith
    · rw [red2, dvd_two_block (k + 1) (by omega) (-c) _ E2z] at h2
      intro j hj; have := h2 j (by omega); rwa [E2 j hj] at this
  · rintro ⟨l, h1, h2⟩
    refine ⟨⟨l, ?_⟩, ?_⟩
    · rw [red1, dvd_two_block k hk 1 _ (E1z l)]
      intro j hj; rw [E1 l j hj, h1 j hj]; ring
    · rw [red2, dvd_two_block (k + 1) (by omega) (-c) _ E2z]
      intro j hj; rw [E2 j (by omega)]; exact h2 j (by omega)


/-! ## The reduced system on k+1 unknowns -/

/-- the map T, extended by T(k) = (k+s) mod (k+1) -/
def Th (n k j : ℕ) : ℕ :=
  if j < k then
    (if rho' (rr n k) k j + ss n k ≤ k then rho' (rr n k) k j + ss n k
      else rho' (rr n k) k j + ss n k - (k + 1))
  else (if ss n k = 0 then k else ss n k - 1)

/-- (i + s) mod (k+1) -/
def sinv (s k i : ℕ) : ℕ := if i + s ≤ k then i + s else i + s - (k + 1)

def ext' {k : ℕ} (x : Fin (k + 1) → ℚ) (j : ℕ) : ℚ := if h : j < k + 1 then x ⟨j, h⟩ else 0

lemma ext'_add {k : ℕ} (x y : Fin (k + 1) → ℚ) (j : ℕ) : ext' (x + y) j = ext' x j + ext' y j := by
  unfold ext'; split_ifs <;> simp
lemma ext'_smul {k : ℕ} (a : ℚ) (x : Fin (k + 1) → ℚ) (j : ℕ) : ext' (a • x) j = a * ext' x j := by
  unfold ext'; split_ifs <;> simp
lemma ext'_zero {k : ℕ} (j : ℕ) : ext' (0 : Fin (k + 1) → ℚ) j = 0 := by
  unfold ext'; split_ifs <;> simp

def Sol (c : ℚ) (n k : ℕ) : Submodule ℚ ((Fin (k + 1) → ℚ) × ℚ) where
  carrier := {p | ext' p.1 k = 0 ∧ ext' p.1 (Th n k k) = 0 ∧ ∀ j < k,
    ext' p.1 j - wt' c (qq n k) (ss n k) (Th n k j) * ext' p.1 (Th n k j) = p.2}
  add_mem' := by
    rintro ⟨x, l⟩ ⟨y, l'⟩ ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.fst_add, ext'_add, h1, h1']; ring
    · simp only [Prod.fst_add, ext'_add, h2, h2']; ring
    · intro j hj; simp only [Prod.fst_add, Prod.snd_add, ext'_add]
      have e1 := h3 j hj; have e2 := h3' j hj; simp only at e1 e2; rw [← e1, ← e2]; ring
  zero_mem' := by
    refine ⟨ext'_zero _, ext'_zero _, fun j _ => ?_⟩
    simp [ext'_zero]
  smul_mem' := by
    rintro a ⟨x, l⟩ ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.smul_fst, ext'_smul, h1]; ring
    · simp only [Prod.smul_fst, ext'_smul, h2]; ring
    · intro j hj; simp only [Prod.smul_fst, Prod.smul_snd, ext'_smul, smul_eq_mul]
      have e1 := h3 j hj; simp only at e1; rw [← e1]; ring

lemma pv_add {n : ℕ} (v w : Fin n → ℚ) : pv (v + w) = pv v + pv w := by
  unfold pv; rw [← sum_add_distrib]; refine sum_congr rfl (fun i _ => ?_); simp; ring
lemma pv_smul {n : ℕ} (a : ℚ) (v : Fin n → ℚ) : pv (a • v) = C a * pv v := by
  unfold pv; rw [mul_sum]; refine sum_congr rfl (fun i _ => ?_); simp; ring

def Psi (c : ℚ) (n k : ℕ) : (Fin n → ℚ) →ₗ[ℚ] (Fin (k + 1) → ℚ) × ℚ where
  toFun v := (fun j => Av k (Phi c k * pv v) j,
    (Phi c k * pv v).coeff 0 + Bv (n + k) k (Phi c k * pv v) (rho' (rr n k) k 0))
  map_add' v w := by
    simp only [pv_add, mul_add, Av, Bv, coeff_add]
    ext j
    · simp only [Pi.add_apply, Prod.fst_add]; split_ifs <;> ring
    · simp only [Prod.snd_add]; split_ifs <;> ring
  map_smul' a v := by
    simp only [pv_smul, Av, Bv, RingHom.id_apply,
      show ∀ P : ℚ[X], Phi c k * (C a * P) = C a * (Phi c k * P) from fun P => by ring, coeff_C_mul]
    ext j
    · simp only [Pi.smul_apply, Prod.smul_fst, smul_eq_mul]; split_ifs <;> ring
    · simp only [Prod.smul_snd, smul_eq_mul]; split_ifs <;> ring

/-! index facts -/
section idx
variable {r s k : ℕ}

lemma rho'_lt (hr : r < k) {j : ℕ} (hj : j < k) : rho' r k j < k := by unfold rho'; split_ifs <;> omega
lemma sg'_sinv (hs : s ≤ k) {i : ℕ} (hi : i ≤ k) : sg' s k (sinv s k i) = i := by
  unfold sg' sinv; split_ifs <;> omega
lemma sinv_sg' (hs : s ≤ k) {j : ℕ} (hj : j ≤ k) : sinv s k (sg' s k j) = j := by
  unfold sg' sinv; split_ifs <;> omega
lemma sinv_le (hs : s ≤ k) {i : ℕ} (hi : i ≤ k) : sinv s k i ≤ k := by unfold sinv; split_ifs <;> omega
lemma sg'_le (hs : s ≤ k) {j : ℕ} (hj : j ≤ k) : sg' s k j ≤ k := by unfold sg'; split_ifs <;> omega
end idx

lemma Th_eq_sinv (n k j : ℕ) (hj : j < k) : Th n k j = sinv (ss n k) k (rho' (rr n k) k j) := by
  unfold Th sinv; rw [if_pos hj]
lemma Th_k_eq (n k : ℕ) (hk : 1 ≤ k) : Th n k k = sinv (ss n k) k k := by
  have := ss_le (n := n) (k := k)
  unfold Th sinv; rw [if_neg (by omega)]; split_ifs <;> omega
lemma Th_le (n k j : ℕ) (hk : 1 ≤ k) (hj : j ≤ k) : Th n k j ≤ k := by
  have hs := ss_le (n := n) (k := k)
  rcases Nat.lt_or_ge j k with h | h
  · rw [Th_eq_sinv n k j h]; exact sinv_le hs (by have := rho'_lt (rr_lt (n := n) hk) h; omega)
  · rw [show j = k by omega, Th_k_eq n k hk]; exact sinv_le hs le_rfl

lemma wt'_sq (c : ℚ) (hc : c ^ 2 = 1) (q s j : ℕ) : wt' c q s j * wt' c q s j = 1 := by
  unfold wt'
  have h1 : ((-c) ^ q) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_sq, hc, one_pow]
  split_ifs <;> nlinarith [h1]

/-- the kernel conditions on Q -/
lemma Q_supp (c : ℚ) (n k : ℕ) (hn : 1 ≤ n) (v : Fin n → ℚ)
    (hv : Mat c n k *ᵥ v = 0) :
    ∀ d, (k ≤ d ∧ d < n + k) ∨ n + k + k ≤ d → (Phi c k * pv v).coeff d = 0 := by
  rintro d (⟨h1, h2⟩ | h)
  · have := Mat_mulVec c (k := k) v ⟨d - k, by omega⟩
    rw [hv] at this; simp only [Pi.zero_apply] at this
    rw [Nat.sub_add_cancel h1] at this; exact this.symm
  · rw [coeff_mul]
    refine sum_eq_zero (fun x hx => ?_)
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_Phi, pv_coeff]
    by_cases h3 : x.2 < n
    · rw [dif_pos h3, if_neg (by omega), if_neg (by omega)]; ring
    · rw [dif_neg h3]; ring


lemma eqs_iff (c : ℚ) (hc : c ^ 2 = 1) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (he : (sig k).eval (-c) ≠ 0) (Q : ℚ[X])
    (hQ : ∀ d, (k ≤ d ∧ d < n + k) ∨ n + k + k ≤ d → Q.coeff d = 0) :
    Phi c k ∣ Q ↔ ∃ l : ℚ, (∀ j < k, Q.coeff j + Bv (n + k) k Q (rho' (rr n k) k j) = l) ∧
      (∀ j ≤ k, Av k Q j + wt' c (qq n k) (ss n k) j * Bv (n + k) k Q (sg' (ss n k) k j) = 0) :=
  eqs_iff_aux c hc (n + k) k (rr n k) (ss n k) (pp n k) (qq n k) hk (by omega) (m_eq_r n k)
    (m_eq_s n k) (rr_lt hk) ss_le he Q hQ

lemma sg'_Th (n k j : ℕ) (hk : 1 ≤ k) (hj : j < k) : sg' (ss n k) k (Th n k j) = rho' (rr n k) k j := by
  rw [Th_eq_sinv n k j hj, sg'_sinv ss_le (by have := rho'_lt (rr_lt (n := n) hk) hj; omega)]
lemma sg'_Thk (n k : ℕ) (hk : 1 ≤ k) : sg' (ss n k) k (Th n k k) = k := by
  rw [Th_k_eq n k hk, sg'_sinv ss_le le_rfl]

lemma ext'_Psi (c : ℚ) (n k : ℕ) (v : Fin n → ℚ) (j : ℕ) (hj : j ≤ k) :
    ext' (Psi c n k v).1 j = Av k (Phi c k * pv v) j := by
  unfold ext'; rw [dif_pos (by omega)]; rfl

lemma wt'_ne (c : ℚ) (hc : c ^ 2 = 1) (q s j : ℕ) : wt' c q s j ≠ 0 := by
  intro h; have := wt'_sq c hc q s j; rw [h] at this; simp at this

lemma Psi_mem (c : ℚ) (hc : c ^ 2 = 1) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (he : (sig k).eval (-c) ≠ 0) (v : Fin n → ℚ) (hv : Mat c n k *ᵥ v = 0) :
    Psi c n k v ∈ Sol c n k := by
  obtain ⟨l, h1, h2⟩ := (eqs_iff c hc n k hn hk he _ (Q_supp c n k hn v hv)).mp (dvd_mul_right _ _)
  set Q := Phi c k * pv v
  have hTk := Th_le n k k hk le_rfl
  have hB : ∀ j ≤ k, Bv (n + k) k Q (sg' (ss n k) k j) = - wt' c (qq n k) (ss n k) j * Av k Q j := by
    intro j hj
    have := h2 j hj
    have hw := wt'_sq c hc (qq n k) (ss n k) j
    linear_combination (wt' c (qq n k) (ss n k) j) * this - (Bv (n + k) k Q (sg' (ss n k) k j)) * hw
  refine ⟨?_, ?_, ?_⟩
  · rw [ext'_Psi c n k v k le_rfl]; simp [Av]
  · rw [ext'_Psi c n k v _ hTk]
    have := h2 _ hTk
    rw [sg'_Thk n k hk] at this; simp only [Bv, lt_irrefl, if_false, mul_zero, add_zero] at this
    exact this
  · intro j hj
    rw [ext'_Psi c n k v j hj.le, ext'_Psi c n k v _ (Th_le n k j hk hj.le)]
    have e1 := h1 j hj
    have e2 := hB _ (Th_le n k j hk hj.le)
    rw [sg'_Th n k j hk hj] at e2
    have e3 := h1 0 (by omega)
    have hw := wt'_sq c hc (qq n k) (ss n k) (Th n k j)
    show Av k Q j - _ = Q.coeff 0 + Bv (n + k) k Q (rho' (rr n k) k 0)
    rw [e3, show Av k Q j = Q.coeff j from if_pos hj]
    rw [e2] at e1; linarith

lemma Phi_coeff_zero (c : ℚ) (k : ℕ) (hk : 1 ≤ k) : (Phi c k).coeff 0 = 1 := by
  rw [coeff_Phi]; simp; omega

lemma Phi_ne (c : ℚ) (k : ℕ) (hk : 1 ≤ k) : Phi c k ≠ 0 := by
  intro h; have := Phi_coeff_zero c k hk; rw [h, coeff_zero] at this; exact zero_ne_one this

lemma Psi_inj (c : ℚ) (hc : c ^ 2 = 1) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (he : (sig k).eval (-c) ≠ 0) (v : Fin n → ℚ) (hv : Mat c n k *ᵥ v = 0)
    (h0 : Psi c n k v = 0) : v = 0 := by
  have hsupp := Q_supp c n k hn v hv
  obtain ⟨l, h1, h2⟩ := (eqs_iff c hc n k hn hk he _ hsupp).mp (dvd_mul_right _ _)
  set Q := Phi c k * pv v
  have hA : ∀ j ≤ k, Av k Q j = 0 := by
    intro j hj; rw [← ext'_Psi c n k v j hj, h0]; exact ext'_zero j
  have hBz : ∀ i < k, Q.coeff (n + k + i) = 0 := by
    intro i hi
    have := h2 (sinv (ss n k) k i) (sinv_le ss_le hi.le)
    rw [sg'_sinv ss_le hi.le, hA _ (sinv_le ss_le hi.le), zero_add] at this
    simp only [Bv, if_pos hi] at this
    exact (mul_eq_zero.mp this).resolve_left (wt'_ne c hc _ _ _)
  have hQ0 : Q = 0 := by
    rw [Q_split (n + k) k (by omega) Q hsupp]
    have e1 : ∑ j ∈ range k, C (Q.coeff j) * X ^ j = 0 :=
      sum_eq_zero (fun j hj => by
        have := hA j (by simp at hj; omega); simp only [Av, if_pos (by simpa using hj)] at this
        rw [this]; simp)
    have e2 : ∑ i ∈ range k, C (Q.coeff (n + k + i)) * X ^ i = 0 :=
      sum_eq_zero (fun i hi => by rw [hBz i (by simpa using hi)]; simp)
    rw [e1, e2]; simp
  have hp : pv v = 0 := (mul_eq_zero.mp hQ0).resolve_left (Phi_ne c k hk)
  funext i
  have := pv_coeff v i
  rw [hp, coeff_zero, dif_pos i.2] at this
  exact this.symm


lemma Phi_coeff_top (c : ℚ) (k : ℕ) (hk : 1 ≤ k) : (Phi c k).coeff (2 * k) = c := by
  rw [coeff_Phi, if_neg (by omega), if_pos ⟨by omega, by omega⟩]; ring

lemma Phi_natDegree (c : ℚ) (hc0 : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) : (Phi c k).natDegree = 2 * k := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro d hd
    rw [coeff_Phi, if_neg (by omega), if_neg (by omega)]; ring
  · rw [Phi_coeff_top c k hk]; exact hc0

lemma Psi_surj (c : ℚ) (hc : c ^ 2 = 1) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (he : (sig k).eval (-c) ≠ 0) (x : Fin (k + 1) → ℚ) (l : ℚ) (hx : (x, l) ∈ Sol c n k) :
    ∃ v : Fin n → ℚ, Mat c n k *ᵥ v = 0 ∧ Psi c n k v = (x, l) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  simp only at hx1 hx2 hx3
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  set B : ℕ → ℚ := fun i =>
    - wt' c (qq n k) (ss n k) (sinv (ss n k) k i) * ext' x (sinv (ss n k) k i) with hBdef
  set Q : ℚ[X] := (∑ j ∈ range k, C (ext' x j) * X ^ j) +
    X ^ (n + k) * ∑ i ∈ range k, C (B i) * X ^ i with hQdef
  have cQ : ∀ d, Q.coeff d = if d < k then ext' x d else
      if n + k ≤ d ∧ d - (n + k) < k then B (d - (n + k)) else 0 := by
    intro d
    simp only [hQdef, coeff_add, coeff_X_pow_mul', coeff_fsum]
    by_cases h1 : d < k
    · simp only [h1, if_true, show ¬ (n + k ≤ d) by omega, if_false, add_zero]
    · simp only [h1, if_false, zero_add]
      by_cases h2 : n + k ≤ d
      · simp only [h2, true_and, if_true, coeff_fsum]
      · simp only [h2, false_and, if_false]
  have hQ : ∀ d, (k ≤ d ∧ d < n + k) ∨ n + k + k ≤ d → Q.coeff d = 0 := by
    intro d hd; rw [cQ]; split_ifs <;> first | rfl | omega
  have cA : ∀ j, Av k Q j = if j < k then ext' x j else 0 := by
    intro j; unfold Av; rw [cQ]; split_ifs <;> rfl
  have cB : ∀ i, Bv (n + k) k Q i = if i < k then B i else 0 := by
    intro i; unfold Bv; rw [cQ]
    split_ifs with h1 h2 h3 <;> first | rfl | omega | (congr 1; omega)
  have hI : ∀ j < k, Q.coeff j + Bv (n + k) k Q (rho' (rr n k) k j) = l := by
    intro j hj
    rw [cQ, if_pos hj, cB, if_pos (rho'_lt (rr_lt hk) hj), ← hx3 j hj, Th_eq_sinv n k j hj]
    simp only [hBdef]; ring
  have hII : ∀ j ≤ k, Av k Q j + wt' c (qq n k) (ss n k) j * Bv (n + k) k Q (sg' (ss n k) k j) = 0 := by
    intro j hj
    rw [cA, cB]
    by_cases hsg : sg' (ss n k) k j < k
    · rw [if_pos hsg]
      simp only [hBdef, sinv_sg' ss_le hj]
      have hw := wt'_sq c hc (qq n k) (ss n k) j
      by_cases hjk : j < k
      · rw [if_pos hjk]; linear_combination (- ext' x j) * hw
      · rw [if_neg hjk, show j = k by omega, hx1]; ring
    · rw [if_neg hsg, mul_zero, add_zero]
      have h1 : sg' (ss n k) k j = k := by have := sg'_le (ss_le (n := n) (k := k)) hj; omega
      have h2 : j = Th n k k := by
        have := sinv_sg' (ss_le (n := n) (k := k)) hj; rw [h1] at this
        rw [Th_k_eq n k hk]; exact this.symm
      split_ifs
      · rw [h2]; exact hx2
      · rfl
  obtain ⟨P, hPQ⟩ := (eqs_iff c hc n k hn hk he Q hQ).mpr ⟨l, hI, hII⟩
  have hPdeg : ∀ d, n ≤ d → P.coeff d = 0 := by
    intro d hd
    by_cases hP : P = 0
    · rw [hP, coeff_zero]
    · have hQ0 : Q ≠ 0 := by rw [hPQ]; exact mul_ne_zero (Phi_ne c k hk) hP
      have hdeg : Q.natDegree = 2 * k + P.natDegree := by
        rw [hPQ, natDegree_mul (Phi_ne c k hk) hP, Phi_natDegree c hc0 k hk]
      have hlc : Q.coeff Q.natDegree ≠ 0 := by
        rw [← leadingCoeff]; exact leadingCoeff_ne_zero.mpr hQ0
      have hlt : Q.natDegree < n + k + k := by
        by_contra hge; exact hlc (hQ _ (Or.inr (by omega)))
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨fun i => P.coeff i, ?_, ?_⟩
  · have hpv : pv (fun i : Fin n => P.coeff i) = P := by
      ext d; rw [pv_coeff]; split_ifs with h
      · rfl
      · exact (hPdeg d (by omega)).symm
    have hpv' : Phi c k * pv (fun i : Fin n => P.coeff i) = Q := by rw [hpv, hPQ]
    funext i
    rw [Mat_mulVec, hpv', Pi.zero_apply]
    exact hQ _ (Or.inl ⟨by omega, by have := i.2; omega⟩)
  · have hpv : pv (fun i : Fin n => P.coeff i) = P := by
      ext d; rw [pv_coeff]; split_ifs with h
      · rfl
      · exact (hPdeg d (by omega)).symm
    have hpv' : Phi c k * pv (fun i : Fin n => P.coeff i) = Q := by rw [hpv, hPQ]
    refine Prod.ext ?_ ?_
    · funext j
      show Av k (Phi c k * pv (fun i : Fin n => P.coeff i)) j = x j
      rw [hpv', cA]
      split_ifs with hj
      · unfold ext'; rw [dif_pos (by omega)]
      · have hj' : (j : ℕ) = k := by have := j.2; omega
        have : ext' x k = x j := by
          unfold ext'; rw [dif_pos (by omega)]; congr 1; ext; simp [hj']
        rw [← this, hx1]
    · show (Phi c k * pv (fun i : Fin n => P.coeff i)).coeff 0 +
        Bv (n + k) k (Phi c k * pv (fun i : Fin n => P.coeff i)) (rho' (rr n k) k 0) = l
      rw [hpv']; exact hI 0 (by omega)

theorem nullity_eq_Sol (c : ℚ) (hc : c ^ 2 = 1) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (he : (sig k).eval (-c) ≠ 0) :
    Module.finrank ℚ (LinearMap.ker (toLin' (Mat c n k))) = Module.finrank ℚ (Sol c n k) := by
  have hmem : ∀ v : LinearMap.ker (toLin' (Mat c n k)), Mat c n k *ᵥ (v : Fin n → ℚ) = 0 := by
    intro v; have := v.2; rwa [LinearMap.mem_ker, toLin'_apply] at this
  let f : LinearMap.ker (toLin' (Mat c n k)) →ₗ[ℚ] Sol c n k :=
    LinearMap.codRestrict (Sol c n k)
      ((Psi c n k).comp (LinearMap.ker (toLin' (Mat c n k))).subtype)
      (fun v => Psi_mem c hc n k hn hk he v.1 (hmem v))
  have hinj : Function.Injective f := by
    intro v w hvw
    have h1 : Psi c n k (v.1 - w.1) = 0 := by
      have h : Psi c n k v.1 = Psi c n k w.1 := congrArg Subtype.val hvw
      rw [map_sub, h, sub_self]
    have h2 : Mat c n k *ᵥ (v.1 - w.1) = 0 := by rw [mulVec_sub, hmem v, hmem w, sub_self]
    have := Psi_inj c hc n k hn hk he _ h2 h1
    exact Subtype.ext (sub_eq_zero.mp this)
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨x, l⟩, hx⟩
    obtain ⟨v, hv, hPsi⟩ := Psi_surj c hc n k hn hk he x l hx
    refine ⟨⟨v, by rw [LinearMap.mem_ker, toLin'_apply]; exact hv⟩, ?_⟩
    apply Subtype.ext
    simp only [f, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply]
    exact hPsi
  exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq

end
end SymT


namespace SymC

def rho' (r k j : ℕ) : ℕ := if r ≤ j then j - r else j + k - r
def sinv (s k i : ℕ) : ℕ := if i + s ≤ k then i + s else i + s - (k + 1)
def Tg (r s k j : ℕ) : ℕ := if j < k then sinv s k (rho' r k j) else sinv s k k

section T
variable {r s k : ℕ} (hr : r < k) (hs : s ≤ k)
include hr hs

lemma Tg_le {j : ℕ} (hj : j ≤ k) : Tg r s k j ≤ k := by
  unfold Tg sinv rho'; split_ifs <;> omega

lemma Tg_inj {j1 j2 : ℕ} (h1 : j1 ≤ k) (h2 : j2 ≤ k) (h : Tg r s k j1 = Tg r s k j2) : j1 = j2 := by
  unfold Tg sinv rho' at h; split_ifs at h <;> omega

lemma iter_le (i : ℕ) {j : ℕ} (hj : j ≤ k) : (Tg r s k)^[i] j ≤ k := by
  induction i with
  | zero => simpa
  | succ i ih => rw [Function.iterate_succ_apply']; exact Tg_le hr hs ih

lemma iter_inj (i : ℕ) {j1 j2 : ℕ} (h1 : j1 ≤ k) (h2 : j2 ≤ k)
    (h : (Tg r s k)^[i] j1 = (Tg r s k)^[i] j2) : j1 = j2 := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih (Tg_inj hr hs (iter_le hr hs i h1) (iter_le hr hs i h2) h)

lemma exists_period {j : ℕ} (hj : j ≤ k) : ∃ N, 0 < N ∧ (Tg r s k)^[N] j = j := by
  have hmap : ∀ i ∈ range (k + 2), (Tg r s k)^[i] j ∈ range (k + 1) := by
    intro i _; simp only [mem_range]; have := iter_le hr hs i hj; omega
  obtain ⟨a, ha, b, hb, hab, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmap
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · refine ⟨b - a, by omega, ?_⟩
    apply iter_inj hr hs a (iter_le hr hs _ hj) hj
    rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact heq.symm
  · refine ⟨a - b, by omega, ?_⟩
    apply iter_inj hr hs b (iter_le hr hs _ hj) hj
    rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]; exact heq

lemma per_pos {j : ℕ} (hj : j ≤ k) : 0 < Function.minimalPeriod (Tg r s k) j := by
  obtain ⟨N, hN, h⟩ := exists_period hr hs hj
  exact Function.minimalPeriod_pos_of_mem_periodicPts ⟨N, hN, h⟩

end T

/-! ## The lift -/

/-- F(x) = x + s - r - [x mod (k+1) < r], written with floor divisions -/
def F (r s k : ℕ) (x : ℤ) : ℤ := x + s - r - (x / (k + 1) - (x - r) / (k + 1))

section lift
variable {r s k : ℕ}

lemma F_add (x t : ℤ) : F r s k (x + (k + 1) * t) = F r s k x + (k + 1) * t := by
  unfold F
  have hk : ((k : ℤ) + 1) ≠ 0 := by positivity
  rw [Int.add_mul_ediv_left _ _ hk, show x + (k + 1) * t - r = (x - r) + (k + 1) * t by ring,
    Int.add_mul_ediv_left _ _ hk]
  ring

lemma F_mono : Monotone (F r s k) := by
  have hk : (0 : ℤ) < (k : ℤ) + 1 := by positivity
  have m1 : Monotone (fun x : ℤ => x - x / (k + 1)) := by
    apply monotone_int_of_le_succ
    intro x
    have : (x + 1) / ((k : ℤ) + 1) ≤ x / (k + 1) + 1 := by
      calc (x + 1) / ((k : ℤ) + 1) ≤ (x + 1 * ((k : ℤ) + 1)) / (k + 1) :=
            Int.ediv_le_ediv hk (by linarith)
        _ = x / (k + 1) + 1 := Int.add_mul_ediv_right _ _ (ne_of_gt hk)
    linarith
  have m2 : Monotone (fun x : ℤ => (x - r) / (k + 1)) := by
    intro x y hxy; exact Int.ediv_le_ediv hk (by linarith)
  intro x y hxy
  have := m1 hxy; have := m2 hxy
  simp only at *
  unfold F; linarith

lemma ediv_small (k : ℕ) (z : ℤ) (h0 : 0 ≤ z) (h1 : z < k + 1) : z / ((k : ℤ) + 1) = 0 :=
  Int.ediv_eq_zero_of_lt h0 h1

lemma ediv_neg_small (k : ℕ) (z : ℤ) (h0 : -(k + 1) ≤ z) (h1 : z < 0) : z / ((k : ℤ) + 1) = -1 := by
  have hk : ((k : ℤ) + 1) ≠ 0 := by positivity
  have := Int.add_mul_ediv_right z 1 hk
  rw [one_mul, ediv_small k _ (by linarith) (by linarith)] at this
  linarith

lemma F_nat (hr : r < k) {y : ℕ} (hy : y < k) :
    F r s k y = y + s - r - (if y < r then 1 else 0) := by
  unfold F
  rw [ediv_small k y (by positivity) (by push_cast; omega)]
  split_ifs with h
  · rw [ediv_neg_small k _ (by push_cast; omega) (by push_cast; omega)]; ring
  · rw [ediv_small k _ (by push_cast; omega) (by push_cast; omega)]; ring

lemma Fiter_add (i : ℕ) (x t : ℤ) : (F r s k)^[i] (x + (k + 1) * t) = (F r s k)^[i] x + (k + 1) * t := by
  induction i generalizing x with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, F_add, ih]

lemma Fiter_mono (i : ℕ) : Monotone (F r s k)^[i] := Monotone.iterate F_mono i

/-- winding contribution of one step -/
def ee (r s k y : ℕ) : ℤ :=
  if y < r then (if y + k - r + s ≤ k then -1 else 0) else (if y - r + s ≤ k then 0 else 1)
def aa (r y : ℕ) : ℤ := if y < r then 1 else 0

lemma F_step (hr : r < k) (hs : s ≤ k) {y : ℕ} (hy : y < k) :
    F r s k y = (Tg r s k y : ℤ) + (k + 1) * ee r s k y := by
  rw [F_nat hr hy]
  unfold Tg sinv rho' ee
  rw [if_pos hy]
  split_ifs <;> push_cast [*] <;> omega

lemma sign_step (hr : r < k) (hs : s ≤ k) {y : ℕ} (hy : y < k) :
    (s ≤ Tg r s k y ↔ Even (ee r s k y + aa r y)) := by
  unfold Tg sinv rho' ee aa
  rw [if_pos hy]
  split_ifs <;> simp <;> omega

end lift

/-! ## Monotone maps commuting with a translation -/

lemma mono_fix (G : ℤ → ℤ) (hG : Monotone G) (d : ℕ) (hd : 1 ≤ d) (x : ℤ)
    (h : G^[d] x = x) : G x = x := by
  have up : x ≤ G x → ∀ i, x ≤ G^[i] x := by
    intro hx i; induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply]; exact le_trans ih ((Monotone.iterate hG i) hx)
  have dn : G x ≤ x → ∀ i, G^[i] x ≤ x := by
    intro hx i; induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply]; exact le_trans ((Monotone.iterate hG i) hx) ih
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rcases le_total x (G x) with h1 | h1
  · have h2 : G x ≤ G^[d' + 1] x := by
      rw [Function.iterate_succ_apply']; exact hG (up h1 d')
    rw [h] at h2; exact le_antisymm (by linarith) h1
  · have h2 : G^[d' + 1] x ≤ G x := by
      rw [Function.iterate_succ_apply']; exact hG (dn h1 d')
    rw [h] at h2; exact le_antisymm h1 (by linarith)

lemma shift_int (G : ℤ → ℤ) (L : ℤ) (hc : ∀ x, G (x + L) = G x + L) (x t : ℤ) :
    G (x + L * t) = G x + L * t := by
  induction t using Int.induction_on generalizing x with
  | zero => simp
  | succ t ih => rw [show x + L * (t + 1) = (x + L * t) + L by ring, hc, ih]; ring
  | pred t ih =>
    have := hc (x + L * (-t - 1))
    rw [show x + L * (-t - 1) + L = x + L * (-t) by ring, ih] at this
    linarith

lemma mono_trans (G : ℤ → ℤ) (hG : Monotone G) (L : ℤ) (hL : 0 < L)
    (hc : ∀ x, G (x + L) = G x + L) (x y a : ℤ) (hx : G x = x) (hy : G y = y + L * a) : a = 0 := by
  set t := (y - x) / L
  set y' := y + L * (-t)
  have hmod := Int.mul_ediv_add_emod (y - x) L
  have h0 := Int.emod_nonneg (y - x) (ne_of_gt hL)
  have h1 := Int.emod_lt_of_pos (y - x) hL
  have hy'1 : x ≤ y' := by simp only [y']; nlinarith
  have hy'2 : y' ≤ x + L := by simp only [y']; nlinarith
  have hGy' : G y' = y' + L * a := by simp only [y']; rw [shift_int G L hc, hy]; ring
  have hGGy' : G (G y') = y' + L * a + L * a := by rw [hGy', shift_int G L hc, hGy']
  have e1 : G (G x) ≤ G (G y') := hG (hG hy'1)
  have e2 : G (G y') ≤ G (G (x + L)) := hG (hG hy'2)
  rw [hc, hx, hc, hx, hGGy'] at e2
  rw [hx, hx, hGGy'] at e1
  have hlt : y' < x + L := by simp only [y']; nlinarith
  rcases lt_trichotomy a 0 with ha | ha | ha
  · nlinarith
  · exact ha
  · nlinarith

/-! ## Orbits of T and their lifts -/

section orbit
variable {r s k : ℕ} (hr : r < k) (hs : s ≤ k)
include hr hs

lemma lift_eq {j : ℕ} (hP : ∀ i, (Tg r s k)^[i] j < k) (N : ℕ) :
    (F r s k)^[N] (j : ℤ) = ((Tg r s k)^[N] j : ℤ) + (k + 1) * ∑ i ∈ range N, ee r s k ((Tg r s k)^[i] j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, F_add, F_step hr hs (hP N), sum_range_succ,
      Function.iterate_succ_apply']
    ring

lemma disp_eq {j : ℕ} (hP : ∀ i, (Tg r s k)^[i] j < k) (N : ℕ) :
    (F r s k)^[N] (j : ℤ) = (j : ℤ) + N * ((s : ℤ) - r) - ∑ i ∈ range N, aa r ((Tg r s k)^[i] j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := lift_eq hr hs hP N
    have h2 : F r s k (((Tg r s k)^[N] j : ℕ) : ℤ) =
        ((Tg r s k)^[N] j : ℤ) + s - r - aa r ((Tg r s k)^[N] j) := F_nat hr (hP N)
    rw [Function.iterate_succ_apply', h1, F_add, h2, sum_range_succ]
    rw [h1] at ih
    push_cast; linarith

/-- winding number of the cycle through j -/
noncomputable def wind (r s k j : ℕ) : ℤ :=
  ∑ i ∈ range (Function.minimalPeriod (Tg r s k) j), ee r s k ((Tg r s k)^[i] j)

lemma F_per {j : ℕ} (hP : ∀ i, (Tg r s k)^[i] j < k) :
    (F r s k)^[Function.minimalPeriod (Tg r s k) j] (j : ℤ) = j + (k + 1) * wind r s k j := by
  rw [lift_eq hr hs hP, Function.iterate_minimalPeriod]; rfl

lemma F_per_mul {j : ℕ} (hP : ∀ i, (Tg r s k)^[i] j < k) (t : ℕ) :
    (F r s k)^[Function.minimalPeriod (Tg r s k) j * t] (j : ℤ) = j + (k + 1) * (t * wind r s k j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [mul_add, mul_one, add_comm, Function.iterate_add_apply, ih, Fiter_add, F_per hr hs hP]
    push_cast; ring

lemma small_eq (a b : ℕ) (ha : a ≤ k) (hb : b ≤ k) (u : ℤ) (h : (a : ℤ) = b + (k + 1) * u) : a = b := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · nlinarith
  · subst hu; simpa using h
  · nlinarith

theorem wind_coprime {j : ℕ} (hj : j < k) (hP : ∀ i, (Tg r s k)^[i] j < k) :
    Nat.Coprime (Function.minimalPeriod (Tg r s k) j) (wind r s k j).natAbs := by
  set ℓ := Function.minimalPeriod (Tg r s k) j
  set w := wind r s k j
  set d := Nat.gcd ℓ w.natAbs
  have hℓ : 0 < ℓ := per_pos hr hs hj.le
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hℓ
  obtain ⟨ℓ', hℓ'⟩ : d ∣ ℓ := Nat.gcd_dvd_left _ _
  obtain ⟨w', hw'⟩ : (d : ℤ) ∣ w := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  set G : ℤ → ℤ := fun x => (F r s k)^[ℓ'] x - (k + 1) * w'
  have hGm : Monotone G := fun x y h => by
    simp only [G]; have := Fiter_mono (r := r) (s := s) (k := k) ℓ' h; linarith
  have hGit : ∀ t x, G^[t] x = (F r s k)^[ℓ' * t] x - (k + 1) * (w' * t) := by
    intro t; induction t with
    | zero => intro x; simp
    | succ t ih =>
      intro x
      rw [Function.iterate_succ_apply', ih]
      simp only [G]
      rw [show (F r s k)^[ℓ' * t] x - (k + 1) * (w' * t) =
        (F r s k)^[ℓ' * t] x + (k + 1) * (-(w' * t)) by ring, Fiter_add,
        ← Function.iterate_add_apply, show ℓ' + ℓ' * t = ℓ' * (t + 1) by ring]
      push_cast; ring
  have hGd : G^[d] (j : ℤ) = j := by
    rw [hGit, show ℓ' * d = ℓ by rw [hℓ']; ring, F_per hr hs hP]
    change (j : ℤ) + (k + 1) * w - _ = _
    rw [hw']; ring
  have hG1 := mono_fix G hGm d hd j hGd
  simp only [G] at hG1
  rw [lift_eq hr hs hP] at hG1
  have hT : (Tg r s k)^[ℓ'] j = j :=
    small_eq hr hs ((Tg r s k)^[ℓ'] j) j (iter_le hr hs _ hj.le) hj.le
      (w' - ∑ i ∈ range ℓ', ee r s k ((Tg r s k)^[i] j)) (by linarith)
  have hdvd : ℓ ∣ ℓ' := (Function.IsPeriodicPt.minimalPeriod_dvd hT)
  have hℓ'pos : 0 < ℓ' := by
    rcases Nat.eq_zero_or_pos ℓ' with h | h
    · rw [h] at hℓ'; omega
    · exact h
  have := Nat.le_of_dvd hℓ'pos hdvd
  have hd1 : d = 1 := by
    rcases Nat.lt_or_ge d 2 with h | h
    · omega
    · exfalso; rw [hℓ'] at this; nlinarith
  exact hd1

theorem same_period {j1 j2 : ℕ} (hj1 : j1 < k) (hj2 : j2 < k)
    (hP1 : ∀ i, (Tg r s k)^[i] j1 < k) (hP2 : ∀ i, (Tg r s k)^[i] j2 < k) :
    Function.minimalPeriod (Tg r s k) j1 = Function.minimalPeriod (Tg r s k) j2 ∧
      wind r s k j1 = wind r s k j2 := by
  set ℓ1 := Function.minimalPeriod (Tg r s k) j1
  set ℓ2 := Function.minimalPeriod (Tg r s k) j2
  set w1 := wind r s k j1
  set w2 := wind r s k j2
  set G : ℤ → ℤ := fun x => (F r s k)^[ℓ1 * ℓ2] x - (k + 1) * (ℓ2 * w1)
  have hGm : Monotone G := fun x y h => by
    simp only [G]; have := Fiter_mono (r := r) (s := s) (k := k) (ℓ1 * ℓ2) h; linarith
  have hGc : ∀ x, G (x + (k + 1)) = G x + (k + 1) := by
    intro x; simp only [G]
    have := Fiter_add (r := r) (s := s) (k := k) (ℓ1 * ℓ2) x 1
    rw [mul_one] at this; rw [this]; ring
  have hG1 : G j1 = j1 := by simp only [G]; rw [F_per_mul hr hs hP1]; ring
  have hG2 : G j2 = j2 + (k + 1) * (ℓ1 * w2 - ℓ2 * w1) := by
    simp only [G]; rw [mul_comm ℓ1 ℓ2, F_per_mul hr hs hP2]; push_cast; ring
  have key := mono_trans G hGm (k + 1) (by positivity) hGc j1 j2 _ hG1 hG2
  have e : (ℓ1 : ℤ) * w2 = ℓ2 * w1 := by linarith
  have c1 := wind_coprime hr hs hj1 hP1
  have c2 := wind_coprime hr hs hj2 hP2
  have d1 : ℓ1 ∣ ℓ2 := by
    have : ℓ1 ∣ ℓ2 * w1.natAbs := by
      have h := congrArg Int.natAbs e
      rw [Int.natAbs_mul, Int.natAbs_mul] at h
      simp only [Int.natAbs_natCast] at h
      exact ⟨w2.natAbs, by rw [← h]⟩
    exact c1.dvd_of_dvd_mul_right this
  have d2 : ℓ2 ∣ ℓ1 := by
    have : ℓ2 ∣ ℓ1 * w2.natAbs := by
      have h := congrArg Int.natAbs e
      rw [Int.natAbs_mul, Int.natAbs_mul] at h
      simp only [Int.natAbs_natCast] at h
      exact ⟨w1.natAbs, by rw [h]⟩
    exact c2.dvd_of_dvd_mul_right this
  have hl : ℓ1 = ℓ2 := Nat.dvd_antisymm d1 d2
  refine ⟨hl, ?_⟩
  have hpos : (0 : ℤ) < ℓ1 := by exact_mod_cast per_pos hr hs hj1.le
  rw [hl] at e hpos
  exact (mul_left_cancel₀ (ne_of_gt hpos) e).symm

end orbit

/-! ## Counting: a free cyclic action has size divisible by the period -/

lemma card_dvd_of_free (f : ℕ → ℕ) (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∀ U : Finset ℕ, (∀ x ∈ U, f x ∈ U) → (∀ x ∈ U, ∀ y ∈ U, f x = f y → x = y) →
      (∀ x ∈ U, Function.minimalPeriod f x = ℓ) → ℓ ∣ U.card := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
  intro hinv hinj hper
  rcases U.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]; simp
  · have hit : ∀ i, f^[i] x ∈ U := by
      intro i; induction i with
      | zero => simpa
      | succ i ihi => rw [Function.iterate_succ_apply']; exact hinv _ ihi
    set O := (range ℓ).image (fun i => f^[i] x)
    have hOU : O ⊆ U := by
      intro y hy; simp only [O, mem_image] at hy; obtain ⟨i, _, rfl⟩ := hy; exact hit i
    have hOc : O.card = ℓ := by
      rw [card_image_of_injOn, card_range]
      intro a ha b hb hab
      have hx' := hper x hx
      have := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := x)
      rw [hx'] at this
      exact this (by simpa using ha) (by simpa using hb) hab
    have hfx : f^[ℓ] x = x := by rw [← hper x hx]; exact Function.iterate_minimalPeriod
    set U' := U \ O
    have hlt : U' ⊂ U := by
      refine Finset.sdiff_ssubset hOU ⟨x, ?_⟩
      simp only [O, mem_image, mem_range]; exact ⟨0, hℓ, rfl⟩
    have hU'inv : ∀ y ∈ U', f y ∈ U' := by
      intro y hy
      rw [mem_sdiff] at hy ⊢
      refine ⟨hinv y hy.1, fun hfy => hy.2 ?_⟩
      simp only [O, mem_image, mem_range] at hfy ⊢
      obtain ⟨i, hi, hfi⟩ := hfy
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        refine ⟨ℓ - 1, by omega, hinj _ (hit _) _ hy.1 ?_⟩
        rw [← Function.iterate_succ_apply' f (ℓ - 1), show (ℓ - 1).succ = ℓ by omega, hfx]
        simpa using hfi
      · refine ⟨i - 1, by omega, hinj _ (hit _) _ hy.1 ?_⟩
        rw [← Function.iterate_succ_apply' f (i - 1), show (i - 1).succ = i by omega, hfi]
    have := ih U' hlt hU'inv (fun a ha b hb => hinj a (sdiff_subset ha) b (sdiff_subset hb))
      (fun a ha => hper a (sdiff_subset ha))
    have hcard : U'.card + O.card = U.card := card_sdiff_add_card_eq_card hOU
    rw [hOc] at hcard
    obtain ⟨t, ht⟩ := this
    exact ⟨t + 1, by rw [← hcard, ht]; ring⟩

/-! ## The reduced system -/

section sys
variable {r s k : ℕ} (hr : r < k) (hs : s ≤ k)

/-- the reduced system: unknowns X 0..X k, and l -/
def Sys (r s k : ℕ) (ω : ℕ → ℚ) (X : ℕ → ℚ) (l : ℚ) : Prop :=
  X k = 0 ∧ X (Tg r s k k) = 0 ∧ ∀ j < k, X j - ω (Tg r s k j) * X (Tg r s k j) = l

include hr hs

/-- along the path through k -/
lemma path_prop (ω : ℕ → ℚ) (hω : ∀ y, ω y = 1 ∨ ω y = -1) (X : ℕ → ℚ) (l : ℚ)
    (hX : Sys r s k ω X l) :
    ∃ E : ℤ, E % 2 = ((Function.minimalPeriod (Tg r s k) k - 1 : ℕ) : ℤ) % 2 ∧ l * E = 0 ∧
      (l = 0 → ∀ i, X ((Tg r s k)^[i] k) = 0) := by
  obtain ⟨h1, h2, h3⟩ := hX
  set p := Function.minimalPeriod (Tg r s k) k
  have hp : 0 < p := per_pos hr hs le_rfl
  have hpk : (Tg r s k)^[p] k = k := Function.iterate_minimalPeriod
  have hne : ∀ i, 0 < i → i < p → (Tg r s k)^[i] k < k := by
    intro i hi0 hip
    have hle := iter_le hr hs i (le_refl k)
    rcases Nat.lt_or_ge ((Tg r s k)^[i] k) k with h | h
    · exact h
    · exfalso
      have heq : (Tg r s k)^[i] k = k := by omega
      have := Function.IsPeriodicPt.minimalPeriod_le hi0 heq
      omega
  -- backward recursion
  have key : ∀ t, t ≤ p - 1 → ∃ E : ℤ, E % 2 = (t : ℤ) % 2 ∧ X ((Tg r s k)^[p - t] k) = l * E := by
    intro t
    induction t with
    | zero => intro _; exact ⟨0, by simp, by simp [hpk, h1]⟩
    | succ t ih =>
      intro ht
      obtain ⟨E, hE, hXE⟩ := ih (by omega)
      have hy : (Tg r s k)^[p - (t + 1)] k < k := hne _ (by omega) (by omega)
      have e := h3 _ hy
      rw [← Function.iterate_succ_apply' (Tg r s k), show (p - (t + 1)).succ = p - t by omega,
        hXE] at e
      rcases hω ((Tg r s k)^[p - t] k) with hw | hw
      · refine ⟨1 + E, ?_, ?_⟩
        · push_cast; omega
        · rw [hw] at e; push_cast; linarith
      · refine ⟨1 - E, ?_, ?_⟩
        · push_cast; omega
        · rw [hw] at e; push_cast; linarith
  obtain ⟨E, hE, hXE⟩ := key (p - 1) le_rfl
  refine ⟨E, hE, ?_, ?_⟩
  · rw [show p - (p - 1) = 1 by omega, Function.iterate_one] at hXE
    rw [← hXE, h2]
  · intro hl i
    rw [← Function.iterate_mod_minimalPeriod_eq]
    rcases Nat.eq_zero_or_pos (i % p) with h0 | h0
    · rw [h0]; simpa using h1
    · obtain ⟨E', _, hXE'⟩ := key (p - i % p) (by have := Nat.mod_lt i hp; omega)
      rw [show p - (p - i % p) = i % p by have := Nat.mod_lt i hp; omega, hl, zero_mul] at hXE'
      exact hXE'

/-- around a cycle -/
lemma cycle_prop (ω : ℕ → ℚ) (hω : ∀ y, ω y = 1 ∨ ω y = -1) (X : ℕ → ℚ) (l : ℚ)
    (hX : Sys r s k ω X l) {j : ℕ} (hP : ∀ i, (Tg r s k)^[i] j < k) :
    ∃ K : ℤ, K % 2 = ((Function.minimalPeriod (Tg r s k) j : ℕ) : ℤ) % 2 ∧
      X j * (1 - ∏ i ∈ range (Function.minimalPeriod (Tg r s k) j), ω ((Tg r s k)^[i + 1] j)) = l * K := by
  obtain ⟨_, _, h3⟩ := hX
  have key : ∀ N : ℕ, ∃ K : ℤ, K % 2 = (N : ℤ) % 2 ∧
      X j = l * K + (∏ i ∈ range N, ω ((Tg r s k)^[i + 1] j)) * X ((Tg r s k)^[N] j) ∧
      ((∏ i ∈ range N, ω ((Tg r s k)^[i + 1] j)) = 1 ∨ (∏ i ∈ range N, ω ((Tg r s k)^[i + 1] j)) = -1) := by
    intro N
    induction N with
    | zero => exact ⟨0, by simp, by simp, by simp⟩
    | succ N ih =>
      obtain ⟨K, hK, hX, hpm⟩ := ih
      have e := h3 _ (hP N)
      rw [← Function.iterate_succ_apply' (Tg r s k)] at e
      rw [prod_range_succ]
      rcases hpm with hpm | hpm
      · refine ⟨K + 1, ?_, ?_, ?_⟩
        · push_cast; omega
        · rw [hpm] at hX ⊢; push_cast; linarith
        · rw [hpm, one_mul]; exact hω _
      · refine ⟨K - 1, ?_, ?_, ?_⟩
        · push_cast; omega
        · rw [hpm] at hX ⊢; push_cast; linarith
        · rw [hpm]; rcases hω ((Tg r s k)^[N + 1] j) with h | h <;> rw [h] <;> norm_num
  obtain ⟨K, hK, hX, _⟩ := key (Function.minimalPeriod (Tg r s k) j)
  rw [Function.iterate_minimalPeriod] at hX
  exact ⟨K, hK, by linarith⟩

end sys

/-! ## Slope products for the symmetric system -/

/-- the sign in the symmetric system: wt' 1 q s -/
def om1 (q s y : ℕ) : ℚ := (-1) ^ q * (if s ≤ y then 1 else -1)

lemma om1_pm (q s y : ℕ) : om1 q s y = 1 ∨ om1 q s y = -1 := by
  unfold om1; rcases neg_one_pow_eq_or ℚ q with h | h <;> rw [h] <;> split_ifs <;> norm_num

section slope
variable {r s k : ℕ} (hr : r < k) (hs : s ≤ k)
include hr hs

lemma neg_one_zpow_ite (z : ℤ) : (-1 : ℚ) ^ z = if Even z then 1 else -1 := by
  split_ifs with h
  · exact h.neg_one_zpow
  · exact (Int.not_even_iff_odd.mp h).neg_one_zpow

lemma prod_om1 (q : ℕ) {j : ℕ} (hP : ∀ i, (Tg r s k)^[i] j < k) (N : ℕ) :
    ∏ i ∈ range N, om1 q s ((Tg r s k)^[i + 1] j) =
      (-1 : ℚ) ^ ((q * N : ℤ) + ∑ i ∈ range N, (ee r s k ((Tg r s k)^[i] j) + aa r ((Tg r s k)^[i] j))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, ih, sum_range_succ, Function.iterate_succ_apply']
    have hst := sign_step hr hs (hP N)
    generalize (∑ i ∈ range N, (ee r s k ((Tg r s k)^[i] j) + aa r ((Tg r s k)^[i] j))) = A
    generalize ee r s k ((Tg r s k)^[N] j) + aa r ((Tg r s k)^[N] j) = B at hst ⊢
    rw [show ((q : ℤ) * ((N + 1 : ℕ) : ℤ)) + (A + B) = ((q : ℤ) * N + A) + (q + B) by push_cast; ring]
    rw [zpow_add₀ (a := (-1 : ℚ)) (by norm_num) ((q : ℤ) * N + A) (q + B),
      zpow_add₀ (a := (-1 : ℚ)) (by norm_num) (q : ℤ) B, zpow_natCast, neg_one_zpow_ite hr hs B]
    congr 1
    unfold om1
    by_cases h : s ≤ Tg r s k ((Tg r s k)^[N] j)
    · rw [if_pos h, if_pos (hst.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hst.mpr h'))]

/-- the slope product of the cycle through j -/
theorem slope_eq (q : ℕ) {j : ℕ} (hP : ∀ i, (Tg r s k)^[i] j < k) :
    ∏ i ∈ range (Function.minimalPeriod (Tg r s k) j), om1 q s ((Tg r s k)^[i + 1] j) =
      (-1 : ℚ) ^ ((q * Function.minimalPeriod (Tg r s k) j : ℤ) +
        Function.minimalPeriod (Tg r s k) j * ((s : ℤ) - r) - k * wind r s k j) := by
  rw [prod_om1 hr hs q hP, sum_add_distrib]
  have h1 := lift_eq hr hs hP (Function.minimalPeriod (Tg r s k) j)
  have h2 := disp_eq hr hs hP (Function.minimalPeriod (Tg r s k) j)
  rw [Function.iterate_minimalPeriod] at h1
  congr 1
  unfold wind
  linarith

theorem slope_even (q : ℕ) (hk : Odd k) {j : ℕ} (hj : j < k) (hP : ∀ i, (Tg r s k)^[i] j < k)
    (he : Even (Function.minimalPeriod (Tg r s k) j)) :
    ∏ i ∈ range (Function.minimalPeriod (Tg r s k) j), om1 q s ((Tg r s k)^[i + 1] j) = -1 := by
  rw [slope_eq hr hs q hP]
  have hc := wind_coprime hr hs hj hP
  have hw : Odd (wind r s k j) := by
    rw [← Int.not_even_iff_odd]
    intro hw2
    have h2l : 2 ∣ Function.minimalPeriod (Tg r s k) j := even_iff_two_dvd.mp he
    have h2w : 2 ∣ (wind r s k j).natAbs := by
      rw [← Int.ofNat_dvd_left]; exact even_iff_two_dvd.mp hw2
    have := Nat.dvd_gcd h2l h2w
    rw [hc] at this; omega
  apply Odd.neg_one_zpow
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb⟩ := hw
  obtain ⟨c, hc'⟩ := hk
  refine ⟨q * a + a * ((s : ℤ) - r) - (2 * c + 1) * b - c - 1, ?_⟩
  rw [ha, hb, hc']; push_cast; ring

end slope

/-! ## The periodic set and the path through k -/

section part
variable {r s k : ℕ} (hr : r < k) (hs : s ≤ k)

open Classical in
noncomputable def Pset (r s k : ℕ) : Finset ℕ :=
  (range (k + 1)).filter (fun j => ∀ i, (Tg r s k)^[i] j ≠ k)

include hr hs

lemma mem_Pset_lt {j : ℕ} (h : j ∈ Pset r s k) (i : ℕ) : (Tg r s k)^[i] j < k := by
  simp only [Pset, mem_filter, mem_range] at h
  have := iter_le hr hs i (show j ≤ k by omega)
  have := h.2 i; omega

lemma card_Pset : (Pset r s k).card + Function.minimalPeriod (Tg r s k) k = k + 1 := by
  classical
  set p := Function.minimalPeriod (Tg r s k) k
  have hp : 0 < p := per_pos hr hs le_rfl
  have hpk : (Tg r s k)^[p] k = k := Function.iterate_minimalPeriod
  have hO : (range (k + 1)).filter (fun j => ¬ ∀ i, (Tg r s k)^[i] j ≠ k) =
      (range p).image (fun i => (Tg r s k)^[i] k) := by
    ext j
    simp only [mem_filter, mem_range, mem_image, not_forall, not_not]
    constructor
    · rintro ⟨hj, i, hi⟩
      have hpi : (Tg r s k)^[p * i] k = k :=
        (Function.isPeriodicPt_minimalPeriod (Tg r s k) k).mul_const i
      have hle : i ≤ p * i := Nat.le_mul_of_pos_left i hp
      have h1 : (Tg r s k)^[i] ((Tg r s k)^[p * i - i] k) = k := by
        rw [← Function.iterate_add_apply, show i + (p * i - i) = p * i by omega, hpi]
      have h2 : j = (Tg r s k)^[p * i - i] k :=
        iter_inj hr hs i (by omega) (iter_le hr hs _ le_rfl) (by rw [hi, h1])
      refine ⟨(p * i - i) % p, Nat.mod_lt _ hp, ?_⟩
      rw [Function.iterate_mod_minimalPeriod_eq, h2]
    · rintro ⟨a, ha, rfl⟩
      refine ⟨by have := iter_le hr hs a (le_refl k); omega, p - a, ?_⟩
      rw [← Function.iterate_add_apply, show p - a + a = p by omega, hpk]
  have hc := Finset.card_filter_add_card_filter_not (s := range (k + 1))
    (fun j => ∀ i, (Tg r s k)^[i] j ≠ k)
  rw [hO, card_image_of_injOn, card_range, card_range] at hc
  · exact hc
  · intro a ha b hb hab
    exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using ha) (by simpa using hb) hab

lemma mem_Pset_iff {j : ℕ} : j ∈ Pset r s k ↔ j ≤ k ∧ ∀ i, (Tg r s k)^[i] j ≠ k := by
  simp only [Pset, mem_filter, mem_range]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

lemma not_Pset_orbit {j : ℕ} (hj : j ≤ k) (h : j ∉ Pset r s k) :
    ∃ i, j = (Tg r s k)^[i] k := by
  rw [mem_Pset_iff hr hs] at h
  push Not at h
  obtain ⟨i, hi⟩ := h hj
  set p := Function.minimalPeriod (Tg r s k) k
  have hp : 0 < p := per_pos hr hs le_rfl
  have hpi : (Tg r s k)^[p * i] k = k :=
    (Function.isPeriodicPt_minimalPeriod (Tg r s k) k).mul_const i
  have hle : i ≤ p * i := Nat.le_mul_of_pos_left i hp
  have h1 : (Tg r s k)^[i] ((Tg r s k)^[p * i - i] k) = k := by
    rw [← Function.iterate_add_apply, show i + (p * i - i) = p * i by omega, hpi]
  exact ⟨p * i - i, iter_inj hr hs i hj (iter_le hr hs _ le_rfl) (by rw [hi, h1])⟩

lemma Pset_inv {j : ℕ} (h : j ∈ Pset r s k) : Tg r s k j ∈ Pset r s k := by
  rw [mem_Pset_iff hr hs] at h ⊢
  refine ⟨Tg_le hr hs h.1, fun i => ?_⟩
  rw [← Function.iterate_succ_apply]; exact h.2 _

lemma per_dvd_card {j0 : ℕ} (h0 : j0 ∈ Pset r s k) :
    Function.minimalPeriod (Tg r s k) j0 ∣ (Pset r s k).card := by
  have hj0 : j0 < k := by have := mem_Pset_lt hr hs h0 0; simpa using this
  apply card_dvd_of_free (Tg r s k) _ (per_pos hr hs hj0.le)
  · intro x hx; exact Pset_inv hr hs hx
  · intro x hx y hy hxy
    exact Tg_inj hr hs ((mem_Pset_iff hr hs).mp hx).1 ((mem_Pset_iff hr hs).mp hy).1 hxy
  · intro x hx
    have hxk : x < k := by have := mem_Pset_lt hr hs hx 0; simpa using this
    exact (same_period hr hs hxk hj0 (mem_Pset_lt hr hs hx) (mem_Pset_lt hr hs h0)).1

/-- Conjecture 6.4, combinatorial core -/
theorem sys_zero (q : ℕ) (hk : Odd k) {j0 : ℕ} (h0 : j0 ∈ Pset r s k)
    (he : Even (Function.minimalPeriod (Tg r s k) j0)) (X : ℕ → ℚ) (l : ℚ)
    (hX : Sys r s k (om1 q s) X l) : l = 0 ∧ ∀ j ≤ k, X j = 0 := by
  have hj0 : j0 < k := by have := mem_Pset_lt hr hs h0 0; simpa using this
  have hcard := card_Pset hr hs
  have hdvd := per_dvd_card hr hs h0
  have hPeven : Even (Pset r s k).card := (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp he) hdvd))
  obtain ⟨E, hE, hlE, hpath⟩ := path_prop hr hs (om1 q s) (om1_pm q s) X l hX
  have hl : l = 0 := by
    have hodd : E % 2 = 1 := by
      rw [hE]
      obtain ⟨a, ha⟩ := hPeven; obtain ⟨c, hc⟩ := hk
      have : Function.minimalPeriod (Tg r s k) k - 1 = 2 * (c - a) + 1 := by have := per_pos hr hs (le_refl k); omega
      rw [this]; omega
    have hE0 : (E : ℚ) ≠ 0 := by exact_mod_cast (show E ≠ 0 by omega)
    exact (mul_eq_zero.mp hlE).resolve_right hE0
  refine ⟨hl, fun j hj => ?_⟩
  by_cases hjP : j ∈ Pset r s k
  · have hjk : j < k := by have := mem_Pset_lt hr hs hjP 0; simpa using this
    have hsame := same_period hr hs hjk hj0 (mem_Pset_lt hr hs hjP) (mem_Pset_lt hr hs h0)
    obtain ⟨K, _, hK⟩ := cycle_prop hr hs (om1 q s) (om1_pm q s) X l hX (mem_Pset_lt hr hs hjP)
    rw [slope_even hr hs q hk hjk (mem_Pset_lt hr hs hjP) (by rw [hsame.1]; exact he), hl,
      zero_mul] at hK
    linarith
  · obtain ⟨i, rfl⟩ := not_Pset_orbit hr hs hj hjP
    exact hpath hl i

end part

/-! ## Orbit representatives -/

section rep
variable {r s k : ℕ} (hr : r < k) (hs : s ≤ k)

noncomputable def orb (r s k j : ℕ) : Finset ℕ :=
  (range (Function.minimalPeriod (Tg r s k) j)).image (fun i => (Tg r s k)^[i] j)

noncomputable def rep (r s k j : ℕ) : ℕ :=
  if h : (orb r s k j).Nonempty then (orb r s k j).min' h else j

include hr hs

lemma per_T {j : ℕ} (hj : j ≤ k) :
    Function.minimalPeriod (Tg r s k) (Tg r s k j) = Function.minimalPeriod (Tg r s k) j := by
  obtain ⟨N, hN, h⟩ := exists_period hr hs hj
  exact Function.minimalPeriod_apply ⟨N, hN, h⟩

lemma orb_T {j : ℕ} (hj : j ≤ k) : orb r s k (Tg r s k j) = orb r s k j := by
  have hp := per_pos hr hs hj
  have hpj : (Tg r s k)^[Function.minimalPeriod (Tg r s k) j] j = j := Function.iterate_minimalPeriod
  unfold orb; rw [per_T hr hs hj]
  ext y; simp only [mem_image, mem_range]
  set p := Function.minimalPeriod (Tg r s k) j
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [← Function.iterate_succ_apply]
    by_cases h : i + 1 < p
    · exact ⟨i + 1, h, rfl⟩
    · exact ⟨0, hp, by rw [show i.succ = p by omega, hpj]; rfl⟩
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      refine ⟨p - 1, by omega, ?_⟩
      rw [← Function.iterate_succ_apply, show (p - 1).succ = p by omega, hpj]; rfl
    · refine ⟨i - 1, by omega, ?_⟩
      rw [← Function.iterate_succ_apply, show (i - 1).succ = i by omega]

lemma orb_ne' {j : ℕ} (hj : j ≤ k) : (orb r s k j).Nonempty := by
  unfold orb; exact ⟨j, mem_image.mpr ⟨0, by simpa using per_pos hr hs hj, rfl⟩⟩

lemma rep_T {j : ℕ} (hj : j ≤ k) : rep r s k (Tg r s k j) = rep r s k j := by
  unfold rep; rw [orb_T hr hs hj]; simp only [dif_pos (orb_ne' hr hs hj)]

lemma rep_iter {j : ℕ} (hj : j ≤ k) (i : ℕ) : rep r s k ((Tg r s k)^[i] j) = rep r s k j := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', rep_T hr hs (iter_le hr hs i hj), ih]

lemma orb_ne {j : ℕ} (hj : j ≤ k) : (orb r s k j).Nonempty := by
  unfold orb; exact ⟨j, mem_image.mpr ⟨0, by simpa using per_pos hr hs hj, rfl⟩⟩

lemma rep_mem {j : ℕ} (hj : j ≤ k) : ∃ a, a < Function.minimalPeriod (Tg r s k) j ∧
    (Tg r s k)^[a] j = rep r s k j := by
  unfold rep; rw [dif_pos (orb_ne hr hs hj)]
  have := Finset.min'_mem (orb r s k j) (orb_ne hr hs hj)
  unfold orb at this ⊢; simpa using this

lemma rep_back {j : ℕ} (hj : j ≤ k) : ∃ b, b < Function.minimalPeriod (Tg r s k) j ∧
    (Tg r s k)^[b] (rep r s k j) = j := by
  obtain ⟨a, ha, hra⟩ := rep_mem hr hs hj
  set p := Function.minimalPeriod (Tg r s k) j
  have hpj : (Tg r s k)^[p] j = j := Function.iterate_minimalPeriod
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0; exact ⟨0, by omega, by simpa using hra.symm⟩
  · refine ⟨p - a, by omega, ?_⟩
    rw [← hra, ← Function.iterate_add_apply, show p - a + a = p by omega, hpj]

lemma rep_le {j : ℕ} (hj : j ≤ k) : rep r s k j ≤ k := by
  obtain ⟨a, _, hra⟩ := rep_mem hr hs hj; rw [← hra]; exact iter_le hr hs a hj

lemma rep_rep {j : ℕ} (hj : j ≤ k) : rep r s k (rep r s k j) = rep r s k j := by
  obtain ⟨a, _, hra⟩ := rep_mem hr hs hj; rw [← hra, rep_iter hr hs hj]; exact hra.symm

lemma per_rep {j : ℕ} (hj : j ≤ k) :
    Function.minimalPeriod (Tg r s k) (rep r s k j) = Function.minimalPeriod (Tg r s k) j := by
  obtain ⟨a, _, hra⟩ := rep_mem hr hs hj
  rw [← hra]
  obtain ⟨N, hN, h⟩ := exists_period hr hs hj
  exact Function.minimalPeriod_apply_iterate ⟨N, hN, h⟩ a

lemma Pset_iter {j : ℕ} (h : j ∈ Pset r s k) (i : ℕ) : (Tg r s k)^[i] j ∈ Pset r s k := by
  induction i with
  | zero => simpa
  | succ i ih => rw [Function.iterate_succ_apply']; exact Pset_inv hr hs ih

lemma rep_Pset {j : ℕ} (h : j ∈ Pset r s k) : rep r s k j ∈ Pset r s k := by
  have hj := ((mem_Pset_iff hr hs).mp h).1
  obtain ⟨a, _, hra⟩ := rep_mem hr hs hj; rw [← hra]; exact Pset_iter hr hs h a

lemma Pset_back {j : ℕ} (hj : j < k) (h : Tg r s k j ∈ Pset r s k) : j ∈ Pset r s k := by
  rw [mem_Pset_iff hr hs] at h ⊢
  refine ⟨hj.le, fun i => ?_⟩
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; simp; omega
  · have := h.2 (i - 1)
    rwa [← Function.iterate_succ_apply, show (i - 1).succ = i by omega] at this

lemma Tk_not_P : Tg r s k k ∉ Pset r s k := by
  intro h
  have := ((mem_Pset_iff hr hs).mp h).2
  set p := Function.minimalPeriod (Tg r s k) k
  have hp := per_pos hr hs (le_refl k)
  have hpk : (Tg r s k)^[p] k = k := Function.iterate_minimalPeriod
  apply this (p - 1)
  rw [← Function.iterate_succ_apply, show (p - 1).succ = p by omega, hpk]

lemma k_not_P : k ∉ Pset r s k := by
  intro h; exact ((mem_Pset_iff hr hs).mp h).2 0 rfl

/-- the set of representatives -/
noncomputable def Rset (r s k : ℕ) : Finset ℕ :=
  (Pset r s k).filter (fun j => rep r s k j = j)

lemma card_P_eq {j0 : ℕ} (h0 : j0 ∈ Pset r s k) :
    (Pset r s k).card = Function.minimalPeriod (Tg r s k) j0 * (Rset r s k).card := by
  classical
  have hj0 : j0 < k := by have := mem_Pset_lt hr hs h0 0; simpa using this
  have hper : ∀ j ∈ Pset r s k, Function.minimalPeriod (Tg r s k) j =
      Function.minimalPeriod (Tg r s k) j0 := by
    intro j hj
    have hjk : j < k := by have := mem_Pset_lt hr hs hj 0; simpa using this
    exact (same_period hr hs hjk hj0 (mem_Pset_lt hr hs hj) (mem_Pset_lt hr hs h0)).1
  rw [card_eq_sum_card_fiberwise (f := rep r s k) (t := Rset r s k)]
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun x hx => ?_)
    rw [Rset, Finset.mem_filter] at hx
    have hxk : x ≤ k := ((mem_Pset_iff hr hs).mp hx.1).1
    have hfib : (Pset r s k).filter (fun j => rep r s k j = x) = orb r s k x := by
      ext y
      simp only [mem_filter, orb, mem_image, mem_range]
      constructor
      · rintro ⟨hy, hry⟩
        have hyk : y ≤ k := ((mem_Pset_iff hr hs).mp hy).1
        obtain ⟨b, hb, hby⟩ := rep_back hr hs hyk
        rw [hry] at hby
        refine ⟨b, ?_, hby⟩
        rw [hper x hx.1]; rw [hper y hy] at hb; exact hb
      · rintro ⟨i, _, rfl⟩
        exact ⟨Pset_iter hr hs hx.1 i, by rw [rep_iter hr hs hxk, hx.2]⟩
    rw [hfib, orb, card_image_of_injOn, card_range, hper x hx.1]
    intro a ha b hb hab
    exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using ha) (by simpa using hb) hab
  · intro j hj
    rw [Rset, Finset.mem_coe, Finset.mem_filter]
    rw [Finset.mem_coe] at hj
    exact ⟨rep_Pset hr hs hj, rep_rep hr hs ((mem_Pset_iff hr hs).mp hj).1⟩

end rep

/-! ## The two systems in the cases of Conjecture 6.5 -/

section cases
variable {r s k : ℕ} (hr : r < k) (hs : s ≤ k)
include hr hs

lemma telescope (X : ℕ → ℚ) (l : ℚ) (hX : Sys r s k (fun _ => 1) X l) (y : ℕ) (N : ℕ)
    (hy : ∀ i < N, (Tg r s k)^[i] y < k) : X y - X ((Tg r s k)^[N] y) = N * l := by
  obtain ⟨_, _, h3⟩ := hX
  induction N with
  | zero => simp
  | succ N ih =>
    have e := h3 _ (hy N (by omega))
    rw [← Function.iterate_succ_apply' (Tg r s k)] at e
    have := ih (fun i hi => hy i (by omega))
    push_cast; linarith

theorem skew_sys (X : ℕ → ℚ) (l : ℚ) (hX : Sys r s k (fun _ => 1) X l) :
    l = 0 ∧ (∀ j ≤ k, j ∉ Pset r s k → X j = 0) ∧ (∀ j ∈ Pset r s k, X j = X (Tg r s k j)) := by
  have hl : l = 0 := by
    rcases (Pset r s k).eq_empty_or_nonempty with hP | ⟨j0, hj0⟩
    · have hc := card_Pset hr hs
      rw [hP, card_empty, zero_add] at hc
      set p := Function.minimalPeriod (Tg r s k) k
      have hpk : (Tg r s k)^[p] k = k := Function.iterate_minimalPeriod
      have hne : ∀ i, 0 < i → i < p → (Tg r s k)^[i] k < k := by
        intro i hi0 hip
        have hle := iter_le hr hs i (le_refl k)
        rcases Nat.lt_or_ge ((Tg r s k)^[i] k) k with h | h
        · exact h
        · exfalso
          have := Function.IsPeriodicPt.minimalPeriod_le hi0 (show (Tg r s k)^[i] k = k by omega)
          omega
      have := telescope hr hs X l hX (Tg r s k k) (p - 1) (fun i hi => by
        rw [← Function.iterate_succ_apply]; exact hne _ (by omega) (by omega))
      rw [← Function.iterate_succ_apply, show (p - 1).succ = p by omega, hpk, hX.1, hX.2.1] at this
      have hk1 : ((p - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p - 1 ≠ 0 by omega)
      rw [sub_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hk1
    · have hj0k : j0 < k := by have := mem_Pset_lt hr hs hj0 0; simpa using this
      have := telescope hr hs X l hX j0 (Function.minimalPeriod (Tg r s k) j0)
        (fun i _ => mem_Pset_lt hr hs hj0 i)
      rw [Function.iterate_minimalPeriod, sub_self] at this
      have hp : ((Function.minimalPeriod (Tg r s k) j0 : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (per_pos hr hs hj0k.le).ne'
      exact (mul_eq_zero.mp this.symm).resolve_left hp
  obtain ⟨E, _, _, hpath⟩ := path_prop hr hs (fun _ => 1) (fun _ => Or.inl rfl) X l hX
  refine ⟨hl, fun j hj hjP => ?_, fun j hj => ?_⟩
  · obtain ⟨i, rfl⟩ := not_Pset_orbit hr hs hj hjP; exact hpath hl i
  · have hjk : j < k := by have := mem_Pset_lt hr hs hj 0; simpa using this
    have := hX.2.2 j hjk; rw [hl] at this; linarith

/-- slope products are ±1 -/
lemma slope_pm (q : ℕ) {j : ℕ} (hP : ∀ i, (Tg r s k)^[i] j < k) :
    ∏ i ∈ range (Function.minimalPeriod (Tg r s k) j), om1 q s ((Tg r s k)^[i + 1] j) = 1 ∨
    ∏ i ∈ range (Function.minimalPeriod (Tg r s k) j), om1 q s ((Tg r s k)^[i + 1] j) = -1 := by
  rw [slope_eq hr hs q hP, neg_one_zpow_ite hr hs]; split_ifs <;> simp

/-- the slope product is the same for all cycles -/
lemma slope_same (q : ℕ) {j1 j2 : ℕ} (h1 : j1 ∈ Pset r s k) (h2 : j2 ∈ Pset r s k) :
    ∏ i ∈ range (Function.minimalPeriod (Tg r s k) j1), om1 q s ((Tg r s k)^[i + 1] j1) =
    ∏ i ∈ range (Function.minimalPeriod (Tg r s k) j2), om1 q s ((Tg r s k)^[i + 1] j2) := by
  have hj1 : j1 < k := by have := mem_Pset_lt hr hs h1 0; simpa using this
  have hj2 : j2 < k := by have := mem_Pset_lt hr hs h2 0; simpa using this
  have hsame := same_period hr hs hj1 hj2 (mem_Pset_lt hr hs h1) (mem_Pset_lt hr hs h2)
  rw [slope_eq hr hs q (mem_Pset_lt hr hs h1), slope_eq hr hs q (mem_Pset_lt hr hs h2),
    hsame.1, hsame.2]

/-- Case A: some (hence every) cycle has slope product +1 -/
theorem symA (q : ℕ) (hk : Odd k) {j0 : ℕ} (h0 : j0 ∈ Pset r s k)
    (hμ : ∏ i ∈ range (Function.minimalPeriod (Tg r s k) j0), om1 q s ((Tg r s k)^[i + 1] j0) = 1)
    (X : ℕ → ℚ) (l : ℚ) (hX : Sys r s k (om1 q s) X l) :
    l = 0 ∧ (∀ j ≤ k, j ∉ Pset r s k → X j = 0) ∧
      (∀ j ∈ Pset r s k, X j = om1 q s (Tg r s k j) * X (Tg r s k j)) := by
  have hj0 : j0 < k := by have := mem_Pset_lt hr hs h0 0; simpa using this
  have hodd : ¬ Even (Function.minimalPeriod (Tg r s k) j0) := by
    intro he; rw [slope_even hr hs q hk hj0 (mem_Pset_lt hr hs h0) he] at hμ; norm_num at hμ
  obtain ⟨K, hK, hXK⟩ := cycle_prop hr hs (om1 q s) (om1_pm q s) X l hX (mem_Pset_lt hr hs h0)
  rw [hμ, sub_self, mul_zero] at hXK
  have hl : l = 0 := by
    have hKodd : K % 2 = 1 := by
      rw [hK]; rw [Nat.not_even_iff_odd] at hodd; obtain ⟨a, ha⟩ := hodd; rw [ha]; push_cast; omega
    have hK0 : (K : ℚ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
    exact (mul_eq_zero.mp hXK.symm).resolve_right hK0
  obtain ⟨E, _, _, hpath⟩ := path_prop hr hs (om1 q s) (om1_pm q s) X l hX
  refine ⟨hl, fun j hj hjP => ?_, fun j hj => ?_⟩
  · obtain ⟨i, rfl⟩ := not_Pset_orbit hr hs hj hjP; exact hpath hl i
  · have hjk : j < k := by have := mem_Pset_lt hr hs hj 0; simpa using this
    have := hX.2.2 j hjk; rw [hl] at this; linarith

/-- Case B: no cycle has slope product +1; then l determines the solution -/
theorem symB (q : ℕ)
    (hμ : ∀ j ∈ Pset r s k,
      ∏ i ∈ range (Function.minimalPeriod (Tg r s k) j), om1 q s ((Tg r s k)^[i + 1] j) ≠ 1)
    (X : ℕ → ℚ) (hX : Sys r s k (om1 q s) X 0) : ∀ j ≤ k, X j = 0 := by
  obtain ⟨E, _, _, hpath⟩ := path_prop hr hs (om1 q s) (om1_pm q s) X 0 hX
  intro j hj
  by_cases hjP : j ∈ Pset r s k
  · obtain ⟨K, _, hXK⟩ := cycle_prop hr hs (om1 q s) (om1_pm q s) X 0 hX (mem_Pset_lt hr hs hjP)
    rcases slope_pm hr hs q (mem_Pset_lt hr hs hjP) with h | h
    · exact absurd h (hμ j hjP)
    · rw [h, zero_mul] at hXK; linarith
  · obtain ⟨i, rfl⟩ := not_Pset_orbit hr hs hj hjP; exact hpath rfl i

lemma symB_l (q : ℕ) (X : ℕ → ℚ) (l : ℚ) (hX : Sys r s k (om1 q s) X l) (hl : l ≠ 0) :
    Odd (Pset r s k).card ∨ k % 2 = 0 := by
  obtain ⟨E, hE, hlE, _⟩ := path_prop hr hs (om1 q s) (om1_pm q s) X l hX
  have hE0 : E = 0 := by exact_mod_cast (mul_eq_zero.mp hlE).resolve_left hl
  rw [hE0] at hE
  have hc := card_Pset hr hs
  have hp := per_pos hr hs (le_refl k)
  rcases Nat.even_or_odd (Pset r s k).card with ⟨a, ha⟩ | ho
  · right; omega
  · left; exact ho

/-- converse: functions of the shape found above solve the system -/
lemma sys_of (ω : ℕ → ℚ) (X : ℕ → ℚ) (h1 : ∀ j ≤ k, j ∉ Pset r s k → X j = 0)
    (h2 : ∀ j ∈ Pset r s k, X j = ω (Tg r s k j) * X (Tg r s k j)) : Sys r s k ω X 0 := by
  refine ⟨h1 k le_rfl (k_not_P hr hs), h1 _ (Tg_le hr hs le_rfl) (Tk_not_P hr hs), fun j hj => ?_⟩
  by_cases hjP : j ∈ Pset r s k
  · rw [h2 j hjP]; ring
  · have hT : Tg r s k j ∉ Pset r s k := fun h => hjP (Pset_back hr hs hj h)
    rw [h1 j hj.le hjP, h1 _ (Tg_le hr hs hj.le) hT]; ring

end cases

/-! ## The sign change between the two systems (Case A) -/

section twist
variable {r s k : ℕ} (hr : r < k) (hs : s ≤ k)

open Classical in
noncomputable def idx (r s k j : ℕ) : ℕ :=
  if h : ∃ b, b < Function.minimalPeriod (Tg r s k) j ∧ (Tg r s k)^[b] (rep r s k j) = j
  then Nat.find h else 0

open Classical in
noncomputable def tau (q r s k j : ℕ) : ℚ :=
  if j ∈ Pset r s k then ∏ i ∈ range (idx r s k j), om1 q s ((Tg r s k)^[i + 1] (rep r s k j))
  else 1

lemma om1_sq (q s y : ℕ) : om1 q s y * om1 q s y = 1 := by
  rcases om1_pm q s y with h | h <;> rw [h] <;> norm_num

lemma prod_pm (f : ℕ → ℚ) (hf : ∀ y, f y = 1 ∨ f y = -1) (N : ℕ) :
    (∏ i ∈ range N, f i) = 1 ∨ (∏ i ∈ range N, f i) = -1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ]
    rcases ih with h | h <;> rcases hf N with h' | h' <;> rw [h, h'] <;> norm_num

lemma tau_sq (q j : ℕ) : tau q r s k j * tau q r s k j = 1 := by
  unfold tau
  split_ifs
  · rcases prod_pm (fun i => om1 q s ((Tg r s k)^[i + 1] (rep r s k j))) (fun y => om1_pm q s _)
      (idx r s k j) with h | h <;> rw [h] <;> norm_num
  · norm_num

include hr hs

lemma idx_spec {j : ℕ} (hj : j ≤ k) : idx r s k j < Function.minimalPeriod (Tg r s k) j ∧
    (Tg r s k)^[idx r s k j] (rep r s k j) = j := by
  classical
  have h := rep_back hr hs hj
  unfold idx; rw [dif_pos h]; exact Nat.find_spec h

lemma idx_unique {j : ℕ} (hj : j ≤ k) (b : ℕ) (hb : b < Function.minimalPeriod (Tg r s k) j)
    (h : (Tg r s k)^[b] (rep r s k j) = j) : b = idx r s k j := by
  have hs' := idx_spec hr hs hj
  have hpr := per_rep hr hs hj
  apply Function.iterate_injOn_Iio_minimalPeriod (f := Tg r s k) (x := rep r s k j)
  · rw [Set.mem_Iio, hpr]; exact hb
  · rw [Set.mem_Iio, hpr]; exact hs'.1
  · simp only; rw [h, hs'.2]

theorem tau_step (q : ℕ) {j0 : ℕ} (h0 : j0 ∈ Pset r s k)
    (hμ : ∏ i ∈ range (Function.minimalPeriod (Tg r s k) j0), om1 q s ((Tg r s k)^[i + 1] j0) = 1)
    {j : ℕ} (hj : j ∈ Pset r s k) :
    tau q r s k (Tg r s k j) = tau q r s k j * om1 q s (Tg r s k j) := by
  have hjk : j ≤ k := ((mem_Pset_iff hr hs).mp hj).1
  have hTj : Tg r s k j ∈ Pset r s k := Pset_inv hr hs hj
  have hTjk : Tg r s k j ≤ k := Tg_le hr hs hjk
  obtain ⟨ha, hra⟩ := idx_spec hr hs hjk
  set ρ := rep r s k j
  set a := idx r s k j
  set p := Function.minimalPeriod (Tg r s k) j
  have hrT : rep r s k (Tg r s k j) = ρ := rep_T hr hs hjk
  have hpT : Function.minimalPeriod (Tg r s k) (Tg r s k j) = p := per_T hr hs hjk
  have hpρ : Function.minimalPeriod (Tg r s k) ρ = p := per_rep hr hs hjk
  unfold tau
  rw [if_pos hTj, if_pos hj, hrT]
  by_cases hlt : a + 1 < p
  · have hidx : idx r s k (Tg r s k j) = a + 1 := by
      symm; apply idx_unique hr hs hTjk
      · rw [hpT]; exact hlt
      · rw [hrT, Function.iterate_succ_apply', hra]
    rw [hidx, prod_range_succ, Function.iterate_succ_apply' (Tg r s k) a, hra]
  · have hap : a + 1 = p := by omega
    have hρ : (Tg r s k)^[p] ρ = ρ := by rw [← hpρ]; exact Function.iterate_minimalPeriod
    have hTjρ : Tg r s k j = ρ := by
      rw [← hra, ← Function.iterate_succ_apply' (Tg r s k), Nat.succ_eq_add_one, hap, hρ]
    have hidx : idx r s k (Tg r s k j) = 0 := by
      symm; apply idx_unique hr hs hTjk
      · rw [hpT]; exact (per_pos hr hs hjk)
      · rw [hrT, hTjρ]; rfl
    rw [hidx, prod_range_zero]
    have hρP : ρ ∈ Pset r s k := rep_Pset hr hs hj
    have hμρ := slope_same hr hs q hρP h0
    rw [hμ, hpρ] at hμρ
    rw [← hμρ, ← hap, prod_range_succ, Function.iterate_succ_apply' (Tg r s k) a, hra]

/-- the sign change maps solutions of one system to the other -/
theorem twist_sym_skew (q : ℕ) {j0 : ℕ} (h0 : j0 ∈ Pset r s k)
    (hμ : ∏ i ∈ range (Function.minimalPeriod (Tg r s k) j0), om1 q s ((Tg r s k)^[i + 1] j0) = 1)
    (X : ℕ → ℚ) (h1 : ∀ j ≤ k, j ∉ Pset r s k → X j = 0)
    (h2 : ∀ j ∈ Pset r s k, X j = om1 q s (Tg r s k j) * X (Tg r s k j)) :
    Sys r s k (fun _ => 1) (fun j => tau q r s k j * X j) 0 := by
  apply sys_of hr hs
  · intro j hj hjP; rw [h1 j hj hjP, mul_zero]
  · intro j hj
    rw [h2 j hj, tau_step hr hs q h0 hμ hj]; ring

theorem twist_skew_sym (q : ℕ) {j0 : ℕ} (h0 : j0 ∈ Pset r s k)
    (hμ : ∏ i ∈ range (Function.minimalPeriod (Tg r s k) j0), om1 q s ((Tg r s k)^[i + 1] j0) = 1)
    (Y : ℕ → ℚ) (h1 : ∀ j ≤ k, j ∉ Pset r s k → Y j = 0)
    (h2 : ∀ j ∈ Pset r s k, Y j = Y (Tg r s k j)) :
    Sys r s k (om1 q s) (fun j => tau q r s k j * Y j) 0 := by
  apply sys_of hr hs
  · intro j hj hjP; rw [h1 j hj hjP, mul_zero]
  · intro j hj
    rw [h2 j hj, tau_step hr hs q h0 hμ hj]
    have := om1_sq q s (Tg r s k j)
    linear_combination (- tau q r s k j * Y (Tg r s k j)) * this

end twist
end SymC


namespace SymT
open SymC
noncomputable section

lemma Th_eq_Tg (n k j : ℕ) : Th n k j = Tg (rr n k) (ss n k) k j := by
  unfold Th Tg SymC.sinv SymC.rho' SymT.rho'
  split_ifs <;> omega

lemma wt'_one (q s j : ℕ) : wt' 1 q s j = om1 q s j := by
  unfold wt' om1; rfl

lemma Sol_sys {n k : ℕ} {x : Fin (k + 1) → ℚ} {l : ℚ} (h : (x, l) ∈ Sol 1 n k) :
    Sys (rr n k) (ss n k) k (om1 (qq n k) (ss n k)) (ext' x) l := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · rw [← Th_eq_Tg]; exact h2
  · intro j hj; have := h3 j hj; simp only [Th_eq_Tg, wt'_one] at this; exact this

/-! ## The paper's objects -/

/-- S(n,k): 1 on the first k super- and subdiagonals, 0 elsewhere -/
def Smat (n k : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j =>
  if i ≠ j ∧ (i : ℕ) ≤ j + k ∧ (j : ℕ) ≤ i + k then 1 else 0

/-- A(n,k): +1 on the first k superdiagonals, -1 on the first k subdiagonals -/
def Amat (n k : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j =>
  if (i : ℕ) < j ∧ (j : ℕ) ≤ i + k then 1 else if (j : ℕ) < i ∧ (i : ℕ) ≤ j + k then -1 else 0

/-- N₀(n,k), the nullity of S(n,k) -/
def N0 (n k : ℕ) : ℕ := Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (Smat n k)))
/-- N(n,k), the nullity of A(n,k) -/
def NN (n k : ℕ) : ℕ := Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (Amat n k)))

/-- the edges of G(n,k) (Evans–Greene–Van Veen 2020, Section 2):
(i+n-2) mod (k+1) → (i+n-1) mod k for 1 ≤ i ≤ k -/
def GEdge (n k u v : ℕ) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ k ∧ u = (i + n - 2) % (k + 1) ∧ v = (i + n - 1) % k

/-- a (directed) cycle of length L in G(n,k): vertices c 0, …, c (L-1), pairwise distinct,
with an edge c i → c (i+1) for every i (indices mod L) -/
def GCycle (n k L : ℕ) : Prop :=
  0 < L ∧ ∃ c : ℕ → ℕ, (∀ i, c (i + L) = c i) ∧ (∀ i, GEdge n k (c i) (c (i + 1))) ∧
    ∀ a b, a < L → b < L → c a = c b → a = b

lemma Smat_eq (n k : ℕ) : Smat n k = Mat 1 n k := by
  ext i j; unfold Smat Mat; simp only [of_apply, ne_eq, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

lemma Amat_eq (n k : ℕ) : Amat n k = Mat (-1) n k := by
  ext i j; unfold Amat Mat; simp only [of_apply]

/-! ## The link between G(n,k) and T -/

lemma sinv_mod (s k t : ℕ) (hs : s ≤ k) (ht : t ≤ k) : SymC.sinv s k t = (t + s) % (k + 1) := by
  unfold SymC.sinv
  split_ifs with h
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma rho'_mod (r k v : ℕ) (hr : r < k) (hv : v < k) : (SymC.rho' r k v + r) % k = v := by
  unfold SymC.rho'
  split_ifs with h
  · rw [Nat.sub_add_cancel h, Nat.mod_eq_of_lt hv]
  · rw [show v + k - r + r = v + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

lemma rho'_lt' (r k v : ℕ) (hr : r < k) (hv : v < k) : SymC.rho' r k v < k := by
  unfold SymC.rho'; split_ifs <;> omega

lemma GEdge_iff (n k u v : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    GEdge n k u v ↔ v < k ∧ u = Tg (rr n k) (ss n k) k v := by
  have hr : rr n k < k := rr_lt hk
  have hs : ss n k ≤ k := ss_le
  have hrn : rr n k = n % k := by unfold rr; rw [Nat.add_mod_right]
  have hTg : ∀ t, t < k → ∀ v, v < k → SymC.rho' (rr n k) k v = t →
      Tg (rr n k) (ss n k) k v = (t + 1 + n - 2) % (k + 1) := by
    intro t ht v hv hrho
    unfold Tg; rw [if_pos hv, hrho, sinv_mod _ _ _ hs (by omega)]
    unfold ss
    rw [Nat.add_mod_mod, show t + (n + k) = (t + 1 + n - 2) + (k + 1) by omega, Nat.add_mod_right]
  constructor
  · rintro ⟨i, hi1, hik, rfl, rfl⟩
    have hv : (i + n - 1) % k < k := Nat.mod_lt _ (by omega)
    refine ⟨hv, ?_⟩
    have hrho : SymC.rho' (rr n k) k ((i + n - 1) % k) = i - 1 := by
      apply Nat.ModEq.eq_of_lt_of_lt _ (rho'_lt' _ _ _ hr hv) (by omega)
      apply Nat.ModEq.add_right_cancel' (rr n k)
      show (SymC.rho' (rr n k) k ((i + n - 1) % k) + rr n k) % k = (i - 1 + rr n k) % k
      rw [rho'_mod _ _ _ hr hv, hrn, Nat.add_mod_mod, show i - 1 + n = i + n - 1 by omega]
    rw [hTg (i - 1) (by omega) _ hv hrho, show i - 1 + 1 = i by omega]
  · rintro ⟨hv, rfl⟩
    refine ⟨SymC.rho' (rr n k) k v + 1, by omega, by have := rho'_lt' _ _ _ hr hv; omega, ?_, ?_⟩
    · exact hTg _ (rho'_lt' _ _ _ hr hv) v hv rfl
    · rw [show SymC.rho' (rr n k) k v + 1 + n - 1 = SymC.rho' (rr n k) k v + n by omega]
      rw [← Nat.add_mod_mod, ← hrn, rho'_mod _ _ _ hr hv]

lemma GCycle_P (n k L : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (h : GCycle n k L) :
    ∃ j0, j0 ∈ Pset (rr n k) (ss n k) k ∧ Function.minimalPeriod (Tg (rr n k) (ss n k) k) j0 = L := by
  obtain ⟨hL, c, hper, hedge, hdist⟩ := h
  have hr : rr n k < k := rr_lt hk
  have hs : ss n k ≤ k := ss_le
  set T := Tg (rr n k) (ss n k) k
  have hE : ∀ i, c (i + 1) < k ∧ c i = T (c (i + 1)) := fun i => (GEdge_iff n k _ _ hn hk).mp (hedge i)
  have hlt : ∀ i, c i < k := by
    intro i
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; rw [← hper 0]; simpa using (hE (L - 1)).1.trans_eq' (by congr 1; omega)
    · have := (hE (i - 1)).1; rwa [show i - 1 + 1 = i by omega] at this
  have hback : ∀ t m, t ≤ m → T^[t] (c m) = c (m - t) := by
    intro t; induction t with
    | zero => intro m _; simp
    | succ t ih =>
      intro m htm
      have e : T (c m) = c (m - 1) := by
        have := (hE (m - 1)).2; rw [show m - 1 + 1 = m by omega] at this; exact this.symm
      rw [Function.iterate_succ_apply, e, ih (m - 1) (by omega)]
      congr 1; omega
  have hpc : Function.Periodic c L := hper
  refine ⟨c 0, ?_, ?_⟩
  · rw [mem_Pset_iff hr hs]
    refine ⟨(hlt 0).le, fun i => ?_⟩
    have h1 : c 0 = c (i * L) := (hpc.nat_mul_eq i).symm
    rw [h1, hback i (i * L) (Nat.le_mul_of_pos_right i hL)]
    exact ne_of_lt (hlt _)
  · have hLp : T^[L] (c 0) = c 0 := by
      have := hback L L le_rfl; rw [Nat.sub_self] at this
      have h0 : c L = c 0 := by have := hper 0; rwa [zero_add] at this
      rw [← h0, this, h0]
    have hle : Function.minimalPeriod T (c 0) ≤ L := Function.IsPeriodicPt.minimalPeriod_le hL hLp
    have hpos : 0 < Function.minimalPeriod T (c 0) := per_pos hr hs (hlt 0).le
    by_contra hne
    have hmp : T^[Function.minimalPeriod T (c 0)] (c 0) = c 0 := Function.iterate_minimalPeriod
    have hc0L : c L = c 0 := by have := hper 0; rwa [zero_add] at this
    have h2 : T^[Function.minimalPeriod T (c 0)] (c L) = c (L - Function.minimalPeriod T (c 0)) :=
      hback _ L hle
    rw [hc0L, hmp] at h2
    have := hdist _ 0 (by omega) hL h2.symm
    omega

/-- **Conjecture 6.4** (Evans–Greene–Van Veen, ELA 2021): for odd k, if G(n,k) has a cycle
of even length then N₀(n,k) = 0. -/
theorem conjecture_6_4 (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k)
    (h : ∃ L, Even L ∧ GCycle n k L) : N0 n k = 0 := by
  obtain ⟨L, hLe, hL⟩ := h
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have hr : rr n k < k := rr_lt hk1
  have hs : ss n k ≤ k := ss_le
  obtain ⟨j0, hj0, hper⟩ := GCycle_P n k L hn hk1 hL
  have he : (sig k).eval (-(1 : ℚ)) ≠ 0 := by
    obtain ⟨t, ht⟩ := hk; rw [ht, sig_eval_neg_one]; norm_num
  unfold N0
  rw [Smat_eq, nullity_eq_Sol 1 (by norm_num) n k hn hk1 he]
  have hbot : Sol 1 n k = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, l⟩ hxl
    obtain ⟨hl0, hx0⟩ := sys_zero hr hs (qq n k) hk hj0 (by rw [hper]; exact hLe) _ _ (Sol_sys hxl)
    rw [Submodule.mem_bot]
    refine Prod.ext ?_ hl0
    funext j
    have := hx0 j (by have := j.2; omega)
    unfold ext' at this; rw [dif_pos j.2] at this
    exact this
  rw [hbot, finrank_bot]

end
end SymT


namespace SkewPart
open Finset BigOperators
noncomputable section
section PencilSec
open Matrix Module


lemma sumExtend_inl {ι V : Type*} [AddCommGroup V] [Module ℚ V] {v : ι → V}
    (hs : LinearIndependent ℚ v) (i : ι) : Module.Basis.sumExtend hs (Sum.inl i) = v i := by
  simp [Module.Basis.sumExtend]; rfl

lemma mulVec_eq_sum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℚ) :
    Q *ᵥ y = ∑ c, y c • (fun r => Q r c) := by
  funext r; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem adapted {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℚ) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℚ) (S : Finset (Fin n)),
      S.card = finrank ℚ (LinearMap.ker (toLin' M0)) ∧ Q.det ≠ 0 ∧
      (∀ c ∈ S, ∀ r, (M0 * Q) r c = 0) ∧
      (∀ x, M0 *ᵥ x = 0 → ∃ d : Fin n → ℚ, (∀ c ∉ S, d c = 0) ∧ x = Q *ᵥ d) := by
  classical
  set K := LinearMap.ker (toLin' M0)
  set N := finrank ℚ K
  let bK := Module.finBasis ℚ K
  let v : Fin N → (Fin n → ℚ) := fun i => (bK i : Fin n → ℚ)
  have hv : LinearIndependent ℚ v := bK.linearIndependent.map' K.subtype K.ker_subtype
  let B := Module.Basis.sumExtend hv
  letI : Fintype (Fin N ⊕ Module.Basis.sumExtendIndex hv) := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card (Fin N ⊕ Module.Basis.sumExtendIndex hv) = n := by
    rw [← Module.finrank_eq_card_basis B]; simp
  let e := Fintype.equivFinOfCardEq hcard
  let Q : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun r c => B (e.symm c) r
  let emb : Fin N ↪ Fin n := ⟨fun i => e (Sum.inl i), fun a b h => by simpa using h⟩
  let S := (univ : Finset (Fin N)).map emb
  have hQcol : ∀ c, (fun r => Q r c) = B (e.symm c) := fun c => by funext r; rfl
  have hind : LinearIndependent ℚ (fun c => B (e.symm c)) :=
    B.linearIndependent.comp e.symm e.symm.injective
  have hQinj : ∀ y, Q *ᵥ y = 0 → y = 0 := by
    intro y hy
    rw [mulVec_eq_sum] at hy
    simp only [hQcol] at hy
    funext c
    exact Fintype.linearIndependent_iff.mp hind y hy c
  refine ⟨Q, S, by simp [S], ?_, ?_, ?_⟩
  · intro h
    obtain ⟨y, hy0, hy⟩ := exists_mulVec_eq_zero_iff.mpr h
    exact hy0 (hQinj y hy)
  · intro c hc r
    obtain ⟨i, -, rfl⟩ := mem_map.mp hc
    have hk : M0 *ᵥ v i = 0 := by
      have : (bK i : Fin n → ℚ) ∈ LinearMap.ker (toLin' M0) := (bK i).2
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at this; exact this
    have he : e.symm (emb i) = Sum.inl i := e.symm_apply_apply _
    have : (M0 * Q) r (emb i) = (M0 *ᵥ v i) r := by
      simp only [Matrix.mul_apply, mulVec, dotProduct, Q, of_apply, he]
      rw [show B (Sum.inl i) = v i from sumExtend_inl hv i]
    rw [this, hk]; rfl
  · intro x hx
    let xK : K := ⟨x, by simpa [K, Matrix.toLin'_apply] using hx⟩
    let d : Fin n → ℚ := fun c => Sum.elim (fun i => bK.repr xK i) (fun _ => 0) (e.symm c)
    refine ⟨d, ?_, ?_⟩
    · intro c hc
      simp only [d]
      rcases h : e.symm c with i | t
      · exfalso; apply hc
        exact mem_map.mpr ⟨i, mem_univ _, by show e (Sum.inl i) = c; rw [← h]; simp⟩
      · rfl
    · rw [mulVec_eq_sum]
      simp only [hQcol]
      have hoff : ∀ c, c ∉ S → d c = 0 := by
        intro c hc
        simp only [d]
        rcases h : e.symm c with i | t
        · exfalso; apply hc
          exact mem_map.mpr ⟨i, mem_univ _, by show e (Sum.inl i) = c; rw [← h]; simp⟩
        · rfl
      rw [← sum_subset (subset_univ S) (fun c _ hc => by rw [hoff c hc, zero_smul]), sum_map]
      have he : ∀ i, e.symm (emb i) = Sum.inl i := fun i => e.symm_apply_apply _
      simp only [d, he, Sum.elim_inl]
      simp only [show ∀ i, B (Sum.inl i) = v i from fun i => sumExtend_inl hv i]
      have := congrArg (fun z : K => (z : Fin n → ℚ)) (bK.sum_repr xK)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm


/-- the pencil (1 + X) M0 - X U -/
theorem skew_corank_even {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℚ) (hskew : M0ᵀ = -M0) :
    Even (n - finrank ℚ (LinearMap.ker (toLin' M0))) := by
  classical
  obtain ⟨Q, S, hS, hQ, hcol, hspan⟩ := adapted M0
  have hQinj : ∀ y, Q *ᵥ y = 0 → y = 0 := fun y hy => by
    by_contra h; exact hQ (exists_mulVec_eq_zero_iff.mp ⟨y, h, hy⟩)
  have hQTinj : ∀ y, Qᵀ *ᵥ y = 0 → y = 0 := fun y hy => by
    by_contra h; exact hQ (by rw [← det_transpose]; exact exists_mulVec_eq_zero_iff.mp ⟨y, h, hy⟩)
  let T := {c : Fin n // c ∉ S}
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin n) (Fin n) ℚ, A = Qᵀ * M0 * Q := ⟨_, rfl⟩
  let Z : Matrix T T ℚ := A.submatrix Subtype.val Subtype.val
  have hAskew : Aᵀ = -A := by
    rw [hA]; simp only [transpose_mul, transpose_transpose, hskew, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc]
  have hZskew : Zᵀ = -Z := by
    simp only [Z, transpose_submatrix, hAskew]; rfl
  have hrow : ∀ r ∈ S, ∀ c, A r c = 0 := by
    intro r hr c
    have h1 := congrFun (congrFun hAskew c) r
    rw [transpose_apply, Matrix.neg_apply] at h1
    rw [h1]
    have : A c r = 0 := by
      rw [hA]
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp [hcol r hr]
    rw [this, neg_zero]
  have hZ : Z.det ≠ 0 := by
    intro h
    obtain ⟨z, hz0, hz⟩ := exists_mulVec_eq_zero_iff.mpr h
    let zh : Fin n → ℚ := fun c => if hc : c ∈ S then 0 else z ⟨c, hc⟩
    have hAz : A *ᵥ zh = 0 := by
      funext r
      by_cases hr : r ∈ S
      · simp only [mulVec, dotProduct, hrow r hr, zero_mul, sum_const_zero, Pi.zero_apply]
      · have := congrFun hz ⟨r, hr⟩
        simp only [mulVec, dotProduct, Pi.zero_apply, Z, submatrix_apply] at this ⊢
        have hsplit := Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ S) (fun x => A r x * zh x)
        have h0 : ∑ i : {x // x ∈ S}, A r i * zh i = 0 :=
          sum_eq_zero (fun i _ => by simp [zh, i.2])
        have h2 : ∑ i : {x // x ∉ S}, A r i * zh i = ∑ i : T, A r i * z i :=
          sum_congr rfl (fun c _ => by simp [zh, c.2])
        have h0' : ∀ i : {x // (fun x => x ∈ S) x}, A r i * zh i = 0 := fun i => by simp [zh, i.2]
        simp only [h0', sum_const_zero, zero_add, h2, this] at hsplit
        exact hsplit.symm
    have h1 : M0 *ᵥ (Q *ᵥ zh) = 0 := by
      apply hQTinj
      rw [mulVec_mulVec, mulVec_mulVec, ← hA]; exact hAz
    obtain ⟨d, hd, hdq⟩ := hspan _ h1
    have : zh = d := sub_eq_zero.mp (hQinj _ (by rw [mulVec_sub, hdq, sub_self]))
    apply hz0
    funext c
    have := congrFun this c
    simp only [zh, dif_neg c.2, hd c c.2] at this
    exact this
  have hcardT : Fintype.card T = n - finrank ℚ (LinearMap.ker (toLin' M0)) := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hS, Fintype.card_fin]
  have := det_neg Z
  rw [← hZskew, det_transpose, hcardT] at this
  have h1 : ((-1 : ℚ) ^ (n - finrank ℚ (LinearMap.ker (toLin' M0)))) = 1 := by
    have := mul_right_cancel₀ hZ (this.symm.trans (one_mul _).symm)
    exact this
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp h1


end PencilSec
end
end SkewPart


namespace SymT
open SymC
noncomputable section

/-! ## Conjecture 6.5 -/

lemma wt'_neg_one (q s j : ℕ) : wt' (-1) q s j = 1 := by
  unfold wt'; simp

lemma Sol_sys_skew {n k : ℕ} {x : Fin (k + 1) → ℚ} {l : ℚ} (h : (x, l) ∈ Sol (-1) n k) :
    Sys (rr n k) (ss n k) k (fun _ => 1) (ext' x) l := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · rw [← Th_eq_Tg]; exact h2
  · intro j hj; have := h3 j hj; simp only [Th_eq_Tg, wt'_neg_one] at this; exact this

lemma sys_Sol {n k : ℕ} {x : Fin (k + 1) → ℚ} {l : ℚ}
    (h : Sys (rr n k) (ss n k) k (om1 (qq n k) (ss n k)) (ext' x) l) : (x, l) ∈ Sol 1 n k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · show ext' x (Th n k k) = 0; rw [Th_eq_Tg]; exact h2
  · intro j hj; show ext' x j - wt' 1 (qq n k) (ss n k) (Th n k j) * ext' x (Th n k j) = l
    rw [Th_eq_Tg, wt'_one]; exact h3 j hj

lemma sys_Sol_skew {n k : ℕ} {x : Fin (k + 1) → ℚ} {l : ℚ}
    (h : Sys (rr n k) (ss n k) k (fun _ => 1) (ext' x) l) : (x, l) ∈ Sol (-1) n k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · show ext' x (Th n k k) = 0; rw [Th_eq_Tg]; exact h2
  · intro j hj; show ext' x j - wt' (-1) (qq n k) (ss n k) (Th n k j) * ext' x (Th n k j) = l
    rw [Th_eq_Tg, wt'_neg_one]; exact h3 j hj

lemma ext'_eq_zero {k : ℕ} (x : Fin (k + 1) → ℚ) (h : ∀ j ≤ k, ext' x j = 0) : x = 0 := by
  funext j; have := h j (by have := j.2; omega); unfold ext' at this; rw [dif_pos j.2] at this
  exact this

/-- the sign change as a linear map -/
def Mtau (q r s k : ℕ) : ((Fin (k + 1) → ℚ) × ℚ) →ₗ[ℚ] ((Fin (k + 1) → ℚ) × ℚ) where
  toFun p := (fun j => tau q r s k j * p.1 j, p.2)
  map_add' p p' := by ext j <;> simp <;> ring
  map_smul' a p := by ext j <;> simp <;> ring

lemma ext'_Mtau (q r s k : ℕ) (p : (Fin (k + 1) → ℚ) × ℚ) (j : ℕ) :
    ext' (Mtau q r s k p).1 j = tau q r s k j * ext' p.1 j := by
  unfold ext' Mtau; simp only [LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> simp

lemma Mtau_inj (q r s k : ℕ) : Function.Injective (Mtau q r s k) := by
  intro p p' h
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [Mtau, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
  refine Prod.ext (funext fun j => ?_) h2
  have := congrFun h1 j
  have hsq := tau_sq (r := r) (s := s) (k := k) q j
  have e : tau q r s k j * (tau q r s k j * p.1 j) = tau q r s k j * (tau q r s k j * p'.1 j) := by
    rw [this]
  rw [← mul_assoc, ← mul_assoc, hsq, one_mul, one_mul] at e; exact e

lemma finrank_le_of_map {V : Submodule ℚ ((Fin (k + 1) → ℚ) × ℚ)} {W : Submodule ℚ ((Fin (k + 1) → ℚ) × ℚ)}
    (f : ((Fin (k + 1) → ℚ) × ℚ) →ₗ[ℚ] ((Fin (k + 1) → ℚ) × ℚ)) (hf : Function.Injective f)
    (hVW : ∀ p ∈ V, f p ∈ W) : Module.finrank ℚ V ≤ Module.finrank ℚ W := by
  let g : V →ₗ[ℚ] W := LinearMap.codRestrict W (f.comp V.subtype) (fun p => hVW p.1 p.2)
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  intro a b hab
  apply Subtype.ext
  have : f a.1 = f b.1 := congrArg Subtype.val hab
  exact hf this

/-- Case A: the two nullities agree -/
theorem caseA (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) {j0 : ℕ} (h0 : j0 ∈ Pset (rr n k) (ss n k) k)
    (hμ : ∏ i ∈ range (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j0),
      om1 (qq n k) (ss n k) ((Tg (rr n k) (ss n k) k)^[i + 1] j0) = 1) :
    Module.finrank ℚ (Sol 1 n k) = Module.finrank ℚ (Sol (-1) n k) := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have hr : rr n k < k := rr_lt hk1
  have hs : ss n k ≤ k := ss_le
  set M := Mtau (qq n k) (rr n k) (ss n k) k
  apply le_antisymm
  · apply finrank_le_of_map M (Mtau_inj _ _ _ _)
    rintro ⟨x, l⟩ hp
    obtain ⟨hl, h1, h2⟩ := symA hr hs (qq n k) hk h0 hμ _ _ (Sol_sys hp)
    have := twist_sym_skew hr hs (qq n k) h0 hμ (ext' x) h1 h2
    have hM : M (x, l) = ((M (x, l)).1, 0) := by
      simp only [M, Mtau, LinearMap.coe_mk, AddHom.coe_mk, hl]
    rw [hM]
    apply sys_Sol_skew
    have e : ext' (M (x, l)).1 = fun j => tau (qq n k) (rr n k) (ss n k) k j * ext' x j :=
      funext fun j => ext'_Mtau _ _ _ _ _ j
    rw [e]; exact this
  · apply finrank_le_of_map M (Mtau_inj _ _ _ _)
    rintro ⟨x, l⟩ hp
    obtain ⟨hl, h1, h2⟩ := skew_sys hr hs _ _ (Sol_sys_skew hp)
    have := twist_skew_sym hr hs (qq n k) h0 hμ (ext' x) h1 h2
    have hM : M (x, l) = ((M (x, l)).1, 0) := by
      simp only [M, Mtau, LinearMap.coe_mk, AddHom.coe_mk, hl]
    rw [hM]
    apply sys_Sol
    have e : ext' (M (x, l)).1 = fun j => tau (qq n k) (rr n k) (ss n k) k j * ext' x j :=
      funext fun j => ext'_Mtau _ _ _ _ _ j
    rw [e]; exact this

/-- Case B: the symmetric nullity is at most one, and a nonzero solution has l ≠ 0 -/
theorem caseB_inj (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k)
    (hμ : ∀ j ∈ Pset (rr n k) (ss n k) k,
      ∏ i ∈ range (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j),
        om1 (qq n k) (ss n k) ((Tg (rr n k) (ss n k) k)^[i + 1] j) ≠ 1)
    (p : (Fin (k + 1) → ℚ) × ℚ) (hp : p ∈ Sol 1 n k) (h0 : p.2 = 0) : p = 0 := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  obtain ⟨x, l⟩ := p
  simp only at h0; subst h0
  have := symB (rr_lt hk1) ss_le (qq n k) hμ _ (Sol_sys hp)
  rw [ext'_eq_zero x this]; rfl

theorem caseB_le (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k)
    (hμ : ∀ j ∈ Pset (rr n k) (ss n k) k,
      ∏ i ∈ range (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j),
        om1 (qq n k) (ss n k) ((Tg (rr n k) (ss n k) k)^[i + 1] j) ≠ 1) :
    Module.finrank ℚ (Sol 1 n k) ≤ 1 := by
  let g : Sol 1 n k →ₗ[ℚ] ℚ := (LinearMap.snd ℚ _ ℚ).comp (Sol 1 n k).subtype
  have hg : Function.Injective g := by
    intro a b hab
    have h := caseB_inj n k hn hk hμ (a.1 - b.1) (Submodule.sub_mem _ a.2 b.2) (by
      have : a.1.2 = b.1.2 := hab
      simp [this])
    exact Subtype.ext (sub_eq_zero.mp h)
  have := LinearMap.finrank_le_finrank_of_injective hg
  rwa [Module.finrank_self] at this

/-- the skew nullity counts the cycles -/
theorem skew_count (n k : ℕ) (hk1 : 1 ≤ k) :
    Module.finrank ℚ (Sol (-1) n k) = (Rset (rr n k) (ss n k) k).card := by
  classical
  have hr : rr n k < k := rr_lt hk1
  have hs : ss n k ≤ k := ss_le
  set R := Rset (rr n k) (ss n k) k
  set P := Pset (rr n k) (ss n k) k
  set T := Tg (rr n k) (ss n k) k
  have hRP : ∀ x ∈ R, x ∈ P := fun x hx => (Finset.mem_filter.mp hx).1
  have hRrep : ∀ x ∈ R, rep (rr n k) (ss n k) k x = x := fun x hx => (Finset.mem_filter.mp hx).2
  have hrepR : ∀ j ∈ P, rep (rr n k) (ss n k) k j ∈ R := fun j hj =>
    Finset.mem_filter.mpr ⟨rep_Pset hr hs hj, rep_rep hr hs ((mem_Pset_iff hr hs).mp hj).1⟩
  let g : Sol (-1) n k →ₗ[ℚ] (R → ℚ) :=
    { toFun := fun p r => ext' p.1.1 r
      map_add' := fun p p' => by funext r; simp [ext'_add]
      map_smul' := fun a p => by funext r; simp [ext'_smul] }
  have hinv : ∀ X : ℕ → ℚ, (∀ j ∈ P, X j = X (T j)) → ∀ j ∈ P, ∀ i, X ((T)^[i] j) = X j := by
    intro X hX j hj i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ← hX _ (Pset_iter hr hs hj i), ih]
  have hinj : Function.Injective g := by
    intro a b hab
    have hz : ∀ r ∈ R, ext' (a.1.1 - b.1.1) r = 0 := by
      intro r hr'
      have := congrFun hab ⟨r, hr'⟩
      simp only [g, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [show a.1.1 - b.1.1 = a.1.1 + (-1 : ℚ) • b.1.1 by simp [sub_eq_add_neg], ext'_add, ext'_smul,
        this]; ring
    have hmem : (a.1.1 - b.1.1, a.1.2 - b.1.2) ∈ Sol (-1) n k := Submodule.sub_mem _ a.2 b.2
    obtain ⟨hl, h1, h2⟩ := skew_sys hr hs _ _ (Sol_sys_skew hmem)
    have hx : a.1.1 - b.1.1 = 0 := by
      apply ext'_eq_zero
      intro j hj
      by_cases hjP : j ∈ P
      · obtain ⟨bb, _, hb⟩ := rep_back hr hs hj
        rw [← hb, hinv _ h2 _ (rep_Pset hr hs hjP)]
        exact hz _ (hrepR j hjP)
      · exact h1 j hj hjP
    apply Subtype.ext
    exact Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hl)
  have hsurj : Function.Surjective g := by
    intro y
    let x : Fin (k + 1) → ℚ := fun j =>
      if h : (j : ℕ) ∈ P then y ⟨rep (rr n k) (ss n k) k j, hrepR _ h⟩ else 0
    have hx : ∀ j : ℕ, ext' x j = if h : j ∈ P then y ⟨rep (rr n k) (ss n k) k j, hrepR _ h⟩ else 0 := by
      intro j; unfold ext'
      split_ifs with h1 h2 h2
      · simp [x, h2]
      · simp [x, h2]
      · exact absurd ((mem_Pset_iff hr hs).mp h2).1 (by omega)
      · rfl
    have hS : (x, (0 : ℚ)) ∈ Sol (-1) n k := by
      apply sys_Sol_skew
      apply sys_of hr hs
      · intro j hj hjP; rw [hx, dif_neg hjP]
      · intro j hj
        have hTj := Pset_inv hr hs hj
        rw [hx, hx, dif_pos hj, dif_pos hTj, one_mul]
        congr 1; apply Subtype.ext; simp only
        exact (rep_T hr hs ((mem_Pset_iff hr hs).mp hj).1).symm
    refine ⟨⟨(x, 0), hS⟩, ?_⟩
    funext r
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hx, dif_pos (hRP r r.2)]
    congr 1; apply Subtype.ext; exact hRrep r r.2
  have := (LinearEquiv.ofBijective g ⟨hinj, hsurj⟩).finrank_eq
  rw [this, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]


lemma rho'_bij_sum (r k : ℕ) (hr : r < k) (f : ℕ → ℚ) :
    ∑ j ∈ range k, f (SymT.rho' r k j) = ∑ i ∈ range k, f i := by
  apply Finset.sum_nbij (SymT.rho' r k)
  · intro a ha; simp only [mem_range] at ha ⊢; unfold SymT.rho'; split_ifs <;> omega
  · intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    unfold SymT.rho' at hab; split_ifs at hab <;> omega
  · intro i hi
    simp only [coe_range, Set.mem_Iio] at hi
    refine ⟨if i + r < k then i + r else i + r - k, ?_, ?_⟩
    · simp only [coe_range, Set.mem_Iio]; split_ifs <;> omega
    · unfold SymT.rho'; split_ifs <;> omega
  · intro a _; rfl

/-- for a kernel vector of S(n,k), the common value l is twice the sum of the entries -/
lemma Psi_l (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) (v : Fin n → ℚ) (hv : Mat 1 n k *ᵥ v = 0) :
    (Psi 1 n k v).2 = 2 * ∑ i, v i := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have he : (sig k).eval (-(1 : ℚ)) ≠ 0 := by
    obtain ⟨t, ht⟩ := hk; rw [ht, sig_eval_neg_one]; norm_num
  have hsupp := Q_supp 1 n k hn v hv
  obtain ⟨l, h1, h2⟩ := (eqs_iff 1 (by norm_num) n k hn hk1 he _ hsupp).mp (dvd_mul_right _ _)
  set Q := Phi 1 k * pv v with hQ
  have hl : (Psi 1 n k v).2 = l := h1 0 (by omega)
  rw [hl]
  have hsum : ∑ j ∈ range k, (Q.coeff j + Bv (n + k) k Q (SymT.rho' (rr n k) k j)) = k * l := by
    rw [sum_congr rfl (fun j hj => h1 j (mem_range.mp hj))]; simp
  rw [sum_add_distrib, rho'_bij_sum (rr n k) k (rr_lt hk1) (Bv (n + k) k Q)] at hsum
  have hB : ∑ i ∈ range k, Bv (n + k) k Q i = ∑ i ∈ range k, Q.coeff (n + k + i) :=
    sum_congr rfl (fun i hi => by simp [Bv, mem_range.mp hi])
  rw [hB] at hsum
  have hev : Q.eval 1 = ∑ j ∈ range k, Q.coeff j + ∑ i ∈ range k, Q.coeff (n + k + i) := by
    conv_lhs => rw [Q_split (n + k) k (by omega) Q hsupp]
    simp [eval_finsetSum]
  have hP1 : (Phi 1 k).eval 1 = k * 2 := by
    unfold Phi; rw [eval_mul, sig_eval_one]
    simp only [eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]; ring
  have hpv1 : (pv v).eval 1 = ∑ i, v i := by unfold pv; simp [eval_finsetSum]
  have hev2 : Q.eval 1 = (k * 2) * ∑ i, v i := by rw [hQ, eval_mul, hP1, hpv1]
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have : (k : ℚ) * l = k * (2 * ∑ i, v i) := by rw [← hsum, ← hev, hev2]; ring
  exact mul_left_cancel₀ hk0 this

/-- skew-symmetric vectors: v (n-1-i) = - v i -/
def IsSkewVec {n : ℕ} (v : Fin n → ℚ) : Prop := ∀ i : Fin n, v (Fin.rev i) = - v i

lemma skew_sum {n : ℕ} (v : Fin n → ℚ) (h : IsSkewVec v) : ∑ i, v i = 0 := by
  unfold IsSkewVec at h
  have e : ∑ i, v (Fin.rev i) = ∑ i, v i := Fintype.sum_equiv Fin.revPerm _ _ (fun i => rfl)
  simp only [h, sum_neg_distrib] at e
  linarith

lemma Amat_skew (n k : ℕ) : (Amat n k)ᵀ = - Amat n k := by
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, Amat, of_apply]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- **Conjecture 6.5** (Evans–Greene–Van Veen, ELA 2021), for odd k and every n ≥ 1:
N₀ ∈ {N, 0, 1}; N₀ > 1 ⇒ N₀ = N; and N₀ = 1 ⇒ n odd, N₀ ≤ N, with N₀ = N when the null space
of S(n,k) contains a nonzero skew-symmetric vector. -/
theorem conjecture_6_5 (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) :
    (N0 n k = NN n k ∨ N0 n k = 0 ∨ N0 n k = 1) ∧
    (1 < N0 n k → N0 n k = NN n k) ∧
    (N0 n k = 1 → Odd n ∧ N0 n k ≤ NN n k ∧
      ((∃ v : Fin n → ℚ, v ≠ 0 ∧ IsSkewVec v ∧ Smat n k *ᵥ v = 0) → N0 n k = NN n k)) := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have hr : rr n k < k := rr_lt hk1
  have hs : ss n k ≤ k := ss_le
  have heS : (sig k).eval (-(1 : ℚ)) ≠ 0 := by
    obtain ⟨t, ht⟩ := hk; rw [ht, sig_eval_neg_one]; norm_num
  have heA : (sig k).eval (-(-1 : ℚ)) ≠ 0 := by
    rw [neg_neg, sig_eval_one]; exact_mod_cast (show k ≠ 0 by omega)
  have hN0 : N0 n k = Module.finrank ℚ (Sol 1 n k) := by
    unfold N0; rw [Smat_eq, nullity_eq_Sol 1 (by norm_num) n k hn hk1 heS]
  have hNN : NN n k = Module.finrank ℚ (Sol (-1) n k) := by
    unfold NN; rw [Amat_eq, nullity_eq_Sol (-1) (by norm_num) n k hn hk1 heA]
  have hpar : Even (n - NN n k) := SkewPart.skew_corank_even (Amat n k) (Amat_skew n k)
  have hNNle : NN n k ≤ n := by
    unfold NN
    have := Submodule.finrank_le (LinearMap.ker (Matrix.toLin' (Amat n k)))
    rwa [Module.finrank_fin_fun] at this
  by_cases hA : ∃ j0 ∈ Pset (rr n k) (ss n k) k,
      ∏ i ∈ range (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j0),
        om1 (qq n k) (ss n k) ((Tg (rr n k) (ss n k) k)^[i + 1] j0) = 1
  · obtain ⟨j0, h0, hμ⟩ := hA
    have heq : N0 n k = NN n k := by rw [hN0, hNN]; exact caseA n k hn hk h0 hμ
    refine ⟨Or.inl heq, fun _ => heq, fun h1 => ⟨?_, heq.le, fun _ => heq⟩⟩
    rw [heq] at h1; rw [h1] at hpar
    obtain ⟨a, ha⟩ := hpar; exact ⟨a, by omega⟩
  · push Not at hA
    have hle : N0 n k ≤ 1 := by rw [hN0]; exact caseB_le n k hn hk hA
    refine ⟨Or.inr (by omega), fun h => absurd h (by omega), fun h1 => ?_⟩
    have hpos : 0 < Module.finrank ℚ (Sol 1 n k) := by rw [← hN0]; omega
    obtain ⟨p, hp0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hl : p.1.2 ≠ 0 := fun h => hp0 (Subtype.ext (caseB_inj n k hn hk hA p.1 p.2 h))
    have hodd := symB_l hr hs (qq n k) _ _ (Sol_sys (x := p.1.1) (l := p.1.2) p.2) hl
    have hPodd : Odd (Pset (rr n k) (ss n k) k).card := by
      rcases hodd with h | h
      · exact h
      · exfalso; obtain ⟨c, hc⟩ := hk; omega
    have hPne : (Pset (rr n k) (ss n k) k).Nonempty := by
      rw [← Finset.card_pos]; obtain ⟨c, hc⟩ := hPodd; omega
    obtain ⟨j0, h0⟩ := hPne
    have hcard := card_P_eq hr hs h0
    have hRodd : Odd (Rset (rr n k) (ss n k) k).card := by
      rw [hcard] at hPodd; exact (Nat.odd_mul.mp hPodd).2
    have hNNR : NN n k = (Rset (rr n k) (ss n k) k).card := by rw [hNN]; exact skew_count n k hk1
    rw [← hNNR] at hRodd
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hpar; obtain ⟨b, hb⟩ := hRodd; exact ⟨a + b, by omega⟩
    · obtain ⟨b, hb⟩ := hRodd; omega
    · rintro ⟨v, hv0, hvs, hvk⟩
      exfalso
      have hvk' : Mat 1 n k *ᵥ v = 0 := by rw [← Smat_eq]; exact hvk
      have hPsi := Psi_mem 1 (by norm_num) n k hn hk1 heS v hvk'
      have hl0 : (Psi 1 n k v).2 = 0 := by rw [Psi_l n k hn hk v hvk', skew_sum v hvs, mul_zero]
      have := caseB_inj n k hn hk hA _ hPsi hl0
      exact hv0 (Psi_inj 1 (by norm_num) n k hn hk1 heS v hvk' this)

end
end SymT

#print axioms SymT.conjecture_6_4
#print axioms SymT.conjecture_6_5
