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

/-! # Extension: Conjecture 6.2 -/

namespace SymC

def iota (r k j : ℕ) : ℕ := if r ≤ j then r + k - 1 - j else r - 1 - j

def jstar (r k : ℕ) : ℕ := if r % 2 = 0 then (r + k - 1) / 2 else (r - 1) / 2

section ext62
variable {r s k : ℕ} (hr : r < k) (hs : s ≤ k)
include hr hs

lemma iota_lt {j : ℕ} (hj : j < k) : iota r k j < k := by unfold iota; split_ifs <;> omega

lemma jstar_lt (hk : k % 2 = 1) : jstar r k < k := by unfold jstar; split_ifs <;> omega

lemma rho'_jstar (hk : k % 2 = 1) : rho' r k (jstar r k) = k - 1 - jstar r k := by
  unfold rho' jstar; split_ifs <;> omega

lemma iota_fix (hk : k % 2 = 1) {j : ℕ} (hj : j < k) (h : iota r k j = j) : j = jstar r k := by
  unfold iota jstar at *; split_ifs at * <;> omega

/-- fact 1: T (ι (T j)) = ι j -/
lemma T_iota_T {j : ℕ} (hj : j < k) (hT : Tg r s k j < k) :
    Tg r s k (iota r k (Tg r s k j)) = iota r k j := by
  unfold Tg iota sinv rho' at *; split_ifs at * <;> omega

/-- ι reverses the path -/
lemma iota_path (i : ℕ) (hi1 : 1 ≤ i) (hip : i < Function.minimalPeriod (Tg r s k) k) :
    iota r k ((Tg r s k)^[i] k) = (Tg r s k)^[Function.minimalPeriod (Tg r s k) k - i] k := by
  set p := Function.minimalPeriod (Tg r s k) k with hp
  have hpk : (Tg r s k)^[p] k = k := Function.iterate_minimalPeriod
  have hlt : ∀ i, 0 < i → i < p → (Tg r s k)^[i] k < k := by
    intro i hi0 hip
    have hle := iter_le hr hs i (le_refl k)
    rcases Nat.lt_or_ge ((Tg r s k)^[i] k) k with h | h
    · exact h
    · exfalso
      have := Function.IsPeriodicPt.minimalPeriod_le hi0 (show (Tg r s k)^[i] k = k by omega)
      omega
  -- downward induction: P d : iota (y (p-1-d)) = y (d+1)
  have key : ∀ d, d + 1 < p → iota r k ((Tg r s k)^[p - 1 - d] k) = (Tg r s k)^[d + 1] k := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hy : (Tg r s k)^[p - 1] k < k := hlt _ (by omega) (by omega)
      have hT : Tg r s k ((Tg r s k)^[p - 1] k) = k := by
        rw [← Function.iterate_succ_apply' (Tg r s k), show (p - 1).succ = p by omega, hpk]
      simp only [Nat.sub_zero, zero_add, Function.iterate_one]
      generalize (Tg r s k)^[p - 1] k = y at hy hT
      unfold Tg iota sinv rho' at *; split_ifs at * <;> omega
    | succ d ih =>
      intro hd
      have e := ih (by omega)
      have hy : (Tg r s k)^[p - 1 - (d + 1)] k < k := hlt _ (by omega) (by omega)
      have hTy : Tg r s k ((Tg r s k)^[p - 1 - (d + 1)] k) = (Tg r s k)^[p - 1 - d] k := by
        rw [← Function.iterate_succ_apply' (Tg r s k)]; congr 1; omega
      have hTy' : Tg r s k ((Tg r s k)^[p - 1 - (d + 1)] k) < k := by
        rw [hTy]; exact hlt _ (by omega) (by omega)
      have f1 := T_iota_T hr hs hy hTy'
      rw [hTy, e] at f1
      rw [← f1, ← Function.iterate_succ_apply' (Tg r s k)]
  have := key (p - 1 - i) (by omega)
  rw [show p - 1 - (p - 1 - i) = i by omega, show p - 1 - i + 1 = p - i by omega] at this
  exact this

/-- the fixed point of ι is off the path when the path has an odd period -/
lemma jstar_P (hk : k % 2 = 1) (hodd : Function.minimalPeriod (Tg r s k) k % 2 = 1) :
    jstar r k ∈ Pset r s k := by
  by_contra hn
  have hjk := jstar_lt (r := r) hr hs hk
  obtain ⟨i, hi⟩ := not_Pset_orbit hr hs hjk.le hn
  set p := Function.minimalPeriod (Tg r s k) k with hp
  have hp0 : 0 < p := per_pos hr hs le_rfl
  have hi' : jstar r k = (Tg r s k)^[i % p] k := by
    rw [hi]; exact (Function.iterate_mod_minimalPeriod_eq).symm
  have hip : i % p < p := Nat.mod_lt _ hp0
  have hi0 : i % p ≠ 0 := by intro h; rw [h] at hi'; simp at hi'; omega
  have hfix : iota r k (jstar r k) = jstar r k := by
    unfold iota jstar; split_ifs <;> omega
  have e := iota_path hr hs (i % p) (by omega) hip
  rw [← hi', hfix] at e
  -- jstar = y (i%p) = y (p - i%p)
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := Tg r s k) (x := k)
    (show i % p ∈ Set.Iio p from hip) (show p - i % p ∈ Set.Iio p from by
      simp only [Set.mem_Iio]; omega) (by dsimp only; rw [← hi', ← e])
  omega

end ext62
end SymC

namespace SymT
open SymC

/-! ## Shifting n by k² + k -/

lemma rr_shift (n k : ℕ) : rr (n + (k * k + k)) k = rr n k := by
  unfold rr
  rw [show n + (k * k + k) + k = (n + k) + k * (k + 1) by ring, Nat.add_mul_mod_self_left]

lemma ss_shift (n k : ℕ) : ss (n + (k * k + k)) k = ss n k := by
  unfold ss
  rw [show n + (k * k + k) + k = (n + k) + (k + 1) * k by ring, Nat.add_mul_mod_self_left]

lemma qq_shift (n k : ℕ) : qq (n + (k * k + k)) k = qq n k + k := by
  unfold qq
  rw [show n + (k * k + k) + k = (n + k) + (k + 1) * k by ring,
    Nat.add_mul_div_left _ _ (by omega)]

lemma om1_shift (q s y k : ℕ) (hk : Odd k) : om1 (q + k) s y = - om1 q s y := by
  unfold om1; rw [pow_add, hk.neg_one_pow]; ring

lemma prod_neg_range (f : ℕ → ℚ) (L : ℕ) :
    ∏ i ∈ range L, (- f i) = (-1) ^ L * ∏ i ∈ range L, f i := by
  induction L with
  | zero => simp
  | succ L ih => rw [prod_range_succ, prod_range_succ, ih, pow_succ]; ring

/-! ## Symmetric vectors and the reversal -/

def IsSymVec {n : ℕ} (v : Fin n → ℚ) : Prop := ∀ i : Fin n, v (Fin.rev i) = v i

lemma Smat_rev (n k : ℕ) (w : Fin n → ℚ) :
    Smat n k *ᵥ (fun i => w (Fin.rev i)) = fun i => (Smat n k *ᵥ w) (Fin.rev i) := by
  funext i
  simp only [mulVec, dotProduct]
  rw [← Fintype.sum_equiv Fin.revPerm (fun j => Smat n k i (Fin.rev j) * w j)
    (fun j => Smat n k i j * w (Fin.rev j)) (fun j => by simp [Fin.revPerm])]
  refine sum_congr rfl (fun j _ => ?_)
  congr 1
  unfold Smat; simp only [of_apply, ne_eq, Fin.ext_iff, Fin.val_rev]
  have := i.2; have := j.2
  split_ifs <;> first | rfl | omega

lemma Phi_reflect (k : ℕ) : reflect (2 * k) (Phi 1 k) = Phi 1 k := by
  ext i
  rw [coeff_reflect, coeff_Phi, coeff_Phi]
  by_cases hi : i ≤ 2 * k
  · rw [revAt_le hi]; split_ifs <;> first | rfl | (exfalso; omega) | ring_nf | omega
  · rw [revAt_eq_self_of_lt (by omega)]

lemma Phi_natDeg (k : ℕ) : (Phi 1 k).natDegree ≤ 2 * k := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN; rw [coeff_Phi]
  have hN' : 2 * k < N := by exact_mod_cast hN
  rw [if_neg (by omega), if_neg (by omega)]; ring

lemma pv_natDeg {n : ℕ} (v : Fin n → ℚ) : (pv v).natDegree ≤ n - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN; rw [pv_coeff]
  have hN' : n - 1 < N := by exact_mod_cast hN
  by_cases h : N < n
  · exfalso; omega
  · rw [dif_neg h]

lemma pv_reflect {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℚ) (hv : IsSymVec v) :
    reflect (n - 1) (pv v) = pv v := by
  ext i
  rw [coeff_reflect]
  by_cases hi : i ≤ n - 1
  · rw [revAt_le hi, pv_coeff, pv_coeff, dif_pos (by omega), dif_pos (by omega)]
    have := hv ⟨i, by omega⟩
    rw [← this]; congr 1; ext; simp only [Fin.val_rev]; omega
  · rw [revAt_eq_self_of_lt (by omega)]

lemma Q_symm {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (v : Fin n → ℚ) (hv : IsSymVec v) (d : ℕ)
    (hd : d ≤ 2 * k + (n - 1)) :
    (Phi 1 k * pv v).coeff d = (Phi 1 k * pv v).coeff (2 * k + (n - 1) - d) := by
  have e : reflect (2 * k + (n - 1)) (Phi 1 k * pv v) = Phi 1 k * pv v := by
    rw [reflect_mul _ _ (Phi_natDeg k) (pv_natDeg v), Phi_reflect, pv_reflect hn v hv]
  conv_lhs => rw [← e]
  rw [coeff_reflect, revAt_le hd]

lemma rho'T_jstar {r k : ℕ} (hr : r < k) (hk : k % 2 = 1) :
    SymT.rho' r k (jstar r k) = k - 1 - jstar r k := by
  unfold SymT.rho' jstar; split_ifs <;> omega

/-- for a symmetric kernel vector, 2 X_{j*} = l -/
lemma sym_X (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) (v : Fin n → ℚ) (hv : IsSymVec v)
    (hvk : Mat 1 n k *ᵥ v = 0) :
    2 * ext' (Psi 1 n k v).1 (jstar (rr n k) k) = (Psi 1 n k v).2 := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have hk2 : k % 2 = 1 := by obtain ⟨c, hc⟩ := hk; omega
  have hr := rr_lt (n := n) hk1
  have he : (sig k).eval (-(1 : ℚ)) ≠ 0 := by
    obtain ⟨t, ht⟩ := hk; rw [ht, sig_eval_neg_one]; norm_num
  have hsupp := Q_supp 1 n k hn v hvk
  obtain ⟨l, h1, _⟩ := (eqs_iff 1 (by norm_num) n k hn hk1 he _ hsupp).mp (dvd_mul_right _ _)
  have hl : (Psi 1 n k v).2 = l := h1 0 (by omega)
  have hj := jstar_lt (r := rr n k) (s := 0) hr (by omega) hk2
  rw [hl, ext'_Psi 1 n k v _ hj.le]
  have e := h1 _ hj
  rw [rho'T_jstar hr hk2] at e
  unfold Bv at e; rw [if_pos (by omega)] at e
  unfold Av; rw [if_pos hj]
  have hs := Q_symm hn k v hv (jstar (rr n k) k) (by omega)
  rw [show n + k + (k - 1 - jstar (rr n k) k) = 2 * k + (n - 1) - jstar (rr n k) k by omega] at e
  rw [← hs] at e; linarith

lemma N0_Sol (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) : N0 n k = Module.finrank ℚ (Sol 1 n k) := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have heS : (sig k).eval (-(1 : ℚ)) ≠ 0 := by
    obtain ⟨t, ht⟩ := hk; rw [ht, sig_eval_neg_one]; norm_num
  unfold N0; rw [Smat_eq, nullity_eq_Sol 1 (by norm_num) n k hn hk1 heS]

lemma NN_Sol (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) : NN n k = Module.finrank ℚ (Sol (-1) n k) := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have heA : (sig k).eval (-(-1 : ℚ)) ≠ 0 := by
    rw [neg_neg, sig_eval_one]; exact_mod_cast (show k ≠ 0 by omega)
  unfold NN; rw [Amat_eq, nullity_eq_Sol (-1) (by norm_num) n k hn hk1 heA]

/-- Lemma B(ii): in case A with a single cycle there is no nonzero symmetric kernel vector -/
theorem caseA_nosym (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) {j0 : ℕ}
    (h0 : j0 ∈ Pset (rr n k) (ss n k) k)
    (hμ : ∏ i ∈ range (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j0),
      om1 (qq n k) (ss n k) ((Tg (rr n k) (ss n k) k)^[i + 1] j0) = 1)
    (hR : (Rset (rr n k) (ss n k) k).card = 1)
    (v : Fin n → ℚ) (hv : IsSymVec v) (hvk : Smat n k *ᵥ v = 0) : v = 0 := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have hk2 : k % 2 = 1 := by obtain ⟨c, hc⟩ := hk; omega
  have hr : rr n k < k := rr_lt hk1
  have hs : ss n k ≤ k := ss_le
  have heS : (sig k).eval (-(1 : ℚ)) ≠ 0 := by
    obtain ⟨t, ht⟩ := hk; rw [ht, sig_eval_neg_one]; norm_num
  have hvk' : Mat 1 n k *ᵥ v = 0 := by rw [← Smat_eq]; exact hvk
  have hPsi := Psi_mem 1 (by norm_num) n k hn hk1 heS v hvk'
  obtain ⟨hl, h1, h2⟩ := symA hr hs (qq n k) hk h0 hμ _ _
    (Sol_sys (x := (Psi 1 n k v).1) (l := (Psi 1 n k v).2) hPsi)
  set T := Tg (rr n k) (ss n k) k
  set X := ext' (Psi 1 n k v).1
  have hXs : X (jstar (rr n k) k) = 0 := by
    have := sym_X n k hn hk v hv hvk'; rw [hl] at this; simp only [X]; linarith
  -- the cycle length is odd, so the path period is odd
  have hj0 : j0 < k := by have := mem_Pset_lt hr hs h0 0; simpa using this
  have hodd : ¬ Even (Function.minimalPeriod T j0) := by
    intro he; rw [slope_even hr hs (qq n k) hk hj0 (mem_Pset_lt hr hs h0) he] at hμ; norm_num at hμ
  have hc := card_Pset hr hs
  rw [card_P_eq hr hs h0, hR, mul_one] at hc
  have hpodd : Function.minimalPeriod T k % 2 = 1 := by
    rw [Nat.not_even_iff_odd] at hodd; obtain ⟨a, ha⟩ := hodd
    simp only [T] at ha ⊢; omega
  have hjP := jstar_P hr hs hk2 hpodd
  -- propagate the zero
  have back : ∀ b y, y ∈ Pset (rr n k) (ss n k) k → X (T^[b] y) = 0 → X y = 0 := by
    intro b; induction b with
    | zero => intro y _ h; simpa using h
    | succ b ih =>
      intro y hy h
      rw [Function.iterate_succ_apply] at h
      have hTy : T y ∈ Pset (rr n k) (ss n k) k := by
        have := Pset_iter hr hs hy 1; simpa using this
      have := ih _ hTy h
      rw [h2 y hy, this, mul_zero]
  have fwd : ∀ b y, y ∈ Pset (rr n k) (ss n k) k → X y = 0 → X (T^[b] y) = 0 := by
    intro b; induction b with
    | zero => intro y _ h; simpa using h
    | succ b ih =>
      intro y hy h
      rw [Function.iterate_succ_apply']
      have hb := ih y hy h
      have e := h2 _ (Pset_iter hr hs hy b)
      rw [hb] at e
      have hne : om1 (qq n k) (ss n k) (T (T^[b] y)) ≠ 0 := by
        intro h0'; have := om1_sq (qq n k) (ss n k) (T (T^[b] y)); rw [h0'] at this; norm_num at this
      exact ((mul_eq_zero.mp e.symm).resolve_left hne)
  have hRone : ∀ a ∈ Rset (rr n k) (ss n k) k, ∀ b ∈ Rset (rr n k) (ss n k) k, a = b :=
    Finset.card_le_one.mp (by omega)
  have hrepR : ∀ j ∈ Pset (rr n k) (ss n k) k, rep (rr n k) (ss n k) k j ∈ Rset (rr n k) (ss n k) k := by
    intro j hj
    rw [Rset, mem_filter]
    exact ⟨rep_Pset hr hs hj, rep_rep hr hs ((mem_Pset_iff hr hs).mp hj).1⟩
  have hXrep : X (rep (rr n k) (ss n k) k (jstar (rr n k) k)) = 0 := by
    obtain ⟨b, _, hb⟩ := rep_back hr hs ((mem_Pset_iff hr hs).mp hjP).1
    exact back b _ (rep_Pset hr hs hjP) (by rw [hb]; exact hXs)
  have hall : ∀ j ≤ k, X j = 0 := by
    intro j hj
    by_cases hjP' : j ∈ Pset (rr n k) (ss n k) k
    · obtain ⟨b, _, hb⟩ := rep_back hr hs hj
      rw [hRone _ (hrepR j hjP') _ (hrepR _ hjP)] at hb
      rw [← hb]; exact fwd b _ (rep_Pset hr hs hjP) hXrep
    · exact h1 j hj hjP'
  have hx0 : (Psi 1 n k v).1 = 0 := ext'_eq_zero _ hall
  have hP0 : Psi 1 n k v = 0 := Prod.ext hx0 hl
  exact Psi_inj 1 (by norm_num) n k hn hk1 heS v hvk' hP0

/-- a zero symmetric nullity -/
theorem N0_zero (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k)
    (hA : ∀ j ∈ Pset (rr n k) (ss n k) k,
      ∏ i ∈ range (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j),
        om1 (qq n k) (ss n k) ((Tg (rr n k) (ss n k) k)^[i + 1] j) ≠ 1)
    (hP : ¬ Odd (Pset (rr n k) (ss n k) k).card) : N0 n k = 0 := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have hr : rr n k < k := rr_lt hk1
  have hs : ss n k ≤ k := ss_le
  rw [N0_Sol n k hn hk]
  have hle := caseB_le n k hn hk hA
  by_contra hne
  have hpos : 0 < Module.finrank ℚ (Sol 1 n k) := by omega
  obtain ⟨p, hp0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hl : p.1.2 ≠ 0 := fun h => hp0 (Subtype.ext (caseB_inj n k hn hk hA p.1 p.2 h))
  rcases symB_l hr hs (qq n k) _ _ (Sol_sys (x := p.1.1) (l := p.1.2) p.2) hl with h | h
  · exact hP h
  · obtain ⟨c, hc⟩ := hk; omega

/-- Lemma B(i): in case B with N₀ = 1 the null space contains a nonzero symmetric vector -/
theorem caseB_sym (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k)
    (hA : ∀ j ∈ Pset (rr n k) (ss n k) k,
      ∏ i ∈ range (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j),
        om1 (qq n k) (ss n k) ((Tg (rr n k) (ss n k) k)^[i + 1] j) ≠ 1)
    (h1 : N0 n k = 1) : ∃ v : Fin n → ℚ, v ≠ 0 ∧ IsSymVec v ∧ Smat n k *ᵥ v = 0 := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have heS : (sig k).eval (-(1 : ℚ)) ≠ 0 := by
    obtain ⟨t, ht⟩ := hk; rw [ht, sig_eval_neg_one]; norm_num
  have hpos : 0 < Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (Smat n k))) := by
    unfold N0 at h1; omega
  obtain ⟨⟨w, hw⟩, hw0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  rw [LinearMap.mem_ker, toLin'_apply] at hw
  have hw0' : w ≠ 0 := fun h => hw0 (Subtype.ext h)
  set u : Fin n → ℚ := fun i => w i + w (Fin.rev i) with hu
  have huk : Smat n k *ᵥ u = 0 := by
    have : u = w + (fun i => w (Fin.rev i)) := rfl
    rw [this, mulVec_add, Smat_rev, hw]; funext i; simp
  by_cases hu0 : u = 0
  · exfalso
    have hskew : IsSkewVec w := by
      intro i; have := congrFun hu0 i; simp only [hu, Pi.zero_apply] at this; linarith
    have hwk' : Mat 1 n k *ᵥ w = 0 := by rw [← Smat_eq]; exact hw
    have hPsi := Psi_mem 1 (by norm_num) n k hn hk1 heS w hwk'
    have hl0 : (Psi 1 n k w).2 = 0 := by rw [Psi_l n k hn hk w hwk', skew_sum w hskew, mul_zero]
    have := caseB_inj n k hn hk hA _ hPsi hl0
    exact hw0' (Psi_inj 1 (by norm_num) n k hn hk1 heS w hwk' this)
  · refine ⟨u, hu0, fun i => ?_, huk⟩
    simp only [hu, Fin.rev_rev]; ring

end SymT

namespace SymT
open SymC

/-- N₀ = 1 and the null space is spanned by a symmetric vector -/
def Sym1 (n k : ℕ) : Prop :=
  N0 n k = 1 ∧ ∃ v : Fin n → ℚ, v ≠ 0 ∧ IsSymVec v ∧ Smat n k *ᵥ v = 0

/-- the two members of a pair with opposite signs, when the first is in case A -/
theorem core (n1 n2 k : ℕ) (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2) (hk : Odd k)
    (hr : rr n2 k = rr n1 k) (hs : ss n2 k = ss n1 k)
    (hom : ∀ y, om1 (qq n2 k) (ss n1 k) y = - om1 (qq n1 k) (ss n1 k) y) {j0 : ℕ}
    (h0 : j0 ∈ Pset (rr n1 k) (ss n1 k) k)
    (hμ : ∏ i ∈ range (Function.minimalPeriod (Tg (rr n1 k) (ss n1 k) k) j0),
      om1 (qq n1 k) (ss n1 k) ((Tg (rr n1 k) (ss n1 k) k)^[i + 1] j0) = 1) :
    ¬ Sym1 n1 k ∧ 0 < N0 n1 k ∧ N0 n2 k ≤ 1 ∧ (Sym1 n2 k ↔ N0 n2 k = 1) := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have hr1 : rr n1 k < k := rr_lt hk1
  have hs1 : ss n1 k ≤ k := ss_le
  have hj0 : j0 < k := by have := mem_Pset_lt hr1 hs1 h0 0; simpa using this
  have hodd : ¬ Even (Function.minimalPeriod (Tg (rr n1 k) (ss n1 k) k) j0) := by
    intro he; rw [slope_even hr1 hs1 (qq n1 k) hk hj0 (mem_Pset_lt hr1 hs1 h0) he] at hμ
    norm_num at hμ
  have hB2 : ∀ j ∈ Pset (rr n2 k) (ss n2 k) k,
      ∏ i ∈ range (Function.minimalPeriod (Tg (rr n2 k) (ss n2 k) k) j),
        om1 (qq n2 k) (ss n2 k) ((Tg (rr n2 k) (ss n2 k) k)^[i + 1] j) ≠ 1 := by
    rw [hr, hs]
    intro j hj
    have hjk : j < k := by have := mem_Pset_lt hr1 hs1 hj 0; simpa using this
    rw [Finset.prod_congr rfl (fun i _ => hom _), prod_neg_range, slope_same hr1 hs1 (qq n1 k) hj h0,
      hμ, (same_period hr1 hs1 hjk hj0 (mem_Pset_lt hr1 hs1 hj) (mem_Pset_lt hr1 hs1 h0)).1]
    rw [Nat.not_even_iff_odd] at hodd; rw [hodd.neg_one_pow]; norm_num
  have hNN : N0 n1 k = (Rset (rr n1 k) (ss n1 k) k).card := by
    rw [N0_Sol n1 k hn1 hk, caseA n1 k hn1 hk h0 hμ, skew_count n1 k hk1]
  have hRpos : 0 < (Rset (rr n1 k) (ss n1 k) k).card := by
    apply Finset.card_pos.mpr
    refine ⟨rep (rr n1 k) (ss n1 k) k j0, ?_⟩
    rw [Rset, mem_filter]
    exact ⟨rep_Pset hr1 hs1 h0, rep_rep hr1 hs1 hj0.le⟩
  refine ⟨?_, by omega, ?_, ⟨fun h => h.1, fun h => ⟨h, caseB_sym n2 k hn2 hk hB2 h⟩⟩⟩
  · rintro ⟨h1, v, hv0, hvs, hvk⟩
    exact hv0 (caseA_nosym n1 k hn1 hk h0 hμ (by omega) v hvs hvk)
  · rw [N0_Sol n2 k hn2 hk]; exact caseB_le n2 k hn2 hk hB2

lemma Pset_zero (k : ℕ) (hk : 1 ≤ k) : Pset 0 k k = ∅ := by
  have down : ∀ i j, i ≤ j → j < k → (Tg 0 k k)^[i] j = j - i := by
    intro i; induction i with
    | zero => intro j _ _; simp
    | succ i ih =>
      intro j hij hjk
      rw [Function.iterate_succ_apply]
      have : Tg 0 k k j = j - 1 := by unfold Tg SymC.sinv SymC.rho'; split_ifs <;> omega
      rw [this, ih (j - 1) (by omega) (by omega)]; omega
  apply Finset.eq_empty_of_forall_notMem
  intro j hj
  rw [mem_Pset_iff (show 0 < k by omega) le_rfl] at hj
  obtain ⟨hjk, hne⟩ := hj
  rcases Nat.lt_or_ge j k with h | h
  · apply hne (j + 1)
    rw [Function.iterate_succ_apply', down j j le_rfl h, Nat.sub_self]
    unfold Tg SymC.sinv SymC.rho'; split_ifs <;> omega
  · exact hne 0 (by simp; omega)

lemma N0_K (k : ℕ) (hk : Odd k) : N0 (k * k + k) k = 0 := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have hr : rr (k * k + k) k = 0 := by
    have := rr_shift 0 k; rw [zero_add] at this; rw [this]; unfold rr; simp
  have hs : ss (k * k + k) k = k := by
    have := ss_shift 0 k; rw [zero_add] at this; rw [this]; unfold ss; simp
  have hP : Pset (rr (k * k + k) k) (ss (k * k + k) k) k = ∅ := by rw [hr, hs]; exact Pset_zero k hk1
  apply N0_zero _ k (by nlinarith) hk
  · rw [hP]; intro j hj; simp at hj
  · rw [hP]; simp

lemma N0_zero_n (k : ℕ) : N0 0 k = 0 := by
  unfold N0
  have := Submodule.finrank_le (LinearMap.ker (Matrix.toLin' (Smat 0 k)))
  rw [Module.finrank_fin_fun] at this; omega

open Classical in
lemma pair (n k : ℕ) (hk : Odd k) :
    ((if Sym1 n k then 1 else 0) + (if Sym1 (n + (k * k + k)) k then 1 else 0) : ℕ) =
      (if 0 < N0 n k ∧ 0 < N0 (n + (k * k + k)) k then 1 else 0) := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : ¬ Sym1 0 k := fun h => by have := h.1; rw [N0_zero_n] at this; omega
    have h2 : ¬ Sym1 (0 + (k * k + k)) k := fun h => by
      have := h.1; rw [zero_add, N0_K k hk] at this; omega
    rw [if_neg h1, if_neg h2, if_neg (by rw [N0_zero_n]; omega)]
  set n2 := n + (k * k + k) with hn2def
  have hn2 : 1 ≤ n2 := by omega
  have hr : rr n2 k = rr n k := rr_shift n k
  have hs : ss n2 k = ss n k := ss_shift n k
  have hq : qq n2 k = qq n k + k := qq_shift n k
  have hom12 : ∀ y, om1 (qq n2 k) (ss n k) y = - om1 (qq n k) (ss n k) y := by
    intro y; rw [hq, om1_shift _ _ _ _ hk]
  have hom21 : ∀ y, om1 (qq n k) (ss n2 k) y = - om1 (qq n2 k) (ss n2 k) y := by
    intro y; rw [hs, hq, om1_shift _ _ _ _ hk]; ring
  have hr1 : rr n k < k := rr_lt hk1
  have hs1 : ss n k ≤ k := ss_le
  by_cases hA : ∃ j0 ∈ Pset (rr n k) (ss n k) k,
      ∏ i ∈ range (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j0),
        om1 (qq n k) (ss n k) ((Tg (rr n k) (ss n k) k)^[i + 1] j0) = 1
  · obtain ⟨j0, h0, hμ⟩ := hA
    obtain ⟨hS1, hpos, hle, hiff⟩ := core n n2 k hn hn2 hk hr hs hom12 h0 hμ
    rw [if_neg hS1]
    by_cases h2 : N0 n2 k = 1
    · rw [if_pos (hiff.mpr h2), if_pos ⟨hpos, by omega⟩]
    · rw [if_neg (fun h => h2 (hiff.mp h)), if_neg (fun h => h2 (by omega))]
  by_cases hA' : ∃ j0 ∈ Pset (rr n2 k) (ss n2 k) k,
      ∏ i ∈ range (Function.minimalPeriod (Tg (rr n2 k) (ss n2 k) k) j0),
        om1 (qq n2 k) (ss n2 k) ((Tg (rr n2 k) (ss n2 k) k)^[i + 1] j0) = 1
  · obtain ⟨j0, h0, hμ⟩ := hA'
    obtain ⟨hS1, hpos, hle, hiff⟩ := core n2 n k hn2 hn hk hr.symm hs.symm hom21 h0 hμ
    rw [if_neg hS1]
    by_cases h2 : N0 n k = 1
    · rw [if_pos (hiff.mpr h2), if_pos ⟨by omega, hpos⟩]
    · rw [if_neg (fun h => h2 (hiff.mp h)), if_neg (fun h => h2 (by omega))]
  push Not at hA hA'
  have hPodd : ¬ Odd (Pset (rr n k) (ss n k) k).card := by
    intro hodd
    have hPne : (Pset (rr n k) (ss n k) k).Nonempty := by
      rw [← Finset.card_pos]; obtain ⟨c, hc⟩ := hodd; omega
    obtain ⟨j0, h0⟩ := hPne
    have hcard := card_P_eq hr1 hs1 h0
    rw [hcard] at hodd
    have hper := (Nat.odd_mul.mp hodd).1
    have hm : ∏ i ∈ range (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j0),
        om1 (qq n k) (ss n k) ((Tg (rr n k) (ss n k) k)^[i + 1] j0) = -1 :=
      (slope_pm hr1 hs1 (qq n k) (mem_Pset_lt hr1 hs1 h0)).resolve_left (hA j0 h0)
    have h' := hA' j0 (by rw [hr, hs]; exact h0)
    rw [hr, hs, Finset.prod_congr rfl (fun i _ => hom12 _), prod_neg_range, hm,
      hper.neg_one_pow] at h'
    norm_num at h'
  have hz1 : N0 n k = 0 := N0_zero n k hn hk hA hPodd
  have hz2 : N0 n2 k = 0 := N0_zero n2 k hn2 hk hA' (by rw [hr, hs]; exact hPodd)
  rw [if_neg (fun h => by have := h.1; omega), if_neg (fun h => by have := h.1; omega),
    if_neg (by omega)]

open Classical in
/-- **Conjecture 6.2** (Evans–Greene–Van Veen, ELA 2021), for odd k: the number W′₁(k) of
n ∈ [0, 2k²+2k) for which N₀(n,k) = 1 and the null space of S(n,k) is spanned by a symmetric
vector equals the number of n ∈ [0, k²+k) for which S(n,k) and S(n+k²+k,k) are both singular. -/
theorem conjecture_6_2 (k : ℕ) (hk : Odd k) :
    ((range (2 * (k * k + k))).filter (fun n => N0 n k = 1 ∧
        ∃ v : Fin n → ℚ, v ≠ 0 ∧ (∀ i : Fin n, v (Fin.rev i) = v i) ∧ Smat n k *ᵥ v = 0)).card =
      ((range (k * k + k)).filter (fun n => 0 < N0 n k ∧ 0 < N0 (n + (k * k + k)) k)).card := by
  rw [card_filter, card_filter, two_mul, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl (fun n _ => ?_)
  rw [add_comm (k * k + k) n]; convert pair n k hk using 3 <;> exact Iff.rfl

end SymT



/-! # Extension: the pairing count behind Conjecture 6.6 -/

namespace SymT
open SymC

lemma P_GCycle (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) {j0 : ℕ}
    (h0 : j0 ∈ Pset (rr n k) (ss n k) k) :
    GCycle n k (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j0) := by
  have hr : rr n k < k := rr_lt hk
  have hs : ss n k ≤ k := ss_le
  set T := Tg (rr n k) (ss n k) k
  set L := Function.minimalPeriod T j0 with hL
  have hj0 : j0 ≤ k := ((mem_Pset_iff hr hs).mp h0).1
  have hL0 : 0 < L := per_pos hr hs hj0
  have hLp : T^[L] j0 = j0 := Function.iterate_minimalPeriod
  let g : ℕ → ℕ := fun a => if a = 0 then 0 else L - a
  let c : ℕ → ℕ := fun i => T^[g (i % L)] j0
  refine ⟨hL0, c, fun i => by simp only [c, Nat.add_mod_right], fun i => ?_, fun a b ha hb hab => ?_⟩
  · rw [GEdge_iff n k _ _ hn hk]
    refine ⟨mem_Pset_lt hr hs h0 _, ?_⟩
    have hmod : (i + 1) % L = (i % L + 1) % L := by
      rw [Nat.add_mod i 1 L, Nat.add_mod (i % L) 1 L, Nat.mod_mod]
    show T^[g (i % L)] j0 = T (T^[g ((i + 1) % L)] j0)
    rw [hmod]
    have ha : i % L < L := Nat.mod_lt _ hL0
    generalize i % L = a at ha ⊢
    rcases Nat.lt_or_ge (a + 1) L with h | h
    · rw [Nat.mod_eq_of_lt h]
      have hg1 : g (a + 1) = L - (a + 1) := by simp only [g]; rw [if_neg (by omega)]
      have e : T (T^[L - (a + 1)] j0) = T^[L - a] j0 := by
        rw [← Function.iterate_succ_apply' T]; congr 1; omega
      rw [hg1, e]
      by_cases h0' : a = 0
      · have : g a = 0 := by simp only [g]; rw [if_pos h0']
        rw [this, h0', Nat.sub_zero, hLp]; rfl
      · have : g a = L - a := by simp only [g]; rw [if_neg h0']
        rw [this]
    · have e1 : a + 1 = L := by omega
      rw [e1, Nat.mod_self]
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0, Function.iterate_zero, id]
      by_cases h0' : a = 0
      · have : g a = 0 := by simp only [g]; rw [if_pos h0']
        rw [this]
        have hL1 : L = 1 := by omega
        have h1 : T^[1] j0 = j0 := by rw [← hL1]; exact hLp
        rw [Function.iterate_one] at h1; rw [h1]; rfl
      · have : g a = 1 := by simp only [g]; rw [if_neg h0']; omega
        rw [this, Function.iterate_one]
  · simp only [c] at hab
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
    have hga : g a < L := by simp only [g]; split_ifs <;> omega
    have hgb : g b < L := by simp only [g]; split_ifs <;> omega
    have := Function.iterate_injOn_Iio_minimalPeriod (f := T) (x := j0)
      (show g a ∈ Set.Iio L from hga) (show g b ∈ Set.Iio L from hgb) hab
    simp only [g] at this; split_ifs at this <;> omega

lemma OC_iff (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (∃ L, Odd L ∧ GCycle n k L) ↔
      ∃ j0 ∈ Pset (rr n k) (ss n k) k, Odd (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j0) := by
  constructor
  · rintro ⟨L, hLo, hL⟩
    obtain ⟨j0, h0, hp⟩ := GCycle_P n k L hn hk hL
    exact ⟨j0, h0, hp ▸ hLo⟩
  · rintro ⟨j0, h0, ho⟩
    exact ⟨_, ho, P_GCycle n k hn hk h0⟩

lemma NN_zero_n (k : ℕ) : NN 0 k = 0 := by
  unfold NN
  have := Submodule.finrank_le (LinearMap.ker (Matrix.toLin' (Amat 0 k)))
  rw [Module.finrank_fin_fun] at this; omega

/-- in case B the null space contains no nonzero skew-symmetric vector -/
lemma caseB_noskew (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k)
    (hA : ∀ j ∈ Pset (rr n k) (ss n k) k,
      ∏ i ∈ range (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j),
        om1 (qq n k) (ss n k) ((Tg (rr n k) (ss n k) k)^[i + 1] j) ≠ 1)
    (v : Fin n → ℚ) (hvs : IsSkewVec v) (hvk : Smat n k *ᵥ v = 0) : v = 0 := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have heS : (sig k).eval (-(1 : ℚ)) ≠ 0 := by
    obtain ⟨t, ht⟩ := hk; rw [ht, sig_eval_neg_one]; norm_num
  have hvk' : Mat 1 n k *ᵥ v = 0 := by rw [← Smat_eq]; exact hvk
  have hPsi := Psi_mem 1 (by norm_num) n k hn hk1 heS v hvk'
  have hl0 : (Psi 1 n k v).2 = 0 := by rw [Psi_l n k hn hk v hvk', skew_sum v hvs, mul_zero]
  exact Psi_inj 1 (by norm_num) n k hn hk1 heS v hvk' (caseB_inj n k hn hk hA _ hPsi hl0)

/-- in case A with one cycle the null space contains a nonzero skew-symmetric vector -/
lemma caseA_skew (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) {j0 : ℕ}
    (h0 : j0 ∈ Pset (rr n k) (ss n k) k)
    (hμ : ∏ i ∈ range (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j0),
      om1 (qq n k) (ss n k) ((Tg (rr n k) (ss n k) k)^[i + 1] j0) = 1)
    (hR : (Rset (rr n k) (ss n k) k).card = 1) (h1 : N0 n k = 1) :
    ∃ v : Fin n → ℚ, v ≠ 0 ∧ IsSkewVec v ∧ Smat n k *ᵥ v = 0 := by
  have hpos : 0 < Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (Smat n k))) := by
    unfold N0 at h1; omega
  obtain ⟨⟨w, hw⟩, hw0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  rw [LinearMap.mem_ker, toLin'_apply] at hw
  have hw0' : w ≠ 0 := fun h => hw0 (Subtype.ext h)
  set u : Fin n → ℚ := fun i => w i - w (Fin.rev i) with hu
  have huk : Smat n k *ᵥ u = 0 := by
    have : u = w - (fun i => w (Fin.rev i)) := rfl
    rw [this, mulVec_sub, Smat_rev, hw]; funext i; simp
  by_cases hu0 : u = 0
  · exfalso
    have hsym : IsSymVec w := by
      intro i; have := congrFun hu0 i; simp only [hu, Pi.zero_apply] at this; linarith
    exact hw0' (caseA_nosym n k hn hk h0 hμ hR w hsym hw)
  · refine ⟨u, hu0, fun i => ?_, huk⟩
    simp only [hu, Fin.rev_rev]; ring

lemma NN_R (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) : NN n k = (Rset (rr n k) (ss n k) k).card := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  rw [NN_Sol n k hn hk, skew_count n k hk1]

lemma NN_shift (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) : NN (n + (k * k + k)) k = NN n k := by
  rw [NN_R n k hn hk, NN_R _ k (by omega) hk, rr_shift, ss_shift]

/-- the three cases for a pair n, n + k² + k -/
theorem classify (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) :
    let n2 := n + (k * k + k)
    (N0 n k = NN n k ∧ N0 n2 k ≤ 1 ∧ (∃ L, Odd L ∧ GCycle n k L) ∧
        (N0 n k = 1 → ∃ v : Fin n → ℚ, v ≠ 0 ∧ IsSkewVec v ∧ Smat n k *ᵥ v = 0) ∧
        (∀ v : Fin n2 → ℚ, IsSkewVec v → Smat n2 k *ᵥ v = 0 → v = 0)) ∨
    (N0 n2 k = NN n k ∧ N0 n k ≤ 1 ∧ (∃ L, Odd L ∧ GCycle n k L) ∧
        (N0 n2 k = 1 → ∃ v : Fin n2 → ℚ, v ≠ 0 ∧ IsSkewVec v ∧ Smat n2 k *ᵥ v = 0) ∧
        (∀ v : Fin n → ℚ, IsSkewVec v → Smat n k *ᵥ v = 0 → v = 0)) ∨
    (N0 n k = 0 ∧ N0 n2 k = 0 ∧ ¬ ∃ L, Odd L ∧ GCycle n k L) := by
  intro n2
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have hn2 : 1 ≤ n2 := by omega
  have hr : rr n2 k = rr n k := rr_shift n k
  have hs : ss n2 k = ss n k := ss_shift n k
  have hq : qq n2 k = qq n k + k := qq_shift n k
  have hom12 : ∀ y, om1 (qq n2 k) (ss n k) y = - om1 (qq n k) (ss n k) y := by
    intro y; rw [hq, om1_shift _ _ _ _ hk]
  have hom21 : ∀ y, om1 (qq n k) (ss n2 k) y = - om1 (qq n2 k) (ss n2 k) y := by
    intro y; rw [hs, hq, om1_shift _ _ _ _ hk]; ring
  have hr1 : rr n k < k := rr_lt hk1
  have hs1 : ss n k ≤ k := ss_le
  have hOC := OC_iff n k hn hk1
  by_cases hA : ∃ j0 ∈ Pset (rr n k) (ss n k) k,
      ∏ i ∈ range (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j0),
        om1 (qq n k) (ss n k) ((Tg (rr n k) (ss n k) k)^[i + 1] j0) = 1
  · obtain ⟨j0, h0, hμ⟩ := hA
    left
    have hj0 : j0 < k := by have := mem_Pset_lt hr1 hs1 h0 0; simpa using this
    have hodd : ¬ Even (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j0) := by
      intro he; rw [slope_even hr1 hs1 (qq n k) hk hj0 (mem_Pset_lt hr1 hs1 h0) he] at hμ
      norm_num at hμ
    have hB2 : ∀ j ∈ Pset (rr n2 k) (ss n2 k) k,
        ∏ i ∈ range (Function.minimalPeriod (Tg (rr n2 k) (ss n2 k) k) j),
          om1 (qq n2 k) (ss n2 k) ((Tg (rr n2 k) (ss n2 k) k)^[i + 1] j) ≠ 1 := by
      rw [hr, hs]
      intro j hj
      have hjk : j < k := by have := mem_Pset_lt hr1 hs1 hj 0; simpa using this
      rw [Finset.prod_congr rfl (fun i _ => hom12 _), prod_neg_range,
        slope_same hr1 hs1 (qq n k) hj h0, hμ,
        (same_period hr1 hs1 hjk hj0 (mem_Pset_lt hr1 hs1 hj) (mem_Pset_lt hr1 hs1 h0)).1]
      rw [Nat.not_even_iff_odd] at hodd; rw [hodd.neg_one_pow]; norm_num
    have heq : N0 n k = NN n k := by
      rw [N0_Sol n k hn hk, NN_Sol n k hn hk]; exact caseA n k hn hk h0 hμ
    refine ⟨heq, by rw [N0_Sol n2 k hn2 hk]; exact caseB_le n2 k hn2 hk hB2,
      hOC.mpr ⟨j0, h0, Nat.not_even_iff_odd.mp hodd⟩, fun h1 => ?_,
      fun v hv hvk => caseB_noskew n2 k hn2 hk hB2 v hv hvk⟩
    exact caseA_skew n k hn hk h0 hμ (by rw [← NN_R n k hn hk, ← heq, h1]) h1
  by_cases hA' : ∃ j0 ∈ Pset (rr n2 k) (ss n2 k) k,
      ∏ i ∈ range (Function.minimalPeriod (Tg (rr n2 k) (ss n2 k) k) j0),
        om1 (qq n2 k) (ss n2 k) ((Tg (rr n2 k) (ss n2 k) k)^[i + 1] j0) = 1
  · obtain ⟨j0, h0, hμ⟩ := hA'
    right; left
    have hr2 : rr n2 k < k := rr_lt hk1
    have hs2 : ss n2 k ≤ k := ss_le
    have hj0 : j0 < k := by have := mem_Pset_lt hr2 hs2 h0 0; simpa using this
    have hodd : ¬ Even (Function.minimalPeriod (Tg (rr n2 k) (ss n2 k) k) j0) := by
      intro he; rw [slope_even hr2 hs2 (qq n2 k) hk hj0 (mem_Pset_lt hr2 hs2 h0) he] at hμ
      norm_num at hμ
    have hB1 : ∀ j ∈ Pset (rr n k) (ss n k) k,
        ∏ i ∈ range (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j),
          om1 (qq n k) (ss n k) ((Tg (rr n k) (ss n k) k)^[i + 1] j) ≠ 1 := by
      push Not at hA; exact hA
    have heq : N0 n2 k = NN n2 k := by
      rw [N0_Sol n2 k hn2 hk, NN_Sol n2 k hn2 hk]; exact caseA n2 k hn2 hk h0 hμ
    refine ⟨heq.trans (NN_shift n k hn hk), by rw [N0_Sol n k hn hk]; exact caseB_le n k hn hk hB1,
      hOC.mpr ⟨j0, by rw [← hr, ← hs]; exact h0, by
        rw [← hr, ← hs]; exact Nat.not_even_iff_odd.mp hodd⟩, fun h1 => ?_,
      fun v hv hvk => caseB_noskew n k hn hk hB1 v hv hvk⟩
    exact caseA_skew n2 k hn2 hk h0 hμ (by rw [← NN_R n2 k hn2 hk, ← heq, h1]) h1
  right; right
  push Not at hA hA'
  have hnoodd : ¬ ∃ j0 ∈ Pset (rr n k) (ss n k) k,
      Odd (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j0) := by
    rintro ⟨j0, h0, hper⟩
    have hm : ∏ i ∈ range (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j0),
        om1 (qq n k) (ss n k) ((Tg (rr n k) (ss n k) k)^[i + 1] j0) = -1 :=
      (slope_pm hr1 hs1 (qq n k) (mem_Pset_lt hr1 hs1 h0)).resolve_left (hA j0 h0)
    have h' := hA' j0 (by rw [hr, hs]; exact h0)
    rw [hr, hs, Finset.prod_congr rfl (fun i _ => hom12 _), prod_neg_range, hm,
      hper.neg_one_pow] at h'
    norm_num at h'
  have hPodd : ¬ Odd (Pset (rr n k) (ss n k) k).card := by
    intro hodd
    have hPne : (Pset (rr n k) (ss n k) k).Nonempty := by
      rw [← Finset.card_pos]; obtain ⟨c, hc⟩ := hodd; omega
    obtain ⟨j0, h0⟩ := hPne
    rw [card_P_eq hr1 hs1 h0] at hodd
    exact hnoodd ⟨j0, h0, (Nat.odd_mul.mp hodd).1⟩
  exact ⟨N0_zero n k hn hk hA hPodd, N0_zero n2 k hn2 hk hA' (by rw [hr, hs]; exact hPodd),
    fun h => hnoodd (hOC.mp h)⟩

end SymT

namespace SymT
open SymC

open Classical in
lemma pair_z (n k z : ℕ) (hk : Odd k) (hz : 2 ≤ z) :
    ((if N0 n k = z then 1 else 0) + (if N0 (n + (k * k + k)) k = z then 1 else 0) : ℕ) =
      (if NN n k = z ∧ ∃ L, Odd L ∧ GCycle n k L then 1 else 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz0 : (0 : ℕ) ≠ z := by omega
    simp only [zero_add, N0_zero_n, N0_K k hk, NN_zero_n, hz0, false_and, if_false]
  rcases classify n k hn hk with ⟨h1, h2, h3, _, _⟩ | ⟨h1, h2, h3, _, _⟩ | ⟨h1, h2, h3⟩
  · rw [if_neg (show N0 (n + (k * k + k)) k ≠ z by omega), h1]
    by_cases h : NN n k = z
    · rw [if_pos h, if_pos ⟨h, h3⟩]
    · rw [if_neg h, if_neg (fun h' => h h'.1)]
  · rw [if_neg (show N0 n k ≠ z by omega), h1]
    by_cases h : NN n k = z
    · rw [if_pos h, if_pos ⟨h, h3⟩]
    · rw [if_neg h, if_neg (fun h' => h h'.1)]
  · rw [h1, h2, if_neg (by omega), if_neg (fun h' => h3 h'.2)]

open Classical in
lemma pair_1 (n k : ℕ) (hk : Odd k) :
    ((if (N0 n k = 1 ∧ ∃ v : Fin n → ℚ, v ≠ 0 ∧ IsSkewVec v ∧ Smat n k *ᵥ v = 0) then 1 else 0) +
      (if (N0 (n + (k * k + k)) k = 1 ∧ ∃ v : Fin (n + (k * k + k)) → ℚ, v ≠ 0 ∧ IsSkewVec v ∧
        Smat (n + (k * k + k)) k *ᵥ v = 0) then 1 else 0) : ℕ) =
      (if NN n k = 1 ∧ ∃ L, Odd L ∧ GCycle n k L then 1 else 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [if_neg (fun h => by have := h.1; rw [N0_zero_n] at this; omega),
      if_neg (fun h => by have := h.1; rw [zero_add, N0_K k hk] at this; omega),
      if_neg (fun h => by have := h.1; rw [NN_zero_n] at this; omega)]
  rcases classify n k hn hk with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
  · have hA : ¬ (N0 (n + (k * k + k)) k = 1 ∧ ∃ v : Fin (n + (k * k + k)) → ℚ, v ≠ 0 ∧
        IsSkewVec v ∧ Smat (n + (k * k + k)) k *ᵥ v = 0) := fun h => by
      obtain ⟨v, hv0, hvs, hvk⟩ := h.2; exact hv0 (h5 v hvs hvk)
    rw [if_neg hA]
    by_cases h : NN n k = 1
    · rw [if_pos ⟨by omega, h4 (by omega)⟩, if_pos ⟨h, h3⟩]
    · rw [if_neg (fun h' => h (by have := h'.1; omega)), if_neg (fun h' => h h'.1)]
  · rw [if_neg (fun h => by obtain ⟨v, hv0, hvs, hvk⟩ := h.2; exact hv0 (h5 v hvs hvk))]
    by_cases h : NN n k = 1
    · rw [if_pos ⟨by omega, h4 (by omega)⟩, if_pos ⟨h, h3⟩]
    · rw [if_neg (fun h' => h (by have := h'.1; omega)), if_neg (fun h' => h h'.1)]
  · rw [if_neg (fun h => by have := h.1; omega), if_neg (fun h => by have := h.1; omega),
      if_neg (fun h' => h3 h'.2)]

open Classical in
/-- **Conjecture 6.6, reduction (z ≥ 2).** For odd k, W_z(k) equals the number of n ∈ [0, k²+k)
with N(n,k) = z whose graph G(n,k) has a cycle of odd length. -/
theorem W_reduction (k z : ℕ) (hk : Odd k) (hz : 2 ≤ z) :
    ((range (2 * (k * k + k))).filter (fun n => N0 n k = z)).card =
      ((range (k * k + k)).filter (fun n => NN n k = z ∧ ∃ L, Odd L ∧ GCycle n k L)).card := by
  rw [card_filter, card_filter, two_mul, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl (fun n _ => ?_)
  rw [add_comm (k * k + k) n]; exact pair_z n k z hk hz

open Classical in
/-- **Conjecture 6.6, reduction (z = 1, skew part).** For odd k, W″₁(k) equals the number of
n ∈ [0, k²+k) with N(n,k) = 1 whose graph G(n,k) has a cycle of odd length. -/
theorem W1skew_reduction (k : ℕ) (hk : Odd k) :
    ((range (2 * (k * k + k))).filter (fun n => N0 n k = 1 ∧
        ∃ v : Fin n → ℚ, v ≠ 0 ∧ (∀ i : Fin n, v (Fin.rev i) = - v i) ∧ Smat n k *ᵥ v = 0)).card =
      ((range (k * k + k)).filter (fun n => NN n k = 1 ∧ ∃ L, Odd L ∧ GCycle n k L)).card := by
  rw [card_filter, card_filter, two_mul, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl (fun n _ => ?_)
  rw [add_comm (k * k + k) n]; convert pair_1 n k hk using 3 <;> exact Iff.rfl

end SymT


/-! # Extension: Lemma C (from n to n + 1, cycles move right by one, unchanged) -/

namespace SymT
open SymC

lemma rr_succ (n k : ℕ) : rr (n + 1) k = (rr n k + 1) % k := by
  unfold rr; rw [show n + 1 + k = (n + k) + 1 by ring, Nat.add_mod (n + k) 1 k,
    Nat.add_mod (((n + k) % k)) 1 k, Nat.mod_mod]

lemma ss_succ (n k : ℕ) : ss (n + 1) k = (ss n k + 1) % (k + 1) := by
  unfold ss; rw [show n + 1 + k = (n + k) + 1 by ring, Nat.add_mod (n + k) 1 (k + 1),
    Nat.add_mod (((n + k) % (k + 1))) 1 (k + 1), Nat.mod_mod]

lemma qq_succ (n k : ℕ) : qq (n + 1) k = qq n k + (if ss n k = k then 1 else 0) := by
  have hm := m_eq_s n k
  have hs : ss n k ≤ k := ss_le
  show (n + 1 + k) / (k + 1) = _
  rw [show n + 1 + k = (ss n k + 1) + qq n k * (k + 1) by rw [show n + 1 + k = (n + k) + 1 by ring, hm]; ring,
    Nat.add_mul_div_right _ _ (by omega)]
  split_ifs with h
  · rw [h, Nat.div_self (by omega)]; ring
  · rw [Nat.div_eq_of_lt (by omega)]; ring

lemma Tg_shift {r s k j : ℕ} (hr : r < k) (hs : s ≤ k) (hj : j + 1 < k) (hT : Tg r s k j + 1 < k) :
    Tg ((r + 1) % k) ((s + 1) % (k + 1)) k (j + 1) = Tg r s k j + 1 := by
  rcases Nat.lt_or_ge (r + 1) k with h1 | h1 <;> rcases Nat.lt_or_ge s k with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
    unfold Tg SymC.sinv SymC.rho' at *; split_ifs at * <;> omega
  · rw [Nat.mod_eq_of_lt h1, show s + 1 = k + 1 by omega, Nat.mod_self]
    unfold Tg SymC.sinv SymC.rho' at *; split_ifs at * <;> omega
  · rw [show r + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]
    unfold Tg SymC.sinv SymC.rho' at *; split_ifs at * <;> omega
  · rw [show r + 1 = k by omega, Nat.mod_self, show s + 1 = k + 1 by omega, Nat.mod_self]
    unfold Tg SymC.sinv SymC.rho' at *; split_ifs at * <;> omega

lemma om1_succ (n k x : ℕ) (hx : x + 1 < k) :
    om1 (qq (n + 1) k) (ss (n + 1) k) (x + 1) = om1 (qq n k) (ss n k) x := by
  have hs : ss n k ≤ k := ss_le
  rw [qq_succ, ss_succ]
  unfold om1
  rcases Nat.lt_or_ge (ss n k) k with h | h
  · rw [if_neg (by omega), Nat.mod_eq_of_lt (by omega), add_zero]
    congr 1; split_ifs <;> first | rfl | omega
  · rw [if_pos (by omega), show ss n k + 1 = k + 1 by omega, Nat.mod_self, pow_succ]
    rw [if_pos (by omega), if_neg (by omega)]; ring

/-- **Lemma C.** A cycle of T_n that avoids k − 1 moves to the cycle of T_{n+1} through j + 1,
with the same length and the same slope product. -/
theorem lemmaC (n k : ℕ) (hk : 1 ≤ k) {j : ℕ} (hj : j ∈ Pset (rr n k) (ss n k) k)
    (hav : ∀ i, (Tg (rr n k) (ss n k) k)^[i] j ≠ k - 1) :
    j + 1 ∈ Pset (rr (n + 1) k) (ss (n + 1) k) k ∧
    Function.minimalPeriod (Tg (rr (n + 1) k) (ss (n + 1) k) k) (j + 1) =
      Function.minimalPeriod (Tg (rr n k) (ss n k) k) j ∧
    ∏ i ∈ range (Function.minimalPeriod (Tg (rr (n + 1) k) (ss (n + 1) k) k) (j + 1)),
        om1 (qq (n + 1) k) (ss (n + 1) k) ((Tg (rr (n + 1) k) (ss (n + 1) k) k)^[i + 1] (j + 1)) =
      ∏ i ∈ range (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j),
        om1 (qq n k) (ss n k) ((Tg (rr n k) (ss n k) k)^[i + 1] j) := by
  have hr : rr n k < k := rr_lt hk
  have hs : ss n k ≤ k := ss_le
  set T := Tg (rr n k) (ss n k) k
  set T' := Tg (rr (n + 1) k) (ss (n + 1) k) k
  have hlt : ∀ i, T^[i] j + 1 < k := by
    intro i
    have h1 : (Tg (rr n k) (ss n k) k)^[i] j < k := mem_Pset_lt hr hs hj i
    have h2 : (Tg (rr n k) (ss n k) k)^[i] j ≠ k - 1 := hav i
    show (Tg (rr n k) (ss n k) k)^[i] j + 1 < k
    omega
  have hit : ∀ i, T'^[i] (j + 1) = T^[i] j + 1 := by
    intro i; induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [T', rr_succ, ss_succ]
      apply Tg_shift hr hs (hlt i)
      rw [← Function.iterate_succ_apply' (Tg (rr n k) (ss n k) k)]; exact hlt (i + 1)
  have hP : j + 1 ∈ Pset (rr (n + 1) k) (ss (n + 1) k) k := by
    rw [mem_Pset_iff (rr_lt hk) ss_le]
    refine ⟨by have := hlt 0; simp at this; omega, fun i => ?_⟩
    rw [hit]; have := hlt i; omega
  have hper : Function.minimalPeriod T' (j + 1) = Function.minimalPeriod T j := by
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro m
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, hit]
    omega
  refine ⟨hP, hper, ?_⟩
  rw [hper]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [hit]; exact om1_succ n k _ (hlt (i + 1))

/-- Along a run the cycle length and the slope product do not change: if some cycle of T_n avoids
k − 1, then T_{n+1} has a cycle with the same length and slope product, and so all its cycles do. -/
theorem run_const (n k : ℕ) (hk : 1 ≤ k) {j : ℕ} (hj : j ∈ Pset (rr n k) (ss n k) k)
    (hav : ∀ i, (Tg (rr n k) (ss n k) k)^[i] j ≠ k - 1) {j' : ℕ}
    (hj' : j' ∈ Pset (rr (n + 1) k) (ss (n + 1) k) k) :
    Function.minimalPeriod (Tg (rr (n + 1) k) (ss (n + 1) k) k) j' =
      Function.minimalPeriod (Tg (rr n k) (ss n k) k) j ∧
    ∏ i ∈ range (Function.minimalPeriod (Tg (rr (n + 1) k) (ss (n + 1) k) k) j'),
        om1 (qq (n + 1) k) (ss (n + 1) k) ((Tg (rr (n + 1) k) (ss (n + 1) k) k)^[i + 1] j') =
      ∏ i ∈ range (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j),
        om1 (qq n k) (ss n k) ((Tg (rr n k) (ss n k) k)^[i + 1] j) := by
  obtain ⟨hP, hper, hμ⟩ := lemmaC n k hk hj hav
  have hr' : rr (n + 1) k < k := rr_lt hk
  have hs' : ss (n + 1) k ≤ k := ss_le
  have hj'k : j' < k := by have := mem_Pset_lt hr' hs' hj' 0; simpa using this
  have hPk : j + 1 < k := by have := mem_Pset_lt hr' hs' hP 0; simpa using this
  refine ⟨?_, ?_⟩
  · rw [← hper]
    exact (same_period hr' hs' hj'k hPk (mem_Pset_lt hr' hs' hj') (mem_Pset_lt hr' hs' hP)).1
  · rw [slope_same hr' hs' (qq (n + 1) k) hj' hP, hμ]

end SymT

/-! # Extension: from n to n + 1 the number of cycles changes by exactly one -/

namespace SymC

/-- the cyclic shift j ↦ j + 1 on {0, …, k} -/
def sg (k x : ℕ) : ℕ := if x < k then x + 1 else 0
/-- the transposition of k − 1 and k -/
def tsw (k x : ℕ) : ℕ := if x = k - 1 then k else if x = k then k - 1 else x

section dN
variable {r s k : ℕ} (hr : r < k) (hs : s ≤ k)
include hr hs

lemma conj_mid {j : ℕ} (hj : j + 1 < k) :
    Tg ((r + 1) % k) ((s + 1) % (k + 1)) k (j + 1) = sg k (Tg r s k j) := by
  rcases Nat.lt_or_ge (r + 1) k with h1 | h1 <;> rcases Nat.lt_or_ge s k with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
    unfold Tg sinv rho' sg; split_ifs <;> omega
  · rw [Nat.mod_eq_of_lt h1, show s + 1 = k + 1 by omega, Nat.mod_self]
    unfold Tg sinv rho' sg; split_ifs <;> omega
  · rw [show r + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]
    unfold Tg sinv rho' sg; split_ifs <;> omega
  · rw [show r + 1 = k by omega, Nat.mod_self, show s + 1 = k + 1 by omega, Nat.mod_self]
    unfold Tg sinv rho' sg; split_ifs <;> omega

lemma conj_km1 :
    Tg ((r + 1) % k) ((s + 1) % (k + 1)) k k = sg k (Tg r s k k) := by
  rcases Nat.lt_or_ge (r + 1) k with h1 | h1 <;> rcases Nat.lt_or_ge s k with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
    unfold Tg sinv rho' sg; split_ifs <;> omega
  · rw [Nat.mod_eq_of_lt h1, show s + 1 = k + 1 by omega, Nat.mod_self]
    unfold Tg sinv rho' sg; split_ifs <;> omega
  · rw [show r + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]
    unfold Tg sinv rho' sg; split_ifs <;> omega
  · rw [show r + 1 = k by omega, Nat.mod_self, show s + 1 = k + 1 by omega, Nat.mod_self]
    unfold Tg sinv rho' sg; split_ifs <;> omega

lemma conj_k :
    Tg ((r + 1) % k) ((s + 1) % (k + 1)) k 0 = sg k (Tg r s k (k - 1)) := by
  rcases Nat.lt_or_ge (r + 1) k with h1 | h1 <;> rcases Nat.lt_or_ge s k with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
    unfold Tg sinv rho' sg; split_ifs <;> omega
  · rw [Nat.mod_eq_of_lt h1, show s + 1 = k + 1 by omega, Nat.mod_self]
    unfold Tg sinv rho' sg; split_ifs <;> omega
  · rw [show r + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]
    unfold Tg sinv rho' sg; split_ifs <;> omega
  · rw [show r + 1 = k by omega, Nat.mod_self, show s + 1 = k + 1 by omega, Nat.mod_self]
    unfold Tg sinv rho' sg; split_ifs <;> omega

lemma conj {j : ℕ} (hj : j ≤ k) :
    Tg ((r + 1) % k) ((s + 1) % (k + 1)) k (sg k j) = sg k (Tg r s k (tsw k j)) := by
  rcases Nat.lt_or_ge (j + 1) k with h | h
  · rw [show sg k j = j + 1 by unfold sg; rw [if_pos (by omega)],
      show tsw k j = j by unfold tsw; rw [if_neg (by omega), if_neg (by omega)]]
    exact conj_mid hr hs h
  · rcases Nat.eq_or_lt_of_le hj with h' | h'
    · subst h'
      rw [show sg j j = 0 by unfold sg; rw [if_neg (by omega)],
        show tsw j j = j - 1 by unfold tsw; rw [if_neg (by omega), if_pos rfl]]
      exact conj_k hr hs
    · rw [show sg k j = k by unfold sg; rw [if_pos h']; omega,
        show tsw k j = k by unfold tsw; rw [if_pos (by omega)]]
      exact conj_km1 hr hs


lemma sg_eq_k {x : ℕ} (hx : x ≤ k) : sg k x = k ↔ x = k - 1 := by
  unfold sg; split_ifs <;> constructor <;> intro h' <;> first | exact h'.elim | omega

lemma sg_eq_0 {x : ℕ} (hx : x ≤ k) : sg k x = 0 ↔ x = k := by
  unfold sg; split_ifs <;> constructor <;> intro h' <;> first | exact h'.elim | omega

lemma shift_iter {x : ℕ} (hx : x ≤ k) (i : ℕ)
    (h : ∀ j < i, (Tg r s k)^[j] x ≠ k - 1 ∧ (Tg r s k)^[j] x ≠ k) :
    (Tg ((r + 1) % k) ((s + 1) % (k + 1)) k)^[i] (sg k x) = sg k ((Tg r s k)^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply' (Tg ((r + 1) % k) ((s + 1) % (k + 1)) k),
      ih (fun j hj => h j (by omega)), conj hr hs (iter_le hr hs i hx),
      Function.iterate_succ_apply' (Tg r s k)]
    obtain ⟨h1, h2⟩ := h i (by omega)
    unfold tsw; rw [if_neg h1, if_neg h2]

lemma gk_eq : Tg ((r + 1) % k) ((s + 1) % (k + 1)) k k = sg k (Tg r s k k) := conj_km1 hr hs

lemma g0_eq : Tg ((r + 1) % k) ((s + 1) % (k + 1)) k 0 = sg k (Tg r s k (k - 1)) := conj_k hr hs

omit hr hs in
lemma per_eq (G : ℕ → ℕ) (x p : ℕ) (hp : 0 < p) (h : G^[p] x = x)
    (hmin : ∀ i, 0 < i → i < p → G^[i] x ≠ x) : Function.minimalPeriod G x = p := by
  have h1 := Function.IsPeriodicPt.minimalPeriod_le hp h
  have h2 : 0 < Function.minimalPeriod G x :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨p, hp, h⟩
  by_contra hne
  exact hmin _ h2 (by omega) (Function.iterate_minimalPeriod)

lemma not_per {x i : ℕ} (h0 : 0 < i) (h1 : i < Function.minimalPeriod (Tg r s k) x) :
    (Tg r s k)^[i] x ≠ x :=
  fun h => Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) h1 h

lemma path_avoid (hP : k - 1 ∈ Pset r s k) (i : ℕ) : (Tg r s k)^[i] k ≠ k - 1 := by
  intro hi
  have hp : 0 < Function.minimalPeriod (Tg r s k) k := per_pos hr hs le_rfl
  have hm : (Tg r s k)^[i % Function.minimalPeriod (Tg r s k) k] k = k - 1 := by
    rw [Function.iterate_mod_minimalPeriod_eq]; exact hi
  have hlt := Nat.mod_lt i hp
  apply ((mem_Pset_iff hr hs).mp hP).2 (Function.minimalPeriod (Tg r s k) k - i % Function.minimalPeriod (Tg r s k) k)
  rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
  exact Function.iterate_minimalPeriod

/-- **Death.** If k − 1 lies on a cycle, that cycle merges with the path. -/
theorem per_death (hP : k - 1 ∈ Pset r s k) :
    Function.minimalPeriod (Tg ((r + 1) % k) ((s + 1) % (k + 1)) k) k =
      Function.minimalPeriod (Tg r s k) k + Function.minimalPeriod (Tg r s k) (k - 1) := by
  have hk1 : k - 1 ≤ k := Nat.sub_le k 1
  have Pm := ((mem_Pset_iff hr hs).mp hP).2
  have Pa := path_avoid hr hs hP
  have hp : 0 < Function.minimalPeriod (Tg r s k) k := per_pos hr hs le_rfl
  have hq : 0 < Function.minimalPeriod (Tg r s k) (k - 1) := per_pos hr hs hk1
  have hfp : (Tg r s k)^[Function.minimalPeriod (Tg r s k) k] k = k := Function.iterate_minimalPeriod
  have hfq : (Tg r s k)^[Function.minimalPeriod (Tg r s k) (k - 1)] (k - 1) = k - 1 :=
    Function.iterate_minimalPeriod
  have A : ∀ i, 1 ≤ i → i ≤ Function.minimalPeriod (Tg r s k) k →
      (Tg ((r + 1) % k) ((s + 1) % (k + 1)) k)^[i] k = sg k ((Tg r s k)^[i] k) := by
    intro i h1 h2
    obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
    rw [Function.iterate_succ_apply, gk_eq hr hs, shift_iter hr hs (Tg_le hr hs le_rfl) t,
      ← Function.iterate_succ_apply]
    intro j hj
    rw [← Function.iterate_succ_apply]
    exact ⟨Pa _, not_per hr hs (by omega) (by omega)⟩
  have hgp : (Tg ((r + 1) % k) ((s + 1) % (k + 1)) k)^[Function.minimalPeriod (Tg r s k) k] k = 0 := by
    rw [A _ hp le_rfl, hfp]; unfold sg; simp
  have B : ∀ j, j + 1 ≤ Function.minimalPeriod (Tg r s k) (k - 1) →
      (Tg ((r + 1) % k) ((s + 1) % (k + 1)) k)^[Function.minimalPeriod (Tg r s k) k + 1 + j] k =
        sg k ((Tg r s k)^[j + 1] (k - 1)) := by
    intro j hj
    rw [show Function.minimalPeriod (Tg r s k) k + 1 + j = j + (Function.minimalPeriod (Tg r s k) k + 1)
      by omega, Function.iterate_add_apply, Function.iterate_succ_apply', hgp, g0_eq hr hs,
      shift_iter hr hs (Tg_le hr hs hk1) j, ← Function.iterate_succ_apply]
    intro t ht
    rw [← Function.iterate_succ_apply]
    exact ⟨not_per hr hs (by omega) (by omega), Pm _⟩
  apply per_eq _ _ _ (by omega)
  · rw [show Function.minimalPeriod (Tg r s k) k + Function.minimalPeriod (Tg r s k) (k - 1) =
      Function.minimalPeriod (Tg r s k) k + 1 + (Function.minimalPeriod (Tg r s k) (k - 1) - 1) by omega,
      B _ (by omega), show Function.minimalPeriod (Tg r s k) (k - 1) - 1 + 1 =
        Function.minimalPeriod (Tg r s k) (k - 1) by omega, hfq]
    exact (sg_eq_k hr hs hk1).mpr rfl
  · intro i h1 h2
    rcases Nat.lt_or_ge (Function.minimalPeriod (Tg r s k) k) i with h | h
    · obtain ⟨j, rfl⟩ : ∃ j, i = Function.minimalPeriod (Tg r s k) k + 1 + j :=
        ⟨i - Function.minimalPeriod (Tg r s k) k - 1, by omega⟩
      rw [B j (by omega)]; intro he
      exact not_per hr hs (by omega) (by omega) ((sg_eq_k hr hs (iter_le hr hs _ hk1)).mp he)
    · rw [A i h1 h]; intro he
      exact Pa i ((sg_eq_k hr hs (iter_le hr hs _ le_rfl)).mp he)


/-- **Birth.** If k − 1 lies on the path, the path splits into the new path and a cycle through 0. -/
theorem per_birth (hk : 1 ≤ k) (hP : k - 1 ∉ Pset r s k) :
    Function.minimalPeriod (Tg ((r + 1) % k) ((s + 1) % (k + 1)) k) k +
      Function.minimalPeriod (Tg ((r + 1) % k) ((s + 1) % (k + 1)) k) 0 =
        Function.minimalPeriod (Tg r s k) k ∧
    0 ∈ Pset ((r + 1) % k) ((s + 1) % (k + 1)) k := by
  classical
  have hk1 : k - 1 ≤ k := Nat.sub_le k 1
  have hr' : (r + 1) % k < k := Nat.mod_lt _ (by omega)
  have hs' : (s + 1) % (k + 1) ≤ k := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  obtain ⟨m, hm⟩ := not_Pset_orbit hr hs hk1 hP
  have ex : ∃ i, (Tg r s k)^[i] k = k - 1 := ⟨m, hm.symm⟩
  have hp : 0 < Function.minimalPeriod (Tg r s k) k := per_pos hr hs le_rfl
  have hfp : (Tg r s k)^[Function.minimalPeriod (Tg r s k) k] k = k := Function.iterate_minimalPeriod
  obtain ⟨i0, hi0, hmin⟩ : ∃ i0, (Tg r s k)^[i0] k = k - 1 ∧ ∀ i < i0, (Tg r s k)^[i] k ≠ k - 1 :=
    ⟨Nat.find ex, Nat.find_spec ex, fun i h => Nat.find_min ex h⟩
  have hi1 : 1 ≤ i0 := by
    rcases Nat.eq_zero_or_pos i0 with h | h
    · subst h; simp at hi0; omega
    · exact h
  have hi2 : i0 < Function.minimalPeriod (Tg r s k) k := by
    have hlt := Nat.mod_lt i0 hp
    have h3 : i0 ≤ i0 % Function.minimalPeriod (Tg r s k) k := not_lt.mp
      (fun h => hmin _ h (by rw [Function.iterate_mod_minimalPeriod_eq]; exact hi0))
    exact lt_of_le_of_lt h3 hlt
  have hpk1 : Function.minimalPeriod (Tg r s k) (k - 1) = Function.minimalPeriod (Tg r s k) k := by
    rw [← hi0]
    exact Function.minimalPeriod_apply_iterate (Function.minimalPeriod_pos_iff_mem_periodicPts.mp hp) i0
  have C : ∀ i, 1 ≤ i → i ≤ i0 →
      (Tg ((r + 1) % k) ((s + 1) % (k + 1)) k)^[i] k = sg k ((Tg r s k)^[i] k) := by
    intro i h1 h2
    obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
    rw [Function.iterate_succ_apply, gk_eq hr hs, shift_iter hr hs (Tg_le hr hs le_rfl) t,
      ← Function.iterate_succ_apply]
    intro j hj
    rw [← Function.iterate_succ_apply]
    exact ⟨hmin _ (by omega), not_per hr hs (by omega) (by omega)⟩
  have hfk1 : ∀ j, (Tg r s k)^[j + 1] (k - 1) = (Tg r s k)^[j + 1 + i0] k := by
    intro j; rw [← hi0, ← Function.iterate_add_apply]
  have D : ∀ j, j + 1 ≤ Function.minimalPeriod (Tg r s k) k - i0 →
      (Tg ((r + 1) % k) ((s + 1) % (k + 1)) k)^[j + 1] 0 = sg k ((Tg r s k)^[j + 1 + i0] k) := by
    intro j hj
    rw [Function.iterate_succ_apply, g0_eq hr hs, shift_iter hr hs (Tg_le hr hs hk1) j,
      ← Function.iterate_succ_apply, hfk1]
    intro t ht
    rw [← Function.iterate_succ_apply]
    refine ⟨not_per hr hs (by omega) (by omega), ?_⟩
    rw [hfk1]; exact not_per hr hs (by omega) (by omega)
  have hper0 : Function.minimalPeriod (Tg ((r + 1) % k) ((s + 1) % (k + 1)) k) 0 =
      Function.minimalPeriod (Tg r s k) k - i0 := by
    apply per_eq _ _ _ (by omega)
    · rw [show Function.minimalPeriod (Tg r s k) k - i0 =
        (Function.minimalPeriod (Tg r s k) k - i0 - 1) + 1 by omega, D _ (by omega),
        show Function.minimalPeriod (Tg r s k) k - i0 - 1 + 1 + i0 =
          Function.minimalPeriod (Tg r s k) k by omega, hfp]
      exact (sg_eq_0 hr hs le_rfl).mpr rfl
    · intro i h1 h2
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [D j (by omega)]; intro he
      exact not_per hr hs (by omega) (by omega) ((sg_eq_0 hr hs (iter_le hr hs _ le_rfl)).mp he)
  refine ⟨?_, ?_⟩
  · rw [hper0]
    have : Function.minimalPeriod (Tg ((r + 1) % k) ((s + 1) % (k + 1)) k) k = i0 := by
      apply per_eq _ _ _ (by omega)
      · rw [C i0 hi1 le_rfl, hi0]; exact (sg_eq_k hr hs hk1).mpr rfl
      · intro i h1 h2
        rw [C i h1 h2.le]; intro he
        exact hmin i h2 ((sg_eq_k hr hs (iter_le hr hs _ le_rfl)).mp he)
    omega
  · rw [mem_Pset_iff hr' hs']
    refine ⟨by omega, fun i => ?_⟩
    rw [← Function.iterate_mod_minimalPeriod_eq, hper0]
    have hlt := Nat.mod_lt i (show 0 < Function.minimalPeriod (Tg r s k) k - i0 by omega)
    rcases Nat.eq_zero_or_pos (i % (Function.minimalPeriod (Tg r s k) k - i0)) with h0 | h0
    · rw [h0]; simp; omega
    · obtain ⟨j, hj⟩ : ∃ j, i % (Function.minimalPeriod (Tg r s k) k - i0) = j + 1 :=
        ⟨i % (Function.minimalPeriod (Tg r s k) k - i0) - 1, by omega⟩
      rw [hj, D j (by omega)]; intro he
      have := (sg_eq_k hr hs (iter_le hr hs _ le_rfl)).mp he
      rw [← hfk1] at this
      exact not_per hr hs (by omega) (by omega) this

end dN
end SymC
/-! # Extension: |ΔN| = 1 -/

namespace SymT
open SymC

/-- **The number of cycles changes by one.** From n to n + 1, N drops by one when k − 1 lies on a
cycle of T_n (death) and rises by one when it lies on the path (birth). -/
theorem dN (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) :
    (k - 1 ∈ Pset (rr n k) (ss n k) k → NN (n + 1) k + 1 = NN n k) ∧
    (k - 1 ∉ Pset (rr n k) (ss n k) k → NN (n + 1) k = NN n k + 1) := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have hr : rr n k < k := rr_lt hk1
  have hs : ss n k ≤ k := ss_le
  have hr' : rr (n + 1) k < k := rr_lt hk1
  have hs' : ss (n + 1) k ≤ k := ss_le
  rw [NN_R n k hn hk, NN_R (n + 1) k (by omega) hk]
  have cP := card_Pset hr hs
  have cP' := card_Pset hr' hs'
  have RP : Rset (rr n k) (ss n k) k ⊆ Pset (rr n k) (ss n k) k := filter_subset _ _
  have RP' : Rset (rr (n + 1) k) (ss (n + 1) k) k ⊆ Pset (rr (n + 1) k) (ss (n + 1) k) k :=
    filter_subset _ _
  refine ⟨fun hP => ?_, fun hP => ?_⟩
  · -- death
    have hd := per_death hr hs hP
    rw [← rr_succ, ← ss_succ] at hd
    have hq : 0 < Function.minimalPeriod (Tg (rr n k) (ss n k) k) (k - 1) :=
      per_pos hr hs (Nat.sub_le k 1)
    have cR := card_P_eq hr hs hP
    rcases (Pset (rr (n + 1) k) (ss (n + 1) k) k).eq_empty_or_nonempty with he | ⟨j', hj'⟩
    · have h0 : (Rset (rr (n + 1) k) (ss (n + 1) k) k).card = 0 := by
        rw [Finset.card_eq_zero]; exact Finset.subset_empty.mp (he ▸ RP')
      rw [he, Finset.card_empty] at cP'
      have : (Rset (rr n k) (ss n k) k).card = 1 := by
        have h1 : Function.minimalPeriod (Tg (rr n k) (ss n k) k) (k - 1) *
            (Rset (rr n k) (ss n k) k).card = Function.minimalPeriod (Tg (rr n k) (ss n k) k) (k - 1) * 1 := by
          rw [← cR]; omega
        exact Nat.eq_of_mul_eq_mul_left hq h1
      omega
    · -- a surviving cycle
      have h2 : 1 < (Rset (rr n k) (ss n k) k).card := by
        have hpos : 0 < (Pset (rr (n + 1) k) (ss (n + 1) k) k).card := Finset.card_pos.mpr ⟨j', hj'⟩
        by_contra hc
        have : Function.minimalPeriod (Tg (rr n k) (ss n k) k) (k - 1) *
            (Rset (rr n k) (ss n k) k).card ≤ Function.minimalPeriod (Tg (rr n k) (ss n k) k) (k - 1) * 1 :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
      have key : ∀ x ∈ Rset (rr n k) (ss n k) k, (∃ i, (Tg (rr n k) (ss n k) k)^[i] x = k - 1) →
          rep (rr n k) (ss n k) k (k - 1) = x := by
        intro x hx ⟨i, hi⟩
        rw [Rset, mem_filter] at hx
        have hxk : x ≤ k := ((mem_Pset_iff hr hs).mp hx.1).1
        rw [← hi, rep_iter hr hs hxk, hx.2]
      have hw : ∃ x ∈ Rset (rr n k) (ss n k) k, ∀ i, (Tg (rr n k) (ss n k) k)^[i] x ≠ k - 1 := by
        by_contra hc
        push_neg at hc
        exact hab ((key a ha (hc a ha)).symm.trans (key b hb (hc b hb)))
      obtain ⟨x, hx, hxav⟩ := hw
      have hxP := RP hx
      have hrc := (run_const n k hk1 hxP hxav hj').1
      have hxk : x < k := by have := mem_Pset_lt hr hs hxP 0; simpa using this
      have hsp := (same_period hr hs hxk (by omega) (mem_Pset_lt hr hs hxP) (mem_Pset_lt hr hs hP)).1
      have cR' := card_P_eq hr' hs' hj'
      rw [hrc, hsp] at cR'
      have h1 : Function.minimalPeriod (Tg (rr n k) (ss n k) k) (k - 1) *
          ((Rset (rr (n + 1) k) (ss (n + 1) k) k).card + 1) =
          Function.minimalPeriod (Tg (rr n k) (ss n k) k) (k - 1) * (Rset (rr n k) (ss n k) k).card := by
        rw [mul_add, mul_one, ← cR', ← cR]; omega
      exact Nat.eq_of_mul_eq_mul_left hq h1
  · -- birth
    obtain ⟨hb, h0⟩ := per_birth hr hs hk1 hP
    rw [← rr_succ, ← ss_succ] at hb h0
    have hl : 0 < Function.minimalPeriod (Tg (rr (n + 1) k) (ss (n + 1) k) k) 0 :=
      per_pos hr' hs' (Nat.zero_le k)
    have cR' := card_P_eq hr' hs' h0
    rcases (Pset (rr n k) (ss n k) k).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · have hR0 : (Rset (rr n k) (ss n k) k).card = 0 := by
        rw [Finset.card_eq_zero]; exact Finset.subset_empty.mp (he ▸ RP)
      rw [he, Finset.card_empty] at cP
      rw [hR0]
      have h1 : Function.minimalPeriod (Tg (rr (n + 1) k) (ss (n + 1) k) k) 0 *
          (Rset (rr (n + 1) k) (ss (n + 1) k) k).card =
          Function.minimalPeriod (Tg (rr (n + 1) k) (ss (n + 1) k) k) 0 * 1 := by
        rw [← cR']; omega
      exact Nat.eq_of_mul_eq_mul_left hl h1
    · have hxav : ∀ i, (Tg (rr n k) (ss n k) k)^[i] x ≠ k - 1 := by
        intro i hi; exact hP (hi ▸ Pset_iter hr hs hx i)
      have hrc := (run_const n k hk1 hx hxav h0).1
      have cR := card_P_eq hr hs hx
      rw [← hrc] at cR
      have h1 : Function.minimalPeriod (Tg (rr (n + 1) k) (ss (n + 1) k) k) 0 *
          (Rset (rr (n + 1) k) (ss (n + 1) k) k).card =
          Function.minimalPeriod (Tg (rr (n + 1) k) (ss (n + 1) k) k) 0 *
            ((Rset (rr n k) (ss n k) k).card + 1) := by
        rw [mul_add, mul_one, ← cR', ← cR]; omega
      exact Nat.eq_of_mul_eq_mul_left hl h1

end SymT
/-! # Extension: Lemma E (a death is followed by a death while two or more cycles remain) -/

namespace SymC

/-- the number of steps up from a to u on the circle Z/(k+1) -/
def cd (k a u : ℕ) : ℕ := if a ≤ u then u - a else u + (k + 1) - a
/-- u lies strictly inside the arc going up from a to b -/
def inArc (k a b u : ℕ) : Prop := 0 < cd k a u ∧ cd k a u < cd k a b

instance (k a b u : ℕ) : Decidable (inArc k a b u) := inferInstanceAs (Decidable (_ ∧ _))

lemma cd_sinv {s k a b : ℕ} (hs : s ≤ k) (ha : a ≤ k) (hb : b ≤ k) :
    cd k (sinv s k a) (sinv s k b) = cd k a b := by
  unfold cd sinv; split_ifs <;> omega

lemma inArc_sinv {s k a b c : ℕ} (hs : s ≤ k) (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ k) :
    inArc k (sinv s k a) (sinv s k b) (sinv s k c) ↔ inArc k a b c := by
  unfold inArc; rw [cd_sinv hs ha hc, cd_sinv hs ha hb]

lemma rho_lt {r k j : ℕ} (h : j < r) : rho' r k j = j + k - r := by unfold rho'; rw [if_neg (by omega)]
lemma rho_ge {r k j : ℕ} (h : r ≤ j) : rho' r k j = j - r := by unfold rho'; rw [if_pos h]
lemma rho_lt_k {r k j : ℕ} (hr : r < k) (hj : j < k) : rho' r k j < k := by
  unfold rho'; split_ifs <;> omega

lemma inArc_rho {r k x y u : ℕ} (hr : r < k) (hx : x < k) (hy : y < k) (hu : u < k) :
    inArc k (rho' r k x) (rho' r k y) (rho' r k u) ↔ inArc k x y u := by
  unfold inArc
  rcases Nat.lt_or_ge x r with h1 | h1 <;> rcases Nat.lt_or_ge y r with h2 | h2 <;>
    rcases Nat.lt_or_ge u r with h3 | h3 <;>
    (first | rw [rho_lt h1] | rw [rho_ge h1]) <;> (first | rw [rho_lt h2] | rw [rho_ge h2]) <;>
    (first | rw [rho_lt h3] | rw [rho_ge h3]) <;>
    unfold cd <;> split_ifs <;> omega

lemma gap_rho {r k x y : ℕ} (hr : r < k) (hx : x < k) (hy : y < k) :
    cd k (rho' r k x) (rho' r k y) + (if inArc k x y k then 1 else 0) =
      cd k x y + (if inArc k (rho' r k x) (rho' r k y) k then 1 else 0) := by
  unfold inArc
  rcases Nat.lt_or_ge x r with h1 | h1 <;> rcases Nat.lt_or_ge y r with h2 | h2 <;>
    (first | rw [rho_lt h1] | rw [rho_ge h1]) <;> (first | rw [rho_lt h2] | rw [rho_ge h2]) <;>
    unfold cd <;> split_ifs <;> omega

lemma cd_arith1 {k z w u : ℕ} (hz : z ≤ k) (hw : w ≤ k) (hu : u ≤ k) (h1 : 0 < cd k z w)
    (h2 : cd k z w < cd k z u) : cd k w u < cd k z u := by
  unfold cd at *; split_ifs at * <;> omega

lemma cd_inj {k z w u : ℕ} (hz : z ≤ k) (hw : w ≤ k) (hu : u ≤ k) (h : cd k z w = cd k z u) :
    w = u := by
  unfold cd at h; split_ifs at h <;> omega

lemma cd_pos {k z u : ℕ} (hz : z ≤ k) (hu : u ≤ k) (h : z ≠ u) : 0 < cd k z u := by
  unfold cd; split_ifs <;> omega

lemma next_arc {k s a b : ℕ} (hs : s ≤ k) (ha : a ≤ k) (hb : b ≤ k)
    (h : inArc k a b (sinv s k k)) : inArc k a b s ∨ s = b := by
  unfold inArc cd sinv at *; split_ifs at * <;> omega

section E
variable {r s k : ℕ} (hr : r < k) (hs : s ≤ k)
include hr hs

lemma Tg_eq {j : ℕ} (hj : j < k) : Tg r s k j = sinv s k (rho' r k j) := by
  unfold Tg; rw [if_pos hj]

lemma Tg_k : Tg r s k k = sinv s k k := by unfold Tg; rw [if_neg (lt_irrefl k)]

/-- T preserves the cyclic order. -/
lemma OP {x y u : ℕ} (hx : x < k) (hy : y < k) (hu : u < k) :
    inArc k (Tg r s k x) (Tg r s k y) (Tg r s k u) ↔ inArc k x y u := by
  rw [Tg_eq hr hs hx, Tg_eq hr hs hy, Tg_eq hr hs hu,
    inArc_sinv hs (rho_lt_k hr hx).le (rho_lt_k hr hy).le (rho_lt_k hr hu).le, inArc_rho hr hx hy hu]

/-- **Gap transport** (Lemma D): the arc from x to y loses k and the image arc gains s − 1. -/
lemma gap_id {x y : ℕ} (hx : x < k) (hy : y < k) :
    cd k (Tg r s k x) (Tg r s k y) + (if inArc k x y k then 1 else 0) =
      cd k x y + (if inArc k (Tg r s k x) (Tg r s k y) (Tg r s k k) then 1 else 0) := by
  rw [Tg_eq hr hs hx, Tg_eq hr hs hy, Tg_k hr hs,
    cd_sinv hs (rho_lt_k hr hx).le (rho_lt_k hr hy).le]
  have := inArc_sinv hs (rho_lt_k hr hx).le (rho_lt_k hr hy).le (le_refl k) (k := k)
  simp only [this]
  exact gap_rho hr hx hy

lemma surj {u : ℕ} (hu : u ∈ Pset r s k) : ∃ u' ∈ Pset r s k, Tg r s k u' = u := by
  have hp : 0 < Function.minimalPeriod (Tg r s k) u :=
    per_pos hr hs ((mem_Pset_iff hr hs).mp hu).1
  refine ⟨(Tg r s k)^[Function.minimalPeriod (Tg r s k) u - 1] u, Pset_iter hr hs hu _, ?_⟩
  rw [← Function.iterate_succ_apply' (Tg r s k), Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  exact Function.iterate_minimalPeriod

lemma empty_prop {x y : ℕ} (hx : x ∈ Pset r s k) (hy : y ∈ Pset r s k)
    (h : ∀ u ∈ Pset r s k, ¬ inArc k x y u) :
    ∀ u ∈ Pset r s k, ¬ inArc k (Tg r s k x) (Tg r s k y) u := by
  intro u hu hin
  obtain ⟨u', hu', rfl⟩ := surj hr hs hu
  have h0 : ∀ {j}, j ∈ Pset r s k → j < k := fun hj => by
    have := mem_Pset_lt hr hs hj 0; simpa using this
  exact h u' hu' ((OP hr hs (h0 hx) (h0 hy) (h0 hu')).mp hin)

lemma iter_mod_eq (j : ℕ) (x : ℕ) :
    (Tg r s k)^[j % Function.minimalPeriod (Tg r s k) x] x = (Tg r s k)^[j] x :=
  Function.iterate_mod_minimalPeriod_eq

/-- **No two points of the cycle of k − 1 are neighbours among the cycle points**, when there are
at least two cycles. -/
theorem no_adj (hP : k - 1 ∈ Pset r s k) (h2 : 2 ≤ (Rset r s k).card) {z w : ℕ}
    (hz : ∃ i, (Tg r s k)^[i] (k - 1) = z) (hw : ∃ i, (Tg r s k)^[i] (k - 1) = w) (hne : w ≠ z) :
    ∃ u ∈ Pset r s k, inArc k z w u := by
  by_contra hc
  push_neg at hc
  have hk1 : k - 1 ≤ k := Nat.sub_le k 1
  have hl : 0 < Function.minimalPeriod (Tg r s k) (k - 1) := per_pos hr hs hk1
  have inP : ∀ {v}, (∃ i, (Tg r s k)^[i] (k - 1) = v) → v ∈ Pset r s k := by
    rintro v ⟨i, rfl⟩; exact Pset_iter hr hs hP i
  have hle : ∀ {v}, v ∈ Pset r s k → v ≤ k := fun hv => ((mem_Pset_iff hr hs).mp hv).1
  have prop : ∀ i, ∃ w', (∃ j, (Tg r s k)^[j] (k - 1) = w') ∧ w' ≠ (Tg r s k)^[i] z ∧
      ∀ u ∈ Pset r s k, ¬ inArc k ((Tg r s k)^[i] z) w' u := by
    intro i
    induction i with
    | zero => exact ⟨w, hw, hne, hc⟩
    | succ i ih =>
      obtain ⟨w', ⟨j, hj⟩, hne', hemp⟩ := ih
      have hzi : (Tg r s k)^[i] z ∈ Pset r s k := Pset_iter hr hs (inP hz) i
      refine ⟨Tg r s k w', ⟨j + 1, by rw [Function.iterate_succ_apply', hj]⟩, ?_, ?_⟩
      · rw [Function.iterate_succ_apply']
        intro h; exact hne' (Tg_inj hr hs (hle (inP ⟨j, hj⟩)) (hle hzi) h)
      · rw [Function.iterate_succ_apply']
        exact empty_prop hr hs hzi (inP ⟨j, hj⟩) hemp
  obtain ⟨i0, hi0⟩ := hz
  have prop' : ∀ j, ∃ w', (∃ j', (Tg r s k)^[j'] (k - 1) = w') ∧ w' ≠ (Tg r s k)^[j] (k - 1) ∧
      ∀ u ∈ Pset r s k, ¬ inArc k ((Tg r s k)^[j] (k - 1)) w' u := by
    intro j
    have e : (Tg r s k)^[j] (k - 1) =
        (Tg r s k)^[Function.minimalPeriod (Tg r s k) (k - 1) * (i0 + 1) - i0 + j] z := by
      rw [← hi0, ← Function.iterate_add_apply,
        show Function.minimalPeriod (Tg r s k) (k - 1) * (i0 + 1) - i0 + j + i0 =
          j + Function.minimalPeriod (Tg r s k) (k - 1) * (i0 + 1) by
          have : i0 ≤ Function.minimalPeriod (Tg r s k) (k - 1) * (i0 + 1) := by nlinarith
          omega,
        Function.iterate_add_apply,
        ((Function.isPeriodicPt_minimalPeriod (Tg r s k) (k - 1)).mul_const (i0 + 1)).eq]
    rw [e]; exact prop _
  set Zs := (range (Function.minimalPeriod (Tg r s k) (k - 1))).image
    (fun i => (Tg r s k)^[i] (k - 1)) with hZs
  have memZ : ∀ j, (Tg r s k)^[j] (k - 1) ∈ Zs := by
    intro j; rw [← iter_mod_eq hr hs]
    exact mem_image_of_mem _ (mem_range.mpr (Nat.mod_lt _ hl))
  have hsub : Pset r s k ⊆ Zs := by
    intro u hu
    by_contra hnot
    obtain ⟨z0, hz0, hmin⟩ := Zs.exists_min_image (fun z => cd k z u) ⟨_, memZ 0⟩
    obtain ⟨i, -, rfl⟩ := mem_image.mp hz0
    obtain ⟨w', ⟨j, hj⟩, hne', hemp⟩ := prop' i
    have hw'Z : w' ∈ Zs := hj ▸ memZ j
    have hz0P := Pset_iter hr hs hP i
    have hw'P : w' ∈ Pset r s k := inP ⟨j, hj⟩
    have hzu : (Tg r s k)^[i] (k - 1) ≠ u := fun h => hnot (h ▸ hz0)
    have hwu : w' ≠ u := fun h => hnot (h ▸ hw'Z)
    have c1 := cd_pos (hle hz0P) (hle hu) hzu
    have c2 := cd_pos (hle hz0P) (hle hw'P) (Ne.symm hne')
    have c3 : cd k ((Tg r s k)^[i] (k - 1)) w' ≠ cd k ((Tg r s k)^[i] (k - 1)) u :=
      fun h => hwu (cd_inj (hle hz0P) (hle hw'P) (hle hu) h)
    have c4 : ¬ (cd k ((Tg r s k)^[i] (k - 1)) u < cd k ((Tg r s k)^[i] (k - 1)) w') :=
      fun h => hemp u hu ⟨c1, h⟩
    have c5 := cd_arith1 (hle hz0P) (hle hw'P) (hle hu) c2 (by omega)
    have c6 := hmin w' hw'Z
    omega
  have cP := card_P_eq hr hs hP
  have c1 : (Pset r s k).card ≤ Function.minimalPeriod (Tg r s k) (k - 1) :=
    (card_le_card hsub).trans (card_image_le.trans (by simp))
  have : Function.minimalPeriod (Tg r s k) (k - 1) * 2 ≤
      Function.minimalPeriod (Tg r s k) (k - 1) * (Rset r s k).card := Nat.mul_le_mul_left _ h2
  omega

theorem zero_notZ (hk2 : 2 ≤ k) (hP : k - 1 ∈ Pset r s k) (h2 : 2 ≤ (Rset r s k).card) (i : ℕ) :
    (Tg r s k)^[i] (k - 1) ≠ 0 := by
  intro hi
  obtain ⟨u, hu, hin⟩ := no_adj hr hs hP h2 ⟨0, rfl⟩ ⟨i, hi⟩ (by simp; omega)
  have hu' : u ≤ k := ((mem_Pset_iff hr hs).mp hu).1
  simp only [Function.iterate_zero, id] at hin
  have : u = k := by unfold inArc cd at hin; split_ifs at hin <;> omega
  exact k_not_P hr hs (this ▸ hu)

theorem r_notZ (hP : k - 1 ∈ Pset r s k) (h2 : 2 ≤ (Rset r s k).card) (i : ℕ) :
    (Tg r s k)^[i] (k - 1) ≠ r := by
  intro hi
  have hk1 : k - 1 ≤ k := Nat.sub_le k 1
  have hle : ∀ {v}, v ∈ Pset r s k → v ≤ k := fun hv => ((mem_Pset_iff hr hs).mp hv).1
  have hltk : ∀ {v}, v ∈ Pset r s k → v < k := fun hv => by
    have := mem_Pset_lt hr hs hv 0; simpa using this
  have hTr : Tg r s k r = s := by
    rw [Tg_eq hr hs hr, rho_ge le_rfl, Nat.sub_self]; unfold sinv; rw [if_pos (by omega)]; simp
  have hsZ : (Tg r s k)^[i + 1] (k - 1) = s := by rw [Function.iterate_succ_apply', hi, hTr]
  have hsP : s ∈ Pset r s k := by
    have := Pset_iter hr hs hP (i + 1); rw [hsZ] at this; exact this
  -- the smallest cycle point
  set b := (Pset r s k).min' ⟨k - 1, hP⟩ with hb
  have hbP : b ∈ Pset r s k := min'_mem _ _
  have hbmin : ∀ v ∈ Pset r s k, b ≤ v := fun v hv => min'_le _ _ hv
  have hcard : 2 ≤ (Pset r s k).card := by
    have cP := card_P_eq hr hs hP
    have := per_pos hr hs hk1 (r := r) (s := s)
    have : Function.minimalPeriod (Tg r s k) (k - 1) * 2 ≤
      Function.minimalPeriod (Tg r s k) (k - 1) * (Rset r s k).card := Nat.mul_le_mul_left _ h2
    nlinarith
  have hbk : b < k - 1 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (Pset r s k).card)
    have := hbmin x hx; have := hbmin y hy; have := hltk hx; have := hltk hy
    have := hbmin (k - 1) hP
    omega
  have hemp0 : ∀ u ∈ Pset r s k, ¬ inArc k (k - 1) b u := by
    intro u hu hin
    have := hbmin u hu; have := hltk hu
    unfold inArc cd at hin; split_ifs at hin <;> omega
  -- sum of the gap identity over one period
  set l := Function.minimalPeriod (Tg r s k) (k - 1) with hl
  have hl0 : 0 < l := per_pos hr hs hk1
  have hbl : (Tg r s k)^[l] b = b := by
    have := (same_period hr hs (hltk hbP) (hltk hP) (mem_Pset_lt hr hs hbP) (mem_Pset_lt hr hs hP)).1
    rw [hl, ← this]; exact Function.iterate_minimalPeriod
  have hal : (Tg r s k)^[l] (k - 1) = k - 1 := Function.iterate_minimalPeriod
  set g : ℕ → ℕ := fun i => cd k ((Tg r s k)^[i] (k - 1)) ((Tg r s k)^[i] b) with hg
  set h : ℕ → ℕ := fun i => if inArc k ((Tg r s k)^[i] (k - 1)) ((Tg r s k)^[i] b) k then 1 else 0
  set h' : ℕ → ℕ := fun i =>
    if inArc k ((Tg r s k)^[i] (k - 1)) ((Tg r s k)^[i] b) (Tg r s k k) then 1 else 0
  have step : ∀ i, g (i + 1) + h i = g i + h' (i + 1) := by
    intro i
    simp only [g, h, h', Function.iterate_succ_apply']
    exact gap_id hr hs (mem_Pset_lt hr hs hP i) (mem_Pset_lt hr hs hbP i)
  have hsum := Finset.sum_congr (s₁ := range l) rfl (fun i _ => step i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hshift : ∑ i ∈ range l, g (i + 1) = ∑ i ∈ range l, g i := by
    have e1 := Finset.sum_range_succ' g l
    have e2 := Finset.sum_range_succ g l
    have : g l = g 0 := by simp only [g, hbl, hal, Function.iterate_zero, id]
    omega
  have h0 : h 0 = 1 := by
    show (if inArc k ((Tg r s k)^[0] (k - 1)) ((Tg r s k)^[0] b) k then 1 else 0) = 1
    rw [if_pos]
    simp only [Function.iterate_zero, id]; unfold inArc cd; split_ifs <;> omega
  have hpos : 0 < ∑ i ∈ range l, h i :=
    lt_of_lt_of_le (by omega) (Finset.single_le_sum (fun i _ => Nat.zero_le (h i))
      (mem_range.mpr hl0))
  obtain ⟨i1, hi1, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := range l) (f := fun i => h' (i + 1))
    (by omega)
  have hin : inArc k ((Tg r s k)^[i1 + 1] (k - 1)) ((Tg r s k)^[i1 + 1] b) (Tg r s k k) := by
    by_contra hc; exact hne (by simp only [h']; rw [if_neg hc])
  have hemp : ∀ j, ∀ u ∈ Pset r s k, ¬ inArc k ((Tg r s k)^[j] (k - 1)) ((Tg r s k)^[j] b) u := by
    intro j
    induction j with
    | zero => simpa using hemp0
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact empty_prop hr hs (Pset_iter hr hs hP j) (Pset_iter hr hs hbP j) ih
  rw [Tg_k hr hs] at hin
  rcases next_arc hs (hle (Pset_iter hr hs hP _)) (hle (Pset_iter hr hs hbP _)) hin with h1 | h1
  · exact hemp _ s hsP h1
  · have hne2 : (Tg r s k)^[i1 + 1] b ≠ (Tg r s k)^[i1 + 1] (k - 1) := by
      intro h; exact (by omega : b ≠ k - 1) (iter_inj hr hs _ (hle hbP) hk1 h)
    obtain ⟨u, hu, hu'⟩ := no_adj hr hs hP h2 ⟨i1 + 1, rfl⟩ ⟨i + 1, hsZ.trans h1⟩ hne2
    exact hemp _ u hu hu'

lemma shift_back {y : ℕ} (h1 : 1 ≤ y) (h2 : y < k) (h3 : y ≠ r) (h4 : 1 ≤ Tg r s k y) :
    Tg r s k (y - 1) + 1 = Tg r s k y := by
  unfold Tg sinv rho' at *; split_ifs at * <;> omega

theorem pair_shift (hk2 : 2 ≤ k) (hP : k - 1 ∈ Pset r s k)
    (h0 : ∀ i, (Tg r s k)^[i] (k - 1) ≠ 0) (hr' : ∀ i, (Tg r s k)^[i] (k - 1) ≠ r) (i : ℕ) :
    (Tg r s k)^[i] (k - 2) + 1 = (Tg r s k)^[i] (k - 1) := by
  induction i with
  | zero => simp; omega
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hy := mem_Pset_lt hr hs hP i
    have hy0 := h0 i
    have e : (Tg r s k)^[i] (k - 2) = (Tg r s k)^[i] (k - 1) - 1 := by omega
    rw [e]
    apply shift_back hr hs (by omega) hy (hr' i)
    have := h0 (i + 1); rw [Function.iterate_succ_apply'] at this; omega

end E
end SymC

namespace SymT
open SymC

/-- **Lemma E.** If k − 1 lies on a cycle of T_n and N(n) ≥ 2, then k − 1 lies on a cycle of
T_{n+1}: a death is followed by a death. -/
theorem lemmaE (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) (hP : k - 1 ∈ Pset (rr n k) (ss n k) k)
    (h2 : 2 ≤ NN n k) : k - 1 ∈ Pset (rr (n + 1) k) (ss (n + 1) k) k := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have hr : rr n k < k := rr_lt hk1
  have hs : ss n k ≤ k := ss_le
  rw [NN_R n k hn hk] at h2
  have hk2 : 2 ≤ k := by
    have cP := card_P_eq hr hs hP
    have := per_pos hr hs (Nat.sub_le k 1) (r := rr n k) (s := ss n k)
    have : 2 ≤ (Pset (rr n k) (ss n k) k).card := by
      have : Function.minimalPeriod (Tg (rr n k) (ss n k) k) (k - 1) * 2 ≤
        Function.minimalPeriod (Tg (rr n k) (ss n k) k) (k - 1) * (Rset (rr n k) (ss n k) k).card :=
        Nat.mul_le_mul_left _ h2
      nlinarith
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (Pset (rr n k) (ss n k) k).card)
    have := mem_Pset_lt hr hs hx 0; have := mem_Pset_lt hr hs hy 0
    simp at *; omega
  have hsh := pair_shift hr hs hk2 hP (zero_notZ hr hs hk2 hP h2) (r_notZ hr hs hP h2)
  have hj : k - 2 ∈ Pset (rr n k) (ss n k) k := by
    rw [mem_Pset_iff hr hs]
    refine ⟨by omega, fun i => ?_⟩
    have := hsh i; have := mem_Pset_lt hr hs hP i; omega
  have hav : ∀ i, (Tg (rr n k) (ss n k) k)^[i] (k - 2) ≠ k - 1 := by
    intro i; have := hsh i; have := mem_Pset_lt hr hs hP i; omega
  have := (lemmaC n k hk1 hj hav).1
  rwa [show k - 2 + 1 = k - 1 by omega] at this

end SymT
/-! # Extension: Conjecture 6.1 (every run of positive N₀ rises by 1 to a peak, then falls by 1) -/

namespace SymT
open SymC

/-- case A at n: some (hence every) cycle has slope product +1 -/
def muA (n k : ℕ) : Prop := ∃ j0 ∈ Pset (rr n k) (ss n k) k,
  ∏ i ∈ range (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j0),
    om1 (qq n k) (ss n k) ((Tg (rr n k) (ss n k) k)^[i + 1] j0) = 1

lemma A_eq (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) (h : muA n k) : N0 n k = NN n k := by
  obtain ⟨j0, h0, hμ⟩ := h
  rw [N0_Sol n k hn hk, NN_Sol n k hn hk]; exact caseA n k hn hk h0 hμ

lemma B_le (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) (h : ¬ muA n k) : N0 n k ≤ 1 := by
  unfold muA at h; push_neg at h
  rw [N0_Sol n k hn hk]; exact caseB_le n k hn hk h

lemma NN_pos_of_N0 (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) (h : 1 ≤ N0 n k) : 1 ≤ NN n k := by
  obtain ⟨h1, -, h3⟩ := conjecture_6_5 n k hn hk
  rcases h1 with h | h | h
  · omega
  · omega
  · have := (h3 h).2.1; omega

lemma NN_one (k : ℕ) : NN 1 k ≤ 1 := by
  unfold NN
  have := Submodule.finrank_le (LinearMap.ker (Matrix.toLin' (Amat 1 k)))
  rwa [Module.finrank_fin_fun] at this

lemma P_ne (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) (h : 1 ≤ NN n k) :
    (Pset (rr n k) (ss n k) k).Nonempty := by
  rw [NN_R n k hn hk] at h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Rset (rr n k) (ss n k) k).card)
  exact ⟨x, filter_subset _ _ hx⟩

/-- if N ≥ 1 at n and at n + 1, some cycle of T_n avoids k − 1 -/
lemma survivor (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) (h1 : 1 ≤ NN n k) (h2 : 1 ≤ NN (n + 1) k) :
    ∃ j ∈ Pset (rr n k) (ss n k) k, ∀ i, (Tg (rr n k) (ss n k) k)^[i] j ≠ k - 1 := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have hr : rr n k < k := rr_lt hk1
  have hs : ss n k ≤ k := ss_le
  by_cases hP : k - 1 ∈ Pset (rr n k) (ss n k) k
  · have hd := (dN n k hn hk).1 hP
    have hR : 1 < (Rset (rr n k) (ss n k) k).card := by rw [← NN_R n k hn hk]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hR
    have key : ∀ x ∈ Rset (rr n k) (ss n k) k, (∃ i, (Tg (rr n k) (ss n k) k)^[i] x = k - 1) →
        rep (rr n k) (ss n k) k (k - 1) = x := by
      intro x hx ⟨i, hi⟩
      rw [Rset, mem_filter] at hx
      have hxk : x ≤ k := ((mem_Pset_iff hr hs).mp hx.1).1
      rw [← hi, rep_iter hr hs hxk, hx.2]
    by_contra hc
    push_neg at hc
    have ea := hc a (filter_subset _ _ ha)
    have eb := hc b (filter_subset _ _ hb)
    exact hab ((key a ha ea).symm.trans (key b hb eb))
  · obtain ⟨x, hx⟩ := P_ne n k hn hk h1
    exact ⟨x, hx, fun i hi => hP (hi ▸ Pset_iter hr hs hx i)⟩

/-- the slope sign does not change while N stays positive -/
lemma A_step (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) (h1 : 1 ≤ NN n k) (h2 : 1 ≤ NN (n + 1) k) :
    muA n k ↔ muA (n + 1) k := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have hr : rr n k < k := rr_lt hk1
  have hs : ss n k ≤ k := ss_le
  obtain ⟨j, hj, hav⟩ := survivor n k hn hk h1 h2
  constructor
  · rintro ⟨j0, h0, hμ⟩
    obtain ⟨j', hj'⟩ := P_ne (n + 1) k (by omega) hk h2
    refine ⟨j', hj', ?_⟩
    rw [(run_const n k hk1 hj hav hj').2, ← slope_same hr hs (qq n k) h0 hj, hμ]
  · rintro ⟨j0', h0', hμ⟩
    refine ⟨j, hj, ?_⟩
    rw [← (run_const n k hk1 hj hav h0').2, hμ]

/-- **Conjecture 6.1** (odd k). Every maximal run a ≤ n ≤ b of positive N₀(n,k) rises by 1 at each
step to a peak p and then falls by 1 at each step: the line graph of N₀ together with the axis is a
chain of isosceles right triangles. -/
theorem conjecture_6_1 (k : ℕ) (hk : Odd k) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (h0a : N0 (a - 1) k = 0) (h0b : N0 (b + 1) k = 0)
    (hpos : ∀ n, a ≤ n → n ≤ b → 1 ≤ N0 n k) :
    ∃ p, a ≤ p ∧ p ≤ b ∧
      (∀ n, a - 1 ≤ n → n < p → N0 (n + 1) k = N0 n k + 1) ∧
      (∀ n, p ≤ n → n ≤ b → N0 (n + 1) k + 1 = N0 n k) := by
  classical
  have hNpos : ∀ n, a ≤ n → n ≤ b → 1 ≤ NN n k :=
    fun n h1 h2 => NN_pos_of_N0 n k (by omega) hk (hpos n h1 h2)
  have hconst : ∀ n, a ≤ n → n ≤ b → (muA n k ↔ muA a k) := by
    intro n h1
    induction n, h1 using Nat.le_induction with
    | base => intro; exact Iff.rfl
    | succ n hn ih =>
      intro h2
      rw [← ih (by omega)]
      exact (A_step n k (by omega) hk (hNpos n hn (by omega)) (hNpos (n + 1) (by omega) h2)).symm
  by_cases hA : muA a k
  · -- case A: N₀ = N along the run, and N is a triangle
    have heq : ∀ n, a ≤ n → n ≤ b → N0 n k = NN n k :=
      fun n h1 h2 => A_eq n k (by omega) hk ((hconst n h1 h2).mpr hA)
    have hNb : NN (b + 1) k = 0 := by
      by_contra hc
      have hAb : muA (b + 1) k :=
        (A_step b k (by omega) hk (hNpos b hab le_rfl) (by omega)).mp ((hconst b hab le_rfl).mpr hA)
      have := A_eq (b + 1) k (by omega) hk hAb; omega
    have hNa : NN (a - 1) k = 0 := by
      rcases Nat.eq_or_lt_of_le ha with h | h
      · rw [← h]; exact NN_zero_n k
      · by_contra hc
        have hst := A_step (a - 1) k (by omega) hk (by omega)
          (by rw [show a - 1 + 1 = a by omega]; exact hNpos a le_rfl hab)
        rw [show a - 1 + 1 = a by omega] at hst
        have := A_eq (a - 1) k (by omega) hk (hst.mpr hA); omega
    have heq' : ∀ n, a - 1 ≤ n → n ≤ b + 1 → N0 n k = NN n k := by
      intro n h1 h2
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · rw [← h, h0a, hNa]
      rcases Nat.eq_or_lt_of_le h2 with h' | h'
      · rw [h', h0b, hNb]
      exact heq n (by omega) (by omega)
    have hfirst : NN a k = 1 := by
      have h1 := hNpos a le_rfl hab
      rcases Nat.eq_or_lt_of_le ha with h | h
      · rw [← h] at h1 ⊢; have := NN_one k; omega
      · obtain ⟨hd, hb'⟩ := dN (a - 1) k (by omega) hk
        rw [show a - 1 + 1 = a by omega, hNa] at hd hb'
        by_cases hP : k - 1 ∈ Pset (rr (a - 1) k) (ss (a - 1) k) k
        · have := hd hP; omega
        · exact hb' hP
    have hDb : k - 1 ∈ Pset (rr b k) (ss b k) k := by
      by_contra hc
      have := (dN b k (by omega) hk).2 hc
      have := hNpos b hab le_rfl; omega
    have hex : ∃ m, a ≤ m ∧ k - 1 ∈ Pset (rr m k) (ss m k) k := ⟨b, hab, hDb⟩
    obtain ⟨p, ⟨hap, hDp⟩, hpmin⟩ : ∃ p, (a ≤ p ∧ k - 1 ∈ Pset (rr p k) (ss p k) k) ∧
        ∀ m, m < p → ¬ (a ≤ m ∧ k - 1 ∈ Pset (rr m k) (ss m k) k) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m h => Nat.find_min hex h⟩
    have hpb : p ≤ b := by
      by_contra hc; exact hpmin b (by omega) ⟨hab, hDb⟩
    have hdeath : ∀ n, p ≤ n → n ≤ b → k - 1 ∈ Pset (rr n k) (ss n k) k := by
      intro n h1
      induction n, h1 using Nat.le_induction with
      | base => intro; exact hDp
      | succ n hn ih =>
        intro h2
        have hD := ih (by omega)
        have hd := (dN n k (by omega) hk).1 hD
        have := hNpos (n + 1) (by omega) h2
        exact lemmaE n k (by omega) hk hD (by omega)
    refine ⟨p, hap, hpb, fun n h1 h2 => ?_, fun n h1 h2 => ?_⟩
    · rw [heq' n h1 (by omega), heq' (n + 1) (by omega) (by omega)]
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · rw [← h, show a - 1 + 1 = a by omega, hNa, hfirst]
      · have hnD : k - 1 ∉ Pset (rr n k) (ss n k) k := fun hD => hpmin n h2 ⟨by omega, hD⟩
        exact (dN n k (by omega) hk).2 hnD
    · rw [heq' n (by omega) (by omega), heq' (n + 1) (by omega) (by omega)]
      exact (dN n k (by omega) hk).1 (hdeath n h1 h2)
  · -- case B: N₀ ≤ 1, and N₀ = 1 only at odd n, so the run is a single point
    have h1 : ∀ n, a ≤ n → n ≤ b → N0 n k = 1 := by
      intro n h1 h2
      have := B_le n k (by omega) hk (fun h => hA ((hconst n h1 h2).mp h))
      have := hpos n h1 h2; omega
    have hodd : ∀ n, a ≤ n → n ≤ b → Odd n :=
      fun n h1' h2 => ((conjecture_6_5 n k (by omega) hk).2.2 (h1 n h1' h2)).1
    have hba : b = a := by
      by_contra hc
      have o1 := hodd a le_rfl hab
      have o2 := hodd (a + 1) (by omega) (by omega)
      rw [Nat.odd_add_one] at o2; exact o2 o1
    subst b
    refine ⟨a, le_rfl, le_rfl, fun n h1' h2 => ?_, fun n h1' h2 => ?_⟩
    · rw [show n = a - 1 by omega, show a - 1 + 1 = a by omega, h0a, h1 a le_rfl le_rfl]
    · rw [show n = a by omega, h0b, h1 a le_rfl le_rfl]

end SymT

/-! # Extension: an explicit n with ⌊k/ℓ⌋ cycles of length ℓ and winding w -/

namespace SymC

def eC (k l : ℕ) : ℕ := k % l + 1
def Sset (k l w : ℕ) : Finset ℕ := (range (eC k l)).image (fun i => l - 1 - (i * w) % l)
def BB (k l w : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => BB k l w j + k / l + (if j % l ∈ Sset k l w then 1 else 0)
def jr (k l w : ℕ) : ℕ := (l - (eC k l * w) % l) % l
def rC (k l w : ℕ) : ℕ := BB k l w (jr k l w)
def HC (k l w : ℕ) : ℕ := BB k l w w + (if 0 < jr k l w then 1 else 0)
def sC (k l w : ℕ) : ℕ := (rC k l w + HC k l w) % (k + 1)

lemma dvd_shift (l q c : ℕ) : l ∣ l * q + c ↔ l ∣ c := Nat.dvd_add_right (dvd_mul_right l q)

/-- a natural number c with l ∣ c and c < 2l is 0 or l -/
lemma dvd_small {l c : ℕ} (h : l ∣ c) (hc : c < 2 * l) : c = 0 ∨ c = l := by
  obtain ⟨t, rfl⟩ := h
  rcases t with _ | _ | t
  · left; simp
  · right; simp
  · exfalso; nlinarith

section Cons
variable {k l w : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) (hw : w < l) (hc : Nat.Coprime l w)
include hl

lemma eC_le : eC k l ≤ l := by unfold eC; have := Nat.mod_lt k (show 0 < l by omega); omega

lemma mem_S {x : ℕ} (hx : x < l) : x ∈ Sset k l w ↔ ∃ i < eC k l, l ∣ x + 1 + i * w := by
  unfold Sset
  constructor
  · rintro h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    refine ⟨i, mem_range.mp hi, ?_⟩
    have h1 := Nat.div_add_mod (i * w) l
    have h2 := Nat.mod_lt (i * w) (show 0 < l by omega)
    have : l - 1 - i * w % l + 1 + i * w = l * (i * w / l + 1) := by
      rw [mul_add, mul_one]; omega
    rw [this]; exact dvd_mul_right _ _
  · rintro ⟨i, hi, hd⟩
    refine mem_image.mpr ⟨i, mem_range.mpr hi, ?_⟩
    have h1 := Nat.div_add_mod (i * w) l
    have h2 := Nat.mod_lt (i * w) (show 0 < l by omega)
    rw [show x + 1 + i * w = l * (i * w / l) + (x + 1 + i * w % l) by omega, dvd_shift] at hd
    rcases dvd_small hd (by omega) with h | h <;> omega

lemma jr_lt : jr k l w < l := by unfold jr; exact Nat.mod_lt _ (by omega)

lemma jr_iff {y : ℕ} (hy : y < l) : y = jr k l w ↔ l ∣ y + eC k l * w := by
  unfold jr
  have h1 := Nat.div_add_mod (eC k l * w) l
  have h2 := Nat.mod_lt (eC k l * w) (show 0 < l by omega)
  rw [show y + eC k l * w = l * (eC k l * w / l) + (y + eC k l * w % l) by omega, dvd_shift]
  rcases Nat.eq_zero_or_pos (eC k l * w % l) with h0 | h0
  · rw [h0, Nat.sub_zero, Nat.mod_self, add_zero]
    constructor
    · rintro rfl; exact dvd_zero l
    · intro hd; rcases dvd_small hd (by omega) with h | h <;> omega
  · rw [Nat.mod_eq_of_lt (by omega : l - eC k l * w % l < l)]
    constructor
    · rintro rfl; rw [Nat.sub_add_cancel h2.le]
    · intro hd; rcases dvd_small hd (by omega) with h | h <;> omega

lemma card_S (hc : Nat.Coprime l w) : (Sset k l w).card = eC k l := by
  unfold Sset
  rw [card_image_of_injOn, card_range]
  intro i hi i' hi' h
  simp only [coe_range, Set.mem_Iio] at hi hi'
  simp only at h
  have a1 := Nat.mod_lt (i * w) (show 0 < l by omega)
  have a2 := Nat.mod_lt (i' * w) (show 0 < l by omega)
  have h3 : i * w ≡ i' * w [MOD l] := by unfold Nat.ModEq; omega
  have h4 := Nat.ModEq.cancel_right_of_coprime (by simpa [Nat.Coprime, Nat.gcd_comm] using hc) h3
  have := eC_le (k := k) hl
  exact Nat.ModEq.eq_of_lt_of_lt h4 (by omega) (by omega)

lemma S_sub : Sset k l w ⊆ range l := by
  intro x hx; unfold Sset at hx; obtain ⟨i, -, rfl⟩ := mem_image.mp hx
  rw [mem_range]; omega

lemma last_S : l - 1 ∈ Sset k l w := by
  rw [mem_S hl (by omega)]
  refine ⟨0, by unfold eC; omega, ?_⟩
  rw [show l - 1 + 1 + 0 * w = l by omega]

omit hl in
lemma BB_formula (j : ℕ) :
    BB k l w j = j * (k / l) + ((range j).filter (fun t => t % l ∈ Sset k l w)).card := by
  induction j with
  | zero => simp [BB]
  | succ j ih =>
    rw [BB, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]; ring
    · ring

lemma BB_l (hc : Nat.Coprime l w) : BB k l w l = k + 1 := by
  rw [BB_formula]
  have : (range l).filter (fun t => t % l ∈ Sset k l w) = Sset k l w := by
    ext t; simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; rwa [Nat.mod_eq_of_lt h1] at h2
    · intro h; have := mem_range.mp (S_sub hl h); exact ⟨this, by rwa [Nat.mod_eq_of_lt this]⟩
  rw [this, card_S hl hc]; unfold eC
  have := Nat.div_add_mod k l; have : l * (k / l) = k / l * l := mul_comm _ _; omega

lemma BB_add_l (hc : Nat.Coprime l w) (j : ℕ) : BB k l w (j + l) = BB k l w j + (k + 1) := by
  induction j with
  | zero => simp [BB, BB_l hl hc]
  | succ j ih =>
    rw [show j + 1 + l = (j + l) + 1 by ring, BB, BB, ih, Nat.add_mod_right]; ring

omit hl in
lemma BB_step (j : ℕ) : BB k l w j + k / l ≤ BB k l w (j + 1) := by
  rw [BB]; omega

omit hl in
lemma BB_mono {j j' : ℕ} (h : j ≤ j') : BB k l w j ≤ BB k l w j' := by
  induction j', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans ((Nat.le_add_right _ _).trans (BB_step n))

omit hl in
lemma BB_lt {j j' : ℕ} (h : j < j') : BB k l w j + k / l ≤ BB k l w j' :=
  (BB_step j).trans (BB_mono h)

lemma BB_last (hc : Nat.Coprime l w) : BB k l w (l - 1) + k / l + 1 = k + 1 := by
  have h1 := BB_l (k := k) hl hc
  have e : BB k l w (l - 1 + 1) =
      BB k l w (l - 1) + k / l + (if (l - 1) % l ∈ Sset k l w then 1 else 0) := by rw [BB]
  rw [Nat.sub_add_cancel hl, h1, Nat.mod_eq_of_lt (by omega), if_pos (last_S hl)] at e
  omega

lemma key_S (hc : Nat.Coprime l w) {j : ℕ} (hj : j + 2 ≤ l) :
    ((j + w) % l ∈ Sset k l w ↔ (j ∈ Sset k l w ∨ j + 1 = jr k l w)) ∧
      ¬ (j ∈ Sset k l w ∧ j + 1 = jr k l w) := by
  have hm := Nat.mod_lt (j + w) (show 0 < l by omega)
  have hdm := Nat.div_add_mod (j + w) l
  have he := eC_le (k := k) hl
  have he1 : 1 ≤ eC k l := by unfold eC; omega
  -- l ∣ (j+w)%l + 1 + i w  ↔  l ∣ j + 1 + (i+1) w
  have shift : ∀ i, l ∣ (j + w) % l + 1 + i * w ↔ l ∣ j + 1 + (i + 1) * w := by
    intro i
    rw [show j + 1 + (i + 1) * w = l * ((j + w) / l) + ((j + w) % l + 1 + i * w) by
      have : j + 1 + (i + 1) * w = (j + w) + 1 + i * w := by ring
      omega, dvd_shift]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · obtain ⟨i, hi, hd⟩ := (mem_S hl hm).mp h
    rw [shift] at hd
    rcases Nat.lt_or_ge (i + 1) (eC k l) with h1 | h1
    · exact Or.inl ((mem_S hl (by omega)).mpr ⟨i + 1, h1, hd⟩)
    · right; rw [jr_iff (y := j + 1) hl (by omega)]
      rwa [show i + 1 = eC k l by omega] at hd
  · rcases h with h | h
    · obtain ⟨i, hi, hd⟩ := (mem_S hl (by omega)).mp h
      rcases i with _ | i
      · exfalso; have := Nat.le_of_dvd (by omega) hd; omega
      · exact (mem_S hl hm).mpr ⟨i, by omega, (shift i).mpr hd⟩
    · have hd := (jr_iff (y := j + 1) hl (by omega)).mp h
      refine (mem_S hl hm).mpr ⟨eC k l - 1, by omega, (shift _).mpr ?_⟩
      rwa [Nat.sub_add_cancel he1]
  · rintro ⟨h1, h2⟩
    obtain ⟨i, hi, hd⟩ := (mem_S hl (by omega)).mp h1
    have hd2 := (jr_iff (y := j + 1) hl (by omega)).mp h2
    have h3 : l ∣ (eC k l - i) * w := by
      have := Nat.dvd_sub hd2 hd
      rwa [show j + 1 + eC k l * w - (j + 1 + i * w) = (eC k l - i) * w by
        rw [Nat.sub_mul]; have : i * w ≤ eC k l * w := Nat.mul_le_mul_right _ hi.le; omega] at this
    have h4 := hc.dvd_of_dvd_mul_right h3
    have h5 := Nat.le_of_dvd (by omega) h4
    have h6 : i = 0 := by omega
    subst h6
    have := Nat.le_of_dvd (by omega) hd; omega

lemma hconst (hc : Nat.Coprime l w) : ∀ j, j < l →
    BB k l w (j + w) + (if j < jr k l w then 1 else 0) = BB k l w j + HC k l w := by
  intro j
  induction j with
  | zero => intro; simp [BB, HC]
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    obtain ⟨k1, k2⟩ := key_S hl hc (by omega : j + 2 ≤ l)
    rw [show j + 1 + w = (j + w) + 1 by ring, BB, BB, Nat.mod_eq_of_lt (show j < l by omega)]
    have e1 : (if (j + w) % l ∈ Sset k l w then 1 else 0) =
        (if j ∈ Sset k l w then 1 else 0) + (if j + 1 = jr k l w then 1 else 0) := by
      by_cases hS : j ∈ Sset k l w
      · have : j + 1 ≠ jr k l w := fun h => k2 ⟨hS, h⟩
        rw [if_pos (k1.mpr (Or.inl hS)), if_pos hS, if_neg this]
      · by_cases hJ : j + 1 = jr k l w
        · rw [if_pos (k1.mpr (Or.inr hJ)), if_neg hS, if_pos hJ]
        · rw [if_neg (fun h => (k1.mp h).elim hS hJ), if_neg hS, if_neg hJ]
    have e2 : (if j < jr k l w then 1 else 0) =
        (if j + 1 < jr k l w then 1 else 0) + (if j + 1 = jr k l w then 1 else 0) := by
      split_ifs <;> omega
    omega

end Cons
end SymC
/-! # Extension: the construction works -/

namespace SymC

section TgChar
variable {r s k : ℕ} (hr : r < k) (hs : s ≤ k)
include hr hs

lemma Tg_char {x y : ℕ} (hx : x < k) (hy : y ≤ k)
    (h : (y + r + (if x < r then 1 else 0)) % (k + 1) = (x + s) % (k + 1)) : Tg r s k x = y := by
  have E : Tg r s k x + r + (if x < r then 1 else 0) = x + s ∨
      Tg r s k x + r + (if x < r then 1 else 0) = x + s + (k + 1) ∨
      Tg r s k x + r + (if x < r then 1 else 0) + (k + 1) = x + s := by
    unfold Tg sinv rho'; rw [if_pos hx]; split_ifs <;> omega
  have h2 : (Tg r s k x + r + (if x < r then 1 else 0)) % (k + 1) = (x + s) % (k + 1) := by
    rcases E with E | E | E
    · rw [E]
    · rw [E, Nat.add_mod_right]
    · rw [← E, Nat.add_mod_right]
  have h3 : y + (r + (if x < r then 1 else 0)) ≡ Tg r s k x + (r + (if x < r then 1 else 0)) [MOD k + 1] := by
    unfold Nat.ModEq; rw [← add_assoc, ← add_assoc, h, h2]
  exact (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' _ h3) (by omega)
    (by have := Tg_le hr hs hx.le; omega)).symm

end TgChar

section Cons2
variable {k l w : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) (hw : w < l) (hc : Nat.Coprime l w)
include hl hlk hw hc

lemma f_pos : 1 ≤ k / l := (Nat.one_le_div_iff (by omega)).mpr hlk

lemma blk_lt {j a : ℕ} (hj : j < l) (ha : a < k / l) : BB k l w j + a < k := by
  have h1 := BB_last (k := k) hl hc
  have h2 := BB_mono (k := k) (l := l) (w := w) (show j ≤ l - 1 by omega)
  omega

lemma blk_inj {j j' a a' : ℕ} (ha : a < k / l) (ha' : a' < k / l)
    (h : BB k l w j + a = BB k l w j' + a') : j = j' ∧ a = a' := by
  rcases lt_trichotomy j j' with hj | hj | hj
  · have := BB_lt (k := k) (l := l) (w := w) hj; omega
  · subst hj; omega
  · have := BB_lt (k := k) (l := l) (w := w) hj; omega

lemma rC_lt : rC k l w < k := by
  have h1 := BB_last (k := k) hl hc
  have h2 := BB_mono (k := k) (l := l) (w := w) (show jr k l w ≤ l - 1 by have := jr_lt (k := k) (w := w) hl; omega)
  have := f_pos hl hlk hw hc; unfold rC; omega

omit hlk hw hc in
lemma sC_le : sC k l w ≤ k := by unfold sC; have := Nat.mod_lt (rC k l w + HC k l w) (show 0 < k + 1 by omega); omega

lemma ltr {j a : ℕ} (ha : a < k / l) : BB k l w j + a < rC k l w ↔ j < jr k l w := by
  unfold rC
  constructor
  · intro h; by_contra hc'
    have := BB_mono (k := k) (l := l) (w := w) (not_lt.mp hc'); omega
  · intro h; have := BB_lt (k := k) (l := l) (w := w) h; omega

lemma BB_wrap {j : ℕ} (hj : j < l) :
    BB k l w (j + w) = BB k l w ((j + w) % l) + (k + 1) * (if l ≤ j + w then 1 else 0) := by
  split_ifs with h
  · have e : (j + w) % l = j + w - l := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [e, show j + w = (j + w - l) + l by omega, BB_add_l hl hc, Nat.add_sub_cancel]; ring
  · rw [Nat.mod_eq_of_lt (by omega)]; ring

/-- **The construction.** T sends B(j) + a to B(j + w) + a. -/
theorem T_blk {j a : ℕ} (hj : j < l) (ha : a < k / l) :
    Tg (rC k l w) (sC k l w) k (BB k l w j + a) = BB k l w ((j + w) % l) + a := by
  have hr := rC_lt hl hlk hw hc
  have hs := sC_le (k := k) (w := w) hl
  apply Tg_char hr hs (blk_lt hl hlk hw hc hj ha) (blk_lt hl hlk hw hc (Nat.mod_lt _ (by omega)) ha).le
  have hh := hconst (k := k) hl hc j hj
  have hwr := BB_wrap hl hlk hw hc (w := w) hj
  rw [show (if BB k l w j + a < rC k l w then 1 else 0) = (if j < jr k l w then 1 else 0) by
    simp only [ltr hl hlk hw hc ha]]
  have e3 : BB k l w ((j + w) % l) + a + rC k l w + (if j < jr k l w then 1 else 0) +
      (k + 1) * (if l ≤ j + w then 1 else 0) = BB k l w j + a + (rC k l w + HC k l w) := by
    omega
  calc (BB k l w ((j + w) % l) + a + rC k l w + (if j < jr k l w then 1 else 0)) % (k + 1)
      = (BB k l w ((j + w) % l) + a + rC k l w + (if j < jr k l w then 1 else 0) +
          (k + 1) * (if l ≤ j + w then 1 else 0)) % (k + 1) := (Nat.add_mul_mod_self_left _ _ _).symm
    _ = (BB k l w j + a + (rC k l w + HC k l w)) % (k + 1) := by rw [e3]
    _ = (BB k l w j + a + sC k l w) % (k + 1) := by unfold sC; rw [Nat.add_mod_mod]

theorem T_iter {j a : ℕ} (hj : j < l) (ha : a < k / l) (i : ℕ) :
    (Tg (rC k l w) (sC k l w) k)^[i] (BB k l w j + a) = BB k l w ((j + i * w) % l) + a := by
  induction i with
  | zero => simp [Nat.mod_eq_of_lt hj]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, T_blk hl hlk hw hc (Nat.mod_lt _ (by omega)) ha]
    congr 2
    rw [Nat.add_mod ((j + i * w) % l), Nat.mod_mod, ← Nat.add_mod]; congr 1; ring

lemma blk_P {j a : ℕ} (hj : j < l) (ha : a < k / l) :
    BB k l w j + a ∈ Pset (rC k l w) (sC k l w) k := by
  rw [mem_Pset_iff (rC_lt hl hlk hw hc) (sC_le hl)]
  refine ⟨(blk_lt hl hlk hw hc hj ha).le, fun i => ?_⟩
  rw [T_iter hl hlk hw hc hj ha]
  have := blk_lt hl hlk hw hc (Nat.mod_lt (j + i * w) (by omega)) ha; omega

lemma per_blk {a : ℕ} (ha : a < k / l) :
    Function.minimalPeriod (Tg (rC k l w) (sC k l w) k) a = l := by
  have h0 : BB k l w 0 + a = a := by simp [BB]
  apply per_eq _ _ _ (by omega)
  · rw [← h0, T_iter hl hlk hw hc (by omega) ha, zero_add, Nat.mul_mod_right]
  · intro i h1 h2
    rw [← h0, T_iter hl hlk hw hc (by omega) ha, zero_add]
    intro he
    have hne : (i * w) % l ≠ 0 := by
      intro h
      have := hc.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h)
      have := Nat.le_of_dvd h1 this; omega
    have hb := BB_lt (k := k) (l := l) (w := w) (Nat.pos_of_ne_zero hne)
    have := f_pos hl hlk hw hc
    rw [show BB k l w 0 = 0 from rfl] at hb; omega

lemma card_blk : l * (k / l) ≤ (Pset (rC k l w) (sC k l w) k).card := by
  have hsub : ((range l) ×ˢ (range (k / l))).image (fun p => BB k l w p.1 + p.2) ⊆
      Pset (rC k l w) (sC k l w) k := by
    intro x hx
    obtain ⟨⟨j, a⟩, hp, rfl⟩ := mem_image.mp hx
    simp only [mem_product, mem_range] at hp
    exact blk_P hl hlk hw hc hp.1 hp.2
  have hcard : (((range l) ×ˢ (range (k / l))).image (fun p => BB k l w p.1 + p.2)).card = l * (k / l) := by
    rw [card_image_of_injOn, card_product, card_range, card_range]
    rintro ⟨j, a⟩ hp ⟨j', a'⟩ hp' h
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hp'
    obtain ⟨e1, e2⟩ := blk_inj hl hlk hw hc hp.2 hp'.2 h
    exact Prod.ext e1 e2
  rw [← hcard]; exact card_le_card hsub

theorem R_ge : k / l ≤ (Rset (rC k l w) (sC k l w) k).card := by
  have hr := rC_lt hl hlk hw hc
  have hs := sC_le (k := k) (w := w) hl
  have hf := f_pos hl hlk hw hc
  have h0 : 0 ∈ Pset (rC k l w) (sC k l w) k := by
    have := blk_P hl hlk hw hc (show 0 < l by omega) (show 0 < k / l by omega); simpa [BB] using this
  have cP := card_P_eq hr hs h0
  rw [per_blk hl hlk hw hc (show 0 < k / l by omega)] at cP
  have := card_blk hl hlk hw hc
  rw [cP] at this
  exact Nat.le_of_mul_le_mul_left this (by omega)

end Cons2
end SymC
/-! # Extension: winding of the construction, and the n that realises it -/

namespace SymC

lemma telescope_w {l w : ℕ} (hl : 1 ≤ l) (hw : w < l) :
    ∑ i ∈ range l, (if l ≤ (i * w) % l + w then 1 else 0) = w := by
  have step : ∀ i, ((i + 1) * w) % l + l * (if l ≤ (i * w) % l + w then 1 else 0) = (i * w) % l + w := by
    intro i
    have hm := Nat.mod_lt (i * w) (show 0 < l by omega)
    have e : ((i + 1) * w) % l = ((i * w) % l + w) % l := by
      rw [add_mul, one_mul, Nat.add_mod, Nat.mod_eq_of_lt hw]
    rw [e]
    split_ifs with h
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hsum := Finset.sum_congr (s₁ := range l) rfl (fun i _ => step i)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul] at hsum
  have hshift : ∑ i ∈ range l, ((i + 1) * w) % l = ∑ i ∈ range l, (i * w) % l := by
    have e1 := Finset.sum_range_succ' (fun i => (i * w) % l) l
    have e2 := Finset.sum_range_succ (fun i => (i * w) % l) l
    simp only [zero_mul, Nat.zero_mod, add_zero, Nat.mul_mod_left, Nat.mul_mod_right] at e1 e2
    omega
  rw [hshift] at hsum
  have : l * ∑ i ∈ range l, (if l ≤ (i * w) % l + w then 1 else 0) = l * w := by
    omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

section Cons3
variable {k l w : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) (hw : w < l) (hc : Nat.Coprime l w)
include hl hlk hw hc

lemma ee_blk {j a : ℕ} (hj : j < l) (ha : a < k / l) :
    ee (rC k l w) (sC k l w) k (BB k l w j + a) =
      (if l ≤ j + w then 1 else 0) - (((rC k l w + HC k l w) / (k + 1) : ℕ) : ℤ) := by
  have hr := rC_lt hl hlk hw hc
  have hs := sC_le (k := k) (w := w) hl
  have hy := blk_lt hl hlk hw hc hj ha
  have h1 := F_step hr hs hy
  have h2 := F_nat (s := sC k l w) hr hy
  rw [T_blk hl hlk hw hc hj ha] at h1
  have hh := hconst (k := k) hl hc j hj
  have hwr := BB_wrap hl hlk hw hc (w := w) hj
  have hq := Nat.div_add_mod (rC k l w + HC k l w) (k + 1)
  have hlt := ltr hl hlk hw hc (j := j) ha
  rw [show (rC k l w + HC k l w) % (k + 1) = sC k l w from rfl] at hq
  set q0 := (rC k l w + HC k l w) / (k + 1)
  have E : BB k l w ((j + w) % l) + a + rC k l w + (if j < jr k l w then 1 else 0) +
      (k + 1) * (if l ≤ j + w then 1 else 0) = BB k l w j + a + (rC k l w + HC k l w) := by
    omega
  have h2' : F (rC k l w) (sC k l w) k ((BB k l w j + a : ℕ) : ℤ) =
      ((BB k l w j + a : ℕ) : ℤ) + sC k l w - rC k l w - (if j < jr k l w then 1 else 0) := by
    rw [h2]; simp only [hlt]
  have key : ((k : ℤ) + 1) * ee (rC k l w) (sC k l w) k (BB k l w j + a) =
      ((k : ℤ) + 1) * ((if l ≤ j + w then 1 else 0) - (q0 : ℤ)) := by
    by_cases h3 : j < jr k l w <;> by_cases h4 : l ≤ j + w <;>
      simp only [h3, h4, if_true, if_false] at E h2' ⊢ <;> zify at E hq <;> push_cast at h1 h2' ⊢ <;>
      linarith
  exact mul_left_cancel₀ (by positivity) key

theorem wind_blk :
    wind (rC k l w) (sC k l w) k 0 = (w : ℤ) - l * (((rC k l w + HC k l w) / (k + 1) : ℕ) : ℤ) := by
  have hf := f_pos hl hlk hw hc
  unfold wind
  rw [per_blk hl hlk hw hc (show 0 < k / l by omega)]
  have e : ∀ i, (Tg (rC k l w) (sC k l w) k)^[i] 0 = BB k l w ((i * w) % l) + 0 := by
    intro i
    have := T_iter hl hlk hw hc (show 0 < l by omega) (show 0 < k / l by omega) i
    simpa [BB] using this
  simp only [e]
  rw [Finset.sum_congr rfl (fun i _ => ee_blk hl hlk hw hc (Nat.mod_lt (i * w) (show 0 < l by omega))
    (show 0 < k / l by omega))]
  rw [sum_sub_distrib, sum_const, card_range]
  have ht := telescope_w hl hw
  have : ∑ i ∈ range l, ((if l ≤ (i * w) % l + w then 1 else 0 : ℤ)) = (w : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) ht; push_cast at h; exact h
  rw [this]; simp

theorem wind_mod : wind (rC k l w) (sC k l w) k 0 % l = w := by
  rw [wind_blk hl hlk hw hc, sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hw)

end Cons3

lemma crt_n {k r s : ℕ} (hk : 1 ≤ k) (hr : r < k) (hs : s ≤ k) :
    ∃ n, k * k + k ≤ n ∧ n < 2 * (k * k + k) ∧ SymT.rr n k = r ∧ SymT.ss n k = s := by
  have hco : Nat.Coprime k (k + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hco r s
  set K := k * k + k
  have hK : k ≤ K := by simp only [K]; nlinarith
  refine ⟨(c + K - k) % K + K, by omega, ?_, ?_, ?_⟩
  · have := Nat.mod_lt (c + K - k) (show 0 < K by omega); omega
  · have h1 : (c + K - k) % K + K + k ≡ (c + K - k) + K + k [MOD K] :=
      ((Nat.mod_modEq _ _).add_right K).add_right k
    have h2 : (c + K - k) + K + k = c + k * (2 * (k + 1)) := by
      simp only [K]; have : k ≤ c + (k * k + k) := by omega
      zify [this]; ring
    rw [h2] at h1
    have h3 := h1.of_dvd (show k ∣ K from ⟨k + 1, by simp only [K]; ring⟩)
    unfold SymT.rr; unfold Nat.ModEq at h3 hc1
    rw [h3, Nat.add_mul_mod_self_left, hc1, Nat.mod_eq_of_lt hr]
  · have h1 : (c + K - k) % K + K + k ≡ (c + K - k) + K + k [MOD K] :=
      ((Nat.mod_modEq _ _).add_right K).add_right k
    have h2 : (c + K - k) + K + k = c + (k + 1) * (2 * k) := by
      simp only [K]; have : k ≤ c + (k * k + k) := by omega
      zify [this]; ring
    rw [h2] at h1
    have h3 := h1.of_dvd (show k + 1 ∣ K from ⟨k, by simp only [K]; ring⟩)
    unfold SymT.ss; unfold Nat.ModEq at h3 hc2
    rw [h3, Nat.add_mul_mod_self_left, hc2, Nat.mod_eq_of_lt (by omega)]

end SymC

namespace SymT
open SymC

/-- **Every type occurs.** For 1 ≤ ℓ ≤ k and w < ℓ coprime to ℓ there is n in [K, 2K) with at least
⌊k/ℓ⌋ cycles, of length ℓ and winding ≡ w (mod ℓ). -/
theorem exists_type (k l w : ℕ) (hk : Odd k) (hl : 1 ≤ l) (hlk : l ≤ k) (hw : w < l)
    (hc : Nat.Coprime l w) :
    ∃ n, k * k + k ≤ n ∧ n < 2 * (k * k + k) ∧ k / l ≤ NN n k ∧
      ∃ j0 ∈ Pset (rr n k) (ss n k) k, Function.minimalPeriod (Tg (rr n k) (ss n k) k) j0 = l ∧
        wind (rr n k) (ss n k) k j0 % l = w := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨n, h1, h2, hr, hs⟩ := crt_n hk1 (rC_lt hl hlk hw hc) (sC_le (k := k) (w := w) hl)
  refine ⟨n, h1, h2, ?_, 0, ?_, ?_, ?_⟩
  · rw [NN_R n k (by nlinarith) hk, hr, hs]; exact R_ge hl hlk hw hc
  · rw [hr, hs]
    have := blk_P hl hlk hw hc (show 0 < l by omega) (show 0 < k / l by have := f_pos hl hlk hw hc; omega)
    simpa [BB] using this
  · rw [hr, hs]; exact per_blk hl hlk hw hc (show 0 < k / l by have := f_pos hl hlk hw hc; omega)
  · rw [hr, hs]; exact wind_mod hl hlk hw hc

end SymT
/-! # Extension: the type (cycle length, winding mod length) is constant along a run -/

namespace SymC

lemma ee_shift {r s k y : ℕ} (hr : r < k) (hs : s ≤ k) (hy : y + 1 < k) (hT : Tg r s k y + 1 < k) :
    ee ((r + 1) % k) ((s + 1) % (k + 1)) k (y + 1) =
      ee r s k y + (if r + 1 = k then 1 else 0) - (if s = k then 1 else 0) := by
  have hr' : (r + 1) % k < k := Nat.mod_lt _ (by omega)
  have hs' : (s + 1) % (k + 1) ≤ k := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  have A := F_step hr hs (show y < k by omega)
  have B := F_nat (s := s) hr (show y < k by omega)
  have A' := F_step hr' hs' hy
  have B' := F_nat (s := (s + 1) % (k + 1)) hr' hy
  rw [SymT.Tg_shift hr hs hy hT] at A'
  have key : ((k : ℤ) + 1) * ee ((r + 1) % k) ((s + 1) % (k + 1)) k (y + 1) =
      ((k : ℤ) + 1) * (ee r s k y + (if r + 1 = k then 1 else 0) - (if s = k then 1 else 0)) := by
    rcases Nat.lt_or_ge (r + 1) k with h1 | h1 <;> rcases Nat.lt_or_ge s k with h2 | h2
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)] at A' B' ⊢
      rw [if_neg (by omega), if_neg (by omega)]
      by_cases h3 : y < r
      · rw [if_pos h3] at B; rw [if_pos (by omega)] at B'; push_cast at *; linarith
      · rw [if_neg h3] at B; rw [if_neg (by omega)] at B'; push_cast at *; linarith
    · rw [Nat.mod_eq_of_lt h1, show s + 1 = k + 1 by omega, Nat.mod_self] at A' B' ⊢
      rw [if_neg (by omega), if_pos (by omega)]
      have hsk : s = k := by omega
      subst hsk
      by_cases h3 : y < r
      · rw [if_pos h3] at B; rw [if_pos (by omega)] at B'; push_cast at *; linarith
      · rw [if_neg h3] at B; rw [if_neg (by omega)] at B'; push_cast at *; linarith
    · rw [show r + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at A' B' ⊢
      rw [if_pos (by omega), if_neg (by omega)]
      have hrk : r = k - 1 := by omega
      rw [if_pos (by omega)] at B; rw [if_neg (by omega)] at B'
      have e1 : (r : ℤ) = k - 1 := by omega
      push_cast at *; linarith
    · rw [show r + 1 = k by omega, Nat.mod_self, show s + 1 = k + 1 by omega, Nat.mod_self] at A' B' ⊢
      rw [if_pos (by omega), if_pos (by omega)]
      have hrk : r = k - 1 := by omega
      have hsk : s = k := by omega
      rw [if_pos (by omega)] at B; rw [if_neg (by omega)] at B'
      have e1 : (r : ℤ) = k - 1 := by omega
      have e2 : (s : ℤ) = k := by omega
      push_cast at *; linarith
  exact mul_left_cancel₀ (by positivity) key

lemma coprime_mod {l : ℕ} {w : ℤ} (hl : 0 < l) (h : Nat.Coprime l w.natAbs) :
    Nat.Coprime l (w % (l : ℤ)).toNat := by
  have h0 : 0 ≤ w % (l : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hl.ne')
  have e : (((w % (l : ℤ)).toNat : ℕ) : ℤ) = w % (l : ℤ) := Int.toNat_of_nonneg h0
  unfold Nat.Coprime at *
  calc Nat.gcd l (w % (l : ℤ)).toNat = Int.gcd (l : ℤ) (((w % (l : ℤ)).toNat : ℕ) : ℤ) :=
        (Int.gcd_natCast_natCast _ _).symm
    _ = Int.gcd (l : ℤ) (w % (l : ℤ)) := by rw [e]
    _ = Int.gcd w (l : ℤ) := by rw [Int.gcd_comm, Int.gcd_emod]
    _ = Nat.gcd l w.natAbs := by rw [Int.gcd_comm]; rfl
    _ = 1 := h

end SymC

namespace SymT
open SymC

theorem wind_step (n k : ℕ) (hk : 1 ≤ k) {j : ℕ} (hj : j ∈ Pset (rr n k) (ss n k) k)
    (hav : ∀ i, (Tg (rr n k) (ss n k) k)^[i] j ≠ k - 1) :
    wind (rr (n + 1) k) (ss (n + 1) k) k (j + 1) = wind (rr n k) (ss n k) k j +
      Function.minimalPeriod (Tg (rr n k) (ss n k) k) j *
        ((if rr n k + 1 = k then 1 else 0) - (if ss n k = k then 1 else 0)) := by
  have hr : rr n k < k := rr_lt hk
  have hs : ss n k ≤ k := ss_le
  have hlt : ∀ i, (Tg (rr n k) (ss n k) k)^[i] j + 1 < k := by
    intro i
    have h1 : (Tg (rr n k) (ss n k) k)^[i] j < k := mem_Pset_lt hr hs hj i
    have h2 := hav i
    omega
  have hit : ∀ i, (Tg (rr (n + 1) k) (ss (n + 1) k) k)^[i] (j + 1) = (Tg (rr n k) (ss n k) k)^[i] j + 1 := by
    intro i; induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, rr_succ, ss_succ]
      apply Tg_shift hr hs (hlt i)
      rw [← Function.iterate_succ_apply' (Tg (rr n k) (ss n k) k)]; exact hlt (i + 1)
  have hper := (lemmaC n k hk hj hav).2.1
  unfold wind
  rw [hper]
  have hterm : ∀ i ∈ range (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j),
      ee (rr (n + 1) k) (ss (n + 1) k) k ((Tg (rr (n + 1) k) (ss (n + 1) k) k)^[i] (j + 1)) =
        ee (rr n k) (ss n k) k ((Tg (rr n k) (ss n k) k)^[i] j) +
          ((if rr n k + 1 = k then 1 else 0) - (if ss n k = k then 1 else 0)) := by
    intro i _
    rw [hit, rr_succ, ss_succ, ee_shift hr hs (hlt i)]
    · ring
    · rw [← Function.iterate_succ_apply' (Tg (rr n k) (ss n k) k)]; exact hlt (i + 1)
  rw [Finset.sum_congr rfl hterm, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]

open Classical in
noncomputable def jP (n k : ℕ) : ℕ :=
  if h : (Pset (rr n k) (ss n k) k).Nonempty then (Pset (rr n k) (ss n k) k).min' h else 0

/-- the type of n: the common cycle length and the winding mod that length -/
noncomputable def typ (n k : ℕ) : ℕ × ℕ :=
  (Function.minimalPeriod (Tg (rr n k) (ss n k) k) (jP n k),
    (wind (rr n k) (ss n k) k (jP n k) %
      (Function.minimalPeriod (Tg (rr n k) (ss n k) k) (jP n k) : ℤ)).toNat)

lemma typ_any (n k : ℕ) (hk : 1 ≤ k) {j : ℕ} (hj : j ∈ Pset (rr n k) (ss n k) k) :
    typ n k = (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j,
      (wind (rr n k) (ss n k) k j % (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j : ℤ)).toNat) := by
  have hr : rr n k < k := rr_lt hk
  have hs : ss n k ≤ k := ss_le
  have hne : (Pset (rr n k) (ss n k) k).Nonempty := ⟨j, hj⟩
  have hjP : jP n k ∈ Pset (rr n k) (ss n k) k := by
    unfold jP; rw [dif_pos hne]; exact min'_mem _ _
  have h0 : ∀ {x}, x ∈ Pset (rr n k) (ss n k) k → x < k := fun hx => by
    have := mem_Pset_lt hr hs hx 0; simpa using this
  obtain ⟨e1, e2⟩ := same_period hr hs (h0 hjP) (h0 hj) (mem_Pset_lt hr hs hjP) (mem_Pset_lt hr hs hj)
  unfold typ; rw [e1, e2]

lemma typ_step (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) (h1 : 1 ≤ NN n k) (h2 : 1 ≤ NN (n + 1) k) :
    typ (n + 1) k = typ n k := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  obtain ⟨j, hj, hav⟩ := survivor n k hn hk h1 h2
  obtain ⟨hP, hper, -⟩ := lemmaC n k hk1 hj hav
  rw [typ_any (n + 1) k hk1 hP, typ_any n k hk1 hj, wind_step n k hk1 hj hav, hper,
    Int.add_mul_emod_self_left]

lemma typ_mem (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) (h1 : 1 ≤ NN n k) :
    1 ≤ (typ n k).1 ∧ (typ n k).1 ≤ k ∧ (typ n k).2 < (typ n k).1 ∧
      Nat.Coprime (typ n k).1 (typ n k).2 := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have hr : rr n k < k := rr_lt hk1
  have hs : ss n k ≤ k := ss_le
  obtain ⟨j, hj⟩ := P_ne n k hn hk h1
  rw [typ_any n k hk1 hj]
  have hjk : j < k := by have := mem_Pset_lt hr hs hj 0; simpa using this
  have hp := per_pos hr hs hjk.le
  have cP := card_P_eq hr hs hj
  have cS := card_Pset hr hs
  have hpk := per_pos hr hs (le_refl k) (r := rr n k) (s := ss n k)
  have hR : 1 ≤ (Rset (rr n k) (ss n k) k).card := by rw [← NN_R n k hn hk]; exact h1
  refine ⟨hp, ?_, ?_, coprime_mod hp (wind_coprime hr hs hjk (mem_Pset_lt hr hs hj))⟩
  · have : Function.minimalPeriod (Tg (rr n k) (ss n k) k) j ≤ (Pset (rr n k) (ss n k) k).card := by
      rw [cP]; exact Nat.le_mul_of_pos_right _ hR
    omega
  · have h0 := Int.emod_nonneg (wind (rr n k) (ss n k) k j) (show ((Function.minimalPeriod (Tg (rr n k) (ss n k) k) j : ℕ) : ℤ) ≠ 0 by exact_mod_cast hp.ne')
    have h1 := Int.emod_lt_of_pos (wind (rr n k) (ss n k) k j) (show (0 : ℤ) < (Function.minimalPeriod (Tg (rr n k) (ss n k) k) j : ℕ) by exact_mod_cast hp)
    omega

end SymT
/-! # Extension: counting runs over one period (Conjecture 6.6, peak heights and the φ count) -/

namespace SymT
open SymC

lemma NN_step (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) :
    NN (n + 1) k + 1 = NN n k ∨ NN (n + 1) k = NN n k + 1 := by
  by_cases h : k - 1 ∈ Pset (rr n k) (ss n k) k
  · exact Or.inl ((dN n k hn hk).1 h)
  · exact Or.inr ((dN n k hn hk).2 h)

lemma lip (n k d : ℕ) (hn : 1 ≤ n) (hk : Odd k) :
    NN (n + d) k ≤ NN n k + d ∧ NN n k ≤ NN (n + d) k + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := NN_step (n + d) k (by omega) hk
    rw [← add_assoc]; omega

lemma lipd (x y k : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hk : Odd k) :
    NN x k ≤ NN y k + ((x - y) + (y - x)) := by
  rcases le_total x y with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := (lip x k d hx hk).2; omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := (lip y k d hy hk).1; omega

lemma rr_addK (n k : ℕ) : rr (n + (k * k + k)) k = rr n k := by
  unfold rr; rw [show n + (k * k + k) + k = (n + k) + k * (k + 1) by ring, Nat.add_mul_mod_self_left]

lemma ss_addK (n k : ℕ) : ss (n + (k * k + k)) k = ss n k := by
  unfold ss; rw [show n + (k * k + k) + k = (n + k) + (k + 1) * k by ring, Nat.add_mul_mod_self_left]

lemma NN_addK (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) : NN (n + (k * k + k)) k = NN n k := by
  rw [NN_R _ _ (by omega) hk, NN_R n k hn hk, rr_addK, ss_addK]

lemma typ_addK (n k : ℕ) : typ (n + (k * k + k)) k = typ n k := by
  unfold typ jP; simp only [rr_addK, ss_addK]

lemma NN_K (k : ℕ) (hk : Odd k) : NN (k * k + k) k = 0 := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  rw [NN_R _ _ (by nlinarith) hk]
  have h1 : rr (k * k + k) k = 0 := by
    unfold rr; rw [show k * k + k + k = 0 + k * (k + 2) by ring, Nat.add_mul_mod_self_left]; simp
  have h2 : ss (k * k + k) k = k := by
    unfold ss; rw [show k * k + k + k = k + (k + 1) * k by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]; unfold Rset; rw [Pset_zero k hk1]; rfl

lemma NN_2K (k : ℕ) (hk : Odd k) : NN (2 * (k * k + k)) k = 0 := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  rw [two_mul, NN_addK _ _ (by nlinarith) hk, NN_K k hk]

lemma window (x k : ℕ) (hk : Odd k) (h1 : k * k + k ≤ x) (h2 : x ≤ 2 * (k * k + k)) :
    NN x k + (k * k + k) ≤ x ∧ x + NN x k ≤ 2 * (k * k + k) := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have hK : 2 ≤ k * k + k := by nlinarith
  have a := lipd x (k * k + k) k (by omega) (by omega) hk
  have b := lipd x (2 * (k * k + k)) k (by omega) (by omega) hk
  rw [NN_K k hk] at a; rw [NN_2K k hk] at b; omega

lemma typ_const (k a : ℕ) (hk : Odd k) (ha : 1 ≤ a) :
    ∀ d, (∀ y, a ≤ y → y ≤ a + d → 1 ≤ NN y k) → typ (a + d) k = typ a k := by
  intro d; induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro h
    rw [← add_assoc, typ_step (a + d) k (by omega) hk (h _ (by omega) (by omega)) (h _ (by omega) (by omega)),
      ih (fun y h1 h2 => h y h1 (by omega))]

lemma typ_const' (k a b : ℕ) (hk : Odd k) (ha : 1 ≤ a) (hab : a ≤ b)
    (h : ∀ y, a ≤ y → y ≤ b → 1 ≤ NN y k) : typ b k = typ a k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact typ_const k a hk ha d h

/-- the type of the step from n to n+1 -/
noncomputable def st (n k : ℕ) : ℕ × ℕ := if 1 ≤ NN n k then typ n k else typ (n + 1) k

lemma st_interval (x n k : ℕ) (hk : Odd k) (hx : 1 ≤ x - NN x k)
    (h1 : x - NN x k ≤ n) (h2 : n < x + NN x k) : st n k = typ x k := by
  have hint : ∀ y, x - NN x k + 1 ≤ y → y + 1 ≤ x + NN x k → 1 ≤ NN y k := by
    intro y hy1 hy2
    have := lipd x y k (by omega) (by omega) hk
    omega
  unfold st
  split_ifs with hN
  · rcases le_total n x with h | h
    · refine (typ_const' k n x hk (by omega) h (fun y hy1 hy2 => ?_)).symm
      rcases Nat.eq_or_lt_of_le hy1 with e | e
      · rw [← e]; exact hN
      · exact hint y (by omega) (by omega)
    · exact typ_const' k x n hk (by omega) h (fun y hy1 hy2 => hint y (by omega) (by omega))
  · have hn : n = x - NN x k := by
      by_contra hc
      exact hN (hint n (by omega) (by omega))
    refine (typ_const' k (n + 1) x hk (by omega) (by omega) (fun y hy1 hy2 => hint y (by omega) (by omega))).symm

/-- the admissible types (ℓ, w): 1 ≤ ℓ ≤ k, 0 ≤ w < ℓ, gcd(ℓ, w) = 1 -/
def Typs (k : ℕ) : Finset (ℕ × ℕ) :=
  ((range (k + 1)) ×ˢ (range (k + 1))).filter (fun t => 1 ≤ t.1 ∧ t.2 < t.1 ∧ Nat.Coprime t.1 t.2)

lemma mem_Typs {k : ℕ} {t : ℕ × ℕ} :
    t ∈ Typs k ↔ t.1 ≤ k ∧ 1 ≤ t.1 ∧ t.2 < t.1 ∧ Nat.Coprime t.1 t.2 := by
  unfold Typs; simp only [mem_filter, mem_product, mem_range]; omega

lemma st_mem (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) : st n k ∈ Typs k := by
  unfold st
  split_ifs with h
  · have := typ_mem n k hn hk h; exact mem_Typs.mpr ⟨this.2.1, this.1, this.2.2.1, this.2.2.2⟩
  · have h' : 1 ≤ NN (n + 1) k := by have := NN_step n k hn hk; omega
    have := typ_mem (n + 1) k (by omega) hk h'
    exact mem_Typs.mpr ⟨this.2.1, this.1, this.2.2.1, this.2.2.2⟩

lemma sum_Typs (k : ℕ) (g : ℕ → ℕ) : ∑ t ∈ Typs k, g t.1 = ∑ l ∈ range (k + 1), Nat.totient l * g l := by
  unfold Typs
  rw [Finset.sum_filter, Finset.sum_product]
  refine sum_congr rfl (fun l hl => ?_)
  dsimp only
  rw [← Finset.sum_filter, sum_const, smul_eq_mul, Nat.totient_eq_card_coprime]
  congr 1
  congr 1
  ext w
  simp only [mem_filter, mem_range] at hl ⊢
  constructor
  · rintro ⟨_, _, h2, h3⟩; exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨by omega, by omega, h2, h3⟩

lemma sum_Ioc_id (k : ℕ) : (∑ x ∈ Ioc 0 k, x) * 2 = k * k + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_Ioc_succ_top (by omega), add_mul, ih]; ring

lemma tot_id (k : ℕ) : ∑ l ∈ range (k + 1), Nat.totient l * (2 * (k / l)) = k * k + k := by
  have h : ∑ l ∈ range (k + 1), Nat.totient l * (k / l) = ∑ x ∈ Ioc 0 k, x := by
    have e1 : ∀ l ∈ range (k + 1), Nat.totient l * (k / l) =
        ∑ x ∈ Ioc 0 k, (if l ∣ x then Nat.totient l else 0) := by
      intro l _
      rw [← Nat.Ioc_filter_dvd_card_eq_div k l, ← Finset.sum_filter, sum_const, smul_eq_mul, mul_comm]
    rw [sum_congr rfl e1, Finset.sum_comm]
    refine sum_congr rfl (fun x hx => ?_)
    rw [← Finset.sum_filter]
    have hx' := mem_Ioc.mp hx
    have : (range (k + 1)).filter (fun l => l ∣ x) = x.divisors := by
      ext l; simp only [mem_filter, mem_range, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, _⟩; exact ⟨by have := Nat.le_of_dvd (by omega) h; omega, h⟩
    rw [this, Nat.sum_totient]
  have e2 : ∀ l ∈ range (k + 1), Nat.totient l * (2 * (k / l)) = Nat.totient l * (k / l) * 2 := by
    intro l _; ring
  rw [sum_congr rfl e2, ← Finset.sum_mul, h, sum_Ioc_id]

lemma count_tri (m f z : ℕ) (hz : 1 ≤ z) (hmf : f ≤ m) :
    ((Ico (m - f) (m + f)).filter (fun n => f - ((n - m) + (m - n)) = z)).card =
      (if z ≤ f then 1 else 0) + (if z < f then 1 else 0) := by
  rcases lt_trichotomy z f with h | h | h
  · rw [if_pos h.le, if_pos h]
    have : (Ico (m - f) (m + f)).filter (fun n => f - ((n - m) + (m - n)) = z) =
        {m - (f - z), m + (f - z)} := by
      ext n; simp only [mem_filter, mem_Ico, mem_insert, mem_singleton]; omega
    rw [this, Finset.card_pair (by omega)]
  · rw [if_pos h.le, if_neg (by omega)]
    have : (Ico (m - f) (m + f)).filter (fun n => f - ((n - m) + (m - n)) = z) = {m} := by
      ext n; simp only [mem_filter, mem_Ico, mem_singleton]; omega
    rw [this, card_singleton]
  · rw [if_neg (by omega), if_neg (by omega), Finset.card_eq_zero, filter_eq_empty_iff]
    intro n _; omega

end SymT
/-! # Extension: Conjecture 6.6 in full -/

namespace SymT
open SymC

lemma oc_typ (n k : ℕ) (hn : 1 ≤ n) (hk : Odd k) (h1 : 1 ≤ NN n k) :
    (∃ L, Odd L ∧ GCycle n k L) ↔ Odd (typ n k).1 := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  rw [OC_iff n k hn hk1]
  constructor
  · rintro ⟨j, hj, ho⟩; rw [typ_any n k hk1 hj]; exact ho
  · intro ho
    obtain ⟨j, hj⟩ := P_ne n k hn hk h1
    rw [typ_any n k hk1 hj] at ho
    exact ⟨j, hj, ho⟩

lemma rep_exists (k : ℕ) (hk : Odd k) (t : ℕ × ℕ) (ht : t ∈ Typs k) :
    ∃ m, k * k + k ≤ m ∧ m < 2 * (k * k + k) ∧ k / t.1 ≤ NN m k ∧ typ m k = t := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  obtain ⟨h0, h1, h2, h3⟩ := mem_Typs.mp ht
  obtain ⟨m, hm1, hm2, hm3, j0, hj0, hper, hw⟩ := exists_type k t.1 t.2 hk h1 h0 h2 h3
  refine ⟨m, hm1, hm2, hm3, ?_⟩
  rw [typ_any m k hk1 hj0, hper, hw]
  simp

/-- **Theorem T, parts 2 and 3, counted over one period.** For z ≥ 1, the number of n in
[K, 2K) (K = k² + k) with N(n,k) = z whose cycles have odd length is
Σ_{ℓ ≤ k odd} φ(ℓ) ([z ≤ ⌊k/ℓ⌋] + [z < ⌊k/ℓ⌋]). -/
theorem count_main (k z : ℕ) (hk : Odd k) (hz : 1 ≤ z) :
    ((Ico (k * k + k) (2 * (k * k + k))).filter (fun n => NN n k = z ∧ Odd (typ n k).1)).card =
      ∑ l ∈ range (k + 1), Nat.totient l *
        (if Odd l then (if z ≤ k / l then 1 else 0) + (if z < k / l then 1 else 0) else 0) := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have hK : 2 ≤ k * k + k := by nlinarith
  have hKk : k ≤ k * k + k := by nlinarith
  have hst : ∀ n ∈ Ico (k * k + k) (2 * (k * k + k)), st n k ∈ Typs k :=
    fun n hn => st_mem n k (by have := (mem_Ico.mp hn).1; omega) hk
  have hsubx : ∀ x, k * k + k ≤ x → x ≤ 2 * (k * k + k) → ∀ g ≤ NN x k,
      Ico (x - g) (x + g) ⊆ (Ico (k * k + k) (2 * (k * k + k))).filter (fun n => st n k = typ x k) := by
    intro x h1 h2 g hg n hn
    have hw := window x k hk h1 h2
    have hn' := mem_Ico.mp hn
    rw [mem_filter, mem_Ico]
    exact ⟨⟨by omega, by omega⟩, st_interval x n k hk (by omega) (by omega) (by omega)⟩
  choose! m hm1 hm2 hmf hmt using rep_exists k hk
  have hsub : ∀ t ∈ Typs k, ∀ g ≤ NN (m t) k,
      Ico (m t - g) (m t + g) ⊆ (Ico (k * k + k) (2 * (k * k + k))).filter (fun n => st n k = t) := by
    intro t ht g hg
    have := hsubx (m t) (hm1 t ht) (hm2 t ht).le g hg
    rwa [hmt t ht] at this
  have hfk : ∀ t ∈ Typs k, k / t.1 ≤ k := fun t _ => Nat.div_le_self _ _
  have hge : ∀ t ∈ Typs k, 2 * (k / t.1) ≤
      ((Ico (k * k + k) (2 * (k * k + k))).filter (fun n => st n k = t)).card := by
    intro t ht
    have := card_le_card (hsub t ht _ (hmf t ht))
    rw [Nat.card_Ico] at this
    have := hm1 t ht; have := hfk t ht
    omega
  have hsum : ∑ t ∈ Typs k, ((Ico (k * k + k) (2 * (k * k + k))).filter (fun n => st n k = t)).card =
      k * k + k := by
    rw [← card_eq_sum_card_fiberwise hst, Nat.card_Ico]; omega
  have hsum2 : ∑ t ∈ Typs k, 2 * (k / t.1) = k * k + k := by
    rw [sum_Typs k (fun l => 2 * (k / l)), tot_id]
  have heq := (sum_eq_sum_iff_of_le hge).mp (by rw [hsum, hsum2])
  have hF : ∀ t ∈ Typs k, (Ico (k * k + k) (2 * (k * k + k))).filter (fun n => st n k = t) =
      Ico (m t - k / t.1) (m t + k / t.1) := by
    intro t ht
    refine (eq_of_subset_of_card_le (hsub t ht _ (hmf t ht)) ?_).symm
    rw [← heq t ht, Nat.card_Ico]
    have := hm1 t ht; have := hfk t ht
    omega
  have hval : ∀ t ∈ Typs k, ∀ n ∈ Ico (m t - k / t.1) (m t + k / t.1),
      NN n k = k / t.1 - ((n - m t) + (m t - n)) := by
    intro t ht n hn
    have hnF : n ∈ (Ico (k * k + k) (2 * (k * k + k))).filter (fun n => st n k = t) := by
      rw [hF t ht]; exact hn
    rw [mem_filter, mem_Ico] at hnF
    have hmK := hm1 t ht
    have hl := lipd (m t) n k (by omega) (by omega) hk
    have hNm : NN (m t) k = k / t.1 := by
      have h1 := hmf t ht
      have := card_le_card (hsub t ht _ le_rfl)
      rw [Nat.card_Ico, ← heq t ht] at this
      have := (window (m t) k hk hmK (hm2 t ht).le)
      omega
    rcases Nat.eq_zero_or_pos (NN n k) with h0 | hpos
    · omega
    · have htn : typ n k = t := by
        have := hnF.2; unfold st at this; rwa [if_pos (show 1 ≤ NN n k by omega)] at this
      have hs := hsubx n (by omega) (by omega) (NN n k) le_rfl
      rw [htn, hF t ht] at hs
      have a1 := mem_Ico.mp (hs (mem_Ico.mpr ⟨le_rfl, by omega⟩ : n - NN n k ∈ Ico (n - NN n k) (n + NN n k)))
      have a2 := mem_Ico.mp (hs (mem_Ico.mpr ⟨by omega, by omega⟩ : n + NN n k - 1 ∈ Ico (n - NN n k) (n + NN n k)))
      have := window n k hk (by omega) (by omega)
      omega
  have hfib := card_eq_sum_card_fiberwise (f := fun n => st n k) (t := Typs k)
    (s := (Ico (k * k + k) (2 * (k * k + k))).filter (fun n => NN n k = z ∧ Odd (typ n k).1))
    (fun n hn => hst n (mem_filter.mp hn).1)
  rw [hfib, ← sum_Typs k (fun l =>
    if Odd l then (if z ≤ k / l then 1 else 0) + (if z < k / l then 1 else 0) else 0)]
  refine sum_congr rfl (fun t ht => ?_)
  have hmK := hm1 t ht
  have hset : ((Ico (k * k + k) (2 * (k * k + k))).filter (fun n => NN n k = z ∧ Odd (typ n k).1)).filter
      (fun n => st n k = t) = (Ico (m t - k / t.1) (m t + k / t.1)).filter
        (fun n => k / t.1 - ((n - m t) + (m t - n)) = z ∧ Odd t.1) := by
    ext n
    rw [filter_filter, mem_filter, mem_filter, ← hF t ht, mem_filter]
    constructor
    · rintro ⟨hn, ⟨hz', ho⟩, hs⟩
      have hnI : n ∈ Ico (m t - k / t.1) (m t + k / t.1) := by
        rw [← hF t ht, mem_filter]; exact ⟨hn, hs⟩
      have htn : typ n k = t := by unfold st at hs; rwa [if_pos (by omega)] at hs
      refine ⟨⟨hn, hs⟩, ?_, htn ▸ ho⟩
      rw [← hval t ht n hnI]; exact hz'
    · rintro ⟨⟨hn, hs⟩, hz', ho⟩
      have hnI : n ∈ Ico (m t - k / t.1) (m t + k / t.1) := by
        rw [← hF t ht, mem_filter]; exact ⟨hn, hs⟩
      have hN : NN n k = z := by rw [hval t ht n hnI]; exact hz'
      have htn : typ n k = t := by unfold st at hs; rwa [if_pos (by omega)] at hs
      exact ⟨hn, ⟨hN, htn ▸ ho⟩, hs⟩
  rw [hset]
  by_cases ho : Odd t.1
  · rw [if_pos ho]
    have : (Ico (m t - k / t.1) (m t + k / t.1)).filter
        (fun n => k / t.1 - ((n - m t) + (m t - n)) = z ∧ Odd t.1) =
        (Ico (m t - k / t.1) (m t + k / t.1)).filter (fun n => k / t.1 - ((n - m t) + (m t - n)) = z) :=
      filter_congr (fun n _ => by simp [ho])
    rw [this, count_tri (m t) (k / t.1) z hz (by have := hfk t ht; omega)]
  · rw [if_neg ho, Finset.card_eq_zero, filter_eq_empty_iff]
    intro n _ h; exact ho h.2

open Classical in
/-- the count over [0, K) used by `W_reduction`, in closed form -/
theorem count_range (k z : ℕ) (hk : Odd k) (hz : 1 ≤ z) :
    ((range (k * k + k)).filter (fun n => NN n k = z ∧ ∃ L, Odd L ∧ GCycle n k L)).card =
      ∑ q ∈ (range (k + 1)).filter (fun q => Odd q ∧ q ≤ k / z), Nat.totient q +
      ∑ q ∈ (range (k + 1)).filter (fun q => Odd q ∧ q ≤ k / (z + 1)), Nat.totient q := by
  have hk1 : 1 ≤ k := by obtain ⟨c, hc⟩ := hk; omega
  have hshift : ((range (k * k + k)).filter (fun n => NN n k = z ∧ ∃ L, Odd L ∧ GCycle n k L)).card =
      ((Ico (k * k + k) (2 * (k * k + k))).filter (fun n => NN n k = z ∧ Odd (typ n k).1)).card := by
    rw [card_filter, card_filter, sum_Ico_eq_sum_range, show 2 * (k * k + k) - (k * k + k) = k * k + k by omega]
    refine sum_congr rfl (fun n _ => ?_)
    rw [add_comm (k * k + k) n, typ_addK]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [zero_add, NN_K k hk, NN_zero_n]
      rw [if_neg (by omega), if_neg (by omega)]
    · rw [NN_addK n k hn hk]
      by_cases hN : NN n k = z
      · simp only [oc_typ n k hn hk (by omega)]
      · rw [if_neg (fun h => hN h.1), if_neg (fun h => hN h.1)]
  rw [hshift, count_main k z hk hz, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl (fun q hq => ?_)
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · simp
  have e1 : z ≤ k / q ↔ q ≤ k / z := by
    rw [Nat.le_div_iff_mul_le hq0, Nat.le_div_iff_mul_le (by omega), mul_comm]
  have e2 : z < k / q ↔ q ≤ k / (z + 1) := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hq0, Nat.le_div_iff_mul_le (by omega), mul_comm]
  by_cases ho : Odd q
  · rw [if_pos ho]
    by_cases h1 : q ≤ k / z <;> by_cases h2 : q ≤ k / (z + 1) <;>
      simp only [ho, h1, h2, true_and, if_true, if_false, e1.mpr, e2.mpr, e1, e2] <;> ring
  · simp [ho]

open Classical in
/-- **Conjecture 6.6 (z ≥ 2)** of Evans–Greene–Van Veen, for every odd k:
W_z(k) = Σ_{q ≤ k/z, q odd} φ(q) + Σ_{q ≤ k/(z+1), q odd} φ(q), where W_z(k) is the number of
n ∈ [0, 2(k²+k)) with N(n,k) = z. -/
theorem conjecture_6_6 (k z : ℕ) (hk : Odd k) (hz : 2 ≤ z) :
    ((range (2 * (k * k + k))).filter (fun n => N0 n k = z)).card =
      ∑ q ∈ (range (k + 1)).filter (fun q => Odd q ∧ q ≤ k / z), Nat.totient q +
      ∑ q ∈ (range (k + 1)).filter (fun q => Odd q ∧ q ≤ k / (z + 1)), Nat.totient q := by
  rw [W_reduction k z hk hz]
  convert count_range k z hk (by omega)

open Classical in
/-- **Conjecture 6.6 (z = 1)**: the skew part W″₁(k) of W₁(k) (nullity 1 with a skew null vector)
equals Σ_{q ≤ k, q odd} φ(q) + Σ_{q ≤ k/2, q odd} φ(q), so W₁(k) = W′₁(k) + that sum. -/
theorem conjecture_6_6_one (k : ℕ) (hk : Odd k) :
    ((range (2 * (k * k + k))).filter (fun n => N0 n k = 1 ∧
        ∃ v : Fin n → ℚ, v ≠ 0 ∧ (∀ i : Fin n, v (Fin.rev i) = - v i) ∧ Smat n k *ᵥ v = 0)).card =
      ∑ q ∈ (range (k + 1)).filter (fun q => Odd q ∧ q ≤ k), Nat.totient q +
      ∑ q ∈ (range (k + 1)).filter (fun q => Odd q ∧ q ≤ k / 2), Nat.totient q := by
  rw [W1skew_reduction k hk]
  have := count_range k 1 hk le_rfl
  simp only [Nat.div_one, show (1 : ℕ) + 1 = 2 from rfl] at this
  convert this

end SymT

#print axioms SymT.conjecture_6_1
#print axioms SymT.conjecture_6_2
#print axioms SymT.conjecture_6_4
#print axioms SymT.conjecture_6_5
#print axioms SymT.conjecture_6_6
#print axioms SymT.conjecture_6_6_one
#print axioms SymT.count_main
#print axioms SymT.W_reduction
#print axioms SymT.W1skew_reduction
#print axioms SymT.dN
#print axioms SymT.lemmaE
#print axioms SymT.lemmaC
