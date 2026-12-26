import Mathlib

/-!
# Sylvester matrices whose inverse is again a Sylvester matrix

AI-assisted proof (Claude)

Question of Mariot, Gadouleau, Formenti and Leporati (arXiv 1906.08249). `SylInv.main`: over any field,
for `f, g` of degree `n ≥ 1`, the matrix `Syl(f,g)` has an inverse of the form `Syl(f',g')` with
`deg f', deg g' ≤ n` iff `f = a + b xⁿ`, `g = c + d xⁿ` with `ad - bc ≠ 0`. `SylInv.count`: over a finite field with
`q` elements there are `(q-1)³(q-2)` pairs with all of `f₀, fₙ, g₀, gₙ` nonzero.
-/
open Polynomial Finset
noncomputable section
namespace SylInv
variable {K : Type*} [Field K]

/-- the polynomial in row `r`: `x^r f` for `r < n`, and `x^(r-n) g` for `n ≤ r < 2n` -/
def row (n : ℕ) (f g : K[X]) (r : ℕ) : K[X] := if r < n then X ^ r * f else X ^ (r - n) * g

/-- the `2n × 2n` Sylvester matrix: row `r` lists the coefficients of `row n f g r` -/
def Syl (n : ℕ) (f g : K[X]) : Matrix (Fin (2 * n)) (Fin (2 * n)) K := fun r c => (row n f g r).coeff c

lemma row_deg (n : ℕ) {f g : K[X]} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) (r : ℕ) (hr : r < 2 * n) :
    (row n f g r).natDegree < 2 * n := by
  unfold row; split_ifs with h
  · have := natDegree_mul_le (p := X ^ r) (q := f); rw [natDegree_X_pow] at this; omega
  · have := natDegree_mul_le (p := X ^ (r - n)) (q := g); rw [natDegree_X_pow] at this; omega

/-- matrix identity in polynomial form -/
lemma mul_iff (n : ℕ) (f g : K[X]) {f' g' : K[X]} (hf : f'.natDegree ≤ n) (hg : g'.natDegree ≤ n) :
    Syl n f g * Syl n f' g' = 1 ↔ ∀ r < 2 * n, ∑ c ∈ range (2 * n), C ((row n f g r).coeff c) * row n f' g' c = X ^ r := by
  have key : ∀ r k : Fin (2 * n), (Syl n f g * Syl n f' g') r k = (∑ c ∈ range (2 * n), C ((row n f g r).coeff c) * row n f' g' c).coeff k := by
    intro r k
    rw [Matrix.mul_apply, finsetSum_coeff, ← Fin.sum_univ_eq_sum_range (fun c => (C ((row n f g r).coeff c) * row n f' g' c).coeff k)]
    simp [Syl]
  constructor
  · intro h r hr
    ext k
    by_cases hk : k < 2 * n
    · rw [← key ⟨r, hr⟩ ⟨k, hk⟩, h, Matrix.one_apply, coeff_X_pow]; simp [Fin.ext_iff, eq_comm]
    · rw [coeff_X_pow, if_neg (by omega), finsetSum_coeff]
      refine Finset.sum_eq_zero fun c hc => ?_
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := row n f' g' c), mul_zero]
      have := row_deg n hf hg c (Finset.mem_range.1 hc); omega
  · intro h
    ext r k
    rw [key, h r r.2, coeff_X_pow, Matrix.one_apply]; simp [Fin.ext_iff, eq_comm]

/-- middle coefficients vanish unless `g' = xⁿ f'` -/
lemma mid (n : ℕ) {h f' g' : K[X]} (hh : h.natDegree ≤ n) (s : ℕ)
    (E : ∀ r < n, ∑ c ∈ range (2 * n), C ((X ^ r * h).coeff c) * row n f' g' c = X ^ (s + r))
    (k : ℕ) (h1 : 1 ≤ k) (h2 : k < n) : C (h.coeff (n - k)) * (g' - X ^ n * f') = 0 := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have e1 := E (k + 1) h2
  have e0 := E k (by omega)
  obtain ⟨M, hM⟩ : ∃ M, 2 * n = M + 1 := ⟨2 * n - 1, by omega⟩
  rw [hM] at e0 e1
  rw [Finset.sum_range_succ'] at e1
  rw [Finset.sum_range_succ] at e0
  have z1 : (X ^ (k + 1) * h).coeff 0 = 0 := by simp [pow_succ]
  have z2 : (X ^ k * h).coeff M = 0 := by
    refine coeff_eq_zero_of_natDegree_lt ?_
    have := natDegree_mul_le (p := X ^ k) (q := h); rw [natDegree_X_pow] at this; omega
  rw [z1, C_0, zero_mul, add_zero] at e1
  rw [z2, C_0, zero_mul, add_zero] at e0
  have sh : ∀ c, (X ^ (k + 1) * h).coeff (c + 1) = (X ^ k * h).coeff c := by
    intro c; rw [show X ^ (k + 1) * h = X * (X ^ k * h) by ring, coeff_X_mul]
  have rs : ∀ c ∈ range M, C ((X ^ (k + 1) * h).coeff (c + 1)) * row n f' g' (c + 1) =
      X * (C ((X ^ k * h).coeff c) * row n f' g' c) + if c = n - 1 then C (h.coeff (n - (k + 1))) * (g' - X ^ n * f') else 0 := by
    intro c _
    rw [sh]
    split_ifs with hc
    · subst hc
      have : (X ^ k * h).coeff (n - 1) = h.coeff (n - (k + 1)) := by
        rw [coeff_X_pow_mul', if_pos (by omega)]; congr 1; omega
      rw [this]; unfold row
      rw [if_neg (by omega), if_pos (by omega), show n - 1 + 1 - n = 0 by omega]
      have : (X : K[X]) ^ n = X * X ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
      rw [this]; ring
    · unfold row
      by_cases h3 : c + 1 < n
      · rw [if_pos h3, if_pos (by omega)]; ring
      · rw [if_neg h3, if_neg (by omega), show c + 1 - n = (c - n) + 1 by omega]; ring
  rw [Finset.sum_congr rfl rs, Finset.sum_add_distrib, ← Finset.mul_sum, e0, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))] at e1
  have : X * X ^ (s + k) = (X : K[X]) ^ (s + (k + 1)) := by ring
  rw [this] at e1
  simpa using e1

lemma sum_all (n : ℕ) (h f' : K[X]) (hn : 1 ≤ n) (hh : h.natDegree ≤ n) :
    ∑ c ∈ range (2 * n), C (h.coeff c) * (X ^ c * f') = h * f' := by
  conv_rhs => rw [h.as_sum_range_C_mul_X_pow' (n := 2 * n) (by omega)]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma binom {n : ℕ} (hn : 1 ≤ n) {h : K[X]} (hh : h.natDegree ≤ n) (z : ∀ k, 1 ≤ k → k < n → h.coeff (n - k) = 0) :
    h = C (h.coeff 0) + C (h.coeff n) * X ^ n := by
  ext i
  rw [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [if_pos rfl, if_neg (by omega)]; simp
  · rw [if_neg (by omega), zero_add]
    rcases lt_trichotomy i n with h1 | rfl | h1
    · rw [if_neg (by omega), mul_zero]; have := z (n - i) (by omega) (by omega); rwa [show n - (n - i) = i by omega] at this
    · simp
    · rw [if_neg (by omega), mul_zero]; exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma binom_row (n : ℕ) (a b c d : K) (f' g' : K[X]) (hn : 1 ≤ n) (r : ℕ) (hr : r < 2 * n) :
    ∑ i ∈ range (2 * n), C ((row n (C a + C b * X ^ n) (C c + C d * X ^ n) r).coeff i) * row n f' g' i =
      if r < n then X ^ r * (C a * f' + C b * g') else X ^ (r - n) * (C c * f' + C d * g') := by
  have gen : ∀ (s : ℕ) (_ : s < n) (u v : K), ∑ i ∈ range (2 * n), C ((X ^ s * (C u + C v * X ^ n)).coeff i) * row n f' g' i = X ^ s * (C u * f' + C v * g') := by
    intro s hs u v
    have : ∀ i, C ((X ^ s * (C u + C v * X ^ n)).coeff i) * row n f' g' i = (if i = s then C u * row n f' g' i else 0) + (if i = n + s then C v * row n f' g' i else 0) := by
      intro i
      rw [show X ^ s * (C u + C v * X ^ n) = C u * X ^ s + C v * X ^ (n + s) by ring, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
      split_ifs <;> simp [add_mul]
    simp only [this]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega)), if_pos (Finset.mem_range.2 (by omega))]
    unfold row
    rw [if_pos hs, if_neg (by omega), Nat.add_sub_cancel_left]; ring
  split_ifs with h
  · have : ∀ F G : K[X], row n F G r = X ^ r * F := fun F G => by simp [row, h]
    rw [this]; exact gen r h a b
  · have : ∀ F G : K[X], row n F G r = X ^ (r - n) * G := fun F G => by simp [row, h]
    rw [this]; exact gen (r - n) (by omega) c d

/-- the explicit inverse -/
theorem inverse (n : ℕ) (hn : 1 ≤ n) (a b c d : K) (h : a * d - b * c ≠ 0) :
    Syl n (C a + C b * X ^ n) (C c + C d * X ^ n) *
      Syl n (C (d / (a * d - b * c)) + C (-b / (a * d - b * c)) * X ^ n) (C (-c / (a * d - b * c)) + C (a / (a * d - b * c)) * X ^ n) = 1 := by
  rw [mul_iff n _ _ (by compute_degree) (by compute_degree)]
  intro r hr
  rw [binom_row n _ _ _ _ _ _ hn r hr]
  have e1 : a * (d / (a * d - b * c)) + b * (-c / (a * d - b * c)) = 1 := by field_simp; try ring
  have e2 : a * (-b / (a * d - b * c)) + b * (a / (a * d - b * c)) = 0 := by field_simp; try ring
  have e3 : c * (d / (a * d - b * c)) + d * (-c / (a * d - b * c)) = 0 := by field_simp; try ring
  have e4 : c * (-b / (a * d - b * c)) + d * (a / (a * d - b * c)) = 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_one_iff_eq h]; ring
  have E1 := congrArg (C : K → K[X]) e1; have E2 := congrArg (C : K → K[X]) e2
  have E3 := congrArg (C : K → K[X]) e3; have E4 := congrArg (C : K → K[X]) e4
  simp only [C_add, C_mul, C_1, C_0] at E1 E2 E3 E4
  split_ifs with h1
  · linear_combination X ^ r * E1 + X ^ r * X ^ n * E2
  · have : (X : K[X]) ^ r = X ^ (r - n) * X ^ n := by rw [← pow_add]; congr 1; omega
    rw [this]
    linear_combination X ^ (r - n) * E3 + X ^ (r - n) * X ^ n * E4

/-- **Main theorem.** -/
theorem main (n : ℕ) (hn : 1 ≤ n) (f g : K[X]) (hf : f.natDegree = n) (hg : g.natDegree = n) :
    (∃ f' g' : K[X], f'.natDegree ≤ n ∧ g'.natDegree ≤ n ∧ Syl n f g * Syl n f' g' = 1) ↔
    ∃ a b c d : K, a * d - b * c ≠ 0 ∧ f = C a + C b * X ^ n ∧ g = C c + C d * X ^ n := by
  constructor
  · rintro ⟨f', g', h1, h2, h⟩
    rw [mul_iff n f g h1 h2] at h
    have Ef : ∀ r < n, ∑ c ∈ range (2 * n), C ((X ^ r * f).coeff c) * row n f' g' c = X ^ (0 + r) := by
      intro r hr; have := h r (by omega); rw [zero_add]
      simpa only [row, if_pos hr] using this
    have Eg : ∀ r < n, ∑ c ∈ range (2 * n), C ((X ^ r * g).coeff c) * row n f' g' c = X ^ (n + r) := by
      intro r hr; have := h (n + r) (by omega)
      rw [show row n f g (n + r) = X ^ r * g by unfold row; rw [if_neg (by omega), Nat.add_sub_cancel_left]] at this
      exact this
    have hw : g' - X ^ n * f' ≠ 0 := by
      intro h0
      have h0 : g' = X ^ n * f' := sub_eq_zero.1 h0
      have e := Ef 0 (by omega)
      have : ∀ c, row n f' g' c = X ^ c * f' := by
        intro c; unfold row; split_ifs with hc
        · rfl
        · rw [h0, ← mul_assoc, ← pow_add]; congr 2; omega
      simp only [this, pow_zero, one_mul, add_zero] at e
      rw [sum_all n f f' hn hf.le] at e
      have := natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one _ e)
      omega
    have zf := binom hn hf.le fun k a b => C_eq_zero.1 ((mul_eq_zero.1 (mid n hf.le 0 Ef k a b)).resolve_right hw)
    have zg := binom hn hg.le fun k a b => C_eq_zero.1 ((mul_eq_zero.1 (mid n hg.le n Eg k a b)).resolve_right hw)
    refine ⟨f.coeff 0, f.coeff n, g.coeff 0, g.coeff n, fun hd => ?_, zf, zg⟩
    have hfn : f.coeff n ≠ 0 := by
      rw [← hf]; exact leadingCoeff_ne_zero.2 (by rintro rfl; simp at hf; omega)
    generalize f.coeff 0 = a at *; generalize f.coeff n = b at *
    generalize g.coeff 0 = c at *; generalize g.coeff n = d at *
    rw [zf, zg] at h
    have e0 := h 0 (by omega)
    have e1 := h n (by omega)
    rw [binom_row n _ _ _ _ _ _ hn _ (by omega), if_pos (by omega)] at e0
    rw [binom_row n _ _ _ _ _ _ hn _ (by omega), if_neg (by omega), Nat.sub_self] at e1
    have hd' := congrArg (C : K → K[X]) hd
    simp only [C_sub, C_mul, C_0] at hd'
    have e2 : (C d : K[X]) - C b * X ^ n = 0 := by
      simp only [pow_zero, one_mul] at e0 e1
      linear_combination (-C d) * e0 + C b * e1 + f' * hd'
    have := congrArg (fun p => p.coeff n) e2
    simp [coeff_C, show n ≠ 0 by omega] at this
    exact hfn this
  · rintro ⟨a, b, c, d, h, rfl, rfl⟩
    exact ⟨_, _, by compute_degree, by compute_degree, inverse n hn a b c d h⟩

/-- pairs of polynomials of linear bipermutive cellular automata of diameter `n+1` whose Sylvester matrix has a Sylvester inverse -/
def good (K : Type*) [Field K] (n : ℕ) : Set (K[X] × K[X]) :=
  {p | p.1.natDegree = n ∧ p.2.natDegree = n ∧ p.1.coeff 0 ≠ 0 ∧ p.2.coeff 0 ≠ 0 ∧
    ∃ f' g' : K[X], f'.natDegree ≤ n ∧ g'.natDegree ≤ n ∧ Syl n p.1 p.2 * Syl n f' g' = 1}

theorem count [Fintype K] [DecidableEq K] (n : ℕ) (hn : 1 ≤ n) :
    (good K n).ncard = (Fintype.card K - 1) ^ 3 * (Fintype.card K - 2) := by
  let T : Finset ((_ : K × K × K) × K) := (({0}ᶜ : Finset K) ×ˢ ({0}ᶜ : Finset K) ×ˢ ({0}ᶜ : Finset K)).sigma fun x => {0, x.2.1 * x.2.2 / x.1}ᶜ
  let φ : ((_ : K × K × K) × K) → K[X] × K[X] := fun x => (C x.1.1 + C x.1.2.1 * X ^ n, C x.1.2.2 + C x.2 * X ^ n)
  have n0 : n ≠ 0 := by omega
  have cz : ∀ u v : K, (C u + C v * X ^ n).coeff 0 = u := by intro u v; simp [coeff_X_pow, Ne.symm n0]
  have cn : ∀ u v : K, (C u + C v * X ^ n).coeff n = v := by intro u v; simp [coeff_C, n0]
  have hφ : Function.Injective φ := by
    rintro ⟨⟨a, b, c⟩, d⟩ ⟨⟨a', b', c'⟩, d'⟩ h
    simp only [φ, Prod.mk.injEq] at h
    have h1 := congrArg (fun p => p.coeff 0) h.1; have h2 := congrArg (fun p => p.coeff n) h.1
    have h3 := congrArg (fun p => p.coeff 0) h.2; have h4 := congrArg (fun p => p.coeff n) h.2
    simp only [cz, cn] at h1 h2 h3 h4
    subst h1 h2 h3 h4; rfl
  have dg : ∀ u v : K, v ≠ 0 → (C u + C v * X ^ n).natDegree = n := by
    intro u v hv
    refine natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree) (by rw [cn]; exact hv)
  have hS : good K n = φ '' (T : Set _) := by
    ext ⟨f, g⟩
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨a, b, c, d, hd, rfl, rfl⟩ := (main n hn f g h1 h2).1 h5
      simp only [cz] at h3 h4
      have hb : b ≠ 0 := by rintro rfl; simp at h1; omega
      have hd0 : d ≠ 0 := by rintro rfl; simp at h2; omega
      refine ⟨⟨⟨a, b, c⟩, d⟩, ?_, rfl⟩
      simp only [T, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_product, Finset.mem_compl, Finset.mem_singleton, Finset.mem_insert, not_or]
      refine ⟨⟨h3, hb, h4⟩, hd0, fun h => hd ?_⟩
      rw [h]; field_simp; ring
    · rintro ⟨⟨⟨a, b, c⟩, d⟩, h, h'⟩
      simp only [T, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_product, Finset.mem_compl, Finset.mem_singleton, Finset.mem_insert, not_or] at h
      obtain ⟨⟨ha, hb, hc⟩, hd0, hd⟩ := h
      simp only [φ, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      refine ⟨dg _ _ hb, dg _ _ hd0, by simp only [cz]; exact ha, by simp only [cz]; exact hc, (main n hn _ _ (dg _ _ hb) (dg _ _ hd0)).2 ⟨a, b, c, d, fun h => hd ?_, rfl, rfl⟩⟩
      field_simp; linear_combination h
  rw [hS, Set.ncard_image_of_injective _ hφ, Set.ncard_coe_finset, Finset.card_sigma]
  have : ∀ x ∈ (({0}ᶜ : Finset K) ×ˢ ({0}ᶜ : Finset K) ×ˢ ({0}ᶜ : Finset K)), ({0, x.2.1 * x.2.2 / x.1}ᶜ : Finset K).card = Fintype.card K - 2 := by
    intro x hx
    simp only [Finset.mem_product, Finset.mem_compl, Finset.mem_singleton] at hx
    rw [Finset.card_compl, Finset.card_pair]
    exact (div_ne_zero (mul_ne_zero hx.2.1 hx.2.2) hx.1).symm
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_const, Finset.card_product, Finset.card_compl, Finset.card_singleton, smul_eq_mul]; ring

/-- such a pair exists over `F_q` iff `q ≥ 3` -/
theorem exists_iff [Fintype K] (n : ℕ) (hn : 1 ≤ n) : (good K n).Nonempty ↔ 3 ≤ Fintype.card K := by
  classical
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  have hc := count (K := K) n hn
  constructor
  · intro h
    by_contra h3
    have h2 : Fintype.card K = 2 := by omega
    have hfin : (good K n).Finite := by
      refine Set.Finite.subset (Set.Finite.image (fun x : K × K × K × K => ((C x.1 + C x.2.1 * X ^ n, C x.2.2.1 + C x.2.2.2 * X ^ n) : K[X] × K[X])) (Set.toFinite Set.univ)) ?_
      rintro ⟨f, g⟩ ⟨h1, h2, _, _, h5⟩
      obtain ⟨a, b, c, d, _, rfl, rfl⟩ := (main n hn f g h1 h2).1 h5
      exact ⟨(a, b, c, d), trivial, rfl⟩
    have := (Set.ncard_pos hfin).2 h
    rw [hc, h2] at this; simp at this
  · intro h
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [hc]; exact (Nat.mul_pos (pow_pos (by omega) 3) (by omega)).ne'

end SylInv
#print axioms SylInv.main
#print axioms SylInv.inverse
#print axioms SylInv.count
#print axioms SylInv.exists_iff
