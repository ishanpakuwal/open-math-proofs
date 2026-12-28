import KunzerWirsing.Valuation
open Polynomial IntermediateField Module

set_option linter.unusedSectionVars false

namespace KW

variable (K : Type) [Field K] (p ρ : ℕ) [hp : Fact p.Prime] [CharP K p]

local notation "F" => RatFunc K
local notation "ι" => algebraMap (R K) (RatFunc K)

variable {L : Type} [Field L] [Algebra (RatFunc K) L]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

/-- The printed hypothesis "(i) or (ii) for some `k ∈ [0, i-2]`". -/
def Hyp (i : ℕ) (d : ℕ → ℕ) : Prop :=
  ∃ k, k + 2 ≤ i ∧ (d (k + 1) < d k ∨
    (d k ≠ 0 ∧ d (k + 1) ≠ 0 ∧ multiplicity p (d k) < multiplicity p (d (k + 1))))

/-- **Conjecture 6.11 as printed**, for the coefficients `a_{i,j}` of `μ_{ϖ_{m+i}, E_m}` with
`E_m = F_q(Y)(ϖ_m)`, and a valuation `v`; `v(a) = v(ϖ_m)^N` says `v_{ϖ_m}(a) = N`. -/
def Conj611V (v : Valuation L Γ) (ϖ : ℕ → L) (m : ℕ) : Prop :=
  ∀ i j : ℕ, 1 ≤ j → j ≤ (p ^ ρ) ^ i →
    let d : ℕ → ℕ := fun k => ((p ^ ρ) ^ i - j) / (p ^ ρ) ^ k % p ^ ρ
    let a : L := ((minpoly F⟮ϖ m⟯ (ϖ (m + i))).coeff j : L)
    (Hyp p i d → a = 0) ∧
    (¬ Hyp p i d → a ≠ 0 ∧ v a = v (ϖ m) ^ ((p ^ ρ) ^ (m - 1) * ∑ k ∈ Finset.range i, d k))

lemma val_ϖ_lt (hρ : 1 ≤ ρ) {v : Valuation L Γ} (hv : IsYadic K v) {ϖ : ℕ → L}
    (hT : IsTower K p ρ ϖ) (m : ℕ) (hm : 1 ≤ m) : 0 < v (ϖ m) ∧ v (ϖ m) < 1 := by
  have h := IsYadic.val_ϖ K p ρ hρ hv hT m hm
  have h0 := IsYadic.Y_ne_zero K hv
  have h1 := hv.lt_one
  have hN : (p ^ ρ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp.out.ne_zero)
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_ne zero_le' (Ne.symm ?_)
    intro hz; rw [hz, zero_pow hN] at h; exact h0 h
  · by_contra hc; push_neg at hc
    have := one_le_pow₀ (n := (p ^ ρ) ^ (m - 1)) hc
    rw [← h] at this; exact absurd h1 (not_lt.mpr this)

/-- `v_{ϖ_m}(a) = q^{m-1} v_Y(a)` on `F_q[Y]`. -/
lemma val_emb (hρ : 1 ≤ ρ) {v : Valuation L Γ} (hv : IsYadic K v) {ϖ : ℕ → L}
    (hT : IsTower K p ρ ϖ) (m : ℕ) (hm : 1 ≤ m) (a : R K) (ha : a ≠ 0) :
    v (emb K a) = v (ϖ m) ^ ((p ^ ρ) ^ (m - 1) * a.natTrailingDegree) := by
  rw [IsYadic.val_poly K hv _ a ha rfl, IsYadic.val_ϖ K p ρ hρ hv hT m hm, pow_mul]

theorem conj611V_iff (hρ : 1 ≤ ρ) {v : Valuation L Γ} (hv : IsYadic K v) {ϖ : ℕ → L}
    (hT : IsTower K p ρ ϖ) (m : ℕ) (hm : 1 ≤ m) :
    Conj611V K p ρ v ϖ m ↔ Conj611 K p ρ := by
  obtain ⟨hv0, hv1⟩ := val_ϖ_lt K p ρ hρ hv hT m hm
  have hinj := (pow_right_strictAnti₀ hv0 hv1).injective
  have hQ : (p ^ ρ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp.out.ne_zero)
  unfold Conj611V Conj611
  refine forall₄_congr (fun i j hj1 hj => ?_)
  simp only [coeff_minpoly_L K p ρ hρ hT m hm i j hj1, ne_eq, map_eq_zero_iff _ (emb_injective K)]
  set c := (h K p ρ i).coeff j
  unfold Hyp
  refine and_congr Iff.rfl (imp_congr Iff.rfl (and_congr_right fun hc => ?_))
  rw [val_emb K p ρ hρ hv hT m hm c hc]
  constructor
  · intro e; exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hQ) (hinj e)
  · intro e; rw [e]

/-- **Theorem 1 with the paper's valuation**: for `q = p` the printed conjecture holds for every
tower, every `m ≥ 1` and every valuation trivial on `F_q` with `v(Y) < 1`. -/
theorem conj611V_prime (hp2 : p ≠ 2) {v : Valuation L Γ} (hv : IsYadic K v) {ϖ : ℕ → L}
    (hT : IsTower K p 1 ϖ) (m : ℕ) (hm : 1 ≤ m) : Conj611V K p 1 v ϖ m :=
  (conj611V_iff K p 1 le_rfl hv hT m hm).mpr (conj611_prime K p hp2)

/-- **Theorem 1′ with the paper's valuation**: for `q = p^ρ`, `ρ ≥ 2`, it fails. -/
theorem not_conj611V (hp2 : p ≠ 2) (hρ : 2 ≤ ρ) {v : Valuation L Γ} (hv : IsYadic K v)
    {ϖ : ℕ → L} (hT : IsTower K p ρ ϖ) (m : ℕ) (hm : 1 ≤ m) : ¬ Conj611V K p ρ v ϖ m := by
  rw [conj611V_iff K p ρ (by omega) hv hT m hm]; exact not_conj611 K p ρ hp2 hρ

/-- **Theorem 2 with the paper's valuation** (corrected conjecture). -/
theorem corrected_conjectureV (hp2 : p ≠ 2) (hρ : 1 ≤ ρ) {v : Valuation L Γ} (hv : IsYadic K v)
    {ϖ : ℕ → L} (hT : IsTower K p ρ ϖ) (m : ℕ) (hm : 1 ≤ m) (i j : ℕ) (hj1 : 1 ≤ j)
    (hj : j ≤ (p ^ ρ) ^ i) :
    let d : ℕ → ℕ := fun s => ((p ^ ρ) ^ i - j) / (p ^ ρ) ^ s % p ^ ρ
    let a : L := ((minpoly F⟮ϖ m⟯ (ϖ (m + i))).coeff j : L)
    (a = 0 ↔ ∃ s, s + 1 < i ∧ (((d (s + 1)).choose (d s) : ℕ) : K) = 0) ∧
    (a ≠ 0 → v a = v (ϖ m) ^ ((p ^ ρ) ^ (m - 1) * ∑ s ∈ Finset.range i, d s)) := by
  intro d a
  have ha : a = emb K ((h K p ρ i).coeff j) := coeff_minpoly_L K p ρ hρ hT m hm i j hj1
  obtain ⟨c1, c2⟩ := corrected_conjecture K p ρ hp2 hρ i j hj1 hj
  rw [ha, map_eq_zero_iff _ (emb_injective K)]
  refine ⟨c1, fun hne => ?_⟩
  have hne' : (h K p ρ i).coeff j ≠ 0 := by rwa [Ne, map_eq_zero_iff _ (emb_injective K)] at hne
  rw [val_emb K p ρ hρ hv hT m hm _ hne', c2 hne']

end KW
