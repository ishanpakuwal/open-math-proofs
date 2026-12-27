/-
Growth of degrees of integrable mappings: a proof of van der Kamp's conjectures.
AI-assisted proof (Claude)

P. H. van der Kamp, "Growth of degrees of integrable mappings", arXiv:1005.2065,
J. Difference Equ. Appl. 18 (2012) 447-460.

Here a = s₁, b = s₂, q = a + b, and indices start at 0. K is any field, α ≠ 0.
`Par a b` : 0 < b < a, a and b coprime, a + b ≠ 4 (this excludes only (3,1)).

Main theorems (near the end of the file):
  orbit_defined      no iterate of a generic point divides by zero
  reduced_degree     exact degree of the numerator and denominator of x_n in lowest terms
  conjecture_one     w_n² divides a_{n+q} and b_{n+q}
  growth             deg x_n ∼ n² / (2 s₁ s₂)
  projective_degree  exact degree of the n-th iterate in projective space
  projective_growth  it grows like (s₁ + s₂) n² / (2 s₁ s₂)
  conjecture_two     how often each new factor divides the unreduced projective iterates
  conjecture_two_coords  the same for the other coordinates
  C_prime, C_rel     the reduced denominators are pairwise different primes
-/
import Mathlib

section part1
open MvPolynomial
namespace KdV

/-- exact quotient (0 if it does not divide) -/
noncomputable def dq {R : Type*} [CommRing R] (x y : R) : R :=
  open Classical in if h : y ∣ x then h.choose else 0

lemma dq_spec {R : Type*} [CommRing R] {x y : R} (h : y ∣ x) : y * dq x y = x := by
  unfold dq; rw [dite_eq_left h]; exact h.choose_spec.symm

/-- Divisibility step, first half. -/
lemma alg_dvd1 {R : Type*} [CommRing R] {α c pm : R}
    {cr pr ca pa cb pb c2a p2a c2b p2b cma pma cmb pmb : R}
    (hc : Prime c) (hca : ¬ c ∣ ca) (hcb : ¬ c ∣ cb)
    (r0 : c * cr = pb * ca - pa * cb)
    (ra : cma * ca = pm * c2a - p2a * c) (ra' : pma * ca - pa * cma = -α * c2a * c)
    (rb : cmb * cb = p2b * c - pm * c2b) (rb' : pmb * cb - pb * cmb = -α * c2b * c) :
    c ∣ pmb * cma - pma * cmb := by
  have h : c ∣ (pmb * cma - pma * cmb) * (ca * cb) := by
    refine ⟨cma * cmb * cr - α * c2b * cma * ca + α * c2a * cmb * cb, ?_⟩
    linear_combination (cma * ca) * rb' - (cmb * cb) * ra' - (cma * cmb) * r0
  rcases hc.dvd_or_dvd h with h | h
  · exact h
  · rcases hc.dvd_or_dvd h with h | h
    · exact absurd h hca
    · exact absurd h hcb

/-- Divisibility step, second half. -/
lemma alg_dvd2 {R : Type*} [CommRing R] [IsDomain R] {α c pm cn : R}
    {cr pr ca pa cb pb c2a p2a c2b p2b cma pma cmb pmb : R}
    (hc : Prime c) (hca : ¬ c ∣ ca) (hcb : ¬ c ∣ cb)
    (r0 : c * cr = pb * ca - pa * cb) (r0' : pm * cr - pr * c = -α * cb * ca)
    (ra : cma * ca = pm * c2a - p2a * c) (ra' : pma * ca - pa * cma = -α * c2a * c)
    (rb : cmb * cb = p2b * c - pm * c2b) (rb' : pmb * cb - pb * cmb = -α * c2b * c)
    (hn : c * cn = pmb * cma - pma * cmb) :
    c ∣ pm * cn - α * cmb * cma := by
  have h1 : cn * (ca * cb) = cma * cmb * cr - α * c2b * cma * ca + α * c2a * cmb * cb := by
    apply mul_left_cancel₀ hc.ne_zero
    linear_combination (ca * cb) * hn + (cma * ca) * rb' - (cmb * cb) * ra' - (cma * cmb) * r0
  have h : c ∣ (pm * cn - α * cmb * cma) * (ca * cb) := by
    have e : (pm * cn - α * cmb * cma) * (ca * cb)
        = cma * cmb * (pr * c - α * cb * ca) + pm * (- α * c2b * (cma * ca) + α * c2a * (cmb * cb))
          - α * cmb * cma * (ca * cb) := by
      linear_combination pm * h1 + (cma * cmb) * r0'
    have e2 : cmb * cma * (ca * cb) = (cma * ca) * (cmb * cb) := by ring
    refine ⟨cma * cmb * pr + pm * (α * c2b * p2a + α * c2a * p2b)
      - 2 * α * (pm * c2a * p2b + p2a * pm * c2b - p2a * c * p2b), ?_⟩
    rw [e]
    linear_combination (-pm * α * c2b - 2 * α * (cmb * cb)) * ra + (pm * α * c2a - 2 * α * (pm * c2a - p2a * c)) * rb
  rcases hc.dvd_or_dvd h with h | h
  · exact h
  · rcases hc.dvd_or_dvd h with h | h
    · exact absurd h hca
    · exact absurd h hcb
end KdV
end part1

section part2
open MvPolynomial
namespace KdV
variable {K : Type*} [Field K]

/-- grade by total degree: `X i ↦ X i * T` -/
noncomputable def gr (q : ℕ) : MvPolynomial (Fin q) K →ₐ[K] Polynomial (MvPolynomial (Fin q) K) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X

lemma gr_monomial {q : ℕ} (d : Fin q →₀ ℕ) (r : K) :
    gr q (monomial d r) = Polynomial.C (monomial d r) * Polynomial.X ^ (d.sum fun _ n => n) := by
  unfold gr
  rw [aeval_monomial, monomial_eq, Finsupp.prod, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow, Finsupp.prod]
  rw [mul_assoc]; rfl

lemma coeff_gr {q : ℕ} (f : MvPolynomial (Fin q) K) (k : ℕ) :
    (gr q f).coeff k = homogeneousComponent k f := by
  have : f = f.support.sum fun d => monomial d (f.coeff d) := (support_sum_monomial_coeff f).symm
  rw [this]
  simp only [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hm : homogeneousComponent k (monomial d (f.coeff d)) = if d.degree = k then monomial d (f.coeff d) else 0 := by
    split_ifs with h
    · subst h
      ext e
      rw [coeff_homogeneousComponent]
      split_ifs with h1
      · rfl
      · rw [coeff_monomial]; split_ifs with h2
        · subst h2; exact absurd rfl h1
        · rfl
    · ext e
      rw [coeff_homogeneousComponent]
      split_ifs with h1
      · rw [coeff_monomial]; split_ifs with h2
        · subst h2; exact absurd h1 h
        · rfl
      · rfl
  rw [gr_monomial, hm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have e : (d.sum fun _ n => n) = d.degree := rfl
  rw [e]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

lemma natDegree_gr {q : ℕ} (f : MvPolynomial (Fin q) K) : (gr q f).natDegree = f.totalDegree := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_gr, homogeneousComponent_eq_zero _ _ hk]
  · by_contra h
    push Not at h
    have hf : f ≠ 0 := by rintro rfl; simp at h
    have h2 := Polynomial.coeff_eq_zero_of_natDegree_lt h
    rw [coeff_gr] at h2
    obtain ⟨d, hd, hd2⟩ := Finset.exists_mem_eq_sup f.support (by simpa using hf) (fun s => s.sum fun _ e => e)
    have h3 := congrArg (fun p => p.coeff d) h2
    rw [coeff_homogeneousComponent] at h3
    have : d.degree = f.totalDegree := by rw [totalDegree, hd2]; rfl
    rw [if_pos this] at h3; replace h3 : f.coeff d = 0 := h3
    exact (mem_support_iff.mp hd) h3

lemma gr_inj {q : ℕ} {f : MvPolynomial (Fin q) K} (h : gr q f = 0) : f = 0 := by
  rw [← sum_homogeneousComponent f]
  exact Finset.sum_eq_zero fun k _ => by rw [← coeff_gr, h, Polynomial.coeff_zero]

section lead
variable {D : Type*} [CommRing D] [IsDomain D]
open Polynomial

/-- `p / c` grows like `x T`. -/
structure Lead (p c : Polynomial D) (x : D) : Prop where
  c0 : c ≠ 0
  p0 : x ≠ 0
  dp : p.natDegree = c.natDegree + 1
  lp : p.leadingCoeff = c.leadingCoeff * x

lemma Lead.pne {p c : Polynomial D} {x : D} (h : Lead p c x) : p ≠ 0 := by
  intro h0; have := h.dp; rw [h0] at this; simp at this

lemma lead_sub {f g : Polynomial D} {n : ℕ} {u v : D} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (hu : f.coeff n = u) (hv : g.coeff n = v) (huv : u - v ≠ 0) :
    f - g ≠ 0 ∧ (f - g).natDegree = n ∧ (f - g).leadingCoeff = u - v := by
  have hc : (f - g).coeff n = u - v := by rw [Polynomial.coeff_sub, hu, hv]
  have hd : (f - g).natDegree = n := by
    apply le_antisymm
    · exact (natDegree_sub_le _ _).trans (max_le hf hg)
    · apply le_natDegree_of_ne_zero; rw [hc]; exact huv
  refine ⟨?_, hd, ?_⟩
  · intro h; rw [h, Polynomial.coeff_zero] at hc; exact huv hc.symm
  · rw [leadingCoeff, hd, hc]

lemma lead_step {α : D} {p1 c1 p2 c2 p0 c0 p c : Polynomial D} {x0 x1 x2 : D}
    (h1 : Lead p1 c1 x1) (h2 : Lead p2 c2 x2) (h0 : Lead p0 c0 x0) (hx : x1 ≠ x2)
    (hc : c * c0 = p1 * c2 - p2 * c1)
    (hp : p * c0 = p0 * c - Polynomial.C α * (c1 * c2)) :
    Lead p c x0 ∧ c.natDegree + c0.natDegree = c1.natDegree + c2.natDegree + 1 := by
  have hw := lead_sub (f := p1 * c2) (g := p2 * c1) (n := c1.natDegree + c2.natDegree + 1)
    (u := c1.leadingCoeff * c2.leadingCoeff * x1) (v := c1.leadingCoeff * c2.leadingCoeff * x2)
    (by rw [natDegree_mul h1.pne h2.c0, h1.dp]; omega) (by rw [natDegree_mul h2.pne h1.c0, h2.dp]; omega)
    (by have : c1.natDegree + c2.natDegree + 1 = (p1 * c2).natDegree := by
          rw [natDegree_mul h1.pne h2.c0, h1.dp]; omega
        rw [this, coeff_natDegree, leadingCoeff_mul, h1.lp]; ring)
    (by have : c1.natDegree + c2.natDegree + 1 = (p2 * c1).natDegree := by
          rw [natDegree_mul h2.pne h1.c0, h2.dp]; omega
        rw [this, coeff_natDegree, leadingCoeff_mul, h2.lp]; ring)
    (by rw [← mul_sub]
        exact mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr h1.c0) (leadingCoeff_ne_zero.mpr h2.c0)) (sub_ne_zero.mpr hx))
  rw [← hc] at hw
  obtain ⟨w0, wd, wl⟩ := hw
  have hc0 : c ≠ 0 := left_ne_zero_of_mul w0
  have hdeg : c.natDegree + c0.natDegree = c1.natDegree + c2.natDegree + 1 := by
    rw [← natDegree_mul hc0 h0.c0, wd]
  have hv := lead_sub (f := p0 * c) (g := Polynomial.C α * (c1 * c2)) (n := c0.natDegree + 1 + c.natDegree)
    (u := c0.leadingCoeff * x0 * c.leadingCoeff) (v := 0)
    (by rw [natDegree_mul h0.pne hc0, h0.dp])
    (by refine (natDegree_C_mul_le _ _).trans ?_; rw [natDegree_mul h1.c0 h2.c0]; omega)
    (by have : c0.natDegree + 1 + c.natDegree = (p0 * c).natDegree := by rw [natDegree_mul h0.pne hc0, h0.dp]
        rw [this, coeff_natDegree, leadingCoeff_mul, h0.lp])
    (by apply coeff_eq_zero_of_natDegree_lt
        refine (natDegree_C_mul_le _ _).trans_lt ?_; rw [natDegree_mul h1.c0 h2.c0]; omega)
    (by rw [sub_zero]; exact mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr h0.c0) h0.p0) (leadingCoeff_ne_zero.mpr hc0))
  rw [← hp, sub_zero] at hv
  obtain ⟨v0, vd, vl⟩ := hv
  have hp0 : p ≠ 0 := left_ne_zero_of_mul v0
  refine ⟨⟨hc0, h0.p0, ?_, ?_⟩, hdeg⟩
  · rw [natDegree_mul hp0 h0.c0] at vd; omega
  · rw [leadingCoeff_mul] at vl
    apply mul_right_cancel₀ (leadingCoeff_ne_zero.mpr h0.c0)
    rw [vl]; ring
end lead
end KdV
end part2

section part3
open MvPolynomial
namespace KdV
variable {K : Type*} [Field K]

abbrev Rq (K : Type*) [Field K] (q : ℕ) := MvPolynomial (Fin q) K

/-- degree sequence of the denominators -/
def dc (a b : ℕ) : ℕ → ℕ
  | n => if h : n < a + b ∨ a = 0 ∨ b = 0 then 0 else dc a b (n - a) + dc a b (n - b) + 1 - dc a b (n - (a + b))
termination_by n => n
decreasing_by all_goals omega

/-- The bilinear equations hold for all indices below `N`. -/
structure Sol (α : K) (a b : ℕ) (P C : ℕ → Rq K (a + b)) (N : ℕ) : Prop where
  iP : ∀ i (h : i < a + b), P i = X ⟨i, h⟩
  iC : ∀ i, i < a + b → C i = 1
  r1 : ∀ r, r + (a + b) < N → C (r + (a + b)) * C r = P (r + b) * C (r + a) - P (r + a) * C (r + b)
  r2 : ∀ r, r + (a + b) < N → P (r + (a + b)) * C r = P r * C (r + (a + b)) - MvPolynomial.C α * (C (r + b) * C (r + a))

structure Par (a b : ℕ) : Prop where
  hb : 0 < b
  hab : b < a
  cop : a.Coprime b
  ne : a + b ≠ 4

variable {α : K} {a b : ℕ} {P C : ℕ → Rq K (a + b)} {N : ℕ}

lemma Sol.mono {M : ℕ} (h : Sol α a b P C N) (hM : M ≤ N) : Sol α a b P C M :=
  ⟨h.iP, h.iC, fun r hr => h.r1 r (by omega), fun r hr => h.r2 r (by omega)⟩

lemma mod_ne (p : Par a b) (r : ℕ) : (r + b) % (a + b) ≠ (r + a) % (a + b) := by
  have := p.hb; have := p.hab
  intro h
  have h2 : (a + b) ∣ (r + a) - (r + b) := (Nat.modEq_iff_dvd' (by omega)).mp h
  exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)

lemma dc_rec (p : Par a b) (r : ℕ) :
    dc a b (r + (a + b)) = dc a b (r + b) + dc a b (r + a) + 1 - dc a b r := by
  have := p.hb; have := p.hab
  rw [dc]
  rw [dif_neg (by omega)]
  congr 2
  · congr 2 <;> omega
  · omega

lemma dc_zero {n : ℕ} (h : n < a + b) : dc a b n = 0 := by
  rw [dc]; exact dif_pos (Or.inl h)

lemma lead_all (p : Par a b) (S : Sol α a b P C N) (n : ℕ) (hn : n < N) :
    Lead (gr _ (P n)) (gr _ (C n)) (X ⟨n % (a + b), Nat.mod_lt _ (by have := p.hb; omega)⟩)
      ∧ (gr _ (C n)).natDegree = dc a b n := by
  have hb := p.hb; have hab := p.hab
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < a + b
    · rw [S.iP n h, S.iC n h, dc_zero h, map_one]
      have e : (⟨n % (a + b), Nat.mod_lt _ (by omega)⟩ : Fin (a + b)) = ⟨n, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
      rw [e]
      have e2 : gr (a + b) (X ⟨n, h⟩ : Rq K (a + b)) = Polynomial.C (X ⟨n, h⟩) * Polynomial.X := by simp [gr]
      rw [e2]
      refine ⟨⟨one_ne_zero, X_ne_zero _, ?_, ?_⟩, Polynomial.natDegree_one⟩
      · rw [Polynomial.natDegree_C_mul_X _ (X_ne_zero _), Polynomial.natDegree_one]
      · rw [Polynomial.leadingCoeff_C_mul_X, Polynomial.leadingCoeff_one, one_mul]
    · obtain ⟨r, rfl⟩ : ∃ r, n = r + (a + b) := ⟨n - (a + b), by omega⟩
      have i1 := ih (r + b) (by omega) (by omega)
      have i2 := ih (r + a) (by omega) (by omega)
      have i0 := ih r (by omega) (by omega)
      have hne : (X ⟨(r + b) % (a + b), Nat.mod_lt _ (by omega)⟩ : Rq K (a + b))
          ≠ X ⟨(r + a) % (a + b), Nat.mod_lt _ (by omega)⟩ := by
        intro h
        exact mod_ne p r (congrArg Fin.val (X_injective h))
      have c1 := congrArg (gr (a + b)) (S.r1 r hn)
      have c2 := congrArg (gr (a + b)) (S.r2 r hn)
      have hCα : gr (a + b) (MvPolynomial.C α) = Polynomial.C (MvPolynomial.C α) := by
        unfold gr; rw [aeval_C]; rfl
      simp only [map_mul, map_sub, hCα] at c1 c2
      have := lead_step i1.1 i2.1 i0.1 hne c1 c2
      have e : (⟨(r + (a + b)) % (a + b), Nat.mod_lt _ (by omega)⟩ : Fin (a + b)) = ⟨r % (a + b), Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (Nat.add_mod_right _ _)
      rw [e]
      refine ⟨this.1, ?_⟩
      rw [dc_rec p]
      have h2 := this.2
      rw [i1.2, i2.2, i0.2] at h2
      omega

lemma deg_C (p : Par a b) (S : Sol α a b P C N) (n : ℕ) (hn : n < N) : (C n).totalDegree = dc a b n := by
  rw [← natDegree_gr, (lead_all p S n hn).2]
lemma deg_P (p : Par a b) (S : Sol α a b P C N) (n : ℕ) (hn : n < N) : (P n).totalDegree = dc a b n + 1 := by
  rw [← natDegree_gr, (lead_all p S n hn).1.dp, (lead_all p S n hn).2]
lemma C_ne (p : Par a b) (S : Sol α a b P C N) (n : ℕ) (hn : n < N) : C n ≠ 0 := by
  intro h; apply (lead_all p S n hn).1.c0; rw [h, map_zero]

/-- natural subtraction in `dc` never truncates -/
lemma dc_add (p : Par a b) (r : ℕ) :
    dc a b (r + (a + b)) + dc a b r = dc a b (r + b) + dc a b (r + a) + 1 ∧ dc a b r ≤ dc a b (r + b) ∧ dc a b r ≤ dc a b (r + a) := by
  have hb := p.hb; have hab := p.hab
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have m : ∀ s, s ≤ r → dc a b s ≤ dc a b (s + b) ∧ dc a b s ≤ dc a b (s + a) := by
      intro s hs
      constructor
      · by_cases h : s < a + b
        · rw [dc_zero h]; omega
        · by_cases h' : s < a
          · omega
          obtain ⟨t, rfl⟩ : ∃ t, s = t + a := ⟨s - a, by omega⟩
          have h1 := ih t (by omega)
          have e : t + a + b = t + (a + b) := by ring
          rw [e]; omega
      · by_cases h : s < a + b
        · rw [dc_zero h]; omega
        · obtain ⟨t, rfl⟩ : ∃ t, s = t + b := ⟨s - b, by omega⟩
          have h1 := ih t (by omega)
          have e : t + b + a = t + (a + b) := by ring
          rw [e]; omega
    have := m r le_rfl
    refine ⟨?_, this⟩
    rw [dc_rec p]; omega

lemma dc_two (p : Par a b) (n : ℕ) (hn : a + b + b ≤ n) : 2 ≤ dc a b n := by
  have hb := p.hb; have hab := p.hab
  have one : ∀ n, a + b ≤ n → 1 ≤ dc a b n := by
    intro n hn
    obtain ⟨r, rfl⟩ : ∃ r, n = r + (a + b) := ⟨n - (a + b), by omega⟩
    have := dc_add p r; omega
  obtain ⟨r, rfl⟩ : ∃ r, n = r + (a + b) := ⟨n - (a + b), by omega⟩
  have := dc_add p r
  have := one (r + a) (by omega)
  have h3 := dc_add p r
  obtain ⟨t, rfl⟩ : ∃ t, r = t + b := ⟨r - b, by omega⟩
  have h4 := dc_add p t
  have e : t + b + a = t + (a + b) := by ring
  rw [e] at h3; omega
end KdV
end part3

section part4
open MvPolynomial
namespace KdV
variable {K : Type*} [Field K]

/-- identify the variable `j` with the variable `i` -/
noncomputable def col {q : ℕ} (i j : Fin q) (h : i ≠ j) : Rq K q →ₐ[K] MvPolynomial {k : Fin q // k ≠ j} K :=
  aeval fun k => if hk : k = j then X ⟨i, h⟩ else X ⟨k, hk⟩

lemma col_X_ne {q : ℕ} {i j : Fin q} (h : i ≠ j) (k : Fin q) (hk : k ≠ j) :
    col (K := K) i j h (X k) = X ⟨k, hk⟩ := by simp [col, hk]
lemma col_X_j {q : ℕ} {i j : Fin q} (h : i ≠ j) : col (K := K) i j h (X j) = X ⟨i, h⟩ := by simp [col]

lemma col_sub {q : ℕ} {i j : Fin q} (h : i ≠ j) : col (K := K) i j h (X i - X j) = 0 := by
  rw [map_sub, col_X_ne h i h, col_X_j, sub_self]

lemma dvd_sub_col {q : ℕ} {i j : Fin q} (h : i ≠ j) (F : Rq K q) :
    (X i - X j) ∣ F - rename Subtype.val (col i j h F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [col]
  | add p r hp hr =>
    have := dvd_add hp hr
    rw [map_add, map_add]; convert this using 1; ring
  | mul_X p k hp =>
    rw [map_mul, map_mul]
    by_cases hk : k = j
    · subst hk
      rw [col_X_j, rename_X]
      obtain ⟨c, hc⟩ := hp
      refine ⟨c * X k - rename Subtype.val (col i k h p), ?_⟩
      linear_combination X k * hc
    · rw [col_X_ne h k hk, rename_X]
      obtain ⟨c, hc⟩ := hp
      exact ⟨c * X k, by linear_combination X k * hc⟩

lemma dvd_iff_col {q : ℕ} {i j : Fin q} (h : i ≠ j) (F : Rq K q) :
    (X i - X j) ∣ F ↔ col i j h F = 0 := by
  constructor
  · rintro ⟨c, rfl⟩; rw [map_mul, col_sub, zero_mul]
  · intro h0; have := dvd_sub_col h F; rwa [h0, map_zero, sub_zero] at this

lemma lin_ne {q : ℕ} {i j : Fin q} (h : i ≠ j) : (X i - X j : Rq K q) ≠ 0 :=
  sub_ne_zero.mpr fun e => h (X_injective e)

lemma prime_lin {q : ℕ} {i j : Fin q} (h : i ≠ j) : Prime (X i - X j : Rq K q) := by
  refine ⟨lin_ne h, ?_, ?_⟩
  · intro hu
    have := hu.map (col i j h)
    rw [col_sub] at this; exact not_isUnit_zero this
  · intro x y hxy
    rw [dvd_iff_col h, map_mul, mul_eq_zero] at hxy
    rwa [dvd_iff_col h, dvd_iff_col h]

section loc
variable {R : Type*} [CommRing R] [IsDomain R]

lemma dvd_pow_mul {f c x : R} (hf : Prime f) (hfc : ¬ f ∣ c) : ∀ k : ℕ, c ∣ f ^ k * x → c ∣ x
  | 0, h => by simpa using h
  | k + 1, h => by
    obtain ⟨d, hd⟩ := h
    have h1 : f ∣ c * d := ⟨f ^ k * x, by rw [← hd]; ring⟩
    rcases hf.dvd_or_dvd h1 with h1 | ⟨e, rfl⟩
    · exact absurd h1 hfc
    · refine dvd_pow_mul hf hfc k ⟨e, ?_⟩
      apply mul_left_cancel₀ hf.ne_zero
      linear_combination hd

variable {f : R}

lemma loc_dvd {c x : R} (h : algebraMap R (Localization.Away f) c ∣ algebraMap R (Localization.Away f) x) (hf : f ≠ 0) :
    ∃ k : ℕ, c ∣ f ^ k * x := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨⟨y, ⟨_, k, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers f) d
  refine ⟨k, y, ?_⟩
  apply IsLocalization.injective (Localization.Away f) (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  simp only [map_mul] at hy ⊢
  rw [← hy, hd]; ring

lemma loc_dvd_prime {c x : R} (hc : Prime c) (hcf : ¬ c ∣ f)
    (h : algebraMap R (Localization.Away f) c ∣ algebraMap R (Localization.Away f) x) : c ∣ x := by
  have hf : f ≠ 0 := by rintro rfl; exact hcf (dvd_zero _)
  obtain ⟨k, hk⟩ := loc_dvd h hf
  rcases hc.dvd_or_dvd hk with h | h
  · exact absurd (hc.dvd_of_dvd_pow h) hcf
  · exact h

lemma loc_prime {c : R} (hc : Prime c) (hcf : ¬ c ∣ f) : Prime (algebraMap R (Localization.Away f) c) := by
  have hf : f ≠ 0 := by rintro rfl; exact hcf (dvd_zero _)
  have inj := IsLocalization.injective (Localization.Away f) (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact hc.ne_zero (inj (by rw [h, map_zero]))
  · intro hu
    have : algebraMap R (Localization.Away f) c ∣ algebraMap R (Localization.Away f) 1 := by
      rw [map_one]; exact isUnit_iff_dvd_one.mp hu
    exact hc.not_unit (isUnit_iff_dvd_one.mpr (loc_dvd_prime hc hcf this))
  · intro x y hxy
    obtain ⟨⟨x', ⟨_, k, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers f) x
    obtain ⟨⟨y', ⟨_, l, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers f) y
    have ux : IsUnit (algebraMap R (Localization.Away f) (f ^ k)) :=
      IsLocalization.map_units (Localization.Away f) (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)
    have uy : IsUnit (algebraMap R (Localization.Away f) (f ^ l)) :=
      IsLocalization.map_units (Localization.Away f) (⟨f ^ l, l, rfl⟩ : Submonoid.powers f)
    simp only at hx hy
    have h1 : algebraMap R (Localization.Away f) c ∣ algebraMap R (Localization.Away f) (x' * y') := by
      rw [map_mul, ← hx, ← hy]
      exact hxy.trans ⟨algebraMap R (Localization.Away f) (f ^ k) * algebraMap R (Localization.Away f) (f ^ l), by ring⟩
    rcases hc.dvd_or_dvd (loc_dvd_prime hc hcf h1) with h | h
    · left; have := map_dvd (algebraMap R (Localization.Away f)) h
      rw [← hx] at this; exact (ux.dvd_mul_right).mp this
    · right; have := map_dvd (algebraMap R (Localization.Away f)) h
      rw [← hy] at this; exact (uy.dvd_mul_right).mp this

lemma prime_of_loc {c : R} (hf : Prime f) (hfc : ¬ f ∣ c) (hc : Prime (algebraMap R (Localization.Away f) c)) :
    Prime c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; exact hfc (dvd_zero _)
  · intro hu; exact hc.not_unit (hu.map _)
  · intro x y hxy
    have := map_dvd (algebraMap R (Localization.Away f)) hxy
    rw [map_mul] at this
    rcases hc.dvd_or_dvd this with h | h
    · left; obtain ⟨k, hk⟩ := loc_dvd h hf.ne_zero; exact dvd_pow_mul hf hfc k hk
    · right; obtain ⟨k, hk⟩ := loc_dvd h hf.ne_zero; exact dvd_pow_mul hf hfc k hk
end loc
end KdV
end part4

section part5
open MvPolynomial
namespace KdV
variable {K : Type*} [Field K]

/-- first forward pole polynomial `C_q` -/
noncomputable abbrev f1 (K : Type*) [Field K] {a b : ℕ} (p : Par a b) : Rq K (a + b) :=
  X ⟨b, by have := p.hb; have := p.hab; omega⟩ - X ⟨a, by have := p.hb; omega⟩
/-- first backward pole polynomial -/
noncomputable abbrev g0 (K : Type*) [Field K] {a b : ℕ} (p : Par a b) : Rq K (a + b) :=
  X ⟨b - 1, by have := p.hb; have := p.hab; omega⟩ - X ⟨a - 1, by have := p.hb; have := p.hab; omega⟩

variable {a b : ℕ}
lemma f1_ix (p : Par a b) : (⟨b, by have := p.hb; have := p.hab; omega⟩ : Fin (a + b)) ≠ ⟨a, by have := p.hb; omega⟩ := by
  have := p.hab; intro h; have := congrArg Fin.val h; simp at this; omega
lemma g0_ix (p : Par a b) : (⟨b - 1, by have := p.hb; have := p.hab; omega⟩ : Fin (a + b)) ≠ ⟨a - 1, by have := p.hb; have := p.hab; omega⟩ := by
  have := p.hab; have := p.hb; intro h; have := congrArg Fin.val h; simp at this; omega

abbrev L1 (K : Type*) [Field K] {a b : ℕ} (p : Par a b) := Localization.Away (f1 K p)
abbrev L0 (K : Type*) [Field K] {a b : ℕ} (p : Par a b) := Localization.Away (g0 K p)

noncomputable abbrev j1 (K : Type*) [Field K] {a b : ℕ} (p : Par a b) : Rq K (a + b) →+* L1 K p := algebraMap _ _
noncomputable abbrev j0 (K : Type*) [Field K] {a b : ℕ} (p : Par a b) : Rq K (a + b) →+* L0 K p := algebraMap _ _

noncomputable def e0 (α : K) (p : Par a b) : Rq K (a + b) →+* L1 K p :=
  eval₂Hom ((j1 K p).comp MvPolynomial.C) fun i =>
    if h : i.1 + 1 < a + b then j1 K p (X ⟨i.1 + 1, h⟩)
    else j1 K p (X ⟨0, by have := p.hb; omega⟩)
      - j1 K p (MvPolynomial.C α) * IsLocalization.Away.invSelf (f1 K p)

noncomputable def e1 (α : K) (p : Par a b) : Rq K (a + b) →+* L0 K p :=
  eval₂Hom ((j0 K p).comp MvPolynomial.C) fun i =>
    if h : i.1 = 0 then j0 K p (X ⟨a + b - 1, by have := p.hb; omega⟩)
      + j0 K p (MvPolynomial.C α) * IsLocalization.Away.invSelf (g0 K p)
    else j0 K p (X ⟨i.1 - 1, by omega⟩)

lemma e0_C (α : K) (p : Par a b) (c : K) : e0 α p (MvPolynomial.C c) = j1 K p (MvPolynomial.C c) := by
  simp [e0]
lemma e1_C (α : K) (p : Par a b) (c : K) : e1 α p (MvPolynomial.C c) = j0 K p (MvPolynomial.C c) := by
  simp [e1]
lemma e0_X (α : K) (p : Par a b) (i : ℕ) (h : i + 1 < a + b) :
    e0 α p (X ⟨i, by omega⟩) = j1 K p (X ⟨i + 1, h⟩) := by simp [e0, h]
lemma e0_last (α : K) (p : Par a b) (i : ℕ) (hi : i < a + b) (h : i + 1 = a + b) :
    e0 α p (X ⟨i, hi⟩) = j1 K p (X ⟨0, by omega⟩)
      - j1 K p (MvPolynomial.C α) * IsLocalization.Away.invSelf (f1 K p) := by
  have : ¬ (i + 1 < a + b) := by omega
  simp [e0, this]
lemma e1_zero (α : K) (p : Par a b) (h0 : 0 < a + b) :
    e1 α p (X ⟨0, h0⟩) = j0 K p (X ⟨a + b - 1, by omega⟩)
      + j0 K p (MvPolynomial.C α) * IsLocalization.Away.invSelf (g0 K p) := by simp [e1]
lemma e1_X (α : K) (p : Par a b) (i : ℕ) (h : i + 1 < a + b) :
    e1 α p (X ⟨i + 1, h⟩) = j0 K p (X ⟨i, by omega⟩) := by simp [e1]

lemma e0_g (α : K) (p : Par a b) : e0 α p (g0 K p) = j1 K p (f1 K p) := by
  have hb := p.hb; have hab := p.hab
  rw [map_sub, map_sub, e0_X α p (b - 1) (by omega), e0_X α p (a - 1) (by omega)]
  have h1 : b - 1 + 1 = b := by omega
  have h2 : a - 1 + 1 = a := by omega
  simp only [h1, h2]
lemma e1_f (α : K) (p : Par a b) : e1 α p (f1 K p) = j0 K p (g0 K p) := by
  have hb := p.hb; have hab := p.hab
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [map_sub, map_sub, e1_X α p b (by omega), e1_X α p a (by omega)]
  rfl

noncomputable def E0 (α : K) (p : Par a b) : L0 K p →+* L1 K p :=
  IsLocalization.Away.lift (S := L0 K p) (g0 K p) (g := e0 α p)
    (by rw [e0_g]; exact IsLocalization.Away.algebraMap_isUnit _)
noncomputable def E1 (α : K) (p : Par a b) : L1 K p →+* L0 K p :=
  IsLocalization.Away.lift (S := L1 K p) (f1 K p) (g := e1 α p)
    (by rw [e1_f]; exact IsLocalization.Away.algebraMap_isUnit _)

lemma E0_alg (α : K) (p : Par a b) (x) : E0 α p (algebraMap _ _ x) = e0 α p x :=
  IsLocalization.Away.lift_eq _ _ _
lemma E1_alg (α : K) (p : Par a b) (x) : E1 α p (algebraMap _ _ x) = e1 α p x :=
  IsLocalization.Away.lift_eq _ _ _

lemma E0_inv (α : K) (p : Par a b) :
    E0 α p (IsLocalization.Away.invSelf (g0 K p)) = IsLocalization.Away.invSelf (f1 K p) := by
  have h1 := congrArg (E0 α p) (IsLocalization.Away.mul_invSelf (S := L0 K p) (g0 K p))
  rw [map_mul, E0_alg, e0_g, map_one] at h1
  have h2 := IsLocalization.Away.mul_invSelf (S := L1 K p) (f1 K p)
  have u : IsUnit (algebraMap _ (L1 K p) (f1 K p)) := IsLocalization.Away.algebraMap_isUnit _
  exact u.mul_left_cancel (h1.trans h2.symm)
lemma E1_inv (α : K) (p : Par a b) :
    E1 α p (IsLocalization.Away.invSelf (f1 K p)) = IsLocalization.Away.invSelf (g0 K p) := by
  have h1 := congrArg (E1 α p) (IsLocalization.Away.mul_invSelf (S := L1 K p) (f1 K p))
  rw [map_mul, E1_alg, e1_f, map_one] at h1
  have h2 := IsLocalization.Away.mul_invSelf (S := L0 K p) (g0 K p)
  have u : IsUnit (algebraMap _ (L0 K p) (g0 K p)) := IsLocalization.Away.algebraMap_isUnit _
  exact u.mul_left_cancel (h1.trans h2.symm)

lemma E10 (α : K) (p : Par a b) : (E1 α p).comp (E0 α p) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (g0 K p))
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [E0_alg, e0_C, E1_alg, e1_C]
  · rintro ⟨i, hi⟩
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [E0_alg]
    by_cases h : i + 1 < a + b
    · rw [e0_X α p i h, E1_alg, e1_X α p i h]
    · rw [e0_last α p i hi (by omega), map_sub, map_mul, E1_alg, E1_alg, E1_inv, e1_zero, e1_C, add_sub_cancel_right]
      congr 3; omega

lemma E01 (α : K) (p : Par a b) : (E0 α p).comp (E1 α p) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (f1 K p))
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [E1_alg, e1_C, E0_alg, e0_C]
  · rintro ⟨i, hi⟩
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [E1_alg]
    rcases i with _ | i
    · rw [e1_zero, map_add, map_mul, E0_alg, E0_alg, E0_inv, e0_C, e0_last α p _ _ (by omega), sub_add_cancel]
    · rw [e1_X α p i hi, E0_alg, e0_X α p i hi]

noncomputable def EE (α : K) (p : Par a b) : L0 K p ≃+* L1 K p := RingEquiv.ofRingHom (E0 α p) (E1 α p) (E01 α p) (E10 α p)
lemma EE_alg (α : K) (p : Par a b) (x) : EE α p (algebraMap _ _ x) = e0 α p x := E0_alg α p x

variable {α : K} {P C : ℕ → Rq K (a + b)} {N : ℕ}

lemma Cq (p : Par a b) (S : Sol α a b P C N) (hN : a + b < N) : C (a + b) = f1 K p := by
  have hb := p.hb; have hab := p.hab
  have := S.r1 0 (by omega)
  simp only [zero_add] at this
  rwa [S.iC 0 (by omega), S.iC a (by omega), S.iC b (by omega), S.iP a (by omega), S.iP b (by omega), mul_one, mul_one, mul_one] at this
lemma Pq (p : Par a b) (S : Sol α a b P C N) (hN : a + b < N) :
    P (a + b) = X ⟨0, by have := p.hb; omega⟩ * f1 K p - MvPolynomial.C α := by
  have hb := p.hb; have hab := p.hab
  have := S.r2 0 (by omega)
  simp only [zero_add] at this
  rwa [S.iC 0 (by omega), S.iC a (by omega), S.iC b (by omega), S.iP 0 (by omega), mul_one, mul_one, mul_one, Cq p S hN] at this

/-- shifting time by one maps `C n` to `C (n+1)` up to a unit -/
lemma shift (p : Par a b) (S : Sol α a b P C N) (n : ℕ) (hn : n + 1 < N) :
    ∃ u : L1 K p, IsUnit u ∧ j1 K p (C (n + 1)) = u * e0 α p (C n) ∧ j1 K p (P (n + 1)) = u * e0 α p (P n) := by
  have hb := p.hb; have hab := p.hab
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n + 1 < a + b
    · refine ⟨1, isUnit_one, ?_, ?_⟩
      · rw [S.iC _ h1, S.iC n (by omega), map_one, map_one, one_mul]
      · rw [S.iP _ h1, S.iP n (by omega), one_mul, e0_X α p n h1]
    by_cases h2 : n + 1 = a + b
    · refine ⟨j1 K p (f1 K p), IsLocalization.Away.algebraMap_isUnit _, ?_, ?_⟩
      · rw [h2, Cq p S (by omega), S.iC n (by omega), map_one, mul_one]
      · rw [h2, Pq p S (by omega), S.iP n (by omega), e0_last α p n _ h2]
        rw [map_sub, map_mul]
        linear_combination (j1 K p (MvPolynomial.C α)) * IsLocalization.Away.mul_invSelf (S := L1 K p) (f1 K p)
    obtain ⟨r, rfl⟩ : ∃ r, n = r + (a + b) := ⟨n - (a + b), by omega⟩
    obtain ⟨u0, h0, c0, p0⟩ := ih r (by omega) (by omega)
    obtain ⟨ua, ha, ca, pa⟩ := ih (r + a) (by omega) (by omega)
    obtain ⟨ub, hb', cb, pb⟩ := ih (r + b) (by omega) (by omega)
    obtain ⟨v0, rfl⟩ := h0
    have hz : e0 α p (C r) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at c0
      have inj := IsLocalization.injective (L1 K p) (powers_le_nonZeroDivisors_of_noZeroDivisors (lin_ne (K := K) (f1_ix p)))
      exact C_ne p S (r + 1) (by omega) (inj (by rw [map_zero]; exact c0))
    have hv := v0.mul_inv
    have key : j1 K p (C (r + (a + b) + 1)) = ↑v0⁻¹ * ua * ub * e0 α p (C (r + (a + b))) := by
      have h1 := congrArg (j1 K p) (S.r1 (r + 1) (by omega))
      have h2 := congrArg (e0 α p) (S.r1 r (by omega))
      rw [show r + 1 + (a + b) = r + (a + b) + 1 by ring, show r + 1 + b = r + b + 1 by ring, show r + 1 + a = r + a + 1 by ring] at h1
      simp only [map_mul, map_sub] at h1 h2
      rw [c0, ca, cb, pa, pb] at h1
      apply v0.isUnit.mul_left_cancel
      apply mul_right_cancel₀ hz
      linear_combination h1 - ua * ub * h2 - (ua * ub * e0 α p (C (r + (a + b))) * e0 α p (C r)) * hv
    refine ⟨↑v0⁻¹ * ua * ub, ((v0⁻¹).isUnit.mul ha).mul hb', key, ?_⟩
    have h1 := congrArg (j1 K p) (S.r2 (r + 1) (by omega))
    have h2 := congrArg (e0 α p) (S.r2 r (by omega))
    rw [show r + 1 + (a + b) = r + (a + b) + 1 by ring, show r + 1 + b = r + b + 1 by ring, show r + 1 + a = r + a + 1 by ring] at h1
    simp only [map_mul, map_sub, e0_C] at h1 h2
    rw [c0, ca, cb, p0, key] at h1
    apply v0.isUnit.mul_left_cancel
    apply mul_right_cancel₀ hz
    linear_combination h1 - ua * ub * h2 - (ua * ub * e0 α p (P (r + (a + b))) * e0 α p (C r)) * hv + (ua * ub * e0 α p (P r) * e0 α p (C (r + (a + b)))) * hv
end KdV
end part5

section part6
open MvPolynomial
namespace KdV
variable {K : Type*} [Field K] {a b : ℕ}

abbrev ia (p : Par a b) : Fin (a + b) := ⟨a, by have := p.hb; omega⟩
abbrev Sq (K : Type*) [Field K] (p : Par a b) := MvPolynomial {k : Fin (a + b) // k ≠ ia p} K
/-- restriction to the first singular hypersurface `X b = X a` -/
noncomputable abbrev cc (K : Type*) [Field K] (p : Par a b) : Rq K (a + b) →ₐ[K] Sq K p := col _ _ (f1_ix p)

lemma cc_C (p : Par a b) (c : K) : cc K p (MvPolynomial.C c) = MvPolynomial.C c := (cc K p).commutes c

noncomputable def Ph (K : Type*) [Field K] (p : Par a b) : Rq K (a + b) →+* Polynomial (Sq K p) :=
  (Polynomial.mapRingHom (cc K p).toRingHom).comp (gr (a + b)).toRingHom

lemma Ph_X (p : Par a b) (i) : Ph K p (X i) = Polynomial.C (cc K p (X i)) * Polynomial.X := by
  simp [Ph, gr]
lemma Ph_C (p : Par a b) (c : K) : Ph K p (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  have : gr (a + b) (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    unfold gr; rw [aeval_C]; rfl
  simp only [Ph, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, this, Polynomial.coe_mapRingHom, Polynomial.map_C]
  rw [cc_C]
lemma Ph_f (p : Par a b) : Ph K p (f1 K p) = 0 := by
  have := col_sub (K := K) (f1_ix p)
  rw [map_sub] at this
  rw [map_sub, Ph_X, Ph_X, ← sub_mul, ← Polynomial.C_sub, this, map_zero, zero_mul]

lemma cX_ne (p : Par a b) (i : ℕ) (hi : i < a + b) (h : i ≠ a) : cc K p (X ⟨i, hi⟩) = X ⟨⟨i, hi⟩, by simpa using h⟩ :=
  col_X_ne _ _ _
lemma cX_a (p : Par a b) (h : a < a + b) : cc K p (X ⟨a, h⟩) = X ⟨⟨b, by have := p.hab; omega⟩, f1_ix p⟩ := col_X_j _

lemma cX_ne_zero (p : Par a b) (i : ℕ) (hi : i < a + b) : cc K p (X ⟨i, hi⟩) ≠ 0 := by
  by_cases h : i = a
  · subst h; rw [cX_a]; exact X_ne_zero _
  · rw [cX_ne p i hi h]; exact X_ne_zero _

lemma three_one (p : Par a b) : a ≠ 3 * b := by
  intro h
  have hc := p.cop
  rw [h] at hc
  have : b = 1 := by
    have := Nat.Coprime.symm hc
    exact this.eq_one_of_dvd ⟨3, by ring⟩
  exact p.ne (by omega)

lemma cX_dist (p : Par a b) (r : ℕ) (h0 : 0 < r) (hr : r < a + b) :
    cc K p (X ⟨(r + b) % (a + b), Nat.mod_lt _ (by omega)⟩) ≠ cc K p (X ⟨(r + a) % (a + b), Nat.mod_lt _ (by omega)⟩) := by
  have hb := p.hb; have hab := p.hab; have h31 := three_one p
  have hm := mod_ne p r
  have m1 : (r + b) % (a + b) = r + b ∨ (r + b) % (a + b) + (a + b) = r + b := by
    by_cases h : r + b < a + b
    · left; exact Nat.mod_eq_of_lt h
    · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have m2 : (r + a) % (a + b) = r + a ∨ (r + a) % (a + b) + (a + b) = r + a := by
    by_cases h : r + a < a + b
    · left; exact Nat.mod_eq_of_lt h
    · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  intro h
  by_cases k1 : (r + b) % (a + b) = a
  · by_cases k2 : (r + a) % (a + b) = a
    · omega
    · rw [cX_ne p _ _ k2] at h
      simp only [k1] at h
      rw [cX_a] at h
      have := congrArg (fun x : {k : Fin (a + b) // k ≠ ia p} => x.1.1) (X_injective h)
      simp only at this
      omega
  · by_cases k2 : (r + a) % (a + b) = a
    · rw [cX_ne p _ _ k1] at h
      simp only [k2] at h
      rw [cX_a] at h
      have := congrArg (fun x : {k : Fin (a + b) // k ≠ ia p} => x.1.1) (X_injective h)
      simp only at this
      omega
    · rw [cX_ne p _ _ k1, cX_ne p _ _ k2] at h
      have := congrArg (fun x : {k : Fin (a + b) // k ≠ ia p} => x.1.1) (X_injective h)
      simp only at this
      omega

variable {α : K} {P C : ℕ → Rq K (a + b)} {N : ℕ}

lemma lead_mulX {D : Type*} [CommRing D] [IsDomain D] {c : Polynomial D} {x : D} (hc : c ≠ 0) (hx : x ≠ 0) :
    Lead (Polynomial.C x * Polynomial.X * c) c x := by
  have h1 : Polynomial.C x * Polynomial.X ≠ 0 := mul_ne_zero (by simpa using hx) Polynomial.X_ne_zero
  refine ⟨hc, hx, ?_, ?_⟩
  · rw [Polynomial.natDegree_mul h1 hc, Polynomial.natDegree_C_mul_X _ hx]; omega
  · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C_mul_X, mul_comm]

/-- On the first singular hypersurface nothing else goes wrong before time `2q`. -/
lemma sing_lead (p : Par a b) (hα : α ≠ 0) (S : Sol α a b P C N) (n : ℕ) (hn : n < N) (h2 : n < 2 * (a + b)) (hq : n ≠ a + b) :
    Lead (Ph K p (P n)) (Ph K p (C n)) (cc K p (X ⟨n % (a + b), Nat.mod_lt _ (by have := p.hb; omega)⟩)) := by
  have hb := p.hb; have hab := p.hab
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < a + b
    · rw [S.iP n h, S.iC n h, map_one, Ph_X]
      have e : (⟨n % (a + b), Nat.mod_lt _ (by omega)⟩ : Fin (a + b)) = ⟨n, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
      rw [e]
      have := lead_mulX (c := (1 : Polynomial (Sq K p))) one_ne_zero (cX_ne_zero (K := K) p n h)
      rwa [mul_one] at this
    · obtain ⟨r, rfl⟩ : ∃ r, n = r + (a + b) := ⟨n - (a + b), by omega⟩
      have hr0 : 0 < r := by omega
      have hr1 : r < a + b := by omega
      have e : (⟨(r + (a + b)) % (a + b), Nat.mod_lt _ (by omega)⟩ : Fin (a + b)) = ⟨r, hr1⟩ :=
        Fin.ext (by simp only [Nat.add_mod_right]; exact Nat.mod_eq_of_lt hr1)
      have c1 := congrArg (Ph K p) (S.r1 r hn)
      have c2 := congrArg (Ph K p) (S.r2 r hn)
      simp only [map_mul, map_sub, Ph_C] at c1 c2
      rw [S.iC r hr1, S.iP r hr1] at *
      rw [e]
      have hαC : (Polynomial.C (MvPolynomial.C α) : Polynomial (Sq K p)) ≠ 0 := by simpa using hα
      by_cases ha : r = a
      · subst ha
        have i2 := ih (r + r) (by omega) (by omega) (by omega) (by omega)
        rw [Cq p S (by omega), Pq p S (by omega), map_sub, map_mul, Ph_f, Ph_C] at c1
        rw [Cq p S (by omega), Ph_f] at c2
        have h1 : Ph K p (C (r + (r + b))) = -(Polynomial.C (MvPolynomial.C α) * Ph K p (C (r + r))) := by
          rw [map_one] at c1; linear_combination c1
        have h3 : Ph K p (P (r + (r + b))) = Polynomial.C (cc K p (X ⟨r, hr1⟩)) * Polynomial.X * Ph K p (C (r + (r + b))) := by
          rw [map_one, Ph_X] at c2; linear_combination c2
        rw [h3]
        exact lead_mulX (by rw [h1]; exact neg_ne_zero.mpr (mul_ne_zero hαC i2.c0)) (cX_ne_zero p r hr1)
      by_cases hb' : r = b
      · subst hb'
        have i2 := ih (r + r) (by omega) (by omega) (by omega) (by omega)
        rw [show r + a = a + r by ring, Cq p S (by omega), Pq p S (by omega), Ph_f, map_sub (Ph K p) (_ * _), map_mul, Ph_f, Ph_C] at c1
        rw [show r + a = a + r by ring, Cq p S (by omega), Ph_f] at c2
        have h1 : Ph K p (C (r + (a + r))) = Polynomial.C (MvPolynomial.C α) * Ph K p (C (r + r)) := by
          rw [map_one] at c1; linear_combination c1
        have h3 : Ph K p (P (r + (a + r))) = Polynomial.C (cc K p (X ⟨r, hr1⟩)) * Polynomial.X * Ph K p (C (r + (a + r))) := by
          rw [map_one, Ph_X] at c2; linear_combination c2
        rw [h3]
        exact lead_mulX (by rw [h1]; exact mul_ne_zero hαC i2.c0) (cX_ne_zero p r hr1)
      have i1 := ih (r + b) (by omega) (by omega) (by omega) (by omega)
      have i2 := ih (r + a) (by omega) (by omega) (by omega) (by omega)
      have i0 := ih r (by omega) (by omega) (by omega) (by omega)
      rw [S.iC r hr1, S.iP r hr1] at i0
      have e' : (⟨r % (a + b), Nat.mod_lt _ (by omega)⟩ : Fin (a + b)) = ⟨r, hr1⟩ := Fin.ext (Nat.mod_eq_of_lt hr1)
      rw [e'] at i0
      exact (lead_step i1 i2 i0 (cX_dist p r hr0 hr1) c1 c2).1

lemma Ph_ne (p : Par a b) {F : Rq K (a + b)} (h : Ph K p F ≠ 0) : ¬ f1 K p ∣ F := by
  rintro ⟨c, rfl⟩; exact h (by rw [map_mul, Ph_f, zero_mul])

lemma not_dvd_early (p : Par a b) (hα : α ≠ 0) (S : Sol α a b P C N) (n : ℕ) (hn : n < N) (h1 : a + b < n) (h2 : n < 2 * (a + b)) :
    ¬ f1 K p ∣ C n := Ph_ne p (sing_lead p hα S n hn h2 (by omega)).c0

/-- exact values at time `2q`, where the singularity is resolved -/
lemma at_2q (p : Par a b) (S : Sol α a b P C N) (hN : 2 * (a + b) < N) :
    cc K p (C (2 * (a + b))) = MvPolynomial.C (α ^ 2) * cc K p (C (a + a)) ∧
    cc K p (P (2 * (a + b))) = MvPolynomial.C (α ^ 2) * (cc K p (P (a + a)) + cc K p (C (a + a)) *
      (cc K p (P (b + b)) - cc K p (X ⟨0, by have := p.hb; omega⟩))) := by
  have hb := p.hb; have hab := p.hab
  have hf : cc K p (f1 K p) = 0 := col_sub _
  have ra := S.r1 a (by omega); have ra' := S.r2 a (by omega)
  have rb := S.r1 b (by omega); have rb' := S.r2 b (by omega)
  have rq := S.r1 (a + b) (by omega); have rq' := S.r2 (a + b) (by omega)
  rw [show b + a = a + b by ring] at rb rb'
  rw [Cq p S (by omega)] at *
  rw [Pq p S (by omega)] at *
  rw [S.iC a (by omega)] at ra ra'
  rw [S.iP a (by omega)] at ra'
  rw [S.iC b (by omega), S.iC (b + b) (by omega)] at rb rb'
  rw [S.iP b (by omega)] at rb'
  rw [show a + b + (a + b) = 2 * (a + b) by ring, show a + b + b = b + (a + b) by ring, show a + b + a = a + (a + b) by ring] at rq rq'
  set A := C (a + (a + b))
  set B := C (b + (a + b))
  set PA := P (a + (a + b))
  set PB := P (b + (a + b))
  set c2 := C (a + a)
  set p2 := P (a + a)
  set q2 := P (b + b)
  set Y := C (2 * (a + b))
  set Z := P (2 * (a + b))
  set x0 : Rq K (a + b) := X ⟨0, by omega⟩
  set f := f1 K p with hfd
  have hfd' : f = X ⟨b, by omega⟩ - X ⟨a, by omega⟩ := rfl
  set k : Rq K (a + b) := MvPolynomial.C α
  have hf0 : f ≠ 0 := lin_ne (f1_ix p)
  have eA : A = f * (x0 * c2 - p2) - k * c2 := by linear_combination ra
  have eB : B = f * (q2 - x0) + k := by linear_combination rb
  have eY : Y = A * B - k * A + k * c2 * B := by
    apply mul_right_cancel₀ hf0
    linear_combination rq + A * rb' - B * ra' - A * B * hfd'
  have eZ : Z = x0 * Y - k * (2 * f * (x0 * c2 - p2) * (q2 - x0) + k * (x0 * c2 - p2) - k * c2 * (q2 - x0)) := by
    apply mul_right_cancel₀ hf0
    rw [eY] at rq' ⊢
    rw [eA, eB] at rq' ⊢
    linear_combination rq'
  have hk : cc K p k = MvPolynomial.C α := cc_C p α
  have eY' : cc K p Y = MvPolynomial.C (α ^ 2) * cc K p c2 := by
    rw [eY, eA, eB]; simp only [map_sub, map_add, map_mul, hf, hk, map_pow]; ring
  refine ⟨eY', ?_⟩
  rw [eZ]
  have h2 : cc K p (2 : Rq K (a + b)) = 2 := map_ofNat _ 2
  simp only [map_sub, map_add, map_mul, hf, hk, eY', h2, map_pow]; ring

lemma not_dvd_2q (p : Par a b) (hα : α ≠ 0) (S : Sol α a b P C N) (hN : 2 * (a + b) < N) : ¬ f1 K p ∣ C (2 * (a + b)) := by
  have hb := p.hb; have hab := p.hab
  rw [dvd_iff_col (f1_ix p)]
  have h1 := not_dvd_early p hα S (a + a) (by omega) (by omega) (by omega)
  rw [dvd_iff_col (f1_ix p)] at h1
  have := (at_2q p S hN).1
  intro h; apply h1
  have h3 := this.symm.trans h
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exfalso; apply hα; have : α ^ 2 = 0 := by simpa using h4
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  · exact h4
end KdV
end part6

section part7
open MvPolynomial Cardinal
namespace KdV
variable {K : Type*} [Field K] {a b : ℕ}
variable {α : K} {P C : ℕ → Rq K (a + b)} {N : ℕ}

/-- no `C j` with `j ≥ q` divides the backward pole polynomial -/
lemma C_not_dvd_g (p : Par a b) (S : Sol α a b P C N) (n : ℕ) (hn : n < N) (h1 : a + b ≤ n) : ¬ C n ∣ g0 K p := by
  have hb := p.hb; have hab := p.hab
  intro hd
  by_cases h : a + b + b ≤ n
  · obtain ⟨c, hc⟩ := hd
    have g0' : g0 K p ≠ 0 := lin_ne (g0_ix p)
    have hc0 : c ≠ 0 := by rintro rfl; exact g0' (by rw [hc, mul_zero])
    have h2 := congrArg totalDegree hc
    rw [totalDegree_mul_of_isDomain (C_ne p S n hn) hc0, deg_C p S n hn] at h2
    have h3 := dc_two p n h
    have h4 : (g0 K p).totalDegree ≤ 1 := by
      refine (totalDegree_sub _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]; simp
    omega
  · obtain ⟨r, rfl⟩ : ∃ r, n = r + (a + b) := ⟨n - (a + b), by omega⟩
    have e := S.r1 r hn
    rw [S.iC r (by omega), S.iC (r + a) (by omega), S.iC (r + b) (by omega), S.iP (r + a) (by omega), S.iP (r + b) (by omega), mul_one, mul_one, mul_one] at e
    rw [e] at hd
    have := map_dvd (eval fun i : Fin (a + b) => if i.1 = b - 1 then (1 : K) else 0) hd
    simp only [map_sub, eval_X] at this
    rw [if_neg (by omega), if_neg (by omega), if_pos (by trivial), if_neg (by omega)] at this
    simp at this

abbrev Kp (K : Type*) [Field K] {a b : ℕ} (p : Par a b) := FractionRing (Sq K p)
noncomputable abbrev bar (K : Type*) [Field K] {a b : ℕ} (p : Par a b) : Rq K (a + b) →ₐ[K] Kp K p :=
  (Algebra.algHom K (Sq K p) (Kp K p)).comp (cc K p)

lemma bar_eq_zero (p : Par a b) (F : Rq K (a + b)) : bar K p F = 0 ↔ f1 K p ∣ F := by
  rw [dvd_iff_col (f1_ix p)]
  constructor
  · intro h
    apply IsFractionRing.injective (Sq K p) (Kp K p)
    rw [map_zero]; exact h
  · intro h
    change algebraMap (Sq K p) (Kp K p) (cc K p F) = 0
    rw [h, map_zero]
lemma bar_C (p : Par a b) (c : K) : bar K p (MvPolynomial.C c) = algebraMap K _ c := (bar K p).commutes c

/-- values on the singular hypersurface -/
noncomputable def xh (p : Par a b) (P C : ℕ → Rq K (a + b)) (m : ℕ) : Kp K p := bar K p (P m) / bar K p (C m)

/-- the window right after the singularity -/
noncomputable def psi (p : Par a b) (P C : ℕ → Rq K (a + b)) : Rq K (a + b) →ₐ[K] Kp K p :=
  aeval fun i => xh p P C (a + b + 1 + i.1)

lemma psi_X (p : Par a b) (i : ℕ) (h : i < a + b) : psi p P C (X ⟨i, h⟩) = xh p P C (a + b + 1 + i) := by simp [psi]
lemma psi_C (p : Par a b) (c : K) : psi p P C (MvPolynomial.C c) = algebraMap K _ c := (psi p P C).commutes c

lemma gauge (p : Par a b) (S : Sol α a b P C N) (n : ℕ) (hn : n < N) (h2 : 2 * (a + b) < n)
    (nz : ∀ i, a + b < i → i < n → bar K p (C i) ≠ 0) (j : ℕ) (hj : a + b + 1 + j ≤ n) :
    ∃ μ : Kp K p, μ ≠ 0 ∧ bar K p (C (a + b + 1 + j)) = μ * psi p P C (C j) ∧ bar K p (P (a + b + 1 + j)) = μ * psi p P C (P j) := by
  have hb := p.hb; have hab := p.hab
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h : j < a + b
    · have h0 := nz (a + b + 1 + j) (by omega) (by omega)
      refine ⟨_, h0, ?_, ?_⟩
      · rw [S.iC j h, map_one, mul_one]
      · rw [S.iP j h, psi_X, xh, mul_div_cancel₀ _ h0]
    · obtain ⟨r, rfl⟩ : ∃ r, j = r + (a + b) := ⟨j - (a + b), by omega⟩
      obtain ⟨u0, z0, c0, p0⟩ := ih r (by omega) (by omega)
      obtain ⟨ua, za, ca, pa⟩ := ih (r + a) (by omega) (by omega)
      obtain ⟨ub, zb, cb, pb⟩ := ih (r + b) (by omega) (by omega)
      have hz : psi p P C (C r) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at c0; exact nz _ (by omega) (by omega) c0
      have e1 := congrArg (bar K p) (S.r1 (a + b + 1 + r) (by omega))
      have e2 := congrArg (bar K p) (S.r2 (a + b + 1 + r) (by omega))
      have f1 := congrArg (psi p P C) (S.r1 r (by omega))
      have f2 := congrArg (psi p P C) (S.r2 r (by omega))
      rw [show a + b + 1 + r + (a + b) = a + b + 1 + (r + (a + b)) by ring, show a + b + 1 + r + b = a + b + 1 + (r + b) by ring, show a + b + 1 + r + a = a + b + 1 + (r + a) by ring] at e1 e2
      simp only [map_mul, map_sub, bar_C, psi_C] at e1 e2 f1 f2
      rw [c0, ca, cb, pa, pb] at e1
      have key : bar K p (C (a + b + 1 + (r + (a + b)))) = ua * ub / u0 * psi p P C (C (r + (a + b))) := by
        apply mul_right_cancel₀ (mul_ne_zero z0 hz)
        rw [e1]; field_simp; linear_combination -f1
      refine ⟨ua * ub / u0, div_ne_zero (mul_ne_zero za zb) z0, key, ?_⟩
      rw [c0, ca, cb, p0, key] at e2
      apply mul_right_cancel₀ (mul_ne_zero z0 hz)
      rw [e2]; field_simp; linear_combination -f2

abbrev ia' (p : Par a b) : Fin (a + b) := ⟨a - 1, by have := p.hb; have := p.hab; omega⟩

section tr
variable (p : Par a b) (S : Sol α a b P C N) (hN : 2 * (a + b) < N)
    (nz : ∀ i, a + b < i → i ≤ 2 * (a + b) → bar K p (C i) ≠ 0)
include S hN nz

lemma xh_b : xh p P C (a + b + 1 + (b - 1)) = bar K p (X ⟨b, by have := p.hab; omega⟩) := by
  have hb := p.hb; have hab := p.hab
  have h := congrArg (bar K p) (S.r2 b (by omega))
  rw [S.iC b (by omega), show b + a = a + b by ring, Cq p S (by omega), S.iP b (by omega)] at h
  have hf : bar K p (f1 K p) = 0 := (bar_eq_zero p _).mpr dvd_rfl
  rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_one, hf] at h
  rw [xh, show a + b + 1 + (b - 1) = b + (a + b) by omega, div_eq_iff (nz _ (by omega) (by omega))]
  linear_combination h

lemma bar_ab : bar K p (X ⟨a, by have := p.hb; omega⟩) = bar K p (X ⟨b, by have := p.hab; omega⟩) := by
  have hf : bar K p (f1 K p) = 0 := (bar_eq_zero p _).mpr dvd_rfl
  rw [map_sub] at hf; exact (sub_eq_zero.mp hf).symm

lemma xh_a : xh p P C (a + b + 1 + (a - 1)) = bar K p (X ⟨b, by have := p.hab; omega⟩) := by
  have hb := p.hb; have hab := p.hab
  have h := congrArg (bar K p) (S.r2 a (by omega))
  rw [S.iC a (by omega), Cq p S (by omega), S.iP a (by omega)] at h
  have hf : bar K p (f1 K p) = 0 := (bar_eq_zero p _).mpr dvd_rfl
  rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_one, hf, bar_ab p S hN nz] at h
  rw [xh, show a + b + 1 + (a - 1) = a + (a + b) by omega, div_eq_iff (nz _ (by omega) (by omega))]
  linear_combination h

/-- all initial values are rational functions of the window after the singularity -/
lemma back (E : IntermediateField K (Kp K p)) (hE : ∀ i, i < a + b → xh p P C (a + b + 1 + i) ∈ E)
    (k : ℕ) (hk : k < a + b) : bar K p (X ⟨k, hk⟩) ∈ E := by
  have hb := p.hb; have hab := p.hab
  have hB : bar K p (X ⟨b, by omega⟩) ∈ E := by rw [← xh_b p S hN nz]; exact hE _ (by omega)
  have pos : ∀ d k (hk : k < a + b), 0 < k → a + b - k = d → bar K p (X ⟨k, hk⟩) ∈ E := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro k hk h0 hd
      by_cases ha : k = a
      · subst ha; rw [bar_ab p S hN nz]; exact hB
      by_cases hb' : k = b
      · subst hb'; exact hB
      have hx : ∀ m, k < m → m ≤ 2 * (a + b) → m ≠ a + b → bar K p (C m) ≠ 0 ∧ xh p P C m ∈ E := by
        intro m h1 h2 h3
        by_cases h : m < a + b
        · rw [xh, S.iC m h, S.iP m h, map_one, div_one]
          exact ⟨one_ne_zero, ih (a + b - m) (by omega) m h (by omega) rfl⟩
        · refine ⟨nz m (by omega) h2, ?_⟩
          have := hE (m - (a + b + 1)) (by omega)
          rwa [show a + b + 1 + (m - (a + b + 1)) = m by omega] at this
      obtain ⟨z1, m1⟩ := hx (k + b) (by omega) (by omega) (by omega)
      obtain ⟨z2, m2⟩ := hx (k + a) (by omega) (by omega) (by omega)
      obtain ⟨z3, m3⟩ := hx (k + (a + b)) (by omega) (by omega) (by omega)
      have e1 := congrArg (bar K p) (S.r1 k (by omega))
      have e2 := congrArg (bar K p) (S.r2 k (by omega))
      rw [S.iC k hk] at e1 e2
      rw [S.iP k hk] at e2
      simp only [map_mul, map_sub, map_one, mul_one, bar_C] at e1 e2
      have hdiff : (xh p P C (k + b) - xh p P C (k + a)) * (bar K p (C (k + b)) * bar K p (C (k + a))) = bar K p (C (k + (a + b))) := by
        rw [e1, xh, xh]; field_simp
      have hne : xh p P C (k + b) - xh p P C (k + a) ≠ 0 := by
        intro h; rw [h, zero_mul] at hdiff; exact z3 hdiff.symm
      have : bar K p (X ⟨k, hk⟩) = xh p P C (k + (a + b)) + algebraMap K _ α / (xh p P C (k + b) - xh p P C (k + a)) := by
        have h4 : xh p P C (k + (a + b)) = bar K p (P (k + (a + b))) / bar K p (C (k + (a + b))) := rfl
        rw [h4, e2, ← hdiff]
        have := mul_ne_zero z1 z2
        field_simp; ring
      rw [this]
      exact E.add_mem m3 (E.div_mem (E.algebraMap_mem α) (E.sub_mem m1 m2))
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    obtain ⟨y1, y2⟩ := at_2q p S hN
    have y1' := congrArg (algebraMap (Sq K p) (Kp K p)) y1
    have y2' := congrArg (algebraMap (Sq K p) (Kp K p)) y2
    simp only [map_mul, map_add, map_sub] at y1' y2'
    have z2q := nz (2 * (a + b)) (by omega) le_rfl
    have z2a := nz (a + a) (by omega) (by omega)
    have m2q := hE (a + b - 1) (by omega)
    rw [show a + b + 1 + (a + b - 1) = 2 * (a + b) by omega] at m2q
    have m2a := hE (a - b - 1) (by omega)
    rw [show a + b + 1 + (a - b - 1) = a + a by omega] at m2a
    have m2b := pos _ (b + b) (by omega) (by omega) rfl
    rw [← S.iP (b + b) (by omega)] at m2b
    change bar K p (C (2 * (a + b))) = _ * bar K p (C (a + a)) at y1'
    change bar K p (P (2 * (a + b))) = _ * (bar K p (P (a + a)) + bar K p (C (a + a)) * (bar K p (P (b + b)) - bar K p (X ⟨0, _⟩))) at y2'
    have : bar K p (X ⟨0, hk⟩) = xh p P C (a + a) + bar K p (P (b + b)) - xh p P C (2 * (a + b)) := by
      rw [xh, xh, y2', y1']
      rw [y1'] at z2q
      have zz := left_ne_zero_of_mul z2q
      field_simp; ring
    rw [this]
    exact E.sub_mem (E.add_mem m2a m2b) m2q
  · exact pos _ k hk h0 rfl

lemma window_indep : AlgebraicIndependent K (fun k : {k : Fin (a + b) // k ≠ ia' p} => xh p P C (a + b + 1 + k.1.1)) := by
  have hb := p.hb; have hab := p.hab
  set y := fun k : {k : Fin (a + b) // k ≠ ia' p} => xh p P C (a + b + 1 + k.1.1) with hy
  have htop : IntermediateField.adjoin K (Set.range y) = ⊤ := by
    set E := IntermediateField.adjoin K (Set.range y)
    have hE : ∀ i, i < a + b → xh p P C (a + b + 1 + i) ∈ E := by
      intro i hi
      by_cases h : i = a - 1
      · subst h
        rw [xh_a p S hN nz, ← xh_b p S hN nz]
        exact IntermediateField.subset_adjoin _ _ ⟨⟨⟨b - 1, by omega⟩, g0_ix p⟩, rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨⟨⟨i, hi⟩, by simpa using h⟩, rfl⟩
    have hX := back p S hN nz E hE
    have hS : ∀ s : Sq K p, algebraMap (Sq K p) (Kp K p) s ∈ E := by
      intro s
      induction s using MvPolynomial.induction_on with
      | C c => exact E.algebraMap_mem c
      | add f g hf hg => rw [map_add]; exact E.add_mem hf hg
      | mul_X f k hf =>
        rw [map_mul]
        refine E.mul_mem hf ?_
        have := hX k.1.1 k.1.2
        change algebraMap (Sq K p) (Kp K p) (cc K p (X k.1)) ∈ E at this
        rwa [col_X_ne _ _ k.2] at this
    rw [eq_top_iff]
    intro x _
    obtain ⟨s, t, _, rfl⟩ := IsFractionRing.div_surjective (A := Sq K p) x
    exact E.div_mem (hS s) (hS t)
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range y)) (Kp K p) := by
    constructor
    intro x
    have hx : x ∈ IntermediateField.adjoin K (Set.range y) := by rw [htop]; trivial
    obtain ⟨r, hr, s, hs, rfl⟩ := (IntermediateField.mem_adjoin_iff_div (F := K)).mp hx
    rw [div_eq_mul_inv]
    exact (isAlgebraic_algebraMap (⟨r, hr⟩ : Algebra.adjoin K (Set.range y))).mul
      (isAlgebraic_algebraMap (⟨s, hs⟩ : Algebra.adjoin K (Set.range y))).inv
  have hind : AlgebraicIndependent K (fun k : {k : Fin (a + b) // k ≠ ia p} => algebraMap (Sq K p) (Kp K p) (X k)) :=
    (MvPolynomial.algebraicIndependent_X _ K).map' (f := Algebra.algHom K (Sq K p) (Kp K p)) (IsFractionRing.injective (Sq K p) (Kp K p))
  have hle := hind.lift_cardinalMk_le_trdeg
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K y ?_).1
  refine le_trans (le_of_eq ?_) hle
  congr 1
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]; simp

lemma psi_ker (F : Rq K (a + b)) (h : psi p P C F = 0) : g0 K p ∣ F := by
  have hb := p.hb; have hab := p.hab
  rw [dvd_iff_col (g0_ix p)]
  have e : psi p P C = (aeval fun k : {k : Fin (a + b) // k ≠ ia' p} => xh p P C (a + b + 1 + k.1.1)).comp (col _ _ (g0_ix p)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, hi⟩
    rw [AlgHom.comp_apply, psi_X]
    by_cases hk : i = a - 1
    · subst hk
      rw [col_X_j, aeval_X, xh_a p S hN nz, ← xh_b p S hN nz]
    · rw [col_X_ne _ _ (by simpa using hk), aeval_X]
  rw [e, AlgHom.comp_apply] at h
  exact (window_indep p S hN nz) (h.trans (map_zero _).symm)
end tr

/-- the first pole polynomial never divides a later denominator -/
theorem not_dvd_later (p : Par a b) (hα : α ≠ 0) (S : Sol α a b P C N)
    (n : ℕ) (hn : n < N) (hq : a + b < n) (pr : ∀ i, a + b ≤ i → i < n → Prime (C i)) : ¬ f1 K p ∣ C n := by
  have hb := p.hb; have hab := p.hab
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_trichotomy n (2 * (a + b)) with h | h | h
    · exact not_dvd_early p hα S n hn hq h
    · subst h; exact not_dvd_2q p hα S hn
    · have nz : ∀ i, a + b < i → i < n → bar K p (C i) ≠ 0 := by
        intro i h1 h2 h0
        exact ih i h2 (by omega) h1 (fun j h3 h4 => pr j h3 (by omega)) ((bar_eq_zero p _).mp h0)
      intro hd
      obtain ⟨j, rfl⟩ : ∃ j, n = a + b + 1 + j := ⟨n - (a + b + 1), by omega⟩
      obtain ⟨μ, hμ, h1, _⟩ := gauge p S _ hn h nz j le_rfl
      rw [(bar_eq_zero p _).mpr hd] at h1
      have h2 : psi p P C (C j) = 0 := (mul_eq_zero.mp h1.symm).resolve_left hμ
      have h3 := psi_ker p S (by omega) (fun i h3 h4 => nz i h3 (by omega)) _ h2
      have hp := pr j (by omega) (by omega)
      exact C_not_dvd_g p S j (by omega) (by omega) ((prime_lin (g0_ix p)).associated_of_dvd hp h3).dvd'
end KdV
end part7

section part8
open MvPolynomial
namespace KdV
variable {K : Type*} [Field K]

/-- numerators and denominators `(P n, C n)` built by exact division -/
noncomputable def tau (α : K) (a b : ℕ) : ℕ → Rq K (a + b) × Rq K (a + b)
  | n => if h : n < a + b then (X ⟨n, h⟩, 1) else
      if h' : 0 < a ∧ 0 < b then
        let c := dq ((tau α a b (n - a)).1 * (tau α a b (n - b)).2 - (tau α a b (n - b)).1 * (tau α a b (n - a)).2) (tau α a b (n - (a + b))).2
        (dq ((tau α a b (n - (a + b))).1 * c - MvPolynomial.C α * ((tau α a b (n - a)).2 * (tau α a b (n - b)).2)) (tau α a b (n - (a + b))).2, c)
      else (0, 1)
termination_by n => n
decreasing_by all_goals omega

noncomputable def tP (α : K) (a b n : ℕ) : Rq K (a + b) := (tau α a b n).1
noncomputable def tC (α : K) (a b n : ℕ) : Rq K (a + b) := (tau α a b n).2

variable {a b : ℕ}

lemma tau_lt (α : K) {n : ℕ} (h : n < a + b) : tau α a b n = (X ⟨n, h⟩, 1) := by
  rw [tau]; simp only [h, dite_true]

lemma tC_rec (p : Par a b) (α : K) (r : ℕ) : tC α a b (r + (a + b)) =
    dq (tP α a b (r + b) * tC α a b (r + a) - tP α a b (r + a) * tC α a b (r + b)) (tC α a b r) := by
  have hb := p.hb; have hab := p.hab
  have h : ¬ (r + (a + b) < a + b) := by omega
  have h' : 0 < a ∧ 0 < b := ⟨by omega, hb⟩
  unfold tC tP
  rw [tau]
  simp only [h, h', dite_false, and_self, dite_true, Nat.add_sub_cancel,
    show r + (a + b) - a = r + b by omega, show r + (a + b) - b = r + a by omega]

lemma tP_rec (p : Par a b) (α : K) (r : ℕ) : tP α a b (r + (a + b)) =
    dq (tP α a b r * tC α a b (r + (a + b)) - MvPolynomial.C α * (tC α a b (r + b) * tC α a b (r + a))) (tC α a b r) := by
  rw [tC_rec p]
  have hb := p.hb; have hab := p.hab
  have h : ¬ (r + (a + b) < a + b) := by omega
  have h' : 0 < a ∧ 0 < b := ⟨by omega, hb⟩
  unfold tC tP
  rw [tau]
  simp only [h, h', dite_false, and_self, dite_true, Nat.add_sub_cancel,
    show r + (a + b) - a = r + b by omega, show r + (a + b) - b = r + a by omega]

variable {α : K} {P C : ℕ → Rq K (a + b)} {N : ℕ}

/-- time shift preserves primality -/
lemma prime_step (p : Par a b) (S : Sol α a b P C N) (n : ℕ) (hn : n + 1 < N) (hq : a + b ≤ n) (hp : Prime (C n))
    (hf : ¬ f1 K p ∣ C (n + 1)) : Prime (C (n + 1)) := by
  apply prime_of_loc (prime_lin (f1_ix p)) hf
  obtain ⟨u, hu, h1, _⟩ := shift p S n hn
  have h2 := loc_prime hp (C_not_dvd_g p S n (by omega) hq)
  have h3 : Prime (EE α p (j0 K p (C n))) := (MulEquiv.prime_iff (EE α p)).mpr h2
  rw [EE_alg] at h3
  change Prime (j1 K p (C (n + 1)))
  rw [h1]
  exact Associated.prime ⟨hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩ h3

lemma ndvd_step (p : Par a b) (S : Sol α a b P C N) (m n : ℕ) (hn : n + 1 < N) (hmn : m < n) (hq : a + b ≤ m) (hp : Prime (C m))
    (h : ¬ C m ∣ C n) : ¬ C (m + 1) ∣ C (n + 1) := by
  intro hd
  obtain ⟨u, hu, h1, _⟩ := shift p S n hn
  obtain ⟨v, hv, h2, _⟩ := shift p S m (by omega)
  have h3 := map_dvd (j1 K p) hd
  rw [h1, h2, hv.mul_left_dvd, hu.dvd_mul_left, ← EE_alg, ← EE_alg, map_dvd_iff] at h3
  exact h (loc_dvd_prime hp (C_not_dvd_g p S m (by omega) hq) h3)

theorem main (p : Par a b) (hα : α ≠ 0) (N : ℕ) :
    Sol α a b (tP α a b) (tC α a b) N ∧ (∀ i, a + b ≤ i → i < N → Prime (tC α a b i)) ∧
      (∀ i j, a + b ≤ i → i < j → j < N → ¬ tC α a b i ∣ tC α a b j) := by
  have hb := p.hb; have hab := p.hab
  induction N with
  | zero =>
    refine ⟨⟨fun i h => ?_, fun i h => ?_, fun r h => by omega, fun r h => by omega⟩, fun i _ h => by omega, fun i j _ _ h => by omega⟩
    · rw [tP, tau_lt α h]
    · rw [tC, tau_lt α h]
  | succ N ih =>
    obtain ⟨S, pr, na⟩ := ih
    by_cases hN : N < a + b
    · exact ⟨⟨S.iP, S.iC, fun r h => by omega, fun r h => by omega⟩, fun i _ h => by omega, fun i j _ _ h => by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, N = r + (a + b) := ⟨N - (a + b), by omega⟩
    have nd : ∀ i j, i < j → j < r + (a + b) → a + b ≤ j → ¬ tC α a b j ∣ tC α a b i := by
      intro i j h1 h2 h3 hd
      have hj := pr j h3 h2
      by_cases h : i < a + b
      · rw [S.iC i h] at hd; exact hj.not_unit (isUnit_iff_dvd_one.mpr hd)
      · exact na i j (by omega) h1 h2 ((hj.associated_of_dvd (pr i (by omega) (by omega)) hd).symm.dvd)
    have d1 : tC α a b r ∣ tP α a b (r + b) * tC α a b (r + a) - tP α a b (r + a) * tC α a b (r + b) := by
      by_cases h : r < a + b
      · rw [S.iC r h]; exact one_dvd _
      obtain ⟨s, rfl⟩ : ∃ s, r = s + (a + b) := ⟨r - (a + b), by omega⟩
      have ra := S.r1 (s + a) (by omega); have ra' := S.r2 (s + a) (by omega)
      have rb := S.r1 (s + b) (by omega); have rb' := S.r2 (s + b) (by omega)
      rw [show s + a + b = s + (a + b) by ring] at ra ra'
      rw [show s + b + a = s + (a + b) by ring] at rb rb'
      rw [show s + (a + b) + b = s + b + (a + b) by ring, show s + (a + b) + a = s + a + (a + b) by ring]
      exact alg_dvd1 (α := MvPolynomial.C α) (pr := 0) (pr _ (by omega) (by omega)) (nd (s + a) _ (by omega) (by omega) (by omega)) (nd (s + b) _ (by omega) (by omega) (by omega))
        (S.r1 s (by omega)) ra (by rw [ra']; ring) rb (by rw [rb']; ring)
    have r1 : tC α a b (r + (a + b)) * tC α a b r = tP α a b (r + b) * tC α a b (r + a) - tP α a b (r + a) * tC α a b (r + b) := by
      rw [tC_rec p, mul_comm]; exact dq_spec d1
    have d2 : tC α a b r ∣ tP α a b r * tC α a b (r + (a + b)) - MvPolynomial.C α * (tC α a b (r + b) * tC α a b (r + a)) := by
      by_cases h : r < a + b
      · rw [S.iC r h]; exact one_dvd _
      obtain ⟨s, rfl⟩ : ∃ s, r = s + (a + b) := ⟨r - (a + b), by omega⟩
      have ra := S.r1 (s + a) (by omega); have ra' := S.r2 (s + a) (by omega)
      have rb := S.r1 (s + b) (by omega); have rb' := S.r2 (s + b) (by omega)
      rw [show s + a + b = s + (a + b) by ring] at ra ra'
      rw [show s + b + a = s + (a + b) by ring] at rb rb'
      rw [show s + (a + b) + b = s + b + (a + b) by ring, show s + (a + b) + a = s + a + (a + b) by ring] at r1 ⊢
      rw [← mul_assoc]
      exact alg_dvd2 (α := MvPolynomial.C α) (pr _ (by omega) (by omega)) (nd (s + a) _ (by omega) (by omega) (by omega)) (nd (s + b) _ (by omega) (by omega) (by omega))
        (S.r1 s (by omega)) (by rw [S.r2 s (by omega)]; ring) ra (by rw [ra']; ring) rb (by rw [rb']; ring) (by rw [← r1]; ring)
    have r2 : tP α a b (r + (a + b)) * tC α a b r = tP α a b r * tC α a b (r + (a + b)) - MvPolynomial.C α * (tC α a b (r + b) * tC α a b (r + a)) := by
      rw [tP_rec p, mul_comm]; exact dq_spec d2
    have S' : Sol α a b (tP α a b) (tC α a b) (r + (a + b) + 1) := by
      refine ⟨S.iP, S.iC, fun t h => ?_, fun t h => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
        · exact S.r1 t h
        · obtain rfl : t = r := by omega
          exact r1
      · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
        · exact S.r2 t h
        · obtain rfl : t = r := by omega
          exact r2
    have hf : 0 < r → ¬ f1 K p ∣ tC α a b (r + (a + b)) := fun h =>
      not_dvd_later p hα S' _ (by omega) (by omega) pr
    have hpN : Prime (tC α a b (r + (a + b))) := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; rw [zero_add, Cq p S' (by omega)]; exact prime_lin (f1_ix p)
      · obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
        have := hf h
        rw [show t + 1 + (a + b) = t + (a + b) + 1 by ring] at this S' ⊢
        exact prime_step p S' (t + (a + b)) (by omega) (by omega) (pr _ (by omega) (by omega)) this
    refine ⟨S', ?_, ?_⟩
    · intro i h1 h2
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | rfl
      · exact pr i h1 h
      · exact hpN
    · intro i j h1 h2 h3
      rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h | rfl
      · exact na i j h1 h2 h
      · by_cases hi : i = a + b
        · subst hi; rw [Cq p S' (by omega)]; exact hf (by omega)
        · obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
          obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
          rw [show t + 1 + (a + b) = t + (a + b) + 1 by ring] at S' ⊢
          exact ndvd_step p S' k (t + (a + b)) (by omega) (by omega) (by omega) (pr k (by omega) (by omega)) (na _ _ (by omega) (by omega) (by omega))
end KdV
end part8

section part9
open MvPolynomial Filter Topology
namespace KdV
variable {K : Type*} [Field K]

/-! ### The objects of the paper -/

/-- The mapping, Eqs. (4) and (9): `x_n = x_{n-q} - α / (x_{n-s₁} - x_{n-s₂})`, `q = s₁ + s₂`,
with independent initial values (indices start at 0). -/
noncomputable def orbit (α : K) (a b : ℕ) : ℕ → FractionRing (Rq K (a + b))
  | n => if h : n < a + b then algebraMap (Rq K (a + b)) _ (X ⟨n, h⟩) else
      if h' : 0 < a ∧ 0 < b then
        orbit α a b (n - (a + b)) - algebraMap (Rq K (a + b)) _ (MvPolynomial.C α) / (orbit α a b (n - a) - orbit α a b (n - b))
      else 0
termination_by n => n
decreasing_by all_goals omega

/-- The unreduced numerators and denominators `(a_n, b_n)`, Eqs. (10) and (11). -/
noncomputable def ab (α : K) (a b : ℕ) : ℕ → Rq K (a + b) × Rq K (a + b)
  | n => if h : n < a + b then (X ⟨n, h⟩, 1) else
      if h' : 0 < a ∧ 0 < b then
        let w := (ab α a b (n - a)).1 * (ab α a b (n - b)).2 - (ab α a b (n - b)).1 * (ab α a b (n - a)).2
        ((ab α a b (n - (a + b))).1 * w - MvPolynomial.C α * (ab α a b (n - a)).2 * (ab α a b (n - b)).2 * (ab α a b (n - (a + b))).2,
          (ab α a b (n - (a + b))).2 * w)
      else (0, 1)
termination_by n => n
decreasing_by all_goals omega

/-- `w_n = a_{n-s₁} b_{n-s₂} - a_{n-s₂} b_{n-s₁}` -/
noncomputable def w (α : K) (a b n : ℕ) : Rq K (a + b) :=
  (ab α a b (n - a)).1 * (ab α a b (n - b)).2 - (ab α a b (n - b)).1 * (ab α a b (n - a)).2

variable {a b : ℕ} {α : K}

lemma sol (p : Par a b) (hα : α ≠ 0) (N : ℕ) : Sol α a b (tP α a b) (tC α a b) N := (main p hα N).1
lemma C_prime (p : Par a b) (hα : α ≠ 0) (n : ℕ) (h : a + b ≤ n) : Prime (tC α a b n) := (main p hα (n + 1)).2.1 n h (by omega)
lemma C_nz (p : Par a b) (hα : α ≠ 0) (n : ℕ) : tC α a b n ≠ 0 := C_ne p (sol p hα (n + 1)) n (by omega)

lemma C_rel (p : Par a b) (hα : α ≠ 0) {i j : ℕ} (h : i ≠ j) : IsRelPrime (tC α a b i) (tC α a b j) := by
  have hb := p.hb
  wlog hij : i < j generalizing i j
  · exact (this h.symm (by omega)).symm
  by_cases hi : i < a + b
  · rw [(sol p hα (i + 1)).iC i hi]; exact isRelPrime_one_left
  · exact ((C_prime p hα i (by omega)).irreducible.isRelPrime_iff_not_dvd).mpr ((main p hα (j + 1)).2.2 i j (by omega) hij (by omega))

lemma PC_rel (p : Par a b) (hα : α ≠ 0) (n : ℕ) : IsRelPrime (tP α a b n) (tC α a b n) := by
  have hb := p.hb; have hab := p.hab
  by_cases hn : n < a + b
  · rw [(sol p hα (n + 1)).iC n hn]; exact isRelPrime_one_right
  · obtain ⟨r, rfl⟩ : ∃ r, n = r + (a + b) := ⟨n - (a + b), by omega⟩
    have hp := C_prime p hα (r + (a + b)) (by omega)
    refine ((hp.irreducible.isRelPrime_iff_not_dvd).mpr fun hd => ?_).symm
    have e := (sol p hα (r + (a + b) + 1)).r2 r (by omega)
    have h1 : tC α a b (r + (a + b)) ∣ MvPolynomial.C α * (tC α a b (r + b) * tC α a b (r + a)) := by
      have := dvd_sub (Dvd.intro_left (tP α a b r) rfl : tC α a b (r + (a + b)) ∣ tP α a b r * tC α a b (r + (a + b))) (hd.mul_right (tC α a b r))
      rw [e] at this
      convert this using 1; ring
    have hu : IsUnit (MvPolynomial.C α : Rq K (a + b)) := (isUnit_iff_ne_zero.mpr hα).map MvPolynomial.C
    rw [hu.dvd_mul_left] at h1
    rcases hp.dvd_or_dvd h1 with h | h
    · exact hp.not_unit (C_rel p hα (by omega : r + (a + b) ≠ r + b) dvd_rfl h)
    · exact hp.not_unit (C_rel p hα (by omega : r + (a + b) ≠ r + a) dvd_rfl h)

noncomputable abbrev al (K : Type*) [Field K] (q : ℕ) : Rq K q →+* FractionRing (Rq K q) := algebraMap _ _
lemma al_inj {q : ℕ} : Function.Injective (al K q) := IsFractionRing.injective _ _
lemma al_ne {q : ℕ} {F : Rq K q} (h : F ≠ 0) : al K q F ≠ 0 := by
  intro h0; exact h (al_inj (by rw [h0, map_zero]))

lemma orbit_rec (p : Par a b) (r : ℕ) : orbit α a b (r + (a + b)) =
    orbit α a b r - al K (a + b) (MvPolynomial.C α) / (orbit α a b (r + b) - orbit α a b (r + a)) := by
  have hb := p.hb; have hab := p.hab
  have h : ¬ (r + (a + b) < a + b) := by omega
  have h' : 0 < a ∧ 0 < b := ⟨by omega, hb⟩
  rw [orbit]
  simp only [h, h', dite_false, and_self, dite_true, Nat.add_sub_cancel,
    show r + (a + b) - a = r + b by omega, show r + (a + b) - b = r + a by omega]

lemma PC_diff (p : Par a b) (hα : α ≠ 0) (r : ℕ) :
    al K (a + b) (tP α a b (r + b)) / al K _ (tC α a b (r + b)) - al K _ (tP α a b (r + a)) / al K _ (tC α a b (r + a))
      = al K _ (tC α a b (r + (a + b))) * al K _ (tC α a b r) / (al K _ (tC α a b (r + b)) * al K _ (tC α a b (r + a))) := by
  have e1 := congrArg (al K (a + b)) ((sol p hα (r + (a + b) + 1)).r1 r (by omega))
  simp only [map_mul, map_sub] at e1
  have h1 := al_ne (C_nz p hα (r + b)); have h2 := al_ne (C_nz p hα (r + a))
  rw [e1]; field_simp

lemma orbit_eq (p : Par a b) (hα : α ≠ 0) (n : ℕ) :
    orbit α a b n = al K (a + b) (tP α a b n) / al K (a + b) (tC α a b n) := by
  have hb := p.hb; have hab := p.hab
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < a + b
    · rw [orbit]; simp only [hn, dite_true]
      rw [(sol p hα (n + 1)).iC n hn, (sol p hα (n + 1)).iP n hn, map_one, div_one]
    · obtain ⟨r, rfl⟩ : ∃ r, n = r + (a + b) := ⟨n - (a + b), by omega⟩
      rw [orbit_rec p, ih r (by omega), ih (r + b) (by omega), ih (r + a) (by omega), PC_diff p hα]
      have e2 := congrArg (al K (a + b)) ((sol p hα (r + (a + b) + 1)).r2 r (by omega))
      simp only [map_mul, map_sub] at e2
      have h0 := al_ne (C_nz p hα r); have h1 := al_ne (C_nz p hα (r + b)); have h2 := al_ne (C_nz p hα (r + a))
      have h3 := al_ne (C_nz p hα (r + (a + b)))
      field_simp
      linear_combination -e2

/-- **No division by zero:** the orbit of a generic point never hits a pole. -/
theorem orbit_defined (p : Par a b) (hα : α ≠ 0) (r : ℕ) : orbit α a b (r + b) ≠ orbit α a b (r + a) := by
  intro h
  have h2 := PC_diff p hα r
  rw [← orbit_eq p hα, ← orbit_eq p hα, h, sub_self] at h2
  exact div_ne_zero (mul_ne_zero (al_ne (C_nz p hα _)) (al_ne (C_nz p hα _))) (mul_ne_zero (al_ne (C_nz p hα _)) (al_ne (C_nz p hα _))) h2.symm

lemma assoc_deg {q : ℕ} {F G : Rq K q} (h : Associated F G) : F.totalDegree = G.totalDegree := by
  by_cases h0 : F = 0
  · rw [h0] at h ⊢; rw [(associated_zero_iff_eq_zero _).mp h.symm]
  obtain ⟨u, rfl⟩ := h
  have hu : (u : Rq K q) ≠ 0 := u.ne_zero
  rw [totalDegree_mul_of_isDomain h0 hu, ((isUnit_iff_totalDegree_of_isReduced).mp u.isUnit).2, add_zero]

/-- **Exact degree of every iterate.** Whenever `x_n = u / v` in lowest terms, `deg u = d_n + 1` and `deg v = d_n`. -/
theorem reduced_degree (p : Par a b) (hα : α ≠ 0) (n : ℕ) (u v : Rq K (a + b)) (hv : v ≠ 0) (huv : IsRelPrime u v)
    (hx : orbit α a b n = al K (a + b) u / al K (a + b) v) :
    u.totalDegree = dc a b n + 1 ∧ v.totalDegree = dc a b n := by
  have hC := C_nz p hα n
  rw [orbit_eq p hα, div_eq_div_iff (al_ne hC) (al_ne hv), ← map_mul, ← map_mul] at hx
  have e := al_inj hx
  have hr := PC_rel p hα n
  have S := sol p hα (n + 1)
  have d1 : v ∣ tC α a b n := huv.symm.dvd_of_dvd_mul_left ⟨tP α a b n, by rw [← e]; ring⟩
  have d2 : tC α a b n ∣ v := hr.symm.dvd_of_dvd_mul_left ⟨u, by rw [e]; ring⟩
  have a1 : Associated v (tC α a b n) := associated_of_dvd_dvd d1 d2
  have d3 : u ∣ tP α a b n := huv.dvd_of_dvd_mul_right ⟨tC α a b n, e⟩
  have d4 : tP α a b n ∣ u := hr.dvd_of_dvd_mul_right ⟨v, e.symm⟩
  have a2 : Associated u (tP α a b n) := associated_of_dvd_dvd d3 d4
  exact ⟨by rw [assoc_deg a2, deg_P p S n (by omega)], by rw [assoc_deg a1, deg_C p S n (by omega)]⟩

/-! ### Conjecture 1 -/

noncomputable def FF (α : K) (a b : ℕ) : ℕ → Rq K (a + b)
  | n => if h : n < a + b ∨ a = 0 ∨ b = 0 then 1 else
      FF α a b (n - (a + b)) * FF α a b (n - a) * FF α a b (n - b) * tC α a b (n - (a + b)) ^ 2
termination_by n => n
decreasing_by all_goals omega

lemma FF_rec (p : Par a b) (r : ℕ) : FF α a b (r + (a + b)) = FF α a b r * FF α a b (r + b) * FF α a b (r + a) * tC α a b r ^ 2 := by
  have hb := p.hb; have hab := p.hab
  have h : ¬ (r + (a + b) < a + b ∨ a = 0 ∨ b = 0) := by omega
  rw [FF]
  simp only [h, dite_false, Nat.add_sub_cancel,
    show r + (a + b) - a = r + b by omega, show r + (a + b) - b = r + a by omega]

lemma ab_rec (p : Par a b) (r : ℕ) : ab α a b (r + (a + b)) =
    ((ab α a b r).1 * w α a b (r + (a + b)) - MvPolynomial.C α * (ab α a b (r + b)).2 * (ab α a b (r + a)).2 * (ab α a b r).2,
      (ab α a b r).2 * w α a b (r + (a + b))) := by
  have hb := p.hb; have hab := p.hab
  have h : ¬ (r + (a + b) < a + b) := by omega
  have h' : 0 < a ∧ 0 < b := ⟨by omega, hb⟩
  rw [ab]
  simp only [w, h, h', dite_false, and_self, dite_true, Nat.add_sub_cancel,
    show r + (a + b) - a = r + b by omega, show r + (a + b) - b = r + a by omega]

lemma ab_eq (p : Par a b) (hα : α ≠ 0) (n : ℕ) : (ab α a b n).1 = tP α a b n * FF α a b n ∧ (ab α a b n).2 = tC α a b n * FF α a b n := by
  have hb := p.hb; have hab := p.hab
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < a + b
    · rw [ab, FF]; simp only [hn, dite_true, true_or]
      rw [(sol p hα (n + 1)).iC n hn, (sol p hα (n + 1)).iP n hn]; simp
    · obtain ⟨r, rfl⟩ : ∃ r, n = r + (a + b) := ⟨n - (a + b), by omega⟩
      have i0 := ih r (by omega); have i1 := ih (r + b) (by omega); have i2 := ih (r + a) (by omega)
      have e1 := (sol p hα (r + (a + b) + 1)).r1 r (by omega)
      have e2 := (sol p hα (r + (a + b) + 1)).r2 r (by omega)
      rw [ab_rec p, w, show r + (a + b) - a = r + b by omega, show r + (a + b) - b = r + a by omega, i0.1, i0.2, i1.1, i1.2, i2.1, i2.2, FF_rec p]
      constructor
      · linear_combination (-(tP α a b r * FF α a b r * FF α a b (r + b) * FF α a b (r + a))) * e1 - (FF α a b r * FF α a b (r + b) * FF α a b (r + a) * tC α a b r) * e2
      · linear_combination (-(tC α a b r * FF α a b r * FF α a b (r + b) * FF α a b (r + a))) * e1

lemma w_eq (p : Par a b) (hα : α ≠ 0) (r : ℕ) :
    w α a b (r + (a + b)) = FF α a b (r + b) * FF α a b (r + a) * tC α a b (r + (a + b)) * tC α a b r := by
  have e1 := (sol p hα (r + (a + b) + 1)).r1 r (by omega)
  rw [w, show r + (a + b) - a = r + b by omega, show r + (a + b) - b = r + a by omega, (ab_eq p hα _).1, (ab_eq p hα _).1, (ab_eq p hα _).2, (ab_eq p hα _).2]
  linear_combination (-(FF α a b (r + b) * FF α a b (r + a))) * e1

/-- **Conjecture 1 of van der Kamp:** `w_n²` divides `g_{n+q} = gcd(a_{n+q}, b_{n+q})`. -/
theorem conjecture_one (p : Par a b) (hα : α ≠ 0) (n : ℕ) (hn : a + b ≤ n) :
    w α a b n ^ 2 ∣ (ab α a b (n + (a + b))).1 ∧ w α a b n ^ 2 ∣ (ab α a b (n + (a + b))).2 := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + (a + b) := ⟨n - (a + b), by omega⟩
  have key : w α a b (r + (a + b)) ^ 2 ∣ FF α a b (r + (a + b) + (a + b)) := by
    have h1 := FF_rec (α := α) p (r + (a + b))
    have h2 := FF_rec (α := α) p (r + a)
    have h3 := FF_rec (α := α) p r
    rw [show r + (a + b) + a = r + a + (a + b) by ring, h2, show r + a + b = r + (a + b) by ring, h3] at h1
    rw [h1, w_eq p hα]
    exact ⟨FF α a b r ^ 2 * tC α a b r ^ 2 * FF α a b (r + (a + b) + b) * FF α a b (r + a) * FF α a b (r + a + a) * tC α a b (r + a) ^ 2, by ring⟩
  rw [(ab_eq p hα _).1, (ab_eq p hα _).2]
  exact ⟨key.mul_left _, key.mul_left _⟩
end KdV
end part9

section part10
open MvPolynomial Filter Topology
namespace KdV
variable {K : Type*} [Field K] {a b : ℕ} {α : K}

/-- distance of `d_n` from `n²/(2 s₁ s₂)` -/
noncomputable def hh (a b n : ℕ) : ℝ := (dc a b n : ℝ) - (n : ℝ) ^ 2 / (2 * a * b)

lemma dc_bound (p : Par a b) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, |hh a b n| ≤ M + M * n := by
  have hb := p.hb; have hab := p.hab
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  set u : ℕ → ℝ := fun n => hh a b (n + a) - hh a b n with hu
  have per : ∀ n, u (n + b) = u n := by
    intro n
    have h := (dc_add p n).1
    have h2 : (dc a b (n + (a + b)) : ℝ) + dc a b n = dc a b (n + b) + dc a b (n + a) + 1 := by exact_mod_cast h
    simp only [hu, hh, show n + b + a = n + (a + b) by ring]
    push_cast
    have : ((n : ℝ) + (a + b)) ^ 2 / (2 * a * b) - (n + b) ^ 2 / (2 * a * b) - ((n + a) ^ 2 / (2 * a * b) - n ^ 2 / (2 * a * b)) = 1 := by
      field_simp; ring
    linarith
  have per2 : ∀ k n, u (n + b * k) = u n := by
    intro k; induction k with
    | zero => intro n; simp
    | succ k ih => intro n; rw [show n + b * (k + 1) = (n + b * k) + b by ring, per, ih]
  set M : ℝ := ∑ i ∈ Finset.range b, |u i| + ∑ i ∈ Finset.range a, |hh a b i| with hM
  have M1 : 0 ≤ ∑ i ∈ Finset.range b, |u i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have M2 : 0 ≤ ∑ i ∈ Finset.range a, |hh a b i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have uM : ∀ n, |u n| ≤ M := by
    intro n
    have : u n = u (n % b) := by conv_lhs => rw [← Nat.mod_add_div n b]; rw [per2]
    rw [this]
    have := Finset.single_le_sum (f := fun i => |u i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.mod_lt n hb))
    linarith
  refine ⟨M, by linarith, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hM0 : 0 ≤ M := by linarith
    by_cases h : n < a
    · have := Finset.single_le_sum (f := fun i => |hh a b i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr h)
      have : 0 ≤ M * n := mul_nonneg hM0 (Nat.cast_nonneg _)
      linarith
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + a := ⟨n - a, by omega⟩
      have i := ih m (by omega)
      have e : hh a b (m + a) = hh a b m + u m := by simp only [hu]; ring
      rw [e]
      have a1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
      push_cast
      have := abs_add_le (hh a b m) (u m)
      have := uM m
      nlinarith

/-- `d_{n+k} / n² → 1/(2 s₁ s₂)` for every fixed `k` -/
theorem growth_shift (p : Par a b) (k : ℕ) :
    Tendsto (fun n : ℕ => (dc a b (n + k) : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 ((1 : ℝ) / (2 * (a : ℝ) * (b : ℝ)))) := by
  obtain ⟨M, hM, h⟩ := dc_bound p
  have t1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have t2 : Tendsto (fun n : ℕ => (1 + k * ((1 : ℝ) / n)) ^ 2 / (2 * (a : ℝ) * (b : ℝ))) atTop (𝓝 ((1 : ℝ) / (2 * (a : ℝ) * (b : ℝ)))) := by
    have := (((t1.const_mul (k : ℝ)).const_add 1).pow 2).div_const (2 * a * b : ℝ)
    simpa using this
  have t3 : Tendsto (fun n : ℕ => hh a b (n + k) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have t4 : Tendsto (fun n : ℕ => (M + M * k) * ((1 : ℝ) / n) ^ 2 + M * (1 / n)) atTop (𝓝 0) := by
      have := ((t1.pow 2).const_mul (M + M * k)).add (t1.const_mul M)
      simpa using this
    refine squeeze_zero_norm' ?_ t4
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := h (n + k)
    push_cast at h1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hn' 2), div_le_iff₀ (pow_pos hn' 2)]
    have : ((M + M * k) * ((1 : ℝ) / n) ^ 2 + M * (1 / n)) * n ^ 2 = M + M * k + M * n := by field_simp
    rw [this]; linarith
  have := t2.add t3
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast p.hb.ne'
  have ha' : (a : ℝ) ≠ 0 := by have := p.hab; exact_mod_cast (by omega : a ≠ 0)
  simp only [hh]; push_cast
  field_simp; ring

/-- **Growth of the degree:** `deg x_n ∼ n² / (2 s₁ s₂)`. -/
theorem growth (p : Par a b) :
    Tendsto (fun n : ℕ => ((dc a b n : ℝ) + 1) / (n : ℝ) ^ 2) atTop (𝓝 ((1 : ℝ) / (2 * (a : ℝ) * (b : ℝ)))) := by
  have t1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have := (growth_shift p 0).add (t1.pow 2)
  simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  refine this.congr fun n => ?_
  rw [add_div, div_pow, one_pow]

/-! ### The projective mapping -/

/-- Write the `n`-th iterate `(x_n, …, x_{n+q-1})` as `(N_0 / D, …, N_{q-1} / D)` without a factor common to all
`q + 1` polynomials. Then `deg D = d_n + … + d_{n+q-1}` and every `N_i` has degree one more. So the degree of the
`n`-th iterate in projective space is exactly `1 + d_n + … + d_{n+q-1}`. -/
theorem projective_degree (p : Par a b) (hα : α ≠ 0) (n : ℕ) (D : Rq K (a + b)) (Nn : ℕ → Rq K (a + b)) (hD : D ≠ 0)
    (hx : ∀ i < a + b, orbit α a b (n + i) = al K (a + b) (Nn i) / al K (a + b) D)
    (red : ∀ d, d ∣ D → (∀ i < a + b, d ∣ Nn i) → IsUnit d) :
    D.totalDegree = ∑ i ∈ Finset.range (a + b), dc a b (n + i) ∧
      ∀ i < a + b, (Nn i).totalDegree = 1 + ∑ i ∈ Finset.range (a + b), dc a b (n + i) := by
  have hb := p.hb
  have e : ∀ i < a + b, Nn i * tC α a b (n + i) = tP α a b (n + i) * D := by
    intro i hi
    have h := hx i hi
    rw [orbit_eq p hα, div_eq_div_iff (al_ne (C_nz p hα _)) (al_ne hD), ← map_mul, ← map_mul] at h
    exact (al_inj h).symm
  have d1 : ∀ i ∈ Finset.range (a + b), tC α a b (n + i) ∣ D := by
    intro i hi
    exact (PC_rel p hα (n + i)).symm.dvd_of_dvd_mul_left ⟨Nn i, by rw [← e i (Finset.mem_range.mp hi)]; ring⟩
  obtain ⟨c, hc⟩ : (∏ i ∈ Finset.range (a + b), tC α a b (n + i)) ∣ D := by
    refine Finset.prod_dvd_of_isRelPrime ?_ d1
    intro i _ j _ hij
    exact C_rel p hα (by omega)
  have hNi : ∀ i < a + b, Nn i = tP α a b (n + i) * (c * ∏ j ∈ (Finset.range (a + b)).erase i, tC α a b (n + j)) := by
    intro i hi
    apply mul_right_cancel₀ (C_nz p hα (n + i))
    rw [e i hi, hc, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hi)]; ring
  have hcu : IsUnit c := red c ⟨_, by rw [hc]; ring⟩ fun i hi => ⟨tP α a b (n + i) * ∏ j ∈ (Finset.range (a + b)).erase i, tC α a b (n + j), by rw [hNi i hi]; ring⟩
  have dprod : ∀ s : Finset ℕ, (∏ i ∈ s, tC α a b (n + i)).totalDegree = ∑ i ∈ s, dc a b (n + i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, totalDegree_mul_of_isDomain (C_nz p hα _) (Finset.prod_ne_zero_iff.mpr fun j _ => C_nz p hα _), ih,
        deg_C p (sol p hα (n + i + 1)) (n + i) (by omega)]
  constructor
  · rw [← dprod]
    exact (assoc_deg ⟨hcu.unit, by rw [IsUnit.unit_spec, hc]⟩).symm
  · intro i hi
    have S := sol p hα (n + i + 1)
    have hP : tP α a b (n + i) ≠ 0 := by
      intro h
      have := deg_P p S (n + i) (by omega)
      rw [h] at this; simp at this
    have a1 : Associated (tP α a b (n + i) * ∏ j ∈ (Finset.range (a + b)).erase i, tC α a b (n + j)) (Nn i) :=
      ⟨hcu.unit, by rw [IsUnit.unit_spec, hNi i hi]; ring⟩
    rw [← assoc_deg a1, totalDegree_mul_of_isDomain hP (Finset.prod_ne_zero_iff.mpr fun j _ => C_nz p hα _), dprod,
      deg_P p S (n + i) (by omega), ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi)]
    omega

/-- **Growth of the projective degree:** `∼ (s₁ + s₂) n² / (2 s₁ s₂)`. -/
theorem projective_growth (p : Par a b) :
    Tendsto (fun n : ℕ => (1 + ∑ i ∈ Finset.range (a + b), (dc a b (n + i) : ℝ)) / (n : ℝ) ^ 2) atTop (𝓝 (((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ)))) := by
  have t1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have t2 := tendsto_finsetSum (Finset.range (a + b)) fun i _ => growth_shift p i
  have := (t1.pow 2).add t2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  have e : ((a + b : ℕ) : ℝ) * (1 / (2 * a * b)) = (a + b) / (2 * a * b) := by push_cast; ring
  rw [e] at this
  refine this.congr fun n => ?_
  rw [add_div, div_pow, one_pow, Finset.sum_div]
end KdV
end part10

section part11
open MvPolynomial
namespace KdV
variable {K : Type*} [Field K] {a b : ℕ} {α : K}

/-- The `n`-th iterate of the projective mapping of Section 4.2, computed without removing common factors, with the
last initial coordinate set to 1. First entry: the coordinates `0, …, q-1`; second entry: the last coordinate. -/
noncomputable def proj (α : K) (a b : ℕ) : ℕ → (ℕ → Rq K (a + b)) × Rq K (a + b)
  | 0 => (fun i => if h : i < a + b then X ⟨i, h⟩ else 0, 1)
  | n + 1 =>
    let W := (proj α a b n).1 b - (proj α a b n).1 a
    (fun i => if i + 1 < a + b then (proj α a b n).1 (i + 1) * W
      else (proj α a b n).1 0 * W - MvPolynomial.C α * (proj α a b n).2 ^ 2, (proj α a b n).2 * W)

lemma proj_W (p : Par a b) (hα : α ≠ 0) (n : ℕ)
    (h : ∀ i < a + b, (proj α a b n).1 i * tC α a b (n + i) = tP α a b (n + i) * (proj α a b n).2) :
    ((proj α a b n).1 b - (proj α a b n).1 a) * (tC α a b (n + a) * tC α a b (n + b)) =
      (proj α a b n).2 * (tC α a b (n + (a + b)) * tC α a b n) := by
  have hb := p.hb; have hab := p.hab
  have r1 := (sol p hα (n + (a + b) + 1)).r1 n (by omega)
  linear_combination tC α a b (n + a) * h b (by omega) - tC α a b (n + b) * h a (by omega) - (proj α a b n).2 * r1

/-- The coordinates represent the orbit: coordinate `i` divided by the last one is `x_{n+i} = P_{n+i} / C_{n+i}`. -/
theorem proj_eq (p : Par a b) (hα : α ≠ 0) (n : ℕ) :
    ∀ i < a + b, (proj α a b n).1 i * tC α a b (n + i) = tP α a b (n + i) * (proj α a b n).2 := by
  have hb := p.hb; have hab := p.hab
  induction n with
  | zero =>
    intro i hi
    have S := sol p hα (i + 1)
    simp only [proj, hi, dite_true, zero_add, S.iC i hi, S.iP i hi]
  | succ n ih =>
    intro i hi
    have w := proj_W p hα n ih
    by_cases h : i + 1 < a + b
    · simp only [proj, h, if_true]
      rw [show n + 1 + i = n + (i + 1) by ring]
      linear_combination ((proj α a b n).1 b - (proj α a b n).1 a) * ih (i + 1) h
    · obtain rfl : i = a + b - 1 := by omega
      simp only [proj, h, if_false]
      rw [show n + 1 + (a + b - 1) = n + (a + b) by omega]
      have r2 := (sol p hα (n + (a + b) + 1)).r2 n (by omega)
      have h0 := ih 0 (by omega)
      rw [add_zero] at h0
      apply mul_right_cancel₀ (mul_ne_zero (C_nz p hα n) (mul_ne_zero (C_nz p hα (n + a)) (C_nz p hα (n + b))))
      linear_combination ((proj α a b n).1 b - (proj α a b n).1 a) * tC α a b (n + (a + b)) * (tC α a b (n + a) * tC α a b (n + b)) * h0
        - (proj α a b n).2 * ((proj α a b n).1 b - (proj α a b n).1 a) * (tC α a b (n + a) * tC α a b (n + b)) * r2
        + MvPolynomial.C α * (proj α a b n).2 * (tC α a b (n + a) * tC α a b (n + b)) * w

lemma proj_last (p : Par a b) (hα : α ≠ 0) (n : ℕ) :
    (proj α a b (n + 1)).2 * (tC α a b (n + a) * tC α a b (n + b)) =
      (proj α a b n).2 ^ 2 * (tC α a b (n + (a + b)) * tC α a b n) := by
  have w := proj_W p hα n (proj_eq p hα n)
  simp only [proj]
  linear_combination (proj α a b n).2 * w

lemma proj_last_nz (p : Par a b) (hα : α ≠ 0) (n : ℕ) : (proj α a b n).2 ≠ 0 := by
  induction n with
  | zero => simp [proj]
  | succ n ih =>
    intro h
    have := proj_last p hα n
    rw [h, zero_mul] at this
    exact mul_ne_zero (pow_ne_zero 2 ih) (mul_ne_zero (C_nz p hα _) (C_nz p hα _)) this.symm

lemma mult_zero {R : Type*} [CommRing R] {x y : R} (h : ¬ x ∣ y) : multiplicity x y = 0 := by
  by_contra h0
  exact h ((dvd_pow_self x h0).trans (pow_multiplicity_dvd x y))

lemma mult_self {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R] {x : R} (h : Prime x) : multiplicity x x = 1 := by
  exact h.irreducible.multiplicity_self

lemma mult_C (p : Par a b) (hα : α ≠ 0) {m : ℕ} (hm : a + b ≤ m) (j : ℕ) :
    multiplicity (tC α a b m) (tC α a b j) = if j = m then 1 else 0 := by
  have hp := C_prime p hα m hm
  split_ifs with h
  · subst h; exact mult_self hp
  · refine mult_zero fun hd => hp.not_unit ?_
    exact C_rel p hα (Ne.symm h) dvd_rfl hd

lemma fin_mult (p : Par a b) (hα : α ≠ 0) {m : ℕ} (hm : a + b ≤ m) {f : Rq K (a + b)} (hf : f ≠ 0) :
    FiniteMultiplicity (tC α a b m) f :=
  FiniteMultiplicity.of_prime_left (C_prime p hα m hm) hf

/-- how often the prime `C_m` divides the last coordinate of the `n`-th unreduced projective iterate -/
noncomputable def tm (α : K) (a b m n : ℕ) : ℕ := multiplicity (tC α a b m) (proj α a b n).2

lemma tm_step (p : Par a b) (hα : α ≠ 0) {m : ℕ} (hm : a + b ≤ m) (n : ℕ) :
    tm α a b m (n + 1) + ((if n + a = m then 1 else 0) + (if n + b = m then 1 else 0)) =
      2 * tm α a b m n + ((if n + (a + b) = m then 1 else 0) + (if n = m then 1 else 0)) := by
  have hp := C_prime p hα m hm
  have h := congrArg (multiplicity (tC α a b m)) (proj_last p hα n)
  have n1 := proj_last_nz p hα (n + 1)
  have n0 := proj_last_nz p hα n
  have c := C_nz p hα
  rw [multiplicity_mul hp (fin_mult p hα hm (mul_ne_zero n1 (mul_ne_zero (c _) (c _)))),
    multiplicity_mul hp (fin_mult p hα hm (mul_ne_zero (c _) (c _))),
    multiplicity_mul hp (fin_mult p hα hm (mul_ne_zero (pow_ne_zero 2 n0) (mul_ne_zero (c _) (c _)))),
    multiplicity_mul hp (fin_mult p hα hm (mul_ne_zero (c _) (c _))),
    multiplicity_pow hp] at h
  simp only [mult_C p hα hm] at h
  exact h

/-- **Conjecture 2 of van der Kamp, in a precise form.** The new factor `C_{r+q}` first appears, once, in iterate `r + 1`.
Let `t_k` be its multiplicity in the last coordinate of iterate `r + k`. Then `t_{k+1} = 2 t_k - 1` for `k = s₁, s₂`,
`t_{q+1} = 2 t_q + 1` (the "miracle": one higher than double), and `t_{k+1} = 2 t_k` for every other `k ≥ 1`. -/
theorem conjecture_two (p : Par a b) (hα : α ≠ 0) (r : ℕ) :
    (∀ n ≤ r, tm α a b (r + (a + b)) n = 0) ∧ tm α a b (r + (a + b)) (r + 1) = 1 ∧
    (∀ k, k = a ∨ k = b → tm α a b (r + (a + b)) (r + k + 1) + 1 = 2 * tm α a b (r + (a + b)) (r + k)) ∧
    tm α a b (r + (a + b)) (r + (a + b) + 1) = 2 * tm α a b (r + (a + b)) (r + (a + b)) + 1 ∧
    ∀ k, 1 ≤ k → k ≠ a → k ≠ b → k ≠ a + b → tm α a b (r + (a + b)) (r + k + 1) = 2 * tm α a b (r + (a + b)) (r + k) := by
  have hb := p.hb; have hab := p.hab
  have hm : a + b ≤ r + (a + b) := by omega
  have st := tm_step p hα hm
  have z : ∀ n ≤ r, tm α a b (r + (a + b)) n = 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [tm]
      exact mult_zero fun hd => (C_prime p hα _ hm).not_unit (isUnit_of_dvd_one hd)
    | succ n ih =>
      intro hn
      have := st n
      have := ih (by omega)
      split_ifs at * <;> omega
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · have := st r; have := z r le_rfl
    split_ifs at * <;> omega
  · intro k hk; have := st (r + k)
    split_ifs at * <;> omega
  · have := st (r + (a + b))
    split_ifs at * <;> omega
  · intro k h1 h2 h3 h4; have := st (r + k)
    split_ifs at * <;> omega

/-- The other coordinates: `C_m` occurs in coordinate `i` at least as often as in the last one, except that it occurs
exactly once less in the coordinate that holds `x_m`. -/
theorem conjecture_two_coords (p : Par a b) (hα : α ≠ 0) {m : ℕ} (hm : a + b ≤ m) (n i : ℕ) (hi : i < a + b) :
    (n + i ≠ m → tC α a b m ^ tm α a b m n ∣ (proj α a b n).1 i) ∧
    (n + i = m → multiplicity (tC α a b m) ((proj α a b n).1 i) + 1 = tm α a b m n) := by
  have hp := C_prime p hα m hm
  have e := proj_eq p hα n i hi
  have hL := proj_last_nz p hα n
  constructor
  · intro h
    have d : tC α a b m ^ tm α a b m n ∣ (proj α a b n).1 i * tC α a b (n + i) := by
      rw [e]; exact (pow_multiplicity_dvd _ _).mul_left _
    refine hp.pow_dvd_of_dvd_mul_right _ (fun hd => hp.not_unit (C_rel p hα (Ne.symm h) dvd_rfl hd)) d
  · intro h
    have hnd : ¬ tC α a b m ∣ tP α a b (n + i) := by
      rw [h]; intro hd; exact hp.not_unit (PC_rel p hα m hd dvd_rfl)
    have hP : tP α a b (n + i) ≠ 0 := fun h0 => hnd (h0 ▸ dvd_zero _)
    have h2 := congrArg (multiplicity (tC α a b m)) e
    have nz : tP α a b (n + i) * (proj α a b n).2 ≠ 0 := mul_ne_zero hP hL
    rw [multiplicity_mul hp (fin_mult p hα hm (by rw [e]; exact nz)), multiplicity_mul hp (fin_mult p hα hm nz),
      mult_C p hα hm, if_pos h, mult_zero hnd, zero_add] at h2
    exact h2
end KdV
end part11

namespace KdV
/-! ### Checks that the statements are not empty -/
example : Par 2 1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
example : Par 3 2 := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
example (a b : ℕ) (hb : 0 < b) (hab : b < a) (h : a.Coprime b) (h31 : ¬ (a = 3 ∧ b = 1)) : Par a b :=
  ⟨hb, hab, h, by
    intro h4
    have : a = 3 ∧ b = 1 := by omega
    exact h31 this⟩
end KdV

#print axioms KdV.orbit_defined
#print axioms KdV.reduced_degree
#print axioms KdV.conjecture_one
#print axioms KdV.growth
#print axioms KdV.projective_degree
#print axioms KdV.projective_growth
#print axioms KdV.C_prime
#print axioms KdV.C_rel
#print axioms KdV.dc_add
#print axioms KdV.conjecture_two
#print axioms KdV.conjecture_two_coords
#print axioms KdV.proj_eq
