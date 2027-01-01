import Mathlib

namespace RevRes

def h (B p : ℕ) : ℚ := (p : ℚ) * ((B : ℚ) - p) / (2 * B)

lemma h_rec (B p : ℕ) (hB : 0 < B) (hp : p < B) :
    2 * h B p - h B ((p + 1) % B) - h B ((p + B - 1) % B) = 1 / B - (if p = 0 then 1 else 0) := by
  have hB0 : (B:ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  rcases Nat.lt_or_ge B 2 with hB2 | hB2
  · have : B = 1 := by omega
    subst this; have : p = 0 := by omega
    subst this; simp [h]
  by_cases h0 : p = 0
  · subst h0
    have e1 : (0 + 1) % B = 1 := Nat.mod_eq_of_lt (by omega)
    have e2 : (0 + B - 1) % B = B - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [e1, e2]; simp only [h, if_pos rfl]
    push_cast [show 1 ≤ B by omega]
    field_simp; ring
  · rw [if_neg h0]
    have e2 : (p + B - 1) % B = p - 1 := by
      rw [show p + B - 1 = (p - 1) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e2]
    by_cases hl : p + 1 < B
    · rw [Nat.mod_eq_of_lt hl]; simp only [h]
      push_cast [show 1 ≤ p by omega]
      field_simp; ring
    · rw [show p + 1 = B by omega, Nat.mod_self]
      have : p = B - 1 := by omega
      subst this; simp only [h]
      push_cast [show 1 ≤ B by omega, show 1 ≤ B - 1 by omega]
      field_simp; ring

lemma sum_id (m : ℕ) : ∑ q ∈ Finset.range m, (q:ℚ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_sq (m : ℕ) : ∑ q ∈ Finset.range m, (q:ℚ)^2 = (m - 1) * m * (2*m - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_h (B : ℕ) (hB : 0 < B) : ∑ q ∈ Finset.range B, h B q = ((B:ℚ)^2 - 1) / 12 := by
  have hB0 : (B:ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  have : ∀ q ∈ Finset.range B, h B q = (B * (q:ℚ) - q^2) / (2*B) := by
    intro q _; simp only [h]; ring
  rw [Finset.sum_congr rfl this, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_id, sum_sq]
  field_simp; ring

end RevRes

namespace RevRes

variable (n k : ℕ)

/-- vertices of C_B[K_a] with B = n+3, a = k+1 -/
abbrev V := Fin (n+3) × Fin (k+1)

/-- adjacency: same cycle position and different clique index, or adjacent cycle positions -/
def A (x y : V n k) : ℚ :=
  (if y.1 = x.1 ∧ y.2 ≠ x.2 then 1 else 0) + (if y.1 = x.1 + 1 then 1 else 0) +
  (if y.1 = x.1 - 1 then 1 else 0)

lemma A_symm (x y : V n k) : A n k x y = A n k y x := by
  unfold A
  have e1 : (y.1 = x.1 + 1) ↔ (x.1 = y.1 - 1) := by rw [eq_sub_iff_add_eq, eq_comm]
  have e2 : (y.1 = x.1 - 1) ↔ (x.1 = y.1 + 1) := by rw [eq_sub_iff_add_eq, eq_comm]
  have e3 : (y.1 = x.1 ∧ y.2 ≠ x.2) ↔ (x.1 = y.1 ∧ x.2 ≠ y.2) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, Ne.symm h2⟩
  simp only [e1, e2, e3]; ring

lemma A01 (x y : V n k) : A n k x y = 0 ∨ A n k x y = 1 := by
  obtain ⟨i, s⟩ := x; obtain ⟨j, t⟩ := y
  have h1 : i + 1 ≠ i := by
    intro h
    have : (1:Fin (n+3)) = 0 := by simpa using congrArg (· - i) h
    simp at this
  have h2 : i - 1 ≠ i := by
    intro h
    have : (1:Fin (n+3)) = 0 := by simpa using (congrArg (fun z => i - z) h)
    simp at this
  have h3 : i + 1 ≠ i - 1 := by
    intro h
    have h2 : (2:Fin (n+3)) = 0 := by
      have := congrArg (fun z => z - (i - 1)) h; simp at this
      rw [← this]; abel
    have h3 := congrArg Fin.val h2
    rw [Fin.val_two] at h3
    simp at h3
  unfold A; dsimp only
  by_cases a1 : j = i <;> by_cases a2 : j = i + 1 <;> by_cases a3 : j = i - 1 <;>
    by_cases a4 : t = s <;> simp_all

lemma A_irrefl (x : V n k) : A n k x x = 0 := by
  obtain ⟨i, s⟩ := x
  have h1 : i ≠ i + 1 := by
    intro h
    have : (1:Fin (n+3)) = 0 := by simpa using (congrArg (· - i) h).symm
    simp at this
  have h2 : i ≠ i - 1 := by
    intro h
    have : (1:Fin (n+3)) = 0 := by simpa using (congrArg (fun z => i - z) h).symm
    simp at this
  unfold A; simp [h1, h2]

def Lap (φ : V n k → ℚ) (x : V n k) : ℚ := ∑ y, A n k x y * (φ x - φ y)

def deg (x : V n k) : ℚ := ∑ y, A n k x y

/-- φ is a potential for a unit current from v to w -/
def IsPot (v w : V n k) (φ : V n k → ℚ) : Prop :=
  ∀ x, Lap n k φ x = (if x = v then 1 else 0) - (if x = w then 1 else 0)

lemma pair_symm (φ ψ : V n k → ℚ) : ∑ x, φ x * Lap n k ψ x = ∑ x, ψ x * Lap n k φ x := by
  unfold Lap
  simp only [Finset.mul_sum]
  have : ∀ x y, φ x * (A n k x y * (ψ x - ψ y)) =
      A n k x y * φ x * ψ x - A n k x y * φ x * ψ y := by intro x y; ring
  have h2 : ∀ x y, ψ x * (A n k x y * (φ x - φ y)) =
      A n k x y * φ x * ψ x - A n k x y * ψ x * φ y := by intro x y; ring
  simp only [this, h2, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
  rw [A_symm]; ring

lemma pot_unique (v w : V n k) (φ ψ : V n k → ℚ) (hφ : IsPot n k v w φ) (hψ : IsPot n k v w ψ) :
    φ v - φ w = ψ v - ψ w := by
  have := pair_symm n k φ ψ
  unfold IsPot at hφ hψ
  simp only [hφ, hψ, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  linarith

open Classical in
/-- effective resistance between v and w (well defined by pot_unique) -/
noncomputable def res (v w : V n k) : ℚ :=
  if h : ∃ φ, IsPot n k v w φ then h.choose v - h.choose w else 0

lemma res_eq (v w : V n k) (φ : V n k → ℚ) (hφ : IsPot n k v w φ) : res n k v w = φ v - φ w := by
  have h : ∃ φ, IsPot n k v w φ := ⟨φ, hφ⟩
  unfold res; rw [dif_pos h]; exact pot_unique n k v w _ _ h.choose_spec hφ

/-- R_d(v) = Σ_w d(w) r(v,w) -/
noncomputable def Rd (v : V n k) : ℚ := ∑ w, deg n k w * res n k v w
/-- R_π(v) = R_d(v) / 2m, with 2m = Σ degrees -/
noncomputable def Rpi (v : V n k) : ℚ := Rd n k v / ∑ x, deg n k x

end RevRes
namespace RevRes
variable (n k : ℕ)

lemma sum_pick (g : V n k → ℚ) (j : Fin (n+3)) :
    (∑ x : Fin (n+3), ∑ t : Fin (k+1), if x = j then g (x,t) else 0) = ∑ t, g (j, t) := by
  rw [Finset.sum_comm]; simp

lemma sum_pick2 (g : V n k → ℚ) (i : Fin (n+3)) (s : Fin (k+1)) :
    (∑ x : Fin (n+3), ∑ t : Fin (k+1), if x = i then (if t ≠ s then g (x,t) else 0) else 0)
      = ∑ t, g (i, t) - g (i, s) := by
  have e : ∀ x : Fin (n+3), (∑ t : Fin (k+1), if x = i then (if t ≠ s then g (x,t) else 0) else 0)
      = if x = i then ∑ t, (if t ≠ s then g (x,t) else 0) else 0 := by
    intro x; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  have e2 : ∀ t, g (i,t) = (if t = s then g (i,t) else 0) + (if t ≠ s then g (i,t) else 0) := by
    intro t; split_ifs <;> simp_all
  rw [Finset.sum_congr rfl (fun t _ => e2 t), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma sumA (g : V n k → ℚ) (i : Fin (n+3)) (s : Fin (k+1)) :
    ∑ y, A n k (i, s) y * g y =
      (∑ t, g (i, t) - g (i, s)) + ∑ t, g (i + 1, t) + ∑ t, g (i - 1, t) := by
  unfold A
  simp only [add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type, ite_and, ite_mul, one_mul,
    zero_mul]
  rw [sum_pick2, sum_pick, sum_pick]

lemma deg_eq (x : V n k) : deg n k x = 3 * ((k:ℚ) + 1) - 1 := by
  obtain ⟨i, s⟩ := x
  have := sumA n k (fun _ => 1) i s
  simp only [mul_one] at this
  unfold deg; rw [this]; simp; ring

lemma lap_eq (φ : V n k → ℚ) (i : Fin (n+3)) (s : Fin (k+1)) :
    Lap n k φ (i, s) = 3 * ((k:ℚ)+1) * φ (i, s) - ∑ t, φ (i, t) - ∑ t, φ (i + 1, t)
      - ∑ t, φ (i - 1, t) := by
  unfold Lap
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, sumA n k φ i s]
  have := deg_eq n k (i, s); unfold deg at this; rw [this]; ring

/-- position difference on the cycle -/
def D (i j : Fin (n+3)) : ℕ := (i - j).val

lemma D_succ (i j : Fin (n+3)) : D n (i + 1) j = (D n i j + 1) % (n+3) := by
  unfold D; rw [show i + 1 - j = (i - j) + 1 by abel, Fin.val_add]; simp

lemma D_pred (i j : Fin (n+3)) : D n (i - 1) j = (D n i j + (n+3) - 1) % (n+3) := by
  unfold D; rw [show i - 1 - j = (i - j) - 1 by abel, Fin.sub_def]; simp
  congr 1; omega

lemma D_zero (i j : Fin (n+3)) : D n i j = 0 ↔ i = j := by
  unfold D; rw [Fin.val_eq_zero_iff, sub_eq_zero]

lemma cyc (i j : Fin (n+3)) :
    2 * h (n+3) (D n i j) - h (n+3) (D n (i+1) j) - h (n+3) (D n (i-1) j)
      = 1 / ((n:ℚ)+3) - (if i = j then 1 else 0) := by
  rw [D_succ, D_pred, h_rec (n+3) (D n i j) (by omega) (Fin.isLt _)]
  push_cast
  simp only [D_zero]

end RevRes
namespace RevRes
variable (n k : ℕ)

/-- cycle part of the potential -/
noncomputable def cpart (i0 i1 i : Fin (n+3)) : ℚ :=
  (h (n+3) (D n i i1) - h (n+3) (D n i i0)) / ((k:ℚ)+1)^2

/-- clique correction -/
noncomputable def epart (v w x : V n k) : ℚ :=
  ((if x = v then 1 else 0) - (if x.1 = v.1 then 1 else 0) / ((k:ℚ)+1)
    - (if x = w then 1 else 0) + (if x.1 = w.1 then 1 else 0) / ((k:ℚ)+1)) / (3 * ((k:ℚ)+1))

noncomputable def phi (v w : V n k) (x : V n k) : ℚ := cpart n k v.1 w.1 x.1 + epart n k v w x

lemma sum_ind (i j : Fin (n+3)) (u : Fin (k+1)) :
    (∑ t : Fin (k+1), if ((i,t) : V n k) = (j,u) then (1:ℚ) else 0) = if i = j then 1 else 0 := by
  simp only [Prod.mk.injEq, ite_and]
  split_ifs <;> simp_all

lemma sum_epart (v w : V n k) (i : Fin (n+3)) : ∑ t, epart n k v w (i, t) = 0 := by
  obtain ⟨i0, s0⟩ := v; obtain ⟨i1, s1⟩ := w
  unfold epart
  rw [← Finset.sum_div]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ind, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hk : ((k:ℚ)+1) ≠ 0 := by positivity
  split_ifs <;> simp [hk] <;> field_simp <;> ring

lemma phi_pot (v w : V n k) : IsPot n k v w (phi n k v w) := by
  intro x
  obtain ⟨i, s⟩ := x
  have hk : ((k:ℚ)+1) ≠ 0 := by positivity
  have hS : ∀ j, ∑ t, phi n k v w (j, t) = ((k:ℚ)+1) * cpart n k v.1 w.1 j := by
    intro j; unfold phi; rw [Finset.sum_add_distrib, sum_epart]; simp
  rw [lap_eq, hS, hS, hS]
  have key : 2 * cpart n k v.1 w.1 i - cpart n k v.1 w.1 (i+1) - cpart n k v.1 w.1 (i-1)
      = ((if i = v.1 then 1 else 0) - (if i = w.1 then 1 else 0)) / ((k:ℚ)+1)^2 := by
    have c1 := cyc n i w.1
    have c2 := cyc n i v.1
    unfold cpart
    rw [show ∀ p q r t : ℚ, 2 * (p / t) - q / t - r / t = (2 * p - q - r) / t by
      intro p q r t; ring]
    congr 1
    linarith
  have e : 3 * ((k:ℚ)+1) * phi n k v w (i, s) - ((k:ℚ)+1) * cpart n k v.1 w.1 i
      - ((k:ℚ)+1) * cpart n k v.1 w.1 (i+1) - ((k:ℚ)+1) * cpart n k v.1 w.1 (i-1)
      = ((k:ℚ)+1) * (2 * cpart n k v.1 w.1 i - cpart n k v.1 w.1 (i+1) - cpart n k v.1 w.1 (i-1))
        + 3 * ((k:ℚ)+1) * epart n k v w (i, s) := by
    unfold phi; ring
  rw [e, key]
  unfold epart
  simp only
  field_simp
  ring

end RevRes
namespace RevRes
variable (n k : ℕ)

lemma D_self (i : Fin (n+3)) : D n i i = 0 := by unfold D; simp

lemma h_zero (B : ℕ) : h B 0 = 0 := by simp [h]

lemma res_formula (v w : V n k) :
    res n k v w = (h (n+3) (D n v.1 w.1) + h (n+3) (D n w.1 v.1)) / ((k:ℚ)+1)^2
      + (2 - 2 / ((k:ℚ)+1) - 2 * (if v = w then 1 else 0)
          + 2 * (if v.1 = w.1 then 1 else 0) / ((k:ℚ)+1)) / (3 * ((k:ℚ)+1)) := by
  rw [res_eq n k v w _ (phi_pot n k v w)]
  have hk : ((k:ℚ)+1) ≠ 0 := by positivity
  unfold phi cpart epart
  simp only [D_self, h_zero, if_true]
  by_cases hvw : v = w
  · subst hvw; simp; ring
  · have h1 : ¬ w = v := fun e => hvw e.symm
    by_cases h2 : v.1 = w.1
    · have h3 : w.1 = v.1 := h2.symm
      simp only [if_neg hvw, if_neg h1, if_pos h2, if_pos h3]
      field_simp; ring
    · have h3 : ¬ w.1 = v.1 := fun e => h2 e.symm
      simp only [if_neg hvw, if_neg h1, if_neg h2, if_neg h3]
      field_simp; ring

lemma sum_h_left (i0 : Fin (n+3)) : ∑ j, h (n+3) (D n i0 j) = (((n:ℚ)+3)^2 - 1) / 12 := by
  unfold D
  have hc := Equiv.sum_comp (Equiv.subLeft i0) (fun q : Fin (n+3) => h (n+3) q.val)
  simp only [Equiv.subLeft_apply] at hc
  rw [hc]
  rw [Fin.sum_univ_eq_sum_range (fun q => h (n+3) q) (n+3), sum_h _ (by omega)]
  push_cast; ring

lemma sum_h_right (i0 : Fin (n+3)) : ∑ j, h (n+3) (D n j i0) = (((n:ℚ)+3)^2 - 1) / 12 := by
  unfold D
  have hc := Equiv.sum_comp (Equiv.subRight i0) (fun q : Fin (n+3) => h (n+3) q.val)
  simp only [Equiv.subRight_apply] at hc
  rw [hc]
  rw [Fin.sum_univ_eq_sum_range (fun q => h (n+3) q) (n+3), sum_h _ (by omega)]
  push_cast; ring

lemma sum_fst (f : Fin (n+3) → ℚ) : ∑ w : V n k, f w.1 = ((k:ℚ)+1) * ∑ j, f j := by
  rw [Fintype.sum_prod_type]; simp [Finset.mul_sum]

lemma sum_res (v : V n k) :
    ∑ w, res n k v w = (((n:ℚ)+3)^2 - 1) / (6 * ((k:ℚ)+1))
      + 2 * ((n:ℚ)+3) * k / (3 * ((k:ℚ)+1)) := by
  have hk : ((k:ℚ)+1) ≠ 0 := by positivity
  have e : ∀ w : V n k, res n k v w =
      (h (n+3) (D n v.1 w.1) + h (n+3) (D n w.1 v.1)) / ((k:ℚ)+1)^2
      + (2 - 2 / ((k:ℚ)+1)) / (3 * ((k:ℚ)+1))
      - (2 / (3 * ((k:ℚ)+1))) * (if v = w then 1 else 0)
      + (2 / (3 * ((k:ℚ)+1)^2)) * (if v.1 = w.1 then 1 else 0) := by
    intro w; rw [res_formula]; field_simp; ring
  have s1 : ∑ w : V n k, (h (n+3) (D n v.1 w.1) + h (n+3) (D n w.1 v.1)) / ((k:ℚ)+1)^2
      = ((k:ℚ)+1) * (2 * ((((n:ℚ)+3)^2 - 1) / 12)) / ((k:ℚ)+1)^2 := by
    rw [← Finset.sum_div, sum_fst n k (fun j => h (n+3) (D n v.1 j) + h (n+3) (D n j v.1)),
      Finset.sum_add_distrib, sum_h_left, sum_h_right]; ring
  have s2 : ∑ w : V n k, (if v = w then (1:ℚ) else 0) = 1 := by simp
  have s3 : ∑ w : V n k, (if v.1 = w.1 then (1:ℚ) else 0) = (k:ℚ)+1 := by
    rw [sum_fst n k (fun j => if v.1 = j then (1:ℚ) else 0)]; simp
  rw [Finset.sum_congr rfl (fun w _ => e w)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s1, s2, s3,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- Main formula: for B = n+3, a = k+1, every vertex v of C_B[K_a] has
R_π(v) = (B²-1)/(6a²B) + 2(a-1)/(3a²). -/
theorem Rpi_formula (v : V n k) :
    Rpi n k v = (((n:ℚ)+3)^2 - 1) / (6 * ((k:ℚ)+1)^2 * ((n:ℚ)+3))
      + 2 * k / (3 * ((k:ℚ)+1)^2) := by
  have hk : ((k:ℚ)+1) ≠ 0 := by positivity
  have hd : 3 * ((k:ℚ)+1) - 1 ≠ 0 := by
    have : (0:ℚ) ≤ k := by positivity
    linarith
  have hn : ((n:ℚ)+3) ≠ 0 := by positivity
  unfold Rpi Rd
  simp only [deg_eq, ← Finset.mul_sum, sum_res, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- R_d(v) = Σ_w d(w) r(v,w) is the same for every vertex (the paper cites this as
equivalent to symmetric hitting times). -/
theorem Rd_const (v v' : V n k) : Rd n k v = Rd n k v' := by
  unfold Rd; simp only [deg_eq, ← Finset.mul_sum, sum_res]

/-- the closed form as a real function of B = n+3 and a = k+1 -/
noncomputable def F (n k : ℕ) : ℝ :=
  (((n:ℝ)+3)^2 - 1) / (6 * ((k:ℝ)+1)^2 * ((n:ℝ)+3)) + 2 * k / (3 * ((k:ℝ)+1)^2)

lemma F_cast : ((((n:ℚ)+3)^2 - 1) / (6 * ((k:ℚ)+1)^2 * ((n:ℚ)+3))
      + 2 * k / (3 * ((k:ℚ)+1)^2) : ℚ) = (F n k : ℝ) := by
  unfold F; push_cast; ring

/-- Density: the values R_π(C_B[K_a]) are dense in the positive reals. -/
theorem dense_values (x : ℝ) (hx : 0 < x) (ε : ℝ) (hε : 0 < ε) :
    ∃ n k : ℕ, |((Rpi n k (0, 0) : ℚ) : ℝ) - x| < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1/ε) (1/x))
  set a : ℝ := (k:ℝ) + 1 with ha_def
  have ha1 : (1:ℝ) ≤ a := by simp [ha_def]
  have ha0 : 0 < a := by linarith
  have haε : 1 / a < ε := by
    rw [div_lt_iff₀ ha0]
    have : 1/ε < a := lt_of_le_of_lt (le_max_left _ _) (by simp only [ha_def]; linarith)
    rw [div_lt_iff₀ hε] at this; linarith
  have hax : 1 < a * x := by
    have : 1/x < a := lt_of_le_of_lt (le_max_right _ _) (by simp only [ha_def]; linarith)
    rw [div_lt_iff₀ hx] at this; linarith
  set b := ⌊6 * a^2 * x⌋₊ with hb_def
  have hbge : 6 * a^2 * x < b + 1 := Nat.lt_floor_add_one _
  have hble : (b:ℝ) ≤ 6 * a^2 * x := Nat.floor_le (by positivity)
  have hb3 : 3 ≤ b := by
    have : (4:ℝ) ≤ 6 * a^2 * x := by nlinarith
    have : (3:ℝ) < b := by linarith
    exact_mod_cast this.le
  refine ⟨b - 3, k, ?_⟩
  rw [Rpi_formula, F_cast]
  unfold F
  have hbR : ((b - 3 : ℕ) : ℝ) + 3 = b := by
    rw [Nat.cast_sub hb3]; push_cast; ring
  rw [hbR, ← ha_def]
  have hb0 : (0:ℝ) < b := by have : (3:ℝ) ≤ b := by exact_mod_cast hb3
                             linarith
  rw [abs_lt]
  have hkR : (k:ℝ) = a - 1 := by simp [ha_def]
  rw [hkR]
  constructor
  · -- lower bound: value ≥ x - 2/(9a²) > x - 1/a
    have e : ((b:ℝ)^2 - 1) / (6 * a^2 * b) + 2 * (a - 1) / (3 * a^2) - x
        = (b - 6 * a^2 * x) / (6 * a^2) - 1 / (6 * a^2 * b) + 2 * (a - 1) / (3 * a^2) := by
      field_simp; ring
    have t1 : -1 / (6 * a^2) < (b - 6 * a^2 * x) / (6 * a^2) := by
      rw [div_lt_div_iff_of_pos_right (by positivity)]; linarith
    have t2 : 1 / (6 * a^2 * b) ≤ 1 / (18 * a^2) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (3:ℝ) ≤ b := by exact_mod_cast hb3
      nlinarith
    have t3 : 0 ≤ 2 * (a - 1) / (3 * a^2) := by
      apply div_nonneg <;> nlinarith
    have t4 : 1 / (6 * a^2) + 1 / (18 * a^2) < ε := by
      have : 1 / (6 * a^2) + 1 / (18 * a^2) ≤ 1 / a := by
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) ha0]
        have h3 : 0 ≤ a^3 * (a - 1) := mul_nonneg (by positivity) (by linarith)
        nlinarith [pow_pos ha0 3]
      linarith
    have : -1 / (6 * a^2) = -(1 / (6 * a^2)) := by ring
    linarith
  · have e : ((b:ℝ)^2 - 1) / (6 * a^2 * b) + 2 * (a - 1) / (3 * a^2) - x
        = (b - 6 * a^2 * x) / (6 * a^2) - 1 / (6 * a^2 * b) + 2 * (a - 1) / (3 * a^2) := by
      field_simp; ring
    have t1 : (b - 6 * a^2 * x) / (6 * a^2) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg <;> [linarith; positivity]
    have t2 : 0 ≤ 1 / (6 * a^2 * b) := by positivity
    have t3 : 2 * (a - 1) / (3 * a^2) < 1 / a := by
      rw [div_lt_div_iff₀ (by positivity) ha0]; nlinarith
    linarith

end RevRes
namespace RevRes
variable (n k : ℕ)

/-- h is a hitting-time function for target y: the standard linear equations
h(y) = 0 and deg(x) h(x) = deg(x) + Σ_w A(x,w) h(w) for x ≠ y. -/
def IsHit (y : V n k) (g : V n k → ℚ) : Prop :=
  g y = 0 ∧ ∀ x, x ≠ y → deg n k x * g x = deg n k x + ∑ w, A n k x w * g w

lemma A_nonneg (x w : V n k) : 0 ≤ A n k x w := by
  rcases A01 n k x w with h | h <;> rw [h] <;> norm_num

lemma succ_ne (i : Fin (n+3)) : i + 1 ≠ i := by
  intro h
  have : (1:Fin (n+3)) = 0 := by simpa using congrArg (· - i) h
  simp at this

lemma pred_ne (i : Fin (n+3)) : i - 1 ≠ i := by
  intro h
  have : (1:Fin (n+3)) = 0 := by simpa using (congrArg (fun z => i - z) h)
  simp at this

lemma succ_ne_pred (i : Fin (n+3)) : i + 1 ≠ i - 1 := by
  intro h
  have h2 : (2:Fin (n+3)) = 0 := by
    have := congrArg (fun z => z - (i - 1)) h; simp at this
    rw [← this]; abel
  have h3 := congrArg Fin.val h2
  rw [Fin.val_two] at h3
  simp at h3

lemma A_succ (i : Fin (n+3)) (s t : Fin (k+1)) : A n k (i, s) (i + 1, t) = 1 := by
  unfold A; dsimp only
  rw [if_neg (fun h => succ_ne n i h.1), if_pos rfl, if_neg (succ_ne_pred n i)]; norm_num

lemma A_same (i : Fin (n+3)) (s t : Fin (k+1)) (h : t ≠ s) : A n k (i, s) (i, t) = 1 := by
  unfold A; dsimp only
  rw [if_pos ⟨rfl, h⟩, if_neg (fun e => succ_ne n i e.symm), if_neg (fun e => pred_ne n i e.symm)]
  norm_num

/-- m mod B as a cycle position -/
def fc (m : ℕ) : Fin (n+3) := ⟨m % (n+3), Nat.mod_lt _ (by omega)⟩

lemma fc_zero : fc n 0 = 0 := by ext; simp [fc]

lemma fc_succ (m : ℕ) : fc n (m+1) = fc n m + 1 := by
  ext; simp only [fc, Fin.val_add]; simp [Nat.add_mod]

lemma fc_val (j : Fin (n+3)) : fc n j.val = j := by ext; simp [fc, Nat.mod_eq_of_lt j.isLt]

/-- maximum principle: a function harmonic off y that is ≤ its value ... -/
lemma harmonic_zero (y : V n k) (g : V n k → ℚ) (hy : g y = 0)
    (hh : ∀ x, x ≠ y → deg n k x * g x = ∑ w, A n k x w * g w) : ∀ x, g x ≤ 0 := by
  classical
  obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  set M := g x0
  -- neighbours of a maximiser other than y are maximisers
  have prop : ∀ x, g x = M → x ≠ y → ∀ w, A n k x w = 1 → g w = M := by
    intro x hx hxy w hw
    by_contra hne
    have hlt : g w < M := lt_of_le_of_ne (hx0 w (Finset.mem_univ _)) hne
    have key := hh x hxy
    rw [hx] at key
    have : ∑ v, A n k x v * g v < ∑ v, A n k x v * M := by
      apply Finset.sum_lt_sum
      · intro v _; exact mul_le_mul_of_nonneg_left (hx0 v (Finset.mem_univ _)) (A_nonneg n k x v)
      · exact ⟨w, Finset.mem_univ _, by rw [hw]; linarith⟩
    rw [← Finset.sum_mul] at this
    unfold deg at key; linarith
  -- walk from x0 along the cycle to y
  have walk : ∀ m : ℕ, g y = M ∨ ∀ t, g (x0.1 + fc n m, t) = M := by
    intro m
    induction m with
    | zero =>
      by_cases hy0 : x0 = y
      · left; rw [← hy0]
      · right; intro t
        have e0 : x0.1 + fc n 0 = x0.1 := by rw [fc_zero, add_zero]
        rw [e0]
        by_cases ht : t = x0.2
        · subst ht; rfl
        · exact prop x0 rfl hy0 (x0.1, t) (A_same n k x0.1 x0.2 t ht)
    | succ m ih =>
      rcases ih with h | h
      · left; exact h
      · by_cases hyy : (x0.1 + fc n m, x0.2) = y
        · left; rw [← hyy]; exact h _
        · right; intro t
          have := prop _ (h x0.2) hyy _ (A_succ n k _ _ t)
          have e : x0.1 + fc n (m+1)
              = x0.1 + fc n m + 1 := by
            rw [fc_succ, add_assoc]
          rw [e]; exact this
  have hM : M ≤ 0 := by
    rcases walk ((y.1 - x0.1).val) with h | h
    · rw [← h, hy]
    · have := h y.2
      have e : x0.1 + fc n ((y.1 - x0.1).val) = y.1 := by
        rw [fc_val]; abel
      rw [e] at this
      rw [← this]; exact le_of_eq hy
  intro x; exact le_trans (hx0 x (Finset.mem_univ _)) hM

lemma hit_unique (y : V n k) (g g' : V n k → ℚ) (hg : IsHit n k y g) (hg' : IsHit n k y g') :
    g = g' := by
  have hh : ∀ (f : V n k → ℚ), (f = fun x => g x - g' x) ∨ (f = fun x => g' x - g x) →
      ∀ x, f x ≤ 0 := by
    intro f hf
    apply harmonic_zero n k y f
    · rcases hf with rfl | rfl <;> simp [hg.1, hg'.1]
    · intro x hx
      have e1 := hg.2 x hx; have e2 := hg'.2 x hx
      rcases hf with rfl | rfl
      · simp only [mul_sub, Finset.sum_sub_distrib]; linarith
      · simp only [mul_sub, Finset.sum_sub_distrib]; linarith
  funext x
  have a := hh _ (Or.inl rfl) x; have b := hh _ (Or.inr rfl) x
  simp at a b; linarith

/-- the linear map whose invertibility gives existence -/
def T (y : V n k) : (V n k → ℚ) →ₗ[ℚ] (V n k → ℚ) where
  toFun g := fun x => if x = y then g y else deg n k x * g x - ∑ w, A n k x w * g w
  map_add' g g' := by
    funext x; simp only [Pi.add_apply]; split_ifs <;> simp [mul_add, Finset.sum_add_distrib] <;> ring
  map_smul' c g := by
    funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rfl
    · rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl; intro w _; ring

lemma T_inj (y : V n k) : Function.Injective (T n k y) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  have hy : g y = 0 := by
    have := congrFun hg y; simpa only [T, LinearMap.coe_mk, AddHom.coe_mk, if_pos rfl, ↓reduceIte, Pi.zero_apply] using this
  have hh : ∀ x, x ≠ y → deg n k x * g x = ∑ w, A n k x w * g w := by
    intro x hx; have := congrFun hg x
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, if_neg hx, Pi.zero_apply] at this; linarith
  have a := harmonic_zero n k y g hy hh
  have b := harmonic_zero n k y (fun x => - g x) (by simp [hy]) (by
    intro x hx; simp only [mul_neg, Finset.sum_neg_distrib]; rw [hh x hx])
  funext x; have := a x; have := b x; simp at *; linarith

lemma hit_exists (y : V n k) : ∃ g, IsHit n k y g := by
  have hs : Function.Surjective (T n k y) := LinearMap.injective_iff_surjective.mp (T_inj n k y)
  obtain ⟨g, hg⟩ := hs (fun x => if x = y then 0 else deg n k x)
  refine ⟨g, ?_, ?_⟩
  · have := congrFun hg y; simpa only [T, LinearMap.coe_mk, AddHom.coe_mk, if_pos rfl, ↓reduceIte, Pi.zero_apply] using this
  · intro x hx; have := congrFun hg x
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, if_neg hx] at this; linarith

open Classical in
/-- expected hitting time H(x, y), defined by its standard linear equations -/
noncomputable def Hit (x y : V n k) : ℚ := (hit_exists n k y).choose x

/-- the swapping automorphism -/
def sig (x y : V n k) (u : V n k) : V n k :=
  (x.1 + y.1 - u.1, Equiv.swap x.2 y.2 u.2)

lemma sig_invol (x y : V n k) : Function.Involutive (sig n k x y) := by
  intro u; simp [sig]

open Fin.CommRing in
lemma A_sig (x y u v : V n k) : A n k (sig n k x y u) (sig n k x y v) = A n k u v := by
  unfold A sig; dsimp only
  have e1 : (x.1 + y.1 - v.1 = x.1 + y.1 - u.1) ↔ v.1 = u.1 := by
    constructor <;> intro h
    · have := congrArg (fun z => x.1 + y.1 - z) h; simpa using this
    · rw [h]
  have e2 : (Equiv.swap x.2 y.2 v.2 ≠ Equiv.swap x.2 y.2 u.2) ↔ v.2 ≠ u.2 :=
    not_congr (Equiv.injective _).eq_iff
  have e3 : (x.1 + y.1 - v.1 = x.1 + y.1 - u.1 + 1) ↔ v.1 = u.1 - 1 := by
    constructor <;> intro h
    · have := congrArg (fun z => x.1 + y.1 - z + 1) h
      rw [eq_sub_iff_add_eq]; linear_combination this
    · rw [h]; abel
  have e4 : (x.1 + y.1 - v.1 = x.1 + y.1 - u.1 - 1) ↔ v.1 = u.1 + 1 := by
    constructor <;> intro h
    · have := congrArg (fun z => x.1 + y.1 - z - 1) h
      linear_combination this
    · rw [h]; abel
  simp only [e1, e2, e3, e4]; ring

lemma sig_xy (x y : V n k) : sig n k x y x = y := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y; simp [sig]

/-- hitting times are symmetric: H(x,y) = H(y,x) for all vertices -/
theorem hit_symm (x y : V n k) : Hit n k x y = Hit n k y x := by
  classical
  set σ := (sig_invol n k x y).toPerm
  have hσ : ∀ u, σ u = sig n k x y u := fun u => rfl
  -- g_y ∘ σ is the hitting function for target x
  set gy := (hit_exists n k y).choose
  have hgy := (hit_exists n k y).choose_spec
  have hsig_y : sig n k x y y = x := by
    have := sig_invol n k x y x; rw [sig_xy] at this; exact this
  have H : IsHit n k x (fun u => gy (sig n k x y u)) := by
    refine ⟨by simp only; rw [sig_xy]; exact hgy.1, ?_⟩
    intro u hu
    have hu' : sig n k x y u ≠ y := by
      intro h; apply hu
      have := congrArg (sig n k x y) h; rw [sig_invol, hsig_y] at this; exact this
    have e := hgy.2 _ hu'
    rw [deg_eq] at e ⊢
    show (3 * ((k:ℚ)+1) - 1) * gy (sig n k x y u) = _ + ∑ w, A n k u w * gy (sig n k x y w)
    rw [e]
    congr 1
    rw [← Equiv.sum_comp σ]
    apply Finset.sum_congr rfl; intro w _
    rw [hσ, A_sig]
  have := hit_unique n k x _ _ H (hit_exists n k x).choose_spec
  unfold Hit
  rw [← this]; simp only; rw [hsig_y]

/-- Final: for every x > 0 and ε > 0 there is a graph C_B[K_a] with symmetric hitting
times whose R_π is within ε of x. -/
theorem dense_reversible (x : ℝ) (hx : 0 < x) (ε : ℝ) (hε : 0 < ε) :
    ∃ n k : ℕ, (∀ u v : V n k, Hit n k u v = Hit n k v u) ∧
      (∀ v v' : V n k, Rd n k v = Rd n k v') ∧ |((Rpi n k (0, 0) : ℚ) : ℝ) - x| < ε := by
  obtain ⟨n, k, h⟩ := dense_values x hx ε hε
  exact ⟨n, k, hit_symm n k, Rd_const n k, h⟩

end RevRes
