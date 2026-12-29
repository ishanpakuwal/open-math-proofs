import Mathlib

/-!
# Opinion formation games on Eulerian graphs: the price of anarchy bound Δ + 1 is exact

Model of Bindel, Kleinberg, Oren, "How bad is forming your own opinion?" (FOCS 2011; GEB 2015):
player u has internal opinion s_u, picks z_u, and pays (z_u - s_u)^2 + Σ_v w_uv (z_u - z_v)^2.
* `poa_le`: their upper bound (Prop. 3.7 of arXiv 1203.2973; credit to them), re-proved:
  on a simple digraph with in-degree = out-degree ≤ Δ, every Nash equilibrium costs at most
  (Δ + 1) times any profile.
* `tight`: for every d ≥ 1 and ε > 0, the blow-up of a directed cycle (simple, d-regular,
  Eulerian) has a Nash equilibrium costing more than (d + 1 - ε) times some profile of positive cost.
  This answers their open questions (is Δ + 1 tight? is there an Eulerian graph with PoA > 2?).
AI-assisted proof (Claude).
-/

namespace BKOTight
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ)

/-- simple unweighted digraph, no loops, in- and out-degree `d` everywhere -/
def SimpleRegularEulerian (d : ℕ) : Prop :=
  (∀ u v, w u v = 0 ∨ w u v = 1) ∧ (∀ u, w u u = 0) ∧
  (∀ u, ∑ v, w u v = d) ∧ (∀ v, ∑ u, w u v = d)

/-- player u's cost (BKO): (z_u - s_u)^2 + Σ_v w_uv (z_u - z_v)^2 -/
def cost (s z : V → ℝ) (u : V) : ℝ := (z u - s u) ^ 2 + ∑ v, w u v * (z u - z v) ^ 2
def social (s z : V → ℝ) : ℝ := ∑ u, cost w s z u
/-- no player can lower its own cost by changing only its own opinion -/
def IsNash (s z : V → ℝ) : Prop :=
  ∀ u (t : ℝ), cost w s z u ≤ cost w s (Function.update z u t) u

/-- Nash ⇒ first-order condition s_u - y_u = Σ_v w_uv (y_u - y_v) (needs no loops, w ≥ 0). -/
lemma foc (hloop : ∀ u, w u u = 0) (hnn : ∀ u v, 0 ≤ w u v) (s y : V → ℝ)
    (hy : IsNash w s y) (u : V) : s u - y u = ∑ v, w u v * (y u - y v) := by
  set D := ∑ v, w u v with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg (fun v _ => hnn u v)
  set F := y u - s u + ∑ v, w u v * (y u - y v) with hF
  set e := -F / (1 + D) with he
  have h := hy u (y u + e)
  unfold cost at h
  have hupd : ∀ v, w u v * (y u + e - Function.update y u (y u + e) v) ^ 2
      = w u v * (y u + e - y v) ^ 2 := by
    intro v
    by_cases hv : v = u
    · subst hv; simp [hloop]
    · rw [Function.update_of_ne hv]
  simp only [Function.update_self] at h
  rw [Finset.sum_congr rfl (fun v _ => hupd v)] at h
  -- difference = (1+D) e^2 + 2 e F
  have expand : ((y u + e - s u) ^ 2 + ∑ v, w u v * (y u + e - y v) ^ 2) -
      ((y u - s u) ^ 2 + ∑ v, w u v * (y u - y v) ^ 2) = (1 + D) * e ^ 2 + 2 * e * F := by
    have : ∀ v, w u v * (y u + e - y v) ^ 2 - w u v * (y u - y v) ^ 2 =
        e ^ 2 * w u v + 2 * e * (w u v * (y u - y v)) := by intro v; ring
    have hs : ∑ v, w u v * (y u + e - y v) ^ 2 - ∑ v, w u v * (y u - y v) ^ 2 =
        e ^ 2 * D + 2 * e * ∑ v, w u v * (y u - y v) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun v _ => this v),
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hF]; linear_combination hs
  have hpos : 0 < 1 + D := by linarith
  have : (1 + D) * e ^ 2 + 2 * e * F = -(F ^ 2 / (1 + D)) := by
    rw [he]; field_simp; ring
  have hF0 : F ^ 2 / (1 + D) ≤ 0 := by linarith
  have : F ^ 2 ≤ 0 := by
    have h2 : F ^ 2 = F ^ 2 / (1 + D) * (1 + D) := by field_simp
    rw [h2]; nlinarith
  have hF00 : F = 0 := by nlinarith [sq_nonneg F]
  rw [hF] at hF00; linarith

/-- swap identity (in-degree = out-degree): Σ_i f_i Σ_j w_ji (g_i - g_j) = Σ_i g_i Σ_j w_ij (f_i - f_j) -/
lemma swap (heul : ∀ u, ∑ v, w u v = ∑ v, w v u) (f g : V → ℝ) :
    ∑ i, f i * ∑ j, w j i * (g i - g j) = ∑ i, g i * ∑ j, w i j * (f i - f j) := by
  have L : ∑ i, f i * ∑ j, w j i * (g i - g j) =
      ∑ i, f i * g i * ∑ j, w j i - ∑ i, ∑ j, w j i * f i * g j := by
    rw [← Finset.sum_sub_distrib]; congr 1; ext i
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  have R : ∑ i, g i * ∑ j, w i j * (f i - f j) =
      ∑ i, f i * g i * ∑ j, w i j - ∑ i, ∑ j, w i j * g i * f j := by
    rw [← Finset.sum_sub_distrib]; congr 1; ext i
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [L, R, Finset.sum_comm (f := fun i j => w j i * f i * g j)]
  simp_rw [heul]
  congr 1
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

/-- 2 Σ_i f_i Σ_j w_ij (f_i - f_j) = Σ_ij w_ij (f_i - f_j)^2 when in = out degree -/
lemma half_Q (heul : ∀ u, ∑ v, w u v = ∑ v, w v u) (f : V → ℝ) :
    2 * ∑ i, f i * ∑ j, w i j * (f i - f j) = ∑ i, ∑ j, w i j * (f i - f j) ^ 2 := by
  have hs := swap w heul f f
  have : ∑ i, f i * ∑ j, w j i * (f i - f j) = ∑ i, ∑ j, w i j * (f j * (f j - f i)) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  have e : 2 * ∑ i, f i * ∑ j, w i j * (f i - f j) =
      ∑ i, f i * ∑ j, w i j * (f i - f j) + ∑ i, f i * ∑ j, w j i * (f i - f j) := by
    rw [hs]; ring
  rw [e, this]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

/-- **Bindel–Kleinberg–Oren upper bound (their Proposition 3.7, re-proved here).**
On a simple digraph (0/1 weights, no loops) with in-degree = out-degree at every vertex and
all degrees ≤ Δ, every Nash equilibrium y satisfies C(y) ≤ (Δ + 1) C(z) for every profile z. -/
theorem poa_le (Δ : ℝ) (h01 : ∀ u v, w u v = 0 ∨ w u v = 1) (hloop : ∀ u, w u u = 0)
    (heul : ∀ u, ∑ v, w u v = ∑ v, w v u) (hdeg : ∀ u, ∑ v, w u v ≤ Δ) (hΔ : 0 ≤ Δ)
    (s y z : V → ℝ) (hy : IsNash w s y) : social w s y ≤ (Δ + 1) * social w s z := by
  have hnn : ∀ u v, 0 ≤ w u v := by intro u v; rcases h01 u v with h | h <;> rw [h] <;> norm_num
  have hsq : ∀ u v, w u v ^ 2 = w u v := by intro u v; rcases h01 u v with h | h <;> rw [h] <;> norm_num
  set Ly : V → ℝ := fun i => ∑ j, w i j * (y i - y j) with hLy
  set Mz : V → ℝ := fun i => ∑ j, w j i * (z i - z j) with hMz
  have hs : ∀ i, s i = y i + Ly i := by intro i; have := foc w hloop hnn s y hy i; simp only [hLy]; linarith
  set Qy := ∑ i, ∑ j, w i j * (y i - y j) ^ 2
  set Qz := ∑ i, ∑ j, w i j * (z i - z j) ^ 2
  have I1 : 2 * ∑ i, z i * Mz i = Qz := by
    rw [show ∑ i, z i * Mz i = ∑ i, z i * ∑ j, w i j * (z i - z j) from swap w heul z z]
    exact half_Q w heul z
  have I3 : 2 * ∑ i, y i * Ly i = Qy := half_Q w heul y
  have I2 : ∑ i, y i * Mz i = ∑ i, z i * Ly i := swap w heul y z
  have Cy : social w s y = ∑ i, Ly i ^ 2 + Qy := by
    unfold social cost; rw [Finset.sum_add_distrib]; congr 1
    apply Finset.sum_congr rfl; intro i _; rw [hs]; ring
  have Cz : social w s z = ∑ i, (z i - s i) ^ 2 + Qz := by
    unfold social cost; rw [Finset.sum_add_distrib]
  -- exact identity: |z-s|^2 + Qz + |Mz|^2 = C(y) + |z + Mz - y|^2
  have ident : ∑ i, (z i - s i) ^ 2 + Qz + ∑ i, Mz i ^ 2 =
      social w s y + ∑ i, (z i + Mz i - y i) ^ 2 := by
    rw [Cy]
    have pt : ∀ i, (z i - s i) ^ 2 + Mz i ^ 2 - (z i + Mz i - y i) ^ 2 =
        Ly i ^ 2 - 2 * (z i * Ly i) + 2 * (y i * Ly i) - 2 * (z i * Mz i) + 2 * (y i * Mz i) := by
      intro i; rw [hs]; ring
    have := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => pt i)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    linear_combination this - I1 + I3 + 2 * I2
  -- Cauchy–Schwarz: |Mz|^2 ≤ Δ Qz
  have CS : ∀ i, Mz i ^ 2 ≤ Δ * ∑ j, w j i * (z i - z j) ^ 2 := by
    intro i
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => w j i) (fun j => w j i * (z i - z j))
    have e1 : ∑ j, w j i * (w j i * (z i - z j)) = Mz i := by
      simp only [hMz]; apply Finset.sum_congr rfl; intro j _
      rw [← mul_assoc, ← sq, hsq]
    have e2 : ∑ j, w j i ^ 2 = ∑ j, w j i := by simp_rw [hsq]
    have e3 : ∑ j, (w j i * (z i - z j)) ^ 2 = ∑ j, w j i * (z i - z j) ^ 2 := by
      apply Finset.sum_congr rfl; intro j _; rw [mul_pow, hsq]
    rw [e1, e2, e3] at h
    have hin : ∑ j, w j i ≤ Δ := by rw [← heul]; exact hdeg i
    have hX : 0 ≤ ∑ j, w j i * (z i - z j) ^ 2 :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hnn j i) (sq_nonneg _))
    nlinarith
  have hQ' : ∑ i, ∑ j, w j i * (z i - z j) ^ 2 = Qz := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  have hM : ∑ i, Mz i ^ 2 ≤ Δ * Qz := by
    rw [← hQ', Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => CS i)
  have hpos : 0 ≤ ∑ i, (z i + Mz i - y i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hzs : 0 ≤ ∑ i, (z i - s i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rw [Cz]
  nlinarith


variable {k d : ℕ}

/-- blow-up of the directed (k+2)-cycle: arc (i,a) → (j,b) iff j = i + 1 -/
def W (u v : Fin (k+2) × Fin d) : ℝ := if v.1 = u.1 + 1 then 1 else 0

lemma succ_ne (i : Fin (k+2)) : i + 1 ≠ i := by
  intro h
  have := congrArg (· - i) h
  simp at this

theorem W_regular : SimpleRegularEulerian (W (k := k) (d := d)) d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v; unfold W; split_ifs <;> simp
  · intro u; simp [W, (succ_ne u.1).symm]
  · intro u
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (u.1 + 1)]
    · simp [W]
    · intro j _ hj; simp [W, hj]
    · simp
  · intro v
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (v.1 - 1)]
    · simp [W]
    · intro j _ hj
      have : ¬ v.1 = j + 1 := by intro h; apply hj; rw [h]; simp
      simp [W, this]
    · simp

variable (Y : Fin (k+2) → ℝ)

def sY : Fin (k+2) × Fin d → ℝ := fun u => (1 + d) * Y u.1 - d * Y (u.1 + 1)
def yY : Fin (k+2) × Fin d → ℝ := fun u => Y u.1

lemma sum_W_mul (u : Fin (k+2) × Fin d) (f : Fin (k+2) × Fin d → ℝ) (c : ℝ)
    (hf : ∀ v, v.1 = u.1 + 1 → f v = c) : ∑ v, W u v * f v = d * c := by
  have : ∀ v, W u v * f v = W u v * c := by
    intro v; unfold W; split_ifs with h
    · rw [hf v h]
    · simp
  simp_rw [this, ← Finset.sum_mul, W_regular.2.2.1]

theorem nash : IsNash W (sY (d := d) Y) (yY Y) := by
  intro u t
  have hne : ∀ v : Fin (k+2) × Fin d, v.1 = u.1 + 1 → v ≠ u := by
    intro v hv h; rw [h] at hv; exact succ_ne u.1 hv.symm
  unfold cost
  rw [sum_W_mul u _ ((Y u.1 - Y (u.1 + 1)) ^ 2) (by intro v hv; simp [yY, hv]),
      sum_W_mul u _ ((t - Y (u.1 + 1)) ^ 2) (by
        intro v hv; rw [Function.update_of_ne (hne v hv)]; simp [yY, hv])]
  simp only [Function.update_self, yY, sY]
  nlinarith [sq_nonneg (t - Y u.1), (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

lemma social_cluster (s z : Fin (k+2) × Fin d → ℝ) (F : Fin (k+2) → ℝ)
    (h : ∀ u, cost W s z u = F u.1) : social W s z = d * ∑ i, F i := by
  unfold social; simp_rw [h]; rw [Fintype.sum_prod_type]; simp [Finset.mul_sum]

theorem social_y : social W (sY (d := d) Y) (yY Y) =
    (d:ℝ) * ∑ i, ((d:ℝ)^2 + d) * (Y i - Y (i+1)) ^ 2 := by
  apply social_cluster
  intro u; unfold cost
  rw [sum_W_mul u _ ((Y u.1 - Y (u.1 + 1)) ^ 2) (by intro v hv; simp [yY, hv])]
  simp only [yY, sY]; ring

theorem social_s : social W (sY (d := d) Y) (sY (d := d) Y) =
    (d:ℝ) * ∑ i, (d:ℝ) * ((1 + d) * Y i - d * Y (i+1) - ((1 + d) * Y (i+1) - d * Y (i+1+1))) ^ 2 := by
  apply social_cluster
  intro u; unfold cost
  rw [sum_W_mul u _ (((1 + d) * Y u.1 - d * Y (u.1 + 1) -
      ((1 + d) * Y (u.1 + 1) - d * Y (u.1 + 1 + 1))) ^ 2) (by intro v hv; simp [sY, hv])]
  simp


/-! ### Shift-invariant identity -/

lemma sum_shift (f : Fin (k+2) → ℝ) : ∑ i, f (i+1) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight 1) f

/-- with g_i = Y_i - Y_{i+1}: Σ h² = Σ g² + (d+d²) Σ (g_i - g_{i+1})² -/
lemma h_identity :
    ∑ i, ((1 + d) * Y i - d * Y (i+1) - ((1 + d) * Y (i+1) - d * Y (i+1+1))) ^ 2 =
    ∑ i, (Y i - Y (i+1)) ^ 2 + ((d:ℝ) + d^2) *
      ∑ i, ((Y i - Y (i+1)) - (Y (i+1) - Y (i+1+1))) ^ 2 := by
  set g : Fin (k+2) → ℝ := fun i => Y i - Y (i+1) with hg
  have e1 : ∀ i, (1 + d) * Y i - d * Y (i+1) - ((1 + d) * Y (i+1) - d * Y (i+1+1)) =
      g i + d * (g i - g (i+1)) := by intro i; simp only [hg]; ring
  have e2 : ∀ i, (Y i - Y (i+1)) - (Y (i+1) - Y (i+1+1)) = g i - g (i+1) := by
    intro i; simp only [hg]
  simp_rw [e1, e2]
  have hs : ∑ i, g (i+1) ^ 2 = ∑ i, g i ^ 2 := sum_shift (fun i => g i ^ 2)
  have : ∀ i, (g i + d * (g i - g (i+1))) ^ 2 =
      g i ^ 2 + ((d:ℝ) + d^2) * (g i - g (i+1)) ^ 2 + d * (g i ^ 2 - g (i+1) ^ 2) := by
    intro i; ring
  simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hs]
  ring

/-! ### The triangle wave on a cycle of length 2m+2 -/

section Tri
variable (m : ℕ)

def G (j : ℕ) : ℝ := if j < m + 1 then 1 else -1

def tri (i : Fin (2*m+2)) : ℝ := |(i.val : ℝ) - (m + 1)|

lemma val_succ (i : Fin (2*m+2)) : ((i + 1 : Fin (2*m+2)) : ℕ) = (i.val + 1) % (2*m+2) := by
  rw [Fin.val_add]; simp

lemma tri_g (i : Fin (2*m+2)) : tri m i - tri m (i+1) = G m i.val := by
  have hi := i.isLt
  unfold tri G
  rw [val_succ]
  by_cases h1 : i.val + 1 < 2*m+2
  · rw [Nat.mod_eq_of_lt h1]
    push_cast
    split_ifs with h2
    · have h3 : (i.val:ℝ) + 1 ≤ m + 1 := by exact_mod_cast h2
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    · have h3 : (m:ℝ) + 1 ≤ i.val := by exact_mod_cast (by omega : m+1 ≤ i.val)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
  · have hl : i.val = 2*m+1 := by omega
    rw [hl, show 2*m+1+1 = 2*m+2 by ring, Nat.mod_self]
    have : ¬ (2*m+1 < m+1) := by omega
    simp only [this, if_false]
    push_cast
    rw [abs_of_nonneg (by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith),
        abs_of_nonpos (by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith)]
    ring

lemma sum_g_sq : ∑ i : Fin (2*m+2), (tri m i - tri m (i+1)) ^ 2 = 2*m+2 := by
  simp_rw [tri_g]
  have : ∀ j, G m j ^ 2 = 1 := by intro j; unfold G; split_ifs <;> norm_num
  simp [this]

lemma sum_dg_sq : ∑ i : Fin (2*m+2),
    ((tri m i - tri m (i+1)) - (tri m (i+1) - tri m (i+1+1))) ^ 2 = 8 := by
  simp_rw [tri_g, val_succ]
  rw [Fin.sum_univ_eq_sum_range (fun j => (G m j - G m ((j + 1) % (2*m+2))) ^ 2)]
  rw [Finset.sum_range_succ, Nat.mod_self]
  have hlast : (G m (2*m+1) - G m 0) ^ 2 = 4 := by
    unfold G; rw [if_neg (by omega), if_pos (by omega)]; norm_num
  rw [hlast]
  have hmid : ∑ j ∈ Finset.range (2*m+1), (G m j - G m ((j + 1) % (2*m+2))) ^ 2 = 4 := by
    have hrw : ∀ j ∈ Finset.range (2*m+1), (G m j - G m ((j + 1) % (2*m+2))) ^ 2 =
        if j = m then 4 else 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Nat.mod_eq_of_lt (by omega)]
      unfold G
      by_cases hjm : j = m
      · subst hjm; rw [if_pos (by omega), if_neg (by omega)]; norm_num
      · rw [if_neg hjm]
        by_cases hj2 : j < m
        · rw [if_pos (by omega), if_pos (by omega)]; norm_num
        · rw [if_neg (by omega), if_neg (by omega)]; norm_num
    rw [Finset.sum_congr rfl hrw, Finset.sum_ite_eq']
    simp; omega
  rw [hmid]; norm_num
end Tri

/-- **Tightness of Δ + 1 (every Δ).** For every d ≥ 1 and ε > 0 there is a simple unweighted
digraph with in- and out-degree d at every vertex (the blow-up `W` of a directed cycle),
opinions `s`, a Nash equilibrium `y` and a profile `z` with `C(z) > 0` and
`C(y) > (d + 1 - ε) C(z)`. -/
theorem tight (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, SimpleRegularEulerian (W (k := k) (d := d)) d ∧
      ∃ s y z : Fin (k+2) × Fin d → ℝ, IsNash W s y ∧ 0 < social W s z ∧
        social W s y > ((d:ℝ) + 1 - ε) * social W s z := by
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * (d:ℝ) * (d + 1) ^ 2 / ε)
  refine ⟨2*m, W_regular, sY (d := d) (tri m), yY (tri m), sY (d := d) (tri m),
    nash (tri m), ?_, ?_⟩
  all_goals rw [social_s, ← Finset.mul_sum, h_identity, sum_g_sq, sum_dg_sq]
  · have : (1:ℝ) ≤ d := by exact_mod_cast hd
    positivity
  · rw [social_y, ← Finset.mul_sum, sum_g_sq]
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hm' : 8 * (d:ℝ) * (d + 1) ^ 2 < m * ε := by
      rw [div_lt_iff₀ hε] at hm; linarith
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have hdd : (0:ℝ) < (d:ℝ)^2 := by positivity
    -- C(y) - (d+1-ε) C(s) = d^2 * (ε (2m+2) - 8 d (d+1) (d+1-ε)) > 0
    have key : ((d:ℝ) + 1) * (2*m+2) - ((d:ℝ) + 1 - ε) * ((2*m+2) + ((d:ℝ) + d^2) * 8)
        = ε * (2*m+2) - 8 * d * (d+1) * (d + 1 - ε) := by ring
    have : 0 < ε * (2*m+2) - 8 * d * (d+1) * (d + 1 - ε) := by nlinarith
    have e : (d:ℝ) * (((d:ℝ)^2 + d) * (2*m+2)) - ((d:ℝ) + 1 - ε) *
        ((d:ℝ) * ((d:ℝ) * ((2*m+2) + ((d:ℝ) + d^2) * 8))) =
        (d:ℝ)^2 * (ε * (2*m+2) - 8 * d * (d+1) * (d + 1 - ε)) := by ring
    have := mul_pos hdd this
    push_cast
    linarith


/-- **The bound Δ + 1 is exact for every Δ = d ≥ 1.** -/
theorem exactly_delta_plus_one (d : ℕ) (hd : 1 ≤ d) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℝ),
        (∀ u v, w u v = 0 ∨ w u v = 1) → (∀ u, w u u = 0) →
        (∀ u, ∑ v, w u v = ∑ v, w v u) → (∀ u, ∑ v, w u v ≤ d) →
        ∀ s y z : V → ℝ, IsNash w s y → social w s y ≤ ((d:ℝ) + 1) * social w s z) ∧
    (∀ ε > 0, ∃ k : ℕ, SimpleRegularEulerian (W (k := k) (d := d)) d ∧
        ∃ s y z : Fin (k+2) × Fin d → ℝ, IsNash W s y ∧ 0 < social W s z ∧
          social W s y > ((d:ℝ) + 1 - ε) * social W s z) :=
  ⟨fun V _ _ w h01 hl he hdeg s y z hy =>
      poa_le w (d:ℝ) h01 hl he hdeg (Nat.cast_nonneg d) s y z hy,
   fun ε hε => tight d hd ε hε⟩

end BKOTight
