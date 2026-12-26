import Mathlib

open Finset BigOperators

namespace TreeMinusOne

variable {n : ℕ}

/-- Action of the Laplacian `L` of the (weighted) graph with adjacency `A`. -/
def lap (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (u : Fin n) : ℝ :=
  ∑ w, A u w * (x u - x w)

/-- `τ = 2·1 − deg`. -/
def tau (A : Fin n → Fin n → ℝ) (u : Fin n) : ℝ := 2 - ∑ w, A u w

/-- `(L − 2I) x = c τ`. -/
def E (A : Fin n → Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ u, lap A x u - 2 * x u = c * tau A u

def armAdj (k l : Fin 4) : ℝ := if k.val + 1 = l.val ∨ l.val + 1 = k.val then 1 else 0

/-- Attach a pendant path `a₀ a₁ a₂ a₃` (with `a₀ ∼ v`) at the vertex `v`. -/
def attach (A : Fin n → Fin n → ℝ) (v : Fin n) : Fin (n+4) → Fin (n+4) → ℝ :=
  fun p q => Fin.addCases (motive := fun _ => ℝ)
    (fun i => Fin.addCases (motive := fun _ => ℝ) (fun j => A i j)
        (fun k => if i = v ∧ k = 0 then 1 else 0) q)
    (fun k => Fin.addCases (motive := fun _ => ℝ) (fun j => if j = v ∧ k = 0 then 1 else 0)
        (fun l => armAdj k l) q) p

@[simp] lemma attach_ll (A : Fin n → Fin n → ℝ) (v i j : Fin n) :
    attach A v (Fin.castAdd 4 i) (Fin.castAdd 4 j) = A i j := by simp [attach]
@[simp] lemma attach_lr (A : Fin n → Fin n → ℝ) (v i : Fin n) (k : Fin 4) :
    attach A v (Fin.castAdd 4 i) (Fin.natAdd n k) = if i = v ∧ k = 0 then 1 else 0 := by
  simp [attach]
@[simp] lemma attach_rl (A : Fin n → Fin n → ℝ) (v j : Fin n) (k : Fin 4) :
    attach A v (Fin.natAdd n k) (Fin.castAdd 4 j) = if j = v ∧ k = 0 then 1 else 0 := by
  simp [attach]
@[simp] lemma attach_rr (A : Fin n → Fin n → ℝ) (v : Fin n) (k l : Fin 4) :
    attach A v (Fin.natAdd n k) (Fin.natAdd n l) = armAdj k l := by simp [attach]

section
variable (A : Fin n → Fin n → ℝ) (v : Fin n) (x : Fin (n+4) → ℝ)

/-- restriction to the old vertices -/
def old : Fin n → ℝ := fun i => x (Fin.castAdd 4 i)
def a (k : Fin 4) : ℝ := x (Fin.natAdd n k)

lemma lap_old (i : Fin n) :
    lap (attach A v) x (Fin.castAdd 4 i) =
      lap A (old x) i + (if i = v then old x i - a x 0 else 0) := by
  unfold lap
  rw [Fin.sum_univ_add]
  simp only [attach_ll, attach_lr, old, a]
  congr 1
  rw [Fin.sum_univ_four]
  by_cases h : i = v <;> simp [h]

lemma tau_old (i : Fin n) :
    tau (attach A v) (Fin.castAdd 4 i) = tau A i - (if i = v then 1 else 0) := by
  unfold tau
  rw [Fin.sum_univ_add, Fin.sum_univ_four]
  by_cases h : i = v <;> simp [h] <;> ring

lemma lap_arm0 : lap (attach A v) x (Fin.natAdd n 0) = 2 * a x 0 - old x v - a x 1 := by
  unfold lap
  rw [Fin.sum_univ_add, Fin.sum_univ_four]
  simp [old, a, armAdj, Finset.sum_ite_eq']
  ring
lemma lap_arm1 : lap (attach A v) x (Fin.natAdd n 1) = 2 * a x 1 - a x 0 - a x 2 := by
  unfold lap
  rw [Fin.sum_univ_add, Fin.sum_univ_four]
  simp [a, armAdj]
  ring
lemma lap_arm2 : lap (attach A v) x (Fin.natAdd n 2) = 2 * a x 2 - a x 1 - a x 3 := by
  unfold lap
  rw [Fin.sum_univ_add, Fin.sum_univ_four]
  simp [a, armAdj]
  ring
lemma lap_arm3 : lap (attach A v) x (Fin.natAdd n 3) = a x 3 - a x 2 := by
  unfold lap
  rw [Fin.sum_univ_add, Fin.sum_univ_four]
  simp [a, armAdj]
lemma tau_arm0 : tau (attach A v) (Fin.natAdd n 0) = 0 := by
  unfold tau; rw [Fin.sum_univ_add, Fin.sum_univ_four]; simp [armAdj]; norm_num
lemma tau_arm1 : tau (attach A v) (Fin.natAdd n 1) = 0 := by
  unfold tau; rw [Fin.sum_univ_add, Fin.sum_univ_four]; simp [armAdj]; norm_num
lemma tau_arm2 : tau (attach A v) (Fin.natAdd n 2) = 0 := by
  unfold tau; rw [Fin.sum_univ_add, Fin.sum_univ_four]; simp [armAdj]; norm_num
lemma tau_arm3 : tau (attach A v) (Fin.natAdd n 3) = 1 := by
  unfold tau; rw [Fin.sum_univ_add, Fin.sum_univ_four]; simp [armAdj]; norm_num

end

/-- Solutions of `(L' − 2I)x' = cτ'` on the tree with the new arm are exactly the
extensions of solutions on the old tree, with arm values `(c+x_v, −x_v, −c−x_v, x_v)`. -/
theorem E_attach (A : Fin n → Fin n → ℝ) (v : Fin n) (c : ℝ) (x : Fin (n+4) → ℝ) :
    E (attach A v) c x ↔
      (E A c (old x) ∧ a x 0 = c + old x v ∧ a x 1 = -old x v ∧
        a x 2 = -c - old x v ∧ a x 3 = old x v) := by
  constructor
  · intro h
    have h0 := h (Fin.natAdd n 0)
    have h1 := h (Fin.natAdd n 1)
    have h2 := h (Fin.natAdd n 2)
    have h3 := h (Fin.natAdd n 3)
    rw [lap_arm0, tau_arm0] at h0
    rw [lap_arm1, tau_arm1] at h1
    rw [lap_arm2, tau_arm2] at h2
    rw [lap_arm3, tau_arm3] at h3
    simp only [a, old, mul_zero, mul_one] at h0 h1 h2 h3
    simp only [a]
    have e1 : x (Fin.natAdd n 1) = -old x v := by simp only [old]; linarith
    have e3 : x (Fin.natAdd n 3) = old x v := by simp only [old]; linarith
    have e2 : x (Fin.natAdd n 2) = -c - old x v := by simp only [old]; linarith
    have e0 : x (Fin.natAdd n 0) = c + old x v := by simp only [old]; linarith
    refine ⟨?_, e0, e1, e2, e3⟩
    intro i
    have hi := h (Fin.castAdd 4 i)
    rw [lap_old, tau_old] at hi
    by_cases hv : i = v
    · subst hv; simp only [ite_true, a] at hi; rw [e0] at hi
      simp only [old] at hi ⊢; linarith
    · simp only [hv, ite_false] at hi; simp only [old] at hi ⊢; linarith
  · rintro ⟨h, e0, e1, e2, e3⟩ u
    refine Fin.addCases (motive := fun u => lap (attach A v) x u - 2 * x u = c * tau (attach A v) u)
      ?_ ?_ u
    · intro i
      rw [lap_old, tau_old]
      have hi := h i
      by_cases hv : i = v
      · subst hv; simp only [ite_true]; rw [e0]; simp only [old] at hi ⊢; linarith
      · simp only [hv, ite_false]; simp only [old] at hi ⊢; linarith
    · intro k
      simp only [a, old] at e0 e1 e2 e3
      have k0 : lap (attach A v) x (Fin.natAdd n 0) - 2 * x (Fin.natAdd n 0)
          = c * tau (attach A v) (Fin.natAdd n 0) := by
        rw [lap_arm0, tau_arm0]; simp only [a, old]; rw [e0, e1]; ring
      have k1 : lap (attach A v) x (Fin.natAdd n 1) - 2 * x (Fin.natAdd n 1)
          = c * tau (attach A v) (Fin.natAdd n 1) := by
        rw [lap_arm1, tau_arm1]; simp only [a, old]; rw [e0, e2]; ring
      have k2 : lap (attach A v) x (Fin.natAdd n 2) - 2 * x (Fin.natAdd n 2)
          = c * tau (attach A v) (Fin.natAdd n 2) := by
        rw [lap_arm2, tau_arm2]; simp only [a, old]; rw [e1, e3]; ring
      have k3 : lap (attach A v) x (Fin.natAdd n 3) - 2 * x (Fin.natAdd n 3)
          = c * tau (attach A v) (Fin.natAdd n 3) := by
        rw [lap_arm3, tau_arm3]; simp only [a, old]; rw [e2, e3]; ring
      fin_cases k
      · exact k0
      · exact k1
      · exact k2
      · exact k3

/-- `τ'ᵀx' = τᵀx` for such extensions. -/
theorem tau_dot_attach (A : Fin n → Fin n → ℝ) (v : Fin n) (x : Fin (n+4) → ℝ)
    (e3 : a x 3 = old x v) :
    ∑ u, tau (attach A v) u * x u = ∑ i, tau A i * old x i := by
  rw [Fin.sum_univ_add, Fin.sum_univ_four]
  simp only [tau_old, tau_arm0, tau_arm1, tau_arm2, tau_arm3]
  simp only [a] at e3
  have : ∑ i : Fin n, (tau A i - if i = v then 1 else 0) * x (Fin.castAdd 4 i)
      = ∑ i, tau A i * old x i - old x v := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, old]
  rw [this, e3]; ring

lemma lap_sub (A : Fin n → Fin n → ℝ) (x y : Fin n → ℝ) (u : Fin n) :
    lap A (x - y) u = lap A x u - lap A y u := by
  simp only [lap, Pi.sub_apply, ← Finset.sum_sub_distrib]
  congr 1; ext w; ring

lemma lap_smul (A : Fin n → Fin n → ℝ) (t : ℝ) (x : Fin n → ℝ) (u : Fin n) :
    lap A (t • x) u = t * lap A x u := by
  simp only [lap, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1; ext w; ring

lemma E_sub {A : Fin n → Fin n → ℝ} {c d : ℝ} {x y : Fin n → ℝ} (hx : E A c x) (hy : E A d y) :
    E A (c - d) (x - y) := by
  intro u; rw [lap_sub]; have := hx u; have := hy u; simp only [Pi.sub_apply]; linarith

lemma E_smul {A : Fin n → Fin n → ℝ} {c : ℝ} {y : Fin n → ℝ} (t : ℝ) (hy : E A c y) :
    E A (t * c) (t • y) := by
  intro u; rw [lap_smul]; have := hy u; simp only [Pi.smul_apply, smul_eq_mul]
  calc t * lap A y u - 2 * (t * y u) = t * (lap A y u - 2 * y u) := by ring
    _ = _ := by rw [this]; ring

/-- The family `T(4k+2)` of Zhang and Lin: start from `P₂` and repeatedly attach a pendant `P₄`
(joined by an edge from one of its end vertices to an arbitrary vertex). -/
inductive Good : (n : ℕ) → (Fin n → Fin n → ℝ) → Prop
  | base : Good 2 (fun i j => if i = j then 0 else 1)
  | step {n : ℕ} {A : Fin n → Fin n → ℝ} (v : Fin n) : Good n A → Good (n+4) (attach A v)

structure Inv (n : ℕ) (A : Fin n → Fin n → ℝ) : Prop where
  two_le : 2 ≤ n
  ker_perp : ∀ x, E A 0 x → ∑ u, tau A u * x u = 0
  F_eq : ∀ x, E A 1 x → ∑ u, tau A u * x u = -1
  solv : ∃ y, E A 1 y
  ker_one : ∃ z, z ≠ 0 ∧ E A 0 z ∧ ∀ x, E A 0 x → ∃ t : ℝ, x = t • z

/-- the extension map -/
def ext (v : Fin n) (c : ℝ) (x : Fin n → ℝ) : Fin (n+4) → ℝ :=
  Fin.addCases (motive := fun _ => ℝ) x
    ![c + x v, -x v, -c - x v, x v]

lemma old_ext (v : Fin n) (c : ℝ) (x : Fin n → ℝ) : old (ext v c x) = x := by
  funext i; simp [old, ext]

lemma ext_spec (A : Fin n → Fin n → ℝ) (v : Fin n) (c : ℝ) (x : Fin n → ℝ) (h : E A c x) :
    E (attach A v) c (ext v c x) := by
  rw [E_attach, old_ext]
  refine ⟨h, ?_, ?_, ?_, ?_⟩ <;> simp [a, ext]

theorem inv_of_good {n : ℕ} {A : Fin n → Fin n → ℝ} (h : Good n A) : Inv n A := by
  induction h with
  | base =>
    refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have h0 := hx 0
      simp [lap, tau, Fin.sum_univ_two] at h0 ⊢
      linarith
    · intro x hx
      have h0 := hx 0
      simp [lap, tau, Fin.sum_univ_two] at h0 ⊢
      linarith
    · refine ⟨![-1/2, -1/2], ?_⟩
      intro u; fin_cases u <;> simp [lap, tau, Fin.sum_univ_two] <;> norm_num
    · refine ⟨![1, -1], ?_, ?_, ?_⟩
      · intro h0; have := congrFun h0 0; simp at this
      · intro u; fin_cases u <;> simp [lap, tau, Fin.sum_univ_two] <;> norm_num
      · intro x hx
        refine ⟨x 0, ?_⟩
        have h0 := hx 0
        simp [lap, tau, Fin.sum_univ_two] at h0
        funext u; fin_cases u
        · simp
        · simp; linarith
  | @step n A v _ ih =>
    obtain ⟨h2, hk, hF, ⟨y, hy⟩, ⟨z, hz0, hz, hzall⟩⟩ := ih
    have P1 : ∀ x, E (attach A v) 0 x → ∑ u, tau (attach A v) u * x u = 0 := by
      intro x hx
      rw [E_attach] at hx
      rw [tau_dot_attach A v x hx.2.2.2.2]
      exact hk _ hx.1
    have P2 : ∀ x, E (attach A v) 1 x → ∑ u, tau (attach A v) u * x u = -1 := by
      intro x hx
      rw [E_attach] at hx
      rw [tau_dot_attach A v x hx.2.2.2.2]
      exact hF _ hx.1
    have P3 : ∃ y', E (attach A v) 1 y' := ⟨ext v 1 y, ext_spec A v 1 y hy⟩
    have P4 : ∃ z', z' ≠ 0 ∧ E (attach A v) 0 z' ∧
        ∀ x, E (attach A v) 0 x → ∃ t : ℝ, x = t • z' := by
      refine ⟨ext v 0 z, ?_, ext_spec A v 0 z hz, ?_⟩
      · intro h0; apply hz0; rw [← old_ext v 0 z, h0]; rfl
      · intro x hx
        have hx' := (E_attach A v 0 x).1 hx
        obtain ⟨t, ht⟩ := hzall _ hx'.1
        refine ⟨t, ?_⟩
        funext u
        refine Fin.addCases (motive := fun u => x u = (t • ext v 0 z) u) ?_ ?_ u
        · intro i
          have := congrFun ht i
          simpa [old, ext] using this
        · intro k
          have hv := congrFun ht v
          simp only [old, Pi.smul_apply, smul_eq_mul] at hv
          obtain ⟨_, e0, e1, e2, e3⟩ := hx'
          simp only [a, old] at e0 e1 e2 e3
          fin_cases k
          · simp [ext, e0, hv]
          · simp [ext, e1, hv]
          · simp [ext, e2, hv]
          · simp [ext, e3, hv]
    exact ⟨by omega, P1, P2, P3, P4⟩

/-- **Main theorem (Laplacian side).** For every tree in `T(4k+2)`, the kernel of
`M = L − 2I − (1/(n−1)) ττᵀ` equals the kernel of `L − 2I`, and this kernel is one-dimensional.
By the Graham–Lovász formula `D⁻¹ = −½L + ττᵀ/(2(n−1))`, `ker (D + I) = ker M`, so `−1` is a
simple eigenvalue of the distance matrix. -/
theorem main {n : ℕ} {A : Fin n → Fin n → ℝ} (h : Good n A) :
    (∃ z : Fin n → ℝ, z ≠ 0 ∧ E A 0 z ∧ ∀ x, E A 0 x → ∃ t : ℝ, x = t • z) ∧
    ∀ x : Fin n → ℝ, (E A ((∑ u, tau A u * x u) / ((n : ℝ) - 1)) x ↔ E A 0 x) := by
  obtain ⟨h2, hk, hF, ⟨y, hy⟩, hone⟩ := inv_of_good h
  refine ⟨hone, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · set c := (∑ u, tau A u * x u) / ((n : ℝ) - 1) with hc
    have hd := E_sub hx (E_smul c hy)
    rw [mul_one, sub_self] at hd
    have h0 := hk _ hd
    have hFy := hF y hy
    have hsum : ∑ u, tau A u * (x - c • y) u = (∑ u, tau A u * x u) - c * (-1) := by
      rw [← hFy]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro u _; ring
    rw [hsum] at h0
    have hn : ((n : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h2
      linarith
    have hcz : c = 0 := by
      have e : (∑ u, tau A u * x u) = c * ((n : ℝ) - 1) := by
        rw [hc]; field_simp
      have : c * ((n : ℝ) - 1) + c = 0 := by linarith
      have hn' : (n : ℝ) ≠ 0 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast h2
        linarith
      have : c * n = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hn'
    rw [hcz] at hx; exact hx
  · have := hk x hx
    rw [this, zero_div]; exact hx


/-! ## The distance matrix

`attachD D v` is the distance matrix of the tree obtained by attaching the pendant path at `v`:
distances among old vertices are unchanged, `d(i, aₖ) = d(i, v) + k + 1`, `d(aₖ, aₗ) = |k − l|`. -/

def armDist (k l : Fin 4) : ℝ := |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|

def attachD (D : Fin n → Fin n → ℝ) (v : Fin n) : Fin (n+4) → Fin (n+4) → ℝ :=
  fun p q => Fin.addCases (motive := fun _ => ℝ)
    (fun i => Fin.addCases (motive := fun _ => ℝ) (fun j => D i j)
        (fun k => D i v + ((k : ℕ) : ℝ) + 1) q)
    (fun k => Fin.addCases (motive := fun _ => ℝ) (fun j => D j v + ((k : ℕ) : ℝ) + 1)
        (fun l => armDist k l) q) p

@[simp] lemma attachD_ll (D : Fin n → Fin n → ℝ) (v i j : Fin n) :
    attachD D v (Fin.castAdd 4 i) (Fin.castAdd 4 j) = D i j := by simp [attachD]
@[simp] lemma attachD_lr (D : Fin n → Fin n → ℝ) (v i : Fin n) (k : Fin 4) :
    attachD D v (Fin.castAdd 4 i) (Fin.natAdd n k) = D i v + ((k : ℕ) : ℝ) + 1 := by
  simp [attachD]
@[simp] lemma attachD_rl (D : Fin n → Fin n → ℝ) (v j : Fin n) (k : Fin 4) :
    attachD D v (Fin.natAdd n k) (Fin.castAdd 4 j) = D j v + ((k : ℕ) : ℝ) + 1 := by
  simp [attachD]
@[simp] lemma attachD_rr (D : Fin n → Fin n → ℝ) (v : Fin n) (k l : Fin 4) :
    attachD D v (Fin.natAdd n k) (Fin.natAdd n l) = armDist k l := by simp [attachD]

/-- Trees of `T(4k+2)` together with their distance matrices. -/
inductive GoodD : (n : ℕ) → (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → Prop
  | base : GoodD 2 (fun i j => if i = j then 0 else 1) (fun i j => if i = j then 0 else 1)
  | step {n : ℕ} {A D : Fin n → Fin n → ℝ} (v : Fin n) :
      GoodD n A D → GoodD (n+4) (attach A v) (attachD D v)

lemma good_of_goodD {n : ℕ} {A D : Fin n → Fin n → ℝ} (h : GoodD n A D) : Good n A := by
  induction h with
  | base => exact Good.base
  | step v _ ih => exact Good.step v ih


section rows
variable (A : Fin n → Fin n → ℝ) (v : Fin n) (g : Fin (n+4) → ℝ)

lemma row_old (i : Fin n) : ∑ y, attach A v (Fin.castAdd 4 i) y * g y
    = ∑ j, A i j * g (Fin.castAdd 4 j) + (if i = v then g (Fin.natAdd n 0) else 0) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_four]
  by_cases h : i = v <;> simp [h]
lemma row_arm0 : ∑ y, attach A v (Fin.natAdd n 0) y * g y
    = g (Fin.castAdd 4 v) + g (Fin.natAdd n 1) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_four]; simp [armAdj, Finset.sum_ite_eq']
lemma row_arm1 : ∑ y, attach A v (Fin.natAdd n 1) y * g y
    = g (Fin.natAdd n 0) + g (Fin.natAdd n 2) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_four]; simp [armAdj]
lemma row_arm2 : ∑ y, attach A v (Fin.natAdd n 2) y * g y
    = g (Fin.natAdd n 1) + g (Fin.natAdd n 3) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_four]; simp [armAdj]
lemma row_arm3 : ∑ y, attach A v (Fin.natAdd n 3) y * g y = g (Fin.natAdd n 2) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_four]; simp [armAdj]
end rows

lemma forall_add {P : Fin (n+4) → Prop} (h1 : ∀ i, P (Fin.castAdd 4 i))
    (h2 : ∀ k, P (Fin.natAdd n k)) : ∀ q, P q := fun q => Fin.addCases h1 h2 q

lemma forall_four {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ k, P k := by
  intro k; fin_cases k <;> assumption

lemma ne_ca_na (i : Fin n) (k : Fin 4) : (Fin.castAdd 4 i : Fin (n+4)) ≠ Fin.natAdd n k := by
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- Identities for the distance matrix of a tree: `A`, `D` symmetric, zero diagonal,
`LD = τ1ᵀ − 2I`, `Dτ = (n−1)1`, `1ᵀτ = 2`. -/
structure DInv (n : ℕ) (A D : Fin n → Fin n → ℝ) : Prop where
  Asymm : ∀ i j, A i j = A j i
  symm : ∀ i j, D i j = D j i
  diag : ∀ i, D i i = 0
  LD : ∀ u w, ∑ y, A u y * (D u w - D y w) = tau A u - if u = w then 2 else 0
  Dtau : ∀ u, ∑ w, D u w * tau A w = (n : ℝ) - 1
  sumtau : ∑ w, tau A w = 2

theorem dinv_of_goodD {n : ℕ} {A D : Fin n → Fin n → ℝ} (h : GoodD n A D) : DInv n A D := by
  induction h with
  | base =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp
    · intro i j; fin_cases i <;> fin_cases j <;> simp
    · intro i; simp
    · intro u w; fin_cases u <;> fin_cases w <;> simp [tau, Fin.sum_univ_two] <;> norm_num
    · intro u; fin_cases u <;> simp [tau, Fin.sum_univ_two] <;> norm_num
    · simp [tau, Fin.sum_univ_two]; norm_num
  | @step n A D v _ ih =>
    obtain ⟨hA, hs, hd, hLD, hDt, hst⟩ := ih
    have hτ := tau_old A v
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine forall_add (fun i => ?_) (fun k => ?_) <;>
        refine forall_add (fun j => ?_) (fun l => ?_) <;>
        simp [hA, armAdj, eq_comm, or_comm, and_comm]
    · refine forall_add (fun i => ?_) (fun k => ?_) <;>
        refine forall_add (fun j => ?_) (fun l => ?_) <;>
        simp [hs, armDist, abs_sub_comm]
    · refine forall_add (fun i => ?_) (fun k => ?_)
      · simp [hd]
      · simp [armDist]
    · refine forall_add (fun i => ?_) ?_
      · refine forall_add (fun j => ?_) (fun k => ?_)
        · simp only [row_old, hτ, attachD_ll, attachD_rl, Fin.castAdd_inj]
          rw [hLD i j]
          by_cases hv : i = v
          · subst hv; simp [hs j i]; ring
          · simp [hv]
        · simp only [row_old, hτ, attachD_lr, attachD_rr, if_neg (ne_ca_na i k)]
          have hsum : ∑ y : Fin n, A i y * (D i v + ((k:ℕ):ℝ) + 1 - (D y v + ((k:ℕ):ℝ) + 1))
              = ∑ y, A i y * (D i v - D y v) := by
            apply Finset.sum_congr rfl; intro y _; ring
          rw [hsum, hLD i v]
          by_cases hv : i = v
          · subst hv
            have : armDist 0 k = ((k:ℕ):ℝ) := by simp [armDist]
            simp [this, hd]; ring
          · simp [hv]
      · refine forall_four ?_ ?_ ?_ ?_
        · refine forall_add (fun j => ?_) (forall_four ?_ ?_ ?_ ?_)
          · simp only [row_arm0, tau_arm0, if_neg (ne_ca_na j 0).symm]; simp [hs j v] <;> try ring
          all_goals simp only [row_arm0, tau_arm0]; simp [armDist, hd] <;> try norm_num
        · refine forall_add (fun j => ?_) (forall_four ?_ ?_ ?_ ?_)
          · simp only [row_arm1, tau_arm1, if_neg (ne_ca_na j 1).symm]; simp <;> try ring
          all_goals simp only [row_arm1, tau_arm1]; simp [armDist] <;> try norm_num
        · refine forall_add (fun j => ?_) (forall_four ?_ ?_ ?_ ?_)
          · simp only [row_arm2, tau_arm2, if_neg (ne_ca_na j 2).symm]; simp <;> try ring
          all_goals simp only [row_arm2, tau_arm2]; simp [armDist] <;> try norm_num
        · refine forall_add (fun j => ?_) (forall_four ?_ ?_ ?_ ?_)
          · simp only [row_arm3, tau_arm3, if_neg (ne_ca_na j 3).symm]; simp <;> try ring
          all_goals simp only [row_arm3, tau_arm3]; simp [armDist] <;> try norm_num
    · refine forall_add (fun i => ?_) (fun k => ?_)
      · rw [Fin.sum_univ_add, Fin.sum_univ_four]
        simp only [hτ, tau_arm0, tau_arm1, tau_arm2, tau_arm3, attachD_ll, attachD_lr]
        have e : ∑ j : Fin n, D i j * (tau A j - if j = v then 1 else 0)
            = ∑ j, D i j * tau A j - D i v := by
          simp [mul_sub, Finset.sum_sub_distrib]
        rw [e, hDt i]; simp; ring
      · rw [Fin.sum_univ_add, Fin.sum_univ_four]
        simp only [hτ, tau_arm0, tau_arm1, tau_arm2, tau_arm3, attachD_rl, attachD_rr]
        have e : ∑ j : Fin n, (D j v + ((k:ℕ):ℝ) + 1) * (tau A j - if j = v then 1 else 0)
            = ∑ j, D v j * tau A j + (((k:ℕ):ℝ) + 1) * ∑ j, tau A j - (((k:ℕ):ℝ) + 1) := by
          have : ∀ j, (D j v + ((k:ℕ):ℝ) + 1) * (tau A j - if j = v then 1 else 0)
              = D v j * tau A j + (((k:ℕ):ℝ) + 1) * tau A j
                - (if j = v then D j v + ((k:ℕ):ℝ) + 1 else 0) := by
            intro j; rw [hs j v]; split_ifs <;> ring
          simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_ite_eq', Finset.mem_univ, if_true, hd]
          ring
        rw [e, hDt v, hst]
        fin_cases k <;> simp [armDist] <;> push_cast <;> norm_num <;> ring
    · rw [Fin.sum_univ_add, Fin.sum_univ_four]
      simp only [hτ, tau_arm0, tau_arm1, tau_arm2, tau_arm3]
      simp [Finset.sum_sub_distrib, hst]

/-- `ker (D + I) = ker M` for trees, from `LD = τ1ᵀ − 2I` and `Dτ = (n−1)1`. -/
theorem kerD_iff {n : ℕ} {A D : Fin n → Fin n → ℝ} (hI : DInv n A D) (hn : 2 ≤ n)
    (x : Fin n → ℝ) :
    (∀ u, ∑ w, D u w * x w = -x u) ↔ E A ((∑ u, tau A u * x u) / ((n : ℝ) - 1)) x := by
  obtain ⟨hA, hs, hd, hLD, hDt, hst⟩ := hI
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- (L (D x))_u = τ_u (1ᵀx) − 2 x_u
  have LDx : ∀ u, lap A (fun u => ∑ w, D u w * x w) u = tau A u * (∑ w, x w) - 2 * x u := by
    intro u
    have : ∀ y, A u y * ((∑ w, D u w * x w) - ∑ w, D y w * x w)
        = ∑ w, A u y * (D u w - D y w) * x w := by
      intro y; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w _; ring
    simp only [lap, this]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hLD]
    simp [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, ite_mul]
  -- (D (L x))_u = τᵀx − 2 x_u
  have DLx : ∀ u, ∑ w, D u w * lap A x w = (∑ w, tau A w * x w) - 2 * x u := by
    intro u
    have h1 : ∑ w, D u w * lap A x w = ∑ w, x w * ∑ y, A w y * (D w u - D y u) := by
      simp only [lap, Finset.mul_sum]
      have : ∀ w y, D u w * (A w y * (x w - x y))
          = A w y * D w u * x w - A w y * D u w * x y := by intro w y; rw [hs u w]; ring
      simp only [this, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun w y => A w y * D u w * x y)]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro w _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro y _
      rw [hA y w, hs u y]; ring
    rw [h1]
    simp only [hLD]
    simp [mul_sub, Finset.sum_sub_distrib, mul_comm]
  -- τᵀ D x = (n−1) 1ᵀx
  have tDx : ∑ u, tau A u * (∑ w, D u w * x w) = ((n : ℝ) - 1) * ∑ w, x w := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    have := hDt w
    calc ∑ u, tau A u * (D u w * x w) = (∑ u, D w u * tau A u) * x w := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _; rw [hs u w]; ring
      _ = _ := by rw [this]
  -- D τ evaluated
  constructor
  · intro hx u
    have h1 := LDx u
    have hfx : (fun u => ∑ w, D u w * x w) = fun u => -x u := funext hx
    rw [hfx] at h1
    have hlap : lap A x u = -(tau A u * ∑ w, x w - 2 * x u) := by
      rw [← h1]; simp only [lap, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro y _; ring
    have h2 := tDx
    simp only [hx] at h2
    have hc : (∑ u, tau A u * x u) / ((n : ℝ) - 1) = -∑ w, x w := by
      rw [div_eq_iff hn1]
      have : ∑ u, tau A u * -x u = -∑ u, tau A u * x u := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro _ _; ring
      rw [this] at h2; linarith
    rw [hc, hlap]; ring
  · intro hx u
    set c := (∑ u, tau A u * x u) / ((n : ℝ) - 1) with hc
    have key : ∑ w, D u w * (lap A x w - 2 * x w) = ∑ w, D u w * (c * tau A w) := by
      apply Finset.sum_congr rfl; intro w _; rw [hx w]
    have lhs : ∑ w, D u w * (lap A x w - 2 * x w)
        = ∑ w, D u w * lap A x w - 2 * ∑ w, D u w * x w := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro w _; ring
    have rhs : ∑ w, D u w * (c * tau A w) = c * ((n : ℝ) - 1) := by
      rw [← hDt u, Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
    have hcn : c * ((n : ℝ) - 1) = ∑ w, tau A w * x w := by
      rw [hc]; field_simp
    rw [lhs, rhs, DLx u, hcn] at key
    linarith

/-- **Theorem (fully formal for the matrices defined above).** For every tree in Zhang and Lin's
family `T(4k+2)`, with `D` its distance matrix, `−1` is an eigenvalue of `D` of multiplicity
exactly one: the solutions of `D x = −x` form a one-dimensional space. -/
theorem distance_minus_one_simple {n : ℕ} {A D : Fin n → Fin n → ℝ} (h : GoodD n A D) :
    ∃ z : Fin n → ℝ, z ≠ 0 ∧ (∀ u, ∑ w, D u w * z w = -z u) ∧
      ∀ x : Fin n → ℝ, (∀ u, ∑ w, D u w * x w = -x u) → ∃ t : ℝ, x = t • z := by
  have hG := good_of_goodD h
  have hI := dinv_of_goodD h
  have h2 := (inv_of_good hG).two_le
  obtain ⟨⟨z, hz0, hz, hzall⟩, hiff⟩ := main hG
  refine ⟨z, hz0, (kerD_iff hI h2 z).2 ((hiff z).2 hz), fun x hx => ?_⟩
  exact hzall x ((hiff x).1 ((kerD_iff hI h2 x).1 hx))

/-! ## The same statement for graphs

The family `T(4k+2)` as actual graphs, with the graph distance of Mathlib. -/

/-- `G` with a new path `a₀ a₁ a₂ a₃` whose end `a₀` is joined to the vertex `v` of `G` -/
def attachG {V : Type} (G : SimpleGraph V) (v : V) : SimpleGraph (V ⊕ Fin 4) where
  Adj p q := match p, q with
    | .inl i, .inl j => G.Adj i j
    | .inl i, .inr k => i = v ∧ k = 0
    | .inr k, .inl i => i = v ∧ k = 0
    | .inr k, .inr l => (SimpleGraph.pathGraph 4).Adj k l
  symm := ⟨by
    rintro (i | k) (j | l) h
    · exact SimpleGraph.Adj.symm (G := G) h
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm (G := SimpleGraph.pathGraph 4) h⟩
  loopless := ⟨by
    rintro (i | k) h
    · exact G.loopless.irrefl i h
    · exact (SimpleGraph.pathGraph 4).loopless.irrefl k h⟩

/-- Zhang and Lin's family `T(2) ∪ T(6) ∪ T(10) ∪ ⋯`, up to isomorphism: start from one edge and repeatedly join
an end vertex of a new path with four vertices to any vertex. -/
inductive Family : (V : Type) → SimpleGraph V → Prop
  | base : Family (Fin 2) ⊤
  | step {V : Type} {G : SimpleGraph V} (v : V) : Family V G → Family (V ⊕ Fin 4) (attachG G v)
  | iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : Family V G → Family W H

/-- a function satisfying the shortest-path equations is the distance -/
lemma dist_of_bellman {V : Type} {G : SimpleGraph V} {D : V → V → ℕ} (h0 : ∀ i, D i i = 0)
    (h1 : ∀ i j k, G.Adj i k → D i j ≤ D k j + 1) (h2 : ∀ i j, i ≠ j → ∃ k, G.Adj i k ∧ D i j = D k j + 1) :
    (∀ i j, G.Reachable i j) ∧ ∀ i j, G.dist i j = D i j := by
  have lower : ∀ i j (p : G.Walk i j), D i j ≤ p.length := by
    intro i j p
    induction p with
    | nil => rw [h0]; exact Nat.zero_le _
    | cons h p ih => rw [SimpleGraph.Walk.length_cons]; exact (h1 _ _ _ h).trans (by omega)
  have upper : ∀ n i j, D i j = n → ∃ p : G.Walk i j, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro i j hd
      by_cases hij : i = j
      · subst hij; exact ⟨.nil, rfl⟩
      · obtain ⟨k, -, hk⟩ := h2 i j hij; omega
    | succ n ih =>
      intro i j hd
      by_cases hij : i = j
      · subst hij; rw [h0] at hd; omega
      · obtain ⟨k, hk, hk'⟩ := h2 i j hij
        obtain ⟨p, hp⟩ := ih k j (by omega)
        exact ⟨.cons hk p, by simp [hp]⟩
  have hr : ∀ i j, G.Reachable i j := fun i j => by obtain ⟨p, -⟩ := upper _ i j rfl; exact ⟨p⟩
  refine ⟨hr, fun i j => le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := upper _ i j rfl; rw [← hp]; exact SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := (hr i j).exists_walk_length_eq_dist; rw [← hp]; exact lower i j p

/-- distances after attaching a path -/
def distG {V : Type} (d : V → V → ℕ) (v : V) : V ⊕ Fin 4 → V ⊕ Fin 4 → ℕ
  | .inl i, .inl j => d i j
  | .inl i, .inr k => d i v + k + 1
  | .inr k, .inl j => d v j + k + 1
  | .inr k, .inr l => (k.val - l.val) + (l.val - k.val)

lemma dist_attach {V : Type} {G : SimpleGraph V} (hG : ∀ i j, G.Reachable i j) (v : V) :
    (∀ i j, (attachG G v).Reachable i j) ∧ ∀ i j, (attachG G v).dist i j = distG G.dist v i j := by
  have adjp : ∀ k l : Fin 4, (SimpleGraph.pathGraph 4).Adj k l ↔ (k.val + 1 = l.val ∨ l.val + 1 = k.val) := fun k l => by
    rw [SimpleGraph.pathGraph_adj]
  have lip : ∀ i j k, G.Adj i k → G.dist i j ≤ G.dist k j + 1 := fun i j k h => by
    obtain ⟨p, hp⟩ := (hG k j).exists_walk_length_eq_dist
    rw [← hp]; exact SimpleGraph.dist_le (.cons h p)
  have nxt : ∀ i j, i ≠ j → ∃ k, G.Adj i k ∧ G.dist i j = G.dist k j + 1 := fun i j hij => by
    obtain ⟨p, hp⟩ := (hG i j).exists_walk_length_eq_dist
    cases p with
    | nil => exact absurd rfl hij
    | cons h p =>
      refine ⟨_, h, le_antisymm (lip _ _ _ h) ?_⟩
      rw [← hp, SimpleGraph.Walk.length_cons]; exact Nat.add_le_add_right (SimpleGraph.dist_le p) 1
  apply dist_of_bellman
  · rintro (i | k) <;> simp [distG]
  · rintro (i | a) (j | b) (k | c) h
    · exact lip i j k h
    · obtain ⟨rfl, rfl⟩ := h; simp [distG]; try omega
    · have := lip i v k h; simp only [distG]; omega
    · obtain ⟨rfl, rfl⟩ := h; simp [distG]; try omega
    · obtain ⟨rfl, rfl⟩ := h; simp [distG]; try omega
    · have := (adjp a c).mp h; simp only [distG]; omega
    · obtain ⟨rfl, rfl⟩ := h; simp [distG]; try omega
    · have := (adjp a c).mp h; simp only [distG]; omega
  · rintro (i | a) (j | b) hne
    · obtain ⟨k, hk, hk'⟩ := nxt i j (fun h => hne (by rw [h])); exact ⟨.inl k, hk, hk'⟩
    · by_cases hi : i = v
      · subst hi; exact ⟨.inr 0, ⟨rfl, rfl⟩, by simp [distG]⟩
      · obtain ⟨k, hk, hk'⟩ := nxt i v hi; exact ⟨.inl k, hk, by simp only [distG]; omega⟩
    · by_cases ha : a = 0
      · subst ha; exact ⟨.inl v, ⟨rfl, rfl⟩, by simp [distG]⟩
      · have ha' : a.val ≠ 0 := fun h => ha (Fin.ext h)
        exact ⟨.inr ⟨a.val - 1, by omega⟩, (adjp _ _).mpr (by simp; omega), by simp only [distG]; omega⟩
    · have hab : a.val ≠ b.val := fun h => hne (by rw [Fin.ext h])
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨.inr ⟨a.val + 1, by omega⟩, (adjp _ _).mpr (by simp), by simp only [distG]; omega⟩
      · exact ⟨.inr ⟨a.val - 1, by omega⟩, (adjp _ _).mpr (by simp; omega), by simp only [distG]; omega⟩

open Classical in
/-- every graph in the family is described by the matrices used above -/
lemma family_good {V : Type} {G : SimpleGraph V} (h : Family V G) :
    (∀ i j, G.Reachable i j) ∧ ∃ (n : ℕ) (e : Fin n ≃ V),
      GoodD n (fun i j => if G.Adj (e i) (e j) then 1 else 0) (fun i j => (G.dist (e i) (e j) : ℝ)) := by
  induction h with
  | base =>
    have := dist_of_bellman (G := (⊤ : SimpleGraph (Fin 2))) (D := fun i j => if i = j then 0 else 1) (by simp)
      (by intro i j k _; split_ifs <;> omega) (fun i j hij => ⟨j, by simpa using hij, by simp [hij]⟩)
    refine ⟨this.1, 2, Equiv.refl _, ?_⟩
    convert GoodD.base using 1
    · ext i j; by_cases hij : i = j <;> simp [hij]
    · ext i j; rw [this.2]; by_cases hij : i = j <;> simp [hij]
  | @step V G v _ ih =>
    obtain ⟨hr, n, e, hg⟩ := ih
    obtain ⟨hr', hd⟩ := dist_attach hr v
    refine ⟨hr', n + 4, finSumFinEquiv.symm.trans (Equiv.sumCongr e (Equiv.refl _)), ?_⟩
    have el : ∀ i : Fin n, (finSumFinEquiv.symm.trans (Equiv.sumCongr e (Equiv.refl (Fin 4)))) (Fin.castAdd 4 i) = .inl (e i) := fun i => by simp
    have er : ∀ k : Fin 4, (finSumFinEquiv.symm.trans (Equiv.sumCongr e (Equiv.refl (Fin 4)))) (Fin.natAdd n k) = .inr k := fun k => by simp
    convert GoodD.step (e.symm v) hg using 1
    · funext p q
      revert p q
      refine forall_add (fun i => forall_add (fun j => ?_) (fun l => ?_)) (fun k => forall_add (fun j => ?_) (fun l => ?_))
      · rw [el, el, attach_ll]; rfl
      · rw [el, er, attach_lr]; simp only [attachG, Equiv.eq_symm_apply]; congr
      · rw [er, el, attach_rl]; simp only [attachG, Equiv.eq_symm_apply]; congr
      · rw [er, er, attach_rr]; simp only [attachG, SimpleGraph.pathGraph_adj, armAdj]
    · funext p q
      revert p q
      refine forall_add (fun i => forall_add (fun j => ?_) (fun l => ?_)) (fun k => forall_add (fun j => ?_) (fun l => ?_))
      · rw [el, el, attachD_ll, hd]; rfl
      · rw [el, er, attachD_lr, hd]; simp [distG]
      · rw [er, el, attachD_rl, hd]; simp [distG, SimpleGraph.dist_comm]
      · rw [er, er, attachD_rr, hd]; simp only [distG, armDist]
        fin_cases k <;> fin_cases l <;> norm_num
  | @iso V W G H f _ ih =>
    obtain ⟨hr, n, e, hg⟩ := ih
    have hd : ∀ i j, H.dist (f i) (f j) = G.dist i j := fun i j => by
      apply le_antisymm
      · obtain ⟨p, hp⟩ := (hr i j).exists_walk_length_eq_dist
        rw [← hp, ← SimpleGraph.Walk.length_map f.toHom p]; exact SimpleGraph.dist_le _
      · obtain ⟨p, hp⟩ := ((hr i j).map f.toHom).exists_walk_length_eq_dist
        have := SimpleGraph.dist_le (p.map f.symm.toHom)
        rw [SimpleGraph.Walk.length_map, hp] at this
        simpa using this
    refine ⟨fun i j => by simpa using (hr (f.symm i) (f.symm j)).map f.toHom, n, e.trans f.toEquiv, ?_⟩
    convert hg using 1
    · funext i j; have : H.Adj (f (e i)) (f (e j)) ↔ G.Adj (e i) (e j) := f.map_adj_iff
      simp [this]
    · funext i j; exact congrArg _ (hd _ _)

/-- the graphs in the family are trees -/
theorem family_isTree {V : Type} {G : SimpleGraph V} (h : Family V G) : G.IsTree := by
  classical
  obtain ⟨hr, n, e, hg⟩ := family_good h
  have : Fintype V := Fintype.ofEquiv _ e
  have h2 := (inv_of_good (good_of_goodD hg)).two_le
  have : Nonempty V := ⟨e ⟨0, by omega⟩⟩
  have hc : G.Connected := ⟨hr⟩
  have hs := (dinv_of_goodD hg).sumtau
  have hdeg : ∀ i, ∑ j, (if G.Adj (e i) (e j) then (1:ℝ) else 0) = G.degree (e i) := fun i => by
    rw [Equiv.sum_comp e (fun j => if G.Adj (e i) j then (1:ℝ) else 0), Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp only [tau, hdeg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [Equiv.sum_comp e (fun j => (G.degree j : ℝ))] at hs
  have hE := G.sum_degrees_eq_twice_card_edges
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hc, ?_⟩
  have hn : Nat.card V = n := by rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hn, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have hE' : (∑ v, (G.degree v : ℝ)) = 2 * G.edgeFinset.card := by exact_mod_cast hE
  rw [hE'] at hs
  have : ((G.edgeFinset.card + 1 : ℕ) : ℝ) = n := by push_cast; linarith
  exact_mod_cast this

/-- the distance matrix of a finite graph -/
noncomputable def distMatrix {V : Type} (G : SimpleGraph V) : Matrix V V ℝ := Matrix.of fun u v => (G.dist u v : ℝ)

/-- **Zhang and Lin's question, answer yes.** For every tree of their family, the eigenvalue `−1` of the distance
matrix has multiplicity exactly one. (The matrix is real symmetric, so the dimension of the eigenspace is also the
multiplicity as a root of the characteristic polynomial.) -/
theorem zhang_lin {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (h : Family V G) :
    G.IsTree ∧ Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (distMatrix G)) (-1)) = 1 := by
  classical
  refine ⟨family_isTree h, ?_⟩
  obtain ⟨hr, n, e, hg⟩ := family_good h
  obtain ⟨z, hz0, hz, hall⟩ := distance_minus_one_simple hg
  have conv : ∀ y : V → ℝ, y ∈ Module.End.eigenspace (Matrix.toLin' (distMatrix G)) (-1) ↔ ∀ u, ∑ w, (G.dist (e u) (e w) : ℝ) * y (e w) = -y (e u) := fun y => by
    rw [Module.End.mem_eigenspace_iff, funext_iff, ← e.forall_congr_right]
    refine forall_congr' fun u => ?_
    rw [Equiv.sum_comp e (fun w => (G.dist (e u) w : ℝ) * y w)]
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, distMatrix]
  have hz1 : (fun v => z (e.symm v)) ∈ Module.End.eigenspace (Matrix.toLin' (distMatrix G)) (-1) := (conv _).mpr fun u => by simpa using hz u
  refine finrank_eq_one (⟨_, hz1⟩ : Module.End.eigenspace (Matrix.toLin' (distMatrix G)) (-1)) (fun h0 => hz0 ?_) (fun y => ?_)
  · funext i; have := congrFun (congrArg Subtype.val h0) (e i); simpa using this
  · obtain ⟨t, ht⟩ := hall (fun i => y.1 (e i)) ((conv _).mp y.2)
    refine ⟨t, Subtype.ext (funext fun v => ?_)⟩
    have := congrFun ht (e.symm v); simp at this; simp [this]

end TreeMinusOne

#print axioms TreeMinusOne.zhang_lin
