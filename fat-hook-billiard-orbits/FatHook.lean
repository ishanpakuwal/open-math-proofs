import Mathlib

/-!
# Billiard orbits in fat-hook Young diagrams
(Hemmer, arXiv 2609.16533, Problem 7.3: reduction to a permutation of `m+n` points, and closed forms)

AI-assisted proof (Claude). Lean 4.36.0, Mathlib v4.36.0. Nothing is assumed.
-/

open Finset

namespace Hook

/-! ### Billiard orbits

Inside a box, a trajectory of slope `±1` through edge midpoints cuts off one of the four corners. So the pieces of trajectories are pairs
(box, corner); a corner is `(h, v)` with `h = true` for the right side and `v = true` for the bottom side. At a vertical side the trajectory
goes on into the next box if there is one (`h` and `v` both change), and is reflected otherwise (only `v` changes); likewise at horizontal sides. -/

abbrev Piece := (ℕ × ℕ) × Bool × Bool

/-- continue the trajectory through the vertical side of the box that the piece touches -/
def crossV (μ : YoungDiagram) : Piece → Piece
  | ((r, c), true, v) => if (r, c+1) ∈ μ then ((r, c+1), false, !v) else ((r, c), true, !v)
  | ((r, c), false, v) => if 0 < c then ((r, c-1), true, !v) else ((r, c), false, !v)

/-- continue the trajectory through the horizontal side of the box that the piece touches -/
def crossH (μ : YoungDiagram) : Piece → Piece
  | ((r, c), h, true) => if (r+1, c) ∈ μ then ((r+1, c), !h, false) else ((r, c), !h, true)
  | ((r, c), h, false) => if 0 < r then ((r-1, c), !h, true) else ((r, c), !h, false)

/-- pieces of the diagram -/
abbrev PieceIn (μ : YoungDiagram) := {s : Piece // s.1 ∈ μ}

/-- the closed billiard orbits: pieces up to continuing the trajectory -/
def Orbits (μ : YoungDiagram) := Quot fun s t : PieceIn μ => t.1 = crossV μ s.1 ∨ t.1 = crossH μ s.1

/-- number of closed billiard orbits -/
noncomputable def sigma (μ : YoungDiagram) : ℕ := Nat.card (Orbits μ)

/-- the fat hook with `m` rows of length `a` above `n` rows of length `b` -/
def fatHook (a b m n : ℕ) (h : b ≤ a) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.replicate m a ++ List.replicate n b) (by
    rw [List.sortedGE_iff_pairwise, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), List.pairwise_replicate.mpr (Or.inr le_rfl), fun x hx y hy => ?_⟩
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]; exact h)

lemma mem_hook {a b m n : ℕ} (h : b ≤ a) (r c : ℕ) : (r, c) ∈ fatHook a b m n h ↔ (r < m ∧ c < a) ∨ (m ≤ r ∧ r < m + n ∧ c < b) := by
  unfold fatHook
  rw [YoungDiagram.mem_ofRowLens]
  simp only [List.length_append, List.length_replicate]
  constructor
  · rintro ⟨h1, h2⟩
    rw [List.getElem_append] at h2
    split_ifs at h2 with h3
    · simp at h2 h3; exact Or.inl ⟨h3, h2⟩
    · simp at h2 h3; exact Or.inr ⟨h3, h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨by omega, ?_⟩; rw [List.getElem_append_left (by simpa using h1)]; simpa using h2
    · refine ⟨h2, ?_⟩; rw [List.getElem_append_right (by simpa using h1)]; simpa using h3

/-! ### The permutation -/

/-- `k ↦ k + b` on `{0,…,N-1}` -/
def rot (N b : ℕ) (k : Fin N) : Fin N := ⟨(k + b) % N, Nat.mod_lt _ k.pos⟩

lemma rot_inj (N b : ℕ) : Function.Injective (rot N b) := by
  intro x y h
  have h1 : (x + b) % N = (y + b) % N := congrArg Fin.val h
  have h2 : (x:ℕ) ≡ y [MOD N] := Nat.ModEq.add_right_cancel' b h1
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h2 x.2 y.2)

/-- rotate the block `{0,…,m-1}` by `L`, fix the rest -/
def blk (m n L : ℕ) (j : Fin (m+n)) : Fin (m+n) := if h : (j:ℕ) < m then ⟨(j + L) % m, by have := Nat.mod_lt (j+L) (by omega : 0 < m); omega⟩ else j

lemma blk_inj (m n L : ℕ) : Function.Injective (blk m n L) := by
  intro x y h
  have h := congrArg Fin.val h
  unfold blk at h
  split_ifs at h with h1 h2 h2
  · exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' L h) h1 h2)
  · have := Nat.mod_lt (x+L) (by omega : 0 < m); simp only at h; omega
  · have := Nat.mod_lt (y+L) (by omega : 0 < m); simp only at h; omega
  · exact Fin.ext h

/-- `T(k) = h((k + b) mod (m+n))` -/
noncomputable def T (m n L b : ℕ) : Equiv.Perm (Fin (m+n)) :=
  Equiv.ofBijective (fun k => blk m n L (rot (m+n) b k)) (Finite.injective_iff_bijective.mp ((blk_inj m n L).comp (rot_inj _ b)))

/-- number of cycles of a permutation, fixed points included -/
noncomputable def cycles {α : Type*} (f : Equiv.Perm α) : ℕ := Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f))

lemma same_of_inv {α β : Type*} [Finite α] {f : Equiv.Perm α} (G : α → β) (h : ∀ x, G (f x) = G x) {x y : α} (hxy : f.SameCycle x y) : G x = G y := by
  obtain ⟨i, rfl⟩ := hxy.exists_nat_pow_eq
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, h]; exact ih ⟨i, by simp⟩

/-! ### Labels -/

/-- the label of a piece, with columns counted from `x` -/
def kap (r c : ℤ) : Bool → Bool → ℤ
  | true, false => r - c - 1
  | false, true => r - c
  | false, false => -r - 1 - c
  | true, true => -r - c - 2

/-- the representative of `y` modulo `2m` in `[-m, m)` -/
def arc (m y : ℤ) : ℤ := (y + m) % (2*m) - m

lemma arc_spec {m : ℤ} (hm : 0 < m) (y : ℤ) : -m ≤ arc m y ∧ arc m y < m ∧ ∃ p, y = 2*(m*p) + arc m y := by
  have h1 := Int.emod_nonneg (y+m) (by omega : 2*m ≠ 0); have h2 := Int.emod_lt_of_pos (y+m) (by omega : 0 < 2*m)
  have h3 := Int.mul_ediv_add_emod (y+m) (2*m)
  refine ⟨by unfold arc; omega, by unfold arc; omega, (y+m)/(2*m), ?_⟩
  unfold arc; rw [mul_assoc] at h3; omega

lemma arc_unique {m : ℤ} (hm : 0 < m) (y z p : ℤ) (h1 : -m ≤ z) (h2 : z < m) (h : y = 2*(m*p) + z) : arc m y = z := by
  unfold arc
  rw [h, show 2*(m*p) + z + m = (z + m) + (2*m)*p by ring, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; ring

lemma arc_congr {m : ℤ} (hm : 0 < m) (y p : ℤ) : arc m (y + 2*(m*p)) = arc m y := by
  obtain ⟨h1, h2, q, h3⟩ := arc_spec hm y
  exact arc_unique hm _ _ (q+p) h1 h2 (by rw [mul_add]; omega)

lemma arc_neg {m : ℤ} (hm : 0 < m) (y : ℤ) : arc m (-y-1) = -arc m y - 1 := by
  obtain ⟨h1, h2, q, h3⟩ := arc_spec hm y
  exact arc_unique hm _ _ (-q) (by omega) (by omega) (by rw [mul_neg]; omega)

lemma arc_self {m : ℤ} (hm : 0 < m) {y : ℤ} (h1 : -m ≤ y) (h2 : y < m) : arc m y = y := arc_unique hm _ _ 0 h1 h2 (by simp)

/-- what a function on integer states has to satisfy to be constant on trajectories -/
structure Good {Q : Type*} (m n L b : ℕ) (c : ℤ → Q) : Prop where
  per : ∀ y, c (y + 2*(m+n)) = c y
  rev : ∀ y, c (-y-1-2*b) = c y
  wall : ∀ y : ℤ, m ≤ y → y < m+n → c (y - 2*b) = c y
  arm : ∀ y : ℤ, -m ≤ y → y < m → c (y - 2*b) = c (arc m (y + 2*L))

lemma Good.per' {Q : Type*} {m n L b : ℕ} {c : ℤ → Q} (h : Good m n L b c) (y : ℤ) (p : ℤ) : c (y + 2*((m+n)*p)) = c y := by
  induction p using Int.induction_on with
  | zero => simp
  | succ i ih => have := h.per (y + 2*((m+n)*i)); rw [← ih, ← this]; congr 1; ring
  | pred i ih => have := h.per (y + 2*((m+n)*(-i-1))); rw [← this, ← ih]; congr 1; ring

section Cyc
variable (m n L b : ℕ)

/-- class of an integer state index -/
noncomputable def c0 (hN : 0 < m+n) (i : ℤ) : Quotient (Equiv.Perm.SameCycle.setoid (T m n L b)) :=
  Quotient.mk _ ⟨(i % ((m+n:ℕ):ℤ)).toNat, by
    have h1 := Int.emod_nonneg i (by omega : ((m+n:ℕ):ℤ) ≠ 0); have h2 := Int.emod_lt_of_pos i (by omega : 0 < ((m+n:ℕ):ℤ)); omega⟩

variable {m n L b}

lemma c0_per (hN : 0 < m+n) (i p : ℤ) : c0 m n L b hN (i + (m+n)*p) = c0 m n L b hN i := by
  unfold c0; congr 2
  rw [show ((m:ℤ)+n) = ((m+n:ℕ):ℤ) by push_cast; rfl, Int.add_mul_emod_self_left]

lemma c0_nat (hN : 0 < m+n) (i : Fin (m+n)) : c0 m n L b hN i = Quotient.mk _ i := by
  unfold c0; congr 1; refine Fin.ext ?_
  simp only; rw [Int.emod_eq_of_lt (by omega) (by have := i.2; omega)]; simp

lemma T_val (k : Fin (m+n)) : (T m n L b k : ℕ) = if (k + b) % (m+n) < m then ((k + b) % (m+n) + L) % m else (k + b) % (m+n) := by
  unfold T; rw [Equiv.ofBijective_apply]; unfold blk rot; split_ifs <;> rfl

/-- one step of `T` for an integer index: `s` is the residue of `i + b` -/
lemma c0_step (hN : 0 < m+n) (i s : ℤ) (h0 : 0 ≤ s) (h1 : s < m+n) (q : ℤ) (hs : i + b = (m+n)*q + s) :
    c0 m n L b hN i = c0 m n L b hN (if s < m then (s + L) % m else s) := by
  obtain ⟨k, hk1, hk2⟩ : ∃ (k : Fin (m+n)), c0 m n L b hN i = c0 m n L b hN k ∧ ((k:ℕ):ℤ) = i % ((m+n:ℕ):ℤ) := by
    have a1 := Int.emod_nonneg i (by omega : ((m+n:ℕ):ℤ) ≠ 0); have a2 := Int.emod_lt_of_pos i (by omega : 0 < ((m+n:ℕ):ℤ))
    refine ⟨⟨(i % ((m+n:ℕ):ℤ)).toNat, by omega⟩, ?_, by simp only; omega⟩
    rw [c0_nat]; rfl
  have h3 : ((k:ℕ) + b) % (m+n) = s.toNat := by
    have e1 := Int.mul_ediv_add_emod i ((m+n:ℕ):ℤ)
    rw [← hk2] at e1
    have e2 : (((k:ℕ) + b : ℕ) : ℤ) = s + ((m+n:ℕ):ℤ) * (q - i / ((m+n:ℕ):ℤ)) := by push_cast at e1 ⊢; linear_combination hs + e1
    have e3 : ((((k:ℕ) + b) % (m+n) : ℕ) : ℤ) = s := by
      rw [Int.natCast_mod, e2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 (by push_cast; exact h1)]
    omega
  have h4 := T_val (m := m) (n := n) (L := L) (b := b) k
  rw [h3] at h4
  have h5 : ((T m n L b k : ℕ) : ℤ) = if s < m then (s + L) % m else s := by
    rw [h4]; split_ifs with a a' a'
    · push_cast; rw [Int.toNat_of_nonneg h0]
    · omega
    · omega
    · omega
  rw [hk1, ← h5, c0_nat, c0_nat]
  exact Quotient.sound ⟨1, by simp⟩

/-- class of an integer state -/
noncomputable def cl (hN : 0 < m+n) (y : ℤ) : Quotient (Equiv.Perm.SameCycle.setoid (T m n L b)) :=
  if y % 2 = 0 then c0 m n L b hN (y/2 + m/2) else c0 m n L b hN ((-y-1-2*b)/2 + m/2)

lemma cl_even (hN : 0 < m+n) {y : ℤ} (h : y % 2 = 0) : cl (m := m) (n := n) (L := L) (b := b) hN y = c0 m n L b hN (y/2 + m/2) := if_pos h

lemma cl_rev (hN : 0 < m+n) (y : ℤ) : cl (m := m) (n := n) (L := L) (b := b) hN (-y-1-2*b) = cl hN y := by
  unfold cl
  by_cases h : y % 2 = 0
  · rw [if_neg (by omega), if_pos h]; congr 1; omega
  · rw [if_pos (by omega), if_neg h]

lemma cl_wall (hN : 0 < m+n) (y : ℤ) (he : y % 2 = 0) (h1 : m ≤ y) (h2 : y < 2*(m+n) - m) :
    cl (m := m) (n := n) (L := L) (b := b) hN (y - 2*b) = cl hN y := by
  rw [cl_even hN (by omega), cl_even hN he, c0_step hN _ (y/2 + m/2) (by omega) (by omega) 0 (by omega), if_neg (by omega)]

lemma cl_arm (hm : 0 < m) (hN : 0 < m+n) (y : ℤ) (he : y % 2 = 0) (h1 : -m ≤ y) (h2 : y < m) :
    cl (m := m) (n := n) (L := L) (b := b) hN (y - 2*b) = cl hN (arc m (y + 2*L)) := by
  obtain ⟨a1, a2, p, a3⟩ := arc_spec (m := m) (by omega) (y + 2*L)
  generalize hr : arc (m:ℤ) (y + 2*L) = z at *
  rw [cl_even hN (by omega), cl_even hN (by omega), c0_step hN _ (y/2 + m/2) (by omega) (by omega) 0 (by omega), if_pos (by omega)]
  congr 1
  have : y/2 + (m:ℤ)/2 + L = (z/2 + m/2) + m * p := by generalize (m:ℤ) * p = w at *; omega
  rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

lemma cl_good (hm : 0 < m) (hN : 0 < m+n) : Good m n L b (cl (m := m) (n := n) (L := L) (b := b) hN) := by
  have hper : ∀ y, cl (m := m) (n := n) (L := L) (b := b) hN (y + 2*(m+n)) = cl hN y := by
    intro y
    unfold cl
    by_cases h : y % 2 = 0
    · rw [if_pos (by omega), if_pos h, ← c0_per hN (y/2 + m/2) 1]; congr 1; omega
    · rw [if_neg (by omega), if_neg h, ← c0_per hN _ 1]; congr 1; omega
  refine ⟨hper, cl_rev hN, fun y h1 h2 => ?_, fun y h1 h2 => ?_⟩
  · by_cases h : y % 2 = 0
    · exact cl_wall hN y h h1 (by omega)
    · -- use the reversed state `2(m+n)-1-y`
      have e1 := cl_wall (L := L) (b := b) hN (-y-1 + 2*(m+n)) (by omega) (by omega) (by omega)
      rw [show -y-1 + 2*((m:ℤ)+n) - 2*b = (-y-1-2*b) + 2*(m+n) by ring, hper, hper, cl_rev] at e1
      rw [e1, ← cl_rev]; congr 1; ring
  · have hm' : (0:ℤ) < m := by omega
    by_cases h : y % 2 = 0
    · exact cl_arm hm hN y h h1 h2
    · obtain ⟨a1, a2, p, a3⟩ := arc_spec hm' (y + 2*L)
      have a4 := arc_neg hm' (y + 2*L)
      have e1 := cl_arm (n := n) (L := L) (b := b) hm hN (-arc m (y+2*L)-1) (by generalize (m:ℤ) * p = w at *; omega) (by omega) (by omega)
      rw [cl_rev] at e1
      rw [e1, ← a4]
      have e2 : arc (m:ℤ) (arc m (-(y+2*L)-1) + 2*L) = -y-1 := by
        rw [a4]
        exact arc_unique hm' _ _ p (by omega) (by omega) (by omega)
      rw [e2, ← cl_rev]; congr 1; ring

/-- every good function factors through the classes -/
lemma good_factor {Q : Type*} {c : ℤ → Q} (hm : 0 < m) (h : Good m n L b c) (t : Fin (m+n)) : c (2*(T m n L b t - m/2 : ℤ)) = c (2*(t - m/2 : ℤ)) := by
  have hm' : (0:ℤ) < m := by omega
  have ht := t.2
  have h1 := Nat.mod_lt (t+b) (show 0 < m+n by omega)
  have h2 := Nat.div_add_mod (t+b) (m+n)
  rw [T_val]
  obtain ⟨s, hs⟩ : ∃ s, s = (t+b) % (m+n) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (t+b)/(m+n) := ⟨_, rfl⟩
  rw [← hs] at h1 h2 ⊢; rw [← hq] at h2
  have e0 : c (2*(t - m/2 : ℤ)) = c (2*(s - m/2 : ℤ) - 2*b) := by
    rw [← h.per' (2*(s - m/2 : ℤ) - 2*b) q]; congr 1
    have : (((m+n)*q + s : ℕ) : ℤ) = ((t + b : ℕ):ℤ) := by rw [h2]
    push_cast at this; linarith
  rw [e0]
  split_ifs with hc
  · rw [h.arm _ (by omega) (by omega)]; congr 1; symm
    have h3 := Nat.div_add_mod (s+L) m; have h4 := Nat.mod_lt (s+L) (show 0 < m by omega)
    refine arc_unique hm' _ _ ((s+L)/m) (by omega) (by omega) ?_
    have : (((m*((s+L)/m) + (s+L)%m) : ℕ) : ℤ) = ((s + L : ℕ):ℤ) := by rw [h3]
    push_cast at this ⊢; linarith
  · by_cases h3 : 2*(s - m/2 : ℤ) < m + n
    · exact (h.wall _ (by omega) h3).symm
    · have e1 := h.wall (-(2*(s - m/2 : ℤ)) - 1 + 2*(m+n)) (by omega) (by omega)
      rw [show -(2*(s - m/2 : ℤ)) - 1 + 2*((m:ℤ)+n) - 2*b = (-(2*(s - m/2 : ℤ)) - 1 - 2*b) + 2*(m+n) by ring, h.per, h.per, h.rev] at e1
      rw [e1, ← h.rev]; congr 1; ring
end Cyc


/-! ### Labels are constant along trajectories -/

section Geo
variable {a b m n : ℕ} (hba : b < a) (hb : 0 < b) (hm : 0 < m)

/-- value of a state function on a piece -/
def lab {Q : Type*} (m b : ℕ) (c : ℤ → Q) (s : Piece) : Q :=
  if s.1.2 < b then c (kap s.1.1 s.1.2 s.2.1 s.2.2 - b) else c (arc m (kap s.1.1 (s.1.2 - b) s.2.1 s.2.2) - 2*b)

include hb hm in
lemma lab_V {Q : Type*} {c : ℤ → Q} (hc : Good m n (a-b) b c) (s : Piece) (hs : s.1 ∈ fatHook a b m n hba.le) :
    (crossV (fatHook a b m n hba.le) s).1 ∈ fatHook a b m n hba.le ∧ lab m b c (crossV (fatHook a b m n hba.le) s) = lab m b c s := by
  obtain ⟨⟨r, k⟩, h, v⟩ := s
  have hm' : (0:ℤ) < m := by omega
  rw [mem_hook] at hs
  have hL : ((a - b : ℕ):ℤ) = a - b := by omega
  -- the wall of the arm
  have warm : ∀ r : ℤ, 0 ≤ r → r < m → c (arc m (r - ((a:ℤ)-1-b) - 1) - 2*b) = c (arc m (-r - ((a:ℤ)-1-b) - 2) - 2*b) := by
    intro r h0 h1
    obtain ⟨a1, a2, p, a3⟩ := arc_spec hm' (r - ((a:ℤ)-1-b) - 1)
    rw [hc.arm _ a1 a2, ← hc.rev]
    have e1 := arc_neg hm' (r - ((a:ℤ)-1-b) - 1 + 2*(a-b:ℕ))
    have e2 : arc (m:ℤ) (arc m (r - ((a:ℤ)-1-b) - 1) + 2*(a-b:ℕ)) = arc m (r - ((a:ℤ)-1-b) - 1 + 2*(a-b:ℕ)) := by
      rw [← arc_congr hm' (arc m (r - ((a:ℤ)-1-b) - 1) + 2*(a-b:ℕ)) p]; congr 1; omega
    rw [e2, ← e1]; congr 3; rw [hL]; ring
  cases h
  · by_cases h0 : 0 < k
    · have e : crossV (fatHook a b m n hba.le) ((r, k), false, v) = ((r, k-1), true, !v) := by simp [crossV, h0]
      rw [e, mem_hook]
      refine ⟨by omega, ?_⟩
      unfold lab; simp only
      by_cases hk : k < b
      · rw [if_pos (by omega), if_pos hk]; congr 1; cases v <;> simp only [kap, Bool.not_true, Bool.not_false] <;> omega
      · by_cases hk2 : k = b
        · subst hk2
          rw [if_pos (by omega), if_neg (by omega), arc_self hm']
          · congr 1; cases v <;> simp only [kap, Bool.not_true, Bool.not_false] <;> omega
          · cases v <;> simp only [kap] <;> omega
          · cases v <;> simp only [kap] <;> omega
        · rw [if_neg (by omega), if_neg hk]; congr 3; cases v <;> simp only [kap, Bool.not_true, Bool.not_false] <;> omega
    · obtain rfl : k = 0 := by omega
      have e : crossV (fatHook a b m n hba.le) ((r, 0), false, v) = ((r, 0), false, !v) := by simp [crossV]
      rw [e, mem_hook]
      refine ⟨by omega, ?_⟩
      unfold lab; simp only
      rw [if_pos hb, if_pos hb, ← hc.rev]; congr 1; cases v <;> simp only [kap, Bool.not_true, Bool.not_false] <;> omega
  · by_cases h0 : (r, k+1) ∈ fatHook a b m n hba.le
    · have e : crossV (fatHook a b m n hba.le) ((r, k), true, v) = ((r, k+1), false, !v) := by simp only [crossV]; rw [if_pos h0]
      rw [e]
      refine ⟨h0, ?_⟩
      rw [mem_hook] at h0
      unfold lab; simp only
      by_cases hk : k + 1 < b
      · rw [if_pos hk, if_pos (by omega)]; congr 1; cases v <;> simp only [kap, Bool.not_true, Bool.not_false] <;> omega
      · by_cases hk2 : k + 1 = b
        · rw [if_neg (by omega), if_pos (by omega), arc_self hm']
          · congr 1; cases v <;> simp only [kap, Bool.not_true, Bool.not_false] <;> omega
          · cases v <;> simp only [kap, Bool.not_true, Bool.not_false] <;> omega
          · cases v <;> simp only [kap, Bool.not_true, Bool.not_false] <;> omega
        · rw [if_neg (by omega), if_neg (by omega)]; congr 3; cases v <;> simp only [kap, Bool.not_true, Bool.not_false] <;> omega
    · have e : crossV (fatHook a b m n hba.le) ((r, k), true, v) = ((r, k), true, !v) := by simp only [crossV]; rw [if_neg h0]
      rw [e, mem_hook]
      refine ⟨hs, ?_⟩
      rw [mem_hook] at h0
      unfold lab; simp only
      by_cases hk : k < b
      · rw [if_pos hk, if_pos hk]
        have hk1 : k + 1 = b := by omega
        have w := hc.wall r (by omega) (by omega)
        have e2 := hc.rev r
        cases v <;> simp only [kap, Bool.not_true, Bool.not_false]
        · rw [show -(r:ℤ) - k - 2 - b = -r - 1 - 2*b by omega, show (r:ℤ) - k - 1 - b = r - 2*b by omega, w, e2]
        · rw [show -(r:ℤ) - k - 2 - b = -r - 1 - 2*b by omega, show (r:ℤ) - k - 1 - b = r - 2*b by omega, w, e2]
      · rw [if_neg hk, if_neg hk]
        have w := warm r (by omega) (by omega)
        have hk1 : (k:ℤ) = a - 1 := by omega
        rw [hk1]
        cases v <;> simp only [kap, Bool.not_true, Bool.not_false]
        · exact w.symm
        · exact w

include hb hm in
lemma lab_H {Q : Type*} {c : ℤ → Q} (hc : Good m n (a-b) b c) (s : Piece) (hs : s.1 ∈ fatHook a b m n hba.le) :
    (crossH (fatHook a b m n hba.le) s).1 ∈ fatHook a b m n hba.le ∧ (crossH (fatHook a b m n hba.le) s).1.2 = s.1.2 ∧
    (crossH (fatHook a b m n hba.le) s).2.1 = (!s.2.1) ∧ lab m b c (crossH (fatHook a b m n hba.le) s) = lab m b c s := by
  obtain ⟨⟨r, k⟩, h, v⟩ := s
  have hm' : (0:ℤ) < m := by omega
  rw [mem_hook] at hs
  cases v
  · by_cases h0 : 0 < r
    · have e : crossH (fatHook a b m n hba.le) ((r, k), h, false) = ((r-1, k), !h, true) := by simp [crossH, h0]
      rw [e, mem_hook]
      refine ⟨by omega, rfl, rfl, ?_⟩
      unfold lab; simp only
      have : ∀ x : ℤ, kap (r-1:ℕ) x (!h) true = kap r x h false := by intro x; cases h <;> simp only [kap, Bool.not_true, Bool.not_false] <;> omega
      rw [this, this]
    · obtain rfl : r = 0 := by omega
      have e : crossH (fatHook a b m n hba.le) ((0, k), h, false) = ((0, k), !h, false) := by simp [crossH]
      rw [e, mem_hook]
      refine ⟨hs, rfl, rfl, ?_⟩
      unfold lab; simp only
      have : ∀ x : ℤ, kap (0:ℕ) x (!h) false = kap (0:ℕ) x h false := by intro x; cases h <;> simp only [kap, Bool.not_true, Bool.not_false] <;> omega
      rw [this, this]
  · by_cases h0 : (r+1, k) ∈ fatHook a b m n hba.le
    · have e : crossH (fatHook a b m n hba.le) ((r, k), h, true) = ((r+1, k), !h, false) := by simp only [crossH]; rw [if_pos h0]
      rw [e]
      refine ⟨h0, rfl, rfl, ?_⟩
      unfold lab; simp only
      have : ∀ x : ℤ, kap (r+1:ℕ) x (!h) false = kap r x h true := by intro x; cases h <;> simp only [kap, Bool.not_true, Bool.not_false] <;> omega
      rw [this, this]
    · have e : crossH (fatHook a b m n hba.le) ((r, k), h, true) = ((r, k), !h, true) := by simp only [crossH]; rw [if_neg h0]
      rw [e, mem_hook]
      refine ⟨hs, rfl, rfl, ?_⟩
      rw [mem_hook] at h0
      unfold lab; simp only
      by_cases hk : k < b
      · rw [if_pos hk, if_pos hk]
        have hr : (r:ℤ) + 1 = m + n := by omega
        cases h <;> simp only [kap, Bool.not_true, Bool.not_false]
        · rw [← hc.per]; congr 1; omega
        · symm; rw [← hc.per]; congr 1; omega
      · rw [if_neg hk, if_neg hk]
        have hr : (r:ℤ) + 1 = m := by omega
        cases h <;> simp only [kap, Bool.not_true, Bool.not_false]
        · rw [← arc_congr hm' _ 1]; congr 3; omega
        · symm; rw [← arc_congr hm' _ 1]; congr 3; omega

/-! ### Every piece is joined to the first column -/

/-- the piece in the first column with label `k` modulo `2(m+n)` -/
def st' (N : ℕ) (k : ℤ) : Piece := if k < N then ((k.toNat, 0), false, true) else (((2*N - 1 - k).toNat, 0), false, false)
def st (N : ℕ) (k : ℤ) : Piece := st' N (k % (2*N))

include hb in
lemma st_mem (hN : 0 < m+n) (k : ℤ) : (st (m+n) k).1 ∈ fatHook a b m n hba.le := by
  have h1 := Int.emod_nonneg k (by omega : 2*((m+n:ℕ):ℤ) ≠ 0); have h2 := Int.emod_lt_of_pos k (by omega : 0 < 2*((m+n:ℕ):ℤ))
  unfold st st'; split_ifs <;> rw [mem_hook] <;> omega

/-- orbit of the first-column piece with label `y + b` -/
def orb (hN : 0 < m+n) (y : ℤ) : Orbits (fatHook a b m n hba.le) := Quot.mk _ ⟨st (m+n) (y+b), st_mem hba hb hN _⟩

lemma orb_eq (hN : 0 < m+n) (y : ℤ) (s : Piece) (hs : s.1 ∈ fatHook a b m n hba.le) (h : s = st (m+n) (y+b)) :
    orb hba hb hN y = Quot.mk _ ⟨s, hs⟩ := by subst h; rfl

lemma orb_first (hN : 0 < m+n) (r : ℕ) (v : Bool) (hs : (r, 0) ∈ fatHook a b m n hba.le) (y : ℤ) (hy : y + b = kap r 0 false v) :
    orb hba hb hN y = Quot.mk _ ⟨((r, 0), false, v), hs⟩ := by
  apply orb_eq
  have hs' := (mem_hook hba.le r 0).mp hs
  rw [hy]; unfold st
  cases v <;> simp only [kap]
  · have : (-(r:ℤ) - 1 - 0) % (2*((m+n:ℕ):ℤ)) = 2*((m+n:ℕ):ℤ) - 1 - r := by
      rw [show -(r:ℤ) - 1 - 0 = (2*((m+n:ℕ):ℤ) - 1 - r) + (2*((m+n:ℕ):ℤ))*(-1) by ring, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [this]; unfold st'; rw [if_neg (by omega)]; congr 2; omega
  · have : ((r:ℤ) - 0) % (2*((m+n:ℕ):ℤ)) = r := by rw [sub_zero, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [this]; unfold st'; rw [if_pos (by omega)]; congr 2

lemma orb_per (hN : 0 < m+n) (y : ℤ) : orb hba hb hN (y + 2*(m+n)) = orb hba hb hN y := by
  apply orb_eq
  unfold st
  rw [show y + 2*((m:ℤ)+n) + b = (y + b) + 2*((m+n:ℕ):ℤ) by push_cast; ring, Int.add_emod_right]

lemma mkV (s : Piece) (hs : s.1 ∈ fatHook a b m n hba.le) (h' : (crossV (fatHook a b m n hba.le) s).1 ∈ fatHook a b m n hba.le) :
    (Quot.mk _ ⟨s, hs⟩ : Orbits (fatHook a b m n hba.le)) = Quot.mk _ ⟨_, h'⟩ := Quot.sound (Or.inl rfl)
lemma mkH (s : Piece) (hs : s.1 ∈ fatHook a b m n hba.le) (h' : (crossH (fatHook a b m n hba.le) s).1 ∈ fatHook a b m n hba.le) :
    (Quot.mk _ ⟨s, hs⟩ : Orbits (fatHook a b m n hba.le)) = Quot.mk _ ⟨_, h'⟩ := Quot.sound (Or.inr rfl)

/-- every piece of the lower-left rectangle is joined to the first-column piece with the same label -/
lemma left_orb (hN : 0 < m+n) : ∀ (k r : ℕ) (h v : Bool) (hk : k < b) (hs : (r, k) ∈ fatHook a b m n hba.le) (y : ℤ), y + b = kap r k h v →
    (Quot.mk _ ⟨((r, k), h, v), hs⟩ : Orbits (fatHook a b m n hba.le)) = orb hba hb hN y := by
  -- from left pieces to right pieces in the same column
  have R : ∀ k : ℕ, k < b → (∀ (r : ℕ) (v : Bool) (hs : (r, k) ∈ fatHook a b m n hba.le) (y : ℤ), y + b = kap r k false v →
      (Quot.mk _ ⟨((r, k), false, v), hs⟩ : Orbits (fatHook a b m n hba.le)) = orb hba hb hN y) →
      ∀ (r : ℕ) (v : Bool) (hs : (r, k) ∈ fatHook a b m n hba.le) (y : ℤ), y + b = kap r k true v →
      (Quot.mk _ ⟨((r, k), true, v), hs⟩ : Orbits (fatHook a b m n hba.le)) = orb hba hb hN y := by
    intro k hk IH r v hs y hy
    have hs2 := (mem_hook hba.le r k).mp hs
    cases v
    · by_cases h0 : 0 < r
      · have e : crossH (fatHook a b m n hba.le) ((r, k), true, false) = ((r-1, k), false, true) := by simp [crossH, h0]
        have h1 : (r-1, k) ∈ fatHook a b m n hba.le := by rw [mem_hook]; omega
        rw [mkH hba _ hs (by rw [e]; exact h1)]; simp only [e]
        exact IH _ _ _ _ (by rw [hy]; simp only [kap]; omega)
      · obtain rfl : r = 0 := by omega
        have e : crossH (fatHook a b m n hba.le) ((0, k), true, false) = ((0, k), false, false) := by simp [crossH]
        rw [mkH hba _ hs (by rw [e]; exact hs)]; simp only [e]
        exact IH _ _ _ _ (by rw [hy]; simp only [kap]; omega)
    · by_cases h0 : (r+1, k) ∈ fatHook a b m n hba.le
      · have e : crossH (fatHook a b m n hba.le) ((r, k), true, true) = ((r+1, k), false, false) := by simp only [crossH]; rw [if_pos h0]; rfl
        rw [mkH hba _ hs (by rw [e]; exact h0)]; simp only [e]
        exact IH _ _ _ _ (by rw [hy]; simp only [kap]; omega)
      · have e : crossH (fatHook a b m n hba.le) ((r, k), true, true) = ((r, k), false, true) := by simp only [crossH]; rw [if_neg h0]; rfl
        rw [mkH hba _ hs (by rw [e]; exact hs)]; simp only [e]
        rw [← orb_per]
        rw [mem_hook] at h0
        exact IH _ _ _ _ (by rw [show y + 2*((m:ℤ)+n) + b = (y + b) + 2*(m+n) by ring, hy]; simp only [kap]; omega)
  have Lf : ∀ k : ℕ, k < b → ∀ (r : ℕ) (v : Bool) (hs : (r, k) ∈ fatHook a b m n hba.le) (y : ℤ), y + b = kap r k false v →
      (Quot.mk _ ⟨((r, k), false, v), hs⟩ : Orbits (fatHook a b m n hba.le)) = orb hba hb hN y := by
    intro k
    induction k with
    | zero => intro _ r v hs y hy; exact (orb_first hba hb hN r v hs y (by exact_mod_cast hy)).symm
    | succ k ih =>
      intro hk r v hs y hy
      have hs2 := (mem_hook hba.le r (k+1)).mp hs
      have e : crossV (fatHook a b m n hba.le) ((r, k+1), false, v) = ((r, k), true, !v) := by simp [crossV]
      have h1 : (r, k) ∈ fatHook a b m n hba.le := by rw [mem_hook]; omega
      rw [mkV hba _ hs (by rw [e]; exact h1)]; simp only [e]
      exact R k (by omega) (ih (by omega)) _ _ _ _ (by rw [hy]; cases v <;> simp only [kap, Bool.not_true, Bool.not_false] <;> omega)
  intro k r h v hk
  cases h
  · exact Lf k hk r v
  · exact R k hk (Lf k hk) r v

include hm in
/-- every piece of the arm is joined to the first column -/
lemma arm_orb (hN : 0 < m+n) : ∀ (d r : ℕ) (h v : Bool) (hs : (r, b+d) ∈ fatHook a b m n hba.le),
    (Quot.mk _ ⟨((r, b+d), h, v), hs⟩ : Orbits (fatHook a b m n hba.le)) = orb hba hb hN (arc m (kap r d h v) - 2*b) := by
  have hm' : (0:ℤ) < m := by omega
  have R : ∀ d : ℕ, (∀ (r : ℕ) (v : Bool) (hs : (r, b+d) ∈ fatHook a b m n hba.le),
      (Quot.mk _ ⟨((r, b+d), false, v), hs⟩ : Orbits (fatHook a b m n hba.le)) = orb hba hb hN (arc m (kap r d false v) - 2*b)) →
      ∀ (r : ℕ) (v : Bool) (hs : (r, b+d) ∈ fatHook a b m n hba.le),
      (Quot.mk _ ⟨((r, b+d), true, v), hs⟩ : Orbits (fatHook a b m n hba.le)) = orb hba hb hN (arc m (kap r d true v) - 2*b) := by
    intro d IH r v hs
    have hs2 := (mem_hook hba.le r (b+d)).mp hs
    cases v
    · by_cases h0 : 0 < r
      · have e : crossH (fatHook a b m n hba.le) ((r, b+d), true, false) = ((r-1, b+d), false, true) := by simp [crossH, h0]
        have h1 : (r-1, b+d) ∈ fatHook a b m n hba.le := by rw [mem_hook]; omega
        rw [mkH hba _ hs (by rw [e]; exact h1)]; simp only [e]
        rw [IH]; congr 3; simp only [kap]; omega
      · obtain rfl : r = 0 := by omega
        have e : crossH (fatHook a b m n hba.le) ((0, b+d), true, false) = ((0, b+d), false, false) := by simp [crossH]
        rw [mkH hba _ hs (by rw [e]; exact hs)]; simp only [e]
        rw [IH]; congr 3; simp only [kap]; omega
    · by_cases h0 : (r+1, b+d) ∈ fatHook a b m n hba.le
      · have e : crossH (fatHook a b m n hba.le) ((r, b+d), true, true) = ((r+1, b+d), false, false) := by simp only [crossH]; rw [if_pos h0]; rfl
        rw [mkH hba _ hs (by rw [e]; exact h0)]; simp only [e]
        rw [IH]; congr 3; simp only [kap]; omega
      · have e : crossH (fatHook a b m n hba.le) ((r, b+d), true, true) = ((r, b+d), false, true) := by simp only [crossH]; rw [if_neg h0]; rfl
        rw [mkH hba _ hs (by rw [e]; exact hs)]; simp only [e]
        rw [mem_hook] at h0
        rw [IH, ← arc_congr hm' (kap r d true true) 1]; congr 3; simp only [kap]; omega
  have Lf : ∀ (d r : ℕ) (v : Bool) (hs : (r, b+d) ∈ fatHook a b m n hba.le),
      (Quot.mk _ ⟨((r, b+d), false, v), hs⟩ : Orbits (fatHook a b m n hba.le)) = orb hba hb hN (arc m (kap r d false v) - 2*b) := by
    intro d
    induction d with
    | zero =>
      intro r v hs
      have hs2 := (mem_hook hba.le r (b+0)).mp hs
      have e : crossV (fatHook a b m n hba.le) ((r, b+0), false, v) = ((r, b-1), true, !v) := by simp [crossV, hb]
      have h1 : (r, b-1) ∈ fatHook a b m n hba.le := by rw [mem_hook]; omega
      rw [mkV hba _ hs (by rw [e]; exact h1)]; simp only [e]
      refine left_orb hba hb hN _ _ _ _ (by omega) _ _ ?_
      rw [arc_self hm']
      · cases v <;> simp only [kap, Bool.not_true, Bool.not_false] <;> omega
      · cases v <;> simp only [kap] <;> omega
      · cases v <;> simp only [kap] <;> omega
    | succ d ih =>
      intro r v hs
      have hs2 := (mem_hook hba.le r (b+(d+1))).mp hs
      have e : crossV (fatHook a b m n hba.le) ((r, b+(d+1)), false, v) = ((r, b+d), true, !v) := by simp [crossV, ← add_assoc]
      have h1 : (r, b+d) ∈ fatHook a b m n hba.le := by rw [mem_hook]; omega
      rw [mkV hba _ hs (by rw [e]; exact h1)]; simp only [e]
      rw [R d ih]; congr 3; cases v <;> simp only [kap, Bool.not_true, Bool.not_false] <;> omega
  intro d r h v
  cases h
  · exact Lf d r v
  · exact R d (Lf d) r v

include hm in
lemma orb_good (hN : 0 < m+n) : Good m n (a-b) b (orb hba hb hN) := by
  have hm' : (0:ℤ) < m := by omega
  have hrev : ∀ y, orb hba hb hN (-y-1-2*b) = orb hba hb hN y := by
    -- reflection at the first column
    have key : ∀ (r : ℕ) (hr : r < m + n), orb hba hb hN (-r-1-b) = orb hba hb hN (r-b) := by
      intro r hr
      have hs : (r, 0) ∈ fatHook a b m n hba.le := by rw [mem_hook]; omega
      rw [orb_first hba hb hN r false hs _ (by simp only [kap]; omega), orb_first hba hb hN r true hs _ (by simp only [kap]; omega)]
      have e : crossV (fatHook a b m n hba.le) ((r, 0), false, false) = ((r, 0), false, true) := by simp [crossV]
      rw [mkV hba _ hs (by rw [e]; exact hs)]; simp only [e]; rfl
    have per : ∀ y p : ℤ, orb hba hb hN (y + 2*((m+n)*p)) = orb hba hb hN y := by
      intro y p
      induction p using Int.induction_on with
      | zero => simp
      | succ i ih => have := orb_per hba hb hN (y + 2*((m+n)*i)); rw [← ih, ← this]; congr 1; ring
      | pred i ih => have := orb_per hba hb hN (y + 2*((m+n)*(-i-1))); rw [← this, ← ih]; congr 1; ring
    intro y
    have h1 := Int.emod_nonneg (y+b) (by omega : 2*((m:ℤ)+n) ≠ 0); have h2 := Int.emod_lt_of_pos (y+b) (by omega : 0 < 2*((m:ℤ)+n))
    have h3 := Int.mul_ediv_add_emod (y+b) (2*((m:ℤ)+n))
    generalize (y+b) % (2*((m:ℤ)+n)) = z at *
    generalize (y+b) / (2*((m:ℤ)+n)) = p at *
    have e1 : y = (z - b) + 2*((m+n)*p) := by linarith
    have e2 : -y-1-2*b = (-z-1-b) + 2*((m+n)*(-p)) := by rw [e1]; ring
    rw [e2, per]; conv_rhs => rw [e1, per]
    rcases lt_or_ge z (m+n) with h | h
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, z = r := ⟨z.toNat, by omega⟩
      exact key r (by omega)
    · have := key (2*(m+n) - 1 - z).toNat (by omega)
      rw [show ((2*((m:ℤ)+n) - 1 - z).toNat : ℤ) = 2*(m+n) - 1 - z by omega] at this
      rw [← orb_per hba hb hN (-z-1-b), show -z-1-(b:ℤ) + 2*(m+n) = 2*(m+n) - 1 - z - b by ring, ← this, ← orb_per]; congr 1; ring
  refine ⟨orb_per hba hb hN, hrev, fun y h1 h2 => ?_, ?_⟩
  · -- the wall `x = b` below the arm
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, y = r := ⟨y.toNat, by omega⟩
    have hs : (r, b-1) ∈ fatHook a b m n hba.le := by rw [mem_hook]; omega
    have e : crossV (fatHook a b m n hba.le) ((r, b-1), true, false) = ((r, b-1), true, true) := by
      simp only [crossV]; rw [if_neg (by rw [mem_hook]; omega)]; rfl
    rw [← hrev r, ← left_orb hba hb hN (b-1) r true false (by omega) hs _ (by simp only [kap]; omega),
      ← left_orb hba hb hN (b-1) r true true (by omega) hs _ (by simp only [kap]; omega), mkV hba _ hs (by rw [e]; exact hs)]
    simp only [e]; rfl
  · -- the wall `x = a`
    have key : ∀ r : ℕ, r < m → orb hba hb hN (arc m (r - (a-b)) - 2*b) = orb hba hb hN (arc m (-r - (a-b) - 1) - 2*b) := by
      intro r hr
      have hs : (r, b+(a-b-1)) ∈ fatHook a b m n hba.le := by rw [mem_hook]; omega
      have e : crossV (fatHook a b m n hba.le) ((r, b+(a-b-1)), true, false) = ((r, b+(a-b-1)), true, true) := by
        simp only [crossV]; rw [if_neg (by rw [mem_hook]; omega)]; rfl
      have e1 := arm_orb hba hb hm hN (a-b-1) r true false hs; have e2 := arm_orb hba hb hm hN (a-b-1) r true true hs
      rw [show kap r (a-b-1:ℕ) true false = r - (a-b) by simp only [kap]; omega] at e1
      rw [show kap r (a-b-1:ℕ) true true = -r - (a-b) - 1 by simp only [kap]; omega] at e2
      rw [← e1, ← e2, mkV hba _ hs (by rw [e]; exact hs)]; simp only [e]; rfl
    have key2 : ∀ x : ℤ, -m ≤ x → x < m → orb hba hb hN (arc m (x - (a-b)) - 2*b) = orb hba hb hN (arc m (-x - (a-b) - 1) - 2*b) := by
      intro x h1 h2
      rcases lt_or_ge x 0 with h | h
      · have := key (-x-1).toNat (by omega)
        rw [show ((-x-1).toNat : ℤ) = -x-1 by omega] at this
        rw [show -x - ((a:ℤ)-b) - 1 = -x-1-(a-b) by ring, this]; congr 3; ring
      · have := key x.toNat (by omega)
        rwa [show (x.toNat : ℤ) = x by omega] at this
    intro y h1 h2
    obtain ⟨a1, a2, p, a3⟩ := arc_spec hm' (y + (a-b))
    have := key2 _ a1 a2
    have e1 : arc (m:ℤ) (arc m (y + (a-b)) - (a-b)) = y := by rw [← arc_congr hm' _ p]; rw [show arc (m:ℤ) (y + (a-b)) - (a-b) + 2*(m*p) = y by linarith]; exact arc_self hm' h1 h2
    have e2 : arc (m:ℤ) (-arc m (y + (a-b)) - (a-b) - 1) = -arc m (y + 2*(a-b:ℕ)) - 1 := by
      rw [← arc_neg hm', ← arc_congr hm' (-arc m (y + (a-b)) - (a-b) - 1) (-p)]; congr 1
      rw [show ((a-b:ℕ):ℤ) = a - b by omega]; linarith
    rw [e1, e2] at this
    rw [this, ← hrev]; congr 1; ring

include hb hm in
/-- **Theorem 1.** `σ(aᵐ, bⁿ)` is the number of cycles of `T(k) = h((k+b) mod (m+n))`. -/
theorem sigma_eq : sigma (fatHook a b m n hba.le) = cycles (T m n (a-b) b) := by
  have hN : 0 < m + n := by omega
  have g1 := cl_good (n := n) (L := a-b) (b := b) hm hN
  have g2 := orb_good hba hb hm hN
  let φ : Orbits (fatHook a b m n hba.le) → Quotient (Equiv.Perm.SameCycle.setoid (T m n (a-b) b)) :=
    Quot.lift (fun s => lab m b (cl hN) s.1) (by
      rintro ⟨s, hs⟩ ⟨t, ht⟩ (h | h) <;> simp only at h <;> subst h
      · exact (lab_V hba hb hm g1 s hs).2.symm
      · exact (lab_H hba hb hm g1 s hs).2.2.2.symm)
  let ψ : Quotient (Equiv.Perm.SameCycle.setoid (T m n (a-b) b)) → Orbits (fatHook a b m n hba.le) :=
    Quotient.lift (fun t => orb hba hb hN (2*(t - m/2 : ℤ))) (fun x y h => same_of_inv (fun t : Fin (m+n) => orb hba hb hN (2*(t - m/2 : ℤ))) (good_factor hm g2) h)
  have h1 : ∀ y, ψ (cl hN y) = orb hba hb hN y := by
    have ev : ∀ y : ℤ, y % 2 = 0 → ψ (cl hN y) = orb hba hb hN y := by
      intro y hy
      rw [cl_even hN hy]
      have h3 := Int.mul_ediv_add_emod (y/2 + m/2) ((m+n:ℕ):ℤ)
      have h4 := Int.emod_nonneg (y/2 + m/2 : ℤ) (by omega : ((m+n:ℕ):ℤ) ≠ 0)
      show orb hba hb hN (2*(((((y/2 + m/2) % ((m+n:ℕ):ℤ)).toNat : ℕ) : ℤ) - m/2)) = _
      rw [Int.toNat_of_nonneg h4, ← g2.per' _ ((y/2 + m/2) / ((m+n:ℕ):ℤ))]; congr 1
      push_cast at h3 ⊢
      generalize ((m:ℤ)+n) * ((y/2 + m/2) / (m+n)) = w at *
      generalize (y/2 + m/2) % ((m:ℤ)+n) = z at *
      omega
    intro y
    by_cases hy : y % 2 = 0
    · exact ev y hy
    · rw [← g1.rev, ev _ (by omega), g2.rev]
  have h2 : ∀ x, ψ (φ x) = x := by
    rintro ⟨⟨⟨⟨r, k⟩, h, v⟩, hs⟩⟩
    show ψ (lab m b (cl hN) ((r, k), h, v)) = _
    unfold lab; simp only
    split_ifs with hk
    · rw [h1]; exact (left_orb hba hb hN k r h v hk hs _ (by ring)).symm
    · obtain ⟨d, rfl⟩ : ∃ d, k = b + d := ⟨k - b, by omega⟩
      rw [h1, show ((b+d:ℕ):ℤ) - b = d by push_cast; ring]; exact (arm_orb hba hb hm hN d r h v hs).symm
  have h3 : ∀ y, φ (orb hba hb hN y) = cl hN y := by
    intro y
    show lab m b (cl hN) (st (m+n) (y+b)) = _
    have a1 := Int.emod_nonneg (y+b) (by omega : 2*((m+n:ℕ):ℤ) ≠ 0); have a2 := Int.emod_lt_of_pos (y+b) (by omega : 0 < 2*((m+n:ℕ):ℤ))
    have a3 := Int.mul_ediv_add_emod (y+b) (2*((m+n:ℕ):ℤ))
    unfold st
    rw [← g1.per' y (-((y+b) / (2*((m+n:ℕ):ℤ))))]
    push_cast at a1 a2 a3 ⊢
    generalize (y+b) % (2*((m:ℤ)+n)) = z at *
    generalize (y+b) / (2*((m:ℤ)+n)) = p at *
    have e : y + 2*(((m:ℤ)+n) * -p) = z - b := by linarith
    rw [e]; unfold st'
    split_ifs with hz
    · unfold lab; simp only; rw [if_pos hb]; congr 1; simp only [kap]; omega
    · unfold lab; simp only; rw [if_pos hb, ← g1.per]; congr 1; simp only [kap]; push_cast; omega
  have h4 : ∀ x, φ (ψ x) = x := by
    rintro ⟨t⟩
    show φ (orb hba hb hN (2*(t - m/2 : ℤ))) = _
    rw [h3, cl_even hN (by omega), show (2*((t:ℕ) - (m:ℤ)/2 : ℤ))/2 + m/2 = (t:ℕ) by omega, c0_nat]; rfl
  exact Nat.card_congr ⟨φ, ψ, h2, h4⟩

end Geo

/-! ### Closed forms -/

/-- cycles of a rotation by `L` of the block `{0,…,M-1}` inside `{0,…,N-1}` -/
lemma cycles_block {N M L : ℕ} (hM : 0 < M) (hMN : M ≤ N) (f : Equiv.Perm (Fin N)) (hf : ∀ k, (f k : ℕ) = if (k:ℕ) < M then (k + L) % M else k) :
    cycles f = Nat.gcd L M + (N - M) := by
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd L M := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_right _ hM
  have gM : g ∣ M := hg ▸ Nat.gcd_dvd_right _ _
  have gL : g ∣ L := hg ▸ Nat.gcd_dvd_left _ _
  have gle : g ≤ M := Nat.le_of_dvd hM gM
  rw [← hg]
  let G : Fin N → Fin (g + (N - M)) := fun k => if h : (k:ℕ) < M then ⟨k % g, by have := Nat.mod_lt k g0; omega⟩ else ⟨g + (k - M), by have := k.2; omega⟩
  have G1 : ∀ k, (G k : ℕ) = if (k:ℕ) < M then k % g else g + (k - M) := fun k => by simp only [G]; split_ifs <;> rfl
  have hG : ∀ k, G (f k) = G k := by
    intro k
    apply Fin.ext
    rw [G1, G1, hf]
    by_cases h : (k:ℕ) < M
    · have := Nat.mod_lt (k + L) hM
      rw [if_pos h, if_pos this, if_pos h, Nat.mod_mod_of_dvd _ gM, Nat.add_mod, Nat.mod_eq_zero_of_dvd gL, add_zero, Nat.mod_mod]
    · simp only [if_neg h]
  have hp : ∀ (i : ℕ) (k : Fin N), (k:ℕ) < M → (((f^i) k : Fin N) : ℕ) = (k + i * L) % M := by
    intro i k hk
    induction i with
    | zero => simp [Nat.mod_eq_of_lt hk]
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hf, ih, if_pos (Nat.mod_lt _ hM), Nat.mod_add_mod]; congr 1; ring
  have hsame : ∀ x y, G x = G y → f.SameCycle x y := by
    intro x y h
    have h := congrArg Fin.val h
    rw [G1, G1] at h
    by_cases hx : (x:ℕ) < M <;> by_cases hy : (y:ℕ) < M
    · rw [if_pos hx, if_pos hy] at h
      -- Bezout
      have hz : (M:ℤ) ≠ 0 := by omega
      obtain ⟨t, ht⟩ : (g:ℤ) ∣ (y:ℤ) - x := (Nat.modEq_iff_dvd).mp h
      have bz := Nat.gcd_eq_gcd_ab L M
      rw [← hg] at bz
      have h1 := Int.emod_nonneg (Nat.gcdA L M * t) hz
      have h2 := Int.mul_ediv_add_emod (Nat.gcdA L M * t) M
      refine ⟨((Nat.gcdA L M * t) % M).toNat, ?_⟩
      rw [zpow_natCast]
      apply Fin.ext
      rw [hp _ _ hx]
      have : (((x + ((Nat.gcdA L M * t) % M).toNat * L) % M : ℕ) : ℤ) = y := by
        push_cast; rw [Int.toNat_of_nonneg h1]
        have e : (x:ℤ) + Nat.gcdA L M * t % M * L = y + M * (- Nat.gcdB L M * t - (Nat.gcdA L M * t / M) * L) := by
          linear_combination (-1) * ht + (-t) * bz + L * h2
        rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      exact_mod_cast this
    · rw [if_pos hx, if_neg hy] at h; have := Nat.mod_lt x g0; omega
    · rw [if_neg hx, if_pos hy] at h; have := Nat.mod_lt y g0; omega
    · rw [if_neg hx, if_neg hy] at h
      rw [show x = y from Fin.ext (by omega)]
  unfold cycles
  rw [Nat.card_congr (Equiv.ofBijective (Quotient.lift G fun x y h => same_of_inv G hG h) ⟨?_, ?_⟩), Nat.card_fin]
  · rintro ⟨x⟩ ⟨y⟩ h; exact Quotient.sound (hsame x y h)
  · intro z
    by_cases hz : (z:ℕ) < g
    · exact ⟨Quotient.mk _ ⟨z, by omega⟩, Fin.ext ((G1 _).trans (by rw [if_pos (by simp only; omega)]; exact Nat.mod_eq_of_lt hz))⟩
    · have := z.2
      exact ⟨Quotient.mk _ ⟨M + (z - g), by omega⟩, Fin.ext ((G1 _).trans (by rw [if_neg (by simp only; omega)]; simp only; omega))⟩

/-- **Corollary 2.** The count depends only on `m`, `n`, `b mod (m+n)` and `(a-b) mod m`. -/
theorem sigma_periodic {a b a' b' m n : ℕ} (hba : b < a) (hb : 0 < b) (hba' : b' < a') (hb' : 0 < b') (hm : 0 < m)
    (h1 : b % (m+n) = b' % (m+n)) (h2 : (a-b) % m = (a'-b') % m) : sigma (fatHook a b m n hba.le) = sigma (fatHook a' b' m n hba'.le) := by
  rw [sigma_eq hba hb hm, sigma_eq hba' hb' hm]
  congr 1
  refine Equiv.ext fun k => Fin.ext ?_
  have e1 : ((k:ℕ) + b) % (m+n) = (k + b') % (m+n) := by rw [Nat.add_mod, h1, ← Nat.add_mod]
  rw [T_val, T_val, e1, Nat.add_mod _ (a-b), h2, ← Nat.add_mod]

/-- **Corollary 3.1.** -/
theorem sigma_1 {a b m n : ℕ} (hba : b < a) (hb : 0 < b) (hm : 0 < m) (h : m ∣ a - b) : sigma (fatHook a b m n hba.le) = Nat.gcd b (m+n) := by
  rw [sigma_eq hba hb hm, cycles_block (M := m+n) (L := b) (by omega) le_rfl _ (fun k => ?_), Nat.sub_self, add_zero]
  rw [T_val, if_pos k.2]
  split_ifs with h1
  · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt h1]
  · rfl

/-- **Corollary 3.2.** -/
theorem sigma_2 {a b m n : ℕ} (hba : b < a) (hb : 0 < b) (hm : 0 < m) (h : m + n ∣ b) : sigma (fatHook a b m n hba.le) = Nat.gcd (a-b) m + n := by
  rw [sigma_eq hba hb hm, cycles_block (M := m) (L := a-b) hm (by omega) _ (fun k => ?_), Nat.add_sub_cancel_left]
  rw [T_val, Nat.add_mod, Nat.mod_eq_zero_of_dvd h, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt k.2]

/-- the number of orbits does not change under transposition -/
theorem sigma_transpose (μ : YoungDiagram) : sigma μ.transpose = sigma μ := by
  let sw : Piece → Piece := fun s => ((s.1.2, s.1.1), s.2.2, s.2.1)
  have key : ∀ (μ : YoungDiagram) (s : Piece), sw (crossV μ s) = crossH μ.transpose (sw s) ∧ sw (crossH μ s) = crossV μ.transpose (sw s) := by
    rintro μ ⟨⟨r, c⟩, h, v⟩
    constructor
    · cases h
      · by_cases h0 : 0 < c <;> simp [sw, crossV, crossH, h0]
      · by_cases h0 : (r, c+1) ∈ μ <;> simp [sw, crossV, crossH, h0, YoungDiagram.mem_transpose]
    · cases v
      · by_cases h0 : 0 < r <;> simp [sw, crossV, crossH, h0]
      · by_cases h0 : (r+1, c) ∈ μ <;> simp [sw, crossV, crossH, h0, YoungDiagram.mem_transpose]
  have mem : ∀ (μ : YoungDiagram) (s : Piece), s.1 ∈ μ → (sw s).1 ∈ μ.transpose := fun μ s h => by
    rw [YoungDiagram.mem_transpose]; exact h
  let F : ∀ μ : YoungDiagram, Orbits μ → Orbits μ.transpose := fun μ => Quot.map (fun s => ⟨sw s.1, mem μ s.1 s.2⟩) (by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ (h | h) <;> simp only at h ⊢ <;> subst h
    · exact Or.inr (key μ s).1
    · exact Or.inl (key μ s).2)
  let F' : Orbits μ.transpose → Orbits μ := Quot.map (fun s => ⟨sw s.1, by have := mem _ s.1 s.2; rwa [YoungDiagram.transpose_transpose] at this⟩) (by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ (h | h) <;> simp only at h ⊢ <;> subst h
    · right; have := (key μ.transpose s).1; rwa [YoungDiagram.transpose_transpose] at this
    · left; have := (key μ.transpose s).2; rwa [YoungDiagram.transpose_transpose] at this)
  exact Nat.card_congr ⟨F', F μ, by rintro ⟨s⟩; rfl, by rintro ⟨s⟩; rfl⟩

lemma hook_transpose {a b m n : ℕ} (hba : b < a) : (fatHook a b m n hba.le).transpose = fatHook (m+n) m b (a-b) (Nat.le_add_right _ _) := by
  ext ⟨r, c⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose, mem_hook, Prod.swap_prod_mk, mem_hook]
  omega

/-- **Corollary 3.3.** -/
theorem sigma_3 {a b m n : ℕ} (hba : b < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) (h : b ∣ n) : sigma (fatHook a b m n hba.le) = Nat.gcd a m := by
  rw [← sigma_transpose, hook_transpose hba, sigma_1 (by omega) hm hb (by rwa [Nat.add_sub_cancel_left]), Nat.gcd_comm]; congr 1; omega

/-- **Corollary 3.4.** -/
theorem sigma_4 {a b m n : ℕ} (hba : b < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) (h : a ∣ m) : sigma (fatHook a b m n hba.le) = Nat.gcd n b + (a - b) := by
  rw [← sigma_transpose, hook_transpose hba, sigma_2 (by omega) hm hb (by rwa [show b + (a-b) = a by omega]), Nat.add_sub_cancel_left]

end Hook
#print axioms Hook.sigma_eq
#print axioms Hook.sigma_periodic
#print axioms Hook.sigma_1
#print axioms Hook.sigma_2
#print axioms Hook.sigma_3
#print axioms Hook.sigma_4
