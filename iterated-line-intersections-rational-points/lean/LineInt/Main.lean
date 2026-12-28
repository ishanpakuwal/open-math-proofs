import Mathlib

/-!
# Iterated line intersections of a finite set of rational points

Hillar and Rhea, "A result about the density of iterated line intersections in the plane"
(arXiv math/0507472), Conjecture 1.5.
-/

namespace LI

section defs
variable {K : Type*} [Field K]

/-- The line through `a` and `b` (used for `a ≠ b`). -/
def line (a b : K × K) : Set (K × K) := {x | ∃ t : K, x = a + t • (b - a)}

/-- `T S`: the points lying on two distinct lines, each through two distinct points of `S`. -/
def T (S : Set (K × K)) : Set (K × K) :=
  {x | ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, a ≠ b ∧ c ≠ d ∧ line a b ≠ line c d ∧
    x ∈ line a b ∧ x ∈ line c d}

/-- `S` has infinite order: `Tⁿ S = Tⁿ⁻¹ S` for no positive `n`. -/
def InfiniteOrder (S : Set (K × K)) : Prop := ∀ n : ℕ, T^[n + 1] S ≠ T^[n] S

/-- Cross product of the directions `ab` and `cd`. -/
def cr (a b c d : K × K) : K := (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)
/-- `a`, `b`, `x` are collinear iff this vanishes. -/
def dt (a b x : K × K) : K := (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)

lemma ne_iff {a b : K × K} : a ≠ b ↔ b.1 - a.1 ≠ 0 ∨ b.2 - a.2 ≠ 0 := by
  rw [Ne, Prod.ext_iff, not_and_or, sub_ne_zero, sub_ne_zero, ne_comm, ne_comm (a := b.2)]

lemma mem_line {a b : K × K} (h : a ≠ b) (x : K × K) : x ∈ line a b ↔ dt a b x = 0 := by
  constructor
  · rintro ⟨t, rfl⟩; simp [dt]; ring
  · intro h0
    unfold dt at h0
    rcases ne_iff.1 h with h1 | h1
    · refine ⟨(x.1 - a.1) / (b.1 - a.1), Prod.ext ?_ ?_⟩
      · simp; field_simp; ring
      · simp; field_simp; linear_combination h0
    · refine ⟨(x.2 - a.2) / (b.2 - a.2), Prod.ext ?_ ?_⟩
      · simp; field_simp; linear_combination -h0
      · simp; field_simp; ring

lemma mem_T {S : Set (K × K)} {x : K × K} : x ∈ T S ↔ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
    cr a b c d ≠ 0 ∧ dt a b x = 0 ∧ dt c d x = 0 := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, h1, h2⟩
    rw [mem_line hab] at h1; rw [mem_line hcd] at h2
    refine ⟨a, ha, b, hb, c, hc, d, hd, fun h0 => hne ?_, h1, h2⟩
    ext y
    rw [mem_line hab, mem_line hcd]
    unfold cr at h0; unfold dt at *
    constructor
    · intro hy
      rcases ne_iff.1 hab with h | h <;> apply (mul_eq_zero.1 _).resolve_left h
      · linear_combination (d.1 - c.1) * hy - (d.1 - c.1) * h1 - (y.1 - x.1) * h0
          + (b.1 - a.1) * h2
      · linear_combination (d.2 - c.2) * hy - (d.2 - c.2) * h1 - (y.2 - x.2) * h0
          + (b.2 - a.2) * h2
    · intro hy
      rcases ne_iff.1 hcd with h | h <;> apply (mul_eq_zero.1 _).resolve_left h
      · linear_combination (b.1 - a.1) * hy - (b.1 - a.1) * h2 + (y.1 - x.1) * h0
          + (d.1 - c.1) * h1
      · linear_combination (b.2 - a.2) * hy - (b.2 - a.2) * h2 + (y.2 - x.2) * h0
          + (d.2 - c.2) * h1
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, h0, h1, h2⟩
    have hab : a ≠ b := by rintro rfl; simp [cr] at h0
    have hcd : c ≠ d := by rintro rfl; simp [cr] at h0
    refine ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, fun he => h0 ?_, (mem_line hab x).2 h1,
      (mem_line hcd x).2 h2⟩
    have e1 : c ∈ line a b := he ▸ (mem_line hcd c).2 (by simp [dt])
    have e2 : d ∈ line a b := he ▸ (mem_line hcd d).2 (by simp [dt]; ring)
    rw [mem_line hab] at e1 e2
    unfold dt at e1 e2; unfold cr
    linear_combination e2 - e1

lemma T_mono {S S' : Set (K × K)} (h : S ⊆ S') : T S ⊆ T S' := by
  intro x hx
  obtain ⟨a, ha, b, hb, c, hc, d, hd, r⟩ := hx
  exact ⟨a, h ha, b, h hb, c, h hc, d, h hd, r⟩

/-- Closed under intersecting non-parallel spanned lines. -/
def Cl (C : Set (K × K)) : Prop := ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ∀ d ∈ C, ∀ x,
  cr a b c d ≠ 0 → dt a b x = 0 → dt c d x = 0 → x ∈ C

/-- Affine coordinates with origin `o` and axes `u`, `v`. -/
def aff (o u v p : K × K) : K × K :=
  (o.1 + p.1 * u.1 + p.2 * v.1, o.2 + p.1 * u.2 + p.2 * v.2)

lemma Cl.pre {C : Set (K × K)} (hC : Cl C) (o u v : K × K) (h : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    Cl (aff o u v ⁻¹' C) := by
  intro a ha b hb c hc d hd x h0 h1 h2
  refine hC _ ha _ hb _ hc _ hd _ ?_ ?_ ?_
  · have : cr (aff o u v a) (aff o u v b) (aff o u v c) (aff o u v d)
        = (u.1 * v.2 - u.2 * v.1) * cr a b c d := by simp only [cr, aff]; ring
    rw [this]; exact mul_ne_zero h h0
  · have : dt (aff o u v a) (aff o u v b) (aff o u v x)
        = (u.1 * v.2 - u.2 * v.1) * dt a b x := by simp only [dt, aff]; ring
    rw [this, h1, mul_zero]
  · have : dt (aff o u v c) (aff o u v d) (aff o u v x)
        = (u.1 * v.2 - u.2 * v.1) * dt c d x := by simp only [dt, aff]; ring
    rw [this, h2, mul_zero]

lemma aff_surj (o u v : K × K) (h : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    Function.Surjective (aff o u v) := by
  intro q
  refine ⟨(((q.1 - o.1) * v.2 - (q.2 - o.2) * v.1) / (u.1 * v.2 - u.2 * v.1),
    (u.1 * (q.2 - o.2) - u.2 * (q.1 - o.1)) / (u.1 * v.2 - u.2 * v.1)), Prod.ext ?_ ?_⟩
  · simp only [aff]
    generalize hD : u.1 * v.2 - u.2 * v.1 = D at h
    field_simp; rw [← hD]; ring
  · simp only [aff]
    generalize hD : u.1 * v.2 - u.2 * v.1 = D at h
    field_simp; rw [← hD]; ring

lemma univ_of_pre {C : Set (K × K)} (o u v : K × K) (h : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (hu : aff o u v ⁻¹' C = Set.univ) : C = Set.univ := by
  rw [Set.eq_univ_iff_forall] at hu ⊢
  intro q
  obtain ⟨p, rfl⟩ := aff_surj o u v h q
  exact hu p

end defs

/-! ### Trapezoids generate everything -/

section trap
variable {C : Set (ℚ × ℚ)} (hC : Cl C)
include hC

/-- Projecting from the intersection of two legs. -/
lemma proj {a b x1 x2 u1 u2 x : ℚ} (hab : a ≠ b) (h1 : (x1, a) ∈ C) (h2 : (x2, a) ∈ C)
    (k1 : (u1, b) ∈ C) (k2 : (u2, b) ∈ C) (hx : x1 ≠ x2) (hu : u1 ≠ u2)
    (hs : u2 - u1 ≠ x2 - x1) (h : (x, a) ∈ C) :
    (u1 + (u2 - u1) / (x2 - x1) * (x - x1), b) ∈ C := by
  have e1 : x2 - x1 - (u2 - u1) ≠ 0 := sub_ne_zero.2 hs.symm
  have e2 : x2 - x1 ≠ 0 := sub_ne_zero.2 hx.symm
  have e3 : u2 - u1 ≠ 0 := sub_ne_zero.2 hu.symm
  have e4 : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hV : (x1 + (u1 - x1) * ((x2 - x1) / (x2 - x1 - (u2 - u1))),
      a + (b - a) * ((x2 - x1) / (x2 - x1 - (u2 - u1)))) ∈ C := by
    refine hC _ h1 _ k1 _ h2 _ k2 _ ?_ ?_ ?_
    · have : cr (x1, a) (u1, b) (x2, a) (u2, b) = (b - a) * (x2 - x1 - (u2 - u1)) := by
        simp only [cr]; ring
      rw [this]; exact mul_ne_zero e4 e1
    · simp only [dt]; ring
    · simp only [dt]; field_simp; ring
  refine hC _ h _ hV _ k1 _ k2 _ ?_ ?_ ?_
  · have : cr (x, a) (x1 + (u1 - x1) * ((x2 - x1) / (x2 - x1 - (u2 - u1))),
      a + (b - a) * ((x2 - x1) / (x2 - x1 - (u2 - u1)))) (u1, b) (u2, b)
        = - ((b - a) * ((x2 - x1) / (x2 - x1 - (u2 - u1))) * (u2 - u1)) := by
      simp only [cr]; ring
    rw [this]; exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero e4 (div_ne_zero e2 e1)) e3)
  · simp only [dt]; field_simp; ring
  · simp only [dt]; ring

lemma mid {a b x1 x2 u1 u2 : ℚ} (hab : a ≠ b) (h1 : (x1, a) ∈ C) (h2 : (x2, a) ∈ C)
    (k1 : (u1, b) ∈ C) (k2 : (u2, b) ∈ C) (hx : x1 ≠ x2) (hu : u1 ≠ u2)
    (hs : u2 - u1 ≠ x2 - x1) (hs' : u2 - u1 ≠ -(x2 - x1)) : ((x1 + x2) / 2, a) ∈ C := by
  have e1 : x2 - x1 - (u2 - u1) ≠ 0 := sub_ne_zero.2 hs.symm
  have e1' : x2 - x1 + (u2 - u1) ≠ 0 := fun h => hs' (by linarith)
  have e2 : x2 - x1 ≠ 0 := sub_ne_zero.2 hx.symm
  have e3 : u2 - u1 ≠ 0 := sub_ne_zero.2 hu.symm
  have e4 : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hV : (x1 + (u1 - x1) * ((x2 - x1) / (x2 - x1 - (u2 - u1))),
      a + (b - a) * ((x2 - x1) / (x2 - x1 - (u2 - u1)))) ∈ C := by
    refine hC _ h1 _ k1 _ h2 _ k2 _ ?_ ?_ ?_
    · have : cr (x1, a) (u1, b) (x2, a) (u2, b) = (b - a) * (x2 - x1 - (u2 - u1)) := by
        simp only [cr]; ring
      rw [this]; exact mul_ne_zero e4 e1
    · simp only [dt]; ring
    · simp only [dt]; field_simp; ring
  have hW : (x1 + (u2 - x1) * ((x2 - x1) / (x2 - x1 + (u2 - u1))),
      a + (b - a) * ((x2 - x1) / (x2 - x1 + (u2 - u1)))) ∈ C := by
    refine hC _ h1 _ k2 _ h2 _ k1 _ ?_ ?_ ?_
    · have : cr (x1, a) (u2, b) (x2, a) (u1, b) = (b - a) * (x2 - x1 + (u2 - u1)) := by
        simp only [cr]; ring
      rw [this]; exact mul_ne_zero e4 e1'
    · simp only [dt]; ring
    · simp only [dt]; field_simp; ring
  refine hC _ hV _ hW _ h1 _ h2 _ ?_ ?_ ?_
  · have : cr (x1 + (u1 - x1) * ((x2 - x1) / (x2 - x1 - (u2 - u1))),
      a + (b - a) * ((x2 - x1) / (x2 - x1 - (u2 - u1))))
      (x1 + (u2 - x1) * ((x2 - x1) / (x2 - x1 + (u2 - u1))),
      a + (b - a) * ((x2 - x1) / (x2 - x1 + (u2 - u1)))) (x1, a) (x2, a)
        = 2 * (b - a) * (x2 - x1) ^ 2 * (u2 - u1) /
          ((x2 - x1 - (u2 - u1)) * (x2 - x1 + (u2 - u1))) := by
      simp only [cr]; field_simp; ring
    rw [this]; positivity
  · simp only [dt]; field_simp; ring
  · simp only [dt]; ring

lemma refl {a b w h : ℚ} (hab : a ≠ b) (hh : h ≠ 0) (k0 : (w, b) ∈ C) (k1 : (w + h, b) ∈ C)
    (k2 : (w + 2 * h, b) ∈ C) {x1 x2 x : ℚ} (h1 : (x1, a) ∈ C) (h2 : (x2, a) ∈ C)
    (hx : x1 ≠ x2) (h3 : (x, a) ∈ C) : (x1 + x2 - x, a) ∈ C := by
  have key : ∀ u1 u2 : ℚ, (u1, b) ∈ C → (u2, b) ∈ C → u1 ≠ u2 → u2 - u1 ≠ x2 - x1 →
      u2 - u1 ≠ -(x2 - x1) → (x1 + x2 - x, a) ∈ C := by
    intro u1 u2 l1 l2 hu hs hs'
    have p1 := proj hC hab h1 h2 l1 l2 hx hu hs h3
    have p2 := proj hC hab.symm l1 l2 h2 h1 hu hx.symm (by intro h; apply hs'; linarith) p1
    have e2 : x2 - x1 ≠ 0 := sub_ne_zero.2 hx.symm
    have e3 : u2 - u1 ≠ 0 := sub_ne_zero.2 hu.symm
    convert p2 using 2
    field_simp; ring
  by_cases c : h = x2 - x1 ∨ h = -(x2 - x1)
  · have e2 : x2 - x1 ≠ 0 := sub_ne_zero.2 hx.symm
    refine key w (w + 2 * h) k0 k2 (by simpa using hh) ?_ ?_
    · rcases c with c | c <;> intro e <;> apply e2 <;> linarith
    · rcases c with c | c <;> intro e <;> apply e2 <;> linarith
  · push Not at c
    exact key w (w + h) k0 k1 (by simpa using hh) (by simpa using c.1) (by simpa using c.2)

lemma mult {a b w h : ℚ} (hab : a ≠ b) (hh : h ≠ 0) (k0 : (w, b) ∈ C) (k1 : (w + h, b) ∈ C)
    (k2 : (w + 2 * h, b) ∈ C) {g : ℚ} (hg : g ≠ 0) (h0 : (0, a) ∈ C) (h1 : (g, a) ∈ C)
    (h2 : (2 * g, a) ∈ C) (n : ℤ) : (n * g, a) ∈ C := by
  have main : ∀ n : ℤ, (n * g, a) ∈ C ∧ ((n + 1) * g, a) ∈ C ∧ ((n + 2) * g, a) ∈ C := by
    intro n
    induction n using Int.induction_on with
    | zero => refine ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩
    | succ n ih =>
      obtain ⟨i0, i1, i2⟩ := ih
      refine ⟨by push_cast at i1 ⊢; exact i1, ?_, ?_⟩
      · convert i2 using 2; push_cast; ring
      · have := refl hC hab hh k0 k1 k2 i1 i2 (by intro e; apply hg; linarith) i0
        convert this using 2; push_cast; ring
    | pred n ih =>
      obtain ⟨i0, i1, i2⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · have := refl hC hab hh k0 k1 k2 i0 i1 (by intro e; apply hg; linarith) i2
        convert this using 2; push_cast; ring
      · convert i0 using 2; push_cast; ring
      · convert i1 using 2; push_cast; ring
  exact (main n).1

/-- A trapezoid that is not a parallelogram generates every rational point. -/
lemma trapezoid {t : ℚ} (t0 : t ≠ 0) (t1 : t ≠ 1) (t2 : t ≠ -1) (p1 : ((0, 0) : ℚ × ℚ) ∈ C)
    (p2 : ((1, 0) : ℚ × ℚ) ∈ C) (p3 : ((0, 1) : ℚ × ℚ) ∈ C) (p4 : ((t, 1) : ℚ × ℚ) ∈ C) :
    C = Set.univ := by
  have z : (0 : ℚ) ≠ 1 := by norm_num
  have m1 : ((1 / 2, 0) : ℚ × ℚ) ∈ C := by
    have := mid hC z p1 p2 p3 p4 z t0.symm (by simpa using t1) (by simpa using t2)
    simpa using this
  have m2 : ((t / 2, 1) : ℚ × ℚ) ∈ C := by
    have := mid hC z.symm p3 p4 p1 p2 t0.symm z (by simpa using t1.symm)
      (by intro h; apply t2; linarith)
    simpa using this
  have L : ∀ n : ℤ, ((n, 0) : ℚ × ℚ) ∈ C := by
    intro n
    have := mult hC z (h := t / 2) (w := 0) (by simpa using t0) p3 (by simpa using m2)
      (by convert p4 using 2; ring) (g := 1 / 2) (by norm_num) p1 m1 (by convert p2 using 2; norm_num)
      (2 * n)
    convert this using 2; push_cast; ring
  have M : ∀ n : ℤ, ((t * n, 1) : ℚ × ℚ) ∈ C := by
    intro n
    have := mult hC z.symm (h := 1 / 2) (w := 0) (by norm_num) p1 (by simpa using m1)
      (by convert p2 using 2; norm_num) (g := t / 2) (by simpa using t0) p3 m2
      (by convert p4 using 2; ring) (2 * n)
    convert this using 2; push_cast; ring
  have M' : ∀ v : ℚ, v ≠ 1 → ((v, 1) : ℚ × ℚ) ∈ C := by
    intro v hv
    by_cases v0 : v = 0
    · rw [v0]; exact p3
    have hn : ((v / t).den : ℚ) ≠ 0 := by exact_mod_cast (v / t).den_nz
    have hr : ((v / t).num : ℚ) / (v / t).den = v / t := Rat.num_div_den _
    have hm : ((v / t).num : ℚ) ≠ 0 := by
      intro h; rw [h, zero_div] at hr; exact (div_ne_zero v0 t0) hr.symm
    have e : t * (v / t).num = v * (v / t).den := by
      rw [div_eq_iff hn] at hr; rw [hr]; field_simp
    have := proj hC z p1 (L (v / t).den) p3 (M (v / t).num) (by simpa using hn.symm)
      (by rw [e]; exact (mul_ne_zero v0 hn).symm)
      (by
        push_cast; rw [e, sub_zero, sub_zero]; intro h
        exact hv (mul_right_cancel₀ hn (by rw [h, one_mul]))) p2
    convert this using 2
    push_cast; rw [e]; field_simp; ring
  have M1 : ∀ v : ℚ, ((v, 1) : ℚ × ℚ) ∈ C := by
    intro v
    by_cases hv : v = 1
    · subst hv
      have := refl hC z.symm (w := 0) (h := 1 / 2) (by norm_num) p1 (by simpa using m1)
        (by convert p2 using 2; norm_num) (M' 2 (by norm_num)) (M' 3 (by norm_num))
        (by norm_num) (M' 4 (by norm_num))
      convert this using 2; norm_num
    · exact M' v hv
  have L1 : ∀ v : ℚ, ((v, 0) : ℚ × ℚ) ∈ C := by
    intro v
    have := proj hC z.symm (M1 0) (M1 2) p1 p2 (by norm_num) (by norm_num) (by norm_num) (M1 (2 * v))
    convert this using 2; ring
  rw [Set.eq_univ_iff_forall]
  rintro ⟨x, y⟩
  by_cases y0 : y = 0
  · rw [y0]; exact L1 x
  refine hC _ p1 _ (M1 (x / y)) _ p2 _ (M1 (1 + (x - 1) / y)) _ ?_ ?_ ?_
  · simp only [cr]
    have : (x / y - 0) * (1 - 0) - (1 - 0) * (1 + (x - 1) / y - 1) = 1 / y := by
      field_simp; ring
    rw [this]; positivity
  · simp only [dt]; field_simp; ring
  · simp only [dt]; field_simp; ring

/-- A parallelogram and a further point on one side line. -/
lemma side {w : ℚ} (w0 : w ≠ 0) (w1 : w ≠ 1) (p1 : ((0, 0) : ℚ × ℚ) ∈ C)
    (p2 : ((1, 0) : ℚ × ℚ) ∈ C) (p3 : ((0, 1) : ℚ × ℚ) ∈ C) (p4 : ((1, 1) : ℚ × ℚ) ∈ C)
    (p5 : ((w, 0) : ℚ × ℚ) ∈ C) : C = Set.univ := by
  by_cases h : w = -1
  · -- use `(1,0)`, `(-1,0)`
    subst h
    have hd : ((-2 : ℚ), (0 : ℚ)).1 * ((-1 : ℚ), (1 : ℚ)).2
      - ((-2 : ℚ), (0 : ℚ)).2 * ((-1 : ℚ), (1 : ℚ)).1 ≠ 0 := by norm_num
    refine univ_of_pre (1, 0) (-2, 0) (-1, 1) hd ?_
    refine trapezoid (hC.pre _ _ _ hd) (t := -1 / 2) (by norm_num) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ <;> simp only [Set.mem_preimage, aff] <;> norm_num <;> assumption
  · have hd : ((w : ℚ), (0 : ℚ)).1 * ((0 : ℚ), (1 : ℚ)).2
      - ((w : ℚ), (0 : ℚ)).2 * ((0 : ℚ), (1 : ℚ)).1 ≠ 0 := by simpa using w0
    refine univ_of_pre (0, 0) (w, 0) (0, 1) hd ?_
    refine trapezoid (hC.pre _ _ _ hd) (t := 1 / w) (by simpa using w0)
      (by intro e; apply w1; field_simp at e; exact e.symm)
      (by intro e; apply h; field_simp at e; linarith) ?_ ?_ ?_ ?_ <;>
      simp only [Set.mem_preimage, aff] <;> simp [w0] <;> assumption

lemma side' {w : ℚ} (w0 : w ≠ 0) (w1 : w ≠ 1) (p1 : ((0, 0) : ℚ × ℚ) ∈ C)
    (p2 : ((1, 0) : ℚ × ℚ) ∈ C) (p3 : ((0, 1) : ℚ × ℚ) ∈ C) (p4 : ((1, 1) : ℚ × ℚ) ∈ C)
    (p5 : ((0, w) : ℚ × ℚ) ∈ C) : C = Set.univ := by
  have hd : ((0 : ℚ), (1 : ℚ)).1 * ((1 : ℚ), (0 : ℚ)).2
      - ((0 : ℚ), (1 : ℚ)).2 * ((1 : ℚ), (0 : ℚ)).1 ≠ 0 := by norm_num
  refine univ_of_pre (0, 0) (0, 1) (1, 0) hd ?_
  refine side (hC.pre _ _ _ hd) w0 w1 ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Set.mem_preimage, aff] <;> norm_num <;> assumption

lemma side'' {w : ℚ} (w0 : w ≠ 0) (w1 : w ≠ 1) (p1 : ((0, 0) : ℚ × ℚ) ∈ C)
    (p2 : ((1, 0) : ℚ × ℚ) ∈ C) (p3 : ((0, 1) : ℚ × ℚ) ∈ C) (p4 : ((1, 1) : ℚ × ℚ) ∈ C)
    (p5 : ((1, w) : ℚ × ℚ) ∈ C) : C = Set.univ := by
  have hd : ((0 : ℚ), (1 : ℚ)).1 * ((-1 : ℚ), (0 : ℚ)).2
      - ((0 : ℚ), (1 : ℚ)).2 * ((-1 : ℚ), (0 : ℚ)).1 ≠ 0 := by norm_num
  refine univ_of_pre (1, 0) (0, 1) (-1, 0) hd ?_
  refine side (hC.pre _ _ _ hd) w0 w1 ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Set.mem_preimage, aff] <;> norm_num <;> assumption

/-- A closed set containing a parallelogram is everything or has at most five points. -/
lemma square (p1 : ((0, 0) : ℚ × ℚ) ∈ C) (p2 : ((1, 0) : ℚ × ℚ) ∈ C)
    (p3 : ((0, 1) : ℚ × ℚ) ∈ C) (p4 : ((1, 1) : ℚ × ℚ) ∈ C) : C = Set.univ ∨ C.Finite := by
  by_cases hs : C ⊆ {((0, 0) : ℚ × ℚ), (1, 0), (0, 1), (1, 1), (1 / 2, 1 / 2)}
  · exact Or.inr ((Set.toFinite _).subset hs)
  left
  rw [Set.not_subset] at hs
  obtain ⟨⟨x, y⟩, hX, hn⟩ := hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or, not_and] at hn
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  by_cases x0 : x = 0
  · subst x0; exact side' hC (n1 rfl) (n3 rfl) p1 p2 p3 p4 hX
  by_cases y0 : y = 0
  · subst y0; exact side hC x0 (fun h => n2 h rfl) p1 p2 p3 p4 hX
  by_cases xy : y = x
  · subst xy
    have x1 : y ≠ 1 := fun h => n4 h h
    have e : 1 - y ≠ 0 := sub_ne_zero.2 x1.symm
    refine side' hC (w := y / (1 - y)) (div_ne_zero x0 e) ?_ p1 p2 p3 p4 ?_
    · intro h; rw [div_eq_one_iff_eq e] at h
      exact n5 (by linarith) (by linarith)
    · refine hC _ p2 _ hX _ p1 _ p3 _ ?_ ?_ ?_
      · simp only [cr]; ring_nf; intro h; apply e; linarith
      · simp only [dt]; field_simp; ring
      · simp only [dt]; ring
  · refine side'' hC (w := y / x) (div_ne_zero y0 x0) ?_ p1 p2 p3 p4 ?_
    · intro h; rw [div_eq_one_iff_eq x0] at h; exact xy h
    · refine hC _ p1 _ hX _ p2 _ p4 _ ?_ ?_ ?_
      · simp only [cr]; simpa using x0
      · simp only [dt]; field_simp; ring
      · simp only [dt]; ring

/-- Two distinct parallel spanned lines. -/
lemma parallel {a b c d : ℚ × ℚ} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
    (hcd : c ≠ d) (h0 : cr a b c d = 0) (h1 : dt a b c ≠ 0) : C = Set.univ ∨ C.Finite := by
  have hd1 : (b.1 - a.1, b.2 - a.2).1 * (c.1 - a.1, c.2 - a.2).2
      - (b.1 - a.1, b.2 - a.2).2 * (c.1 - a.1, c.2 - a.2).1 ≠ 0 := h1
  have back : ∀ D : Set (ℚ × ℚ), ∀ o u v : ℚ × ℚ, u.1 * v.2 - u.2 * v.1 ≠ 0 →
      (aff o u v ⁻¹' D = Set.univ ∨ (aff o u v ⁻¹' D).Finite) → D = Set.univ ∨ D.Finite := by
    intro D o u v h hh
    rcases hh with hh | hh
    · exact Or.inl (univ_of_pre o u v h hh)
    · right; rw [← Set.image_preimage_eq D (aff_surj o u v h)]; exact hh.image _
  have hC' := hC.pre a _ _ hd1
  refine back C a _ _ hd1 ?_
  set D := aff a (b.1 - a.1, b.2 - a.2) (c.1 - a.1, c.2 - a.2) ⁻¹' C with hD
  have q1 : ((0, 0) : ℚ × ℚ) ∈ D := by rw [hD, Set.mem_preimage]; convert ha using 1; simp [aff]
  have q2 : ((1, 0) : ℚ × ℚ) ∈ D := by rw [hD, Set.mem_preimage]; convert hb using 1; simp [aff]
  have q3 : ((0, 1) : ℚ × ℚ) ∈ D := by rw [hD, Set.mem_preimage]; convert hc using 1; simp [aff]
  -- `d - c = t (b - a)`
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℚ, d.1 - c.1 = t * (b.1 - a.1) ∧ d.2 - c.2 = t * (b.2 - a.2) := by
    have hab : a ≠ b := by rintro rfl; simp [dt] at h1
    unfold cr at h0
    rcases ne_iff.1 hab with h | h
    · exact ⟨(d.1 - c.1) / (b.1 - a.1), by field_simp, by field_simp; linear_combination h0⟩
    · exact ⟨(d.2 - c.2) / (b.2 - a.2), by field_simp; linear_combination -h0, by field_simp⟩
  have q4 : ((t, 1) : ℚ × ℚ) ∈ D := by
    rw [hD, Set.mem_preimage]; convert hd using 1
    refine Prod.ext ?_ ?_ <;> simp only [aff] <;> linarith
  have t0 : t ≠ 0 := by
    rintro rfl
    rw [ne_iff] at hcd; rcases hcd with h | h <;> apply h <;> simp [ht1, ht2]
  by_cases t1 : t = 1
  · subst t1; exact square hC' q1 q2 q3 q4
  by_cases t2 : t = -1
  · subst t2
    have hd2 : ((1 : ℚ), (0 : ℚ)).1 * ((-1 : ℚ), (1 : ℚ)).2
      - ((1 : ℚ), (0 : ℚ)).2 * ((-1 : ℚ), (1 : ℚ)).1 ≠ 0 := by norm_num
    refine back D (0, 0) (1, 0) (-1, 1) hd2 ?_
    refine square (hC'.pre _ _ _ hd2) ?_ ?_ ?_ ?_ <;>
      simp only [Set.mem_preimage, aff] <;> norm_num <;> assumption
  · exact Or.inl (trapezoid hC' t0 t1 t2 q1 q2 q3 q4)

end trap

/-! ### Without parallel lines: the projective closure -/

section gen
variable {g : ℚ → ℚ → ℚ → Prop}

/-- von Staudt type generation of the rational projective plane from a frame. -/
lemma gen
    (R : ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 w1 w2 w3 k : ℚ,
      g a1 a2 a3 → g b1 b2 b3 → g c1 c2 c3 → g d1 d2 d3 → k ≠ 0 →
      ¬ (w1 = 0 ∧ w2 = 0 ∧ w3 = 0) →
      k * w1 = (a3 * b1 - a1 * b3) * (c1 * d2 - c2 * d1) - (a1 * b2 - a2 * b1) * (c3 * d1 - c1 * d3) →
      k * w2 = (a1 * b2 - a2 * b1) * (c2 * d3 - c3 * d2) - (a2 * b3 - a3 * b2) * (c1 * d2 - c2 * d1) →
      k * w3 = (a2 * b3 - a3 * b2) * (c3 * d1 - c1 * d3) - (a3 * b1 - a1 * b3) * (c2 * d3 - c3 * d2) →
      g w1 w2 w3)
    (X : g 1 0 0) (Y : g 0 1 0) (O : g 0 0 1) (U : g 1 1 1) :
    ∀ x y z : ℚ, ¬ (x = 0 ∧ y = 0 ∧ z = 0) → g x y z := by
  have E1 : g 1 0 1 := R 0 0 1 1 0 0 0 1 0 1 1 1 _ _ _ (-1) O X Y U (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have E2 : g 0 1 1 := R 0 0 1 0 1 0 1 0 0 1 1 1 _ _ _ (1) O Y X U (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have D : g 1 1 0 := R 1 0 0 0 1 0 0 0 1 1 1 1 _ _ _ (-1) X Y O U (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have D' : g 1 (-1) 0 := R 1 0 0 0 1 0 1 0 1 0 1 1 _ _ _ (1) X Y E1 E2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have up : ∀ a, g a 0 1 → g a 1 1 := fun a h =>
    R a 0 1 0 1 0 0 1 1 1 0 0 _ _ _ (-1) h Y E2 X (by norm_num) (by norm_num)
      (by ring) (by ring) (by ring)
  have down : ∀ a, g a 1 1 → g a 0 1 := fun a h =>
    R a 1 1 0 1 0 0 0 1 1 0 0 _ _ _ (-1) h Y O X (by norm_num) (by norm_num)
      (by ring) (by ring) (by ring)
  have I : ∀ n : ℤ, g n 0 1 := by
    intro n
    induction n using Int.induction_on with
    | zero => simpa using O
    | succ n ih =>
      apply down
      exact R n 0 1 1 1 0 0 1 1 1 0 0 _ _ _ (-1) ih D E2 X (by norm_num) (by norm_num)
        (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    | pred n ih =>
      exact R _ 1 1 1 1 0 0 0 1 1 0 0 _ _ _ (-1) (up _ ih) D O X (by norm_num) (by norm_num)
        (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have sw : ∀ a, g a 0 1 → g 0 a 1 := fun a h =>
    R a 0 1 1 (-1) 0 0 0 1 0 1 0 _ _ _ (1) h D' O Y (by norm_num) (by norm_num)
      (by ring) (by ring) (by ring)
  have Q : ∀ r : ℚ, g r 0 1 := by
    intro r
    by_cases h0 : r = 0
    · rw [h0]; exact O
    have hn : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have hm : (r.num : ℚ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.2 h0
    have hr : (r.num : ℚ) = r * r.den := (Rat.mul_den_eq_num r).symm
    have hI := I r.num
    have hJ := sw _ (by simpa using I r.den)
    have dir : g r.num (-r.den) 0 :=
      R r.num 0 1 0 r.den 1 1 0 0 0 1 0 _ _ _ (-1) hI hJ X Y (by norm_num)
        (by simp [hm]) (by ring) (by ring) (by ring)
    exact R 0 1 1 r.num (-r.den) 0 0 0 1 1 0 0 _ _ _ (r.den) E2 dir O X hn (by norm_num)
      (by rw [hr]; ring) (by ring) (by ring)
  have P : ∀ x y : ℚ, g x y 1 := fun x y =>
    R x 0 1 0 1 0 0 y 1 1 0 0 _ _ _ (-1) (Q x) Y (sw _ (Q y)) X (by norm_num) (by norm_num)
      (by ring) (by ring) (by ring)
  intro x y z hne
  by_cases z0 : z = 0
  · subst z0
    -- the line through `(0,0,1)` and `(x,y,1)` meets the line at infinity
    exact R 0 0 1 x y 1 1 0 0 0 1 0 _ _ _ 1 O (P x y) X Y (by norm_num) hne
      (by ring) (by ring) (by ring)
  · -- scale `(x/z, y/z, 1)`
    exact R (x / z) 0 1 0 1 0 0 (y / z) 1 1 0 0 _ _ _ (-1 / z) (Q _) Y (sw _ (Q _)) X
      (div_ne_zero (by norm_num) z0) hne (by field_simp; ring) (by field_simp; ring)
      (by field_simp; ring)
end gen

/-- Four points in general position in a closed set: some two spanned lines are parallel. -/
lemma exists_parallel {C : Set (ℚ × ℚ)} (hC : Cl C) (p1 : ((0, 0) : ℚ × ℚ) ∈ C)
    (p2 : ((1, 0) : ℚ × ℚ) ∈ C) (p3 : ((0, 1) : ℚ × ℚ) ∈ C) {p q : ℚ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : 1 - p - q ≠ 0) (p4 : ((p, q) : ℚ × ℚ) ∈ C) :
    ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, ∃ d ∈ C, c ≠ d ∧ cr a b c d = 0 ∧ dt a b c ≠ 0 := by
  by_contra hN
  push Not at hN
  -- weight and position of a homogeneous vector
  let h : ℚ → ℚ → ℚ → ℚ := fun x y z => (1 - p - q) * x + p * y + q * z
  let g : ℚ → ℚ → ℚ → Prop := fun x y z =>
    h x y z ≠ 0 ∧ ((p * y / h x y z, q * z / h x y z) : ℚ × ℚ) ∈ C
  have G := gen (g := g) ?_ ?_ ?_ ?_ ?_
  · exact (G p (-(1 - p - q)) 0 (by simp [hp])).1 (by simp only [h]; ring)
  · intro a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 w1 w2 w3 k ga gb gc gd hk hw e1 e2 e3
    obtain ⟨a0, ga⟩ := ga
    obtain ⟨b0, gb⟩ := gb
    obtain ⟨c0, gc⟩ := gc
    obtain ⟨d0, gd⟩ := gd
    have M : (1 - p - q) * p * q ≠ 0 := mul_ne_zero (mul_ne_zero hpq hp) hq
    -- cross product of directions
    have crE : cr (p * a2 / h a1 a2 a3, q * a3 / h a1 a2 a3)
        (p * b2 / h b1 b2 b3, q * b3 / h b1 b2 b3) (p * c2 / h c1 c2 c3, q * c3 / h c1 c2 c3)
        (p * d2 / h d1 d2 d3, q * d3 / h d1 d2 d3) =
        (1 - p - q) * p * q * k * h w1 w2 w3
          / (h a1 a2 a3 * h b1 b2 b3 * h c1 c2 c3 * h d1 d2 d3) := by
      have : k * h w1 w2 w3 = (1 - p - q) * (k * w1) + p * (k * w2) + q * (k * w3) := by
        simp only [h]; ring
      rw [mul_assoc _ k, this, e1, e2, e3]
      simp only [cr]
      field_simp
      simp only [h]; ring
    have dtE : ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℚ, h a1 a2 a3 ≠ 0 → h b1 b2 b3 ≠ 0 →
        h c1 c2 c3 ≠ 0 → dt (p * a2 / h a1 a2 a3, q * a3 / h a1 a2 a3)
        (p * b2 / h b1 b2 b3, q * b3 / h b1 b2 b3) (p * c2 / h c1 c2 c3, q * c3 / h c1 c2 c3) =
        (1 - p - q) * p * q * ((a2 * b3 - a3 * b2) * c1 + (a3 * b1 - a1 * b3) * c2
          + (a1 * b2 - a2 * b1) * c3) / (h a1 a2 a3 * h b1 b2 b3 * h c1 c2 c3) := by
      intro a1 a2 a3 b1 b2 b3 c1 c2 c3 a0 b0 c0
      simp only [dt]
      field_simp
      simp only [h]; ring
    have w0 : h w1 w2 w3 ≠ 0 := by
      intro w0
      rw [w0, mul_zero, zero_div] at crE
      -- then all four points are collinear
      have t1 : (a2 * b3 - a3 * b2) * c1 + (a3 * b1 - a1 * b3) * c2 + (a1 * b2 - a2 * b1) * c3 = 0
          ∧ (a2 * b3 - a3 * b2) * d1 + (a3 * b1 - a1 * b3) * d2 + (a1 * b2 - a2 * b1) * d3 = 0 := by
        by_cases hcd : ((p * c2 / h c1 c2 c3, q * c3 / h c1 c2 c3) : ℚ × ℚ)
            = (p * d2 / h d1 d2 d3, q * d3 / h d1 d2 d3)
        · -- equal points: proportional vectors, so `w = 0`
          exfalso
          rw [Prod.mk.injEq, div_eq_div_iff c0 d0, div_eq_div_iff c0 d0] at hcd
          obtain ⟨f1, f2⟩ := hcd
          have f1' : c2 * h d1 d2 d3 = d2 * h c1 c2 c3 := by
            apply mul_left_cancel₀ hp; linear_combination f1
          have f2' : c3 * h d1 d2 d3 = d3 * h c1 c2 c3 := by
            apply mul_left_cancel₀ hq; linear_combination f2
          have f3' : c1 * h d1 d2 d3 = d1 * h c1 c2 c3 := by
            apply mul_left_cancel₀ hpq
            have r1 : (1 - p - q) * c1 = h c1 c2 c3 - p * c2 - q * c3 := by simp only [h]; ring
            have r2 : (1 - p - q) * d1 = h d1 d2 d3 - p * d2 - q * d3 := by simp only [h]; ring
            rw [← mul_assoc, ← mul_assoc, r1, r2]
            linear_combination -p * f1' - q * f2'
          have g1 : c1 * d2 - c2 * d1 = 0 := by
            apply mul_left_cancel₀ d0; linear_combination d2 * f3' - d1 * f1'
          have g2 : c3 * d1 - c1 * d3 = 0 := by
            apply mul_left_cancel₀ d0; linear_combination d1 * f2' - d3 * f3'
          have g3 : c2 * d3 - c3 * d2 = 0 := by
            apply mul_left_cancel₀ d0; linear_combination d3 * f1' - d2 * f2'
          rw [g1, g2] at e1; rw [g1, g3] at e2; rw [g2, g3] at e3
          apply hw
          refine ⟨?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ hk
          · rw [e1]; ring
          · rw [e2]; ring
          · rw [e3]; ring
        · have s1 := hN _ ga _ gb _ gc _ gd hcd crE
          have s2 := hN _ ga _ gb _ gd _ gc (Ne.symm hcd) (by
            have : ∀ a b c d : ℚ × ℚ, cr a b d c = - cr a b c d := by
              intro a b c d; simp only [cr]; ring
            rw [this, crE, neg_zero])
          rw [dtE _ _ _ _ _ _ _ _ _ a0 b0 c0, div_eq_zero_iff] at s1
          rw [dtE _ _ _ _ _ _ _ _ _ a0 b0 d0, div_eq_zero_iff] at s2
          exact ⟨(mul_eq_zero.1 (s1.resolve_right (mul_ne_zero (mul_ne_zero a0 b0) c0))).resolve_left M,
            (mul_eq_zero.1 (s2.resolve_right (mul_ne_zero (mul_ne_zero a0 b0) d0))).resolve_left M⟩
      obtain ⟨t1, t2⟩ := t1
      apply hw
      refine ⟨?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ hk
      · rw [e1]; linear_combination c1 * t2 - d1 * t1
      · rw [e2]; linear_combination c2 * t2 - d2 * t1
      · rw [e3]; linear_combination c3 * t2 - d3 * t1
    refine ⟨w0, hC _ ga _ gb _ gc _ gd _ ?_ ?_ ?_⟩
    · rw [crE]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero M hk) w0)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero a0 b0) c0) d0)
    · rw [dtE _ _ _ _ _ _ _ _ _ a0 b0 w0]
      have : (a2 * b3 - a3 * b2) * w1 + (a3 * b1 - a1 * b3) * w2 + (a1 * b2 - a2 * b1) * w3 = 0 := by
        apply mul_left_cancel₀ hk
        linear_combination (a2 * b3 - a3 * b2) * e1 + (a3 * b1 - a1 * b3) * e2
          + (a1 * b2 - a2 * b1) * e3
      rw [this, mul_zero, zero_div]
    · rw [dtE _ _ _ _ _ _ _ _ _ c0 d0 w0]
      have : (c2 * d3 - c3 * d2) * w1 + (c3 * d1 - c1 * d3) * w2 + (c1 * d2 - c2 * d1) * w3 = 0 := by
        apply mul_left_cancel₀ hk
        linear_combination (c2 * d3 - c3 * d2) * e1 + (c3 * d1 - c1 * d3) * e2
          + (c1 * d2 - c2 * d1) * e3
      rw [this, mul_zero, zero_div]
  · refine ⟨by simpa [h] using hpq, ?_⟩; simpa [h] using p1
  · refine ⟨by simpa [h] using hp, ?_⟩; simpa [h, hp] using p2
  · refine ⟨by simpa [h] using hq, ?_⟩; simpa [h, hq] using p3
  · have : h 1 1 1 = 1 := by simp only [h]; ring
    refine ⟨by rw [this]; norm_num, ?_⟩; rw [this]; simpa using p4

/-- Structure of closed sets of rational points containing a triangle. -/
lemma structure_std {C : Set (ℚ × ℚ)} (hC : Cl C) (p1 : ((0, 0) : ℚ × ℚ) ∈ C)
    (p2 : ((1, 0) : ℚ × ℚ) ∈ C) (p3 : ((0, 1) : ℚ × ℚ) ∈ C) :
    C = Set.univ ∨ C.Finite ∨ ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, a ≠ b ∧ ∀ x ∈ C, x ≠ c → dt a b x = 0 := by
  have good : ∀ p q : ℚ, p ≠ 0 → q ≠ 0 → 1 - p - q ≠ 0 → (p, q) ∈ C → C = Set.univ ∨ C.Finite := by
    intro p q hp hq hpq h
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hcd, h0, h1⟩ := exists_parallel hC p1 p2 p3 hp hq hpq h
    exact parallel hC ha hb hc hd hcd h0 h1
  by_cases hg : ∃ p q : ℚ, p ≠ 0 ∧ q ≠ 0 ∧ 1 - p - q ≠ 0 ∧ (p, q) ∈ C
  · obtain ⟨p, q, hp, hq, hpq, h⟩ := hg
    rcases good p q hp hq hpq h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  push Not at hg
  have on : ∀ p q : ℚ, (p, q) ∈ C → p = 0 ∨ q = 0 ∨ q = 1 - p := by
    intro p q h
    by_contra hc
    push Not at hc
    exact hg p q hc.1 hc.2.1 (by intro e; apply hc.2.2; linarith) h
  -- transport of `good` to another frame
  have good' : ∀ o u v : ℚ × ℚ, u.1 * v.2 - u.2 * v.1 ≠ 0 → aff o u v (0, 0) ∈ C →
      aff o u v (1, 0) ∈ C → aff o u v (0, 1) ∈ C → ∀ p q : ℚ, p ≠ 0 → q ≠ 0 → 1 - p - q ≠ 0 →
      aff o u v (p, q) ∈ C → C = Set.univ ∨ C.Finite := by
    intro o u v h h1 h2 h3 p q hp hq hpq h4
    have hC' := hC.pre o u v h
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hcd, h0, h5⟩ := exists_parallel hC' h1 h2 h3 hp hq hpq h4
    rcases parallel hC' ha hb hc hd hcd h0 h5 with hh | hh
    · exact Or.inl (univ_of_pre o u v h hh)
    · right; rw [← Set.image_preimage_eq C (aff_surj o u v h)]; exact hh.image _
  have fin : (C = Set.univ ∨ C.Finite) → C = Set.univ ∨ C.Finite ∨
      ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, a ≠ b ∧ ∀ x ∈ C, x ≠ c → dt a b x = 0 := by
    rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  -- points on two different sides, not vertices, are impossible
  by_cases hA : ∃ w : ℚ, w ≠ 0 ∧ w ≠ 1 ∧ (w, 0) ∈ C
  · obtain ⟨w, w0, w1, hw⟩ := hA
    by_cases hB : ∃ x ∈ C, x ≠ (0, 1) ∧ x.2 ≠ 0
    · obtain ⟨⟨x, y⟩, hx, n1, n2⟩ := hB
      simp only at n2
      apply fin
      -- `x = 0` or `y = 1 - x`
      rcases on x y hx with h | h | h
      · subst h
        have y1 : y ≠ 1 := fun h => n1 (by rw [h])
        -- frame (w,0),(1,0),(0,1); point (0,y)
        have e1 : 1 - w ≠ 0 := sub_ne_zero.2 w1.symm
        refine good' (w, 0) (1 - w, 0) (-w, 1) (by simpa using e1) (by simpa [aff] using hw)
          (by simpa [aff] using p2) (by simpa [aff] using p3) (w * (y - 1) / (1 - w)) y
          (div_ne_zero (mul_ne_zero w0 (sub_ne_zero.2 y1)) e1) n2 ?_ ?_
        · have : 1 - w * (y - 1) / (1 - w) - y = (1 - y) / (1 - w) := by field_simp; ring
          rw [this]; exact div_ne_zero (sub_ne_zero.2 y1.symm) e1
        · convert hx using 1
          refine Prod.ext ?_ ?_ <;> simp only [aff]
          · field_simp; ring
          · ring
      · exact absurd h n2
      · subst h
        have x0 : x ≠ 0 := by rintro rfl; exact n1 (by simp)
        -- frame (w,0),(0,0),(0,1); point (x,1-x)
        refine good' (w, 0) (-w, 0) (-w, 1) (by simpa using w0) (by simpa [aff] using hw)
          (by simpa [aff] using p1) (by simpa [aff] using p3) (x - x / w) (1 - x) ?_ n2 ?_ ?_
        · have : x - x / w = x * (w - 1) / w := by field_simp
          rw [this]; exact div_ne_zero (mul_ne_zero x0 (sub_ne_zero.2 w1)) w0
        · have : 1 - (x - x / w) - (1 - x) = x / w := by ring
          rw [this]; exact div_ne_zero x0 w0
        · convert hx using 1
          refine Prod.ext ?_ ?_ <;> simp only [aff]
          · field_simp; ring
          · ring
    · push Not at hB
      refine Or.inr (Or.inr ⟨(0, 0), p1, (1, 0), p2, (0, 1), p3, by simp, ?_⟩)
      intro x hx hne
      have := hB x hx hne
      simp [dt, this]
  push Not at hA
  by_cases hA' : ∃ w : ℚ, w ≠ 0 ∧ w ≠ 1 ∧ (0, w) ∈ C
  · obtain ⟨w, w0, w1, hw⟩ := hA'
    by_cases hB : ∃ x ∈ C, x ≠ (1, 0) ∧ x.1 ≠ 0
    · obtain ⟨⟨x, y⟩, hx, n1, n2⟩ := hB
      simp only at n2
      apply fin
      rcases on x y hx with h | h | h
      · exact absurd h n2
      · subst h
        exact absurd hx (hA x n2 (fun h => n1 (by rw [h])))
      · subst h
        have x1 : x ≠ 1 := by rintro rfl; exact n1 (by simp)
        have e : 1 - x ≠ 0 := sub_ne_zero.2 x1.symm
        -- frame (0,w),(0,0),(1,0); point (x,1-x)
        refine good' (0, w) (0, -w) (1, -w) (by simpa using w0) (by simpa [aff] using hw)
          (by simpa [aff] using p1) (by simpa [aff] using p2) ((1 - x) - (1 - x) / w) x ?_ n2 ?_ ?_
        · have : (1 - x) - (1 - x) / w = (1 - x) * (w - 1) / w := by field_simp
          rw [this]; exact div_ne_zero (mul_ne_zero e (sub_ne_zero.2 w1)) w0
        · have : 1 - ((1 - x) - (1 - x) / w) - x = (1 - x) / w := by ring
          rw [this]; exact div_ne_zero e w0
        · convert hx using 1
          refine Prod.ext ?_ ?_ <;> simp only [aff]
          · ring
          · field_simp; ring
    · push Not at hB
      refine Or.inr (Or.inr ⟨(0, 0), p1, (0, 1), p3, (1, 0), p2, by simp, ?_⟩)
      intro x hx hne
      have := hB x hx hne
      simp [dt, this]
  push Not at hA'
  -- everything but `(0,0)` is on the line `x + y = 1`
  refine Or.inr (Or.inr ⟨(1, 0), p2, (0, 1), p3, (0, 0), p1, by simp, ?_⟩)
  rintro ⟨x, y⟩ hx hne
  rcases on x y hx with h | h | h
  · subst h
    have y0 : y ≠ 0 := fun h => hne (by rw [h])
    by_cases y1 : y = 1
    · subst y1; simp [dt]
    · exact absurd hx (hA' y y0 y1)
  · subst h
    have x0 : x ≠ 0 := fun h => hne (by rw [h])
    by_cases x1 : x = 1
    · subst x1; simp [dt]
    · exact absurd hx (hA x x0 x1)
  · subst h; simp [dt]

lemma closed_structure {C : Set (ℚ × ℚ)} (hC : Cl C) {a b c : ℚ × ℚ} (ha : a ∈ C) (hb : b ∈ C)
    (hc : c ∈ C) (h : dt a b c ≠ 0) :
    C = Set.univ ∨ C.Finite ∨ ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, a ≠ b ∧ ∀ x ∈ C, x ≠ c → dt a b x = 0 := by
  have hd : (b.1 - a.1, b.2 - a.2).1 * (c.1 - a.1, c.2 - a.2).2
      - (b.1 - a.1, b.2 - a.2).2 * (c.1 - a.1, c.2 - a.2).1 ≠ 0 := h
  rcases structure_std (hC.pre a _ _ hd) (by simpa [aff] using ha) (by simpa [aff] using hb)
    (by simpa [aff] using hc) with r | r | ⟨a', ha', b', hb', c', hc', hne, r⟩
  · exact Or.inl (univ_of_pre _ _ _ hd r)
  · right; left; rw [← Set.image_preimage_eq C (aff_surj _ _ _ hd)]; exact r.image _
  · right; right
    refine ⟨_, ha', _, hb', _, hc', ?_, ?_⟩
    · intro e
      apply hne
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [aff] at e1 e2 hd
      refine Prod.ext ?_ ?_ <;> apply mul_left_cancel₀ hd
      · linear_combination (c.2 - a.2) * e1 - (c.1 - a.1) * e2
      · linear_combination (b.1 - a.1) * e2 - (b.2 - a.2) * e1
    · intro x hx hxc
      obtain ⟨y, rfl⟩ := aff_surj a _ _ hd x
      have := r y hx (fun e => hxc (by rw [e]))
      have e : dt (aff a (b.1 - a.1, b.2 - a.2) (c.1 - a.1, c.2 - a.2) a')
        (aff a (b.1 - a.1, b.2 - a.2) (c.1 - a.1, c.2 - a.2) b')
        (aff a (b.1 - a.1, b.2 - a.2) (c.1 - a.1, c.2 - a.2) y)
        = ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) * dt a' b' y := by
        simp only [dt, aff]; ring
      rw [e, this, mul_zero]

/-! ### Iteration -/

section iter
variable {K : Type*} [Field K]

lemma sub_T {S : Set (K × K)} {a b c : K × K} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (h : dt a b c ≠ 0) : S ⊆ T S := by
  intro x hx
  rw [mem_T]
  -- the point `x` misses one of the vertices' opposite pairs
  have key : ∀ a b : K × K, a ∈ S → b ∈ S → dt a b x ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      cr a b c d ≠ 0 ∧ dt a b x = 0 ∧ dt c d x = 0 := by
    intro a b ha hb hh
    refine ⟨x, hx, a, ha, x, hx, b, hb, ?_, by simp [dt], by simp [dt]⟩
    have : cr x a x b = dt a b x := by simp only [cr, dt]; ring
    rwa [this]
  by_cases h1 : dt a b x = 0
  · by_cases h2 : dt b c x = 0
    · refine key c a hc ha ?_
      have : dt a b x + dt b c x + dt c a x = dt a b c := by simp only [dt]; ring
      rw [h1, h2, zero_add, zero_add] at this
      rwa [this]
    · exact key b c hb hc h2
  · exact key a b ha hb h1

lemma uniq {p q r s x y : K × K} (h0 : cr p q r s ≠ 0) (h1 : dt p q x = 0) (h2 : dt r s x = 0)
    (h3 : dt p q y = 0) (h4 : dt r s y = 0) : x = y := by
  simp only [dt, cr] at *
  refine Prod.ext ?_ ?_ <;> apply mul_left_cancel₀ h0
  · linear_combination (s.1 - r.1) * h1 - (s.1 - r.1) * h3 - (q.1 - p.1) * h2 + (q.1 - p.1) * h4
  · linear_combination (s.2 - r.2) * h1 - (s.2 - r.2) * h3 - (q.2 - p.2) * h2 + (q.2 - p.2) * h4

/-- Intersection point of the lines `ab` and `cd`. -/
def meet (a b c d : K × K) : K × K :=
  (a.1 + dt c d a / cr a b c d * (b.1 - a.1), a.2 + dt c d a / cr a b c d * (b.2 - a.2))

lemma meet_spec {a b c d : K × K} (h : cr a b c d ≠ 0) :
    dt a b (meet a b c d) = 0 ∧ dt c d (meet a b c d) = 0 := by
  constructor
  · simp only [dt, meet]; ring
  · have : dt c d (meet a b c d) = dt c d a - dt c d a / cr a b c d * cr a b c d := by
      simp only [dt, meet, cr]; ring
    rw [this, div_mul_cancel₀ _ h, sub_self]

lemma eq_meet {a b c d x : K × K} (h : cr a b c d ≠ 0) (h1 : dt a b x = 0) (h2 : dt c d x = 0) :
    x = meet a b c d := uniq h h1 h2 (meet_spec h).1 (meet_spec h).2

lemma T_collinear {S : Set (K × K)} (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, dt a b c = 0) : T S = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_T] at hx
  obtain ⟨a, ha, b, hb, c, hc, d, hd, h0, -, -⟩ := hx
  apply h0
  have : cr a b c d = dt a b d - dt a b c := by simp only [cr, dt]; ring
  rw [this, h a ha b hb c hc, h a ha b hb d hd, sub_zero]

/-- A near-pencil is fixed by `T`. -/
lemma T_near {S : Set (K × K)} {a b c : K × K} (hab : a ≠ b)
    (h : ∀ x ∈ S, x ≠ c → dt a b x = 0) : T S ⊆ S := by
  have col : ∀ p q r : K × K, dt a b p = 0 → dt a b q = 0 → dt a b r = 0 → dt p q r = 0 := by
    intro p q r h1 h2 h3
    simp only [dt] at *
    rcases ne_iff.1 hab with e | e <;> apply (mul_eq_zero.1 _).resolve_left e
    · linear_combination (q.1 - p.1) * h3 - (r.1 - p.1) * h2 + (r.1 - q.1) * h1
    · linear_combination (q.2 - p.2) * h3 - (r.2 - p.2) * h2 + (r.2 - q.2) * h1
  have par : ∀ p q r s : K × K, dt a b p = 0 → dt a b q = 0 → dt a b r = 0 → dt a b s = 0 →
      cr p q r s = 0 := by
    intro p q r s h1 h2 h3 h4
    have : cr p q r s = dt p q s - dt p q r := by simp only [cr, dt]; ring
    rw [this, col p q s h1 h2 h4, col p q r h1 h2 h3, sub_zero]
  have online : ∀ p q x : K × K, p ≠ q → dt a b p = 0 → dt a b q = 0 → dt p q x = 0 →
      dt a b x = 0 := by
    intro p q x hpq h1 h2 h3
    simp only [dt] at *
    rcases ne_iff.1 hpq with e | e <;> apply (mul_eq_zero.1 _).resolve_left e
    · linear_combination (b.1 - a.1) * h3 + (x.1 - p.1) * h2 + (q.1 - x.1) * h1
    · linear_combination (b.2 - a.2) * h3 + (x.2 - p.2) * h2 + (q.2 - x.2) * h1
  intro x hx
  rw [mem_T] at hx
  obtain ⟨p, hp, q, hq, r, hr, s, hs, h0, h1, h2⟩ := hx
  have hpq : p ≠ q := by rintro rfl; simp [cr] at h0
  have hrs : r ≠ s := by rintro rfl; simp [cr] at h0
  by_cases hc : dt a b c = 0
  · have all : ∀ y ∈ S, dt a b y = 0 := by
      intro y hy
      by_cases e : y = c
      · rw [e]; exact hc
      · exact h y hy e
    exact absurd (par p q r s (all p hp) (all q hq) (all r hr) (all s hs)) h0
  have two : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (dt a b p = 0 ∧ dt a b q = 0) ∨
      (∃ r ∈ S, c ∈ S ∧ dt a b r = 0 ∧ dt p q c = 0 ∧ (∀ x, dt p q x = 0 → dt c r x = 0)) := by
    intro p hp q hq hpq
    by_cases hpc : p = c
    · subst hpc
      exact Or.inr ⟨q, hq, hp, h q hq hpq.symm, by simp [dt], fun x hx => hx⟩
    · by_cases hqc : q = c
      · subst hqc
        refine Or.inr ⟨p, hp, hq, h p hp hpc, by simp only [dt]; ring, fun x hx => ?_⟩
        have : dt q p x = - dt p q x := by simp only [dt]; ring
        rw [this, hx, neg_zero]
      · exact Or.inl ⟨h p hp hpc, h q hq hqc⟩
  have mix : ∀ r' : K × K, dt a b r' = 0 → dt a b x = 0 → dt c r' x = 0 → x = r' := by
    intro r' k1 k2 k3
    refine uniq (p := a) (q := b) (r := c) (s := r') ?_ k2 k3 k1 (by simp only [dt]; ring)
    have : cr a b c r' = dt a b r' - dt a b c := by simp only [cr, dt]; ring
    rw [this, k1, zero_sub]; exact neg_ne_zero.2 hc
  rcases two p hp q hq hpq with ⟨a1, a2⟩ | ⟨r1, m1, mc, l1, k1, n1⟩
  · rcases two r hr s hs hrs with ⟨b1, b2⟩ | ⟨r2, m2, -, l2, -, n2⟩
    · exact absurd (par p q r s a1 a2 b1 b2) h0
    · rw [mix r2 l2 (online p q x hpq a1 a2 h1) (n2 x h2)]; exact m2
  · rcases two r hr s hs hrs with ⟨b1, b2⟩ | ⟨r2, -, -, -, k2, -⟩
    · rw [mix r1 l1 (online r s x hrs b1 b2 h2) (n1 x h1)]; exact m1
    · rw [uniq h0 h1 h2 k1 k2]; exact mc

lemma T_finite {S : Set (K × K)} (h : S.Finite) : (T S).Finite := by
  refine ((h.prod (h.prod (h.prod h))).image
    (fun w => meet w.1 w.2.1 w.2.2.1 w.2.2.2)).subset ?_
  intro x hx
  rw [mem_T] at hx
  obtain ⟨a, ha, b, hb, c, hc, d, hd, h0, h1, h2⟩ := hx
  exact ⟨(a, b, c, d), ⟨ha, hb, hc, hd⟩, (eq_meet h0 h1 h2).symm⟩

lemma iter_finite {S : Set (K × K)} (h : S.Finite) (n : ℕ) : (T^[n] S).Finite := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact T_finite ih

end iter

/-! ### The conjecture over `ℚ` -/

/-- If `S` has infinite order then the iterates reach every rational point
(`S` need not be finite here). -/
theorem reach_all {S : Set (ℚ × ℚ)} (hS : InfiniteOrder S) : ⋃ n, T^[n] S = Set.univ := by
  -- `S` is not collinear
  have hnc : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, dt a b c ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hS 1
    have e : T S = ∅ := T_collinear hc
    have e' : T (∅ : Set (ℚ × ℚ)) = ∅ := T_collinear (by simp)
    simp [Function.iterate_succ, e, e']
  obtain ⟨a, ha, b, hb, c, hc, h⟩ := hnc
  have step : ∀ n, S ⊆ T^[n] S ∧ T^[n] S ⊆ T^[n + 1] S := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, sub_T ha hb hc h⟩
    | succ n ih =>
      refine ⟨ih.1.trans ih.2, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact T_mono ih.2
  have mono : Monotone fun n => T^[n] S := monotone_nat_of_le_succ fun n => (step n).2
  set C := ⋃ n, T^[n] S with hCdef
  have hSC : S ⊆ C := Set.subset_iUnion (fun n => T^[n] S) 0
  have hC : Cl C := by
    intro a ha b hb c hc d hd x h0 h1 h2
    rw [hCdef, Set.mem_iUnion] at ha hb hc hd ⊢
    obtain ⟨n1, ha⟩ := ha
    obtain ⟨n2, hb⟩ := hb
    obtain ⟨n3, hc⟩ := hc
    obtain ⟨n4, hd⟩ := hd
    refine ⟨n1 + n2 + n3 + n4 + 1, ?_⟩
    rw [Function.iterate_succ_apply', mem_T]
    exact ⟨a, mono (by omega) ha, b, mono (by omega) hb, c, mono (by omega) hc, d,
      mono (by omega) hd, h0, h1, h2⟩
  rcases closed_structure hC (hSC ha) (hSC hb) (hSC hc) h with r | r | ⟨p, -, q, -, s, -, hpq, r⟩
  · exact r
  · -- finite: the increasing chain stops
    exfalso
    have : ∃ n, C ⊆ T^[n] S := by
      choose f hf using fun x : C => Set.mem_iUnion.1 x.2
      have := r.to_subtype
      have := Fintype.ofFinite C
      refine ⟨Finset.univ.sup f, fun x hx => ?_⟩
      exact mono (Finset.le_sup (Finset.mem_univ (⟨x, hx⟩ : C))) (hf ⟨x, hx⟩)
    obtain ⟨n, hn⟩ := this
    exact hS n (((Set.subset_iUnion (fun n => T^[n] S) (n + 1)).trans hn).antisymm (step n).2)
  · exfalso
    exact hS 0 ((T_near hpq fun x hx => r x (hSC hx)).antisymm (step 0).2)

/-- Conjecture 1.5 of Hillar and Rhea, for subsets of `ℚ × ℚ`. -/
theorem hillar_rhea_rat {S : Set (ℚ × ℚ)} (hfin : S.Finite) :
    InfiniteOrder S ↔ ⋃ n, T^[n] S = Set.univ := by
  refine ⟨reach_all, fun h n hn => ?_⟩
  have st : ∀ k, T^[n + k] S = T^[n] S := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← add_assoc, Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply' T, hn]
  have : (⋃ k, T^[k] S).Finite := by
    have e : ⋃ k, T^[k] S = ⋃ k ∈ Set.Iic n, T^[k] S := by
      apply Set.Subset.antisymm
      · refine Set.iUnion_subset fun k => ?_
        rcases le_total k n with hk | hk
        · exact Set.subset_biUnion_of_mem (u := fun k => T^[k] S) (Set.mem_Iic.2 hk)
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
          rw [st j]
          exact Set.subset_biUnion_of_mem (u := fun k => T^[k] S) (Set.mem_Iic.2 le_rfl)
      · exact Set.iUnion₂_subset fun k _ => Set.subset_iUnion (fun k => T^[k] S) k
    rw [e]
    exact (Set.finite_Iic n).biUnion fun k _ => iter_finite hfin k
  rw [h] at this
  exact Set.infinite_univ this

/-! ### Rational points in the real plane -/

/-- The inclusion of `ℚ × ℚ` in the real plane. -/
def toReal (p : ℚ × ℚ) : ℝ × ℝ := (p.1, p.2)

lemma toReal_inj : Function.Injective toReal := by
  intro p q h
  simp only [toReal, Prod.mk.injEq, Rat.cast_inj] at h
  exact Prod.ext h.1 h.2

lemma dt_real (a b c : ℚ × ℚ) : dt (toReal a) (toReal b) (toReal c) = ((dt a b c : ℚ) : ℝ) := by
  simp [dt, toReal]
lemma cr_real (a b c d : ℚ × ℚ) :
    cr (toReal a) (toReal b) (toReal c) (toReal d) = ((cr a b c d : ℚ) : ℝ) := by
  simp [cr, toReal]

lemma T_real (S : Set (ℚ × ℚ)) : T (toReal '' S) = toReal '' T S := by
  ext x
  rw [mem_T]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, h0, h1, h2⟩
    have h0' : cr a b c d ≠ 0 := by rw [cr_real] at h0; exact_mod_cast h0
    refine ⟨meet a b c d, mem_T.2 ⟨a, ha, b, hb, c, hc, d, hd, h0', (meet_spec h0').1,
      (meet_spec h0').2⟩, ?_⟩
    refine uniq h0 ?_ ?_ h1 h2
    · rw [dt_real, (meet_spec h0').1, Rat.cast_zero]
    · rw [dt_real, (meet_spec h0').2, Rat.cast_zero]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, ha, b, hb, c, hc, d, hd, h0, h1, h2⟩ := mem_T.1 hy
    refine ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, ?_, ?_, ?_⟩
    · rw [cr_real]; exact_mod_cast h0
    · rw [dt_real, h1, Rat.cast_zero]
    · rw [dt_real, h2, Rat.cast_zero]

lemma iter_real (S : Set (ℚ × ℚ)) (n : ℕ) : T^[n] (toReal '' S) = toReal '' T^[n] S := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, T_real, ← Function.iterate_succ_apply' T]

/-- **Conjecture 1.5 of Hillar and Rhea (2005).** Let `S` be a finite set of points of the real
plane with rational coordinates.  Then `S` has infinite order if and only if
`⋃ Tⁿ(S)` is the set of all points with rational coordinates. -/
theorem hillar_rhea (S : Set (ℝ × ℝ)) (hfin : S.Finite)
    (hrat : ∀ p ∈ S, ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))) :
    InfiniteOrder S ↔ ⋃ n, T^[n] S = {p : ℝ × ℝ | ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))} := by
  obtain ⟨S', rfl⟩ : ∃ S' : Set (ℚ × ℚ), S = toReal '' S' := by
    refine ⟨toReal ⁻¹' S, ?_⟩
    rw [Set.image_preimage_eq_inter_range, eq_comm, Set.inter_eq_left]
    intro p hp
    obtain ⟨x, y, rfl⟩ := hrat p hp
    exact ⟨(x, y), rfl⟩
  have hfin' : S'.Finite := hfin.of_finite_image toReal_inj.injOn
  have e1 : InfiniteOrder (toReal '' S') ↔ InfiniteOrder S' := by
    refine forall_congr' fun n => ?_
    rw [iter_real, iter_real, Ne, Ne, (Set.image_injective.2 toReal_inj).eq_iff]
  have e2 : {p : ℝ × ℝ | ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))} = toReal '' Set.univ := by
    ext p
    constructor
    · rintro ⟨x, y, rfl⟩; exact ⟨(x, y), trivial, rfl⟩
    · rintro ⟨q, -, rfl⟩; exact ⟨q.1, q.2, rfl⟩
  rw [e1, hillar_rhea_rat hfin', e2]
  simp only [iter_real, ← Set.image_iUnion]
  exact (Set.image_injective.2 toReal_inj).eq_iff.symm

end LI
#print axioms LI.hillar_rhea
#print axioms LI.reach_all
