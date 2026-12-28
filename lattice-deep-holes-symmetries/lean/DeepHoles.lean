import Mathlib

/-!
# Bétermin–Petrache, Question 2.11: deep holes need not have "the same symmetries"

L. Bétermin and M. Petrache, *Dimension reduction techniques for the minimization of
theta functions on lattices* (arXiv 1607.08716, J. Math. Phys. 58 (2017)), Definition 2.3:
a lattice `Λ₀` has the same symmetries as a set `H` if for all `x, y, w, z ∈ H` with
`x ≠ y`, `w ≠ z` there is a bijection `φ : Λ₀ → Λ₀` with `|p + x - y| = |φ p + w - z|`
for all `p ∈ Λ₀`.

Question 2.11 asks whether for every Bravais lattice the set of deep holes (the maximisers of
`p ↦ min_{q ∈ Λ₀} |p - q|`) has the same symmetries as `Λ₀`.

The paper's `H` is a finite set, so "the set of deep holes" means one representative of each
class of deep holes modulo the lattice. (On this reading `E₈` already fails, by a short computation
not included here; this file gives a proof in dimension 3.)
(Read literally as ALL deep holes the property fails trivially for every lattice with two hole
classes, A₂ included: a difference of two holes in one class is a lattice vector and gives
distance 0, a difference across classes never does.)

We show: NO, on this reading. For the body-centred cubic lattice in `ℝ³`, every set `H`
of representatives of the deep-hole classes fails Definition 2.3
(`Bcc.representatives_not_sameSymmetries`), with or without the origin; more generally any `H`
containing some representative of each of three specific classes fails
(`Bcc.not_sameSymmetries`).
-/

noncomputable section
namespace Bcc

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The body-centred cubic lattice (scaled so that `ℤ³` is a sublattice of index 2). -/
def bcc : Set E :=
  {p | (∀ i, ∃ n : ℤ, p i = n) ∨ (∀ i, ∃ n : ℤ, p i = n + 1/2)}

/-- `bcc` is a Bravais lattice: the `ℤ`-span of three linearly independent vectors. -/
def v₁ : E := !₂[1, 0, 0]
def v₂ : E := !₂[0, 1, 0]
def v₃ : E := !₂[1/2, 1/2, 1/2]

/-- Distance from `y` to a set `L` (an infimum). -/
def distL (L : Set E) (y : E) : ℝ := ⨅ q : L, dist y (q : E)

/-- `x` is a deep hole of `L`: it maximises `y ↦ inf_{q ∈ L} |y - q|`. -/
def IsDeepHole (L : Set E) (x : E) : Prop := ∀ y : E, distL L y ≤ distL L x

def deepHoles (L : Set E) : Set E := {x | IsDeepHole L x}

/-- Definition 2.3 of Bétermin–Petrache. -/
def SameSymmetries (L : Set E) (H : Set E) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, ∀ w ∈ H, ∀ z ∈ H, x ≠ y → w ≠ z →
    ∃ φ : L ≃ L, ∀ p : L, ‖(p : E) + x - y‖ = ‖(φ p : E) + w - z‖

/-! ### Basic facts -/

lemma nsq (v : E) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

lemma mem_span (p : E) : p ∈ bcc ↔ ∃ a b c : ℤ, p = (a : ℝ) • v₁ + (b : ℝ) • v₂ + (c : ℝ) • v₃ := by
  constructor
  · rintro (h | h)
    · obtain ⟨a, ha⟩ := h 0; obtain ⟨b, hb⟩ := h 1; obtain ⟨c, hc⟩ := h 2
      refine ⟨a - c, b - c, 2 * c, ?_⟩
      ext i; fin_cases i <;> simp [v₁, v₂, v₃, ha, hb, hc] <;> ring
    · obtain ⟨a, ha⟩ := h 0; obtain ⟨b, hb⟩ := h 1; obtain ⟨c, hc⟩ := h 2
      refine ⟨a - c, b - c, 2 * c + 1, ?_⟩
      ext i; fin_cases i <;> simp [v₁, v₂, v₃, ha, hb, hc] <;> ring
  · rintro ⟨a, b, c, rfl⟩
    rcases Int.even_or_odd c with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; intro i; fin_cases i
      · exact ⟨a + k, by simp [v₁, v₂, v₃, hk]; ring⟩
      · exact ⟨b + k, by simp [v₁, v₂, v₃, hk]; ring⟩
      · exact ⟨k, by simp [v₁, v₂, v₃, hk]; ring⟩
    · right; intro i; fin_cases i
      · exact ⟨a + k, by simp [v₁, v₂, v₃, hk]; ring⟩
      · exact ⟨b + k, by simp [v₁, v₂, v₃, hk]; ring⟩
      · exact ⟨k, by simp [v₁, v₂, v₃, hk]; ring⟩

lemma linIndep : LinearIndependent ℝ ![v₁, v₂, v₃] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrArg (fun v : E => v 0) hg
  have h1 := congrArg (fun v : E => v 1) hg
  have h2 := congrArg (fun v : E => v 2) hg
  simp [Fin.sum_univ_three, v₁, v₂, v₃] at h0 h1 h2
  fin_cases i <;> simp <;> linarith

lemma zero_mem : (0 : E) ∈ bcc := Or.inl fun i => ⟨0, by simp⟩

lemma add_mem {p q : E} (hp : p ∈ bcc) (hq : q ∈ bcc) : p + q ∈ bcc := by
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · left; intro i; obtain ⟨a, ha⟩ := hp i; obtain ⟨b, hb⟩ := hq i
    exact ⟨a + b, by simp [ha, hb]⟩
  · right; intro i; obtain ⟨a, ha⟩ := hp i; obtain ⟨b, hb⟩ := hq i
    exact ⟨a + b, by simp [ha, hb]; ring⟩
  · right; intro i; obtain ⟨a, ha⟩ := hp i; obtain ⟨b, hb⟩ := hq i
    exact ⟨a + b, by simp [ha, hb]; ring⟩
  · left; intro i; obtain ⟨a, ha⟩ := hp i; obtain ⟨b, hb⟩ := hq i
    exact ⟨a + b + 1, by simp [ha, hb]; ring⟩

lemma neg_mem {p : E} (hp : p ∈ bcc) : -p ∈ bcc := by
  rcases hp with hp | hp
  · left; intro i; obtain ⟨a, ha⟩ := hp i; exact ⟨-a, by simp [ha]⟩
  · right; intro i; obtain ⟨a, ha⟩ := hp i; exact ⟨-a - 1, by simp [ha]; ring⟩

lemma sub_mem {p q : E} (hp : p ∈ bcc) (hq : q ∈ bcc) : p - q ∈ bcc := by
  rw [sub_eq_add_neg]; exact add_mem hp (neg_mem hq)

instance : Nonempty bcc := ⟨⟨0, zero_mem⟩⟩

lemma int_cases (n : ℤ) : (n : ℝ) ≤ -1 ∨ 0 ≤ (n : ℝ) := by
  rcases le_or_gt n (-1) with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast (show (0 : ℤ) ≤ n by omega)

lemma int_cases3 (n : ℤ) : (n : ℝ) ≤ -1 ∨ (n : ℝ) = 0 ∨ 1 ≤ (n : ℝ) := by
  rcases lt_trichotomy n 0 with h | h | h
  · left; exact_mod_cast (show n ≤ -1 by omega)
  · right; left; simp [h]
  · right; right; exact_mod_cast (show (1 : ℤ) ≤ n by omega)

lemma int_ne_quarter (n : ℤ) (k : ℤ) (hk : k % 2 = 1) : (n : ℝ) ≠ k / 4 := by
  intro h
  have : ((4 * n : ℤ) : ℝ) = (k : ℝ) := by push_cast; linarith
  have := Int.cast_injective (α := ℝ) this
  omega

lemma int_ne_half (n : ℤ) (k : ℤ) (hk : k % 2 = 1) : (n : ℝ) ≠ k / 2 := by
  intro h
  have : ((2 * n : ℤ) : ℝ) = (k : ℝ) := by push_cast; linarith
  have := Int.cast_injective (α := ℝ) this
  omega

/-! ### Three deep holes and two difference vectors -/

def x₁ : E := !₂[1/2, 1/4, 0]
def x₂ : E := !₂[1/2, -1/4, 0]
def x₃ : E := !₂[0, 1/2, 1/4]

/-- Covering radius bound: every point is within `√(5/16)` of `bcc`. -/
lemma cover (y : E) : ∃ q ∈ bcc, ‖y - q‖ ^ 2 ≤ 5 / 16 := by
  set a : Fin 3 → ℤ := fun i => round (y i)
  set e : Fin 3 → ℝ := fun i => y i - a i
  have he : ∀ i, |e i| ≤ 1 / 2 := fun i => abs_sub_round (y i)
  set s : Fin 3 → ℝ := fun i => if 0 ≤ e i then 1 / 2 else -1 / 2
  have hs : ∀ i, (e i - s i) ^ 2 = (1 / 2 - |e i|) ^ 2 := by
    intro i; simp only [s]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.1 h)]; ring
  have key : ∀ t₀ t₁ t₂ : ℝ, 0 ≤ t₀ → 0 ≤ t₁ → 0 ≤ t₂ → t₀ ≤ 1/2 → t₁ ≤ 1/2 → t₂ ≤ 1/2 →
      t₀ + t₁ + t₂ ≤ 3/4 → t₀ ^ 2 + t₁ ^ 2 + t₂ ^ 2 ≤ 5 / 16 := by
    intro a b c ha hb hc ha' hb' hc' hs
    nlinarith [mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc,
      mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb'),
      mul_nonneg (sub_nonneg.2 hb') (sub_nonneg.2 hc'), mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hc'),
      mul_nonneg (sub_nonneg.2 hs) ha, mul_nonneg (sub_nonneg.2 hs) hb, mul_nonneg (sub_nonneg.2 hs) hc,
      mul_nonneg (sub_nonneg.2 ha') ha, mul_nonneg (sub_nonneg.2 hb') hb, mul_nonneg (sub_nonneg.2 hc') hc]
  have h0 := he 0; have h1 := he 1; have h2 := he 2
  have p0 := abs_nonneg (e 0); have p1 := abs_nonneg (e 1); have p2 := abs_nonneg (e 2)
  by_cases hsum : |e 0| + |e 1| + |e 2| ≤ 3 / 4
  · refine ⟨!₂[(a 0 : ℝ), a 1, a 2], Or.inl ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨a 0, by simp⟩
      · exact ⟨a 1, by simp⟩
      · exact ⟨a 2, by simp⟩
    · rw [nsq]
      have := key _ _ _ p0 p1 p2 h0 h1 h2 hsum
      simp only [sq_abs] at this
      simpa [e] using this
  · push Not at hsum
    refine ⟨!₂[(a 0 : ℝ) + s 0, a 1 + s 1, a 2 + s 2], Or.inr ?_, ?_⟩
    · intro i
      have : ∀ j : Fin 3, ∃ n : ℤ, (a j : ℝ) + s j = n + 1/2 := by
        intro j; simp only [s]; split_ifs
        · exact ⟨a j, by ring⟩
        · exact ⟨a j - 1, by push_cast; ring⟩
      fin_cases i
      · obtain ⟨n, hn⟩ := this 0; exact ⟨n, by simp [hn]⟩
      · obtain ⟨n, hn⟩ := this 1; exact ⟨n, by simp [hn]⟩
      · obtain ⟨n, hn⟩ := this 2; exact ⟨n, by simp [hn]⟩
    · rw [nsq]
      have := key (1/2 - |e 0|) (1/2 - |e 1|) (1/2 - |e 2|) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      have e0 := hs 0; have e1 := hs 1; have e2 := hs 2
      have q0 : (y - !₂[(a 0 : ℝ) + s 0, a 1 + s 1, a 2 + s 2]) 0 = e 0 - s 0 := by
        simp [e]; ring
      have q1 : (y - !₂[(a 0 : ℝ) + s 0, a 1 + s 1, a 2 + s 2]) 1 = e 1 - s 1 := by
        simp [e]; ring
      have q2 : (y - !₂[(a 0 : ℝ) + s 0, a 1 + s 1, a 2 + s 2]) 2 = e 2 - s 2 := by
        simp [e]; ring
      rw [q0, q1, q2, e0, e1, e2]; exact this

lemma sq1 (n : ℤ) : 1 / 4 ≤ ((n : ℝ) - 1 / 2) ^ 2 := by
  rcases int_cases3 n with h | h | h <;> nlinarith
lemma sq2 (n : ℤ) : 1 / 16 ≤ ((n : ℝ) - 1 / 4) ^ 2 := by
  rcases int_cases3 n with h | h | h <;> nlinarith
lemma sq3 (n : ℤ) : 1 / 16 ≤ ((n : ℝ) + 1 / 4) ^ 2 := by
  rcases int_cases3 n with h | h | h <;> nlinarith

/-- Each of `x₁, x₂, x₃` is at distance at least `√(5/16)` from every lattice point. -/
lemma far (x : E) (hx : x = x₁ ∨ x = x₂ ∨ x = x₃) (q : E) (hq : q ∈ bcc) :
    5 / 16 ≤ ‖x - q‖ ^ 2 := by
  rw [nsq]
  rcases hq with hq | hq <;>
  · obtain ⟨a, ha⟩ := hq 0; obtain ⟨b, hb⟩ := hq 1; obtain ⟨c, hc⟩ := hq 2
    have := sq1 a; have := sq1 b; have := sq1 c; have := sq2 a; have := sq2 b; have := sq2 c
    have := sq3 a; have := sq3 b; have := sq3 c
    have := sq1 (a + 1); have := sq1 (b + 1); have := sq1 (c + 1)
    have := sq_nonneg (a : ℝ); have := sq_nonneg (b : ℝ); have := sq_nonneg (c : ℝ)
    push_cast at *
    rcases hx with rfl | rfl | rfl <;> simp [x₁, x₂, x₃, ha, hb, hc] <;> nlinarith

lemma bdd (y : E) : BddBelow (Set.range fun q : bcc => dist y (q : E)) :=
  ⟨0, by rintro _ ⟨q, rfl⟩; exact dist_nonneg⟩

lemma dist_eq_sqrt (u v : E) : dist u v = Real.sqrt (‖u - v‖ ^ 2) := by
  rw [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]

lemma isDeepHole (x : E) (hx : x = x₁ ∨ x = x₂ ∨ x = x₃) : IsDeepHole bcc x := by
  intro y
  obtain ⟨q, hq, hd⟩ := cover y
  calc distL bcc y ≤ dist y q := ciInf_le (bdd y) ⟨q, hq⟩
    _ ≤ Real.sqrt (5 / 16) := by rw [dist_eq_sqrt]; exact Real.sqrt_le_sqrt hd
    _ ≤ distL bcc x := le_ciInf fun q => by
        rw [dist_eq_sqrt]; exact Real.sqrt_le_sqrt (far x hx q q.2)

/-- The covering radius of `bcc` is `√5/4`: the deep holes are exactly at that distance. -/
lemma distL_x₁ : distL bcc x₁ = Real.sqrt (5 / 16) := by
  apply le_antisymm
  · obtain ⟨q, hq, hd⟩ := cover x₁
    calc distL bcc x₁ ≤ dist x₁ q := ciInf_le (bdd x₁) ⟨q, hq⟩
      _ ≤ _ := by rw [dist_eq_sqrt]; exact Real.sqrt_le_sqrt hd
  · exact le_ciInf fun q => by
      rw [dist_eq_sqrt]; exact Real.sqrt_le_sqrt (far x₁ (Or.inl rfl) q q.2)

def D₁ : E := !₂[0, 1/2, 0]
def D₂ : E := !₂[1/2, -1/4, -1/4]

lemma D₁_not_mem : D₁ ∉ bcc := by
  rintro (h | h)
  · obtain ⟨n, hn⟩ := h 1
    exact int_ne_half n 1 (by norm_num) (by simp [D₁] at hn; push_cast; linarith)
  · obtain ⟨n, hn⟩ := h 0
    exact int_ne_half n (-1) (by norm_num) (by simp [D₁] at hn; push_cast; linarith)

lemma D₂_not_mem : D₂ ∉ bcc := by
  rintro (h | h)
  · obtain ⟨n, hn⟩ := h 1
    exact int_ne_quarter n (-1) (by norm_num) (by simp [D₂] at hn; push_cast; linarith)
  · obtain ⟨n, hn⟩ := h 1
    exact int_ne_quarter n (-3) (by norm_num) (by simp [D₂] at hn; push_cast; linarith)

/-- Every translate `q + D₁`, `q ∈ bcc`, has squared length at least `1/4`. -/
lemma D₁_far (q : E) (hq : q ∈ bcc) : 1 / 4 ≤ ‖q + D₁‖ ^ 2 := by
  rw [nsq]
  rcases hq with hq | hq <;>
  · obtain ⟨a, ha⟩ := hq 0; obtain ⟨b, hb⟩ := hq 1; obtain ⟨c, hc⟩ := hq 2
    have := sq1 (a + 1); have := sq1 (b + 1); have := sq1 (c + 1)
    have := sq_nonneg (a : ℝ); have := sq_nonneg (b : ℝ); have := sq_nonneg (c : ℝ)
    have := sq_nonneg ((b : ℝ) + 1)
    push_cast at *
    simp [D₁, ha, hb, hc]
    nlinarith

/-- The general statement: any `H` containing a representative of each of the three
deep-hole classes `x₁ + bcc`, `x₂ + bcc`, `x₃ + bcc` fails Definition 2.3. -/
theorem not_sameSymmetries (H : Set E) (l₁ l₂ l₃ : E) (h₁ : l₁ ∈ bcc) (h₂ : l₂ ∈ bcc)
    (h₃ : l₃ ∈ bcc) (m₁ : x₁ + l₁ ∈ H) (m₂ : x₂ + l₂ ∈ H) (m₃ : x₃ + l₃ ∈ H) :
    ¬ SameSymmetries bcc H := by
  intro hS
  have e13 : x₁ - x₃ = D₂ := by ext i; fin_cases i <;> simp [x₁, x₃, D₂] <;> norm_num
  have e12 : x₁ - x₂ = D₁ := by ext i; fin_cases i <;> simp [x₁, x₂, D₁] <;> norm_num
  have ne13 : x₁ + l₁ ≠ x₃ + l₃ := by
    intro h; apply D₂_not_mem
    have : D₂ = l₃ - l₁ := by
      rw [← e13]
      calc x₁ - x₃ = (x₁ + l₁) - (x₃ + l₁) := by abel
        _ = (x₃ + l₃) - (x₃ + l₁) := by rw [h]
        _ = l₃ - l₁ := by abel
    rw [this]; exact sub_mem h₃ h₁
  have ne12 : x₁ + l₁ ≠ x₂ + l₂ := by
    intro h; apply D₁_not_mem
    have : D₁ = l₂ - l₁ := by
      rw [← e12]
      calc x₁ - x₂ = (x₁ + l₁) - (x₂ + l₁) := by abel
        _ = (x₂ + l₂) - (x₂ + l₁) := by rw [h]
        _ = l₂ - l₁ := by abel
    rw [this]; exact sub_mem h₂ h₁
  obtain ⟨φ, hφ⟩ := hS _ m₁ _ m₃ _ m₁ _ m₂ ne13 ne12
  set p₀ : E := !₂[-1/2, 1/2, 1/2]
  have hp₀ : p₀ ∈ bcc := Or.inr fun i => by
    fin_cases i
    · exact ⟨-1, by simp [p₀]; norm_num⟩
    · exact ⟨0, by simp [p₀]⟩
    · exact ⟨0, by simp [p₀]⟩
  have hp : p₀ - (l₁ - l₃) ∈ bcc := sub_mem hp₀ (sub_mem h₁ h₃)
  have h := hφ ⟨_, hp⟩
  have lhs : p₀ - (l₁ - l₃) + (x₁ + l₁) - (x₃ + l₃) = p₀ + D₂ := by
    rw [← e13]; abel
  set q : E := (φ ⟨_, hp⟩ : E)
  have hq : q ∈ bcc := (φ ⟨_, hp⟩).2
  have rhs : q + (x₁ + l₁) - (x₂ + l₂) = (q + (l₁ - l₂)) + D₁ := by
    rw [← e12]; abel
  rw [lhs, rhs] at h
  have h2 : ‖p₀ + D₂‖ ^ 2 = ‖q + (l₁ - l₂) + D₁‖ ^ 2 := by rw [h]
  have hl : ‖p₀ + D₂‖ ^ 2 = 1 / 8 := by
    rw [nsq]; simp [p₀, D₂]; norm_num
  have hr := D₁_far (q + (l₁ - l₂)) (add_mem hq (sub_mem h₁ h₂))
  linarith

/-- `H` is a set of representatives of the deep holes of `L`: every point of `H` is a deep hole
and every deep hole differs from some point of `H` by a lattice vector. -/
def IsHoleRepresentatives (L H : Set E) : Prop :=
  (∀ x ∈ H, IsDeepHole L x) ∧ ∀ d, IsDeepHole L d → ∃ x ∈ H, d - x ∈ L

/-- **Answer to Question 2.11 (Bétermin–Petrache): no.** No set of representatives of the
deep holes of the body-centred cubic lattice (with or without extra points such as the origin)
has the same symmetries as the lattice. -/
theorem representatives_not_sameSymmetries (H : Set E) (hH : IsHoleRepresentatives bcc H) :
    ¬ SameSymmetries bcc H := by
  obtain ⟨h₁, m₁, d₁⟩ := hH.2 x₁ (isDeepHole x₁ (Or.inl rfl))
  obtain ⟨h₂, m₂, d₂⟩ := hH.2 x₂ (isDeepHole x₂ (Or.inr (Or.inl rfl)))
  obtain ⟨h₃, m₃, d₃⟩ := hH.2 x₃ (isDeepHole x₃ (Or.inr (Or.inr rfl)))
  refine not_sameSymmetries H (h₁ - x₁) (h₂ - x₂) (h₃ - x₃) ?_ ?_ ?_ ?_ ?_ ?_
  · simpa using neg_mem d₁
  · simpa using neg_mem d₂
  · simpa using neg_mem d₃
  · simpa using m₁
  · simpa using m₂
  · simpa using m₃

/-- The literal reading (`H` = all deep holes, an infinite set); close to trivial, see header. -/
theorem deepHoles_not_sameSymmetries : ¬ SameSymmetries bcc (deepHoles bcc) :=
  not_sameSymmetries _ 0 0 0 zero_mem zero_mem zero_mem
    (by rw [add_zero]; exact isDeepHole x₁ (Or.inl rfl))
    (by rw [add_zero]; exact isDeepHole x₂ (Or.inr (Or.inl rfl)))
    (by rw [add_zero]; exact isDeepHole x₃ (Or.inr (Or.inr rfl)))

/-- The same with the origin added to `H` (the reading of Definition 2.10). -/
theorem deepHoles_union_origin_not_sameSymmetries :
    ¬ SameSymmetries bcc (deepHoles bcc ∪ {0}) :=
  not_sameSymmetries _ 0 0 0 zero_mem zero_mem zero_mem
    (Or.inl (by rw [add_zero]; exact isDeepHole x₁ (Or.inl rfl)))
    (Or.inl (by rw [add_zero]; exact isDeepHole x₂ (Or.inr (Or.inl rfl))))
    (Or.inl (by rw [add_zero]; exact isDeepHole x₃ (Or.inr (Or.inr rfl))))

end Bcc

#print axioms Bcc.representatives_not_sameSymmetries
#print axioms Bcc.deepHoles_not_sameSymmetries
#print axioms Bcc.not_sameSymmetries
#print axioms Bcc.deepHoles_union_origin_not_sameSymmetries
#print axioms Bcc.mem_span
#print axioms Bcc.linIndep
#print axioms Bcc.distL_x₁
