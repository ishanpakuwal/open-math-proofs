import Mathlib

/-!
# Regular weighted bipartite graphs with exponentially large denominators

**AI-assisted proof (Claude).**

Chudnovsky, Hompe, Scott, Seymour, Spirkl, *Concatenating bipartite graphs*
(Electron. J. Combin. 29 (2022) P2.47; arXiv 1902.10878), Section "Peaceful coexistence":
a weighted graph is `x`-regular via `(A, B)` if `|A| = |B|`, all weights are positive, the
`0,1` adjacency matrix between `A` and `B` is nonsingular, the weights on each side sum to `1`,
and every vertex has neighbourhood weight exactly `x`.  Its order is `|A|`.
The authors write: "We do not know whether there are weighted bipartite graphs with order `n`
that are `p/q`-regular (in lowest terms), where `q` is exponentially large in `n`."

We show: for every `n ≥ 1` there is an `F n / F (n+1)`-regular weighted bipartite graph of
order `n` (Fibonacci numbers, coprime), and `2 ^ (n / 2) ≤ F (n+1)`.

A graph is encoded by its `A × B` adjacency matrix `M` (rows `A`, columns `B`), weights
`a : A → ℚ`, `b : B → ℚ`; we index both sides by the same type.
-/

open Matrix BigOperators Finset

namespace WBG

/-- `x`-regular weighted bipartite graph with biadjacency matrix `M` and weights `a`, `b`. -/
structure IsReg {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℚ) (x : ℚ) (a b : α → ℚ) : Prop where
  zo : ∀ i j, M i j = 0 ∨ M i j = 1
  nonsing : M.det ≠ 0
  apos : ∀ i, 0 < a i
  bpos : ∀ j, 0 < b j
  asum : ∑ i, a i = 1
  bsum : ∑ j, b j = 1
  row : ∀ i, ∑ j, M i j * b j = x
  col : ∀ j, ∑ i, M i j * a i = x

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The step: complement the biadjacency matrix and add one vertex on each side, joined to
the whole opposite old side. -/
def stepM (M : Matrix α α ℚ) : Matrix (Option α) (Option α) ℚ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some i, some j => 1 - M i j

def stepW (x : ℚ) (w : α → ℚ) : Option α → ℚ
  | none => x / (1 + x)
  | some j => w j / (1 + x)

omit [DecidableEq α] in
theorem sum_option (f : Option α → ℚ) : ∑ o, f o = f none + ∑ j, f (some j) :=
  Fintype.sum_option f

theorem step {M : Matrix α α ℚ} {x : ℚ} {a b : α → ℚ} (hx : 0 < x) (h : IsReg M x a b) :
    IsReg (stepM M) (1 / (1 + x)) (stepW x a) (stepW x b) := by
  have h1x : (0 : ℚ) < 1 + x := by linarith
  have h1x' : (1 + x) ≠ 0 := h1x.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | j) <;> simp [stepM]
    rcases h.zo i j with e | e <;> simp [e]
  · -- nonsingular: trivial kernel
    rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨d, hd0, hd⟩
    apply hd0
    have hnone : ∑ j, d (some j) = 0 := by
      have := congrFun hd none
      simpa [Matrix.mulVec, dotProduct, sum_option, stepM] using this
    have hsome : ∀ i, ∑ j, M i j * d (some j) = d none := by
      intro i
      have := congrFun hd (some i)
      simp only [Matrix.mulVec, dotProduct, sum_option, stepM, Pi.zero_apply] at this
      have e2 : ∑ j, (1 - M i j) * d (some j) = ∑ j, d (some j) - ∑ j, M i j * d (some j) := by
        rw [← Finset.sum_sub_distrib]; congr 1; ext j; ring
      rw [e2, hnone] at this
      linarith
    -- M (d ∘ some) = M (d none / x • b)
    have hinj : ∀ v : α → ℚ, M *ᵥ v = 0 → v = 0 := by
      intro v hv
      by_contra hne
      exact h.nonsing ((Matrix.exists_mulVec_eq_zero_iff).1 ⟨v, hne, hv⟩)
    have heq : (fun j => d (some j)) = fun j => d none / x * b j := by
      have := hinj (fun j => d (some j) - d none / x * b j) (by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_sub]
        rw [Finset.sum_sub_distrib, hsome i]
        have : ∑ j, M i j * (d none / x * b j) = d none / x * ∑ j, M i j * b j := by
          rw [Finset.mul_sum]; congr 1; ext j; ring
        rw [this, h.row i]; field_simp; ring)
      funext j; have := congrFun this j; simp at this; linarith
    have hdn : d none = 0 := by
      have := hnone
      rw [show ∑ j, d (some j) = ∑ j, d none / x * b j from by
        rw [← heq]] at this
      rw [← Finset.mul_sum, h.bsum, mul_one] at this
      rcases div_eq_zero_iff.1 this with e | e
      · exact e
      · exact absurd e hx.ne'
    funext o; cases o with
    | none => simpa using hdn
    | some j => have := congrFun heq j; rw [this, hdn]; simp
  · rintro (_ | i)
    · exact div_pos hx h1x
    · exact div_pos (h.apos i) h1x
  · rintro (_ | i)
    · exact div_pos hx h1x
    · exact div_pos (h.bpos i) h1x
  · rw [sum_option]; simp only [stepW]; rw [← Finset.sum_div, h.asum]; field_simp; ring
  · rw [sum_option]; simp only [stepW]; rw [← Finset.sum_div, h.bsum]; field_simp; ring
  · rintro (_ | i)
    · rw [sum_option]; simp only [stepM, stepW, zero_mul, one_mul, zero_add]
      rw [← Finset.sum_div, h.bsum]
    · rw [sum_option]; simp only [stepM, stepW, one_mul]
      have : ∑ j, (1 - M i j) * (b j / (1 + x)) =
          (∑ j, b j - ∑ j, M i j * b j) / (1 + x) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]; congr 1; ext j; ring
      rw [this, h.bsum, h.row i]; field_simp; ring
  · rintro (_ | j)
    · rw [sum_option]; simp only [stepM, stepW, zero_mul, one_mul, zero_add]
      rw [← Finset.sum_div, h.asum]
    · rw [sum_option]; simp only [stepM, stepW, one_mul]
      have : ∑ i, (1 - M i j) * (a i / (1 + x)) =
          (∑ i, a i - ∑ i, M i j * a i) / (1 + x) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]; congr 1; ext i; ring
      rw [this, h.asum, h.col j]; field_simp; ring

/-- For every `n ≥ 1` there is an `F n / F (n+1)`-regular weighted bipartite graph of order
`n`. -/
theorem exists_fib (n : ℕ) : ∃ (α : Type) (i1 : Fintype α) (i2 : DecidableEq α),
    @Fintype.card α i1 = n + 1 ∧ ∃ (M : Matrix α α ℚ) (a b : α → ℚ),
      @IsReg α i1 i2 M ((Nat.fib (n + 1) : ℚ) / Nat.fib (n + 2)) a b := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, rfl, fun _ _ => 1,
      fun _ => 1, fun _ => 1, ?_⟩
    refine ⟨fun _ _ => Or.inr rfl, ?_, fun _ => one_pos, fun _ => one_pos, by simp, by simp,
      fun _ => by simp, fun _ => by simp⟩
    rw [Matrix.det_unique (fun _ _ => (1 : ℚ) : Matrix Unit Unit ℚ)]; norm_num
  | succ n ih =>
    obtain ⟨α, i1, i2, hc, M, a, b, h⟩ := ih
    have hf1 : (0 : ℚ) < Nat.fib (n + 1) := by exact_mod_cast Nat.fib_pos.2 (by omega)
    have hf2 : (0 : ℚ) < Nat.fib (n + 2) := by exact_mod_cast Nat.fib_pos.2 (by omega)
    have hx : (0 : ℚ) < (Nat.fib (n + 1) : ℚ) / Nat.fib (n + 2) := div_pos hf1 hf2
    refine ⟨Option α, inferInstance, inferInstance, by simp [hc], stepM M,
      stepW ((Nat.fib (n + 1) : ℚ) / Nat.fib (n + 2)) a,
      stepW ((Nat.fib (n + 1) : ℚ) / Nat.fib (n + 2)) b, ?_⟩
    have e : (Nat.fib (n + 1 + 1) : ℚ) / Nat.fib (n + 1 + 2) =
        1 / (1 + (Nat.fib (n + 1) : ℚ) / Nat.fib (n + 2)) := by
      have : (Nat.fib (n + 3) : ℚ) = Nat.fib (n + 2) + Nat.fib (n + 1) := by
        rw [show n + 3 = (n + 1) + 2 by ring, Nat.fib_add_two]; push_cast; ring
      rw [show n + 1 + 1 = n + 2 by ring, show n + 1 + 2 = n + 3 by ring, this]
      field_simp
    rw [e]; exact step hx h

theorem fib_exp (n : ℕ) : 2 ^ (n / 2) ≤ Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · have h := ih n (by omega)
      have : (n + 2) / 2 = n / 2 + 1 := by omega
      rw [this, pow_succ, show n + 2 + 1 = (n + 1) + 2 by ring, Nat.fib_add_two]
      have : Nat.fib (n + 1) ≤ Nat.fib (n + 1 + 1) := Nat.fib_mono (by omega)
      omega

/-- **Answer (yes).**  For every order `m ≥ 1` there is a `p/q`-regular weighted bipartite
graph of order `m`, with `p/q = F m / F (m+1)` in lowest terms and `q = F (m+1) ≥ 2 ^ ((m-1)/2)`,
exponential in `m`. -/
theorem exponential_denominator (m : ℕ) (hm : 1 ≤ m) :
    ∃ (α : Type) (i1 : Fintype α) (i2 : DecidableEq α), @Fintype.card α i1 = m ∧
      ∃ (M : Matrix α α ℚ) (a b : α → ℚ) (p q : ℕ),
        @IsReg α i1 i2 M ((p : ℚ) / q) a b ∧ Nat.Coprime p q ∧ 2 ^ ((m - 1) / 2) ≤ q := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨α, i1, i2, hc, M, a, b, h⟩ := exists_fib n
  refine ⟨α, i1, i2, hc, M, a, b, Nat.fib (n + 1), Nat.fib (n + 2), h,
    Nat.fib_coprime_fib_succ (n + 1), ?_⟩
  simpa using fib_exp (n + 1) |>.trans' (Nat.pow_le_pow_right (by norm_num) (by omega))

end WBG

#print axioms WBG.exponential_denominator
