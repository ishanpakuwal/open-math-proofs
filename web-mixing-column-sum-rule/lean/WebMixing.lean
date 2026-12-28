/-
AI-assisted proof (Claude)

The weighted column sum rule for web mixing matrices, conjectured by Gardi, Smillie and White,
"On the renormalization of multiparton webs", arXiv:1108.1357, JHEP 09 (2011) 114, eq. (5.1).

Main statements
* `WebMixing.sum_s_mul_f`                    ∑_D s(D) f(D,E,k) = surj(n,k) s(E)
* `WebMixing.weighted_column_sum`            ∑_D s(D) R(D,E) = 0 for n ≥ 2 labelled pieces
* `WebMixing.weighted_column_sum_unlabelled` the same when identical pieces are not distinguished

Lean 4.36.0, Mathlib v4.36.0.
-/
import Mathlib
open Finset
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace WebMixing

/-! ## Definitions (Gardi, Smillie, White, arXiv:1108.1357; Dukes, Gardi, Steingrímsson, White,
arXiv:1301.6576) -/

variable {V L B : Type*} [Fintype V] [Fintype B]

/-- A web diagram.  `V` is the set of attachments of gluons to Wilson lines, `line v` is the Wilson
line of the attachment `v`, and `blk v` is the connected subdiagram (with the Wilson lines removed)
to which it belongs.  A diagram is an ordering of the attachments on each line;
`D.rel v w` says that `v` and `w` are on the same line and `v` is closer to the origin. -/
@[ext] structure Diagram (line : V → L) where
  rel : V → V → Prop
  same : ∀ v w, rel v w → line v = line w
  irrefl : ∀ v, ¬ rel v v
  trans : ∀ u v w, rel u v → rel v w → rel u w
  total : ∀ v w, line v = line w → v ≠ w → rel v w ∨ rel w v

/-- A total order on the set of connected subdiagrams. -/
@[ext] structure Order (B : Type*) where
  lt : B → B → Prop
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ a b c, lt a b → lt b c → lt a c
  total : ∀ a b, a ≠ b → lt a b ∨ lt b a

noncomputable instance (line : V → L) : Fintype (Diagram line) :=
  Fintype.ofInjective (fun D => D.rel) (fun D E h => Diagram.ext h)
noncomputable instance : Fintype (Order B) :=
  Fintype.ofInjective (fun D => D.lt) (fun D E h => Order.ext h)

variable {line : V → L} (blk : V → B)

/-- The connected subdiagrams of `D` can be shrunk to the origin one by one in the order `p`:
whenever two different subdiagrams meet on a line, the one shrunk first is closer to the origin. -/
def Shrinks (p : Order B) (D : Diagram line) : Prop :=
  ∀ v w, D.rel v w → blk v ≠ blk w → p.lt (blk v) (blk w)

/-- `s(D)`: the number of ways of shrinking the connected subdiagrams of `D` to the origin one after
the other.  It is `0` if `D` is not maximally reducible. -/
noncomputable def s (D : Diagram line) : ℕ := Fintype.card {p : Order B // Shrinks blk p D}

/-- The reconstruction of `D` from a colouring `c` of its connected subdiagrams: colour classes are
stacked in the order of the colours, keeping the order of `D` inside each class. -/
def recon {k : ℕ} (D : Diagram line) (c : B → Fin k) : Diagram line where
  rel v w := line v = line w ∧ (c (blk v) < c (blk w) ∨ (c (blk v) = c (blk w) ∧ D.rel v w))
  same v w h := h.1
  irrefl v h := by
    rcases h.2 with h | h
    · exact lt_irrefl _ h
    · exact D.irrefl v h.2
  trans u v w h h' := by
    refine ⟨h.1.trans h'.1, ?_⟩
    rcases h.2 with a | a <;> rcases h'.2 with b | b
    · exact Or.inl (a.trans b)
    · exact Or.inl (b.1 ▸ a)
    · exact Or.inl (a.1 ▸ b)
    · exact Or.inr ⟨a.1.trans b.1, D.trans _ _ _ a.2 b.2⟩
  total v w h hne := by
    rcases lt_trichotomy (c (blk v)) (c (blk w)) with a | a | a
    · exact Or.inl ⟨h, Or.inl a⟩
    · rcases D.total v w h hne with b | b
      · exact Or.inl ⟨h, Or.inr ⟨a, b⟩⟩
      · exact Or.inr ⟨h.symm, Or.inr ⟨a.symm, b⟩⟩
    · exact Or.inr ⟨h.symm, Or.inl a⟩

/-- `f(D,E,k)`: the number of colourings of `D` with exactly `k` colours that reconstruct `E`. -/
noncomputable def f (D E : Diagram line) (k : ℕ) : ℕ :=
  Fintype.card {c : B → Fin k // Function.Surjective c ∧ recon blk D c = E}

/-- The web mixing matrix `R(D,E) = ∑ₖ (-1)^(k-1)/k f(D,E,k)`. -/
noncomputable def R (D E : Diagram line) : ℚ :=
  ∑ k ∈ Icc 1 (Fintype.card B), (-1) ^ (k - 1) / (k : ℚ) * f blk D E k

/-! ## Colour refinement of orders -/

/-- compare colours first, then `p` -/
def lex {k : ℕ} (c : B → Fin k) (p : Order B) : Order B where
  lt a b := c a < c b ∨ (c a = c b ∧ p.lt a b)
  irrefl a h := by
    rcases h with h | h
    · exact lt_irrefl _ h
    · exact p.irrefl a h.2
  trans u v w h h' := by
    rcases h with a | a <;> rcases h' with b | b
    · exact Or.inl (a.trans b)
    · exact Or.inl (b.1 ▸ a)
    · exact Or.inl (a.1 ▸ b)
    · exact Or.inr ⟨a.1.trans b.1, p.trans _ _ _ a.2 b.2⟩
  total v w hne := by
    rcases lt_trichotomy (c v) (c w) with a | a | a
    · exact Or.inl (Or.inl a)
    · rcases p.total v w hne with b | b
      · exact Or.inl (Or.inr ⟨a, b⟩)
      · exact Or.inr (Or.inr ⟨a.symm, b⟩)
    · exact Or.inr (Or.inl a)

lemma Order.asymm (p : Order B) {a b : B} (h : p.lt a b) : ¬ p.lt b a :=
  fun h' => p.irrefl _ (p.trans _ _ _ h h')
lemma Diagram.asymm (D : Diagram line) {a b : V} (h : D.rel a b) : ¬ D.rel b a :=
  fun h' => D.irrefl _ (D.trans _ _ _ h h')

/-- the diagram with subdiagrams stacked in the order `p`, each with the internal order of `E` -/
def stack (E : Diagram line) (p : Order B) : Diagram line where
  rel v w := line v = line w ∧ (p.lt (blk v) (blk w) ∨ (blk v = blk w ∧ E.rel v w))
  same v w h := h.1
  irrefl v h := by
    rcases h.2 with h | h
    · exact p.irrefl _ h
    · exact E.irrefl v h.2
  trans u v w h h' := by
    refine ⟨h.1.trans h'.1, ?_⟩
    rcases h.2 with a | a <;> rcases h'.2 with b | b
    · exact Or.inl (p.trans _ _ _ a b)
    · exact Or.inl (b.1 ▸ a)
    · exact Or.inl (a.1 ▸ b)
    · exact Or.inr ⟨a.1.trans b.1, E.trans _ _ _ a.2 b.2⟩
  total v w h hne := by
    by_cases hb : blk v = blk w
    · rcases E.total v w h hne with b | b
      · exact Or.inl ⟨h, Or.inr ⟨hb, b⟩⟩
      · exact Or.inr ⟨h.symm, Or.inr ⟨hb.symm, b⟩⟩
    · rcases p.total _ _ hb with b | b
      · exact Or.inl ⟨h, Or.inl b⟩
      · exact Or.inr ⟨h.symm, Or.inl b⟩

lemma shrinks_stack (E : Diagram line) (p : Order B) : Shrinks blk p (stack blk E p) := by
  rintro v w ⟨-, h | h⟩ hne
  · exact h
  · exact absurd h.1 hne

/-- a diagram contained in another one is equal to it -/
lemma Diagram.eq_of_le {D E : Diagram line} (h : ∀ v w, D.rel v w → E.rel v w) : D = E := by
  apply Diagram.ext; funext v w; apply propext
  refine ⟨h v w, fun hE => ?_⟩
  have hne : v ≠ w := by rintro rfl; exact E.irrefl _ hE
  rcases D.total v w (E.same _ _ hE) hne with a | a
  · exact a
  · exact absurd (h _ _ a) (E.asymm hE)

/-- The key equivalence: `D` shrinks in the order `p` and `c` reconstructs `E` from `D`
iff `D` is the stack of `E` along `p` and `E` shrinks in the refined order. -/
lemma key {k : ℕ} (D E : Diagram line) (p : Order B) (c : B → Fin k) :
    (Shrinks blk p D ∧ recon blk D c = E) ↔ (D = stack blk E p ∧ Shrinks blk (lex c p) E) := by
  constructor
  · rintro ⟨h1, rfl⟩
    refine ⟨Diagram.eq_of_le fun v w h => ⟨D.same _ _ h, ?_⟩, ?_⟩
    · by_cases hb : blk v = blk w
      · exact Or.inr ⟨hb, D.same _ _ h, Or.inr ⟨by rw [hb], h⟩⟩
      · exact Or.inl (h1 v w h hb)
    · rintro v w ⟨-, h | h⟩ hne
      · exact Or.inl h
      · exact Or.inr ⟨h.1, h1 _ _ h.2 hne⟩
  · rintro ⟨rfl, h2⟩
    refine ⟨shrinks_stack blk E p, ?_⟩
    symm
    apply Diagram.eq_of_le
    intro v w h
    refine ⟨E.same _ _ h, ?_⟩
    by_cases hb : blk v = blk w
    · exact Or.inr ⟨by rw [hb], E.same _ _ h, Or.inr ⟨hb, h⟩⟩
    · rcases h2 v w h hb with a | a
      · exact Or.inl a
      · exact Or.inr ⟨a.1, E.same _ _ h, Or.inl a.2⟩

/-! ## Relabelling: every order is hit equally often -/

/-- number of surjections `B → Fin k` -/
noncomputable def surj (B : Type*) [Fintype B] (k : ℕ) : ℕ :=
  Fintype.card {c : B → Fin k // Function.Surjective c}

/-- the pairs (order, surjective colouring) whose refinement is `p'` -/
abbrev Fib (k : ℕ) (p' : Order B) :=
  {x : Order B × (B → Fin k) // Function.Surjective x.2 ∧ lex x.2 x.1 = p'}

/-- transport of an order along a permutation -/
def Order.map (e : Equiv.Perm B) (p : Order B) : Order B where
  lt a b := p.lt (e a) (e b)
  irrefl a := p.irrefl _
  trans a b c := p.trans _ _ _
  total a b h := p.total _ _ (fun h' => h (e.injective h'))

lemma map_symm_map (e : Equiv.Perm B) (p : Order B) : (p.map e).map e.symm = p := by
  apply Order.ext; funext a b; simp [Order.map]
lemma map_map_symm (e : Equiv.Perm B) (p : Order B) : (p.map e.symm).map e = p := by
  apply Order.ext; funext a b; simp [Order.map]
lemma lex_map {k : ℕ} (e : Equiv.Perm B) (p : Order B) (c : B → Fin k) :
    lex (c ∘ e) (p.map e) = (lex c p).map e := rfl

noncomputable def fibEquiv (k : ℕ) (e : Equiv.Perm B) (p' : Order B) :
    Fib k p' ≃ Fib k (p'.map e) where
  toFun x := ⟨(x.1.1.map e, x.1.2 ∘ e), x.2.1.comp e.surjective, by
    rw [lex_map, x.2.2]⟩
  invFun x := ⟨(x.1.1.map e.symm, x.1.2 ∘ e.symm), x.2.1.comp e.symm.surjective, by
    rw [lex_map, x.2.2, map_symm_map]⟩
  left_inv x := by
    apply Subtype.ext; apply Prod.ext
    · exact map_symm_map e _
    · funext b; simp
  right_inv x := by
    apply Subtype.ext; apply Prod.ext
    · exact map_map_symm e _
    · funext b; simp

/-- number of elements below `b` -/
noncomputable def rank (p : Order B) (b : B) : ℕ := (univ.filter fun a => p.lt a b).card
lemma rank_lt (p : Order B) {a b : B} (h : p.lt a b) : rank p a < rank p b := by
  apply card_lt_card
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact p.trans _ _ _ hx h
  · have : a ∈ univ.filter fun x => p.lt x a := hsub (by simpa using h)
    exact p.irrefl a (by simpa using this)
lemma rank_iff (p : Order B) (a b : B) : p.lt a b ↔ rank p a < rank p b := by
  refine ⟨rank_lt p, fun h => ?_⟩
  by_cases hab : a = b
  · subst hab; exact absurd h (lt_irrefl _)
  · rcases p.total a b hab with h' | h'
    · exact h'
    · exact absurd (rank_lt p h') (by omega)
lemma rank_bound (p : Order B) (b : B) : rank p b < Fintype.card B := by
  apply card_lt_univ_of_notMem (x := b)
  simpa using p.irrefl b
lemma rank_bij (p : Order B) :
    Function.Bijective (fun b => (⟨rank p b, rank_bound p b⟩ : Fin (Fintype.card B))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => ?_, by simp⟩
  by_contra hab
  have h' : rank p a = rank p b := by simpa using h
  rcases p.total a b hab with h1 | h1
  · exact absurd (rank_lt p h1) (by omega)
  · exact absurd (rank_lt p h1) (by omega)

lemma exists_map (p p' : Order B) : ∃ e : Equiv.Perm B, p.map e = p' := by
  let φ := Equiv.ofBijective _ (rank_bij p)
  let ψ := Equiv.ofBijective _ (rank_bij p')
  refine ⟨ψ.trans φ.symm, ?_⟩
  have hr : ∀ a, rank p ((ψ.trans φ.symm) a) = rank p' a := by
    intro a
    have : φ ((ψ.trans φ.symm) a) = ψ a := by simp
    exact congrArg Fin.val this
  apply Order.ext; funext a b; apply propext
  change p.lt _ _ ↔ _
  rw [rank_iff, rank_iff p', hr, hr]

lemma card_fib (k : ℕ) (p' : Order B) : Fintype.card (Fib k p') = surj B k := by
  have hconst : ∀ p : Order B, Fintype.card (Fib k p) = Fintype.card (Fib k p') := by
    intro p
    obtain ⟨e, rfl⟩ := exists_map p p'
    exact Fintype.card_congr (fibEquiv k e p)
  have hsum : ∑ p : Order B, Fintype.card (Fib k p) = Fintype.card (Order B) * surj B k := by
    rw [← Fintype.card_sigma, surj, ← Fintype.card_prod]
    exact Fintype.card_congr
      { toFun := fun x => (x.2.1.1, ⟨x.2.1.2, x.2.2.1⟩)
        invFun := fun x => ⟨lex x.2.1 x.1, ⟨(x.1, x.2.1), x.2.2, rfl⟩⟩
        left_inv := by rintro ⟨p, ⟨⟨a, b⟩, h1, h2⟩⟩; subst h2; rfl
        right_inv := by rintro ⟨a, b, h⟩; rfl }
  simp only [hconst, sum_const, card_univ, smul_eq_mul] at hsum
  exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.2 ⟨p'⟩) hsum

/-- **Eigenvector theorem.** For every number of colours `k`,
`∑_D s(D) f(D,E,k) = (number of surjections onto k colours) * s(E)`. -/
theorem sum_s_mul_f (E : Diagram line) (k : ℕ) :
    ∑ D : Diagram line, s blk D * f blk D E k = surj B k * s blk E := by
  have h1 : ∀ D : Diagram line, s blk D * f blk D E k = Fintype.card
      {x : Order B × (B → Fin k) // Function.Surjective x.2 ∧
        (Shrinks blk x.1 D ∧ recon blk D x.2 = E)} := by
    intro D
    rw [s, f, ← Fintype.card_prod]
    exact Fintype.card_congr
      { toFun := fun x => ⟨(x.1.1, x.2.1), x.2.2.1, x.1.2, x.2.2.2⟩
        invFun := fun x => (⟨x.1.1, x.2.2.1⟩, ⟨x.1.2, x.2.1, x.2.2.2⟩)
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
  have h2 : surj B k * s blk E = Fintype.card (Σ p : {p : Order B // Shrinks blk p E}, Fib k p.1) := by
    rw [Fintype.card_sigma]; simp only [card_fib, sum_const, card_univ, smul_eq_mul]
    rw [s, mul_comm]
  simp only [h1]
  rw [h2, ← Fintype.card_sigma]
  exact Fintype.card_congr
    { toFun := fun x => ⟨⟨lex x.2.1.2 x.2.1.1, ((key blk _ _ _ _).1 x.2.2.2).2⟩, x.2.1, x.2.2.1, rfl⟩
      invFun := fun x => ⟨stack blk E x.2.1.1, x.2.1, x.2.2.1,
        (key blk _ _ _ _).2 ⟨rfl, by rw [x.2.2.2]; exact x.1.2⟩⟩
      left_inv := by
        rintro ⟨D, ⟨⟨p, c⟩, h1, h2⟩⟩
        obtain ⟨rfl, -⟩ := (key blk _ _ _ _).1 h2
        rfl
      right_inv := by
        rintro ⟨⟨p, hp⟩, ⟨⟨a, b⟩, h1, h2⟩⟩
        cases h2; rfl }

/-! ## Counting surjections -/

lemma pow_eq_sum_surj (k : ℕ) :
    k ^ Fintype.card B = ∑ j ∈ range (k + 1), k.choose j * surj B j := by
  have h1 : k ^ Fintype.card B = Fintype.card (B → Fin k) := by simp
  have h2 : ∀ t : Finset (Fin k),
      Fintype.card {c : B → Fin k // univ.image c = t} = surj B t.card := by
    intro t
    let e : t ≃ Fin t.card := t.equivFin
    refine Fintype.card_congr
      { toFun := fun c => ⟨fun b => e ⟨c.1 b, c.2.subset (mem_image_of_mem _ (mem_univ b))⟩, ?_⟩
        invFun := fun c => ⟨fun b => (e.symm (c.1 b)).1, ?_⟩
        left_inv := fun c => by apply Subtype.ext; funext b; simp
        right_inv := fun c => by apply Subtype.ext; funext b; simp }
    · intro y
      have hy : (e.symm y).1 ∈ univ.image c.1 := by rw [c.2]; exact (e.symm y).2
      obtain ⟨b, -, hb⟩ := mem_image.1 hy
      refine ⟨b, ?_⟩
      change e ⟨c.1 b, _⟩ = y
      have : (⟨c.1 b, c.2.subset (mem_image_of_mem _ (mem_univ b))⟩ : t) = e.symm y := Subtype.ext hb
      rw [this]; simp
    · ext y; simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨b, rfl⟩; exact (e.symm (c.1 b)).2
      · intro hy
        obtain ⟨b, hb⟩ := c.2 (e ⟨y, hy⟩)
        exact ⟨b, by rw [hb]; simp⟩
  have h3 : Fintype.card (B → Fin k) =
      ∑ t : Finset (Fin k), Fintype.card {c : B → Fin k // univ.image c = t} := by
    rw [← Fintype.card_sigma]
    exact (Fintype.card_congr (Equiv.sigmaFiberEquiv fun c : B → Fin k => univ.image c)).symm
  rw [h1, h3]; simp only [h2]
  have := Finset.sum_powerset_apply_card (fun j => surj B j) (x := (univ : Finset (Fin k)))
  simpa [Finset.powerset_univ, Finset.card_fin] using this

lemma surj_eq (k : ℕ) : surj B k = k.factorial * Nat.stirlingSecond (Fintype.card B) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h1 := pow_eq_sum_surj (B := B) k
    have h2 := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k (Fintype.card B)
    have h3 : k ^ Fintype.card B =
        ∑ j ∈ range (k + 1), k.choose j * (j.factorial * Nat.stirlingSecond (Fintype.card B) j) := by
      have hz : ∀ (N M : ℕ) (F : ℕ → ℕ), N ≤ M → (∀ j, N < j → F j = 0) →
          ∑ j ∈ range (N + 1), F j = ∑ j ∈ range (M + 1), F j := by
        intro N M F hNM hF
        apply sum_subset (range_mono (by omega))
        intro j _ hj; exact hF j (by simpa using hj)
      rw [h2, hz _ (Fintype.card B + k) _ (by omega)
        (fun j hj => by rw [Nat.stirlingSecond_eq_zero_of_lt hj, zero_mul]),
        hz k (Fintype.card B + k) _ (by omega)
        (fun j hj => by rw [Nat.choose_eq_zero_of_lt hj, zero_mul])]
      apply sum_congr rfl; intro j _
      rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    rw [h1, sum_range_succ, sum_range_succ] at h3
    have h4 : ∑ j ∈ range k, k.choose j * surj B j =
        ∑ j ∈ range k, k.choose j * (j.factorial * Nat.stirlingSecond (Fintype.card B) j) :=
      sum_congr rfl fun j hj => by rw [ih j (mem_range.1 hj)]
    rw [h4] at h3
    simpa using h3

lemma alt_sum (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Icc 1 n, (-1 : ℚ) ^ (k - 1) / k * (k.factorial * Nat.stirlingSecond n k : ℕ) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : ∀ N, ∑ k ∈ range N, (-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ) *
      ((k + 1).factorial * Nat.stirlingSecond (m + 1) (k + 1) : ℕ)
      = -((-1) ^ N * (N.factorial * Nat.stirlingSecond m N : ℕ)) := by
    intro N
    induction N with
    | zero =>
      obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
      simp
    | succ N ih =>
      rw [sum_range_succ, ih, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      push_cast
      have : (N : ℚ) + 1 ≠ 0 := by positivity
      field_simp
      ring
  have h2 := h (m + 1)
  rw [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self m)] at h2
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [mul_zero, Nat.cast_zero, neg_zero] at h2
  rw [← h2]
  apply sum_congr rfl
  intro k _
  rw [Nat.add_sub_cancel_left, Nat.add_comm 1 k]

/-- **The weighted column sum rule** (Gardi, Smillie, White 2011, eq. (5.1)):
`∑_D s(D) R(D,E) = 0` for every diagram `E` of a web with at least two connected subdiagrams. -/
theorem weighted_column_sum (hB : 2 ≤ Fintype.card B) (E : Diagram line) :
    ∑ D : Diagram line, (s blk D : ℚ) * R blk D E = 0 := by
  unfold R
  simp only [mul_sum]
  rw [sum_comm]
  have h : ∀ k : ℕ, ∑ D : Diagram line, (s blk D : ℚ) * ((-1) ^ (k - 1) / (k : ℚ) * f blk D E k)
      = (-1) ^ (k - 1) / (k : ℚ) * (k.factorial * Nat.stirlingSecond (Fintype.card B) k : ℕ)
        * s blk E := by
    intro k
    rw [← surj_eq, mul_assoc, ← Nat.cast_mul, ← sum_s_mul_f, Nat.cast_sum, mul_sum]
    apply sum_congr rfl; intro D _; push_cast; ring
  simp only [h]
  rw [← sum_mul, alt_sum _ hB, zero_mul]

/-! ## Identical gluons

In a web, connected subdiagrams of the same kind that join the same lines are not distinguished.
Let a finite group `G` act on the attachments and on the subdiagrams by relabellings which keep the
Wilson lines.  Diagrams of the web are then orbits of labelled diagrams. -/

section Unlabelled
variable {G : Type*} [Group G] [Fintype G] [MulAction G V] [MulAction G B]

/-- relabelling of a diagram -/
def relabel (hline : ∀ (g : G) v, line (g • v) = line v) (g : G) (D : Diagram line) :
    Diagram line where
  rel v w := D.rel (g⁻¹ • v) (g⁻¹ • w)
  same v w h := by simpa [hline] using D.same _ _ h
  irrefl v := D.irrefl _
  trans u v w := D.trans _ _ _
  total v w h hne := D.total _ _ (by simpa [hline] using h) (by simpa using hne)

/-- the action of the relabellings on labelled diagrams -/
@[reducible] def action (hline : ∀ (g : G) v, line (g • v) = line v) :
    MulAction G (Diagram line) where
  smul g D := relabel hline g D
  one_smul D := by
    change relabel hline 1 D = D
    apply Diagram.ext; funext v w; simp [relabel]
  mul_smul g h D := by
    change relabel hline (g * h) D = relabel hline g (relabel hline h D)
    apply Diagram.ext; funext v w; simp [relabel, mul_smul]

/-- `f` for unlabelled diagrams: colourings of `D` whose reconstruction is `E` up to relabelling -/
noncomputable def f' (hline : ∀ (g : G) v, line (g • v) = line v) (D E : Diagram line) (k : ℕ) : ℕ :=
  Fintype.card {c : B → Fin k // Function.Surjective c ∧ ∃ g : G, relabel hline g E = recon blk D c}

/-- web mixing matrix for unlabelled diagrams -/
noncomputable def R' (hline : ∀ (g : G) v, line (g • v) = line v) (D E : Diagram line) : ℚ :=
  ∑ k ∈ Icc 1 (Fintype.card B), (-1) ^ (k - 1) / (k : ℚ) * f' blk hline D E k

variable (hline : ∀ (g : G) v, line (g • v) = line v) (hblk : ∀ (g : G) v, blk (g • v) = g • blk v)

lemma relabel_inv (g : G) (D : Diagram line) : relabel hline g⁻¹ (relabel hline g D) = D := by
  apply Diagram.ext; funext v w; simp [relabel]
lemma relabel_inv' (g : G) (D : Diagram line) : relabel hline g (relabel hline g⁻¹ D) = D := by
  apply Diagram.ext; funext v w; simp [relabel]

include hblk in
lemma s_relabel_le (g : G) (D : Diagram line) : s blk D ≤ s blk (relabel hline g D) := by
  apply Fintype.card_le_of_injective (fun p : {p : Order B // Shrinks blk p D} =>
    (⟨p.1.map (MulAction.toPerm g⁻¹), by
      intro v w h hne
      have h1 : g⁻¹ • blk v ≠ g⁻¹ • blk w := by simpa using hne
      have := p.2 _ _ h (by rw [hblk, hblk]; exact h1)
      rw [hblk, hblk] at this
      exact this⟩ : {p : Order B // Shrinks blk p (relabel hline g D)}))
  intro p q hpq
  have h := congrArg (fun x => Order.map (MulAction.toPerm g⁻¹).symm x.1) hpq
  simp only [map_symm_map] at h
  exact Subtype.ext h

include hblk in
/-- `s` does not depend on the labelling -/
lemma s_relabel (g : G) (D : Diagram line) : s blk (relabel hline g D) = s blk D := by
  apply le_antisymm _ (s_relabel_le blk hline hblk g D)
  have := s_relabel_le blk hline hblk g⁻¹ (relabel hline g D)
  rwa [relabel_inv] at this

include hblk in
lemma recon_relabel {k : ℕ} (g : G) (D : Diagram line) (c : B → Fin k) :
    recon blk (relabel hline g D) c = relabel hline g (recon blk D (fun b => c (g • b))) := by
  apply Diagram.ext; funext v w
  simp [recon, relabel, hline, hblk]

include hblk in
lemma f'_relabel_le (g : G) (D E : Diagram line) (k : ℕ) :
    f' blk hline (relabel hline g D) E k ≤ f' blk hline D E k := by
  apply Fintype.card_le_of_injective (fun c : {c : B → Fin k // Function.Surjective c ∧
      ∃ a : G, relabel hline a E = recon blk (relabel hline g D) c} =>
    (⟨fun b => c.1 (g • b), c.2.1.comp (MulAction.surjective g), by
      obtain ⟨a, ha⟩ := c.2.2
      rw [recon_relabel blk hline hblk] at ha
      refine ⟨g⁻¹ * a, ?_⟩
      have h2 : relabel hline (g⁻¹ * a) E = relabel hline g⁻¹ (relabel hline a E) := by
        apply Diagram.ext; funext v w; simp [relabel, mul_smul]
      rw [h2, ha, relabel_inv]⟩ : {c : B → Fin k // Function.Surjective c ∧
      ∃ a : G, relabel hline a E = recon blk D c}))
  intro c d hcd
  apply Subtype.ext; funext b
  have := congrFun (congrArg Subtype.val hcd) (g⁻¹ • b)
  simpa using this

include hblk in
/-- `R'` does not depend on the labelling of the first diagram -/
lemma R'_relabel (g : G) (D E : Diagram line) :
    R' blk hline (relabel hline g D) E = R' blk hline D E := by
  unfold R'
  apply sum_congr rfl; intro k _
  have : f' blk hline (relabel hline g D) E k = f' blk hline D E k := by
    apply le_antisymm (f'_relabel_le blk hline hblk g D E k)
    have := f'_relabel_le blk hline hblk g⁻¹ (relabel hline g D) E k
    rwa [relabel_inv] at this
  rw [this]

/-- `R'` is the sum of `R` over the labellings of the second diagram -/
lemma R'_eq_sum (D E : Diagram line) :
    R' blk hline D E = ∑ E' : Diagram line, if ∃ g : G, relabel hline g E = E' then R blk D E' else 0 := by
  rw [← sum_filter]
  unfold R' R
  rw [sum_comm]
  apply sum_congr rfl; intro k _
  rw [← mul_sum, ← Nat.cast_sum]
  congr 2
  unfold f' f
  rw [← Finset.sum_coe_sort, ← Fintype.card_sigma]
  exact Fintype.card_congr
    { toFun := fun c => ⟨⟨recon blk D c.1, by simpa using c.2.2⟩, c.1, c.2.1, rfl⟩
      invFun := fun x => ⟨x.2.1, x.2.2.1, by rw [x.2.2.2]; simpa using x.1.2⟩
      left_inv := fun c => rfl
      right_inv := by rintro ⟨⟨E', hE⟩, ⟨c, h1, h2⟩⟩; cases h2; rfl }

lemma sum_labelled (hB : 2 ≤ Fintype.card B) (E : Diagram line) :
    ∑ D : Diagram line, (s blk D : ℚ) * R' blk hline D E = 0 := by
  simp only [R'_eq_sum, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero; intro E' _
  split_ifs
  · exact weighted_column_sum blk hB E'
  · simp

/-- a relabelling that fixes a diagram fixes every attachment -/
lemma free [FaithfulSMul G V] (g : G) (D : Diagram line) (h : relabel hline g D = D) : g = 1 := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α := V)
  have hrel : ∀ v w, D.rel (g⁻¹ • v) (g⁻¹ • w) ↔ D.rel v w := fun v w => by
    have := congrFun (congrFun (congrArg Diagram.rel h) v) w
    exact iff_of_eq this
  -- an order automorphism of a finite total order is trivial
  have hmono : ∀ (v : V), D.rel v (g • v) → False := by
    intro v hv
    have step : ∀ n : ℕ, D.rel (g ^ n • v) (g ^ (n + 1) • v) := by
      intro n
      induction n with
      | zero => simpa using hv
      | succ n ih =>
        rw [← hrel]; rw [pow_succ' g (n + 1), pow_succ' g n]
        simpa [mul_smul, pow_succ'] using ih
    have all : ∀ n : ℕ, D.rel v (g ^ (n + 1) • v) := by
      intro n
      induction n with
      | zero => simpa using hv
      | succ n ih => exact D.trans _ _ _ ih (step (n + 1))
    have hpos : 0 < orderOf g := orderOf_pos g
    have := all (orderOf g - 1)
    rw [Nat.sub_add_cancel hpos, pow_orderOf_eq_one, one_smul] at this
    exact D.irrefl _ this
  intro v
  rw [one_smul]
  by_contra hne
  rcases D.total v (g • v) (hline g v).symm (Ne.symm hne) with a | a
  · exact hmono v a
  · -- iterate the inverse instead
    have hv : D.rel (g • v) v := a
    have step : ∀ n : ℕ, D.rel (g ^ (n + 1) • v) (g ^ n • v) := by
      intro n
      induction n with
      | zero => simpa using hv
      | succ n ih =>
        rw [← hrel]; rw [pow_succ' g (n + 1), pow_succ' g n]
        simpa [mul_smul, pow_succ'] using ih
    have all : ∀ n : ℕ, D.rel (g ^ (n + 1) • v) v := by
      intro n
      induction n with
      | zero => simpa using hv
      | succ n ih => exact D.trans _ _ _ (step (n + 1)) ih
    have hpos : 0 < orderOf g := orderOf_pos g
    have := all (orderOf g - 1)
    rw [Nat.sub_add_cancel hpos, pow_orderOf_eq_one, one_smul] at this
    exact D.irrefl _ this

/-- The diagrams of the web: labelled diagrams up to relabelling. -/
abbrev WebDiagram := @MulAction.orbitRel.Quotient G (Diagram line) _ (action hline)

include hblk in
/-- **The weighted column sum rule for webs with indistinguishable subdiagrams.**
The sum runs over the diagrams of the web (orbits of labelled diagrams); by `s_relabel` and
`R'_relabel` the summand does not depend on the chosen labelling `D.out`. -/
theorem weighted_column_sum_unlabelled [FaithfulSMul G V] (hB : 2 ≤ Fintype.card B)
    (E : Diagram line) :
    letI := Fintype.ofFinite (WebDiagram hline)
    ∑ D : WebDiagram hline, (s blk (Quotient.out D) : ℚ) * R' blk hline (Quotient.out D) E = 0 := by
  let act := action hline
  let _ := Fintype.ofFinite (WebDiagram hline)
  let φ : Diagram line → ℚ := fun D => (s blk D : ℚ) * R' blk hline D E
  have hφ : ∀ (g : G) D, φ (relabel hline g D) = φ D := fun g D => by
    simp only [φ, s_relabel blk hline hblk, R'_relabel blk hline hblk]
  have h0 : ∑ D, φ D = 0 := sum_labelled blk hline hB E
  -- labelled diagrams = web diagrams × relabellings
  let F : WebDiagram hline × G → Diagram line := fun x => relabel hline x.2 (Quotient.out x.1)
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨D, g⟩ ⟨D', g'⟩ h
      have h1 : D = D' := by
        have e : ∀ (D : WebDiagram hline) (g : G),
            (Quotient.mk (MulAction.orbitRel G (Diagram line)) (relabel hline g (Quotient.out D))) = D := by
          intro D g
          conv_rhs => rw [← Quotient.out_eq D]
          exact Quotient.sound ⟨g, rfl⟩
        rw [← e D g, ← e D' g']; exact congrArg _ h
      subst h1
      have h2 : relabel hline (g'⁻¹ * g) (Quotient.out D) = Quotient.out D := by
        have h3 : relabel hline (g'⁻¹ * g) (Quotient.out D)
            = relabel hline g'⁻¹ (relabel hline g (Quotient.out D)) := by
          apply Diagram.ext; funext v w; simp [relabel, mul_smul]
        rw [h3]; exact (congrArg _ h).trans (relabel_inv hline g' _)
      have := free hline _ _ h2
      rw [inv_mul_eq_one] at this
      rw [this]
    · intro D
      have : (MulAction.orbitRel G (Diagram line)).r D
          (Quotient.out (Quotient.mk (MulAction.orbitRel G (Diagram line)) D)) :=
        Quotient.exact (Quotient.out_eq _).symm
      obtain ⟨g, hg⟩ := this
      exact ⟨(_, g), hg⟩
  have h1 : ∑ x : WebDiagram hline × G, φ (F x) = 0 := by
    rw [← h0]; exact hF.sum_comp φ
  rw [Fintype.sum_prod_type] at h1
  simp only [F, hφ, sum_const, card_univ, nsmul_eq_mul] at h1
  rw [← mul_sum] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
end Unlabelled

end WebMixing
#print axioms WebMixing.weighted_column_sum
#print axioms WebMixing.weighted_column_sum_unlabelled
#print axioms WebMixing.sum_s_mul_f
