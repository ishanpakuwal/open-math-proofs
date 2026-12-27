/-
  AI-assisted proof (Claude)

  Drake (2009), Conjecture 2.2, is false: for the block sizes (1, 3, 3, 3) and c = 2,
  L_c(H_1 H_3^3) = 1872, while the rightmost-choice generating function of the inhomogeneous
  perfect matchings is 1800. Everything is computed inside Lean (kernel `decide`, no native_decide).
-/
import Mathlib

section DR1
open Polynomial

namespace Drake

/-- Associated Hermite polynomials: `H₀ = 1`, `H₁ = x`, `H_{n+1} = x H_n - (n - 1 + c) H_{n-1}`. -/
noncomputable def H (c : ℤ) : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * H c (n + 1) - C ((n : ℤ) + c) * H c n

/-- Weighted Dyck paths: `n` steps from height `h` down to `0`, never below `0`; a down-step
from height `j` has weight `j - 1 + c`. -/
def P (c : ℤ) : ℕ → ℕ → ℤ
  | 0, h => if h = 0 then 1 else 0
  | n + 1, h => P c n (h + 1) + if h = 0 then 0 else ((h : ℤ) - 1 + c) * P c n (h - 1)

/-- The moments `μ_n` of `L_c`: weighted Dyck paths of length `n`. -/
def mu (c : ℤ) (n : ℕ) : ℤ := P c n 0

/-- The linear functional `L_c`, `L_c(x^n) = μ_n`. -/
noncomputable def L (c : ℤ) (p : ℤ[X]) : ℤ := p.sum fun n a => a * mu c n

lemma L_add (c : ℤ) (p q : ℤ[X]) : L c (p + q) = L c p + L c q :=
  sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by ring)

lemma L_monomial (c : ℤ) (a : ℤ) (n : ℕ) : L c (C a * X ^ n) = a * mu c n := by
  rw [L, C_mul_X_pow_eq_monomial, sum_monomial_index]; simp

lemma L_sub (c : ℤ) (p q : ℤ[X]) : L c (p - q) = L c p - L c q := by
  have := L_add c (p - q) q; rw [sub_add_cancel] at this; linarith

lemma H3 : H 2 3 = X ^ 3 - C 5 * X := by
  simp only [H]; simp only [map_add, map_natCast]; push_cast
  rw [show (C 5 : ℤ[X]) = C 2 + C 3 by rw [← C_add]; norm_num]
  simp only [show (C 3 : ℤ[X]) = C 1 + C 2 by rw [← C_add]; norm_num, map_one]
  ring

lemma prod_eq : H 2 1 * H 2 3 ^ 3 =
    C 1 * X ^ 10 - C 15 * X ^ 8 + C 75 * X ^ 6 - C 125 * X ^ 4 := by
  rw [H3, show H 2 1 = X from rfl]
  simp only [show (C 15 : ℤ[X]) = 3 * C 5 by rw [show (3:ℤ[X]) = C 3 from rfl, ← C_mul]; norm_num,
    show (C 75 : ℤ[X]) = 3 * C 5 ^ 2 by
      rw [show (3:ℤ[X]) = C 3 from rfl, ← C_pow, ← C_mul]; norm_num,
    show (C 125 : ℤ[X]) = C 5 ^ 3 by rw [← C_pow]; norm_num, map_one]
  ring

theorem L_value : L 2 (H 2 1 * H 2 3 ^ 3) = 1872 := by
  rw [prod_eq, L_sub, L_add, L_sub, L_monomial, L_monomial, L_monomial, L_monomial]
  decide

end Drake

end DR1

section DR2

namespace Drake

/-- All perfect matchings of the vertex list `l`, each as the list of its edges `(a, b)`, `a < b`,
sorted by first vertex: match the first vertex with each later one, then recurse.
(`k` is fuel; `k ≥ l.length` suffices.) -/
def gen : ℕ → List ℕ → List (List (ℕ × ℕ))
  | _, [] => [[]]
  | 0, _ :: _ => []
  | k + 1, a :: rest => rest.flatMap fun b => (gen k (rest.erase b)).map ((a, b) :: ·)

/-- The vertices covered by a list of edges. -/
def verts (m : List (ℕ × ℕ)) : List ℕ := m.flatMap fun p => [p.1, p.2]

/-- `m` is the canonical edge list of a perfect matching of `l`: each edge `(a, b)` has `a < b`,
edges are sorted by first vertex, and every vertex of `l` lies on exactly one edge. -/
def Canon (l : List ℕ) (m : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ m, p.1 < p.2) ∧ m.Pairwise (fun p q => p.1 < q.1) ∧ (verts m).Perm l

lemma verts_cons (p : ℕ × ℕ) (m : List (ℕ × ℕ)) : verts (p :: m) = p.1 :: p.2 :: verts m := by
  simp [verts]

lemma mem_gen : ∀ (k : ℕ) (l : List ℕ), l.Pairwise (· < ·) → l.length ≤ k →
    ∀ m, m ∈ gen k l ↔ Canon l m := by
  intro k
  induction k with
  | zero =>
    intro l hl hk m
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [gen, List.mem_singleton, Canon, verts]
    constructor
    · rintro rfl; simp
    · rintro ⟨_, _, hp⟩
      have := hp.length_eq; simp at this
      cases m with
      | nil => rfl
      | cons p m => simp at this
  | succ k ih =>
    intro l hl hk m
    cases l with
    | nil =>
      simp only [gen, List.mem_singleton, Canon, verts]
      constructor
      · rintro rfl; simp
      · rintro ⟨_, _, hp⟩
        cases m with
        | nil => rfl
        | cons p m => have := hp.length_eq; simp at this
    | cons a rest =>
      have hsort := List.pairwise_cons.1 hl
      have hrest_nd : rest.Nodup := hsort.2.imp (fun h => ne_of_lt h)
      simp only [gen, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨b, hb, m', hm', rfl⟩
        have hs' : (rest.erase b).Pairwise (· < ·) := hsort.2.sublist List.erase_sublist
        have hlen : (rest.erase b).length ≤ k := by
          rw [List.length_erase_of_mem hb]; simp at hk; omega
        obtain ⟨c1, c2, c3⟩ := (ih _ hs' hlen m').1 hm'
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hsort.1 b hb
          · exact c1 p hp
        · refine List.pairwise_cons.2 ⟨fun q hq => ?_, c2⟩
          have : q.1 ∈ verts m' := by simp [verts]; exact ⟨q.1, q.2, hq, Or.inl rfl⟩
          exact hsort.1 _ (List.mem_of_mem_erase (c3.subset this))
        · rw [verts_cons]
          exact List.Perm.cons a ((c3.cons b).trans (List.perm_cons_erase hb).symm)
      · rintro ⟨c1, c2, c3⟩
        cases m with
        | nil => have := c3.length_eq; simp [verts] at this
        | cons p m' =>
          rw [verts_cons] at c3
          -- the first vertex `a` is the first vertex of the first edge
          have hmin : ∀ x ∈ verts (p :: m'), a ≤ x := by
            intro x hx
            rcases List.mem_cons.1 (c3.subset hx) with rfl | hx'
            · exact le_rfl
            · exact (hsort.1 x hx').le
          have hp1 : p.1 = a := by
            have ha : a ∈ verts (p :: m') := c3.symm.subset (List.mem_cons_self)
            obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.1 ha
            have hq' : a = q.1 ∨ a = q.2 := by simpa using hq'
            have hq1 : a ≤ q.1 := hmin _ (List.mem_flatMap.2 ⟨q, hq, by simp⟩)
            have hpq : p.1 ≤ q.1 := by
              rcases List.mem_cons.1 hq with rfl | hq
              · exact le_rfl
              · exact (List.rel_of_pairwise_cons c2 hq).le
            have hpa : a ≤ p.1 := hmin _ (by simp [verts])
            rcases hq' with h | h
            · omega
            · have := c1 q hq; omega
          obtain ⟨p1, b⟩ := p
          simp only at hp1; subst hp1
          have hb : b ∈ rest := by
            have hbl : b ∈ p1 :: rest := c3.subset (by simp)
            rcases List.mem_cons.1 hbl with h | h
            · have := c1 _ List.mem_cons_self; simp at this; omega
            · exact h
          have c3' : (verts m').Perm (rest.erase b) :=
            ((List.Perm.cons_inv c3).trans (List.perm_cons_erase hb)).cons_inv
          have hs' : (rest.erase b).Pairwise (· < ·) := hsort.2.sublist List.erase_sublist
          have hlen : (rest.erase b).length ≤ k := by
            rw [List.length_erase_of_mem hb]; simp at hk; omega
          refine ⟨b, hb, m', (ih _ hs' hlen m').2 ⟨fun q hq => c1 q (List.mem_cons_of_mem _ hq),
            (List.pairwise_cons.1 c2).2, c3'⟩, rfl⟩

lemma gen_nodup : ∀ (k : ℕ) (l : List ℕ), l.Nodup → (gen k l).Nodup := by
  intro k
  induction k with
  | zero => intro l _; cases l <;> simp [gen]
  | succ k ih =>
    intro l hl
    cases l with
    | nil => simp [gen]
    | cons a rest =>
      have hr := (List.nodup_cons.1 hl).2
      simp only [gen]
      rw [List.nodup_flatMap]
      refine ⟨fun b _ => (ih _ (hr.erase b)).map (fun x y h => by simpa using h), ?_⟩
      refine hr.pairwise_of_forall_ne fun b _ b' _ hne => ?_
      rw [Function.onFun, List.disjoint_left]
      intro m h1 h2
      simp only [List.mem_map] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, h⟩ := h2
      simp at h; exact hne h.1.symm

end Drake

end DR2

section DR3
open Polynomial

namespace Drake

/-- The block of vertex `v` when blocks of the given sizes are laid out left to right. -/
def blk : List ℕ → ℕ → ℕ
  | [], _ => 0
  | s :: ss, v => if v < s then 0 else blk ss (v - s) + 1

/-- Inhomogeneous: no edge inside a block. -/
def Inhom (sizes : List ℕ) (m : List (ℕ × ℕ)) : Prop := ∀ e ∈ m, blk sizes e.1 ≠ blk sizes e.2
instance (sizes m) : Decidable (Inhom sizes m) := by unfold Inhom; infer_instance

/-- Number of edges `(a, b)` with no right crossing: no edge `(p, q)` with `a < p < b < q`.
These get weight `c` in the rightmost-choice weighting. -/
def nocross (m : List (ℕ × ℕ)) : ℕ :=
  (m.filter fun e => !(m.any fun q => decide (e.1 < q.1 ∧ q.1 < e.2 ∧ e.2 < q.2))).length

/-- All perfect matchings of `{0, …, N-1}`, as canonical edge lists. -/
def matchings (N : ℕ) : Finset (List (ℕ × ℕ)) := (gen N (List.range N)).toFinset

theorem mem_matchings (N : ℕ) (m : List (ℕ × ℕ)) : m ∈ matchings N ↔ Canon (List.range N) m := by
  rw [matchings, List.mem_toFinset]
  exact mem_gen N _ (List.pairwise_lt_range) (by simp) m

/-- Drake's matching side: inhomogeneous matchings on `[n₁] ⊔ … ⊔ [n_k]` (blocks left to right),
rightmost-choice weighting. -/
def GF (c : ℤ) (sizes : List ℕ) : ℤ :=
  ∑ m ∈ (matchings sizes.sum).filter (Inhom sizes), c ^ nocross m

lemma GF_eq (c : ℤ) (sizes : List ℕ) :
    GF c sizes = ((gen sizes.sum (List.range sizes.sum)).map
      fun m => if Inhom sizes m then c ^ nocross m else 0).sum := by
  rw [GF, Finset.sum_filter, matchings,
    List.sum_toFinset _ (gen_nodup _ _ List.nodup_range)]

theorem GF_value : GF 2 [1, 3, 3, 3] = 1800 := by
  rw [GF_eq]; decide +kernel

/-- **Drake's Conjecture 2.2 is false.** For blocks of sizes `1, 3, 3, 3` (weakly increasing)
and `c = 2`, `L_c(H₁ H₃³) = 1872`, but the rightmost-choice generating function of the
inhomogeneous matchings is `1800`. -/
theorem conjecture_2_2_false : L 2 (H 2 1 * H 2 3 ^ 3) ≠ GF 2 [1, 3, 3, 3] := by
  rw [L_value, GF_value]; norm_num

/-- Drake's Conjecture 2.2, as a statement: for every `c` and every weakly increasing list of
block sizes, `L_c(∏ H_{nᵢ}) = ` the rightmost-choice generating function of inhomogeneous
perfect matchings. -/
def Conjecture22 : Prop :=
  ∀ (c : ℤ) (sizes : List ℕ), sizes.Pairwise (· ≤ ·) →
    L c ((sizes.map (H c)).prod) = GF c sizes

theorem not_conjecture22 : ¬ Conjecture22 := by
  intro h
  have := h 2 [1, 3, 3, 3] (by decide)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
  apply conjecture_2_2_false
  rw [← this]; ring_nf

end Drake

end DR3

#print axioms Drake.conjecture_2_2_false
#print axioms Drake.not_conjecture22
#print axioms Drake.mem_matchings
