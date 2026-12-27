import Mathlib

/-!
# Independence number of the k-token graphs of complete bipartite graphs

AI-assisted proof (Claude)

Vertices of the `k`-token graph of `K_{m,n}` are the `k`-subsets of `Fin m ⊕ Fin n`; two are adjacent
(`Token.Adj`) when their symmetric difference is `{inl a, inr b}`, an edge of `K_{m,n}`.
Main result `Token.indepNum_eq`: for `k ≤ m + n` the independence number equals the larger colour class,
`max |Ev| |Od|` (sets meeting the part `X` in an even / odd number of points); `Token.Ev_card`, `Token.Od_card`
give the binomial sums. Nothing is assumed.
-/

section
open Finset

namespace Token
variable {m n : ℕ}

abbrev V (m n : ℕ) := Fin m ⊕ Fin n

/-- adjacency in the token graph of `K_{m,n}`: the symmetric difference is an edge `{x, y}` -/
def Adj (A B : Finset (V m n)) : Prop := ∃ a : Fin m, ∃ b : Fin n, symmDiff A B = {Sum.inl a, Sum.inr b}

/-- level: number of tokens in the part `X` -/
def lev (A : Finset (V m n)) : ℕ := (A.filter (fun v => v.isLeft)).card

lemma card_filter_split (A B : Finset (V m n)) (p : V m n → Prop) [DecidablePred p] :
    (A.filter p).card = ((A ∩ B).filter p).card + ((A \ B).filter p).card := by
  rw [← card_union_of_disjoint (disjoint_filter_filter (disjoint_sdiff_inter A B).symm), ← filter_union]
  congr 2; ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto

lemma adj_lev {A B : Finset (V m n)} (hc : A.card = B.card) (h : Adj A B) : lev B = lev A + 1 ∨ lev A = lev B + 1 := by
  obtain ⟨a, b, hab⟩ := h
  have ma : Sum.inl a ∈ symmDiff A B := by rw [hab]; simp
  have mb : Sum.inr b ∈ symmDiff A B := by rw [hab]; simp
  -- `A \ B` and `B \ A` partition the symmetric difference
  have hAB : A \ B ⊆ {Sum.inl a, Sum.inr b} := fun v hv => by rw [← hab]; exact mem_symmDiff.2 (Or.inl (mem_sdiff.1 hv))
  have hBA : B \ A ⊆ {Sum.inl a, Sum.inr b} := fun v hv => by rw [← hab]; exact mem_symmDiff.2 (Or.inr (mem_sdiff.1 hv))
  have hcard : (A \ B).card = (B \ A).card := by
    have h1 := card_sdiff_add_card_inter A B
    have h2 := card_sdiff_add_card_inter B A
    rw [inter_comm] at h2; omega
  have sX : ∀ C : Finset (V m n), C ⊆ {Sum.inl a, Sum.inr b} → C.filter (fun v => v.isLeft) = if Sum.inl a ∈ C then {Sum.inl a} else ∅ := by
    intro C hC; ext v
    simp only [mem_filter]
    constructor
    · rintro ⟨hv, hl⟩
      have := hC hv; simp at this
      rcases this with rfl | rfl
      · simp [hv]
      · simp at hl
    · intro hv; split_ifs at hv with h
      · simp at hv; subst hv; exact ⟨h, rfl⟩
      · simp at hv
  have cnt : ∀ C : Finset (V m n), C ⊆ {Sum.inl a, Sum.inr b} → C.card = (if Sum.inl a ∈ C then 1 else 0) + (if Sum.inr b ∈ C then 1 else 0) := by
    intro C hC
    have : C = (if Sum.inl a ∈ C then {Sum.inl a} else ∅) ∪ (if Sum.inr b ∈ C then {Sum.inr b} else ∅) := by
      ext v; constructor
      · intro hv; have := hC hv; simp at this; rcases this with rfl | rfl <;> simp [hv]
      · intro hv; split_ifs at hv <;> simp at hv <;> rcases hv with rfl | rfl <;> assumption
    conv_lhs => rw [this]
    split_ifs <;> simp
  have l1 := card_filter_split A B (fun v => v.isLeft)
  have l2 := card_filter_split B A (fun v => v.isLeft)
  rw [inter_comm] at l2
  unfold lev
  rw [l1, l2, sX _ hAB, sX _ hBA]
  have c1 := cnt _ hAB
  have c2 := cnt _ hBA
  rw [mem_symmDiff] at ma mb
  rcases ma with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases mb with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exfalso
    have : Sum.inl a ∈ A \ B := mem_sdiff.2 ⟨a1, a2⟩
    have : Sum.inr b ∈ A \ B := mem_sdiff.2 ⟨b1, b2⟩
    have hn1 : Sum.inl a ∉ B \ A := fun h => a2 (mem_sdiff.1 h).1
    have hn2 : Sum.inr b ∉ B \ A := fun h => b2 (mem_sdiff.1 h).1
    simp_all
  · right
    have : Sum.inl a ∈ A \ B := mem_sdiff.2 ⟨a1, a2⟩
    have hn1 : Sum.inl a ∉ B \ A := fun h => a2 (mem_sdiff.1 h).1
    simp [this, hn1]
  · left
    have : Sum.inl a ∈ B \ A := mem_sdiff.2 ⟨a1, a2⟩
    have hn1 : Sum.inl a ∉ A \ B := fun h => a2 (mem_sdiff.1 h).1
    simp [this, hn1]
  · exfalso
    have : Sum.inl a ∈ B \ A := mem_sdiff.2 ⟨a1, a2⟩
    have : Sum.inr b ∈ B \ A := mem_sdiff.2 ⟨b1, b2⟩
    have hn1 : Sum.inl a ∉ A \ B := fun h => a2 (mem_sdiff.1 h).1
    have hn2 : Sum.inr b ∉ A \ B := fun h => b2 (mem_sdiff.1 h).1
    simp_all

end Token
end

section
open Finset

namespace Token
variable {m n : ℕ}

lemma adj_strong {A B : Finset (V m n)} (hc : A.card = B.card) (h : Adj A B) : ∃ a b,
    symmDiff A B = {Sum.inl a, Sum.inr b} ∧
    ((Sum.inl a ∈ A ∧ Sum.inl a ∉ B ∧ Sum.inr b ∈ B ∧ Sum.inr b ∉ A) ∨
     (Sum.inl a ∈ B ∧ Sum.inl a ∉ A ∧ Sum.inr b ∈ A ∧ Sum.inr b ∉ B)) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a, b, hab, ?_⟩
  have ma : Sum.inl a ∈ symmDiff A B := by rw [hab]; simp
  have mb : Sum.inr b ∈ symmDiff A B := by rw [hab]; simp
  have hAB : A \ B ⊆ {Sum.inl a, Sum.inr b} := fun v hv => by rw [← hab]; exact mem_symmDiff.2 (Or.inl (mem_sdiff.1 hv))
  have hBA : B \ A ⊆ {Sum.inl a, Sum.inr b} := fun v hv => by rw [← hab]; exact mem_symmDiff.2 (Or.inr (mem_sdiff.1 hv))
  have hcard : (A \ B).card = (B \ A).card := by
    have h1 := card_sdiff_add_card_inter A B
    have h2 := card_sdiff_add_card_inter B A
    rw [inter_comm] at h2; omega
  have two : ∀ C : Finset (V m n), C ⊆ {Sum.inl a, Sum.inr b} → Sum.inl a ∈ C → Sum.inr b ∈ C → C.card = 2 := by
    intro C hC h1 h2
    have : C = {Sum.inl a, Sum.inr b} := Subset.antisymm hC (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption)
    rw [this]; simp
  have zero : ∀ C : Finset (V m n), C ⊆ {Sum.inl a, Sum.inr b} → Sum.inl a ∉ C → Sum.inr b ∉ C → C.card = 0 := by
    intro C hC h1 h2
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro v hv; have := hC hv; simp at this; rcases this with rfl | rfl <;> contradiction
  rw [mem_symmDiff] at ma mb
  rcases ma with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases mb with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exfalso
    have := two _ hAB (mem_sdiff.2 ⟨a1, a2⟩) (mem_sdiff.2 ⟨b1, b2⟩)
    have := zero _ hBA (fun h => a2 (mem_sdiff.1 h).1) (fun h => b2 (mem_sdiff.1 h).1)
    omega
  · exact Or.inl ⟨a1, a2, b1, b2⟩
  · exact Or.inr ⟨a1, a2, b1, b2⟩
  · exfalso
    have := two _ hBA (mem_sdiff.2 ⟨a1, a2⟩) (mem_sdiff.2 ⟨b1, b2⟩)
    have := zero _ hAB (fun h => a2 (mem_sdiff.1 h).1) (fun h => b2 (mem_sdiff.1 h).1)
    omega

/-- the move `A ↦ A + x - y` -/
def mv (A : Finset (V m n)) (x : Fin m) (y : Fin n) : Finset (V m n) := insert (Sum.inl x) (A.erase (Sum.inr y))

lemma mv_card {A : Finset (V m n)} {x : Fin m} {y : Fin n} (hx : Sum.inl x ∉ A) (hy : Sum.inr y ∈ A) :
    (mv A x y).card = A.card := by
  unfold mv; rw [card_insert_of_notMem (by simp [hx]), card_erase_of_mem hy]
  have := card_pos.2 ⟨_, hy⟩; omega

lemma mv_lev {A : Finset (V m n)} {x : Fin m} {y : Fin n} (hx : Sum.inl x ∉ A) :
    lev (mv A x y) = lev A + 1 := by
  unfold lev mv
  rw [filter_insert]; simp only [Sum.isLeft_inl, if_true]
  rw [card_insert_of_notMem (by simp [hx])]
  congr 2; ext v; simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; refine ⟨⟨?_, h⟩, h'⟩; rintro rfl; simp at h'

lemma mv_adj {A : Finset (V m n)} {x : Fin m} {y : Fin n} (hx : Sum.inl x ∉ A) (hy : Sum.inr y ∈ A) :
    Adj A (mv A x y) := by
  refine ⟨x, y, ?_⟩
  ext v; simp only [mem_symmDiff, mv, mem_insert, mem_erase, mem_singleton]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · push_neg at h2; right; by_contra hne; exact h2.2 hne h1
    · rcases h1 with rfl | ⟨_, h1⟩
      · exact Or.inl rfl
      · exact absurd h1 h2
  · rintro (rfl | rfl)
    · exact Or.inr ⟨Or.inl rfl, hx⟩
    · exact Or.inl ⟨hy, by simp⟩

lemma mv_inj {A : Finset (V m n)} {x x' : Fin m} {y y' : Fin n} (hx : Sum.inl x ∉ A) (hx' : Sum.inl x' ∉ A)
    (hy : Sum.inr y ∈ A) (hy' : Sum.inr y' ∈ A) (h : mv A x y = mv A x' y') : x = x' ∧ y = y' := by
  have h1 : Sum.inl x ∈ mv A x' y' := h ▸ (mem_insert_self _ _)
  have h2 : Sum.inr y ∉ mv A x' y' := by rw [← h]; simp [mv]
  simp only [mv, mem_insert, mem_erase] at h1 h2
  constructor
  · rcases h1 with h1 | ⟨_, h1⟩
    · exact Sum.inl_injective h1
    · exact absurd h1 hx
  · push_neg at h2
    by_contra hne
    exact h2.2 (by simpa [Ne, eq_comm] using hne) hy

end Token
end

section
open Finset

namespace Token
variable {m n : ℕ}

lemma cntX (A : Finset (V m n)) : (univ.filter (fun x : Fin m => Sum.inl x ∈ A)).card = lev A := by
  unfold lev
  have : A.filter (fun v => v.isLeft) = (univ.filter (fun x : Fin m => Sum.inl x ∈ A)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext v; cases v <;> simp
  rw [this, card_map]

lemma cntY (A : Finset (V m n)) : (univ.filter (fun y : Fin n => Sum.inr y ∈ A)).card = A.card - lev A := by
  unfold lev
  have h1 : A.filter (fun v => ¬ v.isLeft) = (univ.filter (fun y : Fin n => Sum.inr y ∈ A)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v; cases v <;> simp
  have h2 := card_filter_add_card_filter_not (s := A) (fun v => v.isLeft)
  rw [h1, card_map] at h2
  omega

lemma eq_mv {A B : Finset (V m n)} {a : Fin m} {b : Fin n} (h : symmDiff A B = {Sum.inl a, Sum.inr b})
    (h1 : Sum.inl a ∉ A) (h2 : Sum.inr b ∈ A) : B = mv A a b := by
  ext v
  have hv := congrArg (v ∈ ·) h
  simp only [mem_symmDiff, mem_insert, mem_singleton, eq_iff_iff] at hv
  simp only [mv, mem_insert, mem_erase]
  by_cases e1 : v = Sum.inl a
  · subst e1; have := hv.2 (Or.inl rfl); tauto
  · by_cases e2 : v = Sum.inr b
    · subst e2; have := hv.2 (Or.inr rfl); tauto
    · have : ¬ ((v ∈ A ∧ v ∉ B) ∨ (v ∈ B ∧ v ∉ A)) := fun h => by rcases hv.1 h with h | h <;> contradiction
      tauto

/-- the `i`-th level: `k`-sets with `i` tokens in `X` -/
def L (m n k i : ℕ) : Finset (Finset (V m n)) := (univ.powersetCard k).filter (fun A => lev A = i)

lemma mem_L {k i : ℕ} {A : Finset (V m n)} : A ∈ L m n k i ↔ A.card = k ∧ lev A = i := by
  simp [L, mem_powersetCard]

open Classical in
/-- Step 1 of the write-up: double counting between consecutive levels -/
theorem nbr_ineq (k i : ℕ) (S : Finset (Finset (V m n))) (hS : S ⊆ L m n k i) :
    S.card * ((m - i) * (k - i)) ≤
      ((L m n k (i + 1)).filter (fun B => ∃ A ∈ S, Adj A B)).card * ((i + 1) * (n - (k - (i + 1)))) := by
  refine card_mul_le_card_mul (fun A B => Adj A B) (fun A hA => ?_) (fun B hB => ?_)
  · obtain ⟨hk, hl⟩ := mem_L.1 (hS hA)
    let P := (univ.filter (fun x : Fin m => Sum.inl x ∉ A)) ×ˢ (univ.filter (fun y : Fin n => Sum.inr y ∈ A))
    have hP : P.card = (m - i) * (k - i) := by
      rw [card_product, cntY, hk, hl]
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun x => Sum.inl x ∈ A)
      rw [cntX, hl, card_univ, Fintype.card_fin] at this
      congr 1; omega
    rw [← hP, ← card_image_of_injOn (f := fun p => mv A p.1 p.2)]
    · refine card_le_card fun B hB => ?_
      obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.1 hB
      simp only [P, mem_product, mem_filter, mem_univ, true_and] at hp
      simp only [bipartiteAbove, mem_filter, mem_L]
      exact ⟨⟨⟨by rw [mv_card hp.1 hp.2, hk], by rw [mv_lev hp.1, hl]⟩, A, hA, mv_adj hp.1 hp.2⟩, mv_adj hp.1 hp.2⟩
    · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' e
      simp only [P, coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and] at hp hp'
      obtain ⟨e1, e2⟩ := mv_inj hp.1 hp'.1 hp.2 hp'.2 e
      rw [e1, e2]
  · obtain ⟨⟨hk, hl⟩, -⟩ : (B.card = k ∧ lev B = i + 1) ∧ _ := by
      simpa [mem_L] using (mem_filter.1 hB)
    let Q := (univ.filter (fun x : Fin m => Sum.inl x ∈ B)) ×ˢ (univ.filter (fun y : Fin n => Sum.inr y ∉ B))
    have hQ : Q.card = (i + 1) * (n - (k - (i + 1))) := by
      rw [card_product, cntX, hl]
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun y => Sum.inr y ∈ B)
      rw [cntY, hl, hk, card_univ, Fintype.card_fin] at this
      congr 1; omega
    rw [← hQ]
    refine (card_le_card fun A hA => ?_).trans (card_image_le (f := fun p => insert (Sum.inr p.2) (B.erase (Sum.inl p.1))))
    simp only [bipartiteBelow, mem_filter] at hA
    obtain ⟨hAS, hadj⟩ := hA
    obtain ⟨hkA, hlA⟩ := mem_L.1 (hS hAS)
    obtain ⟨a, b, hab, hc⟩ := adj_strong (hkA.trans hk.symm) hadj
    rcases hc with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
    · exfalso
      have := eq_mv (by rw [symmDiff_comm]; exact hab) c2 c3
      have := mv_lev (y := b) c2
      rw [← ‹A = mv B a b›] at this; omega
    · have e := eq_mv hab c2 c3
      refine mem_image.2 ⟨(a, b), ?_, ?_⟩
      · simp [Q, c1, c4]
      · rw [e]; ext v; simp only [mv, mem_insert, mem_erase]
        constructor
        · rintro (rfl | ⟨h1, rfl | ⟨h2, h3⟩⟩)
          · exact c3
          · simp at h1
          · exact h3
        · intro hv
          by_cases e2 : v = Sum.inr b
          · exact Or.inl e2
          · right; refine ⟨fun h => c2 (h ▸ hv), Or.inr ⟨e2, hv⟩⟩

end Token
end

section
open Finset

namespace Token

/-- alternating partial sums `A_j = w_j - w_{j-1} + w_{j-2} - ⋯` -/
def Al (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => w 0
  | j + 1 => w (j + 1) - Al w j

variable (w x : ℕ → ℝ)

lemma Al_nonneg (p : ℕ) (hw0 : 0 ≤ w 0) (hasc : ∀ i < p, w i ≤ w (i + 1)) : ∀ j ≤ p, 0 ≤ Al w j
  | 0, _ => hw0
  | j + 1, h => by
    have h1 := Al_nonneg p hw0 hasc j (by omega)
    show 0 ≤ w (j + 1) - Al w j
    have : Al w j ≤ w j := by
      cases j with
      | zero => simp [Al]
      | succ j => show w (j + 1) - Al w j ≤ w (j + 1); linarith [Al_nonneg p hw0 hasc j (by omega)]
    linarith [hasc j (by omega)]

/-- `Σ_{i ≤ j} A_i` is the sum of `w_i` over `i ≤ j` of the parity of `j` -/
lemma Al_sum : ∀ j : ℕ, ∑ i ∈ range (j + 1), Al w i = ∑ i ∈ range (j + 1), if i % 2 = j % 2 then w i else 0
  | 0 => by simp [Al]
  | 1 => by simp [Finset.sum_range_succ, Al]
  | j + 2 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Al_sum j, Finset.sum_range_succ (fun i => if i % 2 = (j + 2) % 2 then w i else 0),
      Finset.sum_range_succ (fun i => if i % 2 = (j + 2) % 2 then w i else 0)]
    have e : ∀ i, (i % 2 = (j + 2) % 2) ↔ (i % 2 = j % 2) := fun i => by omega
    simp only [e, show ¬ (j + 1) % 2 = j % 2 by omega, if_false, show (j + 2) % 2 = j % 2 by omega, if_true]
    simp only [Al]; ring

/-- the left half of the dual bound -/
lemma left (p : ℕ) (hw0 : 0 ≤ w 0) (hasc : ∀ i < p, w i ≤ w (i + 1)) (hx : ∀ i < p, x i + x (i + 1) ≤ 1) :
    ∀ j ≤ p, ∑ i ∈ range (j + 1), w i * x i ≤ ∑ i ∈ range j, Al w i + Al w j * x j
  | 0, _ => by simp [Al]
  | j + 1, h => by
    have ih := left p hw0 hasc hx j (by omega)
    rw [Finset.sum_range_succ (fun i => w i * x i), Finset.sum_range_succ (Al w)]
    have hA := Al_nonneg w p hw0 hasc j (by omega)
    have e : w (j + 1) = Al w (j + 1) + Al w j := by simp only [Al]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (hx j (by omega)) hA
    linarith

/-- parity class sums -/
def Cl (N c : ℕ) : ℝ := ∑ i ∈ range (N + 1), if i % 2 = c % 2 then w i else 0

lemma Cl_split (N p c : ℕ) (hp : p ≤ N) : Cl w N c = (∑ i ∈ range (p + 1), if i % 2 = c % 2 then w i else 0) +
    ∑ j ∈ range (N - p), if (p + 1 + j) % 2 = c % 2 then w (p + 1 + j) else 0 := by
  unfold Cl; rw [show N + 1 = (p + 1) + (N - p) by omega, Finset.sum_range_add]

lemma max_cl (N c : ℕ) {S : ℝ} (h1 : S ≤ max (Cl w N c) (Cl w N (c + 1))) : S ≤ max (Cl w N 0) (Cl w N 1) := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · have e1 : Cl w N c = Cl w N 0 := by unfold Cl; rw [h]
    have e2 : Cl w N (c + 1) = Cl w N 1 := by unfold Cl; rw [show (c + 1) % 2 = 1 by omega]
    rwa [e1, e2] at h1
  · have e1 : Cl w N c = Cl w N 1 := by unfold Cl; rw [h]
    have e2 : Cl w N (c + 1) = Cl w N 0 := by unfold Cl; rw [show (c + 1) % 2 = 0 by omega]
    rw [e1, e2] at h1; rwa [max_comm]

/-- **weighted path bound**: unimodal weights, `0 ≤ x ≤ 1`, `x_i + x_{i+1} ≤ 1` -/
theorem path (N p : ℕ) (hpN : p ≤ N) (hw : ∀ i, 0 ≤ w i) (hasc : ∀ i < p, w i ≤ w (i + 1))
    (hdesc : ∀ i, p ≤ i → i < N → w (i + 1) ≤ w i) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (hx : ∀ i < N, x i + x (i + 1) ≤ 1) :
    ∑ i ∈ range (N + 1), w i * x i ≤ max (Cl w N 0) (Cl w N 1) := by
  have hL := left w x p (hw 0) hasc (fun i hi => hx i (by omega)) p le_rfl
  -- the left block
  have SAp : ∑ i ∈ range (p + 1), Al w i = ∑ i ∈ range (p + 1), if i % 2 = p % 2 then w i else 0 := Al_sum w p
  have SAp' : ∑ i ∈ range p, Al w i = ∑ i ∈ range (p + 1), if i % 2 = (p + 1) % 2 then w i else 0 := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0; simp
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [Al_sum w q, Finset.sum_range_succ _ (q + 1)]
      simp only [show ¬ (q + 1) % 2 = (q + 1 + 1) % 2 by omega, if_false, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [show (q + 1 + 1) % 2 = q % 2 by omega]
  have hAp0 := Al_nonneg w p (hw 0) hasc p le_rfl
  rcases Nat.eq_or_lt_of_le hpN with hpe | hplt
  · -- peak at the right end
    subst hpe
    refine max_cl w p (p + 1) ?_
    have e1 : Cl w p (p + 1) = ∑ i ∈ range p, Al w i := by rw [SAp']; rfl
    have e2 : Cl w p (p + 1 + 1) = ∑ i ∈ range (p + 1), Al w i := by
      rw [SAp]; unfold Cl; simp only [show (p + 1 + 1) % 2 = p % 2 by omega]
    rw [e1, e2]
    have : ∑ i ∈ range (p + 1), Al w i = ∑ i ∈ range p, Al w i + Al w p := Finset.sum_range_succ _ _
    have : Al w p * x p ≤ Al w p := by nlinarith [hx1 p]
    refine le_max_of_le_right ?_; linarith
  · -- reflected right block
    set M := N - p - 1 with hM
    let w' : ℕ → ℝ := fun i => w (N - i)
    let x' : ℕ → ℝ := fun i => x (N - i)
    have hasc' : ∀ i < M, w' i ≤ w' (i + 1) := by
      intro i hi; simp only [w']
      have := hdesc (N - (i + 1)) (by omega) (by omega)
      rwa [show N - (i + 1) + 1 = N - i by omega] at this
    have hR := left w' x' M (hw _) hasc' (fun i hi => by
      simp only [x']; have := hx (N - (i + 1)) (by omega); rw [show N - (i + 1) + 1 = N - i by omega] at this; linarith) M le_rfl
    have hA'0 := Al_nonneg w' M (hw _) hasc' M le_rfl
    -- reflect the sums back
    have refl : ∀ g : ℕ → ℝ, ∑ i ∈ range (M + 1), g (N - i) = ∑ j ∈ range (N - p), g (p + 1 + j) := by
      intro g
      rw [show M + 1 = N - p by omega, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      congr 1; omega
    have hRsum : ∑ i ∈ range (M + 1), w' i * x' i = ∑ j ∈ range (N - p), w (p + 1 + j) * x (p + 1 + j) :=
      refl (fun i => w i * x i)
    have reflp : ∀ c : ℕ, (∑ i ∈ range (M + 1), if i % 2 = c % 2 then w' i else 0) =
        ∑ j ∈ range (N - p), if (p + 1 + j) % 2 = (p + 1 + M + c) % 2 then w (p + 1 + j) else 0 := by
      intro c
      let g : ℕ → ℝ := fun j => if (N - j) % 2 = c % 2 then w j else 0
      calc (∑ i ∈ range (M + 1), if i % 2 = c % 2 then w' i else 0) = ∑ i ∈ range (M + 1), g (N - i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have := Finset.mem_range.1 hi
            simp only [w', g]; rw [show N - (N - i) = i by omega]
        _ = ∑ j ∈ range (N - p), g (p + 1 + j) := refl g
        _ = _ := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have := Finset.mem_range.1 hj
            simp only [g]; congr 1; apply propext; omega
    have SB : ∑ i ∈ range (M + 1), Al w' i = ∑ j ∈ range (N - p), if (p + 1 + j) % 2 = (p + 1) % 2 then w (p + 1 + j) else 0 := by
      rw [Al_sum w' M, reflp M]
      refine Finset.sum_congr rfl fun j hj => ?_
      congr 1; apply propext; omega
    have SB' : ∑ i ∈ range M, Al w' i = ∑ j ∈ range (N - p), if (p + 1 + j) % 2 = p % 2 then w (p + 1 + j) else 0 := by
      have e : ∑ i ∈ range M, Al w' i = ∑ i ∈ range (M + 1), if i % 2 = (M + 1) % 2 then w' i else 0 := by
        rcases Nat.eq_zero_or_pos M with h0 | h0
        · rw [h0]; simp
        · obtain ⟨q, hq⟩ : ∃ q, M = q + 1 := ⟨M - 1, by omega⟩
          rw [hq, Al_sum w' q, Finset.sum_range_succ _ (q + 1)]
          simp only [show ¬ (q + 1) % 2 = (q + 1 + 1) % 2 by omega, if_false, add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1; apply propext; omega
      rw [e, reflp (M + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      congr 1; apply propext; omega
    have hsplit : ∑ i ∈ range (N + 1), w i * x i = ∑ i ∈ range (p + 1), w i * x i + ∑ j ∈ range (N - p), w (p + 1 + j) * x (p + 1 + j) := by
      rw [show N + 1 = (p + 1) + (N - p) by omega, Finset.sum_range_add]
    have hxM : x' M = x (p + 1) := by simp only [x']; congr 1; omega
    rw [hxM] at hR
    have hxp := hx p hplt
    refine max_cl w N (p + 1) ?_
    rw [Cl_split w N p (p + 1) hpN, Cl_split w N p (p + 1 + 1) hpN]
    simp only [show (p + 1 + 1) % 2 = p % 2 by omega]
    rw [← SAp', ← SB, ← SAp, ← SB', hsplit, ← hRsum]
    rw [Finset.sum_range_succ (Al w) p, Finset.sum_range_succ (Al w') M]
    have hc : Al w p * x p - Al w' M * x p ≤ max 0 (Al w p - Al w' M) := by
      rcases le_total 0 (Al w p - Al w' M) with h | h
      · rw [max_eq_right h]; nlinarith [hx1 p]
      · rw [max_eq_left h]; nlinarith [hx0 p]
    have hb : Al w' M * x (p + 1) ≤ Al w' M * (1 - x p) := mul_le_mul_of_nonneg_left (by linarith) hA'0
    rcases le_total 0 (Al w p - Al w' M) with h | h
    · rw [max_eq_right h] at hc; refine le_max_of_le_right ?_; linarith
    · rw [max_eq_left h] at hc; refine le_max_of_le_left ?_; linarith

end Token
end

section
open Finset

namespace Token
variable {m n : ℕ}

lemma lev_disjSum (s : Finset (Fin m)) (t : Finset (Fin n)) : lev (s.disjSum t) = s.card := by
  unfold lev
  have : (s.disjSum t).filter (fun v => v.isLeft) = s.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext v; cases v <;> simp [mem_disjSum]
  rw [this, card_map]

lemma card_L (k i : ℕ) (hi : i ≤ k) : (L m n k i).card = m.choose i * n.choose (k - i) := by
  have e : m.choose i * n.choose (k - i) = ((univ : Finset (Fin m)).powersetCard i ×ˢ (univ : Finset (Fin n)).powersetCard (k - i)).card := by
    rw [card_product, card_powersetCard, card_powersetCard, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
  rw [e]; symm
  refine card_bij (fun p _ => p.1.disjSum p.2) (fun p hp => ?_) (fun p hp q hq e => ?_) (fun A hA => ?_)
  · rw [mem_product, mem_powersetCard, mem_powersetCard] at hp
    rw [mem_L, card_disjSum, lev_disjSum, hp.1.2, hp.2.2]; exact ⟨by omega, rfl⟩
  · skip
    have h1 : p.1 = q.1 := by ext x; have := congrArg (Sum.inl x ∈ ·) e; simpa [mem_disjSum] using this
    have h2 : p.2 = q.2 := by ext y; have := congrArg (Sum.inr y ∈ ·) e; simpa [mem_disjSum] using this
    exact Prod.ext h1 h2
  · obtain ⟨hk, hl⟩ := mem_L.1 hA
    refine ⟨(univ.filter (fun x : Fin m => Sum.inl x ∈ A), univ.filter (fun y : Fin n => Sum.inr y ∈ A)), ?_, ?_⟩
    · simp only [mem_product, mem_powersetCard, subset_univ, true_and]
      exact ⟨by rw [cntX, hl], by rw [cntY, hk, hl]⟩
    · ext v; cases v <;> simp [mem_disjSum]

/-- `a_i ℓ_i = b_i ℓ_{i+1}` -/
lemma L_ratio (k i : ℕ) (hi : i + 1 ≤ k) :
    (L m n k i).card * ((m - i) * (k - i)) = (L m n k (i + 1)).card * ((i + 1) * (n - (k - (i + 1)))) := by
  rw [card_L k i (by omega), card_L k (i + 1) hi]
  have h1 := Nat.choose_succ_right_eq m i
  have h2 := Nat.choose_succ_right_eq n (k - (i + 1))
  rw [show k - (i + 1) + 1 = k - i by omega] at h2
  calc m.choose i * n.choose (k - i) * ((m - i) * (k - i)) = (m.choose i * (m - i)) * (n.choose (k - i) * (k - i)) := by ring
    _ = (m.choose (i + 1) * (i + 1)) * (n.choose (k - (i + 1)) * (n - (k - (i + 1)))) := by rw [← h1, h2]
    _ = _ := by ring

lemma lev_le {A : Finset (V m n)} : lev A ≤ A.card := card_filter_le _ _

end Token
end

section
open Finset

namespace Token
variable {m n : ℕ}

/-- `k`-subsets: the vertices of the token graph -/
def Ks (m n k : ℕ) : Finset (Finset (V m n)) := univ.powersetCard k
def Indep (J : Finset (Finset (V m n))) : Prop := ∀ A ∈ J, ∀ B ∈ J, ¬ Adj A B
open Classical in
/-- independence number of the `k`-token graph of `K_{m,n}` -/
noncomputable def indepNum (m n k : ℕ) : ℕ := ((Ks m n k).powerset.filter (fun J => Indep J)).sup card
/-- the two colour classes -/
def Ev (m n k : ℕ) : Finset (Finset (V m n)) := (Ks m n k).filter (fun A => lev A % 2 = 0)
def Od (m n k : ℕ) : Finset (Finset (V m n)) := (Ks m n k).filter (fun A => lev A % 2 = 1)

lemma mem_Ks {k : ℕ} {A : Finset (V m n)} : A ∈ Ks m n k ↔ A.card = k := by simp [Ks, mem_powersetCard]

lemma class_indep (k c : ℕ) : Indep ((Ks m n k).filter (fun A => lev A % 2 = c)) := by
  intro A hA B hB hadj
  simp only [mem_filter, mem_Ks] at hA hB
  rcases adj_lev (hA.1.trans hB.1.symm) hadj with h | h <;> omega

lemma fiber (k : ℕ) (F : Finset (Finset (V m n))) (hF : F ⊆ Ks m n k) :
    F.card = ∑ i ∈ range (k + 1), (F.filter (fun A => lev A = i)).card :=
  card_eq_sum_card_fiberwise fun A hA => by
    have := mem_Ks.1 (hF hA); simp only [coe_range, Set.mem_Iio]; have := lev_le (A := A); omega

lemma class_card (k c : ℕ) : ((Ks m n k).filter (fun A => lev A % 2 = c)).card =
    ∑ i ∈ range (k + 1), if i % 2 = c then (L m n k i).card else 0 := by
  rw [fiber k _ (filter_subset _ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [filter_filter]
  split_ifs with h
  · congr 1; ext A; simp only [mem_filter, L]; constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, h2⟩
  · rw [card_eq_zero, filter_eq_empty_iff]; rintro A - ⟨h1, h2⟩; omega

lemma shift_sum (f : ℕ → ℝ) (k lo hi : ℕ) (h1 : lo ≤ hi) (h2 : hi ≤ k) (hf : ∀ i, (i < lo ∨ hi < i) → f i = 0) :
    ∑ i ∈ range (k + 1), f i = ∑ j ∈ range (hi - lo + 1), f (lo + j) := by
  rw [show k + 1 = lo + (hi - lo + 1) + (k - hi) by omega, sum_range_add, sum_range_add]
  have z1 : ∑ i ∈ range lo, f i = 0 := sum_eq_zero fun i hi' => hf i (Or.inl (mem_range.1 hi'))
  have z2 : ∑ t ∈ range (k - hi), f (lo + (hi - lo + 1) + t) = 0 := sum_eq_zero fun t _ => hf _ (Or.inr (by omega))
  rw [z1, z2]; ring

lemma L_pos {k i : ℕ} (hi : i ≤ k) : 0 < (L m n k i).card ↔ i ≤ m ∧ k - i ≤ n := by
  rw [card_L k i hi, Nat.pos_iff_ne_zero, mul_ne_zero_iff, Nat.choose_ne_zero_iff, Nat.choose_ne_zero_iff]

/-- the upper bound -/
theorem upper (k : ℕ) (hk : k ≤ m + n) (J : Finset (Finset (V m n))) (hJ : J ⊆ Ks m n k) (hI : Indep J) :
    (J.card : ℝ) ≤ max ((Ev m n k).card : ℝ) ((Od m n k).card : ℝ) := by
  classical
  set ℓ : ℕ → ℝ := fun i => ((L m n k i).card : ℝ) with hℓ
  set Jl : ℕ → Finset (Finset (V m n)) := fun i => J.filter (fun A => lev A = i) with hJl
  set y : ℕ → ℝ := fun i => ((Jl i).card : ℝ) with hy
  have hJlL : ∀ i, Jl i ⊆ L m n k i := fun i A hA => by
    simp only [Jl, mem_filter] at hA; exact mem_L.2 ⟨mem_Ks.1 (hJ hA.1), hA.2⟩
  have hyℓ : ∀ i, y i ≤ ℓ i := fun i => by simp only [y, ℓ]; exact_mod_cast card_le_card (hJlL i)
  -- (F4) the double counting inequality
  have F4 : ∀ i, i + 1 ≤ k → y i * ((m - i) * (k - i) : ℕ) + y (i + 1) * ((i + 1) * (n - (k - (i + 1))) : ℕ)
      ≤ ℓ (i + 1) * ((i + 1) * (n - (k - (i + 1))) : ℕ) := by
    intro i hi
    have h1 := nbr_ineq k i (Jl i) (hJlL i)
    set T := (L m n k (i + 1)).filter (fun B => ∃ A ∈ Jl i, Adj A B)
    have hdis : Disjoint T (Jl (i + 1)) := by
      rw [disjoint_left]; intro B hB hB'
      obtain ⟨-, A, hA, hadj⟩ := mem_filter.1 hB
      exact hI A (mem_filter.1 hA).1 B (mem_filter.1 hB').1 hadj
    have h2 : T.card + (Jl (i + 1)).card ≤ (L m n k (i + 1)).card := by
      rw [← card_union_of_disjoint hdis]; exact card_le_card (union_subset (filter_subset _ _) (hJlL _))
    simp only [y, ℓ]
    have : (Jl i).card * ((m - i) * (k - i)) + (Jl (i + 1)).card * ((i + 1) * (n - (k - (i + 1))))
        ≤ (L m n k (i + 1)).card * ((i + 1) * (n - (k - (i + 1)))) := by
      have h3 := Nat.mul_le_mul_right ((i + 1) * (n - (k - (i + 1)))) h2
      rw [add_mul] at h3; omega
    exact_mod_cast this
  -- the support `[lo, hi]`
  set lo := k - min k n
  set hi := min m k
  have hlohi : lo ≤ hi := by omega
  set N := hi - lo
  have hpos : ∀ i, lo ≤ i → i ≤ hi → 0 < ℓ i := fun i h1 h2 => by
    simp only [ℓ]; exact_mod_cast (L_pos (by omega)).2 ⟨by omega, by omega⟩
  have hzero : ∀ i, i ≤ k → (i < lo ∨ hi < i) → ℓ i = 0 := fun i hik h => by
    simp only [ℓ]; norm_cast
    by_contra hne; have := (L_pos hik).1 (Nat.pos_of_ne_zero hne); omega
  have yzero : ∀ i, (i < lo ∨ hi < i) → y i = 0 := fun i h => by
    rcases Nat.lt_or_ge k i with hik | hik
    · simp only [y]; norm_cast; rw [card_eq_zero, filter_eq_empty_iff]
      intro A hA e; have := mem_Ks.1 (hJ hA); have := lev_le (A := A); omega
    · exact le_antisymm (hzero i hik h ▸ hyℓ i) (by positivity)
  -- weights and variables on `[0, N]`
  set w : ℕ → ℝ := fun j => ℓ (lo + j)
  set x : ℕ → ℝ := fun j => y (lo + j) / ℓ (lo + j)
  have hw : ∀ j, 0 ≤ w j := fun j => by positivity
  have hx0 : ∀ j, 0 ≤ x j := fun j => by positivity
  have hx1 : ∀ j, x j ≤ 1 := fun j => by
    simp only [x]
    rcases eq_or_lt_of_le (show 0 ≤ ℓ (lo + j) by positivity) with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_one h]; exact hyℓ _
  -- coefficients
  set a : ℕ → ℕ := fun i => (m - i) * (k - i)
  set b : ℕ → ℕ := fun i => (i + 1) * (n - (k - (i + 1)))
  have hab : ∀ j < N, 0 < a (lo + j) ∧ 0 < b (lo + j) := fun j hj => by
    simp only [a, b]; constructor <;> apply Nat.mul_pos <;> omega
  have hrat : ∀ j < N, ℓ (lo + j) * a (lo + j) = ℓ (lo + j + 1) * b (lo + j) := fun j hj => by
    simp only [ℓ, a, b]; exact_mod_cast L_ratio k (lo + j) (by omega)
  have hx : ∀ j < N, x j + x (j + 1) ≤ 1 := by
    intro j hj
    obtain ⟨ha, hb⟩ := hab j hj
    have hl0 := hpos (lo + j) (by omega) (by omega)
    have hl1 := hpos (lo + j + 1) (by omega) (by omega)
    have f4 := F4 (lo + j) (by omega)
    have r := hrat j hj
    simp only [x, show lo + (j + 1) = lo + j + 1 by ring]
    have haR : (0 : ℝ) < a (lo + j) := by exact_mod_cast ha
    have hbR : (0 : ℝ) < b (lo + j) := by exact_mod_cast hb
    rw [div_add_div _ _ hl0.ne' hl1.ne', div_le_one (mul_pos hl0 hl1)]
    -- multiply through by `a ℓ_i = b ℓ_{i+1}`
    have key : y (lo + j) * a (lo + j) + y (lo + j + 1) * b (lo + j) ≤ ℓ (lo + j + 1) * b (lo + j) := by
      simpa [a, b] using f4
    have e : (y (lo + j) * ℓ (lo + j + 1) + ℓ (lo + j) * y (lo + j + 1)) * b (lo + j) =
        ℓ (lo + j) * (y (lo + j) * a (lo + j) + y (lo + j + 1) * b (lo + j)) := by linear_combination y (lo + j) * r.symm
    have h5 := mul_le_mul_of_nonneg_left key hl0.le
    refine le_of_mul_le_mul_right ?_ hbR
    rw [e]; nlinarith
  -- unimodality
  have amono : ∀ i, a (i + 1) ≤ a i := fun i => Nat.mul_le_mul (by omega) (by omega)
  have bmono : ∀ i, b i ≤ b (i + 1) := fun i => Nat.mul_le_mul (by omega) (by omega)
  have hex : ∃ j, N ≤ j ∨ a (lo + j) < b (lo + j) := ⟨N, Or.inl le_rfl⟩
  set p := Nat.find hex
  have hpN : p ≤ N := Nat.find_min' hex (Or.inl le_rfl)
  have hasc : ∀ j < p, w j ≤ w (j + 1) := by
    intro j hj
    have hn := Nat.find_min hex hj
    push_neg at hn
    have hjN : j < N := by omega
    have r := hrat j hjN
    obtain ⟨-, hb⟩ := hab j hjN
    have hbR : (0 : ℝ) < b (lo + j) := by exact_mod_cast hb
    have hge : (b (lo + j) : ℝ) ≤ a (lo + j) := by exact_mod_cast hn.2
    have hl0 := hpos (lo + j) (by omega) (by omega)
    simp only [w, show lo + (j + 1) = lo + j + 1 by ring]
    nlinarith
  have hdesc : ∀ j, p ≤ j → j < N → w (j + 1) ≤ w j := by
    intro j hpj hjN
    have hP := Nat.find_spec hex
    have hlt : a (lo + p) < b (lo + p) := hP.resolve_left (by omega)
    have hlt' : a (lo + j) < b (lo + j) := by
      have h1 : ∀ t, a (lo + p + t) ≤ a (lo + p) ∧ b (lo + p) ≤ b (lo + p + t) := by
        intro t; induction t with
        | zero => simp
        | succ t ih => exact ⟨(amono _).trans ih.1, ih.2.trans (bmono _)⟩
      obtain ⟨t, rfl⟩ : ∃ t, j = p + t := ⟨j - p, by omega⟩
      have := h1 t; rw [← add_assoc]; omega
    have r := hrat j hjN
    obtain ⟨-, hb⟩ := hab j hjN
    have hbR : (0 : ℝ) < b (lo + j) := by exact_mod_cast hb
    have hle : (a (lo + j) : ℝ) ≤ b (lo + j) := by exact_mod_cast hlt'.le
    have hl0 := hpos (lo + j) (by omega) (by omega)
    simp only [w, show lo + (j + 1) = lo + j + 1 by ring]
    nlinarith
  have hpath := path w x N p hpN hw hasc hdesc hx0 hx1 hx
  -- translate back
  have hlhs : ∑ j ∈ range (N + 1), w j * x j = (J.card : ℝ) := by
    have e1 : ∀ j ∈ range (N + 1), w j * x j = y (lo + j) := fun j hj => by
      have := hpos (lo + j) (by omega) (by have := mem_range.1 hj; omega)
      simp only [w, x]; field_simp
    rw [sum_congr rfl e1, ← shift_sum y k lo hi hlohi (by omega) yzero]
    rw [fiber k J hJ]; push_cast; rfl
  have hcl : ∀ c : ℕ, Cl w N c = ∑ i ∈ range (k + 1), if i % 2 = (lo + c) % 2 then ℓ i else 0 := by
    intro c
    rw [shift_sum _ k lo hi hlohi (by omega) (fun i h => by
      split_ifs
      · rcases Nat.lt_or_ge k i with hik | hik
        · simp only [ℓ, L]; norm_cast; rw [card_eq_zero, filter_eq_empty_iff]; intro A hA e
          have := mem_powersetCard.1 hA; have := lev_le (A := A); omega
        · exact hzero i hik h
      · rfl)]
    unfold Cl
    refine sum_congr rfl fun j _ => ?_
    simp only [w]; congr 1; apply propext; omega
  have hEv : ((Ev m n k).card : ℝ) = ∑ i ∈ range (k + 1), if i % 2 = 0 then ℓ i else 0 := by
    unfold Ev; rw [class_card]; push_cast; refine sum_congr rfl fun i _ => ?_; split_ifs <;> simp [ℓ]
  have hOd : ((Od m n k).card : ℝ) = ∑ i ∈ range (k + 1), if i % 2 = 1 then ℓ i else 0 := by
    unfold Od; rw [class_card]; push_cast; refine sum_congr rfl fun i _ => ?_; split_ifs <;> simp [ℓ]
  rw [← hlhs]
  refine hpath.trans (le_of_eq ?_)
  rw [hcl 0, hcl 1, hEv, hOd]
  rcases Nat.mod_two_eq_zero_or_one lo with h | h
  · simp only [show (lo + 0) % 2 = 0 by omega, show (lo + 1) % 2 = 1 by omega]
  · simp only [show (lo + 0) % 2 = 1 by omega, show (lo + 1) % 2 = 0 by omega]; rw [max_comm]

end Token
end

section
open Finset

namespace Token
variable {m n : ℕ}

/-- **Main theorem** (the conjecture of de Alba, Carballosa, Leaños and Rivera): the independence number of
the `k`-token graph of `K_{m,n}` is the size of its larger colour class. -/
theorem indepNum_eq (k : ℕ) (hk : k ≤ m + n) : indepNum m n k = max (Ev m n k).card (Od m n k).card := by
  classical
  apply le_antisymm
  · unfold indepNum
    refine Finset.sup_le fun J hJ => ?_
    simp only [mem_filter, mem_powerset] at hJ
    have := upper k hk J hJ.1 hJ.2
    have : (J.card : ℝ) ≤ ((max (Ev m n k).card (Od m n k).card : ℕ) : ℝ) := by push_cast; exact this
    exact_mod_cast this
  · unfold indepNum
    refine max_le ?_ ?_
    · exact Finset.le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), class_indep k 0⟩)
    · exact Finset.le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), class_indep k 1⟩)

/-- the colour classes in closed form -/
theorem Ev_card (k : ℕ) : (Ev m n k).card = ∑ i ∈ range (k + 1), if i % 2 = 0 then m.choose i * n.choose (k - i) else 0 := by
  unfold Ev; rw [class_card]; refine sum_congr rfl fun i hi => ?_; rw [card_L k i (by have := mem_range.1 hi; omega)]
theorem Od_card (k : ℕ) : (Od m n k).card = ∑ i ∈ range (k + 1), if i % 2 = 1 then m.choose i * n.choose (k - i) else 0 := by
  unfold Od; rw [class_card]; refine sum_congr rfl fun i hi => ?_; rw [card_L k i (by have := mem_range.1 hi; omega)]

end Token
end

#print axioms Token.indepNum_eq
#print axioms Token.Ev_card
#print axioms Token.Od_card
