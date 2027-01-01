import Mathlib

/-!
Sturmian blocks and the word x = M₁ M₀ M₁ M₂ ⋯ (Lemma A).
Partial quotients a : ℕ → ℕ are used at indices k ≥ 1.
-/
namespace SR

/-- The characteristic blocks: M₀ = 0, M₁ = 0^{a₁-1}1, M_{k+1} = M_k^{a_{k+1}} M_{k-1}. -/
def M (a : ℕ → ℕ) : ℕ → List Bool
  | 0 => [false]
  | 1 => List.replicate (a 1 - 1) false ++ [true]
  | (k+2) => (List.replicate (a (k+2)) (M a (k+1))).flatten ++ M a k

/-- q_k = |M_k|. -/
def q (a : ℕ → ℕ) (k : ℕ) : ℕ := (M a k).length

/-- The word is a finite-word prefix of an infinite word. -/
def IsPre (L : List Bool) (x : ℕ → Bool) : Prop :=
  ∀ l (h : l < L.length), x l = L[l]

/-- Sturmian subshift with partial quotients a: every factor is a factor of some block M_k. -/
def IsSturmian (a : ℕ → ℕ) (x : ℕ → Bool) : Prop :=
  ∀ i n : ℕ, ∃ k, (List.ofFn fun l : Fin n => x (i + l)) <:+: M a k

/-- Bugeaud–Kim case [2]_k with witness W_k = w. -/
def Case2 (a : ℕ → ℕ) (x : ℕ → Bool) (k : ℕ) (w : List Bool) : Prop :=
  w ≠ [] ∧ w <:+ M a k ∧
    IsPre (w ++ M a (k-1) ++ M a k ++ (M a k ++ M a (k-1)).dropLast.dropLast) x

lemma flat_rep_succ (L : List Bool) (n : ℕ) :
    (List.replicate (n+1) L).flatten = (List.replicate n L).flatten ++ L := by
  rw [List.replicate_succ', List.flatten_append]; simp

lemma flat_rep_succ' (L : List Bool) (n : ℕ) :
    (List.replicate (n+1) L).flatten = L ++ (List.replicate n L).flatten := by
  rw [List.replicate_succ, List.flatten_cons]

section
variable {a : ℕ → ℕ}

lemma M_succ_succ (k : ℕ) : M a (k+2) = (List.replicate (a (k+2)) (M a (k+1))).flatten ++ M a k := rfl

lemma M_ne_nil : ∀ k, M a k ≠ []
  | 0 => by simp [M]
  | 1 => by simp [M]
  | (k+2) => by simp [M, M_ne_nil k]

lemma q_pos (k : ℕ) : 0 < q a k := List.length_pos_of_ne_nil (M_ne_nil k)

lemma q_succ_succ (k : ℕ) : q a (k+2) = a (k+2) * q a (k+1) + q a k := by
  simp [q, M, List.length_flatten, List.sum_replicate]

variable (ha : ∀ k, 1 ≤ k → 1 ≤ a k)
include ha

lemma M_suffix (k : ℕ) : M a (k+1) ++ M a k <:+ M a (k+2) := by
  rw [M_succ_succ]
  obtain ⟨n, hn⟩ : ∃ n, a (k+2) = n + 1 := ⟨a (k+2) - 1, by have := ha (k+2) (by omega); omega⟩
  rw [hn, flat_rep_succ]
  exact ⟨(List.replicate n (M a (k+1))).flatten, by simp⟩

lemma M_prefix (k : ℕ) : M a (k+1) <+: M a (k+2) := by
  rw [M_succ_succ]
  obtain ⟨n, hn⟩ : ∃ n, a (k+2) = n + 1 := ⟨a (k+2) - 1, by have := ha (k+2) (by omega); omega⟩
  rw [hn, flat_rep_succ']
  exact ⟨(List.replicate n (M a (k+1))).flatten ++ M a k, by simp⟩

lemma q_le_succ (k : ℕ) : q a k ≤ q a (k+1) := by
  rcases k with _ | k
  · simp only [q, M]; simp
  · exact (M_prefix ha k).length_le

end

/-- F_k = M₁ M₀ M₁ M₂ ⋯ M_k. -/
def F (a : ℕ → ℕ) : ℕ → List Bool
  | 0 => M a 1 ++ M a 0
  | (k+1) => F a k ++ M a (k+1)

/-- The word x = M₁ M₀ M₁ M₂ ⋯. -/
def xw (a : ℕ → ℕ) (n : ℕ) : Bool := (F a n).getD n false

section
variable {a : ℕ → ℕ}

lemma F_len (k : ℕ) : k + 2 ≤ (F a k).length := by
  induction k with
  | zero => simp [F]; have := q_pos (a := a) 1; have := q_pos (a := a) 0; simp [q] at *; omega
  | succ k ih => simp only [F, List.length_append]; have := q_pos (a := a) (k+1); simp [q] at this; omega

lemma F_prefix_le {i j : ℕ} (h : i ≤ j) : F a i <+: F a j := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append _ _)

lemma xw_eq (k l : ℕ) (hl : l < (F a k).length) : xw a l = (F a k)[l] := by
  unfold xw
  rcases le_total l k with h | h
  · have hp := F_prefix_le (a := a) h
    have hl' : l < (F a l).length := by have := F_len (a := a) l; omega
    rw [List.getD_eq_getElem _ _ hl']
    exact (hp.getElem hl').trans rfl
  · have hp := F_prefix_le (a := a) h
    rw [List.getD_eq_getElem _ _ (hp.length_le.trans_lt' hl)]
    exact (hp.getElem hl).symm

lemma isPre_F (k : ℕ) : IsPre (F a k) (xw a) := fun l hl => xw_eq k l hl

lemma isPre_of_prefix {L L' : List Bool} {x : ℕ → Bool} (h : L <+: L') (h' : IsPre L' x) :
    IsPre L x := fun l hl => by rw [h' l (h.length_le.trans_lt' hl)]; exact (h.getElem hl).symm

variable (ha : ∀ k, 1 ≤ k → 1 ≤ a k)
include ha

omit ha in
lemma suffix_app {l₁ l₂ : List Bool} (h : l₁ <:+ l₂) (l : List Bool) : l₁ ++ l <:+ l₂ ++ l := by
  obtain ⟨s, hs⟩ := h; exact ⟨s, by rw [← hs, List.append_assoc]⟩

/-- Key suffix lemma: F_k is a suffix of M_{k+1} M_k (k ≥ 1). -/
lemma F_suffix : ∀ k, 1 ≤ k → F a k <:+ M a (k+1) ++ M a k
  | 0, h => absurd h (by omega)
  | 1, _ => by
      show M a 1 ++ M a 0 ++ M a 1 <:+ M a 2 ++ M a 1
      exact suffix_app (M_suffix ha 0) _
  | (k+2), _ => by
      have ih := F_suffix (k+1) (by omega)
      show F a (k+1) ++ M a (k+2) <:+ M a (k+3) ++ M a (k+2)
      have h1 : F a (k+1) ++ M a (k+2) <:+ M a (k+2) ++ M a (k+1) ++ M a (k+2) := suffix_app ih _
      have h2 : M a (k+2) ++ M a (k+1) ++ M a (k+2) <:+ M a (k+3) ++ M a (k+2) :=
        suffix_app (M_suffix ha (k+1)) _
      exact h1.trans h2

lemma F_sub_M (k : ℕ) : F a k <:+: M a (k+2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (show F a 0 <:+ M a 2 from (M_suffix ha 0)).isInfix
  · exact ((F_suffix ha k hk).trans (M_suffix ha k)).isInfix

/-- W_k = F_{k-2} is a suffix of M_k (k ≥ 2). -/
lemma W_suffix (k : ℕ) (hk : 2 ≤ k) : F a (k-2) <:+ M a k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k-2, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact M_suffix ha 0
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
    exact (F_suffix ha (i+1) hj).trans (M_suffix ha (i+1))

theorem sturmian : IsSturmian a (xw a) := by
  intro i n
  refine ⟨i + n + 2, ?_⟩
  have hlen := F_len (a := a) (i+n)
  have h1 : (List.ofFn fun l : Fin n => xw a (i + l)) = ((F a (i+n)).drop i).take n := by
    apply List.ext_getElem
    · simp; omega
    · intro m h1 h2
      simp at h1
      simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop]
      exact xw_eq _ _ (by omega)
  rw [h1]
  exact ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix).trans (F_sub_M ha _)

lemma Mk_prefix_case (k : ℕ) (hk : 2 ≤ k) :
    (M a k ++ M a (k-1)).dropLast.dropLast <+: M a (k+1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k-2, by omega⟩
  have e : j + 2 - 1 = j + 1 := by omega
  rw [e]
  have hpre : M a (j+2) ++ M a (j+1) <+: M a (j+3) := by
    show M a (j+2) ++ M a (j+1) <+: (List.replicate (a (j+3)) (M a (j+2))).flatten ++ M a (j+1)
    obtain ⟨n, hn⟩ : ∃ n, a (j+3) = n + 1 := ⟨a (j+3) - 1, by have := ha (j+3) (by omega); omega⟩
    rw [hn, flat_rep_succ']
    rcases n with _ | n
    · simp
    · rw [flat_rep_succ']
      obtain ⟨s, hs⟩ := M_prefix ha j
      exact ⟨s ++ (List.replicate n (M a (j+2))).flatten ++ M a (j+1), by rw [← hs]; simp⟩
  exact ((List.dropLast_prefix _).trans (List.dropLast_prefix _)).trans hpre

/-- Lemma A: x satisfies case [2]_k for every k ≥ 2, with W_k = F_{k-2}. -/
theorem lemmaA (k : ℕ) (hk : 2 ≤ k) : Case2 a (xw a) k (F a (k-2)) := by
  refine ⟨?_, W_suffix ha k hk, ?_⟩
  · have := F_len (a := a) (k-2); intro h; rw [h] at this; simp at this
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k-2, by omega⟩
    have e1 : j + 2 - 2 = j := by omega
    have e2 : j + 2 - 1 = j + 1 := by omega
    rw [e1, e2]
    have hF : F a j ++ M a (j+1) ++ M a (j+2) = F a (j+2) := rfl
    rw [hF]
    have hp := Mk_prefix_case ha (j+2) (by omega)
    rw [e2] at hp
    have : F a (j+2) ++ (M a (j+2) ++ M a (j+1)).dropLast.dropLast <+: F a (j+3) := by
      obtain ⟨s, hs⟩ := hp
      exact ⟨s, by show _ = F a (j+2) ++ M a (j+3); rw [← hs, List.append_assoc]⟩
    exact isPre_of_prefix this (isPre_F _)

end
end SR
