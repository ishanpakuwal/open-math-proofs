import Mathlib

/-!
# Positional setting for square-free images

`a : ℕ → Fin 3` is the infinite word, `len x` the length of the image of letter `x`,
`cont x r` its `r`-th letter, `c n` the start of the `n`-th block and `g` the image word.
-/

namespace CU
variable {α : Type*}

def Occ (a : ℕ → Fin 3) (wd : List (Fin 3)) : Prop :=
  ∃ ι, ∀ d (h : d < wd.length), a (ι + d) = wd[d]

structure H (a : ℕ → Fin 3) (len : Fin 3 → ℕ) (cont : Fin 3 → ℕ → α) (c : ℕ → ℕ)
    (g : ℕ → α) : Prop where
  c0 : c 0 = 0
  cs : ∀ n, c (n+1) = c n + len (a n)
  pos : ∀ x, 0 < len x
  gc : ∀ ℓ r, r < len (a ℓ) → g (c ℓ + r) = cont (a ℓ) r
  sq : ∀ i p, 0 < p → ∃ l < p, a (i+l) ≠ a (i+p+l)
  short : ∀ i n P L, n ≤ 5 → 0 < L → c i ≤ P → P + 2*L ≤ c (i+n) →
    ∃ l < L, g (P+l) ≠ g (P+L+l)
  occ2 : ∀ u v : Fin 3, u ≠ v → ∃ ι, a ι = u ∧ a (ι+1) = v

variable {a : ℕ → Fin 3} {len : Fin 3 → ℕ} {cont : Fin 3 → ℕ → α} {c : ℕ → ℕ} {g : ℕ → α}

namespace H
variable (h : H a len cont c g)
include h

theorem c_le_add (ℓ d : ℕ) : c ℓ + d ≤ c (ℓ + d) := by
  induction d with
  | zero => simp
  | succ d ih => rw [show ℓ + (d+1) = (ℓ+d) + 1 by ring, h.cs]; have := h.pos (a (ℓ+d)); omega

theorem c_mono {ℓ ℓ' : ℕ} (hl : ℓ ≤ ℓ') : c ℓ ≤ c ℓ' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl; have := h.c_le_add ℓ d; omega

theorem c_succ_le {ℓ ℓ' : ℕ} (hl : ℓ < ℓ') : c (ℓ+1) ≤ c ℓ' := h.c_mono hl

theorem c_lt {ℓ ℓ' : ℕ} (hl : ℓ < ℓ') : c ℓ < c ℓ' := by
  have := h.c_succ_le hl; rw [h.cs] at this; have := h.pos (a ℓ); omega

theorem lt_of_c_lt {ℓ ℓ' : ℕ} (hl : c ℓ < c ℓ') : ℓ < ℓ' := by
  by_contra hh; have := h.c_mono (not_lt.mp hh); omega

theorem le_of_c_lt_succ {ℓ ℓ' : ℕ} (hl : c ℓ < c (ℓ'+1)) : ℓ ≤ ℓ' := by
  have := h.lt_of_c_lt hl; omega

theorem block (y : ℕ) : ∃ ℓ, c ℓ ≤ y ∧ y < c (ℓ+1) := by
  have hex : ∃ ℓ, y < c (ℓ+1) := ⟨y, by have := h.c_le_add 0 (y+1); rw [h.c0, zero_add] at this; omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, h.c0]; omega
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this; omega

/-- A square at `P` of length `L` inside blocks `i, …, i+n-1` with `n ≤ 5` is impossible. -/
theorem noSq {i n P L : ℕ} (hn : n ≤ 5) (hL : 0 < L) (h1 : c i ≤ P) (h2 : P + 2*L ≤ c (i+n))
    (heq : ∀ l < L, g (P+l) = g (P+L+l)) : False := by
  obtain ⟨l, hl, hne⟩ := h.short i n P L hn hL h1 h2; exact hne (heq l hl)

/-- Two consecutive letters `u v` (occurring somewhere) cannot have a suffix of `u` equal to a
prefix of `v` of the same positive length. -/
theorem noBorder {u v : Fin 3} (huv : u ≠ v) {n : ℕ} (hn : 0 < n) (hu : n ≤ len u)
    (hv : n ≤ len v) (heq : ∀ r < n, cont u (len u - n + r) = cont v r) : False := by
  obtain ⟨ι, h1, h2⟩ := h.occ2 u v huv
  have hc1 := h.cs ι; have hc2 := h.cs (ι+1)
  rw [h1] at hc1; rw [h2] at hc2
  refine h.noSq (i := ι) (n := 2) (P := c ι + (len u - n)) (L := n) (by norm_num) hn
    (by omega) (by rw [show ι + 2 = ι + 1 + 1 by ring]; omega) ?_
  intro l hl
  have e1 := h.gc ι (len u - n + l) (by rw [h1]; omega)
  have e2 := h.gc (ι+1) l (by rw [h2]; omega)
  rw [h1] at e1; rw [h2] at e2
  rw [show c ι + (len u - n) + l = c ι + (len u - n + l) by ring, e1,
    show c ι + (len u - n) + n + l = c (ι+1) + l by omega, e2]
  exact heq l hl

/-- Lemma 2: if the image of `u` is a prefix of the image of `v` then `u = v`. -/
theorem pref_eq {u v : Fin 3} (hle : len u ≤ len v) (heq : ∀ r < len u, cont u r = cont v r) :
    u = v := by
  by_contra huv
  exact h.noBorder huv (h.pos u) le_rfl hle (fun r hr => by rw [Nat.sub_self, zero_add]; exact heq r hr)

/-- Lemma 2 (suffix form). -/
theorem suff_eq {u v : Fin 3} (hle : len u ≤ len v)
    (heq : ∀ r < len u, cont u r = cont v (len v - len u + r)) : u = v := by
  by_contra huv
  exact h.noBorder (Ne.symm huv) (h.pos u) hle le_rfl (fun r hr => (heq r hr).symm)

/-- Equal letter sequences have equal images. -/
theorem transfer (i1 i2 : ℕ) : ∀ m, (∀ d < m, a (i1+d) = a (i2+d)) →
    c (i1+m) - c i1 = c (i2+m) - c i2 ∧ ∀ r < c (i1+m) - c i1, g (c i1 + r) = g (c i2 + r) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hd
    obtain ⟨hlen, hval⟩ := ih (fun d hd' => hd d (by omega))
    have ham := hd m (by omega)
    have c1 := h.cs (i1+m); have c2 := h.cs (i2+m)
    have m1 := h.c_mono (show i1 ≤ i1 + m by omega); have m2 := h.c_mono (show i2 ≤ i2 + m by omega)
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    refine ⟨by rw [c1, c2, ham]; omega, ?_⟩
    intro r hr
    by_cases hr' : r < c (i1+m) - c i1
    · exact hval r hr'
    · have k := r - (c (i1+m) - c i1)
      have e1 := h.gc (i1+m) (r - (c (i1+m) - c i1)) (by rw [c1] at hr; omega)
      have e2 := h.gc (i2+m) (r - (c (i1+m) - c i1)) (by rw [← ham]; rw [c1] at hr; omega)
      rw [show c i1 + r = c (i1+m) + (r - (c (i1+m) - c i1)) by omega, e1,
        show c i2 + r = c (i2+m) + (r - (c (i1+m) - c i1)) by omega, e2, ham]

end H
end CU
