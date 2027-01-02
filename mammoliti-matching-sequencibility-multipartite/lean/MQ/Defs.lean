import Mathlib
open Finset

namespace MQ

variable {W : Type*}

/-- two edges (as unordered pairs) share no vertex -/
def Disj (e f : Sym2 W) : Prop := ∀ v, v ∈ e → v ∉ f

/-- every `m` consecutive edges of the linear order `L` form a matching -/
def LinValid (m : ℕ) (L : List (Sym2 W)) : Prop :=
  ∀ (i j : ℕ) (hi : i < j) (hj : j < L.length), j - i < m → Disj L[i] L[j]

/-- every `m` cyclically consecutive edges of `L` form a matching -/
def CycValid (m : ℕ) (L : List (Sym2 W)) : Prop :=
  ∀ (i j : ℕ) (hi : i < j) (hj : j < L.length),
    (j - i < m ∨ L.length - (j - i) < m) → Disj L[i] L[j]

/-- `L` lists every edge of `G` exactly once -/
def IsOrder [DecidableEq W] (G : SimpleGraph W) [Fintype G.edgeSet] (L : List (Sym2 W)) : Prop :=
  L.Nodup ∧ L.toFinset = G.edgeFinset

/-- matching sequencibility -/
noncomputable def ms [DecidableEq W] (G : SimpleGraph W) [Fintype G.edgeSet] : ℕ :=
  sSup {m | ∃ L, IsOrder G L ∧ LinValid m L}

/-- cyclic matching sequencibility -/
noncomputable def cms [DecidableEq W] (G : SimpleGraph W) [Fintype G.edgeSet] : ℕ :=
  sSup {m | ∃ L, IsOrder G L ∧ CycValid m L}

lemma disj_mk {a b c e : W} : Disj s(a, b) s(c, e) ↔ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e := by
  unfold Disj
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq
    · exact h a (Sym2.mem_mk_left a b) (heq ▸ Sym2.mem_mk_left c e)
    · exact h a (Sym2.mem_mk_left a b) (heq ▸ Sym2.mem_mk_right c e)
    · exact h b (Sym2.mem_mk_right a b) (heq ▸ Sym2.mem_mk_left c e)
    · exact h b (Sym2.mem_mk_right a b) (heq ▸ Sym2.mem_mk_right c e)
  · rintro ⟨h1, h2, h3, h4⟩ v hv hv'
    rw [Sym2.mem_iff] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl <;> simp_all

lemma cyc_to_lin {m : ℕ} {L : List (Sym2 W)} (h : CycValid m L) : LinValid m L :=
  fun i j hi hj hm => h i j hi hj (Or.inl hm)

lemma lin_mono {m m' : ℕ} {L : List (Sym2 W)} (h : LinValid m L) (hm : m' ≤ m) :
    LinValid m' L := fun i j hi hj hlt => h i j hi hj (by omega)

lemma cyc_mono {m m' : ℕ} {L : List (Sym2 W)} (h : CycValid m L) (hm : m' ≤ m) :
    CycValid m' L := fun i j hi hj hlt => h i j hi hj (by omega)

end MQ
