import MQ.Model
open Finset

namespace MQ

section Core
variable {s n d : ℕ} [NeZero d] (hs : 2 ≤ s) (hn : 1 ≤ n) (hd : d = (s-1)*n)
variable (S : Finset ℕ) (k : ℕ)

/-- hypotheses on the difference set -/
structure Good : Prop where
  h0 : 0 ∉ S
  hc : ∀ v ∈ S, v + 1 ∉ S
  hsub : ∀ v ∈ S, v < d
  hcard : S.card + k = d
  hnk : S.card + n = k
  hk2 : 2 ≤ k

/-- the edge at block `t`, position `p` -/
def edge (t : ZMod d) (p : ℕ) : Sym2 (Fin s × Fin n) :=
  s(enc hs hn hd (sh t (Rt p)), enc hs hn hd (sh t (Lf S p)))

variable {S k}

lemma Good.c_lt' (hG : Good (d := d) (n := n) S k) {p : ℕ} (hp : p < k) : p + lb S p < d :=
  c_lt hG.h0 hG.hc hG.hsub k hG.hcard hp

lemma Good.lbk (hG : Good (d := d) (n := n) S k) : lb S k = S.card :=
  lb_end hG.h0 hG.hc hG.hsub k hG.hcard

lemma Good.pair_l_le (hG : Good (d := d) (n := n) S k) {p : ℕ} (hp : p < k) (hpair : IsPair S p) :
    lb S p + 1 + k ≤ d := by
  have h1 := lb_succ_pair S hpair
  have h2 := lb_mono S (show p + 1 ≤ k by omega)
  have := hG.lbk; have := hG.hcard; omega

lemma Good.inf_lt (hG : Good (d := d) (n := n) S k) {p : ℕ} (hp : p < k) (hinf : ¬ IsPair S p) :
    p - lb S p < n := by
  have h1 := inf_idx_strict (S := S) hinf hp
  have := hG.lbk; have := hG.hnk; omega

include hs hn hd in
/-- consecutive blocks: `σ(e_{p'})` is disjoint from `e_p` when `p ≥ p' + 2` -/
lemma next_disj (hG : Good (d := d) (n := n) S k) (t : ZMod d) {p' p : ℕ} (h2 : p' + 2 ≤ p)
    (hpk : p < k) : Disj (edge hs hn hd S (t+1) p') (edge hs hn hd S t p) := by
  have hcp := hG.c_lt' hpk
  have hlm := lb_mono S (show p' ≤ p by omega)
  have hdk : k ≤ d := by have := hG.hcard; omega
  unfold edge
  rw [disj_mk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- right vs right
    intro h
    have h' := enc_inl_inj hs hn hd h
    have : ((p' + 1 : ℕ) : ZMod d) = ((p : ℕ) : ZMod d) := by
      push_cast at h' ⊢; linear_combination h'
    have := cast_inj_small (by omega) (by omega) this; omega
  · -- right of p' vs left of p
    by_cases hpair : IsPair S p
    · simp only [Rt, Lf, sh, if_pos hpair]
      intro h
      have h' := enc_inl_inj hs hn hd h
      have : ((p' + 1 + (lb S p + 1) : ℕ) : ZMod d) = 0 := by
        push_cast at h' ⊢; linear_combination h'
      exact cast_ne_zero_small (by omega) (by omega) this
    · simp only [Rt, Lf, sh, if_neg hpair]
      exact enc_inl_ne_inr hs hn hd _ _
  · -- left of p' vs right of p
    by_cases hpair : IsPair S p'
    · simp only [Rt, Lf, sh, if_pos hpair]
      intro h
      have h' := enc_inl_inj hs hn hd h
      have hl := pair_idx_strict (S := S) hpair (show p' < p by omega)
      have : ((p + (lb S p' + 1) : ℕ) : ZMod d) = ((1 : ℕ) : ZMod d) := by
        push_cast at h' ⊢; linear_combination -h'
      have := cast_inj_small (by omega) (by omega) this; omega
    · simp only [Rt, Lf, sh, if_neg hpair]
      exact (enc_inl_ne_inr hs hn hd _ _).symm
  · -- left vs left
    by_cases hp1 : IsPair S p' <;> by_cases hp2 : IsPair S p
    · simp only [Lf, sh, if_pos hp1, if_pos hp2]
      intro h
      have h' := enc_inl_inj hs hn hd h
      have hl := pair_idx_strict (S := S) hp1 (show p' < p by omega)
      have hll := hG.pair_l_le hpk hp2
      have : ((lb S p + 1 + 1 : ℕ) : ZMod d) = ((lb S p' + 1 : ℕ) : ZMod d) := by
        push_cast at h' ⊢; linear_combination h'
      have := cast_inj_small (by omega) (by omega) this; omega
    · simp only [Lf, sh, if_pos hp1, if_neg hp2]
      exact enc_inl_ne_inr hs hn hd _ _
    · simp only [Lf, sh, if_neg hp1, if_pos hp2]
      exact (enc_inl_ne_inr hs hn hd _ _).symm
    · simp only [Lf, sh, if_neg hp1, if_neg hp2]
      intro h
      have h' := enc_inr_inj hs hn hd (hG.inf_lt (by omega) hp1) (hG.inf_lt hpk hp2) h
      have := inf_idx_strict (S := S) hp1 (show p' < p by omega); omega

include hs hn hd in
/-- same block: the starter is a matching -/
lemma same_disj (hG : Good (d := d) (n := n) S k) (t : ZMod d) {p p' : ℕ} (hlt : p < p')
    (hpk : p' < k) : Disj (edge hs hn hd S t p) (edge hs hn hd S t p') := by
  have hdk : k ≤ d := by have := hG.hcard; omega
  unfold edge
  rw [disj_mk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h' := enc_inl_inj hs hn hd h
    have : ((p : ℕ) : ZMod d) = ((p' : ℕ) : ZMod d) := by linear_combination h'
    have := cast_inj_small (by omega) (by omega) this; omega
  · by_cases hpair : IsPair S p'
    · simp only [Rt, Lf, sh, if_pos hpair]
      intro h
      have h' := enc_inl_inj hs hn hd h
      have hll := hG.pair_l_le hpk hpair
      have : ((p + (lb S p' + 1) : ℕ) : ZMod d) = 0 := by
        push_cast at h' ⊢; linear_combination h'
      exact cast_ne_zero_small (by omega) (by omega) this
    · simp only [Rt, Lf, sh, if_neg hpair]
      exact enc_inl_ne_inr hs hn hd _ _
  · by_cases hpair : IsPair S p
    · simp only [Rt, Lf, sh, if_pos hpair]
      intro h
      have h' := enc_inl_inj hs hn hd h
      have hll := hG.pair_l_le (show p < k by omega) hpair
      have : ((p' + (lb S p + 1) : ℕ) : ZMod d) = 0 := by
        push_cast at h' ⊢; linear_combination -h'
      exact cast_ne_zero_small (by omega) (by omega) this
    · simp only [Rt, Lf, sh, if_neg hpair]
      exact (enc_inl_ne_inr hs hn hd _ _).symm
  · by_cases hp1 : IsPair S p <;> by_cases hp2 : IsPair S p'
    · simp only [Lf, sh, if_pos hp1, if_pos hp2]
      intro h
      have h' := enc_inl_inj hs hn hd h
      have hl := pair_idx_strict (S := S) hp1 hlt
      have hll := hG.pair_l_le hpk hp2
      have : ((lb S p + 1 : ℕ) : ZMod d) = ((lb S p' + 1 : ℕ) : ZMod d) := by
        push_cast at h' ⊢; linear_combination -h'
      have := cast_inj_small (by omega) (by omega) this; omega
    · simp only [Lf, sh, if_pos hp1, if_neg hp2]
      exact enc_inl_ne_inr hs hn hd _ _
    · simp only [Lf, sh, if_neg hp1, if_pos hp2]
      exact (enc_inl_ne_inr hs hn hd _ _).symm
    · simp only [Lf, sh, if_neg hp1, if_neg hp2]
      intro h
      have h' := enc_inr_inj hs hn hd (hG.inf_lt (by omega) hp1) (hG.inf_lt hpk hp2) h
      have := inf_idx_strict (S := S) hp1 hlt; omega

end Core
end MQ
