import MQ.Core
open Finset

namespace MQ

lemma disj_symm {W : Type*} {e f : Sym2 W} (h : Disj e f) : Disj f e :=
  fun v hv hv' => h v hv' hv

section Order
variable {s n d : ℕ} [NeZero d] (hs : 2 ≤ s) (hn : 1 ≤ n) (hd : d = (s-1)*n)
variable (S : Finset ℕ) (k : ℕ)

/-- the cyclic order: blocks `t = 0, …, d-1`, positions `p = 0, …, k-1` -/
def theList : List (Sym2 (Fin s × Fin n)) :=
  List.ofFn (fun i : Fin (d*k) => edge hs hn hd S ((i.val / k : ℕ) : ZMod d) (i.val % k))

lemma theList_length : (theList hs hn hd S k).length = d * k := by simp [theList]

lemma theList_get (i : ℕ) (hi : i < (theList hs hn hd S k).length) :
    (theList hs hn hd S k)[i] = edge hs hn hd S ((i / k : ℕ) : ZMod d) (i % k) := by
  simp [theList]

variable {S k}

include hs hn hd in
theorem theList_cyc (hG : Good (d := d) (n := n) S k) :
    CycValid (k-1) (theList hs hn hd S k) := by
  intro i j hij hj hcase
  have hk := hG.hk2
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  rw [theList_length] at hj hcase
  rw [theList_get, theList_get]
  have hi' := Nat.div_add_mod i k
  have hj' := Nat.div_add_mod j k
  have hpi := Nat.mod_lt i (show 0 < k by omega)
  have hpj := Nat.mod_lt j (show 0 < k by omega)
  rcases hcase with hc | hc
  · -- linear distance below k - 1
    have hle : i / k ≤ j / k := Nat.div_le_div_right hij.le
    have hup : j / k ≤ i / k + 1 := by
      have : j / k ≤ (i + k) / k := Nat.div_le_div_right (by omega)
      rwa [Nat.add_div_right _ (by omega)] at this
    rcases (show j / k = i / k ∨ j / k = i / k + 1 by omega) with heq | heq
    · rw [heq]
      rw [heq] at hj'
      exact same_disj hs hn hd hG _ (by omega) hpj
    · rw [heq] at hj'
      rw [heq, mul_add, mul_one] at *
      have hjj : j = k * (i / k) + k + j % k := by omega
      have hlt : j % k + 2 ≤ i % k := by omega
      have := next_disj hs hn hd hG ((i / k : ℕ) : ZMod d) hlt hpi
      apply disj_symm
      have hc : (((i / k + 1 : ℕ)) : ZMod d) = ((i / k : ℕ) : ZMod d) + 1 := by push_cast; ring
      rw [hc]; exact this
  · -- wrap-around
    have hdk : d * k = (d - 1) * k + k := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    rw [hdk] at hc hj
    have hi0 : i / k = 0 := Nat.div_eq_of_lt (by omega)
    have hjd : j / k = d - 1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · have : (d - 1 + 1) * k = (d - 1) * k + k := by ring
        rw [this]; omega
    rw [hi0] at hi' ⊢
    rw [hjd] at hj' ⊢
    have hkm : k * (d - 1) = (d - 1) * k := mul_comm _ _
    have hlt : i % k + 2 ≤ j % k := by
      omega
    have := next_disj hs hn hd hG (((d - 1 : ℕ)) : ZMod d) hlt hpj
    have hc : (((d - 1 : ℕ)) : ZMod d) + 1 = ((0 : ℕ) : ZMod d) := by
      rw [Nat.cast_sub hd1]; push_cast; simp
    rw [hc] at this; exact this

end Order
end MQ
