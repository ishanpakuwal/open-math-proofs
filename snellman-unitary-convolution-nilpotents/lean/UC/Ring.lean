import Mathlib

/-!
# The ring of arithmetical functions with unitary convolution

Following Snellman (Archivum Math. 40 (2004)), Definition 2.2: arithmetical functions
ℕ⁺ → R with unitary convolution
  (f ⊕ g)(n) = ∑_{d ‖ n} f(d) g(n/d),
where `d ‖ n` means `d ∣ n` and `gcd(d, n/d) = 1`. We take values in ℤ (the construction in
`UC/Main.lean` has integer values, so it also lives in the paper's ℂ-valued ring) and use
Mathlib's `ArithmeticFunction ℤ` (functions ℕ → ℤ with `f 0 = 0`, the value at 0 being a
dummy) as the carrier.
-/

open Finset

namespace UC

/-- Arithmetical functions with the unitary convolution as multiplication. -/
def UA : Type := ArithmeticFunction ℤ

instance : FunLike UA ℕ ℤ := inferInstanceAs (FunLike (ArithmeticFunction ℤ) ℕ ℤ)
instance : Add UA := inferInstanceAs (Add (ArithmeticFunction ℤ))
instance : Neg UA := inferInstanceAs (Neg (ArithmeticFunction ℤ))
instance : Zero UA := inferInstanceAs (Zero (ArithmeticFunction ℤ))

@[ext] theorem ext {f g : UA} (h : ∀ n, f n = g n) : f = g := ArithmeticFunction.ext h

@[simp] theorem add_apply (f g : UA) (n : ℕ) : (f + g) n = f n + g n := rfl
@[simp] theorem neg_apply (f : UA) (n : ℕ) : (-f) n = -f n := rfl
@[simp] theorem zero_apply (n : ℕ) : (0 : UA) n = 0 := rfl
@[simp] theorem map_zero' (f : UA) : f 0 = 0 := ZeroHom.map_zero' f

/-- The unitary divisor pairs of `n`: `(d, n/d)` with `gcd(d, n/d) = 1`. -/
def udiv (n : ℕ) : Finset (ℕ × ℕ) := n.divisorsAntidiagonal.filter fun x => x.1.Coprime x.2

theorem mem_udiv {n : ℕ} {x : ℕ × ℕ} :
    x ∈ udiv n ↔ x.1 * x.2 = n ∧ n ≠ 0 ∧ x.1.Coprime x.2 := by
  simp [udiv, Nat.mem_divisorsAntidiagonal, and_assoc]

/-- Unitary convolution. -/
def uconv (f g : UA) : UA :=
  ⟨fun n => ∑ x ∈ udiv n, f x.1 * g x.2, by simp [udiv]⟩

instance : Mul UA := ⟨uconv⟩

theorem mul_apply (f g : UA) (n : ℕ) : (f * g) n = ∑ x ∈ udiv n, f x.1 * g x.2 := rfl

/-- The unit element δ₁. -/
def one : UA := ⟨fun n => if n = 1 then 1 else 0, rfl⟩

instance : One UA := ⟨one⟩

theorem one_apply (n : ℕ) : (1 : UA) n = if n = 1 then 1 else 0 := rfl

theorem mul_comm' (f g : UA) : f * g = g * f := by
  ext n
  simp only [mul_apply]
  apply sum_nbij' Prod.swap Prod.swap
  · rintro ⟨a, b⟩ h
    rw [mem_udiv] at h ⊢
    exact ⟨by simpa [mul_comm] using h.1, h.2.1, h.2.2.symm⟩
  · rintro ⟨a, b⟩ h
    rw [mem_udiv] at h ⊢
    exact ⟨by simpa [mul_comm] using h.1, h.2.1, h.2.2.symm⟩
  · intro x _; rfl
  · intro x _; rfl
  · intro x _; simp [mul_comm]

theorem one_mul' (f : UA) : 1 * f = f := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [mul_apply, sum_eq_single (1, n)]
  · simp [one_apply]
  · rintro ⟨a, b⟩ h hne
    rw [mem_udiv] at h
    have : a ≠ 1 := by
      rintro rfl
      apply hne
      simp only [one_mul] at h
      rw [h.1]
    simp [one_apply, this]
  · intro h
    exfalso; apply h
    rw [mem_udiv]
    exact ⟨by simp, hn, Nat.coprime_one_left n⟩

theorem left_distrib' (f g h : UA) : f * (g + h) = f * g + f * h := by
  ext n
  simp [mul_apply, mul_add, sum_add_distrib]

theorem mul_assoc' (f g h : UA) : f * g * h = f * (g * h) := by
  ext n
  simp only [mul_apply, sum_mul, mul_sum, sum_sigma']
  apply sum_nbij' (fun x => ⟨(x.2.1, x.2.2 * x.1.2), (x.2.2, x.1.2)⟩)
    (fun x => ⟨(x.1.1 * x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
  · rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ hx
    simp only [mem_sigma, mem_udiv] at hx ⊢
    obtain ⟨⟨hij, hn, cij⟩, ⟨hkl, hi, ckl⟩⟩ := hx
    subst hkl
    refine ⟨⟨by rw [← hij]; ring, hn, ?_⟩, ⟨trivial, ?_, ?_⟩⟩
    · exact Nat.Coprime.mul_right ckl (Nat.Coprime.coprime_dvd_left (dvd_mul_right k l) cij)
    · intro h0; apply hn; rw [← hij]; simp at h0 ⊢; tauto
    · exact Nat.Coprime.coprime_dvd_left (dvd_mul_left l k) cij
  · rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ hx
    simp only [mem_sigma, mem_udiv] at hx ⊢
    obtain ⟨⟨hij, hn, cij⟩, ⟨hkl, hj, ckl⟩⟩ := hx
    subst hkl
    refine ⟨⟨by rw [← hij]; ring, hn, ?_⟩, ⟨trivial, ?_, ?_⟩⟩
    · exact Nat.coprime_mul_iff_left.2 ⟨Nat.Coprime.coprime_dvd_right (dvd_mul_left l k) cij, ckl⟩
    · intro h0; apply hn; rw [← hij]; simp at h0 ⊢; tauto
    · exact Nat.Coprime.coprime_dvd_right (dvd_mul_right k l) cij
  · rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ hx
    simp only [mem_sigma, mem_udiv] at hx
    obtain ⟨_, ⟨hkl, _, _⟩⟩ := hx
    subst hkl; rfl
  · rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ hx
    simp only [mem_sigma, mem_udiv] at hx
    obtain ⟨_, ⟨hkl, _, _⟩⟩ := hx
    subst hkl; rfl
  · rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ _
    simp only
    ring

instance instCommRing : CommRing UA :=
  CommRing.ofMinimalAxioms
    (fun a b c => ext fun n => by simp [add_assoc])
    (fun a => ext fun n => by simp)
    (fun a => ext fun n => by simp)
    mul_assoc' mul_comm' one_mul' left_distrib'

theorem mul_apply' (f g : UA) (n : ℕ) : (f * g) n = ∑ x ∈ udiv n, f x.1 * g x.2 := rfl

@[simp] theorem sub_apply (f g : UA) (n : ℕ) : (f - g) n = f n - g n := by
  rw [sub_eq_add_neg]; simp [sub_eq_add_neg]

end UC
