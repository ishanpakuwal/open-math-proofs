import KnuthDiam.Defs

/-! Sums of edge functions along walks. -/

namespace KD
open SimpleGraph

variable {W : Type*} {H : SimpleGraph W}

/-- Sum of `f` over the steps of a walk. -/
def wsum {M : Type*} [AddCommMonoid M] (f : W → W → M) : ∀ {u v : W}, H.Walk u v → M
  | _, _, .nil => 0
  | u, _, @Walk.cons _ _ _ w _ _ p => f u w + wsum f p

section
variable {M : Type*} [AddCommMonoid M]

@[simp] lemma wsum_nil (f : W → W → M) (u : W) : wsum f (Walk.nil : H.Walk u u) = 0 := rfl
@[simp] lemma wsum_cons (f : W → W → M) {u w v : W} (h : H.Adj u w) (p : H.Walk w v) :
    wsum f (Walk.cons h p) = f u w + wsum f p := rfl

lemma wsum_congr {f g : W → W → M} (hfg : ∀ a b, H.Adj a b → f a b = g a b) :
    ∀ {u v : W} (p : H.Walk u v), wsum f p = wsum g p
  | _, _, .nil => rfl
  | _, _, .cons h p => by simp [hfg _ _ h, wsum_congr hfg p]

lemma wsum_add (f g : W → W → M) :
    ∀ {u v : W} (p : H.Walk u v), wsum (fun a b => f a b + g a b) p = wsum f p + wsum g p
  | _, _, .nil => by simp
  | _, _, .cons h p => by simp [wsum_add f g p]; abel

lemma wsum_finset_sum {ι : Type*} (S : Finset ι) (f : ι → W → W → M) :
    ∀ {u v : W} (p : H.Walk u v), wsum (fun a b => ∑ i ∈ S, f i a b) p = ∑ i ∈ S, wsum (f i) p
  | _, _, .nil => by simp
  | _, _, .cons h p => by simp [wsum_finset_sum S f p, Finset.sum_add_distrib]
end

section
variable {M : Type*} [AddCommGroup M]

lemma wsum_tele (f : W → W → M) (φ : W → M) (hf : ∀ a b, H.Adj a b → f a b = φ b - φ a) :
    ∀ {u v : W} (p : H.Walk u v), wsum f p = φ v - φ u
  | _, _, .nil => by simp
  | _, _, .cons h p => by simp [hf _ _ h, wsum_tele f φ hf p]

lemma wsum_neg (f : W → W → M) :
    ∀ {u v : W} (p : H.Walk u v), wsum (fun a b => - f a b) p = - wsum f p
  | _, _, .nil => by simp
  | _, _, .cons h p => by simp [wsum_neg f p]; abel

lemma wsum_sub (f g : W → W → M) {u v : W} (p : H.Walk u v) :
    wsum (fun a b => f a b - g a b) p = wsum f p - wsum g p := by
  simp only [sub_eq_add_neg]; rw [wsum_add, wsum_neg]
end

lemma wsum_smul (c : ℚ) (f : W → W → ℚ) :
    ∀ {u v : W} (p : H.Walk u v), wsum (fun a b => c * f a b) p = c * wsum f p
  | _, _, .nil => by simp
  | _, _, .cons h p => by simp [wsum_smul c f p]; ring

lemma wsum_zsmul (c : ℤ) (f : W → W → ℤ) :
    ∀ {u v : W} (p : H.Walk u v), wsum (fun a b => c * f a b) p = c * wsum f p
  | _, _, .nil => by simp
  | _, _, .cons h p => by simp [wsum_zsmul c f p]; ring

lemma wsum_cast (f : W → W → ℤ) :
    ∀ {u v : W} (p : H.Walk u v), wsum (fun a b => (f a b : ℚ)) p = ((wsum f p : ℤ) : ℚ)
  | _, _, .nil => by simp
  | _, _, .cons h p => by simp [wsum_cast f p]

lemma wsum_dvd (d : ℤ) (f : W → W → ℤ) (hf : ∀ a b, H.Adj a b → d ∣ f a b) :
    ∀ {u v : W} (p : H.Walk u v), d ∣ wsum f p
  | _, _, .nil => by simp
  | _, _, .cons h p => by simpa using dvd_add (hf _ _ h) (wsum_dvd d f hf p)

/-- Two edge functions whose absolute values sum to at most one per step. -/
lemma wsum_abs_le (f g : W → W → ℚ) (hf : ∀ a b, H.Adj a b → |f a b| + |g a b| ≤ 1) :
    ∀ {u v : W} (p : H.Walk u v), |wsum f p| + |wsum g p| ≤ p.length
  | _, _, .nil => by simp
  | _, _, .cons h p => by
    have ih := wsum_abs_le f g hf p
    have := hf _ _ h
    simp only [wsum_cons, Walk.length_cons]
    push_cast
    calc |f _ _ + wsum f p| + |g _ _ + wsum g p|
        ≤ (|f _ _| + |wsum f p|) + (|g _ _| + |wsum g p|) := add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ ≤ (p.length : ℚ) + 1 := by linarith

end KD
